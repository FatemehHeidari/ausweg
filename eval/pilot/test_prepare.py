#!/usr/bin/env -S python3 -I
"""Tests for prepare.py's JavaScript setup (patch 21).

    python3 -I eval/pilot/test_prepare.py

The first run installed packages only when foundry.toml listed node_modules
in libs, and only from yarn.lock: new-scope (yarn.lock, libs = ["lib"]) and
five bun.lockb projects then failed to build for lack of packages their
lockfiles pin.
"""

import os
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import prepare  # noqa: E402

FAKE = """#!/bin/sh
if [ "$1" = "--version" ]; then echo {version}; exit 0; fi
echo "$0 $*" >> "{log}"
mkdir -p node_modules/@openzeppelin
{extra}
exit {code}
"""


class JavaScript(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp()
        self.repo = os.path.join(self.tmp, "repo")
        self.project = os.path.join(self.repo, "zerolend-one")
        os.makedirs(self.project)
        self.bin = os.path.join(self.tmp, "bin")
        os.makedirs(self.bin)
        self.log = os.path.join(self.tmp, "calls")
        open(self.log, "w").close()

    def tool(self, name, version="1.0.0", code=0, extra=""):
        p = os.path.join(self.bin, name)
        with open(p, "w") as f:
            f.write(FAKE.format(version=version, log=self.log, code=code, extra=extra))
        os.chmod(p, os.stat(p).st_mode | stat.S_IEXEC)

    def commit(self, files):
        for name, text in files.items():
            with open(os.path.join(self.project, name), "w") as f:
                f.write(text)
        for argv in (["git", "init", "-q"], ["git", "add", "-A"],
                     ["git", "-c", "user.email=t@t", "-c", "user.name=t", "commit", "-qm", "x"]):
            subprocess.run(argv, cwd=self.repo, check=True)

    def run_js(self):
        problems = []
        with mock.patch.dict(os.environ, {"PATH": self.bin + os.pathsep + os.environ["PATH"]}):
            js = prepare.javascript(self.project, self.repo, "zerolend-one", problems)
        return js, problems, open(self.log).read()

    def test_a_yarn_lock_installs_whatever_libs_lists(self):
        self.tool("yarn", "1.22.22")
        self.commit({"foundry.toml": '[profile.default]\nlibs = ["lib"]\n', "package.json": "{}",
                     "yarn.lock": "# pinned\n"})
        js, problems, calls = self.run_js()
        self.assertIn("install --frozen-lockfile --ignore-scripts", calls)
        self.assertEqual((js["tool"], js["version"], js["lockfile"], js["ok"]), ("yarn", "1.22.22", "yarn.lock", True))
        self.assertEqual(js["lockfile_sha256"], prepare.sha256(os.path.join(self.project, "yarn.lock")))
        self.assertEqual(problems, [])
        self.assertTrue(os.path.isdir(os.path.join(self.project, "node_modules", "@openzeppelin")))

    def test_a_bun_lockb_installs_with_bun(self):
        self.tool("bun", "1.1.38")
        self.commit({"package.json": "{}", "bun.lockb": "binary"})
        js, problems, calls = self.run_js()
        self.assertIn("bun install --frozen-lockfile --ignore-scripts", calls)
        self.assertEqual((js["tool"], js["version"], js["lockfile"]), ("bun", "1.1.38", "bun.lockb"))
        self.assertEqual(problems, [])

    def test_no_lockfile_installs_nothing(self):
        self.tool("yarn")
        self.tool("bun")
        self.commit({"package.json": "{}"})
        js, problems, calls = self.run_js()
        self.assertIsNone(js)
        self.assertEqual((problems, calls), ([], ""))

    def test_a_failed_install_and_a_changed_lockfile_are_problems(self):
        self.tool("bun", code=1, extra="echo changed > bun.lockb")
        self.commit({"package.json": "{}", "bun.lockb": "binary"})
        js, problems, _ = self.run_js()
        self.assertFalse(js["ok"])
        self.assertTrue(any("bun install from bun.lockb failed" in p for p in problems))
        self.assertIn("bun.lockb changed during install", problems)

    def test_an_untracked_lockfile_installs_nothing(self):
        self.tool("yarn")
        self.commit({"package.json": "{}"})
        with open(os.path.join(self.project, "yarn.lock"), "w") as f:
            f.write("# not committed\n")
        js, problems, calls = self.run_js()
        self.assertIsNone(js)
        self.assertEqual((problems, calls), ([], ""))

    def test_a_successful_install_that_changes_the_lockfile_is_not_ok(self):
        self.tool("yarn", code=0, extra="echo rewritten >> yarn.lock")
        self.commit({"package.json": "{}", "yarn.lock": "# pinned\n"})
        js, problems, _ = self.run_js()
        self.assertFalse(js["ok"])
        self.assertEqual(problems, ["yarn.lock changed during install"])
        self.assertEqual(open(os.path.join(self.project, "yarn.lock")).read(), "# pinned\n")

    def test_the_repos_committed_files_are_put_back(self):
        self.tool("yarn", extra="echo edited > package.json")
        self.commit({"package.json": "{}", "yarn.lock": "# pinned\n"})
        self.run_js()
        self.assertEqual(open(os.path.join(self.project, "package.json")).read(), "{}")


if __name__ == "__main__":
    unittest.main()
