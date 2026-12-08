#!/usr/bin/env -S python3 -I
"""Fetch pilot targets' projects as their contest repos pin them (Step 24).

    python3 -I eval/pilot/prepare.py eval/pilot/targets.toml DEST

For each target: the contest repo at the manifest's commit; every git
submodule under the project at the commit the repo records, recursively;
and, if the project commits a yarn.lock, bun.lockb or bun.lock, its
JavaScript packages from that lockfile (yarn or bun, with install scripts
off; the lockfile's sha256 and the tool's version are recorded), and then
every file the repo commits as it was. Nothing else is changed. A
submodule that cannot be had at its recorded commit is left empty, a
lockfile that does not match package.json installs nothing, and either
setup is reported failed: no other version stands in for what is pinned.
Writes DEST/prepare.json with each target's setup.
"""

import hashlib
import json
import os
import shutil
import subprocess
import sys
import tomllib


def sh(argv, cwd):
    r = subprocess.run(argv, cwd=cwd, capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr).strip()


def gitlinks(repo, under):
    """Each submodule path under `under` that this repo records, with its commit."""
    code, out = sh(["git", "ls-files", "-s", "--", under], repo)
    return [(line.split()[3], line.split()[1]) for line in out.splitlines() if line.startswith("160000 ")]


def submodules(repo, under, problems, depth=0):
    """Check out each submodule at its recorded commit, then its own, recursively."""
    for path, commit in gitlinks(repo, under):
        sh(["git", "submodule", "init", "--", path], repo)
        code, out = sh(["git", "submodule", "update", "--", path], repo)
        sub = os.path.join(repo, path)
        code_head, head = sh(["git", "rev-parse", "HEAD"], sub) if os.path.isdir(os.path.join(sub, ".git")) or \
            os.path.isfile(os.path.join(sub, ".git")) else (1, "")
        if code or code_head or head != commit:
            problems.append(f"{os.path.relpath(sub, repo)}: cannot be had at its recorded commit {commit[:12]}: "
                            + (out.splitlines()[-1] if out else "no checkout"))
            shutil.rmtree(sub, ignore_errors=True)
            os.makedirs(sub, exist_ok=True)
            continue
        submodules(sub, ".", problems, depth + 1)


# The package managers prepare installs with, by the lockfile a project
# commits. A project with no lockfile gets nothing installed: package.json
# alone gives ranges, and installing from it would be a reconstructed
# configuration, not the pinned one.
LOCKFILES = [
    ("yarn.lock", "yarn", ["install", "--frozen-lockfile", "--ignore-scripts", "--non-interactive", "--silent"]),
    ("bun.lockb", "bun", ["install", "--frozen-lockfile", "--ignore-scripts", "--no-progress"]),
    ("bun.lock", "bun", ["install", "--frozen-lockfile", "--ignore-scripts", "--no-progress"]),
]


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def javascript(project, repo, under, problems):
    """Install the JavaScript packages a project's committed lockfile pins,
    whatever foundry.toml lists in libs: Forge also resolves imports from
    node_modules without it (new-scope imports @openzeppelin that way).
    Returns the record, or None when the project commits no lockfile we
    install from."""
    for lockfile, tool, args in LOCKFILES:
        path = os.path.join(project, lockfile)
        if not os.path.exists(path):
            continue
        # Only a lockfile the contest repo commits pins anything: an
        # untracked one (left over, or written by someone) is not the
        # pinned configuration.
        tracked, _ = sh(["git", "ls-files", "--error-unmatch", "--", os.path.relpath(path, repo)], repo)
        if tracked:
            continue
        exe = shutil.which(tool) or (shutil.which("yarnpkg") if tool == "yarn" else None) or tool
        before = sha256(path)
        code, out = sh([exe, *args], project)
        js = {"lockfile": lockfile, "lockfile_sha256": before, "tool": tool,
              "version": sh([exe, "--version"], project)[1], "ok": code == 0, "output": out[-2000:]}
        if code:
            problems.append(f"{tool} install from {lockfile} failed: " + (out.splitlines()[-1] if out else ""))
        if not os.path.exists(path) or sha256(path) != before:
            # The packages installed are then not the ones the committed
            # lockfile pins, and putting the file back does not undo that.
            js["ok"] = False
            problems.append(f"{lockfile} changed during install")
        # The installer may remove packages package.json does not list, even
        # ones the repo commits under node_modules: the repo's own files win.
        sh(["git", "checkout", "--", under], repo)
        return js
    return None


def main():
    targets = tomllib.load(open(sys.argv[1], "rb"))["target"]
    dest = os.path.abspath(sys.argv[2])
    os.makedirs(dest, exist_ok=True)
    report = {}
    for t in targets:
        src = t["source"]
        repo = os.path.join(dest, src["repo"].split("/")[1])
        problems = []
        if not os.path.isdir(os.path.join(repo, ".git")):
            code, out = sh(["git", "clone", "-q", f"https://github.com/{src['repo']}", repo], dest)
            if code:
                report[t["id"]] = {"problems": [f"clone failed: {out}"]}
                continue
        sh(["git", "checkout", "-q", "--force", src["commit"]], repo)
        code, head = sh(["git", "rev-parse", "HEAD"], repo)
        if head != src["commit"]:
            problems.append(f"the contest repo has no commit {src['commit']}")
        submodules(repo, src["project"], problems)
        project = os.path.join(repo, src["project"])
        js = javascript(project, repo, src["project"], problems)
        code, changed = sh(["git", "status", "--porcelain", "--untracked-files=no", "--ignore-submodules=all",
                            "--", src["project"]], repo)
        if changed:
            problems.append("files the repo commits differ after setup: " + changed.splitlines()[0])
        report[t["id"]] = {"repo": src["repo"], "commit": head, "project": project, "javascript": js,
                           "problems": problems}
        print(f"{t['id']}: " + ("ready" if not problems else "; ".join(problems)), flush=True)
    with open(os.path.join(dest, "prepare.json"), "w") as f:
        json.dump(report, f, indent=1)


if __name__ == "__main__":
    main()
