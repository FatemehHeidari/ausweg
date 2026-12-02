#!/usr/bin/env -S python3 -I
"""Regression tests for the runner, with no Foundry, Halmos or solver:

    python3 -I eval/test_runner.py

Each test reproduces a defect found in review, and fails on the runner as it
was before the fix.
"""

import json
import os
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile
import textwrap
import time
import tomllib
import unittest
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import files  # noqa: E402
import halmos_per_check  # noqa: E402
import merge  # noqa: E402
import mutate  # noqa: E402
import proc  # noqa: E402
import replay  # noqa: E402
import run as runner  # noqa: E402

proc.become_subreaper()


def write(path, text, mode=None):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        f.write(text)
    if mode:
        os.chmod(path, mode)


class Tmp(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="ausweg-eval-test-")

    def tearDown(self):
        shutil.rmtree(self.tmp, ignore_errors=True)

    def p(self, *parts):
        return os.path.join(self.tmp, *parts)


class MutantsStayInTheCopy(Tmp):
    """A mutant applied inside a copied project once changed the original,
    when a dependency was a symlinked directory."""

    def project_with_linked_dependency(self):
        write(self.p("elsewhere", "dep", "A.sol"), "original")
        write(self.p("proj", "src", "V.sol"), "vault")
        os.makedirs(self.p("proj", "lib"))
        os.symlink(self.p("elsewhere", "dep"), self.p("proj", "lib", "dep"))
        write(self.p("gambit", "A.sol"), "mutant")
        return self.p("proj")

    def test_a_mutant_of_a_linked_dependency_leaves_the_original(self):
        proj = self.project_with_linked_dependency()
        before = mutate.tree_hash(proj)
        mutate.copy_project(proj, self.p("copy"))
        self.assertFalse(os.path.islink(self.p("copy", "lib", "dep")))
        mutate.apply(self.p("copy"), {"file": "lib/dep/A.sol", "mutant_path": self.p("gambit", "A.sol")})
        self.assertEqual(files.read_text(self.p("elsewhere", "dep", "A.sol")), "original")
        self.assertEqual(files.read_text(self.p("copy", "lib", "dep", "A.sol")), "mutant")
        self.assertEqual(mutate.tree_hash(proj), before)

    def test_a_mutant_path_that_leaves_the_copy_is_refused(self):
        proj = self.project_with_linked_dependency()
        mutate.copy_project(proj, self.p("copy"))
        write(self.p("outside.sol"), "outside")
        os.symlink(self.p("elsewhere", "dep"), self.p("copy", "lib", "relinked"))
        for rel in ("../outside.sol", self.p("outside.sol"), "lib/relinked/A.sol"):
            with self.assertRaises(RuntimeError, msg=rel):
                mutate.apply(self.p("copy"), {"file": rel, "mutant_path": self.p("gambit", "A.sol")})
        self.assertEqual(files.read_text(self.p("outside.sol")), "outside")
        self.assertEqual(files.read_text(self.p("elsewhere", "dep", "A.sol")), "original")


class ReplayTimeIsReplayWorkOnly(Tmp):
    """The replay budget once ran on the clock from the target's start, so
    building and proving used it up; then each replay was still given at least
    120 seconds."""

    def test_time_outside_replays_is_not_charged(self):
        b = runner.ReplayBudget(30)
        time.sleep(1.5)
        self.assertEqual(b.left(), 30)

    def test_a_replay_gets_only_what_is_left_and_nothing_after(self):
        b = runner.ReplayBudget(runner.MIN_START + 1)
        t0 = time.monotonic()
        r, ran = b.step(lambda deadline: proc.run(
            ["sleep", "60"], self.tmp, dict(os.environ), deadline,
            self.p("out"), self.p("err")))
        self.assertTrue(ran)
        self.assertEqual(r["status"], "stopped at the deadline")
        self.assertLess(time.monotonic() - t0, runner.MIN_START + 5)
        _, ran = b.step(lambda deadline: self.fail("started with nothing left"))
        self.assertFalse(ran)


class Erc7540CounterexamplesSayTheyHaveNoReplay(unittest.TestCase):
    """A counterexample to an ERC-7540 exit check was reported as "not an exit
    property". It is one; it stays unconfirmed because the runner has no
    ERC-7540 replay."""

    def test_the_reason_names_the_missing_replay(self):
        exits = ["check_request", "check_fulfil", "check_mature", "check_claim_redeem", "check_claim_withdraw",
                 "check_stable_redeem", "check_fair_deposit"]
        out = runner.confirm(None, None, None, None, None, exits + ["check_keeps_deposit"], None, None, "target")
        for c in exits:
            self.assertEqual(out[c], {"confirmed": False,
                                      "why": "No ERC-7540 replay implemented; counterexample remains unconfirmed."})
        self.assertIn("not an exit property", out["check_keeps_deposit"]["why"])


class TheReplayUsesTheAssetAuswegFound(unittest.TestCase):
    """Pilot 1's rerun: ausweg found LoopFi's asset, `address _liquidityPool`,
    by deploying the vault, but the replay picked the asset by name, found
    none, and left all three exit counterexamples unconfirmed."""

    LOOPFI = [{"type": "constructor", "inputs": [
        {"name": "_liquidityPool", "type": "address", "internalType": "address"},
        {"name": "_name", "type": "string", "internalType": "string"},
        {"name": "_symbol", "type": "string", "internalType": "string"}]}]

    def test_the_reported_argument_is_the_asset(self):
        self.assertEqual(replay.ctor_args(self.LOOPFI),
                         (None, "0 constructor parameters take the asset; the replay needs one"))
        report = {"reports": [{"asset_argument": "_liquidityPool (argument 0)"}]}
        self.assertEqual(replay.asset_index(report), 0)
        self.assertEqual(replay.ctor_args(self.LOOPFI, replay.asset_index(report)),
                         ('address(token), "AUSWEG", "AUSWEG"', None))

    def test_a_reported_asset_turns_a_token_named_argument_into_an_address(self):
        abi = [{"type": "constructor", "inputs": [
            {"name": "rewardToken", "type": "address", "internalType": "address"},
            {"name": "asset_", "type": "address", "internalType": "contract IERC20"}]}]
        self.assertEqual(replay.ctor_args(abi, 1),
                         ("address(uint160(0x7EA50 + 0)), IERC20(address(token))", None))

    def test_an_unnamed_parameter_is_reported_by_position_alone(self):
        self.assertEqual(replay.asset_index({"reports": [{"asset_argument": "argument 2"}]}), 2)
        self.assertEqual(replay.asset_index({"reports": [{"asset_argument": "pool (argument 1)"}]}), 1)
        self.assertIsNone(replay.asset_index({"reports": [{"asset_argument": "argument"}]}))

    def test_no_reported_asset_keeps_the_name_rule(self):
        self.assertIsNone(replay.asset_index({"reports": [{}]}))
        self.assertIsNone(replay.asset_index(None))
        oz = [{"type": "constructor", "inputs": [
            {"name": "asset_", "type": "address", "internalType": "contract IERC20"}]}]
        self.assertEqual(replay.ctor_args(oz, None), ("IERC20(address(token))", None))


class TheSearchNeedsNoNewForgeStd(unittest.TestCase):
    """Pilot 1's rerun: Concrete's forge-std predates vm.snapshotState, so the
    search did not compile, forge ran no test, and the exits stayed unconfirmed."""

    def test_the_state_cheatcodes_go_through_an_interface_of_its_own(self):
        src = files.read_text(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                           "templates", "Erc4626Replay.sol"))
        self.assertNotIn("vm.snapshotState", src)
        self.assertNotIn("vm.revertToState", src)
        self.assertEqual(src.count("STATES.snapshotState()"), 3)
        self.assertEqual(src.count("STATES.revertToState(snap)"), 3)
        self.assertIn("IAuswegEvalStates internal constant STATES = IAuswegEvalStates(VM_ADDRESS);", src)


class TheImportsOnlyRepairKeepsTheTargetsGraph(Tmp):
    """Pilot 1: Sentiment's build failed on src/oracle/RedstoneOracle.sol,
    whose dependency is gone, though SuperPool never imports it. The allowed
    repair builds only the target and its imports, and removes the project's
    other Solidity files so every later build selects the same ones."""

    def test_only_files_outside_the_graph_and_the_dependencies_go(self):
        w = self.tmp
        for rel in ("src/SuperPool.sol", "src/Pool.sol", "src/oracle/RedstoneOracle.sol",
                    "test/SuperPool.t.sol", "script/Deploy.s.sol", "lib/forge-std/src/Test.sol",
                    "node_modules/x/A.sol", "out/A.sol", "src/README.md"):
            os.makedirs(os.path.dirname(os.path.join(w, rel)), exist_ok=True)
            open(os.path.join(w, rel), "w").close()
        removed = runner.prune_to(w, {"src/SuperPool.sol", "src/Pool.sol", "lib/forge-std/src/Test.sol"})
        self.assertEqual(removed, ["script/Deploy.s.sol", "src/oracle/RedstoneOracle.sol", "test/SuperPool.t.sol"])
        for rel in ("src/SuperPool.sol", "src/Pool.sol", "lib/forge-std/src/Test.sol", "node_modules/x/A.sol",
                    "out/A.sol", "src/README.md"):
            self.assertTrue(os.path.exists(os.path.join(w, rel)), rel)


class TheRepairPrunesNothingItCannotJustify(Tmp):
    """Two ways patch 17's first version pruned wrongly: with no build
    metadata it kept nothing, removed the target and reported "builds"; and
    with `libs = ["vendor"]` it removed vendor/forge-std/src/Test.sol."""

    def project(self, *rels):
        for rel in rels:
            os.makedirs(os.path.dirname(self.p(rel)), exist_ok=True)
            open(self.p(rel), "w").close()

    def fake_run(self, config, build_info=None, out="out"):
        test = self

        class FakeRun:
            forge = "forge"

            def cmd(self, argv, cwd, deadline, logdir, tag, label=""):
                os.makedirs(logdir, exist_ok=True)
                if argv[1] == "config":
                    with open(os.path.join(logdir, f"{tag}.stdout"), "w") as f:
                        f.write(json.dumps(config))
                elif argv[1] == "build" and len(argv) == 4 and build_info is not None:
                    os.makedirs(test.p(out, "build-info"), exist_ok=True)
                    with open(test.p(out, "build-info", "a.json"), "w") as f:
                        json.dump(build_info, f)
                return {"status": "exited", "returncode": 0}
        return FakeRun()

    def repair(self, run):
        return runner.imports_only(run, self.tmp, "src/SuperPool.sol", time.monotonic() + 60, self.p("logs"))

    def test_no_metadata_naming_the_target_prunes_nothing(self):
        self.project("src/SuperPool.sol", "src/oracle/RedstoneOracle.sol")
        cfg = {"out": "build", "cache_path": "cache", "libs": ["lib"]}
        for info in (None, {"source_id_to_path": {}}, {"source_id_to_path": {"0": "src/Other.sol"}}):
            built, rec = self.repair(self.fake_run(cfg, info, out="build"))
            self.assertIs(built, False)
            self.assertTrue(rec["result"].startswith("repair unavailable"), rec)
            self.assertTrue(os.path.exists(self.p("src/SuperPool.sol")))
            self.assertTrue(os.path.exists(self.p("src/oracle/RedstoneOracle.sol")))

    def test_configured_libraries_are_never_pruned(self):
        self.project("src/SuperPool.sol", "src/oracle/RedstoneOracle.sol", "vendor/forge-std/src/Test.sol",
                     "deps/nested/lib/A.sol")
        cfg = {"out": "build", "cache_path": "cache", "libs": ["vendor", "deps/nested/lib"]}
        info = {"source_id_to_path": {"0": "src/SuperPool.sol", "1": "./vendor/forge-std/src/Std.sol"}}
        with mock.patch.object(runner, "build", return_value=True):
            built, rec = self.repair(self.fake_run(cfg, info, out="build"))
        self.assertIs(built, True)
        self.assertEqual(rec["removed"], ["src/oracle/RedstoneOracle.sol"])
        self.assertTrue(os.path.exists(self.p("vendor/forge-std/src/Test.sol")))
        self.assertTrue(os.path.exists(self.p("deps/nested/lib/A.sol")))
        self.assertTrue(os.path.exists(self.p("src/SuperPool.sol")))

    def test_a_library_outside_the_project_refuses(self):
        self.project("src/SuperPool.sol")
        built, rec = self.repair(self.fake_run({"out": "out", "cache_path": "cache", "libs": ["../shared"]}))
        self.assertIs(built, False)
        self.assertIn("outside the project", rec["result"])

    def test_cleanup_never_removes_sources_or_libraries(self):
        cases = ({"cache_path": "."}, {"out": "."}, {"out": "src"},
                 {"cache_path": "vendor"}, {"cache_path": "src/oracle"}, {"libs": ["."]})
        for overrides in cases:
            with self.subTest(overrides=overrides):
                self.project("src/SuperPool.sol", "src/oracle/RedstoneOracle.sol", "vendor/Test.sol")
                cfg = {"out": "out", "cache_path": "cache", "libs": ["vendor"]} | overrides
                info = {"source_id_to_path": {"0": "src/SuperPool.sol"}}
                with mock.patch.object(runner, "build", return_value=True):
                    built, rec = self.repair(self.fake_run(cfg, info, out=cfg["out"]))
                self.assertIs(built, False, rec)
                self.assertTrue(rec["result"].startswith("repair unavailable"), rec)
                for rel in ("src/SuperPool.sol", "src/oracle/RedstoneOracle.sol", "vendor/Test.sol"):
                    self.assertTrue(os.path.exists(self.p(rel)), rel)

    def test_config_deadlines_are_unfinished_and_do_not_start_another_build(self):
        self.project("src/SuperPool.sol")
        stopped = mock.Mock(forge="forge")
        stopped.cmd.return_value = {"status": "stopped at the deadline", "returncode": None}
        built, rec = self.repair(stopped)
        self.assertIsNone(built, rec)
        self.assertEqual(stopped.cmd.call_count, 1)
        self.assertTrue(os.path.exists(self.p("src/SuperPool.sol")))

        cfg = {"out": "out", "cache_path": "cache", "libs": ["lib"]}
        slow = self.fake_run(cfg)
        slow.cmd = mock.Mock(wraps=slow.cmd)
        with mock.patch.object(runner.time, "monotonic", side_effect=[0, 59]):
            built, rec = runner.imports_only(slow, self.tmp, "src/SuperPool.sol", 60, self.p("logs"))
        self.assertIsNone(built, rec)
        self.assertEqual(slow.cmd.call_count, 1)
        self.assertTrue(os.path.exists(self.p("src/SuperPool.sol")))


class EachTargetKeepsWhatItsRecordsNeed(Tmp):
    """The pilot's bundle left out the project copies, and with them the
    generated proofs and replay tests; the VM was then deleted."""

    def test_proofs_replay_tests_and_compressed_queries_are_archived(self):
        t = self.tmp
        write(self.p("work", "test", "generated", "V.proof.t.sol"), "proof")
        write(self.p("work", "test", "eval-replay", "AuswegEvalTrace_target_redeem.t.sol"), "trace")
        write(self.p("work", "src", "V.sol"), "source")
        write(self.p("mutants", "m000", "test", "generated", "V.proof.t.sol"), "mutant proof")
        write(self.p("logs", "prove.halmos", "smt", "check_a", "q1.smt2"), "(check-sat)")
        write(self.p("logs", "mutant000", "prove.halmos", "smt", "check_a", "q1.smt2"), "(check-sat)")
        write(self.p("logs", "solver-yices.halmos", "smt", "check_a", "q1.smt2"), "(check-sat)")
        kept = runner.archive(t)
        self.assertEqual(sorted(kept["sources"]), ["mutants/m000/test/generated", "work/test/eval-replay",
                                                   "work/test/generated"])
        self.assertEqual(files.read_text(self.p("archive", "work", "test", "generated", "V.proof.t.sol")), "proof")
        self.assertFalse(os.path.exists(self.p("archive", "work", "src")))
        self.assertEqual(kept["smt_queries"]["dirs"], 3)
        with tarfile.open(self.p("archive", "smt-queries.tar.gz")) as tar:
            names = tar.getnames()
        self.assertIn("logs/prove.halmos/smt/check_a/q1.smt2", names)
        self.assertIn("logs/solver-yices.halmos/smt/check_a/q1.smt2", names)
        self.assertFalse(os.path.exists(self.p("logs", "prove.halmos", "smt")))

    def test_a_target_with_no_copy_archives_nothing(self):
        self.assertEqual(runner.archive(self.tmp), {"sources": [], "smt_queries": None})

    def test_the_frozen_settings_dump_queries(self):
        here = os.path.dirname(os.path.abspath(__file__))
        for cfg in ("config.toml", os.path.join("pilot", "config.toml")):
            with open(os.path.join(here, cfg), "rb") as f:
                self.assertIs(tomllib.load(f)["runner"]["dump_smt_queries"], True, cfg)


class ForgeDoesNotLintAfterBuilds(unittest.TestCase):
    """Sentiment sets deny_warnings, and forge 1.9 then fails every build on
    its post-build lint findings, which the contest's forge never ran."""

    def test_every_command_runs_with_lint_on_build_off(self):
        src = files.read_text(os.path.join(os.path.dirname(os.path.abspath(__file__)), "run.py"))
        self.assertIn('self.base_env["FOUNDRY_LINT_LINT_ON_BUILD"] = "false"', src)


class TheSearchReadsEachInvariant(Tmp):
    """forge 1.9 runs a contract's invariants as one test, named after the
    first. A search for two or three exit properties read only that name, so
    it never found a failure of the others, and charged the failure to the
    first: a counterexample ausweg found on two exits stayed unconfirmed."""

    def outcome(self, failing):
        """forge's JSON for one campaign of the search, as forge 1.9.0 writes it."""
        names = sorted(replay.PROPERTIES[c][0] for c in replay.PROPERTIES)
        preds = [{"name": n, "status": "Failure", "reason": f"{n}: broken"} if n in failing else
                 {"name": n, "status": "Success"} for n in names]
        return {"test/eval-replay/AuswegEvalSearch.t.sol:AuswegEvalSearch": {"test_results": {f"{names[0]}()": {
            "status": "Failure" if failing else "Success", "reason": None, "invariant_predicate_results": preds,
            "invariant_failures": [{"name": n, "reason": f"{n}: broken"} for n in names if n in failing]}}}}

    def test_each_invariant_has_its_own_outcome(self):
        out = self.outcome({"invariant_exit_withdraw"})
        want = {"invariant_exit_max_redeem": ("Success", None), "invariant_exit_redeem": ("Success", None),
                "invariant_exit_withdraw": ("Failure", "invariant_exit_withdraw: broken")}
        write(self.p("out.json"), json.dumps(out))
        self.assertEqual(replay._results(self.p("out.json")), want)
        # A failure's reason may be given only with the failures.
        for p in next(iter(out.values()))["test_results"]["invariant_exit_max_redeem()"]["invariant_predicate_results"]:
            p.pop("reason", None)
        write(self.p("out.json"), json.dumps(out))
        self.assertEqual(replay._results(self.p("out.json")), want)

    def test_a_search_for_every_exit_finds_each_failure(self):
        # Seed 1 breaks withdraw, seed 2 the other two, each persisted by name.
        for seed, failing in ((1, ["invariant_exit_withdraw"]),
                              (2, ["invariant_exit_redeem", "invariant_exit_max_redeem"])):
            write(self.p(f"seed{seed}.json"), json.dumps(self.outcome(set(failing))))
            write(self.p(f"seed{seed}.failing"), "\n".join(failing))
        write(self.p("forge"), textwrap.dedent(f"""\
            #!{sys.executable}
            import json, os, sys
            seed = sys.argv[sys.argv.index("--fuzz-seed") + 1]
            d = os.path.join("cache", "invariant", "failures", "AuswegEvalSearch", "invariants")
            os.makedirs(d, exist_ok=True)
            for name in open(os.path.join({self.tmp!r}, f"seed{{seed}}.failing")).read().split():
                with open(os.path.join(d, name), "w") as f:
                    json.dump({{"call_sequence": [{{"sender": "0x1", "calldata": "0x"}}]}}, f)
            print(open(os.path.join({self.tmp!r}, f"seed{{seed}}.json")).read())
            """), 0o755)
        os.makedirs(self.p("project"))
        os.makedirs(self.p("logs"))
        found, campaigns = replay.search(self.p("project"), list(replay.PROPERTIES), time.monotonic() + 30,
                                         {"campaign_runs": 1, "campaign_depth": 1}, self.p("forge"),
                                         dict(os.environ), self.p("logs"), self.p("events.jsonl"), 1)
        self.assertEqual({c: f["seed"] for c, f in found.items()},
                         {"check_exit_withdraw": 1, "check_exit_redeem": 2, "check_exit_max_redeem": 2})
        self.assertEqual(found["check_exit_withdraw"]["reason"], "invariant_exit_withdraw: broken")
        self.assertEqual(campaigns[0]["results"], {"invariant_exit_max_redeem": "Success",
                                                   "invariant_exit_redeem": "Success",
                                                   "invariant_exit_withdraw": "Failure"})


class EachFailureIsReplayedWhenFound(Tmp):
    """A confirmation searched for every claimed exit until each failed or the
    replay budget ended, and only then replayed what it found. A claimed exit
    the search never broke spent the whole budget, and the failure it had
    found was never replayed."""

    def test_a_found_failure_is_replayed_before_the_search_goes_on(self):
        # Seed 1 breaks withdraw; nothing ever breaks redeem.
        write(self.p("forge"), textwrap.dedent(f"""\
            #!{sys.executable}
            import json, os, sys, time
            a = sys.argv[1:]
            if "--fuzz-seed" in a:
                time.sleep(0.2)
                ran = [n for n in ("invariant_exit_redeem", "invariant_exit_withdraw") if n in a[a.index("--match-test") + 1]]
                fails = [n for n in ran if n == "invariant_exit_withdraw" and a[a.index("--fuzz-seed") + 1] == "1"]
                d = os.path.join("cache", "invariant", "failures", "AuswegEvalSearch", "invariants")
                os.makedirs(d, exist_ok=True)
                for n in fails:
                    with open(os.path.join(d, n), "w") as f:
                        json.dump({{"call_sequence": [{{"sender": "0x1", "calldata": "0x"}}]}}, f)
                preds = [dict(name=n, status="Failure" if n in fails else "Success") for n in ran]
                test = {{"status": "Failure" if fails else "Success", "invariant_predicate_results": preds,
                         "invariant_failures": [dict(name=n, reason="exit withdraw: the call reverted") for n in fails]}}
                print(json.dumps({{"s:AuswegEvalSearch": {{"test_results": {{ran[0] + "()": test}}}}}}))
            else:
                trace = {{"status": "Failure", "reason": "exit withdraw: the call reverted"}}
                print(json.dumps({{"t:Trace": {{"test_results": {{"test_trace()": trace}}}}}}))
            """), 0o755)
        os.makedirs(self.p("project"))
        os.makedirs(self.p("logs"))
        run = mock.Mock(cfg={"replay": {"campaign_runs": 1, "campaign_depth": 1, "first_seed": 1}},
                        forge=self.p("forge"), env=lambda: dict(os.environ), events=self.p("events.jsonl"))
        abi = [{"type": "constructor", "inputs": [{"name": "asset", "type": "address", "internalType": "contract ERC20"}]}]
        out = runner.confirm(run, self.p("project"), "src/V.sol", "V", abi, ["check_exit_redeem", "check_exit_withdraw"],
                             runner.ReplayBudget(runner.MIN_START + 3), self.p("logs"), "target")
        self.assertTrue(out["check_exit_withdraw"]["confirmed"], out["check_exit_withdraw"].get("why"))
        self.assertEqual(out["check_exit_withdraw"]["search"]["seed"], 1)
        self.assertEqual(out["check_exit_redeem"]["why"], "the search found no failure within the budget")
        self.assertGreater(len(out["check_exit_redeem"]["campaigns"]), 1)


class FailedRunsAreNotSurvivors(unittest.TestCase):
    """A mutant run that ended with an error and no report was labelled
    survived."""

    def result(self, report, checks=(), status="exited", returncode=0, asked=("check_a", "check_b")):
        return {"report": report, "checks": list(checks), "asked": list(asked),
                "run": {"status": status, "returncode": returncode, "stderr": os.devnull}}

    @staticmethod
    def report(**verdicts):
        return {"reports": [{"checks": [{"name": n, "verdict": v} for n, v in verdicts.items()]}]}

    def test_no_report_is_inconclusive(self):
        r = self.result(None, returncode=1)
        self.assertEqual(runner.mutant_class(r, runner.check_classes(r), r["asked"]), "inconclusive")

    def test_a_check_with_no_result_is_inconclusive(self):
        r = self.result(self.report(check_a="proved"))
        self.assertEqual(runner.mutant_class(r, runner.check_classes(r), r["asked"]), "inconclusive")

    def test_an_unfinished_check_is_inconclusive(self):
        r = self.result(self.report(check_a="proved", check_b="proved"),
                        checks=[{"check": "check_b", "outcome": "unfinished: stopped at its limit"}])
        self.assertEqual(runner.mutant_class(r, runner.check_classes(r), r["asked"]), "inconclusive")

    def test_a_stopped_run_is_inconclusive(self):
        r = self.result(None, status="stopped at the deadline")
        classes = runner.check_classes(r)
        self.assertEqual(classes, {"check_a": "unfinished", "check_b": "unfinished"})
        self.assertEqual(runner.mutant_class(r, classes, r["asked"]), "inconclusive")

    def test_every_check_proved_survives(self):
        r = self.result(self.report(check_a="proved", check_b="proved"))
        self.assertEqual(runner.mutant_class(r, runner.check_classes(r), r["asked"]), "survived")

    def test_a_counterexample_is_a_claimed_kill(self):
        r = self.result(self.report(check_a="counterexample"))
        self.assertEqual(runner.mutant_class(r, runner.check_classes(r), r["asked"]), "counterexample")


class MutantsShareTheMutationBudget(Tmp):
    """Mutants ran in order until the mutation hour ended, so a few slow ones
    could take it all. Each now gets what is left divided by the mutants
    left, recomputed before it starts (Step 23); a kill's replays are charged
    to the replay budget, and the mutation clock waits for them."""

    def mutants(self, n, seconds, prove_seconds=0.0, confirm_seconds=0.0, kill=()):
        picked = [{"file": "src/V.sol", "gambit_id": i, "description": "m", "diff": ""} for i in range(n)]
        left = []

        def prove(run, mdir, contract, window, logdir, tag, mutant, only):
            left.append(window.left())
            time.sleep(prove_seconds)
            verdict = "counterexample" if int(os.path.basename(mdir)[1:]) in kill else "proved"
            return {"report": {"reports": [{"checks": [{"name": "check_exit_redeem", "verdict": verdict}]}]},
                    "checks": [], "asked": list(only), "run": {"status": "exited", "returncode": 0, "seconds": 0}}

        def confirm(*a, **k):
            time.sleep(confirm_seconds)
            return {"check_exit_redeem": {"confirmed": True}}

        run = mock.Mock(cfg={"mutation": {"operators": [], "max_mutants": n, "seed": 0},
                             "tools": {"gambit": {"bin": "gambit"}}})
        with mock.patch.multiple(runner.mutate, select=lambda *a: [("src/V.sol", "V", "redeem")],
                                 solc_for=lambda *a: {"path": "solc", "remappings": [], "version": "0.8.20"},
                                 generate=lambda *a, **k: picked, sample=lambda allm, cap, seed: allm,
                                 copy_project=lambda *a: None, apply=lambda *a: None), \
                mock.patch.object(runner, "build", return_value=True), \
                mock.patch.object(runner, "prove", side_effect=prove), \
                mock.patch.object(runner, "confirm", side_effect=confirm):
            out = runner.run_mutants(run, {"contract": "src/V.sol"}, self.p("work"), "V", [],
                                     {"check_exit_redeem": "proved"}, runner.ReplayBudget(600), self.p("logs"), {},
                                     {"mutation_seconds": seconds})
        return out, left

    def test_each_mutant_gets_an_equal_share_of_what_is_left(self):
        out, left = self.mutants(3, 18, prove_seconds=1)
        shares = [m["share"]["allocation_seconds"] for m in out["mutants"]]
        for got, want in zip(shares, (18 / 3, 17 / 2, 16 / 1)):
            self.assertAlmostEqual(got, want, delta=0.3)
        for got, share in zip(left, shares):
            self.assertAlmostEqual(got, share, delta=0.1)
        self.assertEqual([m["share"]["stopped"] for m in out["mutants"]], ["finished"] * 3)
        self.assertEqual([round(m["share"]["seconds"]) for m in out["mutants"]], [1, 1, 1])

    def test_a_kills_replays_take_nothing_from_the_mutants_after(self):
        out, left = self.mutants(2, 12, prove_seconds=0.5, confirm_seconds=3, kill={0})
        self.assertEqual(out["mutants"][0]["share"]["stopped"], "a counterexample")
        self.assertEqual(out["mutants"][0]["class"], "killed, confirmed")
        self.assertAlmostEqual(left[1], 11.5, delta=0.3)

    def test_a_share_too_short_to_start_leaves_the_mutant_not_run(self):
        out, _ = self.mutants(2, 2 * runner.MIN_START - 1)
        self.assertEqual(out["mutants"][0]["class"], "not run: its share of the mutation budget was too short to start")
        self.assertEqual(out["mutants"][0]["share"]["stopped"], "too short to start")
        self.assertEqual(out["mutants"][1]["share"]["stopped"], "finished")


class BudgetsAreUpperBounds(Tmp):
    """With one second left, a mutant build was still given 1,800 seconds,
    and the proof after it a negative budget."""

    def test_no_build_starts_with_too_little_left(self):
        class NoRun:
            def cmd(self, *a, **k):
                raise AssertionError("a build started with too little time left")
        self.assertIsNone(runner.build(NoRun(), self.tmp, time.monotonic() + 1, self.tmp, "build"))

    def test_a_command_ends_by_its_window(self):
        w = runner.Window(2)
        t0 = time.monotonic()
        r = proc.run(["sleep", "60"], self.tmp, dict(os.environ), w.end, self.p("out"), self.p("err"))
        self.assertEqual(r["status"], "stopped at the deadline")
        self.assertLess(time.monotonic() - t0, 6)
        self.assertFalse(w.can_start())


class ToolsAreTheConfiguredOnes(Tmp):
    """ausweg finds z3 and yices on PATH, or takes them from AUSWEG_SMT_*
    variables, so a run could use other solvers than the ones checked."""

    def run_and_env(self):
        for name in ("z3", "yices-smt2", "forge", "halmos", "bitwuzla", "cvc5"):
            write(self.p("decoy", name), "#!/bin/sh\necho decoy\n", 0o755)
            write(self.p("frozen", name), f"#!/bin/sh\necho frozen {name}\n", 0o755)
        cfg = {"tools": {"forge": {"bin": self.p("frozen", "forge")}, "halmos": {"bin": self.p("frozen", "halmos")},
                         "z3": {"bin": self.p("frozen", "z3")}, "yices": {"bin": self.p("frozen", "yices-smt2")},
                         "bitwuzla": {"bin": self.p("frozen", "bitwuzla")}, "cvc5": {"bin": self.p("frozen", "cvc5")}}}
        env = {"PATH": self.p("decoy") + os.pathsep + os.environ["PATH"], "AUSWEG_SMT_SOLVER": self.p("decoy", "z3"),
               "AUSWEG_SMT_FALLBACK": "decoy", "AUSWEG_SMT_CHECKER": "decoy", "HOME": os.environ.get("HOME", "/")}
        with mock.patch.dict(os.environ, env, clear=True):
            run = runner.Run(cfg, self.p("out"))
            return run, run.env(exec_log=self.p("exec.log"))

    def test_commands_reach_only_the_configured_tools(self):
        run, e = self.run_and_env()
        self.assertFalse([k for k in e if k.startswith("AUSWEG_")])
        self.assertEqual(e["PATH"].split(os.pathsep)[0], run.bin)
        got = subprocess.run(["sh", "-c", "z3; yices-smt2; forge; halmos"], env=e, capture_output=True, text=True)
        self.assertEqual(got.stdout.split("\n")[:4], ["frozen z3", "frozen yices-smt2", "frozen forge", "frozen halmos"])
        used = files.read_text(self.p("exec.log")).split()
        self.assertEqual(used, [os.path.realpath(self.p("frozen", n)) for n in ("z3", "yices-smt2", "forge", "halmos")])

    def test_the_baselines_bitwuzla_and_cvc5_are_on_no_commands_path(self):
        """ausweg looks for cvc5 and bitwuzla on PATH when z3 or yices is
        missing there: its runs must not find the baselines' solvers."""
        run, e = self.run_and_env()
        self.assertNotIn(run.solvers, e["PATH"].split(os.pathsep))
        for name in ("bitwuzla", "cvc5"):
            found = shutil.which(name, path=e["PATH"])
            self.assertFalse(found and os.path.realpath(found) == os.path.realpath(self.p("frozen", name)), found)
        got = subprocess.run([run.shim("bitwuzla")[1]], env=e, capture_output=True, text=True)
        self.assertEqual(got.stdout, "frozen bitwuzla\n")
        self.assertEqual(files.read_text(self.p("exec.log")).split(), [os.path.realpath(self.p("frozen", "bitwuzla"))])


class StoppedMeansStopped(Tmp):
    """Everything a command started is stopped with it, even a process that
    left the command's session."""

    def test_a_process_that_left_the_session_is_stopped(self):
        marker = f"ausweg-eval-marker-{os.getpid()}"
        pidfile = self.p("escaped.pid")
        # The escaped process writes its pid, then sleeps through the deadline.
        escaped = "import os, sys, time; open(sys.argv[1], 'w').write(str(os.getpid())); time.sleep(60)"
        script = textwrap.dedent(f"""
            import os, sys, time
            if os.fork() == 0:
                os.setsid()
                if os.fork() == 0:
                    os.execv(sys.executable, [sys.executable, "-c", {escaped!r}, {pidfile!r}, {marker!r}])
                os._exit(0)
            time.sleep(60)
        """)
        r = proc.run([sys.executable, "-c", script], self.tmp, dict(os.environ), time.monotonic() + 3,
                     self.p("out"), self.p("err"))
        self.assertEqual(r["status"], "stopped at the deadline")
        pid = int(files.read_text(pidfile))
        self.assertTrue(r["left_running_and_stopped"], "the escaped process was running at the deadline")
        self.assertIsNone(proc._stat(pid), "the escaped process is gone")
        self.assertEqual(r["still_running_after_stop"], [])
        left = []
        for pid in os.listdir("/proc"):
            try:
                if pid.isdigit() and marker in files.read_text(f"/proc/{pid}/cmdline", errors="replace"):
                    left.append(pid)
            except OSError:
                pass
        self.assertEqual(left, [])


class ForgeQueriesAreBounded(Tmp):
    """forge config and forge remappings run under the mutation budget."""

    def cmd(self, deadline):
        def run_cmd(argv, cwd, tag, label):
            return proc.run(argv, cwd, dict(os.environ), deadline, self.p(tag + ".out"), self.p(tag + ".err"))
        return run_cmd

    def test_a_forge_that_hangs_is_stopped_at_the_deadline(self):
        forge = self.p("forge")
        write(forge, "#!/bin/sh\nexec sleep 60\n", 0o755)
        start = time.monotonic()
        found = mutate.solc_for(self.tmp, forge, self.cmd(start + 2))
        self.assertEqual(found, {"error": "forge config was stopped at the end of the mutation budget"})
        self.assertLess(time.monotonic() - start, 8)
        self.assertEqual(proc.descendants(os.getpid()), [])

    def test_no_query_starts_without_time_and_answers_are_read(self):
        self.assertIn("error", mutate.solc_for(self.tmp, "forge", lambda argv, cwd, tag, label: None))
        forge = self.p("forge")
        write(forge, "#!/bin/sh\ncase $1 in\nconfig) echo '{\"solc\": \"/opt/solc-0.8.38\"}';;\n"
                     "remappings) printf 'a/=lib/a/\\nb/=lib/b/\\n';;\nesac\n", 0o755)
        found = mutate.solc_for(self.tmp, forge, self.cmd(time.monotonic() + 30))
        self.assertEqual(found, {"path": "/opt/solc-0.8.38", "version": "/opt/solc-0.8.38",
                                 "remappings": ["a/=lib/a/", "b/=lib/b/"]})


class SolcIsWhereForgeInstallsIt(Tmp):
    """On a machine with ~/.local/share and no ~/.svm, forge installs solc in
    ~/.local/share/svm. The runner looked only in ~/.svm, so there it skipped
    every target's mutants."""

    def solc_for(self, *dirs):
        home = self.p("home")
        for d in dirs:
            os.makedirs(os.path.join(home, d), exist_ok=True)
        forge = self.p("forge")
        write(forge, "#!/bin/sh\n[ \"$1\" = config ] && echo '{\"solc\": \"0.8.38\"}'\nexit 0\n", 0o755)

        def run_cmd(argv, cwd, tag, label):
            return proc.run(argv, cwd, dict(os.environ), time.monotonic() + 30,
                            self.p(tag + ".out"), self.p(tag + ".err"))
        with mock.patch.dict(os.environ, {"HOME": home}):
            return mutate.solc_for(self.tmp, forge, run_cmd)

    def test_without_a_home_svm_it_is_under_local_share(self):
        solc = os.path.join(".local", "share", "svm", "0.8.38", "solc-0.8.38")
        write(self.p("home", solc), "")
        self.assertEqual(self.solc_for().get("path"), self.p("home", solc))

    def test_an_existing_home_svm_comes_first(self):
        solc = os.path.join(".svm", "0.8.38", "solc-0.8.38")
        write(self.p("home", solc), "")
        self.assertEqual(self.solc_for(os.path.join(".local", "share")).get("path"), self.p("home", solc))

    def test_a_missing_solc_names_where_it_was_looked_for(self):
        found = self.solc_for(os.path.join(".local", "share"))
        self.assertEqual(found, {"error": "forge's solc 0.8.38 is not installed in "
                                          + self.p("home", ".local", "share", "svm")})


class TheWrapperPinsTheBranchTimeout(Tmp):
    """Every Halmos process gets the runner's branch timeout, and each
    check's record keeps Halmos's path count."""

    def wrapper(self, *extra):
        write(self.p("work", "test", "generated", "V.proof.t.sol"),
              "contract VProof {\n  function check_a() public {}\n}\n")
        write(self.p("halmos"), textwrap.dedent(f"""\
            #!{sys.executable}
            import json, os, sys
            a = sys.argv[1:]
            with open({self.p("argv")!r}, "a") as f:
                f.write(json.dumps(a) + "\\n")
            with open(os.environ["EVAL_EXEC_LOG"], "a") as f:
                f.write("/x/solver\\n/x/solver\\n")
            result = {{"name": "check_a()", "exitcode": 0, "num_models": 0, "models": [],
                       "num_paths": [7, 7, 0], "time": [0.1, 0.1, 0], "num_bounded_loops": 0}}
            with open(a[a.index("--json-output") + 1], "w") as f:
                json.dump({{"exitcode": 0, "test_results": {{"test/generated/V.proof.t.sol:VProof": [result]}}}}, f)
            """), 0o755)
        write(self.p("exec.log"), "/x/before\n")
        env = dict(os.environ, EVAL_REAL_HALMOS=self.p("halmos"), EVAL_CHECK_RECORD=self.p("checks.jsonl"),
                   EVAL_LOG_DIR=self.p("logs"), EVAL_BRANCH_TIMEOUT="1ms", EVAL_EXEC_LOG=self.p("exec.log"))
        return subprocess.run([sys.executable, "-I", halmos_per_check.__file__, "--root", self.p("work"),
                               "--contract", "VProof", "--json-output", self.p("merged.json"), *extra],
                              cwd=self.p("work"), env=env, capture_output=True, text=True, timeout=60)

    def test_each_check_runs_with_the_branch_timeout_and_keeps_its_path_count(self):
        r = self.wrapper()
        self.assertEqual(r.returncode, 0, r.stderr)
        argv = [json.loads(x) for x in files.read_lines(self.p("argv"))]
        self.assertEqual(len(argv), 1)
        i = argv[0].index("--solver-timeout-branching")
        self.assertEqual(argv[0][i + 1], "1ms")
        rec = json.loads(files.read_lines(self.p("checks.jsonl"))[0])
        self.assertEqual((rec["outcome"], rec["num_paths"]), ("completed", [7, 7, 0]))

    def test_each_record_keeps_auswegs_arguments_the_loop_bound_count_and_the_solver_runs(self):
        """The solver baselines run ausweg's Halmos arguments again, read a
        check's verdict from its record as ausweg reads Halmos's, and count
        the solver runs of that check alone."""
        r = self.wrapper("--loop", "2")
        self.assertEqual(r.returncode, 0, r.stderr)
        rec = json.loads(files.read_lines(self.p("checks.jsonl"))[0])
        self.assertEqual(rec["args"], ["--root", self.p("work"), "--contract", "VProof", "--loop", "2"])
        self.assertEqual((rec["halmos_exitcodes"], rec["num_bounded_loops"]), ([0], [0]))
        self.assertEqual(rec["executables_used"], {"/x/solver": 2})

    def test_with_dumps_on_each_check_writes_its_queries_to_its_own_directory(self):
        """The pilot's VM was deleted with no SMT queries kept: the runner never
        asked for them, and pinned code cannot regenerate the exact set."""
        with mock.patch.dict(os.environ, {"EVAL_DUMP_SMT": "1"}):
            r = self.wrapper()
        self.assertEqual(r.returncode, 0, r.stderr)
        a = json.loads(files.read_lines(self.p("argv"))[0])
        self.assertIn("--dump-smt-queries", a)
        self.assertEqual(a[a.index("--dump-smt-directory") + 1], self.p("logs", "smt", "check_a"))

    def test_without_dumps_halmos_is_not_asked_for_queries(self):
        with mock.patch.dict(os.environ, {"EVAL_DUMP_SMT": ""}):
            self.wrapper()
        self.assertNotIn("--dump-smt-queries", json.loads(files.read_lines(self.p("argv"))[0]))

    def test_a_second_branch_timeout_is_refused(self):
        r = self.wrapper("--solver-timeout-branching", "5ms")
        self.assertNotEqual(r.returncode, 0)
        self.assertFalse(os.path.exists(self.p("argv")), "Halmos never ran")


class SolverBaselinesRunAuswegsProofAgain(Tmp):
    """Halmos's own solvers run every check of ausweg's proof again, with the
    arguments ausweg gave Halmos and each solver in place of `ausweg smt`, as
    Halmos's `--solver` would run it, under the same limits and a budget of
    their own. A check one solver proved and the other refuted is flagged."""

    ARGS = ["--root", ".", "--contract", "VProof", "--solver-command", "/opt/ausweg-eval/bin/ausweg smt",
            "--solver-timeout-assertion", "65s", "--loop", "2"]
    CHECKS = ["check_a", "check_b", "check_c"]
    AUSWEG = {"check_a": "proved", "check_b": "proved", "check_c": "counterexample"}

    def setUp(self):
        super().setUp()
        write(self.p("work", "test", "generated", "V.proof.t.sol"),
              "contract VProof {\n" + "".join(f"  function {c}() public {{}}\n" for c in self.CHECKS) + "}\n")
        for name in ("forge", "z3", "yices-smt2", "bitwuzla", "cvc5"):
            write(self.p("frozen", name), "#!/bin/sh\nexit 0\n", 0o755)
        # Runs the solver command once, then answers the check as plan.json
        # says for that solver's file name: [exit code, loop-bound count].
        write(self.p("frozen", "halmos"), textwrap.dedent(f"""\
            #!{sys.executable}
            import json, os, shlex, subprocess, sys, time
            a = sys.argv[1:]
            with open({self.p("argv.jsonl")!r}, "a") as f:
                f.write(json.dumps(a) + "\\n")
            command = shlex.split(a[a.index("--solver-command") + 1])
            subprocess.run(command + ["query.smt2"])
            plan = json.load(open({self.p("plan.json")!r})).get(os.path.basename(command[0]), {{}})
            time.sleep(plan.get("sleep", 0))
            check = a[a.index("--match-test") + 1][1:-2]
            code, bounded = plan.get(check, [0, 0])
            result = {{"name": check + "()", "exitcode": code, "num_models": 0, "models": [],
                       "num_paths": [3, 3, 0], "time": [0.1, 0.1, 0], "num_bounded_loops": bounded}}
            with open(a[a.index("--json-output") + 1], "w") as f:
                json.dump({{"exitcode": code, "test_results": {{"test/generated/V.proof.t.sol:VProof": [result]}}}}, f)
            """), 0o755)
        frozen = files.read_toml(os.path.join(runner.HERE, "config.toml"))
        self.limits = frozen["limits"]
        cfg = {"tools": {key: {"bin": self.p("frozen", name)} for key, name in (
                   ("forge", "forge"), ("halmos", "halmos"), ("z3", "z3"), ("yices", "yices-smt2"),
                   ("bitwuzla", "bitwuzla"), ("cvc5", "cvc5"))},
               "baselines": frozen["baselines"]}
        self.run = runner.Run(cfg, self.p("out"))
        self.plan({})

    def plan(self, plan):
        write(self.p("plan.json"), json.dumps(plan))

    def baselines(self, args=ARGS, hooks=None, **limits):
        clean = {"checks": [{"check": "check_a", "args": args}] if args else [], "asked": self.CHECKS}
        return runner.solver_baselines(self.run, self.p("work"), clean, self.AUSWEG, dict(self.limits, **limits),
                                       self.p("logs"), hooks or {})

    def argv(self):
        return [json.loads(x) for x in files.read_lines(self.p("argv.jsonl"))]

    def test_each_solver_runs_every_check_as_halmos_would_run_it(self):
        b = self.baselines()
        want = [shlex.join([self.run.shim(s["tool"])[1], *s["arguments"]])
                for s in self.run.cfg["baselines"]["solvers"]]
        argv = self.argv()
        self.assertEqual([a[a.index("--solver-command") + 1] for a in argv], [w for w in want for _ in self.CHECKS])
        self.assertEqual([a[a.index("--match-test") + 1] for a in argv[:3]], [f"^{c}\\(" for c in self.CHECKS])
        for a in argv:
            self.assertNotIn("/opt/ausweg-eval/bin/ausweg smt", a)
            self.assertEqual([a[a.index(f) + 1] for f in ("--root", "--contract", "--loop",
                                                          "--solver-timeout-assertion", "--solver-timeout-branching")],
                             [".", "VProof", "2", f"{self.limits['query_seconds']}s",
                              f"{self.limits['branch_query_ms']}ms"])
        bw = b["solvers"]["bitwuzla"]
        real = os.path.realpath(self.p("frozen", "bitwuzla"))
        self.assertEqual(bw["binary"], {"path": real, "sha256": files.sha256(real)})
        self.assertEqual((bw["arguments"], bw["run"]["executables_used"][real]), (["--produce-models"], 3))
        self.assertEqual(bw["solver_runs"], dict.fromkeys(self.CHECKS, 1))

    def test_verdicts_are_read_as_ausweg_reads_them_and_disagreements_flagged(self):
        self.plan({"yices-smt2": {"check_c": [1, 0]},
                   "bitwuzla": {"check_a": [1, 0], "check_b": [2, 0]},
                   "cvc5": {"check_a": [0, 1], "check_b": [4, 0], "check_c": [5, 0]}})
        b = self.baselines()
        self.assertEqual({n: s["checks"] for n, s in b["solvers"].items()}, {
            "yices": {"check_a": "proved", "check_b": "proved", "check_c": "counterexample"},
            "bitwuzla": {"check_a": "counterexample", "check_b": "timeout", "check_c": "proved"},
            "cvc5-int": {"check_a": "incomplete", "check_b": "vacuous", "check_c": "error"}})
        self.assertEqual(b["disagreements"], [
            {"check": "check_a", "solver": "bitwuzla", "by_ausweg_smt": "proved", "by_solver": "counterexample"},
            {"check": "check_c", "solver": "bitwuzla", "by_ausweg_smt": "counterexample", "by_solver": "proved"}])

    def test_a_solver_stops_at_its_own_budget_and_the_next_one_gets_its_own(self):
        self.plan({"bitwuzla": {"sleep": 30}})
        b = self.baselines(solver_seconds=runner.WRAPPER_RESERVE + 3)
        bw = b["solvers"]["bitwuzla"]
        self.assertEqual(bw["checks"], dict.fromkeys(self.CHECKS, "unfinished"))
        self.assertLess(bw["run"]["seconds"], runner.WRAPPER_RESERVE + 3)
        self.assertEqual(bw["wrapper_checks"][0]["left_running_and_stopped"][0], "halmos")
        self.assertEqual(bw["run"]["still_running_after_stop"], [])
        self.assertEqual(b["solvers"]["cvc5-int"]["checks"], dict.fromkeys(self.CHECKS, "proved"))

    def test_each_check_stops_at_the_check_cap(self):
        self.plan({"bitwuzla": {"sleep": 30}})
        b = self.baselines(check_seconds=1)
        bw = b["solvers"]["bitwuzla"]
        self.assertEqual(bw["checks"], dict.fromkeys(self.CHECKS, "unfinished"))
        self.assertEqual([r["limit_seconds"] for r in bw["wrapper_checks"]], [1, 1, 1])
        self.assertLess(bw["run"]["seconds"], 10)

    def test_no_baseline_without_auswegs_arguments_to_run_again(self):
        self.assertIn("not_run", self.baselines(args=None))
        b = self.baselines(args=["--root", ".", "--contract", "VProof", "--solver", "yices"])
        self.assertEqual([("not_run" in s) for s in b["solvers"].values()], [True, True, True])
        self.assertFalse(os.path.exists(self.p("argv.jsonl")), "Halmos never ran")

    def test_the_smoke_test_can_run_a_subset_of_the_solvers_and_checks(self):
        b = self.baselines(hooks={"baseline_solvers": ["yices"], "baseline_checks": ["check_b"]})
        self.assertEqual([n for n, s in b["solvers"].items() if "not_run" not in s], ["yices"])
        self.assertEqual(b["solvers"]["yices"]["checks"], {"check_b": "proved"})
        self.assertEqual([a[a.index("--match-test") + 1] for a in self.argv()], ["^check_b\\("])


class BaselineVerdictsAreAusweg(unittest.TestCase):
    """A baseline's verdicts must mean what ausweg's mean."""

    def test_halmos_results_read_by_auswegs_rule(self):
        # The results of prove.rs's own tests of parse_results, then the edges
        # of its types: a count must be a JSON integer, an exit code too.
        cases = [({"exitcode": 1, "num_bounded_loops": 0}, "counterexample"),
                 ({"exitcode": 0, "num_bounded_loops": 0}, "proved"),
                 ({"exitcode": 2}, "timeout"),
                 ({"exitcode": 0, "num_bounded_loops": 1}, "incomplete"),
                 ({"exitcode": 0, "num_paths": [1, 1, 0]}, "incomplete"),
                 ({"exitcode": 0, "num_bounded_loops": "two"}, "incomplete"),
                 ({"exitcode": 1, "num_bounded_loops": 3}, "counterexample"),
                 ({"exitcode": 4, "num_bounded_loops": 0}, "vacuous"),
                 ({"exitcode": 0, "num_bounded_loops": None}, "incomplete"),
                 ({"exitcode": 0, "num_bounded_loops": False}, "incomplete"),
                 ({"exitcode": 0, "num_bounded_loops": 0.0}, "incomplete"),
                 ({"exitcode": 0, "num_bounded_loops": -1}, "incomplete"),
                 ({"exitcode": 3}, "error"), ({"exitcode": 5}, "error"), ({"exitcode": 124}, "error"),
                 ({}, "error"), ({"exitcode": False, "num_bounded_loops": 0}, "error"),
                 ({"exitcode": 0.0, "num_bounded_loops": 0}, "error")]
        self.assertEqual([runner.halmos_class(e) for e, _ in cases], [c for _, c in cases])

    def test_a_check_with_no_finished_result_is_never_proved(self):
        def rec(check, outcome, codes=(0,), bounded=(0,)):
            return {"check": check, "outcome": outcome, "halmos_exitcodes": list(codes),
                    "num_bounded_loops": list(bounded)}
        records = [rec("a", "unfinished: stopped at its limit"), rec("b", "not started: the target's budget was spent"),
                   rec("c", "Halmos wrote no result"), rec("d", "completed", (0, 0), (0, 0)), rec("e", "completed")]
        asked = ["a", "b", "c", "d", "e", "f"]
        self.assertEqual(runner.baseline_classes(records, asked, stopped=False),
                         {"a": "unfinished", "b": "unfinished", "c": "error", "d": "error", "e": "proved", "f": "error"})
        self.assertEqual(runner.baseline_classes(records[:1], ["a", "f"], stopped=True),
                         {"a": "unfinished", "f": "unfinished"})

    def test_the_solver_command_is_replaced_only_when_unambiguous(self):
        args = ["--root", ".", "--solver-command", "a smt", "--solver-timeout-assertion", "65s", "--loop", "2"]
        self.assertEqual(runner.with_solver(args, "b x", 60),
                         ["--root", ".", "--solver-command", "b x", "--solver-timeout-assertion", "60s", "--loop", "2"])
        self.assertEqual(runner.with_solver(["--solver-command", "a"], "b", 5),
                         ["--solver-command", "b", "--solver-timeout-assertion", "5s"])
        for bad in (["--root", "."], ["--solver-command"], ["--solver-command", "a", "--solver-command", "c"],
                    ["--solver-command", "a", "--solver", "z3"], ["--solver-command=a"],
                    ["--solver-command", "--loop", "2"], ["--solver-command", "a", "--solver-timeout-assertion"],
                    ["--solver-command", "a", "--solver-timeout-assertion=65s"],
                    ["--solver-command", "a", "--solver-timeout-assertion", "1s", "--solver-timeout-assertion", "2s"]):
            self.assertIsNone(runner.with_solver(bad, "b", 60), bad)

    def test_a_solver_must_be_the_binary_halmos_runs_with_halmos_arguments(self):
        cfg = {"tools": {"bitwuzla": {"bin": "/x/solvers/bitwuzla", "sha256": "ab" * 32}},
               "baselines": {"solvers": [{"name": "bitwuzla", "tool": "bitwuzla", "arguments": ["--produce-models"]}]}}
        halmos = {"name": "bitwuzla-0.8.1", "binary": "bitwuzla", "arguments": ["--produce-models"]}
        self.assertEqual(runner.solver_problems(cfg, {"bitwuzla": halmos}), [])
        for table in ({"bitwuzla": dict(halmos, arguments=[])}, {"bitwuzla": dict(halmos, binary="bitwuzla-abs")},
                      {}, None):
            self.assertEqual(len(runner.solver_problems(cfg, table)), 1, table)
        self.assertEqual(runner.pin_problems(cfg, {"bitwuzla": {"sha256": "ab" * 32}}), [])
        self.assertEqual(len(runner.pin_problems(cfg, {"bitwuzla": {"sha256": "cd" * 32}})), 1)
        self.assertEqual(len(runner.pin_problems(cfg, {})), 1)


class TheRunnerReadsWhatToolsWrote(Tmp):
    """The files ausweg and forge write, read where the runner reads them."""

    def setUp(self):
        super().setUp()
        write(self.p("work", "test", "generated", "V.proof.t.sol"),
              "contract VProof {\n  function check_a() public {}\n  function check_b(uint x) public {}\n}\n")

    def test_the_asked_checks_are_the_proof_files(self):
        self.assertEqual(runner.asked_checks(self.p("work"), None), ["check_a", "check_b"])
        self.assertEqual(runner.asked_checks(self.p("work"), ["check_b"]), ["check_b"])

    def test_the_per_check_wrapper_finds_the_same_checks(self):
        path, names = halmos_per_check.proof_checks(self.p("work"), "VProof")
        self.assertEqual((path, names), (self.p("work", "test", "generated", "V.proof.t.sol"), ["check_a", "check_b"]))

    def test_the_mutation_selection_reads_forges_asts(self):
        ast = {"absolutePath": "src/V.sol", "nodeType": "SourceUnit"}
        write(self.p("work", "out", "V.sol", "V.json"), json.dumps({"ast": ast}))
        write(self.p("work", "out", "build-info", "x.json"), "[1]")
        self.assertEqual(mutate._asts(self.p("work")), {"src/V.sol": ast})


class TheRunnerFindsTheTargetsArtifact(Tmp):
    """Patch 20: the first launch read every ABI from out/, so a project with
    another output directory (Noya's artifactsFoundry) or a contract named
    unlike its file (Staker.sol holding LV2SPStakerStrategy) raised
    FileNotFoundError and ended the whole shard."""

    def setUp(self):
        super().setUp()
        write(self.p("proj", "src", "V.sol"), "contract V {}\n")
        self.proved = []

    def fake_run(self, config):
        test = self

        class FakeRun:
            forge = "forge"
            out = test.p("run")
            cfg = {"limits": {"target_seconds": 600, "replay_seconds": 60}}

            def cmd(self, argv, cwd, deadline, logdir, tag, label=""):
                os.makedirs(logdir, exist_ok=True)
                if config is None:
                    return {"status": "exited", "returncode": 1}
                with open(os.path.join(logdir, f"{tag}.stdout"), "w") as f:
                    f.write(json.dumps(config))
                return {"status": "exited", "returncode": 0}
        return FakeRun()

    def target(self, run, artifact=None):
        def built(run_, work, deadline, logdir, tag):
            if artifact:
                write(os.path.join(work, artifact), json.dumps({"abi": []}))
            return True

        def prove(*a, **k):
            self.proved.append(True)
            raise RuntimeError("the proof ran")
        t = {"id": "v", "contract": "src/V.sol", "project": self.p("proj")}
        with mock.patch.object(runner, "build", built), mock.patch.object(runner, "prove", prove):
            return runner.run_target(run, t, mutate.tree_hash(self.p("proj")))

    def test_the_output_directory_comes_from_forge_config(self):
        run = self.fake_run({"out": "artifactsFoundry"})
        self.assertEqual(runner.forge_out(run, self.tmp, time.monotonic() + 60, self.p("logs")), "artifactsFoundry")
        self.assertEqual(runner.forge_out(self.fake_run(None), self.tmp, time.monotonic() + 60, self.p("logs")), "out")

    def test_a_configured_output_directory_reaches_the_proof(self):
        with self.assertRaisesRegex(RuntimeError, "the proof ran"):
            self.target(self.fake_run({"out": "artifactsFoundry"}), "artifactsFoundry/V.sol/V.json")
        self.assertEqual(self.proved, [True])

    def test_a_missing_artifact_is_a_result_not_a_crash(self):
        r = self.target(self.fake_run({"out": "out"}), "out/V.sol/OtherName.json")
        self.assertEqual(r["class"], "other inconclusive")
        self.assertIn("no out/V.sol/V.json", r["why"])
        self.assertEqual(self.proved, [])
        self.assertIn("archive", r)


class ResumeAndShard(Tmp):
    def setUp(self):
        super().setUp()
        write(self.p("config.toml"), '[runner]\nallow_version_mismatch = false\n')
        write(self.p("proj", "src", "V.sol"), "contract V {}\n")
        self.targets()
        self.ran = []
        self.tools = {name: {"path": f"/opt/ausweg-eval/bin/{name}", "sha256": "ab" * 32, "reported": None}
                      for name in runner.TOOLS}

    def targets(self, contract="src/V.sol"):
        write(self.p("targets.toml"), "".join(
            f'[[target]]\nid = "t{i}"\nproject = "{self.p("proj")}"\ncontract = "{contract}"\n\n' for i in range(5)))

    def fake_target(self, run, t, project_hash):
        self.ran.append(t["id"])
        if t["id"] == getattr(self, "crash_on", None):
            os.makedirs(os.path.join(run.out, t["id"]), exist_ok=True)
            raise KeyboardInterrupt
        if t["id"] == getattr(self, "raise_on", None):
            raise FileNotFoundError("out/V.sol/V.json")
        if t["id"] == getattr(self, "disagree_on", None):
            d = {"check": "check_x", "solver": "bitwuzla", "by_ausweg_smt": "proved", "by_solver": "counterexample"}
            solver = {"checks": {"check_x": "counterexample"}, "counts": {"counterexample": 1}, "run": {"seconds": 1}}
            return {"id": t["id"], "class": "proved", "baselines": {"solvers": {"bitwuzla": solver},
                                                                     "disagreements": [d]}}
        return {"id": t["id"], "class": "proved", "baselines": {"not_run": "ausweg does not support the target"}}

    def main(self, *extra, out="out"):
        argv = ["--config", self.p("config.toml"), "--targets", self.p("targets.toml"), "--out", self.p(out), *extra]
        with mock.patch.object(runner, "Run", lambda cfg, out: mock.Mock(out=out, base_env={})), \
                mock.patch.object(runner, "tool_versions", lambda run: (self.tools, [])), \
                mock.patch.object(runner, "run_target", self.fake_target):
            runner.main(argv)

    def test_a_shard_is_every_nth_target(self):
        targets = files.read_toml(self.p("targets.toml"))["target"]
        self.assertEqual([t["id"] for t in runner.shard_of(targets, "2/3")], ["t1", "t4"])
        self.assertEqual(sum(len(runner.shard_of(targets, f"{k}/3")) for k in (1, 2, 3)), 5)

    def test_resume_skips_finished_targets_and_redoes_an_interrupted_one(self):
        self.crash_on = "t2"
        with self.assertRaises(KeyboardInterrupt):
            self.main()
        self.assertEqual(self.ran, ["t0", "t1", "t2"])
        self.assertFalse(os.path.exists(self.p("out", "t2", "result.json")))
        self.crash_on, self.ran = None, []
        self.main("--resume")
        self.assertEqual(self.ran, ["t2", "t3", "t4"])
        summary = files.read_json(self.p("out", "summary.json"))
        self.assertEqual(sorted(summary["targets"]), ["t0", "t1", "t2", "t3", "t4"])

    def test_a_runner_error_is_the_targets_result_and_the_shard_goes_on(self):
        self.raise_on = "t2"
        self.main()
        self.assertEqual(self.ran, ["t0", "t1", "t2", "t3", "t4"])
        r = files.read_json(self.p("out", "t2", "result.json"))
        self.assertEqual(r["class"], "runner error")
        self.assertIn("FileNotFoundError", r["error"])
        summary = files.read_json(self.p("out", "summary.json"))
        self.assertEqual(summary["targets"]["t2"]["class"], "runner error")

    def test_a_directory_with_a_run_needs_resume(self):
        self.main()
        with self.assertRaises(SystemExit):
            self.main()

    def test_resume_refuses_changed_settings(self):
        self.main()
        write(self.p("config.toml"), '[runner]\nallow_version_mismatch = true\n')
        with self.assertRaises(SystemExit):
            self.main("--resume")

    def test_resume_refuses_a_target_whose_sources_changed(self):
        self.main()
        write(self.p("proj", "src", "V.sol"), "contract V { uint x; }\n")
        with self.assertRaises(SystemExit) as e:
            self.main("--resume")
        self.assertIn("t0", str(e.exception))
        self.assertEqual(len(os.listdir(self.p("out", "manifests"))), 1)

    def test_resume_refuses_another_shard(self):
        self.main("--shard", "1/2")
        with self.assertRaises(SystemExit):
            self.main("--shard", "2/2", "--resume")

    def merge(self, *dirs):
        merge.main(["--targets", self.p("targets.toml"), "--out", self.p("merged"), *[self.p(d) for d in dirs]])

    def test_the_shards_merge_into_one_evaluation(self):
        self.main("--shard", "1/2", out="s1")
        self.main("--shard", "2/2", out="s2")
        self.merge("s1", "s2")
        summary = files.read_json(self.p("merged", "summary.json"))
        self.assertEqual(sorted(summary["targets"]), ["t0", "t1", "t2", "t3", "t4"])

    def test_the_summaries_list_every_disagreement_with_a_solver(self):
        self.disagree_on = "t3"
        self.main("--shard", "1/2", out="s1")
        self.main("--shard", "2/2", out="s2")
        self.merge("s1", "s2")
        merged = files.read_json(self.p("merged", "summary.json"))
        want = {"check": "check_x", "solver": "bitwuzla", "by_ausweg_smt": "proved", "by_solver": "counterexample"}
        self.assertEqual(merged["disagreements"], [dict(target="t3", **want)])
        shard = files.read_json(self.p("s2", "summary.json"))["targets"]
        self.assertEqual(shard["t3"]["baselines"]["disagreements"], [want])
        self.assertEqual(shard["t1"]["baselines"], {"not_run": "ausweg does not support the target"})

    def test_a_merge_refuses_another_targets_file(self):
        self.main("--shard", "1/2", out="s1")
        self.main("--shard", "2/2", out="s2")
        self.targets(contract="src/W.sol")
        with self.assertRaises(SystemExit):
            self.merge("s1", "s2")

    def test_a_merge_refuses_a_missing_shard_or_a_shard_with_other_settings(self):
        self.main("--shard", "1/2", out="s1")
        with self.assertRaises(SystemExit):
            self.merge("s1")
        write(self.p("config.toml"), '[runner]\nallow_version_mismatch = true\n')
        self.main("--shard", "2/2", out="s2")
        with self.assertRaises(SystemExit):
            self.merge("s1", "s2")

    def test_a_merge_refuses_binaries_that_differ_or_were_not_recorded(self):
        """Gambit reports no version, so shards that ran two different Gambit
        binaries passed the version check and merged. So did shards with no
        hash or no record of a tool, the first shard included."""
        tools = self.tools

        def shards(prefix, gambit):
            self.tools = {n: t for n, t in tools.items() if n != "gambit"}
            if gambit:
                self.tools["gambit"] = gambit
            self.main("--shard", "1/2", out=prefix + "1")
            self.main("--shard", "2/2", out=prefix + "2")
        shards("same", tools["gambit"])
        shards("other", dict(tools["gambit"], sha256="f96889c8" * 8))
        shards("unhashed", dict(tools["gambit"], sha256=None))
        shards("unrecorded", None)
        self.merge("same1", "same2")
        self.merge("other1", "other2")
        for pair in (("same1", "other2"), ("other1", "same2"), ("unhashed1", "unhashed2"),
                     ("unrecorded1", "unrecorded2"), ("unrecorded1", "same2"), ("same1", "unrecorded2")):
            with self.subTest(pair=pair):
                with self.assertRaises(SystemExit) as e:
                    self.merge(*pair)
                self.assertIn("gambit", str(e.exception))


if __name__ == "__main__":
    unittest.main(verbosity=2)
