"""Recheck this checkout in place, without modifying the recorded artifacts."""
from argparse import ArgumentParser
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
LOGS = ROOT / "evidence"
PROOFS = {"Core": "lean-check", "Monitor": "Monitor-check",
          "Projection": "Projection-check", "Width": "Width-check",
          "Budget": "Budget-check", "Interaction": "Interaction-check",
          "Separation": "Separation-check", "Cutoffs": "Cutoffs-check",
          "Moments": "Moments-check", "Levels": "Levels-check",
          "Traces": "Traces-check", "Colors": "Colors-check", "Periods": "Periods-check",
          "Past": "Past-check", "Sessions": "Sessions-check"}
CHECKS = {"check": "checks", **{n: n for n in (
    "plans", "witnesses", "threshold", "monitor", "copies", "learning",
    "learning-copies", "synthesis", "repetitions", "width", "budget_check",
    "interaction", "marginals", "factors", "rank_check", "scoreboard", "products", "chains",
    "horizon_check", "moment_check", "power_check", "amplify_check",
    "diagonal_check", "colors_check", "period_check", "positive_check",
    "sideinfo_check", "decision_check", "inverse_check",
    "locality_check", "saturation_check", "elicitation_check", "session_check",
    "border_check", "bigram_check", "support_check", "sampling_check",
    "async_check", "digit_check", "gated_check", "leak_check", "observable_check",
    "map_check", "map_spectrum_check", "ordered_check", "two_scale_compute")}}
TOOLCHAIN = "4.19.0"


def run(*args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, encoding="utf-8").strip()


def proofs():
    exe = os.environ.get("LEAN") or shutil.which("lean")
    if not exe:
        raise SystemExit("Set LEAN to a Lean 4.19.0 executable or run --python-only.")
    version = run(exe, "--version")
    if not re.search(r"\bversion " + re.escape(TOOLCHAIN) + r"\b", version):
        raise SystemExit(f"Expected Lean {TOOLCHAIN}, found {version}")
    print(version, flush=True)
    for stem, record in PROOFS.items():
        # Relative file names also work with Windows Lean under WSL.
        log = run(exe, stem + ".lean", cwd=ROOT / "lean")
        expected = (LOGS / (record + ".txt")).read_text("utf-8").strip()
        if log != expected or "sorryAx" in log or "warning:" in log:
            raise SystemExit(f"{stem}: unexpected Lean log\n{log}")
        print(f"{stem}: OK ({len(log.splitlines())} axiom reports)", flush=True)


def compare(stem, record):
    actual = json.loads(run(sys.executable, "-E", "-B", stem + ".py", cwd=ROOT / "checks"))
    expected = json.loads((LOGS / (record + ".json")).read_text("utf-8"))
    if actual != expected:
        raise SystemExit(f"{stem}: output differs from {record}.json")
    print(f"{stem}: OK", flush=True)


def check_links():
    pages = list(ROOT.glob("*.md")) + list((ROOT / "notes").glob("*.md")) + list((ROOT / "audit").glob("*.md"))
    pages.extend((ROOT / "audit" / "atlas").glob("*.md"))
    pages.extend((ROOT / "research").rglob("*.md"))
    pages.extend((ROOT / "papers" / "fdst").rglob("*.md"))
    for path in pages:
        for link in re.findall(r"\]\(([^)\s]+)\)", path.read_text("utf-8")):
            if link.startswith(("http://", "https://", "#")):
                continue
            local = (path.parent / link.split("#")[0]).resolve()
            if not local.is_relative_to(ROOT) or not local.exists():
                raise SystemExit(f"{path.name}: invalid local link {link}")
    print(f"Local links: OK ({len(pages)} documents)", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--lean-only", action="store_true", help="Check Lean and local links.")
    modes.add_argument("--python-only", action="store_true", help="Check Python and local links.")
    modes.add_argument("--mip-only", action="store_true", help="Run optional HiGHS audit.")
    modes.add_argument("--affine-only", action="store_true", help="Run optional islpy audit.")
    modes.add_argument("--counts-only", action="store_true", help="Run the optional count-query compiler audit.")
    args = parser.parse_args()
    check_links()
    if args.counts_only:
        compare("count_check", "count_check")
        compare("boolean_check", "boolean_check")
    elif args.affine_only:
        compare("affine_check", "affine_check")
    elif args.mip_only:
        compare("budget_mip", "budget_mip")
        compare("flip_mip", "flip_mip")
    else:
        if not args.python_only:
            proofs()
        if not args.lean_only:
            run(sys.executable, "-E", "-B", "independent/proof_metrics.py", "--check")
            print("Proof ledger and semantic index: OK", flush=True)
            print(run(sys.executable, "-E", "-B", "audit/atlas/build.py"), flush=True)
            papers = ROOT / "papers" / "fdst" / "2026-12-31_v003"
            run(sys.executable, "-E", "-B", str(papers / "examples.py"))
            print("FDST source inventories and finite examples: OK (no FDST Lean build here)", flush=True)
            for stem, record in CHECKS.items():
                compare(stem, record)
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
