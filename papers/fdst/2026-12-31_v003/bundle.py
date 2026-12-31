"""Build a review bundle or the standalone access package from an explicit inventory."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
ACCESS = ROOT / "research/physical-access"
PAPERS = ("F1-Relative-State", "F2-Semantic-Rank", "F3-Physical-Access")
DOCS = ("README.md", "COVERAGE.md", "citations.bib", "examples.py", "build.py", "replay.py",
        "proofs.json", "bundle.py", "proof-map.html", "proof-map.svg")
INTRO = """# Future-Defined State Theory · v003

GPT6.3-Astra and Li Quanxi · 31 December 2026 · preprints for independent review

GPT6.3-Astra is credited as the AI contributor.

[Open the papers and build instructions](papers/fdst/2026-12-31_v003/README.md) · [Explore the proof atlas](papers/fdst/2026-12-31_v003/proof-map.html)

Run `sha256sum -c SHA256SUMS` from this directory to check the bundle.
Use the Python standard library for the numerical illustrations. Lean proof replay
requires Lean 4.19.0 and Mathlib v4.19.0, which are external dependencies.

Code and Lean proofs use [MIT](LICENSES/MIT.txt). Documentation and check records
use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The manuscripts are preprints and have
not been peer reviewed. Their text has no additional license in this bundle.
"""


def pack(target, standalone):
    subprocess.run([sys.executable, "-B", str(ACCESS / "verify.py"), "--sources-only"], check=True)
    audit = json.loads((ACCESS / "audit.json").read_bytes())
    files = {ACCESS / key for key in ("verify.py", "audit.json", "lean-toolchain", "README.md", "LICENSE")}
    files.update(ACCESS / "lean" / (key + ".lean") for key in audit["modules"])
    base = ACCESS if standalone else ROOT
    parts = {}
    if not standalone:
        subprocess.run([sys.executable, "-B", str(HERE / "replay.py"), "--sources-only"], check=True)
        m = json.loads((HERE / "proofs.json").read_bytes())
        files.update(ROOT / name for name in m["modules"])
        files.update(HERE / name for name in DOCS)
        files.update(HERE / (name + suffix) for name in PAPERS for suffix in (".pdf", ".tex"))
        files.update(ROOT / key for key in ("lean-toolchain", "LICENSES/MIT.txt", "LICENSES/CC-BY-4.0.txt"))
        parts["README.md"] = INTRO.encode()
    for path in files:
        if not path.resolve().is_relative_to(base) or path.is_symlink():
            raise ValueError(path)
        name = path.relative_to(base).as_posix()
        if ".." in path.relative_to(base).parts:
            raise ValueError(path)
        raw = path.read_bytes()
        parts[name] = raw if path.suffix == ".pdf" else raw.replace(b"\r\n", b"\n")
    parts["SHA256SUMS"] = "".join(f"{sha256(parts[k]).hexdigest()}  {k}\n" for k in sorted(parts)).encode()
    prefix = "FDST-F3-Lean" if standalone else "FDST"
    stem = f"{prefix}-{HERE.name}"
    target.mkdir(parents=True, exist_ok=True)
    archive = target / (stem + ".zip")
    with ZipFile(archive, "x") as z:
        for key in sorted(parts):
            entry = ZipInfo(stem + "/" + key, (2026, 12, 31, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            z.writestr(entry, parts[key], compress_type=ZIP_DEFLATED, compresslevel=9)
    print(f"{sha256(archive.read_bytes()).hexdigest()}  {archive.name} ({len(parts)} files)")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--f3-only", action="store_true")
    args = p.parse_args()
    pack(args.out, args.f3_only)
