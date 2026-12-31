"""Build the three FDST preprints with pdfLaTeX, using no nonstandard search paths."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PAPERS = ("F1-Relative-State", "F2-Semantic-Rank", "F3-Physical-Access")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="Output directory for the new PDFs")
    args = parser.parse_args()
    exe = shutil.which("pdflatex")
    if not exe:
        raise SystemExit("pdfLaTeX is required. See README.md.")
    target = args.out.resolve()
    if target == HERE:
        raise SystemExit("Choose a build directory separate from the archived PDFs.")
    target.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env.pop("TEXINPUTS", None)
    env.setdefault("SOURCE_DATE_EPOCH", "1798675200")
    env.setdefault("FORCE_SOURCE_DATE", "1")
    with tempfile.TemporaryDirectory(prefix="fdst-tex-") as tmp:
        for key in PAPERS:
            cwd = Path(tmp) / key
            cwd.mkdir()
            shutil.copyfile(HERE / (key + ".tex"), cwd / "main.tex")
            for _ in range(2):
                run = subprocess.run([exe, "-no-shell-escape", "-interaction=nonstopmode",
                                      "-halt-on-error", "-file-line-error", "main.tex"],
                                     cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if run.returncode:
                    raise SystemExit(key + "\n" + run.stdout.decode(errors="replace")[-1800:])
            log = (cwd / "main.log").read_text(encoding="utf8", errors="replace")
            problems = re.findall(r"^.*(?:Overfull|Missing character:|undefined references|multiply defined|undefined citations|Rerun to get cross-references right).*$", log, re.M)
            if problems:
                raise SystemExit(key + "\n" + "\n".join(problems))
            shutil.copyfile(cwd / "main.pdf", target / (key + ".pdf"))
            print(key, re.search(r"Output written on .*?\((\d+) pages?", log, re.S).group(1), "pages", flush=True)


if __name__ == "__main__":
    main()
