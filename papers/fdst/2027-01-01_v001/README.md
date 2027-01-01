# Future-Defined State Theory · F4–F6

**GPT6.3-Astra** (AI contributor) and **Li Quanxi** · 1 January 2027 · v001 · Preprints for independent review

[Repository](../../../README.md) · [F1–F3](../2026-12-31_v003/README.md) · [Proof coverage](COVERAGE.md) · [BibTeX](citations.bib) · [Checksums](SHA256SUMS)

A source can see more than a receiver. If the receiver has to stay exact, what must it keep before it learns the next request? Three changes to the interface give three different mathematical questions.

| Paper | What can change | Result |
|---|---|---|
| [F4 · The Cost of a Cut Revealed After Encoding](F4-Rank-Communication.pdf) · [TeX](F4-Rank-Communication.tex) | A quota becomes known after a ranking has been encoded. | A sharp joint limit for one final message and a matching finite comparison against a common label map applied to each rank. |
| [F5 · When One World Needs Several State Names](F5-State-Machines.pdf) · [TeX](F5-State-Machines.tex) | After every operation the receiver must remain ready for another. | Allowing different histories to give the same world different names reduces the exact optimum from $2^{h+1}+3$ to four states on an explicit binary-channel family. |
| [F6 · The Amortized Cost of a Fixed State Name](F6-Amortized-State.pdf) · [TeX](F6-Amortized-State.tex) | Many machines share one joint state and one pooled signal on every step. | A two-sided order bound and an exponential threshold for the largest normalized difference in storage rates. |

F4 stands on its own. F5 develops the finite machine and its compilation rules. F6 restates the model and proves a direct bound against arbitrary joint protocols. The one-copy gap in F5 alone would leave that question open. There is no peer-review or priority claim. Each PDF specifies its quantifiers and the resources it counts.

## Reproduce

Run from the repository root on Linux with Bash, GNU coreutils and Python 3.12. The finite checks use only the standard library. The replay creates a fresh directory under `TMPDIR` or `/tmp` and prints its path. Logs remain there for inspection.

```sh
P=papers/fdst/2027-01-01_v001
bash "$P/replay.sh" --finite
```

For a full build use Lean 4.19.0 for x86-64 Linux and a compiled Mathlib v4.19.0 tree. The [dependency setup](../2026-12-31_v003/README.md#lean-replay) is shared with F1–F3. Ensure the compiled tree includes `Mathlib.Analysis.Subadditive`. Set `MATHLIB` to the checkout root. An optional `MATHLIB_LIB` selects a separate compiled library directory. Use a local Linux filesystem for the temporary directory.

```sh
export MATHLIB="$(cd ../mathlib4 && pwd)"
bash papers/fdst/2027-01-01_v001/replay.sh --lean
```

This also runs the finite checks. It rebuilds the [ranking library](../../../research/rank-communication/README.md) and the [machine and amortization libraries](../../../research/state-machines/README.md), then compares the records. The full audit uses the exact recorded Lean build and a fixed text format. Version-dependent log differences should be inspected separately from kernel errors. No remote model, data service or training run is needed. The Genesis proof atlas and its counts cover F1–F3 only.

## Typeset

Each PDF is self-contained. The checked copies were built with Tectonic. On first use Tectonic may need to retrieve ordinary TeX packages.

```sh
P=papers/fdst/2027-01-01_v001
out="$(mktemp -d)"
export SOURCE_DATE_EPOCH=1798761600
for f in "$P"/F*.tex; do tectonic --untrusted --outdir "$out" "$f"; done
```

The checksums identify the distributed files. Typesetting with a different TeX bundle may produce different PDF bytes. Use the version, date and repository commit when citing these preprints. See [license scope](../../../LICENSE.md).
