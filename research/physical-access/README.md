# The Price of Reading Before the Address

**FDST F3 · standalone Lean proofs · v003**

An installer sees all groups. Later, each request starts with the same installed word and names one group. An adaptive sender can inspect the local header before choosing pages. A preplanned sender must choose the pages from the word and group number alone. The receiver observes only that word, the group number and the fixed-width reply. Correctness is exact on the full product of the finite input sets.

This directory is self-contained apart from the Lean toolchain, Mathlib and Python's standard library. Its 25 source modules include 203 named theorem or lemma reports. The original Lean module names and namespaces are retained so existing source digests remain comparable. No data files, services or application code are needed.

## Proof map

| Result | Primary declaration | Scope |
|---|---|---|
| Models and quantifiers | [Model83](lean/Model83.lean#L67), [Protocol83](lean/Protocol83.lean#L19) | The path is the set of all distinct pages touched along one realized branch. Coverage requires containment of the entire set. |
| Theorem 1 | [Local counting](lean/SumLower.lean) and [finite protocols](lean/Joint.lean) | The fixed-family rate for general minimax distributions is proved in the manuscript. |
| Lemma 2 | [Slice](lean/Slice.lean) | Specialized bounds suffice for the formal worst-case construction. The paper proves the general slicing lemma. |
| Theorem 3 | [E83.Limit.uniform_law](lean/Law83.lean#L44) | For fixed coverage strictly between zero and one, the relative error bound holds for all positive group counts simultaneously once path bound and reply width are large enough. |
| Theorem 4 | [E83.Budget.tradeoff](lean/Budget83.lean), [E83.Prefix.minimum_bits](lean/Prefix83.lean#L128) | Single address per group, arbitrary page values, no extra side channel. The aggregate page budget lies between one and two pages per group on average. The width hypothesis is essential. |

Theorem 4 uses its own finite assumptions. It does not follow by substituting finite values into Theorem 3.

## Rebuild

Use Linux, Python 3.12, Lean 4.19.0 and the Mathlib v4.19.0 release. Use the Lean and Lake from the same toolchain. The executable can be selected with `--lean` or `LEAN`. In a fresh environment with Git and the toolchain installed, prepare Mathlib once, outside this directory.

```sh
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git ../mathlib4
test "$(git -C ../mathlib4 rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b || exit 1
(cd ../mathlib4 && lake exe cache get)
```

Run these commands from the directory containing this README. For an existing build, substitute its path for `../mathlib4`.

```sh
python3 -B verify.py --sources-only
python3 -B verify.py --mathlib-dir ../mathlib4
```

The first command checks the file inventory, checksums, imports and expected declaration names. The second compiles every source in a new temporary directory, imports all 25 modules into one root and compares all 203 axiom reports to [audit.json](audit.json). The allowed standard axioms are `propext`, `Classical.choice` and `Quot.sound`. Use `--work DIR` to choose the temporary parent. The checker does not fetch dependencies or rewrite the ledger.

Keep this source tree isolated from other libraries exporting a top-level `Selector` module. The checker constructs its own search path. The only external Lean imports are from Mathlib.

## Attribution

GPT6.3-Astra and Li Quanxi, *The Price of Reading Before the Address*, Future-Defined State Theory F3, v003, 31 December 2026. Preprint, not peer reviewed. Methods, code and exposition were developed with substantial AI assistance. Proofs and code use the [MIT license](LICENSE). Documentation and audit records use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
