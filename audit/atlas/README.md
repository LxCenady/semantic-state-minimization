# FDST proof atlas

[Preview](../../papers/fdst/2026-12-31_v003/proof-map.svg) · [Offline explorer](../../papers/fdst/2026-12-31_v003/proof-map.html) · [Statement coverage](../../papers/fdst/2026-12-31_v003/COVERAGE.md)

Download the HTML file and open it in a browser. It contains the graph, the reading guide and the Lean statement excerpts. It loads no remote resources. In a checkout or review bundle the three PDFs and the selected Lean files are next to the map or linked by relative paths. Historical source links outside the bundle use the pinned repository revision.

The guide starts at the growth theorem of F1. Select any paper and statement, then choose one of its Lean entries. **References** follows direct uses in a declaration’s type and body. **Used by** reverses the direction. **Proof tree** shows immediate dominators within the displayed graph. For example, if a declaration is reachable along two independent routes, its tree parent can be farther upstream than either of its direct callers. Hover over a node to see its parent and select it to change the root. **Tiles** groups reachable declarations by source module. **Full index** includes the rest of both proof libraries. Search accepts qualified names such as `E83.Prefix.minimum_bits`.

## Counting rules

| Entry set | Selected entries | Reachable named declarations | Of which theorems or lemmas | Files with a reachable declaration | Files compiled |
|---|---:|---:|---:|---:|---:|
| F1 | 17 | 153 | 97 | 18 | 22 |
| F2 | 13 | 239 | 155 | 18 | 18 |
| F3 | 9 | 150 | 93 | 17 | 18 |
| Union | 39 | 473 | 304 | 43 | 44 |

An entry reaches itself. F1 and F2 share 69 reachable declarations. The import closure also includes files whose named declarations have no path in the displayed graph. A declaration can be shared by many results. These counts measure neither the number of independent results nor a percentage of the papers verified.

The index contains 3,679 named declarations in 284 source files and 21,415 direct references. The historical tree contributes 3,358 declarations from 259 files and the physical-access library contributes 321 from 25. The two roots are checked separately. In particular, their different `Selector.lean` files are identified by their paths.

The kernel exporter reads direct constant references in compiled declarations and restricts the edges to pairs of indexed names. The atlas leaves out Mathlib, generated helpers and paths that pass only through unindexed helpers. Dominance is computed on this restricted graph. The corresponding statement need not be mathematically necessary in another proof. The section labels are editorial, and claims proved only on paper have no artificial root.

## Reproduction

From the repository root, check the stored graph and regenerate the views in memory with Python 3.12.

```sh
python3 -B audit/atlas/build.py
```

To reproduce the two graph exports, use Lean 4.19.0 and a compiled Mathlib v4.19.0 tree as described in the [series guide](../../papers/fdst/2026-12-31_v003/README.md#lean-replay).

```sh
python3 -B research/relative-growth/recheck.py --mathlib-dir "$MATHLIB"
python3 -B audit/atlas/export_access.py --mathlib-dir "$MATHLIB"
```

Both checks run the existing `independent/build_tree.py` exporter in fresh directories. The first compares the combined root and graph digests with the historical ledger. The second compares all named direct references with `access.json` and theorem axiom reports with the independent F3 ledger. `build.py` also checks the 39 entry locations, reported axioms, resolved imports and graph acyclicity. For an intentional update, pass `--write` to the F3 exporter to refresh its ledger or to the atlas builder to regenerate both visual files.

The explorer has a separate check under **How to read the map**. It removes each reachable vertex in turn and verifies that the disconnected vertices match the proposed dominator subtree. This exercises 2,359 deletions across the 39 selected roots. The mathematical checks remain the Lean replays.

## Design references

The distinction between compiled references and immediate dominators follows Miroslav Lžičař’s [Riemann Proof Map](https://github.com/mireklzicar/riemann-proof-map). The [Riemann proof treemap](https://pengowray.github.io/riemann-zeta-proof-visualizer/) illustrates module grouping. This atlas uses its own implementation and assigns one tile to each indexed FDST declaration.
