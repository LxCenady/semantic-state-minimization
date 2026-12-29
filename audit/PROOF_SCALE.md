# Lean 规模与语义地图

[中文图册](generated/theory-atlas-zh.pdf) · [逐项核对](PAPER_COVERAGE.md) · [论文 v001](../papers/2026-12-28_v001_paper.pdf) · [构建日志](generated/unified-build.log) · [统一根文件](generated/ProofTree.lean) · [逐文件行数](generated/lean_modules.csv) · [语义索引](generated/semantic_index.json) · [结果依赖图](generated/semantic_map.dot)

本页保留论文 v001 对应的 252 模块统计。[相对迁移扩展](../research/relative-growth/README.md)另加入 7 模块、865 行、83 项声明和 56 条定理或引理。[联合核验](../research/relative-growth/verification.json)共 259 模块、32,195 行、3,358 项声明和 2,076 条定理或引理。新增结果不计入 v001 的 15 项结论。

## 先读数字

统一构建包含 **252 个 Lean 模块、31,330 行源文件、26,203 行有效代码、2,020 条显式定理**。从 v001 的 15 项编号结果选定 86 个入口，穿过 Lean 生成的中间声明后，合并得到 **1,008 条不同定理**，总计 1,738 个具名声明。每个入口都列在本页后半。入口由人根据命题、定义和量词选定，依赖由编译结果计算。数量不代表阅读难度、原创程度或全文证明百分比。

| 范围 | 模块 | 总行 | 代码行 | 纯注释行 | 空行 | 具名声明 | 定理 |
|---|---:|---:|---:|---:|---:|---:|---:|
| `lean/` | 15 | 2,108 | 1,772 | 82 | 254 | 220 | 124 |
| `independent/` | 6 | 643 | 514 | 50 | 79 | 62 | 35 |
| `advanced/` | 231 | 28,579 | 23,917 | 971 | 3,691 | 2,993 | 1,861 |
| 全部证明模块 | 252 | 31,330 | 26,203 | 1,103 | 4,024 | 3,275 | 2,020 |
| v001 入口所及 | 150 | 17,402 | 14,540 | 623 | 2,239 | 1,738 | 1,008 |

按声明类别，全库有 2,020 条定理、1,070 项定义、119 项缩写、50 个结构和 16 个归纳类型。

文件行数统计为所及模块的完整行数，包含这些文件中的其他内容。具名声明、定理和依赖数只计实际可达节点。两行互有包含，不能相加。具名声明采用根文件清单中的顶层 theorem、lemma、def、abbrev、structure 和 inductive。实例声明和自动生成的构造器等不单列为具名声明，依赖追踪仍经过其可达部分。代码行包括导入、定义、命题、证明及命令，含行末注释的代码算一行。纯注释剔除行注释和可嵌套的块注释。全部证明文件含 654 行 `#print axioms`，去掉这些报告指令还剩 25,549 行。生成的统一根文件另有 3,550 行，独立有序编号回放器另有 50 行，二者均不计入证明规模。Mathlib、工具链、实验代码和数据也不计入。

如果要和目录里的全部 Lean 文件对账，计入单独回放器后共 253 个文件、31,380 行。再计入生成的统一根文件后，共 254 个文件、34,930 行。表中的证明规模始终使用第一种口径，只计导入的证明模块。

模块间有 294 条直接导入关系。具名声明之间有 19,742 条直接引用。[内核图](generated/kernel_graph.json)导出 12,139 个项目常量，其中 5,120 个由显式声明可达，形成 28,497 条项目内直接依赖。另 7,019 个含编译特化等辅助常量，不作为已审计定理计数。对可达常量检查传递公理，只接受 `propext`、`Classical.choice`、`Quot.sound` 的子集。命题自身的假设需另读，尤其是 C15。

按使用范围去重，1,008 条可由论文入口追到，另 587 条只在所选扩展入口的依赖中出现，余下 425 条没有被这些入口触达。最后一组中有 303 条来自 30 个未被这些入口触达的模块，如增加选择符的布尔编码和更早的分块复用研究。其他定理与已用证明位于同一模块。它们均参加统一构建，不能由分组推断其研究价值。

独立的[复算程序](../independent/recount.py)采用独立的行数统计方法，并沿依赖图传播标签直到稳定。[交叉核对记录](generated/ledger-crosscheck.json)包含两两共享数量与具体证明路径的核验范围。

## 论文主线

四个问题可以共用一种解释。给两段历史接上同样的输入，若未来一次合法读取能把它们区分，系统就必须保留足够信息。允许误差或多个正确答案时，还要检查一组历史是否有共同可接受的答案。这解释了图册第一页的分组。具体证明可以分别构造机器，因而不会都从引理 1 引用代码。

| 问题或结果 | 入口数 | 所及模块 | 所及具名声明 | 所及定理 |
|---|---:|---:|---:|---:|
| **未来能否区分两段历史** | 4 | 2 | 18 | **9** |
| L1 · 何时可以共用状态 | 4 | 2 | 18 | 9 |
| **原文被丢弃后，公开计数还缺什么** | 35 | 93 | 969 | **586** |
| L4 · 循环和公共后缀的线性证书 | 3 | 6 | 53 | 28 |
| T2 · 短片段计数与两种存储尺度 | 8 | 45 | 397 | 235 |
| E3 · 五种计数的十状态实例 | 7 | 43 | 351 | 212 |
| P5 · 最大值、任选赢家与全部赢家 | 8 | 56 | 518 | 317 |
| T6 · 原文丢弃后重新选择词表 | 9 | 43 | 474 | 277 |
| **允许误差后，精度怎样改变内存** | 26 | 39 | 468 | **273** |
| T7 · 投影写入与最小缓冲 | 8 | 4 | 45 | 30 |
| T8 · 独立地址的联合代价 | 4 | 8 | 89 | 46 |
| T9 · 公共衰减与可达状态 | 6 | 9 | 98 | 57 |
| P10 · 一次快照与持续更新的差距 | 3 | 17 | 136 | 79 |
| T11 · 有限未来试验与精度 | 5 | 10 | 160 | 90 |
| **限制更新规则会付出什么代价** | 21 | 21 | 290 | **145** |
| T12 · 同一张表的两种状态指数 | 8 | 9 | 79 | 47 |
| E13 · 自适应与固定计数器的分离 | 7 | 12 | 115 | 69 |
| P14 · 三计数器与有理根判定的互化 | 4 | 15 | 210 | 92 |
| C15 · 不可判定性推论（有前提） | 2 | 14 | 170 | 71 |

同一条定理可供不同结论使用，所以各行不能直接相加。T 指定理，L 指引理，P 指命题，E 指例子，C 指推论。P14 证明两个判定问题之间的有效互化。C15 在给出有理数域上对应问题不可判定的前提后推出结论。前提仍在定理签名中。

## 从哪里用到了哪里

每条路径都从被用到的声明走向使用它的声明。箭头代表内核收集的类型或证明项中的实际依赖。同一组入口之间只给一条最短路径。某项结果的辅助计算被调用，不表示另一项结果依赖了它的全部证明。

- **L4 → E3**　[`SSM.Certificates.certificate_space`](../advanced/Certificates.lean#L97) → [`SSM.TwoScale.realizable`](../advanced/TwoScaleSlow.lean#L59) → [`SSM.TwoScale.slow`](../advanced/TwoScaleSlow.lean#L71) → [`SSM.TwoScale.sandwich`](../advanced/TwoScaleOptimal.lean#L36) → [`SSM.TwoScale.optimal`](../advanced/TwoScaleOptimal.lean#L63) → [`SSM.FiveRewards.example_bits`](../advanced/FiveRewardsBits.lean#L126)
- **L4 → P5**　[`SSM.Certificates.normalize`](../advanced/Certificates.lean#L188) → [`SSM.Exposed.System.actions_of_slow`](../advanced/ExposedTasks.lean#L46) → [`SSM.Exposed.System.exposed_actions`](../advanced/ExposedActions.lean#L14) → [`SSM.Exposed.System.proposition5`](../advanced/ExposedActions.lean#L17)
- **L4 → T2**　[`SSM.Certificates.normalize`](../advanced/Certificates.lean#L188) → [`SSM.TwoScale.theorem_two`](../advanced/TwoScaleOptimal.lean#L74)
- **P14 → C15**　[`SSM.Effective.dense_reduction`](../advanced/DenseTables.lean#L149) → [`SSM.Effective.dense_corollary15`](../advanced/DenseTables.lean#L152)
- **T12 → E13**　[`SSM.Example13.all_fixed_lower`](../advanced/Example13.lean#L86) → [`SSM.TableBits.fixed`](../advanced/TableBits.lean#L96)
- **T2 → E3**　[`SSM.TwoScale.least`](../advanced/TwoScaleRead.lean#L70) → [`SSM.FiveRewards.example_bits`](../advanced/FiveRewardsBits.lean#L126)
- **T2 → P5**　[`SSM.TwoScale.Compute.all_sizes`](../advanced/TwoScaleCompute.lean#L66) → [`SSM.Exposed.System.projected_computation`](../advanced/ExposedCompute.lean#L53)

### 定理 2 的两向路径

- [`SSM.Window.window_read`](../advanced/WindowResidue.lean#L57) → [`SSM.TwoScale.correct_slots`](../advanced/TwoScaleMachine.lean#L76)
- [`SSM.TwoScale.observation_space`](../advanced/TwoScaleHistogram.lean#L58) → [`SSM.TwoScale.correct_slots`](../advanced/TwoScaleMachine.lean#L76)
- [`SSM.TwoScale.correct_slots`](../advanced/TwoScaleMachine.lean#L76) → [`SSM.TwoScale.upper_at`](../advanced/TwoScaleUpper.lean#L37) → [`SSM.TwoScale.upper`](../advanced/TwoScaleUpper.lean#L52)
- [`SSM.TwoScale.upper`](../advanced/TwoScaleUpper.lean#L52) → [`SSM.TwoScale.sandwich`](../advanced/TwoScaleOptimal.lean#L36)
- [`SSM.Certificates.certificate_space`](../advanced/Certificates.lean#L97) → [`SSM.TwoScale.realizable`](../advanced/TwoScaleSlow.lean#L59) → [`SSM.TwoScale.slow`](../advanced/TwoScaleSlow.lean#L71)
- [`SSM.TwoScale.detour`](../advanced/TwoScaleDetour.lean#L79) → [`SSM.TwoScale.same_gain`](../advanced/TwoScaleSlow.lean#L14) → [`SSM.TwoScale.block_gain`](../advanced/TwoScaleSlow.lean#L28) → [`SSM.TwoScale.edge_gain`](../advanced/TwoScaleSlow.lean#L44) → [`SSM.TwoScale.realizable`](../advanced/TwoScaleSlow.lean#L59) → [`SSM.TwoScale.slow`](../advanced/TwoScaleSlow.lean#L71)
- [`SSM.TwoScale.slow`](../advanced/TwoScaleSlow.lean#L71) → [`SSM.TwoScale.sandwich`](../advanced/TwoScaleOptimal.lean#L36)
- [`SSM.TwoScale.grids`](../advanced/TwoScaleGrid.lean#L100) → [`SSM.TwoScale.sandwich`](../advanced/TwoScaleOptimal.lean#L36)
- [`SSM.TwoScale.packed_cost`](../advanced/TwoScaleOptimal.lean#L15) → [`SSM.TwoScale.sandwich`](../advanced/TwoScaleOptimal.lean#L36)
- [`SSM.TwoScale.sandwich`](../advanced/TwoScaleOptimal.lean#L36) → [`SSM.TwoScale.optimal`](../advanced/TwoScaleOptimal.lean#L63)
- [`SSM.TwoScale.optimal`](../advanced/TwoScaleOptimal.lean#L63) → [`SSM.FiveRewards.example_bits`](../advanced/FiveRewardsBits.lean#L126)
- [`SSM.TwoScale.slow`](../advanced/TwoScaleSlow.lean#L71) → [`SSM.Exposed.System.exposed_actions`](../advanced/ExposedActions.lean#L14) → [`SSM.Exposed.System.proposition5`](../advanced/ExposedActions.lean#L17)

## 可核对的入口

下列入口同时涵盖主陈述、定义桥梁和相应数值实例。每条都指向仓库中相应的 Lean 源文件和行。

### L1　何时可以共用状态

[`SSM.ClosedCovers.lemma1_closed_covers`](../independent/ClosedCovers.lean#L115) · [`SSM.ClosedCovers.same_label_after_update`](../independent/ClosedCovers.lean#L124) · [`SSM.ClosedCovers.common_answer`](../independent/Continuations.lean#L27) · [`SSM.ClosedCovers.pairwise_insufficient`](../independent/Continuations.lean#L41)

### T2　短片段计数与两种存储尺度

[`SSM.TwoScale.theorem_two`](../advanced/TwoScaleOptimal.lean#L74) · [`SSM.TwoScale.optimal`](../advanced/TwoScaleOptimal.lean#L63) · [`SSM.TwoScale.least`](../advanced/TwoScaleRead.lean#L70) · [`SSM.TwoScale.blind_read`](../advanced/TwoScaleRead.lean#L24) · [`SSM.TwoScale.Compute.Program.evaluate_eq`](../advanced/TwoScaleComputeProgram.lean#L120) · [`SSM.TwoScale.Compute.Program.program_sizes`](../advanced/TwoScaleComputeProgramBounds.lean#L82) · [`SSM.TwoScale.Compute.compute`](../advanced/TwoScaleCompute.lean#L91) · [`SSM.TwoScale.Compute.all_sizes`](../advanced/TwoScaleCompute.lean#L66)

### E3　五种计数的十状态实例

[`SSM.FiveRewards.example_three`](../advanced/FiveRewardsCycles.lean#L124) · [`SSM.FiveRewards.cardinality`](../advanced/FiveRewards.lean#L43) · [`SSM.FiveRewards.reward_meaning`](../advanced/FiveRewardsMeaning.lean#L163) · [`SSM.FiveRewards.supplied`](../advanced/FiveRewardsBits.lean#L36) · [`SSM.FiveRewards.least_bits`](../advanced/FiveRewardsBits.lean#L118) · [`SSM.FiveRewards.example_bits`](../advanced/FiveRewardsBits.lean#L126) · [`SSM.FiveRewards.bit_error`](../advanced/FiveRewardsBits.lean#L85)

### L4　循环和公共后缀的线性证书

[`SSM.Certificates.normalize`](../advanced/Certificates.lean#L188) · [`SSM.Certificates.certificate_space`](../advanced/Certificates.lean#L97) · [`SSM.VectorDefect.bounded_iff_annihilates`](../advanced/VectorDefect.lean#L93)

### P5　最大值、任选赢家与全部赢家

[`SSM.Exposed.System.proposition5`](../advanced/ExposedActions.lean#L17) · [`SSM.Exposed.System.equivalent_linear`](../advanced/ExposedTests.lean#L12) · [`SSM.Exposed.System.exposed_linear`](../advanced/ExposedTests.lean#L72) · [`SSM.Exposed.System.strict_size`](../advanced/ExposedTests.lean#L66) · [`SSM.Exposed.System.strict_entries`](../advanced/ExposedCompute.lean#L32) · [`SSM.Exposed.System.projected_computation`](../advanced/ExposedCompute.lean#L53) · [`SSM.Exposed.System.scores_size`](../advanced/ExposedCompute.lean#L20) · [`SSM.Exposed.System.gaps_size`](../advanced/ExposedCompute.lean#L26)

### T6　原文丢弃后重新选择词表

[`SSM.Rows.Menu.row_outputs`](../advanced/RowsOutputFinal.lean#L43) · [`SSM.Rows.Menu.projected_rank`](../advanced/RowsOutputFinal.lean#L14) · [`SSM.Rows.Menu.token_outputs`](../advanced/RowsTokensBounds.lean#L88) · [`SSM.Rows.Menu.token_profile_upper`](../advanced/RowsTokensBounds.lean#L29) · [`SSM.Rows.Menu.token_profile_lower`](../advanced/RowsTokensBounds.lean#L46) · [`SSM.Rows.Series.rank_algorithm`](../advanced/RowsRank.lean#L175) · [`SSM.Rows.Menu.real_upper`](../advanced/RowsScale.lean#L27) · [`SSM.Rows.Menu.real_lower`](../advanced/RowsScale.lean#L37) · [`SSM.Rows.Dictionary.least_batch`](../advanced/RowsTokens.lean#L52)

### T7　投影写入与最小缓冲

[`SSM.Digits.optimal`](../advanced/Projected.lean#L193) · [`SSM.Digits.projection`](../advanced/Projected.lean#L242) · [`SSM.Digits.both_minima`](../advanced/ProjectedBits.lean#L24) · [`SSM.Digits.integer_bit_rate`](../advanced/ProjectedBits.lean#L58) · [`SSM.Digits.actual_cells`](../advanced/Projected.lean#L296) · [`SSM.Digits.grouped64`](../advanced/Projected.lean#L271) · [`SSM.Digits.bit_counts`](../advanced/Projected.lean#L314) · [`SSM.Digits.two_copies`](../advanced/ProjectedSnapshot.lean#L47)

### T8　独立地址的联合代价

[`SSM.Async.optimal`](../advanced/AsyncExact.lean#L47) · [`SSM.Async.interval_optimum`](../advanced/AsyncExact.lean#L63) · [`SSM.Async.finite_optimum`](../advanced/AsyncExact.lean#L70) · [`SSM.Async.Cell.one_address`](../advanced/AsyncSnapshot.lean#L117)

### T9　公共衰减与可达状态

[`SSM.Gated.Params.optimal`](../advanced/GatedExact.lean#L46) · [`SSM.Gated.Params.interval_optimum`](../advanced/GatedExact.lean#L66) · [`SSM.Gated.Bands.count_states`](../advanced/GatedCount.lean#L120) · [`SSM.Gated.optimal64`](../advanced/GatedExample.lean#L18) · [`SSM.Gated.count64`](../advanced/GatedExample.lean#L9) · [`SSM.Gated.bits64`](../advanced/GatedExample.lean#L13)

### P10　一次快照与持续更新的差距

[`SSM.Slice.Rate.proposition10`](../advanced/PropTenLimit.lean#L104) · [`SSM.Slice.Rate.snap_limit`](../advanced/PropTenLimit.lean#L40) · [`SSM.Slice.eight_nine`](../advanced/PropTenExample.lean#L27)

### T11　有限未来试验与精度

[`SSM.FutureTests.Model.theorem_eleven`](../advanced/FutureTestsBits.lean#L70) · [`SSM.FutureTests.Model.finite_tests`](../advanced/FutureTestsBasis.lean#L112) · [`SSM.FutureTests.Model.finite_future_precision`](../advanced/FutureTestsNets.lean#L156) · [`SSM.FutureTests.Model.bit_minimum`](../advanced/FutureTestsBits.lean#L37) · [`SSM.FutureTests.Model.bit_rate`](../advanced/FutureTestsBits.lean#L46)

### T12　同一张表的两种状态指数

[`SSM.Adaptive.optimal`](../advanced/Adaptive.lean#L176) · [`SSM.Adaptive.q_attained`](../advanced/Adaptive.lean#L68) · [`SSM.Adaptive.unrestricted_growth`](../advanced/Adaptive.lean#L184) · [`SSM.Growth.best_fixed`](../advanced/Growth.lean#L249) · [`SSM.Growth.fixed_growth`](../advanced/Growth.lean#L198) · [`SSM.Growth.valid_rank`](../advanced/Growth.lean#L218) · [`SSM.Growth.history_iff_online`](../advanced/Growth.lean#L265) · [`SSM.Example13.all_fixed_lower`](../advanced/Example13.lean#L86)

### E13　自适应与固定计数器的分离

[`SSM.Example13.separation`](../advanced/Example13.lean#L78) · [`SSM.TableBits.example13_bits`](../advanced/TableBits.lean#L113) · [`SSM.TableBits.least`](../advanced/TableBits.lean#L54) · [`SSM.TableBits.unrestricted`](../advanced/TableBits.lean#L86) · [`SSM.TableBits.fixed`](../advanced/TableBits.lean#L96) · [`SSM.Example13.bounded_no_counters`](../advanced/Example13.lean#L100) · [`SSM.Example13.no_uniform_zero`](../advanced/Example13.lean#L124)

### P14　三计数器与有理根判定的互化

[`SSM.Effective.proposition14`](../advanced/EffectiveReductions.lean#L63) · [`SSM.Effective.dense_reduction`](../advanced/DenseTables.lean#L149) · [`SSM.Effective.backward_reduction`](../advanced/PolynomialComputable.lean#L35) · [`SSM.StreamingBridge.streaming_three_counters_iff_rational_root`](../advanced/StreamingBridge.lean#L131)

### C15　不可判定性推论（有前提）

[`SSM.Effective.corollary15`](../advanced/EffectiveReductions.lean#L68) · [`SSM.Effective.dense_corollary15`](../advanced/DenseTables.lean#L152)

## 另列的实现与后续推论

以下九组入口与前述 15 项分开登记。各组可复用主线证明，分组定理计数包含共享部分。

### R11　有理输入上的实际选择程序

涉及 22 个模块和 141 条定理。

[`SSM.FutureTests.Compute.represent`](../advanced/FutureTestsCompute.lean#L23) · [`SSM.FutureTests.Compute.Realizes.theorem_eleven`](../advanced/FutureTestsCompute.lean#L54)

### V　可观测差的逐方向实现

涉及 18 个模块和 61 条定理。

[`SSM.TwoScale.exact_direction`](../advanced/TwoScaleExact.lean#L18) · [`SSM.TwoScale.exact_span`](../advanced/TwoScaleExact.lean#L34)

### Q　从一般计数查询推导状态指数

涉及 18 个模块和 145 条定理。

[`SSM.Semantic.intrinsic_degree`](../advanced/Distinguished.lean#L164) · [`SSM.Semantic.preserves_every_map`](../advanced/SemanticTable.lean#L157) · [`SSM.Semantic.width_iff_completion`](../advanced/SemanticTable.lean#L202) · [`SSM.Semantic.uniform_criterion`](../advanced/OnlineCriterion.lean#L153) · [`SSM.Semantic.all_length_lower`](../advanced/AdaptiveTransfer.lean#L158) · [`SSM.Semantic.adaptive_compiler`](../advanced/AdaptiveTransfer.lean#L165) · [`SSM.Semantic.fixed_lower`](../advanced/FixedTransfer.lean#L46) · [`SSM.Semantic.fixed_attained`](../advanced/FixedTransfer.lean#L58) · [`SSM.Semantic.affine_realization`](../advanced/AffineRegisters.lean#L153) · [`SSM.Semantic.finite_horizon_lower`](../advanced/ShortSuffix.lean#L151)

### H　同时保留每一组字母的等价方向

涉及 12 个模块和 87 条定理。

[`SSM.FaceMinimal.exact_minimum`](../advanced/FaceMinimal.lean#L303) · [`SSM.FaceAntichain.worst_case`](../advanced/FaceAntichain.lean#L309) · [`SSM.FaceExponential.exponential`](../advanced/FaceExponential.lean#L316)

### A　保留所有可行的固定线性映射

涉及 25 个模块和 203 条定理。

[`SSM.MapCore.transfers_table`](../advanced/MapCore.lean#L219) · [`SSM.MapCore.same_maps`](../advanced/MapCore.lean#L206) · [`SSM.MapCore.failure`](../advanced/MapCore.lean#L238) · [`SSM.MapCore.exact_families`](../advanced/MapPins.lean#L137) · [`SSM.MapCore.interval`](../advanced/MapSpectrum.lean#L82) · [`SSM.MapCore.table_interval`](../advanced/MapSpectrum.lean#L91) · [`SSM.MapCapped.separation`](../advanced/MapCapped.lean#L49) · [`SSM.MapCapped.all_thresholds`](../advanced/MapCapped.lean#L32)

### B　原字母表上的单比特实现

涉及 29 个模块和 200 条定理。

[`SSM.MapCore.bit_representation`](../advanced/MapBit.lean#L37) · [`SSM.MapCore.binary_result`](../advanced/MapBit.lean#L47) · [`SSM.MapCore.binary_interval`](../advanced/MapBit.lean#L53) · [`SSM.MapCore.binary_full_interval`](../advanced/MapBit.lean#L64) · [`SSM.MapCore.table_support_bit`](../advanced/MapBit.lean#L72) · [`SSM.MapCore.bit_finite_horizon_lower`](../advanced/MapSupportFuture.lean#L49) · [`SSM.MapCore.unary_no_single`](../advanced/MapUnary.lean#L94) · [`SSM.MapCore.two_probes`](../advanced/MapProbes.lean#L125)

### E39　有序查询的最小保存位数

涉及 9 个模块和 101 条定理。

[`SSM.OrderedWorkload.Tests.fixed_bits_iff`](../advanced/OrderedWorkload.lean#L117) · [`SSM.OrderedWorkload.Runs.Workload.fixed_bits_iff`](../advanced/OrderedWorkloadRunsCount.lean#L233) · [`SSM.OrderedWorkload.Runs.codec`](../advanced/OrderedWorkloadRunsRank.lean#L131) · [`SSM.OrderedWorkload.Runs.Workload.same_iff_encode`](../advanced/OrderedWorkloadRunsRank.lean#L191)

### E40　已知旧答案后的最小补充位数

涉及 22 个模块和 156 条定理。

[`SSM.OrderedRefinement.Plan.fixed_bits_iff`](../advanced/OrderedRefinementRead.lean#L105) · [`SSM.OrderedWorkload.Conditional.fixed_bits_iff`](../advanced/OrderedConditionalOptimal.lean#L75) · [`SSM.OrderedWorkload.Conditional.change`](../advanced/OrderedConditionalChange.lean#L73) · [`SSM.OrderedWorkload.Conditional.bounds`](../advanced/OrderedConditionalChange.lean#L77)

### E41　编号转换的双射和答案不变性

涉及 22 个模块和 145 条定理。

[`SSM.OrderedWorkload.Wire.ordinary_exact`](../advanced/OrderedWireReplay.lean#L46) · [`SSM.OrderedWorkload.Wire.conditional_exact`](../advanced/OrderedWireReplay.lean#L70) · [`SSM.OrderedWorkload.Wire.ordinaryPermutation`](../advanced/OrderedWireReplay.lean#L87) · [`SSM.OrderedWorkload.Wire.conditionalPermutation`](../advanced/OrderedWireReplay.lean#L91)

## 复算

运行 [完整构建](RUN.md) 后，在仓库根目录执行以下命令。第一条从导出的内核图独立重算所有入口和统计。第二条额外验证仓库记录与重新生成的构建相同。第三条用另一种遍历方法核对统计。

~~~bash
python3 -B independent/proof_metrics.py --check
python3 -B independent/proof_metrics.py --build independent/build --out audit/generated --check
python3 -B independent/recount.py
~~~

有向图与语义索引使用相同的入口。每个声明的 `used_by` 列出所有能到达它的 v001 结果，`extension_users` 列出关联的扩展。逐文件 CSV 另列三组互斥的定理数。源码摘要按模块名及其统一换行的 UTF-8 文本生成。

`daa022bf192905310f2eb0296c4e3d817d871ccbb9a2c0ff8f6c660a08d63e2a`
