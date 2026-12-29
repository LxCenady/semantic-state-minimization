"""Measure one clean Lean build and trace chosen PDF results to kernel declarations.

Use the source directory for the same build. The optional external files
are always treated as data. This script never reads .olean files or imports
project code. CLAIMS records the named theorem links and their closure.
"""
import argparse
import csv
import io
from collections import Counter, deque
from hashlib import sha256
from pathlib import Path
import json
import re
import sys

# Curated links between the PDF and Lean. Each token identifies a declaration
# by module and local name. Extra examples and implementation checks are
# grouped with the mathematical assertion whose parameters they exercise.
CLAIMS = [
 ("L1", "何时可以共用状态", "ClosedCovers.lemma1_closed_covers ClosedCovers.same_label_after_update Continuations.common_answer Continuations.pairwise_insufficient"),
 ("T2", "短片段计数与两种存储尺度", "TwoScaleOptimal.theorem_two TwoScaleOptimal.optimal TwoScaleRead.least TwoScaleRead.blind_read TwoScaleComputeProgram.evaluate_eq TwoScaleComputeProgramBounds.program_sizes TwoScaleCompute.compute TwoScaleCompute.all_sizes"),
 ("E3", "五种计数的十状态实例", "FiveRewardsCycles.example_three FiveRewards.cardinality FiveRewardsMeaning.reward_meaning FiveRewardsBits.supplied FiveRewardsBits.least_bits FiveRewardsBits.example_bits FiveRewardsBits.bit_error"),
 ("L4", "循环和公共后缀的线性证书", "Certificates.normalize Certificates.certificate_space VectorDefect.bounded_iff_annihilates"),
 ("P5", "最大值、任选赢家与全部赢家", "ExposedActions.proposition5 ExposedTests.equivalent_linear ExposedTests.exposed_linear ExposedTests.strict_size ExposedCompute.strict_entries ExposedCompute.projected_computation ExposedCompute.scores_size ExposedCompute.gaps_size"),
 ("T6", "原文丢弃后重新选择词表", "RowsOutputFinal.row_outputs RowsOutputFinal.projected_rank RowsTokensBounds.token_outputs RowsTokensBounds.token_profile_upper RowsTokensBounds.token_profile_lower RowsRank.rank_algorithm RowsScale.real_upper RowsScale.real_lower RowsTokens.least_batch"),
 ("T7", "投影写入与最小缓冲", "Projected.optimal Projected.projection ProjectedBits.both_minima ProjectedBits.integer_bit_rate Projected.actual_cells Projected.grouped64 Projected.bit_counts ProjectedSnapshot.two_copies"),
 ("T8", "独立地址的联合代价", "AsyncExact.optimal AsyncExact.interval_optimum AsyncExact.finite_optimum AsyncSnapshot.one_address"),
 ("T9", "公共衰减与可达状态", "GatedExact.optimal GatedExact.interval_optimum GatedCount.count_states GatedExample.optimal64 GatedExample.count64 GatedExample.bits64"),
 ("P10", "一次快照与持续更新的差距", "PropTenLimit.proposition10 PropTenLimit.snap_limit PropTenExample.eight_nine"),
 ("T11", "有限未来试验与精度", "FutureTestsBits.theorem_eleven FutureTestsBasis.finite_tests FutureTestsNets.finite_future_precision FutureTestsBits.bit_minimum FutureTestsBits.bit_rate"),
 ("T12", "同一张表的两种状态指数", "Adaptive.optimal Adaptive.q_attained Adaptive.unrestricted_growth Growth.best_fixed Growth.fixed_growth Growth.valid_rank Growth.history_iff_online Example13.all_fixed_lower"),
 ("E13", "自适应与固定计数器的分离", "Example13.separation TableBits.example13_bits TableBits.least TableBits.unrestricted TableBits.fixed Example13.bounded_no_counters Example13.no_uniform_zero"),
 ("P14", "三计数器与有理根判定的互化", "EffectiveReductions.proposition14 DenseTables.dense_reduction PolynomialComputable.backward_reduction StreamingBridge.streaming_three_counters_iff_rational_root"),
 ("C15", "不可判定性推论（有前提）", "EffectiveReductions.corollary15 DenseTables.dense_corollary15"),
]

# The rank and size bounds are attached to explicit arithmetic primitives.
# A solver runtime claim is not one of these anchors.
EXTENSIONS = [
 ("R11","有理输入上的实际选择程序","FutureTestsCompute.represent FutureTestsCompute.theorem_eleven"),
 ("V","可观测差的逐方向实现","TwoScaleExact.exact_direction TwoScaleExact.exact_span"),
 ("Q","从一般计数查询推导状态指数","Distinguished.intrinsic_degree SemanticTable.preserves_every_map SemanticTable.width_iff_completion OnlineCriterion.uniform_criterion AdaptiveTransfer.all_length_lower AdaptiveTransfer.adaptive_compiler FixedTransfer.fixed_lower FixedTransfer.fixed_attained AffineRegisters.affine_realization ShortSuffix.finite_horizon_lower"),
 ("H","同时保留每一组字母的等价方向","FaceMinimal.exact_minimum FaceAntichain.worst_case FaceExponential.exponential"),
 ("A","保留所有可行的固定线性映射","MapCore.transfers_table MapCore.same_maps MapCore.failure MapPins.exact_families MapSpectrum.interval MapSpectrum.table_interval MapCapped.separation MapCapped.all_thresholds"),
 ("B","原字母表上的单比特实现","MapBit.bit_representation MapBit.binary_result MapBit.binary_interval MapBit.binary_full_interval MapBit.table_support_bit MapSupportFuture.bit_finite_horizon_lower MapUnary.unary_no_single MapProbes.two_probes"),
 ("E39","有序查询的最小保存位数","OrderedWorkload.fixed_bits_iff OrderedWorkloadRunsCount.fixed_bits_iff OrderedWorkloadRunsRank.codec OrderedWorkloadRunsRank.same_iff_encode"),
 ("E40","已知旧答案后的最小补充位数","OrderedRefinementRead.fixed_bits_iff OrderedConditionalOptimal.fixed_bits_iff OrderedConditionalChange.change OrderedConditionalChange.bounds"),
 ("E41","编号转换的双射和答案不变性","OrderedWireReplay.ordinary_exact OrderedWireReplay.conditional_exact OrderedWireReplay.ordinaryPermutation OrderedWireReplay.conditionalPermutation"),
]

PAIRS = [
 ("WindowResidue.window_read","TwoScaleMachine.correct_slots"),
 ("TwoScaleHistogram.observation_space","TwoScaleMachine.correct_slots"),
 ("TwoScaleMachine.correct_slots","TwoScaleUpper.upper"),
 ("TwoScaleUpper.upper","TwoScaleOptimal.sandwich"),
 ("Certificates.certificate_space","TwoScaleSlow.slow"),
 ("TwoScaleDetour.detour","TwoScaleSlow.slow"),
 ("TwoScaleSlow.slow","TwoScaleOptimal.sandwich"),
 ("TwoScaleGrid.grids","TwoScaleOptimal.sandwich"),
 ("TwoScaleOptimal.packed_cost","TwoScaleOptimal.sandwich"),
 ("TwoScaleOptimal.sandwich","TwoScaleOptimal.optimal"),
 ("TwoScaleOptimal.optimal","FiveRewardsBits.example_bits"),
 ("TwoScaleSlow.slow","ExposedActions.proposition5"),
]
CLUSTERS = [
 ("01","未来能否区分两段历史",["L1"]),
 ("02","原文被丢弃后，公开计数还缺什么",["L4","T2","E3","P5","T6"]),
 ("03","允许误差后，精度怎样改变内存",["T7","T8","T9","P10","T11"]),
 ("04","限制更新规则会付出什么代价",["T12","E13","P14","C15"]),
]

def source_stats(text):
    # A line is code if any non-whitespace survives outside -- or nested
    # /- -/ comments. Protect quoted strings, including escaped quotes.
    depth = 0
    quoted = False
    counts = Counter()
    for raw in text.splitlines():
        i = 0
        code = False
        while i < len(raw):
            ch = raw[i]
            pair = raw[i:i+2]
            if depth:
                if pair in ("/-", "-/"):
                    depth += 1 if pair == "/-" else -1
                    i += 2
                else:
                    i += 1
            elif quoted:
                code = True
                quoted = ch != '"'
                i += 2 if ch == chr(92) else 1
            elif pair == "--":
                break
            elif pair == "/-":
                depth += 1
                i += 2
            else:
                quoted = ch == '"'
                code = code or not ch.isspace()
                i += 1
        counts["lines"] += 1
        counts["code" if code else "comment" if raw.strip() else "blank"] += 1
        if code and re.match(r"^\s*#print\s+axioms\s+",raw):
            counts["reports"] += 1
    if depth or quoted:
        raise ValueError("unterminated comment or string")
    return dict(counts)


def normalize(p):
    return p.read_text(encoding="utf-8").replace("\r\n","\n")


def dumped(x):
    return json.dumps(x,sort_keys=True,ensure_ascii=False,indent=2)+"\n"


def closure(seeds, adj):
    mark = set(seeds)
    todo = list(mark)
    while todo:
        v = todo.pop()
        for u in adj[v]:
            if u not in mark:
                mark.add(u)
                todo.append(u)
    return mark


def witness(starts, stops, adj):
    prev = {s:None for s in sorted(starts)}
    todo = deque(prev)
    while todo:
        x = todo.popleft()
        if x in stops:
            seq = []
            while x is not None:
                seq.append(x)
                x = prev[x]
            return seq  # prerequisite first
        for y in adj[x]:
            if y not in prev:
                prev[y] = x
                todo.append(y)
    return []


def read(src, build):
    source = json.loads(normalize(build/"dependency_tree.json"))
    kernel = json.loads(normalize(build/"kernel_graph.json"))
    if source["lean"] != kernel["lean"]:
        raise ValueError("different Lean revisions")
    ds = {x["name"]:x for x in source["declarations"]}
    ks = {x["name"]:x for x in kernel["constants"]}
    kd = {x:[t for t in info["dependencies"] if t in ks] for x,info in ks.items()}
    nd = {x:info["dependencies"] for x,info in ds.items()}
    imported = re.findall(r"^import (\w+)$",normalize(build/"ProofTree.lean"),re.M)
    mods = set(imported)-{"Lean"}
    local = [p for folder in ("advanced","independent","lean") for p in (src/folder).glob("*.lean")
             if p.relative_to(src).as_posix() != "independent/OrderedReplay.lean"]
    paths = {p.stem:p for p in local}
    if len(paths) != len(local) or set(paths) != mods or mods != {v["module"] for v in ks.values()}:
        raise ValueError(("module mismatch", sorted(mods.symmetric_difference(paths))))
    if len(ds) != len(source["declarations"]) or len(ks) != len(kernel["constants"]):
        raise ValueError("duplicate name in export")
    if not ds.keys() <= ks.keys():
        raise ValueError("names missing from kernel")
    bymod, texts = {}, {}
    for m,p in sorted(paths.items()):
        data = normalize(p)
        texts[m] = data.splitlines()
        bymod[m] = dict(path=p.relative_to(src).as_posix(),sha256=sha256(data.encode()).hexdigest(),
                         imports=sorted(set(re.findall(r"^import (\w+)$",data,re.M)) & mods),
                         **source_stats(data))
    for name,d in ds.items():
        if d["file"] != bymod[ks[name]["module"]]["path"]:
            raise ValueError("source mismatch "+name)
        if not re.search(r"\b"+re.escape(name.split(".")[-1])+r"(?:\W|$)",
                         texts[ks[name]["module"]][d["line"]-1]):
            raise ValueError("stale line "+name)
    all_reach = closure(ds,kd)
    if all_reach != {k for k, x in ks.items() if x["reachable_from_source"]}:
        raise ValueError("project closure differs from compiler export")
    if not all(set(nd[x]) == set(kd[x]) & ds.keys() for x in ds):
        raise ValueError("direct dependency mismatch")
    unexpected = {a for x in all_reach for a in ks[x]["transitive_axioms"]} - {
        "propext","Classical.choice","Quot.sound"}
    if unexpected:
        raise ValueError("unexpected axioms "+str(unexpected))
    def theorem(name):
        return ds[name]["kind"] in ("theorem","lemma")
    def stats(nodes):
        names = nodes & ds.keys()
        modules = {ks[x]["module"] for x in nodes}
        lines = Counter()
        for m in modules:
            for k in ("lines","code","comment","blank","reports"):
                lines[k] += bymod[m].get(k,0)
        return dict(modules=len(modules),named=len(names),theorems=sum(map(theorem,names)),
                    constants=len(nodes),kernel_edges=sum(len(set(kd[x]) & nodes) for x in nodes),
                    direct=sum(len(set(nd[x]) & names) for x in names),
                    **lines)
    def resolve(ids):
        roots = []
        for item in ids.split():
            mod,tail = item.split(".",1)
            found = [x for x in ds if ks[x]["module"]==mod and x.split(".")[-1]==tail]
            if len(found)!=1:
                raise ValueError((mod,tail,found))
            roots.append(found[0])
        return roots
    claims = {}
    reached = {}
    for tag,title,items in CLAIMS:
        roots = resolve(items)
        nodes = closure(roots,kd)
        reached[tag] = nodes
        claims[tag] = dict(title=title,roots=roots,**stats(nodes))
    extensions, extended = {}, {}
    for tag,title,items in EXTENSIONS:
        files = {tok.split(".")[0] for tok in items.split()}
        if not files <= mods:
            raise ValueError(("missing extension",tag,files - mods))
        roots = resolve(items)
        extended[tag] = closure(roots,kd)
        extensions[tag] = dict(title=title,roots=roots,**stats(extended[tag]))
    details = []
    for x,y in PAIRS:
        path = witness(resolve(y),set(resolve(x)),kd)
        if not path:
            raise ValueError(("no proof path",x,y))
        details.append(path)
    paths_between = {}
    for tag,info in claims.items():
        for other,aux in claims.items():
            if tag != other and reached[tag].intersection(aux["roots"]):
                path = witness(info["roots"],set(aux["roots"]),kd)
                if not path:
                    raise ValueError("missing witness")
                paths_between[other+"-"+tag] = path
    full = set().union(*reached.values())
    more = set().union(*extended.values())
    sets = {"paper":full, "extension_only":more-full, "other":all_reach-(full|more)}
    parts = {tag:{k:v for k,v in stats(nodes).items() if k in ("named","theorems","constants")}
             for tag,nodes in sets.items()}
    for k in ("named","theorems","constants"):
        if sum(q[k] for q in parts.values()) != stats(all_reach)[k]:
            raise ValueError(("partitions",k))
    groups = {}
    for num,title,ids in CLUSTERS:
        nodes = set().union(*(reached[v] for v in ids))
        groups[num] = dict(title=title,ids=ids,**stats(nodes))
    named = {}
    for n,x in ds.items():
        named[n] = dict(kind=x["kind"],file=x["file"],line=x["line"],
                        used_by=[tag for tag,r in reached.items() if n in r],
                        extension_users=[tag for tag,r in extended.items() if n in r])
    for name,info in bymod.items():
        declared = [x for x in ds if ks[x]["module"] == name]
        info.update(named=len(declared),theorems=sum(map(theorem,declared)),
                    used_by=sorted(tag for tag,r in reached.items() if any(ks[x]["module"] == name for x in r)),
                    extension_users=sorted(tag for tag,r in extended.items() if any(ks[x]["module"] == name for x in r)),
                    **{tag+"_theorems":sum(theorem(x) for x in declared if x in nodes)
                       for tag,nodes in sets.items()})
    bydir = {}
    for folder in ("lean","independent","advanced"):
        sub = {m:v for m,v in bymod.items() if v["path"].split("/")[0]==folder}
        bydir[folder] = {"modules":len(sub),**{key:sum(v.get(key,0) for v in sub.values())
            for key in ("lines","code","comment","blank","named","theorems","reports")}}
    # Only explicitly named roots and local dependencies. Constants generated
    # by compilation are traversed but attributed only to their source module.
    r = dict(lean=source["lean"],tree=stats(all_reach),paper=stats(full),
             kinds=dict(Counter(x["kind"] for x in ds.values())),directories=bydir,
             module_imports=sum(len(r["imports"]) for r in bymod.values()),
             exports=len(ks),outside=len(ks)-len(all_reach),claims=claims,groups=groups,
             dependency_paths=paths_between,detail_paths=details,extensions=extensions,
             partition=parts,used_axioms=sorted({a for x in all_reach for a in ks[x]["transitive_axioms"]}),
             shared={a+"-"+b:sum(map(theorem,reached[a] & reached[b] & ds.keys()))
                     for i,a in enumerate(claims) for b in list(claims)[i+1:]},
             auxiliary={"compiled_root":source_stats(normalize(build/"ProofTree.lean")),
                        "ordered_replay":source_stats(normalize(src/"independent/OrderedReplay.lean"))},
             source_digest=sha256(dumped({m:v["sha256"] for m,v in bymod.items()}).encode()).hexdigest(),
             files=bymod,names=named)
    return r


def ledger(r):
    out = io.StringIO(newline="")
    fields = ["path","lines","code","comment","blank","reports","code_without_reports",
              "named","theorems","paper_theorems","extension_only_theorems","other_theorems",
              "used_by","extension_users","sha256"]
    writer = csv.DictWriter(out,fieldnames=fields,extrasaction="ignore",lineterminator=chr(10))
    writer.writeheader()
    for f in sorted(r["files"].values(),key=lambda f:f["path"]):
        row = {k:f.get(k,0) for k in fields}
        row.update(used_by=" ".join(f["used_by"]),extension_users=" ".join(f["extension_users"]),
                   code_without_reports=f["code"]-f.get("reports",0))
        writer.writerow(row)
    return out.getvalue()


def diagrams(r):
    # The arrows point from a prerequisite towards a consuming claim.
    rows = ['digraph assertions {','  rankdir=LR','  graph [bgcolor="white",pad=0.3]',
            '  node [shape=box,style="rounded,filled",color="#b1c0cc",fillcolor="#f3f7fa",fontname="Noto Sans CJK SC"]',
            '  edge [fontsize=10,color="#1b6b68",fontname="Noto Sans CJK SC"]']
    for num,title,tags in CLUSTERS:
        rows += ['  subgraph cluster_'+num+' {', '    color="#d2dae2"',f'    label="{title}"']
        for k in tags:
            c=r["claims"][k]
            rows += [f'    {k} [label="{k}  {c["title"]}\\n{c["theorems"]} 条可达定理"]']
        rows += ['  }']
    for k,v in r["dependency_paths"].items():
        a,b=k.split("-")
        rows += [f'  {a} -> {b} [label="{len(v)-1}"]']
    rows += ['}']
    return "\n".join(rows)+"\n"


def report(r):
    t,p,g=r["tree"],r["paper"],r["groups"]
    n=sum(len(c["roots"]) for c in r["claims"].values())
    more,rest = r["partition"]["extension_only"],r["partition"]["other"]
    driver,root=r["auxiliary"]["ordered_replay"],r["auxiliary"]["compiled_root"]
    other_files=[m for m in r["files"].values() if not (m["used_by"] or m["extension_users"])]
    def link(x):
        a=r["names"][x]
        return f'[`{x}`](../{a["file"]}#L{a["line"]})'
    def pretty(a):
        return " | ".join(f'{a[k]:,}' for k in ("modules","lines","code","comment","blank","named","theorems"))
    lines=[
        "# Lean 规模与语义地图",
        "",
        "[中文图册](generated/theory-atlas-zh.pdf) · [逐项核对](PAPER_COVERAGE.md) · [论文 v001](../papers/2026-12-28_v001_paper.pdf) · [构建日志](generated/unified-build.log) · [统一根文件](generated/ProofTree.lean) · [逐文件行数](generated/lean_modules.csv) · [语义索引](generated/semantic_index.json) · [结果依赖图](generated/semantic_map.dot)",
        "",
        "本页保留论文 v001 对应的 252 模块统计。[相对迁移扩展](../research/relative-growth/README.md)另加入 7 模块、865 行、83 项声明和 56 条定理或引理。[联合核验](../research/relative-growth/verification.json)共 259 模块、32,195 行、3,358 项声明和 2,076 条定理或引理。新增结果不计入 v001 的 15 项结论。",
        "",
        "## 先读数字",
        "",
        f"统一构建包含 **{t['modules']:,} 个 Lean 模块、{t['lines']:,} 行源文件、{t['code']:,} 行有效代码、{t['theorems']:,} 条显式定理**。"
        f"从 v001 的 15 项编号结果选定 {n} 个入口，穿过 Lean 生成的中间声明后，合并得到 **{p['theorems']:,} 条不同定理**，总计 {p['named']:,} 个具名声明。"
        "每个入口都列在本页后半。入口由人根据命题、定义和量词选定，依赖由编译结果计算。数量不代表阅读难度、原创程度或全文证明百分比。",
        "",
        "| 范围 | 模块 | 总行 | 代码行 | 纯注释行 | 空行 | 具名声明 | 定理 |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for k in ("lean","independent","advanced"):
        lines.append(f'| `{k}/` | {pretty(r["directories"][k])} |')
    lines += [f'| 全部证明模块 | {pretty(t)} |',f'| v001 入口所及 | {pretty(p)} |',"",
        f"按声明类别，全库有 {t['theorems']:,} 条定理、{r['kinds']['def']:,} 项定义、{r['kinds']['abbrev']:,} 项缩写、{r['kinds']['structure']:,} 个结构和 {r['kinds']['inductive']:,} 个归纳类型。",
        "",
        "文件行数统计为所及模块的完整行数，包含这些文件中的其他内容。具名声明、定理和依赖数只计实际可达节点。两行互有包含，不能相加。"
        "具名声明采用根文件清单中的顶层 theorem、lemma、def、abbrev、structure 和 inductive。实例声明和自动生成的构造器等不单列为具名声明，依赖追踪仍经过其可达部分。"
        "代码行包括导入、定义、命题、证明及命令，含行末注释的代码算一行。纯注释剔除行注释和可嵌套的块注释。"
        f"全部证明文件含 {t['reports']:,} 行 `#print axioms`，去掉这些报告指令还剩 {t['code']-t['reports']:,} 行。"
        f"生成的统一根文件另有 {r['auxiliary']['compiled_root']['lines']:,} 行，独立有序编号回放器另有 {r['auxiliary']['ordered_replay']['lines']:,} 行，二者均不计入证明规模。Mathlib、工具链、实验代码和数据也不计入。",
        "",
        f"如果要和目录里的全部 Lean 文件对账，计入单独回放器后共 {t['modules']+1} 个文件、{t['lines']+driver['lines']:,} 行。"
        f"再计入生成的统一根文件后，共 {t['modules']+2} 个文件、{t['lines']+driver['lines']+root['lines']:,} 行。"
        "表中的证明规模始终使用第一种口径，只计导入的证明模块。",
        "",
        f"模块间有 {r['module_imports']:,} 条直接导入关系。具名声明之间有 {t['direct']:,} 条直接引用。"
        f"[内核图](generated/kernel_graph.json)导出 {r['exports']:,} 个项目常量，其中 {t['constants']:,} 个由显式声明可达，形成 {t['kernel_edges']:,} 条项目内直接依赖。"
        f"另 {r['outside']:,} 个含编译特化等辅助常量，不作为已审计定理计数。"
        "对可达常量检查传递公理，只接受 `propext`、`Classical.choice`、`Quot.sound` 的子集。命题自身的假设需另读，尤其是 C15。",
        "",
        f"按使用范围去重，{p['theorems']:,} 条可由论文入口追到，另 {more['theorems']:,} 条只在所选扩展入口的依赖中出现，余下 {rest['theorems']:,} 条没有被这些入口触达。"
        f"最后一组中有 {sum(m['theorems'] for m in other_files):,} 条来自 {len(other_files)} 个未被这些入口触达的模块，如增加选择符的布尔编码和更早的分块复用研究。"
        "其他定理与已用证明位于同一模块。它们均参加统一构建，不能由分组推断其研究价值。",
        "",
        "独立的[复算程序](../independent/recount.py)采用独立的行数统计方法，并沿依赖图传播标签直到稳定。[交叉核对记录](generated/ledger-crosscheck.json)包含两两共享数量与具体证明路径的核验范围。",
        "",
        "## 论文主线",
        "",
        "四个问题可以共用一种解释。给两段历史接上同样的输入，若未来一次合法读取能把它们区分，系统就必须保留足够信息。允许误差或多个正确答案时，还要检查一组历史是否有共同可接受的答案。"
        "这解释了图册第一页的分组。具体证明可以分别构造机器，因而不会都从引理 1 引用代码。",
        "",
        "| 问题或结果 | 入口数 | 所及模块 | 所及具名声明 | 所及定理 |",
        "|---|---:|---:|---:|---:|"]
    for num,title,tags in CLUSTERS:
        x=g[num]
        lines.append(f'| **{title}** | {sum(len(r["claims"][k]["roots"]) for k in tags)} | {x["modules"]} | {x["named"]} | **{x["theorems"]}** |')
        for k in tags:
            a=r["claims"][k]
            lines.append(f'| {k} · {a["title"]} | {len(a["roots"])} | {a["modules"]} | {a["named"]} | {a["theorems"]} |')
    lines += ["","同一条定理可供不同结论使用，所以各行不能直接相加。T 指定理，L 指引理，P 指命题，E 指例子，C 指推论。"
              "P14 证明两个判定问题之间的有效互化。C15 在给出有理数域上对应问题不可判定的前提后推出结论。前提仍在定理签名中。",
              "","## 从哪里用到了哪里","",
              "每条路径都从被用到的声明走向使用它的声明。箭头代表内核收集的类型或证明项中的实际依赖。"
              "同一组入口之间只给一条最短路径。某项结果的辅助计算被调用，不表示另一项结果依赖了它的全部证明。",
              ""]
    for k,v in sorted(r["dependency_paths"].items()):
        lines.append("- **"+k.replace("-"," → ")+"**　"+" → ".join(link(x) for x in v))
    lines += ["","### 定理 2 的两向路径",""]
    for v in r["detail_paths"]:
        lines.append("- "+" → ".join(link(x) for x in v))
    lines += ["","## 可核对的入口","",
              "下列入口同时涵盖主陈述、定义桥梁和相应数值实例。每条都指向仓库中相应的 Lean 源文件和行。",""]
    for k,t,_ in CLAIMS:
        c=r["claims"][k]
        lines.extend([f"### {k}　{t}", ""," · ".join(link(x) for x in c["roots"]),""])
    lines += ["## 另列的实现与后续推论","",
              "以下九组入口与前述 15 项分开登记。各组可复用主线证明，分组定理计数包含共享部分。",""]
    for k,info in r["extensions"].items():
        lines.extend([f'### {k}　{info["title"]}',"",f'涉及 {info["modules"]} 个模块和 {info["theorems"]} 条定理。',"",
                      " · ".join(link(x) for x in info["roots"]),""])
    lines += ["## 复算","",
              "运行 [完整构建](RUN.md) 后，在仓库根目录执行以下命令。第一条从导出的内核图独立重算所有入口和统计。第二条额外验证仓库记录与重新生成的构建相同。第三条用另一种遍历方法核对统计。",
              "","~~~bash","python3 -B independent/proof_metrics.py --check",
              "python3 -B independent/proof_metrics.py --build independent/build --out audit/generated --check","python3 -B independent/recount.py","~~~","",
              "有向图与语义索引使用相同的入口。每个声明的 `used_by` 列出所有能到达它的 v001 结果，`extension_users` 列出关联的扩展。逐文件 CSV 另列三组互斥的定理数。源码摘要按模块名及其统一换行的 UTF-8 文本生成。",
              "",f'`{r["source_digest"]}`',""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source",type=Path,default=Path(__file__).resolve().parents[1])
    parser.add_argument("--build",type=Path)
    parser.add_argument("--out",type=Path)
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    src = args.source
    build = args.build or src/"audit/generated"
    out = args.out or build
    data = read(src,build)
    result = {"semantic_index.json":dumped(data),"semantic_map.dot":diagrams(data),
              "lean_modules.csv":ledger(data),
              "../PROOF_SCALE.md":report(data)}
    for file,contents in result.items():
        path = out/file
        if args.check:
            if normalize(path)!=contents:
                raise SystemExit("stale "+file)
        else:
            path.write_text(contents,encoding="utf-8",newline="\n")
    print(dumped({k:data[k] for k in ("tree","paper","kinds","module_imports","exports","outside")}))
    print("Anchor dependencies", {k:len(v)-1 for k,v in data["dependency_paths"].items()})

if __name__=="__main__":
    main()
