"""Rebuild the static Chinese guide from proof_metrics.py output, with no network.
Requires ReportLab and pypdfium2. Use fonts with Chinese and Latin coverage.
"""
from pathlib import Path
from argparse import ArgumentParser
import json
import math
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfbase import pdfmetrics
from reportlab.lib.colors import HexColor

W, H = 1400, 980
PAPER = "#FAF9F5"
INK = "#112D40"
MUTED = "#455F6C"
FAINT = "#76909A"
RULE = "#CDD8D7"
TEAL = "#00695D"
BLUE = "#29579A"
OCHRE = "#935325"
RED = "#A43B29"
COLORS = [TEAL,BLUE,OCHRE]
MAIN = ["L1","L4","T2","E3","P5","T6","T7","T8","T9","P10","T11","T12","E13","P14","C15"]
NAMES = ["共用标签","线性证书","双尺度","五种计数","三类读出","重选词表","投影写入","独立写入","共同衰减","快照差距","精度与维数","两种指数","秩分离","有效互化","条件推论"]


def tint(c, a, base="#FFFFFF"):
    x = HexColor(c)
    b = HexColor(base)
    parts = [int(255*(u*a+v*(1-a))+0.5) for u,v in zip(x.rgb(),b.rgb())]
    return "#%02X%02X%02X" % tuple(parts)


def rect(x,y,w,h,fill,r=0):
    c.setFillColor(HexColor(fill))
    c.roundRect(x,H-y-h,w,h,r,stroke=0,fill=1)


def line(x,y,u,v,col=RULE,w=1.2,dash=False):
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(w)
    c.setDash([4,5] if dash else [])
    c.line(x,H-y,u,H-v)


def circle(x,y,r,col):
    c.setFillColor(HexColor(col))
    c.circle(x,H-y,r,stroke=0,fill=1)


def label(x,y,s,size=18,col=INK,ft="body",align="left",limit=None):
    s=str(s)
    face=pdfmetrics.getFont(ft).face
    absent=sorted({ch for ch in s if ord(ch) not in face.charToGlyph})
    if absent:
        raise ValueError(("missing glyph",ft,absent,s))
    width=pdfmetrics.stringWidth(s,ft,size)
    if limit and width>limit:
        size=size*limit/width
        if size<12:
            raise ValueError((s,limit,width))
        width=limit
    drift={"left":0,"mid":width/2,"right":width}[align]
    left=x-drift
    if left<0 or left+width>W or y>H-3:
        raise ValueError((s,left,y,width))
    c.setFont(ft,size)
    c.setFillColor(HexColor(col))
    c.drawString(left,H-y,s)


def poly(pts,col=INK):
    p=c.beginPath()
    p.moveTo(pts[0][0],H-pts[0][1])
    for a,b in pts[1:]:
        p.lineTo(a,H-b)
    p.close()
    c.setFillColor(HexColor(col))
    c.drawPath(p,stroke=0,fill=1)


def edge(pts,col=INK,weight=2):
    for (a,b),(x,y) in zip(pts,pts[1:]):
        line(a,b,x,y,col,weight)
    dx,dy=x-a,y-b
    sz=math.hypot(dx,dy)
    u,v=dx/sz,dy/sz
    poly([(x,y),(x-9*u+4*v,y-9*v-4*u),(x-9*u-4*v,y-9*v+4*u)],col)


def top(i,t,sub):
    rect(0,0,W,H,PAPER)
    c.bookmarkPage("page"+str(i))
    c.addOutlineEntry(t,"page"+str(i))
    rect(54,35,9,14,TEAL)
    label(74,48,"SEMANTIC STATE MINIMIZATION    /    LEAN 4.19     +     MATHLIB 4.19",15,MUTED,"mono")
    label(W-54,48,"PROOF ATLAS     %02d / 05"%i,15,MUTED,"mono","right")
    label(54,111,t,39,INK,"bold")
    label(56,151,sub,19,MUTED,limit=1280)
    line(54,174,W-54,174)
    line(54,923,W-54,923)
    label(54,952,"SSM    /    v001",14,MUTED,"mono")
    label(222,952,"阅读路线",15,INK if i==1 else MUTED,"bold" if i==1 else "body")
    label(345,952,"共享证明",15,INK if i==2 else MUTED,"bold" if i==2 else "body")
    label(468,952,"定理 2",15,INK if i==3 else MUTED,"bold" if i==3 else "body")
    label(570,952,"核验规模",15,INK if i==4 else MUTED,"bold" if i==4 else "body")
    label(693,952,"扩展结果",15,INK if i==5 else MUTED,"bold" if i==5 else "body")
    for j,x in enumerate([222,345,468,570,693],1):
        c.linkRect("", "page"+str(j),(x,H-963,x+82,H-930),relative=0,thickness=0)
    label(W-54,952,"SOURCE   "+r["source_digest"][:16],14,MUTED,"mono","right")


def one():
    top(1,"为了回答未来的问题，今天必须留下什么？",
        "先读引理 1，再任选一条线。这里的连线表示问题如何展开，实际证明依赖见下一页。")
    rect(54,197,1292,94,INK,7)
    label(80,253,"L1",26,"#A8E1CB","mono")
    label(154,237,"何时能让两段历史共用一个状态？",24,"#FFFFFF","bold")
    label(155,271,"同样的后续操作不能迫使系统给出冲突答案。允许多个正确答案时，整组历史必须有共同答案。",18,"#DBE7ED")
    line(700,291,700,316,MUTED,1.6)
    line(260,316,1140,316,MUTED,1.6)
    for x in (260,700,1140):
        edge([(x,316),(x,339)],MUTED,1.6)
    data=[
        ("已知部分数据","公开计数还缺什么？",[
          ("L4","找出两类差异","循环差与共同后缀给出两个秩。"),
          ("T2","推导最少状态数","两种方向分别对应 N 和 1 + N/K 的增长。"),
          ("E3","用五种计数检验","公开窗口变大，仍有信息不能丢。"),
          ("P5","换一种提问方式","最高分、任选赢家、全部赢家分开算。"),
          ("T6","重新选择分词词表","丢弃原文后，仍能精确比较候选词表。"),
        ]),
        ("允许读出误差","精度怎样影响内存？",[
          ("T7","只保留能被读出的写入","投影后，数出必须记住的近期写入。"),
          ("T8","独立更新多个位置","即使允许联合编码，也有精确下界。"),
          ("T9","让所有位置一起衰减","只计算真正能到达的组合。"),
          ("P10","比较快照和持续更新","一次能答对，未必能一直答对。"),
          ("T11","选出有限个未来试验","在遗忘条件下，用覆盖数度量精度成本。"),
        ]),
        ("限制更新方式","固定计数器的代价是什么？",[
          ("T12","允许按状态调整更新规则","填满的矩形子表中，最大秩决定指数。"),
          ("T12","每个字母只能加固定向量","整张有理数表的最小补全秩决定指数。"),
          ("E13","同一任务，两种代价","约需 log N 和 2 log N 位。这里以 2 为底。"),
          ("P14","能否自动判定三个计数器够用？","与“整数系数多项式有无有理数解”互化。"),
          ("C15","不可判定性有外部前提","若源问题不可判定，才推出这里不可判定。"),
        ]),
    ]
    for i,(kind,question,items) in enumerate(data):
        x=54+440*i
        col=COLORS[i]
        rect(x,346,412,75,tint(col,0.088),6)
        label(x+17,372,kind,16,col,"bold")
        label(x+17,405,question,24,INK,"bold",limit=378)
        for j,(k,name,hint) in enumerate(items):
            y=461+91*j
            ink=RED if k=="C15" else col
            if j:line(x+16,y-32,x+396,y-32)
            label(x+16,y,k,19,ink,"mono")
            label(x+75,y,name,20,INK,"bold",limit=326)
            label(x+16,y+32,hint,17,MUTED,limit=385)
    label(55,901,"L 引理      T 定理      E 例子      P 命题      C 推论",16,MUTED)
    label(1346,901,"N 为最大输入长度，K 为公开统计的最大片段长度。",16,MUTED,"body","right")
    c.showPage()


def simple_node(x,y,text,w=122,col=TEAL):
    rect(x,y,w,38,tint(col,0.10),4)
    label(x+w/2,y+25,text,16,col,"bold","mid",w-12)


def two():
    top(2,"哪些结论真正共用了一段证明？",
        "对角线是该项结果用到的定理数，两项交叉处是它们共同用到的定理数。颜色越深，共享越多。空白表示 0。")
    sx,sy,h=188,232,42
    for j,k in enumerate(MAIN):
        col=INK if not j else COLORS[0 if j<6 else 1 if j<11 else 2]
        label(sx+j*h+h/2,sy-15,k,17,col,"mono","mid")
        label(55,sy+j*h+27,k,16,col,"mono")
        label(174,sy+j*h+27,NAMES[j],16,INK,"body","right",83)
        for i,t in enumerate(MAIN):
            val=r["claims"][k]["theorems"] if k==t else r["shared"].get(k+"-"+t,r["shared"].get(t+"-"+k))
            if val is None:
                raise ValueError((k,t))
            fill=INK if k==t else tint(TEAL,(min(0.98,0.05+0.90*(val/200)**0.53)) if val else 0.0)
            rect(sx+i*h,sy+j*h,h-2,h-2,fill,2)
            if val:
                label(sx+i*h+(h-2)/2,sy+j*h+26,val,16,"#FFFFFF" if val>=85 or k==t else INK,"mono","mid")
    label(55,896,"每一格都按声明名字去重。一次证明跨多个结论复用，不会在合计时重复计数。",16,MUTED,limit=756)
    line(846,205,846,890)
    label(882,226,"两组共享关系",23,INK,"bold")
    for i,(left,right,info) in enumerate([("T2","P5","都要构造公开计数相同的不同输入。"),("P5","T6","分词任务复用了判断赢家的证明。")]):
        y=283+91*i
        label(884,y,left+"  /  "+right,18,MUTED,"mono")
        n=r["shared"][left+"-"+right]
        label(1328,y,f"{n} 条",25,TEAL,"bold","right")
        label(885,y+31,info,17,INK)
    line(883,435,1335,435)
    label(882,477,"入口之间的实际调用",23,INK,"bold")
    label(883,510,"箭头从前提指向使用方，省去两条传递边。",16,MUTED)
    # Every drawn arrow has a recorded kernel dependency witness.
    shown={"L4-T2","T2-E3","T2-P5","T12-E13","P14-C15"}
    if set(r["dependency_paths"]) != shown | {"L4-E3","L4-P5"}:
        raise ValueError("diagram requires review")
    simple_node(884,571,"L4  证书",101)
    simple_node(1036,571,"T2  双尺度",118)
    simple_node(1200,542,"E3  实例",131)
    simple_node(1200,600,"P5  读出",131)
    edge([(985,590),(1035,590)],TEAL)
    edge([(1154,590),(1176,590),(1176,561),(1199,561)],TEAL)
    edge([(1154,590),(1176,590),(1176,619),(1199,619)],TEAL)
    simple_node(884,664,"T12  两种指数",178,OCHRE)
    simple_node(1149,664,"E13  分离实例",182,OCHRE)
    edge([(1062,683),(1148,683)],OCHRE)
    simple_node(884,726,"P14  有效互化",178,OCHRE)
    simple_node(1149,726,"C15  条件推论",182,RED)
    edge([(1062,745),(1148,745)],OCHRE)
    for i,text in enumerate(["一条箭头只表示调用过该组的某个入口。","共同使用基础引理也可能没有入口间的直接调用。","L1 提供统一解释。多条分支独立证明了各自的结论。"]):
        label(885,813+30*i,text,16,MUTED,limit=449)
    c.showPage()
def three():
    top(3,"定理 2 的上下界怎样接到一起？",
        "已知长度不超过 K 的每个连续片段出现了几次。要精确恢复自动机累计的整数得分，还要额外保存多少状态？")
    rect(54,198,1292,97,"#E8EFED",6)
    for j,word in enumerate(("00001000","00010000")):
        y=236+j*36
        for i,v in enumerate(word):
            if v=="1":
                rect(79+31*i,y-24,26,29,TEAL,3)
            label(92+31*i,y,v,23,"#FFFFFF" if v=="1" else INK,"mono","mid")
    label(375,236,"K = 4 时，这两段输入的公开计数完全相同。",22,INK,"bold")
    label(375,273,"从 1 开始编号，第一段的 1 在第 5 位，第二段在第 4 位。问“有几个 1 在偶数位”，答案分别是 0 和 1。",18,MUTED,limit=930)
    for i,(title,head,items) in enumerate([
        ("上界    找到一个存得下的实现","更新只看旧状态和新输入。",[
          ("公开表能消去哪部分差异？","observation_space","计数与终态相同，得分差必落在剩余空间。"),
          ("余下方向分成两类","window_read","h 个方向保留累计值，其余方向仅保留余数。"),
          ("检查每个停止时刻","correct_slots → upper","控制状态也计费，只在回答时读取公开表。")
        ]),
        ("下界    证明再少就一定答错","即使每步都能看公开表和长度。",[
          ("把有理方向变成实际输入","certificate_space → slow","一对闭合输入可实现该方向的某个正整数倍。"),
          ("把独立方向组合起来","grids","拼接后，公开统计仍相同，正确答案互不相同。"),
          ("不同答案必须占用不同状态","packed_cost","共用状态就会返回同一个答案，因此标签数有下限。")
        ])
    ]):
        x=54+666*i
        col=[TEAL,BLUE][i]
        label(x+3,345,title,24,col,"bold")
        label(x+3,379,head,18,MUTED)
        for j,(a,b,hint) in enumerate(items):
            y=428+104*j
            if j<2:
                edge([(x+16,y+15),(x+16,y+80)],tint(col,0.60))
            circle(x+16,y-6,15,col)
            label(x+16,y-1,str(j+1),15,"#FFFFFF","mono","mid")
            label(x+49,y,a,21,INK,"bold",limit=303)
            label(x+607,y,b,16,col,"mono","right",269)
            label(x+50,y+34,hint,17,MUTED,limit=552)
        edge([(x+16,650),(x+16,699),(x+314,699),(x+314,729)],col)
    rect(54,733,1292,161,INK,7)
    label(80,773,"上下界相遇",23,"#FFFFFF","bold")
    label(1320,771,"sandwich   →   optimal",17,"#ACDCD7","mono","right")
    x=80
    for s,size,dy in [("最小状态数与   (1 + N)",27,0),("h",18,-12),("   ×   (1 + N/K)",27,0),("r",18,-12),("K",13,-8),(" − h",18,-12),("   同阶",27,0)]:
        label(x,821+dy,s,size,"#FFFFFF","bold")
        x+=pdfmetrics.stringWidth(s,"bold",size)
    label(80,864,"h 是循环差的维数，另一项指数是剩余方向数。h > 0 时要求 N ≥ C · K，h = 0 时适用于所有正窗口。C 只取决于自动机。",18,"#DBE7ED",limit=1236)
    c.showPage()


def four():
    t,p=r["tree"],r["paper"]
    roots=sum(len(v["roots"]) for v in r["claims"].values())
    top(4,"一次完整构建，两个统计范围",
        f"全库按统一根文件导入的证明模块统计。论文按人工选定的 {roots} 个入口反向追踪实际调用，去重后再计算。")
    for j,(title,v) in enumerate([("证明模块",t["modules"]),("Lean 物理行",t["lines"]),("去注释和空行",t["code"]),("具名声明",t["named"]),("显式定理",t["theorems"])]):
        x=57+j*260
        label(x,221,title,18,MUTED)
        label(x,280,f"{v:,}",41,TEAL,"bold")
    line(54,306,W-54,306)
    label(55,353,"范围",18,MUTED,"bold")
    cols=[530,714,909,1110,1324]
    for x,k in zip(cols,["文件","总行数","代码行","声明数","定理数"]):
        label(x,353,k,18,MUTED,"bold","right")
    entries=[(key+"/",r["directories"][key]) for key in ("lean","independent","advanced")]
    entries += [("全库证明模块",t),("v001 编号结果所及",p)]
    for j,(name,d) in enumerate(entries):
        y=403+j*54
        if j>=3:
            rect(54,y-34,1292,51,tint(TEAL,0.12) if j==3 else tint(BLUE,0.09),4)
        ink=INK if j<3 else TEAL if j==3 else BLUE
        label(69,y,name,20,ink,"mono" if j<3 else "bold")
        for x,k in zip(cols,("modules","lines","code","named","theorems")):
            label(x,y,f"{d[k]:,}",21,ink,"mono" if j<3 else "bold","right")
        if j<3:
            line(55,y+15,1344,y+15)
    label(58,671,"最后一行按完整文件统计行数，按实际用到的声明统计定理数。它是全库的子集。",17,MUTED)
    info=[
        ("证明依赖",f"{r['module_imports']:,} 条直接导入，{t['direct']:,} 条具名声明间引用。经过 Lean 生成的中间项后，触达 {t['constants']:,} 个项目常量。"),
        ("计数口径",f"剔除 {t['comment']:,} 行纯注释和 {t['blank']:,} 个空行后，再去掉 {t['reports']:,} 行公理查询，剩 {t['code']-t['reports']:,} 行。根文件和回放器另计。"),
        ("核验边界","可达证明只用标准公理。C15 的算术假设仍需外部证明。Lean 没有覆盖全部运行成本和 PCR 实现。"),
    ]
    for i,(title,body) in enumerate(info):
        y=747+58*i
        label(58,y,title,19,INK,"bold")
        label(208,y,body,17,MUTED,limit=1127)
    c.showPage()


def five():
    top(5,"哪些证明超出了论文主线？",
        "按定理名去重。先归入 v001 所及的定理，再计入九组扩展单独用到的定理，最后列出其余定理。")
    total=r["tree"]["theorems"]
    x=54
    for key,title,color in (("paper","v001 涉及",TEAL),("extension_only","扩展新增",BLUE),("other","其余",MUTED)):
        number=r["partition"][key]["theorems"]
        width=1292*number/total
        rect(x,202,width-2,54,color)
        label(x+width/2,237,f"{title}   {number:,}",20,"#FFFFFF","bold","mid",width-18)
        x+=width
    label(55,292,"其余定理也参加了构建。这里按所选入口分类，不能据此判断某条定理是否有用。",17,MUTED)
    label(55,352,"例子   同一组固定计数器，能对应多大的内存差距？",25,INK,"bold")
    label(55,390,"允许 n 种事件，每次只加一个。查询只返回一个真假值。我们能构造一组任务，所有任务能用的固定线性计数器完全相同。",18,MUTED,limit=1274)
    rect(54,416,608,157,tint(OCHRE,0.094),6)
    rect(688,416,658,157,tint(TEAL,0.094),6)
    label(76,455,"固定线性计数器 + 有限控制",21,OCHRE,"bold")
    label(76,501,"全部任务都要求 n 个独立方向",26,INK,"bold",limit=559)
    label(76,542,"每类事件加各自的固定向量，必须区分所有计数向量。",17,MUTED,limit=561)
    label(710,455,"允许按当前状态决定如何更新",21,TEAL,"bold")
    label(710,501,"从一次到 n 次，每个增长指数都能出现",26,INK,"bold",limit=609)
    label(710,542,"若指数为 k，最少状态数随 (N + 1) 的 k 次方增长。",17,MUTED,limit=613)
    label(55,612,"所以，即使知道所有可行的固定计数器，也未必能算出一般在线机器的最省方案。",19,INK,"bold")
    label(1343,612,"MapBit.binary_full_interval",16,TEAL,"mono","right")
    line(54,645,W-54,645)
    label(55,691,"另外三组证明怎样落到数据工程？",24,INK,"bold")
    for j,(tag,title,body) in enumerate([
        ("E39","事先选择未来问题","对有序数据，只给可能的答案序列编号。"),
        ("E40","已知旧答案，增加新问题","只编码旧答案还不能确定的部分。"),
        ("E41","读写端采用不同编号","证明编号间可以互换，解出的答案一致。")]):
        x=55+440*j
        info=r["extensions"][tag]
        label(x,743,tag,17,BLUE,"mono")
        label(x+56,743,title,20,INK,"bold",limit=348)
        label(x,784,body,17,MUTED,limit=407)
        label(x,823,f"所及模块 {info['modules']} 个     复用在内共 {info['theorems']} 条定理",16,BLUE,limit=403)
    label(55,886,"三组证明验证了数学编码及编号转换。实际程序另做回放检查。存储、网络、输入解析和运行时间未纳入这些定理。",17,MUTED,limit=1276)
    c.showPage()

def main():
    global c,r
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--dir",type=Path,default=Path(__file__).resolve().parents[1]/"audit/generated")
    parser.add_argument("--body",default="C:/Windows/Fonts/msyh.ttc")
    parser.add_argument("--bold",default="C:/Windows/Fonts/msyhbd.ttc")
    parser.add_argument("--mono",default="C:/Windows/Fonts/consola.ttf")
    parser.add_argument("--preview",action="store_true",help="Export two PNG previews next to the PDF")
    args=parser.parse_args()
    for name in ("body","bold","mono"):
        pdfmetrics.registerFont(TTFont(name,getattr(args,name),subfontIndex=0))
    r=json.loads((args.dir/"semantic_index.json").read_text("utf-8"))
    out=args.dir/"theory-atlas-zh.pdf"
    c=Canvas(str(out),pagesize=(W,H),pageCompression=1,invariant=1)
    c.setTitle("语义状态最小化 | Lean 证明地图")
    c.setAuthor("Semantic State Minimization")
    c.setSubject("v001 的数学问题、实际证明依赖、核验边界与 Lean 规模")
    for fn in (one,two,three,four,five):
        fn()
    c.save()
    if args.preview:
        import pypdfium2 as pdfium
        doc=pdfium.PdfDocument(str(out))
        for i,name in enumerate(("theory-map-zh","theory-shared-zh")):
            doc[i].render(scale=1.35).to_pil().save(args.dir/(name+".png"))
        doc.close()


if __name__=="__main__":
    main()
