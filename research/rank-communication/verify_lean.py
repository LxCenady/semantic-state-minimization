"""Clean Lean build in a *new* directory. Pass only Mathlib/dependencies on LEAN_PATH.
Python 3.9+. Lean 4.19.0. No evaluation of project-generated native code required.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

BASE = Path(__file__).resolve().parent
SRC = BASE / "lean"
def sha(data):
    return hashlib.sha256(data).hexdigest()

def require(ok, why):
    if not ok:
        raise RuntimeError(why)

def dep_info():
    sources = {p.stem: p.read_bytes().replace(b"\r\n",b"\n")
               for p in sorted(SRC.glob("E84*.lean"))}
    graph,info = {},{}
    for mod,data in sources.items():
        s = data.decode("utf8")
        code = re.sub(r"/-.*?-/|--[^\n]*", "", s, flags=re.S)
        reject = re.findall(r"\b(?:axiom|admit|sorry|native_decide|unsafe|implemented_by|extern|run_cmd|initialize|opaque)\b",code)
        require(not reject, (mod,reject))
        imports = re.findall(r"^import\s+(\S+)",code,flags=re.M)
        require(imports and all(x.startswith("Mathlib.") or x in sources for x in imports), mod)
        graph[mod] = set(imports).intersection(sources)
        info[mod] = dict(sha256=sha(data),imports=imports,lines=len(s.splitlines()),
            statements=len(re.findall(r"^\s*(?:@\[[^\n]+\]\s*)?(?:(?:private|protected)\s+)?(?:theorem|lemma)\b",code,re.M)))
    def visit(m):
        if m not in need:
            need.add(m)
            for n in graph[m]:
                visit(n)
    need=set()
    visit("E84All")
    require(need == set(sources), sorted(set(sources)-need))
    need=set()
    visit("E84Precision")
    return sources,graph,info,need

def main():
    a = argparse.ArgumentParser()
    a.add_argument("workspace",type=Path)
    a.add_argument("--jobs",type=int,default=2)
    opt = a.parse_args()
    require(sys.flags.optimize == 0,"use Python without -O")
    root=opt.workspace.resolve()
    root.mkdir(parents=True,exist_ok=False)
    out = root/"results"
    out.mkdir()
    env=os.environ.copy()
    dirs=[str(Path(d).resolve()) for d in env.get("LEAN_PATH","").split(os.pathsep) if d]
    require(all(not list(Path(d).glob("E84*.olean")) for d in dirs),"remove prebuilt E84 from LEAN_PATH")
    env.update(LEAN_PATH=os.pathsep.join([str(root)]+dirs),LEAN_NUM_THREADS="1")
    ver=subprocess.check_output(["lean","--version"],env=env,cwd=root,text=True).strip()
    require("version 4.19.0," in ver,ver)
    sources,graph,info,longpath = dep_info()
    precision = subprocess.check_output([sys.executable,str(BASE/"precision.py")],cwd=root)
    require(precision.replace(b"\r\n",b"\n")==sources["E84Precision"],"precision source is stale")
    for m,data in sources.items():
        (root/(m+".lean")).write_bytes(data)
    audit=(SRC/"Audit.lean").read_bytes().replace(b"\r\n",b"\n")
    (root/"Audit.lean").write_bytes(audit)
    def run(m):
        start=time.monotonic()
        args=["lean","-j1"]
        if m!="Audit": args+=["-o",m+".olean"]
        res=subprocess.run(args+[m+".lean"],cwd=root,env=env,stderr=subprocess.STDOUT,stdout=subprocess.PIPE)
        (root/(m+".log")).write_bytes(res.stdout)
        report=res.stdout.decode("utf8")
        require(res.returncode==0 and "warning:" not in report and "error:" not in report,
                f"{m} failed, inspect {m}.log\n"+report[:1200])
        print(m,"ok",round(time.monotonic()-start,2),"s",flush=True)
        return report
    remaining=set(sources)
    done=set()
    active={}
    with ThreadPoolExecutor(max_workers=opt.jobs) as pool:
        while remaining or active:
            ready=sorted((m for m in remaining if graph[m]<=done),key=lambda m:(m not in longpath,m))
            for m in ready[:opt.jobs-len(active)]:
                remaining.remove(m)
                active[pool.submit(run,m)]=m
            require(active,"circular dependency")
            for f in wait(active,return_when=FIRST_COMPLETED).done:
                f.result()
                done.add(active.pop(f))
    report=run("Audit")
    mods,ax,roots=set(),set(),None
    for row in report.splitlines():
        t=row.split("\t")
        if t[0]=="MOD":
            _,m,allc,safe,thm=t
            require(m not in mods,m)
            mods.add(m)
            info[m].update(constants=int(allc),safe=int(safe),safe_theorems=int(thm))
        elif t[0]=="AX": ax.add(t[1])
        elif t[0]=="ROOTS": roots=int(t[1])
    require(ax=={"propext","Classical.choice","Quot.sound"},ax)
    require(mods==set(sources),mods.symmetric_difference(sources))
    require(roots==sum(r["safe"] for r in info.values()),"root count")
    require(sources==dep_info()[0],"sources changed during build")
    require(audit==(SRC/"Audit.lean").read_bytes().replace(b"\r\n",b"\n"),"auditor changed")
    total={k:sum(r[k] for r in info.values()) for k in
           ["lines","statements","constants","safe","safe_theorems"]}
    result=dict(lean=ver,clean_build=True,modules=len(sources),total=total,
                generated="E84Precision",axioms=sorted(ax),audit_sha256=sha(audit),
                individually_printed=re.findall(r"#print axioms (\S+)",audit.decode()),
                file=info)
    (out/"lean.json").write_text(json.dumps(result,indent=2)+"\n")
    (out/"axioms.txt").write_text(report)
    print(json.dumps([ver,len(mods),total,sorted(ax)]),flush=True)

if __name__=="__main__":
    main()
