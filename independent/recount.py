"""Independently recount Lean sources and propagate all claim labels to a fixed point.

Run from any directory. Uses standard Python only. The proof exports and the
curated list of anchor names are inputs. It makes no inference about whether
the mathematical interpretation of an anchor matches the prose of the paper.
"""
from pathlib import Path
from collections import defaultdict, Counter
from hashlib import sha256
import csv, re, json

if not __debug__:
    raise SystemExit("Recount needs assertions enabled. Omit -O.")
root = Path(__file__).resolve().parents[1]
exp = root/'audit/generated'
read = lambda key:json.loads((exp/(key+'.json')).read_text('utf-8'))
semantic = read('semantic_index')
decls = read('dependency_tree')['declarations']
store = {row['name']:row for row in read('kernel_graph')['constants']}
rows = list(csv.DictReader((exp/'lean_modules.csv').open('r',newline='',encoding='utf-8')))
files = {root/x['path']:x for x in rows}
assert len(rows)==len(files)
imps = [s.split()[1] for s in (exp/'ProofTree.lean').read_text().splitlines() if s.startswith('import ')]
assert len(set(imps))==len(imps)==len(files)+1
assert sorted(set(imps)-{'Lean'})==sorted(f.stem for f in files)
directory = {p for d in ('lean','independent','advanced') for p in (root/d).glob('*.lean')}
assert directory-set(files)=={root/'independent/OrderedReplay.lean'}
kind = {r['name']:r['kind'] for r in decls}
library_theorems = {name for name,k in kind.items() if k in ('theorem','lemma')}
text = {p:p.read_text() for p in files}
total = Counter()
pattern=re.compile(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"|\n|.',re.DOTALL)
for p,s in text.items():
    assert sha256(s.encode()).hexdigest()==files[p]['sha256']
    # Independent scanner splitting block comments as a token stream.
    order=0
    clean=[]
    i=0
    while i<len(s):
        if order:
            if s.startswith('/-',i): order+=1;i+=2
            elif s.startswith('-/',i): order-=1;i+=2
            else:
                if s[i]=='\n': clean.append('\n')
                i+=1
        else:
            token=pattern.match(s,i)
            if not token: raise ValueError((p,i))
            i=token.end()
            w=token[0]
            if w=='/-': order=1
            elif w.startswith('--'): pass
            else: clean.append(w)
    assert order==0
    pure=''.join(clean)
    stats=Counter(lines=len(s.splitlines()),code=sum(bool(l.strip()) for l in pure.splitlines()),
                  blank=sum(not l.strip() for l in s.splitlines()),
                  reports=len(re.findall(r'^\s*#print\s+axioms\b',pure,re.M)),
                  theorems=len(re.findall(r'^\s*(?:@\[[^\]\n]+\]\s*)*(?:(?:private|noncomputable|protected|local)\s+)*(?:lemma|theorem)\s',pure,re.M)))
    stats['comment']=stats['lines']-stats['code']-stats['blank']
    assert all(files[p][k]==str(v) for k,v in stats.items()),(p,stats,files[p])
    assert not re.search(r'\b(sorry|admit|sorryAx|native_decide|implemented_by)\b|^\s*axiom\s',pure,re.M),p
    total.update(stats)
assert total['theorems']==len(library_theorems)
for n in total:
    assert total[n]==semantic['tree'][n]
assert len(decls)==len(kind) and len(decls)==semantic['tree']['named']
assert all(s['name'].split('.')[-1] in text[root/s['file']].splitlines()[s['line']-1] for s in decls)
# Propagate one bit per anchor group over the entire project graph until unchanged.
# This deliberately avoids a DFS per result and makes no acyclicity assumption.
bits=dict.fromkeys(store,0)
bits.update(dict.fromkeys(kind,1))
groups=semantic['claims']|semantic['extensions']
tags=list(groups)
assert len(set(tags))==len(tags)
for j,tag in enumerate(tags):
    for n in groups[tag]['roots']:
        if tag in semantic['claims']:
            assert n in library_theorems,n
        else:
            assert n in kind and (n in library_theorems or n in {
                'SSM.OrderedWorkload.Runs.codec','SSM.OrderedWorkload.Conditional.change',
                'SSM.OrderedWorkload.Wire.ordinaryPermutation','SSM.OrderedWorkload.Wire.conditionalPermutation'}),n
        bits[n]|=2<<j
edges=[(n,a) for n,info in store.items() for a in info['dependencies'] if a in store]
rounds=0
again=True
while again:
    again=False
    rounds+=1
    for x,y in edges:
        b=bits[y]|bits[x]
        if b!=bits[y]: bits[y]=b;again=True
paper = sum(2<<i for i,k in enumerate(tags) if k in semantic['claims'])
ext = sum(2<<i for i,k in enumerate(tags) if k in semantic['extensions'])
for key,mask in [('tree',1),('paper',paper),*((tag,2<<i) for i,tag in enumerate(tags))]:
    scope={x for x in bits if bits[x]&mask}
    mods={store[x]['module'] for x in scope}
    data=semantic.get(key,groups.get(key))
    calc={'modules':len(mods),'constants':len(scope),'named':len(scope&kind.keys()),
      'theorems':len(scope&library_theorems),'kernel_edges':sum(x in scope for x,y in edges)}
    assert all(data[k]==v for k,v in calc.items()),(key,data,calc)
    if key=='tree':
        assert scope=={x for x,v in store.items() if v['reachable_from_source']}
        assert sorted({a for x in scope for a in store[x]['transitive_axioms']})==['Classical.choice','Quot.sound','propext']
assert len(semantic["claims"]) == 15 and len(semantic["extensions"]) == 9
assert len(semantic["shared"]) == 15 * 14 // 2
assert set(semantic["names"]) == set(kind)
for p,t in semantic['names'].items():
    assert sorted(t['used_by'])==sorted(k for i,k in enumerate(tags) if bits[p]&(2<<i) and k in semantic['claims'])
    assert sorted(t['extension_users'])==sorted(k for i,k in enumerate(tags) if bits[p]&(2<<i) and k in semantic['extensions'])
for key,t in semantic['shared'].items():
    a,b=key.split('-')
    assert t==sum((bits[x]&(2<<tags.index(a))!=0) and (bits[x]&(2<<tags.index(b))!=0) for x in library_theorems)
for path in list(semantic['dependency_paths'].values())+semantic['detail_paths']:
    assert all(x in store[y]['dependencies'] for x,y in zip(path,path[1:]))
for p,row in files.items():
    bits_in_module=0
    for x,node in store.items():
        if node['module']==p.stem:
            bits_in_module|=bits[x]
    for key,subset in [('used_by','claims'),('extension_users','extensions')]:
        expected={k for i,k in enumerate(tags) if bits_in_module&(2<<i) and k in semantic[subset]}
        assert expected==set(row[key].split()),(p,key)
    ts=[x for x in library_theorems if store[x]['module']==p.stem]
    assert len(ts)==int(row['theorems'])
    assert sum(bool(bits[x]&paper) for x in ts)==int(row['paper_theorems'])
    assert sum(bool(bits[x]&ext) and not bits[x]&paper for x in ts)==int(row['extension_only_theorems'])
    assert sum(not (bits[x]&(paper|ext)) for x in ts)==int(row['other_theorems'])
print(json.dumps(dict(scope="independent scan and fixed point",modules=len(files),named=len(kind),
        physical_lines=total['lines'],code=total['code'],blank=total['blank'],comments=total['comment'],
        reports=total['reports'],theorems=total['theorems'],groups=len(tags),rounds=rounds,
        paper_roots=sum(len(v['roots']) for v in semantic['claims'].values()),
        extension_roots=sum(len(v['roots']) for v in semantic['extensions'].values()),
        paper_theorems=sum(bool(bits[x]&paper) for x in library_theorems),
        extension_only=sum(bool(bits[x]&ext) and not bits[x]&paper for x in library_theorems),
        other=sum(not (bits[x]&(paper|ext)) for x in library_theorems),
        matrix_pairs=len(semantic['shared']),witnesses=len(semantic['dependency_paths'])+len(semantic['detail_paths']),
        reachable=sum(bool(v&1) for v in bits.values()),digest=semantic['source_digest']),indent=2))
