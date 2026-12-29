"""Compare all six numerical tables with independent calculations."""
if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all checks are enabled.")

import re
from itertools import product
from pathlib import Path
import sys
import zipfile
import terminals as t
import lifts
import fourcut

def clean(cell):
    cell = cell.strip().replace(r"\(", "").replace(r"\)", "")
    cell = cell.replace(r"\,", "").replace(r"\to", ">")
    cell = cell.replace(r"\word", "").replace("{","").replace("}","")
    return cell.replace("--", "-").replace(" ", "")

def read_tables(tex):
    for block in re.findall(r"\\begin\{tabular\}[^\n]*\n(.*?)\\end\{tabular\}", tex, re.S):
        lines = block.split(r"\midrule")[1].splitlines()
        yield [[clean(cell) for cell in x[:-2].split("&")]
               for x in lines if x.endswith(r"\\") and "&" in x]

def expand(pattern):
    return product(*(range(2) if c=="*" else [int(c)] for c in pattern))

def no_step_tests(P, J, H):
    # Independent reading of the displayed no-step tests as conditions on bits.
    a,b,c,d,p = H
    bad = {"01": c!=d, "02": b==1 and d==0, "03": b==c==0,
           "12": a==1 and d==0, "13": a==c==0}
    out = {s for s,violates in bad.items() if violates and tuple(map(int,s)) in P}
    for i,phase in enumerate((1-a,1-b,1-c,d)):
        signs = (0,0,phase,1-phase,p^(J*phase))
        N = t.neighbours(P,i)
        for z in t.minority(signs,i):
            if N and z not in N:
                out.add(str(i)+">"+str(z))
    return out

def reverse_screen(R):
    expected = {}
    perm = (3,2,0,1,4)
    for P,Q in t.possibilities():
        for key in t.columns:
            J,p,r = map(int,key)
            for abcd in product((0,1), repeat=4):
                H = abcd+(p,)
                rejected = any(">" not in s for s in no_step_tests(P,J,H))
                assert rejected != t.no_step(P,J,H+(r,),False)
                possible = t.wanted[t.names(P)][1].split()[t.columns.index(key)]
                if rejected or possible=="-" or (0,1) not in P:
                    continue
                if any(c!="*" and int(c)!=h for c,h in zip(possible,abcd)):
                    continue
                T = frozenset(tuple(sorted((perm.index(i),perm.index(j)))) for i,j in Q)
                a,b,c,d = abcd
                idx = (t.names(P),key,t.word(abcd),t.names(T))
                tests = no_step_tests(T,J,(d,1-c,a,1-b,r))
                expected[idx] = tests or {"below"}
    seen = set()
    for P,col,bits,T,test in R:
        for jpr,abcd in product(expand(col),expand(bits)):
            idx = (P.replace(",","."), t.word(jpr), t.word(abcd), T.replace(",","."))
            assert idx not in seen and test in expected[idx], (idx,test)
            seen.add(idx)
    assert seen == set(expected)
    print("Reverse screen:",len(seen),"expanded rows and all indicated witnesses checked.")

def paper(tex):
    D, P, R, cap, rect = read_tables(tex)
    pairs = []
    for col,h,*row in D:
        if col:
            key = col
        assert t.rows[key][int(h)] == " ".join(row)
        pairs.append((key,h))
    assert pairs == list(product(t.columns,"01"))
    assert len(P) == len(t.wanted)
    assert {name.replace(",","."):(q.replace(",",".")," ".join(v))
            for name,q,*v in P} == t.wanted
    reverse_screen(R)
    lines = []
    for h,retained,desc in cap:
        holes = h.replace("or","")
        for i in ("2","3") if "i" in retained else ("",):
            if retained != "all":
                letters = retained.replace("i",i).replace(",","")
                minority = desc[-1] if desc.startswith("minority") else ""
                sign = lambda a: ("+" if h!="v" or a==minority else "-") if a in letters else "."
                assert desc == ("minority1" if h=="v" else "uniform")
                lines.append((h,"".join(sign(j) for j in "01234")))
            else:
                assert holes in ("u","w")
                for pattern in desc.split("or"):
                    key = "".join(c for c in pattern if c in "+-")
                    assert len(key)==5
                    lines.append((holes, key))
    assert set(lines) == lifts.check_cap() and len(lines)==12
    got = {}
    for typ,sv,data in rect:
        if typ:
            code = {r"\alpha":"03142", r"\beta":"14203"}[typ]
        if sv:
            s = int(sv)
        triples = re.findall(r"(\d+)\[(\d+),(\d+)\]",data)
        assert "".join(m+"["+x+","+z+"]" for m,x,z in triples) == data
        got.setdefault((code,s),[]).extend(tup for triple in triples for tup in triple)
    assert got == {key:val.split() for key,val in fourcut.rectangles.items()}
    codes, boundary = tex.split(r"\begin{array}{c|cccc}")[-1].split(r"\end{array}")[0].strip().splitlines()
    def elements(line):
        return [s.strip().replace(r"\bb{","").replace("}","") for s in line.split("&")[1:]]
    entries = [s.replace(r"\alpha","03142").replace(r"\beta","14203")
               for s in elements(codes.split(r"\\")[0])]
    assert dict(zip(entries,elements(boundary))) == fourcut.both
    print("Table input agrees with the minority, palette, reverse, path and Petersen tables.")

def main():
    root = Path(__file__).resolve().parents[1]
    if len(sys.argv)>2:
        raise SystemExit("Usage: python3 checks/verify.py [source.tex or source.zip]")
    src = Path(sys.argv[1]) if len(sys.argv)==2 else root / "tables.txt"
    if zipfile.is_zipfile(src):
        with zipfile.ZipFile(src) as z:
            files=[f for f in z.infolist() if f.filename.endswith(".tex")]
            if len(files)!=1 or files[0].file_size>2000000:
                raise ValueError("Expected the single GP V.9 source file.")
            text=z.read(files[0]).decode("utf-8")
    else:
        text=src.read_text(encoding="utf-8")
    t.run()
    paper(text)
    fourcut.run()
    for n in (3,5,7,9,11):
        lifts.check_slide(n)
    print("All checks passed.")

if __name__ == "__main__":
    main()
