"""Lines of Lean that are neither blank nor comment, and bytes."""
import sys,re
for p in sys.argv[1:]:
    s=open(p,encoding='utf8').read(); t=re.sub(r'/-.*?-/','',s,flags=re.S); t=re.sub(r'--.*','',t); L=[l for l in t.split('\n') if l.strip()]
    print(f"{p.split('/')[-1]:28s} lines {s.count(chr(10)):6d}  code lines {len(L):6d}  bytes {len(s.encode()):7d}  code chars {sum(len(l.strip()) for l in L):7d}  decls {len(re.findall(r'^(?:private |noncomputable |@.*? )*(?:theorem|lemma|def) ',t,flags=re.M))}")
