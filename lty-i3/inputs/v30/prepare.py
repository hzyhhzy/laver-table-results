"""Fetch pinned sources or pass a local codeload tarball. Only the selected Lean dependencies are written."""
from pathlib import Path
import sys, hashlib, urllib.request, io, tarfile
root = Path(__file__).resolve().parent
rev = '90b46bfe40481994ea73a3d79de9dd3b9ff8423b'
url = 'https://codeload.github.com/Rogerhu12/laver-reflection/tar.gz/' + rev
digest = '07328c60c3c8db74513307202e5aaffc0c3a1d4680549dff81d7660924456d7d'
data = Path(sys.argv[1]).read_bytes() if len(sys.argv)>1 else urllib.request.urlopen(url, timeout=150).read()
if hashlib.sha256(data).hexdigest() != digest:
    raise SystemExit('Unexpected upstream archive. Check commit and SHA256.')
archive = tarfile.open(fileobj=io.BytesIO(data), mode="r:gz")
prefix = 'laver-reflection-' + rev + '/'
def read(name):
    return archive.extractfile(prefix + name).read()
seen = set()
def take(module):
    if module in seen or module in ('Init','Std','F1PA.HuBase'): return
    assert module.startswith(('LT.', 'LTF.')) and all(s.isidentifier() for s in module.split('.'))
    seen.add(module)
    name = module.replace('.', '/') + '.lean'
    src = read(name)
    if module == 'LTF.B.FromTape.SourceRows':
        src = src.replace(b'import LTF.Integration.Compare', b'import F1PA.HuBase')
    if module == 'LTF.B.FromTape.SourceStable':
        src = src.replace(b'private theorem ', b'theorem ')
    for line in src.decode().splitlines():
        if line.startswith("import "):
            take(line.split()[1])
    out = root / name
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes(src)
for name in ('LTF.A.Henkin','LTF.A.ArithmeticNum','LTF.A.TapeDigits','LTF.A.HoldsCollection','LTF.A.TapeJoin','LTF.A.TapeClosure','LTF.Transfer.Finite','LTF.B.FromTape.SourceStable'):
    take(name)
data = read('src/Challenge/LaverReflectionChallenge.lean')
assert hashlib.sha256(data).hexdigest() == 'abd14eda4e3f2b13e8c96ea852a93514a241d77bd241fe3a6c3a7fe4d397247d'
src = data.decode().split("/-- Open challenge.")[0]
src = 'namespace LaverReflection' + src.split('namespace LaverReflection',1)[1] + "end LaverReflection\n"
assert src in read('LTF/Integration/Compare.lean').decode()
if 'sorry' in src or 'pa_equivalence' in src:
    raise SystemExit('Unexpected theorem in interface')
(root / 'F1PA/HuBase.lean').write_bytes(('-- Pinned upstream ' + rev + '\nimport LT.PA\n\n' + src).encode())
# This prefix proves exactly the slot, tape and substitution equations
# for the selected syntax. The rest compares other reflection sentences.
src = read('LTF/A/DirectBridge.lean').decode()
src = src[:src.index('theorem e_form')].split('/-!', 1)[1]
src = 'import F1PA.HuBase\nimport LTF.A.TapeClosure\nimport LTF.A.HoldsCollection\n\n/-!' + src
(root / 'LTF/A/SlotLaws.lean').write_text(src + 'end LTF.A.Model.Sequence\n', encoding='utf-8')

# Keep only the common logical and ZF readers. Neither choice nor the
# original embedding / huge-cardinal axiom rules are taken from this file.
s = read('LTF/HUGE/Decode.lean').decode()
s = s[s.index('open LTF.A.Model hiding'):s.index('private theorem m_embed')]
# Our checker has two arguments, so all ambient slot levels decrease by one.
import re
s = re.sub(r'(slot |Fin )([356789])\b', lambda m: m[1] + str(int(m[2])-1), s)
s = s.replace('private def ', 'def ').replace('private theorem ', 'theorem ')
s = ('import LTF.B.FromTape.SourceStable\nimport LTF.A.SlotLaws\n'
     'namespace LTF.B.FromTape.Readers\n' + s + 'end LTF.B.FromTape.Readers\n')
(root / 'LTF/B/FromTape/Readers.lean').write_text(s, encoding='utf-8')

# A separate, ZF-only instance of the finite pure-membership calculus.
# F1PA.Pure ties its six row types back to our literal checker.
take('LTF.B.Sound')
def get(part):
    return read('LTF/HUGE/' + part + '.lean').decode()
def put(part, text):
    out = root / 'LTF' / 'HUGE' / (part + '.lean')
    out.parent.mkdir(parents=True,exist_ok=True)
    out.write_text(text,encoding='utf8')
def between(txt,a,b):
    return txt[txt.index(a):txt.index(b,txt.index(a))]
nat = get('Natural')
put('Natural','import F1PA.Pure\n' +
    between(nat,'namespace LTF.HUGE.Finite','variable {M : Type}') + 'end LTF.HUGE.Finite\n')
f = get('Formation')
f = between(f,'namespace LTF.HUGE.Rows','theorem typedSucc')
f = f.replace('open LTF.EXPORT.Logical (left_lt right_lt child_lt)','')
put('Formation','import LTF.HUGE.Natural\n'+f+'end LTF.HUGE.Rows\n')
for name in ('Logic','Quantifiers','Rename','Condition','CompleteDiagram','Diagram','TermModel','Schema'):
    put(name, get(name))
e = get('Expressions')
e = ('import LTF.HUGE.Quantifiers\nnamespace LTF.HUGE.Standard\n' +
     between(e,'open LTF.B (Fm)','open LTF.EXPORT.SchemeCode') +
     'open LTF.HUGE.Rows LTF.HUGE.Finite\n' +
     between(e,'theorem impCode','theorem succCode') +
     between(e,'def Proved','theorem seedProof') +
     between(e,'theorem typed','#print axioms seedProof') + 'end LTF.HUGE.Standard\n')
put('Expressions',e)
c = get('Completeness').split('theorem seedOfModels')[0]
c = c.replace('the two full schemes and choice','and the two full schemes')
c = c.replace('  choiceFunction : TrueIn r AC\n','').replace(',d.models choice','')
c = c.replace('ZFC','PureZF').replace('zfc','pureZF')
put('Completeness',c+'end LTF.HUGE.Standard\n')
v = get('Set/Interpret').replace('import LTF.HUGE.Set.Ground','import LTF.HUGE.Completeness')
v = v.replace('open LTF.EXPORT.SchemeCode (read)','')
v = v.replace('read (t 0)','F1PA.StdN.val F1PA.StdN.empty (t 0)')
put('Set/Interpret',v)

# Evaluation records. Use the saturation / truth-table lemmas, without
# importing the comparison statement or any result about reflection.
take('LTF.H.EvalRows')
take('LTF.A.Table')
seen.add('LTF.H.Decode')
dec = read('LTF/H/Decode.lean').decode()
dec = dec.replace('import LTF.Integration.Compare','import F1PA.HuBase')
dec = dec[:dec.index('private theorem read_tape')] + between(dec,'private theorem m_arr','private def finalRow')
(root/'LTF/H/Decode.lean').write_text(dec+'end LTF.H\n',encoding='utf8')
take('LTF.H.WriteMatrix')
take('LTF.H.Saturate')
wr = read('LTF/H/WriteTruth.lean').decode()
wr = ('import LTF.H.WriteMatrix\nimport LTF.H.Saturate\nimport LTF.A.Table\n'
      'namespace LTF.H\nopen LTF.A.Model\nvariable {M : Type} [Ops M] [IsPA M] {b a : M}\n'
       +between(wr,'def Payload','private theorem test_truth')
       +between(wr,'theorem Payload.trace','theorem close_truth')+'end LTF.H\n')
(root/'LTF/H/Payload.lean').write_text(wr,encoding='utf8')
print('Prepared pinned sources for', rev)
