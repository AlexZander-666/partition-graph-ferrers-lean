"""Cold rebuild with read-only pinned dependencies and exact per-module LeanChecker replay.
Usage: python3 -IB verify.py new-subdirectory --packages PATH --toolchain PATH.
All files are created below the designated fresh directory. Requires Python 3.10+, Linux.
"""
import argparse,datetime,hashlib,json,os,platform,re,resource,shutil,subprocess,sys,time
from pathlib import Path
if not __debug__: raise RuntimeError("enable assertions")
base=Path(__file__).resolve().parent
a=argparse.ArgumentParser()
a.add_argument('directory')
a.add_argument('--packages',type=Path,required=True)
a.add_argument('--toolchain',type=Path,required=True)
args=a.parse_args()
pkgs=args.packages.resolve(strict=True)
tool=args.toolchain.resolve(strict=True)
work=Path(args.directory).resolve()
if not work.is_relative_to(Path.cwd().resolve()) or work.exists(): raise ValueError('need fresh subdirectory')
work.mkdir(mode=0o700)
out=work/'lib'
out.mkdir()
log=work/'log'
log.mkdir()
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def utc(): return datetime.datetime.now(datetime.timezone.utc).isoformat()
def note(*msg):
    with (work/'summary.log').open('a') as f: print(utc(),*msg,file=f)
    print(utc(),*msg,flush=True)
mods=(base/'modules').read_text().splitlines()+['Audit']
assert len(set(mods))==len(mods) and all(re.fullmatch(r'[A-Za-z][A-Za-z0-9]*',n) for n in mods)
names=[n+'.lean' for n in mods]+['lean-toolchain','lakefile.toml','lake-manifest.json','modules','verify.py']
assert sorted(f.name for f in base.glob('*.lean'))==sorted(n+'.lean' for n in mods)
for n in names: shutil.copy2(base/n,work/n)
sums={n:sha(base/n) for n in names}
with (work/'source.sha256').open('w') as f:
    for n in names: print(sums[n],' '+n,file=f)
note('source manifest',sha(work/'source.sha256'),platform.machine(),platform.system(),platform.release())
cpus=os.sched_getaffinity(0)
os.sched_setaffinity(0,{min(cpus)})
note('affinity',os.sched_getaffinity(0),'python',sys.version.split()[0])
env={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_', 'LAKE_'))}
env.update(GIT_OPTIONAL_LOCKS='0',LEAN_NUM_THREADS='1',TMPDIR=str(work),
           PATH=str(tool/'bin')+':'+env['PATH'],XDG_CACHE_HOME=str(work/'cache'))
def git(path,*cmd):
    return subprocess.check_output(['git','--no-optional-locks','-C',str(path),*cmd],cwd=work,env=env,text=True).strip()
m=json.loads((work/'lake-manifest.json').read_text())
libpaths=[]
def checkpins():
    for spec in m['packages']:
        assert spec['type']=='git'
        repo=pkgs/spec['name']
        rev=git(repo,'rev-parse','HEAD')
        assert rev==spec['rev'] and not git(repo,'status','--porcelain','--untracked-files=no'),spec['name']
        note('PIN',spec['name'],rev)
        lib=repo/'.lake/build/lib/lean'
        if lib.is_dir() and lib not in libpaths:libpaths.append(lib)
checkpins()
assert (pkgs/'mathlib/lean-toolchain').read_text().strip()==(work/'lean-toolchain').read_text().strip()
env['LEAN_PATH']=os.pathsep.join(map(str,[out]+libpaths))
def run(tag,args):
    cmd=[str(tool/'bin'/'lean'),*args]
    begin=time.monotonic()
    prev=resource.getrusage(resource.RUSAGE_CHILDREN)
    p=subprocess.run(cmd,cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    used=resource.getrusage(resource.RUSAGE_CHILDREN)
    raw=p.stdout.decode()
    (log/(tag+'.txt')).write_bytes(p.stdout)
    note(tag,'rc',p.returncode,'wall',round(time.monotonic()-begin,3),'cpu',
         round(used.ru_utime+used.ru_stime-prev.ru_utime-prev.ru_stime,3),'rssKiB_to_date',
         used.ru_maxrss,'cmd',*cmd)
    if p.returncode!=0: print(raw[:2500],flush=True);raise SystemExit(p.returncode)
    return raw
version=run('Version',['--version']).strip()
assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
note(version,'LeanChecker source',sha(tool/'src/lean/LeanChecker.lean'))
opts=['-j1','-DwarningAsError=true']
for n in mods:
    src=(work/(n+'.lean')).read_text()
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b',src),n
    raw=run('build-'+n,opts+['-o','lib/'+n+'.olean',n+'.lean'])
    assert 'sorryAx' not in raw
audit=(work/'Audit.lean').read_text() + "\n" + (work/'Readback.lean').read_text()
raw += "\n" + (log/'build-Readback.txt').read_text()
targets=re.findall(r'^#print axioms (\S+)\s*$',audit,re.M)
explicit=[]
for mod in mods:
    text=(work/(mod+'.lean')).read_text()
    decls=re.findall(r"^(?:@\[simp\] )?(?:noncomputable )?(?:theorem|def|abbrev|instance|structure) ([\w.']+)",text,re.M)
    explicit.extend(('Readback.' if mod=='Readback' else 'P10.')+n for n in decls)
assert explicit==targets and len(targets)==268
def validate(raw):
    entries=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",raw,re.M)
    assert len(entries)==len(targets)==len(set(targets)) and [k for k,v in entries]==targets
    for k,v in entries:
        assert not ({s.strip() for s in v.split(',') if s.strip()}-{'propext','Classical.choice','Quot.sound'}),k
    assert all('P10.'+n in targets for n in ('conjecture_6_1','literal_6_1','square_stability',
        'product_stability','square_difference','product_difference','edges_unordered','regular_equiv'))
validate(raw)
for test in [raw.replace('propext','sorryAx',1),raw[:raw.rfind("'P10.")],raw+raw]:
    try: validate(test)
    except AssertionError: pass
    else: raise AssertionError('bad audit accepted')
note('AXIOMS',len(targets),'accepted. Deliberate mutation, truncation, duplication rejected.')
for n in mods:
    helper=work/'ReplayOne.lean'
    helper.write_text('import LeanChecker\n#eval do\n  Lean.initSearchPath (← Lean.findSysroot)\n  replayFromImports \x60'+n+'\n')
    run('replay-'+n,opts+[helper.name])
checkpins()
assert all(sha(work/n)==h==sha(base/n) for n,h in sums.items())
note('PASS',len(mods),'fresh modules, exact replay,',len(targets),'public declarations; source and pins unchanged')

contract = work/'Contract.lean'
contract.write_text("import Readback\nexample : Readback.Original := Readback.original\n#print axioms Readback.original\n")
run('contract',opts+[contract.name])
mutants = {
    "WrongConstant": """import Readback
example (h : ℕ) :
    P10.edges ((h+1)^2+h) = P10.edges ((h+2)^2+h) + (2*h^2 + h + 2) :=
  P10.square_difference h
""",
    "WrongThreshold": """import Readback
example : P10.Iso 3 7 := P10.product_stability 1 1 2 (by decide) (by decide)
"""
}
for name, text in mutants.items():
    (work/(name+".lean")).write_text(text)
    proc=subprocess.run([str(tool/'bin'/'lean'),*opts,name+".lean"],cwd=work,env=env,
                        stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (log/(name+'.txt')).write_bytes(proc.stdout)
    err=proc.stdout.decode()
    assert proc.returncode==1
    note(name,"expected rejection",proc.returncode)
    assert name+".lean:" in err and "error" in err and "unknown module" not in err.lower()
    if name == "WrongConstant":
        assert "square_difference" in err and "mismatch" in err.lower()
    else:
        assert "decide" in err and "≤" in err
note('PASS contract and negative controls')
