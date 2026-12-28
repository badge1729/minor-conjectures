"""Check the dependency pins, Lean source, and axiom set.

Run from the distributed directory with prebuilt Mathlib dependencies.
By default use .lake/packages. Pass --packages PATH to reuse a matching cache.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def read(p):
    return json.loads(p.read_text(encoding="utf-8-sig"))

def require(ok, msg):
    if not ok:
        raise SystemExit(msg)

def run(cmd, env=None, cwd=ROOT):
    p=subprocess.run(cmd, cwd=cwd, env=env, text=True, encoding="utf-8",
                     capture_output=True)
    if p.returncode:
        sys.stderr.write(p.stdout+p.stderr)
        raise SystemExit(p.returncode)
    return p.stdout

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages",type=Path,default=ROOT/".lake/packages")
    args=parser.parse_args()
    version=run(["lean","--version"]).strip()
    require("version 4.34.1," in version,"Expected Lean 4.34.1")
    print(version)
    libs=[]
    packages=args.packages.resolve()
    for spec in read(ROOT/"lake-manifest.json")["packages"]:
        directory=packages/spec["name"]
        rev=run(["git","rev-parse","HEAD"],cwd=directory).strip()
        require(rev==spec["rev"],"Unexpected dependency revision for "+spec["name"])
        print(spec["name"],rev)
        libs.append(directory/".lake/build/lib/lean")
    with TemporaryDirectory(prefix=".verify-",dir=ROOT) as tmp:
        out=Path(tmp)
        env=os.environ.copy()
        env["LEAN_PATH"]=os.pathsep.join(map(str,[out,*libs]))
        env["LEAN_NUM_THREADS"]="1"
        # Check exactly the exported bytes and produce a fresh module.
        cmd=["lean","-j1","-M","3500","-R",str(ROOT)]
        log=run(cmd+["-o",str(out/"Proof.olean"),str(ROOT/"Proof.lean")],env)
        report=run(cmd+[str(ROOT/"Audit.lean")],env)
        print(log.rstrip())
        print(report.rstrip())
        require("sorryAx" not in log+report and "declaration uses 'sorry'" not in log+report,
                "Incomplete declaration")
        checks=re.findall(r"^#print axioms (\S+)",(ROOT/"Audit.lean").read_text(encoding="utf-8"),re.M)
        got=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",report)
        require(checks and "FrancisTypeIII" in checks and checks==[x for x,_ in got],"Missing audit entries")
        for name, axioms in got:
            require({x.strip() for x in axioms.split(",")}<=ALLOWED,"Extra axiom in "+name)
        print("Fresh Lean compilation and assumption audit passed.")

if __name__=="__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    main()
