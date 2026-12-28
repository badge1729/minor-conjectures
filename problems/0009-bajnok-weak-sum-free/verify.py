"""Replay the local Lean modules from source using compiled, pinned dependencies."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
LAYERS = [
    "Basic",
    "Defect Atom",
    "Normalize Character Descent",
    "Section Structure Lower Tiling Parameters",
    "Bounds",
    "Obstructions",
    "Proof",
    "Audit",
]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake/packages",
                        help="Lake package directory with precompiled pinned dependencies")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    packages = args.packages.resolve()
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip()
    if "version " + toolchain.split(":v")[-1] + "," not in version:
        raise SystemExit(f"Expected {toolchain}, found {version}")
    print(version)
    libs = []
    for spec in manifest["packages"]:
        path = packages / spec["name"]
        rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True).strip()
        if rev != spec["rev"]:
            raise SystemExit(f"Unexpected revision for {spec['name']}")
        libs.append(path / ".lake/build/lib/lean")
        print("dependency", spec["name"], rev)
    with tempfile.TemporaryDirectory(prefix="replay-", dir=ROOT) as d:
        out = Path(d)
        (out / "WeakSum").mkdir()
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *libs]))
        env["LEAN_NUM_THREADS"] = "2"

        def compile_file(name):
            module = name if name in ("Proof", "Audit") else "WeakSum/" + name
            src = ROOT / (module + ".lean")
            dest = out / (module + ".olean")
            code = src.read_bytes()
            cmd = ["lean", "-j2", "-R", ".", "-o", str(dest), module + ".lean"]
            proc = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, encoding="utf-8")
            if proc.returncode or "warning:" in proc.stdout or "sorryAx" in proc.stdout:
                raise RuntimeError(f"{module} failed\n{proc.stdout}")
            if name == "Audit":
                names = re.findall(r"^#print axioms (\S+)", code.decode("utf-8"), re.M)
                results = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", proc.stdout)
                if not names or [n for n, _ in results] != names:
                    raise RuntimeError(f"Incomplete audit\n{proc.stdout}")
                if any(set(a.split(", ")) - AXIOMS for _, a in results):
                    raise RuntimeError(f"Unexpected axiom\n{proc.stdout}")
            return f"PASS {module}.lean {sha256(code).hexdigest()}\n" + proc.stdout

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for layer in LAYERS:
                for report in pool.map(compile_file, layer.split()):
                    print(report, end="", flush=True)
    print("All modules and axiom checks passed.")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
