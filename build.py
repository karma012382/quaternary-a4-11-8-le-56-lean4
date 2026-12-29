"""Compile the proof in import order, from source only."""
from pathlib import Path
import os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter

root = Path(__file__).resolve().parent
os.chdir(root)
out = Path("build")
if out.exists():
    sys.exit("Use a fresh directory without build/")
out.mkdir()
version = subprocess.check_output(["lean", "--version"], text=True).strip()
print(version, flush=True)
if "version 4.37.1," not in version:
    sys.exit("Lean 4.37.1 required")
os.environ.update(LEAN_PATH=str(out.resolve()), LEAN_NUM_THREADS="1")
sources = {'.'.join(f.with_suffix('').parts): f
           for f in Path('QuaternaryA4118').rglob('*.lean')}
graph = {}
for mod, src in sources.items():
    deps = re.findall(r'^import (\S+)', src.read_text(encoding="utf8"), re.M)
    graph[mod] = [d for d in deps if d != "Init"]

def compile_module(mod):
    src = sources[mod]
    obj = out / src.with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    print(mod, flush=True)
    subprocess.run(["lean", "-o", obj, src], check=True)

order = TopologicalSorter(graph)
order.prepare()
with ThreadPoolExecutor(max_workers=4) as pool:
    while order.is_active():
        batch = order.get_ready()
        list(pool.map(compile_module, batch))
        order.done(*batch)
if len(sources) != 250 or "QuaternaryA4118.Corollary" not in sources:
    sys.exit("Unexpected import graph")
print("BUILD_OK 250")
