"""Check the numerical implications of the paper on a temporary copy."""
import argparse
import fcntl
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def copy_inputs(root):
    manifest = (ROOT / "verification/manifest.sha256").read_text().splitlines()
    (root / 'verification').mkdir(exist_ok=True)
    (root / 'verification/manifest.sha256').write_bytes((ROOT/'verification/manifest.sha256').read_bytes())
    seen = set()
    for line in manifest:
        digest, name = line.split("  ", 1)
        path = Path(name)
        if path.is_absolute() or ".." in path.parts or path in seen:
            raise ValueError(name)
        seen.add(path)
        data = (ROOT / path).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError("Checksum mismatch for " + name)
        out = root / path
        out.parent.mkdir(exist_ok=True, parents=True)
        out.write_bytes(data)
    print("PASS SHA-256 for", len(seen), "computational files", flush=True)


def replay(mode, fd, root):
    os.fstat(fd)
    copy_inputs(root)
    if mode == "manifest":
        return
    base = root / "checks"
    env = dict(os.environ, SIGNALING_ROOT=str(base), WITS_SHARED_SLOT_FD=str(fd), SIGNALING_EXTENDED=str(int(mode=="all")))
    env.pop("PYTHONOPTIMIZE", None)
    env.pop("PYTHONPATH", None)
    print("Python", sys.version.split()[0], sys.platform, "target", mode, flush=True)
    if mode != "elementary":
        import flint
        print("python-flint", flint.__version__, flush=True)

    def run(path, *args):
        print("\nChecking", path, flush=True)
        # The compact scripts resolve their model from the checks directory.
        wd = (root / path).parent if path.startswith("verification/") else base
        subprocess.run([sys.executable, "-B", str(root / path), *map(str, args)],
                       cwd=wd, env=env, pass_fds=(fd,), check=True)

    def ordered():
        binary = root / "ordered"
        cc = [os.environ.get("CXX", "c++"), "-std=c++17", "-O3", "-ftrapv",
              "-fsanitize=undefined", "-fno-sanitize-recover=all"]
        if sys.platform == "darwin":
            sdk = Path("/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk")
            if sdk.is_dir():
                cc.extend(["-isysroot", str(sdk)])
        subprocess.run(cc + [str(base / "flag.cpp"), "-o", str(binary)], check=True)
        code = ("import runpy,sys; ns=runpy.run_path('table.py'); sys.stdout.flush(); "
                "sys.stdout.buffer.write(ns['raw'])")
        out = subprocess.run([sys.executable, "-B", "-c", code], env=env,
                             pass_fds=(fd,), cwd=base, check=True, stdout=subprocess.PIPE)
        head, sep, table = out.stdout.partition(b'PASS full integer input regeneration\n')
        assert sep and len(table.split()) == 34205
        print(head.decode().strip(), sep.decode().strip(), flush=True)
        subprocess.run([str(binary)], cwd=root, input=table, check=True)

    def shifted():
        # Phase.py covers both laws with one 61-update enclosure.
        for file in ("Primitive", "selection", "perturb"):
            run(f"checks/{file}.py")
        if mode == "all":
            run("checks/shifted.py")
    if mode == "shifted":
        shifted()
        print("PASS target",mode,flush=True)
        return
    if mode in ("uniform","stability"):
        run("verification/methods/"+mode.capitalize()+".py")
        print("PASS target",mode,flush=True)
        return
    run("verification/audit_inputs.py", root)
    run("checks/moments.py")
    if mode in ("all", "elementary"):
        run("checks/comparison_tails.py")
    if mode=="all":
        run("checks/joins.py")
        run("checks/whole.py")
    if mode in ("value", "all"):
        ordered()
        run("checks/SuccessorEarly.py")
        if mode == "all":
            run("checks/two_boxes.py")
            run("verification/methods/Check.py")
        run("verification/entry/replay.py")
        if mode=="all":
            run("verification/methods/Rows.py")
            run("verification/methods/Common.py")
            run("verification/methods/Geometry.py")
            run("verification/methods/occupation.py")
            for name in ("Transfer", "Energy"):
                run(f"verification/methods/{name}.py")
        for name in ("Tilt", "Moments", "Separation", "Departure", "Pair", "Successor", "Slope", "Propagation", "Attachment", "Far", "OuterSupport", "CompactPrice", "Switch", "phase"):
            run(f"verification/methods/{name}.py")
        run("checks/nested.py",root)
        if mode=="all":
            run("verification/methods/Uniform.py")
            run("verification/methods/Stability.py")
            shifted()
            run("verification/methods/Coercivity.py")
            run("checks/slope.py")
            run("checks/projection.py")
            run("proof/K85/relocated.py")
            run("proof/translated.py")
            run("verification/physical/replay.py")
        for name in (("bridge", "short", "price") if mode=="all" else ()):
            run(f"checks/{name}.py")
        run("verification/price/replay.py")
    run("checks/verify.py")
    print("PASS target", mode, flush=True)


def main():
    if not __debug__:
        raise SystemExit("Run Python with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    for mode in ("manifest", "uniform", "stability", "shifted", "elementary", "value", "all"):
        modes.add_argument("--" + mode, dest="mode", action="store_const", const=mode)
    parser.set_defaults(mode="value")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="signaling-") as directory:
        if "WITS_SHARED_SLOT_FD" in os.environ:
            replay(args.mode, int(os.environ["WITS_SHARED_SLOT_FD"]), Path(directory))
        else:
            with Path(__file__).open("rb") as lock:
                fcntl.flock(lock, fcntl.LOCK_EX)
                replay(args.mode, lock.fileno(), Path(directory))


if __name__ == "__main__":
    main()
