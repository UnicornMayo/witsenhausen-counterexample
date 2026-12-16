"""First comparison for the ordinary Gaussian law. See README.md for scope."""
import ast
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Run without -O so all mathematical assertions are checked")

HERE = Path(__file__).resolve().parent
CHECKS = Path(os.environ.get("SIGNALING_ROOT", HERE.parents[1] / "checks")).resolve()
DATA = CHECKS.parent / "proof" / "Ordinary-lower" / "match"
DIGEST = {
    "L63.txt": "9b4a2523bf6d26b63bafd5ffe2fce5db8740a20ecb489cecf5053c3f68ceacf6",
    "cover62.txt": "aedd5208629fc356e86761f799735272eb1c31cc2580315805f596ef3e748f39",
    "trial.json": "5425cd2805ecec3e75eb87275de2a422700f8df27d400f37f03a3c489c24fa67",
}
fd = os.environ.get("WITS_SHARED_SLOT_FD")
FDS = () if fd is None else (int(fd),)


def run(root, script, *args, export=None):
    """Use an independent interpreter, in particular a fresh Arb context."""
    path = root / (script + ".py")
    env = dict(os.environ, SIGNALING_ROOT=str(CHECKS))
    if export:
        env["ENTRY_EXPORT_SHA"] = DIGEST[export]
    print("Checking", script, export or "", flush=True)
    result = subprocess.run([sys.executable, "-B", str(path), *args], cwd=path.parent,
                            check=True, env=env, pass_fds=FDS, stdout=subprocess.PIPE)
    lines = result.stdout.decode().splitlines()
    for line in lines:
        if line.startswith(("PASS", "CLOSED", "counts ", "moments ", "Noncentral minimum",
                            "full ten-cut margins", "short panel net", "fifth mean offset",
                            "central after charges", "width, centered",
                            "signed vertex", "row ", "disjoint exclusions")):
            print(line, flush=True)
    return result.stdout


def cover(raw, new):
    """Check the closed partition and the actual operands for every deleted cell."""
    last = {4: -162000, 3: -12000}
    keep = {4: [], 3: []}
    discarded = set()
    gaps = {}
    stages = Counter()
    signs = []
    cells = Counter()
    for line in raw.decode().splitlines():
        if line.startswith("before separation "):
            _, _, sign, values = line.split(" ", 3)
            signs.append(int(sign))
            assert len(json.loads(values)) == 5
        elif line.startswith("disjoint "):
            _, k, a, b, detail = line.split(" ", 4)
            key = int(k), int(a), int(b)
            trace, bounds = detail.split("] [", 1)
            (u, v), (w, z) = json.loads("[" + bounds)
            assert key not in gaps and u <= v and w <= z
            gaps[key] = max(w - v, u - z)
            assert gaps[key] > 0, line
            if new:
                stage = ast.literal_eval(trace + "]")[-2][0]
                stages[stage] += 1
        elif line.startswith("ROW "):
            k, a, b, beta, record = json.loads(line[4:])
            assert last[k] == a < b and (beta is None) == (record is None)
            last[k] = b
            cells[k] += 1
            if beta is None:
                discarded.add((k, a, b))
                continue
            lo, hi = max(1000*a, beta[0]), min(1000*b, beta[1])
            assert lo <= hi and len(record) == 2
            assert [len(arm[0]) for arm in record] == [k, 4]
            keep[k].append((lo, hi))
    assert signs == [1, -1]
    assert last == {4: 1650000, 3: 3670000} and cells == {4: 20, 3: 36}
    assert [len(keep[k]) for k in (4, 3)] == [11, 24]
    assert len(discarded) == 21 and discarded == set(gaps)
    if new:
        assert stages == {"geom": 13, "center_test": 6, "locate": 2}
        assert min(gaps.values()) == gaps[3, 678375, 793437] == 155481
        for k, lo, hi in [(4, -372970, 915906346), (3, 915484799, 3256971091)]:
            intervals = keep[k]
            assert intervals[0][0] == lo and intervals[-1][1] == hi
            assert all(u[1] >= v[0] for u, v in zip(intervals, intervals[1:]))
    print("PASS", "L63" if new else "cover62", "56 cells, 21 disjoint, 35 retained, two probes",
          "least gap in billionths", min(gaps.values()), flush=True)


def main(root):
    for name, expected in DIGEST.items():
        assert sha256((DATA / name).read_bytes()).hexdigest() == expected, name
    for name in ("I62", "H63", "L63", "late76", "price70"):
        shutil.copytree(HERE / name, root / name)
    lab = root / "L63"
    price = root / "price70"
    late = root / "late76"
    for folder in (price, lab / "compare", late):
        shutil.copyfile(DATA / "trial.json", folder / "trial.json")
    for folder in (lab / "compare", late):
        shutil.copyfile(price / "basis.json", folder / "basis.json")
    shutil.copyfile(price / "ranks.py", late / "ranks.py")

    for script in ("continuous/profiles", "transfer",
                   "contacts/ranks"):
        run(root, "I62/" + script)
    run(root, "H63/early63/arithmetic")
    for script in ("check_persistence",
                   "check_terminal_chords", "early63/geometry"):
        run(root, "H63/" + script)
    # The common trial is checked by checks/SuccessorEarly.py for both targets.
    if os.environ.get("SIGNALING_EXTENDED") == "1":
        run(root, "I62/continuous/tilt")
        run(root, "I62/contacts/force")
        run(root, "I62/slopes/slopes")
        run(root, "H63/early63/upper")
        run(root, "H63/early63/pairs")
        run(root, "H63/early63/local")
        run(root, "H63/early63/force")
        run(root, "H63/early63/errors")
        run(root, "H63/check_departure_layers")
        run(root, "I62/contacts/pairs")
        run(root, "H63/check_contact_prices")
        for script in ("successor", "balance", "spacing"):
            run(root, "H63/early63/" + script)

    for script in ("kernel", "physical/entry", "physical/entrance61", "ray_rational"):
        run(root, "L63/" + script)
    extended=os.environ.get('SIGNALING_EXTENDED')=='1'
    # The principal proof recomputes the central bounds in two_boxes.py.
    # Both comparisons at the first switch now use methods/Switch.py.
    if extended:
        for script in ("late76/center32", "late76/shape76", "late76/wide73"):
            run(root, script)
        fresh = run(root, "L63/physical/solve")
        issued = (DATA / "L63.txt").read_bytes()
        def records(data):
            return [line for line in data.splitlines(keepends=True)
                    if line.startswith((b"ROW ", b"disjoint ", b"before separation "))]
        assert records(fresh) == records(issued), "L63 export mismatch"
        cover(fresh, True)
        cover((DATA / "cover62.txt").read_bytes(), False)
        (lab / "physical/cover62.log").write_bytes(fresh)
        shutil.copyfile(DATA / "cover62.txt", lab / "compare/old.log")
        exports = ("L63.txt", "cover62.txt")
        for script in ("gain", "central", "moving", "interfaces", "overlap", "outside"):
            run(root, "L63/compare/" + script)
        for name in exports:
            shutil.copyfile(DATA / name, late / "cover62.log")
            for script in ("interface", "handoff"):
                run(root, "late76/" + script, export=name)
        for script in ("L63/switch75", "L63/compare/transfer", "L63/switch63", "L63/compare/central2", "L63/compare/transfer2"):
            run(root, script)

        # Historical scripts use their original node count and logs.
        samples = run(root, "price70/nodes")
        counts = Counter(line.split()[1] for line in samples.splitlines() if line.startswith(b"sample "))
        assert counts == {b"11": 24, b"9": 112}
        (price / "samples.log").write_bytes(samples)
        for script in ("finish", "signs", "ranks"):
            run(root, "price70/" + script)
        for name in exports:
            shutil.copyfile(DATA / name, price / "cover62.log")
            run(root, "price70/join", export=name)
    print("PASS entry calculations")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="entry-") as temp:
        main(Path(temp))
