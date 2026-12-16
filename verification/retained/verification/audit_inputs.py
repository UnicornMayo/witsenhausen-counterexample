"""Cross-check the common trial inputs and the ordered physical exports.

Run python3 audit_inputs.py PROJECT [--regenerated PATH]. PROJECT is the
directory containing main.tex, checks/, proof/ and verification/. The optional
file is fresh stdout of the L63 physical solver. No libraries are required.
These tests compare data. They do not prove the enclosures used to create it.
"""
import argparse
import hashlib
import json
from fractions import Fraction as F
from pathlib import Path

# Input digests from the original trial tables. All copies are compared.
TABLE = {
    "trial.json": "5425cd2805ecec3e75eb87275de2a422700f8df27d400f37f03a3c489c24fa67",
    "basis.json": "16d54a323ba8e51a8f60b12f7334a8622e02b6024a1f0666393c03df010d2db9",
    "base.json": "0f66de84872ae953d39bd2d0ff34b88b4ffa8d18539c36ee36cc926b1b189d41",
    "motion.json": "b4d0be2174cc3c697201f24ac529511b2177810fc0c1529c473d6625d5171bcc",
}
ALIASES = {"archived-degree18.json": "base.json", "velocity.json": "motion.json",
           "match.json": "trial.json"}

# Ordered physical rows, probes on both wings and the 21 pairs of
# disjoint integer intervals. No host paths or traceback line numbers.
COVER = {
    "L63": "7fad5a54f7abb32938029f05f70456b068cc605af79629b3f772e8da89b1d370",
    "cover62": "71bad63fc25c8129eb3f4b2f871e67d0654e2baf2f1fa54d24b026cc5e19f811",
}


def tables(root):
    seen = {key: [] for key in TABLE}
    for path in sorted(root.rglob("*.json")):
        key = ALIASES.get(path.name, path.name)
        if key in TABLE:
            assert hashlib.sha256(path.read_bytes()).hexdigest() == TABLE[key], path
            seen[key].append(path)
    for key, files in seen.items():
        assert files, "Missing table " + key
        print(key, len(files), "copies", TABLE[key])
    trial, base, motion = [json.loads(seen[key][0].read_bytes())
                            for key in ("trial.json", "base.json", "motion.json")]
    # The eleven-panel trial and the nineteen-panel trial share eleven
    # base polynomials and the corresponding motions before restriction.
    assert len(trial) == 6 and len(base["pieces"]) == 19
    for i, t in enumerate(trial):
        c = list(map(F, t["c"]))
        assert c == list(map(F, base["pieces"][9+i]["coefficients"]))
        reflected = [(-1)**(j+1)*v for j, v in enumerate(c)]
        assert reflected == list(map(F, base["pieces"][9-i]["coefficients"]))
        assert F(t["r"]) == F(base["cuts"][10+i]) == -F(base["cuts"][9-i])
        assert F(t["speed"]) == F(motion["cuts"][i]) > 0
        assert list(map(F, t["v"])) == list(map(F, motion["cs"][i]))
    assert all(F(v) == 0 for v in trial[0]["v"][1::2])


def cover(path, expected=None):
    rows, probes, rejected = [], [], []
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.startswith("ROW "):
            rows.append(json.loads(line[4:]))
        elif line.startswith("before separation "):
            _, _, wing, data = line.split(" ", 3)
            probes.append([int(wing), json.loads(data)])
        elif line.startswith("disjoint "):
            left, right = json.loads(line[line.index("[["):])
            assert left[0] <= left[1] and right[0] <= right[1]
            assert left[1] < right[0] or right[1] < left[0], line
            rejected.append([*map(int, line.split()[1:4]), [left, right]])
    assert len(rows) == 56 and [p[0] for p in probes] == [1, -1], path
    assert [r[:3] for r in rejected] == [r[:3] for r in rows if r[3] is None]
    # Input domains in millionths. Mean enclosures in billionths.
    ends = []
    for n, start, stop, count, kept in [(4, -162000, 1650000, 20, 11),
                                        (3, -12000, 3670000, 36, 24)]:
        cells = [r for r in rows if r[0] == n]
        assert len(cells) == count
        cursor, surviving = start, []
        for _, l, h, beta, arms in cells:
            assert cursor == l < h
            cursor = h
            if beta is None:
                assert arms is None
                continue
            assert len(arms) == 2
            lo, hi = max(1000*l, beta[0]), min(1000*h, beta[1])
            assert lo <= hi
            if surviving:
                assert surviving[-1][1] == lo
            surviving.append((lo, hi))
        assert cursor == stop and len(surviving) == kept
        ends.append((surviving[0][0], surviving[-1][1]))
    assert ends[0][0] < ends[1][0] < ends[0][1] < ends[1][1]
    central, = [r for r in rows if r[:3] == [4, -57000, 57000]]
    assert central[3][0] < -124000 and 124000 < central[3][1]
    payload = json.dumps([rows, probes, rejected], separators=(",", ":")).encode()
    digest = hashlib.sha256(payload).hexdigest()
    assert digest in COVER.values(), (path, digest)
    if expected is not None:
        assert digest == COVER[expected], (path, expected, digest)
    return next(k for k, v in COVER.items() if v == digest), ends


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("--regenerated", type=Path)
    args = parser.parse_args()
    root = args.project.resolve()
    tables(root)
    for label in COVER:
        key, ends = cover(root / "proof/Ordinary-lower/match" / (label + ".txt"), label)
        print(key, "two domains, 56 cells, 21 disjoint, 35 retained, both probes", ends)
    if args.regenerated:
        cover(args.regenerated, "L63")
        print("PASS regenerated L63 rows, probes and disjoint intervals")
    print("PASS cross-input consistency")


if __name__ == "__main__":
    main()
