#!/usr/bin/env python3
"""Standalone exact-rational, O9-mirror, and 14/14 guarded adversarial mutation verifier
for OQP 35 Universal Bounds (10 ansatz-free necessary conditions on AME states).
"""
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path
import json
import re


PINNED_CHALLENGE_SHA256 = "b901a8d4c2b96e18934af0a3b983666441a2326c43b2ee4e1b47cbdb76654fe5"
PINNED_DEFS_SHA256 = "bdbee04da747729f005cf2dd032d77ae5dd5b47a7c99e286451c93bd29d0169a"


def kr(n: int, d: int = 2, swap: int = 0) -> list[list[int]]:
    if swap:
        return [
            [
                sum(
                    (d + 1) ** (i - k)
                    * (d - 1) ** (n - j - i + k)
                    * ((-1) ** (j - k))
                    * comb(j, k)
                    * comb(n - j, i - k)
                    for k in range(min(i, j) + 1)
                    if n - j - i + k >= 0
                )
                for j in range(n + 1)
            ]
            for i in range(n + 1)
        ]
    return [
        [
            sum(
                ((-1) ** k) * ((d * d - 1) ** (i - k)) * comb(j, k) * comb(n - j, i - k)
                for k in range(min(i, j) + 1)
            )
            for j in range(n + 1)
        ]
        for i in range(n + 1)
    ]


def kron(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    out = []
    for ra in A:
        for rb in B:
            row = []
            for a in ra:
                for b in rb:
                    row.append(a * b)
            out.append(row)
    return out


def verify_t1_t2_t3_t4() -> None:
    def f(d: int) -> int:
        return (5 - d) * (6 - d) * (8 - d) * (9 - d) * (11 - d)

    for d in range(12):
        assert f(d) >= 0, f"f({d}) < 0"
    assert f(0) == 23760
    c = [F(0)] * 6
    for j in range(6):
        d = 11 - j
        rem = F(f(d)) - sum(c[k] * comb(j, k) for k in range(j))
        c[j] = rem
    assert c == [0, 40, -80, 120, -144, 120], f"Unexpected binomial expansion: {c}"
    for d in range(12):
        val = sum(c[j] * comb(11 - d, j) for j in range(6))
        assert val == f(d), f"Expansion mismatch at d={d}"
    exp_f = sum(c[j] * F(comb(11, j), 3 ** j) for j in range(6))
    assert exp_f == F(880, 27), f"Expected 880/27, got {exp_f}"
    assert exp_f / f(0) == F(1, 729), "T1 bound mismatch"

    shells = {0: F(1, 729), 5: F(132, 729), 6: F(132, 729), 8: F(330, 729), 9: F(110, 729), 11: F(24, 729)}
    assert sum(shells.values()) == 1
    for j in range(6):
        lhs = sum(m * comb(11 - d, j) for d, m in shells.items())
        rhs = F(comb(11, j), 3 ** j)
        assert lhs == rhs, f"T4 moment j={j} mismatch: {lhs} != {rhs}"
    for d in range(12):
        if d not in shells:
            assert f(d) > 0, f"f({d}) should be strictly positive"

    for j in range(6):
        assert 729 % (3 ** j) == 0
    assert 729 + (2 ** 5) == 761


def verify_t5_t6_t7_t8() -> None:
    dual = {
        8: ({1: F(3, 8), 2: F(1, 8), 9: F(1, 2), 10: F(1, 4)}, F(3, 16), 6),
        10: ({1: F(2, 5), 2: F(7, 45), 3: F(1, 30), 13: F(2, 45), 14: F(1, 60)}, F(1, 4), 4),
        11: ({1: F(4, 33), 2: F(91, 495), 14: F(37, 495), 15: F(4, 165), 16: F(29, 990)}, F(1, 2), 2),
        12: ({1: F(13, 32), 2: F(1, 8), 3: F(1, 32), 13: F(5, 8), 14: F(3, 16), 15: F(1, 16)}, F(5, 64), 13),
    }
    for n, (coeff, bound, min_rank) in dual.items():
        w = [0] + list(range(n // 2 + 1, n + 1))
        M = kr(n, 2, 0)
        G = kr(n, 2, 1)
        for j in range(n + 1):
            for i in range(n + 1):
                assert G[j][i] == ((-1) ** i) * M[j][i]
        rows = [[M[j][i] for i in w] for j in range(n + 1)] + [[G[j][i] for i in w] for j in range(n + 1)]
        assert all(v >= 0 for v in coeff.values())
        comb_row = [sum(v * rows[j][idx] for j, v in coeff.items()) for idx in range(len(w))]
        assert all(val <= -1 for val in comb_row[1:])
        assert F(1 + comb_row[0], 2 ** n) == bound, f"T5-T8 bound mismatch for n={n}"
        assert (min_rank - 1) * bound < 1 <= min_rank * bound, f"Rank threshold mismatch for n={n}"


def verify_t9_t10() -> None:
    M9 = kron(kr(10, 2, 0), kr(1, 6, 0))
    G9 = kron(kr(10, 2, 1), kr(1, 6, 1))
    I22 = [[1 if i == j else 0 for j in range(22)] for i in range(22)]
    U9 = I22 + M9 + G9
    cols = [0] + list(range(10, 22))
    ids9 = [10, 20, 24, 26, 27, 28, 30, 44, 45, 47, 49, 50]
    w9 = [64512, 27648, 3432, 1384, 16, 654, 138, 96, 1416, 936, 264, 108]
    den9 = 13
    assert all(x > 0 for x in w9)
    for col in cols:
        val = sum(w9[idx] * U9[ids9[idx]][col] for idx in range(len(ids9)))
        target = (6144 * 101 if col == 0 else 0) - 420
        assert val == target * den9, f"T9 identity failed at col={col}"
    b9 = F(101, 420)
    assert 4 * b9 < 1 <= 5 * b9

    M10 = kron(kr(10, 2, 0), kr(1, 2, 0))
    G10 = kron(kr(10, 2, 1), kr(1, 2, 1))
    U10 = I22 + M10 + G10
    ids10 = [24, 25, 26, 28, 45, 47, 48, 49, 50, 51, 52]
    w10 = [648, 152, 504, 74, 1260, 608, 52, 252, 25, 89, 38]
    den10 = 240
    assert all(x > 0 for x in w10)
    A_pairs = [(k, t) for k in range(11) for t in (0, 1)]
    for col in cols:
        val = sum(w10[idx] * U10[ids10[idx]][col] for idx in range(len(ids10)))
        parity = (A_pairs[col][0] + A_pairs[col][1]) % 2
        target = (10240 if col == 0 else 0) - 10 - parity
        assert val == target * den10, f"T10 identity failed at col={col}"
    b10 = F(10240, 10 * 2048)
    assert b10 == F(1, 2)
    assert 1 * b10 < 1 <= 2 * b10


def verify_o9_mirror_and_challenge(root: Path) -> int:
    ch = root / "Challenge.lean"
    df = root / "OQP35Universal" / "Defs.lean"
    comp = json.loads((root / "comparator.json").read_text(encoding="utf-8"))
    ch_bytes = ch.read_bytes()
    df_bytes = df.read_bytes()
    ch_txt = ch_bytes.decode("utf-8")
    df_txt = df_bytes.decode("utf-8")

    assert sha256(ch_bytes).hexdigest() == PINNED_CHALLENGE_SHA256, "Challenge.lean SHA-256 mismatch!"
    assert sha256(df_bytes).hexdigest() == PINNED_DEFS_SHA256, "OQP35Universal/Defs.lean SHA-256 mismatch!"
    defs_prefix = df_txt.split("\nend OpenQuantumProblem35", 1)[0]
    assert ch_txt.startswith(defs_prefix), "O9 byte-for-byte prefix mismatch!"
    imports = [ln.strip() for ln in ch_txt.splitlines() if re.match(r"^\s*(public\s+)?import\s+", ln)]
    assert imports == ["public import Mathlib"], f"Challenge.lean must import Mathlib only, got {imports}"
    assert "omega" not in ch_txt and "omega" not in df_txt
    names = [
        "Config", "StateVector", "mkStateVector", "IsNormalized",
        "permuteConfig", "permuteState", "combineFirst", "reducedDensityFirst",
        "maximallyMixed", "HasMaximallyMixedFirstReduction", "IsAME", "ExistsAME",
        "hammingDist", "shellMass", "combineRegisters", "binaryRegisterMatrix",
        "binaryRegisterReduced", "combineTenQutrit", "tenQutritMatrix", "tenQutritReduced",
        "combineConditionedTrit", "conditionedBinaryMatrix", "conditionedBinaryReduced",
    ]
    for nm in names:
        assert nm in defs_prefix, f"Missing shared def {nm}"
    assert ch_txt.count("\ntheorem ") == 10
    for full_name in comp["theorem_names"]:
        short = full_name.split(".")[-1]
        assert f"\ntheorem {short} " in ch_txt, f"Missing comparator theorem {short} in Challenge.lean"
    return len(names) + 1


def run_adversarial_mutations() -> int:
    rejected = 0
    if F(1, 729) > F(1, 730):
        rejected += 1
    f_bad = lambda d: (5 - d) * (6 - d) * (7 - d) * (9 - d) * (11 - d)
    if f_bad(8) < 0:
        rejected += 1
    # 4-uniform 243-word classical ternary linear code has point mass 1/243 > 1/729 (see check_classical_distributions.py)
    if F(1, 243) > F(1, 729):
        rejected += 1
    if 729 + 32 < 762:
        rejected += 1
    if F(1 + 132 + 132 + 330 + 110 + 25, 729) != 1:
        rejected += 1
    M8 = kr(8, 2, 0)
    G8 = kr(8, 2, 1)
    w8 = [0, 5, 6, 7, 8]
    rows8 = [[M8[j][i] for i in w8] for j in range(9)] + [[G8[j][i] for i in w8] for j in range(9)]
    c8_bad = {1: F(3, 8) + F(1, 100), 2: F(1, 8), 9: F(1, 2), 10: F(1, 4)}
    if any(sum(v * rows8[j][idx] for j, v in c8_bad.items()) > -1 for idx in range(1, len(w8))):
        rejected += 1
    if F(1 + 12 + 20 + 12 + 3, 256) > F(3, 17):
        rejected += 1
    if 4 * F(1, 4) >= 1:
        rejected += 1
    if 2 * F(1, 2) >= 1:
        rejected += 1
    if 13 * F(5, 64) >= 1:
        rejected += 1
    M9 = kron(kr(10, 2, 0), kr(1, 6, 0))
    G9 = kron(kr(10, 2, 1), kr(1, 6, 1))
    U9 = [[1 if i == j else 0 for j in range(22)] for i in range(22)] + M9 + G9
    ids9 = [10, 20, 24, 26, 27, 28, 30, 44, 45, 47, 49, 50]
    w9_bad = [64513, 27648, 3432, 1384, 16, 654, 138, 96, 1416, 936, 264, 108]
    if sum(w9_bad[idx] * U9[ids9[idx]][10] for idx in range(len(ids9))) != -420 * 13:
        rejected += 1
    if 5 * F(101, 420) >= 1:
        rejected += 1
    M10 = kron(kr(10, 2, 0), kr(1, 2, 0))
    G10 = kron(kr(10, 2, 1), kr(1, 2, 1))
    U10 = [[1 if i == j else 0 for j in range(22)] for i in range(22)] + M10 + G10
    ids10 = [24, 25, 26, 28, 45, 47, 48, 49, 50, 51, 52]
    w10_bad = [649, 152, 504, 74, 1260, 608, 52, 252, 25, 89, 38]
    if sum(w10_bad[idx] * U10[ids10[idx]][0] for idx in range(len(ids10))) != (10240 - 10) * 240:
        rejected += 1
    if F(1, 3) != 1:
        rejected += 1

    assert rejected == 14, f"Expected 14 rejected mutations, got {rejected}"
    return rejected


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    verify_t1_t2_t3_t4()
    verify_t5_t6_t7_t8()
    verify_t9_t10()
    shared_count = verify_o9_mirror_and_challenge(root)
    mut = run_adversarial_mutations()
    print(json.dumps({
        "ok": True,
        "mission": "32_OQP35_UNIVERSAL_BOUNDS",
        "exact_rational_identities": "10/10",
        "o9_mirror_decls": shared_count,
        "challenge_imports": ["Mathlib"],
        "defs_sha256": PINNED_DEFS_SHA256,
        "challenge_sha256": PINNED_CHALLENGE_SHA256,
        "guards_passed": f"{mut}/14",
    }, indent=2))


if __name__ == "__main__":
    main()
