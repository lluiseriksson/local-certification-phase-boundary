"""
Generate all 16 exact rational certificates (C01-C16) and MANIFEST.sha256
for LOCAL-CERT-PHASE-1.0 (Paper 97).
Author: Lluis Eriksson (MIT License)
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path

from local_cert_phase_verifier import (
    SCHEMA_VERSION,
    fpow,
    frac_div,
    verify_directory,
)


def fp(f: Fraction) -> list[int]:
    return [f.numerator, f.denominator]


def consec_gamma(r: int, d: Fraction) -> Fraction:
    return frac_div(Fraction(2, 1), fpow(d + 2, r + 1) + fpow(d, r + 1))


def consec_abs_G_r2(r: int, d: Fraction) -> Fraction:
    return frac_div(fpow(d + 2, r + 1) - fpow(d, r + 1), fpow(d + 1, r + 1)) - Fraction(1, 1)


def second_gamma(r: int, d: Fraction) -> Fraction:
    denom = (
        Fraction(2, 1) * fpow(d + 1, r + 2)
        + (Fraction(r, 1) - d) * fpow(d + 2, r + 1)
        + (d + Fraction(r + 2, 1)) * fpow(d, r + 1)
    )
    return frac_div(Fraction(2 * (r + 1), 1), denom)


def build_certificates() -> list[tuple[str, dict]]:
    certs: list[tuple[str, dict]] = []

    # C01-C04: Theorem A IN-REGIME exact closed-form step points (r=3 d=4, r=4 d=5, r=8 d=9, r=9 d=11)
    for cid, r, d_int, desc in [
        ("C01", 3, 4, "Theorem A in-regime: r=3, d=4 (first integer above d_crit(3)=3.224)"),
        ("C02", 4, 5, "Theorem A in-regime: r=4, d=5 (first integer above d_crit(4)=4.351)"),
        ("C03", 8, 9, "Theorem A last r+1 integer threshold: r=8, d=9 (d_crit(8)=8.875 < 9)"),
        ("C04", 9, 11, "Theorem A post-jump in-regime: r=9, d=11 (first integer above d_crit(9)=10.008)"),
    ]:
        d = Fraction(d_int, 1)
        certs.append((
            f"{cid}_consec_in_r{r}_d{d_int}.json",
            {
                "schema": SCHEMA_VERSION,
                "id": cid,
                "mode": "consecutive_phase_boundary",
                "description": desc,
                "r": r,
                "d": fp(d),
                "claimed_in_consecutive_regime": True,
                "claimed_consecutive_formula_gamma": fp(consec_gamma(r, d)),
                "tail_cutoff_M": r + 1,
            },
        ))

    # C05: Theorem A rational boundary stress-test just ABOVE d_crit(2) ≈ 2.1038034: d = 2104/1000
    d_c05 = Fraction(2104, 1000)
    certs.append((
        "C05_consec_tight_r2_d2104_1000.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C05",
            "mode": "consecutive_phase_boundary",
            "description": "Theorem A rational boundary stress-test just above d_crit(2)=2.103803 at d=2104/1000",
            "r": 2,
            "d": fp(d_c05),
            "claimed_in_consecutive_regime": True,
            "claimed_consecutive_formula_gamma": fp(consec_gamma(2, d_c05)),
            "tail_cutoff_M": 3,
        },
    ))

    # C06: Theorem A bifurcation at r=2, d=2 (explaining Cao & Bai's gamma_2(2) = 1/35 != 1/36 anomaly!)
    certs.append((
        "C06_bifurcation_r2_d2_cao_bai_anomaly.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C06",
            "mode": "consecutive_phase_boundary",
            "description": "Theorem A exact bifurcation at r=2, d=2: |G_consec(4)|=29/27 > 1, true gamma_2(2)=1/35 > 1/36",
            "r": 2,
            "d": [2, 1],
            "claimed_in_consecutive_regime": False,
            "claimed_consecutive_formula_gamma": fp(consec_gamma(2, Fraction(2, 1))),
            "claimed_abs_G_r2": fp(consec_abs_G_r2(2, Fraction(2, 1))),
            "true_nodes": [1, 2, 4],
            "true_tail_cutoff_M": 4,
            "claimed_true_gamma": [1, 35],
        },
    ))

    # C07: Theorem A FIRST INTEGER THRESHOLD JUMP at r=9, d=10 (12^10 - 10^10 > 2*11^10, fails by 0.082%!)
    # True optimal nodes at r=9, d=10 are {1..9, 11, inf} (second regime!!)!
    d_c07 = Fraction(10, 1)
    certs.append((
        "C07_bifurcation_r9_d10_first_jump.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C07",
            "mode": "consecutive_phase_boundary",
            "description": "Theorem A FIRST r+1 integer threshold jump at r=9, d=10: 12^10-10^10 > 2*11^10, solved by second regime {1..9,11}",
            "r": 9,
            "d": [10, 1],
            "claimed_in_consecutive_regime": False,
            "claimed_consecutive_formula_gamma": fp(consec_gamma(9, d_c07)),
            "claimed_abs_G_r2": fp(consec_abs_G_r2(9, d_c07)),
            "true_nodes": [1, 2, 3, 4, 5, 6, 7, 8, 9, 11],
            "true_tail_cutoff_M": 11,
            "claimed_true_gamma": fp(second_gamma(9, d_c07)),
        },
    ))

    # C08: Theorem A rational bifurcation just BELOW d_crit(3) ≈ 3.224170 at d = 3224/1000
    d_c08 = Fraction(3224, 1000)
    certs.append((
        "C08_bifurcation_tight_r3_d3224_1000.json",
        {
            "schema": SCHEMA_VERSION,
            "id": "C08",
            "mode": "consecutive_phase_boundary",
            "description": "Theorem A rational bifurcation just below d_crit(3)=3.224170 at d=3224/1000",
            "r": 3,
            "d": fp(d_c08),
            "claimed_in_consecutive_regime": False,
            "claimed_consecutive_formula_gamma": fp(consec_gamma(3, d_c08)),
            "claimed_abs_G_r2": fp(consec_abs_G_r2(3, d_c08)),
            "true_nodes": [1, 2, 3, 5],
            "true_tail_cutoff_M": 5,
            "claimed_true_gamma": fp(second_gamma(3, d_c08)),
        },
    ))

    # C09-C13: Theorem B EXACT SECOND-REGIME CLOSED-FORM STEP POINTS ({1..r, r+2, inf})
    for cid, r, d_int, desc in [
        ("C09", 2, 2, "Theorem B qubit recovery: gamma_2(2) = 1/35 (matching Cao & Bai Table I)"),
        ("C10", 3, 2, "Theorem B qubit recovery: gamma_3(2) = 4/427 (matching Cao & Bai Table S1)"),
        ("C11", 3, 3, "Theorem B new qutrit step point: gamma_3(3) = 1/337"),
        ("C12", 4, 3, "Theorem B new qutrit step point: gamma_4(3) = 5/6752"),
        ("C13", 6, 6, "Theorem B new d=6 qudit step point: gamma_6(6) = 1/1103479"),
    ]:
        d = Fraction(d_int, 1)
        certs.append((
            f"{cid}_second_regime_r{r}_d{d_int}.json",
            {
                "schema": SCHEMA_VERSION,
                "id": cid,
                "mode": "second_regime_exact",
                "description": desc,
                "r": r,
                "d": fp(d),
                "claimed_gamma2": fp(second_gamma(r, d)),
                "tail_cutoff_M": r + 2,
            },
        ))

    # C14-C16: Theorem C SHARPENED BLASCHKE-DUAL CONSTANT (Proposition S25)
    # d=2: alpha=1/3, a^2=1/9, u=8/9, v=10/9, lam*=4/5, v/u=5/4=1.25, sqrt(5/4) <= 11181/10000
    # d=3: alpha=1/4, a^2=1/16, u=15/16, v=17/16, lam*=15/17, v/u=17/15, sqrt(17/15) <= 10646/10000
    # d=2, s=100 (asymptotic ratio <= 62/100 in squared norm, i.e. >21% smaller D_2!)
    for cid, d_int, s_val, lam_f, svu_ub, ratio_ub, desc in [
        ("C14", 2, 1, Fraction(4, 5), Fraction(11181, 10000), Fraction(96, 100),
         "Theorem C Blaschke dual sharpening at d=2, s=1 (already strictly beats Cao-Bai at s=1)"),
        ("C15", 2, 100, Fraction(4, 5), Fraction(11181, 10000), Fraction(62, 100),
         "Theorem C Blaschke dual asymptotic sharpening at d=2, s=100 (squared constant < 62% of Cao-Bai)"),
        ("C16", 3, 100, Fraction(15, 17), Fraction(10646, 10000), Fraction(62, 100),
         "Theorem C Blaschke dual asymptotic sharpening at d=3, s=100 (squared constant < 62% of Cao-Bai)"),
    ]:
        certs.append((
            f"{cid}_blaschke_d{d_int}_s{s_val}.json",
            {
                "schema": SCHEMA_VERSION,
                "id": cid,
                "mode": "blaschke_dual_sharpening",
                "description": desc,
                "d": [d_int, 1],
                "s": s_val,
                "claimed_lambda_star": fp(lam_f),
                "sqrt_vu_ub": fp(svu_ub),
                "claimed_sq_ratio_ub": fp(ratio_ub),
            },
        ))

    return certs


def main() -> int:
    out_dir = Path(__file__).resolve().parent.parent.joinpath("certificates")
    out_dir.mkdir(parents=True, exist_ok=True)
    for old in out_dir.glob("*.json"):
        old.unlink()
    manifest_lines: list[str] = []
    for fname, cert in build_certificates():
        p = out_dir.joinpath(fname)
        p.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
        digest = hashlib.sha256(p.read_bytes()).hexdigest()
        manifest_lines.append(f"{digest}  {fname}")
    out_dir.joinpath("MANIFEST.sha256").write_text("\n".join(manifest_lines) + "\n", encoding="utf-8")
    print(f"Wrote {len(manifest_lines)} certificates and MANIFEST.sha256")
    ok = verify_directory(out_dir)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
