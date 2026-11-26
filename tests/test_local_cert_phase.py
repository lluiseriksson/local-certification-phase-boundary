"""
Comprehensive pytest suite for LOCAL-CERT-PHASE-1.0 (Paper 97):
- AST zero-float self-audit
- All 16 certificates (C01-C16) + MANIFEST.sha256 verification
- Unit tests on exact consecutive/second-regime/Blaschke math
- 25+ adversarial forgery rejection tests across all 3 modes
Author: Lluis Eriksson (MIT License)
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from local_cert_phase_verifier import (  # noqa: E402
    ast_audit_zero_float,
    binom,
    fpow,
    verify_alternating_certificate,
    verify_certificate,
    verify_directory,
)

CERT_DIR = ROOT / "certificates"
ALL_CERTS = sorted(CERT_DIR.glob("*.json"))


def load_cert(prefix: str) -> dict:
    matches = [p for p in ALL_CERTS if p.name.startswith(prefix)]
    assert len(matches) == 1
    return json.loads(matches[0].read_text(encoding="utf-8"))


def test_ast_zero_float_audit():
    ok, viols = ast_audit_zero_float(ROOT / "src" / "local_cert_phase_verifier.py")
    assert ok, f"AST audit violations: {viols}"


def test_ast_audit_catches_banned_constructs(tmp_path: Path):
    b1 = tmp_path / "b1.py"
    b1.write_text("x = 0.25\n", encoding="utf-8")
    assert not ast_audit_zero_float(b1)[0]
    b2 = tmp_path / "b2.py"
    b2.write_text("x = float(1)\ny = eval('2')\n", encoding="utf-8")
    assert not ast_audit_zero_float(b2)[0]
    b3 = tmp_path / "b3.py"
    b3.write_text("import math\nz = 3 / 2\nw = 2 ** 4\n", encoding="utf-8")
    assert not ast_audit_zero_float(b3)[0]
    b4 = tmp_path / "b4.py"
    b4.write_text("from fractions import Fraction\nx = Fraction.from_decimal(1)\n", encoding="utf-8")
    assert not ast_audit_zero_float(b4)[0]


def test_manifest_and_all_16_certs():
    assert len(ALL_CERTS) == 16
    assert verify_directory(CERT_DIR)


@pytest.mark.parametrize("cert_path", ALL_CERTS, ids=[p.name for p in ALL_CERTS])
def test_individual_certificate_passes(cert_path: Path):
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    ok, msg = verify_certificate(cert)
    assert ok, f"{cert_path.name} failed: {msg}"


def test_integer_threshold_jump_at_r9_d10():
    # For r = 2..8, d = r+1 passes; at r = 9, d = 10 fails!
    for r in range(2, 9):
        d = r + 1
        assert (d + 2) ** (r + 1) - d ** (r + 1) <= 2 * (d + 1) ** (r + 1)
    assert 12 ** 10 - 10 ** 10 == 51917364224
    assert 2 * (11 ** 10) == 51874849202
    assert 12 ** 10 - 10 ** 10 > 2 * (11 ** 10)


def test_prop_s33_exact_recovery():
    for r, d, expected in [
        (0, Fraction(2, 1), Fraction(1, 3)),
        (1, Fraction(2, 1), Fraction(1, 10)),
        (2, Fraction(3, 1), Fraction(1, 76)),
    ]:
        ok, _, _, gam = verify_alternating_certificate(r, d, list(range(1, r + 2)), r + 1)
        assert ok and gam == expected


def test_binom_helper():
    assert binom(5, 2) == 10
    assert binom(10, 0) == 1
    assert binom(10, 10) == 1
    assert binom(4, 5) == 0


# ---------------------------------------------------------------------------
# 25 Adversarial Forgery Rejection Tests
# ---------------------------------------------------------------------------

def test_forgery_01_wrong_schema():
    c = load_cert("C01")
    c["schema"] = "FAKE-1.0"
    assert not verify_certificate(c)[0]


def test_forgery_02_unknown_mode():
    c = load_cert("C01")
    c["mode"] = "nonexistent"
    assert not verify_certificate(c)[0]


def test_forgery_03_c01_wrong_phase_flag():
    c = load_cert("C01")
    c["claimed_in_consecutive_regime"] = False
    assert not verify_certificate(c)[0]


def test_forgery_04_c01_wrong_gamma():
    c = load_cert("C01")
    c["claimed_consecutive_formula_gamma"] = [1, 100]
    assert not verify_certificate(c)[0]


def test_forgery_05_c01_nonpositive_d():
    c = load_cert("C01")
    c["d"] = [0, 1]
    assert not verify_certificate(c)[0]


def test_forgery_06_c01_cutoff_too_small():
    c = load_cert("C01")
    c["tail_cutoff_M"] = 2
    assert not verify_certificate(c)[0]


def test_forgery_07_c05_just_below_dcrit2_claimed_in_regime():
    c = load_cert("C05")
    c["d"] = [2103, 1000]  # below 2.103803
    assert not verify_certificate(c)[0]


def test_forgery_08_c06_wrong_overshoot():
    c = load_cert("C06")
    c["claimed_abs_G_r2"] = [28, 27]
    assert not verify_certificate(c)[0]


def test_forgery_09_c06_wrong_true_gamma():
    c = load_cert("C06")
    c["claimed_true_gamma"] = [1, 36]
    assert not verify_certificate(c)[0]


def test_forgery_10_c06_bad_true_nodes():
    c = load_cert("C06")
    c["true_nodes"] = [1, 2, 3]
    assert not verify_certificate(c)[0]


def test_forgery_11_c07_r9_d10_falsely_claimed_in_regime():
    c = load_cert("C07")
    c["claimed_in_consecutive_regime"] = True
    assert not verify_certificate(c)[0]


def test_forgery_12_c07_corrupted_true_nodes_order():
    c = load_cert("C07")
    c["true_nodes"] = [1, 2, 3, 4, 5, 6, 7, 8, 11, 9]
    assert not verify_certificate(c)[0]


def test_forgery_13_c08_overshoot_tampered():
    c = load_cert("C08")
    c["claimed_abs_G_r2"] = [1, 1]
    assert not verify_certificate(c)[0]


def test_forgery_14_c09_second_regime_wrong_gamma():
    c = load_cert("C09")
    c["claimed_gamma2"] = [1, 34]
    assert not verify_certificate(c)[0]


def test_forgery_15_c09_second_regime_r_lt_2():
    c = load_cert("C09")
    c["r"] = 1
    assert not verify_certificate(c)[0]


def test_forgery_16_c11_second_regime_above_dcrit():
    c = load_cert("C11")
    c["d"] = [4, 1]  # above d_crit(3) = 3.224 -> must reject!
    assert not verify_certificate(c)[0]


def test_forgery_17_c12_second_regime_wrong_gamma():
    c = load_cert("C12")
    c["claimed_gamma2"] = [5, 6751]
    assert not verify_certificate(c)[0]


def test_forgery_18_c13_second_regime_cutoff_too_small():
    c = load_cert("C13")
    c["tail_cutoff_M"] = 5
    assert not verify_certificate(c)[0]


def test_forgery_19_c14_blaschke_wrong_lambda():
    c = load_cert("C14")
    c["claimed_lambda_star"] = [1, 1]
    assert not verify_certificate(c)[0]


def test_forgery_20_c14_blaschke_invalid_sqrt_ub():
    c = load_cert("C14")
    c["sqrt_vu_ub"] = [1, 1]  # 1^2 = 1 < 5/4
    assert not verify_certificate(c)[0]


def test_forgery_21_c15_blaschke_overclaimed_ratio():
    c = load_cert("C15")
    c["claimed_sq_ratio_ub"] = [1, 2]  # 0.50 is too tight (true ~0.61)
    assert not verify_certificate(c)[0]


def test_forgery_22_c15_blaschke_nonpositive_s():
    c = load_cert("C15")
    c["s"] = 0
    assert not verify_certificate(c)[0]


def test_forgery_23_c16_blaschke_negative_d():
    c = load_cert("C16")
    c["d"] = [-2, 1]
    assert not verify_certificate(c)[0]


def test_forgery_24_float_encoded_rational_rejected():
    c = load_cert("C01")
    c["d"] = [4.0, 1]
    assert not verify_certificate(c)[0]


def test_forgery_25_tampered_manifest(tmp_path: Path):
    for p in CERT_DIR.iterdir():
        (tmp_path / p.name).write_bytes(p.read_bytes())
    c01 = tmp_path / "C01_consec_in_r3_d4.json"
    c01.write_text(c01.read_text(encoding="utf-8") + " ", encoding="utf-8")
    assert not verify_directory(tmp_path)
