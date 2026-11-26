"""
LOCAL-CERT-PHASE-1.0: AST-audited, zero-float exact rational verifier for:
  - Theorem A: Universal closed-form copy-complexity step points
    gamma_r(d) = 2 / ((d+2)^(r+1) + d^(r+1)) iff (d+2)^(r+1) - d^(r+1) <= 2*(d+1)^(r+1)
    for all degrees r >= 0 and rational local dimensions d > 0, plus exact
    integer threshold jump at r = 9, d = 10 and finite-tail certificate replay;
  - Theorem B: Closed-form second-regime step points on {1,...,r, r+2, inf}:
    gamma_r^(2)(d) = 2(r+1) / (2(d+1)^(r+2) + (r-d)(d+2)^(r+1) + (d+r+2)d^(r+1))
    with exact alternating-contact and shifted-tail nonnegativity verification;
  - Theorem C: Strictly sharpened Blaschke-dual constant in Proposition S25 of
    Cao & Bai (arXiv:2611.34742v1) via optimal Cauchy-Schwarz weight lambda* = (1-a^2)/(1+a^2).

Author: Lluis Eriksson (MIT License)
Strict arithmetic discipline: pure int and fractions.Fraction only.
No float/complex literals, float()/complex()/eval()/exec(), / or ** operators, or float libs.
"""

from __future__ import annotations

import ast
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Tuple


SCHEMA_VERSION = "LOCAL-CERT-PHASE-1.0"

BANNED_MODULES = {
    "math",
    "cmath",
    "numpy",
    "scipy",
    "decimal",
    "mpmath",
    "sympy",
    "torch",
    "jax",
}
BANNED_CALLS = {"float", "complex", "eval", "exec", "from_float", "from_decimal"}


def parse_frac(pair: Any) -> Fraction:
    if isinstance(pair, int) and not isinstance(pair, bool):
        return Fraction(pair, 1)
    if (
        isinstance(pair, list)
        and len(pair) == 2
        and isinstance(pair[0], int)
        and not isinstance(pair[0], bool)
        and isinstance(pair[1], int)
        and not isinstance(pair[1], bool)
        and pair[1] > 0
    ):
        return Fraction(pair[0], pair[1])
    raise ValueError(f"Invalid exact rational encoding: {pair!r}")


def ipow(base: int, exp: int) -> int:
    if exp < 0:
        raise ValueError("Negative exponent not permitted in integer ipow")
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res = res * b
        b = b * b
        e = e >> 1
    return res


def fpow(base: Fraction, exp: int) -> Fraction:
    if exp < 0:
        raise ValueError("Negative exponent not permitted in Fraction fpow")
    res = Fraction(1, 1)
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res = res * b
        b = b * b
        e = e >> 1
    return res


def binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num = num * (n - k + i)
        den = den * i
    return num // den


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    if b == 0:
        raise ZeroDivisionError("Exact rational division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def ast_audit_zero_float(filepath: Path) -> Tuple[bool, List[str]]:
    src = filepath.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(filepath))
    violations: List[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"line {node.lineno}: forbidden numeric literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in BANNED_MODULES:
                    violations.append(f"line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in BANNED_MODULES:
                    violations.append(f"line {node.lineno}: forbidden from-import {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in BANNED_CALLS:
                violations.append(f"line {node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in BANNED_CALLS:
                violations.append(f"line {node.lineno}: forbidden method .{node.func.attr}()")
        elif isinstance(node, (ast.Div, ast.Pow)):
            violations.append(f"line {getattr(node, 'lineno', 0)}: forbidden operator {type(node).__name__}")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Div, ast.Pow)):
            violations.append(f"line {node.lineno}: forbidden augmented operator {type(node.op).__name__}")
    return (len(violations) == 0, violations)


# ---------------------------------------------------------------------------
# Exact Rational Polynomial Helpers (for Lemma S30 Shifted-Tail Certificates)
# ---------------------------------------------------------------------------

def poly_add(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    n = max(len(a), len(b))
    return [
        (a[i] if i < len(a) else Fraction(0, 1)) + (b[i] if i < len(b) else Fraction(0, 1))
        for i in range(n)
    ]


def poly_sub(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    n = max(len(a), len(b))
    return [
        (a[i] if i < len(a) else Fraction(0, 1)) - (b[i] if i < len(b) else Fraction(0, 1))
        for i in range(n)
    ]


def poly_mul(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    out = [Fraction(0, 1) for _ in range(len(a) + len(b) - 1)]
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            out[i + j] = out[i + j] + ai * bj
    return out


def poly_scale(s: Fraction, a: List[Fraction]) -> List[Fraction]:
    return [s * c for c in a]


def poly_eval(a: List[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0, 1)
    for c in reversed(a):
        acc = acc * x + c
    return acc


def poly_shift(a: List[Fraction], shift: Fraction) -> List[Fraction]:
    """Return exact polynomial b(t) = a(t + shift)."""
    res = [Fraction(0, 1)]
    lin = [shift, Fraction(1, 1)]
    lin_pow = [Fraction(1, 1)]
    for coeff in a:
        if coeff != 0:
            res = poly_add(res, poly_scale(coeff, lin_pow))
        lin_pow = poly_mul(lin_pow, lin)
    return res


def lagrange_interpolate(nodes: List[int], values: List[Fraction]) -> List[Fraction]:
    """Exact rational Lagrange interpolation of polynomial R of degree <= len(nodes)-1."""
    n = len(nodes)
    res = [Fraction(0, 1)]
    for i in range(n):
        yi = values[i]
        if yi == 0:
            continue
        xi = nodes[i]
        num_poly = [Fraction(1, 1)]
        den = 1
        for k in range(n):
            if k == i:
                continue
            xk = nodes[k]
            num_poly = poly_mul(num_poly, [Fraction(-xk, 1), Fraction(1, 1)])
            den = den * (xi - xk)
        scale = frac_div(yi, Fraction(den, 1))
        res = poly_add(res, poly_scale(scale, num_poly))
    return res


def is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def verify_alternating_certificate(
    r: int, d: Fraction, nodes: List[int], M: int
) -> Tuple[bool, str, Fraction, Fraction]:
    """Full Lemma S30 exact rational verification for node set nodes (length r+1) + inf."""
    if not (is_strict_int(r) and is_strict_int(M) and isinstance(nodes, list)):
        return False, "r, M must be strict integers and nodes a list", Fraction(0, 1), Fraction(0, 1)
    if any(not is_strict_int(x) for x in nodes):
        return False, "all nodes must be strict integers", Fraction(0, 1), Fraction(0, 1)
    if len(nodes) != r + 1:
        return False, "nodes must have length r+1", Fraction(0, 1), Fraction(0, 1)
    if any(nodes[i] >= nodes[i + 1] for i in range(r)) or nodes[0] < 1:
        return False, "nodes must be strictly increasing positive integers", Fraction(0, 1), Fraction(0, 1)
    if M < nodes[-1]:
        return False, "tail cutoff M must be >= j_{r+1}", Fraction(0, 1), Fraction(0, 1)

    d1 = d + Fraction(1, 1)
    h = Fraction(-1 if ((r + 1) % 2 == 1) else 1, 1)

    # Interpolate R(x) with G(j_i) = h + d1^{-j_i} R(j_i) = (-1)^i (0-indexed i=0..r)
    ys: List[Fraction] = []
    for i, ji in enumerate(nodes):
        target = Fraction(1 if (i % 2 == 0) else -1, 1)
        ys.append(fpow(d1, ji) * (target - h))
    R_poly = lagrange_interpolate(nodes, ys)

    # Compute exact dual weights mu_i and mu_inf via Lagrange extrapolation to 0:
    # R(0) = sum c_i R(j_i) => G(0) = sum (c_i d1^{j_i}) G(j_i) + (1 - sum c_i d1^{j_i}) G(inf)
    mus: List[Fraction] = []
    for i, ji in enumerate(nodes):
        num = 1
        den = 1
        for k, jk in enumerate(nodes):
            if k == i:
                continue
            num = num * (-jk)
            den = den * (ji - jk)
        ci = Fraction(num, den)
        mu_i = ci * fpow(d1, ji)
        expected_sign = 1 if (i % 2 == 0) else -1
        if expected_sign * mu_i <= 0:
            return False, f"Dual weight sign mismatch at node j={ji}", Fraction(0, 1), Fraction(0, 1)
        mus.append(mu_i)

    mu_inf = Fraction(1, 1) - sum(mus, Fraction(0, 1))
    if h * mu_inf <= 0:
        return False, "Dual infinity weight sign mismatch", Fraction(0, 1), Fraction(0, 1)

    # Verify extrapolation basis identities: sum mu_i d1^{-j_i} j_i^k = 1_{k=0} for 0 <= k <= r
    for k in range(r + 1):
        lhs = Fraction(0, 1)
        for mu_i, ji in zip(mus, nodes):
            lhs = lhs + frac_div(mu_i * Fraction(ipow(ji, k), 1), fpow(d1, ji))
        expected = Fraction(1, 1) if k == 0 else Fraction(0, 1)
        if lhs != expected:
            return False, f"Extrapolation moment identity failed at k={k}", Fraction(0, 1), Fraction(0, 1)

    beta = h + poly_eval(R_poly, Fraction(0, 1))
    tv = sum((abs(m) for m in mus), Fraction(0, 1)) + abs(mu_inf)
    if beta != tv:
        return False, f"Strong duality mismatch: G(0)={beta} != TV={tv}", Fraction(0, 1), Fraction(0, 1)
    if beta <= Fraction(1, 1):
        return False, "beta must be > 1", Fraction(0, 1), Fraction(0, 1)

    # Check prefix |G(w)| <= 1 for all integers 1 <= w <= M
    for w in range(1, M + 1):
        gw = h + frac_div(poly_eval(R_poly, Fraction(w, 1)), fpow(d1, w))
        if abs(gw) > Fraction(1, 1):
            return False, f"Prefix feasibility violated at w={w}: |G({w})|={abs(gw)} > 1", beta, Fraction(0, 1)

    # Check shifted tail nonnegativity: Q = (-1)^r p = (-1)^r R / (beta - h), S(x) = (d+1)Q(x) - Q(x+1)
    sgn_r = Fraction(-1 if (r % 2 == 1) else 1, 1)
    Q_poly = poly_scale(frac_div(sgn_r, beta - h), R_poly)
    Q_plus1 = poly_shift(Q_poly, Fraction(1, 1))
    S_poly = poly_sub(poly_scale(d1, Q_poly), Q_plus1)

    Q_shift = poly_shift(Q_poly, Fraction(M, 1))
    S_shift = poly_shift(S_poly, Fraction(M, 1))
    if any(c < 0 for c in Q_shift):
        return False, f"Shifted Q({M}+t) has negative coefficient", beta, Fraction(0, 1)
    if any(c < 0 for c in S_shift):
        return False, f"Shifted S({M}+t) has negative coefficient", beta, Fraction(0, 1)

    gamma = frac_div(Fraction(2, 1), Fraction(1, 1) + beta)
    return True, "OK", beta, gamma


# ---------------------------------------------------------------------------
# Mode 1: Consecutive-Node Universal Formula & Phase Boundary (Theorem A)
# ---------------------------------------------------------------------------

def verify_consecutive_phase_boundary(cert: Dict[str, Any]) -> Tuple[bool, str]:
    r = cert["r"]
    d = parse_frac(cert["d"])
    if not is_strict_int(r) or r < 0 or d <= 0:
        return False, "Require strict integer r >= 0 and rational d > 0"

    d1 = d + Fraction(1, 1)
    d2 = d + Fraction(2, 1)
    lhs_phase = fpow(d2, r + 1) - fpow(d, r + 1)
    rhs_phase = Fraction(2, 1) * fpow(d1, r + 1)
    in_consecutive_regime = lhs_phase <= rhs_phase

    if in_consecutive_regime != cert["claimed_in_consecutive_regime"]:
        return False, f"Phase classification mismatch: computed {in_consecutive_regime} != claimed"

    formula_denom = fpow(d2, r + 1) + fpow(d, r + 1)
    formula_gamma = frac_div(Fraction(2, 1), formula_denom)
    if formula_gamma != parse_frac(cert["claimed_consecutive_formula_gamma"]):
        return False, "Consecutive formula gamma mismatch"

    nodes = list(range(1, r + 2))
    if in_consecutive_regime:
        M = cert.get("tail_cutoff_M", r + 1)
        ok, msg, beta, gamma = verify_alternating_certificate(r, d, nodes, M)
        if not ok:
            return False, f"Consecutive certificate replay failed: {msg}"
        if gamma != formula_gamma:
            return False, f"Replayed gamma {gamma} != universal closed form {formula_gamma}"
        return True, f"Verified Theorem A IN-REGIME (r={r}, d={d}): gamma_{r}({d}) = {gamma} = 2/((d+2)^{r+1}+d^{r+1})"
    else:
        # Independently replay G_consec(r+2) via exact rational Lagrange interpolation on {1..r+1}!
        h = Fraction(-1 if ((r + 1) % 2 == 1) else 1, 1)
        ys = [fpow(d1, ji) * (Fraction(1 if (i % 2 == 0) else -1, 1) - h) for i, ji in enumerate(nodes)]
        R_consec = lagrange_interpolate(nodes, ys)
        g_r2_replay = h + frac_div(poly_eval(R_consec, Fraction(r + 2, 1)), fpow(d1, r + 2))
        overshoot = frac_div(lhs_phase, fpow(d1, r + 1)) - Fraction(1, 1)
        if abs(g_r2_replay) != overshoot:
            return False, f"Lagrange replay |G(r+2)|={abs(g_r2_replay)} != formula {overshoot}"
        if overshoot <= Fraction(1, 1):
            return False, "Expected |G_consec(r+2)| > 1 outside consecutive regime"
        claimed_g_r2 = parse_frac(cert["claimed_abs_G_r2"])
        if overshoot != claimed_g_r2:
            return False, f"|G(r+2)| mismatch: computed {overshoot} != claimed {claimed_g_r2}"
        # Optionally also verify the true post-bifurcation optimal certificate if nodes_true supplied!
        if "true_nodes" in cert:
            M_true = cert["true_tail_cutoff_M"]
            ok_t, msg_t, _, gamma_true = verify_alternating_certificate(r, d, cert["true_nodes"], M_true)
            if not ok_t:
                return False, f"Post-bifurcation optimal certificate failed: {msg_t}"
            if gamma_true <= formula_gamma:
                return False, "Post-bifurcation gamma must strictly exceed consecutive lower bound"
            if gamma_true != parse_frac(cert["claimed_true_gamma"]):
                return False, "Claimed post-bifurcation gamma mismatch"
            return True, (
                f"Verified Theorem A BIFURCATION (r={r}, d={d}): |G_consec(r+2)|={overshoot}>1, "
                f"true gamma_{r}({d})={gamma_true} > consec LB {formula_gamma}"
            )
        return True, f"Verified Theorem A BIFURCATION (r={r}, d={d}): |G_consec(r+2)|={overshoot} > 1 (consecutive formula fails)"


# ---------------------------------------------------------------------------
# Mode 2: Exact Second-Regime Closed-Form Formula {1,...,r, r+2, inf} (Theorem B)
# ---------------------------------------------------------------------------

def verify_second_regime_exact(cert: Dict[str, Any]) -> Tuple[bool, str]:
    r = cert["r"]
    d = parse_frac(cert["d"])
    if not is_strict_int(r) or r < 2 or d <= 0:
        return False, "Theorem B requires strict integer r >= 2 and rational d > 0"

    d1 = d + Fraction(1, 1)
    d2 = d + Fraction(2, 1)
    # Closed-form scaled denominator: (r+1)(1 + B_r^(2)(d)) = 2(d+1)^(r+2) + (r-d)(d+2)^(r+1) + (d+r+2)d^(r+1)
    scaled_denom = (
        Fraction(2, 1) * fpow(d1, r + 2)
        + (Fraction(r, 1) - d) * fpow(d2, r + 1)
        + (d + Fraction(r + 2, 1)) * fpow(d, r + 1)
    )
    formula_gamma2 = frac_div(Fraction(2 * (r + 1), 1), scaled_denom)
    if formula_gamma2 != parse_frac(cert["claimed_gamma2"]):
        return False, f"Second-regime closed form mismatch: {formula_gamma2} != {cert['claimed_gamma2']}"

    # Verify crossover identity: scaled_denom - (r+1)*((d+2)^(r+1)+d^(r+1)) = (d+1)*(2(d+1)^(r+1) - ((d+2)^(r+1)-d^(r+1)))
    consec_denom = fpow(d2, r + 1) + fpow(d, r + 1)
    lhs_cross = scaled_denom - Fraction(r + 1, 1) * consec_denom
    rhs_cross = d1 * (Fraction(2, 1) * fpow(d1, r + 1) - (fpow(d2, r + 1) - fpow(d, r + 1)))
    if lhs_cross != rhs_cross:
        return False, "Second-regime crossover identity failed"

    # Full Lemma S30 exact rational verification on nodes {1,...,r, r+2}
    nodes = list(range(1, r + 1)) + [r + 2]
    M = cert.get("tail_cutoff_M", r + 2)
    ok, msg, beta, gamma = verify_alternating_certificate(r, d, nodes, M)
    if not ok:
        return False, f"Second-regime Lemma S30 replay failed: {msg}"
    if gamma != formula_gamma2:
        return False, f"Replayed gamma {gamma} != closed-form {formula_gamma2}"
    # Verify strictly above consecutive lower bound (confirming d < d_crit(r))
    consec_lb = frac_div(Fraction(2, 1), consec_denom)
    if not (gamma > consec_lb):
        return False, "Second-regime point must lie strictly below d_crit(r)"

    return True, f"Verified Theorem B SECOND REGIME (r={r}, d={d}): gamma_{r}({d}) = {gamma} > consec LB {consec_lb}"


# ---------------------------------------------------------------------------
# Mode 3: Sharpened Blaschke-Dual Constant in Proposition S25 (Theorem C)
# ---------------------------------------------------------------------------

def verify_blaschke_dual_sharpening(cert: Dict[str, Any]) -> Tuple[bool, str]:
    d = parse_frac(cert["d"])
    s = cert["s"]
    if d <= 0 or not is_strict_int(s) or s < 1:
        return False, "Require rational d > 0 and strict integer s >= 1"

    # alpha = 1 / (d + 1)
    alpha = frac_div(Fraction(1, 1), d + Fraction(1, 1))
    a2 = alpha * alpha
    u = Fraction(1, 1) - a2
    v = Fraction(1, 1) + a2
    lam_star = frac_div(u, v)
    if lam_star != parse_frac(cert["claimed_lambda_star"]):
        return False, "lambda_star mismatch"

    # Verify first Cauchy-Schwarz factor: 1 + lam_star * (1+a^2)/(1-a^2) == 2 exactly!
    factor1 = Fraction(1, 1) + lam_star * frac_div(v, u)
    if factor1 != Fraction(2, 1):
        return False, f"Optimal Cauchy-Schwarz factor1 != 2: got {factor1}"

    # Verify universal algebraic dominance: u * v = 1 - a^4 < 1 <=> sqrt(v/u) < 1/u
    if u * v != Fraction(1, 1) - a2 * a2 or not (u * v < Fraction(1, 1)):
        return False, "Strict dominance u*v = 1 - alpha^4 < 1 failed"

    # Verify certified rational upper bound on (our_bound_sq / cb_bound_sq) using exact rational pi bracket
    # Using classic Archimedes/Machin rational bracket 355/113 > pi > 314159/100000
    pi_lo = Fraction(314159, 100000)
    pi_hi = Fraction(355, 113)
    # Cao-Bai bound squared: ((2 + pi) / u) * s >= ((2 + pi_lo) / u) * s
    cb_sq_lb = frac_div(Fraction(2, 1) + pi_lo, u) * Fraction(s, 1)
    # Our bound squared: 2 + pi * s * sqrt(v/u).
    # Supply rational upper bound sqrt_vu_ub >= sqrt(v/u) verified by sqrt_vu_ub^2 >= v/u!
    sqrt_vu_ub = parse_frac(cert["sqrt_vu_ub"])
    if sqrt_vu_ub <= 0 or sqrt_vu_ub * sqrt_vu_ub < frac_div(v, u):
        return False, "sqrt_vu_ub does not upper-bound sqrt((1+a^2)/(1-a^2))"
    ours_sq_ub = Fraction(2, 1) + pi_hi * Fraction(s, 1) * sqrt_vu_ub
    if not (ours_sq_ub < cb_sq_lb):
        return False, f"Our squared bound {ours_sq_ub} did not strictly beat Cao-Bai {cb_sq_lb}"

    claimed_ratio_ub = parse_frac(cert["claimed_sq_ratio_ub"])
    actual_ratio_ub = frac_div(ours_sq_ub, cb_sq_lb)
    if actual_ratio_ub > claimed_ratio_ub:
        return False, f"Squared ratio {actual_ratio_ub} exceeded claimed {claimed_ratio_ub}"

    return True, (
        f"Verified Theorem C Blaschke dual (d={d}, s={s}): lambda*={lam_star}, "
        f"ours^2/CB^2 <= {claimed_ratio_ub} (< 1)"
    )


# ---------------------------------------------------------------------------
# Dispatcher & Manifest Verification
# ---------------------------------------------------------------------------

def verify_certificate(cert: Dict[str, Any]) -> Tuple[bool, str]:
    if cert.get("schema") != SCHEMA_VERSION:
        return False, f"Unsupported schema: {cert.get('schema')!r}"
    mode = cert.get("mode")
    try:
        if mode == "consecutive_phase_boundary":
            return verify_consecutive_phase_boundary(cert)
        elif mode == "second_regime_exact":
            return verify_second_regime_exact(cert)
        elif mode == "blaschke_dual_sharpening":
            return verify_blaschke_dual_sharpening(cert)
        else:
            return False, f"Unknown mode: {mode!r}"
    except Exception as exc:
        return False, f"Verification exception: {exc}"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    h.update(path.read_bytes())
    return h.hexdigest()


def verify_directory(cert_dir: Path) -> bool:
    manifest_path = cert_dir.joinpath("MANIFEST.sha256")
    if not manifest_path.exists():
        print("FAIL: MANIFEST.sha256 missing")
        return False
    expected_hashes: Dict[str, str] = {}
    for line in manifest_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        parts = line.split()
        if len(parts) != 2:
            print(f"FAIL: malformed manifest line: {line}")
            return False
        expected_hashes[parts[1]] = parts[0]

    json_files = sorted(cert_dir.glob("*.json"))
    if len(json_files) != len(expected_hashes):
        print(f"FAIL: manifest count {len(expected_hashes)} != json count {len(json_files)}")
        return False

    all_ok = True
    for jf in json_files:
        actual_hash = sha256_file(jf)
        if expected_hashes.get(jf.name) != actual_hash:
            print(f"FAIL {jf.name}: SHA-256 mismatch")
            all_ok = False
            continue
        cert = json.loads(jf.read_text(encoding="utf-8"))
        ok, msg = verify_certificate(cert)
        status = "PASS" if ok else "FAIL"
        print(f"[{status}] {jf.name}: {msg}")
        if not ok:
            all_ok = False
    return all_ok


def main() -> int:
    ok_ast, viols = ast_audit_zero_float(Path(__file__))
    if not ok_ast:
        print("FAIL: AST zero-float self-audit failed:")
        for v in viols:
            print(f"  {v}")
        return 1
    if len(sys.argv) < 2:
        print("Usage: python src/local_cert_phase_verifier.py <cert_dir_or_file>")
        return 2
    target = Path(sys.argv[1])
    if target.is_dir():
        return 0 if verify_directory(target) else 1
    cert = json.loads(target.read_text(encoding="utf-8"))
    ok, msg = verify_certificate(cert)
    print(f"[{'PASS' if ok else 'FAIL'}] {target.name}: {msg}")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
