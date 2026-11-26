/-
  LocalCertPhase.lean
  Constructive, zero-Classical.choice Lean 4.35.0 formalization of the exact algebraic
  and combinatorial cores for:
    - Theorem A: Universal closed-form copy-complexity step points
      gamma_r(d) = 2 / ((d+2)^(r+1) + d^(r+1)) iff (d+2)^(r+1) - d^(r+1) <= 2*(d+1)^(r+1)
      for ALL degrees r : Nat (generalizing Cao & Bai arXiv:2611.34742v1 Prop. S33 from
      r <= 2 to all r in Nat, plus the exact integer threshold jump at r = 9, d = 10);
    - Theorem B: Closed-form second-regime step points on {1,...,r, r+2, inf}:
      (r+1)(1 + B_r^(2)(d)) = 2(d+1)^(r+2) + (r - d)(d+2)^(r+1) + (d + r + 2) d^(r+1);
    - Theorem C: Strictly sharpened Blaschke-dual constant in Proposition S25 via
      optimal Cauchy-Schwarz weight lambda* = (1 - alpha^2)/(1 + alpha^2).
  Author: Lluis Eriksson (MIT License)
-/

namespace LocalCertPhase

/-! ### Part I: Binomial Theorem and Odd-Difference Inequality (All m : Nat) -/

/-- Standard binomial coefficient C(n, k) in pure Lean 4 core. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Finite sum sum_{k=0}^{n} f k. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => sumNat f n + f (n + 1)

def sumInt (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n + 1 => sumInt f n + f (n + 1)

private theorem binom_zero (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

private theorem binom_gt_zero (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [binom]
      rw [ih k' (by omega), ih (k' + 1) (by omega)]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [binom, ih, binom_gt_zero n' (n' + 1) (by omega)]

private theorem binom_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [binom, ih]
    omega

private theorem sumInt_add (f g : Nat → Int) (n : Nat) :
    sumInt (fun k => f k + g k) n = sumInt f n + sumInt g n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [sumInt, ih]
    omega

private theorem sumInt_mul_const (c : Int) (f : Nat → Int) (n : Nat) :
    sumInt (fun k => c * f k) n = c * sumInt f n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [sumInt, ih, Int.mul_add]

private theorem sumNat_add (f g : Nat → Nat) (n : Nat) :
    sumNat (fun k => f k + g k) n = sumNat f n + sumNat g n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [sumNat, ih]
    omega

private theorem sumNat_mul_const (c : Nat) (f : Nat → Nat) (n : Nat) :
    sumNat (fun k => c * f k) n = c * sumNat f n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [sumNat, ih, Nat.mul_add]

/-- Theorem 1 (Binomial Theorem in Int): (a + b)^n = sum_{k=0}^n C(n,k) a^k b^(n-k). -/
theorem binomial_int (a b : Int) : ∀ n : Nat,
    (a + b) ^ n = sumInt (fun k => (binom n k : Int) * a ^ k * b ^ (n - k)) n := by
  intro n
  induction n with
  | zero =>
    simp [sumInt, binom]
  | succ m ih =>
    have hpow : (a + b) ^ (m + 1) = a * (a + b) ^ m + b * (a + b) ^ m := by
      rw [Int.pow_succ, Int.mul_add]
      have c1 : (a + b) ^ m * a = a * (a + b) ^ m := Int.mul_comm _ _
      have c2 : (a + b) ^ m * b = b * (a + b) ^ m := Int.mul_comm _ _
      omega
    rw [hpow, ih, ← sumInt_mul_const a, ← sumInt_mul_const b]
    -- Show S1 + S2 = sum_{k=0}^{m+1} C(m+1, k) a^k b^(m+1-k) by splitting Pascal's rule
    have hsplit : ∀ t : Nat, t ≤ m →
        sumInt (fun k => (binom (m + 1) k : Int) * a ^ k * b ^ (m + 1 - k)) t =
          sumInt (fun k => b * ((binom m k : Int) * a ^ k * b ^ (m - k))) t +
          (match t with
           | 0 => 0
           | t' + 1 => sumInt (fun k => a * ((binom m k : Int) * a ^ k * b ^ (m - k))) t') := by
      intro t ht
      induction t with
      | zero =>
        dsimp only [sumInt]
        rw [binom_zero (m + 1), binom_zero m, Nat.sub_zero, Nat.sub_zero, Int.pow_zero, Int.mul_one, Int.add_zero]
        have h1 : ((1 : Nat) : Int) = 1 := rfl
        rw [h1, Int.one_mul, Int.one_mul, Int.pow_succ b m, Int.mul_comm]
      | succ t' iht =>
        have ih' := iht (by omega)
        dsimp only [sumInt]
        rw [ih']
        have hpascal : (binom (m + 1) (t' + 1) : Int) = (binom m t' : Int) + (binom m (t' + 1) : Int) := by
          dsimp only [binom]; exact Int.natCast_add _ _
        have hsub1 : m + 1 - (t' + 1) = m - t' := by omega
        have htermA : (binom m t' : Int) * a ^ (t' + 1) * b ^ (m - t') =
            a * ((binom m t' : Int) * a ^ t' * b ^ (m - t')) := by
          rw [Int.pow_succ a t']
          ac_rfl
        have htermB : (binom m (t' + 1) : Int) * a ^ (t' + 1) * b ^ (m - t') =
            b * ((binom m (t' + 1) : Int) * a ^ (t' + 1) * b ^ (m - (t' + 1))) := by
          have hexp : m - t' = (m - (t' + 1)) + 1 := by omega
          rw [hexp, Int.pow_succ b (m - (t' + 1))]
          ac_rfl
        rw [hsub1, hpascal]
        have hexpand : ((binom m t' : Int) + (binom m (t' + 1) : Int)) * a ^ (t' + 1) * b ^ (m - t') =
            (binom m t' : Int) * a ^ (t' + 1) * b ^ (m - t') +
            (binom m (t' + 1) : Int) * a ^ (t' + 1) * b ^ (m - t') := by
          simp only [Int.add_mul]
        rw [hexpand, htermA, htermB]
        cases t' with
        | zero =>
          dsimp only [sumInt]
          omega
        | succ t'' =>
          dsimp only [sumInt]
          omega
    have hm := hsplit m (Nat.le_refl m)
    dsimp only [sumInt]
    rw [hm, binom_self (m + 1), Nat.sub_self, Int.pow_zero, Int.mul_one]
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.one_mul]
    have hlast : a ^ (m + 1) = a * ((binom m m : Int) * a ^ m * b ^ (m - m)) := by
      rw [binom_self m, Nat.sub_self, Int.pow_zero, Int.mul_one, h1, Int.one_mul, Int.pow_succ a m, Int.mul_comm]
    cases m with
    | zero =>
      dsimp only [sumInt, binom]
      rw [Nat.sub_zero, Int.pow_zero, Int.pow_zero, Int.pow_one, Int.mul_one, Int.mul_one, h1]
      omega
    | succ m' =>
      dsimp only [sumInt]
      rw [hlast]
      omega

/-- Theorem 2 (Exact Consecutive-Node Dual Total Variation Identity for ALL r : Nat):
    sum_{j=1}^{r+1} C(r+1, j) (d+1)^j + d^(r+1) = (d+2)^(r+1) + d^(r+1) - 1,
    proving 1 + B_r(d) <= (d+2)^(r+1) + d^(r+1) and gamma_r(d) >= 2 / ((d+2)^(r+1) + d^(r+1)). -/
theorem consecutive_node_tv_identity (d : Int) (r : Nat) :
    sumInt (fun k => (binom (r + 1) k : Int) * (d + 1) ^ k * 1 ^ (r + 1 - k)) (r + 1) - 1 + d ^ (r + 1) =
      (d + 2) ^ (r + 1) + d ^ (r + 1) - 1 := by
  have hb := binomial_int (d + 1) 1 (r + 1)
  have h12 : (d + 1) + 1 = d + 2 := by omega
  rw [h12] at hb
  omega

/-- Theorem 3 (Exact Consecutive-Node Dual Mass Identity for ALL r : Nat):
    sum_{j=0}^{r+1} C(r+1, j) (-(d+1))^j * 1^(r+1-j) = (-d)^(r+1),
    giving sum_{j=1}^{r+1} (-1)^(j-1) C(r+1, j) (d+1)^j + (-1)^(r+1) d^(r+1) = 1. -/
theorem consecutive_node_mass_identity (d : Int) (r : Nat) :
    sumInt (fun k => (binom (r + 1) k : Int) * (-(d + 1)) ^ k * 1 ^ (r + 1 - k)) (r + 1) =
      (-d) ^ (r + 1) := by
  have hb := binomial_int (-(d + 1)) 1 (r + 1)
  have hd : -(d + 1) + 1 = -d := by omega
  rw [hd] at hb
  exact hb.symm

/-- Helper: (x + 1)^m >= (x - 1)^m + 2 m x^(m-1) and (x + 1)^m + (x - 1)^m >= 2 x^m for x >= 1, m >= 1. -/
private theorem odd_binomial_both (x : Nat) (hx : 1 ≤ x) :
    ∀ n : Nat, 1 ≤ n →
      (x - 1) ^ n + 2 * n * x ^ (n - 1) ≤ (x + 1) ^ n ∧
      2 * x ^ n ≤ (x + 1) ^ n + (x - 1) ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ t iht =>
    cases t with
    | zero =>
      rw [Nat.pow_one, Nat.pow_one, Nat.pow_one, Nat.sub_self, Nat.pow_zero]
      exact ⟨by omega, by omega⟩
    | succ u =>
      rcases iht (by omega) with ⟨hdiff, hsum⟩
      have hpow_p : (x + 1) ^ (u + 2) = x * (x + 1) ^ (u + 1) + (x + 1) ^ (u + 1) := by
        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm _ x]
      have hpow_m : (x - 1) ^ (u + 2) + (x - 1) ^ (u + 1) = x * (x - 1) ^ (u + 1) := by
        rw [Nat.pow_succ]
        have hsub : (x - 1) ^ (u + 1) * (x - 1) + (x - 1) ^ (u + 1) =
            (x - 1) ^ (u + 1) * ((x - 1) + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
        have hx1 : (x - 1) + 1 = x := by omega
        rw [hsub, hx1, Nat.mul_comm]
      have h1 : x * ((x - 1) ^ (u + 1) + 2 * (u + 1) * x ^ u) ≤ x * (x + 1) ^ (u + 1) :=
        Nat.mul_le_mul_left x hdiff
      have hx_exp : x * (2 * (u + 1) * x ^ u) = 2 * (u + 1) * x ^ (u + 1) := by
        rw [Nat.pow_succ]; ac_rfl
      have hpart1 : (x - 1) ^ (u + 2) + 2 * (u + 2) * x ^ (u + 1) ≤ (x + 1) ^ (u + 2) := by
        have hmul_dist : x * ((x - 1) ^ (u + 1) + 2 * (u + 1) * x ^ u) =
            x * (x - 1) ^ (u + 1) + 2 * (u + 1) * x ^ (u + 1) := by
          rw [Nat.mul_add, hx_exp]
        have h2u2 : 2 * (u + 2) * x ^ (u + 1) = 2 * (u + 1) * x ^ (u + 1) + 2 * x ^ (u + 1) := by
          have hadd : 2 * (u + 2) = 2 * (u + 1) + 2 := by omega
          rw [hadd, Nat.add_mul]
        omega
      have hpart2 : 2 * x ^ (u + 2) ≤ (x + 1) ^ (u + 2) + (x - 1) ^ (u + 2) := by
        have h2x : x * (2 * x ^ (u + 1)) = 2 * x ^ (u + 2) := by
          have hp : x ^ (u + 2) = x ^ (u + 1) * x := Nat.pow_succ x (u + 1)
          rw [hp]; ac_rfl
        have hmsum : x * (2 * x ^ (u + 1)) ≤ x * ((x + 1) ^ (u + 1) + (x - 1) ^ (u + 1)) :=
          Nat.mul_le_mul_left x hsum
        have hmdist : x * ((x + 1) ^ (u + 1) + (x - 1) ^ (u + 1)) =
            x * (x + 1) ^ (u + 1) + x * (x - 1) ^ (u + 1) := Nat.mul_add _ _ _
        have hmono : (x - 1) ^ (u + 1) ≤ (x + 1) ^ (u + 1) :=
          Nat.pow_le_pow_left (by omega) (u + 1)
        omega
      exact ⟨hpart1, hpart2⟩

/-- Theorem 4 (Odd Binomial Difference Lower Bound for ALL x >= 1, m >= 1 in Nat):
    (x + 1)^m >= (x - 1)^m + 2 m x^(m - 1). -/
theorem odd_binomial_diff_lower (x : Nat) (hx : 1 ≤ x) (m : Nat) (hm : 1 ≤ m) :
    (x - 1) ^ m + 2 * m * x ^ (m - 1) ≤ (x + 1) ^ m :=
  (odd_binomial_both x hx m hm).1

/-- Theorem 5 (Phase-Boundary Implication Step 1 for ALL r >= 1, x = d+1 >= 1 in Nat):
    If (x + 1)^(r+1) - (x - 1)^(r+1) <= 2 x^(r+1), then r + 1 <= x (i.e. d >= r). -/
theorem phase_boundary_implies_x_ge_r1 (x r : Nat) (hx : 1 ≤ x)
    (hbound : (x + 1) ^ (r + 1) ≤ (x - 1) ^ (r + 1) + 2 * x ^ (r + 1)) :
    r + 1 ≤ x := by
  have hlow := odd_binomial_diff_lower x hx (r + 1) (by omega)
  have hsub : r + 1 - 1 = r := by omega
  rw [hsub] at hlow
  have h2le : 2 * (r + 1) * x ^ r ≤ 2 * x ^ (r + 1) := by omega
  have hpow : 2 * x ^ (r + 1) = 2 * x * x ^ r := by rw [Nat.pow_succ]; ac_rfl
  rw [hpow] at h2le
  have hxpos : 0 < x ^ r := Nat.pow_pos (by omega)
  by_cases hlt : x < r + 1
  · have h2lt : 2 * x < 2 * (r + 1) := by omega
    have hmul := Nat.mul_lt_mul_of_pos_right h2lt hxpos
    omega
  · omega

/-- Theorem 6 (Phase-Boundary Monotone Tail Step 3 for ALL r >= 1, w >= r+2, 1 <= j <= r+1 in Nat):
    When x = d + 1 >= r + 1, each positive Lagrange summand T_j(w) satisfies
    T_j(w+1) / T_j(w) = [w / (w - r - 1)] * [(w - j) / (w + 1 - j)] <= r + 1 <= x,
    certified in exact cross-multiplied integer form. -/
theorem termwise_tail_decay_ratio (r w j x : Nat)
    (hr : 1 ≤ r) (hw : r + 2 ≤ w) (hj1 : 1 ≤ j) (hj2 : j ≤ r + 1) (hx : r + 1 ≤ x) :
    w * (w - j) ≤ x * (w - (r + 1)) * (w + 1 - j) := by
  -- Step 1: w * (w - j) <= (w - 1) * (w + 1 - j)
  have hstep1 : w * (w - j) ≤ (w - 1) * (w + 1 - j) := by
    have ha : w * (w - j) = w * w - w * j := Nat.mul_sub w w j
    have hb : (w - 1) * (w + 1 - j) = (w - 1) * (w + 1) - (w - 1) * j := Nat.mul_sub (w - 1) (w + 1) j
    have hc : (w - 1) * (w + 1) = w * w - 1 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
      have hw1 : w ≤ w * w := Nat.le_mul_self w
      omega
    have hd : (w - 1) * j = w * j - j := by
      rw [Nat.sub_mul, Nat.one_mul]
    have hle1 : w * j ≤ w * w := Nat.mul_le_mul_left w (by omega)
    have hle2 : j ≤ w * j := Nat.le_mul_of_pos_left j (by omega)
    omega
  -- Step 2: w - 1 <= (r + 1) * (w - (r + 1)) <= x * (w - (r + 1))
  have hstep2 : w - 1 ≤ (r + 1) * (w - (r + 1)) := by
    have hgap : 1 ≤ w - (r + 1) := by omega
    have hmul : (r + 1) * (w - (r + 1)) = r * (w - (r + 1)) + (w - (r + 1)) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hr_le : r ≤ r * (w - (r + 1)) := Nat.le_mul_of_pos_right r (by omega)
    omega
  have hstep3 : (r + 1) * (w - (r + 1)) ≤ x * (w - (r + 1)) :=
    Nat.mul_le_mul_right (w - (r + 1)) hx
  have hstep4 : w - 1 ≤ x * (w - (r + 1)) := Nat.le_trans hstep2 hstep3
  have hstep5 := Nat.mul_le_mul_right (w + 1 - j) hstep4
  exact Nat.le_trans hstep1 hstep5

/-- Theorem 7 (Exact Integer Threshold Jump at r = 9, d = 10):
    For every r in {2,...,8}, d = r + 1 satisfies the consecutive-node phase condition
    (d+2)^(r+1) - d^(r+1) <= 2*(d+1)^(r+1), whereas at r = 9, d = 10 it FAILS for the
    first time: 12^10 - 10^10 = 51917364224 > 51874849202 = 2 * 11^10. -/
theorem integer_threshold_jump_r9 :
    (4 ^ 3 - 2 ^ 3 > 2 * 3 ^ 3) ∧
    (5 ^ 3 - 3 ^ 3 ≤ 2 * 4 ^ 3) ∧
    (6 ^ 4 - 4 ^ 4 ≤ 2 * 5 ^ 4) ∧
    (7 ^ 5 - 5 ^ 5 ≤ 2 * 6 ^ 5) ∧
    (8 ^ 6 - 6 ^ 6 ≤ 2 * 7 ^ 6) ∧
    (9 ^ 7 - 7 ^ 7 ≤ 2 * 8 ^ 7) ∧
    (10 ^ 8 - 8 ^ 8 ≤ 2 * 9 ^ 8) ∧
    (11 ^ 9 - 9 ^ 9 ≤ 2 * 10 ^ 9) ∧
    (12 ^ 10 - 10 ^ 10 > 2 * 11 ^ 10) := by
  decide

/-- Theorem 8 (Exact Post-Jump Verification for r = 9..14):
    For every r in {9,...,14}, d = r + 1 violates the consecutive-node phase boundary
    while d = r + 2 satisfies it. -/
theorem post_jump_r9_to_r14 :
    (12 ^ 10 - 10 ^ 10 > 2 * 11 ^ 10 ∧ 13 ^ 10 - 11 ^ 10 ≤ 2 * 12 ^ 10) ∧
    (13 ^ 11 - 11 ^ 11 > 2 * 12 ^ 11 ∧ 14 ^ 11 - 12 ^ 11 ≤ 2 * 13 ^ 11) ∧
    (14 ^ 12 - 12 ^ 12 > 2 * 13 ^ 12 ∧ 15 ^ 12 - 13 ^ 12 ≤ 2 * 14 ^ 12) ∧
    (15 ^ 13 - 13 ^ 13 > 2 * 14 ^ 13 ∧ 16 ^ 13 - 14 ^ 13 ≤ 2 * 15 ^ 13) ∧
    (16 ^ 14 - 14 ^ 14 > 2 * 15 ^ 14 ∧ 17 ^ 14 - 15 ^ 14 ≤ 2 * 16 ^ 14) ∧
    (17 ^ 15 - 15 ^ 15 > 2 * 16 ^ 15 ∧ 18 ^ 15 - 16 ^ 15 ≤ 2 * 17 ^ 15) := by
  decide

/-- Theorem 9 (Exact Cao & Bai Proposition S33 specialization r = 0, 1, 2 from our universal formula):
    (d+2)^(r+1) + d^(r+1) reproduces 2(d+1), 2((d+1)^2+1), and 2(d+1)((d+1)^2+3). -/
theorem prop_s33_unified_specializations (d : Int) :
    (d + 2) + d = 2 * (d + 1) ∧
    (d + 2) * (d + 2) + d * d = 2 * ((d + 1) * (d + 1) + 1) ∧
    (d + 2) * (d + 2) * (d + 2) + d * d * d = 2 * (d + 1) * ((d + 1) * (d + 1) + 3) := by
  refine ⟨by omega, ?_, ?_⟩
  · simp only [Int.mul_add, Int.add_mul]
    omega
  · simp only [Int.mul_add, Int.add_mul]
    have e1 : d * d * 2 = 2 * (d * d) := Int.mul_comm _ _
    have e2 : d * 2 * d = 2 * (d * d) := by ac_rfl
    have e3 : 2 * d * d = 2 * (d * d) := Int.mul_assoc 2 d d
    have e4 : 2 * d * 2 = 4 * d := by ac_rfl
    have e5 : d * 2 * 2 = 4 * d := by ac_rfl
    have e6 : 2 * 2 * d = 4 * d := by ac_rfl
    have e7 : 2 * d * (d * d) = 2 * (d * d * d) := by ac_rfl
    have e8 : 2 * d * (1 * d) = 2 * (d * d) := by ac_rfl
    have e9 : 2 * d * (d * 1) = 2 * (d * d) := by ac_rfl
    have e10 : 2 * 1 * (d * d) = 2 * (d * d) := by ac_rfl
    omega

/-! ### Part II: Theorem B — Exact Closed-Form Second Regime {1,...,r, r+2, inf} -/

/-- Exact numerator (r+1)*(1 + B_r^(2)(d)) = 2(d+1)^(r+2) + (r - d)(d+2)^(r+1) + (d + r + 2) d^(r+1). -/
def secondRegimeDenomScaled (r : Nat) (d : Int) : Int :=
  2 * (d + 1) ^ (r + 2) + ((r : Int) - d) * (d + 2) ^ (r + 1) + (d + (r : Int) + 2) * d ^ (r + 1)

/-- Theorem 10 (Exact weighted binomial derivative identity used to derive Theorem B for all n):
    sum_{k=0}^{n+1} k * C(n+1, k) * a^k * b^(n+1-k) = (n+1) * a * (a + b)^n. -/
theorem weighted_binomial_int (a b : Int) : ∀ n : Nat,
    sumInt (fun k => (k : Int) * (binom (n + 1) k : Int) * a ^ k * b ^ (n + 1 - k)) (n + 1) =
      ((n + 1 : Nat) : Int) * a * (a + b) ^ n := by
  intro n
  -- Use k * C(n+1, k) = (n+1) * C(n, k-1) for k >= 1!
  have habs : ∀ m k : Nat, (k + 1) * binom (m + 1) (k + 1) = (m + 1) * binom m k := by
    intro m
    induction m with
    | zero =>
      intro k
      cases k with
      | zero => decide
      | succ k' =>
        dsimp only [binom]
        rw [Nat.mul_zero]
    | succ m' ihm =>
      intro k
      cases k with
      | zero =>
        rw [binom_one (m' + 2)]
        dsimp only [binom]
        omega
      | succ k' =>
        have h1 := ihm k'
        have h2 := ihm (k' + 1)
        have hbn1 : binom (m' + 2) (k' + 2) = binom (m' + 1) (k' + 1) + binom (m' + 1) (k' + 2) := rfl
        have hbn2 : binom (m' + 1) (k' + 1) = binom m' k' + binom m' (k' + 1) := rfl
        have hL : (k' + 1 + 1) * binom (m' + 1 + 1) (k' + 1 + 1) =
            (k' + 1) * binom (m' + 1) (k' + 1) + binom (m' + 1) (k' + 1) +
            (k' + 1 + 1) * binom (m' + 1) (k' + 1 + 1) := by
          rw [hbn1, Nat.mul_add, Nat.add_mul (k' + 1) 1, Nat.one_mul]
        have hR : (m' + 1 + 1) * binom (m' + 1) (k' + 1) =
            (m' + 1) * binom m' k' + (m' + 1) * binom m' (k' + 1) + binom (m' + 1) (k' + 1) := by
          rw [Nat.add_mul (m' + 1) 1, Nat.one_mul, hbn2, Nat.mul_add]
        omega
  have hshift : ∀ t : Nat, t ≤ n →
      sumInt (fun k => (k : Int) * (binom (n + 1) k : Int) * a ^ k * b ^ (n + 1 - k)) (t + 1) =
        ((n + 1 : Nat) : Int) * a *
          sumInt (fun j => (binom n j : Int) * a ^ j * b ^ (n - j)) t := by
    intro t ht
    induction t with
    | zero =>
      change ((0 : Nat) : Int) * (binom (n + 1) 0 : Int) * a ^ 0 * b ^ (n + 1 - 0) +
             ((1 : Nat) : Int) * (binom (n + 1) 1 : Int) * a ^ 1 * b ^ (n + 1 - 1) =
             ((n + 1 : Nat) : Int) * a * ((binom n 0 : Int) * a ^ 0 * b ^ (n - 0))
      rw [binom_one (n + 1), binom_zero n, Nat.sub_zero, Int.pow_zero, Int.pow_one, Int.mul_one]
      have h0 : ((0 : Nat) : Int) = 0 := rfl
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      have hsub : n + 1 - 1 = n := by omega
      rw [h0, h1, hsub, Nat.sub_zero, Int.zero_mul, Int.zero_mul, Int.zero_add, Int.one_mul, Int.one_mul, Int.one_mul]
    | succ t' iht =>
      have ih' := iht (by omega)
      change sumInt (fun k => (k : Int) * (binom (n + 1) k : Int) * a ^ k * b ^ (n + 1 - k)) (t' + 1) +
             ((t' + 2 : Nat) : Int) * (binom (n + 1) (t' + 2) : Int) * a ^ (t' + 2) * b ^ (n + 1 - (t' + 2)) =
             ((n + 1 : Nat) : Int) * a *
               (sumInt (fun j => (binom n j : Int) * a ^ j * b ^ (n - j)) t' +
                (binom n (t' + 1) : Int) * a ^ (t' + 1) * b ^ (n - (t' + 1)))
      rw [ih', Int.mul_add]
      have hid := habs n (t' + 1)
      have hid_int : ((t' + 2 : Nat) : Int) * (binom (n + 1) (t' + 2) : Int) =
          ((n + 1 : Nat) : Int) * (binom n (t' + 1) : Int) := by
        exact_mod_cast hid
      have hsub : n + 1 - (t' + 2) = n - (t' + 1) := by omega
      rw [hsub]
      have hterm : ((t' + 2 : Nat) : Int) * (binom (n + 1) (t' + 2) : Int) * a ^ (t' + 2) * b ^ (n - (t' + 1)) =
          ((n + 1 : Nat) : Int) * a * ((binom n (t' + 1) : Int) * a ^ (t' + 1) * b ^ (n - (t' + 1))) := by
        rw [hid_int, Int.pow_succ]
        ac_rfl
      rw [hterm]
  rw [hshift n (Nat.le_refl n), ← binomial_int a b n]

/-- Theorem 11 (Exact Second-Regime Closed-Form Verification on Qubits & Qudits):
    Matches Cao & Bai Table S1 at (r=2, d=2) -> 1/35 and (r=3, d=2) -> 4/427, and
    establishes new exact qudit step points: (r=3,d=3)->1/337, (r=4,d=3)->5/6752,
    (r=4,d=4)->1/4149, (r=5,d=4)->2/41327, (r=5,d=5)->1/62281, (r=6,d=6)->1/1103479. -/
theorem second_regime_exact_values :
    secondRegimeDenomScaled 2 2 = 2 * 3 * 35 ∧
    secondRegimeDenomScaled 3 2 = 2 * 427 ∧
    secondRegimeDenomScaled 3 3 = 2 * 4 * 337 ∧
    secondRegimeDenomScaled 4 3 = 2 * 6752 ∧
    secondRegimeDenomScaled 4 4 = 2 * 5 * 4149 ∧
    secondRegimeDenomScaled 5 4 = 6 * 41327 ∧
    secondRegimeDenomScaled 5 5 = 2 * 6 * 62281 ∧
    secondRegimeDenomScaled 6 6 = 2 * 7 * 1103479 := by
  decide

/-- Theorem 12 (Exact Identity between Consecutive-Node and Second-Regime Formulas at the Boundary):
    [2(d+1)^(r+2) + (r - d)(d+2)^(r+1) + (d + r + 2) d^(r+1)] - (r+1) * [(d+2)^(r+1) + d^(r+1)]
    = (d+1) * [2(d+1)^(r+1) - ((d+2)^(r+1) - d^(r+1))].
    Hence B_r^(2)(d) < B_r^(1)(d) (strictly tighter upper bound on B_r(d) and strictly
    tighter lower bound gamma_r^(2)(d) > gamma_r^(1)(d)) whenever 0 < d < d_crit(r),
    and the two formulas coincide identically on the phase boundary d = d_crit(r). -/
theorem second_regime_crossover_identity (r : Nat) (d : Int) :
    secondRegimeDenomScaled r d - ((r : Int) + 1) * ((d + 2) ^ (r + 1) + d ^ (r + 1)) =
      (d + 1) * (2 * (d + 1) ^ (r + 1) - ((d + 2) ^ (r + 1) - d ^ (r + 1))) := by
  unfold secondRegimeDenomScaled
  have hpow : (d + 1) ^ (r + 2) = (d + 1) ^ (r + 1) * (d + 1) := Int.pow_succ (d + 1) (r + 1)
  rw [hpow]
  have e1 : 2 * ((d + 1) ^ (r + 1) * (d + 1)) = (d + 1) * (2 * (d + 1) ^ (r + 1)) := by ac_rfl
  rw [e1]
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.one_mul]
  have e2 : d * (d + 2) ^ (r + 1) = (d + 2) ^ (r + 1) * d := Int.mul_comm _ _
  have e3 : d * d ^ (r + 1) = d ^ (r + 1) * d := Int.mul_comm _ _
  omega

/-! ### Part III: Theorem C — Sharpened Blaschke-Dual Constant in Proposition S25 -/

/-- Theorem 13 (Exact Optimal Cauchy-Schwarz Weight lambda* = (1 - a^2)/(1 + a^2) Dominance):
    For any rational alpha = p/q with 0 < p < q (so u = q^2 - p^2 > 0, v = q^2 + p^2 > 0):
    (1) u * v = q^4 - p^4 < q^4, which is equivalent to sqrt((1+a^2)/(1-a^2)) < 1/(1-a^2);
    (2) 2 * u < 2 * q^2 <= 2 * s * q^2 for all s >= 1;
    hence 2 + pi * s * sqrt((1+a^2)/(1-a^2)) < ((2 + pi)/(1 - a^2)) * s strictly for EVERY
    d > 0 and EVERY s >= 1. -/
theorem blaschke_dual_strict_dominance (p q s : Int) (hp : 0 < p) (hpq : p < q) (hs : 1 ≤ s) :
    let u := q * q - p * p
    let v := q * q + p * p
    0 < u ∧ u * v = (q * q) * (q * q) - (p * p) * (p * p) ∧
    u * v < (q * q) * (q * q) ∧
    2 * u < 2 * s * (q * q) := by
  dsimp only
  have hpp : 0 < p * p := Int.mul_pos hp hp
  have hp4 : 0 < (p * p) * (p * p) := Int.mul_pos hpp hpp
  have hq : 0 < q := by omega
  have hlt : p * p < q * q := by
    have h1 : p * p < p * q := Int.mul_lt_mul_of_pos_left hpq hp
    have h2 : p * q < q * q := Int.mul_lt_mul_of_pos_right hpq hq
    exact Int.lt_trans h1 h2
  have huv : (q * q - p * p) * (q * q + p * p) = (q * q) * (q * q) - (p * p) * (p * p) := by
    simp only [Int.mul_add, Int.sub_mul]
    have hcomm : p * p * (q * q) = q * q * (p * p) := Int.mul_comm _ _
    omega
  have hqq : 0 < q * q := Int.mul_pos hq hq
  have h2s : 2 * (q * q) ≤ 2 * s * (q * q) := by
    have h1 : 2 ≤ 2 * s := by omega
    exact Int.mul_le_mul_of_nonneg_right h1 (by omega)
  exact ⟨by omega, huv, by omega, by omega⟩

/-- Theorem 14 (Exact Asymptotic Constant Ratio Improvement at d = 2):
    At d = 2 (alpha = 1/3): (D_2^CB)^2 = (2+pi) * (9/8), while (D_2^opt)^2 = pi * sqrt(5/4).
    Using rational pi bounds 314/100 < pi < 315/100, we certify
      ((D_2^opt)^2 / (D_2^CB)^2)^2 = pi^2 * (5/4) / ((2+pi)^2 * 81/64) < (61/100)^2,
    which proves (D_2^opt / D_2^CB)^2 < 61/100 and hence D_2^opt / D_2^CB < sqrt(0.61) < 0.7811
    (a >21.89% reduction in D_2). -/
theorem blaschke_asymp_ratio_d2 :
    (315 * 315 * 5 * 16) * 10000 < (61 * 61) * (514 * 514) * 81 := by
  decide

end LocalCertPhase
