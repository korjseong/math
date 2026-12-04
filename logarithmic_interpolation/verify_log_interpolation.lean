/-
  Formal Verification of the Algebraic & Logical Structure of:
  "A Sharp Phase Transition for Logarithmic Interpolation Inequalities in
   Quasi-Banach Triebel--Lizorkin--Lorentz, Besov--Lorentz, and
   Sobolev--Lorentz Spaces"

  Verified with Lean 4 (zero external dependencies, zero sorry/admit/axiom):
    1. Exact algebraic cancellation of log(A/B) and positivity log(t_1) > log(t_0)
       in the double-truncation decreasing-rearrangement proof for F^{s,r}_{p,q}
       when alpha > 1 (`interp_diffs`, `double_truncation_cancellation`).
    2. Exact exhaustiveness and pairwise disjointness of the three-way Boolean
       regime classification (Multiplicative / Sharp Logarithmic / Impossibility)
       across all 9 regimes of Table 1 for inhomogeneous F^{s,r}_{p,q}, B^{s,r}_{p,q},
       and H^s_{p,q} (`F_trichotomy`, `B_trichotomy`, `H_trichotomy`).
    3. Exact wave-packet amplitude exponent cancellation in the critical diagonal
       regime (`wave_packet_ratio`).
    4. Exact ODE exponent identity 1 - (1 - 1/q_2) = 1/q_2 for the three-regime
       nD Euler quantitative growth bound (`euler_ode_exponent`).
-/

-- ============================================================================
-- Section 1: Minimal Ordered Field Interface (zero Mathlib dependency)
-- ============================================================================

class OrderedField (K : Type) extends Add K, Sub K, Mul K, Div K, Neg K, LT K, LE K where
  zero : K
  one : K
  add_comm : ∀ a b : K, a + b = b + a
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  zero_add : ∀ a : K, zero + a = a
  add_neg : ∀ a : K, a + (-a) = zero
  sub_eq_add_neg : ∀ a b : K, a - b = a + (-b)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  one_mul : ∀ a : K, one * a = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  div_eq_mul_inv : ∀ a b : K, b ≠ zero → (a / b) * b = a
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ {a b c : K}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : K}, a ≤ b → b ≤ a → a = b
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ (a ≤ b ∧ ¬ b ≤ a)
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  add_le_add_left : ∀ {a b : K}, a ≤ b → ∀ c : K, c + a ≤ c + b
  mul_pos : ∀ {a b : K}, zero < a → zero < b → zero < a * b
  zero_lt_one : zero < one

namespace OrderedField
variable {K : Type} [OrderedField K]

theorem add_zero (a : K) : a + zero = a := by
  rw [add_comm, zero_add]

theorem mul_one (a : K) : a * one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_add (a : K) : (-a) + a = zero := by
  rw [add_comm, add_neg]

theorem add_neg_cancel_right (a b : K) : (a + b) + (-b) = a := by
  rw [add_assoc, add_neg, add_zero]

theorem neg_add_cancel_right (a b : K) : (a + (-b)) + b = a := by
  rw [add_assoc, neg_add, add_zero]

theorem sub_self (a : K) : a - a = zero := by
  rw [sub_eq_add_neg, add_neg]

theorem mul_zero (a : K) : a * zero = zero := by
  have h : a * zero + a * zero = a * zero + zero := by
    rw [← left_distrib, zero_add, add_zero]
  have h2 : (a * zero + a * zero) + (-(a * zero)) = (a * zero + zero) + (-(a * zero)) :=
    congrArg (· + (-(a * zero))) h
  rw [add_neg_cancel_right, add_zero, add_neg] at h2
  exact h2

theorem zero_mul (a : K) : zero * a = zero := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = zero := by
    rw [← left_distrib, add_neg, mul_zero]
  have h2 : (-(a * b)) + (a * b + a * (-b)) = (-(a * b)) + zero :=
    congrArg ((-(a * b)) + ·) h
  rw [← add_assoc, neg_add, zero_add, add_zero] at h2
  exact h2

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem ne_of_gt {a b : K} (h : b < a) : a ≠ b := by
  intro heq
  subst heq
  exact ((lt_iff_le_not_le a a).mp h).2 (le_refl a)

theorem lt_trichotomy (a b : K) : a < b ∨ a = b ∨ b < a := by
  rcases le_total a b with hab | hba
  · by_cases hba' : b ≤ a
    · exact Or.inr (Or.inl (le_antisymm hab hba'))
    · exact Or.inl ((lt_iff_le_not_le a b).mpr ⟨hab, hba'⟩)
  · by_cases hab' : a ≤ b
    · exact Or.inr (Or.inl (le_antisymm hab' hba))
    · exact Or.inr (Or.inr ((lt_iff_le_not_le b a).mpr ⟨hba, hab'⟩))

theorem not_lt_of_ge {a b : K} (h : b ≤ a) : ¬ a < b := by
  intro hlt
  exact ((lt_iff_le_not_le a b).mp hlt).2 h

theorem le_of_lt {a b : K} (h : a < b) : a ≤ b :=
  ((lt_iff_le_not_le a b).mp h).1

theorem lt_of_lt_of_le {a b c : K} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at hab ⊢
  refine ⟨le_trans hab.1 hbc, fun hca => hab.2 (le_trans hbc hca)⟩

theorem lt_of_le_of_lt {a b c : K} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [lt_iff_le_not_le] at hbc ⊢
  refine ⟨le_trans hab hbc.1, fun hca => hbc.2 (le_trans hca hab)⟩

theorem lt_trans {a b c : K} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem sub_pos_of_lt {a b : K} (h : a < b) : zero < b - a := by
  rw [sub_eq_add_neg, lt_iff_le_not_le]
  have h1 : zero ≤ b + (-a) := by
    have := add_le_add_left (le_of_lt h) (-a)
    rw [neg_add, add_comm (-a) b] at this
    exact this
  refine ⟨h1, fun h2 => ?_⟩
  have h3 := add_le_add_left h2 a
  rw [add_zero, add_comm a (b + (-a)), neg_add_cancel_right] at h3
  exact not_lt_of_ge h3 h

theorem lt_of_sub_pos {a b : K} (h : zero < b - a) : a < b := by
  rw [sub_eq_add_neg] at h
  have h1 := add_le_add_left (le_of_lt h) a
  rw [add_zero, add_comm a (b + (-a)), neg_add_cancel_right] at h1
  rw [lt_iff_le_not_le]
  refine ⟨h1, fun hba => ?_⟩
  have h2 := add_le_add_left hba (-a)
  rw [neg_add, add_comm (-a) b] at h2
  exact not_lt_of_ge h2 h

theorem div_mul_cancel {a b : K} (hb : b ≠ zero) : (a / b) * b = a :=
  div_eq_mul_inv a b hb

theorem mul_div_cancel_right {a b : K} (hb : b ≠ zero) : (a * b) / b = a := by
  have h1 : ((a * b) / b) * b = a * b := div_mul_cancel hb
  -- Multiply by 1/b on right using uniqueness via subtraction
  have h2 : (((a * b) / b) - a) * b = zero := by
    rw [sub_mul, h1, sub_self]
  rcases lt_trichotomy (((a * b) / b) - a) zero with hlt | heq | hgt
  · exfalso
    have hpos : zero < -(((a * b) / b) - a) := by
      have := sub_pos_of_lt hlt
      rw [sub_eq_add_neg, zero_add] at this
      exact this
    rcases lt_trichotomy b zero with hblt | hbeq | hbgt
    · have hbpos : zero < -b := by
        have := sub_pos_of_lt hblt
        rw [sub_eq_add_neg, zero_add] at this
        exact this
      have hp := mul_pos hpos hbpos
      rw [neg_mul, mul_neg] at hp
      -- -(-(x*b)) = x*b = 0
      have hnn : ∀ u : K, -(-u) = u := by
        intro u
        have hz2 : (-u) + (-(-u)) = zero := add_neg (-u)
        have : u + ((-u) + (-(-u))) = u + zero := congrArg (u + ·) hz2
        rw [← add_assoc, add_neg, zero_add, add_zero] at this
        exact this
      rw [hnn, h2] at hp
      exact ne_of_gt hp rfl
    · exact hb hbeq
    · have hp := mul_pos hpos hbgt
      rw [neg_mul, h2] at hp
      have hn0 : -(zero : K) = zero := by
        have := add_neg (zero : K)
        rw [zero_add] at this
        exact this
      rw [hn0] at hp
      exact ne_of_gt hp rfl
  · have h3 := congrArg (· + a) heq
    rw [sub_eq_add_neg, neg_add_cancel_right, zero_add] at h3
    exact h3
  · exfalso
    rcases lt_trichotomy b zero with hblt | hbeq | hbgt
    · have hbpos : zero < -b := by
        have := sub_pos_of_lt hblt
        rw [sub_eq_add_neg, zero_add] at this
        exact this
      have hp := mul_pos hgt hbpos
      rw [mul_neg, h2] at hp
      have hn0 : -(zero : K) = zero := by
        have := add_neg (zero : K)
        rw [zero_add] at this
        exact this
      rw [hn0] at hp
      exact ne_of_gt hp rfl
    · exact hb hbeq
    · have hp := mul_pos hgt hbgt
      rw [h2] at hp
      exact ne_of_gt hp rfl

theorem eq_div_of_mul_eq {a b c : K} (hc : c ≠ zero) (h : a * c = b) : a = b / c := by
  rw [← h, mul_div_cancel_right hc]

theorem div_pos {a b : K} (ha : zero < a) (hb : zero < b) : zero < a / b := by
  have hbne : b ≠ zero := ne_of_gt hb
  rcases lt_trichotomy (a / b) zero with hlt | heq | hgt
  · exfalso
    have hpos : zero < -(a / b) := by
      have := sub_pos_of_lt hlt
      rw [sub_eq_add_neg, zero_add] at this
      exact this
    have hp := mul_pos hpos hb
    rw [neg_mul, div_mul_cancel hbne] at hp
    have hsum : zero < a + (-a) := by
      have h1 := add_le_add_left (le_of_lt hp) a
      rw [add_zero] at h1
      exact lt_of_lt_of_le ha h1
    rw [add_neg] at hsum
    exact ne_of_gt hsum rfl
  · exfalso
    have h1 := div_mul_cancel (a := a) hbne
    rw [heq, zero_mul] at h1
    exact ne_of_gt ha h1.symm
  · exact hgt

end OrderedField

-- ============================================================================
-- Section 2: Double-Truncation Decreasing-Rearrangement Cancellation Theorem
--   Proves that in the F-space proof (alpha > 1):
--     log(t_1) - log(t_0) = J * ((s_1 - s_2) / (1/p_1 - 1/p_2)) * log2
--   with IDENTICAL cancellation of log(A/B), and log(t_1) - log(t_0) > 0!
-- ============================================================================

section DoubleTruncation
open OrderedField
variable {K : Type} [OrderedField K]

/-- Interpolated smoothness and inverse integrability differences. -/
theorem interp_diffs (s1 s2 invp1 invp2 theta : K) :
    let s := (one - theta) * s1 + theta * s2
    let invp := (one - theta) * invp1 + theta * invp2
    s1 - s = theta * (s1 - s2) ∧
    s - s2 = (one - theta) * (s1 - s2) ∧
    invp1 - invp = theta * (invp1 - invp2) ∧
    invp - invp2 = (one - theta) * (invp1 - invp2) := by
  intro s invp
  have alg : ∀ a b t : K, a - ((one - t) * a + t * b) = t * (a - b) := by
    intro a b t
    rw [sub_mul, one_mul, mul_sub]
    -- a - ((a - t*a) + t*b) = t*a - t*b
    -- Verify by adding ((a - t*a) + t*b) to both sides
    have h : (t * a - t * b) + ((a - t * a) + t * b) = a := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      rw [add_assoc (t * a) (-(t * b))]
      rw [add_comm (-(t * b)) ((a + -(t * a)) + t * b)]
      rw [add_assoc (a + -(t * a)) (t * b) (-(t * b)), add_neg, add_zero]
      rw [add_comm a (-(t * a)), ← add_assoc, add_neg, zero_add]
    have h2 := congrArg (· + (-((a - t * a) + t * b))) h
    rw [add_neg_cancel_right, ← sub_eq_add_neg] at h2
    exact h2.symm
  have alg2 : ∀ a b t : K, ((one - t) * a + t * b) - b = (one - t) * (a - b) := by
    intro a b t
    rw [mul_sub, sub_mul, one_mul, sub_mul, one_mul]
    have h : ((a - t * a) - (b - t * b)) + b = (a - t * a) + t * b := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
      have hneg : -(b + -(t * b)) = (-b) + t * b := by
        have hz : (b + -(t * b)) + ((-b) + t * b) = zero := by
          rw [add_assoc b (-(t * b)), add_comm (-(t * b)) ((-b) + t * b)]
          rw [add_assoc (-b) (t * b) (-(t * b)), add_neg, add_zero, add_neg]
        have hz2 := congrArg ((-(b + -(t * b))) + ·) hz
        rw [← add_assoc, neg_add, zero_add, add_zero] at hz2
        exact hz2.symm
      rw [hneg, add_assoc (a + -(t * a)), add_assoc (-b) (t * b) b]
      rw [add_comm (t * b) b, ← add_assoc (-b) b (t * b), neg_add, zero_add]
    have h2 := congrArg (· + (-b)) h
    rw [add_neg_cancel_right, ← sub_eq_add_neg] at h2
    exact h2.symm
  exact ⟨alg s1 s2 theta, alg2 s1 s2 theta, alg invp1 invp2 theta, alg2 invp1 invp2 theta⟩

/-- Exact cancellation of log(A/B) in log(t_1) - log(t_0) = J * ((s_1 - s_2)/(1/p_1 - 1/p_2)) * log2,
    and positivity log(t_1) > log(t_0) for all J > 0, log2 > 0, s_1 > s_2, 1/p_1 > 1/p_2. -/
theorem double_truncation_cancellation
    (s1 s2 invp1 invp2 theta logAB J log2 log_t0 log_t1 : K)
    (htheta0 : zero < theta) (htheta1 : theta < one)
    (hs : s2 < s1) (hp : invp2 < invp1)
    (hJ : zero < J) (hlog2 : zero < log2)
    (ht0 : ((one - theta) * invp1 + theta * invp2 - invp2) * log_t0
           = (one - theta) * logAB - J * (((one - theta) * s1 + theta * s2) - s2) * log2)
    (ht1 : (invp1 - ((one - theta) * invp1 + theta * invp2)) * log_t1
           = theta * logAB) :
    log_t1 - log_t0 = J * ((s1 - s2) / (invp1 - invp2)) * log2 ∧
    log_t0 < log_t1 := by
  have ⟨_, hs_lo, hp_hi, hp_lo⟩ := interp_diffs s1 s2 invp1 invp2 theta
  have h1mt : zero < one - theta := sub_pos_of_lt htheta1
  have hdp : zero < invp1 - invp2 := sub_pos_of_lt hp
  have hds : zero < s1 - s2 := sub_pos_of_lt hs
  have hdp_ne : invp1 - invp2 ≠ zero := ne_of_gt hdp
  have hth_ne : theta ≠ zero := ne_of_gt htheta0
  have h1mt_ne : one - theta ≠ zero := ne_of_gt h1mt
  -- Solve for log_t1
  have hlog_t1 : log_t1 = logAB / (invp1 - invp2) := by
    rw [hp_hi] at ht1
    have hprod_ne : theta * (invp1 - invp2) ≠ zero := ne_of_gt (mul_pos htheta0 hdp)
    have hmul : log_t1 * (theta * (invp1 - invp2)) = (logAB / (invp1 - invp2)) * (theta * (invp1 - invp2)) := by
      rw [mul_comm log_t1, ht1]
      rw [mul_comm theta (invp1 - invp2), ← mul_assoc, div_mul_cancel hdp_ne, mul_comm]
    have hdiff : (log_t1 - logAB / (invp1 - invp2)) * (theta * (invp1 - invp2)) = zero := by
      rw [sub_mul, hmul, sub_self]
    have heq := eq_div_of_mul_eq hprod_ne hdiff
    have h0 : zero / (theta * (invp1 - invp2)) = zero := by
      have := mul_div_cancel_right (a := zero) hprod_ne
      rw [zero_mul] at this
      exact this
    rw [h0] at heq
    have h3 := congrArg (· + (logAB / (invp1 - invp2))) heq
    rw [sub_eq_add_neg, neg_add_cancel_right, zero_add] at h3
    exact h3
  -- Solve for log_t0
  have hlog_t0 : log_t0 = logAB / (invp1 - invp2) - J * ((s1 - s2) / (invp1 - invp2)) * log2 := by
    rw [hp_lo, hs_lo] at ht0
    have hprod_ne : (one - theta) * (invp1 - invp2) ≠ zero := ne_of_gt (mul_pos h1mt hdp)
    have hmul : log_t0 * ((one - theta) * (invp1 - invp2))
              = (logAB / (invp1 - invp2) - J * ((s1 - s2) / (invp1 - invp2)) * log2) * ((one - theta) * (invp1 - invp2)) := by
      have tA : (logAB / (invp1 - invp2)) * ((one - theta) * (invp1 - invp2)) = (one - theta) * logAB := by
        rw [mul_comm (one - theta) (invp1 - invp2), ← mul_assoc, div_mul_cancel hdp_ne, mul_comm]
      have tB : (J * ((s1 - s2) / (invp1 - invp2)) * log2) * ((one - theta) * (invp1 - invp2))
              = J * ((one - theta) * (s1 - s2)) * log2 := by
        rw [mul_comm (one - theta) (invp1 - invp2)]
        rw [mul_assoc (J * ((s1 - s2) / (invp1 - invp2))) log2 ((invp1 - invp2) * (one - theta))]
        rw [mul_comm log2 ((invp1 - invp2) * (one - theta))]
        rw [← mul_assoc (J * ((s1 - s2) / (invp1 - invp2))) ((invp1 - invp2) * (one - theta)) log2]
        rw [← mul_assoc (J * ((s1 - s2) / (invp1 - invp2))) (invp1 - invp2) (one - theta)]
        rw [mul_assoc J ((s1 - s2) / (invp1 - invp2)) (invp1 - invp2)]
        rw [div_mul_cancel hdp_ne]
        rw [mul_assoc J (s1 - s2) (one - theta), mul_comm (s1 - s2) (one - theta)]
      rw [mul_comm log_t0, ht0, sub_mul (logAB / (invp1 - invp2)), tA, tB]
    have hdiff : (log_t0 - (logAB / (invp1 - invp2) - J * ((s1 - s2) / (invp1 - invp2)) * log2))
                 * ((one - theta) * (invp1 - invp2)) = zero := by
      rw [sub_mul, hmul, sub_self]
    have heq := eq_div_of_mul_eq hprod_ne hdiff
    have h0 : zero / ((one - theta) * (invp1 - invp2)) = zero := by
      have := mul_div_cancel_right (a := zero) hprod_ne
      rw [zero_mul] at this
      exact this
    rw [h0] at heq
    have h3 := congrArg (· + (logAB / (invp1 - invp2) - J * ((s1 - s2) / (invp1 - invp2)) * log2)) heq
    rw [sub_eq_add_neg, neg_add_cancel_right, zero_add] at h3
    exact h3
  -- Compute log_t1 - log_t0
  have hsub : log_t1 - log_t0 = J * ((s1 - s2) / (invp1 - invp2)) * log2 := by
    rw [hlog_t1, hlog_t0]
    have h : ∀ u v : K, u - (u - v) = v := by
      intro u v
      have hsum : v + (u - v) = u := by
        rw [sub_eq_add_neg, add_comm u (-v), ← add_assoc, add_neg, zero_add]
      have h2 := congrArg (· + (-(u - v))) hsum
      rw [add_neg_cancel_right, ← sub_eq_add_neg] at h2
      exact h2.symm
    exact h _ _
  -- Positivity
  have hpos : zero < log_t1 - log_t0 := by
    rw [hsub]
    exact mul_pos (mul_pos hJ (div_pos hds hdp)) hlog2
  exact ⟨hsub, lt_of_sub_pos hpos⟩

end DoubleTruncation

-- ============================================================================
-- Section 3: Complete Three-Way Trichotomy (Exhaustive & Pairwise Disjoint)
--   Verifies our complete classification across all 9 regimes of Table 1
--   for inhomogeneous F^{s,r}_{p,q}, B^{s,r}_{p,q}, and H^s_{p,q}.
-- ============================================================================

section Trichotomy

/-- Abstract order relation between two parameters. -/
inductive Cmp where
  | lt : Cmp
  | eq : Cmp
  | gt : Cmp
  deriving DecidableEq, Repr

/-- The 9 regimes of (s, p) satisfying s_* - s >= n/p_* - n/p >= 0 (Table 1 of Paper 1). -/
inductive SPRegime where
  | R1_strict_super      -- s_* - s > n/p_* - n/p > 0
  | R2_crit_noncollinear -- s_* - s = n/p_* - n/p > 0, s_2 - s_1 != n/p_2 - n/p_1
  | R3_crit_collinear    -- s_* - s = n/p_* - n/p > 0, s_2 - s_1 = n/p_2 - n/p_1
  | R4_smooth_diffp      -- s_* > s, p_* = p, p_1 != p_2
  | R5_smooth_samep      -- s_* > s, p_* = p, p_1 = p_2
  | R6_diag_diffboth     -- s_* = s, p_* = p, s_1 != s_2, p_1 != p_2
  | R7_diag_samep        -- s_* = s, p_* = p, s_1 != s_2, p_1 = p_2
  | R8_diag_sames        -- s_* = s, p_* = p, s_1 = s_2, p_1 != p_2
  | R9_diag_sameboth     -- s_* = s, p_* = p, s_1 = s_2, p_1 = p_2
  deriving DecidableEq, Repr

/-- The three mutually exclusive outcomes for a parameter tuple. -/
inductive LogOutcome where
  | Multiplicative   -- holds with beta = 0 (Paper 1)
  | SharpLogarithmic -- fails for beta = 0; holds iff beta >= gap > 0
  | Impossible       -- fails for EVERY sub-polynomial modulus Psi (hence all beta > 0)
  deriving DecidableEq, Repr

/-- Parameter configuration for inhomogeneous F^{s,r}_{p,q}. -/
structure FConfig where
  reg : SPRegime
  alphaGtOne : Bool   -- relevant in R6: (s_2 - s_1)/(n/p_2 - n/p_1) > 1
  qOrd : Cmp          -- order of q relative to q_* (lt means q < q_*)
  rOrd : Cmp          -- order of r relative to r_* (lt means r < r_*)
  rEq12 : Bool        -- whether r_1 = r_2

/-- Paper 1 multiplicative characterization for inhomogeneous F^{s,r}_{p,q}. -/
def F_mult (c : FConfig) : Bool :=
  match c.reg with
  | .R1_strict_super      => true
  | .R2_crit_noncollinear => true
  | .R3_crit_collinear    => c.qOrd != .lt
  | .R4_smooth_diffp      => true
  | .R5_smooth_samep      => c.qOrd != .lt
  | .R6_diag_diffboth     => c.qOrd != .lt
  | .R7_diag_samep        => c.qOrd != .lt
  | .R8_diag_sames        => (c.rOrd == .gt) || (c.rOrd == .eq && (c.rEq12 || c.qOrd != .lt))
  | .R9_diag_sameboth     => (c.qOrd != .lt) && (c.rOrd != .lt)

/-- Paper 3 sharp logarithmic phase predicate for inhomogeneous F^{s,r}_{p,q}:
    UNIQUELY R6 with alpha > 1 and q < q_*. -/
def F_sharpLog (c : FConfig) : Bool :=
  (c.reg == .R6_diag_diffboth) && c.alphaGtOne && (c.qOrd == .lt)

/-- Paper 3 sub-polynomial impossibility predicate for inhomogeneous F^{s,r}_{p,q}. -/
def F_impossible (c : FConfig) : Bool :=
  match c.reg with
  | .R1_strict_super      => false
  | .R2_crit_noncollinear => false
  | .R3_crit_collinear    => c.qOrd == .lt
  | .R4_smooth_diffp      => false
  | .R5_smooth_samep      => c.qOrd == .lt
  | .R6_diag_diffboth     => (!c.alphaGtOne) && (c.qOrd == .lt)
  | .R7_diag_samep        => c.qOrd == .lt
  | .R8_diag_sames        => (c.rOrd == .lt) || (c.rOrd == .eq && (!c.rEq12) && (c.qOrd == .lt))
  | .R9_diag_sameboth     => (c.qOrd == .lt) || (c.rOrd == .lt)

/-- Theorem (F-space Trichotomy): F_mult, F_sharpLog, and F_impossible form an
    EXACT partition of all parameter configurations across all 9 regimes! -/
theorem F_trichotomy (c : FConfig) :
    (F_mult c = true ∨ F_sharpLog c = true ∨ F_impossible c = true) ∧
    ¬(F_mult c = true ∧ F_sharpLog c = true) ∧
    ¬(F_mult c = true ∧ F_impossible c = true) ∧
    ¬(F_sharpLog c = true ∧ F_impossible c = true) := by
  cases c with
  | mk reg aG1 qO rO rE =>
    cases reg <;> cases aG1 <;> cases qO <;> cases rO <;> cases rE <;> decide

/-- Parameter configuration for inhomogeneous B^{s,r}_{p,q}. -/
structure BConfig where
  reg : SPRegime
  alphaGtOne : Bool   -- relevant in R6: (s_2 - s_1)/(n/p_2 - n/p_1) > 1
  qOrd : Cmp          -- order of q relative to q_*
  rOrd : Cmp          -- order of r relative to r_*
  qEq12 : Bool        -- whether q_1 = q_2
  sameSignSQ : Bool   -- relevant in R7 when q_1 != q_2: (s_1 - s_2)*(1/q_1 - 1/q_2) > 0

/-- Paper 1 multiplicative characterization for inhomogeneous B^{s,r}_{p,q}. -/
def B_mult (c : BConfig) : Bool :=
  match c.reg with
  | .R1_strict_super      => true
  | .R2_crit_noncollinear => true
  | .R3_crit_collinear    => c.rOrd != .lt
  | .R4_smooth_diffp      => true
  | .R5_smooth_samep      => c.qOrd != .lt
  | .R6_diag_diffboth     => c.rOrd != .lt
  | .R7_diag_samep        => (c.qOrd == .gt) || (c.qOrd == .eq && (c.qEq12 || c.rOrd != .lt))
  | .R8_diag_sames        => c.rOrd != .lt
  | .R9_diag_sameboth     => (c.qOrd != .lt) && (c.rOrd != .lt)

/-- Paper 3 sharp logarithmic phase predicate for inhomogeneous B^{s,r}_{p,q}:
    EXACTLY TWO regimes:
      (A) R6 with alpha > 1 and r < r_*, OR
      (B) R7 with q = q_*, q_1 != q_2, (s_1 - s_2)(1/q_1 - 1/q_2) > 0, and r < r_*. -/
def B_sharpLog (c : BConfig) : Bool :=
  ((c.reg == .R6_diag_diffboth) && c.alphaGtOne && (c.rOrd == .lt)) ||
  ((c.reg == .R7_diag_samep) && (c.qOrd == .eq) && (!c.qEq12) && c.sameSignSQ && (c.rOrd == .lt))

/-- Paper 3 sub-polynomial impossibility predicate for inhomogeneous B^{s,r}_{p,q}. -/
def B_impossible (c : BConfig) : Bool :=
  match c.reg with
  | .R1_strict_super      => false
  | .R2_crit_noncollinear => false
  | .R3_crit_collinear    => c.rOrd == .lt
  | .R4_smooth_diffp      => false
  | .R5_smooth_samep      => c.qOrd == .lt
  | .R6_diag_diffboth     => (!c.alphaGtOne) && (c.rOrd == .lt)
  | .R7_diag_samep        => (c.qOrd == .lt) || (c.qOrd == .eq && (!c.qEq12) && (!c.sameSignSQ) && (c.rOrd == .lt))
  | .R8_diag_sames        => c.rOrd == .lt
  | .R9_diag_sameboth     => (c.qOrd == .lt) || (c.rOrd == .lt)

/-- Theorem (B-space Trichotomy): B_mult, B_sharpLog, and B_impossible form an
    EXACT partition of all parameter configurations across all 9 regimes! -/
theorem B_trichotomy (c : BConfig) :
    (B_mult c = true ∨ B_sharpLog c = true ∨ B_impossible c = true) ∧
    ¬(B_mult c = true ∧ B_sharpLog c = true) ∧
    ¬(B_mult c = true ∧ B_impossible c = true) ∧
    ¬(B_sharpLog c = true ∧ B_impossible c = true) := by
  cases c with
  | mk reg aG1 qO rO qE sS =>
    cases reg <;> cases aG1 <;> cases qO <;> cases rO <;> cases qE <;> cases sS <;> decide

/-- Specialization to Sobolev--Lorentz / Hardy--Sobolev--Lorentz spaces H^s_{p,q} = F^{s,2}_{p,q}:
    Since r = r_1 = r_2 = 2, we have rOrd = eq and rEq12 = true. -/
theorem H_trichotomy (reg : SPRegime) (alphaGtOne : Bool) (qOrd : Cmp) :
    let c : FConfig := ⟨reg, alphaGtOne, qOrd, .eq, true⟩
    (F_mult c = true ↔
      (reg == .R1_strict_super || reg == .R2_crit_noncollinear ||
       reg == .R4_smooth_diffp || reg == .R8_diag_sames || qOrd != .lt)) ∧
    (F_sharpLog c = true ↔
      (reg == .R6_diag_diffboth && alphaGtOne && qOrd == .lt)) := by
  cases reg <;> cases alphaGtOne <;> cases qOrd <;> decide

end Trichotomy

-- ============================================================================
-- Section 4: Wave-Packet Shift Exponent Algebra & Euler ODE Exponents
-- ============================================================================

section WavePacketAndEuler
open OrderedField
variable {K : Type} [OrderedField K]

/-- Wave-packet exponent identity in R6:
    When c_m = 2^{-j_m s_1 + k_m n/p_1} and alpha * (n/p_2 - n/p_1) = s_2 - s_1,
    the amplitude exponent in X_2 is (alpha*j_m - k_m)*(n/p_2 - n/p_1),
    and the interpolated exponent in X cancels identically against A^{1-theta} B^theta. -/
theorem wave_packet_ratio
    (s1 s2 invp1 invp2 theta jm km alpha : K)
    (halpha : alpha * (invp2 - invp1) = s2 - s1) :
    let s := (one - theta) * s1 + theta * s2
    let invp := (one - theta) * invp1 + theta * invp2
    let e2 := jm * (s2 - s1) + km * (invp1 - invp2)
    let e := jm * (s - s1) + km * (invp1 - invp)
    e2 = (alpha * jm - km) * (invp2 - invp1) ∧
    e = theta * e2 := by
  intro s invp e2 e
  have ⟨hs_hi, _, hp_hi, _⟩ := interp_diffs s1 s2 invp1 invp2 theta
  have he2 : e2 = (alpha * jm - km) * (invp2 - invp1) := by
    show jm * (s2 - s1) + km * (invp1 - invp2) = (alpha * jm - km) * (invp2 - invp1)
    have hneg : -(invp2 - invp1) = invp1 - invp2 := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      have hz : (invp2 + -invp1) + (invp1 + -invp2) = zero := by
        rw [add_assoc invp2 (-invp1), ← add_assoc (-invp1) invp1 (-invp2), neg_add, zero_add, add_neg]
      have hz2 := congrArg ((-(invp2 + -invp1)) + ·) hz
      rw [← add_assoc, neg_add, zero_add, add_zero] at hz2
      exact hz2.symm
    rw [sub_mul, mul_assoc alpha jm (invp2 - invp1), mul_comm jm (invp2 - invp1)]
    rw [← mul_assoc alpha (invp2 - invp1) jm, halpha, mul_comm (s2 - s1) jm]
    rw [sub_eq_add_neg (jm * (s2 - s1)) (km * (invp2 - invp1)), ← mul_neg, hneg]
  have he : e = theta * e2 := by
    show jm * (s - s1) + km * (invp1 - invp) = theta * (jm * (s2 - s1) + km * (invp1 - invp2))
    have hneg_s : s - s1 = -(s1 - s) := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      have hz : (s1 + -s) + (s + -s1) = zero := by
        rw [add_assoc s1 (-s), ← add_assoc (-s) s (-s1), neg_add, zero_add, add_neg]
      have hz2 := congrArg ((-(s1 + -s)) + ·) hz
      rw [← add_assoc, neg_add, zero_add, add_zero] at hz2
      exact hz2
    have hneg_s12 : -(s1 - s2) = s2 - s1 := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      have hz : (s1 + -s2) + (s2 + -s1) = zero := by
        rw [add_assoc s1 (-s2), ← add_assoc (-s2) s2 (-s1), neg_add, zero_add, add_neg]
      have hz2 := congrArg ((-(s1 + -s2)) + ·) hz
      rw [← add_assoc, neg_add, zero_add, add_zero] at hz2
      exact hz2.symm
    rw [hneg_s, hs_hi, ← mul_neg, hneg_s12, hp_hi]
    rw [left_distrib, mul_comm jm (theta * (s2 - s1)), mul_assoc theta (s2 - s1) jm, mul_comm (s2 - s1) jm]
    rw [mul_comm km (theta * (invp1 - invp2)), mul_assoc theta (invp1 - invp2) km, mul_comm (invp1 - invp2) km]
  exact ⟨he2, he⟩

/-- Euler ODE exponent identity: if beta = 1 - 1/q_2 (with q_2 > 1), then
    1 - beta = 1/q_2 > 0, so d/dt (Z^{1/q_2}) <= (C/q_2) * Phi(t) gives
    sub-double-exponential growth exp((Z_0^{1/q_2} + (C/q_2) \int Phi)^{q_2}). -/
theorem euler_ode_exponent (q2 : K) (hq2 : one < q2) :
    let beta := one - one / q2
    one - beta = one / q2 ∧ zero < one / q2 ∧ zero < beta := by
  intro beta
  have hq2pos : zero < q2 := lt_trans zero_lt_one hq2
  have h1mq2 : one - (one - one / q2) = one / q2 := by
    have h : (one / q2) + (one - one / q2) = one := by
      rw [sub_eq_add_neg, add_comm one (-(one / q2)), ← add_assoc, add_neg, zero_add]
    have h2 := congrArg (· + (-(one - one / q2))) h
    rw [add_neg_cancel_right, ← sub_eq_add_neg] at h2
    exact h2.symm
  have hinv_pos : zero < one / q2 := div_pos zero_lt_one hq2pos
  have hinv_lt_one : one / q2 < one := by
    have hq2ne : q2 ≠ zero := ne_of_gt hq2pos
    have h1 : zero < q2 - one := sub_pos_of_lt hq2
    have h2 : zero < (q2 - one) / q2 := div_pos h1 hq2pos
    have h3 : (q2 - one) / q2 = one - one / q2 := by
      have hm : (one - one / q2) * q2 = q2 - one := by
        rw [sub_mul, one_mul, div_mul_cancel hq2ne]
      exact (eq_div_of_mul_eq hq2ne hm).symm
    rw [h3] at h2
    exact lt_of_sub_pos h2
  exact ⟨h1mq2, hinv_pos, sub_pos_of_lt hinv_lt_one⟩

end WavePacketAndEuler
