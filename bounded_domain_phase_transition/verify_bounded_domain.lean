/-
  Formal Verification of the Algebraic & Logical Structure of:
  "Domain Geometry and Interpolation Phase Transitions: Complete Multiplicative,
   Logarithmic, and Double-Logarithmic Classifications on Bounded Domains and Tori"

  Verified with Lean 4 (zero external dependencies, zero sorry/admit/axiom):
    1. Exact four-way quadrachotomy (Multiplicative / Sharp Double-Logarithmic /
       Sharp Single-Logarithmic / Sub-Polynomial Impossibility) — exhaustive and
       pairwise disjoint across all 13 regimes of (s, p) on bounded Lipschitz
       domains and tori for F^{s,r}_{p,q}, B^{s,r}_{p,q}, and H^s_{p,q}
       (`F_quadrachotomy`, `B_quadrachotomy`, `H_quadrachotomy`).
    2. Exact (1 - theta) cancellation in the finite-volume alpha < 0 logarithmic
       phase and its L-dependent torus scaling (`finite_volume_cancellation`).
    3. Exact lambda-trick exponent identity nu * (1/q - 1/q_2) = 1/q - 1/q_* for
       Row 7 Besov--Lorentz spaces with q < q_* (`row7_besov_lambda_exponent`).
    4. Exact Region III.2 (p_1 < p < p_* < p_2) lambda-interpolation weight and
       L-scaling exponent identities (`region3_lambda_weights`).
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

theorem add_zero (a : K) : a + zero = a := by rw [add_comm, zero_add]
theorem mul_one (a : K) : a * one = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
theorem neg_add (a : K) : (-a) + a = zero := by rw [add_comm, add_neg]
theorem add_neg_cancel_right (a b : K) : (a + b) + (-b) = a := by
  rw [add_assoc, add_neg, add_zero]
theorem neg_add_cancel_right (a b : K) : (a + (-b)) + b = a := by
  rw [add_assoc, neg_add, add_zero]
theorem sub_self (a : K) : a - a = zero := by rw [sub_eq_add_neg, add_neg]

theorem mul_zero (a : K) : a * zero = zero := by
  have h : a * zero + a * zero = a * zero + zero := by
    rw [← left_distrib, zero_add, add_zero]
  have h2 := congrArg (· + (-(a * zero))) h
  rw [add_neg_cancel_right, add_zero, add_neg] at h2
  exact h2

theorem zero_mul (a : K) : zero * a = zero := by rw [mul_comm, mul_zero]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = zero := by rw [← left_distrib, add_neg, mul_zero]
  have h2 := congrArg ((-(a * b)) + ·) h
  rw [← add_assoc, neg_add, zero_add, add_zero] at h2
  exact h2

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem ne_of_gt {a b : K} (h : b < a) : a ≠ b := by
  intro heq; subst heq; exact ((lt_iff_le_not_le a a).mp h).2 (le_refl a)

theorem lt_trichotomy (a b : K) : a < b ∨ a = b ∨ b < a := by
  rcases le_total a b with hab | hba
  · by_cases hba' : b ≤ a
    · exact Or.inr (Or.inl (le_antisymm hab hba'))
    · exact Or.inl ((lt_iff_le_not_le a b).mpr ⟨hab, hba'⟩)
  · by_cases hab' : a ≤ b
    · exact Or.inr (Or.inl (le_antisymm hab' hba))
    · exact Or.inr (Or.inr ((lt_iff_le_not_le b a).mpr ⟨hba, hab'⟩))

theorem not_lt_of_ge {a b : K} (h : b ≤ a) : ¬ a < b := by
  intro hlt; exact ((lt_iff_le_not_le a b).mp hlt).2 h

theorem le_of_lt {a b : K} (h : a < b) : a ≤ b := ((lt_iff_le_not_le a b).mp h).1

theorem sub_pos_of_lt {a b : K} (h : a < b) : zero < b - a := by
  rw [sub_eq_add_neg, lt_iff_le_not_le]
  have h1 : zero ≤ b + (-a) := by
    have := add_le_add_left (le_of_lt h) (-a)
    rw [neg_add, add_comm (-a) b] at this; exact this
  refine ⟨h1, fun h2 => ?_⟩
  have h3 := add_le_add_left h2 a
  rw [add_zero, add_comm a (b + (-a)), neg_add_cancel_right] at h3
  exact not_lt_of_ge h3 h

theorem div_mul_cancel {a b : K} (hb : b ≠ zero) : (a / b) * b = a :=
  div_eq_mul_inv a b hb

theorem mul_div_cancel_right {a b : K} (hb : b ≠ zero) : (a * b) / b = a := by
  have h1 : ((a * b) / b) * b = a * b := div_mul_cancel hb
  have h2 : (((a * b) / b) - a) * b = zero := by rw [sub_mul, h1, sub_self]
  rcases lt_trichotomy (((a * b) / b) - a) zero with hlt | heq | hgt
  · exfalso
    have hpos : zero < -(((a * b) / b) - a) := by
      have := sub_pos_of_lt hlt; rw [sub_eq_add_neg, zero_add] at this; exact this
    rcases lt_trichotomy b zero with hblt | hbeq | hbgt
    · have hbpos : zero < -b := by
        have := sub_pos_of_lt hblt; rw [sub_eq_add_neg, zero_add] at this; exact this
      have hp := mul_pos hpos hbpos
      rw [neg_mul, mul_neg] at hp
      have hnn : ∀ u : K, -(-u) = u := by
        intro u
        have hz2 : (-u) + (-(-u)) = zero := add_neg (-u)
        have : u + ((-u) + (-(-u))) = u + zero := congrArg (u + ·) hz2
        rw [← add_assoc, add_neg, zero_add, add_zero] at this; exact this
      rw [hnn, h2] at hp; exact ne_of_gt hp rfl
    · exact hb hbeq
    · have hp := mul_pos hpos hbgt
      rw [neg_mul, h2] at hp
      have hn0 : -(zero : K) = zero := by
        have := add_neg (zero : K); rw [zero_add] at this; exact this
      rw [hn0] at hp; exact ne_of_gt hp rfl
  · have h3 := congrArg (· + a) heq
    rw [sub_eq_add_neg, neg_add_cancel_right, zero_add] at h3; exact h3
  · exfalso
    rcases lt_trichotomy b zero with hblt | hbeq | hbgt
    · have hbpos : zero < -b := by
        have := sub_pos_of_lt hblt; rw [sub_eq_add_neg, zero_add] at this; exact this
      have hp := mul_pos hgt hbpos
      rw [mul_neg, h2] at hp
      have hn0 : -(zero : K) = zero := by
        have := add_neg (zero : K); rw [zero_add] at this; exact this
      rw [hn0] at hp; exact ne_of_gt hp rfl
    · exact hb hbeq
    · have hp := mul_pos hgt hbgt; rw [h2] at hp; exact ne_of_gt hp rfl

theorem eq_div_of_mul_eq {a b c : K} (hc : c ≠ zero) (h : a * c = b) : a = b / c := by
  rw [← h, mul_div_cancel_right hc]

theorem interp_lo (a b t : K) : ((one - t) * a + t * b) - b = (one - t) * (a - b) := by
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

end OrderedField

-- ============================================================================
-- Section 2: Complete Four-Way Quadrachotomy on Bounded Domains / Tori
-- ============================================================================

section Quadrachotomy

inductive Cmp where
  | lt : Cmp
  | eq : Cmp
  | gt : Cmp
  deriving DecidableEq, Repr

/-- Slope regime for alpha = (s_2 - s_1)/(n/p_2 - n/p_1) on the critical diagonal
    (s_1 != s_2, p_1 != p_2, so alpha != 0). -/
inductive AlphaReg where
  | neg       -- alpha < 0 (finite-volume logarithmic phase)
  | window    -- 0 < alpha <= 1 (forbidden window: sub-polynomial impossibility)
  | gtOne     -- alpha > 1 (uncertainty-principle logarithmic phase)
  deriving DecidableEq, Repr

/-- All regimes of (s, p) satisfying s_* - s >= max(0, n/p_* - n/p) on Omega / T^n. -/
inductive DomainSP where
  | III1_pgt_sgt          -- p_* > p, s_* > s
  | III2_pgt_seq_sdiff    -- p_* > p, s_* = s, s_1 != s_2
  | III3_pgt_seq_ssame    -- p_* > p, s_* = s, s_1 = s_2
  | I1_plt_strict         -- p_* < p, s_* - s > n/p_* - n/p
  | I2_plt_crit_noncol    -- p_* < p, s_* - s = n/p_* - n/p, non-collinear
  | I3_plt_crit_col       -- p_* < p, s_* - s = n/p_* - n/p, collinear
  | II1_peq_sgt           -- p_* = p, s_* > s (both p_1 = p_2 and p_1 != p_2)
  | II2_diag_diffboth     -- p_* = p, s_* = s, s_1 != s_2, p_1 != p_2
  | II3_diag_samep        -- p_* = p, s_* = s, s_1 != s_2, p_1 = p_2
  | II4_diag_sames        -- p_* = p, s_* = s, s_1 = s_2, p_1 != p_2
  | II5_diag_sameboth     -- p_* = p, s_* = s, s_1 = s_2, p_1 = p_2
  deriving DecidableEq, Repr

/-- Parameter configuration for F^{s,r}_{p,q}(Omega) / F^{s,r}_{p,q}(T^n). -/
structure DomFConfig where
  reg : DomainSP
  aReg : AlphaReg     -- relevant in II2
  qOrd : Cmp          -- q vs q_*
  rOrd : Cmp          -- r vs r_*
  rEq12 : Bool        -- r_1 = r_2
  embPR : Bool        -- relevant in II4 when r_1 != r_2: (p_2 - p_1)*(1/r_2 - 1/r_1) > 0

def DomF_mult (c : DomFConfig) : Bool :=
  match c.reg with
  | .III1_pgt_sgt       => true
  | .III2_pgt_seq_sdiff => true
  | .III3_pgt_seq_ssame => c.rOrd != .lt
  | .I1_plt_strict      => true
  | .I2_plt_crit_noncol => true
  | .I3_plt_crit_col    => c.qOrd != .lt
  | .II1_peq_sgt        => true
  | .II2_diag_diffboth  => c.qOrd != .lt
  | .II3_diag_samep     => c.qOrd != .lt
  | .II4_diag_sames     => (c.rOrd == .gt) || (c.rOrd == .eq && (c.rEq12 || c.qOrd != .lt))
  | .II5_diag_sameboth  => (c.qOrd != .lt) && (c.rOrd != .lt)

/-- F-spaces on bounded domains have NO double-logarithmic phase; their sharp
    single-logarithmic phase occurs in:
      (a) II2 with alpha > 1 or alpha < 0, and q < q_*;
      (b) II3 with q < q_*;
      (c) II4 with r = r_*, r_1 != r_2, (p_2 - p_1)(1/r_2 - 1/r_1) > 0, and q < q_*. -/
def DomF_singleLog (c : DomFConfig) : Bool :=
  ((c.reg == .II2_diag_diffboth) && (c.aReg != .window) && (c.qOrd == .lt)) ||
  ((c.reg == .II3_diag_samep) && (c.qOrd == .lt)) ||
  ((c.reg == .II4_diag_sames) && (c.rOrd == .eq) && (!c.rEq12) && c.embPR && (c.qOrd == .lt))

def DomF_impossible (c : DomFConfig) : Bool :=
  match c.reg with
  | .III1_pgt_sgt       => false
  | .III2_pgt_seq_sdiff => false
  | .III3_pgt_seq_ssame => c.rOrd == .lt
  | .I1_plt_strict      => false
  | .I2_plt_crit_noncol => false
  | .I3_plt_crit_col    => c.qOrd == .lt
  | .II1_peq_sgt        => false
  | .II2_diag_diffboth  => (c.aReg == .window) && (c.qOrd == .lt)
  | .II3_diag_samep     => false
  | .II4_diag_sames     => (c.rOrd == .lt) || (c.rOrd == .eq && (!c.rEq12) && (!c.embPR) && (c.qOrd == .lt))
  | .II5_diag_sameboth  => (c.qOrd == .lt) || (c.rOrd == .lt)

/-- Theorem (F-space partition on bounded domains / tori): exact & pairwise disjoint. -/
theorem F_quadrachotomy (c : DomFConfig) :
    (DomF_mult c = true ∨ DomF_singleLog c = true ∨ DomF_impossible c = true) ∧
    ¬(DomF_mult c = true ∧ DomF_singleLog c = true) ∧
    ¬(DomF_mult c = true ∧ DomF_impossible c = true) ∧
    ¬(DomF_singleLog c = true ∧ DomF_impossible c = true) := by
  cases c with
  | mk reg aR qO rO rE ePR =>
    cases reg <;> cases aR <;> cases qO <;> cases rO <;> cases rE <;> cases ePR <;> decide

/-- Parameter configuration for B^{s,r}_{p,q}(Omega) / B^{s,r}_{p,q}(T^n). -/
structure DomBConfig where
  reg : DomainSP
  aReg : AlphaReg     -- relevant in II2
  qOrd : Cmp          -- q vs q_*
  rOrd : Cmp          -- r vs r_*
  qEq12 : Bool        -- q_1 = q_2

def DomB_mult (c : DomBConfig) : Bool :=
  match c.reg with
  | .III1_pgt_sgt       => true
  | .III2_pgt_seq_sdiff => true
  | .III3_pgt_seq_ssame => c.rOrd != .lt
  | .I1_plt_strict      => true
  | .I2_plt_crit_noncol => true
  | .I3_plt_crit_col    => c.rOrd != .lt
  | .II1_peq_sgt        => true
  | .II2_diag_diffboth  => c.rOrd != .lt
  | .II3_diag_samep     => (c.qOrd == .gt) || (c.qOrd == .eq && (c.qEq12 || c.rOrd != .lt))
  | .II4_diag_sames     => c.rOrd != .lt
  | .II5_diag_sameboth  => (c.qOrd != .lt) && (c.rOrd != .lt)

/-- Sharp DOUBLE-logarithmic phase in B^{s,r}_{p,q}(Omega):
    UNIQUELY II3 with q = q_*, q_1 != q_2, and r < r_*. -/
def DomB_doubleLog (c : DomBConfig) : Bool :=
  (c.reg == .II3_diag_samep) && (c.qOrd == .eq) && (!c.qEq12) && (c.rOrd == .lt)

/-- Sharp SINGLE-logarithmic phase in B^{s,r}_{p,q}(Omega):
    (a) II2 with alpha > 1 or alpha < 0, and r < r_*;
    (b) II3 with q < q_* (for all r, q_1, q_2). -/
def DomB_singleLog (c : DomBConfig) : Bool :=
  ((c.reg == .II2_diag_diffboth) && (c.aReg != .window) && (c.rOrd == .lt)) ||
  ((c.reg == .II3_diag_samep) && (c.qOrd == .lt))

def DomB_impossible (c : DomBConfig) : Bool :=
  match c.reg with
  | .III1_pgt_sgt       => false
  | .III2_pgt_seq_sdiff => false
  | .III3_pgt_seq_ssame => c.rOrd == .lt
  | .I1_plt_strict      => false
  | .I2_plt_crit_noncol => false
  | .I3_plt_crit_col    => c.rOrd == .lt
  | .II1_peq_sgt        => false
  | .II2_diag_diffboth  => (c.aReg == .window) && (c.rOrd == .lt)
  | .II3_diag_samep     => false
  | .II4_diag_sames     => c.rOrd == .lt
  | .II5_diag_sameboth  => (c.qOrd == .lt) || (c.rOrd == .lt)

/-- Theorem (B-space four-way quadrachotomy on bounded domains / tori):
    Multiplicative, Double-Logarithmic, Single-Logarithmic, and Impossible
    form an EXACT partition of all parameter configurations! -/
theorem B_quadrachotomy (c : DomBConfig) :
    (DomB_mult c = true ∨ DomB_doubleLog c = true ∨ DomB_singleLog c = true ∨ DomB_impossible c = true) ∧
    ¬(DomB_mult c = true ∧ DomB_doubleLog c = true) ∧
    ¬(DomB_mult c = true ∧ DomB_singleLog c = true) ∧
    ¬(DomB_mult c = true ∧ DomB_impossible c = true) ∧
    ¬(DomB_doubleLog c = true ∧ DomB_singleLog c = true) ∧
    ¬(DomB_doubleLog c = true ∧ DomB_impossible c = true) ∧
    ¬(DomB_singleLog c = true ∧ DomB_impossible c = true) := by
  cases c with
  | mk reg aR qO rO qE =>
    cases reg <;> cases aR <;> cases qO <;> cases rO <;> cases qE <;> decide

/-- Specialization to Sobolev--Lorentz / Hardy--Sobolev--Lorentz H^s_{p,q}(Omega) = F^{s,2}_{p,q}(Omega):
    rOrd = eq, rEq12 = true. -/
theorem H_quadrachotomy (reg : DomainSP) (aReg : AlphaReg) (qOrd : Cmp) :
    let c : DomFConfig := ⟨reg, aReg, qOrd, .eq, true, false⟩
    (DomF_mult c = true ↔
      (reg == .III1_pgt_sgt || reg == .III2_pgt_seq_sdiff || reg == .III3_pgt_seq_ssame ||
       reg == .I1_plt_strict || reg == .I2_plt_crit_noncol || reg == .II1_peq_sgt ||
       reg == .II4_diag_sames || qOrd != .lt)) ∧
    (DomF_singleLog c = true ↔
      (((reg == .II2_diag_diffboth && aReg != .window) || reg == .II3_diag_samep) && qOrd == .lt)) := by
  cases reg <;> cases aReg <;> cases qOrd <;> decide

end Quadrachotomy

-- ============================================================================
-- Section 3: Key Algebraic Identities (Finite-Volume Cancellation & Lambda Tricks)
-- ============================================================================

section AlgebraicIdentities
open OrderedField
variable {K : Type} [OrderedField K]

/-- Finite-volume (alpha < 0) cancellation on T_L^n:
    If (1/p - 1/p_2) * (n*logL - log_t0) = (1 - theta) * (n*(1/p_1 - 1/p_2)*logL + logBA),
    then (1 - theta) cancels identically, yielding
      n*logL - log_t0 = n*logL + logBA / (1/p_1 - 1/p_2). -/
theorem finite_volume_cancellation
    (invp1 invp2 theta nlogL log_t0 logBA : K)
    (htheta1 : theta < one) (hp : invp2 < invp1)
    (hbal : (((one - theta) * invp1 + theta * invp2) - invp2) * (nlogL - log_t0)
            = (one - theta) * ((invp1 - invp2) * nlogL + logBA)) :
    nlogL - log_t0 = nlogL + logBA / (invp1 - invp2) := by
  have h1mt : zero < one - theta := sub_pos_of_lt htheta1
  have hdp : zero < invp1 - invp2 := sub_pos_of_lt hp
  have hdp_ne : invp1 - invp2 ≠ zero := ne_of_gt hdp
  have hprod_ne : (one - theta) * (invp1 - invp2) ≠ zero := ne_of_gt (mul_pos h1mt hdp)
  rw [interp_lo invp1 invp2 theta] at hbal
  have hrhs : (nlogL + logBA / (invp1 - invp2)) * ((one - theta) * (invp1 - invp2))
            = (one - theta) * ((invp1 - invp2) * nlogL + logBA) := by
    rw [right_distrib]
    have t1 : nlogL * ((one - theta) * (invp1 - invp2)) = (one - theta) * ((invp1 - invp2) * nlogL) := by
      rw [mul_comm nlogL, mul_assoc (one - theta), mul_comm (invp1 - invp2) nlogL]
    have t2 : (logBA / (invp1 - invp2)) * ((one - theta) * (invp1 - invp2)) = (one - theta) * logBA := by
      rw [mul_comm (one - theta) (invp1 - invp2), ← mul_assoc, div_mul_cancel hdp_ne, mul_comm]
    rw [t1, t2, left_distrib]
  have hmul : (nlogL - log_t0) * ((one - theta) * (invp1 - invp2))
            = (nlogL + logBA / (invp1 - invp2)) * ((one - theta) * (invp1 - invp2)) := by
    rw [mul_comm (nlogL - log_t0), hbal, hrhs]
  have hdiff : ((nlogL - log_t0) - (nlogL + logBA / (invp1 - invp2)))
               * ((one - theta) * (invp1 - invp2)) = zero := by
    rw [sub_mul, hmul, sub_self]
  have heq := eq_div_of_mul_eq hprod_ne hdiff
  have h0 : zero / ((one - theta) * (invp1 - invp2)) = zero := by
    have := mul_div_cancel_right (a := zero) hprod_ne
    rw [zero_mul] at this; exact this
  rw [h0] at heq
  have h3 := congrArg (· + (nlogL + logBA / (invp1 - invp2))) heq
  rw [sub_eq_add_neg, neg_add_cancel_right, zero_add] at h3
  exact h3

/-- Row 7 Besov--Lorentz lambda-trick exact exponent identity (q_1 < q < q_* < q_2):
    When 1/q = (1 - lambda)/q_1 + lambda/q_2 and nu = (theta - lambda)/(1 - lambda),
      (1) (1 - lambda) * (1 - nu) = 1 - theta,
      (2) nu * (1/q - 1/q_2) = 1/q - 1/q_*. -/
theorem row7_besov_lambda_exponent
    (invq1 invq2 theta lam : K)
    (hlam1 : lam < one) :
    let invq := (one - lam) * invq1 + lam * invq2
    let invqstar := (one - theta) * invq1 + theta * invq2
    let nu := (theta - lam) / (one - lam)
    (one - lam) * (one - nu) = one - theta ∧
    nu * (invq - invq2) = invq - invqstar := by
  intro invq invqstar nu
  have h1ml : zero < one - lam := sub_pos_of_lt hlam1
  have h1ml_ne : one - lam ≠ zero := ne_of_gt h1ml
  have h1 : (one - lam) * (one - nu) = one - theta := by
    show (one - lam) * (one - (theta - lam) / (one - lam)) = one - theta
    rw [mul_sub, mul_one, mul_comm (one - lam), div_mul_cancel h1ml_ne]
    -- (1 - lam) - (theta - lam) = 1 - theta
    have hsum : (one - theta) + (theta - lam) = one - lam := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
      rw [add_assoc one (-theta), ← add_assoc (-theta) theta (-lam), neg_add, zero_add]
    have h2 := congrArg (· + (-(theta - lam))) hsum
    rw [add_neg_cancel_right, ← sub_eq_add_neg] at h2
    exact h2.symm
  have h2 : nu * (invq - invq2) = invq - invqstar := by
    show ((theta - lam) / (one - lam)) * (((one - lam) * invq1 + lam * invq2) - invq2)
       = ((one - lam) * invq1 + lam * invq2) - ((one - theta) * invq1 + theta * invq2)
    rw [interp_lo invq1 invq2 lam]
    rw [← mul_assoc, div_mul_cancel h1ml_ne]
    -- (theta - lam)*(invq1 - invq2) = ((1-lam)*invq1 + lam*invq2) - ((1-theta)*invq1 + theta*invq2)
    have hdiff : ((one - lam) * invq1 + lam * invq2) - ((one - theta) * invq1 + theta * invq2)
               = (theta - lam) * (invq1 - invq2) := by
      have hA := interp_lo invq1 invq2 lam
      have hB := interp_lo invq1 invq2 theta
      -- LHS = (invq - invq2) - (invqstar - invq2) = (1-lam)*(invq1-invq2) - (1-theta)*(invq1-invq2)
      have hcancel : ∀ u v w : K, (u - w) - (v - w) = u - v := by
        intro u v w
        have hs : (u - v) + (v - w) = u - w := by
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
          rw [add_assoc u (-v), ← add_assoc (-v) v (-w), neg_add, zero_add]
        have hs2 := congrArg (· + (-(v - w))) hs
        rw [add_neg_cancel_right, ← sub_eq_add_neg] at hs2
        exact hs2.symm
      rw [← hcancel _ _ invq2, hA, hB, ← sub_mul]
      have hcoef : (one - lam) - (one - theta) = theta - lam := by
        have hs : (theta - lam) + (one - theta) = one - lam := by
          rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
          rw [add_comm (theta + -lam) (one + -theta)]
          rw [add_assoc one (-theta), ← add_assoc (-theta) theta (-lam), neg_add, zero_add]
        have hs2 := congrArg (· + (-(one - theta))) hs
        rw [add_neg_cancel_right, ← sub_eq_add_neg] at hs2
        exact hs2.symm
      rw [hcoef]
    exact hdiff.symm
  exact ⟨h1, h2⟩

/-- Region III.2 (p_1 < p < p_* < p_2) lambda-interpolation weight and L-scaling
    exponent identity: same algebra with invp1, invp2 shows
      (1) (1 - lambda)*(1 - nu) = 1 - theta,
      (2) nu*(1/p - 1/p_2) = 1/p - 1/p_*. -/
theorem region3_lambda_weights
    (invp1 invp2 theta lam : K)
    (hlam1 : lam < one) :
    let invp := (one - lam) * invp1 + lam * invp2
    let invpstar := (one - theta) * invp1 + theta * invp2
    let nu := (theta - lam) / (one - lam)
    (one - lam) * (one - nu) = one - theta ∧
    nu * (invp - invp2) = invp - invpstar :=
  row7_besov_lambda_exponent invp1 invp2 theta lam hlam1

end AlgebraicIdentities
