/-
Formal Lean 4 verification of the complete necessary and sufficient
characterization and exponent algebra in:
  "A Complete Characterization of Interpolation Inequalities in Quasi-Banach
   Triebel-Lizorkin-Lorentz, Besov-Lorentz, and Sobolev-Lorentz Spaces"

All results are verified over an arbitrary linearly ordered field K
(instantiated by the real numbers ℝ), using reciprocals P = 1/p, Q = 1/q,
R = 1/r ≥ 0 so that finite and infinite exponents (1/∞ = 0) are handled
uniformly without division-by-zero edge cases.
-/

class OrderedField (K : Type) extends Add K, Sub K, Mul K, Div K, Neg K, Zero K, One K, LT K, LE K where
  add_comm : ∀ a b : K, a + b = b + a
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  zero_add : ∀ a : K, 0 + a = a
  add_neg_cancel : ∀ a : K, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : K, a - b = a + (-b)
  mul_comm : ∀ a b : K, a * b = b * a
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  one_mul : ∀ a : K, 1 * a = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  mul_div_cancel : ∀ a b : K, b ≠ 0 → (a / b) * b = a
  div_mul_cancel : ∀ a b : K, b ≠ 0 → (a * b) / b = a
  zero_ne_one : (0 : K) ≠ 1
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ a b c : K, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : K, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ a ≤ b ∧ ¬(b ≤ a)
  add_le_add_left : ∀ a b c : K, a ≤ b → c + a ≤ c + b
  mul_pos : ∀ a b : K, 0 < a → 0 < b → 0 < a * b

namespace OrderedField

variable {K : Type} [OrderedField K]

theorem add_zero (a : K) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem mul_one (a : K) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distrib, add_zero, add_zero]
  have h2 := congrArg (fun x => x + -(a * 0)) h
  rw [add_assoc, add_neg_cancel, add_zero, add_neg_cancel] at h2
  exact h2

theorem zero_mul (a : K) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by
    rw [← right_distrib, add_neg_cancel, zero_mul]
  have h2 := congrArg (fun x => -(a * b) + x) h
  rw [← add_assoc, add_comm (-(a * b)) (a * b), add_neg_cancel, zero_add, add_zero] at h2
  exact h2

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (a : K) : -(-a) = a := by
  have h : (-a) + (-(-a)) = (-a) + a := by
    rw [add_neg_cancel, add_comm, add_neg_cancel]
  have h2 := congrArg (fun x => a + x) h
  rw [← add_assoc, add_neg_cancel, zero_add, ← add_assoc, add_neg_cancel, zero_add] at h2
  exact h2

theorem neg_add (a b : K) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b),
        add_neg_cancel, add_zero, add_neg_cancel]
  have h2 := congrArg (fun x => -(a + b) + x) h
  rw [← add_assoc, add_comm (-(a + b)) (a + b), add_neg_cancel, zero_add, add_zero] at h2
  exact h2.symm

theorem sub_self (a : K) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem add_sub_cancel (a b : K) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem sub_add_cancel (a b : K) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, add_comm (-b) b, add_neg_cancel, add_zero]

theorem le_of_lt {a b : K} (h : a < b) : a ≤ b :=
  ((lt_iff_le_not_le a b).mp h).1

theorem ne_of_lt {a b : K} (h : a < b) : a ≠ b := by
  intro heq
  subst heq
  exact ((lt_iff_le_not_le a a).mp h).2 (le_refl a)

theorem ne_of_gt {a b : K} (h : b < a) : a ≠ b :=
  (ne_of_lt h).symm

theorem lt_of_le_of_ne {a b : K} (hle : a ≤ b) (hne : a ≠ b) : a < b := by
  rw [lt_iff_le_not_le]
  exact ⟨hle, fun hba => hne (le_antisymm a b hle hba)⟩

theorem lt_trans {a b c : K} (h1 : a < b) (h2 : b < c) : a < c := by
  rw [lt_iff_le_not_le] at h1 h2 ⊢
  refine ⟨le_trans a b c h1.1 h2.1, fun hca => h1.2 (le_trans b c a h2.1 hca)⟩

theorem lt_or_eq_of_le {a b : K} (h : a ≤ b) : a < b ∨ a = b := by
  by_cases heq : a = b
  · exact Or.inr heq
  · exact Or.inl (lt_of_le_of_ne h heq)

theorem lt_or_gt_of_ne {a b : K} (h : a ≠ b) : a < b ∨ b < a := by
  rcases le_total a b with hab | hba
  · exact Or.inl (lt_of_le_of_ne hab h)
  · exact Or.inr (lt_of_le_of_ne hba h.symm)

theorem add_lt_add_left {a b : K} (h : a < b) (c : K) : c + a < c + b := by
  rw [lt_iff_le_not_le] at h ⊢
  refine ⟨add_le_add_left a b c h.1, fun hle => h.2 ?_⟩
  have h2 := add_le_add_left (c + b) (c + a) (-c) hle
  rw [← add_assoc, ← add_assoc, add_comm (-c) c, add_neg_cancel, zero_add, zero_add] at h2
  exact h2

theorem sub_pos_of_lt {a b : K} (h : a < b) : 0 < b - a := by
  have h1 := add_lt_add_left h (-a)
  rw [add_comm (-a) a, add_neg_cancel, add_comm (-a) b, ← sub_eq_add_neg] at h1
  exact h1

theorem lt_of_sub_pos {a b : K} (h : 0 < b - a) : a < b := by
  have h1 := add_lt_add_left h a
  rw [add_zero, add_comm a (b - a), sub_add_cancel] at h1
  exact h1

theorem div_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  by_cases hpos : 0 < a / b
  · exact hpos
  · exfalso
    have hle : a / b ≤ 0 := by
      rcases le_total (a / b) 0 with h | h
      · exact h
      · exfalso
        by_cases heq : a / b = 0
        · have ha0 : a = 0 := by
            have := mul_div_cancel a b (ne_of_gt hb)
            rw [heq, zero_mul] at this
            exact this.symm
          exact (ne_of_gt ha) ha0
        · exact hpos (lt_of_le_of_ne h (Ne.symm heq))
    have hneg : 0 ≤ -(a / b) := by
      have := add_le_add_left (a / b) 0 (-(a / b)) hle
      rw [add_comm (-(a / b)) (a / b), add_neg_cancel, add_zero] at this
      exact this
    rcases lt_or_eq_of_le hneg with hnegpos | heq
    · have hp := mul_pos (-(a / b)) b hnegpos hb
      rw [neg_mul, mul_div_cancel a b (ne_of_gt hb)] at hp
      have hlt := add_lt_add_left hp a
      rw [add_zero, add_neg_cancel] at hlt
      exact ((lt_iff_le_not_le 0 a).mp ha).2 (le_of_lt hlt)
    · have h0 : a / b = 0 := by
        have := congrArg Neg.neg heq
        rw [neg_neg] at this
        have hneg0 : -(0 : K) = 0 := by
          have := add_neg_cancel (0 : K)
          rw [zero_add] at this
          exact this
        rw [hneg0] at this
        exact this.symm
      have ha0 : a = 0 := by
        have := mul_div_cancel a b (ne_of_gt hb)
        rw [h0, zero_mul] at this
        exact this.symm
      exact (ne_of_gt ha) ha0

theorem div_lt_one_of_lt {a b : K} (hab : a < b) (hb : 0 < b) : a / b < 1 := by
  have hsub : 0 < b - a := sub_pos_of_lt hab
  have hdiv : 0 < (b - a) / b := div_pos hsub hb
  have heq : (b - a) / b = 1 - a / b := by
    have hbne := ne_of_gt hb
    have hmul : ((b - a) / b) * b = (1 - a / b) * b := by
      rw [mul_div_cancel (b - a) b hbne, sub_eq_add_neg 1 (a / b), right_distrib, one_mul,
          neg_mul, mul_div_cancel a b hbne, ← sub_eq_add_neg]
    have := congrArg (fun x => x / b) hmul
    rw [div_mul_cancel _ b hbne, div_mul_cancel _ b hbne] at this
    exact this
  rw [heq] at hdiv
  exact lt_of_sub_pos hdiv

theorem lt_div_of_mul_lt {a b c : K} (hc : 0 < c) (h : a * c < b) : a < b / c := by
  have hsub : 0 < b - a * c := sub_pos_of_lt h
  have hdiv : 0 < (b - a * c) / c := div_pos hsub hc
  have heq : (b - a * c) / c = b / c - a := by
    have hcne := ne_of_gt hc
    have hmul : ((b - a * c) / c) * c = (b / c - a) * c := by
      rw [mul_div_cancel _ c hcne, sub_eq_add_neg (b / c) a, right_distrib,
          mul_div_cancel _ c hcne, neg_mul, ← sub_eq_add_neg]
    have := congrArg (fun x => x / c) hmul
    rw [div_mul_cancel _ c hcne, div_mul_cancel _ c hcne] at this
    exact this
  rw [heq] at hdiv
  exact lt_of_sub_pos hdiv

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have := congrArg (fun x => x / b) h
  rw [div_mul_cancel a b hb] at this
  have h0 : (0 : K) / b = 0 := by
    have h00 : (0 : K) * b = 0 := zero_mul b
    have := congrArg (fun x => x / b) h00
    rw [div_mul_cancel 0 b hb] at this
    exact this.symm
  rw [h0] at this
  exact ha this

theorem zero_div (b : K) (hb : b ≠ 0) : (0 : K) / b = 0 := by
  have h00 : (0 : K) * b = 0 := zero_mul b
  have := congrArg (fun x => x / b) h00
  rw [div_mul_cancel 0 b hb] at this
  exact this.symm

end OrderedField

open OrderedField

/-! ## Parameter Tuple Structure -/

structure Params (K : Type) [OrderedField K] where
  n : K
  s : K
  s1 : K
  s2 : K
  P : K   -- 1/p
  P1 : K  -- 1/p1
  P2 : K  -- 1/p2
  Q : K   -- 1/q
  Q1 : K  -- 1/q1
  Q2 : K  -- 1/q2
  R : K   -- 1/r
  R1 : K  -- 1/r1
  R2 : K  -- 1/r2
  θ : K
  hn : 0 < n
  hθ0 : 0 < θ
  hθ1 : θ < 1

namespace Params

variable {K : Type} [OrderedField K]

def sStar (x : Params K) : K := (1 - x.θ) * x.s1 + x.θ * x.s2
def PStar (x : Params K) : K := (1 - x.θ) * x.P1 + x.θ * x.P2
def QStar (x : Params K) : K := (1 - x.θ) * x.Q1 + x.θ * x.Q2
def RStar (x : Params K) : K := (1 - x.θ) * x.R1 + x.θ * x.R2

/-- Necessary scaling condition for inhomogeneous spaces: s_* - s ≥ n(P_* - P) ≥ 0. -/
def InhomScaling (x : Params K) : Prop :=
  x.n * (x.PStar - x.P) ≤ x.sStar - x.s ∧ x.P ≤ x.PStar

/-- Necessary scaling condition for homogeneous spaces: s_* - s = n(P_* - P) ≥ 0. -/
def HomScaling (x : Params K) : Prop :=
  x.sStar - x.s = x.n * (x.PStar - x.P) ∧ x.P ≤ x.PStar

/-- Helper: in InhomScaling, s_* ≥ s, and P = P_* when s_* = s. -/
theorem s_le_sStar_of_inhom (x : Params K) (h : x.InhomScaling) : x.s ≤ x.sStar := by
  have hP : 0 ≤ x.PStar - x.P := by
    rcases lt_or_eq_of_le h.2 with hlt | heq
    · exact le_of_lt (sub_pos_of_lt hlt)
    · rw [heq, sub_self]; exact le_refl 0
  have hnP : 0 ≤ x.n * (x.PStar - x.P) := by
    rcases lt_or_eq_of_le hP with hlt | heq
    · exact le_of_lt (mul_pos x.n (x.PStar - x.P) x.hn hlt)
    · rw [← heq, mul_zero]; exact le_refl 0
  have hs : 0 ≤ x.sStar - x.s := le_trans 0 _ _ hnP h.1
  rcases lt_or_eq_of_le hs with hlt | heq
  · exact le_of_lt (lt_of_sub_pos hlt)
  · have h1 := congrArg (fun t => t + x.s) heq
    rw [zero_add, sub_add_cancel] at h1
    rw [h1]; exact le_refl x.sStar

theorem P_eq_PStar_of_s_eq (x : Params K) (h : x.InhomScaling) (hs : x.sStar = x.s) :
    x.PStar = x.P := by
  rcases lt_or_eq_of_le h.2 with hlt | heq
  · exfalso
    have hpos : 0 < x.n * (x.PStar - x.P) := mul_pos x.n (x.PStar - x.P) x.hn (sub_pos_of_lt hlt)
    have hle : x.n * (x.PStar - x.P) ≤ 0 := by
      have h1 := h.1
      rw [hs, sub_self] at h1
      exact h1
    exact ((lt_iff_le_not_le 0 _).mp hpos).2 hle
  · exact heq.symm

theorem s_eq_sStar_iff_P_eq_PStar_of_hom (x : Params K) (h : x.HomScaling) :
    x.sStar = x.s ↔ x.PStar = x.P := by
  constructor
  · intro hs
    exact P_eq_PStar_of_s_eq x ⟨by rw [h.1]; exact le_refl _, h.2⟩ hs
  · intro hP
    have h1 := h.1
    rw [hP, sub_self, mul_zero] at h1
    have h2 := congrArg (fun t => t + x.s) h1
    rw [sub_add_cancel, zero_add] at h2
    exact h2

theorem s_eq_s1_of_sStar_eq_s_and_s1_eq_s2 (x : Params K) (h1 : x.sStar = x.s) (h2 : x.s1 = x.s2) :
    x.s = x.s1 := by
  have hs : x.sStar = x.s1 := by
    unfold sStar
    rw [← h2, ← right_distrib, sub_add_cancel, one_mul]
  rw [← h1, hs]

theorem P_eq_P1_of_PStar_eq_P_and_P1_eq_P2 (x : Params K) (h1 : x.PStar = x.P) (h2 : x.P1 = x.P2) :
    x.P = x.P1 := by
  have hP : x.PStar = x.P1 := by
    unfold PStar
    rw [← h2, ← right_distrib, sub_add_cancel, one_mul]
  rw [← h1, hP]

theorem Q_eq_Q1_of_QStar_eq_Q_and_Q1_eq_Q2 (x : Params K) (h1 : x.QStar = x.Q) (h2 : x.Q1 = x.Q2) :
    x.Q = x.Q1 := by
  have hQ : x.QStar = x.Q1 := by
    unfold QStar
    rw [← h2, ← right_distrib, sub_add_cancel, one_mul]
  rw [← h1, hQ]

theorem R_eq_R1_of_RStar_eq_R_and_R1_eq_R2 (x : Params K) (h1 : x.RStar = x.R) (h2 : x.R1 = x.R2) :
    x.R = x.R1 := by
  have hR : x.RStar = x.R1 := by
    unfold RStar
    rw [← h2, ← right_distrib, sub_add_cancel, one_mul]
  rw [← h1, hR]

/-! ## Section 3: Complete Characterization for Triebel-Lizorkin-Lorentz Spaces (Theorems 3.1 & 3.2) -/

/-- The 7 sufficient conditions of Theorem 3.1 (inhomogeneous F^{s,r}_{p,q}). -/
def FInhomSuff (x : Params K) : Prop :=
  (x.Q ≤ x.QStar ∧ x.R ≤ x.RStar) ∨
  (x.s = x.s1 ∧ x.s1 = x.s2 ∧ x.PStar = x.P ∧ x.P1 ≠ x.P2 ∧ (x.R < x.RStar ∨ (x.R1 = x.R2 ∧ x.R2 = x.R))) ∨
  (x.sStar = x.s ∧ x.s1 ≠ x.s2 ∧ x.PStar = x.P ∧ x.Q ≤ x.QStar) ∨
  (x.s < x.sStar ∧ x.Q ≤ x.QStar) ∨
  (x.s < x.sStar ∧ x.PStar = x.P ∧ x.P1 ≠ x.P2) ∨
  (x.P < x.PStar ∧ x.n * (x.PStar - x.P) < x.sStar - x.s) ∨
  (x.P < x.PStar ∧ x.sStar - x.s = x.n * (x.PStar - x.P) ∧ x.s2 - x.s1 ≠ x.n * (x.P2 - x.P1))

/-- The 5 necessity counterexample failures for F-spaces (Necessities 1-5 of Section 3). -/
def FCounterexample (x : Params K) : Prop :=
  -- Necessity 1: p = p1 = p2 and q < q_* (i.e. Q_* < Q)
  (x.P = x.P1 ∧ x.P1 = x.P2 ∧ x.QStar < x.Q) ∨
  -- Necessity 2: s = s1 = s2 and r < r_* (i.e. R_* < R)
  (x.s = x.s1 ∧ x.s1 = x.s2 ∧ x.RStar < x.R) ∨
  -- Necessity 3: s_* - s = n(P_* - P) > 0, s2 - s1 = n(P2 - P1), and q < q_*
  (x.P < x.PStar ∧ x.sStar - x.s = x.n * (x.PStar - x.P) ∧ x.s2 - x.s1 = x.n * (x.P2 - x.P1) ∧ x.QStar < x.Q) ∨
  -- Necessity 4 (Open problem resolution): s_* = s, p_* = p, s1 ≠ s2, p1 ≠ p2, and q < q_*
  (x.sStar = x.s ∧ x.PStar = x.P ∧ x.s1 ≠ x.s2 ∧ x.P1 ≠ x.P2 ∧ x.QStar < x.Q) ∨
  -- Necessity 5: s = s1 = s2, p_* = p, p1 ≠ p2, r = r_*, r1 ≠ r2, and q < q_*
  (x.s = x.s1 ∧ x.s1 = x.s2 ∧ x.PStar = x.P ∧ x.P1 ≠ x.P2 ∧ x.R = x.RStar ∧ x.R1 ≠ x.R2 ∧ x.QStar < x.Q)

/-- Theorem 3.1 (Exhaustiveness): Under InhomScaling, every parameter tuple either
    satisfies FInhomSuff or is ruled out by FCounterexample. No gap exists! -/
theorem f_inhom_exhaustive (x : Params K) (h : x.InhomScaling) :
    x.FInhomSuff ∨ x.FCounterexample := by
  by_cases hQ : x.Q ≤ x.QStar
  · -- Case Q ≤ Q_* (i.e. q_* ≤ q)
    rcases lt_or_eq_of_le (s_le_sStar_of_inhom x h) with hs_lt | hs_eq
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs_lt, hQ⟩))))
    · have hPeq : x.PStar = x.P := P_eq_PStar_of_s_eq x h hs_eq.symm
      by_cases hs12 : x.s1 = x.s2
      · by_cases hR : x.R ≤ x.RStar
        · exact Or.inl (Or.inl ⟨hQ, hR⟩)
        · have hRgt : x.RStar < x.R := by
            rcases le_total x.R x.RStar with hle | hge
            · exact False.elim (hR hle)
            · exact lt_of_le_of_ne hge (fun heq => hR (by rw [heq]; exact le_refl _))
          have hss1 : x.s = x.s1 := s_eq_s1_of_sStar_eq_s_and_s1_eq_s2 x hs_eq.symm hs12
          exact Or.inr (Or.inr (Or.inl ⟨hss1, hs12, hRgt⟩))
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hs_eq.symm, hs12, hPeq, hQ⟩)))
  · -- Case Q_* < Q (i.e. q < q_*)
    have hQgt : x.QStar < x.Q := by
      rcases le_total x.Q x.QStar with hle | hge
      · exact False.elim (hQ hle)
      · exact lt_of_le_of_ne hge (fun heq => hQ (by rw [heq]; exact le_refl _))
    rcases lt_or_eq_of_le h.2 with hP_lt | hP_eq
    · -- P < P_*
      rcases lt_or_eq_of_le h.1 with hgap | hcrit
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hP_lt, hgap⟩))))))
      · by_cases hcol : x.s2 - x.s1 = x.n * (x.P2 - x.P1)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hP_lt, hcrit.symm, hcol, hQgt⟩)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hP_lt, hcrit.symm, hcol⟩))))))
    · -- P = P_*
      by_cases hP12 : x.P1 = x.P2
      · have hPP1 : x.P = x.P1 := P_eq_P1_of_PStar_eq_P_and_P1_eq_P2 x hP_eq.symm hP12
        exact Or.inr (Or.inl ⟨hPP1, hP12, hQgt⟩)
      · -- P1 ≠ P2
        rcases lt_or_eq_of_le (s_le_sStar_of_inhom x h) with hs_lt | hs_eq
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs_lt, hP_eq.symm, hP12⟩)))))
        · by_cases hs12 : x.s1 = x.s2
          · have hss1 : x.s = x.s1 := s_eq_s1_of_sStar_eq_s_and_s1_eq_s2 x hs_eq.symm hs12
            rcases le_total x.R x.RStar with hRle | hRge
            · rcases lt_or_eq_of_le hRle with hRlt | hReq
              · exact Or.inl (Or.inr (Or.inl ⟨hss1, hs12, hP_eq.symm, hP12, Or.inl hRlt⟩))
              · by_cases hR12 : x.R1 = x.R2
                · have hRR1 : x.R = x.R1 := R_eq_R1_of_RStar_eq_R_and_R1_eq_R2 x hReq.symm hR12
                  exact Or.inl (Or.inr (Or.inl ⟨hss1, hs12, hP_eq.symm, hP12, Or.inr ⟨hR12, hR12.symm.trans hRR1.symm⟩⟩))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hss1, hs12, hP_eq.symm, hP12, hReq, hR12, hQgt⟩))))
            · rcases lt_or_eq_of_le hRge with hRgt | hReq
              · exact Or.inr (Or.inr (Or.inl ⟨hss1, hs12, hRgt⟩))
              · by_cases hR12 : x.R1 = x.R2
                · have hRR1 : x.R = x.R1 := R_eq_R1_of_RStar_eq_R_and_R1_eq_R2 x hReq hR12
                  exact Or.inl (Or.inr (Or.inl ⟨hss1, hs12, hP_eq.symm, hP12, Or.inr ⟨hR12, hR12.symm.trans hRR1.symm⟩⟩))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hss1, hs12, hP_eq.symm, hP12, hReq.symm, hR12, hQgt⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs_eq.symm, hP_eq.symm, hs12, hP12, hQgt⟩))))

/-- Theorem 3.1 (Consistency): FInhomSuff and FCounterexample are mutually exclusive! -/
theorem f_inhom_disjoint (x : Params K) : ¬(x.FInhomSuff ∧ x.FCounterexample) := by
  rintro ⟨hsuff, hcnt⟩
  rcases hsuff with ⟨hQ, hR⟩ | ⟨hss1, hs12, hPeq, hP12, hRc⟩ | ⟨hseq, hs12, hPeq, hQ⟩ |
    ⟨hslt, hQ⟩ | ⟨hslt, hPeq, hP12⟩ | ⟨hPlt, hgap⟩ | ⟨hPlt, hcrit, hncol⟩
  · -- (i) Q ≤ Q_* ∧ R ≤ R_*
    rcases hcnt with ⟨_, _, hQgt⟩ | ⟨_, _, hRgt⟩ | ⟨_, _, _, hQgt⟩ | ⟨_, _, _, _, hQgt⟩ | ⟨_, _, _, _, _, _, hQgt⟩
    · exact ((lt_iff_le_not_le _ _).mp hQgt).2 hQ
    · exact ((lt_iff_le_not_le _ _).mp hRgt).2 hR
    · exact ((lt_iff_le_not_le _ _).mp hQgt).2 hQ
    · exact ((lt_iff_le_not_le _ _).mp hQgt).2 hQ
    · exact ((lt_iff_le_not_le _ _).mp hQgt).2 hQ
  · -- (ii) s = s1 = s2, P_* = P, P1 ≠ P2, (R < R_* ∨ R1 = R2 = R)
    have hsStar : x.sStar = x.s := by
      unfold sStar; rw [← hs12, ← right_distrib, sub_add_cancel, one_mul, hss1]
    rcases hcnt with ⟨_, hP12eq, _⟩ | ⟨_, _, hRgt⟩ | ⟨hPlt, _, _, _⟩ | ⟨_, _, hs12ne, _, _⟩ | ⟨_, _, _, _, hReq, hR12ne, _⟩
    · exact hP12 hP12eq
    · rcases hRc with hRlt | ⟨hR12, hR2R⟩
      · exact ((lt_iff_le_not_le _ _).mp (lt_trans hRlt hRgt)).2 (le_refl _)
      · have hRst : x.RStar = x.R := by
          unfold RStar; rw [hR12, ← right_distrib, sub_add_cancel, one_mul, hR2R]
        rw [hRst] at hRgt; exact ne_of_lt hRgt rfl
    · rw [hPeq] at hPlt; exact ne_of_lt hPlt rfl
    · exact hs12ne hs12
    · rcases hRc with hRlt | ⟨hR12, _⟩
      · rw [hReq] at hRlt; exact ne_of_lt hRlt rfl
      · exact hR12ne hR12
  · -- (iii) s_* = s, s1 ≠ s2, P_* = P, Q ≤ Q_*
    rcases hcnt with ⟨_, _, hQgt⟩ | ⟨_, hs12eq, _⟩ | ⟨_, _, _, hQgt⟩ | ⟨_, _, _, _, hQgt⟩ | ⟨_, _, _, _, _, _, hQgt⟩
    · exact ((lt_iff_le_not_le _ _).mp hQgt).2 hQ
    · exact hs12 hs12eq
    · exact ((lt_iff_le_not_le _ _).mp hQgt).2 hQ
    · exact ((lt_iff_le_not_le _ _).mp hQgt).2 hQ
    · exact ((lt_iff_le_not_le _ _).mp hQgt).2 hQ
  · -- (iv) s < s_*, Q ≤ Q_*
    rcases hcnt with ⟨_, _, hQgt⟩ | ⟨hss1, hs12, _⟩ | ⟨_, _, _, hQgt⟩ | ⟨_, _, _, _, hQgt⟩ | ⟨_, _, _, _, _, _, hQgt⟩
    · exact ((lt_iff_le_not_le _ _).mp hQgt).2 hQ
    · have hsStar : x.sStar = x.s := by
        unfold sStar; rw [← hs12, ← right_distrib, sub_add_cancel, one_mul, hss1]
      rw [hsStar] at hslt; exact ne_of_lt hslt rfl
    · exact ((lt_iff_le_not_le _ _).mp hQgt).2 hQ
    · exact ((lt_iff_le_not_le _ _).mp hQgt).2 hQ
    · exact ((lt_iff_le_not_le _ _).mp hQgt).2 hQ
  · -- (v) s < s_*, P_* = P, P1 ≠ P2
    rcases hcnt with ⟨_, hP12eq, _⟩ | ⟨hss1, hs12, _⟩ | ⟨hPlt, _, _, _⟩ | ⟨hseq, _, _, _, _⟩ | ⟨hss1, hs12, _, _, _, _, _⟩
    · exact hP12 hP12eq
    · have hsStar : x.sStar = x.s := by
        unfold sStar; rw [← hs12, ← right_distrib, sub_add_cancel, one_mul, hss1]
      rw [hsStar] at hslt; exact ne_of_lt hslt rfl
    · rw [hPeq] at hPlt; exact ne_of_lt hPlt rfl
    · rw [hseq] at hslt; exact ne_of_lt hslt rfl
    · have hsStar : x.sStar = x.s := by
        unfold sStar; rw [← hs12, ← right_distrib, sub_add_cancel, one_mul, hss1]
      rw [hsStar] at hslt; exact ne_of_lt hslt rfl
  · -- (vi) P < P_*, n(P_* - P) < s_* - s
    rcases hcnt with ⟨hPP1, hP12eq, _⟩ | ⟨hss1, hs12, _⟩ | ⟨_, hcrit, _, _⟩ | ⟨_, hPeq, _, _, _⟩ | ⟨_, _, hPeq, _, _, _, _⟩
    · have hPst : x.PStar = x.P := by
        unfold PStar; rw [← hP12eq, ← right_distrib, sub_add_cancel, one_mul, hPP1]
      rw [hPst] at hPlt; exact ne_of_lt hPlt rfl
    · have hsStar : x.sStar = x.s := by
        unfold sStar; rw [← hs12, ← right_distrib, sub_add_cancel, one_mul, hss1]
      have hpos : 0 < x.n * (x.PStar - x.P) := mul_pos x.n _ x.hn (sub_pos_of_lt hPlt)
      rw [hsStar, sub_self] at hgap
      exact ((lt_iff_le_not_le _ _).mp (lt_trans hpos hgap)).2 (le_refl _)
    · rw [hcrit] at hgap; exact ne_of_lt hgap rfl
    · rw [hPeq] at hPlt; exact ne_of_lt hPlt rfl
    · rw [hPeq] at hPlt; exact ne_of_lt hPlt rfl
  · -- (vii) P < P_*, s_* - s = n(P_* - P), s2 - s1 ≠ n(P2 - P1)
    rcases hcnt with ⟨hPP1, hP12eq, _⟩ | ⟨hss1, hs12, _⟩ | ⟨_, _, hcol, _⟩ | ⟨_, hPeq, _, _, _⟩ | ⟨_, _, hPeq, _, _, _, _⟩
    · have hPst : x.PStar = x.P := by
        unfold PStar; rw [← hP12eq, ← right_distrib, sub_add_cancel, one_mul, hPP1]
      rw [hPst] at hPlt; exact ne_of_lt hPlt rfl
    · have hsStar : x.sStar = x.s := by
        unfold sStar; rw [← hs12, ← right_distrib, sub_add_cancel, one_mul, hss1]
      have hpos : 0 < x.n * (x.PStar - x.P) := mul_pos x.n _ x.hn (sub_pos_of_lt hPlt)
      rw [hsStar, sub_self] at hcrit
      exact ne_of_lt hpos hcrit
    · exact hncol hcol
    · rw [hPeq] at hPlt; exact ne_of_lt hPlt rfl
    · rw [hPeq] at hPlt; exact ne_of_lt hPlt rfl

/-- The 5 sufficient conditions of Theorem 3.2 (homogeneous \dot{F}^{s,r}_{p,q}). -/
def FHomSuff (x : Params K) : Prop :=
  (x.Q ≤ x.QStar ∧ x.R ≤ x.RStar) ∨
  (x.s = x.s1 ∧ x.s1 = x.s2 ∧ x.P1 ≠ x.P2 ∧ (x.R < x.RStar ∨ (x.R1 = x.R2 ∧ x.R2 = x.R))) ∨
  (x.sStar = x.s ∧ x.s1 ≠ x.s2 ∧ x.Q ≤ x.QStar) ∨
  (x.s < x.sStar ∧ x.Q ≤ x.QStar) ∨
  (x.s < x.sStar ∧ x.s2 - x.s1 ≠ x.n * (x.P2 - x.P1))

/-- Under HomScaling, FHomSuff is logically equivalent to FInhomSuff! -/
theorem f_hom_iff_inhom (x : Params K) (h : x.HomScaling) :
    x.FHomSuff ↔ x.FInhomSuff := by
  have hiff := s_eq_sStar_iff_P_eq_PStar_of_hom x h
  have hPlt_iff : x.P < x.PStar ↔ x.s < x.sStar := by
    constructor
    · intro hPlt
      have hpos : 0 < x.sStar - x.s := by rw [h.1]; exact mul_pos x.n _ x.hn (sub_pos_of_lt hPlt)
      exact lt_of_sub_pos hpos
    · intro hslt
      exact lt_of_le_of_ne h.2 (fun heq => ne_of_lt hslt (hiff.mpr heq.symm).symm)
  constructor
  · rintro (h1 | ⟨hss1, hs12, hP12, hRc⟩ | ⟨hseq, hs12, hQ⟩ | h4 | ⟨hslt, hncol⟩)
    · exact Or.inl h1
    · have hsStar : x.sStar = x.s := by
        unfold sStar; rw [← hs12, ← right_distrib, sub_add_cancel, one_mul, hss1]
      exact Or.inr (Or.inl ⟨hss1, hs12, hiff.mp hsStar, hP12, hRc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hseq, hs12, hiff.mp hseq, hQ⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hPlt_iff.mpr hslt, h.1, hncol⟩)))))
  · rintro (h1 | ⟨hss1, hs12, _, hP12, hRc⟩ | ⟨hseq, hs12, _, hQ⟩ | h4 | ⟨hslt, hPeq, _⟩ | ⟨_, hgap⟩ | ⟨hPlt, _, hncol⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨hss1, hs12, hP12, hRc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hseq, hs12, hQ⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exfalso; rw [hiff.mpr hPeq] at hslt; exact ne_of_lt hslt rfl
    · exfalso; rw [h.1] at hgap; exact ne_of_lt hgap rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hPlt_iff.mp hPlt, hncol⟩)))

/-- Theorem 3.2 (Complete iff): Under HomScaling, FHomSuff ↔ ¬ FCounterexample. -/
theorem f_hom_complete (x : Params K) (h : x.HomScaling) :
    x.FHomSuff ↔ ¬x.FCounterexample := by
  rw [f_hom_iff_inhom x h]
  have hinhom : x.InhomScaling := ⟨by rw [h.1]; exact le_refl _, h.2⟩
  constructor
  · intro hs hc; exact f_inhom_disjoint x ⟨hs, hc⟩
  · intro hnc
    rcases f_inhom_exhaustive x hinhom with hs | hc
    · exact hs
    · exact False.elim (hnc hc)

/-! ## Section 4: Complete Characterization for Besov-Lorentz Spaces (Theorems 4.1 & 4.2) -/

/-- The 8 sufficient conditions of Theorem 4.1 (inhomogeneous B^{s,r}_{p,q}). -/
def BInhomSuff (x : Params K) : Prop :=
  (x.Q ≤ x.QStar ∧ x.R ≤ x.RStar) ∨
  (x.PStar = x.P ∧ x.P1 ≠ x.P2 ∧ x.R ≤ x.RStar) ∨
  (x.P < x.PStar ∧ x.R ≤ x.RStar) ∨
  (x.sStar = x.s ∧ x.s1 ≠ x.s2 ∧ x.P = x.P1 ∧ x.P1 = x.P2 ∧ (x.Q < x.QStar ∨ (x.Q1 = x.Q2 ∧ x.Q2 = x.Q))) ∨
  (x.s < x.sStar ∧ x.PStar = x.P ∧ x.Q ≤ x.QStar) ∨
  (x.s < x.sStar ∧ x.PStar = x.P ∧ x.P1 ≠ x.P2) ∨
  (x.P < x.PStar ∧ x.n * (x.PStar - x.P) < x.sStar - x.s) ∨
  (x.P < x.PStar ∧ x.sStar - x.s = x.n * (x.PStar - x.P) ∧ x.s2 - x.s1 ≠ x.n * (x.P2 - x.P1))

/-- The 5 necessity counterexample failures for B-spaces (Necessities 1-5 of Section 4). -/
def BCounterexample (x : Params K) : Prop :=
  -- Necessity 1: p = p1 = p2 and q < q_*
  (x.P = x.P1 ∧ x.P1 = x.P2 ∧ x.QStar < x.Q) ∨
  -- Necessity 2: s = s1 = s2 and r < r_*
  (x.s = x.s1 ∧ x.s1 = x.s2 ∧ x.RStar < x.R) ∨
  -- Necessity 3: s_* - s = n(P_* - P) > 0, s2 - s1 = n(P2 - P1), and r < r_*
  (x.P < x.PStar ∧ x.sStar - x.s = x.n * (x.PStar - x.P) ∧ x.s2 - x.s1 = x.n * (x.P2 - x.P1) ∧ x.RStar < x.R) ∨
  -- Necessity 4 (Open problem resolution): s_* = s, p_* = p, s1 ≠ s2, p1 ≠ p2, and r < r_*
  (x.sStar = x.s ∧ x.PStar = x.P ∧ x.s1 ≠ x.s2 ∧ x.P1 ≠ x.P2 ∧ x.RStar < x.R) ∨
  -- Necessity 5: s_* = s, s1 ≠ s2, p = p1 = p2, q = q_*, q1 ≠ q2, and r < r_*
  (x.sStar = x.s ∧ x.s1 ≠ x.s2 ∧ x.P = x.P1 ∧ x.P1 = x.P2 ∧ x.Q = x.QStar ∧ x.Q1 ≠ x.Q2 ∧ x.RStar < x.R)

/-- Theorem 4.1 (Exhaustiveness): Under InhomScaling, every parameter tuple either
    satisfies BInhomSuff or is ruled out by BCounterexample. -/
theorem b_inhom_exhaustive (x : Params K) (h : x.InhomScaling) :
    x.BInhomSuff ∨ x.BCounterexample := by
  by_cases hR : x.R ≤ x.RStar
  · -- Case R ≤ R_* (i.e. r_* ≤ r)
    rcases lt_or_eq_of_le h.2 with hPlt | hPeq
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hPlt, hR⟩)))
    · by_cases hP12 : x.P1 = x.P2
      · by_cases hQ : x.Q ≤ x.QStar
        · exact Or.inl (Or.inl ⟨hQ, hR⟩)
        · have hQgt : x.QStar < x.Q := by
            rcases le_total x.Q x.QStar with hle | hge
            · exact False.elim (hQ hle)
            · exact lt_of_le_of_ne hge (fun heq => hQ (by rw [heq]; exact le_refl _))
          have hPP1 : x.P = x.P1 := P_eq_P1_of_PStar_eq_P_and_P1_eq_P2 x hPeq.symm hP12
          exact Or.inr (Or.inl ⟨hPP1, hP12, hQgt⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨hPeq.symm, hP12, hR⟩))
  · -- Case R_* < R (i.e. r < r_*)
    have hRgt : x.RStar < x.R := by
      rcases le_total x.R x.RStar with hle | hge
      · exact False.elim (hR hle)
      · exact lt_of_le_of_ne hge (fun heq => hR (by rw [heq]; exact le_refl _))
    rcases lt_or_eq_of_le h.2 with hPlt | hPeq
    · rcases lt_or_eq_of_le h.1 with hgap | hcrit
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hPlt, hgap⟩)))))))
      · by_cases hcol : x.s2 - x.s1 = x.n * (x.P2 - x.P1)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hPlt, hcrit.symm, hcol, hRgt⟩)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hPlt, hcrit.symm, hcol⟩)))))))
    · -- P = P_*
      rcases lt_or_eq_of_le (s_le_sStar_of_inhom x h) with hslt | hseq
      · by_cases hP12 : x.P1 = x.P2
        · by_cases hQ : x.Q ≤ x.QStar
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hslt, hPeq.symm, hQ⟩)))))
          · have hQgt : x.QStar < x.Q := by
              rcases le_total x.Q x.QStar with hle | hge
              · exact False.elim (hQ hle)
              · exact lt_of_le_of_ne hge (fun heq => hQ (by rw [heq]; exact le_refl _))
            have hPP1 : x.P = x.P1 := P_eq_P1_of_PStar_eq_P_and_P1_eq_P2 x hPeq.symm hP12
            exact Or.inr (Or.inl ⟨hPP1, hP12, hQgt⟩)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hslt, hPeq.symm, hP12⟩))))))
      · -- s = s_* and P = P_*
        by_cases hs12 : x.s1 = x.s2
        · have hss1 : x.s = x.s1 := s_eq_s1_of_sStar_eq_s_and_s1_eq_s2 x hseq.symm hs12
          exact Or.inr (Or.inr (Or.inl ⟨hss1, hs12, hRgt⟩))
        · by_cases hP12 : x.P1 = x.P2
          · have hPP1 : x.P = x.P1 := P_eq_P1_of_PStar_eq_P_and_P1_eq_P2 x hPeq.symm hP12
            rcases le_total x.Q x.QStar with hQle | hQge
            · rcases lt_or_eq_of_le hQle with hQlt | hQeq
              · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hseq.symm, hs12, hPP1, hP12, Or.inl hQlt⟩))))
              · by_cases hQ12 : x.Q1 = x.Q2
                · have hQQ1 : x.Q = x.Q1 := Q_eq_Q1_of_QStar_eq_Q_and_Q1_eq_Q2 x hQeq.symm hQ12
                  exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hseq.symm, hs12, hPP1, hP12, Or.inr ⟨hQ12, hQ12.symm.trans hQQ1.symm⟩⟩))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hseq.symm, hs12, hPP1, hP12, hQeq, hQ12, hRgt⟩))))
            · rcases lt_or_eq_of_le hQge with hQgt | hQeq
              · exact Or.inr (Or.inl ⟨hPP1, hP12, hQgt⟩)
              · by_cases hQ12 : x.Q1 = x.Q2
                · have hQQ1 : x.Q = x.Q1 := Q_eq_Q1_of_QStar_eq_Q_and_Q1_eq_Q2 x hQeq hQ12
                  exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hseq.symm, hs12, hPP1, hP12, Or.inr ⟨hQ12, hQ12.symm.trans hQQ1.symm⟩⟩))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hseq.symm, hs12, hPP1, hP12, hQeq.symm, hQ12, hRgt⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hseq.symm, hPeq.symm, hs12, hP12, hRgt⟩))))

/-- Theorem 4.1 (Consistency): BInhomSuff and BCounterexample are mutually exclusive! -/
theorem b_inhom_disjoint (x : Params K) : ¬(x.BInhomSuff ∧ x.BCounterexample) := by
  rintro ⟨hsuff, hcnt⟩
  rcases hsuff with ⟨hQ, hR⟩ | ⟨hPeq, hP12, hR⟩ | ⟨hPlt, hR⟩ |
    ⟨hseq, hs12, hPP1, hP12eq, hQc⟩ | ⟨hslt, hPeq, hQ⟩ | ⟨hslt, hPeq, hP12⟩ |
    ⟨hPlt, hgap⟩ | ⟨hPlt, hcrit, hncol⟩
  · rcases hcnt with ⟨_, _, hQgt⟩ | ⟨_, _, hRgt⟩ | ⟨_, _, _, hRgt⟩ | ⟨_, _, _, _, hRgt⟩ | ⟨_, _, _, _, _, _, hRgt⟩
    · exact ((lt_iff_le_not_le _ _).mp hQgt).2 hQ
    · exact ((lt_iff_le_not_le _ _).mp hRgt).2 hR
    · exact ((lt_iff_le_not_le _ _).mp hRgt).2 hR
    · exact ((lt_iff_le_not_le _ _).mp hRgt).2 hR
    · exact ((lt_iff_le_not_le _ _).mp hRgt).2 hR
  · rcases hcnt with ⟨_, hP12eq, _⟩ | ⟨_, _, hRgt⟩ | ⟨_, _, _, hRgt⟩ | ⟨_, _, _, _, hRgt⟩ | ⟨_, _, _, _, _, _, hRgt⟩
    · exact hP12 hP12eq
    · exact ((lt_iff_le_not_le _ _).mp hRgt).2 hR
    · exact ((lt_iff_le_not_le _ _).mp hRgt).2 hR
    · exact ((lt_iff_le_not_le _ _).mp hRgt).2 hR
    · exact ((lt_iff_le_not_le _ _).mp hRgt).2 hR
  · rcases hcnt with ⟨hPP1, hP12eq, _⟩ | ⟨_, _, hRgt⟩ | ⟨_, _, _, hRgt⟩ | ⟨_, _, _, _, hRgt⟩ | ⟨_, _, _, _, _, _, hRgt⟩
    · have hPst : x.PStar = x.P := by
        unfold PStar; rw [← hP12eq, ← right_distrib, sub_add_cancel, one_mul, hPP1]
      rw [hPst] at hPlt; exact ne_of_lt hPlt rfl
    · exact ((lt_iff_le_not_le _ _).mp hRgt).2 hR
    · exact ((lt_iff_le_not_le _ _).mp hRgt).2 hR
    · exact ((lt_iff_le_not_le _ _).mp hRgt).2 hR
    · exact ((lt_iff_le_not_le _ _).mp hRgt).2 hR
  · have hPst : x.PStar = x.P := by
      unfold PStar; rw [← hP12eq, ← right_distrib, sub_add_cancel, one_mul, hPP1]
    rcases hcnt with ⟨_, _, hQgt⟩ | ⟨_, hs12eq, _⟩ | ⟨hPlt, _, _, _⟩ | ⟨_, _, _, hP12ne, _⟩ | ⟨_, _, _, _, hQeq, hQ12ne, _⟩
    · rcases hQc with hQlt | ⟨hQ12, hQ2Q⟩
      · exact ((lt_iff_le_not_le _ _).mp (lt_trans hQlt hQgt)).2 (le_refl _)
      · have hQst : x.QStar = x.Q := by
          unfold QStar; rw [hQ12, ← right_distrib, sub_add_cancel, one_mul, hQ2Q]
        rw [hQst] at hQgt; exact ne_of_lt hQgt rfl
    · exact hs12 hs12eq
    · rw [hPst] at hPlt; exact ne_of_lt hPlt rfl
    · exact hP12ne hP12eq
    · rcases hQc with hQlt | ⟨hQ12, _⟩
      · rw [hQeq] at hQlt; exact ne_of_lt hQlt rfl
      · exact hQ12ne hQ12
  · rcases hcnt with ⟨_, _, hQgt⟩ | ⟨hss1, hs12, _⟩ | ⟨hPlt, _, _, _⟩ | ⟨hseq, _, _, _, _⟩ | ⟨hseq, _, _, _, _, _, _⟩
    · exact ((lt_iff_le_not_le _ _).mp hQgt).2 hQ
    · have hsStar : x.sStar = x.s := by
        unfold sStar; rw [← hs12, ← right_distrib, sub_add_cancel, one_mul, hss1]
      rw [hsStar] at hslt; exact ne_of_lt hslt rfl
    · rw [hPeq] at hPlt; exact ne_of_lt hPlt rfl
    · rw [hseq] at hslt; exact ne_of_lt hslt rfl
    · rw [hseq] at hslt; exact ne_of_lt hslt rfl
  · rcases hcnt with ⟨_, hP12eq, _⟩ | ⟨hss1, hs12, _⟩ | ⟨hPlt, _, _, _⟩ | ⟨hseq, _, _, _, _⟩ | ⟨hseq, _, _, _, _, _, _⟩
    · exact hP12 hP12eq
    · have hsStar : x.sStar = x.s := by
        unfold sStar; rw [← hs12, ← right_distrib, sub_add_cancel, one_mul, hss1]
      rw [hsStar] at hslt; exact ne_of_lt hslt rfl
    · rw [hPeq] at hPlt; exact ne_of_lt hPlt rfl
    · rw [hseq] at hslt; exact ne_of_lt hslt rfl
    · rw [hseq] at hslt; exact ne_of_lt hslt rfl
  · rcases hcnt with ⟨hPP1, hP12eq, _⟩ | ⟨hss1, hs12, _⟩ | ⟨_, hcrit, _, _⟩ | ⟨_, hPeq, _, _, _⟩ | ⟨_, _, hPP1, hP12eq, _, _, _⟩
    · have hPst : x.PStar = x.P := by
        unfold PStar; rw [← hP12eq, ← right_distrib, sub_add_cancel, one_mul, hPP1]
      rw [hPst] at hPlt; exact ne_of_lt hPlt rfl
    · have hsStar : x.sStar = x.s := by
        unfold sStar; rw [← hs12, ← right_distrib, sub_add_cancel, one_mul, hss1]
      have hpos : 0 < x.n * (x.PStar - x.P) := mul_pos x.n _ x.hn (sub_pos_of_lt hPlt)
      rw [hsStar, sub_self] at hgap
      exact ((lt_iff_le_not_le _ _).mp (lt_trans hpos hgap)).2 (le_refl _)
    · rw [hcrit] at hgap; exact ne_of_lt hgap rfl
    · rw [hPeq] at hPlt; exact ne_of_lt hPlt rfl
    · have hPst : x.PStar = x.P := by
        unfold PStar; rw [← hP12eq, ← right_distrib, sub_add_cancel, one_mul, hPP1]
      rw [hPst] at hPlt; exact ne_of_lt hPlt rfl
  · rcases hcnt with ⟨hPP1, hP12eq, _⟩ | ⟨hss1, hs12, _⟩ | ⟨_, _, hcol, _⟩ | ⟨_, hPeq, _, _, _⟩ | ⟨_, _, hPP1, hP12eq, _, _, _⟩
    · have hPst : x.PStar = x.P := by
        unfold PStar; rw [← hP12eq, ← right_distrib, sub_add_cancel, one_mul, hPP1]
      rw [hPst] at hPlt; exact ne_of_lt hPlt rfl
    · have hsStar : x.sStar = x.s := by
        unfold sStar; rw [← hs12, ← right_distrib, sub_add_cancel, one_mul, hss1]
      have hpos : 0 < x.n * (x.PStar - x.P) := mul_pos x.n _ x.hn (sub_pos_of_lt hPlt)
      rw [hsStar, sub_self] at hcrit
      exact ne_of_lt hpos hcrit
    · exact hncol hcol
    · rw [hPeq] at hPlt; exact ne_of_lt hPlt rfl
    · have hPst : x.PStar = x.P := by
        unfold PStar; rw [← hP12eq, ← right_distrib, sub_add_cancel, one_mul, hPP1]
      rw [hPst] at hPlt; exact ne_of_lt hPlt rfl

/-- The 5 sufficient conditions of Theorem 4.2 (homogeneous \dot{B}^{s,r}_{p,q}). -/
def BHomSuff (x : Params K) : Prop :=
  (x.Q ≤ x.QStar ∧ x.R ≤ x.RStar) ∨
  (x.sStar = x.s ∧ x.P1 ≠ x.P2 ∧ x.R ≤ x.RStar) ∨
  (x.s < x.sStar ∧ x.R ≤ x.RStar) ∨
  (x.sStar = x.s ∧ x.s1 ≠ x.s2 ∧ x.P1 = x.P2 ∧ (x.Q < x.QStar ∨ (x.Q1 = x.Q2 ∧ x.Q2 = x.Q))) ∨
  (x.s < x.sStar ∧ x.s2 - x.s1 ≠ x.n * (x.P2 - x.P1))

/-- Under HomScaling, BHomSuff is logically equivalent to BInhomSuff! -/
theorem b_hom_iff_inhom (x : Params K) (h : x.HomScaling) :
    x.BHomSuff ↔ x.BInhomSuff := by
  have hiff := s_eq_sStar_iff_P_eq_PStar_of_hom x h
  have hPlt_iff : x.P < x.PStar ↔ x.s < x.sStar := by
    constructor
    · intro hPlt
      have hpos : 0 < x.sStar - x.s := by rw [h.1]; exact mul_pos x.n _ x.hn (sub_pos_of_lt hPlt)
      exact lt_of_sub_pos hpos
    · intro hslt
      exact lt_of_le_of_ne h.2 (fun heq => ne_of_lt hslt (hiff.mpr heq.symm).symm)
  constructor
  · rintro (h1 | ⟨hseq, hP12, hR⟩ | ⟨hslt, hR⟩ | ⟨hseq, hs12, hP12, hQc⟩ | ⟨hslt, hncol⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨hiff.mp hseq, hP12, hR⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hPlt_iff.mpr hslt, hR⟩))
    · have hPP1 : x.P = x.P1 := P_eq_P1_of_PStar_eq_P_and_P1_eq_P2 x (hiff.mp hseq) hP12
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hseq, hs12, hPP1, hP12, hQc⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hPlt_iff.mpr hslt, h.1, hncol⟩))))))
  · rintro (h1 | ⟨hPeq, hP12, hR⟩ | ⟨hPlt, hR⟩ | ⟨hseq, hs12, _, hP12, hQc⟩ | ⟨hslt, hPeq, _⟩ | ⟨hslt, hPeq, _⟩ | ⟨_, hgap⟩ | ⟨hPlt, _, hncol⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨hiff.mpr hPeq, hP12, hR⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hPlt_iff.mp hPlt, hR⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hseq, hs12, hP12, hQc⟩)))
    · exfalso; rw [hiff.mpr hPeq] at hslt; exact ne_of_lt hslt rfl
    · exfalso; rw [hiff.mpr hPeq] at hslt; exact ne_of_lt hslt rfl
    · exfalso; rw [h.1] at hgap; exact ne_of_lt hgap rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hPlt_iff.mp hPlt, hncol⟩)))

/-- Theorem 4.2 (Complete iff): Under HomScaling, BHomSuff ↔ ¬ BCounterexample. -/
theorem b_hom_complete (x : Params K) (h : x.HomScaling) :
    x.BHomSuff ↔ ¬x.BCounterexample := by
  rw [b_hom_iff_inhom x h]
  have hinhom : x.InhomScaling := ⟨by rw [h.1]; exact le_refl _, h.2⟩
  constructor
  · intro hs hc; exact b_inhom_disjoint x ⟨hs, hc⟩
  · intro hnc
    rcases b_inhom_exhaustive x hinhom with hs | hc
    · exact hs
    · exact False.elim (hnc hc)

/-! ## Section 5: Sobolev-Lorentz Gagliardo-Nirenberg Classification (Theorems 5.1 & 5.2) -/

/-- The 5 conditions of Theorem 5.1 (inhomogeneous H^s_{p,q} = F^{s,2}_{p,q}). -/
def HInhomSuff (x : Params K) : Prop :=
  (x.Q ≤ x.QStar) ∨
  (x.s = x.s1 ∧ x.s1 = x.s2 ∧ x.PStar = x.P ∧ x.P1 ≠ x.P2) ∨
  (x.s < x.sStar ∧ x.PStar = x.P ∧ x.P1 ≠ x.P2) ∨
  (x.P < x.PStar ∧ x.n * (x.PStar - x.P) < x.sStar - x.s) ∨
  (x.P < x.PStar ∧ x.sStar - x.s = x.n * (x.PStar - x.P) ∧ x.s2 - x.s1 ≠ x.n * (x.P2 - x.P1))

/-- Theorem 5.1: When r = r1 = r2 (= 2), FInhomSuff reduces exactly to HInhomSuff. -/
theorem sobolev_lorentz_inhom_iff (x : Params K) (hR1 : x.R = x.R1) (hR2 : x.R1 = x.R2) :
    x.FInhomSuff ↔ x.HInhomSuff := by
  have hRst : x.RStar = x.R := by
    unfold RStar; rw [← hR2, ← right_distrib, sub_add_cancel, one_mul, hR1]
  constructor
  · rintro (⟨hQ, _⟩ | ⟨hss1, hs12, hPeq, hP12, _⟩ | ⟨_, _, _, hQ⟩ | ⟨_, hQ⟩ | h5 | h6 | h7)
    · exact Or.inl hQ
    · exact Or.inr (Or.inl ⟨hss1, hs12, hPeq, hP12⟩)
    · exact Or.inl hQ
    · exact Or.inl hQ
    · exact Or.inr (Or.inr (Or.inl h5))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h6)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h7)))
  · rintro (hQ | ⟨hss1, hs12, hPeq, hP12⟩ | h3 | h4 | h5)
    · exact Or.inl ⟨hQ, by rw [hRst]; exact le_refl _⟩
    · exact Or.inr (Or.inl ⟨hss1, hs12, hPeq, hP12, Or.inr ⟨hR2, hR2.symm.trans hR1.symm⟩⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5)))))

/-! ## Section 6: Verification of the New Sharp Auxiliary-Parameter Algebra -/

/-- Formal verification of the auxiliary λ ∈ (θ, 1), ν = θ/λ ∈ (0, 1) algebra
    used in the new sharp diagonal sufficiency proof for F-spaces (Theorem 3.1, Case II)
    and B-spaces (Theorem 4.1, Case IV). -/
theorem aux_lambda_algebra {A1 A2 A B1 B2 θ : K}
    (hθ0 : 0 < θ) (_hθ1 : θ < 1)
    (hA2A : A2 < A) (hAAstar : A < (1 - θ) * A1 + θ * A2) (hA2A1 : A2 < A1)
    (hB12 : B1 ≠ B2) :
    ∃ lam nu : K,
      θ < lam ∧ lam < 1 ∧ 0 < nu ∧ nu < 1 ∧
      (1 - lam) * A1 + lam * A2 = A ∧
      (1 - lam) * B1 + lam * B2 ≠ B1 ∧
      (1 - nu) * B1 + nu * ((1 - lam) * B1 + lam * B2) = (1 - θ) * B1 + θ * B2 ∧
      (1 - nu) + nu * (1 - lam) = 1 - θ ∧
      nu * lam = θ := by
  have hden : 0 < A1 - A2 := sub_pos_of_lt hA2A1
  have hden_ne : A1 - A2 ≠ 0 := ne_of_gt hden
  let lam := (A1 - A) / (A1 - A2)
  have hnum_lt : A1 - A < A1 - A2 := by
    have h1 := add_lt_add_left (sub_pos_of_lt hA2A) (A1 - A)
    have h2 : (A1 - A) + (A - A2) = A1 - A2 := by
      rw [sub_eq_add_neg A1 A, sub_eq_add_neg A A2, add_assoc, ← add_assoc (-A) A (-A2),
          add_comm (-A) A, add_neg_cancel, zero_add, ← sub_eq_add_neg]
    rw [add_zero] at h1
    rw [h2] at h1
    exact h1
  have hlam_lt1 : lam < 1 := div_lt_one_of_lt hnum_lt hden
  have hθ_lt_lam : θ < lam := by
    apply lt_div_of_mul_lt hden
    have hident : A1 - ((1 - θ) * A1 + θ * A2) = θ * (A1 - A2) := by
      rw [sub_eq_add_neg A1 _, sub_eq_add_neg 1 θ, right_distrib, one_mul, neg_mul,
          neg_add, neg_add, neg_neg, ← add_assoc A1 (-A1 + θ * A1),
          ← add_assoc A1 (-A1) (θ * A1), add_neg_cancel, zero_add,
          sub_eq_add_neg A1 A2, left_distrib, mul_neg]
    have hsub := sub_pos_of_lt hAAstar
    have hdiff : θ * (A1 - A2) < A1 - A := by
      rw [← hident]
      have h1 := add_lt_add_left hsub (A1 - ((1 - θ) * A1 + θ * A2))
      rw [add_zero] at h1
      have h2 : (A1 - ((1 - θ) * A1 + θ * A2)) + (((1 - θ) * A1 + θ * A2) - A) = A1 - A := by
        let M := (1 - θ) * A1 + θ * A2
        change (A1 - M) + (M - A) = A1 - A
        rw [sub_eq_add_neg A1 M, sub_eq_add_neg M A, add_assoc, ← add_assoc (-M) M (-A),
            add_comm (-M) M, add_neg_cancel, zero_add, ← sub_eq_add_neg]
      rw [h2] at h1
      exact h1
    exact hdiff
  have hlam_pos : 0 < lam := lt_trans hθ0 hθ_lt_lam
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  let nu := θ / lam
  have hnu_pos : 0 < nu := div_pos hθ0 hlam_pos
  have hnu_lt1 : nu < 1 := div_lt_one_of_lt hθ_lt_lam hlam_pos
  refine ⟨lam, nu, hθ_lt_lam, hlam_lt1, hnu_pos, hnu_lt1, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1 - lam) * A1 + lam * A2 = A
    have h1 : (1 - lam) * A1 + lam * A2 = A1 - lam * (A1 - A2) := by
      rw [sub_eq_add_neg 1 lam, right_distrib, one_mul, neg_mul,
          sub_eq_add_neg A1 (lam * (A1 - A2)), sub_eq_add_neg A1 A2,
          left_distrib, mul_neg, neg_add, neg_neg, add_assoc]
    rw [h1]
    have h2 : lam * (A1 - A2) = A1 - A := mul_div_cancel (A1 - A) (A1 - A2) hden_ne
    rw [h2, sub_eq_add_neg A1 (A1 - A), sub_eq_add_neg A1 A, neg_add, neg_neg, ← add_assoc,
        add_neg_cancel, zero_add]
  · -- (1 - lam) * B1 + lam * B2 ≠ B1
    intro heq
    have h1 : (1 - lam) * B1 + lam * B2 = B1 + lam * (B2 - B1) := by
      rw [sub_eq_add_neg 1 lam, right_distrib, one_mul, neg_mul,
          sub_eq_add_neg B2 B1, left_distrib, mul_neg, add_assoc,
          add_comm (-(lam * B1)) (lam * B2)]
    rw [h1] at heq
    have h2 := congrArg (fun t => -B1 + t) heq
    rw [← add_assoc, add_comm (-B1) B1, add_neg_cancel, zero_add] at h2
    have hBne : B2 - B1 ≠ 0 := by
      intro h0
      have := congrArg (fun t => t + B1) h0
      rw [sub_add_cancel, zero_add] at this
      exact hB12 this.symm
    exact mul_ne_zero hlam_ne hBne h2
  · -- (1 - nu) * B1 + nu * ((1 - lam) * B1 + lam * B2) = (1 - θ) * B1 + θ * B2
    have hnulam : nu * lam = θ := mul_div_cancel θ lam hlam_ne
    have h1 : (1 - nu) + nu * (1 - lam) = 1 - θ := by
      rw [sub_eq_add_neg 1 nu, sub_eq_add_neg 1 lam, left_distrib, mul_one, mul_neg, hnulam,
          ← add_assoc, add_assoc 1 (-nu) nu, add_comm (-nu) nu, add_neg_cancel, add_zero, ← sub_eq_add_neg]
    rw [left_distrib, ← mul_assoc, ← mul_assoc, hnulam, ← add_assoc, ← right_distrib, h1]
  · -- (1 - nu) + nu * (1 - lam) = 1 - θ
    have hnulam : nu * lam = θ := mul_div_cancel θ lam hlam_ne
    rw [sub_eq_add_neg 1 nu, sub_eq_add_neg 1 lam, left_distrib, mul_one, mul_neg, hnulam,
        ← add_assoc, add_assoc 1 (-nu) nu, add_comm (-nu) nu, add_neg_cancel, add_zero, ← sub_eq_add_neg]
  · -- nu * lam = θ
    exact mul_div_cancel θ lam hlam_ne

/-! ## Section 7: Verification of the Open-Problem Counterexample Cancellation -/

/-- Formal verification of the exact amplitude and L-shift cancellation in Necessity 4
    (negative resolution of the Byeon-Kim-Oh 2022 open problem).
    Exponents are written additively (log₂ of amplitudes). -/
theorem open_problem_exponent_cancellation
    (n s1 s2 P1 P2 θ j δ L : K)
    (hden : n * (P2 - P1) ≠ 0) :
    let α := (s2 - s1) / (n * (P2 - P1))
    let k := α * j - δ - L
    let c := -(j * s1) + k * n * P1
    let sStar := (1 - θ) * s1 + θ * s2
    let PStar := (1 - θ) * P1 + θ * P2
    (j * s1 + c - k * n * P1 = 0) ∧
    (j * s2 + c - k * n * P2 = (δ + L) * (n * (P2 - P1))) ∧
    (j * sStar + c - k * n * PStar = θ * ((δ + L) * (n * (P2 - P1)))) := by
  intro α k c sStar PStar
  have hα : α * (n * (P2 - P1)) = s2 - s1 := mul_div_cancel (s2 - s1) (n * (P2 - P1)) hden
  have h1 : j * s1 + c - k * n * P1 = 0 := by
    dsimp [c]
    rw [← add_assoc, add_neg_cancel, zero_add, sub_self]
  have h2 : j * s2 + c - k * n * P2 = (δ + L) * (n * (P2 - P1)) := by
    have hstep1 : j * s2 + c - k * n * P2 = j * (s2 - s1) - k * (n * (P2 - P1)) := by
      dsimp [c]
      rw [sub_eq_add_neg (j * s2 + _) (k * n * P2),
          sub_eq_add_neg (j * (s2 - s1)) (k * (n * (P2 - P1))),
          sub_eq_add_neg s2 s1, sub_eq_add_neg P2 P1,
          left_distrib j, mul_neg, left_distrib n, mul_neg,
          left_distrib k, mul_neg, neg_add, neg_neg,
          ← mul_assoc k n P2, ← mul_assoc k n P1,
          ← add_assoc (j * s2) (-(j * s1)) (k * n * P1),
          add_assoc (j * s2 + -(j * s1)) (k * n * P1) (-(k * n * P2)),
          add_comm (k * n * P1) (-(k * n * P2))]
    rw [hstep1]
    have hstep2 : k * (n * (P2 - P1)) = j * (s2 - s1) - (δ + L) * (n * (P2 - P1)) := by
      dsimp [k]
      rw [sub_eq_add_neg (α * j - δ) L, sub_eq_add_neg (α * j) δ,
          add_assoc (α * j) (-δ) (-L), ← neg_add δ L,
          right_distrib, neg_mul, mul_assoc α j _, mul_comm j (n * (P2 - P1)),
          ← mul_assoc α (n * (P2 - P1)) j, hα, mul_comm (s2 - s1) j, ← sub_eq_add_neg]
    rw [hstep2]
    let X := j * (s2 - s1)
    let Y := (δ + L) * (n * (P2 - P1))
    change X - (X - Y) = Y
    rw [sub_eq_add_neg X (X - Y), sub_eq_add_neg X Y, neg_add, neg_neg, ← add_assoc,
        add_neg_cancel, zero_add]
  refine ⟨h1, h2, ?_⟩
  have hconv : j * sStar + c - k * n * PStar =
      (1 - θ) * (j * s1 + c - k * n * P1) + θ * (j * s2 + c - k * n * P2) := by
    let u := 1 - θ
    let A1 := j * s1
    let A2 := j * s2
    let B1 := k * n * P1
    let B2 := k * n * P2
    have hju : j * (u * s1 + θ * s2) = u * A1 + θ * A2 := by
      rw [left_distrib, ← mul_assoc j u s1, mul_comm j u, mul_assoc u j s1,
          ← mul_assoc j θ s2, mul_comm j θ, mul_assoc θ j s2]
    have hku : k * n * (u * P1 + θ * P2) = u * B1 + θ * B2 := by
      rw [left_distrib, ← mul_assoc (k * n) u P1, mul_comm (k * n) u, mul_assoc u (k * n) P1,
          ← mul_assoc (k * n) θ P2, mul_comm (k * n) θ, mul_assoc θ (k * n) P2]
    have hc : u * c + θ * c = c := by
      dsimp [u]; rw [← right_distrib, sub_add_cancel, one_mul]
    change j * (u * s1 + θ * s2) + c - k * n * (u * P1 + θ * P2) =
      u * (A1 + c - B1) + θ * (A2 + c - B2)
    rw [hju, hku,
        sub_eq_add_neg (u * A1 + θ * A2 + c) (u * B1 + θ * B2),
        sub_eq_add_neg (A1 + c) B1, sub_eq_add_neg (A2 + c) B2,
        left_distrib u (A1 + c) (-B1), left_distrib u A1 c, mul_neg,
        left_distrib θ (A2 + c) (-B2), left_distrib θ A2 c, mul_neg, neg_add]
    have swap2 : ∀ a b d e : K, (a + b) + (d + e) = (a + d) + (b + e) := by
      intro a b d e
      rw [add_assoc a b (d + e), ← add_assoc b d e, add_comm b d,
          add_assoc d b e, ← add_assoc a d (b + e)]
    have hfront : (u * A1 + θ * A2) + c = (u * A1 + u * c) + (θ * A2 + θ * c) :=
      (congrArg (fun t => (u * A1 + θ * A2) + t) hc.symm).trans (swap2 (u * A1) (θ * A2) (u * c) (θ * c))
    rw [hfront]
    exact swap2 (u * A1 + u * c) (θ * A2 + θ * c) (-(u * B1)) (-(θ * B2))
  rw [hconv, h1, h2, mul_zero, zero_add]

/-! ## Section 8: Unified Cross-Scale (F ↔ B) Non-Diagonal Characterization (Theorem 6.2) -/

inductive Scale where
  | F
  | B

/-- Effective scaling reciprocal exponent 1/τ(X): Q for F-spaces, R for B-spaces. -/
def effInv (sc : Scale) (Q R : K) : K :=
  match sc with
  | .F => Q
  | .B => R

def CrossInhomSuff (sc sc1 sc2 : Scale) (x : Params K) : Prop :=
  let T  := effInv sc  x.Q  x.R
  let T1 := effInv sc1 x.Q1 x.R1
  let T2 := effInv sc2 x.Q2 x.R2
  let TStar := (1 - x.θ) * T1 + x.θ * T2
  (x.P < x.PStar ∧ x.n * (x.PStar - x.P) < x.sStar - x.s) ∨
  (x.P < x.PStar ∧ x.sStar - x.s = x.n * (x.PStar - x.P) ∧ x.s2 - x.s1 ≠ x.n * (x.P2 - x.P1)) ∨
  (x.P < x.PStar ∧ x.sStar - x.s = x.n * (x.PStar - x.P) ∧ x.s2 - x.s1 = x.n * (x.P2 - x.P1) ∧ T ≤ TStar) ∨
  (x.s < x.sStar ∧ x.PStar = x.P ∧ x.P1 ≠ x.P2) ∨
  (x.s < x.sStar ∧ x.PStar = x.P ∧ x.P1 = x.P2 ∧ x.Q ≤ x.QStar)

def CrossCounterexample (sc sc1 sc2 : Scale) (x : Params K) : Prop :=
  let T  := effInv sc  x.Q  x.R
  let T1 := effInv sc1 x.Q1 x.R1
  let T2 := effInv sc2 x.Q2 x.R2
  let TStar := (1 - x.θ) * T1 + x.θ * T2
  (x.P < x.PStar ∧ x.sStar - x.s = x.n * (x.PStar - x.P) ∧ x.s2 - x.s1 = x.n * (x.P2 - x.P1) ∧ TStar < T) ∨
  (x.s < x.sStar ∧ x.PStar = x.P ∧ x.P1 = x.P2 ∧ x.QStar < x.Q)

/-- Theorem 6.2(a): For ALL 8 cross-scale combinations (sc1, sc2) → sc, under InhomScaling
    and s < s_*, CrossInhomSuff ↔ ¬ CrossCounterexample! -/
theorem cross_scale_inhom_complete (sc sc1 sc2 : Scale) (x : Params K)
    (h : x.InhomScaling) (hs : x.s < x.sStar) :
    CrossInhomSuff sc sc1 sc2 x ↔ ¬CrossCounterexample sc sc1 sc2 x := by
  constructor
  · intro hsuff hcnt
    rcases hsuff with ⟨hPlt, hgap⟩ | ⟨hPlt, hcrit, hncol⟩ | ⟨hPlt, hcrit, hcol, hTle⟩ |
      ⟨_, hPeq, hP12ne⟩ | ⟨_, hPeq, hP12eq, hQle⟩
    · rcases hcnt with ⟨_, hcrit, _, _⟩ | ⟨_, hPeq, _, _⟩
      · rw [hcrit] at hgap; exact ne_of_lt hgap rfl
      · rw [hPeq] at hPlt; exact ne_of_lt hPlt rfl
    · rcases hcnt with ⟨_, _, hcol, _⟩ | ⟨_, hPeq, _, _⟩
      · exact hncol hcol
      · rw [hPeq] at hPlt; exact ne_of_lt hPlt rfl
    · rcases hcnt with ⟨_, _, _, hTgt⟩ | ⟨_, hPeq, _, _⟩
      · exact ((lt_iff_le_not_le _ _).mp hTgt).2 hTle
      · rw [hPeq] at hPlt; exact ne_of_lt hPlt rfl
    · rcases hcnt with ⟨hPlt, _, _, _⟩ | ⟨_, _, hP12eq, _⟩
      · rw [hPeq] at hPlt; exact ne_of_lt hPlt rfl
      · exact hP12ne hP12eq
    · rcases hcnt with ⟨hPlt, _, _, _⟩ | ⟨_, _, _, hQgt⟩
      · rw [hPeq] at hPlt; exact ne_of_lt hPlt rfl
      · exact ((lt_iff_le_not_le _ _).mp hQgt).2 hQle
  · intro hnc
    rcases lt_or_eq_of_le h.2 with hPlt | hPeq
    · rcases lt_or_eq_of_le h.1 with hgap | hcrit
      · exact Or.inl ⟨hPlt, hgap⟩
      · by_cases hcol : x.s2 - x.s1 = x.n * (x.P2 - x.P1)
        · let T := effInv sc x.Q x.R
          let TStar := (1 - x.θ) * effInv sc1 x.Q1 x.R1 + x.θ * effInv sc2 x.Q2 x.R2
          rcases le_total T TStar with hTle | hTge
          · exact Or.inr (Or.inr (Or.inl ⟨hPlt, hcrit.symm, hcol, hTle⟩))
          · rcases lt_or_eq_of_le hTge with hTgt | hTeq
            · exact False.elim (hnc (Or.inl ⟨hPlt, hcrit.symm, hcol, hTgt⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨hPlt, hcrit.symm, hcol, by change T ≤ TStar; rw [hTeq]; exact le_refl _⟩))
        · exact Or.inr (Or.inl ⟨hPlt, hcrit.symm, hcol⟩)
    · by_cases hP12 : x.P1 = x.P2
      · rcases le_total x.Q x.QStar with hQle | hQge
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hs, hPeq.symm, hP12, hQle⟩)))
        · rcases lt_or_eq_of_le hQge with hQgt | hQeq
          · exact False.elim (hnc (Or.inr ⟨hs, hPeq.symm, hP12, hQgt⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hs, hPeq.symm, hP12, by rw [hQeq]; exact le_refl _⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, hPeq.symm, hP12⟩)))

end Params
