/-
  Machine-checked algebraic verification of scaling, duality, and cancellation
  identities for:
    "Sharp Well-Posedness and Strong Ill-Posedness Dichotomy for the
     Incompressible Euler Equations in Critical Triebel--Lizorkin--Lorentz
     and Besov--Lorentz Spaces"

  Zero external dependencies (pure Lean 4.36.0, zero sorry, zero axioms).
-/

class OrderedField (F : Type) where
  add : F → F → F
  mul : F → F → F
  neg : F → F
  inv : F → F
  zero : F
  one : F
  lt : F → F → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_lt_one : lt zero one
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  add_lt_add_left : ∀ {a b} c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a

namespace OrderedField
variable {F : Type} [OrderedField F]

infixl:65 " + " => OrderedField.add
infixl:70 " * " => OrderedField.mul
prefix:75 "-" => OrderedField.neg
postfix:max "⁻¹" => OrderedField.inv
infix:50 " < " => OrderedField.lt

def sub (a b : F) : F := a + (-b)
def div (a b : F) : F := a * b⁻¹
infixl:65 " - " => sub
infixl:70 " / " => div

def two : F := (one : F) + one
def three : F := two + one

theorem zero_add (a : F) : zero + a = a := by
  rw [add_comm, add_zero]

theorem neg_add (a : F) : (-a) + a = zero := by
  rw [add_comm, add_neg]

theorem one_mul (a : F) : one * a = a := by
  rw [mul_comm, mul_one]

theorem right_distrib (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem sub_self (a : F) : a - a = zero := add_neg a

theorem add_sub_cancel (a b : F) : (a + b) - b = a := by
  unfold sub
  rw [add_assoc, add_neg, add_zero]

theorem sub_add_cancel (a b : F) : (a - b) + b = a := by
  unfold sub
  rw [add_assoc, neg_add, add_zero]

theorem neg_add_rev (a b : F) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = zero := by
    rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b),
        add_neg, add_zero, add_neg]
  have h2 := congrArg (fun x => (-(a + b)) + x) h
  rw [add_zero, ← add_assoc, neg_add, zero_add] at h2
  exact h2.symm

theorem neg_neg (a : F) : -(-a) = a := by
  have h := congrArg (fun x => x + a) (neg_add (-a))
  rw [zero_add, add_assoc, neg_add, add_zero] at h
  exact h

theorem mul_zero (a : F) : a * zero = zero := by
  have h : a * zero + a * zero = a * zero := by
    rw [← left_distrib, add_zero]
  have h2 := congrArg (fun x => x - a * zero) h
  rw [add_sub_cancel, sub_self] at h2
  exact h2

theorem zero_mul (a : F) : zero * a = zero := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : F) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = zero := by
    rw [← left_distrib, add_neg, mul_zero]
  have h2 := congrArg (fun x => (-(a * b)) + x) h
  rw [add_zero, ← add_assoc, neg_add, zero_add] at h2
  exact h2

theorem neg_mul (a b : F) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem ne_zero_of_pos {a : F} (h : zero < a) : a ≠ zero := by
  intro heq
  rw [heq] at h
  exact lt_irrefl zero h

theorem sub_pos_of_lt {a b : F} (h : a < b) : zero < b - a := by
  unfold sub
  have h1 := add_lt_add_left (-a) h
  rw [neg_add, add_comm (-a) b] at h1
  exact h1

theorem pos_of_neg_lt_zero {a : F} (h : a < zero) : zero < -a := by
  have h1 := add_lt_add_left (-a) h
  rw [neg_add, add_zero] at h1
  exact h1

theorem inv_pos {a : F} (h : zero < a) : zero < a⁻¹ := by
  have hne := ne_zero_of_pos h
  cases lt_trichotomy zero (a⁻¹) with
  | inl hpos => exact hpos
  | inr hrest =>
    cases hrest with
    | inl heq =>
      have h1 : a * a⁻¹ = zero := by rw [← heq, mul_zero]
      rw [mul_inv a hne] at h1
      exact absurd h1 (ne_zero_of_pos zero_lt_one)
    | inr hneg =>
      have hna : zero < -(a⁻¹) := pos_of_neg_lt_zero hneg
      have hprod : zero < a * (-(a⁻¹)) := mul_pos h hna
      rw [mul_neg, mul_inv a hne] at hprod
      have hcontra := add_lt_add_left one hprod
      rw [add_zero, add_neg] at hcontra
      exact absurd (lt_trans zero_lt_one hcontra) (lt_irrefl zero)

theorem div_mul_cancel (a b : F) (hb : b ≠ zero) : (a / b) * b = a := by
  unfold div
  rw [mul_assoc, mul_comm (b⁻¹) b, mul_inv b hb, mul_one]

theorem add_div (a b c : F) : (a + b) / c = a / c + b / c := by
  unfold div
  exact right_distrib a b (c⁻¹)

theorem sub_div (a b c : F) : (a - b) / c = a / c - b / c := by
  unfold sub div
  rw [right_distrib, neg_mul]

theorem div_self (a : F) (ha : a ≠ zero) : a / a = one := mul_inv a ha

/-!
  Theorem 1: Anisotropic duality exponents (Lemma 3.3, Section 3.2).
  For conjugate exponents 1/p + 1/p' = 1 with 1 < p < ∞:
    (a) Very-low frequency exponent: 3 - 2/p - 2/p' = 1 > 0.
    (b) Intermediate frequency exponent: 2 - 2/p - 1/p' = 1/p' > 0.
    (c) Anisotropic scaling collapse:
        (2 - 1/p') * (-α) + (1/p') * (+α) = -(2/p) * α,
        equivalently L₂² L₁^{1/p'} L₂^{-1/p'} = (L₁ L₂) (L₂/L₁)^{1/p} = ρ² e^{-(2/p)α}.
-/

theorem aniso_very_low_exponent (inv_p inv_p' : F) (hconj : inv_p + inv_p' = one) :
    three - two * inv_p - two * inv_p' = one := by
  have hsum : (two : F) * inv_p + (two : F) * inv_p' = (two : F) := by
    rw [← left_distrib, hconj, mul_one]
  unfold sub
  rw [add_assoc (three : F), ← neg_add_rev ((two : F) * inv_p) ((two : F) * inv_p'), hsum]
  change ((two : F) + (one : F)) + -(two : F) = (one : F)
  rw [add_comm (two : F) (one : F), add_assoc, add_neg, add_zero]

theorem aniso_intermediate_exponent (inv_p inv_p' : F) (hconj : inv_p + inv_p' = one) :
    two - two * inv_p - inv_p' = inv_p' := by
  have htwo_mul : (two : F) * inv_p' = inv_p' + inv_p' := by
    unfold two; rw [right_distrib, one_mul]
  have h1 : ((two : F) * inv_p + inv_p') + inv_p' = (two : F) := by
    rw [add_assoc, ← htwo_mul, ← left_distrib, hconj, mul_one]
  have h2 := congrArg (fun x => x + -((two : F) * inv_p + inv_p')) h1
  rw [add_comm ((two : F) * inv_p + inv_p') inv_p', add_assoc, add_neg, add_zero] at h2
  unfold sub
  rw [add_assoc (two : F), ← neg_add_rev ((two : F) * inv_p) inv_p']
  exact h2.symm

theorem aniso_alpha_exponent (inv_p inv_p' α : F) (hconj : inv_p + inv_p' = one) :
    (two - inv_p') * (-α) + inv_p' * α = -(two * inv_p) * α := by
  have htwo_mul : (two : F) * inv_p' = inv_p' + inv_p' := by
    unfold two; rw [right_distrib, one_mul]
  have hsum : (two : F) * inv_p + (inv_p' + inv_p') = (two : F) := by
    rw [← htwo_mul, ← left_distrib, hconj, mul_one]
  have hcoef : ((two : F) - inv_p') - inv_p' = (two : F) * inv_p := by
    have h2 := congrArg (fun x => x + -(inv_p' + inv_p')) hsum
    rw [add_assoc, add_neg, add_zero] at h2
    unfold sub
    rw [add_assoc (two : F), ← neg_add_rev inv_p' inv_p']
    exact h2.symm
  have hneg : -((two : F) - inv_p') + inv_p' = -((two : F) * inv_p) := by
    rw [← hcoef]
    unfold sub
    rw [neg_add_rev ((two : F) + -inv_p') (-inv_p'), neg_neg]
  rw [mul_neg, ← neg_mul, ← right_distrib, hneg]

/-!
  Theorem 2: Strong ill-posedness strain divergence exponent 1 - 1/τ > 0 for τ > 1.
-/
theorem strain_exponent_pos (τ : F) (hτ : one < τ) : zero < one - one / τ := by
  have hτ_pos : zero < τ := lt_trans zero_lt_one hτ
  have hτ_ne : τ ≠ zero := ne_zero_of_pos hτ_pos
  have hinv_pos : zero < τ⁻¹ := inv_pos hτ_pos
  have hsub : zero < τ - one := sub_pos_of_lt hτ
  have hmul : zero < (τ - one) * τ⁻¹ := mul_pos hsub hinv_pos
  have heq : (τ - one) * τ⁻¹ = one - one / τ := by
    change (τ - one) / τ = one - one / τ
    rw [sub_div, div_self τ hτ_ne]
  rw [heq] at hmul
  exact hmul

/-!
  Theorem 3: Bona--Smith critical cancellation (1 - θ) * s_c = 1 for s_c = n/p + 1, θ = (n/p)/s_c.
-/
theorem bona_smith_cancellation (np : F) (hpos : zero < np) :
    let sc := np + one
    let θ := np / sc
    (one - θ) * sc = one := by
  intro sc θ
  have hsc_pos : zero < sc := by
    have h1 := add_lt_add_left one hpos
    rw [add_zero, add_comm] at h1
    exact lt_trans zero_lt_one h1
  have hsc_ne : sc ≠ zero := ne_zero_of_pos hsc_pos
  unfold sub
  rw [right_distrib, one_mul, neg_mul]
  change sc + -( (np / sc) * sc ) = one
  rw [div_mul_cancel np sc hsc_ne]
  change (np + one) - np = one
  rw [add_comm np one, add_sub_cancel]

/-!
  Theorem 4: Supercritical Bona--Smith cancellation (1 - (n/p)/s) * s = 1 + δ for s = n/p + 1 + δ.
-/
theorem supercritical_cancellation (np δ : F) (hnp : zero < np) (hδ : zero < δ) :
    let s := np + one + δ
    (one - np / s) * s = one + δ := by
  intro s
  have h1 : zero < np + one := by
    have ha := add_lt_add_left one hnp
    rw [add_zero, add_comm] at ha
    exact lt_trans zero_lt_one ha
  have hs_pos : zero < s := by
    have hb := add_lt_add_left (np + one) hδ
    rw [add_zero] at hb
    exact lt_trans h1 hb
  have hs_ne : s ≠ zero := ne_zero_of_pos hs_pos
  unfold sub
  rw [right_distrib, one_mul, neg_mul]
  change s + -((np / s) * s) = one + δ
  rw [div_mul_cancel np s hs_ne]
  change (np + one + δ) - np = one + δ
  rw [add_assoc np one δ, add_comm np (one + δ), add_sub_cancel]

end OrderedField
