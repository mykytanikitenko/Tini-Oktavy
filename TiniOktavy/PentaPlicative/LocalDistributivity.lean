module

public import Mathlib
public import TiniOktavy.PentaPlicative.Basic

public section

namespace TiniOktavy.PentaPlicative

/-!
# Local Distributivity in Penta-Plicative Model A

Local distributivity of multiplication over Model A addition.

The foundational definitions of `add` and `mul` remain unchanged.

The annihilation state is `none`.
A present element with scalar value zero remains distinct from `none`.
-/

/-- Local left distributivity. -/
def LeftLocalDistributive (a b c : PentaValue) : Prop :=
  mul a (add b c) = add (mul a b) (mul a c)

/-- Local right distributivity. -/
def RightLocalDistributive (a b c : PentaValue) : Prop :=
  mul (add a b) c = add (mul a c) (mul b c)

/-!
## Multiplication by annihilation
-/

/-- Annihilation on the left. -/
theorem mul_none_left (a : PentaValue) : mul none a = none := by rfl

/-- Annihilation on the right. -/
theorem mul_none_right (a : PentaValue) : mul a none = none := by cases a <;> rfl

/-!
## Left distributivity: annihilation cases
-/

/-- Left distributivity when the left factor is none. -/
theorem left_distributive_of_left_none (b c : PentaValue) : LeftLocalDistributive none b c := by
  simp [LeftLocalDistributive, mul, add]

/-- Left distributivity when the second operand is none. -/
theorem left_distributive_of_middle_none (a c : PentaValue) : LeftLocalDistributive a none c := by
  cases a <;> cases c <;> simp [LeftLocalDistributive, mul, add]

/-- Left distributivity when the third operand is none. -/
theorem left_distributive_of_right_none (a b : PentaValue) : LeftLocalDistributive a b none := by
  cases a <;> cases b <;> simp [LeftLocalDistributive, mul, add]

/-!
## Right distributivity: annihilation cases
-/

/-- Right distributivity when the first operand is none. -/
theorem right_distributive_of_left_none (b c : PentaValue) : RightLocalDistributive none b c := by
  simp [RightLocalDistributive, mul, add]

/-- Right distributivity when the second operand is none. -/
theorem right_distributive_of_middle_none (a c : PentaValue) : RightLocalDistributive a none c := by
  cases a <;> cases c <;> simp [RightLocalDistributive, mul, add]

/-- Right distributivity when the right factor is none. -/
theorem right_distributive_of_right_none (a b : PentaValue) : RightLocalDistributive a b none := by
  change mul (add a b) none = add (mul a none) (mul b none)
  rw [mul_none_right, mul_none_right, mul_none_right]
  rfl

/-!
## Scalar order lemmas
-/

private theorem sq_eq_sq_iff_eq (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ 2 = y ^ 2 ↔ x = y := by
  constructor
  · intro h
    nlinarith
  · intro h
    rw [h]

/-- Multiplication by a positive real number preserves strict order. -/
private theorem mul_lt_mul_iff_of_pos_left (x y z : ℝ) (hx : 0 < x) : x * y < x * z ↔ y < z := by
  constructor
  · intro h
    by_contra h'
    have hz : z ≤ y := le_of_not_gt h'
    have hle : x * z ≤ x * y := mul_le_mul_of_nonneg_left hz (le_of_lt hx)
    linarith
  · intro h
    exact mul_lt_mul_of_pos_left h hx

/-- Squared multiplication by a positive scalar preserves strict order. -/
private theorem mul_sq_lt_mul_sq_iff (x y z : ℝ) (hx : 0 < x) :
    (x * y) ^ 2 < (x * z) ^ 2 ↔ y ^ 2 < z ^ 2 := by
  rw [mul_pow, mul_pow]
  have hsq : 0 < x ^ 2 := by positivity
  exact mul_lt_mul_iff_of_pos_left (x ^ 2) (y ^ 2) (z ^ 2) hsq

/-!
## Addition of present elements with different values
-/

/-- Addition selects the first present element when its value is greater. -/
private theorem add_some_eq_left (a b : PentaNumber) (h : b.value < a.value) :
    add (some a) (some b) = some a := by
  have hsq : magnitudeSq b < magnitudeSq a := by
    unfold magnitudeSq
    nlinarith [a.value_nonneg, b.value_nonneg, h]
  simp only [add]
  have hcond : magnitudeSq a > magnitudeSq b := hsq
  simp only [ite_eq_left hcond]

/-- Addition selects the second present element when its value is greater. -/
private theorem add_some_eq_right (a b : PentaNumber) (h : a.value < b.value) :
    add (some a) (some b) = some b := by
  have hsq : magnitudeSq a < magnitudeSq b := by
    unfold magnitudeSq
    nlinarith [a.value_nonneg, b.value_nonneg, h]
  simp only [add]
  have hcond₁ : ¬magnitudeSq a > magnitudeSq b := by exact not_lt.mpr (le_of_lt hsq)
  have hcond₂ : magnitudeSq b > magnitudeSq a := hsq
  simp only [ite_eq_right hcond₁, ite_eq_left hcond₂]

end TiniOktavy.PentaPlicative
