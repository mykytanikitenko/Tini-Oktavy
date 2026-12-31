module

public import Mathlib
public import TiniOktavy.PentaPlicative.LocalDistributivity

public section

namespace TiniOktavy.PentaPlicative

/-!
# Characterization of Local Distributivity

Necessary and sufficient scalar conditions for local
left and right distributivity on three present elements.
-/

/-- Squared magnitudes of nonnegative real numbers are equal
if and only if the numbers themselves are equal. -/
theorem sq_eq_sq_iff_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : x ^ 2 = y ^ 2 ↔ x = y := by
  constructor
  · intro h
    nlinarith
  · intro h
    rw [h]

/-- A zero scalar multiplier makes the squared magnitudes
of all resulting products equal. -/
theorem zero_mul_sq_eq (x y z : ℝ) (hx : x = 0) : (x * y) ^ 2 = (x * z) ^ 2 := by
  rw [hx]
  norm_num

/-- A positive scalar multiplier preserves strict ordering
of squared magnitudes. -/
theorem positive_mul_sq_lt_iff (x y z : ℝ) (hx : 0 < x) :
    (x * y) ^ 2 < (x * z) ^ 2 ↔ y ^ 2 < z ^ 2 := by
  rw [mul_pow, mul_pow]
  constructor
  · intro h
    nlinarith [sq_nonneg (y - z)]
  · intro h
    have hsq : 0 < x ^ 2 := by positivity
    nlinarith

end TiniOktavy.PentaPlicative
