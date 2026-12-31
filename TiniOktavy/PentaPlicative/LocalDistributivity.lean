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

end TiniOktavy.PentaPlicative
