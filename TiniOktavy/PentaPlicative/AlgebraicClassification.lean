module

public import Mathlib
public import TiniOktavy.PentaPlicative.Basic
public import TiniOktavy.PentaPlicative.DistributiveStructure
public import TiniOktavy.PentaPlicative.MultiplicativeStructure
public import TiniOktavy.PentaPlicative.Operations

public section

namespace TiniOktavy.PentaPlicative

/-- Right distributivity of multiplication over Model A addition. -/
theorem not_right_distributive : ¬RightDistributive := by
  intro hRight
  have hLeft : LeftDistributive := fun a b c => by
    have hr := hRight b c a
    calc
      mul a (add b c) = mul (add b c) a := mul_comm _ _
      _ = add (mul b a) (mul c a) := hr
      _ = add (mul a b) (mul a c) := by rw [mul_comm b a, mul_comm c a]
  exact not_left_distributive hLeft

/-- The two distributive laws cannot hold simultaneously. -/
theorem not_both_distributive : ¬(LeftDistributive ∧ RightDistributive) := by
  intro h
  exact not_left_distributive h.1

end TiniOktavy.PentaPlicative
