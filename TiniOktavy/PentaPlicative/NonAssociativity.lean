module

public import Mathlib
public import TiniOktavy.PentaPlicative.AlgebraicClassification
public import TiniOktavy.PentaPlicative.Basic
public import TiniOktavy.PentaPlicative.DistributiveStructure
public import TiniOktavy.PentaPlicative.Operations

public section

namespace TiniOktavy.PentaPlicative

/-!
# Penta-Plicative Algebra 1.3
## Non-Associativity

We demonstrate that Model A dominance addition
is not associative in general.

The example uses three elements with squared
magnitudes 2, 2 and 1.
-/

/-! ## Experiment 01: Test elements -/

/-- Element A: squared magnitude 2. -/
noncomputable def elementA : PentaNumber where
  label := 0
  value := Real.sqrt 2
  value_nonneg := Real.sqrt_nonneg 2

/-- Element B: squared magnitude 2. -/
noncomputable def elementB : PentaNumber where
  label := 1
  value := Real.sqrt 2
  value_nonneg := Real.sqrt_nonneg 2

/-- Element C: squared magnitude 1. -/
def elementC : PentaNumber where
  label := 2
  value := 1
  value_nonneg := by norm_num

/-! ## Magnitude verification -/

theorem elementA_magnitude : magnitudeSq elementA = 2 := by
  simp [magnitudeSq, elementA, Real.sq_sqrt]

theorem elementB_magnitude : magnitudeSq elementB = 2 := by
  simp [magnitudeSq, elementB, Real.sq_sqrt]

theorem elementC_magnitude : magnitudeSq elementC = 1 := by norm_num [magnitudeSq, elementC]

/-! ## Experiment 01: Left association -/

/--
A and B have equal squared magnitudes,
therefore their addition produces Z.
-/
theorem experiment01_left_inner : add (some elementA) (some elementB) = zero := by
  apply equal_magnitude_annihilation
  rw [elementA_magnitude, elementB_magnitude]

/--
After annihilation, adding C recovers C
because Z is neutral.
-/
theorem experiment01_left :
    add (add (some elementA) (some elementB)) (some elementC) = some elementC := by
  rw [experiment01_left_inner]
  exact zero_add (some elementC)

/-! ## Experiment 01: Right association -/

/--
B dominates C because its squared magnitude is greater.
-/
theorem experiment01_right_inner : add (some elementB) (some elementC) = some elementB := by
  unfold add
  rw [elementB_magnitude, elementC_magnitude]
  norm_num

/--
A and B have equal squared magnitudes,
so the right-associated expression is Z.
-/
theorem experiment01_right : add (some elementA) (add (some elementB) (some elementC)) = zero := by
  rw [experiment01_right_inner]
  exact
    equal_magnitude_annihilation elementA elementB (by rw [elementA_magnitude, elementB_magnitude])

/-! ## Non-associativity theorem -/

/--
Model A dominance addition is not associative.

The left-associated expression produces C,
while the right-associated expression produces Z.
-/
theorem add_nonassociative_example :
    add (add (some elementA) (some elementB)) (some elementC) ≠
      add (some elementA) (add (some elementB) (some elementC)) := by
  rw [experiment01_left, experiment01_right]
  intro h
  injection h

/-- Model A addition is not associative. -/
theorem nonassociativity_witness : ¬ModelAAddAssociative := by
  intro h
  have hEq :
    add (add (some elementA) (some elementB)) (some elementC) =
      add (some elementA) (add (some elementB) (some elementC)) :=
    h (some elementA) (some elementB) (some elementC)
  rw [experiment01_left, experiment01_right] at hEq
  cases hEq

end TiniOktavy.PentaPlicative
