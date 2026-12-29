module

public import Mathlib
public import TiniOktavy.PentaPlicative.Basic
public import TiniOktavy.PentaPlicative.MultiplicativeStructure
public import TiniOktavy.PentaPlicative.Operations

public section

namespace TiniOktavy.PentaPlicative

/-! Basic observations -/

theorem zero_add_zero : add zero zero = zero := by rfl

theorem mul_annihilation (a : PentaValue) : mul a zero = zero := by cases a <;> rfl

theorem mul_zero_add (a : PentaValue) : mul a (add zero zero) = zero := by
  change mul a none = none
  exact mul_zero a

/-! Candidate distributivity -/

public abbrev LeftDistributive : Prop :=
  ∀ a b c : PentaValue, mul a (add b c) = add (mul a b) (mul a c)

public abbrev RightDistributive : Prop :=
  ∀ a b c : PentaValue, mul (add a b) c = add (mul a c) (mul b c)

/-! Equal magnitude annihilation -/

theorem equal_elements_annihilate (a : PentaNumber) : add (some a) (some a) = none := by
  apply equal_magnitude_annihilation
  rfl

theorem mul_present_ne_none (a b : PentaNumber) : mul (some a) (some b) ≠ none := by simp [mul]

/-! Failure of left distributivity -/

theorem not_left_distributive : ¬LeftDistributive := by
  intro h
  let a : PentaNumber := ⟨0, 0, by norm_num⟩
  let b : PentaNumber := ⟨0, 1, by norm_num⟩
  let c : PentaNumber := ⟨0, 2, by norm_num⟩
  let p : PentaNumber := ⟨0, 0, by norm_num⟩
  have hadd : add (some b) (some c) = some c := by norm_num [b, c, add, magnitudeSq]
  have hleft : mul (some a) (add (some b) (some c)) = some p := by
    rw [hadd]
    change
      some {
            label := addLabel 0 0
            value := 0 * 2
            value_nonneg :=
              mul_nonneg (show 0 ≤ (0 : ℝ) by norm_num) (show 0 ≤ (2 : ℝ) by norm_num) } =
        some p
    simp [p, addLabel]
  have hprodB : mul (some a) (some b) = some p := by simp [mul, a, b, p, addLabel]
  have hprodC : mul (some a) (some c) = some p := by simp [mul, a, c, p, addLabel]
  have hright : add (mul (some a) (some b)) (mul (some a) (some c)) = none := by
    rw [hprodB, hprodC]
    exact equal_elements_annihilate p
  have hEq := h (some a) (some b) (some c)
  rw [hleft, hright] at hEq
  cases hEq

theorem modelA_not_distributive : ¬LeftDistributive :=
  not_left_distributive

end TiniOktavy.PentaPlicative
