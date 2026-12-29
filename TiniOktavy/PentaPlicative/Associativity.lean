module

public import Mathlib
public import TiniOktavy.PentaPlicative.Basic
public import TiniOktavy.PentaPlicative.Operations

public section

namespace TiniOktavy.PentaPlicative

/-!
# Penta-Plicative Associativity

Formal investigation of associativity and
non-associativity in Model A dominance addition.
-/

/-! ## 1. Fundamental addition lemmas -/

theorem add_eq_left_of_gt (a b : PentaNumber) (h : magnitudeSq a > magnitudeSq b) :
    add (some a) (some b) = some a := by simp [add, h]

theorem add_eq_right_of_gt (a b : PentaNumber) (h : magnitudeSq b > magnitudeSq a) :
    add (some a) (some b) = some b := by
  have hn : ¬magnitudeSq a > magnitudeSq b := by linarith
  simp [add, h, hn]

theorem add_eq_zero_of_eq (a b : PentaNumber) (h : magnitudeSq a = magnitudeSq b) :
    add (some a) (some b) = none := by simp [add, h]

/-! ## 2. Strict dominance -/

theorem add_three_strict_order (a b c : PentaNumber) (hab : magnitudeSq a > magnitudeSq b)
    (hac : magnitudeSq a > magnitudeSq c) :
    add (add (some a) (some b)) (some c) = add (some a) (add (some b) (some c)) := by
  have hleft : add (add (some a) (some b)) (some c) = some a := by
    rw [add_eq_left_of_gt a b hab]
    exact add_eq_left_of_gt a c hac
  have hright : add (some a) (add (some b) (some c)) = some a := by
    by_cases hbc : magnitudeSq b > magnitudeSq c
    · rw [add_eq_left_of_gt b c hbc]
      exact add_eq_left_of_gt a b hab
    · by_cases hcb : magnitudeSq c > magnitudeSq b
      · rw [add_eq_right_of_gt b c hcb]
        exact add_eq_left_of_gt a c hac
      · have heq : magnitudeSq b = magnitudeSq c := by
          have h1 := le_of_not_gt hbc
          have h2 := le_of_not_gt hcb
          linarith
        rw [add_eq_zero_of_eq b c heq]
        simp [add]
  rw [hleft, hright]

/-! ## 3. Equal lower magnitudes -/

theorem add_equal_lower_magnitudes (a b c : PentaNumber) (hab : magnitudeSq a > magnitudeSq b)
    (hac : magnitudeSq a > magnitudeSq c) (hbc : magnitudeSq b = magnitudeSq c) :
    add (add (some a) (some b)) (some c) = some a ∧
      add (some a) (add (some b) (some c)) = some a := by
  constructor
  · rw [add_eq_left_of_gt a b hab]
    exact add_eq_left_of_gt a c hac
  · rw [add_eq_zero_of_eq b c hbc]
    simp [add]

/-! ## 4. Genuine non-associativity -/

/--
Equal magnitudes of a and b cause annihilation.
Since b dominates c, the right grouping first returns b
and then annihilates against a.
The left grouping first annihilates a and b,
then returns c.
-/
theorem add_nonassociative_of_tie (a b c : PentaNumber) (hab : magnitudeSq a = magnitudeSq b)
    (hc : magnitudeSq a > magnitudeSq c) :
    add (add (some a) (some b)) (some c) ≠ add (some a) (add (some b) (some c)) := by
  have hbc : magnitudeSq b > magnitudeSq c := by
    calc
      magnitudeSq b = magnitudeSq a := hab.symm
      _ > magnitudeSq c := hc
  have hleft : add (add (some a) (some b)) (some c) = some c := by
    rw [add_eq_zero_of_eq a b hab]
    rfl
  have hright : add (some a) (add (some b) (some c)) = none := by
    rw [add_eq_left_of_gt b c hbc]
    exact add_eq_zero_of_eq a b hab
  rw [hleft, hright]
  intro h
  cases h

/-! ## 5. Concrete magnitude example -/

theorem concrete_nonassociativity (a b c : PentaNumber) (ha : magnitudeSq a = 9)
    (hb : magnitudeSq b = 9) (hc : magnitudeSq c = 4) :
    add (add (some a) (some b)) (some c) ≠ add (some a) (add (some b) (some c)) := by
  apply add_nonassociative_of_tie a b c
  · rw [ha, hb]
  · rw [ha, hc]
    norm_num

end TiniOktavy.PentaPlicative
