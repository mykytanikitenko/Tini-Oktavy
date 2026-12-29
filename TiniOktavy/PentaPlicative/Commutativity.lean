module

public import Mathlib
public import TiniOktavy.PentaPlicative.Associativity
public import TiniOktavy.PentaPlicative.Basic
public import TiniOktavy.PentaPlicative.Operations

public section

namespace TiniOktavy.PentaPlicative

/-!
# Penta-Plicative Commutativity

Commutativity of Model A dominance addition.
-/

/-- Commutativity for two present values. -/
theorem add_comm_some (a b : PentaNumber) : add (some a) (some b) = add (some b) (some a) := by
  by_cases h : magnitudeSq a > magnitudeSq b
  · have hn : ¬magnitudeSq b > magnitudeSq a := by linarith
    rw [add_eq_left_of_gt a b h]
    rw [add_eq_right_of_gt b a h]
  · by_cases h' : magnitudeSq b > magnitudeSq a
    · rw [add_eq_right_of_gt a b h']
      rw [add_eq_left_of_gt b a h']
    · have heq : magnitudeSq a = magnitudeSq b := by
        have h1 := le_of_not_gt h
        have h2 := le_of_not_gt h'
        linarith
      rw [add_eq_zero_of_eq a b heq]
      rw [add_eq_zero_of_eq b a heq.symm]

/-- Commutativity for arbitrary optional values. -/
theorem add_comm_option (a b : Option PentaNumber) : add a b = add b a := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => rfl
  | some a =>
    cases b with
    | none => rfl
    | some b => exact add_comm_some a b

end TiniOktavy.PentaPlicative
