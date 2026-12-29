module

public import Mathlib
public import TiniOktavy.PentaPlicative.Associativity
public import TiniOktavy.PentaPlicative.Basic
public import TiniOktavy.PentaPlicative.Operations

public section

namespace TiniOktavy.PentaPlicative

/-!
# Penta-Plicative Idempotence

Investigation of self-annihilation
and idempotence in Model A.
-/

/-- Adding an element to itself causes annihilation. -/
theorem add_self_eq_none (a : PentaNumber) : add (some a) (some a) = none := by
  apply add_eq_zero_of_eq
  rfl

/-- The operation is not idempotent on present values. -/
theorem add_self_ne_some (a : PentaNumber) : add (some a) (some a) ≠ some a := by
  rw [add_self_eq_none]
  intro h
  cases h

/-- Equal squared magnitudes cause annihilation. -/
theorem add_eq_none_of_equal_magnitude (a b : PentaNumber) (h : magnitudeSq a = magnitudeSq b) :
    add (some a) (some b) = none := by exact add_eq_zero_of_eq a b h

/-- Self-annihilation for arbitrary optional values. -/
theorem add_option_self (a : Option PentaNumber) : add a a = none ∨ a = none := by
  cases a with
  | none =>
    right
    rfl
  | some a =>
    left
    exact add_self_eq_none a

end TiniOktavy.PentaPlicative
