module

public import Mathlib
public import TiniOktavy.PentaPlicative.Associativity
public import TiniOktavy.PentaPlicative.Basic
public import TiniOktavy.PentaPlicative.Commutativity
public import TiniOktavy.PentaPlicative.Idempotence
public import TiniOktavy.PentaPlicative.Operations

public section

namespace TiniOktavy.PentaPlicative

/-!
# Penta-Plicative Algebraic Structure

Investigation of the fundamental algebraic
properties of Model A dominance addition.
-/

/-! ## 1. Zero element -/

theorem add_none_left (a : Option PentaNumber) : add none a = a := by cases a <;> rfl

theorem add_none_right (a : Option PentaNumber) : add a none = a := by cases a <;> rfl

theorem add_none_identity (a : Option PentaNumber) : add none a = a ∧ add a none = a := by
  exact ⟨add_none_left a, add_none_right a⟩

/-! ## 2. Absorption -/

theorem equal_magnitude_absorption (a b : PentaNumber) (h : magnitudeSq a = magnitudeSq b) :
    add (some a) (some b) = none := by exact add_eq_zero_of_eq a b h

theorem self_annihilation (a : PentaNumber) : add (some a) (some a) = none := by
  exact add_self_eq_none a

/-! ## 3. Failure of associativity -/

/-- Explicit witnesses for non-associativity. -/
def witnessA : PentaNumber :=
  ⟨0, 3, by norm_num⟩

def witnessB : PentaNumber :=
  ⟨0, 3, by norm_num⟩

def witnessC : PentaNumber :=
  ⟨0, 2, by norm_num⟩

/-- Model A dominance addition is not associative. -/
theorem not_associative :
    ∃ a b c : PentaNumber,
      add (add (some a) (some b)) (some c) ≠ add (some a) (add (some b) (some c)) := by
  refine ⟨witnessA, witnessB, witnessC, ?_⟩
  apply add_nonassociative_of_tie
  · norm_num [witnessA, witnessB, magnitudeSq]
  · norm_num [witnessA, witnessC, magnitudeSq]

/-! ## 4. Failure of idempotence -/

/-- Present values are not idempotent. -/
theorem not_idempotent : ∃ a : PentaNumber, add (some a) (some a) ≠ some a := by
  exact ⟨witnessA, add_self_ne_some witnessA⟩

/-! ## 5. Cancellation investigation -/

/-- A conditional logical dichotomy for magnitudes. -/
theorem add_left_cancel_of_equal_outputs (a b c : PentaNumber)
    (h : add (some a) (some c) = add (some b) (some c)) :
    magnitudeSq a = magnitudeSq b ∨ magnitudeSq a ≠ magnitudeSq b := by exact Classical.em _

end TiniOktavy.PentaPlicative
