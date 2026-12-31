module

public import Mathlib
public import TiniOktavy.PentaPlicative.Operations

public section

namespace TiniOktavy.PentaPlicative

/-!
# Associator — Model A

Structural characterization of associativity.

No subtraction or additive inverse is assumed.
-/

/-- Local associativity of addition at a triple. -/
abbrev AddAssociativeAt (a b c : PentaValue) : Prop :=
  add (add a b) c = add a (add b c)

/-- Local additive associativity defect. -/
def AddAssociatorDefect (a b c : PentaValue) : Prop :=
  ¬AddAssociativeAt a b c

/-- Local associativity of multiplication. -/
def MulAssociativeAt (a b c : PentaValue) : Prop :=
  mul (mul a b) c = mul a (mul b c)

/-! ## Annihilation-state characterization -/

/-- Addition is associative when the first argument is none. -/
theorem add_associative_at_none_left (b c : PentaValue) : AddAssociativeAt none b c := by
  simp [AddAssociativeAt, add]

/-- Addition is associative when the second argument is none. -/
theorem add_associative_at_none_middle (a c : PentaValue) : AddAssociativeAt a none c := by
  cases a <;> cases c <;> simp [AddAssociativeAt, add]

/-- Addition is associative when the third argument is none. -/
theorem add_associative_at_none_right (a b : PentaValue) : AddAssociativeAt a b none := by
  change add (add a b) none = add a (add b none)
  have h₁ : add (add a b) none = add a b := by simpa [zero] using (add_zero (add a b))
  have h₂ : add b none = b := by simpa [zero] using (add_zero b)
  rw [h₁, h₂]

/-- No additive associativity defect exists if any argument is none. -/
theorem add_no_defect_of_none (a b c : PentaValue) (h : a = none ∨ b = none ∨ c = none) :
    ¬AddAssociatorDefect a b c := by
  intro hd
  rcases h with ha | hb | hc
  · subst a
    exact hd (add_associative_at_none_left b c)
  · subst b
    exact hd (add_associative_at_none_middle a c)
  · subst c
    exact hd (add_associative_at_none_right a b)

end TiniOktavy.PentaPlicative
