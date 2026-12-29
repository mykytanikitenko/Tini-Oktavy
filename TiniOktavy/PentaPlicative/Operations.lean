module

public import Mathlib
public import TiniOktavy.PentaPlicative.Basic

public section

namespace TiniOktavy.PentaPlicative

/-!
# Penta-Plicative Operations

Formal properties of Model A and Penta-Cayley multiplication.
-/

/-! ## Addition -/

/-- Z is a left neutral element for addition. -/
theorem zero_add (a : PentaValue) : add zero a = a := by cases a <;> simp [add, zero]

/-- Z is a right neutral element for addition. -/
theorem add_zero (a : PentaValue) : add a zero = a := by cases a <;> simp [add, zero]

/-- Equal squared magnitudes cause annihilation. -/
theorem equal_magnitude_annihilation (a b : PentaNumber) (h : magnitudeSq a = magnitudeSq b) :
    add (some a) (some b) = zero := by simp [add, zero, h]

/-- Addition is commutative. -/
theorem add_comm (a b : PentaValue) : add a b = add b a := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => simp [add]
  | some a =>
    cases b with
    | none => simp [add]
    | some b =>
      simp only [add]
      by_cases h₁ : magnitudeSq a > magnitudeSq b
      · have h₂ : ¬magnitudeSq b > magnitudeSq a := by linarith
        simp [h₁, h₂]
      · by_cases h₂ : magnitudeSq b > magnitudeSq a
        · simp [h₁, h₂]
        · have h₃ : magnitudeSq a = magnitudeSq b := by
            have h₄ := le_of_not_gt h₁
            have h₅ := le_of_not_gt h₂
            linarith
          simp [h₃]

/-! ## Multiplication -/

/-- Z annihilates multiplication on the left. -/
theorem zero_mul (a : PentaValue) : mul zero a = zero := by cases a <;> simp [mul, zero]

/-- Z annihilates multiplication on the right. -/
theorem mul_zero (a : PentaValue) : mul a zero = zero := by cases a <;> simp [mul, zero]

/-! ## Label properties -/

/-- Multiplication adds cyclic labels. -/
theorem mul_label (a b : PentaNumber) :
    (mul (some a) (some b)).map PentaNumber.label = some (addLabel a.label b.label) := by simp [mul]

/-- Multiplication of labels is commutative. -/
theorem mul_label_comm (a b : PentaNumber) :
    addLabel a.label b.label = addLabel b.label a.label := by exact addLabel_comm a.label b.label

/-! ## Scalar properties -/

/-- Multiplication preserves nonnegative values. -/
theorem mul_value_nonneg (a b : PentaNumber) : 0 ≤ a.value * b.value := by
  exact mul_nonneg a.value_nonneg b.value_nonneg

/-! ## Structural observations -/

/-- Equal magnitudes produce the annihilation state. -/
theorem addition_equal_annihilates (a b : PentaNumber) (h : magnitudeSq a = magnitudeSq b) :
    add (some a) (some b) = none := by exact equal_magnitude_annihilation a b h

/-- Model A addition is not associative. -/
theorem not_add_assoc : ¬∀ a b c : PentaValue, add (add a b) c = add a (add b c) := by
  intro h
  let a : PentaNumber := ⟨0, 2, by norm_num⟩
  let b : PentaNumber := ⟨0, 2, by norm_num⟩
  let c : PentaNumber := ⟨0, 1, by norm_num⟩
  have hleft : add (add (some a) (some b)) (some c) = some c := by
    norm_num [add, magnitudeSq, a, b, c]
  have hright : add (some a) (add (some b) (some c)) = none := by
    norm_num [add, magnitudeSq, a, b, c]
  have habc := h (some a) (some b) (some c)
  rw [hleft, hright] at habc
  cases habc

/-- Model A addition is not idempotent. -/
theorem not_add_idempotent : ¬∀ a : PentaValue, add a a = a := by
  intro h
  let a : PentaNumber := ⟨0, 0, by norm_num⟩
  have h' := h (some a)
  simp [add] at h'

/-- Model A addition does not satisfy left cancellation. -/
theorem not_add_left_cancel : ¬∀ a b c : PentaValue, add a b = add a c → b = c := by
  intro h
  let a : PentaNumber := ⟨0, 2, by norm_num⟩
  let b : PentaNumber := ⟨0, 1, by norm_num⟩
  let c : PentaNumber := ⟨1, 1, by norm_num⟩
  have hab : add (some a) (some b) = some a := by norm_num [add, magnitudeSq, a, b]
  have hac : add (some a) (some c) = some a := by norm_num [add, magnitudeSq, a, c]
  have hbc := h (some a) (some b) (some c) (by rw [hab, hac])
  have hlabels : b.label = c.label := congrArg PentaNumber.label (Option.some.inj hbc)
  norm_num [b, c] at hlabels

/-- The additive neutral element is unique. -/
theorem additive_identity_unique (e : PentaValue) (h : ∀ a : PentaValue, add e a = a) :
    e = zero := by
  cases e with
  | none => rfl
  | some e =>
    have hself := h (some e)
    simp [add] at hself

end TiniOktavy.PentaPlicative
