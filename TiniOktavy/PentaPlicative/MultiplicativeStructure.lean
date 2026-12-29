module

public import Mathlib
public import TiniOktavy.PentaPlicative.Basic
public import TiniOktavy.PentaPlicative.Operations

public section

namespace TiniOktavy.PentaPlicative

/-! ## Equality helper -/

theorem pentaNumber_ext {a b : PentaNumber} (hl : a.label = b.label) (hv : a.value = b.value) :
    a = b := by
  cases a with
  | mk al av ah =>
    cases b with
    | mk bl bv bh =>
      dsimp at hl hv
      cases hl
      cases hv
      have hp : ah = bh := Subsingleton.elim _ _
      cases hp
      rfl

/-!
# Penta-Plicative Multiplicative Structure

Investigation of the multiplicative properties
of Model A.
-/

/-! ## 1. Annihilation -/

/-- None is absorbing on the left. -/
theorem mul_none_left (a : PentaValue) : mul none a = none := by cases a <;> rfl

/-- None is absorbing on the right. -/
theorem mul_none_right (a : PentaValue) : mul a none = none := by cases a <;> rfl

/-! ## 2. Commutativity -/

/-- Multiplication of present values is commutative. -/
theorem mul_comm_some (a b : PentaNumber) : mul (some a) (some b) = mul (some b) (some a) := by
  cases a with
  | mk al av ah =>
    cases b with
    | mk bl bv bh =>
      simp only [mul]
      apply congrArg some
      apply pentaNumber_ext
      · exact addLabel_comm al bl
      · exact mul_comm av bv

/-- Multiplication is commutative for optional values. -/
theorem mul_comm (a b : PentaValue) : mul a b = mul b a := by
  cases a with
  | none => cases b <;> rfl
  | some a =>
    cases b with
    | none => rfl
    | some b => exact mul_comm_some a b

/-! ## 3. Associativity -/

/-- Multiplication of present values is associative. -/
theorem mul_assoc_some (a b c : PentaNumber) :
    mul (mul (some a) (some b)) (some c) = mul (some a) (mul (some b) (some c)) := by
  cases a with
  | mk al av ah =>
    cases b with
    | mk bl bv bh =>
      cases c with
      | mk cl cv ch =>
        simp only [mul]
        apply congrArg some
        apply pentaNumber_ext
        · exact addLabel_assoc al bl cl
        · ring

/-- Multiplication is associative for optional values. -/
theorem mul_assoc (a b c : PentaValue) : mul (mul a b) c = mul a (mul b c) := by
  cases a with
  | none => rfl
  | some a =>
    cases b with
    | none => rfl
    | some b =>
      cases c with
      | none => rfl
      | some c => exact mul_assoc_some a b c

/-! ## 4. Multiplicative identity -/

/-- The multiplicative identity number. -/
def one : PentaNumber :=
  ⟨0, 1, by norm_num⟩

/-- Zero label is a right identity for cyclic label addition. -/
theorem addLabel_zero_right (i : Fin 5) : addLabel i 0 = i := by
  apply Fin.ext
  simp [addLabel]

/-- Zero label is a left identity for cyclic label addition. -/
theorem addLabel_zero_left (i : Fin 5) : addLabel 0 i = i := by
  apply Fin.ext
  simp [addLabel]

/-- Multiplication by one preserves a present value. -/
theorem mul_one_right (a : PentaNumber) : mul (some a) (some one) = some a := by
  cases a with
  | mk al av ah =>
    simp only [mul, one]
    apply congrArg some
    apply pentaNumber_ext
    · exact addLabel_zero_right al
    · norm_num

/-- Multiplication by one on the left preserves a present value. -/
theorem mul_one_left (a : PentaNumber) : mul (some one) (some a) = some a := by
  cases a with
  | mk al av ah =>
    simp only [mul, one]
    apply congrArg some
    apply pentaNumber_ext
    · exact addLabel_zero_left al
    · norm_num

/-- Multiplicative identity for arbitrary optional values. -/
theorem mul_identity (a : PentaValue) : mul a (some one) = a ∧ mul (some one) a = a := by
  cases a with
  | none => exact ⟨rfl, rfl⟩
  | some a => exact ⟨mul_one_right a, mul_one_left a⟩

/-! ## 5. Self multiplication -/

/-- Self multiplication squares the scalar value. -/
theorem mul_self_value (a : PentaNumber) :
    ∃ b : PentaNumber, mul (some a) (some a) = some b ∧ b.value = a.value ^ 2 := by
  refine
    ⟨{  label := addLabel a.label a.label
        value := a.value * a.value
        value_nonneg := mul_nonneg a.value_nonneg a.value_nonneg }, ?_, ?_⟩
  · rfl
  · ring

/-- Multiplication is not a group operation on PentaValue. -/
theorem multiplication_not_group : ¬∀ a : PentaValue, ∃ b : PentaValue, mul a b = some one := by
  intro h
  let z : PentaNumber := ⟨0, 0, by norm_num⟩
  obtain ⟨b, hb⟩ := h (some z)
  cases b with
  | none => simp [mul] at hb
  | some
    b =>
    have hv : z.value * b.value = one.value := congrArg PentaNumber.value (Option.some.inj hb)
    norm_num [z, one] at hv

/-- A present value with scalar zero annihilates multiplication. -/
theorem mul_zero_scalar (a : PentaNumber) (h : a.value = 0) :
    mul (some a) (some a) = some ⟨addLabel a.label a.label, 0, by norm_num [h]⟩ := by simp [mul, h]

end TiniOktavy.PentaPlicative
