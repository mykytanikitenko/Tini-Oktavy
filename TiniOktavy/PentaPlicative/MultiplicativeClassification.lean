module

public import Mathlib
public import TiniOktavy.PentaPlicative.Basic
public import TiniOktavy.PentaPlicative.MultiplicativeStructure

public section

namespace TiniOktavy.PentaPlicative

/-!
# Penta-Plicative Multiplicative Classification

Classification of multiplicative idempotents in Model A.

The annihilation state is none.
Present elements are represented by PentaNumber.
-/

/-! ## 1. Canonical elements -/

/-- Present element with zero label and zero scalar. -/
def zeroScalar : PentaNumber :=
  ⟨0, 0, by norm_num⟩

/-- Present element with zero label and unit scalar. -/
def unitNumber : PentaNumber :=
  ⟨0, 1, by norm_num⟩

/-! ## 2. Idempotent witnesses -/

/-- The annihilation state is multiplicatively idempotent. -/
theorem none_mul_self : mul (none : PentaValue) none = none := by rfl

/-- The present zero-scalar element is idempotent. -/
theorem zeroScalar_mul_self : mul (some zeroScalar) (some zeroScalar) = some zeroScalar := by
  apply congrArg some
  apply pentaNumber_ext
  · norm_num [zeroScalar, mul, addLabel]
  · norm_num [zeroScalar, mul]

/-- The present unit element is idempotent. -/
theorem unitNumber_mul_self : mul (some unitNumber) (some unitNumber) = some unitNumber := by
  apply congrArg some
  apply pentaNumber_ext
  · norm_num [unitNumber, mul, addLabel]
  · norm_num [unitNumber, mul]

/-- Multiplication of the present zero and unit elements. -/
theorem zeroScalar_mul_unitNumber : mul (some zeroScalar) (some unitNumber) = some zeroScalar := by
  simp [mul, zeroScalar, unitNumber, addLabel]

/-! ## 3. Necessary conditions -/

/--
If a present element is multiplicatively idempotent,
its cyclic label must be zero.
-/
theorem idempotent_label_zero (a : PentaNumber) (h : mul (some a) (some a) = some a) :
    a.label = 0 := by
  have hl := congrArg (Option.map PentaNumber.label) h
  simp only [mul] at hl
  have hl' : addLabel a.label a.label = a.label := by simpa using hl
  apply Fin.ext
  have hv := congrArg Fin.val hl'
  simp [addLabel] at hv
  omega

/--
If a present element is multiplicatively idempotent,
its scalar value is zero or one.
-/
theorem idempotent_value_zero_or_one (a : PentaNumber) (h : mul (some a) (some a) = some a) :
    a.value = 0 ∨ a.value = 1 := by
  have hv := congrArg (Option.map PentaNumber.value) h
  simp only [mul] at hv
  have hs : a.value * a.value = a.value := by simpa using hv
  rcases mul_eq_zero.mp (show a.value * (a.value - 1) = 0 by nlinarith [hs]) with hzero | hone
  · exact Or.inl hzero
  · exact Or.inr (by linarith)

/-! ## 4. Present-element classification -/

/--
A present penta-number is multiplicatively idempotent
if and only if its label is zero and its scalar
value is zero or one.
-/
theorem present_idempotent_iff (a : PentaNumber) :
    mul (some a) (some a) = some a ↔ a.label = 0 ∧ (a.value = 0 ∨ a.value = 1) := by
  constructor
  · intro h
    exact ⟨idempotent_label_zero a h, idempotent_value_zero_or_one a h⟩
  · rintro ⟨hl, hv⟩
    rcases hv with hz | ho
    · have ha : a = zeroScalar := by
        apply pentaNumber_ext
        · exact hl
        · exact hz
      subst a
      exact zeroScalar_mul_self
    · have ha : a = unitNumber := by
        apply pentaNumber_ext
        · exact hl
        · exact ho
      subst a
      exact unitNumber_mul_self

/-! ## 5. Complete classification -/

/--
Complete classification of multiplicative idempotents
in Model A, including the annihilation state.
-/
theorem multiplicative_idempotent_iff (a : PentaValue) :
    mul a a = a ↔ a = none ∨ a = some zeroScalar ∨ a = some unitNumber := by
  cases a with
  | none =>
    constructor
    · intro _
      exact Or.inl rfl
    · intro _
      rfl
  | some a =>
    constructor
    · intro h
      have hc := (present_idempotent_iff a).mp h
      rcases hc with ⟨hl, hv⟩
      rcases hv with hz | ho
      · have ha : a = zeroScalar := by
          apply pentaNumber_ext
          · exact hl
          · exact hz
        exact Or.inr (Or.inl (congrArg some ha))
      · have ha : a = unitNumber := by
          apply pentaNumber_ext
          · exact hl
          · exact ho
        exact Or.inr (Or.inr (congrArg some ha))
    · intro h
      rcases h with hn | hz | ho
      · cases hn
      · have ha : a = zeroScalar := Option.some.inj hz
        subst a
        exact zeroScalar_mul_self
      · have ha : a = unitNumber := Option.some.inj ho
        subst a
        exact unitNumber_mul_self

/-! ## 6. Distinctness -/

/-- The three canonical multiplicative idempotents are distinct. -/
theorem multiplicative_idempotents_distinct :
    none ≠ some zeroScalar ∧ none ≠ some unitNumber ∧ some zeroScalar ≠ some unitNumber := by
  constructor
  · simp
  constructor
  · simp
  · intro h
    have hv := congrArg PentaNumber.value (Option.some.inj h)
    norm_num [zeroScalar, unitNumber] at hv

end TiniOktavy.PentaPlicative
