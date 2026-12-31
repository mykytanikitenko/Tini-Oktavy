module

public import Mathlib
public import TiniOktavy.PentaPlicative.MultiplicativeClassification

public section

namespace TiniOktavy.PentaPlicative

/-!
# Penta-Plicative Multiplicative Structure Classification

Structural classification of multiplication in Model A.

The module establishes:
* Uniqueness of the multiplicative identity.
* Uniqueness of the absorbing element.
* The canonical idempotent classification.
* The multiplication table of canonical elements.
* The commutative monoid structure with zero.
-/

/-! ## 1. Multiplicative identity -/

/-- The canonical present unit is a two-sided identity. -/
theorem canonical_multiplicative_identity :
    (∀ a : PentaValue, mul (some one) a = a) ∧ (∀ a : PentaValue, mul a (some one) = a) := by
  constructor
  · intro a
    cases a with
    | none => rfl
    | some a => exact mul_one_left a
  · intro a
    cases a with
    | none => rfl
    | some a => exact mul_one_right a

/-- The multiplicative identity is unique. -/
theorem multiplicative_identity_unique (e : PentaValue) (h : ∀ a : PentaValue, mul e a = a) :
    e = some one := by
  cases e with
  | none =>
    have h' := h (some one)
    simp [mul] at h'
  | some e =>
    have h' := h (some one)
    rw [mul_one_right] at h'
    exact congrArg some (Option.some.inj h')

/-- Characterization of left multiplicative identities. -/
theorem multiplicative_left_identity_iff (e : PentaValue) :
    (∀ a : PentaValue, mul e a = a) ↔ e = some one := by
  constructor
  · exact multiplicative_identity_unique e
  · intro h
    subst e
    exact canonical_multiplicative_identity.1

/-- Characterization of right multiplicative identities. -/
theorem multiplicative_right_identity_iff (e : PentaValue) :
    (∀ a : PentaValue, mul a e = a) ↔ e = some one := by
  constructor
  · intro h
    cases e with
    | none =>
      have h' := h (some one)
      simp [mul] at h'
    | some e =>
      have h' := h (some one)
      rw [mul_one_left] at h'
      exact congrArg some (Option.some.inj h')
  · intro h
    subst e
    exact canonical_multiplicative_identity.2

/-! ## 2. Multiplicative absorbing elements -/

/-- The annihilation state is two-sided absorbing. -/
theorem canonical_multiplicative_absorbing :
    (∀ a : PentaValue, mul none a = none) ∧ (∀ a : PentaValue, mul a none = none) := by
  exact ⟨mul_none_left, mul_none_right⟩

/-- The multiplicative absorbing element is unique. -/
theorem multiplicative_absorbing_unique (e : PentaValue) (h : ∀ a : PentaValue, mul e a = e) :
    e = none := by
  cases e with
  | none => rfl
  | some a =>
    have h' := h none
    simp [mul] at h'

/-- Characterization of left absorbing elements. -/
theorem multiplicative_left_absorbing_iff (e : PentaValue) :
    (∀ a : PentaValue, mul e a = e) ↔ e = none := by
  constructor
  · exact multiplicative_absorbing_unique e
  · intro h
    subst e
    exact mul_none_left

/-- Characterization of right absorbing elements. -/
theorem multiplicative_right_absorbing_iff (e : PentaValue) :
    (∀ a : PentaValue, mul a e = e) ↔ e = none := by
  constructor
  · intro h
    cases e with
    | none => rfl
    | some a =>
      have h' := h none
      simp [mul] at h'
  · intro h
    subst e
    exact mul_none_right

/-! ## 3. Multiplicative idempotents -/

/-- Structural idempotent classification. -/
theorem structural_idempotent_classification (a : PentaValue) :
    mul a a = a ↔ a = none ∨ a = some zeroScalar ∨ a = some unitNumber := by
  exact multiplicative_idempotent_iff a

/-- Every multiplicative idempotent is canonical. -/
theorem exactly_three_multiplicative_idempotents :
    ∀ a : PentaValue, mul a a = a → a = none ∨ a = some zeroScalar ∨ a = some unitNumber := by
  intro a h
  exact (structural_idempotent_classification a).mp h

/-! ## 4. Canonical multiplication laws -/

/-- The annihilation state multiplied by itself. -/
theorem canonical_none_mul_none : mul none none = none := by rfl

/-- The present zero-scalar element multiplied by itself. -/
theorem canonical_zero_mul_zero : mul (some zeroScalar) (some zeroScalar) = some zeroScalar := by
  exact zeroScalar_mul_self

/-- The present unit multiplied by itself. -/
theorem canonical_unit_mul_unit : mul (some unitNumber) (some unitNumber) = some unitNumber := by
  exact unitNumber_mul_self

/-- The present zero-scalar element multiplied by the unit. -/
theorem canonical_zero_mul_unit : mul (some zeroScalar) (some unitNumber) = some zeroScalar := by
  exact zeroScalar_mul_unitNumber

/-- The annihilation state absorbs the present zero-scalar element. -/
theorem canonical_none_mul_zero : mul none (some zeroScalar) = none := by rfl

/-- The present zero-scalar element absorbs the annihilation state. -/
theorem canonical_zero_mul_none : mul (some zeroScalar) none = none := by rfl

/-- The annihilation state absorbs the present unit. -/
theorem canonical_none_mul_unit : mul none (some unitNumber) = none := by rfl

/-- The present unit multiplied by the annihilation state. -/
theorem canonical_unit_mul_none : mul (some unitNumber) none = none := by rfl

/-- The unit multiplied by the present zero-scalar element. -/
theorem canonical_unit_mul_zero : mul (some unitNumber) (some zeroScalar) = some zeroScalar := by
  rw [mul_comm]
  exact canonical_zero_mul_unit

/-! ## 5. Canonical multiplication table -/

/--
Complete multiplication table of the three canonical
multiplicative idempotents.
-/
theorem canonical_multiplication_table :
    mul none none = none ∧
      mul none (some zeroScalar) = none ∧
      mul none (some unitNumber) = none ∧
      mul (some zeroScalar) none = none ∧
      mul (some zeroScalar) (some zeroScalar) = some zeroScalar ∧
      mul (some zeroScalar) (some unitNumber) = some zeroScalar ∧
      mul (some unitNumber) none = none ∧
      mul (some unitNumber) (some zeroScalar) = some zeroScalar ∧
      mul (some unitNumber) (some unitNumber) = some unitNumber := by
  exact
    ⟨canonical_none_mul_none, canonical_none_mul_zero, canonical_none_mul_unit,
      canonical_zero_mul_none, canonical_zero_mul_zero, canonical_zero_mul_unit,
      canonical_unit_mul_none, canonical_unit_mul_zero, canonical_unit_mul_unit⟩

/-! ## 6. Structural multiplication laws -/

/-- Multiplication is commutative. -/
theorem structural_multiplication_commutative : ∀ a b : PentaValue, mul a b = mul b a := by
  exact mul_comm

/-- Multiplication is associative. -/
theorem structural_multiplication_associative :
    ∀ a b c : PentaValue, mul (mul a b) c = mul a (mul b c) := by exact mul_assoc

/-- Model A has a two-sided multiplicative identity. -/
theorem structural_multiplication_has_identity :
    ∃ e : PentaValue, ∀ a : PentaValue, mul e a = a ∧ mul a e = a := by
  refine ⟨some one, ?_⟩
  intro a
  exact ⟨canonical_multiplicative_identity.1 a, canonical_multiplicative_identity.2 a⟩

/-- Model A has a two-sided absorbing element. -/
theorem structural_multiplication_has_absorbing :
    ∃ z : PentaValue, ∀ a : PentaValue, mul z a = z ∧ mul a z = z := by
  refine ⟨none, ?_⟩
  intro a
  exact ⟨mul_none_left a, mul_none_right a⟩

/--
Multiplication forms a commutative monoid with
a two-sided absorbing element.
-/
theorem multiplicative_structure_classification :
    (∀ a b : PentaValue, mul a b = mul b a) ∧
      (∀ a b c : PentaValue, mul (mul a b) c = mul a (mul b c)) ∧
      (∃ e : PentaValue, ∀ a : PentaValue, mul e a = a ∧ mul a e = a) ∧
      (∃ z : PentaValue, ∀ a : PentaValue, mul z a = z ∧ mul a z = z) := by
  exact
    ⟨mul_comm, mul_assoc, structural_multiplication_has_identity,
      structural_multiplication_has_absorbing⟩

/-! ## 7. Distinctness of canonical elements -/

/-- The annihilation state differs from the present zero. -/
theorem annihilation_ne_present_zero : none ≠ some zeroScalar := by
  exact multiplicative_idempotents_distinct.1

/-- The annihilation state differs from the present unit. -/
theorem annihilation_ne_present_unit : none ≠ some unitNumber := by
  exact multiplicative_idempotents_distinct.2.1

/-- The present zero differs from the present unit. -/
theorem present_zero_ne_present_unit : some zeroScalar ≠ some unitNumber := by
  exact multiplicative_idempotents_distinct.2.2

/-! ## 8. Complete multiplicative classification -/

/--
Complete multiplicative structural classification of Model A.

The identity and absorbing elements are unique.
The multiplicative idempotents are exactly the three
canonical elements.
-/
theorem complete_multiplicative_classification :
    (∃ e : PentaValue, (∀ a : PentaValue, mul e a = a) ∧ (∀ a : PentaValue, mul a e = a)) ∧
      (∀ e : PentaValue, (∀ a : PentaValue, mul e a = a) → e = some one) ∧
      (∃ z : PentaValue, (∀ a : PentaValue, mul z a = z) ∧ (∀ a : PentaValue, mul a z = z)) ∧
      (∀ z : PentaValue, (∀ a : PentaValue, mul z a = z) → z = none) ∧
      (∀ a : PentaValue, mul a a = a ↔ a = none ∨ a = some zeroScalar ∨ a = some unitNumber) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨some one, canonical_multiplicative_identity.1, canonical_multiplicative_identity.2⟩
  · intro e h
    exact multiplicative_identity_unique e h
  · exact ⟨none, mul_none_left, mul_none_right⟩
  · intro z h
    exact multiplicative_absorbing_unique z h
  · intro a
    exact multiplicative_idempotent_iff a

end TiniOktavy.PentaPlicative
