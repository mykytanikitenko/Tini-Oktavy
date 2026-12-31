module

public import Mathlib
public import TiniOktavy.PentaPlicative.AdditiveClassification

public section

namespace TiniOktavy.PentaPlicative

/-!
# Additive Structure Classification

Further structural properties of Model A addition.
-/

/-! ## 1. Universal self-annihilation -/

/-- Every element annihilates itself under Model A addition. -/
theorem modelA_add_self_annihilates (a : PentaValue) : add a a = zero := by
  cases a with
  | none => rfl
  | some x => simp [add, zero]

/-- Self-annihilation for present elements. -/
theorem modelA_present_self_annihilates (a : PentaNumber) : add (some a) (some a) = none := by
  simp [add]

/-- Model A addition is universally self-annihilating. -/
theorem modelA_add_self_annihilating : ∀ a : PentaValue, add a a = zero :=
  modelA_add_self_annihilates

/-! ## 2. Self-annihilation versus idempotence -/

/-- No present element is additively idempotent. -/
theorem modelA_present_not_idempotent (a : PentaNumber) : add (some a) (some a) ≠ some a := by
  simp [add]

/-- The additive zero is the only additive idempotent. -/
theorem modelA_idempotents : ∀ a : PentaValue, add a a = a ↔ a = zero := by
  intro a
  constructor
  · intro h
    cases a with
    | none => rfl
    | some x =>
      have hs : add (some x) (some x) = none := by simp [add]
      rw [hs] at h
      cases h
  · intro h
    cases a with
    | none => rfl
    | some x => cases h

/-! ## 3. Compatibility with existing classification -/

/-- Model A admits an AddZeroClass-compatible structure. -/
theorem modelA_add_zero_class_exists :
    ∃ inst : AddZeroClass PentaValue,
      @Add.add PentaValue inst.toAdd = TiniOktavy.PentaPlicative.add := by
  rcases modelA_additive_classification with ⟨_, ⟨inst, h⟩, _, _, _, _, _⟩
  exact ⟨inst, h⟩

/-- No associative additive structure can represent Model A. -/
theorem modelA_no_associative_additive_structure :
    ¬∃ inst : AddSemigroup PentaValue,
        @Add.add PentaValue inst.toAdd = TiniOktavy.PentaPlicative.add := by
  exact no_add_semigroup

/-! ## 4. Structural characterization -/

/--
The additive core of Model A:

* commutativity;
* two-sided neutral element;
* universal self-annihilation;
* failure of associativity.
-/
theorem modelA_additive_core :
    (∀ a b : PentaValue, add a b = add b a) ∧
      (∀ a : PentaValue, add zero a = a ∧ add a zero = a) ∧
      (∀ a : PentaValue, add a a = zero) ∧ (¬ModelAAddAssociative) := by
  exact ⟨modelA_add_comm, modelA_add_identity, modelA_add_self_annihilating, not_add_assoc⟩

end TiniOktavy.PentaPlicative
