module

public import Mathlib
public import TiniOktavy.PentaPlicative.AlgebraicClassification
public import TiniOktavy.PentaPlicative.Basic
public import TiniOktavy.PentaPlicative.Operations

public section

namespace TiniOktavy.PentaPlicative

/-! ## 1. Commutativity -/

/-- Model A addition is commutative. -/
theorem modelA_add_comm : ∀ a b : PentaValue, add a b = add b a := by exact add_comm

/-! ## 2. Additive identity -/

/-- The annihilation state is a two-sided additive identity. -/
theorem modelA_add_identity : ∀ a : PentaValue, add zero a = a ∧ add a zero = a := by
  intro a
  exact ⟨zero_add a, add_zero a⟩

/-- The additive identity is unique. -/
theorem modelA_add_identity_unique (e : PentaValue) (h : ∀ a : PentaValue, add e a = a) :
    e = zero := by exact additive_identity_unique e h

/-! ## 3. Idempotence -/

/-- Model A addition is not idempotent. -/
theorem modelA_not_idempotent : ¬∀ a : PentaValue, add a a = a := by exact not_add_idempotent

/-! ## 4. Cancellation -/

/-- Model A addition does not satisfy left cancellation. -/
theorem modelA_not_left_cancel : ¬∀ a b c : PentaValue, add a b = add a c → b = c := by
  exact not_add_left_cancel

/-! ## 5. Associativity -/

/-- Model A addition is not associative. -/
theorem modelA_not_associative : ¬ModelAAddAssociative := by exact not_add_assoc

/-- Model A addition is not associative on PentaValue. -/
theorem not_add_associative : ¬∀ a b c : PentaValue, add (add a b) c = add a (add b c) := by
  exact not_add_assoc

/-- Model A satisfies neither distributive law. -/
theorem modelA_has_no_distributivity : ¬LeftDistributive ∧ ¬RightDistributive := by
  exact ⟨not_left_distributive, not_right_distributive⟩

theorem exists_add_assoc_counterexample :
    ∃ a b c : PentaValue, add (add a b) c ≠ add a (add b c) := by
  by_contra h
  apply not_add_assoc
  intro a b c
  exact
    of_not_not
      (by
        intro hne
        exact h ⟨a, b, c, hne⟩)

/--
Explicit counterexample to associativity:
three distinct labels with equal magnitude.
-/
theorem explicit_add_assoc_counterexample :
    ∃ a b c : PentaValue, add (add a b) c ≠ add a (add b c) := by
  let a : PentaValue := some ⟨0, 1, by norm_num⟩
  let b : PentaValue := some ⟨1, 1, by norm_num⟩
  let c : PentaValue := some ⟨2, 1, by norm_num⟩
  refine ⟨a, b, c, ?_⟩
  norm_num [a, b, c, add, magnitudeSq]

theorem no_modelA_add_semigroup (inst : AddSemigroup PentaValue)
    (h_add : @Add.add PentaValue inst.toAdd = TiniOktavy.PentaPlicative.add) : False := by
  have h_assoc : ∀ a b c : PentaValue, add (add a b) c = add a (add b c) := by
    intro a b c
    have h1 := congrFun (congrFun h_add a) b
    have h2 := congrFun (congrFun h_add b) c
    calc
      add (add a b) c = @Add.add PentaValue inst.toAdd (@Add.add PentaValue inst.toAdd a b) c := by
        rw [h1, h_add]
      _ = @Add.add PentaValue inst.toAdd a (@Add.add PentaValue inst.toAdd b c) := by
        exact inst.add_assoc a b c
      _ = add a (add b c) := by rw [h2, h_add]
  exact not_add_assoc h_assoc

theorem no_add_comm_monoid :
    ¬∃ inst : AddCommMonoid PentaValue,
        @Add.add PentaValue inst.toAdd = TiniOktavy.PentaPlicative.add := by
  rintro ⟨inst, h_add⟩
  exact no_modelA_add_semigroup inst.toAddCommSemigroup.toAddSemigroup h_add

theorem no_add_semigroup :
    ¬∃ inst : AddSemigroup PentaValue,
        @Add.add PentaValue inst.toAdd = TiniOktavy.PentaPlicative.add := by
  rintro ⟨inst, h_add⟩
  exact no_modelA_add_semigroup inst h_add

/-- No AddMonoid structure can use Model A addition. -/
theorem no_add_monoid :
    ¬∃ inst : AddMonoid PentaValue,
        @Add.add PentaValue inst.toAdd = TiniOktavy.PentaPlicative.add := by
  rintro ⟨inst, h_add⟩
  exact no_modelA_add_semigroup inst.toAddSemigroup h_add

/-- No AddCommSemigroup structure can use Model A addition. -/
theorem no_add_comm_semigroup :
    ¬∃ inst : AddCommSemigroup PentaValue,
        @Add.add PentaValue inst.toAdd = TiniOktavy.PentaPlicative.add := by
  rintro ⟨inst, h_add⟩
  exact no_modelA_add_semigroup inst.toAddSemigroup h_add

/--
Complete additive classification of Model A.

The three weak additive structures are compatible with Model A,
while every listed associative additive structure is impossible.
-/
theorem modelA_additive_classification :
    (∃ inst : Add PentaValue, @Add.add PentaValue inst = TiniOktavy.PentaPlicative.add) ∧
      (∃ inst : AddZeroClass PentaValue,
        @Add.add PentaValue inst.toAdd = TiniOktavy.PentaPlicative.add) ∧
      (∃ inst : AddCommMagma PentaValue,
        @Add.add PentaValue inst.toAdd = TiniOktavy.PentaPlicative.add) ∧
      (¬∃ inst : AddSemigroup PentaValue,
          @Add.add PentaValue inst.toAdd = TiniOktavy.PentaPlicative.add) ∧
      (¬∃ inst : AddCommSemigroup PentaValue,
          @Add.add PentaValue inst.toAdd = TiniOktavy.PentaPlicative.add) ∧
      (¬∃ inst : AddMonoid PentaValue,
          @Add.add PentaValue inst.toAdd = TiniOktavy.PentaPlicative.add) ∧
      (¬∃ inst : AddCommMonoid PentaValue,
          @Add.add PentaValue inst.toAdd = TiniOktavy.PentaPlicative.add) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Add
    exact ⟨⟨TiniOktavy.PentaPlicative.add⟩, rfl⟩
  · -- AddZeroClass
    let instAdd : Add PentaValue := ⟨TiniOktavy.PentaPlicative.add⟩
    let instZero : Zero PentaValue := ⟨TiniOktavy.PentaPlicative.zero⟩
    let inst : AddZeroClass PentaValue :=
      { toZero := instZero
        toAdd := instAdd
        zero_add := TiniOktavy.PentaPlicative.zero_add
        add_zero := TiniOktavy.PentaPlicative.add_zero }
    exact ⟨inst, rfl⟩
  · -- AddCommMagma
    let instAdd : Add PentaValue := ⟨TiniOktavy.PentaPlicative.add⟩
    let inst : AddCommMagma PentaValue :=
      { toAdd := instAdd
        add_comm := TiniOktavy.PentaPlicative.add_comm }
    exact ⟨inst, rfl⟩
  · -- AddSemigroup
    exact no_add_semigroup
  · -- AddCommSemigroup
    exact no_add_comm_semigroup
  · -- AddMonoid
    exact no_add_monoid
  · -- AddCommMonoid
    exact no_add_comm_monoid

end TiniOktavy.PentaPlicative
