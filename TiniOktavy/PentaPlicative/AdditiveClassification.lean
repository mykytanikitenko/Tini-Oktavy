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

end TiniOktavy.PentaPlicative
