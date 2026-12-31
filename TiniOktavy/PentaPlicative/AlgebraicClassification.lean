module

public import Mathlib
public import TiniOktavy.PentaPlicative.Basic
public import TiniOktavy.PentaPlicative.DistributiveStructure
public import TiniOktavy.PentaPlicative.MultiplicativeStructure
public import TiniOktavy.PentaPlicative.Operations

public section

namespace TiniOktavy.PentaPlicative

/-- Right distributivity of multiplication over Model A addition. -/
theorem not_right_distributive : ¬RightDistributive := by
  intro hRight
  have hLeft : LeftDistributive := fun a b c => by
    have hr := hRight b c a
    calc
      mul a (add b c) = mul (add b c) a := mul_comm _ _
      _ = add (mul b a) (mul c a) := hr
      _ = add (mul a b) (mul a c) := by rw [mul_comm b a, mul_comm c a]
  exact not_left_distributive hLeft

/-- The two distributive laws cannot hold simultaneously. -/
theorem not_both_distributive : ¬(LeftDistributive ∧ RightDistributive) := by
  intro h
  exact not_left_distributive h.1

/-- Multiplication is commutative. -/
theorem multiplication_is_commutative : ∀ a b : PentaValue, mul a b = mul b a :=
  mul_comm

/-- Multiplication is associative. -/
theorem multiplication_is_associative : ∀ a b c : PentaValue, mul (mul a b) c = mul a (mul b c) :=
  mul_assoc

/-- Multiplication has a two-sided identity. -/
theorem multiplication_has_identity :
    ∃ e : PentaValue, (∀ a, mul e a = a) ∧ (∀ a, mul a e = a) := by
  refine ⟨some one, ?_, ?_⟩
  · intro a
    cases a with
    | none => rfl
    | some x => exact mul_one_left x
  · intro a
    cases a with
    | none => rfl
    | some x => exact mul_one_right x

/-- Multiplication has a two-sided absorbing element. -/
theorem multiplication_has_absorbing_element :
    ∃ z : PentaValue, (∀ a, mul z a = z) ∧ (∀ a, mul a z = z) := by
  refine ⟨zero, ?_, ?_⟩
  · exact zero_mul
  · exact mul_zero

/-- Associativity predicate for Model A addition. -/
public abbrev ModelAAddAssociative : Prop :=
  ∀ a b c : PentaValue, add (add a b) c = add a (add b c)

/-- Model A addition is not associative. -/
theorem addition_is_not_associative : ¬ModelAAddAssociative := by exact not_add_assoc

/-- Model A addition is commutative. -/
theorem addition_is_commutative : ∀ a b : PentaValue, add a b = add b a := by exact add_comm

/-- Model A addition has a two-sided identity. -/
theorem addition_has_identity : ∃ e : PentaValue, (∀ a, add e a = a) ∧ (∀ a, add a e = a) := by
  refine ⟨zero, ?_, ?_⟩
  · intro a
    exact zero_add a
  · intro a
    exact add_zero a

/-- Model A addition is not idempotent. -/
theorem addition_is_not_idempotent : ¬∀ a : PentaValue, add a a = a := by exact not_add_idempotent

/-- Model A addition does not satisfy left cancellation. -/
theorem addition_has_no_left_cancellation : ¬∀ a b c : PentaValue, add a b = add a c → b = c := by
  exact not_add_left_cancel

end TiniOktavy.PentaPlicative
