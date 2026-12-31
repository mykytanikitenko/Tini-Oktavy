module

public import Mathlib
public import TiniOktavy.PentaPlicative.LocalDistributivityFullCharacterization

public section

namespace TiniOktavy.PentaPlicative

/-!
# Option-Level Characterization of Local Distributivity

Complete necessary and sufficient conditions for local
left and right distributivity over arbitrary PentaValue operands.

The foundational operations remain unchanged.

The annihilation state none remains distinct from
present elements whose scalar value is zero.
-/

/-! ## Exact scalar conditions -/

def LeftOptionDistributivityCondition (a b c : PentaValue) : Prop :=
  match a, b, c with
  | some x, some y, some z => x.value > 0 ∨ y.value = z.value
  | _, _, _ => True

def RightOptionDistributivityCondition (a b c : PentaValue) : Prop :=
  match a, b, c with
  | some x, some y, some z => z.value > 0 ∨ x.value = y.value
  | _, _, _ => True

/-! ## Complete left characterization -/

theorem left_option_local_distributive_iff (a b c : PentaValue) :
    LeftLocalDistributive a b c ↔ LeftOptionDistributivityCondition a b c := by
  cases a with
  | none => simp [LeftOptionDistributivityCondition, LeftLocalDistributive, add, mul]
  | some x =>
    cases b with
    | none => simp [LeftOptionDistributivityCondition, LeftLocalDistributive, add, mul]
    | some y =>
      cases c with
      | none => simp [LeftOptionDistributivityCondition, LeftLocalDistributive, add, mul]
      | some z =>
        simpa [LeftOptionDistributivityCondition] using (left_local_distributive_iff x y z)

/-! ## Complete right characterization -/

theorem right_option_local_distributive_iff (a b c : PentaValue) :
    RightLocalDistributive a b c ↔ RightOptionDistributivityCondition a b c := by
  cases a with
  | none => simp [RightOptionDistributivityCondition, right_distributive_of_left_none]
  | some x =>
    cases b with
    | none => simp [RightOptionDistributivityCondition, right_distributive_of_middle_none]
    | some y =>
      cases c with
      | none => simp [RightOptionDistributivityCondition, right_distributive_of_right_none]
      | some z =>
        simpa [RightOptionDistributivityCondition] using (right_local_distributive_iff x y z)

/-! ## Annihilation corollaries -/

theorem left_option_distributive_of_absent (a b c : PentaValue)
    (h : a = none ∨ b = none ∨ c = none) : LeftLocalDistributive a b c := by
  rw [left_option_local_distributive_iff]
  cases h with
  | inl ha => simp [LeftOptionDistributivityCondition, ha]
  | inr hbc =>
    cases hbc with
    | inl hb => simp [LeftOptionDistributivityCondition, hb]
    | inr hc => simp [LeftOptionDistributivityCondition, hc]

theorem right_option_distributive_of_absent (a b c : PentaValue)
    (h : a = none ∨ b = none ∨ c = none) : RightLocalDistributive a b c := by
  rw [right_option_local_distributive_iff]
  cases h with
  | inl ha => simp [RightOptionDistributivityCondition, ha]
  | inr hbc =>
    cases hbc with
    | inl hb => simp [RightOptionDistributivityCondition, hb]
    | inr hc => simp [RightOptionDistributivityCondition, hc]

/-! ## Present zero remains distinct from absence -/

theorem left_option_present_zero_iff (x y z : PentaNumber) (hx : x.value = 0) :
    LeftLocalDistributive (some x) (some y) (some z) ↔ y.value = z.value := by
  rw [left_local_distributive_iff]
  constructor
  · intro h
    rcases h with hpos | heq
    · linarith
    · exact heq
  · intro h
    exact Or.inr h

theorem right_option_present_zero_iff (x y z : PentaNumber) (hz : z.value = 0) :
    RightLocalDistributive (some x) (some y) (some z) ↔ x.value = y.value := by
  rw [right_local_distributive_iff]
  constructor
  · intro h
    rcases h with hpos | heq
    · linarith
    · exact heq
  · intro h
    exact Or.inr h

end TiniOktavy.PentaPlicative
