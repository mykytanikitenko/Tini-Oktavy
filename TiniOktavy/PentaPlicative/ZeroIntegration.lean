import TiniOktavy.PentaPlicative.CommMonoid
import TiniOktavy.PentaPlicative.MultiplicativeStructure

namespace TiniOktavy.PentaPlicative

-- Standard multiplicative zero
instance : Zero PentaValue where
  zero := none

-- Commutative monoid with absorbing zero
instance : CommMonoidWithZero PentaValue :=
  CommMonoidWithZero.mk (zero_mul := by
    intro a
    cases a with
    | none => rfl
    | some x => rfl)
    (mul_zero := by
    intro a
    cases a with
    | none => rfl
    | some x => rfl)

end TiniOktavy.PentaPlicative
