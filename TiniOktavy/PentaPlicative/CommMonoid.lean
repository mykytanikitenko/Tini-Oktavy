module

import TiniOktavy.PentaPlicative.AlgebraicClassification
import TiniOktavy.PentaPlicative.Basic
import TiniOktavy.PentaPlicative.MultiplicativeStructure

namespace TiniOktavy.PentaPlicative

-- Standard multiplicative identity
instance : One PentaValue where
  one := some TiniOktavy.PentaPlicative.one

-- Standard multiplication
instance : Mul PentaValue where
  mul := TiniOktavy.PentaPlicative.mul

-- Monoid structure
instance : Monoid PentaValue where
  mul_assoc := by
    intro a b c
    exact TiniOktavy.PentaPlicative.mul_assoc a b c
  one_mul := by
    intro a
    cases a with
    | none => rfl
    | some x => exact TiniOktavy.PentaPlicative.mul_one_left x
  mul_one := by
    intro a
    cases a with
    | none => rfl
    | some x => exact TiniOktavy.PentaPlicative.mul_one_right x

-- Commutative monoid structure
instance : CommMonoid PentaValue where
  mul_comm := by
    intro a b
    exact TiniOktavy.PentaPlicative.mul_comm a b

end TiniOktavy.PentaPlicative
