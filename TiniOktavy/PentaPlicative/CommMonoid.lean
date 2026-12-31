module

public import TiniOktavy.PentaPlicative.Basic
public import TiniOktavy.PentaPlicative.MultiplicativeStructure

public section

namespace TiniOktavy.PentaPlicative

instance : One PentaValue where
  one := some TiniOktavy.PentaPlicative.one

instance : Mul PentaValue where
  mul := TiniOktavy.PentaPlicative.mul

instance instPentaMonoid : Monoid PentaValue where
  mul_assoc := TiniOktavy.PentaPlicative.mul_assoc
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

instance instPentaCommMonoid : CommMonoid PentaValue where
  toMonoid := instPentaMonoid
  mul_comm := TiniOktavy.PentaPlicative.mul_comm

end TiniOktavy.PentaPlicative
