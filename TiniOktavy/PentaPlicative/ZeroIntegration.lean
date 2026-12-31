module

public import TiniOktavy.PentaPlicative.CommMonoid
public import TiniOktavy.PentaPlicative.MultiplicativeStructure

public section

namespace TiniOktavy.PentaPlicative

instance : Zero PentaValue where
  zero := none

instance : CommMonoidWithZero PentaValue where
  toCommMonoid := instPentaCommMonoid
  zero := none
  zero_mul := by
    intro a
    exact mul_none_left a
  mul_zero := by
    intro a
    exact mul_none_right a

end TiniOktavy.PentaPlicative
