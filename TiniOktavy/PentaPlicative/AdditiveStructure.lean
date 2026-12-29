import TiniOktavy.PentaPlicative.Basic
import TiniOktavy.PentaPlicative.Operations
import TiniOktavy.PentaPlicative.ZeroIntegration

namespace TiniOktavy.PentaPlicative

-- Standard addition
noncomputable instance : Add PentaValue where
  add := TiniOktavy.PentaPlicative.add

-- Commutative addition
noncomputable instance : AddCommMagma PentaValue where
  add_comm := by
    intro a b
    exact TiniOktavy.PentaPlicative.add_comm a b

-- Additive identity
noncomputable instance : AddZeroClass PentaValue where
  zero_add := by
    intro a
    exact TiniOktavy.PentaPlicative.zero_add a
  add_zero := by
    intro a
    exact TiniOktavy.PentaPlicative.add_zero a

end TiniOktavy.PentaPlicative
