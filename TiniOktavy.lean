import TiniOktavy.PentaPlicative.AlgebraicClassification
import TiniOktavy.PentaPlicative.AlgebraicStructure
import TiniOktavy.PentaPlicative.CommMonoid
import TiniOktavy.PentaPlicative.NonAssociativity

open TiniOktavy.PentaPlicative

-- Verify typeclass instances
#synth One PentaValue

#synth Mul PentaValue

#synth Monoid PentaValue

#synth CommMonoid PentaValue

-- Verify commutativity
example (a b : PentaValue) : a * b = b * a := by exact _root_.mul_comm a b

-- Verify left identity
example (a : PentaValue) : (1 : PentaValue) * a = a := by exact one_mul a

-- Verify right identity
example (a : PentaValue) : a * (1 : PentaValue) = a := by exact mul_one a

example (a b : PentaValue) :
    TiniOktavy.PentaPlicative.mul a b = TiniOktavy.PentaPlicative.mul b a := by
  exact TiniOktavy.PentaPlicative.mul_comm a b
