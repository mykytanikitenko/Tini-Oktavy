import TiniOktavy.PentaPlicative.AdditiveStructure
import TiniOktavy.PentaPlicative.AlgebraicStructure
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

example (a : PentaValue) : (0 : PentaValue) * a = 0 := by exact MulZeroClass.zero_mul a

example (a : PentaValue) : a * (0 : PentaValue) = 0 := by exact MulZeroClass.mul_zero a

example (a b : PentaValue) : a + b = b + a := by exact _root_.add_comm a b

example (a : PentaValue) : 0 + a = a := by exact _root_.zero_add a

example (a : PentaValue) : a + 0 = a := by exact _root_.add_zero a

-- Verify multiplicative typeclass instances
#synth One PentaValue

#synth Mul PentaValue

#synth Monoid PentaValue

#synth CommMonoid PentaValue

-- Verify zero integration
#synth Zero PentaValue

#synth MulZeroClass PentaValue

#synth MulZeroOneClass PentaValue

#synth MonoidWithZero PentaValue

#synth CommMonoidWithZero PentaValue

#synth Add PentaValue

#synth AddCommMagma PentaValue

#synth AddZeroClass PentaValue
