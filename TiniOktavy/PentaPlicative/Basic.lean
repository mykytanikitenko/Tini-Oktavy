module

public import Mathlib

public section

namespace TiniOktavy.PentaPlicative

/-!
# Penta-Plicative Algebra 1.3

Foundational definitions.

The scalar model uses nonnegative real values and
cyclic labels in Z/5Z.

The annihilation state Z is represented by `none`.
-/

/-- A penta-plicative number. -/
structure PentaNumber where
  label : Fin 5
  value : ℝ
  value_nonneg : 0 ≤ value

/-- Penta-plicative values, including annihilation. -/
abbrev PentaValue :=
  Option PentaNumber

/-- The annihilation state Z. -/
@[expose]
def zero : PentaValue :=
  none

/-- Squared magnitude of a penta-plicative number. -/
@[expose]
def magnitudeSq (a : PentaNumber) : ℝ :=
  a.value ^ 2

/-- Cyclic addition of labels in Z/5Z. -/
@[expose]
def addLabel (i j : Fin 5) : Fin 5 :=
  ⟨(i.val + j.val) % 5, Nat.mod_lt _ (by omega)⟩

/--
Model A: dominance addition.

The element with greater squared magnitude survives.
Equal magnitudes cause annihilation.
The annihilation state Z is neutral.
-/
@[expose]
noncomputable def add : PentaValue → PentaValue → PentaValue
  | none, b => b
  | a, none => a
  | some a, some b =>
    if magnitudeSq a > magnitudeSq b then some a
    else if magnitudeSq b > magnitudeSq a then some b else none

/--
Penta-Cayley multiplication.

Labels are added modulo five.
Scalar values are multiplied normally.
The annihilation state is absorbing.
-/
@[expose]
def mul : PentaValue → PentaValue → PentaValue
  | none, _ => none
  | _, none => none
  | some a, some b =>
    some
      { label := addLabel a.label b.label
        value := a.value * b.value
        value_nonneg := mul_nonneg a.value_nonneg b.value_nonneg }

/-- Every penta-number has nonnegative squared magnitude. -/
theorem magnitudeSq_nonneg (a : PentaNumber) : 0 ≤ magnitudeSq a := by exact sq_nonneg a.value

/-- The cyclic label operation is commutative. -/
theorem addLabel_comm (i j : Fin 5) : addLabel i j = addLabel j i := by
  apply Fin.ext
  simp [addLabel, Nat.add_comm]

/-- The cyclic label operation is associative. -/
theorem addLabel_assoc (i j k : Fin 5) : addLabel (addLabel i j) k = addLabel i (addLabel j k) := by
  apply Fin.ext
  simp only [addLabel]
  omega

end TiniOktavy.PentaPlicative
