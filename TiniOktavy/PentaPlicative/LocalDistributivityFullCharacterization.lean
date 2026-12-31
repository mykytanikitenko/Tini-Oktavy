module

public import Mathlib
public import TiniOktavy.PentaPlicative.LocalDistributivityCharacterization
public import TiniOktavy.PentaPlicative.Operations

public section

namespace TiniOktavy.PentaPlicative

/-!
# Full Characterization of Local Distributivity

Necessary and sufficient conditions for local left and
right distributivity over three present penta-numbers.

The foundational operations remain unchanged.

The annihilation state none remains distinct from
present elements whose scalar value is zero.
-/

/-!
## Auxiliary scalar lemmas
-/

/-- Strict ordering of squares for nonnegative reals. -/
theorem sq_lt_sq_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) : x ^ 2 < y ^ 2 := by
  nlinarith [sq_nonneg (y - x)]

/-- Products by a zero scalar have equal squared magnitudes. -/
theorem zero_product_magnitudes (x y z : PentaNumber) (hx : x.value = 0) :
    magnitudeSq
        { label := addLabel x.label y.label
          value := x.value * y.value
          value_nonneg := mul_nonneg x.value_nonneg y.value_nonneg } =
      magnitudeSq
        { label := addLabel x.label z.label
          value := x.value * z.value
          value_nonneg := mul_nonneg x.value_nonneg z.value_nonneg } := by
  simp [magnitudeSq, hx]

/-!
## Left local distributivity
-/

/--
Left local distributivity holds exactly when the left
multiplier has positive scalar value or the two right
operands have equal scalar values.
-/
theorem left_local_distributive_iff (x y z : PentaNumber) :
    LeftLocalDistributive (some x) (some y) (some z) ↔ x.value > 0 ∨ y.value = z.value := by
  constructor
  · intro h
    change
      mul (some x) (add (some y) (some z)) =
        add (mul (some x) (some y)) (mul (some x) (some z)) at h
    by_contra hn
    push Not at hn
    obtain ⟨hx, hyz⟩ := hn
    have hxzero : x.value = 0 := by linarith [x.value_nonneg]
    rcases lt_or_gt_of_ne hyz with hlt | hgt
    · rw [add_some_eq_right y z hlt] at h
      simp [mul, add, magnitudeSq, hxzero] at h
    · rw [add_some_eq_left y z hgt] at h
      simp [mul, add, magnitudeSq, hxzero] at h
  · intro h
    rcases h with hx | hyz
    · have hxpos : 0 < x.value := hx
      by_cases hlt : y.value < z.value
      · have hprod : x.value * y.value < x.value * z.value := mul_lt_mul_of_pos_left hlt hxpos
        change
          mul (some x) (add (some y) (some z)) = add (mul (some x) (some y)) (mul (some x) (some z))
        rw [add_some_eq_right y z hlt]
        simp only [mul]
        exact
          (add_some_eq_right
              { label := addLabel x.label y.label
                value := x.value * y.value
                value_nonneg := mul_nonneg x.value_nonneg y.value_nonneg }
              { label := addLabel x.label z.label
                value := x.value * z.value
                value_nonneg := mul_nonneg x.value_nonneg z.value_nonneg } hprod).symm
      · by_cases hgt : z.value < y.value
        · have hprod : x.value * z.value < x.value * y.value := mul_lt_mul_of_pos_left hgt hxpos
          change
            mul (some x) (add (some y) (some z)) =
              add (mul (some x) (some y)) (mul (some x) (some z))
          rw [add_some_eq_left y z hgt]
          simp only [mul]
          exact
            (add_some_eq_left
                { label := addLabel x.label y.label
                  value := x.value * y.value
                  value_nonneg := mul_nonneg x.value_nonneg y.value_nonneg }
                { label := addLabel x.label z.label
                  value := x.value * z.value
                  value_nonneg := mul_nonneg x.value_nonneg z.value_nonneg } hprod).symm
        · have heq : y.value = z.value := by
            apply le_antisymm
            · exact le_of_not_gt hgt
            · exact le_of_not_gt hlt
          have hsq : magnitudeSq y = magnitudeSq z := by simp [magnitudeSq, heq]
          change
            mul (some x) (add (some y) (some z)) =
              add (mul (some x) (some y)) (mul (some x) (some z))
          rw [equal_magnitude_annihilation y z hsq]
          simp only [mul]
          have hprod :
            magnitudeSq
                { label := addLabel x.label y.label
                  value := x.value * y.value
                  value_nonneg := mul_nonneg x.value_nonneg y.value_nonneg } =
              magnitudeSq
                { label := addLabel x.label z.label
                  value := x.value * z.value
                  value_nonneg := mul_nonneg x.value_nonneg z.value_nonneg } := by
            simp [magnitudeSq, heq]
          exact
            (equal_magnitude_annihilation
                { label := addLabel x.label y.label
                  value := x.value * y.value
                  value_nonneg := mul_nonneg x.value_nonneg y.value_nonneg }
                { label := addLabel x.label z.label
                  value := x.value * z.value
                  value_nonneg := mul_nonneg x.value_nonneg z.value_nonneg } hprod).symm
    · have heq : y.value = z.value := hyz
      have hsq : magnitudeSq y = magnitudeSq z := by simp [magnitudeSq, heq]
      change
        mul (some x) (add (some y) (some z)) = add (mul (some x) (some y)) (mul (some x) (some z))
      rw [equal_magnitude_annihilation y z hsq]
      simp only [mul]
      have hprod :
        magnitudeSq
            { label := addLabel x.label y.label
              value := x.value * y.value
              value_nonneg := mul_nonneg x.value_nonneg y.value_nonneg } =
          magnitudeSq
            { label := addLabel x.label z.label
              value := x.value * z.value
              value_nonneg := mul_nonneg x.value_nonneg z.value_nonneg } := by
        simp [magnitudeSq, heq]
      exact
        (equal_magnitude_annihilation
            { label := addLabel x.label y.label
              value := x.value * y.value
              value_nonneg := mul_nonneg x.value_nonneg y.value_nonneg }
            { label := addLabel x.label z.label
              value := x.value * z.value
              value_nonneg := mul_nonneg x.value_nonneg z.value_nonneg } hprod).symm

/-!
## Right local distributivity
-/

/--
Right local distributivity holds exactly when the right
multiplier has positive scalar value or the two left
operands have equal scalar values.
-/
theorem right_local_distributive_iff (x y z : PentaNumber) :
    RightLocalDistributive (some x) (some y) (some z) ↔ z.value > 0 ∨ x.value = y.value := by
  constructor
  · intro h
    change
      mul (add (some x) (some y)) (some z) =
        add (mul (some x) (some z)) (mul (some y) (some z)) at h
    by_contra hn
    push Not at hn
    obtain ⟨hz, hxy⟩ := hn
    have hzzero : z.value = 0 := by linarith [z.value_nonneg]
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · rw [add_some_eq_right x y hlt] at h
      simp [mul, add, magnitudeSq, hzzero] at h
    · rw [add_some_eq_left x y hgt] at h
      simp [mul, add, magnitudeSq, hzzero] at h
  · intro h
    rcases h with hz | hxy
    · have hzpos : 0 < z.value := hz
      by_cases hlt : x.value < y.value
      · have hprod : x.value * z.value < y.value * z.value := mul_lt_mul_of_pos_right hlt hzpos
        change
          mul (add (some x) (some y)) (some z) = add (mul (some x) (some z)) (mul (some y) (some z))
        rw [add_some_eq_right x y hlt]
        simp only [mul]
        exact
          (add_some_eq_right
              { label := addLabel x.label z.label
                value := x.value * z.value
                value_nonneg := mul_nonneg x.value_nonneg z.value_nonneg }
              { label := addLabel y.label z.label
                value := y.value * z.value
                value_nonneg := mul_nonneg y.value_nonneg z.value_nonneg } hprod).symm
      · by_cases hgt : y.value < x.value
        · have hprod : y.value * z.value < x.value * z.value := mul_lt_mul_of_pos_right hgt hzpos
          change
            mul (add (some x) (some y)) (some z) =
              add (mul (some x) (some z)) (mul (some y) (some z))
          rw [add_some_eq_left x y hgt]
          simp only [mul]
          exact
            (add_some_eq_left
                { label := addLabel x.label z.label
                  value := x.value * z.value
                  value_nonneg := mul_nonneg x.value_nonneg z.value_nonneg }
                { label := addLabel y.label z.label
                  value := y.value * z.value
                  value_nonneg := mul_nonneg y.value_nonneg z.value_nonneg } hprod).symm
        · have heq : x.value = y.value := by
            apply le_antisymm
            · exact le_of_not_gt hgt
            · exact le_of_not_gt hlt
          have hsq : magnitudeSq x = magnitudeSq y := by simp [magnitudeSq, heq]
          change
            mul (add (some x) (some y)) (some z) =
              add (mul (some x) (some z)) (mul (some y) (some z))
          rw [equal_magnitude_annihilation x y hsq]
          simp only [mul]
          have hprod :
            magnitudeSq
                { label := addLabel x.label z.label
                  value := x.value * z.value
                  value_nonneg := mul_nonneg x.value_nonneg z.value_nonneg } =
              magnitudeSq
                { label := addLabel y.label z.label
                  value := y.value * z.value
                  value_nonneg := mul_nonneg y.value_nonneg z.value_nonneg } := by
            simp [magnitudeSq, heq]
          exact
            (equal_magnitude_annihilation
                { label := addLabel x.label z.label
                  value := x.value * z.value
                  value_nonneg := mul_nonneg x.value_nonneg z.value_nonneg }
                { label := addLabel y.label z.label
                  value := y.value * z.value
                  value_nonneg := mul_nonneg y.value_nonneg z.value_nonneg } hprod).symm
    · have heq : x.value = y.value := hxy
      have hsq : magnitudeSq x = magnitudeSq y := by simp [magnitudeSq, heq]
      change
        mul (add (some x) (some y)) (some z) = add (mul (some x) (some z)) (mul (some y) (some z))
      rw [equal_magnitude_annihilation x y hsq]
      simp only [mul]
      have hprod :
        magnitudeSq
            { label := addLabel x.label z.label
              value := x.value * z.value
              value_nonneg := mul_nonneg x.value_nonneg z.value_nonneg } =
          magnitudeSq
            { label := addLabel y.label z.label
              value := y.value * z.value
              value_nonneg := mul_nonneg y.value_nonneg z.value_nonneg } := by
        simp [magnitudeSq, heq]
      exact
        (equal_magnitude_annihilation
            { label := addLabel x.label z.label
              value := x.value * z.value
              value_nonneg := mul_nonneg x.value_nonneg z.value_nonneg }
            { label := addLabel y.label z.label
              value := y.value * z.value
              value_nonneg := mul_nonneg y.value_nonneg z.value_nonneg } hprod).symm

end TiniOktavy.PentaPlicative
