import OMAReductions.R_oeis_a000330_R2

/-!
# Reduction of `oeis-a000330.R2.H2`

Splits the nonsquare-order divisor-search target `oeis-a000330.R2.H2` into:
- `H1`: six explicit infinite algebraic families of targets `(r, z)` valid for every order
  `r ≥ 3` (`r ≠ 4`):
  1. shifted squares `z = P_r(t) + n^2`,
  2. shifted positive quadratic `z = P_r(t) + (r - 1) * n^2 + 2`,
  3. shifted negative quadratic `z = P_r(t) - (r - 3) * n^2`,
  4. shifted positive triangular multiples `2 * (z - P_r(t)) = r * n * (n + 1) + 2`,
  5. shifted negative triangular multiples `2 * (z - P_r(t)) = (4 - r) * n * (n + 1)`,
  6. the negated partner degree-8 uniform order-independent family
     `2 * z = 18*p^8 + 108*p^7 + 243*p^6 + 234*p^5 + 48*p^4 - 69*p^3 - 36*p^2 + 4*p + 4`.
- `H2`: remaining nonsquare-order targets outside all six families as well as one-term targets
  and the original degree-8 family of `R2`.
-/

namespace OMA.R_oeis_a000330_R2_H2_R1

open OMA.S_oeis_a000330

/-- The six explicit infinite algebraic families resolved by `R2.H2.R1.H1`. -/
def H1 : Prop :=
  ∀ r : Nat, 3 ≤ r → r ≠ 4 → ∀ z : Int,
    ((∃ t n : Int, z = generalizedPolygonalPyramidal r t + n ^ 2) ∨
      (∃ t n : Int, z = generalizedPolygonalPyramidal r t + ((r : Int) - 1) * n ^ 2 + 2) ∨
      (∃ t n : Int, z = generalizedPolygonalPyramidal r t - ((r : Int) - 3) * n ^ 2) ∨
      (∃ t n : Int, 2 * (z - generalizedPolygonalPyramidal r t) = (r : Int) * n * (n + 1) + 2) ∨
      (∃ t n : Int, 2 * (z - generalizedPolygonalPyramidal r t) = (4 - (r : Int)) * n * (n + 1)) ∨
      (∃ p : Int, 2 * z =
        18 * p ^ 8 + 108 * p ^ 7 + 243 * p ^ 6 + 234 * p ^ 5 + 48 * p ^ 4 -
          69 * p ^ 3 - 36 * p ^ 2 + 4 * p + 4)) →
    ∃ c s d : Int,
      let m := (r : Int) - 2
      let k := m * m - 3 * m + 3
      let N := 6 * m * m * (z - generalizedPolygonalPyramidal r c) - 2 * (k - 1)
      s ∣ N ∧ 4 * N = s * (s * s + 3 * d * d - 4 * k) ∧ 2 * m ∣ s + d - 2 ∧ 2 * m ∣ s - d - 2

/-- Residual nonsquare-order targets excluding one-term targets, the `R2` degree-8 family,
and all six families of `H1`. -/
def H2 : Prop :=
  ∀ r : Nat, 3 ≤ r → r ≠ 4 → ∀ z : Int,
    (∀ t : Int, z ≠ generalizedPolygonalPyramidal r t) →
    (∀ p : Int, 2 * z ≠
      18 * p ^ 8 + 108 * p ^ 7 + 243 * p ^ 6 + 234 * p ^ 5 + 48 * p ^ 4 -
        63 * p ^ 3 - 24 * p ^ 2 + 4 * p + 2) →
    ¬ ((∃ t n : Int, z = generalizedPolygonalPyramidal r t + n ^ 2) ∨
      (∃ t n : Int, z = generalizedPolygonalPyramidal r t + ((r : Int) - 1) * n ^ 2 + 2) ∨
      (∃ t n : Int, z = generalizedPolygonalPyramidal r t - ((r : Int) - 3) * n ^ 2) ∨
      (∃ t n : Int, 2 * (z - generalizedPolygonalPyramidal r t) = (r : Int) * n * (n + 1) + 2) ∨
      (∃ t n : Int, 2 * (z - generalizedPolygonalPyramidal r t) = (4 - (r : Int)) * n * (n + 1)) ∨
      (∃ p : Int, 2 * z =
        18 * p ^ 8 + 108 * p ^ 7 + 243 * p ^ 6 + 234 * p ^ 5 + 48 * p ^ 4 -
          69 * p ^ 3 - 36 * p ^ 2 + 4 * p + 4)) →
    ∃ c s d : Int,
      let m := (r : Int) - 2
      let k := m * m - 3 * m + 3
      let N := 6 * m * m * (z - generalizedPolygonalPyramidal r c) - 2 * (k - 1)
      s ∣ N ∧ 4 * N = s * (s * s + 3 * d * d - 4 * k) ∧ 2 * m ∣ s + d - 2 ∧ 2 * m ∣ s - d - 2

theorem main : H1 → H2 → OMA.R_oeis_a000330_R2.H2 := by
  intro h1 h2 r hr hne4 z h1t hfam
  by_cases hC :
      (∃ t n : Int, z = generalizedPolygonalPyramidal r t + n ^ 2) ∨
      (∃ t n : Int, z = generalizedPolygonalPyramidal r t + ((r : Int) - 1) * n ^ 2 + 2) ∨
      (∃ t n : Int, z = generalizedPolygonalPyramidal r t - ((r : Int) - 3) * n ^ 2) ∨
      (∃ t n : Int, 2 * (z - generalizedPolygonalPyramidal r t) = (r : Int) * n * (n + 1) + 2) ∨
      (∃ t n : Int, 2 * (z - generalizedPolygonalPyramidal r t) = (4 - (r : Int)) * n * (n + 1)) ∨
      (∃ p : Int, 2 * z =
        18 * p ^ 8 + 108 * p ^ 7 + 243 * p ^ 6 + 234 * p ^ 5 + 48 * p ^ 4 -
          69 * p ^ 3 - 36 * p ^ 2 + 4 * p + 4)
  · exact h1 r hr hne4 z hC
  · exact h2 r hr hne4 z h1t hfam hC

end OMA.R_oeis_a000330_R2_H2_R1
