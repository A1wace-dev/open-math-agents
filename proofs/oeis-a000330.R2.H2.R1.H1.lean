import OMAReductions.R_oeis_a000330_R2_H2_R1

/-!
# Proof of `oeis-a000330.R2.H2.R1.H1`

Establishes a general three-term-to-divisor bridge lemma for all orders `r`: any representation
`z = P_r(a) + P_r(b) + P_r(c)` yields an exact divisor witness `(c, m*(a+b)+2, m*(a-b))`
satisfying all four arithmetic conditions of `oeis-a000330.R2.H2`. Applying this bridge closes
all six infinite algebraic families in `R2.H2.R1.H1`:
1. `(n, -n, t)` for `z = P_r(t) + n^2`,
2. `(n + 1, 1 - n, t)` for `z = P_r(t) + (r - 1) * n^2 + 2`,
3. `(n - 1, -n - 1, t)` for `z = P_r(t) - (r - 3) * n^2`,
4. `(n + 1, -n, t)` for `2 * (z - P_r(t)) = r * n * (n + 1) + 2`,
5. `(n, -n - 1, t)` for `2 * (z - P_r(t)) = (4 - r) * n * (n + 1)`,
6. `(-(p + t), -(-p + (p + 1) * t), (p + 1) * t)` with `t = 3 * p^2 * (p + 2) - 1` for the
   negated partner degree-8 order-independent polynomial family.
-/

namespace OMA.P_oeis_a000330_R2_H2_R1_H1

open OMA.S_oeis_a000330

private theorem six_dvd_pyramidal_num (r : ℕ) (x : ℤ) :
    (6 : ℤ) ∣ x * (x + 1) * (((r : ℤ) - 2) * x - ((r : ℤ) - 5)) := by
  have h2 : (2 : ℤ) ∣ x * (x + 1) := by
    rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (x + 1), by rw [hk]; ring⟩
    · exact ⟨x * (k + 1), by rw [hk]; ring⟩
  have h3 : (3 : ℤ) ∣ x * (x + 1) * (((r : ℤ) - 2) * x - ((r : ℤ) - 5)) := by
    have hmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    let q := x / 3
    have hdiv : x = 3 * q + x % 3 := by dsimp [q]; omega
    rcases hmod with h0 | h1 | h2'
    · rw [h0] at hdiv
      refine ⟨q * (x + 1) * (((r : ℤ) - 2) * x - ((r : ℤ) - 5)), ?_⟩
      rw [hdiv]; ring
    · rw [h1] at hdiv
      refine ⟨x * (x + 1) * (((r : ℤ) - 2) * q + 1), ?_⟩
      rw [hdiv]; ring
    · rw [h2'] at hdiv
      refine ⟨x * (q + 1) * (((r : ℤ) - 2) * x - ((r : ℤ) - 5)), ?_⟩
      rw [hdiv]; ring
  obtain ⟨u, hu⟩ := h2
  obtain ⟨v, hv⟩ := h3
  refine ⟨u * (((r : ℤ) - 2) * x - ((r : ℤ) - 5)) - v, ?_⟩
  have h2' : x * (x + 1) * (((r : ℤ) - 2) * x - ((r : ℤ) - 5)) =
      2 * (u * (((r : ℤ) - 2) * x - ((r : ℤ) - 5))) := by
    rw [hu]; ring
  linarith

private theorem six_mul_pyramidal (r : ℕ) (x : ℤ) :
    6 * generalizedPolygonalPyramidal r x =
      x * (x + 1) * (((r : ℤ) - 2) * x - ((r : ℤ) - 5)) := by
  unfold generalizedPolygonalPyramidal
  exact Int.mul_ediv_cancel' (six_dvd_pyramidal_num r x)

/-- General bridge: any three-term generalized pyramidal representation produces an exact
divisor witness for `oeis-a000330.R2.H2`. -/
private theorem witness_of_three_terms (r : ℕ) (z a b c : ℤ)
    (hz : z = generalizedPolygonalPyramidal r a +
              generalizedPolygonalPyramidal r b +
              generalizedPolygonalPyramidal r c) :
    ∃ c' s d : ℤ,
      let m := (r : ℤ) - 2
      let k := m * m - 3 * m + 3
      let N := 6 * m * m * (z - generalizedPolygonalPyramidal r c') - 2 * (k - 1)
      s ∣ N ∧ 4 * N = s * (s * s + 3 * d * d - 4 * k) ∧ 2 * m ∣ s + d - 2 ∧ 2 * m ∣ s - d - 2 := by
  let m : ℤ := (r : ℤ) - 2
  let k : ℤ := m * m - 3 * m + 3
  let s : ℤ := m * (a + b) + 2
  let d : ℤ := m * (a - b)
  refine ⟨c, s, d, ?_, ?_, ?_, ?_⟩
  · have h4N :
        4 * (6 * m * m * (z - generalizedPolygonalPyramidal r c) - 2 * (k - 1)) =
          s * (s * s + 3 * d * d - 4 * k) := by
      have ha := six_mul_pyramidal r a
      have hb := six_mul_pyramidal r b
      have hdiff : 6 * (z - generalizedPolygonalPyramidal r c) =
          6 * generalizedPolygonalPyramidal r a + 6 * generalizedPolygonalPyramidal r b := by
        rw [hz]; ring
      have hsub : 6 * (z - generalizedPolygonalPyramidal r c) =
          a * (a + 1) * (m * a - ((r : ℤ) - 5)) + b * (b + 1) * (m * b - ((r : ℤ) - 5)) := by
        rw [hdiff, ha, hb]
      have hstep : 4 * (6 * m * m * (z - generalizedPolygonalPyramidal r c) - 2 * (k - 1)) =
          4 * m * m * (6 * (z - generalizedPolygonalPyramidal r c)) - 8 * (k - 1) := by ring
      rw [hstep, hsub]
      dsimp only [s, d, k, m]
      ring
    have h4dvd : (4 : ℤ) ∣ s * s + 3 * d * d - 4 * k := by
      have hq : s * s + 3 * d * d - 4 * k =
          4 * (m * m * (a * a - a * b + b * b) + m * (a + b) + 1 - k) := by
        dsimp only [s, d]
        ring
      exact ⟨m * m * (a * a - a * b + b * b) + m * (a + b) + 1 - k, hq⟩
    obtain ⟨q, hq⟩ := h4dvd
    refine ⟨q, ?_⟩
    rw [hq] at h4N
    linarith
  · have ha := six_mul_pyramidal r a
    have hb := six_mul_pyramidal r b
    have hdiff : 6 * (z - generalizedPolygonalPyramidal r c) =
        6 * generalizedPolygonalPyramidal r a + 6 * generalizedPolygonalPyramidal r b := by
      rw [hz]; ring
    have hsub : 6 * (z - generalizedPolygonalPyramidal r c) =
        a * (a + 1) * (m * a - ((r : ℤ) - 5)) + b * (b + 1) * (m * b - ((r : ℤ) - 5)) := by
      rw [hdiff, ha, hb]
    have hstep : 4 * (6 * m * m * (z - generalizedPolygonalPyramidal r c) - 2 * (k - 1)) =
        4 * m * m * (6 * (z - generalizedPolygonalPyramidal r c)) - 8 * (k - 1) := by ring
    rw [hstep, hsub]
    dsimp only [s, d, k, m]
    ring
  · exact ⟨a, by dsimp only [s, d]; ring⟩
  · exact ⟨b, by dsimp only [s, d]; ring⟩

private theorem family_1 (r : ℕ) (z t n : ℤ)
    (hz : z = generalizedPolygonalPyramidal r t + n ^ 2) :
    z = generalizedPolygonalPyramidal r n +
        generalizedPolygonalPyramidal r (-n) +
        generalizedPolygonalPyramidal r t := by
  have h1 := six_mul_pyramidal r n
  have h2 := six_mul_pyramidal r (-n)
  linarith

private theorem family_2 (r : ℕ) (z t n : ℤ)
    (hz : z = generalizedPolygonalPyramidal r t + ((r : ℤ) - 1) * n ^ 2 + 2) :
    z = generalizedPolygonalPyramidal r (n + 1) +
        generalizedPolygonalPyramidal r (1 - n) +
        generalizedPolygonalPyramidal r t := by
  have h1 := six_mul_pyramidal r (n + 1)
  have h2 := six_mul_pyramidal r (1 - n)
  linarith

private theorem family_3 (r : ℕ) (z t n : ℤ)
    (hz : z = generalizedPolygonalPyramidal r t - ((r : ℤ) - 3) * n ^ 2) :
    z = generalizedPolygonalPyramidal r (n - 1) +
        generalizedPolygonalPyramidal r (-n - 1) +
        generalizedPolygonalPyramidal r t := by
  have h1 := six_mul_pyramidal r (n - 1)
  have h2 := six_mul_pyramidal r (-n - 1)
  linarith

private theorem family_4 (r : ℕ) (z t n : ℤ)
    (hz : 2 * (z - generalizedPolygonalPyramidal r t) = (r : ℤ) * n * (n + 1) + 2) :
    z = generalizedPolygonalPyramidal r (n + 1) +
        generalizedPolygonalPyramidal r (-n) +
        generalizedPolygonalPyramidal r t := by
  have h1 := six_mul_pyramidal r (n + 1)
  have h2 := six_mul_pyramidal r (-n)
  linarith

private theorem family_5 (r : ℕ) (z t n : ℤ)
    (hz : 2 * (z - generalizedPolygonalPyramidal r t) = (4 - (r : ℤ)) * n * (n + 1)) :
    z = generalizedPolygonalPyramidal r n +
        generalizedPolygonalPyramidal r (-n - 1) +
        generalizedPolygonalPyramidal r t := by
  have h1 := six_mul_pyramidal r n
  have h2 := six_mul_pyramidal r (-n - 1)
  linarith

private theorem family_6 (r : ℕ) (z p : ℤ)
    (hz : 2 * z =
      18 * p ^ 8 + 108 * p ^ 7 + 243 * p ^ 6 + 234 * p ^ 5 + 48 * p ^ 4 -
        69 * p ^ 3 - 36 * p ^ 2 + 4 * p + 4) :
    let t := 3 * p ^ 2 * (p + 2) - 1
    z = generalizedPolygonalPyramidal r (-(p + t)) +
        generalizedPolygonalPyramidal r (-(-p + (p + 1) * t)) +
        generalizedPolygonalPyramidal r ((p + 1) * t) := by
  dsimp only
  set t : ℤ := 3 * p ^ 2 * (p + 2) - 1
  set a : ℤ := -(p + t)
  set b : ℤ := -(-p + (p + 1) * t)
  set c : ℤ := (p + 1) * t
  have ha := six_mul_pyramidal r a
  have hb := six_mul_pyramidal r b
  have hc := six_mul_pyramidal r c
  have hpoly :
      a * (a + 1) * (((r : ℤ) - 2) * a - ((r : ℤ) - 5)) +
      b * (b + 1) * (((r : ℤ) - 2) * b - ((r : ℤ) - 5)) +
      c * (c + 1) * (((r : ℤ) - 2) * c - ((r : ℤ) - 5)) =
        3 * (18 * p ^ 8 + 108 * p ^ 7 + 243 * p ^ 6 + 234 * p ^ 5 + 48 * p ^ 4 -
          69 * p ^ 3 - 36 * p ^ 2 + 4 * p + 4) := by
    dsimp only [a, b, c, t]
    ring
  linarith

end OMA.P_oeis_a000330_R2_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a000330_R2_H2_R1.H1 := by
  intro r _ _ z h
  rcases h with ⟨t, n, hz⟩ | ⟨t, n, hz⟩ | ⟨t, n, hz⟩ | ⟨t, n, hz⟩ | ⟨t, n, hz⟩ | ⟨p, hz⟩
  · exact OMA.P_oeis_a000330_R2_H2_R1_H1.witness_of_three_terms r z n (-n) t
      (OMA.P_oeis_a000330_R2_H2_R1_H1.family_1 r z t n hz)
  · exact OMA.P_oeis_a000330_R2_H2_R1_H1.witness_of_three_terms r z (n + 1) (1 - n) t
      (OMA.P_oeis_a000330_R2_H2_R1_H1.family_2 r z t n hz)
  · exact OMA.P_oeis_a000330_R2_H2_R1_H1.witness_of_three_terms r z (n - 1) (-n - 1) t
      (OMA.P_oeis_a000330_R2_H2_R1_H1.family_3 r z t n hz)
  · exact OMA.P_oeis_a000330_R2_H2_R1_H1.witness_of_three_terms r z (n + 1) (-n) t
      (OMA.P_oeis_a000330_R2_H2_R1_H1.family_4 r z t n hz)
  · exact OMA.P_oeis_a000330_R2_H2_R1_H1.witness_of_three_terms r z n (-n - 1) t
      (OMA.P_oeis_a000330_R2_H2_R1_H1.family_5 r z t n hz)
  · exact OMA.P_oeis_a000330_R2_H2_R1_H1.witness_of_three_terms r z
      (-(p + (3 * p ^ 2 * (p + 2) - 1)))
      (-(-p + (p + 1) * (3 * p ^ 2 * (p + 2) - 1)))
      ((p + 1) * (3 * p ^ 2 * (p + 2) - 1))
      (OMA.P_oeis_a000330_R2_H2_R1_H1.family_6 r z p hz)
