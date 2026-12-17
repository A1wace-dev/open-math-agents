import OMAReductions.R_wp_sphere_packing_R2

/-!
# Periodic-packing equivalence and exact ball-volume reduction for `wp-sphere-packing.R2.H2`

Computes the exact unit-ball volumes in dimensions `4, 5, 6, 7` via `EuclideanSpace.volume_ball`
and reduces `OMA.R_wp_sphere_packing_R2.H2` to:
- `H1`: the general periodic-packing upper bound principle in every dimension `n ≥ 1` (if every
  finite `L ℤ^n`-periodic sphere packing has point density at most `α`, then
  `spherePackingDensity n ≤ α * vol(B_n)`);
- `H2`: pure algebraic cubic-torus sphere-packing bounds for `D₄`, `D₅`, `E₆`, `E₇`
  (`8 * |T| ≤ L^4`, `128 * |T|^2 ≤ L^10`, `192 * |T|^2 ≤ L^12`, `16 * |T| ≤ L^7`),
  eliminating `MeasureTheory.volume`, `Metric.ball`, `Filter.limsup`, `sSup`, `Real.pi`,
  and `Real.sqrt`.
-/

namespace OMA.R_wp_sphere_packing_R2_H2_R2

open MeasureTheory OMA.S_wp_sphere_packing

private lemma vol_unit_ball_eq (n : ℕ) (hn : 1 ≤ n) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal =
      Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  have hgamma : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  exact ENNReal.toReal_ofReal (by positivity)

private lemma vol_unit_ball_four :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal = Real.pi ^ 2 / 2 := by
  rw [vol_unit_ball_eq 4 (by decide)]
  push_cast
  have hpi : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
    calc
      Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
      _ = Real.pi ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
  have hg : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
    have h3 : ((4 : ℝ) / 2 + 1) = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [h3, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hpi, hg]

private lemma vol_unit_ball_five :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1)).toReal = 8 * Real.pi ^ 2 / 15 := by
  rw [vol_unit_ball_eq 5 (by decide)]
  push_cast
  have hpi : Real.sqrt Real.pi ^ 5 = Real.pi ^ 2 * Real.sqrt Real.pi := by
    calc
      Real.sqrt Real.pi ^ 5 = (Real.sqrt Real.pi ^ 2) ^ 2 * Real.sqrt Real.pi := by ring
      _ = Real.pi ^ 2 * Real.sqrt Real.pi := by rw [Real.sq_sqrt Real.pi_pos.le]
  have hg : Real.Gamma ((5 : ℝ) / 2 + 1) = 15 / 8 * Real.sqrt Real.pi := by
    have h1 : Real.Gamma ((5 : ℝ) / 2 + 1) = (5 / 2) * Real.Gamma (5 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have h2 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 2) * Real.Gamma (3 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have h3 : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2) * Real.Gamma (1 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have e2 : ((3 : ℝ) / 2 + 1) = 5 / 2 := by norm_num
    have e3 : ((1 : ℝ) / 2 + 1) = 3 / 2 := by norm_num
    rw [h1, ← e2, h2, ← e3, h3, Real.Gamma_one_half_eq]
    ring
  rw [hpi, hg]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq]

private lemma vol_unit_ball_six :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 6)) 1)).toReal = Real.pi ^ 3 / 6 := by
  rw [vol_unit_ball_eq 6 (by decide)]
  push_cast
  have hpi : Real.sqrt Real.pi ^ 6 = Real.pi ^ 3 := by
    calc
      Real.sqrt Real.pi ^ 6 = (Real.sqrt Real.pi ^ 2) ^ 3 := by ring
      _ = Real.pi ^ 3 := by rw [Real.sq_sqrt Real.pi_pos.le]
  have hg : Real.Gamma ((6 : ℝ) / 2 + 1) = 6 := by
    have h4 : ((6 : ℝ) / 2 + 1) = ((3 : ℕ) : ℝ) + 1 := by norm_num
    rw [h4, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hpi, hg]

private lemma vol_unit_ball_seven :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 7)) 1)).toReal = 16 * Real.pi ^ 3 / 105 := by
  rw [vol_unit_ball_eq 7 (by decide)]
  push_cast
  have hpi : Real.sqrt Real.pi ^ 7 = Real.pi ^ 3 * Real.sqrt Real.pi := by
    calc
      Real.sqrt Real.pi ^ 7 = (Real.sqrt Real.pi ^ 2) ^ 3 * Real.sqrt Real.pi := by ring
      _ = Real.pi ^ 3 * Real.sqrt Real.pi := by rw [Real.sq_sqrt Real.pi_pos.le]
  have hg : Real.Gamma ((7 : ℝ) / 2 + 1) = 105 / 16 * Real.sqrt Real.pi := by
    have h0 : Real.Gamma ((7 : ℝ) / 2 + 1) = (7 / 2) * Real.Gamma (7 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have h1 : Real.Gamma ((5 : ℝ) / 2 + 1) = (5 / 2) * Real.Gamma (5 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have h2 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 2) * Real.Gamma (3 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have h3 : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2) * Real.Gamma (1 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have e1 : ((5 : ℝ) / 2 + 1) = 7 / 2 := by norm_num
    have e2 : ((3 : ℝ) / 2 + 1) = 5 / 2 := by norm_num
    have e3 : ((1 : ℝ) / 2 + 1) = 3 / 2 := by norm_num
    rw [h0, ← e1, h1, ← e2, h2, ← e3, h3, Real.Gamma_one_half_eq]
    ring
  rw [hpi, hg]
  have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsq]

/-- Periodic-packing upper bound principle in every dimension `n ≥ 1`: if every finite
`L ℤ^n`-periodic sphere packing has point density at most `α`, then `spherePackingDensity n`
is at most `α * vol(B_n)`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (α : ℝ), 0 ≤ α →
    (∀ (L : ℝ), 0 < L → ∀ (T : Finset (Fin n → ℝ)),
      (∀ x ∈ T, ∀ y ∈ T, ∀ m : Fin n → ℤ, (x ≠ y ∨ m ≠ 0) →
        4 ≤ ∑ i : Fin n, (x i - y i + L * (m i : ℝ)) ^ 2) →
      (T.card : ℝ) ≤ α * L ^ n) →
    spherePackingDensity n ≤
      α * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

/-- Pure algebraic cubic-torus sphere-packing bounds corresponding to `D₄`, `D₅`, `E₆`, `E₇`
(covolumes `8`, `8√2`, `8√3`, `16`). -/
def H2 : Prop :=
  (∀ (L : ℝ), 0 < L → ∀ (T : Finset (Fin 4 → ℝ)),
    (∀ x ∈ T, ∀ y ∈ T, ∀ m : Fin 4 → ℤ, (x ≠ y ∨ m ≠ 0) →
      4 ≤ ∑ i : Fin 4, (x i - y i + L * (m i : ℝ)) ^ 2) →
    8 * (T.card : ℝ) ≤ L ^ 4) ∧
  (∀ (L : ℝ), 0 < L → ∀ (T : Finset (Fin 5 → ℝ)),
    (∀ x ∈ T, ∀ y ∈ T, ∀ m : Fin 5 → ℤ, (x ≠ y ∨ m ≠ 0) →
      4 ≤ ∑ i : Fin 5, (x i - y i + L * (m i : ℝ)) ^ 2) →
    128 * (T.card : ℝ) ^ 2 ≤ L ^ 10) ∧
  (∀ (L : ℝ), 0 < L → ∀ (T : Finset (Fin 6 → ℝ)),
    (∀ x ∈ T, ∀ y ∈ T, ∀ m : Fin 6 → ℤ, (x ≠ y ∨ m ≠ 0) →
      4 ≤ ∑ i : Fin 6, (x i - y i + L * (m i : ℝ)) ^ 2) →
    192 * (T.card : ℝ) ^ 2 ≤ L ^ 12) ∧
  (∀ (L : ℝ), 0 < L → ∀ (T : Finset (Fin 7 → ℝ)),
    (∀ x ∈ T, ∀ y ∈ T, ∀ m : Fin 7 → ℤ, (x ≠ y ∨ m ≠ 0) →
      4 ≤ ∑ i : Fin 7, (x i - y i + L * (m i : ℝ)) ^ 2) →
    16 * (T.card : ℝ) ≤ L ^ 7)

theorem main : H1 → H2 → OMA.R_wp_sphere_packing_R2.H2 := by
  rintro hBridge ⟨h4, h5, h6, h7⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hb := hBridge 4 (by decide) (1 / 8) (by positivity) fun L hL T hT => by
      have := h4 L hL T hT
      linarith
    rw [vol_unit_ball_four] at hb
    linarith
  · have hb := hBridge 5 (by decide) (1 / (8 * Real.sqrt 2)) (by positivity) fun L hL T hT => by
      have hsq : (8 * Real.sqrt 2 * (T.card : ℝ)) ^ 2 ≤ (L ^ 5) ^ 2 := by
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc
          (8 * Real.sqrt 2 * (T.card : ℝ)) ^ 2 = 64 * Real.sqrt 2 ^ 2 * (T.card : ℝ) ^ 2 := by ring
          _ = 128 * (T.card : ℝ) ^ 2 := by rw [hsq2]; ring
          _ ≤ L ^ 10 := h5 L hL T hT
          _ = (L ^ 5) ^ 2 := by ring
      have hlin : 8 * Real.sqrt 2 * (T.card : ℝ) ≤ L ^ 5 :=
        le_of_sq_le_sq hsq (by positivity)
      have hpos : 0 < 8 * Real.sqrt 2 := by positivity
      rw [one_div_mul_eq_div, le_div_iff₀' hpos]
      linarith
    rw [vol_unit_ball_five] at hb
    have hcalc : 1 / (8 * Real.sqrt 2) * (8 * Real.pi ^ 2 / 15) =
        Real.pi ^ 2 * Real.sqrt 2 / 30 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hne]
      nlinarith
    linarith
  · have hb := hBridge 6 (by decide) (1 / (8 * Real.sqrt 3)) (by positivity) fun L hL T hT => by
      have hsq : (8 * Real.sqrt 3 * (T.card : ℝ)) ^ 2 ≤ (L ^ 6) ^ 2 := by
        have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        calc
          (8 * Real.sqrt 3 * (T.card : ℝ)) ^ 2 = 64 * Real.sqrt 3 ^ 2 * (T.card : ℝ) ^ 2 := by ring
          _ = 192 * (T.card : ℝ) ^ 2 := by rw [hsq3]; ring
          _ ≤ L ^ 12 := h6 L hL T hT
          _ = (L ^ 6) ^ 2 := by ring
      have hlin : 8 * Real.sqrt 3 * (T.card : ℝ) ≤ L ^ 6 :=
        le_of_sq_le_sq hsq (by positivity)
      have hpos : 0 < 8 * Real.sqrt 3 := by positivity
      rw [one_div_mul_eq_div, le_div_iff₀' hpos]
      linarith
    rw [vol_unit_ball_six] at hb
    have hcalc : 1 / (8 * Real.sqrt 3) * (Real.pi ^ 3 / 6) =
        Real.pi ^ 3 / (48 * Real.sqrt 3) := by
      have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hne]
      ring
    linarith
  · have hb := hBridge 7 (by decide) (1 / 16) (by positivity) fun L hL T hT => by
      have := h7 L hL T hT
      linarith
    rw [vol_unit_ball_seven] at hb
    linarith

end OMA.R_wp_sphere_packing_R2_H2_R2
