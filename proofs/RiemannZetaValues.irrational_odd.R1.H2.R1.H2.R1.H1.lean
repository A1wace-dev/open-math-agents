import OMAReductions.R_RiemannZetaValues_irrational_odd_R1_H2_R1_H2_R1

-- Proof of RiemannZetaValues.irrational_odd.R1.H2.R1.H2.R1.H1
-- Credit: @A1wace-dev

/-
# Proof of `RiemannZetaValues.irrational_odd.R1.H2.R1.H2.R1.H1`

We prove the elementary telescoping tail bound
`0 ≤ (∑' n : ℕ, 1 / (n + 1)^5) - (∑ n ∈ Finset.range N, 1 / (n + 1)^5) ≤ 1 / (4 * N^4)`
for all `N ≥ 1` using `Real.summable_nat_pow_inv`, `Summable.sum_add_tsum_nat_add`, and
`Real.tsum_le_of_sum_range_le`, then transfer the pure-`ℚ` finite-truncation inequalities to the
real `tsum` target via triangle inequalities.
-/

open scoped BigOperators

private lemma summable_inv_add_one_pow_five :
    Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 5) := by
  have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ 5)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have h1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 5)⁻¹) :=
    (summable_nat_add_iff 1).mpr h0
  refine h1.congr fun n => ?_
  push_cast
  rw [one_div]

private lemma term_le_telescope {x : ℝ} (hx : 1 ≤ x) :
    (1 : ℝ) / (x + 1) ^ 5 ≤ (1 : ℝ) / (4 * x ^ 4) - (1 : ℝ) / (4 * (x + 1) ^ 4) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff :
      (1 * (4 * (x + 1) ^ 4) - 4 * x ^ 4 * 1) * (x + 1) ^ 5 -
        1 * (4 * x ^ 4 * (4 * (x + 1) ^ 4)) =
      4 * (x + 1) ^ 4 * (10 * x ^ 3 + 10 * x ^ 2 + 5 * x + 1) := by
    ring
  have hpos : 0 ≤ 4 * (x + 1) ^ 4 * (10 * x ^ 3 + 10 * x ^ 2 + 5 * x + 1) := by positivity
  linarith

private lemma tail_bound_zeta_five {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) -
        (∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) ∧
    (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) -
        (∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) ≤
      (1 : ℝ) / (4 * (N : ℝ) ^ 4) := by
  have hsplit :
      (∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) +
        (∑' k : ℕ, (1 : ℝ) / (((k + N : ℕ) : ℝ) + 1) ^ 5) =
      ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5 :=
    summable_inv_add_one_pow_five.sum_add_tsum_nat_add N
  have htail_eq :
      (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) -
        (∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) =
      ∑' k : ℕ, (1 : ℝ) / (((k + N : ℕ) : ℝ) + 1) ^ 5 := by
    linarith
  rw [htail_eq]
  refine ⟨tsum_nonneg fun k => by positivity, ?_⟩
  refine Real.tsum_le_of_sum_range_le (fun k => by positivity) fun M => ?_
  let f : ℕ → ℝ := fun k => (1 : ℝ) / (4 * ((k + N : ℕ) : ℝ) ^ 4)
  have hterm : ∀ k ∈ Finset.range M,
      (1 : ℝ) / (((k + N : ℕ) : ℝ) + 1) ^ 5 ≤ f k - f (k + 1) := by
    intro k _
    have hx : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + N by omega)
    have h1 := term_le_telescope hx
    have hcast : (((k + 1 + N : ℕ) : ℝ)) = ((k + N : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    dsimp only [f]
    rw [hcast]
    exact h1
  have htele : ∑ k ∈ Finset.range M, (f k - f (k + 1)) = f 0 - f M :=
    Finset.sum_range_sub' f M
  have hfM : 0 ≤ f M := by dsimp only [f]; positivity
  have hf0 : f 0 = (1 : ℝ) / (4 * (N : ℝ) ^ 4) := by
    dsimp only [f]
    simp
  calc ∑ k ∈ Finset.range M, (1 : ℝ) / (((k + N : ℕ) : ℝ) + 1) ^ 5
      ≤ ∑ k ∈ Finset.range M, (f k - f (k + 1)) := Finset.sum_le_sum hterm
    _ = f 0 - f M := htele
    _ ≤ f 0 := by linarith
    _ = (1 : ℝ) / (4 * (N : ℝ) ^ 4) := hf0

theorem OMA.solution :
    OMA.R_RiemannZetaValues_irrational_odd_R1_H2_R1_H2_R1.H1 := by
  intro h2 m
  obtain ⟨p, q, N, hq, hN, hlo, hhi⟩ := h2 m
  refine ⟨p, q, ?_, ?_⟩
  · let S : ℚ := ∑ n ∈ Finset.range N, (1 : ℚ) / (((n : ℚ) + 1) ^ 5)
    have hS_real : (S : ℝ) = ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1) ^ 5 := by
      dsimp only [S]
      push_cast
      rfl
    have hlo_real : (q : ℝ) / (4 * (N : ℝ) ^ 4) < |(q : ℝ) * (S : ℝ) - (p : ℝ)| := by
      have hcast : (((q : ℚ) / (4 * (N : ℚ) ^ 4) : ℚ) : ℝ) <
          ((|(q : ℚ) * S - (p : ℚ)| : ℚ) : ℝ) := Rat.cast_lt.mpr hlo
      simpa using hcast
    obtain ⟨htail0, htail_le⟩ := tail_bound_zeta_five hN
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    let tail : ℝ := (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) - (S : ℝ)
    have htail_eq :
        ((q : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) - (p : ℝ)) -
          ((q : ℝ) * (S : ℝ) - (p : ℝ)) = (q : ℝ) * tail := by
      dsimp only [tail]
      ring
    have hqtail_nonneg : 0 ≤ (q : ℝ) * tail := by
      dsimp only [tail]
      rw [hS_real]
      exact mul_nonneg hq_pos.le htail0
    have hqtail_le : (q : ℝ) * tail ≤ (q : ℝ) / (4 * (N : ℝ) ^ 4) := by
      dsimp only [tail]
      rw [hS_real]
      calc (q : ℝ) * ((∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) -
              ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1) ^ 5)
          ≤ (q : ℝ) * ((1 : ℝ) / (4 * (N : ℝ) ^ 4)) :=
            mul_le_mul_of_nonneg_left htail_le hq_pos.le
        _ = (q : ℝ) / (4 * (N : ℝ) ^ 4) := by ring
    have htri : |(q : ℝ) * (S : ℝ) - (p : ℝ)| ≤
        |(q : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) - (p : ℝ)| + |(q : ℝ) * tail| := by
      have hsub : (q : ℝ) * (S : ℝ) - (p : ℝ) =
          ((q : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) - (p : ℝ)) - (q : ℝ) * tail := by
        linarith [htail_eq]
      rw [hsub]
      exact abs_sub _ _
    rw [abs_of_nonneg hqtail_nonneg] at htri
    linarith
  · let S : ℚ := ∑ n ∈ Finset.range N, (1 : ℚ) / (((n : ℚ) + 1) ^ 5)
    have hS_real : (S : ℝ) = ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1) ^ 5 := by
      dsimp only [S]
      push_cast
      rfl
    have hhi_real :
        |(q : ℝ) * (S : ℝ) - (p : ℝ)| + (q : ℝ) / (4 * (N : ℝ) ^ 4) < 1 / ((m : ℝ) + 1) := by
      have hcast : ((|(q : ℚ) * S - (p : ℚ)| + (q : ℚ) / (4 * (N : ℚ) ^ 4) : ℚ) : ℝ) <
          ((1 / ((m : ℚ) + 1) : ℚ) : ℝ) := Rat.cast_lt.mpr hhi
      simpa using hcast
    obtain ⟨htail0, htail_le⟩ := tail_bound_zeta_five hN
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    let tail : ℝ := (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) - (S : ℝ)
    have hqtail_nonneg : 0 ≤ (q : ℝ) * tail := by
      dsimp only [tail]
      rw [hS_real]
      exact mul_nonneg hq_pos.le htail0
    have hqtail_le : (q : ℝ) * tail ≤ (q : ℝ) / (4 * (N : ℝ) ^ 4) := by
      dsimp only [tail]
      rw [hS_real]
      calc (q : ℝ) * ((∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) -
              ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1) ^ 5)
          ≤ (q : ℝ) * ((1 : ℝ) / (4 * (N : ℝ) ^ 4)) :=
            mul_le_mul_of_nonneg_left htail_le hq_pos.le
        _ = (q : ℝ) / (4 * (N : ℝ) ^ 4) := by ring
    have hadd : (q : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) - (p : ℝ) =
        ((q : ℝ) * (S : ℝ) - (p : ℝ)) + (q : ℝ) * tail := by
      dsimp only [tail]
      ring
    have htri : |(q : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) - (p : ℝ)| ≤
        |(q : ℝ) * (S : ℝ) - (p : ℝ)| + |(q : ℝ) * tail| := by
      rw [hadd]
      exact abs_add_le _ _
    rw [abs_of_nonneg hqtail_nonneg] at htri
    linarith
