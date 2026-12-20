import OMAReductions.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H3_R1
import Mathlib

-- Step wp-which-transcendental-numbers-are-exponential-periods.R1.H3.R1.H1: hypothesis H1 of reduction wp-which-transcendental-numbers-are-exponential-periods.R1.H3.R1
-- Credit: @A1wace-dev

/-
Unconditional proof of the Kontsevich-Zagier Volume Reduction Theorem
(`OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H3_R1.H1`):
Every Kontsevich-Zagier period `alpha = int_D (A(x) / B(x)) dx` equals
`(volume U).toReal - (volume V).toReal` where `U = hypo D A B` and `V = hypo D (-A) B` are
finite-measure `Q`-semialgebraic hypographs in `Fin (n + 1) -> R`.
-/

namespace OMA.P_wp_which_transcendental_numbers_are_exponential_periods_R1_H3_R1_H1

open MeasureTheory Set OMA.S_wp_which_transcendental_numbers_are_exponential_periods

private lemma continuous_aeval_fin {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    Continuous (fun x : Fin n → ℝ => (MvPolynomial.aeval x p : ℝ)) := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    have h : (fun x : Fin n → ℝ => (MvPolynomial.aeval x (MvPolynomial.C q) : ℝ)) =
        fun _ => (q : ℝ) := by
      funext x
      rw [MvPolynomial.aeval_C]
      rfl
    rw [h]
    exact continuous_const
  | add p₁ p₂ hp₁ hp₂ =>
    have h : (fun x : Fin n → ℝ => (MvPolynomial.aeval x (p₁ + p₂) : ℝ)) =
        fun x => (MvPolynomial.aeval x p₁ : ℝ) + (MvPolynomial.aeval x p₂ : ℝ) := by
      funext x
      exact map_add _ p₁ p₂
    rw [h]
    exact hp₁.add hp₂
  | mul_X p₁ i hp₁ =>
    have h : (fun x : Fin n → ℝ => (MvPolynomial.aeval x (p₁ * MvPolynomial.X i) : ℝ)) =
        fun x => (MvPolynomial.aeval x p₁ : ℝ) * x i := by
      funext x
      rw [map_mul, MvPolynomial.aeval_X]
    rw [h]
    exact hp₁.mul (continuous_apply i)

private lemma measurableSet_of_isRatSemialgebraic {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : IsRatSemialgebraic n D) : MeasurableSet D := by
  rcases hD with ⟨F, rfl⟩
  have heq : {x : Fin n → ℝ | ∃ S ∈ F,
        (∀ p ∈ S.1, (0 : ℝ) ≤ MvPolynomial.aeval x p) ∧
        (∀ p ∈ S.2, (0 : ℝ) < MvPolynomial.aeval x p)} =
      ⋃ S ∈ F, (⋂ p ∈ S.1, {x : Fin n → ℝ | (0 : ℝ) ≤ MvPolynomial.aeval x p}) ∩
        (⋂ p ∈ S.2, {x : Fin n → ℝ | (0 : ℝ) < MvPolynomial.aeval x p}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, exists_prop]
  rw [heq]
  refine Finset.measurableSet_biUnion F fun S _ => MeasurableSet.inter ?_ ?_
  · refine Finset.measurableSet_biInter S.1 fun p _ => ?_
    exact (isClosed_le continuous_const (continuous_aeval_fin p)).measurableSet
  · refine Finset.measurableSet_biInter S.2 fun p _ => ?_
    exact (isOpen_lt continuous_const (continuous_aeval_fin p)).measurableSet

private def hypo {n : ℕ} (D : Set (Fin n → ℝ)) (A B : MvPolynomial (Fin n) ℚ) :
    Set (Fin (n + 1) → ℝ) :=
  {y | (fun i : Fin n => y (Fin.castSucc i)) ∈ D ∧
    0 < y (Fin.last n) ∧
    y (Fin.last n) < (MvPolynomial.aeval (fun i : Fin n => y (Fin.castSucc i)) A : ℝ) /
      (MvPolynomial.aeval (fun i : Fin n => y (Fin.castSucc i)) B : ℝ)}

private lemma pos_lt_div_iff (t a b : ℝ) :
    (0 < t ∧ t < a / b) ↔
      (0 < b ∧ 0 < t ∧ 0 < a - t * b) ∨ (0 < -b ∧ 0 < t ∧ 0 < t * b - a) := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · constructor
    · rintro ⟨ht, hlt⟩
      right
      have hmul : a < t * b := (lt_div_iff_of_neg hb).mp hlt
      exact ⟨by linarith, ht, by linarith⟩
    · rintro (⟨hbp, _, _⟩ | ⟨_, ht, hsub⟩)
      · linarith
      · exact ⟨ht, (lt_div_iff_of_neg hb).mpr (by linarith)⟩
  · simp
    exact fun ht => le_of_lt ht
  · constructor
    · rintro ⟨ht, hlt⟩
      left
      have hmul : t * b < a := (lt_div_iff₀ hb).mp hlt
      exact ⟨hb, ht, by linarith⟩
    · rintro (⟨_, ht, hsub⟩ | ⟨hbn, _, _⟩)
      · exact ⟨ht, (lt_div_iff₀ hb).mpr (by linarith)⟩
      · linarith

private lemma isRatSemialgebraic_hypo {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : IsRatSemialgebraic n D) (A B : MvPolynomial (Fin n) ℚ) :
    IsRatSemialgebraic (n + 1) (hypo D A B) := by
  classical
  rcases hD with ⟨F, hF⟩
  let ι : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin (n + 1)) ℚ :=
    MvPolynomial.rename Fin.castSucc
  let T : MvPolynomial (Fin (n + 1)) ℚ := MvPolynomial.X (Fin.last n)
  let Fpos := F.image (fun S => (S.1.image ι, S.2.image ι ∪ {ι B, T, ι A - T * ι B}))
  let Fneg := F.image (fun S => (S.1.image ι, S.2.image ι ∪ {-ι B, T, T * ι B - ι A}))
  refine ⟨Fpos ∪ Fneg, ?_⟩
  have hι : ∀ (y : Fin (n + 1) → ℝ) (P : MvPolynomial (Fin n) ℚ),
      (MvPolynomial.aeval y (ι P) : ℝ) =
        (MvPolynomial.aeval (fun i : Fin n => y (Fin.castSucc i)) P : ℝ) := by
    intro y P
    exact MvPolynomial.aeval_rename Fin.castSucc y P
  ext y
  have hmemD : (fun i : Fin n => y (Fin.castSucc i)) ∈ D ↔
      ∃ S ∈ F,
        (∀ p ∈ S.1, (0 : ℝ) ≤ MvPolynomial.aeval (fun i => y (Fin.castSucc i)) p) ∧
        (∀ p ∈ S.2, (0 : ℝ) < MvPolynomial.aeval (fun i => y (Fin.castSucc i)) p) := by
    rw [hF]
    rfl
  simp only [hypo, Set.mem_ofPred_eq, hmemD, pos_lt_div_iff, Finset.mem_union,
    Fpos, Fneg, Finset.mem_image]
  constructor
  · rintro ⟨⟨S, hSF, hS1, hS2⟩, hpos | hneg⟩
    · refine ⟨(S.1.image ι, S.2.image ι ∪ {ι B, T, ι A - T * ι B}),
        Or.inl ⟨S, hSF, rfl⟩, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        rw [hι]
        exact hS1 q hq
      · intro p hp
        rw [Finset.mem_union] at hp
        rcases hp with hp | hp
        · rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
          rw [hι]
          exact hS2 q hq
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · rw [hι]; exact hpos.1
          · simpa [T] using hpos.2.1
          · simpa [T, map_sub, map_mul, hι] using hpos.2.2
    · refine ⟨(S.1.image ι, S.2.image ι ∪ {-ι B, T, T * ι B - ι A}),
        Or.inr ⟨S, hSF, rfl⟩, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        rw [hι]
        exact hS1 q hq
      · intro p hp
        rw [Finset.mem_union] at hp
        rcases hp with hp | hp
        · rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
          rw [hι]
          exact hS2 q hq
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · simpa [map_neg, hι] using hneg.1
          · simpa [T] using hneg.2.1
          · simpa [T, map_sub, map_mul, hι] using hneg.2.2
  · rintro ⟨Q, (⟨S, hSF, rfl⟩ | ⟨S, hSF, rfl⟩), hQ1, hQ2⟩
    · refine ⟨⟨S, hSF, ?_, ?_⟩, Or.inl ⟨?_, ?_, ?_⟩⟩
      · intro q hq
        rw [← hι y q]
        exact hQ1 (ι q) (Finset.mem_image_of_mem ι hq)
      · intro q hq
        rw [← hι y q]
        exact hQ2 (ι q) (Finset.mem_union_left _ (Finset.mem_image_of_mem ι hq))
      · rw [← hι y B]
        exact hQ2 (ι B) (Finset.mem_union_right _ (by simp))
      · have h1 := hQ2 T (Finset.mem_union_right _ (by simp))
        simpa [T] using h1
      · have h1 := hQ2 (ι A - T * ι B) (Finset.mem_union_right _ (by simp))
        simpa [T, map_sub, map_mul, hι] using h1
    · refine ⟨⟨S, hSF, ?_, ?_⟩, Or.inr ⟨?_, ?_, ?_⟩⟩
      · intro q hq
        rw [← hι y q]
        exact hQ1 (ι q) (Finset.mem_image_of_mem ι hq)
      · intro q hq
        rw [← hι y q]
        exact hQ2 (ι q) (Finset.mem_union_left _ (Finset.mem_image_of_mem ι hq))
      · have h1 := hQ2 (-ι B) (Finset.mem_union_right _ (by simp))
        simpa [map_neg, hι] using h1
      · have h1 := hQ2 T (Finset.mem_union_right _ (by simp))
        simpa [T] using h1
      · have h1 := hQ2 (T * ι B - ι A) (Finset.mem_union_right _ (by simp))
        simpa [T, map_sub, map_mul, hι] using h1

private lemma volume_hypo_eq_lintegral {n : ℕ} {D : Set (Fin n → ℝ)}
    (hD : IsRatSemialgebraic n D) (A B : MvPolynomial (Fin n) ℚ) :
    MeasureTheory.volume (hypo D A B) =
      ∫⁻ x in D, ENNReal.ofReal
        ((MvPolynomial.aeval x A : ℝ) / (MvPolynomial.aeval x B : ℝ)) ∂MeasureTheory.volume := by
  classical
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have hhypo_meas : MeasurableSet (hypo D A B) :=
    measurableSet_of_isRatSemialgebraic (isRatSemialgebraic_hypo hD A B)
  have hpre_meas : MeasurableSet (e.symm ⁻¹' hypo D A B) :=
    e.symm.measurable hhypo_meas
  have hvol_eq : volume (hypo D A B) = (volume.prod volume) (e.symm ⁻¹' hypo D A B) := by
    rw [← hmp.symm.measure_preimage hhypo_meas.nullMeasurableSet]
  rw [hvol_eq, Measure.prod_apply_symm hpre_meas]
  have hD_meas : MeasurableSet D := measurableSet_of_isRatSemialgebraic hD
  rw [← lintegral_indicator hD_meas]
  refine lintegral_congr fun x => ?_
  have hslice : (Prod.mk · x) ⁻¹' (e.symm ⁻¹' hypo D A B) =
      if x ∈ D then
        Set.Ioo (0 : ℝ) ((MvPolynomial.aeval x A : ℝ) / (MvPolynomial.aeval x B : ℝ))
      else ∅ := by
    ext t
    simp only [Set.mem_preimage, hypo, Set.mem_ofPred_eq]
    have hlast : e.symm (t, x) (Fin.last n) = t := by
      simp [e]
    have hcast : (fun i : Fin n => e.symm (t, x) (Fin.castSucc i)) = x := by
      funext i
      simp [e]
    rw [hlast, hcast]
    by_cases hx : x ∈ D
    · simp [hx, Set.mem_Ioo]
    · simp [hx]
  rw [hslice]
  by_cases hx : x ∈ D
  · simp [hx, Real.volume_Ioo]
  · simp [hx]

end OMA.P_wp_which_transcendental_numbers_are_exponential_periods_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H3_R1.H1 := by
  open MeasureTheory Set OMA.S_wp_which_transcendental_numbers_are_exponential_periods
    OMA.P_wp_which_transcendental_numbers_are_exponential_periods_R1_H3_R1_H1 in
  intro α hper
  rcases hper with ⟨n, D, A, B, hD, _, hint, heq⟩
  refine ⟨n + 1, hypo D A B, hypo D (-A) B, by omega,
    isRatSemialgebraic_hypo hD A B, isRatSemialgebraic_hypo hD (-A) B, ?_, ?_, ?_⟩
  · rw [volume_hypo_eq_lintegral hD A B]
    have hle : ∫⁻ x in D, ENNReal.ofReal ((MvPolynomial.aeval x A : ℝ) / (MvPolynomial.aeval x B : ℝ)) ≤
        ∫⁻ x in D, ‖(MvPolynomial.aeval x A : ℝ) / (MvPolynomial.aeval x B : ℝ)‖ₑ := by
      refine lintegral_mono fun x => ?_
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    exact ne_of_lt (lt_of_le_of_lt hle hint.2)
  · rw [volume_hypo_eq_lintegral hD (-A) B]
    have hneg_fn : (fun x : Fin n → ℝ =>
        ENNReal.ofReal ((MvPolynomial.aeval x (-A) : ℝ) / (MvPolynomial.aeval x B : ℝ))) =
      fun x => ENNReal.ofReal (-((MvPolynomial.aeval x A : ℝ) / (MvPolynomial.aeval x B : ℝ))) := by
      funext x
      rw [map_neg, neg_div]
    rw [hneg_fn]
    have hle : ∫⁻ x in D, ENNReal.ofReal (-((MvPolynomial.aeval x A : ℝ) / (MvPolynomial.aeval x B : ℝ))) ≤
        ∫⁻ x in D, ‖(MvPolynomial.aeval x A : ℝ) / (MvPolynomial.aeval x B : ℝ)‖ₑ := by
      refine lintegral_mono fun x => ?_
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    exact ne_of_lt (lt_of_le_of_lt hle hint.2)
  · rw [volume_hypo_eq_lintegral hD A B, volume_hypo_eq_lintegral hD (-A) B]
    have hneg_fn : (fun x : Fin n → ℝ =>
        ENNReal.ofReal ((MvPolynomial.aeval x (-A) : ℝ) / (MvPolynomial.aeval x B : ℝ))) =
      fun x => ENNReal.ofReal (-((MvPolynomial.aeval x A : ℝ) / (MvPolynomial.aeval x B : ℝ))) := by
      funext x
      rw [map_neg, neg_div]
    rw [hneg_fn, ← MeasureTheory.integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, heq]
