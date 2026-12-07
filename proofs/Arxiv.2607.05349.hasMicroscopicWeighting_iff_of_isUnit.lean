import FormalConjectures.Arxiv.«2607.05349».MicroscopicWeighting

/-! Simplified analytic proof of microscopic weighting criterion for finite metric spaces. -/

open Arxiv.«2607.05349» Filter Matrix
open scoped Topology

private lemma sim_isUnit {X : Type*} [Fintype X] [DecidableEq X] [MetricSpace X] :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (similarityMatrix X t).det := by
  let f := fun t => (similarityMatrix X t).det
  have ha : AnalyticOnNhd ℝ f Set.univ := fun t _ => by
    rw [show f = fun t => ∑ σ : Equiv.Perm X, (Equiv.Perm.sign σ : ℝ) *
        ∏ i, Real.exp (-t * dist (σ i) i) by
      ext t; simp [f, Matrix.det_apply, similarityMatrix, Units.smul_def]]
    fun_prop
  have hmat : Tendsto (similarityMatrix X) atTop (𝓝 1) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
      rcases eq_or_ne i j with rfl | hij
      · simp [similarityMatrix]
      · simpa [similarityMatrix, Function.comp_def, Matrix.one_apply, hij] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (dist_pos.2 hij))
  have hlim : Tendsto f atTop (𝓝 1) := by
    simpa [f, Function.comp_def] using (continuous_id.matrix_det.tendsto 1).comp hmat
  rcases (ha 0 trivial).eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨t, ht⟩ := (hlim.eventually_ne one_ne_zero).exists
    exact (ht (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      trivial h (show t ∈ Set.univ from trivial))).elim
  · exact (h.filter_mono (nhdsGT_le_nhdsNE 0)).mono fun _ => isUnit_iff_ne_zero.2

theorem OMA.solution : type_of% @Arxiv.«2607.05349».hasMicroscopicWeighting_iff_of_isUnit := by
  intro X _ _ _ _ h
  let D := distanceMatrix X
  let v := D⁻¹ *ᵥ (1 : X → ℝ)
  let s := ∑ i, v i
  have hinv {M : Matrix X X ℝ} (hM : IsUnit M.det) {x y : X → ℝ} (hxy : M *ᵥ x = y) : M⁻¹ *ᵥ y = x := by
    rw [← hxy, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]
  have hDv : D *ᵥ v = 1 := by change D *ᵥ (D⁻¹ *ᵥ 1) = 1; rw [mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]
  have hv : v ≠ 0 := fun hz => by
    rw [hz, mulVec_zero] at hDv; simpa using congrFun hDv (Classical.arbitrary X)
  have hFC : HasFiniteConcentration D ↔ s ≠ 0 := by
    constructor
    · rintro ⟨g, c, hg, hDg⟩ hs
      have hc : Function.const X c = c • (1 : X → ℝ) := by ext i; simp
      have heq : g = c • v := by rw [hc] at hDg; rw [← hinv h hDg, mulVec_smul]
      simp only [heq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hg
      change c * s = 1 at hg; simp [hs] at hg
    · intro hs
      exact ⟨s⁻¹ • v, s⁻¹, by simpa [← Finset.mul_sum] using inv_mul_cancel₀ hs,
        by rw [mulVec_smul, hDv]; ext i; simp⟩
  rw [hFC]
  let A (t : ℝ) : Matrix X X ℝ := Matrix.of fun i j => (1 - Real.exp (-t * dist i j)) / t
  let u := fun t => (A t)⁻¹ *ᵥ (1 : X → ℝ)
  let den := fun t => (∑ i, u t i) - t
  have hA : Tendsto A (𝓝[>] 0) (𝓝 D) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
    have hd : HasDerivAt (fun t : ℝ => Real.exp (-t * dist i j)) (-dist i j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const (dist i j)).exp
    simpa [A, D, distanceMatrix, sub_eq_add_neg, div_eq_mul_inv, mul_comm, add_comm] using
      hd.neg.tendsto_slope_zero_right
  have hu : Tendsto u (𝓝[>] 0) (𝓝 v) :=
    ((continuous_id.matrix_mulVec continuous_const).tendsto D⁻¹).comp
      ((continuousAt_matrix_inv _ (by
        simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ h.ne_zero)).tendsto.comp hA)
  have hd : Tendsto den (𝓝[>] 0) (𝓝 s) := by
    simpa [den] using (tendsto_finsetSum Finset.univ fun i _ => (tendsto_pi_nhds.1 hu) i).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), den t • weighting X t = u t := by
    filter_upwards [sim_isUnit (X := X),
      ((continuous_id.matrix_det.tendsto D).comp hA).eventually_ne h.ne_zero,
      self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t hZ hAt ht
    have hAu : A t *ᵥ u t = 1 := by
      change A t *ᵥ ((A t)⁻¹ *ᵥ 1) = 1
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (by simpa using hAt)), one_mulVec]
    have hZJ : similarityMatrix X t = (Matrix.of fun _ _ => 1) - t • A t := by
      ext i j; simp [similarityMatrix, A, mul_div_cancel₀ _ (Set.mem_Ioi.1 ht).ne']
    have hZu : similarityMatrix X t *ᵥ u t = den t • (1 : X → ℝ) := by
      rw [hZJ, sub_mulVec, smul_mulVec, hAu, sub_smul]; congr 1; ext i; simp [mulVec, dotProduct]
    rw [weighting, ← mulVec_smul]; exact hinv hZ hZu
  refine ⟨fun ⟨w, hw⟩ hs => hv (by simpa [hs] using (tendsto_nhds_unique ((hd.smul hw).congr' heq) hu).symm),
    fun hs => ⟨s⁻¹ • v, ((hd.inv₀ hs).smul hu).congr' ?_⟩⟩
  filter_upwards [heq, hd.eventually_ne hs] with t ht htne
  rw [← ht, smul_smul, inv_mul_cancel₀ htne, one_smul]
