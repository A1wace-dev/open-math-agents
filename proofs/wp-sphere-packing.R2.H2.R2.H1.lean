import OMAReductions.R_wp_sphere_packing_R2_H2_R2

/-!
Complete proof of `OMA.R_wp_sphere_packing_R2_H2_R2.H1`: the periodic-packing upper bound
principle in every dimension `n ≥ 1`.

Given any sphere packing `C ⊆ EuclideanSpace ℝ (Fin n)` and any cube side length `M > 0`:
1. Tile `Metric.ball 0 R` by the finite family `K` of half-open side-`M` cubes `Q M k`
   intersecting `Metric.ball 0 R`. Every `Q M k` (`k ∈ K`) lies in `Metric.ball 0 (R + M √n)`,
   giving `K.card * M^n ≤ volume (Metric.ball 0 (R + M √n))`.
2. For each `k ∈ K`, the centers `T_k ⊆ C` whose unit balls meet `Q M k` lie in the
   side-`(M + 2)` box around `Q M k`, form a finite set, and satisfy the `(M + 4) ℤ^n`-periodic
   separation condition with period `L = M + 4`.
3. Applying the periodic density bound `|T_k| ≤ α * (M + 4)^n` to each cube and summing over
   `k ∈ K` yields `upperDensity n C ≤ α * ((M + 4) / M)^n * vol(B_n)`.
4. Letting `M → ∞` proves `upperDensity n C ≤ α * vol(B_n)` and hence
   `spherePackingDensity n ≤ α * vol(B_n)`.
-/

open MeasureTheory Filter Topology OMA.S_wp_sphere_packing
open scoped ENNReal

private def gridCube {n : ℕ} (M : ℝ) (k : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, (k i : ℝ) * M ≤ x i ∧ x i < ((k i : ℝ) + 1) * M}

private lemma measurableSet_gridCube {n : ℕ} (M : ℝ) (k : Fin n → ℤ) :
    MeasurableSet (gridCube M k) := by
  have h : gridCube M k = ⋂ i : Fin n,
      (fun x : EuclideanSpace ℝ (Fin n) => x i) ⁻¹' Set.Ico ((k i : ℝ) * M) (((k i : ℝ) + 1) * M) := by
    ext x
    simp [gridCube, Set.mem_Ico]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage ((EuclideanSpace.proj i).continuous.measurable)

private lemma volume_gridCube {n : ℕ} {M : ℝ} (hM : 0 ≤ M) (k : Fin n → ℤ) :
    volume (gridCube M k) = ENNReal.ofReal (M ^ n) := by
  have hpre : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' gridCube M k =
      Set.univ.pi (fun i : Fin n => Set.Ico ((k i : ℝ) * M) (((k i : ℝ) + 1) * M)) := by
    ext x
    simp [gridCube, Set.mem_pi, Set.mem_Ico]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
      (measurableSet_gridCube M k).nullMeasurableSet, hpre, MeasureTheory.volume_pi_pi]
  have hsub : ∀ i : Fin n, (((k i : ℝ) + 1) * M - (k i : ℝ) * M) = M := fun i => by ring
  simp [Real.volume_Ico, hsub, ENNReal.ofReal_pow hM, Finset.prod_const]

private lemma pairwiseDisjoint_gridCube {n : ℕ} {M : ℝ} (hM : 0 < M) :
    Pairwise (Function.onFun Disjoint (gridCube (n := n) M)) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext i
  have h1 := hx₁ i
  have h2 := hx₂ i
  have hlt1 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := by nlinarith
  have hlt2 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := by nlinarith
  have hi1 : k₁ i < k₂ i + 1 := by exact_mod_cast hlt1
  have hi2 : k₂ i < k₁ i + 1 := by exact_mod_cast hlt2
  omega

private lemma volume_ball_eq_mul_pow {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal =
      R ^ n * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  have hgamma : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpi : 0 ≤ Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by positivity
  rw [ENNReal.toReal_mul, ← ENNReal.ofReal_pow hR,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hpi]

private lemma volume_ball_one_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  have hgamma : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpi : 0 < Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) := by positivity
  rw [ENNReal.toReal_ofReal hpi.le]
  exact hpi

private lemma volume_ball_ne_top {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    volume (Metric.ball x r) ≠ ⊤ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [EuclideanSpace.volume_ball]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

private lemma upperDensity_empty (n : ℕ) : upperDensity n ∅ = 0 := by
  unfold upperDensity
  have h : (fun R : ℝ =>
      (volume ((⋃ x ∈ (∅ : Set (EuclideanSpace ℝ (Fin n))), Metric.ball x 1) ∩
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal /
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal) = fun _ => (0 : ℝ) := by
    funext R
    simp
  rw [h]
  exact Filter.limsup_const (0 : ℝ)

private lemma cube_centers_finite {n : ℕ} (hn : 1 ≤ n) {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : IsSpherePacking n C) {M : ℝ} (hM : 0 < M) (k : Fin n → ℤ) :
    {x ∈ C | (Metric.ball x 1 ∩ gridCube M k).Nonempty}.Finite := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set B := {x ∈ C | (Metric.ball x 1 ∩ gridCube M k).Nonempty}
  set BigBox : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | ∀ i : Fin n, (k i : ℝ) * M - 2 ≤ z i ∧ z i < ((k i : ℝ) + 1) * M + 2}
  have hBig_meas : MeasurableSet BigBox := by
    have h : BigBox = ⋂ i : Fin n,
        (fun x : EuclideanSpace ℝ (Fin n) => x i) ⁻¹'
          Set.Ico ((k i : ℝ) * M - 2) (((k i : ℝ) + 1) * M + 2) := by
      ext x
      simp [BigBox, Set.mem_Ico]
    rw [h]
    exact MeasurableSet.iInter fun i =>
      measurableSet_Ico.preimage ((EuclideanSpace.proj i).continuous.measurable)
  have hBig_vol : volume BigBox = ENNReal.ofReal ((M + 4) ^ n) := by
    have hpre : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' BigBox =
        Set.univ.pi (fun i : Fin n => Set.Ico ((k i : ℝ) * M - 2) (((k i : ℝ) + 1) * M + 2)) := by
      ext x
      simp [BigBox, Set.mem_pi, Set.mem_Ico]
    rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hBig_meas.nullMeasurableSet,
      hpre, MeasureTheory.volume_pi_pi]
    have hsub : ∀ i : Fin n, (((k i : ℝ) + 1) * M + 2 - ((k i : ℝ) * M - 2)) = M + 4 :=
      fun i => by ring
    simp [Real.volume_Ico, hsub, ENNReal.ofReal_pow (by linarith : 0 ≤ M + 4), Finset.prod_const]
  have hBig_ne_top : volume BigBox ≠ ⊤ := by
    rw [hBig_vol]
    exact ENNReal.ofReal_ne_top
  have hsub : ∀ x ∈ B, Metric.ball x 1 ⊆ BigBox := by
    rintro x ⟨_, ⟨y, hyx, hyq⟩⟩ z hzx
    intro i
    have hxy : |x i - y i| < 1 := by
      have h1 : |x i - y i| ≤ dist x y := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply, dist_eq_norm] using PiLp.norm_apply_le (x - y) i
      have h2 : dist x y < 1 := by simpa [Metric.mem_ball, dist_comm] using hyx
      linarith
    have hzx' : |z i - x i| < 1 := by
      have h1 : |z i - x i| ≤ dist z x := by
        simpa [Real.norm_eq_abs, PiLp.sub_apply, dist_eq_norm] using PiLp.norm_apply_le (z - x) i
      have h2 : dist z x < 1 := by simpa [Metric.mem_ball] using hzx
      linarith
    have hyi := hyq i
    have hxy' := abs_lt.mp hxy
    have hzx'' := abs_lt.mp hzx'
    constructor <;> linarith
  by_contra hinf
  have hvol1_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    volume_ball_one_pos hn
  obtain ⟨N, hN⟩ := exists_nat_gt ((volume BigBox).toReal /
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)
  obtain ⟨F, hFB, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hdisj : Set.PairwiseDisjoint (F : Set (EuclideanSpace ℝ (Fin n)))
      (fun x => Metric.ball x 1) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    have hdist : 2 ≤ dist x y := hC x (hFB hx).1 y (hFB hy).1 hxy
    have h1 : dist z x < 1 := Metric.mem_ball.mp hzx
    have h2 : dist z y < 1 := Metric.mem_ball.mp hzy
    have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [dist_comm x z] at htri
    linarith
  have hunion_sub : (⋃ x ∈ F, Metric.ball x 1) ⊆ BigBox := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    rcases hz with ⟨x, hxF, hzx⟩
    exact hsub x (hFB hxF) hzx
  have hsum_le : ∑ x ∈ F, volume (Metric.ball x 1) ≤ volume BigBox := by
    rw [← measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    exact measure_mono hunion_sub
  have hsame : ∀ x ∈ F, volume (Metric.ball x 1) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := fun x _ => by
    rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
  rw [Finset.sum_congr rfl hsame, Finset.sum_const, nsmul_eq_mul, hFcard] at hsum_le
  have hreal : (N : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ≤
      (volume BigBox).toReal := by
    have hle := ENNReal.toReal_mono hBig_ne_top hsum_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle
  have hlt := (div_lt_iff₀ hvol1_pos).mp hN
  linarith

private lemma cube_volume_bound {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hper : ∀ (L : ℝ), 0 < L → ∀ (T : Finset (Fin n → ℝ)),
      (∀ x ∈ T, ∀ y ∈ T, ∀ m : Fin n → ℤ, (x ≠ y ∨ m ≠ 0) →
        4 ≤ ∑ i : Fin n, (x i - y i + L * (m i : ℝ)) ^ 2) →
      (T.card : ℝ) ≤ α * L ^ n)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsSpherePacking n C)
    {M : ℝ} (hM : 0 < M) (k : Fin n → ℤ) :
    (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ gridCube M k)).toReal ≤
      α * (M + 4) ^ n * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set B := {x ∈ C | (Metric.ball x 1 ∩ gridCube M k).Nonempty}
  have hBfin : B.Finite := cube_centers_finite hn hC hM k
  set BF : Finset (EuclideanSpace ℝ (Fin n)) := hBfin.toFinset
  set T : Finset (Fin n → ℝ) := BF.image (fun x i => x i)
  have hinj : Function.Injective (fun (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) => x i) := by
    intro x y h
    ext i
    exact congrFun h i
  have hTcard : T.card = BF.card := Finset.card_image_of_injective BF hinj
  have hTsep : ∀ x ∈ T, ∀ y ∈ T, ∀ m : Fin n → ℤ, (x ≠ y ∨ m ≠ 0) →
      4 ≤ ∑ i : Fin n, (x i - y i + (M + 4) * (m i : ℝ)) ^ 2 := by
    intro x hx y hy m hne
    rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
    have hxB : x' ∈ B := hBfin.mem_toFinset.mp hx'
    have hyB : y' ∈ B := hBfin.mem_toFinset.mp hy'
    by_cases hm0 : m = 0
    · subst hm0
      have hxy' : x' ≠ y' := by
        intro heq
        subst heq
        exact (hne.resolve_right (by simp)) rfl
      have hdist : 2 ≤ dist x' y' := hC x' hxB.1 y' hyB.1 hxy'
      have hsq : (4 : ℝ) ≤ dist x' y' ^ 2 := by nlinarith
      rw [EuclideanSpace.dist_eq] at hsq
      have hsum_nn : 0 ≤ ∑ i : Fin n, dist (x' i) (y' i) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      rw [Real.sq_sqrt hsum_nn] at hsq
      simpa [Real.dist_eq, sq_abs] using hsq
    · have hex : ∃ i : Fin n, m i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hm0 (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      rcases hxB.2 with ⟨ux, hux1, huxq⟩
      rcases hyB.2 with ⟨uy, huy1, huyq⟩
      have hxu : |x' i₀ - ux i₀| < 1 := by
        have h1 : |x' i₀ - ux i₀| ≤ dist x' ux := by
          simpa [Real.norm_eq_abs, PiLp.sub_apply, dist_eq_norm] using PiLp.norm_apply_le (x' - ux) i₀
        have h2 : dist x' ux < 1 := by simpa [Metric.mem_ball, dist_comm] using hux1
        linarith
      have hyu : |y' i₀ - uy i₀| < 1 := by
        have h1 : |y' i₀ - uy i₀| ≤ dist y' uy := by
          simpa [Real.norm_eq_abs, PiLp.sub_apply, dist_eq_norm] using PiLp.norm_apply_le (y' - uy) i₀
        have h2 : dist y' uy < 1 := by simpa [Metric.mem_ball, dist_comm] using huy1
        linarith
      have hux_i := huxq i₀
      have huy_i := huyq i₀
      have hxu' := abs_lt.mp hxu
      have hyu' := abs_lt.mp hyu
      have hdiff_le : |x' i₀ - y' i₀| ≤ M + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hm1 : (1 : ℝ) ≤ |(m i₀ : ℝ)| := by
        have : (1 : ℤ) ≤ |m i₀| := Int.one_le_abs hi₀
        exact_mod_cast this
      have hterm : 2 ≤ |x' i₀ - y' i₀ + (M + 4) * (m i₀ : ℝ)| := by
        have htri := abs_sub_abs_le_abs_add ((M + 4) * (m i₀ : ℝ)) (x' i₀ - y' i₀)
        rw [abs_mul, abs_of_pos (by linarith : 0 < M + 4)] at htri
        have hcomm : |(M + 4) * (m i₀ : ℝ) + (x' i₀ - y' i₀)| =
            |x' i₀ - y' i₀ + (M + 4) * (m i₀ : ℝ)| := by ring_nf
        nlinarith
      have hterm_sq : 4 ≤ (x' i₀ - y' i₀ + (M + 4) * (m i₀ : ℝ)) ^ 2 := by
        have : (4 : ℝ) ≤ |x' i₀ - y' i₀ + (M + 4) * (m i₀ : ℝ)| ^ 2 := by nlinarith
        simpa [sq_abs] using this
      exact hterm_sq.trans (Finset.single_le_sum
        (f := fun i : Fin n => (x' i - y' i + (M + 4) * (m i : ℝ)) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i₀))
  have hcard_bound : (BF.card : ℝ) ≤ α * (M + 4) ^ n := by
    rw [← hTcard]
    exact hper (M + 4) (by linarith) T hTsep
  have hcover : (⋃ x ∈ C, Metric.ball x 1) ∩ gridCube M k ⊆ ⋃ x ∈ BF, Metric.ball x 1 := by
    intro y hy
    rcases hy with ⟨hyU, hyQ⟩
    simp only [Set.mem_iUnion] at hyU ⊢
    rcases hyU with ⟨x, hxC, hyx⟩
    refine ⟨x, ?_, hyx⟩
    exact hBfin.mem_toFinset.mpr ⟨hxC, ⟨y, hyx, hyQ⟩⟩
  have hvol_le : volume ((⋃ x ∈ C, Metric.ball x 1) ∩ gridCube M k) ≤
      ∑ x ∈ BF, volume (Metric.ball x 1) :=
    (measure_mono hcover).trans (measure_biUnion_finset_le BF fun x => Metric.ball x 1)
  have hsame : ∀ x ∈ BF, volume (Metric.ball x 1) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := fun x _ => by
    rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
  rw [Finset.sum_congr rfl hsame, Finset.sum_const, nsmul_eq_mul] at hvol_le
  have hfin_rhs : (BF.card : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (volume_ball_ne_top hn 0 1)
  have hreal := ENNReal.toReal_mono hfin_rhs hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  exact hreal.trans (mul_le_mul_of_nonneg_right hcard_bound ENNReal.toReal_nonneg)

private lemma upperDensity_le_of_M {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 ≤ α)
    (hper : ∀ (L : ℝ), 0 < L → ∀ (T : Finset (Fin n → ℝ)),
      (∀ x ∈ T, ∀ y ∈ T, ∀ m : Fin n → ℤ, (x ≠ y ∨ m ≠ 0) →
        4 ≤ ∑ i : Fin n, (x i - y i + L * (m i : ℝ)) ^ 2) →
      (T.card : ℝ) ≤ α * L ^ n)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : IsSpherePacking n C)
    {M : ℝ} (hM : 0 < M) :
    upperDensity n C ≤
      α * ((M + 4) / M) ^ n * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set vol1 := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hvol1_pos : 0 < vol1 := volume_ball_one_pos hn
  set cM := α * ((M + 4) / M) ^ n * vol1
  have hstep : ∀ R : ℝ, 0 < R →
      (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal /
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal ≤
      cM * ((R + M * Real.sqrt n) / R) ^ n := by
    intro R hR
    set N : ℕ := Nat.ceil (R / M) + 1
    have hRN : R < (N : ℝ) * M := by
      have h1 : R / M ≤ (Nat.ceil (R / M) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (R / M) : ℝ) < (N : ℝ) := by
        dsimp [N]; push_cast; linarith
      have h3 : R / M < (N : ℝ) := lt_of_le_of_lt h1 h2
      exact (div_lt_iff₀ hM).mp h3
    set I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    set Kall : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => I
    set K : Finset (Fin n → ℤ) :=
      Kall.filter fun k => (gridCube M k ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).Nonempty
    have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆ ⋃ k ∈ K, gridCube M k := by
      intro y hy
      have hyR : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
      let k : Fin n → ℤ := fun i => Int.floor (y i / M)
      have hyk : y ∈ gridCube M k := by
        intro i
        have hfl := Int.floor_le (y i / M)
        have hlt := Int.lt_floor_add_one (y i / M)
        constructor
        · exact (le_div_iff₀ hM).mp hfl
        · exact (div_lt_iff₀ hM).mp hlt
      have hkI : k ∈ Kall := by
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        have hyi : |y i| < R := lt_of_le_of_lt (PiLp.norm_apply_le y i) hyR
        have h1 : -(N : ℝ) * M < y i := by
          have := (abs_lt.mp hyi).1
          linarith
        have h2 : y i < (N : ℝ) * M := by
          have := (abs_lt.mp hyi).2
          linarith
        have hlo : -(N : ℝ) ≤ y i / M := by
          rw [le_div_iff₀ hM]; linarith
        have hhi : y i / M < (N : ℝ) := by
          rw [div_lt_iff₀ hM]; linarith
        constructor
        · exact Int.le_floor.mpr (by exact_mod_cast hlo)
        · have : k i < (N : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hhi)
          omega
      have hkK : k ∈ K := Finset.mem_filter.mpr ⟨hkI, ⟨y, hyk, hy⟩⟩
      exact Set.mem_biUnion hkK hyk
    have hKsub_big : (⋃ k ∈ K, gridCube M k) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R + M * Real.sqrt n) := by
      intro y hy
      simp only [Set.mem_iUnion] at hy
      rcases hy with ⟨k, hkK, hyk⟩
      rcases (Finset.mem_filter.mp hkK).2 with ⟨z, hzk, hzR⟩
      have hdist_yz : dist y z < M * Real.sqrt n := by
        rw [EuclideanSpace.dist_eq]
        have hcoord : ∀ i : Fin n, dist (y i) (z i) ^ 2 < M ^ 2 := by
          intro i
          have hyi := hyk i
          have hzi := hzk i
          have habs : |y i - z i| < M := abs_lt.mpr ⟨by linarith, by linarith⟩
          rw [Real.dist_eq]
          nlinarith [abs_nonneg (y i - z i)]
        have hsum_lt : ∑ i : Fin n, dist (y i) (z i) ^ 2 < ∑ _i : Fin n, M ^ 2 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hcoord i)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
        have hsq : Real.sqrt (∑ i : Fin n, dist (y i) (z i) ^ 2) <
            Real.sqrt ((n : ℝ) * M ^ 2) :=
          Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _) hsum_lt
        have hrhs : Real.sqrt ((n : ℝ) * M ^ 2) = M * Real.sqrt n := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM.le, mul_comm]
        linarith
      have hzR' : dist z 0 < R := Metric.mem_ball.mp hzR
      have htri : dist y 0 ≤ dist y z + dist z 0 := dist_triangle y z 0
      rw [Metric.mem_ball]
      linarith
    have hKdisj : Set.PairwiseDisjoint (K : Set (Fin n → ℤ)) (gridCube M) :=
      fun k₁ _ k₂ _ hne => pairwiseDisjoint_gridCube hM hne
    have hKvol_eq : volume (⋃ k ∈ K, gridCube M k) = (K.card : ℝ≥0∞) * ENNReal.ofReal (M ^ n) := by
      rw [measure_biUnion_finset hKdisj (fun k _ => measurableSet_gridCube M k)]
      have hsame : ∀ k ∈ K, volume (gridCube M k) = ENNReal.ofReal (M ^ n) :=
        fun k _ => volume_gridCube hM.le k
      rw [Finset.sum_congr rfl hsame, Finset.sum_const, nsmul_eq_mul]
    have hKcard_bound : (K.card : ℝ) * M ^ n ≤
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R + M * Real.sqrt n))).toReal := by
      have hle := ENNReal.toReal_mono (volume_ball_ne_top hn 0 (R + M * Real.sqrt n))
        (hKvol_eq ▸ measure_mono hKsub_big)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hle
    have hU_sub : (⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆
        ⋃ k ∈ K, ((⋃ x ∈ C, Metric.ball x 1) ∩ gridCube M k) := by
      intro y ⟨hyU, hyR⟩
      rcases Set.mem_iUnion₂.mp (hball_sub hyR) with ⟨k, hkK, hyk⟩
      exact Set.mem_iUnion₂.mpr ⟨k, hkK, ⟨hyU, hyk⟩⟩
    have hU_vol : volume ((⋃ x ∈ C, Metric.ball x 1) ∩
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ≤
        ∑ k ∈ K, volume ((⋃ x ∈ C, Metric.ball x 1) ∩ gridCube M k) :=
      (measure_mono hU_sub).trans
        (measure_biUnion_finset_le K fun k => (⋃ x ∈ C, Metric.ball x 1) ∩ gridCube M k)
    have hU_term_ne_top : ∀ k ∈ K,
        volume ((⋃ x ∈ C, Metric.ball x 1) ∩ gridCube M k) ≠ ⊤ := fun k _ => by
      have hle : volume ((⋃ x ∈ C, Metric.ball x 1) ∩ gridCube M k) ≤ volume (gridCube M k) :=
        measure_mono Set.inter_subset_right
      rw [volume_gridCube hM.le k] at hle
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have hU_sum_ne_top :
        (∑ k ∈ K, volume ((⋃ x ∈ C, Metric.ball x 1) ∩ gridCube M k)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr hU_term_ne_top
    have hU_real : (volume ((⋃ x ∈ C, Metric.ball x 1) ∩
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal ≤
        (K.card : ℝ) * (α * (M + 4) ^ n * vol1) := by
      have h1 := ENNReal.toReal_mono hU_sum_ne_top hU_vol
      rw [ENNReal.toReal_sum hU_term_ne_top] at h1
      calc
        (volume ((⋃ x ∈ C, Metric.ball x 1) ∩
            Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal
          ≤ ∑ k ∈ K, (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ gridCube M k)).toReal := h1
        _ ≤ ∑ _k ∈ K, (α * (M + 4) ^ n * vol1) :=
          Finset.sum_le_sum fun k _ => cube_volume_bound hn hper hC hM k
        _ = (K.card : ℝ) * (α * (M + 4) ^ n * vol1) := by simp
    have hvolR_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
      rw [volume_ball_eq_mul_pow hn hR.le]
      positivity
    rw [div_le_iff₀ hvolR_pos]
    have hMn_pos : (0 : ℝ) < M ^ n := pow_pos hM n
    have hKcard_le : (K.card : ℝ) ≤
        (R + M * Real.sqrt n) ^ n * vol1 / M ^ n := by
      rw [le_div_iff₀ hMn_pos]
      rwa [volume_ball_eq_mul_pow hn (by positivity : 0 ≤ R + M * Real.sqrt n)] at hKcard_bound
    calc
      (volume ((⋃ x ∈ C, Metric.ball x 1) ∩
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal
        ≤ (K.card : ℝ) * (α * (M + 4) ^ n * vol1) := hU_real
      _ ≤ ((R + M * Real.sqrt n) ^ n * vol1 / M ^ n) * (α * (M + 4) ^ n * vol1) :=
        mul_le_mul_of_nonneg_right hKcard_le (by positivity)
      _ = cM * ((R + M * Real.sqrt n) / R) ^ n *
            (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal := by
        rw [volume_ball_eq_mul_pow hn hR.le]
        dsimp [cM, vol1]
        have hRne : R ≠ 0 := hR.ne'
        have hMne : M ≠ 0 := hM.ne'
        rw [div_pow, div_pow]
        field_simp [hRne, hMne]
  have htend : Tendsto (fun R : ℝ => cM * ((R + M * Real.sqrt n) / R) ^ n) atTop (𝓝 cM) := by
    have h1 : Tendsto (fun R : ℝ => (1 : ℝ) + M * Real.sqrt n * R⁻¹) atTop (𝓝 (1 + M * Real.sqrt n * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    simp only [mul_zero, add_zero] at h1
    have h2 : Tendsto (fun R : ℝ => ((R + M * Real.sqrt n) / R) ^ n) atTop (𝓝 (1 ^ n)) := by
      have hpow := h1.pow n
      refine hpow.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      congr 1
      field_simp [hR.ne']
    simpa [one_pow] using tendsto_const_nhds.mul h2
  unfold upperDensity
  have hlim_rhs : Filter.limsup (fun R : ℝ => cM * ((R + M * Real.sqrt n) / R) ^ n) atTop = cM :=
    htend.limsup_eq
  rw [← hlim_rhs]
  refine Filter.limsup_le_limsup ?_ ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    exact hstep R hR
  · refine Filter.IsBoundedUnder.isCoboundedUnder_le ?_
    exact ⟨0, Filter.eventually_atTop.2 ⟨0, fun R _ =>
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg⟩⟩
  · exact htend.isBoundedUnder_le

theorem OMA.solution : OMA.R_wp_sphere_packing_R2_H2_R2.H1 := by
  intro n hn α hα hper
  set vol1 := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hnonempty : { d : ℝ | ∃ C : Set (EuclideanSpace ℝ (Fin n)),
      IsSpherePacking n C ∧ d = upperDensity n C }.Nonempty :=
    ⟨0, ∅, fun _ hx => hx.elim, (upperDensity_empty n).symm⟩
  unfold spherePackingDensity
  refine csSup_le hnonempty ?_
  rintro d ⟨C, hC, rfl⟩
  have hbound : ∀ M : ℝ, 0 < M → upperDensity n C ≤ α * ((M + 4) / M) ^ n * vol1 :=
    fun M hM => upperDensity_le_of_M hn hα hper hC hM
  have htend : Tendsto (fun M : ℝ => α * ((M + 4) / M) ^ n * vol1) atTop (𝓝 (α * vol1)) := by
    have h1 : Tendsto (fun M : ℝ => (1 : ℝ) + 4 * M⁻¹) atTop (𝓝 (1 + 4 * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    simp only [mul_zero, add_zero] at h1
    have h2 : Tendsto (fun M : ℝ => ((M + 4) / M) ^ n) atTop (𝓝 (1 ^ n)) := by
      have hpow := h1.pow n
      refine hpow.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
      congr 1
      field_simp [hM.ne']
    have h3 : Tendsto (fun M : ℝ => α * ((M + 4) / M) ^ n * vol1) atTop (𝓝 (α * 1 ^ n * vol1)) :=
      ((tendsto_const_nhds (x := α)).mul h2).mul (tendsto_const_nhds (x := vol1))
    simpa [one_pow] using h3
  exact ge_of_tendsto htend (by filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM; exact hbound M hM)
