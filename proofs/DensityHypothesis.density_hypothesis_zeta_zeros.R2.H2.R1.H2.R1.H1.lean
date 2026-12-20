import OMAReductions.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H2_R1_H2_R1

-- Proof of DensityHypothesis.density_hypothesis_zeta_zeros.R2.H2.R1.H2.R1.H1
-- Credit: @A1wace-dev

/-
# Proof of `DensityHypothesis.density_hypothesis_zeta_zeros.R2.H2.R1.H2.R1.H1`

We prove the four-step zero-density bridge:
1. Finite monotonicity and finite disjoint additivity of `Complex.zeroCountOn riemannZeta` on
   subsets of bounded vertical boxes using `dh_finite_zero_support`.
2. Partition of each dyadic shell `(2^j, 2^(j+1)]` into `2^j` disjoint unit intervals
   `(2^j + r, 2^j + r + 1]`, split by parity of `r` into two 1-separated `Finset ℂ` sets of
   zeros of `riemannZeta`.
3. Absorption of the `O(log(4 * 2^j))` unit-interval bound into half of the exponent slack
   `1 / (2 * (m + 1))` via `Real.log_le_rpow_div`.
4. Boundary stripping on `Re(s) = 1` via `riemannZeta_ne_zero_of_one_le_re`, finite base-strip
   absorption on `(0, 2^j₀]`, and geometric-series summation over dyadic shells `j ∈ [j₀, k)`.
-/

open scoped BigOperators

private lemma zeroCountOn_subset_le {A B : Set ℂ} (hAB : A ⊆ B)
    (hBfin : (B ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite) :
    Complex.zeroCountOn riemannZeta A ≤ Complex.zeroCountOn riemannZeta B := by
  have hAfin : (A ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
    hBfin.subset fun s hs => ⟨hAB hs.1, hs.2⟩
  unfold Complex.zeroCountOn
  rw [finsum_mem_eq_sum _ hAfin, finsum_mem_eq_sum _ hBfin]
  refine Finset.sum_le_sum_of_subset fun s hs => ?_
  rw [Set.Finite.mem_toFinset] at hs ⊢
  exact ⟨hAB hs.1, hs.2⟩

private lemma zeroCountOn_union_disjoint {A B : Set ℂ} (hdisj : Disjoint A B)
    (hAfin : (A ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite)
    (hBfin : (B ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite) :
    Complex.zeroCountOn riemannZeta (A ∪ B) =
      Complex.zeroCountOn riemannZeta A + Complex.zeroCountOn riemannZeta B := by
  have hABfin : ((A ∪ B) ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite := by
    rw [Set.union_inter_distrib_right]
    exact hAfin.union hBfin
  unfold Complex.zeroCountOn
  rw [finsum_mem_eq_sum _ hABfin, finsum_mem_eq_sum _ hAfin, finsum_mem_eq_sum _ hBfin]
  have hdisj_fin : Disjoint hAfin.toFinset hBfin.toFinset := by
    rw [Finset.disjoint_left]
    intro s hsA hsB
    rw [Set.Finite.mem_toFinset] at hsA hsB
    exact Set.disjoint_left.mp hdisj hsA.1 hsB.1
  have hunion : hABfin.toFinset = hAfin.toFinset ∪ hBfin.toFinset := by
    ext s
    simp only [Set.Finite.mem_toFinset, Finset.mem_union, Set.mem_inter_iff, Set.mem_union]
    tauto
  rw [hunion, Finset.sum_union hdisj_fin]

private lemma zeroCountOn_biUnion_finset {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (S : ι → Set ℂ) (hdisj : (I : Set ι).PairwiseDisjoint S)
    (hfin : ∀ i ∈ I, (S i ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite) :
    Complex.zeroCountOn riemannZeta (⋃ i ∈ I, S i) =
      ∑ i ∈ I, Complex.zeroCountOn riemannZeta (S i) := by
  induction I using Finset.induction_on with
  | empty =>
    simp
  | @insert a I ha ih =>
    have hdisj_sub : (I : Set ι).PairwiseDisjoint S :=
      hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
    have hfin_sub : ∀ i ∈ I, (S i ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
      fun i hi => hfin i (Finset.mem_insert_of_mem hi)
    have hfin_a : (S a ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
      hfin a (Finset.mem_insert_self a I)
    have hfin_I : ((⋃ i ∈ I, S i) ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite := by
      have heq : (⋃ i ∈ I, S i) ∩ Function.support (analyticOrderNatAt riemannZeta) =
          ⋃ i ∈ I, (S i ∩ Function.support (analyticOrderNatAt riemannZeta)) := by
        ext s
        simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨⟨i, hi, hsi⟩, hsupp⟩
          exact ⟨i, hi, hsi, hsupp⟩
        · rintro ⟨i, hi, hsi, hsupp⟩
          exact ⟨⟨i, hi, hsi⟩, hsupp⟩
      rw [heq]
      exact I.finite_toSet.biUnion fun i hi => hfin_sub i hi
    have hdisj_aI : Disjoint (S a) (⋃ i ∈ I, S i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      exact hdisj (Finset.mem_insert_self a I) (Finset.mem_insert_of_mem hi) hne
    have hunion_eq : (⋃ i ∈ insert a I, S i) = S a ∪ ⋃ i ∈ I, S i := by
      ext s
      simp
    rw [hunion_eq, zeroCountOn_union_disjoint hdisj_aI hfin_a hfin_I, Finset.sum_insert ha,
      ih hdisj_sub hfin_sub]

private lemma exists_zero_of_zeroCountOn_ne_zero {S : Set ℂ}
    (hne : Complex.zeroCountOn riemannZeta S ≠ 0) :
    ∃ ρ ∈ S, riemannZeta ρ = 0 := by
  by_contra h
  push Not at h
  exact hne (Complex.zeroCountOn_eq_zero_of_forall_ne_zero h)

private lemma dyadic_shell_eq_biUnion_unit (σ : ℝ) (j : ℕ) :
    {s : ℂ | σ ≤ s.re ∧ s.re < 1 ∧ (2 : ℝ) ^ j < s.im ∧ s.im ≤ (2 : ℝ) ^ (j + 1)} =
      ⋃ r ∈ Finset.range (2 ^ j),
        {s : ℂ | σ ≤ s.re ∧ s.re < 1 ∧
          (2 : ℝ) ^ j + (r : ℝ) < s.im ∧ s.im ≤ (2 : ℝ) ^ j + (r : ℝ) + 1} := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨hre1, hre2, him1, him2⟩
    let x : ℝ := s.im - (2 : ℝ) ^ j
    have hx0 : 0 < x := sub_pos.mpr him1
    have hx_le : x ≤ ((2 ^ j : ℕ) : ℝ) := by
      have h2 : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j + (2 : ℝ) ^ j := by rw [pow_succ]; ring
      push_cast
      linarith
    have hceil_pos : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx0
    have hceil_le : ⌈x⌉₊ ≤ 2 ^ j := Nat.ceil_le.mpr hx_le
    refine ⟨⌈x⌉₊ - 1, by omega, hre1, hre2, ?_, ?_⟩
    · have hr_lt : ((⌈x⌉₊ - 1 : ℕ) : ℝ) < x := by
        by_contra hle
        push Not at hle
        have hbad : ⌈x⌉₊ ≤ ⌈x⌉₊ - 1 := Nat.ceil_le.mpr hle
        omega
      dsimp only [x] at hr_lt
      linarith
    · have hcast : ((⌈x⌉₊ - 1 : ℕ) : ℝ) + 1 = (⌈x⌉₊ : ℝ) := by
        have h1 : (⌈x⌉₊ - 1 : ℕ) + 1 = ⌈x⌉₊ := Nat.sub_add_cancel hceil_pos
        exact_mod_cast h1
      have hle_ceil : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      dsimp only [x] at hle_ceil
      linarith
  · rintro ⟨r, hr, hre1, hre2, him1, him2⟩
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hr1_le : (r : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
      have hnat : r + 1 ≤ 2 ^ j := hr
      exact_mod_cast hnat
    have h2 : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j + (2 : ℝ) ^ j := by rw [pow_succ]; ring
    exact ⟨hre1, hre2, by linarith, by linarith⟩

private lemma unit_strips_pairwiseDisjoint (σ : ℝ) (j : ℕ) :
    ((Finset.range (2 ^ j) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun r : ℕ => {s : ℂ | σ ≤ s.re ∧ s.re < 1 ∧
        (2 : ℝ) ^ j + (r : ℝ) < s.im ∧ s.im ≤ (2 : ℝ) ^ j + (r : ℝ) + 1}) := by
  intro r₁ _ r₂ _ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro s hs1 hs2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast hlt
    linarith [hs1.2.2.2, hs2.2.2.1]
  · have hstep : (r₂ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast hgt
    linarith [hs2.2.2.2, hs1.2.2.1]

private lemma dyadic_range_eq_biUnion (σ : ℝ) (j₀ k : ℕ) (hjk : j₀ ≤ k) :
    {s : ℂ | σ ≤ s.re ∧ s.re < 1 ∧ (2 : ℝ) ^ j₀ < s.im ∧ s.im ≤ (2 : ℝ) ^ k} =
      ⋃ j ∈ Finset.Ico j₀ k,
        {s : ℂ | σ ≤ s.re ∧ s.re < 1 ∧ (2 : ℝ) ^ j < s.im ∧ s.im ≤ (2 : ℝ) ^ (j + 1)} := by
  induction k, hjk using Nat.le_induction with
  | base =>
    ext s
    simp only [Finset.Ico_self, Set.mem_ofPred_eq, Finset.notMem_empty, Set.iUnion_of_empty,
      Set.iUnion_empty, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, h1, h2⟩
    linarith
  | succ k hjk ih =>
    ext s
    have hIco : Finset.Ico j₀ (k + 1) = insert k (Finset.Ico j₀ k) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco]
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, Set.mem_union]
    rw [← ih]
    simp only [Set.mem_ofPred_eq]
    have hpow_le : (2 : ℝ) ^ j₀ ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hjk
    have hpow_lt : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
    constructor
    · rintro ⟨hre1, hre2, him1, him2⟩
      rcases le_or_gt s.im ((2 : ℝ) ^ k) with hle | hgt
      · exact Or.inr ⟨hre1, hre2, him1, hle⟩
      · exact Or.inl ⟨hre1, hre2, hgt, him2⟩
    · rintro (⟨hre1, hre2, him1, him2⟩ | ⟨hre1, hre2, him1, him2⟩)
      · exact ⟨hre1, hre2, lt_of_le_of_lt hpow_le him1, him2⟩
      · exact ⟨hre1, hre2, him1, him2.trans hpow_lt⟩

private lemma dyadic_shells_pairwiseDisjoint (σ : ℝ) (j₀ k : ℕ) :
    ((Finset.Ico j₀ k : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j : ℕ =>
        {s : ℂ | σ ≤ s.re ∧ s.re < 1 ∧ (2 : ℝ) ^ j < s.im ∧ s.im ≤ (2 : ℝ) ^ (j + 1)}) := by
  intro j₁ _ j₂ _ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro s hs1 hs2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : (2 : ℝ) ^ (j₁ + 1) ≤ (2 : ℝ) ^ j₂ :=
      pow_le_pow_right₀ (by norm_num) hlt
    linarith [hs1.2.2.2, hs2.2.2.1]
  · have hpow : (2 : ℝ) ^ (j₂ + 1) ≤ (2 : ℝ) ^ j₁ :=
      pow_le_pow_right₀ (by norm_num) hgt
    linarith [hs2.2.2.2, hs1.2.2.1]

private lemma two_pow_rpow_eq_rpow_pow (α : ℝ) (n : ℕ) :
    ((2 : ℝ) ^ n) ^ α = ((2 : ℝ) ^ α) ^ n := by
  rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm (n : ℝ) α, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

private lemma geom_sum_two_pow_rpow {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∑ j ∈ Finset.range k, ((2 : ℝ) ^ j) ^ α ≤ ((2 : ℝ) ^ k) ^ α / ((2 : ℝ) ^ α - 1) := by
  have hr_gt : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  have hr_sub_pos : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr hr_gt
  have hr_ne : (2 : ℝ) ^ α ≠ 1 := ne_of_gt hr_gt
  have hsum : ∑ j ∈ Finset.range k, ((2 : ℝ) ^ j) ^ α =
      ∑ j ∈ Finset.range k, ((2 : ℝ) ^ α) ^ j := by
    refine Finset.sum_congr rfl fun j _ => two_pow_rpow_eq_rpow_pow α j
  rw [hsum, geom_sum_eq hr_ne k, two_pow_rpow_eq_rpow_pow α k]
  exact div_le_div_of_nonneg_right (by linarith) hr_sub_pos.le

theorem OMA.solution :
    OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H2_R1_H2_R1.H1 := by
  classical
  intro q m C_u j₀ C₃ hq25 hq1 hCu hC₃ hunit hsep
  have hq25R : (25 / 32 : ℝ) < (q : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hq25
  have hq1R : (q : ℝ) < 1 := by exact_mod_cast hq1
  let α : ℝ := 2 * (1 - (q : ℝ)) + 1 / ((m : ℝ) + 1)
  let α' : ℝ := 2 * (1 - (q : ℝ)) + 1 / (((2 * m + 1 : ℕ) : ℝ) + 1)
  let δ : ℝ := 1 / (2 * ((m : ℝ) + 1))
  have hα_pos : 0 < α := by
    have h1 : 0 < 2 * (1 - (q : ℝ)) := by linarith
    have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have hδ_pos : 0 < δ := by positivity
  have hα_split : α' + δ = α := by
    dsimp only [α, α', δ]
    push_cast
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm_ne]
    ring
  have htwo_sub_pos : 0 < (2 : ℝ) ^ α - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) hα_pos)
  let shell : ℕ → Set ℂ := fun j =>
    {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re < 1 ∧ (2 : ℝ) ^ j < s.im ∧ s.im ≤ (2 : ℝ) ^ (j + 1)}
  let C_shell : ℝ := 2 * C₃ * C_u * ((4 : ℝ) ^ δ / δ)
  have hC_shell_pos : 0 < C_shell := by positivity
  have hshell_bound : ∀ j : ℕ, j₀ ≤ j →
      (Complex.zeroCountOn riemannZeta (shell j) : ℝ) ≤ C_shell * ((2 : ℝ) ^ j) ^ α := by
    intro j hj
    let unit : ℕ → Set ℂ := fun r =>
      {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re < 1 ∧
        (2 : ℝ) ^ j + (r : ℝ) < s.im ∧ s.im ≤ (2 : ℝ) ^ j + (r : ℝ) + 1}
    have hunit_fin : ∀ r ∈ Finset.range (2 ^ j),
        (unit r ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite := by
      intro r hr
      refine OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2.dh_finite_zero_support
        (σ := (q : ℝ)) (T := (2 : ℝ) ^ (j + 1)) (S := unit r) fun s hs => ?_
      have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hr1_le : (r : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
        have hnat : r + 1 ≤ 2 ^ j := Finset.mem_range.mp hr
        exact_mod_cast hnat
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have h2 : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j + (2 : ℝ) ^ j := by rw [pow_succ]; ring
      exact ⟨hs.1, hs.2.1.le, by linarith [hs.2.2.1], by linarith [hs.2.2.2]⟩
    have hshell_sum :
        Complex.zeroCountOn riemannZeta (shell j) =
          ∑ r ∈ Finset.range (2 ^ j), Complex.zeroCountOn riemannZeta (unit r) := by
      change Complex.zeroCountOn riemannZeta
        {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re < 1 ∧ (2 : ℝ) ^ j < s.im ∧ s.im ≤ (2 : ℝ) ^ (j + 1)} = _
      rw [dyadic_shell_eq_biUnion_unit (q : ℝ) j]
      exact zeroCountOn_biUnion_finset (Finset.range (2 ^ j)) unit
        (unit_strips_pairwiseDisjoint (q : ℝ) j) hunit_fin
    let E : Finset ℕ := (Finset.range (2 ^ j)).filter
      (fun r => r % 2 = 0 ∧ Complex.zeroCountOn riemannZeta (unit r) ≠ 0)
    let O : Finset ℕ := (Finset.range (2 ^ j)).filter
      (fun r => r % 2 = 1 ∧ Complex.zeroCountOn riemannZeta (unit r) ≠ 0)
    have hEO_disj : Disjoint E O := by
      rw [Finset.disjoint_left]
      intro r hrE hrO
      have h0 : r % 2 = 0 := (Finset.mem_filter.mp hrE).2.1
      have h1 : r % 2 = 1 := (Finset.mem_filter.mp hrO).2.1
      omega
    have hsum_EO :
        ∑ r ∈ Finset.range (2 ^ j), Complex.zeroCountOn riemannZeta (unit r) =
          (∑ r ∈ E, Complex.zeroCountOn riemannZeta (unit r)) +
          (∑ r ∈ O, Complex.zeroCountOn riemannZeta (unit r)) := by
      rw [← Finset.sum_union hEO_disj]
      refine (Finset.sum_subset ?_ ?_).symm
      · intro r hr
        rcases Finset.mem_union.mp hr with hrE | hrO
        · exact (Finset.mem_filter.mp hrE).1
        · exact (Finset.mem_filter.mp hrO).1
      · intro r hr hnot
        by_contra hnz
        have hmod : r % 2 = 0 ∨ r % 2 = 1 := Nat.mod_two_eq_zero_or_one r
        rcases hmod with h0 | h1
        · exact hnot (Finset.mem_union_left O (Finset.mem_filter.mpr ⟨hr, h0, hnz⟩))
        · exact hnot (Finset.mem_union_right E (Finset.mem_filter.mpr ⟨hr, h1, hnz⟩))
    have hunit_le : ∀ r ∈ Finset.range (2 ^ j),
        (Complex.zeroCountOn riemannZeta (unit r) : ℝ) ≤
          C_u * Real.log (4 * (2 : ℝ) ^ j) := by
      intro r hr
      have ht1 : 1 ≤ (2 : ℝ) ^ j + (r : ℝ) := by
        have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        linarith
      let B : Set ℂ :=
        {s : ℂ | (25 / 32 : ℝ) ≤ s.re ∧ s.re < 1 ∧
          (2 : ℝ) ^ j + (r : ℝ) < s.im ∧ s.im ≤ (2 : ℝ) ^ j + (r : ℝ) + 1}
      have hBfin : (B ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite := by
        refine OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2.dh_finite_zero_support
          (σ := (25 / 32 : ℝ)) (T := (2 : ℝ) ^ j + (r : ℝ) + 1) (S := B) fun s hs => ?_
        exact ⟨hs.1, hs.2.1.le, by linarith [hs.2.2.1], hs.2.2.2⟩
      have hmono_nat : Complex.zeroCountOn riemannZeta (unit r) ≤
          Complex.zeroCountOn riemannZeta B :=
        zeroCountOn_subset_le (fun s hs => ⟨hq25R.le.trans hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩) hBfin
      have hmono : (Complex.zeroCountOn riemannZeta (unit r) : ℝ) ≤
          (Complex.zeroCountOn riemannZeta B : ℝ) := by exact_mod_cast hmono_nat
      have hlog_le : Real.log ((2 : ℝ) ^ j + (r : ℝ) + 2) ≤ Real.log (4 * (2 : ℝ) ^ j) := by
        refine Real.log_le_log (by linarith) ?_
        have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hr_le : (r : ℝ) ≤ (2 : ℝ) ^ j := by
          have hnat : r ≤ 2 ^ j := le_of_lt (Finset.mem_range.mp hr)
          exact_mod_cast hnat
        linarith
      calc (Complex.zeroCountOn riemannZeta (unit r) : ℝ)
          ≤ (Complex.zeroCountOn riemannZeta B : ℝ) := hmono
        _ ≤ C_u * Real.log ((2 : ℝ) ^ j + (r : ℝ) + 2) := hunit ((2 : ℝ) ^ j + (r : ℝ)) ht1
        _ ≤ C_u * Real.log (4 * (2 : ℝ) ^ j) := mul_le_mul_of_nonneg_left hlog_le hCu.le
    let pick : ℕ → ℂ := fun r =>
      if h : Complex.zeroCountOn riemannZeta (unit r) ≠ 0 then
        Classical.choose (exists_zero_of_zeroCountOn_ne_zero h)
      else 0
    have hpick_spec : ∀ r : ℕ, Complex.zeroCountOn riemannZeta (unit r) ≠ 0 →
        pick r ∈ unit r ∧ riemannZeta (pick r) = 0 := by
      intro r hne
      dsimp only [pick]
      rw [dif_pos hne]
      exact Classical.choose_spec (exists_zero_of_zeroCountOn_ne_zero hne)
    have hcard_parity : ∀ (p : ℕ) (A : Finset ℕ),
        (∀ r ∈ A, r ∈ Finset.range (2 ^ j) ∧ r % 2 = p ∧
          Complex.zeroCountOn riemannZeta (unit r) ≠ 0) →
        (A.card : ℝ) ≤ C₃ * ((2 : ℝ) ^ j) ^ α' := by
      intro p A hA
      have hinj : Set.InjOn pick (A : Set ℕ) := by
        intro r₁ hr₁ r₂ hr₂ heq
        by_contra hne
        have h1 := (hpick_spec r₁ (hA r₁ hr₁).2.2).1
        have h2 := (hpick_spec r₂ (hA r₂ hr₂).2.2).1
        rw [heq] at h1
        exact Set.disjoint_left.mp
          (unit_strips_pairwiseDisjoint (q : ℝ) j (hA r₁ hr₁).1 (hA r₂ hr₂).1 hne) h1 h2
      let Z : Finset ℂ := A.image pick
      have hcard_eq : Z.card = A.card := Finset.card_image_of_injOn hinj
      have hZ_mem : ∀ ρ ∈ Z, (q : ℝ) ≤ ρ.re ∧ ρ.re < 1 ∧
          (2 : ℝ) ^ j < ρ.im ∧ ρ.im ≤ (2 : ℝ) ^ (j + 1) ∧ riemannZeta ρ = 0 := by
        intro ρ hρ
        obtain ⟨r, hrA, rfl⟩ := Finset.mem_image.mp hρ
        obtain ⟨hmem, hzero⟩ := hpick_spec r (hA r hrA).2.2
        have hr_lt : r < 2 ^ j := Finset.mem_range.mp (hA r hrA).1
        have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have hr1_le : (r : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
          have hnat : r + 1 ≤ 2 ^ j := hr_lt
          exact_mod_cast hnat
        have h2 : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j + (2 : ℝ) ^ j := by rw [pow_succ]; ring
        exact ⟨hmem.1, hmem.2.1, by linarith [hmem.2.2.1], by linarith [hmem.2.2.2], hzero⟩
      have hZ_sep : ∀ ρ ∈ Z, ∀ ρ' ∈ Z, ρ ≠ ρ' → 1 ≤ |ρ.im - ρ'.im| := by
        intro ρ hρ ρ' hρ' hne_ρ
        obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hρ
        obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp hρ'
        have hne_r : r₁ ≠ r₂ := fun h => hne_ρ (congrArg pick h)
        have h1 := (hpick_spec r₁ (hA r₁ hr₁).2.2).1
        have h2 := (hpick_spec r₂ (hA r₂ hr₂).2.2).1
        have hmod1 : r₁ % 2 = p := (hA r₁ hr₁).2.1
        have hmod2 : r₂ % 2 = p := (hA r₂ hr₂).2.1
        rcases lt_or_gt_of_ne hne_r with hlt | hgt
        · have hgap_nat : r₁ + 2 ≤ r₂ := by omega
          have hgap : (r₁ : ℝ) + 2 ≤ (r₂ : ℝ) := by exact_mod_cast hgap_nat
          have hdiff : 1 ≤ (pick r₂).im - (pick r₁).im := by linarith [h1.2.2.2, h2.2.2.1]
          rw [abs_sub_comm]
          exact hdiff.trans (le_abs_self _)
        · have hgap_nat : r₂ + 2 ≤ r₁ := by omega
          have hgap : (r₂ : ℝ) + 2 ≤ (r₁ : ℝ) := by exact_mod_cast hgap_nat
          have hdiff : 1 ≤ (pick r₁).im - (pick r₂).im := by linarith [h2.2.2.2, h1.2.2.1]
          exact hdiff.trans (le_abs_self _)
      rw [← hcard_eq]
      exact hsep j hj Z hZ_mem hZ_sep
    have hE_card : (E.card : ℝ) ≤ C₃ * ((2 : ℝ) ^ j) ^ α' :=
      hcard_parity 0 E fun r hr => by
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hr
        exact ⟨h1, h2, h3⟩
    have hO_card : (O.card : ℝ) ≤ C₃ * ((2 : ℝ) ^ j) ^ α' :=
      hcard_parity 1 O fun r hr => by
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hr
        exact ⟨h1, h2, h3⟩
    have hsumE : (∑ r ∈ E, (Complex.zeroCountOn riemannZeta (unit r) : ℝ)) ≤
        (E.card : ℝ) * (C_u * Real.log (4 * (2 : ℝ) ^ j)) := by
      calc (∑ r ∈ E, (Complex.zeroCountOn riemannZeta (unit r) : ℝ))
          ≤ ∑ _r ∈ E, (C_u * Real.log (4 * (2 : ℝ) ^ j)) :=
            Finset.sum_le_sum fun r hr => hunit_le r (Finset.mem_filter.mp hr).1
        _ = (E.card : ℝ) * (C_u * Real.log (4 * (2 : ℝ) ^ j)) := by simp
    have hsumO : (∑ r ∈ O, (Complex.zeroCountOn riemannZeta (unit r) : ℝ)) ≤
        (O.card : ℝ) * (C_u * Real.log (4 * (2 : ℝ) ^ j)) := by
      calc (∑ r ∈ O, (Complex.zeroCountOn riemannZeta (unit r) : ℝ))
          ≤ ∑ _r ∈ O, (C_u * Real.log (4 * (2 : ℝ) ^ j)) :=
            Finset.sum_le_sum fun r hr => hunit_le r (Finset.mem_filter.mp hr).1
        _ = (O.card : ℝ) * (C_u * Real.log (4 * (2 : ℝ) ^ j)) := by simp
    have hlog_pos : 0 ≤ C_u * Real.log (4 * (2 : ℝ) ^ j) := by
      have h1 : (1 : ℝ) ≤ 4 * (2 : ℝ) ^ j := by
        have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        linarith
      exact mul_nonneg hCu.le (Real.log_nonneg h1)
    have hlog_rpow : Real.log (4 * (2 : ℝ) ^ j) ≤
        ((4 : ℝ) ^ δ / δ) * ((2 : ℝ) ^ j) ^ δ := by
      have h2j_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
      have h1 : Real.log (4 * (2 : ℝ) ^ j) ≤ (4 * (2 : ℝ) ^ j) ^ δ / δ :=
        Real.log_le_rpow_div (by positivity) hδ_pos
      rw [Real.mul_rpow (by norm_num) h2j_nonneg] at h1
      calc Real.log (4 * (2 : ℝ) ^ j)
          ≤ (4 : ℝ) ^ δ * ((2 : ℝ) ^ j) ^ δ / δ := h1
        _ = ((4 : ℝ) ^ δ / δ) * ((2 : ℝ) ^ j) ^ δ := by ring
    have hshell_cast :
        (Complex.zeroCountOn riemannZeta (shell j) : ℝ) =
          (∑ r ∈ E, (Complex.zeroCountOn riemannZeta (unit r) : ℝ)) +
          (∑ r ∈ O, (Complex.zeroCountOn riemannZeta (unit r) : ℝ)) := by
      rw [hshell_sum, hsum_EO]
      push_cast
      rfl
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    calc (Complex.zeroCountOn riemannZeta (shell j) : ℝ)
        = (∑ r ∈ E, (Complex.zeroCountOn riemannZeta (unit r) : ℝ)) +
          (∑ r ∈ O, (Complex.zeroCountOn riemannZeta (unit r) : ℝ)) := hshell_cast
      _ ≤ (E.card : ℝ) * (C_u * Real.log (4 * (2 : ℝ) ^ j)) +
          (O.card : ℝ) * (C_u * Real.log (4 * (2 : ℝ) ^ j)) := add_le_add hsumE hsumO
      _ = ((E.card : ℝ) + (O.card : ℝ)) * (C_u * Real.log (4 * (2 : ℝ) ^ j)) := by ring
      _ ≤ (2 * C₃ * ((2 : ℝ) ^ j) ^ α') * (C_u * Real.log (4 * (2 : ℝ) ^ j)) := by
          refine mul_le_mul_of_nonneg_right ?_ hlog_pos
          linarith
      _ ≤ (2 * C₃ * ((2 : ℝ) ^ j) ^ α') * (C_u * (((4 : ℝ) ^ δ / δ) * ((2 : ℝ) ^ j) ^ δ)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_rpow hCu.le) ?_
          positivity
      _ = C_shell * (((2 : ℝ) ^ j) ^ α' * ((2 : ℝ) ^ j) ^ δ) := by
          dsimp only [C_shell]
          ring
      _ = C_shell * ((2 : ℝ) ^ j) ^ α := by
          rw [← Real.rpow_add h2j_pos, hα_split]
  let base : Set ℂ :=
    {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ (2 : ℝ) ^ j₀}
  let C_base : ℝ := (Complex.zeroCountOn riemannZeta base : ℝ)
  have hC_base_nonneg : 0 ≤ C_base := Nat.cast_nonneg _
  refine ⟨C_base + C_shell / ((2 : ℝ) ^ α - 1) + 1, by positivity, ?_⟩
  intro k hk1
  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hrpow_ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ k) ^ α := Real.one_le_rpow h2k_ge1 hα_pos.le
  let box : Set ℂ :=
    {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ (2 : ℝ) ^ k}
  change (Complex.zeroCountOn riemannZeta box : ℝ) ≤ _
  rcases le_or_gt k j₀ with hkj | hjk
  · have hsub : box ⊆ base := fun s hs =>
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.trans (pow_le_pow_right₀ (by norm_num) hkj)⟩
    have hbase_fin : (base ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
      OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2.dh_finite_zero_support
        (σ := (q : ℝ)) (T := (2 : ℝ) ^ j₀) (S := base) Set.Subset.rfl
    have hle : (Complex.zeroCountOn riemannZeta box : ℝ) ≤ C_base := by
      dsimp only [C_base]
      exact_mod_cast zeroCountOn_subset_le hsub hbase_fin
    have hC_le : C_base ≤ (C_base + C_shell / ((2 : ℝ) ^ α - 1) + 1) * ((2 : ℝ) ^ k) ^ α := by
      have h1 : C_base ≤ C_base * ((2 : ℝ) ^ k) ^ α := by nlinarith
      have h2 : 0 ≤ (C_shell / ((2 : ℝ) ^ α - 1) + 1) * ((2 : ℝ) ^ k) ^ α := by positivity
      linarith
    exact hle.trans hC_le
  · let edge : Set ℂ :=
      {s : ℂ | s.re = 1 ∧ (2 : ℝ) ^ j₀ < s.im ∧ s.im ≤ (2 : ℝ) ^ k}
    let tail : Set ℂ :=
      {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re < 1 ∧ (2 : ℝ) ^ j₀ < s.im ∧ s.im ≤ (2 : ℝ) ^ k}
    have hbox_eq : box = base ∪ (edge ∪ tail) := by
      ext s
      simp only [box, base, edge, tail, Set.mem_ofPred_eq, Set.mem_union]
      have hpow_le : (2 : ℝ) ^ j₀ ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) hjk.le
      have h2j0_pos : (0 : ℝ) < (2 : ℝ) ^ j₀ := by positivity
      constructor
      · rintro ⟨hre1, hre2, him1, him2⟩
        rcases le_or_gt s.im ((2 : ℝ) ^ j₀) with hle | hgt
        · exact Or.inl ⟨hre1, hre2, him1, hle⟩
        · rcases eq_or_lt_of_le hre2 with hEq | hLt
          · exact Or.inr (Or.inl ⟨hEq, hgt, him2⟩)
          · exact Or.inr (Or.inr ⟨hre1, hLt, hgt, him2⟩)
      · rintro (⟨hre1, hre2, him1, him2⟩ | ⟨hEq, him1, him2⟩ | ⟨hre1, hre2, him1, him2⟩)
        · exact ⟨hre1, hre2, him1, him2.trans hpow_le⟩
        · exact ⟨by linarith, by linarith, lt_trans h2j0_pos him1, him2⟩
        · exact ⟨hre1, hre2.le, lt_trans h2j0_pos him1, him2⟩
    have hdisj_et : Disjoint edge tail := by
      rw [Set.disjoint_left]
      intro s hs1 hs2
      linarith [hs1.1, hs2.2.1]
    have hdisj_b_et : Disjoint base (edge ∪ tail) := by
      rw [Set.disjoint_left]
      intro s hs1 hs2
      rcases hs2 with hsE | hsT
      · linarith [hs1.2.2.2, hsE.2.1]
      · linarith [hs1.2.2.2, hsT.2.2.1]
    have hbase_fin : (base ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
      OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2.dh_finite_zero_support
        (σ := (q : ℝ)) (T := (2 : ℝ) ^ j₀) (S := base) Set.Subset.rfl
    have hedge_fin : (edge ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
      OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2.dh_finite_zero_support
        (σ := (q : ℝ)) (T := (2 : ℝ) ^ k) (S := edge) fun s hs =>
          ⟨by linarith [hs.1], by linarith [hs.1],
            lt_trans (by positivity : (0 : ℝ) < (2 : ℝ) ^ j₀) hs.2.1, hs.2.2⟩
    have htail_fin : (tail ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
      OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2.dh_finite_zero_support
        (σ := (q : ℝ)) (T := (2 : ℝ) ^ k) (S := tail) fun s hs =>
          ⟨hs.1, hs.2.1.le, lt_trans (by positivity : (0 : ℝ) < (2 : ℝ) ^ j₀) hs.2.2.1, hs.2.2.2⟩
    have het_fin : ((edge ∪ tail) ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite := by
      rw [Set.union_inter_distrib_right]
      exact hedge_fin.union htail_fin
    have hedge_zero : Complex.zeroCountOn riemannZeta edge = 0 :=
      Complex.zeroCountOn_eq_zero_of_forall_ne_zero fun s hs =>
        riemannZeta_ne_zero_of_one_le_re hs.1.ge
    have hshell_fin : ∀ j ∈ Finset.Ico j₀ k,
        (shell j ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite := fun j hj =>
      OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2.dh_finite_zero_support
        (σ := (q : ℝ)) (T := (2 : ℝ) ^ (j + 1)) (S := shell j) fun s hs =>
          ⟨hs.1, hs.2.1.le, lt_trans (by positivity : (0 : ℝ) < (2 : ℝ) ^ j) hs.2.2.1, hs.2.2.2⟩
    have htail_sum :
        Complex.zeroCountOn riemannZeta tail =
          ∑ j ∈ Finset.Ico j₀ k, Complex.zeroCountOn riemannZeta (shell j) := by
      dsimp only [tail]
      rw [dyadic_range_eq_biUnion (q : ℝ) j₀ k hjk.le]
      exact zeroCountOn_biUnion_finset (Finset.Ico j₀ k) shell
        (dyadic_shells_pairwiseDisjoint (q : ℝ) j₀ k) hshell_fin
    have hbox_nat :
        Complex.zeroCountOn riemannZeta box =
          Complex.zeroCountOn riemannZeta base +
            ∑ j ∈ Finset.Ico j₀ k, Complex.zeroCountOn riemannZeta (shell j) := by
      rw [hbox_eq, zeroCountOn_union_disjoint hdisj_b_et hbase_fin het_fin,
        zeroCountOn_union_disjoint hdisj_et hedge_fin htail_fin, hedge_zero, zero_add, htail_sum]
    have hbox_real :
        (Complex.zeroCountOn riemannZeta box : ℝ) =
          C_base + ∑ j ∈ Finset.Ico j₀ k, (Complex.zeroCountOn riemannZeta (shell j) : ℝ) := by
      rw [hbox_nat]
      push_cast
      rfl
    have hsum_shells :
        ∑ j ∈ Finset.Ico j₀ k, (Complex.zeroCountOn riemannZeta (shell j) : ℝ) ≤
          (C_shell / ((2 : ℝ) ^ α - 1)) * ((2 : ℝ) ^ k) ^ α := by
      calc ∑ j ∈ Finset.Ico j₀ k, (Complex.zeroCountOn riemannZeta (shell j) : ℝ)
          ≤ ∑ j ∈ Finset.Ico j₀ k, C_shell * ((2 : ℝ) ^ j) ^ α :=
            Finset.sum_le_sum fun j hj => hshell_bound j (Finset.mem_Ico.mp hj).1
        _ = C_shell * ∑ j ∈ Finset.Ico j₀ k, ((2 : ℝ) ^ j) ^ α := by rw [← Finset.mul_sum]
        _ ≤ C_shell * ∑ j ∈ Finset.range k, ((2 : ℝ) ^ j) ^ α := by
            refine mul_le_mul_of_nonneg_left ?_ hC_shell_pos.le
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro j hj
            exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
        _ ≤ C_shell * (((2 : ℝ) ^ k) ^ α / ((2 : ℝ) ^ α - 1)) :=
            mul_le_mul_of_nonneg_left (geom_sum_two_pow_rpow hα_pos k) hC_shell_pos.le
        _ = (C_shell / ((2 : ℝ) ^ α - 1)) * ((2 : ℝ) ^ k) ^ α := by ring
    calc (Complex.zeroCountOn riemannZeta box : ℝ)
        = C_base + ∑ j ∈ Finset.Ico j₀ k, (Complex.zeroCountOn riemannZeta (shell j) : ℝ) := hbox_real
      _ ≤ C_base * ((2 : ℝ) ^ k) ^ α + (C_shell / ((2 : ℝ) ^ α - 1)) * ((2 : ℝ) ^ k) ^ α := by
          have h1 : C_base ≤ C_base * ((2 : ℝ) ^ k) ^ α := by nlinarith
          exact add_le_add h1 hsum_shells
      _ ≤ (C_base + C_shell / ((2 : ℝ) ^ α - 1) + 1) * ((2 : ℝ) ^ k) ^ α := by
          nlinarith
