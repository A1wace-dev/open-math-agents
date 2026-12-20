import OMAReductions.R_mo_230163_R1_H2_R1

-- Proof of mo-230163.R1.H2.R1.H1
-- Credit: @A1wace-dev

/-
# Proof of `mo-230163.R1.H2.R1.H1`

We prove the four-step bridge:
1. Exact shared-prime cancellation and disjoint-pair factorization `(A, B) ↔ ((A \ B, B \ A), A ∩ B)`
   for any symmetric function of `(A \ B, B \ A)`.
2. Distinctness of primorial products `∏_{j ∈ X} p_j ≠ ∏_{j ∈ Y} p_j` for disjoint nonempty `(X, Y)`
   via `Prime.dvd_finset_prod_iff`, halving the sum by symmetry to `prodP Y < prodP X`.
3. Elementary logarithm bound `(a - b) / a ≤ Real.log (a / b)` for `0 < b < a` and inversion identity
   `(max u⁻¹ v⁻¹)⁻¹ = min u v`.
4. Splitting at `3^R * (a - b) < 2^R * a`: well-separated pairs each have weight `≤ (3 / 2)^R`,
   summing to at most `4^R * (3 / 2)^R = 6^R`, while close pairs are bounded by `2 * K * 6^R`.
-/

open scoped BigOperators

private noncomputable def prodP (S : Finset ℕ) : ℕ :=
  ∏ j ∈ S, Nat.nth Nat.Prime j

private lemma prodP_pos (S : Finset ℕ) : 0 < prodP S := by
  unfold prodP
  refine Finset.prod_pos fun j _ => ?_
  exact (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j).pos

private lemma prodP_ne_of_disjoint {X Y : Finset ℕ} (hdisj : Disjoint X Y)
    (hne : X.Nonempty ∨ Y.Nonempty) : prodP X ≠ prodP Y := by
  have haux : ∀ A B : Finset ℕ, Disjoint A B → A.Nonempty → prodP A ≠ prodP B := by
    intro A B hd ⟨j, hj⟩ heq
    have hp : (Nat.nth Nat.Prime j).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
    have hdvdA : Nat.nth Nat.Prime j ∣ prodP A := Finset.dvd_prod_of_mem _ hj
    have hdvdB : Nat.nth Nat.Prime j ∣ prodP B := heq ▸ hdvdA
    obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff (fun k => Nat.nth Nat.Prime k)).mp hdvdB
    have hpi_prime : (Nat.nth Nat.Prime i).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    have hp_eq : Nat.nth Nat.Prime j = Nat.nth Nat.Prime i :=
      (Nat.prime_dvd_prime_iff_eq hp hpi_prime).mp hpi
    have hji : j = i := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hp_eq
    exact Finset.disjoint_left.mp hd hj (hji ▸ hi)
  rcases hne with hX | hY
  · exact haux X Y hdisj hX
  · exact (haux Y X hdisj.symm hY).symm

private lemma sum_log_eq_log_prodP (S : Finset ℕ) :
    ∑ j ∈ S, Real.log (Nat.nth Nat.Prime j : ℝ) = Real.log (prodP S : ℝ) := by
  unfold prodP
  rw [Nat.cast_prod, Real.log_prod]
  intro j _
  exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j).ne_zero

private lemma sum_log_sub_cancel (A B : Finset ℕ) :
    (∑ j ∈ A, Real.log (Nat.nth Nat.Prime j : ℝ)) -
      (∑ j ∈ B, Real.log (Nat.nth Nat.Prime j : ℝ)) =
    (∑ j ∈ A \ B, Real.log (Nat.nth Nat.Prime j : ℝ)) -
      (∑ j ∈ B \ A, Real.log (Nat.nth Nat.Prime j : ℝ)) := by
  have hd1 : Disjoint (A \ B) (A ∩ B) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
  have hd2 : Disjoint (B \ A) (B ∩ A) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
  have hA : ∑ j ∈ A, Real.log (Nat.nth Nat.Prime j : ℝ) =
      (∑ j ∈ A \ B, Real.log (Nat.nth Nat.Prime j : ℝ)) +
      (∑ j ∈ A ∩ B, Real.log (Nat.nth Nat.Prime j : ℝ)) := by
    rw [← Finset.sum_union hd1, Finset.sdiff_union_inter]
  have hB : ∑ j ∈ B, Real.log (Nat.nth Nat.Prime j : ℝ) =
      (∑ j ∈ B \ A, Real.log (Nat.nth Nat.Prime j : ℝ)) +
      (∑ j ∈ A ∩ B, Real.log (Nat.nth Nat.Prime j : ℝ)) := by
    rw [Finset.inter_comm A B, ← Finset.sum_union hd2, Finset.sdiff_union_inter]
  linarith

private lemma sub_div_le_log_div {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    (a - b) / a ≤ Real.log (a / b) := by
  have ha : 0 < a := lt_trans hb hba
  have h1 : -((a - b) / a) + 1 ≤ Real.exp (-((a - b) / a)) :=
    Real.add_one_le_exp (-((a - b) / a))
  have hba_eq : -((a - b) / a) + 1 = b / a := by
    field_simp [ha.ne']
    ring
  rw [hba_eq] at h1
  have hlog : Real.log (b / a) ≤ -((a - b) / a) := by
    calc Real.log (b / a) ≤ Real.log (Real.exp (-((a - b) / a))) :=
          Real.log_le_log (div_pos hb ha) h1
      _ = -((a - b) / a) := Real.log_exp _
  have hlog_neg : Real.log (b / a) = -Real.log (a / b) := by
    rw [Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']
    ring
  linarith

private lemma inv_max_inv_eq_min {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (max u⁻¹ v⁻¹)⁻¹ = min u v := by
  rcases le_total u v with h | h
  · have hinv : v⁻¹ ≤ u⁻¹ := inv_anti₀ hu h
    rw [max_eq_left hinv, inv_inv, min_eq_left h]
  · have hinv : u⁻¹ ≤ v⁻¹ := inv_anti₀ hv h
    rw [max_eq_right hinv, inv_inv, min_eq_right h]

private lemma disjoint_pair_factorization (R : ℕ) (h : Finset ℕ → Finset ℕ → ℝ)
    (hsym : ∀ X Y, h X Y = h Y X) :
    (∑ A ∈ (Finset.range R).powerset, ∑ B ∈ (Finset.range R).powerset.erase A,
      h (A \ B) (B \ A)) =
    2 * ∑ X ∈ (Finset.range R).powerset,
      ∑ Y ∈ (Finset.range R).powerset.filter (fun Y => Disjoint X Y ∧ prodP Y < prodP X),
        (2 : ℝ) ^ (R - X.card - Y.card) * h X Y := by
  let U := Finset.range R
  let S := U.powerset.sigma fun A => U.powerset.erase A
  let D := U.powerset.sigma fun X =>
    U.powerset.filter fun Y => Disjoint X Y ∧ (X.Nonempty ∨ Y.Nonempty)
  let T := D.sigma fun XY => (U \ (XY.1 ∪ XY.2)).powerset
  have hstep1 :
      (∑ A ∈ U.powerset, ∑ B ∈ U.powerset.erase A, h (A \ B) (B \ A)) =
      ∑ q ∈ T, h q.1.1 q.1.2 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨⟨p.1 \ p.2, p.2 \ p.1⟩, p.1 ∩ p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hA, hB⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hBA, hBU⟩ := Finset.mem_erase.mp hB
      have hAsub : p.1 ⊆ U := Finset.mem_powerset.mp hA
      have hBsub : p.2 ⊆ U := Finset.mem_powerset.mp hBU
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hAsub), ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hBsub),
          disjoint_sdiff_sdiff, ?_⟩
        by_contra hnone
        push Not at hnone
        have h1 : p.1 \ p.2 = ∅ := hnone.1
        have h2 : p.2 \ p.1 = ∅ := hnone.2
        have hsub1 : p.1 ⊆ p.2 := Finset.sdiff_eq_empty_iff_subset.mp h1
        have hsub2 : p.2 ⊆ p.1 := Finset.sdiff_eq_empty_iff_subset.mp h2
        exact hBA (Finset.Subset.antisymm hsub2 hsub1)
      · refine Finset.mem_powerset.mpr fun x hx => ?_
        obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
        refine Finset.mem_sdiff.mpr ⟨hAsub hx1, ?_⟩
        intro hxU
        rcases Finset.mem_union.mp hxU with h1 | h2
        · exact (Finset.mem_sdiff.mp h1).2 hx2
        · exact (Finset.mem_sdiff.mp h2).2 hx1
    · intro p₁ _ p₂ _ heq
      have hXY : (⟨p₁.1 \ p₁.2, p₁.2 \ p₁.1⟩ : Sigma fun _ : Finset ℕ => Finset ℕ) =
          ⟨p₂.1 \ p₂.2, p₂.2 \ p₂.1⟩ := congrArg Sigma.fst heq
      have hX : p₁.1 \ p₁.2 = p₂.1 \ p₂.2 := congrArg Sigma.fst hXY
      have hY : p₁.2 \ p₁.1 = p₂.2 \ p₂.1 := by
        have := (Sigma.mk.inj_iff.mp hXY).2
        simpa using this
      have hC : p₁.1 ∩ p₁.2 = p₂.1 ∩ p₂.2 := by
        have := (Sigma.mk.inj_iff.mp heq).2
        simpa using this
      have h1 : p₁.1 = p₂.1 := by
        rw [← Finset.sdiff_union_inter p₁.1 p₁.2, ← Finset.sdiff_union_inter p₂.1 p₂.2, hX, hC]
      have h2 : p₁.2 = p₂.2 := by
        rw [← Finset.sdiff_union_inter p₁.2 p₁.1, ← Finset.sdiff_union_inter p₂.2 p₂.1,
          Finset.inter_comm p₁.2 p₁.1, Finset.inter_comm p₂.2 p₂.1, hY, hC]
      cases p₁; cases p₂; simp only at h1 h2; subst h1; subst h2; rfl
    · intro q hq
      obtain ⟨hXY, hC⟩ := Finset.mem_sigma.mp hq
      obtain ⟨hX, hY⟩ := Finset.mem_sigma.mp hXY
      obtain ⟨hYU, hdisjXY, hneXY⟩ := Finset.mem_filter.mp hY
      have hXsub : q.1.1 ⊆ U := Finset.mem_powerset.mp hX
      have hYsub : q.1.2 ⊆ U := Finset.mem_powerset.mp hYU
      have hCsub : q.2 ⊆ U \ (q.1.1 ∪ q.1.2) := Finset.mem_powerset.mp hC
      have hCU : q.2 ⊆ U := hCsub.trans Finset.sdiff_subset
      have hdisjXC : Disjoint q.1.1 q.2 := by
        rw [Finset.disjoint_left]
        intro x hxX hxC
        exact (Finset.mem_sdiff.mp (hCsub hxC)).2 (Finset.mem_union_left _ hxX)
      have hdisjYC : Disjoint q.1.2 q.2 := by
        rw [Finset.disjoint_left]
        intro x hxY hxC
        exact (Finset.mem_sdiff.mp (hCsub hxC)).2 (Finset.mem_union_right _ hxY)
      refine ⟨⟨q.1.1 ∪ q.2, q.1.2 ∪ q.2⟩, ?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset hXsub hCU), ?_⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr (Finset.union_subset hYsub hCU)⟩
        intro heq
        dsimp only at heq
        have hXeqY : q.1.1 = q.1.2 := by
          ext x
          constructor
          · intro hx
            have hmem : x ∈ q.1.1 ∪ q.2 := Finset.mem_union_left _ hx
            rw [← heq] at hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact h1
            · exact False.elim (Finset.disjoint_left.mp hdisjXC hx h2)
          · intro hx
            have hmem : x ∈ q.1.2 ∪ q.2 := Finset.mem_union_left _ hx
            rw [heq] at hmem
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact h1
            · exact False.elim (Finset.disjoint_left.mp hdisjYC hx h2)
        rcases hneXY with ⟨x, hx⟩ | ⟨x, hx⟩
        · exact Finset.disjoint_left.mp hdisjXY hx (hXeqY ▸ hx)
        · exact Finset.disjoint_left.mp hdisjXY (hXeqY.symm ▸ hx) hx
      · have hs1 : (q.1.1 ∪ q.2) \ (q.1.2 ∪ q.2) = q.1.1 := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hx1 | hx2, hnot⟩
            · exact hx1
            · exact False.elim (hnot (Or.inr hx2))
          · intro hx
            refine ⟨Or.inl hx, ?_⟩
            rintro (hy | hc)
            · exact Finset.disjoint_left.mp hdisjXY hx hy
            · exact Finset.disjoint_left.mp hdisjXC hx hc
        have hs2 : (q.1.2 ∪ q.2) \ (q.1.1 ∪ q.2) = q.1.2 := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hx1 | hx2, hnot⟩
            · exact hx1
            · exact False.elim (hnot (Or.inr hx2))
          · intro hx
            refine ⟨Or.inl hx, ?_⟩
            rintro (hy | hc)
            · exact Finset.disjoint_left.mp hdisjXY hy hx
            · exact Finset.disjoint_left.mp hdisjYC hx hc
        have hi : (q.1.1 ∪ q.2) ∩ (q.1.2 ∪ q.2) = q.2 := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hx1 | hx2, hy1 | hy2⟩
            · exact False.elim (Finset.disjoint_left.mp hdisjXY hx1 hy1)
            · exact hy2
            · exact hx2
            · exact hx2
          · intro hx
            exact ⟨Or.inr hx, Or.inr hx⟩
        cases q with
        | mk xy c =>
          cases xy with
          | mk x y =>
            dsimp only at hs1 hs2 hi ⊢
            rw [hs1, hs2, hi]
    · intro p _
      rfl
  have hstep2 :
      (∑ q ∈ T, h q.1.1 q.1.2) =
      ∑ XY ∈ D, (2 : ℝ) ^ (R - XY.1.card - XY.2.card) * h XY.1 XY.2 := by
    dsimp only [T]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun XY hXY => ?_
    obtain ⟨hX, hY⟩ := Finset.mem_sigma.mp hXY
    obtain ⟨hYU, hdisjXY, _⟩ := Finset.mem_filter.mp hY
    have hXsub : XY.1 ⊆ U := Finset.mem_powerset.mp hX
    have hYsub : XY.2 ⊆ U := Finset.mem_powerset.mp hYU
    have hunion_sub : XY.1 ∪ XY.2 ⊆ U := Finset.union_subset hXsub hYsub
    have hcard_sdiff : (U \ (XY.1 ∪ XY.2)).card = R - XY.1.card - XY.2.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hunion_sub, Finset.card_union_of_disjoint hdisjXY]
      have hU : U.card = R := Finset.card_range R
      omega
    dsimp only
    rw [Finset.sum_const, Finset.card_powerset, hcard_sdiff, nsmul_eq_mul]
    push_cast
    rfl
  have hsplit :
      (∑ XY ∈ D, (2 : ℝ) ^ (R - XY.1.card - XY.2.card) * h XY.1 XY.2) =
      (∑ XY ∈ D.filter (fun XY => prodP XY.2 < prodP XY.1),
        (2 : ℝ) ^ (R - XY.1.card - XY.2.card) * h XY.1 XY.2) +
      (∑ XY ∈ D.filter (fun XY => ¬ prodP XY.2 < prodP XY.1),
        (2 : ℝ) ^ (R - XY.1.card - XY.2.card) * h XY.1 XY.2) :=
    (Finset.sum_filter_add_sum_filter_not D (fun XY => prodP XY.2 < prodP XY.1) _).symm
  have hsym_half :
      (∑ XY ∈ D.filter (fun XY => ¬ prodP XY.2 < prodP XY.1),
        (2 : ℝ) ^ (R - XY.1.card - XY.2.card) * h XY.1 XY.2) =
      (∑ XY ∈ D.filter (fun XY => prodP XY.2 < prodP XY.1),
        (2 : ℝ) ^ (R - XY.1.card - XY.2.card) * h XY.1 XY.2) := by
    refine Finset.sum_bij (fun XY _ => ⟨XY.2, XY.1⟩) ?_ ?_ ?_ ?_
    · intro XY hXY
      obtain ⟨hD, hnot⟩ := Finset.mem_filter.mp hXY
      obtain ⟨hX, hY⟩ := Finset.mem_sigma.mp hD
      obtain ⟨hYU, hdisjXY, hneXY⟩ := Finset.mem_filter.mp hY
      have hne_prod : prodP XY.1 ≠ prodP XY.2 := prodP_ne_of_disjoint hdisjXY hneXY
      have hlt : prodP XY.1 < prodP XY.2 := by omega
      refine Finset.mem_filter.mpr ⟨?_, hlt⟩
      exact Finset.mem_sigma.mpr ⟨hYU, Finset.mem_filter.mpr ⟨hX, hdisjXY.symm, hneXY.symm⟩⟩
    · intro XY₁ _ XY₂ _ heq
      have h2 : XY₁.2 = XY₂.2 := congrArg Sigma.fst heq
      have h1 : XY₁.1 = XY₂.1 := by
        have := (Sigma.mk.inj_iff.mp heq).2
        simpa using this
      cases XY₁; cases XY₂; simp only at h1 h2; subst h1; subst h2; rfl
    · intro XY hXY
      obtain ⟨hD, hlt⟩ := Finset.mem_filter.mp hXY
      obtain ⟨hX, hY⟩ := Finset.mem_sigma.mp hD
      obtain ⟨hYU, hdisjXY, hneXY⟩ := Finset.mem_filter.mp hY
      refine ⟨⟨XY.2, XY.1⟩, ?_, by cases XY; rfl⟩
      refine Finset.mem_filter.mpr ⟨?_, by dsimp only; omega⟩
      exact Finset.mem_sigma.mpr ⟨hYU, Finset.mem_filter.mpr ⟨hX, hdisjXY.symm, hneXY.symm⟩⟩
    · intro XY _
      rw [hsym XY.1 XY.2, show R - XY.2.card - XY.1.card = R - XY.1.card - XY.2.card by omega]
  have hD_lt_eq :
      D.filter (fun XY => prodP XY.2 < prodP XY.1) =
      U.powerset.sigma (fun X =>
        U.powerset.filter (fun Y => Disjoint X Y ∧ prodP Y < prodP X)) := by
    ext XY
    simp only [D, Finset.mem_filter, Finset.mem_sigma]
    constructor
    · rintro ⟨⟨hX, hY, hdisj, _⟩, hlt⟩
      exact ⟨hX, hY, hdisj, hlt⟩
    · rintro ⟨hX, hY, hdisj, hlt⟩
      refine ⟨⟨hX, hY, hdisj, Or.inl ?_⟩, hlt⟩
      by_contra hempty
      have hXe : XY.1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
      have h1 : prodP XY.1 = 1 := by simp [prodP, hXe]
      have hpos : 0 < prodP XY.2 := prodP_pos XY.2
      omega
  rw [hstep1, hstep2, hsplit, hsym_half, ← two_mul, hD_lt_eq, Finset.sum_sigma]

theorem OMA.solution : OMA.R_mo_230163_R1_H2_R1.H1 := by
  rintro ⟨K, hK, R₀, hclose⟩
  refine ⟨2 * K + 1, by positivity, R₀, fun R hR => ?_⟩
  let w : Finset ℕ → Finset ℕ → ℝ := fun X Y =>
    (max ((3 : ℝ) ^ R)⁻¹
      |(∑ j ∈ X, Real.log (Nat.nth Nat.Prime j : ℝ)) -
        (∑ j ∈ Y, Real.log (Nat.nth Nat.Prime j : ℝ))|)⁻¹
  have hw_sym : ∀ X Y, w X Y = w Y X := by
    intro X Y
    dsimp only [w]
    rw [abs_sub_comm]
  have hcancel :
      (∑ A ∈ (Finset.range R).powerset, ∑ B ∈ (Finset.range R).powerset.erase A,
        (max ((3 : ℝ) ^ R)⁻¹
          |(∑ j ∈ A, Real.log (Nat.nth Nat.Prime j : ℝ)) -
            (∑ j ∈ B, Real.log (Nat.nth Nat.Prime j : ℝ))|)⁻¹) =
      ∑ A ∈ (Finset.range R).powerset, ∑ B ∈ (Finset.range R).powerset.erase A,
        w (A \ B) (B \ A) := by
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    dsimp only [w]
    rw [sum_log_sub_cancel A B]
  rw [hcancel, disjoint_pair_factorization R w hw_sym]
  let isClose : Finset ℕ → Finset ℕ → Prop := fun X Y =>
    3 ^ R * (prodP X - prodP Y) < 2 ^ R * prodP X
  let dom : Finset ℕ → Finset (Finset ℕ) := fun X =>
    (Finset.range R).powerset.filter fun Y => Disjoint X Y ∧ prodP Y < prodP X
  have hsplit_inner : ∀ X ∈ (Finset.range R).powerset,
      (∑ Y ∈ dom X, (2 : ℝ) ^ (R - X.card - Y.card) * w X Y) =
      (∑ Y ∈ (dom X).filter (fun Y => isClose X Y), (2 : ℝ) ^ (R - X.card - Y.card) * w X Y) +
      (∑ Y ∈ (dom X).filter (fun Y => ¬ isClose X Y), (2 : ℝ) ^ (R - X.card - Y.card) * w X Y) :=
    fun X _ => (Finset.sum_filter_add_sum_filter_not (dom X) (fun Y => isClose X Y) _).symm
  have hsplit_all :
      (∑ X ∈ (Finset.range R).powerset, ∑ Y ∈ dom X, (2 : ℝ) ^ (R - X.card - Y.card) * w X Y) =
      (∑ X ∈ (Finset.range R).powerset,
        ∑ Y ∈ (dom X).filter (fun Y => isClose X Y), (2 : ℝ) ^ (R - X.card - Y.card) * w X Y) +
      (∑ X ∈ (Finset.range R).powerset,
        ∑ Y ∈ (dom X).filter (fun Y => ¬ isClose X Y),
          (2 : ℝ) ^ (R - X.card - Y.card) * w X Y) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hsplit_inner
  have hw_le_min : ∀ X Y : Finset ℕ, prodP Y < prodP X →
      w X Y ≤ min ((3 : ℝ) ^ R) ((prodP X : ℝ) / ((prodP X : ℝ) - (prodP Y : ℝ))) := by
    intro X Y hlt
    have hb_pos : (0 : ℝ) < (prodP Y : ℝ) := by exact_mod_cast prodP_pos Y
    have ha_pos : (0 : ℝ) < (prodP X : ℝ) := by exact_mod_cast prodP_pos X
    have hba : (prodP Y : ℝ) < (prodP X : ℝ) := by exact_mod_cast hlt
    have hdiff_pos : 0 < (prodP X : ℝ) - (prodP Y : ℝ) := sub_pos.mpr hba
    have hlog_eq :
        |(∑ j ∈ X, Real.log (Nat.nth Nat.Prime j : ℝ)) -
          (∑ j ∈ Y, Real.log (Nat.nth Nat.Prime j : ℝ))| =
        Real.log ((prodP X : ℝ) / (prodP Y : ℝ)) := by
      rw [sum_log_eq_log_prodP X, sum_log_eq_log_prodP Y,
        ← Real.log_div ha_pos.ne' hb_pos.ne', abs_of_pos]
      exact Real.log_pos ((one_lt_div hb_pos).mpr hba)
    have hlog_ge : ((prodP X : ℝ) - (prodP Y : ℝ)) / (prodP X : ℝ) ≤
        Real.log ((prodP X : ℝ) / (prodP Y : ℝ)) :=
      sub_div_le_log_div hb_pos hba
    have hmax_pos : 0 < max ((3 : ℝ) ^ R)⁻¹ (((prodP X : ℝ) - (prodP Y : ℝ)) / (prodP X : ℝ)) :=
      lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hmax_le :
        max ((3 : ℝ) ^ R)⁻¹ (((prodP X : ℝ) - (prodP Y : ℝ)) / (prodP X : ℝ)) ≤
        max ((3 : ℝ) ^ R)⁻¹ (Real.log ((prodP X : ℝ) / (prodP Y : ℝ))) :=
      max_le_max_left _ hlog_ge
    have hinv_le : w X Y ≤
        (max ((3 : ℝ) ^ R)⁻¹ (((prodP X : ℝ) - (prodP Y : ℝ)) / (prodP X : ℝ)))⁻¹ := by
      dsimp only [w]
      rw [hlog_eq]
      exact inv_anti₀ hmax_pos hmax_le
    have hdiv_inv :
        ((prodP X : ℝ) - (prodP Y : ℝ)) / (prodP X : ℝ) =
        ((prodP X : ℝ) / ((prodP X : ℝ) - (prodP Y : ℝ)))⁻¹ := by
      rw [inv_div]
    rw [hdiv_inv, inv_max_inv_eq_min (by positivity) (div_pos ha_pos hdiff_pos)] at hinv_le
    exact hinv_le
  have hclose_part :
      (∑ X ∈ (Finset.range R).powerset,
        ∑ Y ∈ (dom X).filter (fun Y => isClose X Y), (2 : ℝ) ^ (R - X.card - Y.card) * w X Y) ≤
      K * (6 : ℝ) ^ R := by
    have hfilt_eq : ∀ X : Finset ℕ,
        (dom X).filter (fun Y => isClose X Y) =
        (Finset.range R).powerset.filter (fun Y =>
          Disjoint X Y ∧
          (∏ j ∈ Y, Nat.nth Nat.Prime j) < (∏ j ∈ X, Nat.nth Nat.Prime j) ∧
          3 ^ R * ((∏ j ∈ X, Nat.nth Nat.Prime j) - (∏ j ∈ Y, Nat.nth Nat.Prime j)) <
            2 ^ R * (∏ j ∈ X, Nat.nth Nat.Prime j)) := by
      intro X
      ext Y
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      dsimp only [dom, isClose, prodP]
      tauto
    calc (∑ X ∈ (Finset.range R).powerset,
            ∑ Y ∈ (dom X).filter (fun Y => isClose X Y),
              (2 : ℝ) ^ (R - X.card - Y.card) * w X Y)
        ≤ ∑ X ∈ (Finset.range R).powerset,
            ∑ Y ∈ (dom X).filter (fun Y => isClose X Y),
              (2 : ℝ) ^ (R - X.card - Y.card) *
                min ((3 : ℝ) ^ R)
                  ((prodP X : ℝ) / ((prodP X : ℝ) - (prodP Y : ℝ))) := by
          refine Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun Y hY => ?_
          have hlt : prodP Y < prodP X := (Finset.mem_filter.mp (Finset.mem_filter.mp hY).1).2.2
          exact mul_le_mul_of_nonneg_left (hw_le_min X Y hlt) (by positivity)
      _ = ∑ X ∈ (Finset.range R).powerset,
            ∑ Y ∈ ((Finset.range R).powerset.filter (fun Y =>
              Disjoint X Y ∧
              (∏ j ∈ Y, Nat.nth Nat.Prime j) < (∏ j ∈ X, Nat.nth Nat.Prime j) ∧
              3 ^ R * ((∏ j ∈ X, Nat.nth Nat.Prime j) - (∏ j ∈ Y, Nat.nth Nat.Prime j)) <
                2 ^ R * (∏ j ∈ X, Nat.nth Nat.Prime j))),
              (2 : ℝ) ^ (R - X.card - Y.card) *
                min ((3 : ℝ) ^ R)
                  ((∏ j ∈ X, Nat.nth Nat.Prime j : ℝ) /
                    ((∏ j ∈ X, Nat.nth Nat.Prime j : ℝ) -
                      (∏ j ∈ Y, Nat.nth Nat.Prime j : ℝ))) := by
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [hfilt_eq X]
          refine Finset.sum_congr rfl fun Y _ => ?_
          simp only [prodP, Nat.cast_prod]
      _ ≤ K * (6 : ℝ) ^ R := hclose R hR
  have hfar_part :
      2 * (∑ X ∈ (Finset.range R).powerset,
        ∑ Y ∈ (dom X).filter (fun Y => ¬ isClose X Y),
          (2 : ℝ) ^ (R - X.card - Y.card) * w X Y) ≤ (6 : ℝ) ^ R := by
    have hw_far : ∀ X Y : Finset ℕ, prodP Y < prodP X → ¬ isClose X Y →
        w X Y ≤ ((3 : ℝ) / 2) ^ R := by
      intro X Y hlt hfar
      have ha_pos : (0 : ℝ) < (prodP X : ℝ) := by exact_mod_cast prodP_pos X
      have hba : (prodP Y : ℝ) < (prodP X : ℝ) := by exact_mod_cast hlt
      have hdiff_pos : 0 < (prodP X : ℝ) - (prodP Y : ℝ) := sub_pos.mpr hba
      have hfar_nat : 2 ^ R * prodP X ≤ 3 ^ R * (prodP X - prodP Y) := Nat.le_of_not_lt hfar
      have hfar_real : (2 : ℝ) ^ R * (prodP X : ℝ) ≤
          (3 : ℝ) ^ R * ((prodP X : ℝ) - (prodP Y : ℝ)) := by
        have hcast : ((2 ^ R * prodP X : ℕ) : ℝ) ≤ ((3 ^ R * (prodP X - prodP Y) : ℕ) : ℝ) := by
          exact_mod_cast hfar_nat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hlt.le] at hcast
        simpa using hcast
      have hratio_le : (prodP X : ℝ) / ((prodP X : ℝ) - (prodP Y : ℝ)) ≤ ((3 : ℝ) / 2) ^ R := by
        rw [div_pow, div_le_div_iff₀ hdiff_pos (by positivity)]
        linarith
      exact (hw_le_min X Y hlt).trans ((min_le_right _ _).trans hratio_le)
    have htot_count :
        2 * (∑ X ∈ (Finset.range R).powerset, ∑ Y ∈ dom X,
          (2 : ℝ) ^ (R - X.card - Y.card) * (1 : ℝ)) ≤ (4 : ℝ) ^ R := by
      rw [← disjoint_pair_factorization R (fun _ _ => (1 : ℝ)) (fun _ _ => rfl)]
      have hinner : ∀ A ∈ (Finset.range R).powerset,
          (∑ _B ∈ (Finset.range R).powerset.erase A, (1 : ℝ)) ≤ (2 : ℝ) ^ R := by
        intro A _
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : ((Finset.range R).powerset.erase A).card ≤ 2 ^ R := by
          calc ((Finset.range R).powerset.erase A).card
              ≤ (Finset.range R).powerset.card := Finset.card_le_card (Finset.erase_subset _ _)
            _ = 2 ^ R := by rw [Finset.card_powerset, Finset.card_range]
        exact_mod_cast hcard
      calc (∑ A ∈ (Finset.range R).powerset,
              ∑ _B ∈ (Finset.range R).powerset.erase A, (1 : ℝ))
          ≤ ∑ _A ∈ (Finset.range R).powerset, (2 : ℝ) ^ R := Finset.sum_le_sum hinner
        _ = (2 : ℝ) ^ R * (2 : ℝ) ^ R := by
            rw [Finset.sum_const, Finset.card_powerset, Finset.card_range, nsmul_eq_mul]
            push_cast
            rfl
        _ = (4 : ℝ) ^ R := by
            rw [← mul_pow]
            norm_num
    have hfar_le :
        (∑ X ∈ (Finset.range R).powerset,
          ∑ Y ∈ (dom X).filter (fun Y => ¬ isClose X Y),
            (2 : ℝ) ^ (R - X.card - Y.card) * w X Y) ≤
        ((3 : ℝ) / 2) ^ R * (∑ X ∈ (Finset.range R).powerset, ∑ Y ∈ dom X,
          (2 : ℝ) ^ (R - X.card - Y.card) * (1 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun X _ => ?_
      rw [Finset.mul_sum]
      calc (∑ Y ∈ (dom X).filter (fun Y => ¬ isClose X Y),
              (2 : ℝ) ^ (R - X.card - Y.card) * w X Y)
          ≤ ∑ Y ∈ (dom X).filter (fun Y => ¬ isClose X Y),
              ((3 : ℝ) / 2) ^ R * ((2 : ℝ) ^ (R - X.card - Y.card) * 1) := by
            refine Finset.sum_le_sum fun Y hY => ?_
            obtain ⟨hdom, hfar⟩ := Finset.mem_filter.mp hY
            have hlt : prodP Y < prodP X := (Finset.mem_filter.mp hdom).2.2
            have hw1 := hw_far X Y hlt hfar
            have hpow : 0 ≤ (2 : ℝ) ^ (R - X.card - Y.card) := by positivity
            calc (2 : ℝ) ^ (R - X.card - Y.card) * w X Y
                ≤ (2 : ℝ) ^ (R - X.card - Y.card) * ((3 : ℝ) / 2) ^ R :=
                  mul_le_mul_of_nonneg_left hw1 hpow
              _ = ((3 : ℝ) / 2) ^ R * ((2 : ℝ) ^ (R - X.card - Y.card) * 1) := by ring
        _ ≤ ∑ Y ∈ dom X, ((3 : ℝ) / 2) ^ R * ((2 : ℝ) ^ (R - X.card - Y.card) * 1) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro Y _ _
            positivity
    calc 2 * (∑ X ∈ (Finset.range R).powerset,
            ∑ Y ∈ (dom X).filter (fun Y => ¬ isClose X Y),
              (2 : ℝ) ^ (R - X.card - Y.card) * w X Y)
        ≤ 2 * (((3 : ℝ) / 2) ^ R * (∑ X ∈ (Finset.range R).powerset, ∑ Y ∈ dom X,
            (2 : ℝ) ^ (R - X.card - Y.card) * (1 : ℝ))) := by
          linarith
      _ = ((3 : ℝ) / 2) ^ R * (2 * (∑ X ∈ (Finset.range R).powerset, ∑ Y ∈ dom X,
            (2 : ℝ) ^ (R - X.card - Y.card) * (1 : ℝ))) := by ring
      _ ≤ ((3 : ℝ) / 2) ^ R * (4 : ℝ) ^ R :=
          mul_le_mul_of_nonneg_left htot_count (by positivity)
      _ = (6 : ℝ) ^ R := by
          rw [← mul_pow]
          norm_num
  rw [hsplit_all, mul_add]
  linarith
