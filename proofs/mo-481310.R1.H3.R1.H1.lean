import OMAReductions.R_mo_481310_R1_H3_R1

-- Proof of mo-481310.R1.H3.R1.H1
-- Credit: @A1wace-dev

/-
# Proof of `mo-481310.R1.H3.R1.H1`

We prove:
1. Positivity and injectivity of `a` on `Icc 1 N` directly from `a 1 = 1` and `Eligible`.
2. Exact hole-overshoot identity
   `((Icc 1 N) \ (Icc 1 N).image a).card = ((Icc 1 N).filter (fun i => N < a i)).card`.
3. Defining `Q = (Icc 1 N).biUnion (fun i => (a i).primeFactors.filter (fun p => 3 * N < 2 * p))`,
   every prime `p > (3 / 2) * N` dividing `a i` (`i ∈ Icc 1 N`) belongs to `Q`, and
   `Q.card` is bounded by the mid-spike count plus the giant-spike `Nat.log 2` sum.
-/

open Finset
open scoped BigOperators
open OMA.S_mo_481310 (Eligible)

private lemma a_pos {a : ℕ → ℕ} (ha : a 1 = 1)
    (step : ∀ i, 1 ≤ i → IsLeast {y | Eligible a i y} (a (i + 1)))
    {i : ℕ} (hi : 1 ≤ i) : 0 < a i := by
  rcases eq_or_lt_of_le hi with rfl | hgt
  · omega
  · have hprev := (step (i - 1) (by omega)).1.1
    rwa [Nat.sub_add_cancel hi] at hprev

private lemma a_injOn {a : ℕ → ℕ}
    (step : ∀ i, 1 ≤ i → IsLeast {y | Eligible a i y} (a (i + 1)))
    (N : ℕ) : Set.InjOn a (Icc 1 N : Set ℕ) := by
  intro i hi j hj heq
  have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hne := ((step (j - 1) (by omega)).1.2 i hi1 (by omega)).1
    rw [Nat.sub_add_cancel hj1] at hne
    exact False.elim (hne heq.symm)
  · rfl
  · have hne := ((step (i - 1) (by omega)).1.2 j hj1 (by omega)).1
    rw [Nat.sub_add_cancel hi1] at hne
    exact False.elim (hne heq)

private lemma holes_eq_overshoots {a : ℕ → ℕ} (ha : a 1 = 1)
    (step : ∀ i, 1 ≤ i → IsLeast {y | Eligible a i y} (a (i + 1)))
    (N : ℕ) :
    ((Icc 1 N) \ (Icc 1 N).image a).card = ((Icc 1 N).filter (fun i => N < a i)).card := by
  let S := Icc 1 N
  let A := S.image a
  have h1 : (S \ A).card + (S ∩ A).card = S.card := card_sdiff_add_card_inter S A
  have hinter_eq : S ∩ A = (S.filter (fun i => a i ≤ N)).image a := by
    ext y
    simp only [S, A, mem_inter, mem_Icc, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨_, hyN⟩, i, ⟨hi1, hiN⟩, rfl⟩
      exact ⟨i, ⟨⟨hi1, hiN⟩, hyN⟩, rfl⟩
    · rintro ⟨i, ⟨⟨hi1, hiN⟩, haiN⟩, rfl⟩
      have hpos : 0 < a i := a_pos ha step hi1
      exact ⟨⟨by omega, haiN⟩, i, ⟨hi1, hiN⟩, rfl⟩
  have hinj_sub : Set.InjOn a (S.filter (fun i => a i ≤ N) : Set ℕ) :=
    (a_injOn step N).mono fun i hi => (mem_filter.mp hi).1
  have hcard_inter : (S ∩ A).card = (S.filter (fun i => a i ≤ N)).card := by
    rw [hinter_eq, card_image_of_injOn hinj_sub]
  have hsplit : (S.filter (fun i => a i ≤ N)).card + (S.filter (fun i => ¬ a i ≤ N)).card = S.card :=
    card_filter_add_card_filter_not (s := S) (p := fun i => a i ≤ N)
  have hnot_eq : S.filter (fun i => ¬ a i ≤ N) = S.filter (fun i => N < a i) := by
    ext i
    simp only [mem_filter, not_le]
  rw [hnot_eq] at hsplit
  dsimp only [S, A] at h1 hcard_inter hsplit
  omega

private lemma large_primeFactors_eq_empty {x N : ℕ} (hx : 0 < x) (hle : 2 * x ≤ 3 * N) :
    x.primeFactors.filter (fun p => 3 * N < 2 * p) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨hpf, hbig⟩ := mem_filter.mp hp
  have hdvd : p ∣ x := Nat.dvd_of_mem_primeFactors hpf
  have hpx : p ≤ x := Nat.le_of_dvd hx hdvd
  omega

private lemma large_primeFactors_card_le_one {x N : ℕ} (hx : 0 < x) (hle : 4 * x ≤ 9 * N ^ 2) :
    (x.primeFactors.filter (fun p => 3 * N < 2 * p)).card ≤ 1 := by
  rw [card_le_one]
  intro p₁ hp₁ p₂ hp₂
  by_contra hne
  obtain ⟨hpf1, hbig1⟩ := mem_filter.mp hp₁
  obtain ⟨hpf2, hbig2⟩ := mem_filter.mp hp₂
  have hpr1 : p₁.Prime := Nat.prime_of_mem_primeFactors hpf1
  have hpr2 : p₂.Prime := Nat.prime_of_mem_primeFactors hpf2
  have hd1 : p₁ ∣ x := Nat.dvd_of_mem_primeFactors hpf1
  have hd2 : p₂ ∣ x := Nat.dvd_of_mem_primeFactors hpf2
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hpr1 hpr2).mpr hne
  have hmul_dvd : p₁ * p₂ ∣ x := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
  have hmul_le : p₁ * p₂ ≤ x := Nat.le_of_dvd hx hmul_dvd
  nlinarith

private lemma primeFactors_subset_card_le_log {x : ℕ} (hx : 0 < x) {F : Finset ℕ}
    (hsub : F ⊆ x.primeFactors) : F.card ≤ Nat.log 2 x := by
  have hdvd1 : (∏ p ∈ F, p) ∣ (∏ p ∈ x.primeFactors, p) :=
    Finset.prod_dvd_prod_of_subset F x.primeFactors (fun p => p) hsub
  have hdvd2 : (∏ p ∈ x.primeFactors, p) ∣ x := Nat.prod_primeFactors_dvd x
  have hprod_le : (∏ p ∈ F, p) ≤ x := Nat.le_of_dvd hx (hdvd1.trans hdvd2)
  have hpow_le : 2 ^ F.card ≤ ∏ p ∈ F, p := by
    calc 2 ^ F.card = ∏ _p ∈ F, 2 := by rw [prod_const]
      _ ≤ ∏ p ∈ F, p := prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).two_le
  exact Nat.le_log_of_pow_le (by norm_num) (hpow_le.trans hprod_le)

theorem OMA.solution : OMA.R_mo_481310_R1_H3_R1.H1 := by
  intro h2 a ha step T
  obtain ⟨N, hNT, hholes, hspikes⟩ := h2 a ha step T
  let F : ℕ → Finset ℕ := fun i => (a i).primeFactors.filter (fun p => 3 * N < 2 * p)
  let Q : Finset ℕ := (Icc 1 N).biUnion F
  refine ⟨N, hNT, Q, ?_, ?_, ?_⟩
  · rw [holes_eq_overshoots ha step N]
    exact hholes
  · have hQ_le : Q.card ≤
        ((Icc 1 N).filter (fun i => 3 * N < 2 * a i ∧ 4 * a i ≤ 9 * N ^ 2)).card +
        ∑ i ∈ (Icc 1 N).filter (fun i => 9 * N ^ 2 < 4 * a i), Nat.log 2 (a i) := by
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · simp [Q]
      let A := (Icc 1 N).filter (fun i => 2 * a i ≤ 3 * N)
      let B := (Icc 1 N).filter (fun i => 3 * N < 2 * a i ∧ 4 * a i ≤ 9 * N ^ 2)
      let C := (Icc 1 N).filter (fun i => 9 * N ^ 2 < 4 * a i)
      have hdisjAB : Disjoint A B := by
        rw [disjoint_left]
        intro i hiA hiB
        have h1 := (mem_filter.mp hiA).2
        have h2 := (mem_filter.mp hiB).2.1
        omega
      have hdisjAC : Disjoint A C := by
        rw [disjoint_left]
        intro i hiA hiC
        have h1 := (mem_filter.mp hiA).2
        have h2 := (mem_filter.mp hiC).2
        nlinarith
      have hdisjBC : Disjoint B C := by
        rw [disjoint_left]
        intro i hiB hiC
        have h1 := (mem_filter.mp hiB).2.2
        have h2 := (mem_filter.mp hiC).2
        omega
      have hdisjAB_C : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨hdisjAC, hdisjBC⟩
      have hcover : Icc 1 N = (A ∪ B) ∪ C := by
        ext i
        simp only [A, B, C, mem_union, mem_filter]
        constructor
        · intro hi
          rcases le_or_gt (2 * a i) (3 * N) with h1 | h1
          · exact Or.inl (Or.inl ⟨hi, h1⟩)
          · rcases le_or_gt (4 * a i) (9 * N ^ 2) with h2 | h2
            · exact Or.inl (Or.inr ⟨hi, h1, h2⟩)
            · exact Or.inr ⟨hi, h2⟩
        · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
      have hsumA : ∑ i ∈ A, (F i).card = 0 := by
        refine sum_eq_zero fun i hi => ?_
        obtain ⟨hiS, hle⟩ := mem_filter.mp hi
        have hpos : 0 < a i := a_pos ha step (mem_Icc.mp hiS).1
        dsimp only [F]
        rw [large_primeFactors_eq_empty hpos hle, card_empty]
      have hsumB : ∑ i ∈ B, (F i).card ≤ B.card := by
        calc ∑ i ∈ B, (F i).card ≤ ∑ _i ∈ B, 1 := by
              refine sum_le_sum fun i hi => ?_
              obtain ⟨hiS, _, hle⟩ := mem_filter.mp hi
              exact large_primeFactors_card_le_one (a_pos ha step (mem_Icc.mp hiS).1) hle
          _ = B.card := by simp
      have hsumC : ∑ i ∈ C, (F i).card ≤ ∑ i ∈ C, Nat.log 2 (a i) := by
        refine sum_le_sum fun i hi => ?_
        have hiS := (mem_filter.mp hi).1
        exact primeFactors_subset_card_le_log (a_pos ha step (mem_Icc.mp hiS).1) (filter_subset _ _)
      calc Q.card ≤ ∑ i ∈ Icc 1 N, (F i).card := card_biUnion_le
        _ = (∑ i ∈ A, (F i).card) + (∑ i ∈ B, (F i).card) + ∑ i ∈ C, (F i).card := by
            rw [hcover, sum_union hdisjAB_C, sum_union hdisjAB]
        _ ≤ 0 + B.card + ∑ i ∈ C, Nat.log 2 (a i) := by omega
        _ = B.card + ∑ i ∈ C, Nat.log 2 (a i) := by omega
    exact le_trans (Nat.mul_le_mul_left _ hQ_le) hspikes
  · intro i hi p hp hbig hdvd
    have hpos : 0 < a i := a_pos ha step (mem_Icc.mp hi).1
    refine mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨?_, hbig⟩⟩
    exact Nat.mem_primeFactors.mpr ⟨hp, hdvd, hpos.ne'⟩
