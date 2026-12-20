import OMAReductions.R_oeis_a047949_R3_H2_R1
import Mathlib

-- Step oeis-a047949.R3.H2.R1.H1: hypothesis H1 of reduction oeis-a047949.R3.H2.R1
-- Credit: @A1wace-dev

/-
Unconditional proof of `OMA.R_oeis_a047949_R3_H2_R1.H1`:
1. Even prime powers below `2n` are powers of `2`, so `E_2 <= (Nat.log 2 (2n)) * log 2 <= log (2n)`.
2. Proper prime powers `a < 2n` group by `p = a.minFac <= Nat.sqrt (2n)`. Each prime fiber sums
   to at most `(Nat.log p (2n)) * log p <= log (2n)`, and mod-6 sieving gives at most
   `Nat.sqrt (2n) / 3 + 3` primes `<= Nat.sqrt (2n)`.
3. Symmetry `a |-> 2n - a` bounds the non-prime-pair Goldbach von Mangoldt sum by
   `2 * (Nat.sqrt (2n) / 3 + 3) * (log (2n))^2`.
-/

namespace OMA.P_oeis_a047949_R3_H2_R1_H1

private lemma isPrimePow_eq_prime_pow {a : ℕ} (ha : IsPrimePow a) :
    ∃ p k : ℕ, Nat.Prime p ∧ 1 ≤ k ∧ a = p ^ k := by
  rw [isPrimePow_nat_iff] at ha
  rcases ha with ⟨p, k, hp, hk, hpk⟩
  exact ⟨p, k, hp, hk, hpk.symm⟩

private lemma minFac_eq_of_eq_prime_pow {a p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) (h : a = p ^ k) :
    a.minFac = p := by
  have ha1 : a ≠ 1 := by
    rw [h]
    exact ne_of_gt (one_lt_pow₀ hp.one_lt (by omega))
  have hmf_p : a.minFac.Prime := Nat.minFac_prime ha1
  have hmf_dvd : a.minFac ∣ p ^ k := h ▸ Nat.minFac_dvd a
  have hmf_dvd_p : a.minFac ∣ p := hmf_p.dvd_of_dvd_pow hmf_dvd
  exact (hp.eq_one_or_self_of_dvd _ hmf_dvd_p).resolve_left hmf_p.ne_one

private lemma sum_vonMangoldt_prime_pows_le (N p : ℕ) (hN : 2 ≤ N) (hp : Nat.Prime p) :
    ∑ a ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k), ArithmeticFunction.vonMangoldt a ≤
      Real.log N := by
  rw [Finset.sum_image]
  · have hterm : ∀ k ∈ Finset.Icc 1 (Nat.log p N),
        ArithmeticFunction.vonMangoldt (p ^ k) = Real.log p := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc]
    have hcard : Nat.log p N + 1 - 1 = Nat.log p N := by omega
    rw [hcard, nsmul_eq_mul, ← Real.log_pow]
    have hpow_le : (p : ℝ) ^ (Nat.log p N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self p (by omega : N ≠ 0)
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (Nat.log p N) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      positivity
    exact Real.log_le_log hpow_pos hpow_le
  · intro x _ y _ hxy
    exact Nat.pow_right_injective hp.two_le hxy

private lemma sum_even_vonMangoldt_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ a ∈ (Finset.Ioo 0 N).filter Even, ArithmeticFunction.vonMangoldt a ≤ Real.log N := by
  let s := ((Finset.Ioo 0 N).filter Even).filter IsPrimePow
  have hfilt :
      ∑ a ∈ (Finset.Ioo 0 N).filter Even, ArithmeticFunction.vonMangoldt a =
      ∑ a ∈ s, ArithmeticFunction.vonMangoldt a := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hpp : IsPrimePow a
    · simp [hpp]
    · simp [hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  rw [hfilt]
  have hsub : s ⊆ (Finset.Icc 1 (Nat.log 2 N)).image (fun k => 2 ^ k) := by
    intro a ha
    simp only [s, Finset.mem_filter, Finset.mem_Ioo] at ha
    obtain ⟨⟨⟨_, haN⟩, heven⟩, hpp⟩ := ha
    obtain ⟨p, k, hp, hk, rfl⟩ := isPrimePow_eq_prime_pow hpp
    have h2dvd : 2 ∣ p ^ k := even_iff_two_dvd.mp heven
    have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow h2dvd
    have hp2 : p = 2 := ((hp.eq_one_or_self_of_dvd 2 h2p).resolve_left (by omega)).symm
    subst hp2
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le (by omega) (by omega)⟩, rfl⟩
  calc
    ∑ a ∈ s, ArithmeticFunction.vonMangoldt a
      ≤ ∑ a ∈ (Finset.Icc 1 (Nat.log 2 N)).image (fun k => 2 ^ k),
          ArithmeticFunction.vonMangoldt a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ Real.log N := sum_vonMangoldt_prime_pows_le N 2 hN Nat.prime_two

private lemma prime_card_le (M : ℕ) :
    ((Finset.Icc 2 M).filter Nat.Prime).card ≤ M / 3 + 3 := by
  let S : Finset ℕ :=
    ({2, 3} : Finset ℕ) ∪
      ((Finset.Icc 1 (M / 6)).image (fun q => 6 * q + 1) ∪
        (Finset.range (M / 6 + 1)).image (fun q => 6 * q + 5))
  have hsub : (Finset.Icc 2 M).filter Nat.Prime ⊆ S := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    obtain ⟨⟨hp2, hpM⟩, hprime⟩ := hp
    by_cases h2 : p = 2
    · subst h2; simp [S]
    by_cases h3 : p = 3
    · subst h3; simp [S]
    have hnd2 : ¬ (2 ∣ p) := by
      intro hd
      exact h2 ((hprime.eq_one_or_self_of_dvd 2 hd).resolve_left (by omega)).symm
    have hnd3 : ¬ (3 ∣ p) := by
      intro hd
      exact h3 ((hprime.eq_one_or_self_of_dvd 3 hd).resolve_left (by omega)).symm
    have hmod : p % 6 = 1 ∨ p % 6 = 5 := by omega
    rcases hmod with h1 | h5
    · simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_Icc, Finset.mem_range]
      right; left
      exact ⟨p / 6, ⟨by omega, by omega⟩, by omega⟩
    · simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_Icc, Finset.mem_range]
      right; right
      exact ⟨p / 6, by omega, by omega⟩
  have hcard : S.card ≤ M / 3 + 3 := by
    have h1 : S.card ≤ ({2, 3} : Finset ℕ).card +
        (((Finset.Icc 1 (M / 6)).image (fun q => 6 * q + 1)).card +
          ((Finset.range (M / 6 + 1)).image (fun q => 6 * q + 5)).card) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    have h2 : ({2, 3} : Finset ℕ).card ≤ 2 := by decide
    have h3 : ((Finset.Icc 1 (M / 6)).image (fun q => 6 * q + 1)).card ≤ M / 6 := by
      refine Finset.card_image_le.trans ?_
      rw [Nat.card_Icc]
      omega
    have h4 : ((Finset.range (M / 6 + 1)).image (fun q => 6 * q + 5)).card ≤ M / 6 + 1 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_range]
    omega
  exact (Finset.card_le_card hsub).trans hcard

private lemma sum_nonprime_vonMangoldt_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ a ∈ (Finset.Ioo 0 N).filter (fun a => ¬ Nat.Prime a), ArithmeticFunction.vonMangoldt a ≤
      ((Nat.sqrt N / 3 + 3 : ℕ) : ℝ) * Real.log N := by
  let s := ((Finset.Ioo 0 N).filter (fun a => ¬ Nat.Prime a)).filter IsPrimePow
  have hfilt :
      ∑ a ∈ (Finset.Ioo 0 N).filter (fun a => ¬ Nat.Prime a), ArithmeticFunction.vonMangoldt a =
      ∑ a ∈ s, ArithmeticFunction.vonMangoldt a := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hpp : IsPrimePow a
    · simp [hpp]
    · simp [hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  rw [hfilt]
  let P := (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime
  have hmaps : ∀ a ∈ s, a.minFac ∈ P := by
    intro a ha
    simp only [s, Finset.mem_filter, Finset.mem_Ioo] at ha
    obtain ⟨⟨⟨_, haN⟩, hnp⟩, hpp⟩ := ha
    obtain ⟨p, k, hp, hk, rfl⟩ := isPrimePow_eq_prime_pow hpp
    have hmf : (p ^ k).minFac = p := minFac_eq_of_eq_prime_pow hp hk rfl
    rw [hmf]
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [pow_one] at hnp
      exact hnp hp
    have hpsq : p * p ≤ N := by
      calc
        p * p = p ^ 2 := by ring
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ N := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_sqrt.mpr hpsq⟩, hp⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ p ∈ P,
      ∑ a ∈ s.filter (fun a => a.minFac = p), ArithmeticFunction.vonMangoldt a ≤ Real.log N := by
    intro p hp
    have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hsub : s.filter (fun a => a.minFac = p) ⊆
        (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k) := by
      intro a ha
      simp only [s, Finset.mem_filter, Finset.mem_Ioo] at ha
      obtain ⟨⟨⟨⟨_, haN⟩, _⟩, hpp⟩, hmf⟩ := ha
      obtain ⟨q, k, hq, hk, rfl⟩ := isPrimePow_eq_prime_pow hpp
      have hqp : q = p := by
        rw [minFac_eq_of_eq_prime_pow hq hk rfl] at hmf
        exact hmf
      subst hqp
      rw [Finset.mem_image]
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le hprime.one_lt (by omega)⟩, rfl⟩
    calc
      ∑ a ∈ s.filter (fun a => a.minFac = p), ArithmeticFunction.vonMangoldt a
        ≤ ∑ a ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k),
            ArithmeticFunction.vonMangoldt a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ Real.log N := sum_vonMangoldt_prime_pows_le N p hN hprime
  calc
    ∑ p ∈ P, ∑ a ∈ s.filter (fun a => a.minFac = p), ArithmeticFunction.vonMangoldt a
      ≤ ∑ _p ∈ P, Real.log N := Finset.sum_le_sum hfiber
    _ = (P.card : ℝ) * Real.log N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.sqrt N / 3 + 3 : ℕ) : ℝ) * Real.log N := by
      have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have hcard_le : (P.card : ℝ) ≤ ((Nat.sqrt N / 3 + 3 : ℕ) : ℝ) := by
        exact_mod_cast prime_card_le (Nat.sqrt N)
      exact mul_le_mul_of_nonneg_right hcard_le hlog_nn

private lemma sum_nonprime_pair_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ a ∈ (Finset.Ioo 0 N).filter (fun a => ¬ (Nat.Prime a ∧ Nat.Prime (N - a))),
      ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - a) ≤
      2 * ((Nat.sqrt N / 3 + 3 : ℕ) : ℝ) * (Real.log N) ^ 2 := by
  let S1 := (Finset.Ioo 0 N).filter (fun a => ¬ Nat.Prime a)
  let S2 := (Finset.Ioo 0 N).filter (fun a => ¬ Nat.Prime (N - a))
  have hsub : (Finset.Ioo 0 N).filter (fun a => ¬ (Nat.Prime a ∧ Nat.Prime (N - a))) ⊆ S1 ∪ S2 := by
    intro a ha
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter] at ha ⊢
    tauto
  have hnn : ∀ a : ℕ,
      0 ≤ ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - a) := fun _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hle_union :
      ∑ a ∈ (Finset.Ioo 0 N).filter (fun a => ¬ (Nat.Prime a ∧ Nat.Prime (N - a))),
        ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - a) ≤
      ∑ a ∈ S1, ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - a) +
      ∑ a ∈ S2, ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - a) := by
    calc
      _ ≤ ∑ a ∈ S1 ∪ S2,
            ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - a) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hnn a
      _ ≤ _ := by
          have hui := Finset.sum_union_inter (s₁ := S1) (s₂ := S2)
            (f := fun a => ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - a))
          have hinter : 0 ≤ ∑ a ∈ S1 ∩ S2,
              ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - a) :=
            Finset.sum_nonneg fun a _ => hnn a
          linarith
  have hsym :
      ∑ a ∈ S2, ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - a) =
      ∑ a ∈ S1, ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - a) := by
    refine Finset.sum_bij (fun a _ => N - a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [S1, S2, Finset.mem_filter, Finset.mem_Ioo] at ha ⊢
      exact ⟨⟨by omega, by omega⟩, ha.2⟩
    · intro a1 ha1 a2 ha2 heq
      simp only [S2, Finset.mem_filter, Finset.mem_Ioo] at ha1 ha2
      omega
    · intro b hb
      simp only [S1, Finset.mem_filter, Finset.mem_Ioo] at hb
      refine ⟨N - b, ?_, by omega⟩
      simp only [S2, Finset.mem_filter, Finset.mem_Ioo]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [show N - (N - b) = b by omega]
      exact hb.2
    · intro a ha
      simp only [S2, Finset.mem_filter, Finset.mem_Ioo] at ha
      rw [show N - (N - a) = a by omega, mul_comm]
  have hS1 :
      ∑ a ∈ S1, ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (N - a) ≤
      (∑ a ∈ S1, ArithmeticFunction.vonMangoldt a) * Real.log N := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun a ha => ?_
    simp only [S1, Finset.mem_filter, Finset.mem_Ioo] at ha
    have hlog_le : ArithmeticFunction.vonMangoldt (N - a) ≤ Real.log N := by
      refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < N - a))
        (by exact_mod_cast (by omega : N - a ≤ N))
    exact mul_le_mul_of_nonneg_left hlog_le ArithmeticFunction.vonMangoldt_nonneg
  have hlog_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hS1' :
      (∑ a ∈ S1, ArithmeticFunction.vonMangoldt a) * Real.log N ≤
        ((Nat.sqrt N / 3 + 3 : ℕ) : ℝ) * (Real.log N) ^ 2 := by
    calc
      (∑ a ∈ S1, ArithmeticFunction.vonMangoldt a) * Real.log N
        ≤ (((Nat.sqrt N / 3 + 3 : ℕ) : ℝ) * Real.log N) * Real.log N :=
          mul_le_mul_of_nonneg_right (sum_nonprime_vonMangoldt_le N hN) hlog_nn
      _ = ((Nat.sqrt N / 3 + 3 : ℕ) : ℝ) * (Real.log N) ^ 2 := by ring
  linarith

end OMA.P_oeis_a047949_R3_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a047949_R3_H2_R1.H1 := by
  intro n hn _
  have h2n : 2 ≤ 2 * n := by omega
  have h1 := OMA.P_oeis_a047949_R3_H2_R1_H1.sum_nonprime_pair_le (2 * n) h2n
  have h2 := OMA.P_oeis_a047949_R3_H2_R1_H1.sum_even_vonMangoldt_le (2 * n) h2n
  have hPsi_nn : 0 ≤ ∑ a ∈ Finset.Ioo 0 (2 * n), ArithmeticFunction.vonMangoldt a :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul1 :
      (n : ℝ) * ∑ a ∈ (Finset.Ioo 0 (2 * n)).filter
          (fun a => ¬ (Nat.Prime a ∧ Nat.Prime (2 * n - a))),
        ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (2 * n - a) ≤
      (n : ℝ) * (2 * ((Nat.sqrt (2 * n) / 3 + 3 : ℕ) : ℝ) * (Real.log (2 * n)) ^ 2) :=
    mul_le_mul_of_nonneg_left (by simpa [Nat.cast_mul, Nat.cast_ofNat] using h1) hn_nn
  have hmul2 :
      2 * (∑ a ∈ Finset.Ioo 0 (2 * n), ArithmeticFunction.vonMangoldt a) *
        (∑ a ∈ (Finset.Ioo 0 (2 * n)).filter Even, ArithmeticFunction.vonMangoldt a) ≤
      2 * (∑ a ∈ Finset.Ioo 0 (2 * n), ArithmeticFunction.vonMangoldt a) * Real.log (2 * n) :=
    mul_le_mul_of_nonneg_left (by simpa [Nat.cast_mul, Nat.cast_ofNat] using h2) (by linarith)
  linarith
