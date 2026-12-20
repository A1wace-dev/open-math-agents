import OMAReductions.R_oeis_a053001_R1_H2_R1

-- Proof of oeis-a053001.R1.H2.R1.H1
-- Credit: @A1wace-dev

/-
# Proof of `oeis-a053001.R1.H2.R1.H1`

We prove the exact identity: for every `n ≥ 512`,
`∑ k ∈ Ioo ((n - 1)^2) (n^2), ∑ d ∈ (k.divisorsAntidiagonal.filter (n^11 < d.1^10)).filter (d.2^2 ≤ n), (μ d.1 : ℝ) * log d.2`
equals
`∑ d ∈ Icc 2 (Nat.sqrt n), Real.log d * ((∑ m ∈ Ioc ((n - 1)^2 / d) ((n^2 - 1) / d), μ m : ℤ) : ℝ)`.
-/

open Finset ArithmeticFunction
open scoped BigOperators

private lemma sub_one_pow_five_gt_pow_four {n : ℕ} (hn : 512 ≤ n) :
    n ^ 4 < (n - 1) ^ 5 := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 6 := ⟨n - 6, by omega⟩
  have h1 : (r + 6 - 1) ^ 5 = (r + 5) ^ 5 := by congr 1
  rw [h1]
  have hdiff : (r + 5) ^ 5 - (r + 6) ^ 4 > 0 := by
    have hexp : (r + 5) ^ 5 = (r + 6) ^ 4 + (r ^ 5 + 24 * r ^ 4 + 226 * r ^ 3 + 1034 * r ^ 2 + 2261 * r + 1829) := by
      ring
    omega
  omega

private lemma filter_vacuous {n k m d : ℕ} (hn : 512 ≤ n) (hk : (n - 1) ^ 2 < k)
    (hmd : m * d = k) (hd2 : d ^ 2 ≤ n) : n ^ 11 < m ^ 10 := by
  have hsq : (n - 1) ^ 4 ≤ m ^ 2 * n := by
    have h1 : (n - 1) ^ 4 ≤ k ^ 2 := by
      calc (n - 1) ^ 4 = ((n - 1) ^ 2) ^ 2 := by ring
        _ ≤ k ^ 2 := Nat.pow_le_pow_left hk.le 2
    have h2 : k ^ 2 = m ^ 2 * d ^ 2 := by rw [← hmd, mul_pow]
    have h3 : m ^ 2 * d ^ 2 ≤ m ^ 2 * n := Nat.mul_le_mul_left (m ^ 2) hd2
    omega
  have hpow5 : (n - 1) ^ 20 ≤ m ^ 10 * n ^ 5 := by
    calc (n - 1) ^ 20 = ((n - 1) ^ 4) ^ 5 := by ring
      _ ≤ (m ^ 2 * n) ^ 5 := Nat.pow_le_pow_left hsq 5
      _ = m ^ 10 * n ^ 5 := by ring
  have hpow4 : n ^ 16 < (n - 1) ^ 20 := by
    calc n ^ 16 = (n ^ 4) ^ 4 := by ring
      _ < ((n - 1) ^ 5) ^ 4 := Nat.pow_lt_pow_left (sub_one_pow_five_gt_pow_four hn) (by norm_num)
      _ = (n - 1) ^ 20 := by ring
  have hmul : n ^ 11 * n ^ 5 < m ^ 10 * n ^ 5 := by
    have heq : n ^ 11 * n ^ 5 = n ^ 16 := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma exact_swap_identity {n : ℕ} (hn : 512 ≤ n) :
    (∑ k ∈ Ioo ((n - 1) ^ 2) (n ^ 2),
      ∑ d ∈ (k.divisorsAntidiagonal.filter (fun d => n ^ 11 < d.1 ^ 10)).filter
          (fun d => d.2 ^ 2 ≤ n),
        (moebius d.1 : ℝ) * Real.log (d.2 : ℝ)) =
    ∑ d ∈ Icc 2 (Nat.sqrt n),
      Real.log (d : ℝ) *
        ((∑ m ∈ Ioc ((n - 1) ^ 2 / d) ((n ^ 2 - 1) / d), (moebius m : ℤ) : ℤ) : ℝ) := by
  have hdrop_vacuous : ∀ k ∈ Ioo ((n - 1) ^ 2) (n ^ 2),
      (k.divisorsAntidiagonal.filter (fun d => n ^ 11 < d.1 ^ 10)).filter
          (fun d => d.2 ^ 2 ≤ n) =
      k.divisorsAntidiagonal.filter (fun d => d.2 ^ 2 ≤ n) := by
    intro k hk
    ext p
    rw [mem_filter, mem_filter, mem_filter]
    constructor
    · rintro ⟨⟨hp, _⟩, hd2⟩
      exact ⟨hp, hd2⟩
    · rintro ⟨hp, hd2⟩
      have hmd : p.1 * p.2 = k := (Nat.mem_divisorsAntidiagonal.mp hp).1
      exact ⟨⟨hp, filter_vacuous hn (mem_Ioo.mp hk).1 hmd hd2⟩, hd2⟩
  have hdrop_one : ∀ k ∈ Ioo ((n - 1) ^ 2) (n ^ 2),
      (∑ d ∈ k.divisorsAntidiagonal.filter (fun d => d.2 ^ 2 ≤ n),
        (moebius d.1 : ℝ) * Real.log (d.2 : ℝ)) =
      ∑ d ∈ k.divisorsAntidiagonal.filter (fun d => 2 ≤ d.2 ∧ d.2 ^ 2 ≤ n),
        (moebius d.1 : ℝ) * Real.log (d.2 : ℝ) := by
    intro k hk
    refine (Finset.sum_subset ?_ ?_).symm
    · intro p hp
      obtain ⟨hpa, _, hd2⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hpa, hd2⟩
    · intro p hp hnot
      obtain ⟨hpa, hd2⟩ := mem_filter.mp hp
      have hpos : 0 < p.2 := by
        have hne : k ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hpa).2
        have hmul : p.1 * p.2 = k := (Nat.mem_divisorsAntidiagonal.mp hpa).1
        by_contra h0
        have hp2 : p.2 = 0 := by omega
        rw [hp2, mul_zero] at hmul
        exact hne hmul.symm
      have hp2_lt2 : ¬ 2 ≤ p.2 := fun h2 => hnot (mem_filter.mpr ⟨hpa, h2, hd2⟩)
      have hp2_eq1 : p.2 = 1 := by omega
      rw [hp2_eq1]
      simp
  have hstep1 :
      (∑ k ∈ Ioo ((n - 1) ^ 2) (n ^ 2),
        ∑ d ∈ (k.divisorsAntidiagonal.filter (fun d => n ^ 11 < d.1 ^ 10)).filter
            (fun d => d.2 ^ 2 ≤ n),
          (moebius d.1 : ℝ) * Real.log (d.2 : ℝ)) =
      ∑ k ∈ Ioo ((n - 1) ^ 2) (n ^ 2),
        ∑ d ∈ k.divisorsAntidiagonal.filter (fun d => 2 ≤ d.2 ∧ d.2 ^ 2 ≤ n),
          (moebius d.1 : ℝ) * Real.log (d.2 : ℝ) := by
    refine sum_congr rfl fun k hk => ?_
    rw [hdrop_vacuous k hk, hdrop_one k hk]
  rw [hstep1, sum_sigma']
  have hrhs_cast :
      (∑ d ∈ Icc 2 (Nat.sqrt n),
        Real.log (d : ℝ) *
          ((∑ m ∈ Ioc ((n - 1) ^ 2 / d) ((n ^ 2 - 1) / d), (moebius m : ℤ) : ℤ) : ℝ)) =
      ∑ d ∈ Icc 2 (Nat.sqrt n),
        ∑ m ∈ Ioc ((n - 1) ^ 2 / d) ((n ^ 2 - 1) / d),
          (moebius m : ℝ) * Real.log (d : ℝ) := by
    refine sum_congr rfl fun d _ => ?_
    rw [Int.cast_sum, Finset.mul_sum]
    refine sum_congr rfl fun m _ => ?_
    ring
  rw [hrhs_cast, sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2.2, x.2.1⟩) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hk, hfilt⟩ := mem_sigma.mp hx
    obtain ⟨hklo, hkhi⟩ := mem_Ioo.mp hk
    obtain ⟨hpa, hd2_ge2, hd2_sq⟩ := mem_filter.mp hfilt
    have hmd : x.2.1 * x.2.2 = x.1 := (Nat.mem_divisorsAntidiagonal.mp hpa).1
    have hd_pos : 0 < x.2.2 := by omega
    have hd_le_sqrt : x.2.2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using hd2_sq)
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd2_ge2, hd_le_sqrt⟩, mem_Ioc.mpr ⟨?_, ?_⟩⟩
    · dsimp only
      exact (Nat.div_lt_iff_lt_mul hd_pos).mpr (by omega)
    · dsimp only
      exact (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
  · intro x₁ hx₁ x₂ hx₂ heq
    have h2 : x₁.2.2 = x₂.2.2 := congrArg Sigma.fst heq
    have h1 : x₁.2.1 = x₂.2.1 := by
      have := (Sigma.mk.inj_iff.mp heq).2
      simpa using this
    have hk1 : x₁.2.1 * x₁.2.2 = x₁.1 :=
      (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_sigma.mp hx₁).2).1).1
    have hk2 : x₂.2.1 * x₂.2.2 = x₂.1 :=
      (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_sigma.mp hx₂).2).1).1
    have hfst : x₁.1 = x₂.1 := by rw [← hk1, ← hk2, h1, h2]
    cases x₁ with
    | mk k1 p1 =>
      cases p1 with
      | mk m1 d1 =>
        cases x₂ with
        | mk k2 p2 =>
          cases p2 with
          | mk m2 d2 =>
            simp only at hfst h1 h2
            subst hfst; subst h1; subst h2; rfl
  · intro y hy
    obtain ⟨hd_mem, hm_mem⟩ := mem_sigma.mp hy
    obtain ⟨hd_ge2, hd_le_sqrt⟩ := mem_Icc.mp hd_mem
    obtain ⟨hm_lo, hm_hi⟩ := mem_Ioc.mp hm_mem
    have hd_pos : 0 < y.1 := by omega
    have hd_sq : y.1 ^ 2 ≤ n := by
      have hsq := Nat.le_sqrt.mp hd_le_sqrt
      simpa [sq] using hsq
    have hprod_lo : (n - 1) ^ 2 < y.2 * y.1 := (Nat.div_lt_iff_lt_mul hd_pos).mp hm_lo
    have hprod_hi : y.2 * y.1 < n ^ 2 := by
      have hle : y.2 * y.1 ≤ n ^ 2 - 1 := (Nat.le_div_iff_mul_le hd_pos).mp hm_hi
      have hn2 : 1 ≤ n ^ 2 := by nlinarith
      omega
    have hprod_ne0 : y.2 * y.1 ≠ 0 := by
      have hpos : 0 < (n - 1) ^ 2 := pow_pos (by omega) 2
      omega
    refine ⟨⟨y.2 * y.1, (y.2, y.1)⟩, ?_, by cases y; rfl⟩
    refine mem_sigma.mpr ⟨mem_Ioo.mpr ⟨hprod_lo, hprod_hi⟩, mem_filter.mpr ⟨?_, hd_ge2, hd_sq⟩⟩
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hprod_ne0⟩
  · intro x _
    rfl

theorem OMA.solution : OMA.R_oeis_a053001_R1_H2_R1.H1 := by
  intro h2 n hn
  rw [exact_swap_identity hn]
  exact h2 n hn
