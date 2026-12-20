import OMAReductions.R_OeisA1157_conjecture_R3_H2_R1

-- Proof of OeisA1157.conjecture.R3.H2.R1.H1
-- Credit: @A1wace-dev

/-
# Proof of `OeisA1157.conjecture.R3.H2.R1.H1`

We prove the four-step bridge:
1. Elimination of `Int.fract` and `ℚ` via `R3.ratio_bounds` and `R3.fract_eq_self_sub_one`.
2. Cancellation of the maximal shared exact-prime-power factor `g` using `Nat.factorization` and
   multiplicativity of `sigma k`.
3. Strict monotonicity of `sigma k x / x ^ k` under proper divisibility (`x ∣ y` and `x ≠ y`).
4. Oddness of `sigma k (2 ^ a)` for `k ≥ 1` and derivation of the 2-adic divisibility obstruction
   `2 ^ (k * (v_2(m') - v_2(n'))) ∣ sigma k (m' / 2 ^ v_2(m'))` when `v_2(n') < v_2(m')`.
-/

open ArithmeticFunction Finset

private lemma sigma_pos {k n : ℕ} (hn : 0 < n) : 0 < sigma k n := by
  rw [sigma_apply]
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn.ne'
  have hle : 1 ^ k ≤ ∑ d ∈ n.divisors, d ^ k :=
    single_le_sum (f := fun d => d ^ k) (fun _ _ => Nat.zero_le _) h1
  simp only [one_pow] at hle
  omega

private lemma sigma_two_pow_odd {k a : ℕ} (hk : 1 ≤ k) : Odd (sigma k (2 ^ a)) := by
  rw [sigma_apply, Nat.divisors_prime_pow Nat.prime_two, sum_map]
  have hsum : ∑ i ∈ range (a + 1), (2 ^ i) ^ k = 1 + ∑ i ∈ Ico 1 (a + 1), (2 ^ i) ^ k := by
    have hsplit : range (a + 1) = insert 0 (Ico 1 (a + 1)) := by
      ext i
      simp only [mem_range, mem_insert, mem_Ico]
      omega
    rw [hsplit, sum_insert (by simp)]
    simp
  simp only [Function.Embedding.coeFn_mk]
  rw [hsum]
  have heven : 2 ∣ ∑ i ∈ Ico 1 (a + 1), (2 ^ i) ^ k := by
    refine dvd_sum fun i hi => ?_
    have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
    have h2 : 2 ∣ 2 ^ i := dvd_pow_self 2 (by omega)
    exact h2.trans (dvd_pow_self (2 ^ i) (by omega))
  obtain ⟨t, ht⟩ := heven
  exact ⟨t, by omega⟩

private lemma not_dvd_of_sigma_eq {k n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m)
    (heq : sigma k n * m ^ k = sigma k m * n ^ k) : ¬ n ∣ m := by
  intro hdvd
  have hratio : (sigma k n : ℚ) / (n : ℚ) ^ k = (sigma k m : ℚ) / (m : ℚ) ^ k := by
    have hnq : (0 : ℚ) < (n : ℚ) ^ k := by positivity
    have hmq : (0 : ℚ) < (m : ℚ) ^ k := by positivity
    rw [div_eq_div_iff hnq.ne' hmq.ne']
    exact_mod_cast heq
  rw [OMA.R_OeisA1157_conjecture_R3.ratio_eq_sum k n hn,
    OMA.R_OeisA1157_conjecture_R3.ratio_eq_sum k m hm] at hratio
  have hsub : n.divisors ⊆ m.divisors := Nat.divisors_subset_of_dvd hm.ne' hdvd
  have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl m, hm.ne'⟩
  have hm_not : m ∉ n.divisors := by
    intro hmem
    have hle1 : m ≤ n := Nat.divisor_le hmem
    have hle2 : n ≤ m := Nat.le_of_dvd hm hdvd
    exact hne (le_antisymm hle2 hle1)
  have hlt : ∑ d ∈ n.divisors, (1 : ℚ) / (d : ℚ) ^ k <
      ∑ d ∈ m.divisors, (1 : ℚ) / (d : ℚ) ^ k := by
    refine sum_lt_sum_of_subset hsub hm_mem hm_not ?_ (fun d _ _ => by positivity)
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
    positivity
  linarith

private lemma odd_part_factorization {m : ℕ} (hm : 0 < m) :
    let a := m.factorization 2
    let u := m / 2 ^ a
    m = 2 ^ a * u ∧ Odd u ∧ Nat.Coprime (2 ^ a) u := by
  intro a u
  have hdvd : 2 ^ a ∣ m := Nat.ordProj_dvd m 2
  have hmul : 2 ^ a * u = m := Nat.mul_div_cancel' hdvd
  have hnot2 : ¬ 2 ∣ u := by
    intro h2u
    have hpow : 2 ^ (a + 1) ∣ m := by
      rw [← hmul, pow_succ]
      exact Nat.mul_dvd_mul_left (2 ^ a) h2u
    have hle : a + 1 ≤ a := (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mp hpow
    omega
  have hodd : Odd u := Nat.odd_iff.mpr (by omega)
  have hcop : Nat.Coprime (2 ^ a) u :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).pow_left a
  exact ⟨hmul.symm, hodd, hcop⟩

private lemma two_adic_obstruction {k n m : ℕ} (hk : 1 ≤ k) (hn : 0 < n) (hm : 0 < m)
    (hba : n.factorization 2 < m.factorization 2)
    (heq : sigma k n * m ^ k = sigma k m * n ^ k) :
    2 ^ (k * (m.factorization 2 - n.factorization 2)) ∣ sigma k (m / 2 ^ m.factorization 2) := by
  let a := n.factorization 2
  let b := m.factorization 2
  let u := n / 2 ^ a
  let v := m / 2 ^ b
  obtain ⟨hn_eq, hu_odd, hcop_n⟩ := odd_part_factorization hn
  obtain ⟨hm_eq, hv_odd, hcop_m⟩ := odd_part_factorization hm
  have hsn : sigma k n = sigma k (2 ^ a) * sigma k u := by
    conv_lhs => rw [hn_eq]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop_n
  have hsm : sigma k m = sigma k (2 ^ b) * sigma k v := by
    conv_lhs => rw [hm_eq]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop_m
  have hnk : n ^ k = 2 ^ (k * a) * u ^ k := by
    rw [hn_eq, mul_pow, ← pow_mul, mul_comm a k]
  have hmk : m ^ k = 2 ^ (k * b) * v ^ k := by
    rw [hm_eq, mul_pow, ← pow_mul, mul_comm b k]
  rw [hsn, hsm, hnk, hmk] at heq
  have hsplit_pow : 2 ^ (k * b) = 2 ^ (k * a) * 2 ^ (k * (b - a)) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hba.le]
  rw [hsplit_pow] at heq
  have hcancel :
      2 ^ (k * a) * (2 ^ (k * (b - a)) * (sigma k (2 ^ a) * sigma k u * v ^ k)) =
      2 ^ (k * a) * (sigma k v * (sigma k (2 ^ b) * u ^ k)) := by
    linarith [heq]
  have hreduced :
      2 ^ (k * (b - a)) * (sigma k (2 ^ a) * sigma k u * v ^ k) =
      sigma k v * (sigma k (2 ^ b) * u ^ k) :=
    Nat.eq_of_mul_eq_mul_left (by positivity) hcancel
  have hdvd_mul : 2 ^ (k * (b - a)) ∣ sigma k v * (sigma k (2 ^ b) * u ^ k) :=
    ⟨sigma k (2 ^ a) * sigma k u * v ^ k, hreduced.symm⟩
  have hodd_rhs : Odd (sigma k (2 ^ b) * u ^ k) :=
    (sigma_two_pow_odd hk).mul (hu_odd.pow)
  have hnot2_rhs : ¬ 2 ∣ sigma k (2 ^ b) * u ^ k := by
    intro h2
    obtain ⟨t, ht⟩ := hodd_rhs
    obtain ⟨s, hs⟩ := h2
    omega
  have hcop : Nat.Coprime (2 ^ (k * (b - a))) (sigma k (2 ^ b) * u ^ k) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnot2_rhs).pow_left _
  exact hcop.dvd_of_dvd_mul_right hdvd_mul

private lemma factorization_prod_pow {S : Finset ℕ} {e : ℕ → ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p ^ e p).factorization q = if q ∈ S then e q else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha_prime : a.Prime := hprime a (mem_insert_self a S)
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => hprime p (mem_insert_of_mem hp)
    have hprod_ne : (∏ p ∈ S, p ^ e p) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      exact pow_ne_zero _ (hS_prime p hp).ne_zero
    rw [prod_insert ha, Nat.factorization_mul (pow_ne_zero _ ha_prime.ne_zero) hprod_ne]
    simp only [Finsupp.add_apply, ha_prime.factorization_pow, Finsupp.single_apply,
      ih hS_prime, mem_insert]
    by_cases hqa : q = a
    · subst hqa
      simp [ha]
    · have haq : a ≠ q := Ne.symm hqa
      simp [hqa, haq]

private lemma cancel_common_prime_powers {k n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m)
    (heq : sigma k n * m ^ k = sigma k m * n ^ k) :
    ∃ n' m' : ℕ, 0 < n' ∧ 0 < m' ∧ n' ≠ m' ∧
      ¬ n' ∣ m' ∧ ¬ m' ∣ n' ∧
      (∀ p : ℕ, p.Prime → n'.factorization p = m'.factorization p → n'.factorization p = 0) ∧
      (n.factorization 2 = m.factorization 2 → Odd n' ∧ Odd m') ∧
      (n.factorization 2 < m.factorization 2 →
        n'.factorization 2 = n.factorization 2 ∧ m'.factorization 2 = m.factorization 2) ∧
      sigma k n' * m' ^ k = sigma k m' * n' ^ k := by
  classical
  let S := n.primeFactors.filter fun p => n.factorization p = m.factorization p
  let g := ∏ p ∈ S, p ^ n.factorization p
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hg_pos : 0 < g := Finset.prod_pos fun p hp => pow_pos (hS_prime p hp).pos _
  have hS_sub_n : S ⊆ n.primeFactors := filter_subset _ _
  have hS_sub_m : S ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hpn, hfeq⟩ := mem_filter.mp hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpn
    have hne0 : n.factorization p ≠ 0 :=
      (Nat.Prime.factorization_pos_of_dvd hpr hn.ne' (Nat.mem_primeFactors.mp hpn).2.1).ne'
    have hne0_m : m.factorization p ≠ 0 := hfeq ▸ hne0
    have hdvd_m : p ∣ m := (hpr.dvd_iff_one_le_factorization hm.ne').mpr (by omega)
    exact Nat.mem_primeFactors.mpr ⟨hpr, hdvd_m, hm.ne'⟩
  have hgn : g ∣ n := by
    have h1 : g ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Finset.prod_dvd_prod_of_subset S n.primeFactors (fun p => p ^ n.factorization p) hS_sub_n
    have hprod_n : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hn.ne'
    rwa [hprod_n] at h1
  have hgm : g ∣ m := by
    have h1 : (∏ p ∈ S, p ^ m.factorization p) ∣ ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      Finset.prod_dvd_prod_of_subset S m.primeFactors (fun p => p ^ m.factorization p) hS_sub_m
    have hgeq : g = ∏ p ∈ S, p ^ m.factorization p :=
      prod_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    have hprod_m : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hm.ne'
    rw [← hgeq, hprod_m] at h1
    exact h1
  let n' := n / g
  let m' := m / g
  have hn_eq : g * n' = n := Nat.mul_div_cancel' hgn
  have hm_eq : g * m' = m := Nat.mul_div_cancel' hgm
  have hn'_pos : 0 < n' := by
    by_contra h0
    have he0 : n' = 0 := Nat.eq_zero_of_not_pos h0
    rw [he0, mul_zero] at hn_eq
    omega
  have hm'_pos : 0 < m' := by
    by_contra h0
    have he0 : m' = 0 := Nat.eq_zero_of_not_pos h0
    rw [he0, mul_zero] at hm_eq
    omega
  have hne' : n' ≠ m' := by
    intro h
    exact hne (by rw [← hn_eq, ← hm_eq, h])
  have hg_fac : ∀ q, g.factorization q = if q ∈ S then n.factorization q else 0 :=
    factorization_prod_pow hS_prime
  have hn'_fac : ∀ q, n'.factorization q = if q ∈ S then 0 else n.factorization q := by
    intro q
    have hmul : n.factorization q = g.factorization q + n'.factorization q := by
      rw [← hn_eq, Nat.factorization_mul hg_pos.ne' hn'_pos.ne', Finsupp.add_apply]
    rw [hg_fac q] at hmul
    split_ifs at hmul ⊢ <;> omega
  have hm'_fac : ∀ q, m'.factorization q = if q ∈ S then 0 else m.factorization q := by
    intro q
    have hmul : m.factorization q = g.factorization q + m'.factorization q := by
      rw [← hm_eq, Nat.factorization_mul hg_pos.ne' hm'_pos.ne', Finsupp.add_apply]
    rw [hg_fac q] at hmul
    by_cases hq : q ∈ S
    · have hfeq : n.factorization q = m.factorization q := (mem_filter.mp hq).2
      rw [if_pos hq] at hmul ⊢
      omega
    · rw [if_neg hq] at hmul ⊢
      omega
  have hcop_n : Nat.Coprime g n' := by
    refine Nat.coprime_of_dvd' fun p hp hpg hpn' => ?_
    have h1 : 1 ≤ g.factorization p := (hp.dvd_iff_one_le_factorization hg_pos.ne').mp hpg
    have h2 : 1 ≤ n'.factorization p := (hp.dvd_iff_one_le_factorization hn'_pos.ne').mp hpn'
    rw [hg_fac p] at h1
    rw [hn'_fac p] at h2
    split_ifs at h1 h2 <;> omega
  have hcop_m : Nat.Coprime g m' := by
    refine Nat.coprime_of_dvd' fun p hp hpg hpm' => ?_
    have h1 : 1 ≤ g.factorization p := (hp.dvd_iff_one_le_factorization hg_pos.ne').mp hpg
    have h2 : 1 ≤ m'.factorization p := (hp.dvd_iff_one_le_factorization hm'_pos.ne').mp hpm'
    rw [hg_fac p] at h1
    rw [hm'_fac p] at h2
    split_ifs at h1 h2 <;> omega
  have hsn : sigma k n = sigma k g * sigma k n' := by
    rw [← hn_eq]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop_n
  have hsm : sigma k m = sigma k g * sigma k m' := by
    rw [← hm_eq]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop_m
  have heq' : sigma k n' * m' ^ k = sigma k m' * n' ^ k := by
    rw [hsn, hsm, ← hn_eq, ← hm_eq, mul_pow, mul_pow] at heq
    have hfac :
        (sigma k g * g ^ k) * (sigma k n' * m' ^ k) =
        (sigma k g * g ^ k) * (sigma k m' * n' ^ k) := by
      linarith [heq]
    exact Nat.eq_of_mul_eq_mul_left (mul_pos (sigma_pos hg_pos) (pow_pos hg_pos k)) hfac
  have hndvd1 : ¬ n' ∣ m' := not_dvd_of_sigma_eq hn'_pos hm'_pos hne' heq'
  have hndvd2 : ¬ m' ∣ n' := not_dvd_of_sigma_eq hm'_pos hn'_pos hne'.symm heq'.symm
  have hno_eq : ∀ p : ℕ, p.Prime → n'.factorization p = m'.factorization p →
      n'.factorization p = 0 := by
    intro p hp hpeq
    rw [hn'_fac p] at hpeq ⊢
    rw [hm'_fac p] at hpeq
    by_cases hpS : p ∈ S
    · rw [if_pos hpS]
    · rw [if_neg hpS, if_neg hpS] at hpeq
      rw [if_neg hpS]
      by_contra hne0
      have hdvd : p ∣ n := (hp.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
      have hp_pf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn.ne'⟩
      exact hpS (mem_filter.mpr ⟨hp_pf, hpeq⟩)
  refine ⟨n', m', hn'_pos, hm'_pos, hne', hndvd1, hndvd2, hno_eq, ?_, ?_, heq'⟩
  · intro hv2eq
    have h2n' : n'.factorization 2 = 0 := by
      rw [hn'_fac 2]
      by_cases h2S : 2 ∈ S
      · rw [if_pos h2S]
      · rw [if_neg h2S]
        by_contra hne0
        have hdvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
        exact h2S (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd, hn.ne'⟩, hv2eq⟩)
    have h2m' : m'.factorization 2 = 0 := by
      rw [hm'_fac 2]
      by_cases h2S : 2 ∈ S
      · rw [if_pos h2S]
      · rw [if_neg h2S]
        by_contra hne0
        have hne0_n : n.factorization 2 ≠ 0 := hv2eq.symm ▸ hne0
        have hdvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
        exact h2S (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd, hn.ne'⟩, hv2eq⟩)
    have hnot2_n' : ¬ 2 ∣ n' := fun h2 => by
      have := (Nat.prime_two.dvd_iff_one_le_factorization hn'_pos.ne').mp h2
      omega
    have hnot2_m' : ¬ 2 ∣ m' := fun h2 => by
      have := (Nat.prime_two.dvd_iff_one_le_factorization hm'_pos.ne').mp h2
      omega
    exact ⟨Nat.odd_iff.mpr (by omega), Nat.odd_iff.mpr (by omega)⟩
  · intro hv2lt
    have h2notS : 2 ∉ S := fun h2S => by
      have := (mem_filter.mp h2S).2
      omega
    rw [hn'_fac 2, hm'_fac 2, if_neg h2notS, if_neg h2notS]
    exact ⟨rfl, rfl⟩

theorem OMA.solution : OMA.R_OeisA1157_conjecture_R3_H2_R1.H1 := by
  intro hodd_case heven_case k hk n m hn hm hne hneven hmeven hfract
  obtain ⟨hnlo, hnhi⟩ := OMA.R_OeisA1157_conjecture_R3.ratio_bounds k n hk hn
  obtain ⟨hmlo, hmhi⟩ := OMA.R_OeisA1157_conjecture_R3.ratio_bounds k m hk hm
  rw [OMA.R_OeisA1157_conjecture_R3.fract_eq_self_sub_one hnlo hnhi,
    OMA.R_OeisA1157_conjecture_R3.fract_eq_self_sub_one hmlo hmhi] at hfract
  have hratio : (sigma k n : ℚ) / (n : ℚ) ^ k = (sigma k m : ℚ) / (m : ℚ) ^ k := by linarith
  have heq : sigma k n * m ^ k = sigma k m * n ^ k := by
    have hnq : (0 : ℚ) < (n : ℚ) ^ k := by positivity
    have hmq : (0 : ℚ) < (m : ℚ) ^ k := by positivity
    rw [div_eq_div_iff hnq.ne' hmq.ne'] at hratio
    exact_mod_cast hratio
  have h2n_ge1 : 1 ≤ n.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mp (even_iff_two_dvd.mp hneven)
  have h2m_ge1 : 1 ≤ m.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hm.ne').mp (even_iff_two_dvd.mp hmeven)
  rcases lt_trichotomy (n.factorization 2) (m.factorization 2) with hlt | heq2 | hgt
  · obtain ⟨n', m', hn', hm', _, hnd1, hnd2, hnoeq, _, hv2, heq'⟩ :=
      cancel_common_prime_powers hn hm hne heq
    obtain ⟨hn'2, hm'2⟩ := hv2 hlt
    have hn'even : Even n' :=
      even_iff_two_dvd.mpr ((Nat.prime_two.dvd_iff_one_le_factorization hn'.ne').mpr (by omega))
    have hm'even : Even m' :=
      even_iff_two_dvd.mpr ((Nat.prime_two.dvd_iff_one_le_factorization hm'.ne').mpr (by omega))
    have hobs := two_adic_obstruction (by omega : 1 ≤ k) hn' hm' (by omega) heq'
    exact heven_case k hk n' m' hn' hm' hn'even hm'even (by omega) (by omega) hnd1 hnd2 hnoeq hobs heq'
  · obtain ⟨n', m', hn', hm', _, hnd1, hnd2, hnoeq, hodd, _, heq'⟩ :=
      cancel_common_prime_powers hn hm hne heq
    obtain ⟨hn'odd, hm'odd⟩ := hodd heq2
    have hn'gt1 : 1 < n' := by
      by_contra hle
      have h1 : n' = 1 := by omega
      exact hnd1 (h1 ▸ one_dvd m')
    have hm'gt1 : 1 < m' := by
      by_contra hle
      have h1 : m' = 1 := by omega
      exact hnd2 (h1 ▸ one_dvd n')
    exact hodd_case k hk n' m' hn'gt1 hm'gt1 hn'odd hm'odd hnd1 hnd2 hnoeq heq'
  · obtain ⟨m', n', hm', hn', _, hnd1, hnd2, hnoeq, _, hv2, heq'⟩ :=
      cancel_common_prime_powers hm hn hne.symm heq.symm
    obtain ⟨hm'2, hn'2⟩ := hv2 hgt
    have hm'even : Even m' :=
      even_iff_two_dvd.mpr ((Nat.prime_two.dvd_iff_one_le_factorization hm'.ne').mpr (by omega))
    have hn'even : Even n' :=
      even_iff_two_dvd.mpr ((Nat.prime_two.dvd_iff_one_le_factorization hn'.ne').mpr (by omega))
    have hobs := two_adic_obstruction (by omega : 1 ≤ k) hm' hn' (by omega) heq'
    exact heven_case k hk m' n' hm' hn' hm'even hn'even (by omega) (by omega) hnd1 hnd2 hnoeq hobs heq'
