import OMAReductions.R_Erdos853_erdos_853_parts_ii_R1_H2_R1_H2_R1

-- Proof of Erdos853.erdos_853.parts.ii.R1.H2.R1.H2.R1.H1
-- Credit: @A1wace-dev

/-
# Proof of `Erdos853.erdos_853.parts.ii.R1.H2.R1.H2.R1.H1`

We transfer the pure consecutive-prime first-occurrence exponential bound `p < 2 ^ (2 * k / M)`
(`k ≥ K`) to the `primeGap` / `Nat.log 2` threshold bound `M * (Nat.log 2 n + 1) ≤ primeGap (n + 1)`
(`n ≥ N`):
1. `m < Nat.nth Nat.Prime m` for all `m : ℕ`.
2. `primeGap i = g` (`g > 0`) implies `(Nat.nth Nat.Prime i, Nat.nth Nat.Prime i + g)` are
   consecutive primes; conversely, any consecutive prime pair `(p', p' + g)` with `p' < Nat.nth Nat.Prime (n + 1)`
   yields an index `i ≤ n` with `primeGap i = g`.
3. Every gap half-size `k` has at most one first-occurrence index `n`, so the finitely many
   `k < K` occupy indices bounded by `N = max 1 ((Finset.range K).sup firstIdx + 1)`.
4. For `n ≥ N`, `n < Nat.nth Nat.Prime (n + 1) < 2 ^ (2 * k / M)` gives
   `Nat.log 2 n + 1 ≤ 2 * k / M`, hence `M * (Nat.log 2 n + 1) ≤ 2 * k`.
-/

open Erdos853

private lemma nth_prime_gt_index (m : ℕ) : m < Nat.nth Nat.Prime m := by
  induction m with
  | zero =>
    have hp : (Nat.nth Nat.Prime 0).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0
    exact lt_of_lt_of_le (by norm_num) hp.two_le
  | succ m ih =>
    have hlt : Nat.nth Nat.Prime m < Nat.nth Nat.Prime (m + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self m)
    omega

private lemma consec_of_primeGap {i g : ℕ} (hgap : primeGap i = g) :
    let p := Nat.nth Nat.Prime i
    p.Prime ∧ (p + g).Prime ∧ ∀ m : ℕ, p < m → m < p + g → ¬ m.Prime := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  let p := Nat.nth Nat.Prime i
  let q := Nat.nth Nat.Prime (i + 1)
  have hp : p.Prime := Nat.nth_mem_of_infinite hinf i
  have hq : q.Prime := Nat.nth_mem_of_infinite hinf (i + 1)
  have hpq : p < q := Nat.nth_strictMono hinf (Nat.lt_succ_self i)
  have hq_eq : q = p + g := by
    change q - p = g at hgap
    omega
  refine ⟨hp, hq_eq ▸ hq, fun m hpm hmq hm => ?_⟩
  have hcount_lt : i < Nat.count Nat.Prime m := by
    have hnth : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (Nat.count Nat.Prime m) := by
      rw [Nat.nth_count hm]
      exact hpm
    exact (Nat.nth_strictMono hinf).lt_iff_lt.mp hnth
  have hle : q ≤ m := by
    have hmono := Nat.nth_monotone hinf (Nat.succ_le_of_lt hcount_lt)
    rwa [Nat.nth_count hm] at hmono
  omega

private lemma primeGap_of_consec {p' g : ℕ} (hg : 0 < g) (hp' : p'.Prime) (hq' : (p' + g).Prime)
    (hno : ∀ m : ℕ, p' < m → m < p' + g → ¬ m.Prime) :
    primeGap (Nat.count Nat.Prime p') = g := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have h1 : Nat.nth Nat.Prime (Nat.count Nat.Prime p') = p' := Nat.nth_count hp'
  have hlt : Nat.count Nat.Prime p' < Nat.count Nat.Prime (p' + g) :=
    Nat.count_strict_mono hp' (by omega)
  have hle : Nat.nth Nat.Prime (Nat.count Nat.Prime p' + 1) ≤ p' + g := by
    have hmono := Nat.nth_monotone hinf (Nat.succ_le_of_lt hlt)
    rwa [Nat.nth_count hq'] at hmono
  have hgt : p' < Nat.nth Nat.Prime (Nat.count Nat.Prime p' + 1) := by
    have hst := Nat.nth_strictMono hinf (Nat.lt_succ_self (Nat.count Nat.Prime p'))
    rwa [h1] at hst
  have hpr : (Nat.nth Nat.Prime (Nat.count Nat.Prime p' + 1)).Prime :=
    Nat.nth_mem_of_infinite hinf (Nat.count Nat.Prime p' + 1)
  have h2 : Nat.nth Nat.Prime (Nat.count Nat.Prime p' + 1) = p' + g := by
    rcases Nat.lt_or_ge (Nat.nth Nat.Prime (Nat.count Nat.Prime p' + 1)) (p' + g) with hlt2 | hge
    · exact absurd hpr (hno _ hgt hlt2)
    · exact le_antisymm hle hge
  unfold primeGap
  rw [h2, h1]
  omega

theorem OMA.solution :
    OMA.R_Erdos853_erdos_853_parts_ii_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h2 M
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨0, fun _ _ _ _ _ _ => by simp⟩
  obtain ⟨K, hK⟩ := h2 M hM
  let firstIdx : ℕ → ℕ := fun k =>
    if h : ∃ n : ℕ, primeGap (n + 1) = 2 * k ∧ ∀ i ≤ n, primeGap i ≠ 2 * k then
      Classical.choose h
    else 0
  have hfirst_unique : ∀ k n : ℕ,
      primeGap (n + 1) = 2 * k → (∀ i ≤ n, primeGap i ≠ 2 * k) → n = firstIdx k := by
    intro k n hgap hne
    have hex : ∃ m : ℕ, primeGap (m + 1) = 2 * k ∧ ∀ i ≤ m, primeGap i ≠ 2 * k := ⟨n, hgap, hne⟩
    dsimp only [firstIdx]
    rw [dif_pos hex]
    obtain ⟨hgap0, hne0⟩ := Classical.choose_spec hex
    rcases lt_trichotomy n (Classical.choose hex) with hlt | heq | hgt
    · exact absurd hgap (hne0 (n + 1) hlt)
    · exact heq
    · exact absurd hgap0 (hne (Classical.choose hex + 1) hgt)
  let N : ℕ := max 1 ((Finset.range K).sup firstIdx + 1)
  refine ⟨N, fun n hn => ?_⟩
  dsimp only
  intro hgpos hgeven hfirst hbelow
  let g : ℕ := primeGap (n + 1)
  let k : ℕ := g / 2
  have hg_eq : g = 2 * k := by dsimp only [k]; omega
  have hgap_k : primeGap (n + 1) = 2 * k := hg_eq
  have hk_ge_K : K ≤ k := by
    by_contra hlt
    have hk_lt : k < K := Nat.lt_of_not_ge hlt
    have hn_eq : n = firstIdx k := hfirst_unique k n hgap_k (fun i hi => hg_eq ▸ hfirst i hi)
    have hsup : firstIdx k ≤ (Finset.range K).sup firstIdx :=
      Finset.le_sup (f := firstIdx) (Finset.mem_range.mpr hk_lt)
    have hn_ge : (Finset.range K).sup firstIdx + 1 ≤ n := le_trans (le_max_right _ _) hn
    omega
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  let p : ℕ := Nat.nth Nat.Prime (n + 1)
  obtain ⟨hp, hq, hno⟩ := consec_of_primeGap hgap_k
  have hp_first : ∀ p' : ℕ, p' < p → p'.Prime → (p' + 2 * k).Prime →
      ∃ m : ℕ, p' < m ∧ m < p' + 2 * k ∧ m.Prime := by
    intro p' hp'lt hp' hq'
    by_contra hnone
    push Not at hnone
    have hgap_p' : primeGap (Nat.count Nat.Prime p') = 2 * k :=
      primeGap_of_consec (by omega : 0 < 2 * k) hp' hq' hnone
    have hcount_lt : Nat.count Nat.Prime p' < n + 1 := by
      have hnth : Nat.nth Nat.Prime (Nat.count Nat.Prime p') < Nat.nth Nat.Prime (n + 1) := by
        rw [Nat.nth_count hp']
        exact hp'lt
      exact (Nat.nth_strictMono hinf).lt_iff_lt.mp hnth
    have hi_le : Nat.count Nat.Prime p' ≤ n := Nat.lt_succ_iff.mp hcount_lt
    exact hfirst (Nat.count Nat.Prime p') hi_le (hgap_p'.trans hg_eq.symm)
  have hp_below : ∀ j : ℕ, 1 ≤ j → j < k → ∃ p' : ℕ, p' < p ∧
      p'.Prime ∧ (p' + 2 * j).Prime ∧ ∀ m : ℕ, p' < m → m < p' + 2 * j → ¬ m.Prime := by
    intro j hj1 hjk
    obtain ⟨i, hi, higap⟩ := hbelow (2 * j) (by omega) (by omega) (by omega)
    obtain ⟨hp', hq', hno'⟩ := consec_of_primeGap higap
    have hp'_lt : Nat.nth Nat.Prime i < p :=
      Nat.nth_strictMono hinf (Nat.lt_succ_of_le hi)
    exact ⟨Nat.nth Nat.Prime i, hp'_lt, hp', hq', hno'⟩
  have hp_bound : p < 2 ^ (2 * k / M) := hK k hk_ge_K p hp hq hno hp_first hp_below
  have hn_lt_p : n < p := lt_trans (Nat.lt_succ_self n) (nth_prime_gt_index (n + 1))
  have hn_ne : n ≠ 0 := by
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    omega
  have hlog_lt : Nat.log 2 n < 2 * k / M :=
    Nat.log_lt_of_lt_pow hn_ne (lt_trans hn_lt_p hp_bound)
  have hlog_le : Nat.log 2 n + 1 ≤ 2 * k / M := hlog_lt
  have hmul_le : M * (Nat.log 2 n + 1) ≤ M * (2 * k / M) := Nat.mul_le_mul_left M hlog_le
  have hdiv_le : M * (2 * k / M) ≤ 2 * k := Nat.mul_div_le (2 * k) M
  exact le_trans hmul_le (hg_eq ▸ hdiv_le)
