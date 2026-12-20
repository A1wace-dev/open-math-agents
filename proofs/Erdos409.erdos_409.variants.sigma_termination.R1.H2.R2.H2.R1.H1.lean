import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R2_H2_R1

-- Proof of Erdos409.erdos_409.variants.sigma_termination.R1.H2.R2.H2.R1.H1
-- Credit: @A1wace-dev

/-
# Proof of `Erdos409.erdos_409.variants.sigma_termination.R1.H2.R2.H2.R1.H1`

We prove:
1. `1 < m → m + 1 ≤ σ 1 m`, so the orbit `x i = (fun m => σ 1 m - 1)^[i] n` stays strictly above
   `1` for all `i`.
2. If `(x j₀).Prime`, then `σ 1 (x j₀) - 1 = x j₀` freezes `x i = x j₀` for all `i ≥ j₀`, making
   `x i / gcd(x i, x (i + 1)) = 1` for all `i ≥ j₀`, so the drop count is at most `j₀` and
   `2 * j₀ < T^3` for all `t ≥ j₀ + 1`.
3. If `∀ i, ¬ (x i).Prime`, then for `t ≥ max K₀ (n + 1)` we have `n < 2^T ≤ p^T`, so `i = 0`
   never drops by `p^T`, and `i ↦ i - 1` injects the `gcd`-quotient drop set into
   `{j ∈ range (T^6) | σ 1 (x j) % p^T = 1}`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

private lemma sigma_one_ge_add_one {m : ℕ} (hm : 1 < m) : m + 1 ≤ σ 1 m := by
  have h1 : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩
  have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl m, by omega⟩
  have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact h1
    · exact hm_mem
  have hle : ∑ d ∈ ({1, m} : Finset ℕ), d ^ 1 ≤ ∑ d ∈ m.divisors, d ^ 1 :=
    sum_le_sum_of_subset hsub
  rw [sum_pair (by omega : (1 : ℕ) ≠ m)] at hle
  rw [sigma_apply]
  simp only [pow_one] at hle ⊢
  omega

private lemma sigma_one_sub_one_eq_self_of_prime {p : ℕ} (hp : p.Prime) :
    σ 1 p - 1 = p := by
  rw [sigma_apply, hp.divisors, sum_pair hp.ne_one.symm]
  simp

private lemma orbit_gt_one {n : ℕ} (hn : 1 < n) (i : ℕ) :
    1 < (fun m : ℕ => σ 1 m - 1)^[i] n := by
  induction i with
  | zero => exact hn
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hge := sigma_one_ge_add_one ih
    omega

private lemma orbit_const_of_prime {n j₀ : ℕ}
    (hp : ((fun m : ℕ => σ 1 m - 1)^[j₀] n).Prime) :
    ∀ k : ℕ, (fun m : ℕ => σ 1 m - 1)^[j₀ + k] n = (fun m : ℕ => σ 1 m - 1)^[j₀] n := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
    exact sigma_one_sub_one_eq_self_of_prime hp

theorem OMA.solution :
    OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R2_H2_R1.H1 := by
  intro h2 n hn
  let step : ℕ → ℕ := fun m => σ 1 m - 1
  let x : ℕ → ℕ := fun i => step^[i] n
  change ∃ K : ℕ, ∀ t ≥ K, let T := 2 ^ t
    ∀ p ∈ Nat.primesLE T,
      2 * ((range (T ^ 6)).filter fun i => p ^ T ∣ (x i / (x i).gcd (x (i + 1)))).card < T ^ 3
  by_cases hprime : ∃ j₀ : ℕ, (x j₀).Prime
  · obtain ⟨j₀, hj₀⟩ := hprime
    refine ⟨j₀ + 1, fun t ht => ?_⟩
    dsimp only
    intro p hp_mem
    have hp : p.Prime := (Nat.mem_primesLE.mp hp_mem).2
    have hT_pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have hpT_ge2 : 2 ≤ p ^ (2 ^ t) :=
      le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    have hsub : ((range ((2 ^ t) ^ 6)).filter fun i =>
        p ^ (2 ^ t) ∣ (x i / (x i).gcd (x (i + 1)))) ⊆ range j₀ := by
      intro i hi
      obtain ⟨_, hdvd⟩ := mem_filter.mp hi
      rw [mem_range]
      by_contra hge
      have hij : j₀ ≤ i := Nat.le_of_not_lt hge
      have hxi : x i = x j₀ := by
        have h := orbit_const_of_prime hj₀ (i - j₀)
        rwa [Nat.add_sub_cancel' hij] at h
      have hxsucc : x (i + 1) = x j₀ := by
        have h := orbit_const_of_prime hj₀ (i + 1 - j₀)
        rwa [Nat.add_sub_cancel' (by omega : j₀ ≤ i + 1)] at h
      have hpos : 0 < x j₀ := hj₀.pos
      have hdiv1 : x i / (x i).gcd (x (i + 1)) = 1 := by
        rw [hxi, hxsucc, Nat.gcd_self, Nat.div_self hpos]
      rw [hdiv1] at hdvd
      have hle1 : p ^ (2 ^ t) ≤ 1 := Nat.le_of_dvd one_pos hdvd
      omega
    have hcard_le : ((range ((2 ^ t) ^ 6)).filter fun i =>
        p ^ (2 ^ t) ∣ (x i / (x i).gcd (x (i + 1)))).card ≤ j₀ :=
      (card_le_card hsub).trans (by rw [card_range])
    have ht_lt : j₀ + 1 < 2 ^ t := lt_of_le_of_lt ht Nat.lt_two_pow_self
    have hT_ge2 : 2 ≤ 2 ^ t := by omega
    have hcube : 2 * j₀ < (2 ^ t) ^ 3 := by
      have h1 : 2 * (2 ^ t) ≤ (2 ^ t) ^ 3 := by
        calc 2 * (2 ^ t) ≤ (2 ^ t) * (2 ^ t) := Nat.mul_le_mul_right _ hT_ge2
          _ ≤ (2 ^ t) * (2 ^ t) * (2 ^ t) := Nat.le_mul_of_pos_right _ (by positivity)
          _ = (2 ^ t) ^ 3 := by ring
      omega
    omega
  · push Not at hprime
    obtain ⟨K₀, hK₀⟩ := h2 n hn hprime
    refine ⟨max K₀ (n + 1), fun t ht => ?_⟩
    dsimp only
    intro p hp_mem
    have htK₀ : K₀ ≤ t := le_trans (le_max_left _ _) ht
    have htn : n + 1 ≤ t := le_trans (le_max_right _ _) ht
    have hbound := hK₀ t htK₀ p hp_mem
    dsimp only at hbound
    have hp : p.Prime := (Nat.mem_primesLE.mp hp_mem).2
    let T := 2 ^ t
    have hT_gt_n : n < T := lt_of_lt_of_le (by omega) (le_trans htn Nat.lt_two_pow_self.le)
    have hpT_gt_n : n < p ^ T := by
      have h1 : T < 2 ^ T := Nat.lt_two_pow_self
      have h2 : 2 ^ T ≤ p ^ T := Nat.pow_le_pow_left hp.two_le T
      omega
    have hpT_ge2 : 2 ≤ p ^ T := by
      have hT_pos : 1 ≤ T := Nat.one_le_two_pow
      exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    let A := (range (T ^ 6)).filter fun i => p ^ T ∣ (x i / (x i).gcd (x (i + 1)))
    let B := (range (T ^ 6)).filter fun j => σ 1 (x j) % p ^ T = 1
    have hcard_le : A.card ≤ B.card := by
      refine Finset.card_le_card_of_injOn (fun i => i - 1) ?_ ?_
      · intro i hi
        obtain ⟨hi_rng, hdvd_q⟩ := mem_filter.mp hi
        have hdvd_x : p ^ T ∣ x i :=
          hdvd_q.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (x i) (x (i + 1))))
        have hi_pos : 1 ≤ i := by
          by_contra hi0
          have heq0 : i = 0 := by omega
          subst heq0
          have hx0 : x 0 = n := rfl
          rw [hx0] at hdvd_x
          have hle : p ^ T ≤ n := Nat.le_of_dvd (by omega) hdvd_x
          omega
        have hstep_eq : x i = σ 1 (x (i - 1)) - 1 := by
          have hi_eq : i = (i - 1) + 1 := by omega
          conv_lhs => rw [hi_eq]
          exact Function.iterate_succ_apply' step (i - 1) n
        have hsig_ge : 2 ≤ σ 1 (x (i - 1)) := by
          have hgt1 : 1 < x (i - 1) := orbit_gt_one hn (i - 1)
          have hge := sigma_one_ge_add_one hgt1
          omega
        rw [hstep_eq] at hdvd_x
        obtain ⟨k, hk⟩ := hdvd_x
        have hmod : σ 1 (x (i - 1)) % p ^ T = 1 := by
          have hsig_eq : σ 1 (x (i - 1)) = p ^ T * k + 1 := by omega
          rw [hsig_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < p ^ T)]
        dsimp only
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hi_rng; omega), hmod⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        dsimp only at heq
        have hpos_of_mem : ∀ i ∈ A, 1 ≤ i := by
          intro i hi
          have hdvd_q := (mem_filter.mp hi).2
          have hdvd_x : p ^ T ∣ x i :=
            hdvd_q.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (x i) (x (i + 1))))
          by_contra hi0
          have heq0 : i = 0 := by omega
          subst heq0
          have hle : p ^ T ≤ n := Nat.le_of_dvd (by omega) hdvd_x
          omega
        have h1 := hpos_of_mem i₁ hi₁
        have h2 := hpos_of_mem i₂ hi₂
        omega
    change 2 * A.card < T ^ 3
    change 2 * B.card < T ^ 3 at hbound
    omega
