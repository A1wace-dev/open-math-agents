import OMAReductions.R_wp_are_there_infinitely_many_sexy_primes_R1

/-!
# Squarefree-Möbius truncation and progression-swap reduction for sexy primes `R1.H1`

Replaces the squarefree indicator `Squarefree (n + 6)` using the exact Möbius identity
`1_sf(m) = ∑_{e² ∣ m} μ(e)` for every `m ≥ 1`, splits the `e`-sum at the truncation level
`W(N) = ⌊(Real.log N)^4⌋₊`, eliminates the primes `n = 2, 3` via coprimality to `6` and
`Real.log 1 = 0`, and swaps the truncated sum into exact prime-progression sums modulo
`Nat.lcm d (e ^ 2)` with `(d * e).Coprime 6`.

This reduces `OMA.R_wp_are_there_infinitely_many_sexy_primes_R1.H1` to:
- `H1`: vanishing of the omitted square-divisor tail `S_tail(N) / N → 0`;
- `H2`: a linear lower bound `C * N` (`C > 2`) on the swapped truncated prime-progression sum.
-/

namespace OMA.R_wp_are_there_infinitely_many_sexy_primes_R1_H1_R2

open Filter Finset
open scoped Topology

private lemma squarefree_indicator_eq_sum_moebius_sq {m M : ℕ} (hm : 1 ≤ m) (hM : m ≤ M) :
    (if Squarefree m then (1 : ℝ) else 0) =
      ∑ e ∈ (Icc 1 M).filter (fun e => e ^ 2 ∣ m), (ArithmeticFunction.moebius e : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  set k : ℕ := m.primeFactors.prod fun p => p ^ (m.factorization p / 2)
  have hk0 : k ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hk_fac : ∀ p : ℕ, k.factorization p = m.factorization p / 2 := by
    intro p
    rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ m.primeFactors
    · rw [Finset.sum_eq_single p]
      · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        simp [hpp.factorization_self]
      · intro q hq hqp
        have hqp' : q.Prime := Nat.prime_of_mem_primeFactors hq
        simp [hqp'.factorization, Ne.symm hqp]
      · intro h; exact (h hp).elim
    · have hzero : m.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
      rw [hzero, Nat.zero_div]
      apply Finset.sum_eq_zero
      intro q hq
      have hqp : q ≠ p := fun h => hp (h ▸ hq)
      have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
      simp [hqprime.factorization, hqp]
  have hdvd_iff : ∀ e : ℕ, 1 ≤ e → (e ^ 2 ∣ m ↔ e ∣ k) := by
    intro e he
    have he0 : e ≠ 0 := by omega
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 he0) hm0,
      ← Nat.factorization_le_iff_dvd he0 hk0]
    simp only [Finsupp.le_def, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hk_fac]
    constructor <;> intro h p <;> specialize h p <;> omega
  have hfilter : (Icc 1 M).filter (fun e => e ^ 2 ∣ m) = k.divisors := by
    ext e
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨he1, _⟩, hedvd⟩
      exact ⟨(hdvd_iff e he1).mp hedvd, hk0⟩
    · rintro ⟨hedvd, _⟩
      have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos hedvd (Nat.pos_of_ne_zero hk0)
      have he2 : e ^ 2 ∣ m := (hdvd_iff e he1).mpr hedvd
      have hele : e ^ 2 ≤ m := Nat.le_of_dvd (by omega) he2
      have he_le_sq : e ≤ e ^ 2 := by nlinarith
      exact ⟨⟨he1, by omega⟩, he2⟩
  rw [hfilter]
  have hsf_iff : Squarefree m ↔ k = 1 := by
    rw [Nat.squarefree_iff_factorization_le_one hm0]
    constructor
    · intro h
      have hfac0 : k.factorization = 0 := by
        ext p
        rw [hk_fac, Finsupp.coe_zero, Pi.zero_apply]
        have := h p
        omega
      have hprod := Nat.prod_factorization_pow_eq_self hk0
      rw [hfac0] at hprod
      simpa using hprod.symm
    · intro hk1 p
      have := hk_fac p
      rw [hk1, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply] at this
      omega
  have hmob : (∑ e ∈ k.divisors, (ArithmeticFunction.moebius e : ℤ)) = if k = 1 then 1 else 0 := by
    have hmul := congrArg (fun f : ArithmeticFunction ℤ => f k)
      ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
      ArithmeticFunction.one_apply] at hmul
    rw [← hmul]
    rw [Nat.sum_divisorsAntidiagonal (f := fun x y =>
      ArithmeticFunction.moebius x * (if y = 0 then (0 : ℤ) else 1))]
    apply Finset.sum_congr rfl
    intro d hd
    have hdiv : k / d ≠ 0 := by
      have hdvd := Nat.dvd_of_mem_divisors hd
      have hdpos := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hk0)
      have hdle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd
      exact Nat.ne_of_gt (Nat.div_pos hdle hdpos)
    simp [hdiv]
  have hmobR : (∑ e ∈ k.divisors, (ArithmeticFunction.moebius e : ℝ)) =
      if k = 1 then (1 : ℝ) else 0 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hmob
    simpa [Int.cast_sum] using this
  rw [hmobR]
  by_cases hsf : Squarefree m
  · rw [if_pos hsf, if_pos (hsf_iff.mp hsf)]
  · rw [if_neg hsf, if_neg (fun hk1 => hsf (hsf_iff.mpr hk1))]

private lemma coprime_six_of_prime_ge_five {n : ℕ} (hn : n.Prime) (h5 : 5 ≤ n) :
    Nat.Coprime (n + 6) 6 := by
  have hcop : Nat.Coprime n 6 := by
    rw [Nat.Prime.coprime_iff_not_dvd hn]
    intro hdvd
    have hle : n ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    have h6 : n = 5 ∨ n = 6 := by omega
    rcases h6 with rfl | rfl
    · exact absurd hdvd (by decide)
    · exact absurd hn (by norm_num)
  simpa [Nat.coprime_add_self_left] using hcop

private lemma exact_swap_identity {N : ℕ} (hW3 : 3 ≤ ⌊(Real.log N) ^ 4⌋₊)
    (hWN : ⌊(Real.log N) ^ 4⌋₊ ≤ N + 6) :
    ∑ n ∈ range (N + 1), (if n.Prime ∧ Squarefree (n + 6) then Real.log n else 0) *
        (-∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ ⌊Real.sqrt N / (Real.log N) ^ 20⌋₊),
          (ArithmeticFunction.moebius d : ℝ) * Real.log d) =
      (-∑ d ∈ Icc 1 ⌊Real.sqrt N / (Real.log N) ^ 20⌋₊,
        ∑ e ∈ Icc 1 ⌊(Real.log N) ^ 4⌋₊,
          if (d * e).Coprime 6 then
            (ArithmeticFunction.moebius d : ℝ) * Real.log d * (ArithmeticFunction.moebius e : ℝ) *
              ∑ n ∈ (range (N + 1)).filter (fun n => n.Prime ∧ Nat.lcm d (e ^ 2) ∣ n + 6),
                Real.log n
          else 0) +
      ∑ n ∈ range (N + 1), (if n.Prime then Real.log n else 0) *
        (∑ e ∈ (Ioc ⌊(Real.log N) ^ 4⌋₊ (N + 6)).filter (fun e => e ^ 2 ∣ n + 6),
          (ArithmeticFunction.moebius e : ℝ)) *
        (-∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ ⌊Real.sqrt N / (Real.log N) ^ 20⌋₊),
          (ArithmeticFunction.moebius d : ℝ) * Real.log d) := by
  set D := ⌊Real.sqrt N / (Real.log N) ^ 20⌋₊
  set W := ⌊(Real.log N) ^ 4⌋₊
  have hsplit : ∀ n ∈ range (N + 1),
      (if n.Prime ∧ Squarefree (n + 6) then Real.log n else 0) *
        (-∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ D),
          (ArithmeticFunction.moebius d : ℝ) * Real.log d) =
      ((if n.Prime then Real.log n else 0) *
        (∑ e ∈ (Icc 1 W).filter (fun e => e ^ 2 ∣ n + 6),
          (ArithmeticFunction.moebius e : ℝ)) *
        (-∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ D),
          (ArithmeticFunction.moebius d : ℝ) * Real.log d)) +
      ((if n.Prime then Real.log n else 0) *
        (∑ e ∈ (Ioc W (N + 6)).filter (fun e => e ^ 2 ∣ n + 6),
          (ArithmeticFunction.moebius e : ℝ)) *
        (-∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ D),
          (ArithmeticFunction.moebius d : ℝ) * Real.log d)) := by
    intro n hn
    have hnle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    by_cases hp : n.Prime
    · have hind := squarefree_indicator_eq_sum_moebius_sq (m := n + 6) (M := N + 6)
        (by omega) (by omega)
      have hpart : (Icc 1 (N + 6)).filter (fun e => e ^ 2 ∣ n + 6) =
          (Icc 1 W).filter (fun e => e ^ 2 ∣ n + 6) ∪
          (Ioc W (N + 6)).filter (fun e => e ^ 2 ∣ n + 6) := by
        ext e
        simp only [mem_filter, mem_union, mem_Icc, mem_Ioc]
        omega
      have hdisj : Disjoint ((Icc 1 W).filter (fun e => e ^ 2 ∣ n + 6))
          ((Ioc W (N + 6)).filter (fun e => e ^ 2 ∣ n + 6)) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [mem_filter, mem_Icc, mem_Ioc] at he1 he2
        omega
      rw [hpart, Finset.sum_union hdisj] at hind
      have hlhs : (if n.Prime ∧ Squarefree (n + 6) then Real.log n else 0) =
          Real.log n * (if Squarefree (n + 6) then (1 : ℝ) else 0) := by
        by_cases hsf : Squarefree (n + 6) <;> simp [hp, hsf]
      rw [hlhs, hind, if_pos hp]
      ring
    · simp [hp]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  have htrunc_eq :
      ∑ n ∈ range (N + 1), (if n.Prime then Real.log n else 0) *
          (∑ e ∈ (Icc 1 W).filter (fun e => e ^ 2 ∣ n + 6),
            (ArithmeticFunction.moebius e : ℝ)) *
          (-∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ D),
            (ArithmeticFunction.moebius d : ℝ) * Real.log d) =
      -∑ n ∈ range (N + 1), ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 W,
        if n.Prime ∧ (d * e).Coprime 6 ∧ Nat.lcm d (e ^ 2) ∣ n + 6 then
          (ArithmeticFunction.moebius d : ℝ) * Real.log d *
            (ArithmeticFunction.moebius e : ℝ) * Real.log n
        else 0 := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hp : n.Prime
    · by_cases h5 : 5 ≤ n
      · have hcop6 : (n + 6).Coprime 6 := coprime_six_of_prime_ge_five hp h5
        have hdiv_eq : (n + 6).divisors.filter (fun d => d ≤ D) =
            (Icc 1 D).filter (fun d => d ∣ n + 6) := by
          ext d
          simp only [mem_filter, Nat.mem_divisors, mem_Icc]
          constructor
          · rintro ⟨⟨hdvd, _⟩, hdD⟩
            exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), hdD⟩, hdvd⟩
          · rintro ⟨⟨_, hdD⟩, hdvd⟩
            exact ⟨⟨hdvd, by omega⟩, hdD⟩
        rw [if_pos hp, hdiv_eq, mul_neg]
        congr 1
        rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
        simp only [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        by_cases hd : d ∣ n + 6
        · rw [if_pos hd]
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : e ^ 2 ∣ n + 6
          · have hlcm : Nat.lcm d (e ^ 2) ∣ n + 6 := Nat.lcm_dvd hd he
            have hdcop : d.Coprime 6 := hcop6.coprime_dvd_left hd
            have hecop : e.Coprime 6 := hcop6.coprime_dvd_left ((dvd_pow_self e (by decide)).trans he)
            have hdecop : (d * e).Coprime 6 := hdcop.mul_left hecop
            rw [if_pos he, if_pos ⟨hp, hdecop, hlcm⟩]
            ring
          · have hnlcm : ¬ Nat.lcm d (e ^ 2) ∣ n + 6 := fun h => he (Nat.lcm_dvd_iff.mp h).2
            simp [he, hnlcm]
        · rw [if_neg hd]
          symm
          apply Finset.sum_eq_zero
          intro e _
          have hnlcm : ¬ Nat.lcm d (e ^ 2) ∣ n + 6 := fun h => hd (Nat.lcm_dvd_iff.mp h).1
          simp [hnlcm]
      · have hn23 : n = 2 ∨ n = 3 := by
          have := hp.two_le
          have hne4 : n ≠ 4 := fun h => absurd (h ▸ hp) (by norm_num)
          omega
        have hlhs_zero : (∑ e ∈ (Icc 1 W).filter (fun e => e ^ 2 ∣ n + 6),
            (ArithmeticFunction.moebius e : ℝ)) = 0 := by
          have hsub : (Icc 1 W).filter (fun e => e ^ 2 ∣ n + 6) =
              (Icc 1 (n + 6)).filter (fun e => e ^ 2 ∣ n + 6) := by
            ext e
            simp only [mem_filter, mem_Icc]
            constructor
            · rintro ⟨⟨he1, _⟩, hedvd⟩
              have he2 : e ^ 2 ≤ n + 6 := Nat.le_of_dvd (by omega) hedvd
              have hele : e ≤ e ^ 2 := by nlinarith
              exact ⟨⟨he1, by omega⟩, hedvd⟩
            · rintro ⟨⟨he1, _⟩, hedvd⟩
              have he2 : e ^ 2 ≤ n + 6 := Nat.le_of_dvd (by omega) hedvd
              have he3 : e ≤ 3 := by nlinarith
              exact ⟨⟨he1, by omega⟩, hedvd⟩
          rw [hsub, ← squarefree_indicator_eq_sum_moebius_sq (m := n + 6) (M := n + 6)
            (by omega) le_rfl]
          have hnsf : ¬ Squarefree (n + 6) := by
            rcases hn23 with rfl | rfl
            · intro h
              have := h 2 (by norm_num : 2 * 2 ∣ 2 + 6)
              exact absurd (Nat.isUnit_iff.mp this) (by decide)
            · intro h
              have := h 3 (by norm_num : 3 * 3 ∣ 3 + 6)
              exact absurd (Nat.isUnit_iff.mp this) (by decide)
          simp [hnsf]
        rw [hlhs_zero, mul_zero, zero_mul]
        symm
        rw [neg_eq_zero]
        apply Finset.sum_eq_zero
        intro d hd
        apply Finset.sum_eq_zero
        intro e _
        split_ifs with hcond
        · rcases hcond with ⟨_, hdecop, hlcm⟩
          have hd_dvd : d ∣ n + 6 := (Nat.dvd_lcm_left d (e ^ 2)).trans hlcm
          have hdcop : d.Coprime 6 := hdecop.coprime_dvd_left (dvd_mul_right d e)
          have hd1 : d = 1 := by
            rcases hn23 with rfl | rfl
            · have : d.Coprime 8 := by
                have h2 : d.Coprime 2 := hdcop.coprime_dvd_right (by decide)
                simpa using h2.pow_right 3
              exact Nat.eq_one_of_dvd_one (this.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl d) hd_dvd)
            · have : d.Coprime 9 := by
                have h3 : d.Coprime 3 := hdcop.coprime_dvd_right (by decide)
                simpa using h3.pow_right 2
              exact Nat.eq_one_of_dvd_one (this.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl d) hd_dvd)
          simp [hd1]
        · rfl
    · simp [hp]
  rw [htrunc_eq]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hcop : (d * e).Coprime 6
  · rw [if_pos hcop, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hcond : n.Prime ∧ Nat.lcm d (e ^ 2) ∣ n + 6
    · simp [hcop, hcond]
    · have hcond' : ¬ (n.Prime ∧ (d * e).Coprime 6 ∧ Nat.lcm d (e ^ 2) ∣ n + 6) :=
        fun ⟨h1, _, h3⟩ => hcond ⟨h1, h3⟩
      simp [hcond, hcond']
  · rw [if_neg hcop]
    apply Finset.sum_eq_zero
    intro n _
    have : ¬ (n.Prime ∧ (d * e).Coprime 6 ∧ Nat.lcm d (e ^ 2) ∣ n + 6) :=
      fun ⟨_, h2, _⟩ => hcop h2
    simp [this]

private lemma eventually_W_bounds :
    ∀ᶠ N : ℕ in atTop, 3 ≤ ⌊(Real.log N) ^ 4⌋₊ ∧ ⌊(Real.log N) ^ 4⌋₊ ≤ N + 6 := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hge3 : ∀ᶠ N : ℕ in atTop, 3 ≤ ⌊(Real.log N) ^ 4⌋₊ := by
    filter_upwards [hlog.eventually_ge_atTop (2 : ℝ)] with N hN
    have h2 : (4 : ℝ) ≤ (Real.log N) ^ 2 := by nlinarith
    have h4 : (3 : ℝ) ≤ (Real.log N) ^ 4 := by
      have : (Real.log N) ^ 4 = ((Real.log N) ^ 2) ^ 2 := by ring
      nlinarith
    exact Nat.le_floor h4
  have hdiv : Tendsto (fun N : ℕ => (N : ℝ) / (Real.log (N : ℝ)) ^ 4) atTop atTop := by
    have hx : Tendsto (fun x : ℝ => x / (Real.log x) ^ 4) atTop atTop := by
      refine ((tendsto_exp_mul_div_rpow_atTop 4 1 one_pos).comp
        Real.tendsto_log_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      dsimp
      rw [one_mul, Real.exp_log hx, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hx.comp tendsto_natCast_atTop_atTop
  have hleN : ∀ᶠ N : ℕ in atTop, ⌊(Real.log N) ^ 4⌋₊ ≤ N + 6 := by
    filter_upwards [hdiv.eventually_ge_atTop (1 : ℝ), hlog.eventually_gt_atTop (0 : ℝ)] with N h1 hpos
    have hpow : 0 < (Real.log (N : ℝ)) ^ 4 := pow_pos hpos 4
    have hle : (Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) := by
      have := (le_div_iff₀ hpow).mp h1
      linarith
    have hf : ⌊(Real.log (N : ℝ)) ^ 4⌋₊ ≤ N := Nat.floor_le_of_le (by exact_mod_cast hle)
    omega
  exact hge3.and hleN

/-- Vanishing of the omitted square-divisor tail `e > ⌊(Real.log N)^4⌋₊` normalized by `N`. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ =>
    (∑ n ∈ range (N + 1), (if n.Prime then Real.log n else 0) *
      (∑ e ∈ (Ioc ⌊(Real.log N) ^ 4⌋₊ (N + 6)).filter (fun e => e ^ 2 ∣ n + 6),
        (ArithmeticFunction.moebius e : ℝ)) *
      (-∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ ⌊Real.sqrt N / (Real.log N) ^ 20⌋₊),
        (ArithmeticFunction.moebius d : ℝ) * Real.log d)) / (N : ℝ))
    atTop (𝓝 0)

/-- Linear lower bound `C * N` (`C > 2`) on the swapped truncated prime-progression sum. -/
def H2 : Prop :=
  ∃ C : ℝ, 2 < C ∧ ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ≤
    -∑ d ∈ Icc 1 ⌊Real.sqrt N / (Real.log N) ^ 20⌋₊,
      ∑ e ∈ Icc 1 ⌊(Real.log N) ^ 4⌋₊,
        if (d * e).Coprime 6 then
          (ArithmeticFunction.moebius d : ℝ) * Real.log d * (ArithmeticFunction.moebius e : ℝ) *
            ∑ n ∈ (range (N + 1)).filter (fun n => n.Prime ∧ Nat.lcm d (e ^ 2) ∣ n + 6),
              Real.log n
        else 0

theorem main : H1 → H2 → OMA.R_wp_are_there_infinitely_many_sexy_primes_R1.H1 := by
  intro hTail ⟨C, hC, hMain⟩
  have hSmall : ∀ᶠ N : ℕ in atTop,
      -(C - 2) <
        (∑ n ∈ range (N + 1), (if n.Prime then Real.log n else 0) *
          (∑ e ∈ (Ioc ⌊(Real.log N) ^ 4⌋₊ (N + 6)).filter (fun e => e ^ 2 ∣ n + 6),
            (ArithmeticFunction.moebius e : ℝ)) *
          (-∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ ⌊Real.sqrt N / (Real.log N) ^ 20⌋₊),
            (ArithmeticFunction.moebius d : ℝ) * Real.log d)) / (N : ℝ) :=
    hTail (Ioi_mem_nhds (by linarith : -(C - 2) < 0))
  filter_upwards [eventually_W_bounds, hMain, hSmall, eventually_gt_atTop (0 : ℕ)]
    with N ⟨hW3, hWN⟩ hM hT hNpos
  rw [exact_swap_identity hW3 hWN]
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hTmul : -(C - 2) * (N : ℝ) <
      ∑ n ∈ range (N + 1), (if n.Prime then Real.log n else 0) *
        (∑ e ∈ (Ioc ⌊(Real.log N) ^ 4⌋₊ (N + 6)).filter (fun e => e ^ 2 ∣ n + 6),
          (ArithmeticFunction.moebius e : ℝ)) *
        (-∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ ⌊Real.sqrt N / (Real.log N) ^ 20⌋₊),
          (ArithmeticFunction.moebius d : ℝ) * Real.log d) :=
    (lt_div_iff₀ hNposR).mp hT
  linarith

end OMA.R_wp_are_there_infinitely_many_sexy_primes_R1_H1_R2
