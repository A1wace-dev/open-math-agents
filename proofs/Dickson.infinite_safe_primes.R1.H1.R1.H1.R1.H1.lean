import OMAReductions.R_Dickson_infinite_safe_primes_R1_H1_R1_H1_R1

-- Proof of Dickson.infinite_safe_primes.R1.H1.R1.H1.R1.H1
-- Credit: @A1wace-dev

/-
# Proof of `Dickson.infinite_safe_primes.R1.H1.R1.H1.R1.H1`

We prove:
1. `‖ZMod.stdAddChar x‖ = 1` for all `x : ZMod N` (`NeZero N`).
2. Major-arc cardinality bound `A.card ≤ 3 * k ^ 4`, hence `(A ×ˢ A).card ≤ 9 * k ^ 8`.
3. Dyadic higher-prime-power error bound: on `Ico Y (2 * Y)` (`Y ≥ 2`),
   `‖∑ n ∈ Ico Y (2 * Y), (Λ n / log n) * χ n - ∑ p ∈ (Ico Y (2 * Y)).filter Prime, χ p‖ ≤ Nat.log 2 (2 * Y) * (2 * Y).sqrt`.
4. 3-factor telescoping and exponential dominance for `k ≥ 300`, yielding
   `k ^ 4 * ‖∑_{A ×ˢ A} (FΛ - F)‖ ≤ X ^ 3`.
-/

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction

private lemma norm_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  have hpow : (ZMod.stdAddChar x) ^ N = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    have h0 : N • x = 0 := by simp
    rw [h0, AddChar.map_zero_eq_one]
  have hnorm_pow : ‖ZMod.stdAddChar x‖ ^ N = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hNpos : N ≠ 0 := NeZero.ne N
  have hle1 : ‖ZMod.stdAddChar x‖ ≤ 1 := by
    by_contra hgt
    have h1 : 1 < ‖ZMod.stdAddChar x‖ := lt_of_not_ge hgt
    have hpow_gt : 1 < ‖ZMod.stdAddChar x‖ ^ N := one_lt_pow₀ h1 hNpos
    linarith
  have hge1 : 1 ≤ ‖ZMod.stdAddChar x‖ := by
    by_contra hlt
    have h1 : ‖ZMod.stdAddChar x‖ < 1 := lt_of_not_ge hlt
    have hpow_lt : ‖ZMod.stdAddChar x‖ ^ N < 1 := pow_lt_one₀ (norm_nonneg _) h1 hNpos
    linarith
  linarith

private lemma fiber_mul_card_le {N d : ℕ} [NeZero N] (hd : 1 ≤ d) (z : ZMod N) :
    ((univ : Finset (ZMod N)).filter (fun a => (d : ZMod N) * a = z)).card ≤ d := by
  let F := (univ : Finset (ZMod N)).filter (fun a => (d : ZMod N) * a = z)
  change F.card ≤ d
  rcases F.eq_empty_or_nonempty with hE | ⟨a₀, ha₀⟩
  · rw [hE, card_empty]
    omega
  have ha₀_eq : (d : ZMod N) * a₀ = z := (mem_filter.mp ha₀).2
  let g := Nat.gcd d N
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left N (by omega)
  let m := N / g
  have hN_eq : g * m = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right d N)
  have hm_pos : 0 < m := by
    have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, mul_zero] at hN_eq
    omega
  have hdiv_m : ∀ a ∈ F, m ∣ (a - a₀).val := by
    intro a ha
    have ha_eq : (d : ZMod N) * a = z := (mem_filter.mp ha).2
    have hdiff : (d : ZMod N) * (a - a₀) = 0 := by
      rw [mul_sub, ha_eq, ha₀_eq, sub_self]
    have hcast : ((d * (a - a₀).val : ℕ) : ZMod N) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val, hdiff]
    have hNdvd : N ∣ d * (a - a₀).val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hd_eq : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d N)
    have hcop : Nat.Coprime (d / g) m := Nat.coprime_div_gcd_div_gcd hg_pos
    have hgm_dvd : g * m ∣ g * ((d / g) * (a - a₀).val) := by
      rw [hN_eq, ← mul_assoc, hd_eq]
      exact hNdvd
    have hm_dvd : m ∣ (d / g) * (a - a₀).val := (Nat.mul_dvd_mul_iff_left hg_pos).mp hgm_dvd
    exact hcop.symm.dvd_of_dvd_mul_left hm_dvd
  have hcard_le_g : F.card ≤ g := by
    calc F.card ≤ (Finset.range g).card := by
          refine Finset.card_le_card_of_injOn (fun a => (a - a₀).val / m) ?_ ?_
          · intro a _
            rw [Finset.mem_coe, mem_range]
            have hlt : (a - a₀).val < N := ZMod.val_lt (a - a₀)
            exact (Nat.div_lt_iff_lt_mul hm_pos).mpr (by rw [hN_eq]; exact hlt)
          · intro a₁ ha₁ a₂ ha₂ heq
            have h1 := Nat.mul_div_cancel' (hdiv_m a₁ ha₁)
            have h2 := Nat.mul_div_cancel' (hdiv_m a₂ ha₂)
            have hval : (a₁ - a₀).val = (a₂ - a₀).val := by
              rw [← h1, ← h2]
              dsimp only at heq
              rw [heq]
            have hsub : a₁ - a₀ = a₂ - a₀ := ZMod.val_injective N hval
            exact sub_left_inj.mp hsub
      _ = g := card_range g
  exact hcard_le_g.trans (Nat.gcd_le_left N (by omega))

private lemma major_arc_card_le (k : ℕ) (hk : 1 ≤ k) :
    let X : ℕ := 2 ^ k
    let A := (univ : Finset (ZMod (10 * X))).filter fun a =>
      ∃ d ∈ Icc 1 k, ((d : ZMod (10 * X)) * a).val ≤ k ^ 2 ∨
        10 * X ≤ ((d : ZMod (10 * X)) * a).val + k ^ 2
    A.card ≤ 3 * k ^ 4 := by
  intro X A
  have : NeZero (10 * X) := ⟨by dsimp only [X]; positivity⟩
  let W : Finset (ZMod (10 * X)) :=
    (univ : Finset (ZMod (10 * X))).filter fun z => z.val ≤ k ^ 2 ∨ 10 * X ≤ z.val + k ^ 2
  have hW_card : W.card ≤ 2 * k ^ 2 + 1 := by
    let W1 := (univ : Finset (ZMod (10 * X))).filter fun z => z.val ≤ k ^ 2
    let W2 := (univ : Finset (ZMod (10 * X))).filter fun z => 10 * X ≤ z.val + k ^ 2
    have hsub : W ⊆ W1 ∪ W2 := by
      intro z hz
      obtain ⟨_, h1 | h2⟩ := mem_filter.mp hz
      · exact mem_union_left W2 (mem_filter.mpr ⟨mem_univ z, h1⟩)
      · exact mem_union_right W1 (mem_filter.mpr ⟨mem_univ z, h2⟩)
    have h1 : W1.card ≤ k ^ 2 + 1 := by
      calc W1.card ≤ (Finset.range (k ^ 2 + 1)).card := by
            refine Finset.card_le_card_of_injOn ZMod.val ?_ ?_
            · intro z hz
              exact Finset.mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hz).2))
            · intro z₁ _ z₂ _ h
              exact ZMod.val_injective _ h
        _ = k ^ 2 + 1 := card_range _
    have h2 : W2.card ≤ k ^ 2 := by
      calc W2.card ≤ (Finset.range (k ^ 2)).card := by
            refine Finset.card_le_card_of_injOn (fun z : ZMod (10 * X) => 10 * X - 1 - z.val) ?_ ?_
            · intro z hz
              have hlt : z.val < 10 * X := ZMod.val_lt z
              have hge : 10 * X ≤ z.val + k ^ 2 := (mem_filter.mp hz).2
              dsimp only
              exact Finset.mem_coe.mpr (mem_range.mpr (by omega))
            · intro z₁ _ z₂ _ heq
              have hlt1 : z₁.val < 10 * X := ZMod.val_lt z₁
              have hlt2 : z₂.val < 10 * X := ZMod.val_lt z₂
              dsimp only at heq
              exact ZMod.val_injective _ (by omega)
        _ = k ^ 2 := card_range _
    exact (card_le_card hsub).trans ((card_union_le W1 W2).trans (by omega))
  let B : ℕ → Finset (ZMod (10 * X)) := fun d =>
    (univ : Finset (ZMod (10 * X))).filter fun a =>
      ((d : ZMod (10 * X)) * a).val ≤ k ^ 2 ∨ 10 * X ≤ ((d : ZMod (10 * X)) * a).val + k ^ 2
  have hA_sub : A ⊆ (Icc 1 k).biUnion B := by
    intro a ha
    obtain ⟨_, d, hd, hcond⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨mem_univ a, hcond⟩⟩
  have hB_card : ∀ d ∈ Icc 1 k, (B d).card ≤ k * (2 * k ^ 2 + 1) := by
    intro d hd
    obtain ⟨hd1, hdk⟩ := mem_Icc.mp hd
    have hmaps : ∀ a ∈ B d, (d : ZMod (10 * X)) * a ∈ W := fun a ha =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
    have hfib_sum :
        (B d).card = ∑ z ∈ W, ((B d).filter (fun a => (d : ZMod (10 * X)) * a = z)).card := by
      have h := Finset.card_eq_sum_card_fiberwise hmaps
      exact h
    calc (B d).card
        = ∑ z ∈ W, ((B d).filter (fun a => (d : ZMod (10 * X)) * a = z)).card := hfib_sum
      _ ≤ ∑ _z ∈ W, d := by
          refine sum_le_sum fun z _ => ?_
          have hsub_f : (B d).filter (fun a => (d : ZMod (10 * X)) * a = z) ⊆
              (univ : Finset (ZMod (10 * X))).filter (fun a => (d : ZMod (10 * X)) * a = z) := by
            intro a ha
            exact mem_filter.mpr ⟨mem_univ a, (mem_filter.mp ha).2⟩
          exact (card_le_card hsub_f).trans (fiber_mul_card_le hd1 z)
      _ = W.card * d := by simp
      _ ≤ (2 * k ^ 2 + 1) * k := Nat.mul_le_mul hW_card hdk
      _ = k * (2 * k ^ 2 + 1) := mul_comm _ _
  have hA_le : A.card ≤ k * (k * (2 * k ^ 2 + 1)) := by
    calc A.card ≤ ∑ d ∈ Icc 1 k, (B d).card := (card_le_card hA_sub).trans card_biUnion_le
      _ ≤ ∑ _d ∈ Icc 1 k, k * (2 * k ^ 2 + 1) := sum_le_sum hB_card
      _ = (Icc 1 k).card * (k * (2 * k ^ 2 + 1)) := by simp
      _ = k * (k * (2 * k ^ 2 + 1)) := by rw [Nat.card_Icc]; simp
  have h1 : 1 ≤ k ^ 2 := by nlinarith
  have hbound : k * (k * (2 * k ^ 2 + 1)) ≤ 3 * k ^ 4 := by nlinarith
  exact hA_le.trans hbound

private lemma vonMangoldt_div_log_bounds {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ Λ n / Real.log (n : ℝ) ∧ Λ n / Real.log (n : ℝ) ≤ 1 := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  refine ⟨div_nonneg vonMangoldt_nonneg hlog.le, ?_⟩
  exact (div_le_one hlog).mpr vonMangoldt_le_log

private lemma dyadic_prime_power_diff {Y : ℕ} (hY : 2 ≤ Y) (χ : ℕ → ℂ)
    (hχ : ∀ n, ‖χ n‖ = 1) :
    ‖(∑ n ∈ Ico Y (2 * Y), ((Λ n / Real.log (n : ℝ) : ℝ) : ℂ) * χ n) -
      (∑ p ∈ (Ico Y (2 * Y)).filter Nat.Prime, χ p)‖ ≤
    (Nat.log 2 (2 * Y) : ℝ) * ((2 * Y).sqrt : ℝ) := by
  have hprime_eq :
      ∑ p ∈ (Ico Y (2 * Y)).filter Nat.Prime, χ p =
      ∑ n ∈ (Ico Y (2 * Y)).filter Nat.Prime, ((Λ n / Real.log (n : ℝ) : ℝ) : ℂ) * χ n := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hmem, hpr⟩ := mem_filter.mp hp
    have hp2 : 2 ≤ p := hpr.two_le
    have hlog_ne : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < p by omega))).ne'
    rw [vonMangoldt_apply_prime hpr, div_self hlog_ne, Complex.ofReal_one, one_mul]
  have hsplit :
      (∑ n ∈ Ico Y (2 * Y), ((Λ n / Real.log (n : ℝ) : ℝ) : ℂ) * χ n) -
        (∑ p ∈ (Ico Y (2 * Y)).filter Nat.Prime, χ p) =
      ∑ n ∈ (Ico Y (2 * Y)).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0),
        ((Λ n / Real.log (n : ℝ) : ℝ) : ℂ) * χ n := by
    rw [hprime_eq, ← sum_filter_add_sum_filter_not (Ico Y (2 * Y)) Nat.Prime]
    rw [add_sub_cancel_left]
    symm
    refine sum_subset ?_ ?_
    · intro n hn
      obtain ⟨hmem, hnp, _⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hmem, hnp⟩
    · intro n hn hnot
      obtain ⟨hmem, hnp⟩ := mem_filter.mp hn
      have h0 : Λ n = 0 := by
        by_contra hne
        exact hnot (mem_filter.mpr ⟨hmem, hnp, hne⟩)
      simp [h0]
  rw [hsplit]
  let H := (Ico Y (2 * Y)).filter (fun n => ¬ n.Prime ∧ Λ n ≠ 0)
  have hH_card : H.card ≤ Nat.log 2 (2 * Y) * (2 * Y).sqrt := by
    let P := (Icc 2 (Nat.log 2 (2 * Y))) ×ˢ (Icc 1 (2 * Y).sqrt)
    have hsub : H ⊆ P.image (fun mp : ℕ × ℕ => mp.2 ^ mp.1) := by
      intro n hn
      obtain ⟨hmem, hnp, hne0⟩ := mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hmem
      have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne0
      rw [isPrimePow_nat_iff] at hpp
      obtain ⟨p, m, hpr, hm0, rfl⟩ := hpp
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm1 : m = 1 := by omega
        subst hm1
        simp at hnp
        exact hnp hpr
      have hm_le : m ≤ Nat.log 2 (2 * Y) := by
        have h2pow : 2 ^ m ≤ 2 * Y :=
          le_trans (Nat.pow_le_pow_left hpr.two_le m) hhi.le
        exact Nat.le_log_of_pow_le (by norm_num) h2pow
      have hp_le : p ≤ (2 * Y).sqrt := by
        have hp2 : p * p ≤ 2 * Y := by
          have h1 : p ^ 2 ≤ p ^ m := Nat.pow_le_pow_right hpr.pos hm2
          have h2 : p * p = p ^ 2 := by ring
          omega
        exact Nat.le_sqrt.mpr hp2
      exact mem_image.mpr ⟨(m, p), mem_product.mpr ⟨mem_Icc.mpr ⟨hm2, hm_le⟩,
        mem_Icc.mpr ⟨hpr.pos, hp_le⟩⟩, rfl⟩
    calc H.card ≤ (P.image (fun mp : ℕ × ℕ => mp.2 ^ mp.1)).card := card_le_card hsub
      _ ≤ P.card := card_image_le
      _ = (Icc 2 (Nat.log 2 (2 * Y))).card * (Icc 1 (2 * Y).sqrt).card := card_product _ _
      _ ≤ Nat.log 2 (2 * Y) * (2 * Y).sqrt := by
          rw [Nat.card_Icc, Nat.card_Icc]
          exact Nat.mul_le_mul (by omega) (by omega)
  calc ‖∑ n ∈ H, ((Λ n / Real.log (n : ℝ) : ℝ) : ℂ) * χ n‖
      ≤ ∑ n ∈ H, ‖((Λ n / Real.log (n : ℝ) : ℝ) : ℂ) * χ n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ H, (1 : ℝ) := by
        refine sum_le_sum fun n hn => ?_
        have hn2 : 2 ≤ n := le_trans hY (mem_Ico.mp (mem_filter.mp hn).1).1
        obtain ⟨h0, h1⟩ := vonMangoldt_div_log_bounds hn2
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, hχ n, mul_one]
        exact h1
    _ = (H.card : ℝ) := by simp
    _ ≤ (Nat.log 2 (2 * Y) : ℝ) * ((2 * Y).sqrt : ℝ) := by exact_mod_cast hH_card

private lemma dyadic_prime_sum_norm_le {Y : ℕ} (χ : ℕ → ℂ) (hχ : ∀ n, ‖χ n‖ = 1) :
    ‖∑ p ∈ (Ico Y (2 * Y)).filter Nat.Prime, χ p‖ ≤ (Y : ℝ) := by
  calc ‖∑ p ∈ (Ico Y (2 * Y)).filter Nat.Prime, χ p‖
      ≤ ∑ p ∈ (Ico Y (2 * Y)).filter Nat.Prime, ‖χ p‖ := norm_sum_le _ _
    _ = (((Ico Y (2 * Y)).filter Nat.Prime).card : ℝ) := by simp [hχ]
    _ ≤ ((Ico Y (2 * Y)).card : ℝ) := by exact_mod_cast card_filter_le _ _
    _ = (Y : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast (show 2 * Y - Y = Y by omega)

private lemma dyadic_vonMangoldt_sum_norm_le {Y : ℕ} (hY : 2 ≤ Y) (χ : ℕ → ℂ)
    (hχ : ∀ n, ‖χ n‖ = 1) :
    ‖∑ n ∈ Ico Y (2 * Y), ((Λ n / Real.log (n : ℝ) : ℝ) : ℂ) * χ n‖ ≤ (Y : ℝ) := by
  calc ‖∑ n ∈ Ico Y (2 * Y), ((Λ n / Real.log (n : ℝ) : ℝ) : ℂ) * χ n‖
      ≤ ∑ n ∈ Ico Y (2 * Y), ‖((Λ n / Real.log (n : ℝ) : ℝ) : ℂ) * χ n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Ico Y (2 * Y), (1 : ℝ) := by
        refine sum_le_sum fun n hn => ?_
        have hn2 : 2 ≤ n := le_trans hY (mem_Ico.mp hn).1
        obtain ⟨h0, h1⟩ := vonMangoldt_div_log_bounds hn2
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, hχ n, mul_one]
        exact h1
    _ = ((Ico Y (2 * Y)).card : ℝ) := by simp
    _ = (Y : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast (show 2 * Y - Y = Y by omega)

private lemma exp_dom_300 {k : ℕ} (hk : 300 ≤ k) :
    (378 * (k : ℝ) ^ 12 * ((k : ℝ) + 3)) ^ 2 ≤ (2 : ℝ) ^ k := by
  have hnat : ∀ n : ℕ, 300 ≤ n → 378 ^ 2 * (n + 3) ^ 26 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      calc 378 ^ 2 * (300 + 3) ^ 26
          ≤ (2 ^ 9) ^ 2 * (2 ^ 9) ^ 26 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) 2)
              (Nat.pow_le_pow_left (by decide) 26)
        _ = 2 ^ (9 * 2 + 9 * 26) := by rw [← pow_mul, ← pow_mul, ← pow_add]
        _ ≤ 2 ^ 300 := Nat.pow_le_pow_right (by omega) (by omega)
    | succ m hm ih =>
      have hstep : (m + 1 + 3 : ℕ) ^ 26 ≤ 2 * (m + 3) ^ 26 := by
        have hr : ((m + 4 : ℝ) / (m + 3 : ℝ)) ^ 26 ≤ 2 := by
          have hfrac : (m + 4 : ℝ) / (m + 3 : ℝ) ≤ 304 / 303 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hmR : (300 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith
          calc ((m + 4 : ℝ) / (m + 3 : ℝ)) ^ 26 ≤ (304 / 303 : ℝ) ^ 26 :=
                pow_le_pow_left₀ (by positivity) hfrac 26
            _ ≤ 2 := by norm_num
        rw [div_pow, div_le_iff₀ (by positivity)] at hr
        have hnat_r : ((m + 1 + 3 : ℕ) : ℝ) ^ 26 ≤ 2 * ((m + 3 : ℕ) : ℝ) ^ 26 := by
          push_cast
          linarith
        exact_mod_cast hnat_r
      calc 378 ^ 2 * (m + 1 + 3) ^ 26
          ≤ 378 ^ 2 * (2 * (m + 3) ^ 26) := Nat.mul_le_mul_left _ hstep
        _ = 2 * (378 ^ 2 * (m + 3) ^ 26) := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [pow_succ']
  have h1 : (378 : ℝ) ^ 2 * ((k : ℝ) + 3) ^ 26 ≤ (2 : ℝ) ^ k := by
    exact_mod_cast hnat k hk
  have hk_le : (k : ℝ) ≤ (k : ℝ) + 3 := by linarith
  have hk24 : (k : ℝ) ^ 24 ≤ ((k : ℝ) + 3) ^ 24 := pow_le_pow_left₀ (by positivity) hk_le 24
  calc (378 * (k : ℝ) ^ 12 * ((k : ℝ) + 3)) ^ 2
      = 378 ^ 2 * (k : ℝ) ^ 24 * ((k : ℝ) + 3) ^ 2 := by ring
    _ ≤ 378 ^ 2 * ((k : ℝ) + 3) ^ 24 * ((k : ℝ) + 3) ^ 2 := by gcongr
    _ = 378 ^ 2 * ((k : ℝ) + 3) ^ 26 := by ring
    _ ≤ (2 : ℝ) ^ k := h1

theorem OMA.solution : OMA.R_Dickson_infinite_safe_primes_R1_H1_R1_H1_R1.H1 := by
  intro h2 K
  obtain ⟨k, hk, hmajΛ⟩ := h2 (max K 300)
  have hkK : K ≤ k := le_trans (le_max_left _ _) hk
  have hk300 : 300 ≤ k := le_trans (le_max_right _ _) hk
  refine ⟨k, hkK, ?_⟩
  dsimp only at hmajΛ ⊢
  let X : ℕ := 2 ^ k
  have : NeZero (10 * X) := ⟨by dsimp only [X]; positivity⟩
  have hX_ge2 : 2 ≤ X := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa [X] using this
  let A := (univ : Finset (ZMod (10 * X))).filter fun a =>
    ∃ d ∈ Icc 1 k, ((d : ZMod (10 * X)) * a).val ≤ k ^ 2 ∨
      10 * X ≤ ((d : ZMod (10 * X)) * a).val + k ^ 2
  let S1 : ZMod (10 * X) × ZMod (10 * X) → ℂ := fun w =>
    ∑ p ∈ (Ico X (2 * X)).filter Nat.Prime,
      ZMod.stdAddChar (((2 * p + 1 : ℕ) : ZMod (10 * X)) * w.1 +
        ((4 * p + 3 : ℕ) : ZMod (10 * X)) * w.2)
  let S2 : ZMod (10 * X) → ℂ := fun a =>
    ∑ q ∈ (Ico (2 * X) (4 * X)).filter Nat.Prime,
      ZMod.stdAddChar (-(q : ZMod (10 * X)) * a)
  let S3 : ZMod (10 * X) → ℂ := fun a =>
    ∑ r ∈ (Ico (4 * X) (8 * X)).filter Nat.Prime,
      ZMod.stdAddChar (-(r : ZMod (10 * X)) * a)
  let T1 : ZMod (10 * X) × ZMod (10 * X) → ℂ := fun w =>
    ∑ n ∈ Ico X (2 * X),
      ((Λ n / Real.log (n : ℝ) : ℝ) : ℂ) *
        ZMod.stdAddChar (((2 * n + 1 : ℕ) : ZMod (10 * X)) * w.1 +
          ((4 * n + 3 : ℕ) : ZMod (10 * X)) * w.2)
  let T2 : ZMod (10 * X) → ℂ := fun a =>
    ∑ n ∈ Ico (2 * X) (4 * X),
      ((Λ n / Real.log (n : ℝ) : ℝ) : ℂ) *
        ZMod.stdAddChar (-(n : ZMod (10 * X)) * a)
  let T3 : ZMod (10 * X) → ℂ := fun a =>
    ∑ n ∈ Ico (4 * X) (8 * X),
      ((Λ n / Real.log (n : ℝ) : ℝ) : ℂ) *
        ZMod.stdAddChar (-(n : ZMod (10 * X)) * a)
  change 3 * (X : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 * (∑ w ∈ A ×ˢ A, T1 w * T2 w.1 * T3 w.2).re at hmajΛ
  change 2 * (X : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 * (∑ w ∈ A ×ˢ A, S1 w * S2 w.1 * S3 w.2).re
  have hlog1 : Nat.log 2 (2 * X) ≤ k + 3 := by
    have : 2 * X = 2 ^ (k + 1) := by dsimp only [X]; ring
    rw [this, Nat.log_pow (by norm_num : 1 < 2)]
    omega
  have hlog2 : Nat.log 2 (4 * X) ≤ k + 3 := by
    have : 4 * X = 2 ^ (k + 2) := by dsimp only [X]; ring
    rw [this, Nat.log_pow (by norm_num : 1 < 2)]
    omega
  have hlog3 : Nat.log 2 (8 * X) ≤ k + 3 := by
    have : 8 * X = 2 ^ (k + 3) := by dsimp only [X]; ring
    rw [this, Nat.log_pow (by norm_num : 1 < 2)]
  have hsqrt_le : ((8 * X).sqrt : ℝ) ≤ 3 * Real.sqrt (X : ℝ) := by
    have hsq : ((8 * X).sqrt : ℝ) ^ 2 ≤ (3 * Real.sqrt (X : ℝ)) ^ 2 := by
      have h1 : (8 * X).sqrt * (8 * X).sqrt ≤ 8 * X := Nat.sqrt_le (8 * X)
      have h1R : ((8 * X).sqrt : ℝ) ^ 2 ≤ 8 * (X : ℝ) := by
        have : ((8 * X).sqrt : ℝ) * ((8 * X).sqrt : ℝ) ≤ (8 * X : ℕ) := by exact_mod_cast h1
        push_cast at this
        linarith
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    nlinarith [Real.sqrt_nonneg (X : ℝ), (Nat.cast_nonneg ((8 * X).sqrt) : (0 : ℝ) ≤ ((8 * X).sqrt : ℝ))]
  have hpt_err : ∀ w : ZMod (10 * X) × ZMod (10 * X),
      ‖T1 w * T2 w.1 * T3 w.2 - S1 w * S2 w.1 * S3 w.2‖ ≤
        42 * (X : ℝ) ^ 2 * ((k : ℝ) + 3) * Real.sqrt (X : ℝ) := by
    intro w
    have hd1 : ‖T1 w - S1 w‖ ≤ ((k : ℝ) + 3) * (3 * Real.sqrt (X : ℝ)) := by
      have h := dyadic_prime_power_diff hX_ge2
        (fun n => ZMod.stdAddChar (((2 * n + 1 : ℕ) : ZMod (10 * X)) * w.1 +
          ((4 * n + 3 : ℕ) : ZMod (10 * X)) * w.2))
        (fun _ => norm_stdAddChar _)
      have hs1 : ((2 * X).sqrt : ℝ) ≤ ((8 * X).sqrt : ℝ) := by
        exact_mod_cast Nat.sqrt_le_sqrt (by omega : 2 * X ≤ 8 * X)
      have hl1 : (Nat.log 2 (2 * X) : ℝ) ≤ (k : ℝ) + 3 := by exact_mod_cast hlog1
      calc ‖T1 w - S1 w‖ ≤ (Nat.log 2 (2 * X) : ℝ) * ((2 * X).sqrt : ℝ) := h
        _ ≤ ((k : ℝ) + 3) * (3 * Real.sqrt (X : ℝ)) :=
            mul_le_mul hl1 (hs1.trans hsqrt_le) (by positivity) (by positivity)
    have hd2 : ‖T2 w.1 - S2 w.1‖ ≤ ((k : ℝ) + 3) * (3 * Real.sqrt (X : ℝ)) := by
      have h := dyadic_prime_power_diff (by omega : 2 ≤ 2 * X)
        (fun n => ZMod.stdAddChar (-(n : ZMod (10 * X)) * w.1))
        (fun _ => norm_stdAddChar _)
      have h4 : 2 * (2 * X) = 4 * X := by ring
      rw [h4] at h
      have hs2 : ((4 * X).sqrt : ℝ) ≤ ((8 * X).sqrt : ℝ) := by
        exact_mod_cast Nat.sqrt_le_sqrt (by omega : 4 * X ≤ 8 * X)
      have hl2 : (Nat.log 2 (4 * X) : ℝ) ≤ (k : ℝ) + 3 := by exact_mod_cast hlog2
      calc ‖T2 w.1 - S2 w.1‖ ≤ (Nat.log 2 (4 * X) : ℝ) * ((4 * X).sqrt : ℝ) := h
        _ ≤ ((k : ℝ) + 3) * (3 * Real.sqrt (X : ℝ)) :=
            mul_le_mul hl2 (hs2.trans hsqrt_le) (by positivity) (by positivity)
    have hd3 : ‖T3 w.2 - S3 w.2‖ ≤ ((k : ℝ) + 3) * (3 * Real.sqrt (X : ℝ)) := by
      have h := dyadic_prime_power_diff (by omega : 2 ≤ 4 * X)
        (fun n => ZMod.stdAddChar (-(n : ZMod (10 * X)) * w.2))
        (fun _ => norm_stdAddChar _)
      have h8 : 2 * (4 * X) = 8 * X := by ring
      rw [h8] at h
      have hl3 : (Nat.log 2 (8 * X) : ℝ) ≤ (k : ℝ) + 3 := by exact_mod_cast hlog3
      calc ‖T3 w.2 - S3 w.2‖ ≤ (Nat.log 2 (8 * X) : ℝ) * ((8 * X).sqrt : ℝ) := h
        _ ≤ ((k : ℝ) + 3) * (3 * Real.sqrt (X : ℝ)) :=
            mul_le_mul hl3 hsqrt_le (by positivity) (by positivity)
    have hT1 : ‖T1 w‖ ≤ (X : ℝ) :=
      dyadic_vonMangoldt_sum_norm_le hX_ge2 _ (fun _ => norm_stdAddChar _)
    have hT2 : ‖T2 w.1‖ ≤ 2 * (X : ℝ) := by
      have h := dyadic_vonMangoldt_sum_norm_le (by omega : 2 ≤ 2 * X)
        (fun n => ZMod.stdAddChar (-(n : ZMod (10 * X)) * w.1)) (fun _ => norm_stdAddChar _)
      have h4 : 2 * (2 * X) = 4 * X := by ring
      rw [h4] at h
      exact h.trans_eq (by push_cast; ring)
    have hS2 : ‖S2 w.1‖ ≤ 2 * (X : ℝ) := by
      have h := dyadic_prime_sum_norm_le (Y := 2 * X)
        (fun n => ZMod.stdAddChar (-(n : ZMod (10 * X)) * w.1)) (fun _ => norm_stdAddChar _)
      have h4 : 2 * (2 * X) = 4 * X := by ring
      rw [h4] at h
      push_cast at h
      exact h
    have hS3 : ‖S3 w.2‖ ≤ 4 * (X : ℝ) := by
      have h := dyadic_prime_sum_norm_le (Y := 4 * X)
        (fun n => ZMod.stdAddChar (-(n : ZMod (10 * X)) * w.2)) (fun _ => norm_stdAddChar _)
      have h8 : 2 * (4 * X) = 8 * X := by ring
      rw [h8] at h
      push_cast at h
      exact h
    have htele :
        T1 w * T2 w.1 * T3 w.2 - S1 w * S2 w.1 * S3 w.2 =
        (T1 w - S1 w) * S2 w.1 * S3 w.2 +
        T1 w * (T2 w.1 - S2 w.1) * S3 w.2 +
        T1 w * T2 w.1 * (T3 w.2 - S3 w.2) := by ring
    rw [htele]
    have h1 : ‖(T1 w - S1 w) * S2 w.1 * S3 w.2‖ ≤
        8 * (X : ℝ) ^ 2 * (((k : ℝ) + 3) * (3 * Real.sqrt (X : ℝ))) := by
      rw [norm_mul, norm_mul]
      calc ‖T1 w - S1 w‖ * ‖S2 w.1‖ * ‖S3 w.2‖
          ≤ (((k : ℝ) + 3) * (3 * Real.sqrt (X : ℝ))) * (2 * (X : ℝ)) * (4 * (X : ℝ)) := by
            gcongr
        _ = 8 * (X : ℝ) ^ 2 * (((k : ℝ) + 3) * (3 * Real.sqrt (X : ℝ))) := by ring
    have h2' : ‖T1 w * (T2 w.1 - S2 w.1) * S3 w.2‖ ≤
        4 * (X : ℝ) ^ 2 * (((k : ℝ) + 3) * (3 * Real.sqrt (X : ℝ))) := by
      rw [norm_mul, norm_mul]
      calc ‖T1 w‖ * ‖T2 w.1 - S2 w.1‖ * ‖S3 w.2‖
          ≤ (X : ℝ) * (((k : ℝ) + 3) * (3 * Real.sqrt (X : ℝ))) * (4 * (X : ℝ)) := by
            gcongr
        _ = 4 * (X : ℝ) ^ 2 * (((k : ℝ) + 3) * (3 * Real.sqrt (X : ℝ))) := by ring
    have h3 : ‖T1 w * T2 w.1 * (T3 w.2 - S3 w.2)‖ ≤
        2 * (X : ℝ) ^ 2 * (((k : ℝ) + 3) * (3 * Real.sqrt (X : ℝ))) := by
      rw [norm_mul, norm_mul]
      calc ‖T1 w‖ * ‖T2 w.1‖ * ‖T3 w.2 - S3 w.2‖
          ≤ (X : ℝ) * (2 * (X : ℝ)) * (((k : ℝ) + 3) * (3 * Real.sqrt (X : ℝ))) := by
            gcongr
        _ = 2 * (X : ℝ) ^ 2 * (((k : ℝ) + 3) * (3 * Real.sqrt (X : ℝ))) := by ring
    calc ‖(T1 w - S1 w) * S2 w.1 * S3 w.2 + T1 w * (T2 w.1 - S2 w.1) * S3 w.2 +
            T1 w * T2 w.1 * (T3 w.2 - S3 w.2)‖
        ≤ ‖(T1 w - S1 w) * S2 w.1 * S3 w.2‖ + ‖T1 w * (T2 w.1 - S2 w.1) * S3 w.2‖ +
            ‖T1 w * T2 w.1 * (T3 w.2 - S3 w.2)‖ := by
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 14 * (X : ℝ) ^ 2 * (((k : ℝ) + 3) * (3 * Real.sqrt (X : ℝ))) := by linarith
      _ = 42 * (X : ℝ) ^ 2 * ((k : ℝ) + 3) * Real.sqrt (X : ℝ) := by ring
  have hA_card : A.card ≤ 3 * k ^ 4 := major_arc_card_le k (by omega)
  have hAA_card : ((A ×ˢ A).card : ℝ) ≤ 9 * (k : ℝ) ^ 8 := by
    have hnat : (A ×ˢ A).card ≤ 9 * k ^ 8 := by
      rw [card_product]
      calc A.card * A.card ≤ (3 * k ^ 4) * (3 * k ^ 4) := Nat.mul_le_mul hA_card hA_card
        _ = 9 * k ^ 8 := by ring
    exact_mod_cast hnat
  have hsum_err :
      ‖(∑ w ∈ A ×ˢ A, T1 w * T2 w.1 * T3 w.2) - (∑ w ∈ A ×ˢ A, S1 w * S2 w.1 * S3 w.2)‖ ≤
        378 * (k : ℝ) ^ 8 * (X : ℝ) ^ 2 * ((k : ℝ) + 3) * Real.sqrt (X : ℝ) := by
    rw [← sum_sub_distrib]
    calc ‖∑ w ∈ A ×ˢ A, (T1 w * T2 w.1 * T3 w.2 - S1 w * S2 w.1 * S3 w.2)‖
        ≤ ∑ w ∈ A ×ˢ A, ‖T1 w * T2 w.1 * T3 w.2 - S1 w * S2 w.1 * S3 w.2‖ := norm_sum_le _ _
      _ ≤ ∑ _w ∈ A ×ˢ A, (42 * (X : ℝ) ^ 2 * ((k : ℝ) + 3) * Real.sqrt (X : ℝ)) :=
          sum_le_sum fun w _ => hpt_err w
      _ = ((A ×ˢ A).card : ℝ) * (42 * (X : ℝ) ^ 2 * ((k : ℝ) + 3) * Real.sqrt (X : ℝ)) := by simp
      _ ≤ (9 * (k : ℝ) ^ 8) * (42 * (X : ℝ) ^ 2 * ((k : ℝ) + 3) * Real.sqrt (X : ℝ)) := by
          gcongr
      _ = 378 * (k : ℝ) ^ 8 * (X : ℝ) ^ 2 * ((k : ℝ) + 3) * Real.sqrt (X : ℝ) := by ring
  have hre_diff :
      (∑ w ∈ A ×ˢ A, T1 w * T2 w.1 * T3 w.2).re - (∑ w ∈ A ×ˢ A, S1 w * S2 w.1 * S3 w.2).re ≤
        378 * (k : ℝ) ^ 8 * (X : ℝ) ^ 2 * ((k : ℝ) + 3) * Real.sqrt (X : ℝ) := by
    have h1 :
        ((∑ w ∈ A ×ˢ A, T1 w * T2 w.1 * T3 w.2) - (∑ w ∈ A ×ˢ A, S1 w * S2 w.1 * S3 w.2)).re ≤
          ‖(∑ w ∈ A ×ˢ A, T1 w * T2 w.1 * T3 w.2) - (∑ w ∈ A ×ˢ A, S1 w * S2 w.1 * S3 w.2)‖ :=
      Complex.re_le_norm _
    rw [Complex.sub_re] at h1
    exact h1.trans hsum_err
  have hdom : 378 * (k : ℝ) ^ 12 * ((k : ℝ) + 3) ≤ Real.sqrt (X : ℝ) := by
    have hX_cast : (X : ℝ) = (2 : ℝ) ^ k := by dsimp only [X]; push_cast; rfl
    rw [hX_cast]
    have hsq := exp_dom_300 hk300
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at hle
  have hk4_err :
      (k : ℝ) ^ 4 * (378 * (k : ℝ) ^ 8 * (X : ℝ) ^ 2 * ((k : ℝ) + 3) * Real.sqrt (X : ℝ)) ≤
        (X : ℝ) ^ 3 := by
    have hsqX : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    calc (k : ℝ) ^ 4 * (378 * (k : ℝ) ^ 8 * (X : ℝ) ^ 2 * ((k : ℝ) + 3) * Real.sqrt (X : ℝ))
        = (378 * (k : ℝ) ^ 12 * ((k : ℝ) + 3)) * ((X : ℝ) ^ 2 * Real.sqrt (X : ℝ)) := by ring
      _ ≤ Real.sqrt (X : ℝ) * ((X : ℝ) ^ 2 * Real.sqrt (X : ℝ)) := by gcongr
      _ = (X : ℝ) ^ 2 * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
      _ = (X : ℝ) ^ 3 := by rw [hsqX]; ring
  have hk4_diff :
      (k : ℝ) ^ 4 * (∑ w ∈ A ×ˢ A, T1 w * T2 w.1 * T3 w.2).re -
        (k : ℝ) ^ 4 * (∑ w ∈ A ×ˢ A, S1 w * S2 w.1 * S3 w.2).re ≤ (X : ℝ) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left hre_diff (show (0 : ℝ) ≤ (k : ℝ) ^ 4 by positivity)
    linarith
  linarith
