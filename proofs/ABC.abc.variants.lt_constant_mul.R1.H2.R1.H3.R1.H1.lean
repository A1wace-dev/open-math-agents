import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
# Proof of `ABC.abc.variants.lt_constant_mul.R1.H2.R1.H3.R1.H1`

Shows that no exceptional quartic triple `(A, B, C) = (u^4, v^4 - u^4, v^4)` with `Squarefree B`
can exist when any of `Squarefree u`, `Squarefree v`, `2 * u ≤ v`, or `1 / 3 ≤ δ` holds:
- Pairwise coprimality yields `rad(A * B * C) = rad(u) * rad(B) * rad(v)` with `rad(B) = B`.
- Since `0 < u < v`, we have `v ≥ 2`, `rad(v) ≥ 2`, and `B = v^4 - u^4 ≥ v^3`.
- If `Squarefree v`: `rad(A * B * C) ≥ B * v ≥ v^4 = C`, contradicting `rad^(1 + δ) < C`.
- If `2 * u ≤ v`: `16 * B ≥ 15 * v^4`, so `rad(A * B * C) ≥ 2 * B > v^4 = C`.
- If `Squarefree u` and `v < 2 * u`: `rad(u) * rad(v) ≥ 2 * u > v`, so `rad(A * B * C) > v^4 = C`.
- If `1 / 3 ≤ δ`: `rad(A * B * C)^(1 + δ) ≥ (v^3)^(4 / 3) = v^4 = C`.
-/

namespace OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1_H1

private lemma radical_pos {n : ℕ} : 0 < ABC.radical n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma radical_pow {m k : ℕ} (hk : k ≠ 0) : ABC.radical (m ^ k) = ABC.radical m := by
  unfold ABC.radical
  rw [Nat.primeFactors_pow m hk]

private lemma radical_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    ABC.radical (a * b) = ABC.radical a * ABC.radical b := by
  unfold ABC.radical
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hab.disjoint_primeFactors]

private lemma two_le_radical {n : ℕ} (hn : 2 ≤ n) : 2 ≤ ABC.radical n := by
  have hne0 : n ≠ 0 := by omega
  have hne1 : n ≠ 1 := by omega
  have hp : n.minFac.Prime := Nat.minFac_prime hne1
  have hmem : n.minFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, hne0⟩
  have hle : n.minFac ≤ n.primeFactors.prod id := by
    have h1 := Finset.single_le_prod' (f := id) (fun q hq => (Nat.prime_of_mem_primeFactors hq).one_le) hmem
    simpa using h1
  exact le_trans hp.two_le hle

private lemma radical_eq_self_of_squarefree {n : ℕ} (hn0 : n ≠ 0) (hsf : Squarefree n) :
    ABC.radical n = n := by
  unfold ABC.radical
  have hfac := Nat.prod_factorization_pow_eq_self hn0
  rw [Finsupp.prod] at hfac
  have hsupp : n.factorization.support = n.primeFactors := Nat.support_factorization n
  rw [hsupp] at hfac
  have hcongr : ∏ p ∈ n.primeFactors, p ^ n.factorization p = ∏ p ∈ n.primeFactors, id p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hle1 : n.factorization p ≤ 1 := Nat.squarefree_iff_factorization_le_one hn0 |>.mp hsf p
    have hpos : 0 < n.factorization p := by
      have hp' := Nat.mem_primeFactors.mp hp
      exact Nat.Prime.factorization_pos_of_dvd hp'.1 hn0 hp'.2.1
    have heq1 : n.factorization p = 1 := by omega
    simp [heq1]
  rw [← hcongr]
  exact hfac

private lemma sub_pow_four_ge_cube {u v : ℕ} (hu : 0 < u) (huv : u < v) :
    v ^ 3 ≤ v ^ 4 - u ^ 4 := by
  have hv2 : 2 ≤ v := by omega
  have hu1 : u ≤ v - 1 := by omega
  have hpow : u ^ 4 ≤ (v - 1) ^ 4 := Nat.pow_le_pow_left hu1 4
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 2 := ⟨v - 2, by omega⟩
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [hsub] at hpow
  have hid : (k + 2) ^ 4 =
      (k + 1) ^ 4 + (k + 2) ^ 3 + (3 * k ^ 3 + 12 * k ^ 2 + 16 * k + 7) := by ring
  omega

private lemma contra_of_le_rad {R C : ℕ} {δ : ℝ} (hδ : 0 < δ) (hC : 1 ≤ C)
    (hCR : C ≤ R) (hlt : (R : ℝ) ^ (1 + δ) < (C : ℝ)) : False := by
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast le_trans hC hCR
  have hRle : (R : ℝ) ≤ (R : ℝ) ^ (1 + δ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR1 (by linarith : (1 : ℝ) ≤ 1 + δ)
  have hCR' : (C : ℝ) ≤ (R : ℝ) := by exact_mod_cast hCR
  linarith

end OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1.H1 := by
  intro δ hδ
  refine ⟨0, fun A B C u v hA hB hC hcop hsum hu hv _ hsfB hcase hlt => ?_⟩
  exfalso
  have hAC : A.Coprime C := hcop (by simp) (by simp) (by omega)
  have hBC : B.Coprime C := hcop (by simp) (by simp) (by omega)
  have hAB : A.Coprime B := hcop (by simp) (by simp) (by
    intro heq
    have hC2A : C = 2 * A := by omega
    have hdvd : A ∣ C := ⟨2, by omega⟩
    have hA1 : A = 1 := Nat.eq_one_of_dvd_coprimes hAC dvd_rfl hdvd
    have hv4 : v ^ 4 = 2 := by omega
    by_cases hv2' : v ≤ 1
    · have : v ^ 4 ≤ 1 ^ 4 := Nat.pow_le_pow_left hv2' 4
      omega
    · have : 2 ^ 4 ≤ v ^ 4 := Nat.pow_le_pow_left (by omega : 2 ≤ v) 4
      omega)
  have hrad_split : ABC.radical (A * B * C) = ABC.radical u * B * ABC.radical v := by
    rw [OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1_H1.radical_mul_coprime
          (Nat.mul_ne_zero (by omega) (by omega)) (by omega) (hAC.mul_left hBC),
        OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1_H1.radical_mul_coprime
          (by omega) (by omega) hAB,
        hu, hv,
        OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1_H1.radical_pow (by decide : 4 ≠ 0),
        OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1_H1.radical_pow (by decide : 4 ≠ 0),
        OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1_H1.radical_eq_self_of_squarefree
          (by omega) hsfB]
  have hu0 : 0 < u := by
    by_contra h
    have hu_eq : u = 0 := by omega
    rw [hu_eq] at hu
    simp at hu
    omega
  have huv : u < v := by
    by_contra h
    have hvu : v ≤ u := by omega
    have hpow : v ^ 4 ≤ u ^ 4 := Nat.pow_le_pow_left hvu 4
    omega
  have hv2 : 2 ≤ v := by omega
  have hB_eq : B = v ^ 4 - u ^ 4 := by omega
  have hB_ge : v ^ 3 ≤ B := by
    rw [hB_eq]
    exact OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1_H1.sub_pow_four_ge_cube hu0 huv
  have hrad_u_pos : 1 ≤ ABC.radical u :=
    OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1_H1.radical_pos
  have hrad_v_ge2 : 2 ≤ ABC.radical v :=
    OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1_H1.two_le_radical hv2
  rcases hcase with hsfu | hsfv | h2u | hδ3
  · have hradu : ABC.radical u = u :=
      OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1_H1.radical_eq_self_of_squarefree
        (by omega) hsfu
    by_cases h2u' : 2 * u ≤ v
    · have h16u : 16 * u ^ 4 ≤ v ^ 4 := by
        have h1 : (2 * u) ^ 4 ≤ v ^ 4 := Nat.pow_le_pow_left h2u' 4
        linarith [show (2 * u) ^ 4 = 16 * u ^ 4 by ring]
      have h16B : 15 * v ^ 4 ≤ 16 * B := by omega
      have hCR : C ≤ ABC.radical (A * B * C) := by
        rw [hrad_split, hv]
        have h1 : B ≤ ABC.radical u * B := Nat.le_mul_of_pos_left B hrad_u_pos
        have h2 : 2 * B ≤ ABC.radical u * B * ABC.radical v := by
          calc 2 * B = B * 2 := by ring
            _ ≤ ABC.radical u * B * ABC.radical v := Nat.mul_le_mul h1 hrad_v_ge2
        omega
      exact OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1_H1.contra_of_le_rad
        hδ (by omega) hCR hlt
    · have hvu2 : v < 2 * u := by omega
      have hCR : C ≤ ABC.radical (A * B * C) := by
        rw [hrad_split, hradu, hv]
        have h1 : v ≤ u * ABC.radical v := by nlinarith
        have h2 : v ^ 4 = v ^ 3 * v := by ring
        rw [h2]
        calc v ^ 3 * v ≤ B * v := Nat.mul_le_mul_right v hB_ge
          _ ≤ B * (u * ABC.radical v) := Nat.mul_le_mul_left B h1
          _ = u * B * ABC.radical v := by ring
      exact OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1_H1.contra_of_le_rad
        hδ (by omega) hCR hlt
  · have hradv : ABC.radical v = v :=
      OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1_H1.radical_eq_self_of_squarefree
        (by omega) hsfv
    have hCR : C ≤ ABC.radical (A * B * C) := by
      rw [hrad_split, hradv, hv]
      have h1 : v ^ 4 = v ^ 3 * v := by ring
      rw [h1]
      calc v ^ 3 * v ≤ B * v := Nat.mul_le_mul_right v hB_ge
        _ ≤ ABC.radical u * B * v :=
            Nat.mul_le_mul_right v (Nat.le_mul_of_pos_left B hrad_u_pos)
    exact OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1_H1.contra_of_le_rad
      hδ (by omega) hCR hlt
  · have h16u : 16 * u ^ 4 ≤ v ^ 4 := by
      have h1 : (2 * u) ^ 4 ≤ v ^ 4 := Nat.pow_le_pow_left h2u 4
      linarith [show (2 * u) ^ 4 = 16 * u ^ 4 by ring]
    have h16B : 15 * v ^ 4 ≤ 16 * B := by omega
    have hCR : C ≤ ABC.radical (A * B * C) := by
      rw [hrad_split, hv]
      have h1 : B ≤ ABC.radical u * B := Nat.le_mul_of_pos_left B hrad_u_pos
      have h2 : 2 * B ≤ ABC.radical u * B * ABC.radical v := by
        calc 2 * B = B * 2 := by ring
          _ ≤ ABC.radical u * B * ABC.radical v := Nat.mul_le_mul h1 hrad_v_ge2
      omega
    exact OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1_H1.contra_of_le_rad
      hδ (by omega) hCR hlt
  · have hRge : v ^ 3 ≤ ABC.radical (A * B * C) := by
      rw [hrad_split]
      have h1 : B ≤ ABC.radical u * B := Nat.le_mul_of_pos_left B hrad_u_pos
      have h2 : B ≤ ABC.radical u * B * ABC.radical v :=
        le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
      exact le_trans hB_ge h2
    have hRge' : ((v : ℝ) ^ 3) ≤ (ABC.radical (A * B * C) : ℝ) := by exact_mod_cast hRge
    have hv0 : (0 : ℝ) ≤ (v : ℝ) := by positivity
    have h1 : (1 : ℝ) ≤ (ABC.radical (A * B * C) : ℝ) := by
      exact_mod_cast le_trans (show 1 ≤ v ^ 3 by nlinarith) hRge
    have hstep1 : ((v : ℝ) ^ 3) ^ (4 / 3 : ℝ) ≤ (ABC.radical (A * B * C) : ℝ) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hRge' (by norm_num)
    have hstep2 : (ABC.radical (A * B * C) : ℝ) ^ (4 / 3 : ℝ) ≤
        (ABC.radical (A * B * C) : ℝ) ^ (1 + δ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    have hvpow : ((v : ℝ) ^ 3) ^ (4 / 3 : ℝ) = (C : ℝ) := by
      rw [hv, Nat.cast_pow, ← Real.rpow_natCast (v : ℝ) 3, ← Real.rpow_mul hv0]
      norm_num
    linarith
