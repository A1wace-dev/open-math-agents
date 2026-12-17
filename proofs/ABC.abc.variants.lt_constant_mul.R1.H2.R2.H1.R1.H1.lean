import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R1_H2_R2_H1_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
# Proof of `ABC.abc.variants.lt_constant_mul.R1.H2.R2.H1.R1.H1`

Proves the universal cubic-discriminant bound `X ≤ 2 * z`: given integer roots `r, s, t` with
`r + s + t = 0`, `rs + st + tr = -3X`, `rst = Y`, and `Y^2 + 27 z^2 = 4 X^3`, the differences
`a = r - s`, `b = s - t`, `c = t - r` satisfy `a + b + c = 0`, `a^2 + b^2 + c^2 = 18 X`, and
`|a b c| = 27 z`. Since `r + s + t = 0` forces `a ≡ b ≡ c (mod 3)` and `27 ∣ a b c`, all three
differences are nonzero multiples of `3`, yielding `3 * (a^2 + b^2 + c^2) ≤ 4 * |a| * |b| * |c|`
and hence `X ≤ 2 * z`. Taking `B = ⌈4 ^ (1 / ε)⌉` then gives
`2 * X ≤ 4 * z ≤ rad(z)^ε * rad(z)^(2 + ε) = (rad(z)^(1 + ε))^2`.
-/

namespace OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R2_H1_R1_H1

private lemma ordered_diff_bound (u v w : ℤ)
    (hsum : u + v + w = 0)
    (hu : 3 ≤ |u|) (hv : 3 ≤ |v|)
    (huw : |u| ≤ |w|) (hvw : |v| ≤ |w|) :
    3 * (u ^ 2 + v ^ 2 + w ^ 2) ≤ 4 * |u| * |v| * |w| := by
  have hadd : |u| + |v| = |w| := by
    rcases le_total 0 u with hu0 | hu0 <;>
    rcases le_total 0 v with hv0 | hv0 <;>
    rcases le_total 0 w with hw0 | hw0 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hu0, hv0, hw0] at hu hv huw hvw ⊢ <;>
    omega
  have hprod : 3 * |w| ≤ 2 * |u| * |v| := by nlinarith
  have hmul : 6 * |w| ^ 2 ≤ 4 * |u| * |v| * |w| := by
    have h1 := mul_le_mul_of_nonneg_right hprod (show 0 ≤ 2 * |w| by positivity)
    linarith
  have hsq : u ^ 2 + v ^ 2 + w ^ 2 ≤ 2 * |w| ^ 2 := by
    have hu2 : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    have hv2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
    have hw2 : w ^ 2 = |w| ^ 2 := (sq_abs w).symm
    rw [hu2, hv2, hw2]
    nlinarith [abs_nonneg u, abs_nonneg v]
  linarith

private lemma symmetric_diff_bound (a b c : ℤ)
    (hsum : a + b + c = 0)
    (ha : 3 ≤ |a|) (hb : 3 ≤ |b|) (hc : 3 ≤ |c|) :
    3 * (a ^ 2 + b ^ 2 + c ^ 2) ≤ 4 * |a| * |b| * |c| := by
  by_cases hab : |a| ≤ |b|
  · by_cases hbc : |b| ≤ |c|
    · exact ordered_diff_bound a b c hsum ha hb (le_trans hab hbc) hbc
    · have h := ordered_diff_bound a c b (by linarith) ha hc hab (le_of_not_ge hbc)
      have hmul : 4 * |a| * |c| * |b| = 4 * |a| * |b| * |c| := by ring
      linarith
  · by_cases hac : |a| ≤ |c|
    · exact ordered_diff_bound a b c hsum ha hb hac (le_trans (le_of_not_ge hab) hac)
    · have h := ordered_diff_bound b c a (by linarith) hb hc (le_of_not_ge hab) (le_of_not_ge hac)
      have hmul : 4 * |b| * |c| * |a| = 4 * |a| * |b| * |c| := by ring
      linarith

private lemma three_dvd_of_congr (a b c : ℤ)
    (hba : (3 : ℤ) ∣ b - a) (hca : (3 : ℤ) ∣ c - a) (hprod : (3 : ℤ) ∣ a * b * c) :
    (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b ∧ (3 : ℤ) ∣ c := by
  obtain ⟨k1, hk1⟩ := hba
  obtain ⟨k2, hk2⟩ := hca
  obtain ⟨m, hm⟩ := hprod
  have ha3 : (3 : ℤ) ∣ a := by
    have hmod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · exact Int.dvd_of_emod_eq_zero h0
    · exfalso
      have hsub : a * b * c - a ^ 3 = 3 * (a * (a * k2 + k1 * (a + 3 * k2))) := by
        have hb' : b = a + 3 * k1 := by linarith
        have hc' : c = a + 3 * k2 := by linarith
        rw [hb', hc']; ring
      have ha3m : a ^ 3 % 3 = 1 := by
        set d := a / 3
        have hdiv : a = 3 * d + 1 := by omega
        have heq : a ^ 3 = 3 * (9 * d ^ 3 + 9 * d ^ 2 + 3 * d) + 1 := by
          rw [hdiv]; ring
        omega
      omega
    · exfalso
      have hsub : a * b * c - a ^ 3 = 3 * (a * (a * k2 + k1 * (a + 3 * k2))) := by
        have hb' : b = a + 3 * k1 := by linarith
        have hc' : c = a + 3 * k2 := by linarith
        rw [hb', hc']; ring
      have ha3m : a ^ 3 % 3 = 2 := by
        set d := a / 3
        have hdiv : a = 3 * d + 2 := by omega
        have heq : a ^ 3 = 3 * (9 * d ^ 3 + 18 * d ^ 2 + 12 * d + 2) + 2 := by
          rw [hdiv]; ring
        omega
      omega
  obtain ⟨q, rfl⟩ := ha3
  refine ⟨⟨q, rfl⟩, ⟨q + k1, by linarith⟩, ⟨q + k2, by linarith⟩⟩

private lemma universal_X_le_two_z (X z : ℕ) (Y : ℤ) (hz : 0 < z)
    (hEq : Y ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (X : ℤ) ^ 3)
    (hroots : ∃ r s t : ℤ,
      r + s + t = 0 ∧ r * s + s * t + t * r = -3 * (X : ℤ) ∧ r * s * t = Y) :
    X ≤ 2 * z := by
  obtain ⟨r, s, t, h1, h2, h3⟩ := hroots
  set a : ℤ := r - s
  set b : ℤ := s - t
  set c : ℤ := t - r
  have hsum : a + b + c = 0 := by dsimp only [a, b, c]; ring
  have hsq : a ^ 2 + b ^ 2 + c ^ 2 = 18 * (X : ℤ) := by
    have hid : a ^ 2 + b ^ 2 + c ^ 2 = 2 * (r + s + t) ^ 2 - 6 * (r * s + s * t + t * r) := by
      dsimp only [a, b, c]; ring
    rw [hid, h1, h2]; ring
  have hdisc : (a * b * c) ^ 2 = (27 * (z : ℤ)) ^ 2 := by
    have h4X : 27 * (4 * (X : ℤ) ^ 3 - Y ^ 2) = (27 * (z : ℤ)) ^ 2 := by linarith
    rw [← h4X]
    have h3X : 3 * (X : ℤ) = -(r * s + s * t + t * r) := by linarith
    have ht : t = -(r + s) := by linarith
    have hX3 : 27 * (4 * (X : ℤ) ^ 3 - Y ^ 2) = 4 * (3 * (X : ℤ)) ^ 3 - 27 * Y ^ 2 := by ring
    rw [hX3, h3X, ← h3]
    dsimp only [a, b, c]
    rw [ht]
    ring
  have hprod_pm : a * b * c = 27 * (z : ℤ) ∨ a * b * c = -(27 * (z : ℤ)) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hdisc
  have habs_prod : |a| * |b| * |c| = 27 * (z : ℤ) := by
    have hz0 : (0 : ℤ) < 27 * (z : ℤ) := by positivity
    rw [← abs_mul, ← abs_mul]
    rcases hprod_pm with h | h
    · rw [h, abs_of_pos hz0]
    · rw [h, abs_neg, abs_of_pos hz0]
  have ha0 : a ≠ 0 := by
    intro h; rw [h, abs_zero, zero_mul, zero_mul] at habs_prod; omega
  have hb0 : b ≠ 0 := by
    intro h; rw [h, abs_zero, mul_zero, zero_mul] at habs_prod; omega
  have hc0 : c ≠ 0 := by
    intro h; rw [h, abs_zero, mul_zero] at habs_prod; omega
  have hdvd3 : (3 : ℤ) ∣ a * b * c := by
    rcases hprod_pm with h | h
    · exact ⟨9 * (z : ℤ), by linarith⟩
    · exact ⟨-(9 * (z : ℤ)), by linarith⟩
  have hba : (3 : ℤ) ∣ b - a := ⟨s, by dsimp only [a, b]; linarith⟩
  have hca : (3 : ℤ) ∣ c - a := ⟨-r, by dsimp only [a, c]; linarith⟩
  obtain ⟨hda, hdb, hdc⟩ := three_dvd_of_congr a b c hba hca hdvd3
  have h3a : 3 ≤ |a| := by
    obtain ⟨q, hq⟩ := hda
    have hq0 : q ≠ 0 := fun h => ha0 (by rw [hq, h]; ring)
    have hq1 : 1 ≤ |q| := Int.one_le_abs hq0
    rw [hq, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 3)]; linarith
  have h3b : 3 ≤ |b| := by
    obtain ⟨q, hq⟩ := hdb
    have hq0 : q ≠ 0 := fun h => hb0 (by rw [hq, h]; ring)
    have hq1 : 1 ≤ |q| := Int.one_le_abs hq0
    rw [hq, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 3)]; linarith
  have h3c : 3 ≤ |c| := by
    obtain ⟨q, hq⟩ := hdc
    have hq0 : q ≠ 0 := fun h => hc0 (by rw [hq, h]; ring)
    have hq1 : 1 ≤ |q| := Int.one_le_abs hq0
    rw [hq, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 3)]; linarith
  have hbound := symmetric_diff_bound a b c hsum h3a h3b h3c
  have hmul4 : 4 * |a| * |b| * |c| = 4 * (|a| * |b| * |c|) := by ring
  rw [hsq, hmul4, habs_prod] at hbound
  omega

end OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R2_H1_R1_H1

theorem OMA.solution : OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R2_H1_R1.H1 := by
  intro ε hε _
  refine ⟨Nat.ceil ((4 : ℝ) ^ (1 / ε)), fun X z Y _ hz _ _ _ hrad hpow hEq hroots => ?_⟩
  have hXle : X ≤ 2 * z :=
    OMA.P_ABC_abc_variants_lt_constant_mul_R1_H2_R2_H1_R1_H1.universal_X_le_two_z X z Y hz hEq hroots
  have h2X : 2 * (X : ℝ) ≤ 4 * (z : ℝ) := by exact_mod_cast (show 2 * X ≤ 4 * z by omega)
  have hrad_gt : (4 : ℝ) ^ (1 / ε) < (ABC.radical z : ℝ) := by
    have h1 : (4 : ℝ) ^ (1 / ε) ≤ (Nat.ceil ((4 : ℝ) ^ (1 / ε)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((4 : ℝ) ^ (1 / ε)) : ℝ) < (ABC.radical z : ℝ) := by exact_mod_cast hrad
    linarith
  have h4pos : (0 : ℝ) ≤ (4 : ℝ) ^ (1 / ε) := by positivity
  have hrad_pos : (0 : ℝ) < (ABC.radical z : ℝ) := lt_of_le_of_lt h4pos hrad_gt
  have h4le : (4 : ℝ) ≤ (ABC.radical z : ℝ) ^ ε := by
    have hstep : ((4 : ℝ) ^ (1 / ε)) ^ ε ≤ (ABC.radical z : ℝ) ^ ε :=
      Real.rpow_le_rpow h4pos (le_of_lt hrad_gt) (le_of_lt hε)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), one_div_mul_cancel (ne_of_gt hε),
      Real.rpow_one] at hstep
    exact hstep
  have hpow_nonneg : (0 : ℝ) ≤ (ABC.radical z : ℝ) ^ (2 + ε) := by positivity
  have hmul : 4 * (ABC.radical z : ℝ) ^ (2 + ε) ≤
      (ABC.radical z : ℝ) ^ ε * (ABC.radical z : ℝ) ^ (2 + ε) :=
    mul_le_mul_of_nonneg_right h4le hpow_nonneg
  have hrpow_eq : (ABC.radical z : ℝ) ^ ε * (ABC.radical z : ℝ) ^ (2 + ε) =
      ((ABC.radical z : ℝ) ^ (1 + ε)) ^ 2 := by
    rw [← Real.rpow_add hrad_pos, sq, ← Real.rpow_add hrad_pos]
    congr 1
    ring
  calc 2 * (X : ℝ) ≤ 4 * (z : ℝ) := h2X
    _ ≤ 4 * (ABC.radical z : ℝ) ^ (2 + ε) := by linarith
    _ ≤ (ABC.radical z : ℝ) ^ ε * (ABC.radical z : ℝ) ^ (2 + ε) := hmul
    _ = ((ABC.radical z : ℝ) ^ (1 + ε)) ^ 2 := hrpow_eq
