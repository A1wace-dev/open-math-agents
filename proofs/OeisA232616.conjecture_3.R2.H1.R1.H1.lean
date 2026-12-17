import OMAReductions.R_OeisA232616_conjecture_3_R2_H1_R1

/-!
# Proof of `OeisA232616.conjecture_3.R2.H1.R1.H1`

Resolves two complete Diophantine families of `x^n + n = y^m` (`x, y, n, m > 1`, pairwise coprime):

1. **Quartic case `n = 4` (all `x, y, m > 1`)**:
   Sophie Germain's identity `x^4 + 4 = ((x - 1)^2 + 1)((x + 1)^2 + 1)` splits `y^m` into two
   coprime factors, forcing `(x - 1)^2 + 1 = a^m` with `u = x - 1 ≥ 2` even and `m ≥ 3` odd.
   We formalize Lebesgue's 1850 theorem in `GaussianInt` (`ℤ[i]`): unique factorization gives
   `u + i = (c + d i)^m` with `d = ±1`, `c` nonzero even, and `d * (-1)^((m-1)/2) = 1` mod `4`.
   Comparing `2`-adic valuations in the resulting identity `∑_{k=1}^{(m-1)/2} (-1)^k C(m, 2k) c^{2k} = 0`
   via `k * (2k - 1) * C(m, 2k) = C(m, 2) * C(m - 2, 2k - 2)` and `v_2(k) < 2k - 2` (`k ≥ 2`)
   yields a contradiction.

2. **Quadratic Lebesgue-Nagell case `n = 2` (`x^2 + 2 = y^m`)**:
   We prove `EuclideanDomain (Zsqrtd (-2))` directly via pure-integer norm inequalities
   (`4 * r.norm * y.norm ≤ 3 * y.norm^2`), deduce `UniqueFactorizationMonoid (Zsqrtd (-2))`,
   factor `(x + √-2)(x - √-2) = (y^r)^p` for any odd prime `p ∣ m`, force `x + √-2 = (u + √-2)^p`
   modulo `4`, and resolve:
   * `p = 3`: uniquely forces `(x, n, y, m) = (5, 2, 3, 3)`;
   * `p ≡ 5, 7 (mod 8)`: excluded uniformly modulo `8`;
   * `p ∈ {11, 17, 19}`: excluded modulo `55`, `32` (odd `u`), and `209` respectively.
-/

namespace OMA.P_OeisA232616_conjecture_3_R2_H1_R1_H1

open Zsqrtd

/- ### Part 0: Common `Finset` / `Zsqrtd` / `ℕ` Helpers -/

private lemma int_pow_left_inj {a b : ℤ} {n : ℕ} (hn : n ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ n = b ^ n) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hlt ha hn))
  · rfl
  · exact absurd h.symm (ne_of_lt (pow_lt_pow_left₀ hgt hb hn))

private lemma znorm_pow {d : ℤ} (z : Zsqrtd d) (n : ℕ) : (z ^ n).norm = z.norm ^ n := by
  induction n with
  | zero => simp [Zsqrtd.norm]
  | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

private lemma zre_mul {d : ℤ} (a b : Zsqrtd d) : (a * b).re = a.re * b.re + d * a.im * b.im := rfl
private lemma zim_mul {d : ℤ} (a b : Zsqrtd d) : (a * b).im = a.re * b.im + a.im * b.re := rfl
private lemma zre_intCast {d : ℤ} (n : ℤ) : ((n : Zsqrtd d)).re = n := rfl
private lemma zim_intCast {d : ℤ} (n : ℤ) : ((n : Zsqrtd d)).im = 0 := rfl
private lemma zre_natCast {d : ℤ} (n : ℕ) : ((n : Zsqrtd d)).re = n := rfl
private lemma zim_natCast {d : ℤ} (n : ℕ) : ((n : Zsqrtd d)).im = 0 := rfl

private lemma zsqrtd_im_sum {d : ℤ} {ι : Type*} (s : Finset ι) (f : ι → Zsqrtd d) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma zsqrtd_re_sum {d : ℤ} {ι : Type*} (s : Finset ι) (f : ι → Zsqrtd d) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma nat_eq_pow_of_mul_eq_pow {a b y m : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (heq : a * b = y ^ m) : ∃ r : ℕ, a = r ^ m := by
  have ha0 : Associates.mk a ≠ 0 := by
    rw [Associates.mk_ne_zero]; omega
  have hb0 : Associates.mk b ≠ 0 := by
    rw [Associates.mk_ne_zero]; omega
  have hab : ∀ d : Associates ℕ, d ∣ Associates.mk a → d ∣ Associates.mk b → ¬Prime d := by
    intro d hda hdb hdprime
    obtain ⟨q, rfl⟩ := Associates.mk_surjective d
    rw [Associates.mk_dvd_mk] at hda hdb
    have hqprime : Prime q := Associates.prime_mk.mp hdprime
    have hq1 : q ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hda hdb
    exact hqprime.not_isUnit (isUnit_of_dvd_one hq1)
  have hmul : Associates.mk a * Associates.mk b = (Associates.mk y) ^ m := by
    rw [Associates.mk_mul_mk, ← Associates.mk_pow, heq]
  obtain ⟨d, hd⟩ := Associates.eq_pow_of_mul_eq_pow ha0 hb0 hab hmul
  obtain ⟨r, rfl⟩ := Associates.mk_surjective d
  rw [← Associates.mk_pow, Associates.mk_eq_mk_iff_associated] at hd
  exact ⟨r, associated_iff_eq.mp hd⟩

/- ### Part 1: Lebesgue's 1850 Theorem in `GaussianInt` and Quartic Case `n = 4` -/

private lemma gaussian_i_pow_even (k : ℕ) :
    (⟨0, 1⟩ : GaussianInt) ^ (2 * k) = ⟨(-1 : ℤ) ^ k, 0⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, ih]
    ext <;> simp [pow_succ, pow_two]

private lemma gaussian_i_pow_odd (k : ℕ) :
    (⟨0, 1⟩ : GaussianInt) ^ (2 * k + 1) = ⟨0, (-1 : ℤ) ^ k⟩ := by
  rw [pow_succ, gaussian_i_pow_even]
  ext <;> simp

private lemma gaussian_unit_cases (u : GaussianIntˣ) :
    (u : GaussianInt) = ⟨1, 0⟩ ∨ (u : GaussianInt) = ⟨-1, 0⟩ ∨
      (u : GaussianInt) = ⟨0, 1⟩ ∨ (u : GaussianInt) = ⟨0, -1⟩ := by
  have hn : (u : GaussianInt).norm = 1 := by
    have hmul : (u : GaussianInt).norm * ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm = 1 := by
      rw [← Zsqrtd.norm_mul, Units.mul_inv]; simp [Zsqrtd.norm]
    have hnn1 : 0 ≤ (u : GaussianInt).norm := GaussianInt.norm_nonneg _
    have hnn2 : 0 ≤ ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm := GaussianInt.norm_nonneg _
    have hpos2 : 1 ≤ ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm := by
      by_contra hlt; have : ((u⁻¹ : GaussianIntˣ) : GaussianInt).norm = 0 := by omega
      rw [this, mul_zero] at hmul; norm_num at hmul
    nlinarith
  have hsq : (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 = 1 := by
    simp only [Zsqrtd.norm] at hn; linarith
  have hre_bnd : -1 ≤ (u : GaussianInt).re ∧ (u : GaussianInt).re ≤ 1 := by
    constructor <;> nlinarith
  have him_bnd : -1 ≤ (u : GaussianInt).im ∧ (u : GaussianInt).im ≤ 1 := by
    constructor <;> nlinarith
  have hre : (u : GaussianInt).re = -1 ∨ (u : GaussianInt).re = 0 ∨ (u : GaussianInt).re = 1 := by
    omega
  have him : (u : GaussianInt).im = -1 ∨ (u : GaussianInt).im = 0 ∨ (u : GaussianInt).im = 1 := by
    omega
  rcases hre with h1 | h1 | h1 <;> rcases him with h2 | h2 | h2
  · nlinarith
  · right; left; exact Zsqrtd.ext h1 h2
  · nlinarith
  · right; right; right; exact Zsqrtd.ext h1 h2
  · nlinarith
  · right; right; left; exact Zsqrtd.ext h1 h2
  · nlinarith
  · left; exact Zsqrtd.ext h1 h2
  · nlinarith

private lemma gaussian_unit_is_odd_pow (u : GaussianIntˣ) (h : ℕ) :
    ∃ w : GaussianInt, w ^ (2 * h + 1) = (u : GaussianInt) := by
  rcases gaussian_unit_cases u with hu | hu | hu | hu
  · refine ⟨⟨1, 0⟩, ?_⟩
    rw [hu]; change (1 : GaussianInt) ^ (2 * h + 1) = 1; exact one_pow _
  · refine ⟨⟨-1, 0⟩, ?_⟩
    rw [hu]; change (-1 : GaussianInt) ^ (2 * h + 1) = -1
    rw [Odd.neg_one_pow ⟨h, rfl⟩]
  · by_cases hev : Even h
    · refine ⟨⟨0, 1⟩, ?_⟩
      rw [hu, gaussian_i_pow_odd, hev.neg_one_pow]
    · refine ⟨⟨0, -1⟩, ?_⟩
      rw [hu]
      have hneg : (⟨0, -1⟩ : GaussianInt) = -⟨0, 1⟩ := by ext <;> simp
      rw [hneg, Odd.neg_pow ⟨h, rfl⟩, gaussian_i_pow_odd]
      have hpow : (-1 : ℤ) ^ h = -1 := Odd.neg_one_pow (Nat.not_even_iff_odd.mp hev)
      rw [hpow]; ext <;> simp
  · by_cases hev : Even h
    · refine ⟨⟨0, -1⟩, ?_⟩
      rw [hu]
      have hneg : (⟨0, -1⟩ : GaussianInt) = -⟨0, 1⟩ := by ext <;> simp
      rw [hneg, Odd.neg_pow ⟨h, rfl⟩, gaussian_i_pow_odd, hev.neg_one_pow]
    · refine ⟨⟨0, 1⟩, ?_⟩
      rw [hu, gaussian_i_pow_odd]
      have hpow : (-1 : ℤ) ^ h = -1 := Odd.neg_one_pow (Nat.not_even_iff_odd.mp hev)
      rw [hpow]

private lemma gaussian_exists_pow_of_sq_add_one {u : ℤ} {a h : ℕ}
    (hodd_a : a % 2 = 1) (heq : u ^ 2 + 1 = (a : ℤ) ^ (2 * h + 1)) :
    ∃ c d : ℤ, (⟨u, 1⟩ : GaussianInt) = (⟨c, d⟩ : GaussianInt) ^ (2 * h + 1) := by
  let α : GaussianInt := ⟨u, 1⟩
  let β : GaussianInt := ⟨u, -1⟩
  have hα0 : Associates.mk α ≠ 0 := by
    rw [Associates.mk_ne_zero]
    intro h0; have := congrArg Zsqrtd.im h0; norm_num [α] at this
  have hβ0 : Associates.mk β ≠ 0 := by
    rw [Associates.mk_ne_zero]
    intro h0; have := congrArg Zsqrtd.im h0; norm_num [β] at this
  have hmul : Associates.mk α * Associates.mk β = (Associates.mk (a : GaussianInt)) ^ (2 * h + 1) := by
    rw [Associates.mk_mul_mk, ← Associates.mk_pow]
    congr 1
    ext
    · simp only [α, β, zre_mul, ← Nat.cast_pow, zre_natCast]
      push_cast; linarith
    · simp only [α, β, zim_mul, ← Nat.cast_pow, zim_natCast]
      ring
  have hcop : ∀ d : Associates GaussianInt, d ∣ Associates.mk α → d ∣ Associates.mk β → ¬Prime d := by
    intro d hdα hdβ hdprime
    obtain ⟨q, rfl⟩ := Associates.mk_surjective d
    rw [Associates.mk_dvd_mk] at hdα hdβ
    have hqprime : Prime q := Associates.prime_mk.mp hdprime
    have hqdiff : q ∣ α - β := dvd_sub hdα hdβ
    have hdiff : α - β = ⟨0, 2⟩ := by ext <;> simp [α, β]
    rw [hdiff] at hqdiff
    have hnorm4 : q.norm ∣ 4 := by
      obtain ⟨k, hk⟩ := hqdiff
      refine ⟨k.norm, ?_⟩
      have := congrArg Zsqrtd.norm hk
      rw [Zsqrtd.norm_mul] at this
      simpa [Zsqrtd.norm] using this
    have hnormA : q.norm ∣ (a : ℤ) ^ (2 * h + 1) := by
      obtain ⟨k, hk⟩ := hdα
      refine ⟨k.norm, ?_⟩
      have := congrArg Zsqrtd.norm hk
      rw [Zsqrtd.norm_mul] at this
      have hαn : α.norm = (a : ℤ) ^ (2 * h + 1) := by simp [α, Zsqrtd.norm]; linarith
      linarith
    have hqn_nn : 0 ≤ q.norm := GaussianInt.norm_nonneg q
    have hqn_nat : q.norm.natAbs ∣ 4 ∧ q.norm.natAbs ∣ a ^ (2 * h + 1) := by
      constructor
      · exact Int.natAbs_dvd_natAbs.mpr hnorm4
      · have := Int.natAbs_dvd_natAbs.mpr hnormA
        simpa [Int.natAbs_pow] using this
    have hodd_pow : a ^ (2 * h + 1) % 2 = 1 := by
      rw [Nat.pow_mod, hodd_a, one_pow]; rfl
    have hqn_odd : q.norm.natAbs % 2 = 1 := by
      by_contra hnot
      have h2q : 2 ∣ q.norm.natAbs := by omega
      have h2p : 2 ∣ a ^ (2 * h + 1) := h2q.trans hqn_nat.2
      omega
    have hqn_le4 : q.norm.natAbs ≤ 4 := Nat.le_of_dvd (by omega) hqn_nat.1
    have hqn1 : q.norm.natAbs = 1 := by
      have hcases : q.norm.natAbs = 1 ∨ q.norm.natAbs = 3 := by omega
      rcases hcases with h1 | h3
      · exact h1
      · rw [h3] at hqn_nat; norm_num at hqn_nat
    exact hqprime.not_isUnit (Zsqrtd.norm_eq_one_iff.mp hqn1)
  obtain ⟨d, hd⟩ := Associates.eq_pow_of_mul_eq_pow hα0 hβ0 hcop hmul
  obtain ⟨z, rfl⟩ := Associates.mk_surjective d
  rw [← Associates.mk_pow, Associates.mk_eq_mk_iff_associated] at hd
  obtain ⟨u_unit, hu_eq⟩ := hd
  obtain ⟨w, hw⟩ := gaussian_unit_is_odd_pow u_unit⁻¹ h
  have hα_eq : α = (z * w) ^ (2 * h + 1) := by
    rw [mul_pow, hw, ← hu_eq, mul_assoc]
    simp
  exact ⟨(z * w).re, (z * w).im, hα_eq⟩

private lemma gaussian_pow_im_odd_expansion (c d : ℤ) (h : ℕ) :
    ((⟨c, d⟩ : GaussianInt) ^ (2 * h + 1)).im =
      d * (-1 : ℤ) ^ h *
        ∑ k ∈ Finset.range (h + 1),
          (-1 : ℤ) ^ k * ((2 * h + 1).choose (2 * k) : ℤ) * c ^ (2 * k) * d ^ (2 * (h - k)) := by
  have hsplit : (⟨c, d⟩ : GaussianInt) = (c : GaussianInt) + (d : GaussianInt) * ⟨0, 1⟩ := by
    ext <;> simp
  rw [hsplit, add_pow, zsqrtd_im_sum]
  have hterm_odd : ∀ i ∈ Finset.range (2 * h + 2), i % 2 = 1 →
      ((c : GaussianInt) ^ i * ((d : GaussianInt) * ⟨0, 1⟩) ^ (2 * h + 1 - i) *
        ((2 * h + 1).choose i : GaussianInt)).im = 0 := by
    intro i hi hodd
    rw [Finset.mem_range] at hi
    obtain ⟨t, ht⟩ : ∃ t, 2 * h + 1 - i = 2 * t := ⟨(2 * h + 1 - i) / 2, by omega⟩
    rw [ht, mul_pow, gaussian_i_pow_even]
    simp only [← Int.cast_pow, zim_mul, zre_mul, zim_intCast, zim_natCast,
      zre_intCast, zre_natCast, mul_zero, zero_mul, add_zero]
  have hsum_even :
      ∑ i ∈ Finset.range (2 * h + 2),
        ((c : GaussianInt) ^ i * ((d : GaussianInt) * ⟨0, 1⟩) ^ (2 * h + 1 - i) *
          ((2 * h + 1).choose i : GaussianInt)).im =
      ∑ k ∈ Finset.range (h + 1),
        ((c : GaussianInt) ^ (2 * k) * ((d : GaussianInt) * ⟨0, 1⟩) ^ (2 * h + 1 - 2 * k) *
          ((2 * h + 1).choose (2 * k) : GaussianInt)).im := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * h + 2)) (fun i => i % 2 = 0)]
    have hzero : ∑ i ∈ (Finset.range (2 * h + 2)).filter (fun i => ¬ i % 2 = 0),
        ((c : GaussianInt) ^ i * ((d : GaussianInt) * ⟨0, 1⟩) ^ (2 * h + 1 - i) *
          ((2 * h + 1).choose i : GaussianInt)).im = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_filter] at hi
      exact hterm_odd i hi.1 (by omega)
    rw [hzero, add_zero]
    symm
    apply Finset.sum_nbij (fun k => 2 * k)
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro k1 _ k2 _ heq; dsimp only at heq; omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨i / 2, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro k _; rfl
  rw [hsum_even, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hsub : 2 * h + 1 - 2 * k = 2 * (h - k) + 1 := by omega
  rw [hsub, mul_pow, gaussian_i_pow_odd]
  have hsign : (-1 : ℤ) ^ (h - k) = (-1 : ℤ) ^ h * (-1 : ℤ) ^ k := by
    have hk_le : k ≤ h := by omega
    have h1 : (-1 : ℤ) ^ (h - k) * (-1 : ℤ) ^ k = (-1 : ℤ) ^ h := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    have h2 : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
      rw [← pow_add, Even.neg_one_pow ⟨k, rfl⟩]
    calc (-1 : ℤ) ^ (h - k) = (-1 : ℤ) ^ (h - k) * ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) := by rw [h2, mul_one]
      _ = ((-1 : ℤ) ^ (h - k) * (-1 : ℤ) ^ k) * (-1 : ℤ) ^ k := by ring
      _ = (-1 : ℤ) ^ h * (-1 : ℤ) ^ k := by rw [h1]
  simp only [← Int.cast_pow, zim_mul, zre_mul, zim_intCast, zim_natCast,
    zre_intCast, zre_natCast, mul_zero, zero_mul, add_zero, zero_add]
  rw [hsign, pow_succ]
  ring

private lemma choose_two_identity {m k : ℕ} (hk : 2 ≤ k) (hkm : 2 * k ≤ m) :
    k * (2 * k - 1) * m.choose (2 * k) = m.choose 2 * (m - 2).choose (2 * k - 2) := by
  have hfac_pos : 0 < (2 * k - 2).factorial * (m - 2 * k).factorial * 2 := by positivity
  apply Nat.eq_of_mul_eq_mul_right hfac_pos
  have h2k : (2 * k).factorial = 2 * k * (2 * k - 1) * (2 * k - 2).factorial := by
    have h1 : 2 * k * (2 * k - 1).factorial = (2 * k).factorial := Nat.mul_factorial_pred (by omega)
    have h2 : (2 * k - 1) * (2 * k - 2).factorial = (2 * k - 1).factorial := by
      simpa [show 2 * k - 1 - 1 = 2 * k - 2 by omega] using Nat.mul_factorial_pred (show 2 * k - 1 ≠ 0 by omega)
    rw [← h1, ← h2]; ring
  have hm_fac : m.factorial = m * (m - 1) * (m - 2).factorial := by
    have h1 : m * (m - 1).factorial = m.factorial := Nat.mul_factorial_pred (by omega)
    have h2 : (m - 1) * (m - 2).factorial = (m - 1).factorial := by
      simpa [show m - 1 - 1 = m - 2 by omega] using Nat.mul_factorial_pred (show m - 1 ≠ 0 by omega)
    rw [← h1, ← h2]; ring
  have hch1 := Nat.choose_mul_factorial_mul_factorial hkm
  have hch2 := Nat.choose_mul_factorial_mul_factorial (show 2 * k - 2 ≤ m - 2 by omega)
  have hsub : m - 2 - (2 * k - 2) = m - 2 * k := by omega
  rw [hsub] at hch2
  have hch_two : m.choose 2 * 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd
  calc
    k * (2 * k - 1) * m.choose (2 * k) * ((2 * k - 2).factorial * (m - 2 * k).factorial * 2)
      = m.choose (2 * k) * (2 * k * (2 * k - 1) * (2 * k - 2).factorial) * (m - 2 * k).factorial := by ring
    _ = m.choose (2 * k) * (2 * k).factorial * (m - 2 * k).factorial := by rw [← h2k]
    _ = m.factorial := hch1
    _ = (m * (m - 1)) * (m - 2).factorial := hm_fac
    _ = (m.choose 2 * 2) * ((m - 2).choose (2 * k - 2) * (2 * k - 2).factorial * (m - 2 * k).factorial) := by
        rw [hch_two, hch2]
    _ = m.choose 2 * (m - 2).choose (2 * k - 2) * ((2 * k - 2).factorial * (m - 2 * k).factorial * 2) := by ring

private lemma two_pow_dvd_choose_mul_pow {m k e c : ℕ}
    (hk : 2 ≤ k) (hkm : 2 * k ≤ m) (hc2 : 2 ∣ c)
    (he : 2 ^ e ∣ m.choose 2 * c ^ 2) :
    2 ^ (e + 1) ∣ m.choose (2 * k) * c ^ (2 * k) := by
  have hk0 : k ≠ 0 := by omega
  let r := padicValNat 2 k
  have hr_dvd : 2 ^ r ∣ k := pow_padicValNat_dvd
  obtain ⟨k0, hk0_eq⟩ := hr_dvd
  have hk0_odd : k0 % 2 = 1 := by
    by_contra hnot
    have h2k0 : 2 ∣ k0 := by omega
    obtain ⟨t, rfl⟩ := h2k0
    have hdiv : 2 ^ (r + 1) ∣ k := ⟨t, by rw [pow_succ]; linarith⟩
    have hle := (padicValNat_dvd_iff_le hk0).mp hdiv
    omega
  have hr_lt : r + 1 ≤ 2 * k - 2 := by
    have hle_k : 2 ^ r ≤ k := Nat.le_of_dvd (by omega) ⟨k0, hk0_eq⟩
    have hlt_pow : k < 2 ^ k := Nat.lt_two_pow_self
    have hr_lt_k : r < k := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (lt_of_le_of_lt hle_k hlt_pow)
    omega
  have hc_pow : 2 ^ (r + 1) ∣ c ^ (2 * k - 2) :=
    (Nat.pow_dvd_pow 2 hr_lt).trans (pow_dvd_pow_of_dvd hc2 (2 * k - 2))
  have hid := choose_two_identity hk hkm
  have hmul_id : k * (2 * k - 1) * (m.choose (2 * k) * c ^ (2 * k)) =
      (m.choose 2 * c ^ 2) * ((m - 2).choose (2 * k - 2) * c ^ (2 * k - 2)) := by
    have hc_split : c ^ (2 * k) = c ^ 2 * c ^ (2 * k - 2) := by
      rw [← pow_add, show 2 + (2 * k - 2) = 2 * k by omega]
    rw [hc_split]
    calc
      k * (2 * k - 1) * (m.choose (2 * k) * (c ^ 2 * c ^ (2 * k - 2)))
        = (k * (2 * k - 1) * m.choose (2 * k)) * (c ^ 2 * c ^ (2 * k - 2)) := by ring
      _ = (m.choose 2 * (m - 2).choose (2 * k - 2)) * (c ^ 2 * c ^ (2 * k - 2)) := by rw [hid]
      _ = (m.choose 2 * c ^ 2) * ((m - 2).choose (2 * k - 2) * c ^ (2 * k - 2)) := by ring
  have hdvd_rhs : 2 ^ (e + (r + 1)) ∣ (m.choose 2 * c ^ 2) * ((m - 2).choose (2 * k - 2) * c ^ (2 * k - 2)) := by
    rw [pow_add]
    exact mul_dvd_mul he (dvd_mul_of_dvd_right hc_pow _)
  rw [← hmul_id] at hdvd_rhs
  have hrew : k * (2 * k - 1) * (m.choose (2 * k) * c ^ (2 * k)) =
      2 ^ r * (k0 * (2 * k - 1) * (m.choose (2 * k) * c ^ (2 * k))) := by
    conv_lhs => rw [show k * (2 * k - 1) = (2 ^ r * k0) * (2 * k - 1) by rw [← hk0_eq]]
    ring
  have hpow_rew : 2 ^ (e + (r + 1)) = 2 ^ r * 2 ^ (e + 1) := by
    rw [← pow_add, show r + (e + 1) = e + (r + 1) by omega]
  rw [hrew, hpow_rew] at hdvd_rhs
  have hdvd_mid : 2 ^ (e + 1) ∣ k0 * (2 * k - 1) * (m.choose (2 * k) * c ^ (2 * k)) :=
    (mul_dvd_mul_iff_left (by positivity : 2 ^ r ≠ 0)).mp hdvd_rhs
  have hodd_prod : (k0 * (2 * k - 1)) % 2 = 1 := by
    rw [Nat.mul_mod, hk0_odd, show (2 * k - 1) % 2 = 1 by omega]
  have hcop : Nat.Coprime (2 ^ (e + 1)) (k0 * (2 * k - 1)) := by
    refine Nat.Coprime.pow_left (e + 1) ?_
    rw [Nat.prime_two.coprime_iff_not_dvd]
    omega
  exact hcop.dvd_of_dvd_mul_left hdvd_mid

/-- Lebesgue's Theorem (1850): `u^2 + 1 = a^m` has no solutions for even `u > 0`, odd `m ≥ 3`. -/
private lemma lebesgue_1850 {u a m : ℕ} (hu_pos : 0 < u) (hu_even : u % 2 = 0)
    (hm_ge : 3 ≤ m) (hm_odd : m % 2 = 1) (heq : u ^ 2 + 1 = a ^ m) : False := by
  obtain ⟨h, hm_eq⟩ : ∃ h, m = 2 * h + 1 := ⟨m / 2, by omega⟩
  have hh_pos : 1 ≤ h := by omega
  have hodd_a : a % 2 = 1 := by
    by_contra hnot
    have h2a : 2 ∣ a := by omega
    have h2pow : 2 ∣ a ^ m := dvd_pow h2a (by omega)
    rw [← heq] at h2pow
    have : (u ^ 2 + 1) % 2 = 1 := by rw [Nat.add_mod, Nat.pow_mod, hu_even]
    omega
  have heqZ : (u : ℤ) ^ 2 + 1 = (a : ℤ) ^ (2 * h + 1) := by
    rw [← hm_eq]; exact_mod_cast heq
  obtain ⟨c, d, hpow⟩ := gaussian_exists_pow_of_sq_add_one hodd_a heqZ
  have him := congrArg Zsqrtd.im hpow
  rw [gaussian_pow_im_odd_expansion] at him
  simp only at him
  have hd_dvd : d ∣ 1 := ⟨(-1 : ℤ) ^ h *
    ∑ k ∈ Finset.range (h + 1),
      (-1 : ℤ) ^ k * ((2 * h + 1).choose (2 * k) : ℤ) * c ^ (2 * k) * d ^ (2 * (h - k)),
    by linarith⟩
  have hd_pm : d = 1 ∨ d = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hd_dvd)
  have hd2 : d ^ 2 = 1 := by rcases hd_pm with rfl | rfl <;> norm_num
  have hnorm := congrArg Zsqrtd.norm hpow
  rw [znorm_pow] at hnorm
  have hnorm_eq : (c ^ 2 + d ^ 2) ^ (2 * h + 1) = (a : ℤ) ^ (2 * h + 1) := by
    have h1 : (⟨u, 1⟩ : GaussianInt).norm = (a : ℤ) ^ (2 * h + 1) := by
      simp [Zsqrtd.norm]; linarith
    have h2 : (⟨c, d⟩ : GaussianInt).norm = c ^ 2 + d ^ 2 := by
      simp [Zsqrtd.norm]; ring
    rw [h1, h2] at hnorm; exact hnorm.symm
  have hca : c ^ 2 + d ^ 2 = a := by
    have h1 : 0 ≤ c ^ 2 + d ^ 2 := by positivity
    have h2 : 0 ≤ (a : ℤ) := Nat.cast_nonneg a
    exact int_pow_left_inj (by omega : 2 * h + 1 ≠ 0) h1 h2 hnorm_eq
  have hc_even : 2 ∣ c := by
    have hsq_ev : 2 ∣ c ^ 2 := by
      have : c ^ 2 = (a : ℤ) - 1 := by linarith
      omega
    exact Int.prime_two.dvd_of_dvd_pow hsq_ev
  have hc_ne0 : c ≠ 0 := by
    intro hc0
    subst hc0
    have hre := congrArg Zsqrtd.re hpow
    have h0d : (⟨0, d⟩ : GaussianInt) = (d : GaussianInt) * ⟨0, 1⟩ := by ext <;> simp
    rw [h0d, mul_pow, gaussian_i_pow_odd] at hre
    simp only [← Int.cast_pow, zre_mul, zre_intCast, zim_intCast,
      mul_zero, zero_mul] at hre
    omega
  have hsum_simp :
      ∑ k ∈ Finset.range (h + 1),
        (-1 : ℤ) ^ k * ((2 * h + 1).choose (2 * k) : ℤ) * c ^ (2 * k) * d ^ (2 * (h - k)) =
      ∑ k ∈ Finset.range (h + 1),
        (-1 : ℤ) ^ k * ((2 * h + 1).choose (2 * k) : ℤ) * c ^ (2 * k) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_mul d 2 (h - k), hd2, one_pow, mul_one]
  rw [hsum_simp] at him
  have hsum_split :
      ∑ k ∈ Finset.range (h + 1),
        (-1 : ℤ) ^ k * ((2 * h + 1).choose (2 * k) : ℤ) * c ^ (2 * k) =
      1 + ∑ k ∈ Finset.Ico 1 (h + 1),
        (-1 : ℤ) ^ k * ((2 * h + 1).choose (2 * k) : ℤ) * c ^ (2 * k) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < h + 1)]
    simp
  rw [hsum_split] at him
  have h4_dvd_tail : (4 : ℤ) ∣ ∑ k ∈ Finset.Ico 1 (h + 1),
      (-1 : ℤ) ^ k * ((2 * h + 1).choose (2 * k) : ℤ) * c ^ (2 * k) := by
    apply Finset.dvd_sum
    intro k hk
    rw [Finset.mem_Ico] at hk
    have h4c : (4 : ℤ) ∣ c ^ (2 * k) := by
      obtain ⟨c0, rfl⟩ := hc_even
      rw [mul_pow, show (2 : ℤ) ^ (2 * k) = 4 * 2 ^ (2 * k - 2) by
        rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (2 * k - 2) = 2 * k by omega]]
      exact ⟨2 ^ (2 * k - 2) * c0 ^ (2 * k), by ring⟩
    exact dvd_mul_of_dvd_right h4c _
  have hsign_eq : d * (-1 : ℤ) ^ h = 1 := by
    obtain ⟨t, ht⟩ := h4_dvd_tail
    rw [ht] at him
    have hs : d * (-1 : ℤ) ^ h = 1 ∨ d * (-1 : ℤ) ^ h = -1 := by
      rcases hd_pm with rfl | rfl <;> rcases neg_one_pow_eq_or ℤ h with h1 | h1 <;> rw [h1] <;> simp
    rcases hs with h1 | h1
    · exact h1
    · rw [h1] at him; omega
  rw [hsign_eq, one_mul] at him
  have htail_zero : ∑ k ∈ Finset.Ico 1 (h + 1),
      (-1 : ℤ) ^ k * ((2 * h + 1).choose (2 * k) : ℤ) * c ^ (2 * k) = 0 := by linarith
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < h + 1)] at htail_zero
  have hT1_eq : (((2 * h + 1).choose 2 : ℤ) * c ^ 2) =
      ∑ k ∈ Finset.Ico 2 (h + 1),
        (-1 : ℤ) ^ k * ((2 * h + 1).choose (2 * k) : ℤ) * c ^ (2 * k) := by
    simp only [pow_one, mul_one, neg_one_mul] at htail_zero
    linarith
  have hc_abs_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc_ne0
  have hc_abs_even : 2 ∣ c.natAbs := by
    obtain ⟨c0, rfl⟩ := hc_even
    exact ⟨c0.natAbs, by simp [Int.natAbs_mul]⟩
  have hch_pos : 0 < (2 * h + 1).choose 2 := Nat.choose_pos (by omega)
  let T1 : ℕ := (2 * h + 1).choose 2 * c.natAbs ^ 2
  have hT1_pos : 0 < T1 := Nat.mul_pos hch_pos (pow_pos hc_abs_pos 2)
  let e : ℕ := padicValNat 2 T1
  have he_dvd : 2 ^ e ∣ T1 := pow_padicValNat_dvd
  have he_not : ¬ 2 ^ (e + 1) ∣ T1 := by
    intro hdiv
    have hle := (padicValNat_dvd_iff_le (by omega : T1 ≠ 0)).mp hdiv
    omega
  have hdvd_rhs : ((2 ^ (e + 1) : ℕ) : ℤ) ∣
      ∑ k ∈ Finset.Ico 2 (h + 1),
        (-1 : ℤ) ^ k * ((2 * h + 1).choose (2 * k) : ℤ) * c ^ (2 * k) := by
    apply Finset.dvd_sum
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hnat : 2 ^ (e + 1) ∣ (2 * h + 1).choose (2 * k) * c.natAbs ^ (2 * k) :=
      two_pow_dvd_choose_mul_pow hk.1 (by omega) hc_abs_even he_dvd
    have hint : ((2 ^ (e + 1) : ℕ) : ℤ) ∣
        (((2 * h + 1).choose (2 * k) : ℤ) * (c.natAbs : ℤ) ^ (2 * k)) := by
      exact_mod_cast hnat
    have hceq : (c.natAbs : ℤ) ^ (2 * k) = c ^ (2 * k) := by
      rw [pow_mul (c.natAbs : ℤ) 2 k, pow_mul c 2 k, Int.natAbs_sq]
    rw [hceq] at hint
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right hint _
  rw [← hT1_eq] at hdvd_rhs
  have hT1Z : (((2 * h + 1).choose 2 : ℤ) * c ^ 2) = (T1 : ℤ) := by
    dsimp only [T1]; push_cast; rw [sq_abs]
  rw [hT1Z] at hdvd_rhs
  exact he_not (Int.natCast_dvd_natCast.mp hdvd_rhs)

private lemma quartic_impossible {x y m : ℕ} (hx : 1 < x) (_hy : 1 < y) (hm : 1 < m)
    (hxn : x.Coprime 4) (hnm : Nat.Coprime 4 m) (heq : x ^ 4 + 4 = y ^ m) : False := by
  have hx_odd : x % 2 = 1 := by
    have : ¬ 2 ∣ x := fun h2 => absurd (Nat.dvd_gcd h2 (by decide : 2 ∣ 4))
      (by rw [hxn.gcd_eq_one]; decide)
    omega
  have hm_odd : m % 2 = 1 := by
    have : ¬ 2 ∣ m := fun h2 => absurd (Nat.dvd_gcd (by decide : 2 ∣ 4) h2)
      (by rw [hnm.gcd_eq_one]; decide)
    omega
  have hx3 : 3 ≤ x := by omega
  have hm3 : 3 ≤ m := by omega
  let A := (x - 1) ^ 2 + 1
  let B := (x + 1) ^ 2 + 1
  have hAB_mul : A * B = y ^ m := by
    rw [← heq]
    dsimp only [A, B]
    zify [show 1 ≤ x by omega]
    ring
  have hAB_cop : A.Coprime B := by
    refine Nat.coprime_of_dvd fun p hp hpA hpB => ?_
    have hp_odd : p ≠ 2 := by
      rintro rfl
      have hA_odd : A % 2 = 1 := by
        dsimp only [A]
        have : (x - 1) % 2 = 0 := by omega
        rw [Nat.add_mod, Nat.pow_mod, this]
      omega
    have hBA : B = A + 4 * x := by
      dsimp only [A, B]; zify [show 1 ≤ x by omega]; ring
    have hp4x : p ∣ 4 * x := (Nat.dvd_add_right hpA).mp (hBA ▸ hpB)
    have hpx : p ∣ x := by
      rcases hp.dvd_mul.mp hp4x with hp4 | hpx
      · have hle : p ≤ 4 := Nat.le_of_dvd (by omega) hp4
        have hp2 : 2 ≤ p := hp.two_le
        have h34 : p = 3 ∨ p = 4 := by omega
        rcases h34 with rfl | rfl
        · norm_num at hp4
        · norm_num at hp
      · exact hpx
    have hp_prod : p ∣ x ^ 4 + 4 := by
      rw [heq, ← hAB_mul]; exact dvd_mul_of_dvd_left hpA B
    have hp4 : p ∣ 4 := (Nat.dvd_add_right (dvd_pow hpx (by omega))).mp hp_prod
    exact hp.not_dvd_one (hxn.gcd_eq_one ▸ Nat.dvd_gcd hpx hp4)
  obtain ⟨a, ha⟩ := nat_eq_pow_of_mul_eq_pow (by positivity : 0 < A) (by positivity : 0 < B) hAB_cop hAB_mul
  exact lebesgue_1850 (u := x - 1) (a := a) (m := m) (by omega) (by omega) hm3 hm_odd ha

/- ### Part 2: Euclidean Domain `ℤ[√-2]` and Quadratic Case `n = 2` -/

private lemma z2_norm_eq (z : Zsqrtd (-2)) : z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  simp only [Zsqrtd.norm]; ring

private lemma z2_norm_nonneg (z : Zsqrtd (-2)) : 0 ≤ z.norm := by
  rw [z2_norm_eq]; positivity

private lemma z2_norm_eq_zero {z : Zsqrtd (-2)} : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [z2_norm_eq] at h
    have hre : z.re = 0 := by nlinarith
    have him : z.im = 0 := by nlinarith
    exact Zsqrtd.ext hre him
  · rintro rfl; simp [Zsqrtd.norm]

private lemma z2_norm_pos {z : Zsqrtd (-2)} : 0 < z.norm ↔ z ≠ 0 := by
  constructor
  · intro h h0; subst h0; simp [Zsqrtd.norm] at h
  · intro hne
    have hnn := z2_norm_nonneg z
    have hne0 : z.norm ≠ 0 := fun h0 => hne (z2_norm_eq_zero.mp h0)
    omega

private def z2Div (x y : Zsqrtd (-2)) : Zsqrtd (-2) :=
  let z := x * star y
  let n : ℚ := (y.norm : ℚ)
  ⟨round ((z.re : ℚ) / n), round ((z.im : ℚ) / n)⟩

private def z2Mod (x y : Zsqrtd (-2)) : Zsqrtd (-2) :=
  x - y * z2Div x y

private lemma z2_abs_sub_round_mul {a n : ℤ} (hn : 0 < n) :
    (2 * (a - round ((a : ℚ) / (n : ℚ)) * n)) ^ 2 ≤ n ^ 2 := by
  have hnQ : (0 : ℚ) < (n : ℚ) := Int.cast_pos.mpr hn
  have hr : |(a : ℚ) / (n : ℚ) - (round ((a : ℚ) / (n : ℚ)) : ℚ)| ≤ 1 / 2 :=
    abs_sub_round ((a : ℚ) / (n : ℚ))
  have hmul : |((a : ℚ) / (n : ℚ) - (round ((a : ℚ) / (n : ℚ)) : ℚ)) * (2 * (n : ℚ))| ≤
      (1 / 2) * (2 * (n : ℚ)) := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℚ) < 2 * (n : ℚ))]
    exact mul_le_mul_of_nonneg_right hr (by linarith)
  have hrew : ((a : ℚ) / (n : ℚ) - (round ((a : ℚ) / (n : ℚ)) : ℚ)) * (2 * (n : ℚ)) =
      2 * ((a : ℚ) - (round ((a : ℚ) / (n : ℚ)) : ℚ) * (n : ℚ)) := by
    field_simp [ne_of_gt hnQ]
  rw [hrew] at hmul
  have hsqQ : (2 * ((a : ℚ) - (round ((a : ℚ) / (n : ℚ)) : ℚ) * (n : ℚ))) ^ 2 ≤ (n : ℚ) ^ 2 := by
    have h1 : |2 * ((a : ℚ) - (round ((a : ℚ) / (n : ℚ)) : ℚ) * (n : ℚ))| ≤ (n : ℚ) := by linarith
    nlinarith [abs_le.mp h1]
  exact_mod_cast hsqQ

private lemma z2_norm_mod_lt (x : Zsqrtd (-2)) {y : Zsqrtd (-2)} (hy : y ≠ 0) :
    (z2Mod x y).norm < y.norm := by
  have hn : 0 < y.norm := z2_norm_pos.mpr hy
  let z := x * star y
  let q := z2Div x y
  let r := z2Mod x y
  have hprod : r * star y = ⟨z.re - q.re * y.norm, z.im - q.im * y.norm⟩ := by
    have hyy : y * star y = ⟨y.norm, 0⟩ := by
      ext
      · simp [Zsqrtd.norm]
      · simp; ring
    have h1 : r * star y = z - (y * star y) * q := by
      dsimp only [r, z2Mod, z]; ring
    rw [h1, hyy]
    ext <;> simp <;> ring
  have hnorm_prod : r.norm * y.norm = (z.re - q.re * y.norm) ^ 2 + 2 * (z.im - q.im * y.norm) ^ 2 := by
    have hsn : (star y).norm = y.norm := by simp [Zsqrtd.norm]
    calc
      r.norm * y.norm = r.norm * (star y).norm := by rw [hsn]
      _ = (r * star y).norm := (Zsqrtd.norm_mul r (star y)).symm
      _ = (z.re - q.re * y.norm) ^ 2 + 2 * (z.im - q.im * y.norm) ^ 2 := by
          rw [hprod, z2_norm_eq]
  have hre := z2_abs_sub_round_mul (a := z.re) hn
  have him := z2_abs_sub_round_mul (a := z.im) hn
  have h4 : 4 * (r.norm * y.norm) ≤ 3 * y.norm ^ 2 := by
    have hqre : q.re = round ((z.re : ℚ) / (y.norm : ℚ)) := rfl
    have hqim : q.im = round ((z.im : ℚ) / (y.norm : ℚ)) := rfl
    rw [← hqre] at hre
    rw [← hqim] at him
    linarith [hnorm_prod, hre, him]
  nlinarith

private lemma z2_natAbs_norm_mod_lt (x : Zsqrtd (-2)) {y : Zsqrtd (-2)} (hy : y ≠ 0) :
    (z2Mod x y).norm.natAbs < y.norm.natAbs := by
  have hlt := z2_norm_mod_lt x hy
  have hnn1 := z2_norm_nonneg (z2Mod x y)
  have hnn2 := z2_norm_nonneg y
  omega

private lemma z2_norm_le_mul_left (a : Zsqrtd (-2)) {b : Zsqrtd (-2)} (hb : b ≠ 0) :
    a.norm.natAbs ≤ (a * b).norm.natAbs := by
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]
  have hbpos : 0 < b.norm := z2_norm_pos.mpr hb
  have hb1 : 1 ≤ b.norm.natAbs := by omega
  exact Nat.le_mul_of_pos_right _ (by omega)

private local instance instNontrivialZ2 : Nontrivial (Zsqrtd (-2)) :=
  ⟨⟨0, 1, by decide⟩⟩

private noncomputable local instance instEuclideanDomainZ2 : EuclideanDomain (Zsqrtd (-2)) :=
  { (inferInstance : CommRing (Zsqrtd (-2))),
    instNontrivialZ2 with
    quotient := z2Div
    remainder := z2Mod
    quotient_zero := fun a => by
      dsimp only [z2Div]
      simp [Zsqrtd.norm]
      rfl
    quotient_mul_add_remainder_eq := fun a b => by
      dsimp only [z2Mod]; ring
    r := fun a b => a.norm.natAbs < b.norm.natAbs
    r_wellFounded := (measure (fun z : Zsqrtd (-2) => z.norm.natAbs)).wf
    remainder_lt := z2_natAbs_norm_mod_lt
    mul_left_not_lt := fun a _ hb => not_lt_of_ge (z2_norm_le_mul_left a hb) }

private lemma z2_unit_cases (u : (Zsqrtd (-2))ˣ) :
    (u : Zsqrtd (-2)) = 1 ∨ (u : Zsqrtd (-2)) = -1 := by
  have hn : (u : Zsqrtd (-2)).norm = 1 := by
    have hmul : (u : Zsqrtd (-2)).norm * ((u⁻¹ : (Zsqrtd (-2))ˣ) : Zsqrtd (-2)).norm = 1 := by
      rw [← Zsqrtd.norm_mul, Units.mul_inv]; simp [Zsqrtd.norm]
    have hnn1 := z2_norm_nonneg (u : Zsqrtd (-2))
    have hnn2 := z2_norm_nonneg ((u⁻¹ : (Zsqrtd (-2))ˣ) : Zsqrtd (-2))
    have hpos2 : 1 ≤ ((u⁻¹ : (Zsqrtd (-2))ˣ) : Zsqrtd (-2)).norm := by
      by_contra hlt; have : ((u⁻¹ : (Zsqrtd (-2))ˣ) : Zsqrtd (-2)).norm = 0 := by omega
      rw [this, mul_zero] at hmul; norm_num at hmul
    nlinarith
  rw [z2_norm_eq] at hn
  have him : (u : Zsqrtd (-2)).im = 0 := by nlinarith
  have hre2 : (u : Zsqrtd (-2)).re ^ 2 = 1 := by nlinarith
  have hre : (u : Zsqrtd (-2)).re = 1 ∨ (u : Zsqrtd (-2)).re = -1 := sq_eq_one_iff.mp hre2
  rcases hre with h1 | h1
  · left; exact Zsqrtd.ext h1 him
  · right; exact Zsqrtd.ext h1 him

private lemma z2_sq_pow_even (j : ℕ) :
    (⟨0, 1⟩ : Zsqrtd (-2)) ^ (2 * j) = ⟨(-2 : ℤ) ^ j, 0⟩ := by
  induction j with
  | zero => ext <;> simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, ih]
    ext <;> simp [pow_succ]

private lemma z2_sq_pow_odd (j : ℕ) :
    (⟨0, 1⟩ : Zsqrtd (-2)) ^ (2 * j + 1) = ⟨0, (-2 : ℤ) ^ j⟩ := by
  rw [pow_succ, z2_sq_pow_even]
  ext <;> simp

private lemma z2_exists_pow_of_sq_add_two {x Y p : ℕ} (hp_odd : p % 2 = 1)
    (hodd_Y : Y % 2 = 1) (heq : x ^ 2 + 2 = Y ^ p) :
    ∃ u v : ℤ, (⟨(x : ℤ), 1⟩ : Zsqrtd (-2)) = (⟨u, v⟩ : Zsqrtd (-2)) ^ p := by
  let α : Zsqrtd (-2) := ⟨(x : ℤ), 1⟩
  let β : Zsqrtd (-2) := ⟨(x : ℤ), -1⟩
  have hα0 : Associates.mk α ≠ 0 := by
    rw [Associates.mk_ne_zero]
    intro h0; have := congrArg Zsqrtd.im h0; norm_num [α] at this
  have hβ0 : Associates.mk β ≠ 0 := by
    rw [Associates.mk_ne_zero]
    intro h0; have := congrArg Zsqrtd.im h0; norm_num [β] at this
  have hmul : Associates.mk α * Associates.mk β = (Associates.mk (Y : Zsqrtd (-2))) ^ p := by
    rw [Associates.mk_mul_mk, ← Associates.mk_pow]
    congr 1
    have heqZ : (x : ℤ) ^ 2 + 2 = (Y : ℤ) ^ p := by exact_mod_cast heq
    ext
    · simp only [α, β, zre_mul, ← Nat.cast_pow, zre_natCast]
      push_cast; linarith
    · simp only [α, β, zim_mul, ← Nat.cast_pow, zim_natCast]
      ring
  have hcop : ∀ d : Associates (Zsqrtd (-2)), d ∣ Associates.mk α → d ∣ Associates.mk β → ¬Prime d := by
    intro d hdα hdβ hdprime
    obtain ⟨q, rfl⟩ := Associates.mk_surjective d
    rw [Associates.mk_dvd_mk] at hdα hdβ
    have hqprime : Prime q := Associates.prime_mk.mp hdprime
    have hqdiff : q ∣ α - β := dvd_sub hdα hdβ
    have hdiff : α - β = ⟨0, 2⟩ := by ext <;> simp [α, β]
    rw [hdiff] at hqdiff
    have hnorm8 : q.norm ∣ 8 := by
      obtain ⟨k, hk⟩ := hqdiff
      refine ⟨k.norm, ?_⟩
      have := congrArg Zsqrtd.norm hk
      rw [Zsqrtd.norm_mul] at this
      simpa [Zsqrtd.norm] using this
    have hnormY : q.norm ∣ (Y : ℤ) ^ p := by
      obtain ⟨k, hk⟩ := hdα
      refine ⟨k.norm, ?_⟩
      have := congrArg Zsqrtd.norm hk
      rw [Zsqrtd.norm_mul] at this
      have heqZ : (x : ℤ) ^ 2 + 2 = (Y : ℤ) ^ p := by exact_mod_cast heq
      have hαn : α.norm = (Y : ℤ) ^ p := by simp [α, Zsqrtd.norm]; linarith
      linarith
    have hqn_nn : 0 ≤ q.norm := z2_norm_nonneg q
    have hqn_nat8 : q.norm.natAbs ∣ 8 := Int.natAbs_dvd_natAbs.mpr hnorm8
    have hqn_natY : q.norm.natAbs ∣ Y ^ p := by
      have := Int.natAbs_dvd_natAbs.mpr hnormY
      simpa [Int.natAbs_pow] using this
    have hodd_pow : Y ^ p % 2 = 1 := by
      rw [Nat.pow_mod, hodd_Y, one_pow]; rfl
    have hqn_odd : q.norm.natAbs % 2 = 1 := by
      by_contra hnot
      have h2q : 2 ∣ q.norm.natAbs := by omega
      have h2p : 2 ∣ Y ^ p := h2q.trans hqn_natY
      omega
    have hqn_le8 : q.norm.natAbs ≤ 8 := Nat.le_of_dvd (by omega) hqn_nat8
    have hqn1 : q.norm.natAbs = 1 := by
      have hcases : q.norm.natAbs = 1 ∨ q.norm.natAbs = 3 ∨ q.norm.natAbs = 5 ∨ q.norm.natAbs = 7 := by
        omega
      rcases hcases with h1 | h3 | h5 | h7
      · exact h1
      · rw [h3] at hqn_nat8; norm_num at hqn_nat8
      · rw [h5] at hqn_nat8; norm_num at hqn_nat8
      · rw [h7] at hqn_nat8; norm_num at hqn_nat8
    exact hqprime.not_isUnit (Zsqrtd.norm_eq_one_iff.mp hqn1)
  obtain ⟨d, hd⟩ := Associates.eq_pow_of_mul_eq_pow hα0 hβ0 hcop hmul
  obtain ⟨z, rfl⟩ := Associates.mk_surjective d
  rw [← Associates.mk_pow, Associates.mk_eq_mk_iff_associated] at hd
  obtain ⟨u_unit, hu_eq⟩ := hd
  have hp_odd' : Odd p := Nat.odd_iff.mpr hp_odd
  rcases z2_unit_cases u_unit with hu1 | hu1
  · rw [hu1, mul_one] at hu_eq
    exact ⟨z.re, z.im, hu_eq⟩
  · rw [hu1, mul_neg_one] at hu_eq
    have hα_eq : α = (-z) ^ p := by
      rw [Odd.neg_pow hp_odd', ← hu_eq, neg_neg]
    exact ⟨(-z).re, (-z).im, hα_eq⟩

private lemma z2_pow_im_odd_expansion (u v : ℤ) (h : ℕ) :
    ((⟨u, v⟩ : Zsqrtd (-2)) ^ (2 * h + 1)).im =
      v * ∑ j ∈ Finset.range (h + 1),
        (-2 : ℤ) ^ j * ((2 * h + 1).choose (2 * j + 1) : ℤ) * u ^ (2 * (h - j)) * v ^ (2 * j) := by
  have hsplit : (⟨u, v⟩ : Zsqrtd (-2)) = (v : Zsqrtd (-2)) * ⟨0, 1⟩ + (u : Zsqrtd (-2)) := by
    ext <;> simp
  rw [hsplit, add_pow, zsqrtd_im_sum]
  have hterm_even : ∀ i ∈ Finset.range (2 * h + 2), i % 2 = 0 →
      (((v : Zsqrtd (-2)) * ⟨0, 1⟩) ^ i * (u : Zsqrtd (-2)) ^ (2 * h + 1 - i) *
        ((2 * h + 1).choose i : Zsqrtd (-2))).im = 0 := by
    intro i hi hev
    rw [Finset.mem_range] at hi
    obtain ⟨j, hj⟩ : ∃ j, i = 2 * j := ⟨i / 2, by omega⟩
    rw [hj, mul_pow, z2_sq_pow_even]
    simp only [← Int.cast_pow, zim_mul, zre_mul, zim_intCast, zim_natCast,
      zre_intCast, zre_natCast, mul_zero, zero_mul, add_zero]
  have hsum_odd :
      ∑ i ∈ Finset.range (2 * h + 2),
        (((v : Zsqrtd (-2)) * ⟨0, 1⟩) ^ i * (u : Zsqrtd (-2)) ^ (2 * h + 1 - i) *
          ((2 * h + 1).choose i : Zsqrtd (-2))).im =
      ∑ j ∈ Finset.range (h + 1),
        (((v : Zsqrtd (-2)) * ⟨0, 1⟩) ^ (2 * j + 1) * (u : Zsqrtd (-2)) ^ (2 * h + 1 - (2 * j + 1)) *
          ((2 * h + 1).choose (2 * j + 1) : Zsqrtd (-2))).im := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * h + 2)) (fun i => i % 2 = 1)]
    have hzero : ∑ i ∈ (Finset.range (2 * h + 2)).filter (fun i => ¬ i % 2 = 1),
        (((v : Zsqrtd (-2)) * ⟨0, 1⟩) ^ i * (u : Zsqrtd (-2)) ^ (2 * h + 1 - i) *
          ((2 * h + 1).choose i : Zsqrtd (-2))).im = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_filter] at hi
      exact hterm_even i hi.1 (by omega)
    rw [hzero, add_zero]
    symm
    apply Finset.sum_nbij (fun j => 2 * j + 1)
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    · intro j1 _ j2 _ heq; dsimp only at heq; omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨i / 2, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    · intro j _; rfl
  rw [hsum_odd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hsub : 2 * h + 1 - (2 * j + 1) = 2 * (h - j) := by omega
  rw [hsub, mul_pow, z2_sq_pow_odd]
  simp only [← Int.cast_pow, zim_mul, zre_mul, zim_intCast, zim_natCast,
    zre_intCast, zre_natCast, mul_zero, zero_mul, add_zero, zero_add]
  rw [pow_succ]
  ring

private lemma choose_three_mod4 {p : ℕ} (hp : 3 ≤ p) :
    6 * p.choose 3 = p * (p - 1) * (p - 2) := by
  have h := Nat.choose_mul_factorial_mul_factorial hp
  have hp_fac : p.factorial = p * (p - 1) * (p - 2) * (p - 3).factorial := by
    have h1 : p * (p - 1).factorial = p.factorial := Nat.mul_factorial_pred (by omega)
    have h2 : (p - 1) * (p - 2).factorial = (p - 1).factorial := by
      simpa [show p - 1 - 1 = p - 2 by omega] using Nat.mul_factorial_pred (show p - 1 ≠ 0 by omega)
    have h3 : (p - 2) * (p - 3).factorial = (p - 2).factorial := by
      simpa [show p - 2 - 1 = p - 3 by omega] using Nat.mul_factorial_pred (show p - 2 ≠ 0 by omega)
    rw [← h1, ← h2, ← h3]; ring
  rw [hp_fac] at h
  have h3f : Nat.factorial 3 = 6 := by decide
  rw [h3f] at h
  have hpos : 0 < (p - 3).factorial := Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_right hpos
  linarith

private lemma choose_five_mod2 {p : ℕ} (hp : 5 ≤ p) :
    120 * p.choose 5 = p * (p - 1) * (p - 2) * (p - 3) * (p - 4) := by
  have h := Nat.choose_mul_factorial_mul_factorial hp
  have hp_fac : p.factorial = p * (p - 1) * (p - 2) * (p - 3) * (p - 4) * (p - 5).factorial := by
    have h1 : p * (p - 1).factorial = p.factorial := Nat.mul_factorial_pred (by omega)
    have h2 : (p - 1) * (p - 2).factorial = (p - 1).factorial := by
      simpa [show p - 1 - 1 = p - 2 by omega] using Nat.mul_factorial_pred (show p - 1 ≠ 0 by omega)
    have h3 : (p - 2) * (p - 3).factorial = (p - 2).factorial := by
      simpa [show p - 2 - 1 = p - 3 by omega] using Nat.mul_factorial_pred (show p - 2 ≠ 0 by omega)
    have h4 : (p - 3) * (p - 4).factorial = (p - 3).factorial := by
      simpa [show p - 3 - 1 = p - 4 by omega] using Nat.mul_factorial_pred (show p - 3 ≠ 0 by omega)
    have h5 : (p - 4) * (p - 5).factorial = (p - 4).factorial := by
      simpa [show p - 4 - 1 = p - 5 by omega] using Nat.mul_factorial_pred (show p - 4 ≠ 0 by omega)
    rw [← h1, ← h2, ← h3, ← h4, ← h5]; ring
  rw [hp_fac] at h
  have h5f : Nat.factorial 5 = 120 := by decide
  rw [h5f] at h
  have hpos : 0 < (p - 5).factorial := Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_right hpos
  linarith

private lemma sq_mod8_of_odd {u : ℤ} (hu : u % 2 = 1) : u ^ 2 % 8 = 1 := by
  have h : u % 8 = 1 ∨ u % 8 = 3 ∨ u % 8 = 5 ∨ u % 8 = 7 := by omega
  have hpow : u ^ 2 % 8 = (u % 8) * (u % 8) % 8 := by
    rw [sq, Int.mul_emod]
  rw [hpow]
  rcases h with h1 | h1 | h1 | h1 <;> rw [h1] <;> norm_num

private lemma even_pow_mod8_of_odd {u : ℤ} (hu : u % 2 = 1) (k : ℕ) :
    u ^ (2 * k) % 8 = 1 := by
  rw [pow_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Int.mul_emod, ih, sq_mod8_of_odd hu]
    norm_num

private def mulZMod (M : ℕ) (a b : ZMod M × ZMod M) : ZMod M × ZMod M :=
  (a.1 * b.1 - 2 * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private lemma mulZMod_spec (M : ℕ) (a b : Zsqrtd (-2)) :
    mulZMod M ((a.re : ZMod M), (a.im : ZMod M)) ((b.re : ZMod M), (b.im : ZMod M)) =
      (((a * b).re : ZMod M), ((a * b).im : ZMod M)) := by
  simp only [mulZMod, zre_mul, zim_mul]
  ext <;> push_cast <;> ring

private def powZMod (M : ℕ) (a : ZMod M × ZMod M) : ℕ → ZMod M × ZMod M
  | 0 => (1, 0)
  | n + 1 => mulZMod M (powZMod M a n) a

private lemma powZMod_spec (M : ℕ) (z : Zsqrtd (-2)) (n : ℕ) :
    powZMod M ((z.re : ZMod M), (z.im : ZMod M)) n =
      (((z ^ n).re : ZMod M), ((z ^ n).im : ZMod M)) := by
  induction n with
  | zero => simp [powZMod]
  | succ n ih =>
    simp only [powZMod, ih, pow_succ]
    exact mulZMod_spec M (z ^ n) z

private def powZMod19 (M : ℕ) (a : ZMod M × ZMod M) : ZMod M × ZMod M :=
  let a2 := mulZMod M a a
  let a4 := mulZMod M a2 a2
  let a8 := mulZMod M a4 a4
  let a16 := mulZMod M a8 a8
  mulZMod M (mulZMod M a16 a2) a

private lemma powZMod19_spec (M : ℕ) (z : Zsqrtd (-2)) :
    powZMod19 M ((z.re : ZMod M), (z.im : ZMod M)) =
      (((z ^ 19).re : ZMod M), ((z ^ 19).im : ZMod M)) := by
  dsimp only [powZMod19]
  simp only [mulZMod_spec]
  have h19 : ((z * z) * (z * z) * ((z * z) * (z * z))) *
      ((z * z) * (z * z) * ((z * z) * (z * z))) * (z * z) * z = z ^ 19 := by ring
  rw [h19]

private lemma zmod_obstr_11 : ∀ u : ZMod 55, (powZMod 55 (u, 1) 11).2 ≠ 1 := by decide
private lemma zmod_obstr_17 : ∀ u : ZMod 32, u.val % 2 = 1 → (powZMod 32 (u, 1) 17).2 ≠ 1 := by decide
private lemma zmod_obstr_19_aux :
    ∀ a : Fin 11, ∀ b : Fin 19, (powZMod19 209 (((19 * a.1 + b.1 : ℕ) : ZMod 209), 1)).2 ≠ 1 := by
  decide
private lemma zmod_obstr_19 (u : ZMod 209) : (powZMod19 209 (u, 1)).2 ≠ 1 := by
  let a : Fin 11 := ⟨u.val / 19, by have := u.val_lt; omega⟩
  let b : Fin 19 := ⟨u.val % 19, Nat.mod_lt _ (by omega)⟩
  have hu : ((19 * a.1 + b.1 : ℕ) : ZMod 209) = u := by
    have h1 : 19 * a.1 + b.1 = u.val := Nat.div_add_mod u.val 19
    rw [h1, ZMod.natCast_zmod_val]
  rw [← hu]
  exact zmod_obstr_19_aux a b

private lemma quadratic_mod8_five {h : ℕ} {u : ℤ} (hu_odd : u % 2 = 1)
    (hmod : (2 * h + 1) % 8 = 5)
    (him : (1 : ℤ) = ∑ j ∈ Finset.range (h + 1),
      (-2 : ℤ) ^ j * ((2 * h + 1).choose (2 * j + 1) : ℤ) * u ^ (2 * (h - j))) : False := by
  have hh2 : 2 ≤ h := by omega
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < h + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < h + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < h + 1)] at him
  have htail8 : (8 : ℤ) ∣ ∑ j ∈ Finset.Ico 3 (h + 1),
      (-2 : ℤ) ^ j * ((2 * h + 1).choose (2 * j + 1) : ℤ) * u ^ (2 * (h - j)) := by
    apply Finset.dvd_sum
    intro j hj
    rw [Finset.mem_Ico] at hj
    have h8 : (8 : ℤ) ∣ (-2 : ℤ) ^ j := by
      rw [show j = 3 + (j - 3) by omega, pow_add]
      exact ⟨-((-2 : ℤ) ^ (j - 3)), by ring⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h8 _) _
  obtain ⟨t, ht⟩ := htail8
  rw [ht] at him
  have hu0 := even_pow_mod8_of_odd hu_odd (h - 0)
  have hu1 := even_pow_mod8_of_odd hu_odd (h - 1)
  have hu2 := even_pow_mod8_of_odd hu_odd (h - 2)
  have hc3 := choose_three_mod4 (p := 2 * h + 1) (by omega)
  have hc5 := choose_five_mod2 (p := 2 * h + 1) (by omega)
  obtain ⟨q, hq⟩ : ∃ q, h = 4 * q + 2 := ⟨h / 4, by omega⟩
  have hc3_m4 : (2 * h + 1).choose 3 % 4 = 2 := by
    have h1 : 6 * (2 * h + 1).choose 3 = (8 * q + 5) * (8 * q + 4) * (8 * q + 3) := by
      rw [hc3, show 2 * h + 1 = 8 * q + 5 by omega,
        show 8 * q + 5 - 1 = 8 * q + 4 by omega, show 8 * q + 5 - 2 = 8 * q + 3 by omega]
    have h2 : ((8 * q + 5) * (8 * q + 4) * (8 * q + 3)) % 8 = 4 := by
      have : (8 * q + 5) * (8 * q + 4) * (8 * q + 3) =
          8 * (64 * q ^ 3 + 96 * q ^ 2 + 47 * q + 7) + 4 := by ring
      omega
    omega
  have hc5_m2 : (2 * h + 1).choose 5 % 2 = 1 := by
    have h1 : 120 * (2 * h + 1).choose 5 =
        (8 * q + 5) * (8 * q + 4) * (8 * q + 3) * (8 * q + 2) * (8 * q + 1) := by
      rw [hc5, show 2 * h + 1 = 8 * q + 5 by omega,
        show 8 * q + 5 - 1 = 8 * q + 4 by omega, show 8 * q + 5 - 2 = 8 * q + 3 by omega,
        show 8 * q + 5 - 3 = 8 * q + 2 by omega, show 8 * q + 5 - 4 = 8 * q + 1 by omega]
    have h2 : ((8 * q + 5) * (8 * q + 4) * (8 * q + 3) * (8 * q + 2) * (8 * q + 1)) % 16 = 8 := by
      have : (8 * q + 5) * (8 * q + 4) * (8 * q + 3) * (8 * q + 2) * (8 * q + 1) =
          16 * (2048 * q ^ 5 + 3840 * q ^ 4 + 2720 * q ^ 3 + 900 * q ^ 2 + 137 * q + 7) + 8 := by ring
      omega
    omega
  simp only [pow_zero, pow_one, one_mul, show 2 * 0 + 1 = 1 from rfl,
    Nat.choose_one_right, show 2 * 1 + 1 = 3 from rfl,
    show 2 * 2 + 1 = 5 from rfl, show (-2 : ℤ) ^ 2 = 4 by norm_num] at him
  have ht0 : (((2 * h + 1 : ℕ) : ℤ) * u ^ (2 * (h - 0))) % 8 = 5 := by
    rw [Int.mul_emod, hu0, mul_one, Int.emod_emod]; omega
  have ht1 : ((-2 : ℤ) * ((2 * h + 1).choose 3 : ℤ) * u ^ (2 * (h - 1))) % 8 = 4 := by
    rw [Int.mul_emod, hu1, mul_one, Int.emod_emod]; omega
  have ht2 : ((4 : ℤ) * ((2 * h + 1).choose 5 : ℤ) * u ^ (2 * (h - 2))) % 8 = 4 := by
    rw [Int.mul_emod, hu2, mul_one, Int.emod_emod]; omega
  omega

private lemma quadratic_mod8_seven {h : ℕ} {u : ℤ} (hu_odd : u % 2 = 1)
    (hmod : (2 * h + 1) % 8 = 7)
    (him : (1 : ℤ) = ∑ j ∈ Finset.range (h + 1),
      (-2 : ℤ) ^ j * ((2 * h + 1).choose (2 * j + 1) : ℤ) * u ^ (2 * (h - j))) : False := by
  have hh3 : 3 ≤ h := by omega
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < h + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < h + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < h + 1)] at him
  have htail8 : (8 : ℤ) ∣ ∑ j ∈ Finset.Ico 3 (h + 1),
      (-2 : ℤ) ^ j * ((2 * h + 1).choose (2 * j + 1) : ℤ) * u ^ (2 * (h - j)) := by
    apply Finset.dvd_sum
    intro j hj
    rw [Finset.mem_Ico] at hj
    have h8 : (8 : ℤ) ∣ (-2 : ℤ) ^ j := by
      rw [show j = 3 + (j - 3) by omega, pow_add]
      exact ⟨-((-2 : ℤ) ^ (j - 3)), by ring⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h8 _) _
  obtain ⟨t, ht⟩ := htail8
  rw [ht] at him
  have hu0 := even_pow_mod8_of_odd hu_odd (h - 0)
  have hu1 := even_pow_mod8_of_odd hu_odd (h - 1)
  have hu2 := even_pow_mod8_of_odd hu_odd (h - 2)
  have hc3 := choose_three_mod4 (p := 2 * h + 1) (by omega)
  have hc5 := choose_five_mod2 (p := 2 * h + 1) (by omega)
  obtain ⟨q, hq⟩ : ∃ q, h = 4 * q + 3 := ⟨h / 4, by omega⟩
  have hc3_m4 : (2 * h + 1).choose 3 % 4 = 3 := by
    have h1 : 6 * (2 * h + 1).choose 3 = (8 * q + 7) * (8 * q + 6) * (8 * q + 5) := by
      rw [hc3, show 2 * h + 1 = 8 * q + 7 by omega,
        show 8 * q + 7 - 1 = 8 * q + 6 by omega, show 8 * q + 7 - 2 = 8 * q + 5 by omega]
    have h2 : ((8 * q + 7) * (8 * q + 6) * (8 * q + 5)) % 8 = 2 := by
      have : (8 * q + 7) * (8 * q + 6) * (8 * q + 5) =
          8 * (64 * q ^ 3 + 144 * q ^ 2 + 107 * q + 26) + 2 := by ring
      omega
    omega
  have hc5_m2 : (2 * h + 1).choose 5 % 2 = 1 := by
    have h1 : 120 * (2 * h + 1).choose 5 =
        (8 * q + 7) * (8 * q + 6) * (8 * q + 5) * (8 * q + 4) * (8 * q + 3) := by
      rw [hc5, show 2 * h + 1 = 8 * q + 7 by omega,
        show 8 * q + 7 - 1 = 8 * q + 6 by omega, show 8 * q + 7 - 2 = 8 * q + 5 by omega,
        show 8 * q + 7 - 3 = 8 * q + 4 by omega, show 8 * q + 7 - 4 = 8 * q + 3 by omega]
    have h2 : ((8 * q + 7) * (8 * q + 6) * (8 * q + 5) * (8 * q + 4) * (8 * q + 3)) % 16 = 8 := by
      have : (8 * q + 7) * (8 * q + 6) * (8 * q + 5) * (8 * q + 4) * (8 * q + 3) =
          16 * (2048 * q ^ 5 + 6400 * q ^ 4 + 7840 * q ^ 3 + 4700 * q ^ 2 + 1377 * q + 157) + 8 := by ring
      omega
    omega
  simp only [pow_zero, pow_one, one_mul, show 2 * 0 + 1 = 1 from rfl,
    Nat.choose_one_right, show 2 * 1 + 1 = 3 from rfl,
    show 2 * 2 + 1 = 5 from rfl, show (-2 : ℤ) ^ 2 = 4 by norm_num] at him
  have ht0 : (((2 * h + 1 : ℕ) : ℤ) * u ^ (2 * (h - 0))) % 8 = 7 := by
    rw [Int.mul_emod, hu0, mul_one, Int.emod_emod]; omega
  have ht1 : ((-2 : ℤ) * ((2 * h + 1).choose 3 : ℤ) * u ^ (2 * (h - 1))) % 8 = 2 := by
    rw [Int.mul_emod, hu1, mul_one, Int.emod_emod]; omega
  have ht2 : ((4 : ℤ) * ((2 * h + 1).choose 5 : ℤ) * u ^ (2 * (h - 2))) % 8 = 4 := by
    rw [Int.mul_emod, hu2, mul_one, Int.emod_emod]; omega
  omega

private lemma quadratic_case {x y m p : ℕ} (_hx : 1 < x) (hy : 1 < y) (hm : 1 < m)
    (hyn : y.Coprime 2) (hnm : Nat.Coprime 2 m)
    (hp : p.Prime) (hpm : p ∣ m)
    (hcase : p = 3 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p % 8 = 5 ∨ p % 8 = 7)
    (heq : x ^ 2 + 2 = y ^ m) : x = 5 ∧ y = 3 ∧ m = 3 := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd (Nat.dvd_gcd (dvd_refl 2) hpm) (by rw [hnm.gcd_eq_one]; decide)
    · exact h
  have hy_odd : y % 2 = 1 := by
    have : ¬ 2 ∣ y := fun h2 => absurd (Nat.dvd_gcd h2 (dvd_refl 2))
      (by rw [hyn.gcd_eq_one]; decide)
    omega
  obtain ⟨r, hm_eq⟩ := hpm
  have hr_pos : 0 < r := by
    by_contra h0; push Not at h0
    have hr0 : r = 0 := by omega
    rw [hr0, mul_zero] at hm_eq; omega
  let Y := y ^ r
  have hY_odd : Y % 2 = 1 := by
    dsimp only [Y]; rw [Nat.pow_mod, hy_odd, one_pow]; rfl
  have hY_eq : x ^ 2 + 2 = Y ^ p := by
    dsimp only [Y]; rw [← pow_mul, mul_comm, ← hm_eq, heq]
  obtain ⟨u, v, hpow⟩ := z2_exists_pow_of_sq_add_two hp_odd hY_odd hY_eq
  obtain ⟨h, hp_eq⟩ : ∃ h, p = 2 * h + 1 := ⟨p / 2, by omega⟩
  have hh_pos : 1 ≤ h := by have := hp.two_le; omega
  have him := congrArg Zsqrtd.im hpow
  rw [hp_eq, z2_pow_im_odd_expansion] at him
  simp only at him
  have hv_dvd : v ∣ 1 := ⟨∑ j ∈ Finset.range (h + 1),
    (-2 : ℤ) ^ j * ((2 * h + 1).choose (2 * j + 1) : ℤ) * u ^ (2 * (h - j)) * v ^ (2 * j),
    by linarith⟩
  have hv_pm : v = 1 ∨ v = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hv_dvd)
  have hv2 : v ^ 2 = 1 := by rcases hv_pm with rfl | rfl <;> norm_num
  have hnorm := congrArg Zsqrtd.norm hpow
  rw [znorm_pow] at hnorm
  have hnorm_eq : (u ^ 2 + 2 * v ^ 2) ^ p = (Y : ℤ) ^ p := by
    have h1 : (⟨(x : ℤ), 1⟩ : Zsqrtd (-2)).norm = (Y : ℤ) ^ p := by
      have hYZ : (x : ℤ) ^ 2 + 2 = (Y : ℤ) ^ p := by exact_mod_cast hY_eq
      simp [Zsqrtd.norm]; linarith
    have h2 : (⟨u, v⟩ : Zsqrtd (-2)).norm = u ^ 2 + 2 * v ^ 2 := by
      simp [Zsqrtd.norm]; ring
    rw [h1, h2] at hnorm; exact hnorm.symm
  have huY : u ^ 2 + 2 * v ^ 2 = Y := by
    exact int_pow_left_inj (by omega : p ≠ 0) (by positivity) (Nat.cast_nonneg Y) hnorm_eq
  rw [hv2] at huY
  have hu_odd : u % 2 = 1 := by
    have hY_oddZ : (Y : ℤ) % 2 = 1 := by exact_mod_cast hY_odd
    have h1 : u ^ 2 % 2 = 1 := by omega
    have h2 : (u % 2) * (u % 2) % 2 = 1 := by rwa [sq, Int.mul_emod] at h1
    have hrem : u % 2 = 0 ∨ u % 2 = 1 := by omega
    rcases hrem with h0 | h1'
    · rw [h0] at h2; norm_num at h2
    · exact h1'
  have hS_simp :
      ∑ j ∈ Finset.range (h + 1),
        (-2 : ℤ) ^ j * ((2 * h + 1).choose (2 * j + 1) : ℤ) * u ^ (2 * (h - j)) * v ^ (2 * j) =
      ∑ j ∈ Finset.range (h + 1),
        (-2 : ℤ) ^ j * ((2 * h + 1).choose (2 * j + 1) : ℤ) * u ^ (2 * (h - j)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_mul v 2 j, hv2, one_pow, mul_one]
  rw [hS_simp] at him
  -- Force v = 1 via modulo 4
  have hv_one : v = 1 := by
    let S := ∑ j ∈ Finset.range (h + 1),
      (-2 : ℤ) ^ j * ((2 * h + 1).choose (2 * j + 1) : ℤ) * u ^ (2 * (h - j))
    have hS_mod4 : S % 4 = 1 := by
      dsimp only [S]
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < h + 1)]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < h + 1)]
      have htail4 : (4 : ℤ) ∣ ∑ j ∈ Finset.Ico 2 (h + 1),
          (-2 : ℤ) ^ j * ((2 * h + 1).choose (2 * j + 1) : ℤ) * u ^ (2 * (h - j)) := by
        apply Finset.dvd_sum
        intro j hj
        rw [Finset.mem_Ico] at hj
        have h4 : (4 : ℤ) ∣ (-2 : ℤ) ^ j := by
          rw [show j = 2 + (j - 2) by omega, pow_add]
          exact ⟨(-2 : ℤ) ^ (j - 2), by norm_num⟩
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h4 _) _
      obtain ⟨t, ht⟩ := htail4
      rw [ht]
      have hu0 : u ^ (2 * (h - 0)) % 4 = 1 := by
        have := even_pow_mod8_of_odd hu_odd (h - 0); omega
      have hu1 : u ^ (2 * (h - 1)) % 4 = 1 := by
        have := even_pow_mod8_of_odd hu_odd (h - 1); omega
      have hc3 := choose_three_mod4 (p := 2 * h + 1) (by omega)
      have hc3_par : ((2 * h + 1).choose 3) % 2 = if h % 2 = 0 then 0 else 1 := by
        have hmod : (6 * (2 * h + 1).choose 3) % 4 = ((2 * h + 1) * (2 * h) * (2 * h - 1)) % 4 := by
          rw [hc3]
          have hsub1 : 2 * h + 1 - 1 = 2 * h := by omega
          have hsub2 : 2 * h + 1 - 2 = 2 * h - 1 := by omega
          rw [hsub1, hsub2]
        have hrem : h % 2 = 0 ∨ h % 2 = 1 := by omega
        rcases hrem with hr0 | hr1
        · rw [if_pos hr0]
          obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hr0
          have : (2 * (2 * q) + 1) * (2 * (2 * q)) * (2 * (2 * q) - 1) % 4 = 0 := by
            have : (2 * (2 * q) + 1) * (2 * (2 * q)) * (2 * (2 * q) - 1) =
                4 * ((4 * q + 1) * q * (4 * q - 1)) := by
              rw [show 2 * (2 * q) = 4 * q by ring]; ring
            omega
          omega
        · rw [if_neg (by omega)]
          have h1 : (2 * h + 1) % 4 = 3 := by omega
          have h2 : (2 * h) % 4 = 2 := by omega
          have h3 : (2 * h - 1) % 4 = 1 := by omega
          have hprod : ((2 * h + 1) * (2 * h) * (2 * h - 1)) % 4 = 2 := by
            rw [Nat.mul_mod, Nat.mul_mod (2 * h + 1), h1, h2, h3]
          omega
      simp only [pow_zero, pow_one, one_mul, show 2 * 0 + 1 = 1 from rfl,
        Nat.choose_one_right, show 2 * 1 + 1 = 3 from rfl]
      have hterm0 : (((2 * h + 1 : ℕ) : ℤ) * u ^ (2 * (h - 0))) % 4 = ((2 * h + 1 : ℕ) : ℤ) % 4 := by
        rw [Int.mul_emod, hu0, mul_one, Int.emod_emod]
      have hterm1 : ((-2 : ℤ) * ((2 * h + 1).choose 3 : ℤ) * u ^ (2 * (h - 1))) % 4 =
          ((-2 : ℤ) * ((2 * h + 1).choose 3 : ℤ)) % 4 := by
        rw [Int.mul_emod, hu1, mul_one, Int.emod_emod]
      have hsum_m : ((((2 * h + 1 : ℕ) : ℤ) * u ^ (2 * (h - 0)) +
          ((-2 : ℤ) * ((2 * h + 1).choose 3 : ℤ) * u ^ (2 * (h - 1)) + 4 * t)) % 4) =
          (((2 * h + 1 : ℕ) : ℤ) + (-2 : ℤ) * ((2 * h + 1).choose 3 : ℤ)) % 4 := by
        omega
      rw [hsum_m]
      split_ifs at hc3_par with hpar <;> omega
    rcases hv_pm with rfl | rfl
    · rfl
    · change 1 = -1 * S at him; omega
  subst hv_one
  rcases hcase with rfl | rfl | rfl | rfl | hp5 | hp7
  · -- Case p = 3: uniquely forces (x, y, m) = (5, 3, 3)
    have hh1 : h = 1 := by omega
    subst hh1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at him
    norm_num at him
    have hu_sq : u ^ 2 = 1 := by linarith
    have hY3 : Y = 3 := by omega
    have hyr3 : y ^ r = 3 := hY3
    have hy_le3 : y ≤ 3 := by
      have : y ^ 1 ≤ y ^ r := Nat.pow_le_pow_right (by omega) hr_pos
      rw [pow_one] at this; omega
    have hy3 : y = 3 := by omega
    have hr1 : r = 1 := by
      by_contra hne
      have hr2 : 2 ≤ r := by omega
      have : 3 ^ 2 ≤ 3 ^ r := Nat.pow_le_pow_right (by omega) hr2
      rw [hy3] at hyr3; omega
    have hm3 : m = 3 := by omega
    have hx5 : x = 5 := by
      rw [hy3, hm3] at heq
      nlinarith
    exact ⟨hx5, hy3, hm3⟩
  · -- Case p = 11: mod 55 obstruction
    exfalso
    have hspec := powZMod_spec 55 ⟨u, 1⟩ 11
    rw [← hpow] at hspec
    have him55 : (powZMod 55 ((u : ZMod 55), 1) 11).2 = 1 := by
      have := congrArg Prod.snd hspec
      simpa using this
    exact zmod_obstr_11 (u : ZMod 55) him55
  · -- Case p = 17: mod 32 obstruction (for odd u)
    exfalso
    have hspec := powZMod_spec 32 ⟨u, 1⟩ 17
    rw [← hpow] at hspec
    have him32 : (powZMod 32 ((u : ZMod 32), 1) 17).2 = 1 := by
      have := congrArg Prod.snd hspec
      simpa using this
    have hu32_odd : (u : ZMod 32).val % 2 = 1 := by
      have hcast : ((u : ZMod 32).val : ℤ) % 32 = u % 32 := by
        have h1 : ((u : ZMod 32).val : ZMod 32) = (u : ZMod 32) := ZMod.natCast_zmod_val _
        have h2 : ((32 : ℕ) : ℤ) ∣ ((u : ZMod 32).val : ℤ) - u := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [h1, sub_self]
        omega
      omega
    exact zmod_obstr_17 (u : ZMod 32) hu32_odd him32
  · -- Case p = 19: mod 209 obstruction
    exfalso
    have hspec := powZMod19_spec 209 ⟨u, 1⟩
    rw [← hpow] at hspec
    have him209 : (powZMod19 209 ((u : ZMod 209), 1)).2 = 1 := by
      have := congrArg Prod.snd hspec
      simpa using this
    exact zmod_obstr_19 (u : ZMod 209) him209
  · -- Case p % 8 = 5: mod 8 obstruction (S ≡ 5 mod 8)
    exfalso
    rw [one_mul] at him
    exact quadratic_mod8_five hu_odd (hp_eq ▸ hp5) him
  · -- Case p % 8 = 7: mod 8 obstruction (S ≡ 5 mod 8)
    exfalso
    rw [one_mul] at him
    exact quadratic_mod8_seven hu_odd (hp_eq ▸ hp7) him

private lemma main_aux : OMA.R_OeisA232616_conjecture_3_R2_H1_R1.H1 := by
  intro x y n m hx hy hn hm _ hxn hyn hnm hcase heq
  rcases hcase with rfl | ⟨rfl, p, hp, hpm, hpcase⟩
  · exact False.elim (quartic_impossible hx hy hm hxn hnm heq)
  · obtain ⟨hx5, hy3, hm3⟩ := quadratic_case hx hy hm hyn hnm hp hpm hpcase heq
    exact ⟨hx5, rfl, hy3, hm3⟩

end OMA.P_OeisA232616_conjecture_3_R2_H1_R1_H1

theorem OMA.solution : OMA.R_OeisA232616_conjecture_3_R2_H1_R1.H1 :=
  OMA.P_OeisA232616_conjecture_3_R2_H1_R1_H1.main_aux
