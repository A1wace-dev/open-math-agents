import OMAReductions.R_oeis_a320574_R1_H2_R2_H2_R1

/-!
# Proof of `oeis-a320574.R1.H2.R2.H2.R1.H1`

Resolves the pure number-theoretic unique-leg two-square budget condition for `201 ≤ n ≤ 212`:
1. **Gaussian-Integer Unique Two-Square Theorem**: for any `N = 2^a * p * ∏ q_i^{2 e_i}`
   where `p = 1` or `p` is prime and every `q_i ≡ 3 (mod 4)` is prime, any two Gaussian integers
   of norm `N` are associates up to conjugation (`Associated z1 z2 ∨ Associated z1 (star z2)`).
   Consequently, `g^2 + b^2` (`1 ≤ b < g`) has a unique unordered positive two-square
   representation `{b, g}` over all `ℕ`.
2. **Certified Computable Checker**: verifies primality via `6k ± 1` trial division and checks
   that the 30-row witness table (`g ∈ [180..209]`, 1830 certified legs) satisfies the unique-leg
   criterion and exceeds `3 * (hi - 2)` across the 4 intervals `[201, 203]`, `[204, 206]`,
   `[207, 209]`, and `[210, 212]`.
-/

namespace OMA.P_oeis_a320574_R1_H2_R2_H2_R1_H1

open Finset Zsqrtd

/- ### Part 1: Gaussian-Integer Unique Two-Square Theorem -/

private inductive EasyNorm : ℕ → Prop
  | one : EasyNorm 1
  | prime {p : ℕ} : p.Prime → EasyNorm p
  | mul_two {m : ℕ} : EasyNorm m → EasyNorm (2 * m)
  | mul_sq {q m : ℕ} : q.Prime → q % 4 = 3 → EasyNorm m → EasyNorm (q ^ 2 * m)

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
  have hre : (u : GaussianInt).re = -1 ∨ (u : GaussianInt).re = 0 ∨ (u : GaussianInt).re = 1 := by omega
  have him : (u : GaussianInt).im = -1 ∨ (u : GaussianInt).im = 0 ∨ (u : GaussianInt).im = 1 := by omega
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

private lemma gaussian_prime_of_norm_prime {z : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hn : z.norm = p) : Prime z := by
  have hirr : Irreducible z := by
    refine ⟨?_, fun a b hab => ?_⟩
    · intro hu
      have h1 : z.norm.natAbs = 1 := Zsqrtd.norm_eq_one_iff.mpr hu
      have hp1 : p = 1 := by omega
      exact hp.ne_one hp1
    · have hnm := congrArg Zsqrtd.norm hab
      rw [Zsqrtd.norm_mul, hn] at hnm
      have hnn1 : 0 ≤ a.norm := GaussianInt.norm_nonneg a
      have hnn2 : 0 ≤ b.norm := GaussianInt.norm_nonneg b
      have hnat : a.norm.natAbs * b.norm.natAbs = p := by
        have : (a.norm.natAbs * b.norm.natAbs : ℤ) = (p : ℤ) := by
          push_cast; rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]; exact hnm.symm
        exact_mod_cast this
      rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hnat.symm⟩ with h1 | hp_eq
      · left; exact Zsqrtd.norm_eq_one_iff.mp h1
      · right
        have hb1 : b.norm.natAbs = 1 := by
          rw [hp_eq] at hnat
          have := hp.pos
          nlinarith
        exact Zsqrtd.norm_eq_one_iff.mp hb1
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr

private lemma gaussian_assoc_of_dvd_same_norm {z w : GaussianInt} (hz : z ≠ 0)
    (hdvd : z ∣ w) (hnorm : z.norm = w.norm) : Associated z w := by
  obtain ⟨k, rfl⟩ := hdvd
  have hnm : z.norm * k.norm = z.norm := by rw [← Zsqrtd.norm_mul, hnorm]
  have hzpos : 0 < z.norm := GaussianInt.norm_pos.mpr hz
  have hk1 : k.norm = 1 := by nlinarith
  have hk_unit : IsUnit k := Zsqrtd.norm_eq_one_iff.mp (by omega)
  exact ⟨hk_unit.unit, rfl⟩

private lemma gaussian_div_one_add_i {z : GaussianInt} {m : ℕ}
    (hn : z.norm = (2 * m : ℕ)) :
    ∃ w : GaussianInt, z = ⟨1, 1⟩ * w ∧ w.norm = m := by
  have hsq : z.re ^ 2 + z.im ^ 2 = 2 * (m : ℤ) := by
    simp only [Zsqrtd.norm] at hn; push_cast at hn; linarith
  have hpar : (z.re + z.im) % 2 = 0 ∧ (z.im - z.re) % 2 = 0 := by
    have h2 : (z.re ^ 2 + z.im ^ 2) % 2 = 0 := by omega
    have hr : z.re % 2 = 0 ∨ z.re % 2 = 1 := by omega
    have hi : z.im % 2 = 0 ∨ z.im % 2 = 1 := by omega
    have hr2 : z.re ^ 2 % 2 = z.re % 2 := by
      rw [sq, Int.mul_emod]; rcases hr with h | h <;> rw [h] <;> norm_num
    have hi2 : z.im ^ 2 % 2 = z.im % 2 := by
      rw [sq, Int.mul_emod]; rcases hi with h | h <;> rw [h] <;> norm_num
    omega
  let a := (z.re + z.im) / 2
  let b := (z.im - z.re) / 2
  refine ⟨⟨a, b⟩, ?_, ?_⟩
  · ext
    · change z.re = 1 * a + (-1) * 1 * b; dsimp only [a, b]; omega
    · change z.im = 1 * b + 1 * a; dsimp only [a, b]; omega
  · have ha : 2 * a = z.re + z.im := by dsimp only [a]; omega
    have hb : 2 * b = z.im - z.re := by dsimp only [b]; omega
    simp only [Zsqrtd.norm]
    have h4 : 4 * (a * a - -1 * b * b) = 2 * (z.re ^ 2 + z.im ^ 2) := by
      calc 4 * (a * a - -1 * b * b) = (2 * a) ^ 2 + (2 * b) ^ 2 := by ring
        _ = (z.re + z.im) ^ 2 + (z.im - z.re) ^ 2 := by rw [ha, hb]
        _ = 2 * (z.re ^ 2 + z.im ^ 2) := by ring
    omega

private lemma dvd_re_im_of_prime_mod4_three {q : ℕ} (hq : q.Prime) (hq3 : q % 4 = 3)
    {a b : ℤ} (hdvd : (q : ℤ) ∣ a ^ 2 + b ^ 2) : (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b := by
  have : Fact q.Prime := ⟨hq⟩
  have hzero : (a : ZMod q) ^ 2 + (b : ZMod q) ^ 2 = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) q).mpr hdvd
    simpa using h
  have ha0 : (a : ZMod q) = 0 := by
    by_contra hne
    have hsq : ((b : ZMod q) / (a : ZMod q)) ^ 2 = -1 := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hne)]
      linear_combination hzero
    have hne3 := ZMod.exists_sq_eq_neg_one_iff.mp ⟨(b : ZMod q) / (a : ZMod q), by rw [sq] at hsq; exact hsq.symm⟩
    exact hne3 hq3
  have hb0 : (b : ZMod q) = 0 := by
    rw [ha0, zero_pow (by omega), zero_add] at hzero
    exact eq_zero_of_pow_eq_zero hzero
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a q).mp ha0,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b q).mp hb0⟩

private lemma gaussian_div_prime_mod4_three {z : GaussianInt} {q m : ℕ}
    (hq : q.Prime) (hq3 : q % 4 = 3) (hn : z.norm = (q ^ 2 * m : ℕ)) :
    ∃ w : GaussianInt, z = (q : GaussianInt) * w ∧ w.norm = m := by
  have hsq : z.re ^ 2 + z.im ^ 2 = (q : ℤ) ^ 2 * (m : ℤ) := by
    simp only [Zsqrtd.norm] at hn; push_cast at hn; linarith
  have hq_dvd : (q : ℤ) ∣ z.re ^ 2 + z.im ^ 2 := ⟨(q : ℤ) * (m : ℤ), by linarith⟩
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := dvd_re_im_of_prime_mod4_three hq hq3 hq_dvd
  refine ⟨⟨a, b⟩, ?_, ?_⟩
  · ext
    · change z.re = (q : ℤ) * a + (-1) * 0 * b; linarith
    · change z.im = (q : ℤ) * b + 0 * a; linarith
  · have hqpos : (0 : ℤ) < (q : ℤ) ^ 2 := by have := hq.pos; positivity
    simp only [Zsqrtd.norm]
    have hq2 : (q : ℤ) ^ 2 * (a * a - -1 * b * b) = (q : ℤ) ^ 2 * (m : ℤ) := by
      rw [← hsq, ha, hb]; ring
    exact mul_left_cancel₀ (ne_of_gt hqpos) hq2

private lemma norm_eq_assoc_or_conj {N : ℕ} (hE : EasyNorm N) :
    ∀ z1 z2 : GaussianInt, z1.norm = N → z2.norm = N →
      Associated z1 z2 ∨ Associated z1 (star z2) := by
  induction hE with
  | one =>
    intro z1 z2 h1 h2
    have hu1 : IsUnit z1 := Zsqrtd.norm_eq_one_iff.mp (by omega)
    have hu2 : IsUnit z2 := Zsqrtd.norm_eq_one_iff.mp (by omega)
    left
    exact ⟨hu1.unit⁻¹ * hu2.unit, by rw [Units.val_mul, ← mul_assoc]; simp⟩
  | @prime p hp =>
    intro z1 z2 h1 h2
    have hprime : Prime z1 := gaussian_prime_of_norm_prime hp h1
    have hz1_ne : z1 ≠ 0 := hprime.ne_zero
    have hmul : z2 * star z2 = (p : GaussianInt) := by
      ext
      · change z2.re * z2.re + (-1) * z2.im * (-z2.im) = (p : ℤ)
        simp only [Zsqrtd.norm] at h2; linarith
      · change z2.re * (-z2.im) + z2.im * z2.re = 0; ring
    have hz1_mul : z1 * star z1 = (p : GaussianInt) := by
      ext
      · change z1.re * z1.re + (-1) * z1.im * (-z1.im) = (p : ℤ)
        simp only [Zsqrtd.norm] at h1; linarith
      · change z1.re * (-z1.im) + z1.im * z1.re = 0; ring
    have hdvd : z1 ∣ z2 * star z2 := ⟨star z1, by rw [hmul, hz1_mul]⟩
    rcases hprime.dvd_or_dvd hdvd with h | h
    · left; exact gaussian_assoc_of_dvd_same_norm hz1_ne h (by rw [h1, h2])
    · right
      have hsn : (star z2).norm = z2.norm := by simp [Zsqrtd.norm]
      exact gaussian_assoc_of_dvd_same_norm hz1_ne h (by rw [h1, hsn, h2])
  | @mul_two m _ ih =>
    intro z1 z2 h1 h2
    obtain ⟨w1, rfl, hw1⟩ := gaussian_div_one_add_i h1
    obtain ⟨w2, rfl, hw2⟩ := gaussian_div_one_add_i h2
    rcases ih w1 w2 hw1 hw2 with ⟨u, hu⟩ | ⟨u, hu⟩
    · left; exact ⟨u, by rw [← hu]; ring⟩
    · right
      have hstar : star ((⟨1, 1⟩ : GaussianInt) * w2) = ⟨0, -1⟩ * (⟨1, 1⟩ * star w2) := by
        rw [star_mul]
        have hs : star (⟨1, 1⟩ : GaussianInt) = ⟨0, -1⟩ * ⟨1, 1⟩ := by ext <;> decide
        rw [hs]; ring
      let ui : GaussianIntˣ := ⟨⟨0, -1⟩, ⟨0, 1⟩, by ext <;> decide, by ext <;> decide⟩
      refine ⟨u * ui, ?_⟩
      rw [hstar]
      change (⟨1, 1⟩ : GaussianInt) * w1 * (u * ⟨0, -1⟩) = ⟨0, -1⟩ * (⟨1, 1⟩ * star w2)
      rw [← hu]; ring
  | @mul_sq q m hq hq3 _ ih =>
    intro z1 z2 h1 h2
    obtain ⟨w1, rfl, hw1⟩ := gaussian_div_prime_mod4_three hq hq3 h1
    obtain ⟨w2, rfl, hw2⟩ := gaussian_div_prime_mod4_three hq hq3 h2
    rcases ih w1 w2 hw1 hw2 with ⟨u, hu⟩ | ⟨u, hu⟩
    · left; exact ⟨u, by rw [← hu]; ring⟩
    · right
      have hstar : star ((q : GaussianInt) * w2) = (q : GaussianInt) * star w2 := by
        rw [star_mul]
        have hsq : star (q : GaussianInt) = (q : GaussianInt) := by ext <;> simp
        rw [hsq, mul_comm]
      exact ⟨u, by rw [hstar, ← hu]; ring⟩

private lemma unique_two_sq_of_easyNorm {g b u v : ℕ}
    (hb1 : 1 ≤ b) (hbg : b < g) (hu1 : 1 ≤ u) (huv : u ≤ v)
    (heq : u ^ 2 + v ^ 2 = g ^ 2 + b ^ 2) (hE : EasyNorm (g ^ 2 + b ^ 2)) :
    u = b ∧ v = g := by
  let z1 : GaussianInt := ⟨(u : ℤ), (v : ℤ)⟩
  let z2 : GaussianInt := ⟨(g : ℤ), (b : ℤ)⟩
  have h1 : z1.norm = (g ^ 2 + b ^ 2 : ℕ) := by
    simp only [z1, Zsqrtd.norm]; push_cast
    have heqZ : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 = (g : ℤ) ^ 2 + (b : ℤ) ^ 2 := by exact_mod_cast heq
    linarith
  have h2 : z2.norm = (g ^ 2 + b ^ 2 : ℕ) := by
    simp only [z2, Zsqrtd.norm]; push_cast; ring
  have hcheck : ∀ (w : GaussianInt) (c : GaussianIntˣ),
      z1 * (c : GaussianInt) = w →
      w.re.natAbs = g ∧ w.im.natAbs = b → u = b ∧ v = g := by
    intro w c hc ⟨hwre, hwim⟩
    rcases gaussian_unit_cases c with hcu | hcu | hcu | hcu
    · rw [hcu] at hc
      have hre : (u : ℤ) = w.re := by simpa [z1] using congrArg Zsqrtd.re hc
      have him : (v : ℤ) = w.im := by simpa [z1] using congrArg Zsqrtd.im hc
      omega
    · rw [hcu] at hc
      have hre : -(u : ℤ) = w.re := by simpa [z1] using congrArg Zsqrtd.re hc
      have him : -(v : ℤ) = w.im := by simpa [z1] using congrArg Zsqrtd.im hc
      omega
    · rw [hcu] at hc
      have hre : -(v : ℤ) = w.re := by simpa [z1] using congrArg Zsqrtd.re hc
      have him : (u : ℤ) = w.im := by simpa [z1] using congrArg Zsqrtd.im hc
      omega
    · rw [hcu] at hc
      have hre : (v : ℤ) = w.re := by simpa [z1] using congrArg Zsqrtd.re hc
      have him : -(u : ℤ) = w.im := by simpa [z1] using congrArg Zsqrtd.im hc
      omega
  rcases norm_eq_assoc_or_conj hE z1 z2 h1 h2 with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact hcheck z2 c hc ⟨by simp [z2], by simp [z2]⟩
  · exact hcheck (star z2) c hc ⟨by simp [z2], by simp [z2]⟩

/- ### Part 2: Computable `isEasyUnique` Checker and Soundness -/

private def trial6Fuel : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, d, p =>
    if p < d * d then true
    else if p % d = 0 || p % (d + 2) = 0 then false
    else trial6Fuel f (d + 6) p

private def isPrimeFast (p : ℕ) : Bool :=
  if p < 2 then false
  else if p == 2 || p == 3 then true
  else if p % 2 == 0 || p % 3 == 0 then false
  else trial6Fuel 55 5 p

private lemma trial6Fuel_sound :
    ∀ f d p : ℕ, 2 ≤ p → p % 2 ≠ 0 → p % 3 ≠ 0 → d % 6 = 5 →
      (∀ k : ℕ, 2 ≤ k → k < d → ¬ k ∣ p) →
      trial6Fuel f d p = true → p.Prime := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ _ h; simp [trial6Fuel] at h
  | succ f ih =>
    intro d p hp2 hp2m hp3m hd6 hnodiv hok
    dsimp only [trial6Fuel] at hok
    by_cases hlt : p < d * d
    · refine Nat.prime_def_lt'.mpr ⟨hp2, fun k hk2 hkp hdiv => ?_⟩
      by_cases hkd : k < d
      · exact hnodiv k hk2 hkd hdiv
      · obtain ⟨q, hq⟩ := hdiv
        have hq2 : 2 ≤ q := by
          by_contra hlt2; push Not at hlt2
          have hq01 : q = 0 ∨ q = 1 := by omega
          rcases hq01 with rfl | rfl <;> simp at hq <;> omega
        have hqd : q < d := by nlinarith
        exact hnodiv q hq2 hqd ⟨k, by linarith⟩
    · rw [if_neg hlt] at hok
      by_cases hbad : (p % d = 0 || p % (d + 2) = 0) = true
      · rw [if_pos hbad] at hok; simp at hok
      · rw [if_neg hbad] at hok
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
        refine ih (d + 6) p hp2 hp2m hp3m (by omega) (fun k hk2 hklt hdiv => ?_) hok
        by_cases hkd : k < d
        · exact hnodiv k hk2 hkd hdiv
        · have hcases : k = d ∨ k = d + 1 ∨ k = d + 2 ∨ k = d + 3 ∨ k = d + 4 ∨ k = d + 5 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hbad.1 (Nat.mod_eq_zero_of_dvd hdiv)
          · have h2k : 2 ∣ d + 1 := by omega
            exact hp2m (Nat.mod_eq_zero_of_dvd (h2k.trans hdiv))
          · exact hbad.2 (Nat.mod_eq_zero_of_dvd hdiv)
          · have h2k : 2 ∣ d + 3 := by omega
            exact hp2m (Nat.mod_eq_zero_of_dvd (h2k.trans hdiv))
          · have h3k : 3 ∣ d + 4 := by omega
            exact hp3m (Nat.mod_eq_zero_of_dvd (h3k.trans hdiv))
          · have h2k : 2 ∣ d + 5 := by omega
            exact hp2m (Nat.mod_eq_zero_of_dvd (h2k.trans hdiv))

private lemma isPrimeFast_sound {p : ℕ} (h : isPrimeFast p = true) : p.Prime := by
  dsimp only [isPrimeFast] at h
  by_cases h2 : p < 2
  · rw [if_pos h2] at h; simp at h
  · rw [if_neg h2] at h
    by_cases h23 : (p == 2 || p == 3) = true
    · simp only [Bool.or_eq_true, beq_iff_eq] at h23
      rcases h23 with rfl | rfl <;> decide
    · rw [if_neg h23] at h
      by_cases hm : (p % 2 == 0 || p % 3 == 0) = true
      · rw [if_pos hm] at h; simp at h
      · rw [if_neg hm] at h
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hm
        refine trial6Fuel_sound 55 5 p (by omega) hm.1 hm.2 (by decide) (fun k hk2 hk5 hdiv => ?_) h
        have hcases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hcases with rfl | rfl | rfl
        · exact hm.1 (Nat.mod_eq_zero_of_dvd hdiv)
        · exact hm.2 (Nat.mod_eq_zero_of_dvd hdiv)
        · exact hm.1 (Nat.mod_eq_zero_of_dvd ((by decide : 2 ∣ 4).trans hdiv))

private def stripTwoFuel : ℕ → ℕ → ℕ
  | 0, v => v
  | f + 1, v => if v % 2 = 0 then stripTwoFuel f (v / 2) else v

private lemma easyNorm_of_stripTwo : ∀ f v : ℕ, EasyNorm (stripTwoFuel f v) → EasyNorm v := by
  intro f
  induction f with
  | zero => intro v h; exact h
  | succ f ih =>
    intro v h
    dsimp only [stripTwoFuel] at h
    split_ifs at h with h2
    · have hmul : 2 * (v / 2) = v := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)
      rw [← hmul]
      exact EasyNorm.mul_two (ih (v / 2) h)
    · exact h

private def stripSqFuel (q : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | f + 1, v => if v % (q * q) = 0 then stripSqFuel q f (v / (q * q)) else v

private lemma easyNorm_of_stripSq {q : ℕ} (hq : q.Prime) (hq3 : q % 4 = 3) :
    ∀ f v : ℕ, EasyNorm (stripSqFuel q f v) → EasyNorm v := by
  intro f
  induction f with
  | zero => intro v h; exact h
  | succ f ih =>
    intro v h
    dsimp only [stripSqFuel] at h
    split_ifs at h with hdiv
    · have hmul : q ^ 2 * (v / (q * q)) = v := by
        rw [sq]; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
      rw [← hmul]
      exact EasyNorm.mul_sq hq hq3 (ih (v / (q * q)) h)
    · exact h

private def isEasyUnique (v : ℕ) : Bool :=
  let v := stripTwoFuel 17 v
  let v := stripSqFuel 3 6 v
  let v := stripSqFuel 7 4 v
  let v := stripSqFuel 11 3 v
  let v := stripSqFuel 19 3 v
  let v := stripSqFuel 23 3 v
  let v := stripSqFuel 31 3 v
  (v == 1) || isPrimeFast v

private lemma isEasyUnique_sound {v : ℕ} (h : isEasyUnique v = true) : EasyNorm v := by
  dsimp only [isEasyUnique] at h
  apply easyNorm_of_stripTwo 17
  apply easyNorm_of_stripSq (by decide : Nat.Prime 3) (by decide) 6
  apply easyNorm_of_stripSq (by decide : Nat.Prime 7) (by decide) 4
  apply easyNorm_of_stripSq (by decide : Nat.Prime 11) (by decide) 3
  apply easyNorm_of_stripSq (by decide : Nat.Prime 19) (by decide) 3
  apply easyNorm_of_stripSq (by decide : Nat.Prime 23) (by decide) 3
  apply easyNorm_of_stripSq (by decide : Nat.Prime 31) (by decide) 3
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h1 | hp
  · rw [h1]; exact EasyNorm.one
  · exact EasyNorm.prime (isPrimeFast_sound hp)

/- ### Part 3: Certified 30-Row Witness Table (`g ∈ [180..209]`) -/

private def chunk0 : List (ℕ × List ℕ) := [
  (180, [1, 2, 4, 8, 9, 12, 13, 18, 22, 24, 26, 27, 32, 34, 36, 37, 38, 39, 46, 48, 51, 52, 54, 56, 58, 63, 64, 66, 69, 71, 72, 76, 77, 78, 82, 84, 86, 87, 92, 93, 97, 98, 99, 106, 108, 109, 111, 116, 117, 121, 122, 123, 124, 126, 128, 129, 132, 134, 136, 137, 138, 139, 144, 148, 149, 151, 152, 154, 156, 158, 161, 162, 167, 168, 169, 171, 174]),
  (181, [1, 6, 9, 14, 15, 19, 20, 25, 35, 36, 40, 45, 46, 49, 51, 54, 56, 59, 64, 65, 66, 74, 79, 80, 81, 85, 89, 91, 94, 101, 104, 105, 106, 111, 114, 115, 120, 136, 139, 140, 141, 145, 149, 154, 155, 156, 159, 166, 169, 176, 179]),
  (182, [5, 7, 8, 10, 12, 15, 17, 22, 25, 28, 30, 32, 33, 35, 40, 42, 45, 53, 57, 58, 60, 62, 63, 68, 70, 73, 75, 77, 83, 87, 90, 97, 98, 100, 102, 108, 110, 112, 113, 115, 118, 127, 128, 132, 135, 137, 138, 140, 142, 147, 148, 152, 153, 155, 157, 163, 168, 170, 175, 177, 178, 180]),
  (183, [2, 3, 10, 13, 15, 17, 20, 27, 28, 30, 32, 40, 42, 43, 45, 53, 55, 63, 68, 72, 77, 78, 82, 85, 87, 88, 90, 92, 93, 98, 102, 105, 107, 110, 115, 117, 127, 132, 133, 140, 142, 147, 150, 158, 162, 163, 165, 167, 168, 172, 175, 178, 180]),
  (184, [1, 9, 14, 19, 20, 21, 24, 30, 34, 35, 40, 41, 44, 46, 51, 59, 60, 64, 69, 70, 74, 76, 84, 85, 86, 89, 92, 96, 100, 104, 106, 109, 110, 115, 116, 119, 121, 125, 126, 129, 130, 134, 135, 136, 144, 145, 155, 156, 160, 161, 164, 169, 171, 174, 176, 181]),
]

private def chunk1 : List (ℕ × List ℕ) := [
  (185, [3, 6, 7, 12, 14, 17, 18, 19, 21, 23, 27, 33, 34, 36, 44, 46, 47, 48, 49, 51, 52, 53, 56, 58, 61, 62, 64, 72, 73, 79, 81, 82, 84, 86, 87, 88, 92, 96, 97, 99, 109, 112, 113, 114, 116, 117, 122, 123, 126, 131, 134, 136, 137, 138, 143, 146, 147, 151, 152, 153, 157, 159, 164, 166, 169, 172, 173, 181, 182, 183]),
  (186, [9, 10, 14, 16, 24, 25, 26, 29, 31, 36, 39, 40, 41, 44, 49, 50, 51, 54, 56, 60, 61, 62, 65, 66, 69, 70, 74, 76, 90, 93, 96, 99, 100, 101, 104, 109, 114, 119, 120, 124, 125, 126, 129, 134, 135, 139, 141, 145, 151, 155, 156, 159, 164, 165, 170, 180, 185]),
  (187, [3, 5, 7, 10, 13, 15, 22, 23, 28, 30, 32, 33, 35, 37, 48, 55, 58, 60, 63, 65, 70, 72, 73, 75, 83, 87, 88, 95, 97, 107, 108, 110, 112, 113, 115, 117, 120, 122, 130, 132, 135, 138, 143, 145, 147, 148, 152, 165, 172, 175, 177, 178, 180]),
  (188, [2, 3, 7, 8, 10, 12, 15, 20, 25, 27, 28, 32, 33, 37, 40, 42, 45, 50, 53, 57, 58, 60, 63, 65, 68, 70, 78, 80, 85, 88, 90, 97, 102, 103, 117, 120, 125, 127, 135, 138, 142, 143, 145, 148, 150, 155, 158, 170, 172, 182, 187]),
  (189, [11, 14, 15, 16, 19, 21, 31, 34, 36, 39, 40, 41, 44, 45, 49, 51, 54, 55, 63, 65, 70, 75, 79, 81, 84, 86, 89, 90, 91, 96, 99, 101, 105, 106, 109, 114, 115, 116, 119, 120, 125, 126, 129, 135, 136, 140, 141, 146, 149, 150, 154, 155, 156, 159, 164, 166, 169, 170, 171, 174, 175, 176]),
]

private def chunk2 : List (ℕ × List ℕ) := [
  (190, [2, 3, 4, 6, 8, 13, 17, 19, 21, 23, 26, 28, 31, 32, 33, 34, 36, 38, 41, 42, 48, 49, 54, 57, 58, 59, 61, 62, 68, 71, 72, 74, 76, 78, 83, 84, 86, 87, 89, 91, 96, 101, 102, 108, 109, 112, 113, 114, 117, 119, 121, 122, 123, 128, 132, 133, 136, 137, 146, 147, 151, 152, 153, 154, 159, 162, 164, 169, 171, 172, 173, 174, 177, 179, 184, 186, 187, 189]),
  (191, [4, 5, 11, 14, 15, 21, 24, 25, 29, 39, 41, 49, 51, 54, 55, 61, 64, 65, 70, 74, 76, 81, 91, 94, 96, 104, 105, 106, 109, 114, 116, 119, 121, 125, 129, 130, 131, 134, 139, 140, 141, 145, 151, 155, 159, 160, 164, 166, 170, 179, 180, 185]),
  (192, [7, 8, 10, 12, 18, 22, 25, 27, 30, 32, 33, 40, 43, 48, 52, 57, 60, 62, 64, 68, 72, 73, 75, 77, 78, 83, 85, 87, 90, 92, 96, 97, 98, 107, 108, 110, 112, 113, 118, 120, 125, 128, 130, 135, 137, 138, 140, 148, 152, 155, 160, 162, 165, 168, 172, 175, 177, 178, 182, 183, 185, 188]),
  (193, [2, 5, 8, 18, 20, 30, 32, 35, 37, 38, 50, 52, 53, 57, 60, 72, 77, 80, 82, 87, 98, 102, 103, 105, 115, 117, 123, 125, 128, 132, 135, 142, 145, 147, 152, 155, 157, 158, 162, 165, 167, 173, 175, 182, 187]),
  (194, [4, 9, 14, 15, 16, 19, 25, 26, 30, 35, 36, 39, 41, 46, 49, 51, 56, 59, 61, 64, 69, 71, 75, 76, 84, 89, 90, 100, 101, 104, 105, 110, 111, 114, 119, 120, 126, 129, 134, 136, 139, 144, 145, 146, 150, 154, 156, 160, 170, 171, 175, 179, 180, 185, 186]),
]

private def chunk3 : List (ℕ × List ℕ) := [
  (195, [1, 3, 6, 7, 11, 12, 16, 17, 18, 21, 24, 27, 29, 34, 37, 41, 42, 43, 47, 48, 54, 56, 57, 58, 59, 61, 63, 68, 69, 72, 76, 77, 79, 81, 84, 89, 92, 93, 94, 98, 99, 101, 102, 103, 106, 108, 109, 111, 114, 116, 118, 123, 124, 127, 128, 129, 141, 142, 144, 146, 147, 148, 149, 152, 153, 157, 158, 159, 161, 163, 164, 166, 167, 174, 176, 177, 178, 181, 184, 186, 187, 188, 191]),
  (196, [4, 6, 10, 14, 16, 20, 24, 25, 30, 35, 39, 46, 49, 51, 54, 56, 59, 64, 65, 69, 71, 74, 75, 76, 79, 80, 84, 85, 89, 91, 94, 95, 98, 105, 106, 114, 116, 120, 126, 129, 130, 136, 139, 140, 144, 145, 149, 154, 159, 160, 166, 169, 170, 175, 176, 179, 180, 184, 186, 191, 194, 195]),
  (197, [5, 7, 8, 12, 13, 18, 20, 22, 25, 30, 33, 37, 38, 47, 48, 52, 53, 60, 65, 67, 77, 78, 82, 85, 87, 95, 97, 98, 100, 103, 105, 110, 115, 117, 118, 122, 135, 137, 138, 143, 145, 157, 158, 162, 167, 168, 170, 173, 177, 180, 182]),
  (198, [3, 5, 8, 12, 13, 18, 20, 22, 23, 25, 30, 33, 35, 38, 42, 45, 47, 48, 52, 53, 55, 62, 66, 68, 72, 73, 77, 82, 83, 87, 88, 90, 98, 99, 100, 105, 108, 110, 113, 117, 120, 122, 123, 125, 127, 130, 132, 133, 135, 137, 138, 148, 150, 153, 157, 162, 165, 168, 170, 175, 178, 182, 187, 188, 190, 192, 195]),
  (199, [1, 5, 9, 11, 15, 16, 21, 24, 25, 26, 36, 40, 41, 49, 50, 51, 55, 56, 60, 61, 70, 74, 75, 76, 79, 81, 86, 89, 90, 94, 96, 104, 109, 119, 120, 130, 134, 141, 144, 145, 146, 154, 159, 165, 166, 170, 171, 174, 185, 186, 194, 196]),
]

private def chunk4 : List (ℕ × List ℕ) := [
  (200, [3, 6, 8, 13, 17, 19, 23, 24, 26, 28, 29, 31, 32, 34, 39, 41, 43, 44, 46, 47, 48, 54, 56, 59, 61, 63, 68, 72, 73, 74, 76, 82, 83, 87, 88, 91, 93, 96, 97, 98, 99, 102, 104, 106, 107, 108, 111, 112, 113, 114, 122, 124, 128, 133, 134, 136, 143, 146, 147, 149, 151, 153, 156, 161, 162, 163, 166, 172, 173, 174, 176, 177, 178, 184, 189, 191, 192, 193, 197, 198, 199]),
  (201, [1, 6, 11, 14, 20, 21, 26, 31, 44, 45, 49, 50, 51, 54, 55, 60, 64, 66, 71, 75, 79, 81, 84, 85, 86, 99, 101, 104, 105, 106, 109, 110, 115, 116, 119, 120, 129, 130, 135, 136, 144, 145, 146, 151, 155, 156, 161, 166, 174, 180, 184, 185, 189, 195]),
  (202, [2, 3, 5, 7, 10, 13, 20, 23, 32, 33, 38, 40, 45, 47, 50, 53, 57, 58, 62, 63, 67, 72, 73, 78, 80, 85, 90, 98, 103, 105, 107, 112, 117, 118, 122, 123, 130, 132, 135, 138, 140, 142, 143, 158, 168, 170, 172, 175, 180, 182, 183, 185, 187, 188, 190, 192, 197, 200]),
  (203, [2, 7, 15, 17, 20, 28, 33, 35, 42, 43, 45, 52, 57, 60, 62, 63, 65, 68, 70, 73, 75, 78, 80, 82, 83, 88, 95, 97, 102, 110, 112, 117, 120, 122, 127, 128, 130, 133, 135, 137, 143, 147, 148, 150, 153, 158, 160, 162, 163, 165, 167, 172, 173, 175, 177, 178, 180, 185, 193, 197, 202]),
  (204, [1, 4, 5, 10, 11, 14, 15, 16, 21, 24, 29, 30, 31, 35, 36, 39, 44, 49, 54, 55, 56, 60, 61, 64, 65, 66, 69, 76, 79, 80, 86, 89, 90, 94, 96, 100, 101, 105, 116, 120, 125, 126, 129, 130, 139, 140, 141, 144, 146, 154, 156, 159, 160, 161, 164, 165, 166, 169, 171, 174, 180, 181, 190, 194, 195, 200]),
]

private def chunk5 : List (ℕ × List ℕ) := [
  (205, [1, 3, 6, 8, 12, 14, 16, 17, 18, 19, 22, 23, 26, 27, 29, 31, 32, 33, 36, 39, 42, 43, 44, 52, 56, 57, 58, 62, 66, 68, 73, 74, 77, 78, 79, 84, 91, 96, 97, 99, 101, 103, 107, 109, 113, 114, 118, 122, 126, 127, 129, 134, 136, 142, 143, 144, 147, 148, 151, 152, 153, 156, 163, 168, 173, 177, 178, 182, 188, 189, 192, 199, 201, 203, 204]),
  (206, [1, 4, 5, 6, 11, 19, 20, 24, 30, 31, 34, 35, 44, 46, 54, 56, 64, 66, 79, 84, 86, 90, 95, 99, 100, 104, 106, 115, 119, 121, 125, 129, 130, 134, 135, 136, 139, 150, 154, 156, 164, 165, 169, 175, 176, 184, 186, 189, 190, 194, 199, 201, 204]),
  (207, [2, 3, 15, 17, 23, 25, 27, 28, 30, 33, 35, 37, 38, 40, 42, 43, 45, 52, 55, 65, 67, 69, 72, 75, 78, 85, 87, 88, 92, 93, 98, 103, 108, 110, 113, 115, 117, 118, 120, 123, 128, 133, 137, 138, 143, 147, 153, 157, 160, 162, 173, 180, 183, 188, 195, 197, 198, 202, 205]),
  (208, [7, 8, 12, 20, 22, 23, 25, 28, 32, 37, 38, 40, 42, 45, 48, 53, 58, 62, 70, 72, 73, 75, 77, 80, 82, 83, 87, 88, 90, 93, 95, 97, 98, 100, 102, 107, 108, 110, 112, 115, 122, 123, 125, 127, 128, 132, 133, 140, 148, 155, 160, 162, 163, 165, 167, 168, 170, 180, 183, 185, 187, 190, 192, 193, 197, 200, 202, 207]),
  (209, [1, 6, 9, 10, 11, 19, 24, 25, 26, 35, 40, 45, 49, 50, 55, 56, 59, 64, 66, 74, 76, 81, 85, 89, 91, 94, 95, 100, 104, 106, 110, 111, 114, 119, 121, 126, 129, 134, 140, 145, 146, 149, 154, 165, 166, 171, 176, 179, 180, 185, 186, 195, 199, 204, 205, 206]),
]

private def allChunks : List (ℕ × List ℕ) :=
  chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5

private def checkRow (row : ℕ × List ℕ) : Bool :=
  row.2.all (fun b => decide (1 ≤ b ∧ b < row.1) && isEasyUnique (row.1 * row.1 + b * b))

private lemma chunk0_ok : chunk0.all checkRow = true := by decide
private lemma chunk1_ok : chunk1.all checkRow = true := by decide
private lemma chunk2_ok : chunk2.all checkRow = true := by decide
private lemma chunk3_ok : chunk3.all checkRow = true := by decide
private lemma chunk4_ok : chunk4.all checkRow = true := by decide
private lemma chunk5_ok : chunk5.all checkRow = true := by decide

private lemma allChunks_ok : allChunks.all checkRow = true := by
  simp only [allChunks, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨chunk0_ok, chunk1_ok⟩, chunk2_ok⟩, chunk3_ok⟩, chunk4_ok⟩, chunk5_ok⟩

private def lookupRow (g : ℕ) : List ℕ :=
  match allChunks.find? (fun p => p.1 == g) with
  | some p => p.2
  | none => []

private lemma lookupRow_ok (g : ℕ) :
    ∀ b ∈ lookupRow g, 1 ≤ b ∧ b < g ∧ isEasyUnique (g * g + b * b) = true := by
  intro b hb
  dsimp only [lookupRow] at hb
  cases hfind : allChunks.find? (fun p => p.1 == g) with
  | none => rw [hfind] at hb; simp at hb
  | some p =>
    rw [hfind] at hb
    have hp_mem : p ∈ allChunks := List.mem_of_find?_eq_some hfind
    have hp_eq : p.1 = g := by
      have := List.find?_some hfind
      simpa using this
    have hrow : checkRow p = true := (List.all_eq_true.mp allChunks_ok) p hp_mem
    have hb_ok := (List.all_eq_true.mp hrow) b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb_ok
    rw [hp_eq] at hb_ok
    exact ⟨hb_ok.1.1, hb_ok.1.2, hb_ok.2⟩

private lemma lookupRow_pairwise (g : ℕ) : (lookupRow g).Pairwise (· < ·) := by
  have hpair : allChunks.all (fun p => p.2.Pairwise (· < ·)) = true := by decide
  dsimp only [lookupRow]
  cases hfind : allChunks.find? (fun p => p.1 == g) with
  | none => exact List.Pairwise.nil
  | some p =>
    have hpw := (List.all_eq_true.mp hpair) p (List.mem_of_find?_eq_some hfind)
    simpa only [decide_eq_true_eq] using hpw

private def countLe : List ℕ → ℕ → ℕ
  | [], _ => 0
  | b :: bs, c => if b ≤ c then countLe bs c + 1 else 0

private lemma card_filter_le_eq_countLe {bs : List ℕ} (hpw : bs.Pairwise (· < ·)) (c : ℕ) :
    (bs.toFinset.filter (· ≤ c)).card = countLe bs c := by
  induction bs with
  | nil => simp [countLe]
  | cons b bs ih =>
    rw [List.pairwise_cons] at hpw
    dsimp only [countLe]
    split_ifs with hbc
    · have hnot : b ∉ bs.toFinset.filter (· ≤ c) := by
        intro hm
        rw [Finset.mem_filter, List.mem_toFinset] at hm
        exact lt_irrefl b (hpw.1 b hm.1)
      have heq : (b :: bs).toFinset.filter (· ≤ c) = insert b (bs.toFinset.filter (· ≤ c)) := by
        ext x
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hxc⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hxc⟩
        · rintro (rfl | ⟨hx, hxc⟩)
          · exact ⟨Or.inl rfl, hbc⟩
          · exact ⟨Or.inr hx, hxc⟩
      rw [heq, Finset.card_insert_of_notMem hnot, ih hpw.2]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx
      rw [List.mem_toFinset, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hbc
      · have := hpw.1 x hx; omega

private def minBothInner (bs : List ℕ) (lo base : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | r + 1, acc =>
    let c := base + r
    let v := if c < lo then countLe bs c + countLe bs (lo - 1 - c) else acc
    minBothInner bs lo base r (min acc v)

private lemma minBothInner_mono (bs : List ℕ) (lo base : ℕ) :
    ∀ m acc : ℕ, minBothInner bs lo base m acc ≤ acc := by
  intro m
  induction m with
  | zero => intro acc; exact le_rfl
  | succ m ih => intro acc; dsimp only [minBothInner]; exact (ih _).trans (Nat.min_le_left _ _)

private lemma minBothInner_le (bs : List ℕ) (lo base : ℕ) :
    ∀ m acc r : ℕ, r < m → base + r < lo →
      minBothInner bs lo base m acc ≤ countLe bs (base + r) + countLe bs (lo - 1 - (base + r)) := by
  intro m
  induction m with
  | zero => intro _ _ hr; omega
  | succ m ih =>
    intro acc r hr hlt
    dsimp only [minBothInner]
    by_cases hrm : r < m
    · exact ih _ r hrm hlt
    · have hreq : r = m := by omega
      subst hreq
      rw [if_pos hlt]
      exact (minBothInner_mono bs lo base r _).trans (Nat.min_le_right _ _)

private def minBothOuter (bs : List ℕ) (lo : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | q + 1, acc => minBothOuter bs lo q (minBothInner bs lo (q * 16) 16 acc)

private lemma minBothOuter_mono (bs : List ℕ) (lo : ℕ) :
    ∀ k acc : ℕ, minBothOuter bs lo k acc ≤ acc := by
  intro k
  induction k with
  | zero => intro acc; exact le_rfl
  | succ k ih =>
    intro acc
    dsimp only [minBothOuter]
    exact (ih _).trans (minBothInner_mono bs lo (k * 16) 16 acc)

private lemma minBothOuter_le (bs : List ℕ) (lo : ℕ) :
    ∀ k acc c : ℕ, c < k * 16 → c < lo →
      minBothOuter bs lo k acc ≤ countLe bs c + countLe bs (lo - 1 - c) := by
  intro k
  induction k with
  | zero => intro _ _ hc; omega
  | succ k ih =>
    intro acc c hc hlt
    dsimp only [minBothOuter]
    by_cases hck : c < k * 16
    · exact ih _ c hck hlt
    · have hr : c - k * 16 < 16 := by omega
      have hce : k * 16 + (c - k * 16) = c := by omega
      have h1 := minBothInner_le bs lo (k * 16) 16 acc (c - k * 16) hr (by omega)
      rw [hce] at h1
      exact (minBothOuter_mono bs lo k _).trans h1

private lemma minBoth7_le (bs : List ℕ) {lo c : ℕ} (hlo : lo ≤ 212) (hc : c < lo) :
    minBothOuter bs lo 7 (2 * bs.length) ≤ countLe bs c + countLe bs (lo - 1 - c) := by
  by_cases hlt : c < 7 * 16
  · exact minBothOuter_le bs lo 7 (2 * bs.length) c hlt hc
  · let c' := lo - 1 - c
    have hc'_lt : c' < 7 * 16 := by dsimp only [c']; omega
    have hc'_lo : c' < lo := by dsimp only [c']; omega
    have hsym : lo - 1 - c' = c := by dsimp only [c']; omega
    have h1 := minBothOuter_le bs lo 7 (2 * bs.length) c' hc'_lt hc'_lo
    rw [hsym, Nat.add_comm] at h1
    exact h1

private def rowGain (lo hi g : ℕ) : ℕ :=
  let bs := lookupRow g
  let one := countLe bs ((lo - 1) / 2) - (hi - g + 1)
  let both := minBothOuter bs lo 7 (2 * bs.length) - 2 * (hi - g + 1)
  max one both - 3

private def intervalGain (lo hi : ℕ) (gs : List ℕ) : ℕ :=
  (gs.map (rowGain lo hi)).sum

private lemma intervalGain_range'_add (lo hi start k1 k2 : ℕ) :
    intervalGain lo hi (List.range' start (k1 + k2)) =
      intervalGain lo hi (List.range' start k1) +
        intervalGain lo hi (List.range' (start + k1) k2) := by
  dsimp only [intervalGain]
  have h : List.range' start (k1 + k2) = List.range' start k1 ++ List.range' (start + k1) k2 := by
    simpa [one_mul] using (List.range'_append (s := start) (m := k1) (n := k2) (step := 1)).symm
  rw [h, List.map_append, List.sum_append]

set_option maxRecDepth 20000 in
private lemma cert_201_203_a : 172 ≤ intervalGain 201 203 (List.range' 180 10) := by decide
set_option maxRecDepth 20000 in
private lemma cert_201_203_b : 442 ≤ intervalGain 201 203 (List.range' 190 11) := by decide

private lemma cert_201_203 :
    3 * (203 - 2) < intervalGain 201 203 (List.range' 180 21) := by
  rw [show (21 : ℕ) = 10 + 11 from rfl, intervalGain_range'_add, show (180 : ℕ) + 10 = 190 from rfl]
  have ha := cert_201_203_a; have hb := cert_201_203_b; omega

set_option maxRecDepth 20000 in
private lemma cert_204_206_a : 174 ≤ intervalGain 204 206 (List.range' 180 12) := by decide
set_option maxRecDepth 20000 in
private lemma cert_204_206_b : 447 ≤ intervalGain 204 206 (List.range' 192 12) := by decide

private lemma cert_204_206 :
    3 * (206 - 2) < intervalGain 204 206 (List.range' 180 24) := by
  rw [show (24 : ℕ) = 12 + 12 from rfl, intervalGain_range'_add, show (180 : ℕ) + 12 = 192 from rfl]
  have ha := cert_204_206_a; have hb := cert_204_206_b; omega

set_option maxRecDepth 20000 in
private lemma cert_207_209_a : 198 ≤ intervalGain 207 209 (List.range' 185 11) := by decide
set_option maxRecDepth 20000 in
private lemma cert_207_209_b : 432 ≤ intervalGain 207 209 (List.range' 196 11) := by decide

private lemma cert_207_209 :
    3 * (209 - 2) < intervalGain 207 209 (List.range' 185 22) := by
  rw [show (22 : ℕ) = 11 + 11 from rfl, intervalGain_range'_add, show (185 : ℕ) + 11 = 196 from rfl]
  have ha := cert_207_209_a; have hb := cert_207_209_b; omega

set_option maxRecDepth 20000 in
private lemma cert_210_212_a : 195 ≤ intervalGain 210 212 (List.range' 189 10) := by decide
set_option maxRecDepth 20000 in
private lemma cert_210_212_b : 436 ≤ intervalGain 210 212 (List.range' 199 11) := by decide

private lemma cert_210_212 :
    3 * (212 - 2) < intervalGain 210 212 (List.range' 189 21) := by
  rw [show (21 : ℕ) = 10 + 11 from rfl, intervalGain_range'_add, show (189 : ℕ) + 10 = 199 from rfl]
  have ha := cert_210_212_a; have hb := cert_210_212_b; omega

private lemma interval_sound {lo hi start len n : ℕ}
    (hlo : 201 ≤ lo) (hlo_ub : lo ≤ 212) (hn_lo : lo ≤ n) (hn_hi : n ≤ hi)
    (hstart : hi / 2 < start) (hend : start + len ≤ lo)
    (hcert : 3 * (hi - 2) < intervalGain lo hi (List.range' start len)) :
    ∃ legs : ℕ → Finset ℕ,
      (∀ g ∈ Finset.Ioo (n / 2) n, ∀ b ∈ legs g,
        1 ≤ b ∧ b < g ∧
        ∀ u v : ℕ, 1 ≤ u → u ≤ v → v < n → u ^ 2 + v ^ 2 = g ^ 2 + b ^ 2 → u = b ∧ v = g) ∧
      3 * (n - 2) <
        ∑ g ∈ Finset.Ioo (n / 2) n,
          (max (((legs g).filter (· ≤ (n - 1) / 2)).card - (n - g + 1))
               (((Finset.range n).inf' (Finset.nonempty_range_iff.mpr (by omega)) fun c =>
                   ((legs g).filter (· ≤ c)).card + ((legs g).filter (· ≤ n - 1 - c)).card) -
                 2 * (n - g + 1)) - 3) := by
  let legs : ℕ → Finset ℕ := fun g => (lookupRow g).toFinset
  refine ⟨legs, ?_, ?_⟩
  · intro g _ b hb
    rw [List.mem_toFinset] at hb
    obtain ⟨hb1, hbg, heasy⟩ := lookupRow_ok g b hb
    refine ⟨hb1, hbg, fun u v hu1 huv _ heq => ?_⟩
    rw [← sq, ← sq] at heasy
    exact unique_two_sq_of_easyNorm hb1 hbg hu1 huv heq (isEasyUnique_sound heasy)
  · have hsub : (List.range' start len).toFinset ⊆ Finset.Ioo (n / 2) n := by
      intro g hg
      rw [List.mem_toFinset, List.mem_range'] at hg
      rw [Finset.mem_Ioo]
      omega
    have hnd_gs : (List.range' start len).Nodup := List.nodup_range'
    have hsum_eq : intervalGain lo hi (List.range' start len) =
        ∑ g ∈ (List.range' start len).toFinset, rowGain lo hi g := by
      dsimp only [intervalGain]
      rw [List.sum_toFinset _ hnd_gs]
    have hterm_le : ∀ g ∈ (List.range' start len).toFinset,
        rowGain lo hi g ≤
          max (((legs g).filter (· ≤ (n - 1) / 2)).card - (n - g + 1))
              (((Finset.range n).inf' (Finset.nonempty_range_iff.mpr (by omega)) fun c =>
                  ((legs g).filter (· ≤ c)).card + ((legs g).filter (· ≤ n - 1 - c)).card) -
                2 * (n - g + 1)) - 3 := by
      intro g hg
      rw [List.mem_toFinset, List.mem_range'] at hg
      have hnd_b : (lookupRow g).Pairwise (· < ·) := lookupRow_pairwise g
      have hone_le : countLe (lookupRow g) ((lo - 1) / 2) - (hi - g + 1) ≤
          ((legs g).filter (· ≤ (n - 1) / 2)).card - (n - g + 1) := by
        rw [card_filter_le_eq_countLe hnd_b]
        have hmono : countLe (lookupRow g) ((lo - 1) / 2) ≤ countLe (lookupRow g) ((n - 1) / 2) := by
          rw [← card_filter_le_eq_countLe hnd_b, ← card_filter_le_eq_countLe hnd_b]
          exact Finset.card_le_card fun b hb => by
            simp only [Finset.mem_filter] at hb ⊢
            exact ⟨hb.1, by omega⟩
        omega
      have hboth_le : minBothOuter (lookupRow g) lo 7 (2 * (lookupRow g).length) - 2 * (hi - g + 1) ≤
          ((Finset.range n).inf' (Finset.nonempty_range_iff.mpr (by omega)) fun c =>
              ((legs g).filter (· ≤ c)).card + ((legs g).filter (· ≤ n - 1 - c)).card) -
            2 * (n - g + 1) := by
        have hinf : minBothOuter (lookupRow g) lo 7 (2 * (lookupRow g).length) ≤
            (Finset.range n).inf' (Finset.nonempty_range_iff.mpr (by omega)) fun c =>
              ((legs g).filter (· ≤ c)).card + ((legs g).filter (· ≤ n - 1 - c)).card := by
          apply Finset.le_inf'
          intro c hc
          rw [Finset.mem_range] at hc
          rw [card_filter_le_eq_countLe hnd_b, card_filter_le_eq_countLe hnd_b]
          by_cases hclo : c < lo
          · have h1 := minBoth7_le (lookupRow g) hlo_ub hclo
            have h2 : countLe (lookupRow g) (lo - 1 - c) ≤ countLe (lookupRow g) (n - 1 - c) := by
              rw [← card_filter_le_eq_countLe hnd_b, ← card_filter_le_eq_countLe hnd_b]
              exact Finset.card_le_card fun b hb => by
                simp only [Finset.mem_filter] at hb ⊢
                exact ⟨hb.1, by omega⟩
            omega
          · have h1 := minBoth7_le (lookupRow g) hlo_ub (show lo - 1 < lo by omega)
            have hzero : countLe (lookupRow g) (lo - 1 - (lo - 1)) = 0 := by
              rw [Nat.sub_self, ← card_filter_le_eq_countLe hnd_b, Finset.card_eq_zero,
                Finset.filter_eq_empty_iff]
              intro b hb
              rw [List.mem_toFinset] at hb
              have hb1 := (lookupRow_ok g b hb).1
              omega
            have h2 : countLe (lookupRow g) (lo - 1) ≤ countLe (lookupRow g) c := by
              rw [← card_filter_le_eq_countLe hnd_b, ← card_filter_le_eq_countLe hnd_b]
              exact Finset.card_le_card fun b hb => by
                simp only [Finset.mem_filter] at hb ⊢
                exact ⟨hb.1, by omega⟩
            omega
        omega
      dsimp only [rowGain]
      have hmax := Nat.max_le.mpr ⟨hone_le.trans (le_max_left _ _), hboth_le.trans (le_max_right _ _)⟩
      omega
    have hle1 : intervalGain lo hi (List.range' start len) ≤
        ∑ g ∈ Finset.Ioo (n / 2) n,
          (max (((legs g).filter (· ≤ (n - 1) / 2)).card - (n - g + 1))
               (((Finset.range n).inf' (Finset.nonempty_range_iff.mpr (by omega)) fun c =>
                   ((legs g).filter (· ≤ c)).card + ((legs g).filter (· ≤ n - 1 - c)).card) -
                 2 * (n - g + 1)) - 3) := by
      rw [hsum_eq]
      exact (Finset.sum_le_sum hterm_le).trans (Finset.sum_le_sum_of_subset hsub)
    omega

private lemma main_aux : OMA.R_oeis_a320574_R1_H2_R2_H2_R1.H1 := by
  intro n hn201 hn212
  by_cases h1 : n ≤ 203
  · exact interval_sound (by omega) (by omega) hn201 h1 (by omega) (by omega) cert_201_203
  · by_cases h2 : n ≤ 206
    · exact interval_sound (by omega) (by omega) (by omega) h2 (by omega) (by omega) cert_204_206
    · by_cases h3 : n ≤ 209
      · exact interval_sound (by omega) (by omega) (by omega) h3 (by omega) (by omega) cert_207_209
      · exact interval_sound (by omega) (by omega) (by omega) hn212 (by omega) (by omega) cert_210_212

end OMA.P_oeis_a320574_R1_H2_R2_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R2_H2_R1.H1 :=
  OMA.P_oeis_a320574_R1_H2_R2_H2_R1_H1.main_aux
