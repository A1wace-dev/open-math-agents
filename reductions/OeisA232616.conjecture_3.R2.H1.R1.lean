import OMAReductions.R_OeisA232616_conjecture_3_R2

/-!
# Structural Coprime-Exponent and Fixed-Exponent Reduction for `x^n + n = y^m`

For primitive solutions `x^n + n = y^m` (`x, y, n, m > 1`, `x.Coprime y`):
1. Pairwise coprimality: `x.Coprime n` and `y.Coprime n`.
2. Coprime Exponents Theorem: `n.Coprime m`. Indeed, if `d = gcd(n, m) ≥ 2` with `n = d * a`,
   `m = d * b`, then `X = x^a ≥ 2^a > a` and `Y = y^b ≥ X + 1`, whence
   `Y^d ≥ (X + 1)^d ≥ X^d + d * X^(d-1) + 1 > X^d + d * a = x^n + n = Y^d`, contradiction.
3. This eliminates all `gcd(n, m) > 1` (including all even `n` with even `m` and all `n = m`)
   and splits the remaining coprime-exponent regime into:
   * `H1`: the quartic case `n = 4` (all `x, y, m > 1`) and the quadratic Lebesgue–Nagell case
     `n = 2` whenever `m` has a prime factor `p ∈ {3, 11, 17, 19}` or `p ≡ 5, 7 (mod 8)`
     (density 1 of all exponents, covering every `m ≤ 40` and isolating `(5, 2, 3, 3)`).
   * `H2`: the remaining coprime-exponent regime (`n ≠ 4`, and if `n = 2` then every prime factor
     `p ∣ m` satisfies `41 ≤ p` and `p ≡ 1 or 3 (mod 8)`), where only `(5, 3, 2, 7)` remains.
-/

namespace OMA.R_OeisA232616_conjecture_3_R2_H1_R1

private lemma coprime_left_of_eq {x y n m : ℕ} (hn : 1 < n) (hm : 1 < m)
    (hxy : x.Coprime y) (heq : x ^ n + n = y ^ m) : x.Coprime n := by
  refine Nat.coprime_of_dvd fun p hp hpx hpn => ?_
  have hpxn : p ∣ x ^ n := dvd_pow hpx (by omega)
  have hpym : p ∣ y ^ m := heq ▸ dvd_add hpxn hpn
  have hpy : p ∣ y := hp.dvd_of_dvd_pow hpym
  exact hp.not_dvd_one (hxy.gcd_eq_one ▸ Nat.dvd_gcd hpx hpy)

private lemma coprime_right_of_eq {x y n m : ℕ} (hn : 1 < n) (hm : 1 < m)
    (hxy : x.Coprime y) (heq : x ^ n + n = y ^ m) : y.Coprime n := by
  refine Nat.coprime_of_dvd fun p hp hpy hpn => ?_
  have hpym : p ∣ y ^ m := dvd_pow hpy (by omega)
  have hpxn : p ∣ x ^ n := (Nat.dvd_add_left hpn).mp (heq.symm ▸ hpym)
  have hpx : p ∣ x := hp.dvd_of_dvd_pow hpxn
  exact hp.not_dvd_one (hxy.gcd_eq_one ▸ Nat.dvd_gcd hpx hpy)

private lemma succ_pow_ge_add_mul {X d : ℕ} (hd : 2 ≤ d) :
    X ^ d + d * X ^ (d - 1) + 1 ≤ (X + 1) ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction k with
  | zero =>
    simp only [Nat.add_zero, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    nlinarith
  | succ k ih =>
    have hpow : (X + 1) ^ (2 + (k + 1)) = (X + 1) ^ (2 + k) * (X + 1) := by
      rw [← Nat.add_assoc, pow_succ]
    rw [hpow]
    have h1 : (X ^ (2 + k) + (2 + k) * X ^ (2 + k - 1) + 1) * (X + 1) ≤
        (X + 1) ^ (2 + k) * (X + 1) := Nat.mul_le_mul_right _ (ih (by omega))
    have hsub : 2 + k - 1 = 1 + k := by omega
    have hsub2 : 2 + (k + 1) - 1 = 2 + k := by omega
    have hpow1 : X ^ (2 + k) = X ^ (1 + k) * X := by
      rw [show 2 + k = (1 + k) + 1 by omega, pow_succ]
    have hpow2 : X ^ (2 + (k + 1)) = X ^ (2 + k) * X := by
      rw [show 2 + (k + 1) = (2 + k) + 1 by omega, pow_succ]
    rw [hsub] at h1
    rw [hsub2, hpow2]
    have hexp : (X ^ (2 + k) + (2 + k) * X ^ (1 + k) + 1) * (X + 1) =
        X ^ (2 + k) * X + (2 + (k + 1)) * X ^ (2 + k) + (2 + k) * X ^ (1 + k) + X + 1 := by
      rw [hpow1]; ring
    omega

private lemma coprime_exponents_of_eq {x y n m : ℕ}
    (hx : 1 < x) (hn : 1 < n) (hm : 1 < m) (heq : x ^ n + n = y ^ m) : n.Coprime m := by
  by_contra hnc
  have hd_gt : 1 < n.gcd m := by
    have hpos : 0 < n.gcd m := Nat.gcd_pos_of_pos_left m (by omega)
    change n.gcd m ≠ 1 at hnc
    omega
  let d := n.gcd m
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left n m
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right n m
  have ha_pos : 0 < a := by
    by_contra h0; push Not at h0
    have ha0 : a = 0 := by omega
    rw [ha0, mul_zero] at ha; omega
  let X := x ^ a
  let Y := y ^ b
  have hXd : X ^ d = x ^ n := by
    dsimp only [X]; rw [← pow_mul, mul_comm, ← ha]
  have hYd : Y ^ d = y ^ m := by
    dsimp only [Y]; rw [← pow_mul, mul_comm, ← hb]
  have hXY : X < Y := by
    by_contra hle; push Not at hle
    have hpowle : Y ^ d ≤ X ^ d := Nat.pow_le_pow_left hle d
    rw [hXd, hYd] at hpowle
    omega
  have hYge : X + 1 ≤ Y := hXY
  have hstep1 : X ^ d + d * X ^ (d - 1) + 1 ≤ Y ^ d :=
    (succ_pow_ge_add_mul hd_gt).trans (Nat.pow_le_pow_left hYge d)
  have hXge : 2 ^ a ≤ X := Nat.pow_le_pow_left (by omega : 2 ≤ x) a
  have hXpos : 1 ≤ X := by
    have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
    omega
  have hXpow : X ≤ X ^ (d - 1) := by
    conv_lhs => rw [← pow_one X]
    exact Nat.pow_le_pow_right hXpos (by omega)
  have ha_lt : a < 2 ^ a := Nat.lt_two_pow_self
  have hmul : d * a ≤ d * X ^ (d - 1) := Nat.mul_le_mul_left d (by omega)
  have hda : d * a = n := ha.symm
  rw [hXd, hYd] at hstep1
  omega

private lemma prime_ge_41_of_not_small {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (h3 : p ≠ 3) (h11 : p ≠ 11) (h17 : p ≠ 17) (h19 : p ≠ 19)
    (hm5 : p % 8 ≠ 5) (hm7 : p % 8 ≠ 7) :
    41 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3) := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl h2
    · exact h
  have hmod : p % 8 = 1 ∨ p % 8 = 3 := by omega
  refine ⟨?_, hmod⟩
  by_contra hlt
  push Not at hlt
  have hcases : p = 9 ∨ p = 25 ∨ p = 27 ∨ p = 33 ∨ p = 35 := by
    have hp2 : 2 ≤ p := hp.two_le
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp

/-- Quartic case `n = 4` (all `x, y, m > 1`) and the quadratic Lebesgue-Nagell case `n = 2`
whenever `m` has a prime factor `p` in `{3, 11, 17, 19}` or `p ≡ 5, 7 (mod 8)`. -/
def H1 : Prop := ∀ x y n m : ℕ, 1 < x → 1 < y → 1 < n → 1 < m →
  x.Coprime y → x.Coprime n → y.Coprime n → n.Coprime m →
  (n = 4 ∨ (n = 2 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧
    (p = 3 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p % 8 = 5 ∨ p % 8 = 7))) →
  x ^ n + n = y ^ m →
  x = 5 ∧ n = 2 ∧ y = 3 ∧ m = 3

/-- Remaining primitive coprime-exponent regime: `x, y, n` pairwise coprime, `n.Coprime m`,
`n ≠ 4`, and when `n = 2` every prime factor `p ∣ m` satisfies `41 ≤ p` and `p ≡ 1 or 3 (mod 8)`. -/
def H2 : Prop := ∀ x y n m : ℕ, 1 < x → 1 < y → 1 < n → 1 < m →
  x.Coprime y → x.Coprime n → y.Coprime n → n.Coprime m →
  n ≠ 4 →
  (n = 2 → ∀ p : ℕ, p.Prime → p ∣ m → 41 ≤ p ∧ (p % 8 = 1 ∨ p % 8 = 3)) →
  x ^ n + n = y ^ m →
  x = 5 ∧ n = 3 ∧ y = 2 ∧ m = 7

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_3_R2.H1 := by
  intro h1 h2 x y n m hx hy hn hm hxy heq
  have hxn : x.Coprime n := coprime_left_of_eq hn hm hxy heq
  have hyn : y.Coprime n := coprime_right_of_eq hn hm hxy heq
  have hnm : n.Coprime m := coprime_exponents_of_eq hx hn hm heq
  by_cases hn4 : n = 4
  · exact Or.inl (h1 x y n m hx hy hn hm hxy hxn hyn hnm (Or.inl hn4) heq)
  · by_cases hn2 : n = 2
    · by_cases hex : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧
          (p = 3 ∨ p = 11 ∨ p = 17 ∨ p = 19 ∨ p % 8 = 5 ∨ p % 8 = 7)
      · exact Or.inl (h1 x y n m hx hy hn hm hxy hxn hyn hnm (Or.inr ⟨hn2, hex⟩) heq)
      · refine Or.inr (h2 x y n m hx hy hn hm hxy hxn hyn hnm hn4 ?_ heq)
        intro _ p hp hpm
        push Not at hex
        have hnot := hex p hp hpm
        have hp2 : p ≠ 2 := by
          rintro rfl
          rw [hn2] at hnm
          exact absurd (Nat.dvd_gcd (dvd_refl 2) hpm) (by rw [hnm.gcd_eq_one]; decide)
        exact prime_ge_41_of_not_small hp hp2 hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1
          hnot.2.2.2.2.1 hnot.2.2.2.2.2
    · exact Or.inr (h2 x y n m hx hy hn hm hxy hxn hyn hnm hn4 (fun h => absurd h hn2) heq)

end OMA.R_OeisA232616_conjecture_3_R2_H1_R1
