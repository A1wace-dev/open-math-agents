import OMAReductions.R_OeisA234642_conjecture_R1_H2_R1
import Mathlib

-- Reduction OeisA234642.conjecture.R1.H2.R1.H2.R1 of OeisA234642.conjecture.R1.H2.R1.H2
-- Credit: @A1wace-dev

/-
Totient-elimination and infinite-family reduction for `OeisA234642.conjecture.R1.H2.R1.H2`.

This file proves unconditionally:
1. Exact two-prime totient remainder: for any primes `5 <= p < q`, `u = p * q` is odd, `2 < u`,
   and `u % (u.totient / 2) = p + q - 1`.
2. Unconditional infinite non-Goldbach family: every `m = 3^c * q^b` with `c >= 1`, `b >= 1`,
   and prime `q >= 5` is witnessed directly by `u = 3^c * q^(b + 1)`.

This completely eliminates `u`, `Nat.totient`, and `%` from the problem, reducing
`OeisA234642.conjecture.R1.H2.R1.H2` to two pure distinct-prime Goldbach hypotheses:
- `H1`: finite range `1 < m <= 4000` (proved in `proofs/OeisA234642.conjecture.R1.H2.R1.H2.R1.H1.lean`);
- `H2`: tail `m > 4000` outside the unconditionally solved `3^c * q^b` family.
-/

namespace OMA.R_OeisA234642_conjecture_R1_H2_R1_H2_R1

private lemma two_prime_witness {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp5 : 5 ≤ p) (hpq : p < q) :
    Odd (p * q) ∧ 2 < p * q ∧ (p * q) % ((p * q).totient / 2) = p + q - 1 := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hq7 : 7 ≤ q := by
    by_contra hlt
    have hq6 : q = 6 := by omega
    subst hq6
    exact absurd hq (by decide)
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
  have htot : (p * q).totient = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  have heven_p1 : 2 ∣ p - 1 := by
    rcases hp_odd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have h2dvd : 2 ∣ (p - 1) * (q - 1) := dvd_mul_of_dvd_left heven_p1 (q - 1)
  have hhalf : 2 * ((p * q).totient / 2) = (p - 1) * (q - 1) := by
    rw [htot]
    exact Nat.mul_div_cancel' h2dvd
  have hdecomp : p * q = (p + q - 1) + ((p * q).totient / 2) * 2 := by
    have hmul : (p - 1) * (q - 1) + (p + q - 1) = p * q := by
      zify [show 1 ≤ p by omega, show 1 ≤ q by omega, show 1 ≤ p + q by omega]
      ring
    linarith
  have hlt : p + q - 1 < (p * q).totient / 2 := by
    have h2lt : 2 * (p + q - 1) < (p - 1) * (q - 1) := by
      have : (p - 3) * (q - 3) ≥ 2 * 4 := Nat.mul_le_mul (by omega) (by omega)
      zify [show 3 ≤ p by omega, show 3 ≤ q by omega, show 1 ≤ p by omega,
        show 1 ≤ q by omega, show 1 ≤ p + q by omega] at this ⊢
      nlinarith
    omega
  refine ⟨hp_odd.mul hq_odd, by nlinarith, ?_⟩
  nth_rw 1 [hdecomp]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma three_pow_prime_pow_witness {c b q : ℕ}
    (hc : 1 ≤ c) (hb : 1 ≤ b) (hq : Nat.Prime q) (hq5 : 5 ≤ q) :
    Odd (3 ^ c * q ^ (b + 1)) ∧ 2 < 3 ^ c * q ^ (b + 1) ∧
      (3 ^ c * q ^ (b + 1)) % ((3 ^ c * q ^ (b + 1)).totient / 2) = 3 ^ c * q ^ b := by
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have h3_odd : Odd 3 := by decide
  have hu_odd : Odd (3 ^ c * q ^ (b + 1)) := (h3_odd.pow).mul (hq_odd.pow)
  have h3c_ge : 3 ≤ 3 ^ c := Nat.le_self_pow (by omega) 3
  have hqb_pos : 1 ≤ q ^ (b + 1) := Nat.one_le_pow _ _ hq.pos
  have hu_gt2 : 2 < 3 ^ c * q ^ (b + 1) := by nlinarith
  have hcop : Nat.Coprime (3 ^ c) (q ^ (b + 1)) :=
    ((Nat.coprime_primes Nat.prime_three hq).mpr (by omega)).pow c (b + 1)
  have htot : (3 ^ c * q ^ (b + 1)).totient = 2 * (3 ^ (c - 1) * q ^ b * (q - 1)) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_three (by omega),
      Nat.totient_prime_pow hq (by omega)]
    have hb1 : b + 1 - 1 = b := by omega
    rw [hb1]
    ring
  have hhalf : (3 ^ c * q ^ (b + 1)).totient / 2 = 3 ^ (c - 1) * q ^ b * (q - 1) := by
    rw [htot]
    exact Nat.mul_div_right _ (by omega)
  have h3c_split : 3 ^ c = 3 ^ (c - 1) * 3 := by
    conv_lhs => rw [show c = (c - 1) + 1 by omega, pow_succ]
  have hdecomp : 3 ^ c * q ^ (b + 1) =
      3 ^ c * q ^ b + (3 ^ (c - 1) * q ^ b * (q - 1)) * 3 := by
    rw [pow_succ, h3c_split]
    zify [show 1 ≤ q by omega]
    ring
  have hlt : 3 ^ c * q ^ b < 3 ^ (c - 1) * q ^ b * (q - 1) := by
    have hpos : 0 < 3 ^ (c - 1) * q ^ b :=
      Nat.mul_pos (pow_pos (by omega) _) (pow_pos hq.pos _)
    rw [h3c_split]
    have h3lt : 3 < q - 1 := by omega
    calc
      3 ^ (c - 1) * 3 * q ^ b = (3 ^ (c - 1) * q ^ b) * 3 := by ring
      _ < (3 ^ (c - 1) * q ^ b) * (q - 1) := Nat.mul_lt_mul_of_pos_left h3lt hpos
  refine ⟨hu_odd, hu_gt2, ?_⟩
  rw [hhalf, hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- Distinct-prime Goldbach representation for odd non-prime-power `1 < m <= 4000`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 1 < m → m ≤ 4000 → ¬ IsPrimePow m →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5 ≤ p ∧ p < q ∧ p + q = m + 1

/-- Distinct-prime Goldbach tail for odd non-prime-power `m > 4000` outside `3^c * q^b`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 4000 < m → ¬ IsPrimePow m →
    (¬ ∃ c b q : ℕ, 1 ≤ c ∧ 1 ≤ b ∧ Nat.Prime q ∧ 5 ≤ q ∧ m = 3 ^ c * q ^ b) →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5 ≤ p ∧ p < q ∧ p + q = m + 1

/-- Main reduction: `H1` and `H2` imply `OMA.R_OeisA234642_conjecture_R1_H2_R1.H2`. -/
theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 m hm h1m hnpp
  by_cases hfam : ∃ c b q : ℕ, 1 ≤ c ∧ 1 ≤ b ∧ Nat.Prime q ∧ 5 ≤ q ∧ m = 3 ^ c * q ^ b
  · rcases hfam with ⟨c, b, q, hc, hb, hq, hq5, rfl⟩
    exact ⟨3 ^ c * q ^ (b + 1), three_pow_prime_pow_witness hc hb hq hq5⟩
  · have hpair : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5 ≤ p ∧ p < q ∧ p + q = m + 1 := by
      by_cases hle : m ≤ 4000
      · exact h1 m hm h1m hle hnpp
      · exact h2 m hm (by omega) hnpp hfam
    rcases hpair with ⟨p, q, hp, hq, hp5, hpq, hsum⟩
    obtain ⟨hodd, hgt2, hmod⟩ := two_prime_witness hp hq hp5 hpq
    exact ⟨p * q, hodd, hgt2, by omega⟩

end OMA.R_OeisA234642_conjecture_R1_H2_R1_H2_R1
