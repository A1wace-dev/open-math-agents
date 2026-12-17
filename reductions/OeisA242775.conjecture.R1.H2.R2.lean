import OMAReductions.R_OeisA242775_conjecture_R1

/-!
# Witness-based reduction and short-prefix discharge for `OeisA242775.conjecture.R1.H2`

Eliminates `sInf` and `Nat.nth Nat.Prime` from `OeisA242775.conjecture.R1.H2`, proving
`0 < OeisA242775.a n` for every `n > 30` whenever every prime `p ≥ 127` admits a positive
prefix length `k` with `concatThrees k p` prime.

Additionally discharges the three infinite short-prefix families (`k = 1, 2, 3`), splitting
the remaining primes `p ≥ 127` into:
- `H1`: all primes `127 ≤ p ≤ 1000` (advancing the verified range from `n ≤ 30` to `n ≤ 168`);
- `H2`: residual primes `p > 1000` for which `concatThrees k p` is composite for `k = 1, 2, 3`.
-/

namespace OMA.R_OeisA242775_conjecture_R1_H2_R2

open OeisA242775

set_option maxRecDepth 4096 in
private theorem nth_prime_thirty : Nat.nth Nat.Prime 30 = 127 := by
  have hCount : Nat.count Nat.Prime 127 = 30 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  rw [← hCount]
  exact Nat.nth_count (by norm_num)

private lemma a_pos_of_witness {n k : ℕ} (hn : n ≠ 0) (hk : 0 < k)
    (hprime : (concatThrees k (Nat.nth Nat.Prime (n - 1))).Prime) :
    0 < OeisA242775.a n := by
  unfold OeisA242775.a
  rw [if_neg hn]
  exact (Nat.sInf_mem (s := {j : ℕ | 0 < j ∧ (concatThrees j (Nat.nth Nat.Prime (n - 1))).Prime})
    ⟨k, hk, hprime⟩).1

/-- Certified prime-witness range `127 ≤ p ≤ 1000` (indices `31 ≤ n ≤ 168`). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 127 ≤ p → p ≤ 1000 →
    ∃ k : ℕ, 0 < k ∧ (concatThrees k p).Prime

/-- Residual primes above `1000` whose first three prefixes `k = 1, 2, 3` are all composite. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p →
    ¬ (concatThrees 1 p).Prime →
    ¬ (concatThrees 2 p).Prime →
    ¬ (concatThrees 3 p).Prime →
    ∃ k : ℕ, 0 < k ∧ (concatThrees k p).Prime

theorem main : H1 → H2 → OMA.R_OeisA242775_conjecture_R1.H2 := by
  intro hSmall hLarge n hn
  set p := Nat.nth Nat.Prime (n - 1)
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hp127 : 127 ≤ p := by
    rw [← nth_prime_thirty]
    exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega : 30 ≤ n - 1)
  have hwit : ∃ k : ℕ, 0 < k ∧ (concatThrees k p).Prime := by
    by_cases h1 : (concatThrees 1 p).Prime
    · exact ⟨1, by decide, h1⟩
    · by_cases h2 : (concatThrees 2 p).Prime
      · exact ⟨2, by decide, h2⟩
      · by_cases h3 : (concatThrees 3 p).Prime
        · exact ⟨3, by decide, h3⟩
        · by_cases hle : p ≤ 1000
          · exact hSmall p hp hp127 hle
          · exact hLarge p hp (by omega) h1 h2 h3
  obtain ⟨k, hk, hprime⟩ := hwit
  exact a_pos_of_witness (by omega) hk hprime

end OMA.R_OeisA242775_conjecture_R1_H2_R2
