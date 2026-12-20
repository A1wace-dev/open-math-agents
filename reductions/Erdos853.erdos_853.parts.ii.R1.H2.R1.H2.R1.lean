import OMAReductions.R_Erdos853_erdos_853_parts_ii_R1_H2_R1

-- Reduction Erdos853.erdos_853.parts.ii.R1.H2.R1.H2.R1 of step Erdos853.erdos_853.parts.ii.R1.H2.R1.H2
-- Credit: @A1wace-dev

/-!
# Pure Consecutive-Prime First-Occurrence Exponential Reduction of Erdős 853(ii)

`Erdos853.erdos_853.parts.ii.R1.H2.R1.H2` asks that for every `M : ℕ`, there exists `N : ℕ`
such that at every index `n ≥ N` where `g = primeGap (n + 1)` is the first occurrence of a
positive even prime gap completing all smaller even gaps `2, 4, ..., g - 2`, we have
`M * (Nat.log 2 n + 1) ≤ g`.

This reduction eliminates `primeGap`, `Nat.nth Nat.Prime`, `Nat.log 2`, and the outer index
threshold `N` completely, replacing them with a pure consecutive-prime exponential bound
quantified over the gap half-size `k ≥ K`:
1. Each positive even gap `2 * k` has at most one first-occurrence index `n`, so all finitely
   many gap sizes `k < K` occupy finitely many indices bounded by a single `N`.
2. Using `n < Nat.nth Nat.Prime (n + 1) = p`, the consecutive-prime bound `p < 2 ^ (2 * k / M)`
   yields `Nat.log 2 n + 1 ≤ 2 * k / M`, hence `M * (Nat.log 2 n + 1) ≤ 2 * k`.

* `H1`: Bridge transferring the consecutive-prime first-occurrence bound `H2` to
  `OMA.R_Erdos853_erdos_853_parts_ii_R1_H2_R1.H2`.
* `H2`: Pure consecutive-prime exponential bound `p < 2 ^ (2 * k / M)` for every sufficiently
  large completing first-occurrence even gap `2 * k` (`k ≥ K`).
-/

namespace OMA.R_Erdos853_erdos_853_parts_ii_R1_H2_R1_H2_R1

open Erdos853

/-- Bridge: uniqueness of first-occurrence indices, bijection between `primeGap` and consecutive
primes, and `n < p < 2 ^ (2 * k / M) → M * (Nat.log 2 n + 1) ≤ 2 * k`. -/
def H1 : Prop :=
  (∀ M : ℕ, 0 < M → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ p : ℕ,
    p.Prime → (p + 2 * k).Prime → (∀ m : ℕ, p < m → m < p + 2 * k → ¬ m.Prime) →
    (∀ p' : ℕ, p' < p → p'.Prime → (p' + 2 * k).Prime →
      ∃ m : ℕ, p' < m ∧ m < p' + 2 * k ∧ m.Prime) →
    (∀ j : ℕ, 1 ≤ j → j < k → ∃ p' : ℕ, p' < p ∧
      p'.Prime ∧ (p' + 2 * j).Prime ∧ ∀ m : ℕ, p' < m → m < p' + 2 * j → ¬ m.Prime) →
    p < 2 ^ (2 * k / M)) →
  (∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let g := primeGap (n + 1)
    0 < g → g % 2 = 0 →
      (∀ i ≤ n, primeGap i ≠ g) →
      (∀ t < g, 0 < t → t % 2 = 0 → ∃ i ≤ n, primeGap i = t) →
      M * (Nat.log 2 n + 1) ≤ g)

/-- Pure consecutive-prime exponential bound at completing first-occurrence even gaps `2 * k`:
for every `M > 0`, there exists `K : ℕ` such that whenever `k ≥ K` and `(p, p + 2 * k)` is the
first consecutive prime pair of gap `2 * k` with every smaller positive even gap `2 * j` (`j < k`)
already occurring below `p`, we have `p < 2 ^ (2 * k / M)`. -/
def H2 : Prop :=
  ∀ M : ℕ, 0 < M → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ p : ℕ,
    p.Prime → (p + 2 * k).Prime → (∀ m : ℕ, p < m → m < p + 2 * k → ¬ m.Prime) →
    (∀ p' : ℕ, p' < p → p'.Prime → (p' + 2 * k).Prime →
      ∃ m : ℕ, p' < m ∧ m < p' + 2 * k ∧ m.Prime) →
    (∀ j : ℕ, 1 ≤ j → j < k → ∃ p' : ℕ, p' < p ∧
      p'.Prime ∧ (p' + 2 * j).Prime ∧ ∀ m : ℕ, p' < m → m < p' + 2 * j → ¬ m.Prime) →
    p < 2 ^ (2 * k / M)

theorem main : H1 → H2 → OMA.R_Erdos853_erdos_853_parts_ii_R1_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos853_erdos_853_parts_ii_R1_H2_R1_H2_R1
