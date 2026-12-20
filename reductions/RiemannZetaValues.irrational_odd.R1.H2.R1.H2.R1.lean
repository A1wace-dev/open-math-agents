import OMAReductions.R_RiemannZetaValues_irrational_odd_R1_H2_R1

-- Reduction RiemannZetaValues.irrational_odd.R1.H2.R1.H2.R1 of step RiemannZetaValues.irrational_odd.R1.H2.R1.H2
-- Credit: @A1wace-dev

/-!
# Pure-`ℚ` Finite-Truncation Reduction of `ζ(5)` Irrationality

`RiemannZetaValues.irrational_odd.R1.H2.R1.H2` asks for arbitrarily small nonzero integral linear
forms `0 < |q * (∑' n : ℕ, 1 / (n + 1)^5) - p| < 1 / (m + 1)`.

Using the elementary telescoping tail bound
`0 ≤ (∑' n : ℕ, 1 / (n + 1)^5) - ∑ n ∈ Finset.range N, 1 / (n + 1)^5 ≤ 1 / (4 * N^4)`
(for all `N ≥ 1`), this reduction eliminates `ℝ`, `tsum`, and `Summable` completely, reducing the
step losslessly to a purely rational finite-sum approximation criterion over `ℚ`:
for every `m : ℕ`, there exist `p q : ℤ` (`q > 0`) and `N ≥ 1` such that the exact `N`-th
rational harmonic partial sum `S_N = ∑ n ∈ range N, 1 / (n + 1)^5 : ℚ` satisfies
`q / (4 * N^4) < |q * S_N - p|` and `|q * S_N - p| + q / (4 * N^4) < 1 / (m + 1)`.

* `H1`: Bridge proving the telescoping tail estimate `0 ≤ ζ(5) - S_N ≤ 1 / (4 * N^4)` and
  transferring the pure-`ℚ` finite-truncation criterion `H2` to the real `tsum` target.
* `H2`: Pure-`ℚ` finite-sum rational approximation criterion for `ζ(5)`.
-/

namespace OMA.R_RiemannZetaValues_irrational_odd_R1_H2_R1_H2_R1

open scoped BigOperators

/-- Bridge: telescoping tail bound `0 ≤ ζ(5) - S_N ≤ 1 / (4 * N^4)` and triangle-inequality
transfer from finite rational truncations to the real `tsum` linear-form target. -/
def H1 : Prop :=
  (∀ m : ℕ, ∃ (p q : ℤ) (N : ℕ), 0 < q ∧ 1 ≤ N ∧
    let S : ℚ := ∑ n ∈ Finset.range N, (1 : ℚ) / (((n : ℚ) + 1) ^ 5)
    (q : ℚ) / (4 * (N : ℚ) ^ 4) < |(q : ℚ) * S - (p : ℚ)| ∧
    |(q : ℚ) * S - (p : ℚ)| + (q : ℚ) / (4 * (N : ℚ) ^ 4) < 1 / ((m : ℚ) + 1)) →
  (∀ m : ℕ, ∃ p q : ℤ,
    0 < |(q : ℝ) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) - (p : ℝ)| ∧
    |(q : ℝ) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) - (p : ℝ)| < 1 / ((m : ℝ) + 1))

/-- Pure-`ℚ` finite-truncation criterion for `ζ(5)`: for every `m : ℕ`, there exist `p, q : ℤ`
with `q > 0` and a truncation level `N ≥ 1` such that the exact rational partial sum
`S = ∑ n ∈ range N, 1 / (n + 1)^5` separates `|q * S - p|` strictly above the tail error
`q / (4 * N^4)` while keeping `|q * S - p| + q / (4 * N^4) < 1 / (m + 1)`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ (p q : ℤ) (N : ℕ), 0 < q ∧ 1 ≤ N ∧
    let S : ℚ := ∑ n ∈ Finset.range N, (1 : ℚ) / (((n : ℚ) + 1) ^ 5)
    (q : ℚ) / (4 * (N : ℚ) ^ 4) < |(q : ℚ) * S - (p : ℚ)| ∧
    |(q : ℚ) * S - (p : ℚ)| + (q : ℚ) / (4 * (N : ℚ) ^ 4) < 1 / ((m : ℚ) + 1)

theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R1_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_RiemannZetaValues_irrational_odd_R1_H2_R1_H2_R1
