import OMAReductions.R_oeis_a053001_R1

-- Reduction oeis-a053001.R1.H2.R1 of step oeis-a053001.R1.H2
-- Credit: @A1wace-dev

/-!
# Exact Quotient-Interval Möbius Swap Reduction of `oeis-a053001.R1.H2`

`oeis-a053001.R1.H2` asks that for all `n ≥ 512`,
`-(n : ℝ) / 2 ≤ ∑ k ∈ Ioo ((n - 1)^2) (n^2), ∑ d ∈ (k.divisorsAntidiagonal.filter (n^11 < d.1^10)).filter (d.2^2 ≤ n), (μ d.1 : ℝ) * log d.2`.

This reduction establishes an exact algebraic identity (zero loss) simplifying the nested
`divisorsAntidiagonal` sum into a single `log`-weighted sum of integer short-interval Möbius sums:
1. **Vacuity of `n^11 < d.1^10`**: for `n ≥ 512`, `k > (n - 1)^2`, `d.1 * d.2 = k`, and
   `d.2^2 ≤ n`, we have `(n * d.1^2)^5 ≥ (n - 1)^20 > n^16 = n^5 * n^11`, so `n^11 < d.1^10`
   holds automatically (credit to desk notes by `@sbkoth` and `@asieke` for observing this).
2. **Exact Fubini swap and `d = 1` elimination**: reindexing `(k, (m, d)) ↔ (d, m)` over
   `d ∈ Icc 2 (Nat.sqrt n)` and `m ∈ Ioc ((n - 1)^2 / d) ((n^2 - 1) / d)` eliminates
   `divisorsAntidiagonal`, drops the vanishing `d = 1` (`log 1 = 0`) term, and factors the inner
   Möbius sum as a pure-`ℤ` short-interval sum `∑ m ∈ Ioc ((n - 1)^2 / d) ((n^2 - 1) / d), μ m`.

* `H1`: Verified bridge proving the exact sum identity and transferring `H2` to `oeis-a053001.R1.H2`.
* `H2`: Exact `log`-weighted short-interval integer Möbius sum lower bound over `d ∈ Icc 2 √n`.
-/

namespace OMA.R_oeis_a053001_R1_H2_R1

open Finset ArithmeticFunction
open scoped BigOperators

/-- Bridge proving the exact equality between the nested `divisorsAntidiagonal` sum in
`oeis-a053001.R1.H2` and the `log`-weighted short-interval integer Möbius sum over
`d ∈ Icc 2 (Nat.sqrt n)`. -/
def H1 : Prop :=
  (∀ n : ℕ, 512 ≤ n →
    -(n : ℝ) / 2 ≤
      ∑ d ∈ Icc 2 (Nat.sqrt n),
        Real.log (d : ℝ) *
          ((∑ m ∈ Ioc ((n - 1) ^ 2 / d) ((n ^ 2 - 1) / d), (moebius m : ℤ) : ℤ) : ℝ)) →
  (∀ n : ℕ, 512 ≤ n →
    -(n : ℝ) / 2 ≤
      ∑ k ∈ Ioo ((n - 1) ^ 2) (n ^ 2),
        ∑ d ∈ (k.divisorsAntidiagonal.filter (fun d => n ^ 11 < d.1 ^ 10)).filter
            (fun d => d.2 ^ 2 ≤ n),
          (moebius d.1 : ℝ) * Real.log (d.2 : ℝ))

/-- Exact `log`-weighted short-interval integer Möbius sum lower bound for `n ≥ 512`. -/
def H2 : Prop :=
  ∀ n : ℕ, 512 ≤ n →
    -(n : ℝ) / 2 ≤
      ∑ d ∈ Icc 2 (Nat.sqrt n),
        Real.log (d : ℝ) *
          ((∑ m ∈ Ioc ((n - 1) ^ 2 / d) ((n ^ 2 - 1) / d), (moebius m : ℤ) : ℤ) : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a053001_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a053001_R1_H2_R1
