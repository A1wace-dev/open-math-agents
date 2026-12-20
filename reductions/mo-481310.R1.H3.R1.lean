import OMAReductions.R_mo_481310_R1

-- Reduction mo-481310.R1.H3.R1 of step mo-481310.R1.H3
-- Credit: @A1wace-dev

/-!
# Prime-Free Overshoot & Spike-Weight Reduction of `mo-481310.R1.H3`

`mo-481310.R1.H3` asks, for every threshold `T : ℕ`, for a cutoff `N ≥ T` and a finite prime
cover `Q : Finset ℕ` such that:
1. `300000 * ((Icc 1 N) \ (Icc 1 N).image a).card ≤ N`,
2. `10000000 * Nat.log 2 N * Q.card ≤ N`, and
3. every prime `p > (3 / 2) * N` dividing some `a i` (`i ∈ Icc 1 N`) lies in `Q`.

This reduction eliminates `Q`, all prime/divisibility conditions, and the image-complement hole
count completely:
1. **Exact hole-overshoot identity**: because `a` is positive and injective on `Icc 1 N`,
   `((Icc 1 N) \ (Icc 1 N).image a).card = ((Icc 1 N).filter (fun i => N < a i)).card`.
2. **Spike localization & quadratic-cap collapse**: setting
   `Q = (Icc 1 N).biUnion (fun i => (a i).primeFactors.filter (fun p => 3 * N < 2 * p))`,
   terms with `2 * a i ≤ 3 * N` contribute `0` primes; mid-spikes with
   `3 * N < 2 * a i ∧ 4 * a i ≤ 9 * N ^ 2` have at most `1` prime factor `p > (3 / 2) * N`;
   and giant-spikes with `9 * N ^ 2 < 4 * a i` have at most `Nat.log 2 (a i)` prime factors.

* `H1`: Verified bridge proving the hole-overshoot identity and prime-cover cardinality bound.
* `H2`: Pure value-distribution bound on overshoots (`N < a i`), mid-spikes
  (`3 * N < 2 * a i ≤ (9 / 2) * N ^ 2`), and giant-spike `Nat.log 2` weights, with no `Q` or
  primality predicates.
-/

namespace OMA.R_mo_481310_R1_H3_R1

open Finset
open scoped BigOperators
open OMA.S_mo_481310 (Eligible)

/-- Bridge: hole-overshoot bijection plus prime-cover construction bounding `Q.card` by the
mid-spike count plus giant-spike `Nat.log 2` sum. -/
def H1 : Prop :=
  (∀ a : ℕ → ℕ, a 1 = 1 →
    (∀ i, 1 ≤ i → IsLeast {y | Eligible a i y} (a (i + 1))) →
    ∀ T : ℕ, ∃ N ≥ T,
      300000 * ((Icc 1 N).filter (fun i => N < a i)).card ≤ N ∧
      10000000 * Nat.log 2 N *
        (((Icc 1 N).filter (fun i => 3 * N < 2 * a i ∧ 4 * a i ≤ 9 * N ^ 2)).card +
          ∑ i ∈ (Icc 1 N).filter (fun i => 9 * N ^ 2 < 4 * a i), Nat.log 2 (a i)) ≤ N) →
  (∀ a : ℕ → ℕ, a 1 = 1 →
    (∀ i, 1 ≤ i → IsLeast {y | Eligible a i y} (a (i + 1))) →
    ∀ T : ℕ, ∃ N ≥ T, ∃ Q : Finset ℕ,
      300000 * ((Icc 1 N) \ (Icc 1 N).image a).card ≤ N ∧
      10000000 * Nat.log 2 N * Q.card ≤ N ∧
      ∀ i ∈ Icc 1 N, ∀ p : ℕ, p.Prime → 3 * N < 2 * p → p ∣ a i → p ∈ Q)

/-- Prime-free overshoot and spike-weight bound at arbitrarily large cutoffs `N ≥ T`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 1 = 1 →
    (∀ i, 1 ≤ i → IsLeast {y | Eligible a i y} (a (i + 1))) →
    ∀ T : ℕ, ∃ N ≥ T,
      300000 * ((Icc 1 N).filter (fun i => N < a i)).card ≤ N ∧
      10000000 * Nat.log 2 N *
        (((Icc 1 N).filter (fun i => 3 * N < 2 * a i ∧ 4 * a i ≤ 9 * N ^ 2)).card +
          ∑ i ∈ (Icc 1 N).filter (fun i => 9 * N ^ 2 < 4 * a i), Nat.log 2 (a i)) ≤ N

theorem main : H1 → H2 → OMA.R_mo_481310_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_mo_481310_R1_H3_R1
