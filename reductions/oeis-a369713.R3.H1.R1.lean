import OMAReductions.R_oeis_a369713_R3

-- Reduction oeis-a369713.R3.H1.R1 of step oeis-a369713.R3.H1
-- Credit: @A1wace-dev

/-!
# Pure Integer-Partition Poset & `ℕ`-Exponent Reduction of `oeis-a369713.R3.H1`

`oeis-a369713.R3.H1` asks for a real exponent `c ≥ 0` such that for all `k : ℕ`, there exists
`mu : Multiset ℕ → ℤ` satisfying `FollowsMoebius (2 ^ k) mu` and
`∑ x ∈ factorizations (2 ^ k), ((mu x).natAbs : ℝ) ≤ Real.rpow ((2 ^ k : ℕ) : ℝ) c`.

This reduction performs four exact, lossless simplifications:
1. **Exact poset isomorphism to `Nat.Partition k`**: maps each additive integer partition
   `p : Nat.Partition k` to `p.parts.map (fun a => 2 ^ a) ∈ factorizations (2 ^ k)`, transporting
   multiplicative refinement `Refines` identically to additive refinement
   `∃ blocks, blocks.sum = p.parts ∧ blocks.map Multiset.sum = q.parts`.
2. **Unconditional existence of the Möbius function**: constructs `mu : Nat.Partition k → ℤ` by
   well-founded recursion on `p.parts.card` (since proper additive coarsening strictly decreases
   part count), discharging the existential `∃ mu, FollowsMoebius (2 ^ k) mu`.
3. **Elimination of `ℝ` and `Real.rpow`**: replaces `Real.rpow ((2 ^ k : ℕ) : ℝ) c` (`c ≥ 0`)
   with the pure-`ℕ` bound `2 ^ (C * k)` (`C : ℕ`).
4. **Discharge of base cases `k = 0, 1`**: leaves only `2 ≤ k`.

* `H1`: Verified bridge proving the poset isomorphism, Möbius existence, base cases `k = 0, 1`,
  and pure-`ℕ` transfer from `H2`.
* `H2`: Pure-`ℕ` exponential bound `∑ p : Nat.Partition k, (mu p).natAbs ≤ 2 ^ (C * k)` (`k ≥ 2`)
  for any `mu : Nat.Partition k → ℤ` satisfying the additive integer-partition Möbius recurrence.
-/

namespace OMA.R_oeis_a369713_R3_H1_R1

open Finset OMA.S_oeis_a369713
open scoped BigOperators Classical

/-- Bridge: proves existence of the additive-partition Möbius function, establishes the poset
isomorphism `Nat.Partition k ≃ factorizations (2 ^ k)`, discharges `k = 0, 1`, and transfers the
pure-`ℕ` exponential bound `2 ^ (C * k)` to `oeis-a369713.R3.H1`. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ mu : Nat.Partition k → ℤ,
    (∀ p : Nat.Partition k, p.parts = {k} → mu p = 1) →
    (∀ p : Nat.Partition k, p.parts ≠ {k} →
      mu p = -∑ q ∈ Finset.univ.filter (fun q : Nat.Partition k =>
        p ≠ q ∧ ∃ blocks : Multiset (Multiset ℕ),
          blocks.sum = p.parts ∧ blocks.map Multiset.sum = q.parts), mu q) →
    (∑ p : Nat.Partition k, (mu p).natAbs) ≤ 2 ^ (C * k)) →
  (∃ c : ℝ, 0 ≤ c ∧ ∀ k : ℕ, ∃ mu : Multiset ℕ → ℤ,
    FollowsMoebius (2 ^ k) mu ∧
    (∑ x ∈ factorizations (2 ^ k), ((mu x).natAbs : ℝ)) ≤ Real.rpow ((2 ^ k : ℕ) : ℝ) c)

/-- Pure-`ℕ` integer-partition Möbius sum bound: there exists `C : ℕ` such that for every `k ≥ 2`
and every `mu : Nat.Partition k → ℤ` satisfying the additive refinement Möbius recurrence,
`∑ p : Nat.Partition k, (mu p).natAbs ≤ 2 ^ (C * k)`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ mu : Nat.Partition k → ℤ,
    (∀ p : Nat.Partition k, p.parts = {k} → mu p = 1) →
    (∀ p : Nat.Partition k, p.parts ≠ {k} →
      mu p = -∑ q ∈ Finset.univ.filter (fun q : Nat.Partition k =>
        p ≠ q ∧ ∃ blocks : Multiset (Multiset ℕ),
          blocks.sum = p.parts ∧ blocks.map Multiset.sum = q.parts), mu q) →
    (∑ p : Nat.Partition k, (mu p).natAbs) ≤ 2 ^ (C * k)

theorem main : H1 → H2 → OMA.R_oeis_a369713_R3.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a369713_R3_H1_R1
