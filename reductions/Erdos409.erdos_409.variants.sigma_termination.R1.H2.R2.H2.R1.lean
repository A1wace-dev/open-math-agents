import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R2

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R1.H2.R2.H2.R1 of step Erdos409.erdos_409.variants.sigma_termination.R1.H2.R2.H2
-- Credit: @A1wace-dev

/-!
# Single-Step Congruence & Composite-Orbit Reduction of `Erdos409` Valuation Drops

`Erdos409.erdos_409.variants.sigma_termination.R1.H2.R2.H2` asks that for every `n > 1`, along the
orbit `x i = (fun m => σ 1 m - 1)^[i] n`, there exists `K : ℕ` such that for all `t ≥ K`
(`T = 2^t`) and every prime `p ≤ T`,
`2 * ((range (T^6)).filter fun i => p^T ∣ (x i / (x i).gcd (x (i + 1)))).card < T^3`.

This reduction simplifies the statement in two ways:
1. **Unconditional discharge of terminating (prime-hitting) orbits**: if `(x j).Prime` for some
   `j`, then `σ 1 (x j) - 1 = x j` freezes the orbit for all `i ≥ j`, forcing
   `x i / gcd(x i, x (i + 1)) = 1` and bounding the drop count by the constant `j` (`< T^3 / 2`
   for large `t`).
2. **Elimination of `gcd`, division, and two-step coupling**: on any composite orbit
   (`∀ i, ¬ (x i).Prime`), once `T > n` we have `p^T ≥ 2^T > n = x 0`, so every drop step has
   `i ≥ 1` and satisfies `p^T ∣ x i = σ 1 (x (i - 1)) - 1`, i.e., `σ 1 (x (i - 1)) % p^T = 1`.
   Shifting `i ↦ i - 1` injects all large-drop steps into the single-step congruence set
   `{j ∈ range (T^6) | σ 1 (x j) % p^T = 1}`.

* `H1`: Verified bridge discharging prime-hitting orbits and transferring the single-step
  congruence bound `H2` to the `gcd`-quotient drop bound.
* `H2`: Single-step congruence rarity bound `2 * |{j < T^6 : σ 1 (x j) % p^T = 1}| < T^3` for
  strictly composite orbits (`∀ i, ¬ (x i).Prime`).
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R2_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Bridge: discharges orbits hitting a prime and transfers the single-step congruence bound
`σ 1 (x j) % p^T = 1` on composite orbits to the `gcd`-quotient drop bound. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < n →
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m - 1)^[i] n
    (∀ i : ℕ, ¬ (x i).Prime) →
    ∃ K : ℕ, ∀ t ≥ K, let T := 2 ^ t
      ∀ p ∈ Nat.primesLE T,
        2 * ((range (T ^ 6)).filter fun j => σ 1 (x j) % p ^ T = 1).card < T ^ 3) →
  (∀ n : ℕ, 1 < n →
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m - 1)^[i] n
    ∃ K : ℕ, ∀ t ≥ K, let T := 2 ^ t
      ∀ p ∈ Nat.primesLE T,
        2 * ((range (T ^ 6)).filter fun i => p ^ T ∣ (x i / (x i).gcd (x (i + 1)))).card < T ^ 3)

/-- Single-step congruence rarity on composite orbits of `m ↦ σ 1 m - 1`: no prime `p ≤ T = 2^t`
satisfies `σ 1 (x j) ≡ 1 (mod p^T)` at `T^3 / 2` or more steps `j < T^6`, for all large `t`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n →
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m - 1)^[i] n
    (∀ i : ℕ, ¬ (x i).Prime) →
    ∃ K : ℕ, ∀ t ≥ K, let T := 2 ^ t
      ∀ p ∈ Nat.primesLE T,
        2 * ((range (T ^ 6)).filter fun j => σ 1 (x j) % p ^ T = 1).card < T ^ 3

theorem main : H1 → H2 →
    OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R2.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R2_H2_R1
