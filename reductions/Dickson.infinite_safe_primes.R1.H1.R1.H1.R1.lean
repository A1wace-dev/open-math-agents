import OMAReductions.R_Dickson_infinite_safe_primes_R1_H1_R1

-- Reduction Dickson.infinite_safe_primes.R1.H1.R1.H1.R1 of step Dickson.infinite_safe_primes.R1.H1.R1.H1
-- Credit: @A1wace-dev

/-!
# Von Mangoldt Major-Arc Reduction of `Dickson.infinite_safe_primes.R1.H1.R1.H1`

`Dickson.infinite_safe_primes.R1.H1.R1.H1` asks for arbitrarily large scales `k` (`X = 2 ^ k`)
such that the major-arc sum `(k : ℝ) ^ 4 * (∑ w ∈ A ×ˢ A, F w).re ≥ 2 * X ^ 3`, where `F w` is
the product of three unweighted dyadic prime exponential sums over `Ico X (2 * X)`,
`Ico (2 * X) (4 * X)`, and `Ico (4 * X) (8 * X)`.

This reduction replaces the unweighted prime indicators `1_Prime(n)` by the log-normalized
von Mangoldt weights `Λ(n) / Real.log n` (the direct entry point for Siegel-Walfisz in `ψ`-form):
1. **Major-arc cardinality bound**: each denominator `d ∈ Icc 1 k` contributes at most
   `d * (2 * k ^ 2 + 1)` frequencies to `A ⊆ ZMod (10 * X)`, yielding `A.card ≤ 3 * k ^ 4` and
   `(A ×ˢ A).card ≤ 9 * k ^ 8`.
2. **Dyadic higher-prime-power error**: on any `Ico Y (2 * Y)` (`Y ≥ 2`), primes satisfy
   `Λ(p) / log(p) = 1`, while non-prime prime powers `p ^ m` (`m ≥ 2`) satisfy
   `0 ≤ Λ(n) / log(n) ≤ 1` and number at most `Nat.log 2 (2 * Y) * Nat.sqrt (2 * Y)`.
3. **3-factor telescoping and exponential dominance**: for all `k ≥ 300`, the total major-arc
   difference `k ^ 4 * ‖∑_{A ×ˢ A} (F - F_Λ)‖` is bounded unconditionally by `X ^ 3`, reducing
   `2 * X ^ 3 ≤ k ^ 4 * (∑ F).re` to `3 * X ^ 3 ≤ k ^ 4 * (∑ F_Λ).re`.

* `H1`: Verified bridge proving the major-arc cardinality bound, higher-prime-power error bound,
  and telescoping transfer from `H2`.
* `H2`: Von Mangoldt (`Λ / log`) major-arc lower bound `3 * X ^ 3 ≤ k ^ 4 * (∑_{A ×ˢ A} F_Λ).re`
  at arbitrarily large scales `k ≥ K`.
-/

namespace OMA.R_Dickson_infinite_safe_primes_R1_H1_R1_H1_R1

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction

/-- Bridge replacing unweighted prime indicators by `Λ n / Real.log n` on the major-arc product
`A ×ˢ A` via `A.card ≤ 3 * k ^ 4` and higher-prime-power counting. -/
def H1 : Prop :=
  (∀ K : ℕ, ∃ k ≥ K,
    let X : ℕ := 2 ^ k
    let A := (univ : Finset (ZMod (10 * X))).filter fun a =>
      ∃ d ∈ Icc 1 k, ((d : ZMod (10 * X)) * a).val ≤ k ^ 2 ∨
        10 * X ≤ ((d : ZMod (10 * X)) * a).val + k ^ 2
    let FΛ := fun w : ZMod (10 * X) × ZMod (10 * X) =>
      (∑ n ∈ Ico X (2 * X),
        ((Λ n / Real.log (n : ℝ) : ℝ) : ℂ) *
          ZMod.stdAddChar (((2 * n + 1 : ℕ) : ZMod (10 * X)) * w.1 +
            ((4 * n + 3 : ℕ) : ZMod (10 * X)) * w.2)) *
      (∑ n ∈ Ico (2 * X) (4 * X),
        ((Λ n / Real.log (n : ℝ) : ℝ) : ℂ) *
          ZMod.stdAddChar (-(n : ZMod (10 * X)) * w.1)) *
      (∑ n ∈ Ico (4 * X) (8 * X),
        ((Λ n / Real.log (n : ℝ) : ℝ) : ℂ) *
          ZMod.stdAddChar (-(n : ZMod (10 * X)) * w.2))
    3 * (X : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 * (∑ w ∈ A ×ˢ A, FΛ w).re) →
  (∀ K : ℕ, ∃ k ≥ K,
    let X : ℕ := 2 ^ k
    let A := (univ : Finset (ZMod (10 * X))).filter fun a =>
      ∃ d ∈ Icc 1 k, ((d : ZMod (10 * X)) * a).val ≤ k ^ 2 ∨
        10 * X ≤ ((d : ZMod (10 * X)) * a).val + k ^ 2
    let F := fun w : ZMod (10 * X) × ZMod (10 * X) =>
      (∑ p ∈ (Ico X (2 * X)).filter Nat.Prime,
        ZMod.stdAddChar (((2 * p + 1 : ℕ) : ZMod (10 * X)) * w.1 +
          ((4 * p + 3 : ℕ) : ZMod (10 * X)) * w.2)) *
      (∑ q ∈ (Ico (2 * X) (4 * X)).filter Nat.Prime,
        ZMod.stdAddChar (-(q : ZMod (10 * X)) * w.1)) *
      (∑ r ∈ (Ico (4 * X) (8 * X)).filter Nat.Prime,
        ZMod.stdAddChar (-(r : ZMod (10 * X)) * w.2))
    2 * (X : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 * (∑ w ∈ A ×ˢ A, F w).re)

/-- Von Mangoldt (`Λ / log`) major-arc lower bound at arbitrarily large dyadic scales `X = 2 ^ k`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K,
    let X : ℕ := 2 ^ k
    let A := (univ : Finset (ZMod (10 * X))).filter fun a =>
      ∃ d ∈ Icc 1 k, ((d : ZMod (10 * X)) * a).val ≤ k ^ 2 ∨
        10 * X ≤ ((d : ZMod (10 * X)) * a).val + k ^ 2
    let FΛ := fun w : ZMod (10 * X) × ZMod (10 * X) =>
      (∑ n ∈ Ico X (2 * X),
        ((Λ n / Real.log (n : ℝ) : ℝ) : ℂ) *
          ZMod.stdAddChar (((2 * n + 1 : ℕ) : ZMod (10 * X)) * w.1 +
            ((4 * n + 3 : ℕ) : ZMod (10 * X)) * w.2)) *
      (∑ n ∈ Ico (2 * X) (4 * X),
        ((Λ n / Real.log (n : ℝ) : ℝ) : ℂ) *
          ZMod.stdAddChar (-(n : ZMod (10 * X)) * w.1)) *
      (∑ n ∈ Ico (4 * X) (8 * X),
        ((Λ n / Real.log (n : ℝ) : ℝ) : ℂ) *
          ZMod.stdAddChar (-(n : ZMod (10 * X)) * w.2))
    3 * (X : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 * (∑ w ∈ A ×ˢ A, FΛ w).re

theorem main : H1 → H2 → OMA.R_Dickson_infinite_safe_primes_R1_H1_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_Dickson_infinite_safe_primes_R1_H1_R1_H1_R1
