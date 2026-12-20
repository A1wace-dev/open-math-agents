import OMAReductions.R_mo_230163_R1

-- Reduction mo-230163.R1.H2.R1 of step mo-230163.R1.H2
-- Credit: @A1wace-dev

/-!
# Disjoint Squarefree Close-Ratio Reduction of `mo-230163.R1.H2`

`mo-230163.R1.H2` asks for `K > 0` and `R₀` such that for all `R ≥ R₀`,
`∑_{A, B ⊆ range R, A ≠ B} (max (3^(-R)) |∑_{j ∈ A} log p_j - ∑_{j ∈ B} log p_j|)⁻¹ ≤ K * 6^R`.

This reduction performs four exact/lossless simplifications:
1. **Shared-prime cancellation**: writing `X = A \ B`, `Y = B \ A`, `C = A ∩ B` cancels all
   common primes `j ∈ C`, collapsing the `4^R` ordered pairs to disjoint pairs `(X, Y)` with
   exact multiplicity `2 ^ (R - |X| - |Y|)`.
2. **Symmetry & unique prime factorization**: for disjoint nonempty `(X, Y)`, the primorial
   products `a = ∏_{j ∈ X} p_j` and `b = ∏_{j ∈ Y} p_j` are distinct, so symmetry in `(X, Y)`
   restricts the sum to `b < a` (factor `2`), eliminating `abs`.
3. **Elimination of `Real.log`**: for `0 < b < a`, the elementary inequality
   `(a - b) / a ≤ log(a / b)` replaces `(max (3^(-R)) |log(a/b)|)⁻¹` by
   `min (3^R) (a / (a - b))` (lossless up to a factor of `3` on close pairs).
4. **Unconditional discharge of well-separated pairs**: every pair with
   `(a - b) / a ≥ (2 / 3)^R` has weight `≤ (3 / 2)^R`, so all such pairs together contribute
   at most `4^R * (3 / 2)^R = 6^R` for every `R : ℕ`.

* `H1`: Bridge proving the four-step reduction from `H2` (with constant `2 * K + 1`).
* `H2`: Pure `Real.log`-free, `abs`-free close-ratio bound on coprime `p_R`-smooth squarefree
  pairs `b < a` satisfying `3^R * (a - b) < 2^R * a`.
-/

namespace OMA.R_mo_230163_R1_H2_R1

open scoped BigOperators

/-- Bridge: exact shared-prime factorization, `(X, Y)` symmetry via unique prime factorization,
`Real.log` elimination via `(a - b) / a ≤ log(a / b)`, and unconditional `≤ 6^R` discharge of all
well-separated pairs with `2^R * a ≤ 3^R * (a - b)`. -/
def H1 : Prop :=
  (∃ K : ℝ, 0 < K ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
    (∑ X ∈ (Finset.range R).powerset,
      ∑ Y ∈ ((Finset.range R).powerset.filter (fun Y =>
        Disjoint X Y ∧
        (∏ j ∈ Y, Nat.nth Nat.Prime j) < (∏ j ∈ X, Nat.nth Nat.Prime j) ∧
        3 ^ R * ((∏ j ∈ X, Nat.nth Nat.Prime j) - (∏ j ∈ Y, Nat.nth Nat.Prime j)) <
          2 ^ R * (∏ j ∈ X, Nat.nth Nat.Prime j))),
      (2 : ℝ) ^ (R - X.card - Y.card) *
        min ((3 : ℝ) ^ R)
          ((∏ j ∈ X, Nat.nth Nat.Prime j : ℝ) /
            ((∏ j ∈ X, Nat.nth Nat.Prime j : ℝ) - (∏ j ∈ Y, Nat.nth Nat.Prime j : ℝ))))
      ≤ K * (6 : ℝ) ^ R) →
  (∃ K : ℝ, 0 < K ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
    (∑ A ∈ (Finset.range R).powerset, ∑ B ∈ ((Finset.range R).powerset.erase A),
      (max ((3 : ℝ) ^ R)⁻¹
        |(∑ j ∈ A, Real.log (Nat.nth Nat.Prime j : ℝ)) -
          (∑ j ∈ B, Real.log (Nat.nth Nat.Prime j : ℝ))|)⁻¹) ≤ K * (6 : ℝ) ^ R)

/-- Pure `Real.log`-free close-ratio bound over disjoint prime-index subsets `X, Y ⊆ range R`
with `b < a` and `3^R * (a - b) < 2^R * a`, where `a = ∏_{j ∈ X} p_j`, `b = ∏_{j ∈ Y} p_j`. -/
def H2 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
    (∑ X ∈ (Finset.range R).powerset,
      ∑ Y ∈ ((Finset.range R).powerset.filter (fun Y =>
        Disjoint X Y ∧
        (∏ j ∈ Y, Nat.nth Nat.Prime j) < (∏ j ∈ X, Nat.nth Nat.Prime j) ∧
        3 ^ R * ((∏ j ∈ X, Nat.nth Nat.Prime j) - (∏ j ∈ Y, Nat.nth Nat.Prime j)) <
          2 ^ R * (∏ j ∈ X, Nat.nth Nat.Prime j))),
      (2 : ℝ) ^ (R - X.card - Y.card) *
        min ((3 : ℝ) ^ R)
          ((∏ j ∈ X, Nat.nth Nat.Prime j : ℝ) /
            ((∏ j ∈ X, Nat.nth Nat.Prime j : ℝ) - (∏ j ∈ Y, Nat.nth Nat.Prime j : ℝ))))
      ≤ K * (6 : ℝ) ^ R

theorem main : H1 → H2 → OMA.R_mo_230163_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_mo_230163_R1_H2_R1
