import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R1

/-
# Reduction of `Erdos542.erdos_542.variants.one_add_little_o.R1.H3`

Splits `H3` into two regimes:
- `H1`: sets `A` that either lie in the quarter-range `(n / 4, n]` (`∀ a ∈ A, n < 4 * a`)
  or have small cardinality `A.card * (Nat.log 2 n + 1) ≤ n` (which in particular covers
  all sets with `∀ a ∈ A, a * (Nat.log 2 n + 1) ≤ n`).
- `H2`: remaining sets `A` with at least one element `a ≤ n / 4` and cardinality
  `A.card > n / (Nat.log 2 n + 1)`.
-/

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H3_R2

open OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1

/-- Quarter-range sets `A ⊆ (n / 4, n]` and small-cardinality sets `|A| * (log₂ n + 1) ≤ n`. -/
def H1 : Prop :=
  ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → (∀ a ∈ A, n < a * a) →
      ((∀ a ∈ A, n < 4 * a) ∨ A.card * (Nat.log 2 n + 1) ≤ n) →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n

/-- Remaining sets with an element `≤ n / 4` and cardinality exceeding `n / (log₂ n + 1)`. -/
def H2 : Prop :=
  ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → (∀ a ∈ A, n < a * a) →
      (∃ a ∈ A, 4 * a ≤ n) → n < A.card * (Nat.log 2 n + 1) →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1.H3 := by
  rintro ⟨o1, ho1, h1⟩ ⟨o2, ho2, h2⟩
  refine ⟨fun n => max (o1 n) (o2 n), ?_, ?_⟩
  · simpa using ho1.max ho2
  · intro n A hA hsq
    by_cases hq : ∀ a ∈ A, n < 4 * a
    · exact (h1 n A hA hsq (Or.inl hq)).trans (by linarith [le_max_left (o1 n) (o2 n)])
    · by_cases hc : A.card * (Nat.log 2 n + 1) ≤ n
      · exact (h1 n A hA hsq (Or.inr hc)).trans (by linarith [le_max_left (o1 n) (o2 n)])
      · have hex : ∃ a ∈ A, 4 * a ≤ n := by
          by_contra hno
          apply hq
          intro a ha
          by_contra hle
          exact hno ⟨a, ha, by omega⟩
        exact (h2 n A hA hsq hex (by omega)).trans (by linarith [le_max_right (o1 n) (o2 n)])

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H3_R2
