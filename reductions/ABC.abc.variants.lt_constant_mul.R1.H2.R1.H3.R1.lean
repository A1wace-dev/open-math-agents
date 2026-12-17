import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1

/-!
# Reduction of `ABC.abc.variants.lt_constant_mul.R1.H2.R1.H3`

Splits the quartic exceptional-triple finiteness step `ABC.abc.variants.lt_constant_mul.R1.H2.R1.H3`
(`A = u^4`, `C = v^4`, `A + B = C`) into:
- `H1`: triples where `B` is squarefree and at least one of `Squarefree u`, `Squarefree v`,
  `2 * u ≤ v`, or `1 / 3 ≤ δ` holds (no exceptional triple can exist at all, `M = 0`).
- `H2`: remaining triples where `¬ Squarefree B` or (`0 < δ < 1 / 3`, `v < 2 * u`,
  `¬ Squarefree u`, and `¬ Squarefree v`).
-/

namespace OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1

/-- Regime where `B` is squarefree and `Squarefree u ∨ Squarefree v ∨ 2 * u ≤ v ∨ 1 / 3 ≤ δ`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ A B C u v : ℕ, 0 < A → 0 < B → 0 < C →
    ({A, B, C} : Set ℕ).Pairwise Nat.Coprime → A + B = C →
    A = u ^ 4 → C = v ^ 4 → 16 ∣ A * B * C →
    Squarefree B → (Squarefree u ∨ Squarefree v ∨ 2 * u ≤ v ∨ (1 / 3 : ℝ) ≤ δ) →
    (ABC.radical (A * B * C) : ℝ) ^ (1 + δ) < C → C ≤ M

/-- Residual regime: either `B` is not squarefree, or `δ < 1 / 3`, `v < 2 * u`, and neither `u`
nor `v` is squarefree. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ A B C u v : ℕ, 0 < A → 0 < B → 0 < C →
    ({A, B, C} : Set ℕ).Pairwise Nat.Coprime → A + B = C →
    A = u ^ 4 → C = v ^ 4 → 16 ∣ A * B * C →
    ¬ (Squarefree B ∧ (Squarefree u ∨ Squarefree v ∨ 2 * u ≤ v ∨ (1 / 3 : ℝ) ≤ δ)) →
    (ABC.radical (A * B * C) : ℝ) ^ (1 + δ) < C → C ≤ M

theorem main : H1 → H2 → OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1.H3 := by
  intro h1 h2 δ hδ
  obtain ⟨M1, hM1⟩ := h1 δ hδ
  obtain ⟨M2, hM2⟩ := h2 δ hδ
  refine ⟨max M1 M2, fun A B C hA hB hC hcop hsum ⟨u, hu⟩ ⟨v, hv⟩ h16 hlt => ?_⟩
  by_cases hcond : Squarefree B ∧ (Squarefree u ∨ Squarefree v ∨ 2 * u ≤ v ∨ (1 / 3 : ℝ) ≤ δ)
  · exact le_trans (hM1 A B C u v hA hB hC hcop hsum hu hv h16 hcond.1 hcond.2 hlt)
      (le_max_left M1 M2)
  · exact le_trans (hM2 A B C u v hA hB hC hcop hsum hu hv h16 hcond hlt)
      (le_max_right M1 M2)

end OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R1_H3_R1
