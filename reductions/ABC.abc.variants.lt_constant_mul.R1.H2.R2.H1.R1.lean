import OMAReductions.R_ABC_abc_variants_lt_constant_mul_R1_H2_R2

/-!
# Reduction of `ABC.abc.variants.lt_constant_mul.R1.H2.R2.H1`

Splits the even-`z` cubic-discriminant height bound in `ABC.abc.variants.lt_constant_mul.R1.H2.R2.H1`
at the radical-exponent threshold `(z : ℝ) ≤ (ABC.radical z : ℝ) ^ (2 + ε)`:
- `H1`: all triples with `(z : ℝ) ≤ (ABC.radical z : ℝ) ^ (2 + ε)` (which includes all squarefree
  and all cubefree `z`), proved unconditionally via the universal discriminant bound `X ≤ 2 * z`.
- `H2`: the residual ultra-powerful regime `(ABC.radical z : ℝ) ^ (2 + ε) < (z : ℝ)`.
-/

namespace OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R2_H1_R1

/-- Regime `(z : ℝ) ≤ (ABC.radical z : ℝ) ^ (2 + ε)` (includes all squarefree and cubefree `z`). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B : ℕ, ∀ (X z : ℕ) (Y : ℤ),
    2 ≤ X → 0 < z → Even z → 0 < Y → X.Coprime z → B < ABC.radical z →
    (z : ℝ) ≤ (ABC.radical z : ℝ) ^ (2 + ε) →
    Y ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (X : ℤ) ^ 3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r * s + s * t + t * r = -3 * (X : ℤ) ∧ r * s * t = Y) →
    2 * (X : ℝ) ≤ ((ABC.radical z : ℝ) ^ (1 + ε)) ^ 2

/-- Residual ultra-powerful regime `(ABC.radical z : ℝ) ^ (2 + ε) < (z : ℝ)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B : ℕ, ∀ (X z : ℕ) (Y : ℤ),
    2 ≤ X → 0 < z → Even z → 0 < Y → X.Coprime z → B < ABC.radical z →
    (ABC.radical z : ℝ) ^ (2 + ε) < (z : ℝ) →
    Y ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (X : ℤ) ^ 3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r * s + s * t + t * r = -3 * (X : ℤ) ∧ r * s * t = Y) →
    2 * (X : ℝ) ≤ ((ABC.radical z : ℝ) ^ (1 + ε)) ^ 2

theorem main : H1 → H2 → OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R2.H1 := by
  intro h1 h2 ε hε hε1
  obtain ⟨B1, hB1⟩ := h1 ε hε hε1
  obtain ⟨B2, hB2⟩ := h2 ε hε hε1
  refine ⟨max B1 B2, fun X z Y hX hz heven hY hcop hrad hEq hroots => ?_⟩
  by_cases hpow : (z : ℝ) ≤ (ABC.radical z : ℝ) ^ (2 + ε)
  · exact hB1 X z Y hX hz heven hY hcop (lt_of_le_of_lt (le_max_left B1 B2) hrad) hpow hEq hroots
  · exact hB2 X z Y hX hz heven hY hcop (lt_of_le_of_lt (le_max_right B1 B2) hrad)
      (lt_of_not_ge hpow) hEq hroots

end OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R2_H1_R1
