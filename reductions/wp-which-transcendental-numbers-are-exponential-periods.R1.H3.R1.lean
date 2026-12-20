import OMAReductions.R_wp_which_transcendental_numbers_are_exponential_periods_R1
import Mathlib

-- Reduction wp-which-transcendental-numbers-are-exponential-periods.R1.H3.R1 of wp-which-transcendental-numbers-are-exponential-periods.R1.H3
-- Credit: @A1wace-dev

/-
Kontsevich-Zagier Volume Reduction for the Euler-Mascheroni period conjecture
(`wp-which-transcendental-numbers-are-exponential-periods.R1.H3`).

Proves unconditionally:
1. Nonzero `Q`-scaling elimination: if `IsPeriod ((q : R) * alpha)` for `q != 0`, then
   `IsPeriod alpha`.
2. Strict volume ordering: since `0 < Real.eulerMascheroniConstant`, any finite-measure
   volume-difference representation `(volume U).toReal - (volume V).toReal = gamma` satisfies
   `volume V < volume U`.

Combined with `H1` (the Kontsevich-Zagier Volume Reduction Theorem, proved in
`proofs/wp-which-transcendental-numbers-are-exponential-periods.R1.H3.R1.H1.lean`), this
eliminates `q`-scaling, `A`, `B`, `IntegrableOn`, Bochner integrals, and the `n = 0` case,
reducing `R1.H3` to the pure semialgebraic volume-difference statement `H2`.
-/

namespace OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H3_R1

open MeasureTheory Set OMA.S_wp_which_transcendental_numbers_are_exponential_periods

private lemma isPeriod_of_rat_mul {q : ℚ} (hq : q ≠ 0) {α : ℝ}
    (h : IsPeriod ((q : ℝ) * α)) : IsPeriod α := by
  rcases h with ⟨n, D, A, B, hD, hB, hint, heq⟩
  refine ⟨n, D, MvPolynomial.C q⁻¹ * A, B, hD, hB, ?_, ?_⟩
  · have hfn : (fun x : Fin n → ℝ =>
        (MvPolynomial.aeval x (MvPolynomial.C q⁻¹ * A) : ℝ) / (MvPolynomial.aeval x B : ℝ)) =
      fun x => (q⁻¹ : ℝ) * ((MvPolynomial.aeval x A : ℝ) / (MvPolynomial.aeval x B : ℝ)) := by
      funext x
      rw [map_mul, MvPolynomial.aeval_C, eq_ratCast, Rat.cast_inv, mul_div_assoc]
    rw [hfn]
    exact hint.const_mul (q⁻¹ : ℝ)
  · have hfn : (fun x : Fin n → ℝ =>
        (MvPolynomial.aeval x (MvPolynomial.C q⁻¹ * A) : ℝ) / (MvPolynomial.aeval x B : ℝ)) =
      fun x => (q⁻¹ : ℝ) * ((MvPolynomial.aeval x A : ℝ) / (MvPolynomial.aeval x B : ℝ)) := by
      funext x
      rw [map_mul, MvPolynomial.aeval_C, eq_ratCast, Rat.cast_inv, mul_div_assoc]
    rw [hfn, integral_const_mul, heq]
    have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
    field_simp [hqR]

/-- Kontsevich-Zagier Volume Reduction Theorem: every real period equals the difference of
two finite `Q`-semialgebraic Lebesgue volumes in `R^m` for some `m >= 1`. -/
def H1 : Prop :=
  ∀ α : ℝ, IsPeriod α →
    ∃ (m : ℕ) (U V : Set (Fin m → ℝ)),
      1 ≤ m ∧ IsRatSemialgebraic m U ∧ IsRatSemialgebraic m V ∧
      MeasureTheory.volume U ≠ ⊤ ∧ MeasureTheory.volume V ≠ ⊤ ∧
      (MeasureTheory.volume U).toReal - (MeasureTheory.volume V).toReal = α

/-- Pure volume-difference form of the Kontsevich-Zagier conjecture for `gamma`: no difference
of two finite `Q`-semialgebraic volumes (`volume V < volume U`, `m >= 1`) equals `gamma`. -/
def H2 : Prop :=
  ∀ (m : ℕ) (U V : Set (Fin m → ℝ)),
    1 ≤ m → IsRatSemialgebraic m U → IsRatSemialgebraic m V →
    MeasureTheory.volume U ≠ ⊤ → MeasureTheory.volume V ≠ ⊤ →
    MeasureTheory.volume V < MeasureTheory.volume U →
    (MeasureTheory.volume U).toReal - (MeasureTheory.volume V).toReal ≠
      Real.eulerMascheroniConstant

/-- Main reduction: `H1` and `H2` imply
`OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1.H3`. -/
theorem main :
    H1 → H2 → OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1.H3 := by
  intro h1 h2 q hq hper
  have hγ : IsPeriod Real.eulerMascheroniConstant := isPeriod_of_rat_mul hq hper
  obtain ⟨m, U, V, hm, hU, hV, hUfin, hVfin, heq⟩ := h1 Real.eulerMascheroniConstant hγ
  have hpos : (0 : ℝ) < Real.eulerMascheroniConstant := by
    have hhalf := Real.one_half_lt_eulerMascheroniConstant
    linarith
  have hlt_real : (MeasureTheory.volume V).toReal < (MeasureTheory.volume U).toReal := by
    linarith
  have hlt : MeasureTheory.volume V < MeasureTheory.volume U :=
    (ENNReal.toReal_lt_toReal hVfin hUfin).mp hlt_real
  exact h2 m U V hm hU hV hUfin hVfin hlt heq

end OMA.R_wp_which_transcendental_numbers_are_exponential_periods_R1_H3_R1
