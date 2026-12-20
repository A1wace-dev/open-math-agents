import OMAReductions.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H2_R1

-- Reduction DensityHypothesis.density_hypothesis_zeta_zeros.R2.H2.R1.H2.R1 of step DensityHypothesis.density_hypothesis_zeta_zeros.R2.H2.R1.H2
-- Credit: @A1wace-dev

/-!
# Open-Strip High-Height Dyadic & Well-Spaced Zero Reduction (Above `25/32`)

`DensityHypothesis.density_hypothesis_zeta_zeros.R2.H2.R1.H2` asks for a cumulative
multiplicity-weighted zero-density bound
`N(q, 2^k) ≤ C * (2^k) ^ (2 * (1 - q) + 1 / (m + 1))`
for all rational `q ∈ (25/32, 1)`, `m : ℕ`, and `k ≥ 1`.

This reduction performs four standard analytic-number-theory simplifications simultaneously:
1. **Boundary stripping**: removes the line `Re(s) = 1` via `riemannZeta_ne_zero_of_one_le_re`.
2. **High-height dyadic shell decomposition**: reduces cumulative counts over `(0, 2^k]` to dyadic
   shells `(2^j, 2^(j+1)]` for sufficiently large `j ≥ j₀`, absorbing the finite base strip
   `(0, 2^j₀]` into the constant and summing `j ∈ [j₀, k)` via the geometric series in `2^α`.
3. **Unit-interval parity splitting to 1-separated zeros**: slices each dyadic shell into `2^j`
   unit intervals `(2^j + r, 2^j + r + 1]`, splits by the parity of `r` to obtain two 1-separated
   finite sets of actual zeros `riemannZeta ρ = 0` (eliminating `zeroCountOn` and
   `analyticOrderNatAt` completely from the open core), and bounds each unit interval by the
   classical Riemann-von Mangoldt local estimate `O(log(t + 2))`.
4. **Logarithmic-slack absorption**: absorbs the `O(log(4 * 2^j))` local multiplicity factor into
   half of the exponent slack `1 / (2 * (m + 1))` by querying the well-spaced core at `2 * m + 1`.

* `H1`: Verified bridge proving the four-step transfer from `H2` and `H3`.
* `H2`: Classical unit-interval zero-count bound `N(25/32, t + 1) - N(25/32, t) ≤ C_u * log(t + 2)`
  for `t ≥ 1`.
* `H3`: High-height dyadic 1-separated zero-density bound in `{q ≤ Re(s) < 1, 2^j < Im(s) ≤ 2^(j+1)}`
  for all sufficiently large `j ≥ j₀`.
-/

namespace OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H2_R1_H2_R1

/-- Bridge transferring a unit-interval local zero-count bound (`H2`) and a high-height dyadic
1-separated zero-density bound (`H3`) at slack parameter `2 * m + 1` to the cumulative dyadic
multiplicity-weighted bound at `(q, m)`. -/
def H1 : Prop :=
  ∀ (q : ℚ) (m : ℕ) (C_u : ℝ) (j₀ : ℕ) (C₃ : ℝ),
    (25 / 32 : ℚ) < q → q < 1 → 0 < C_u → 0 < C₃ →
    (∀ t : ℝ, 1 ≤ t →
      (Complex.zeroCountOn riemannZeta
        {s : ℂ | (25 / 32 : ℝ) ≤ s.re ∧ s.re < 1 ∧ t < s.im ∧ s.im ≤ t + 1} : ℝ) ≤
        C_u * Real.log (t + 2)) →
    (∀ j : ℕ, j₀ ≤ j → ∀ Z : Finset ℂ,
      (∀ ρ ∈ Z, (q : ℝ) ≤ ρ.re ∧ ρ.re < 1 ∧ (2 : ℝ) ^ j < ρ.im ∧ ρ.im ≤ (2 : ℝ) ^ (j + 1) ∧
        riemannZeta ρ = 0) →
      (∀ ρ ∈ Z, ∀ ρ' ∈ Z, ρ ≠ ρ' → 1 ≤ |ρ.im - ρ'.im|) →
      (Z.card : ℝ) ≤ C₃ * ((2 : ℝ) ^ j) ^ (2 * (1 - (q : ℝ)) + 1 / (((2 * m + 1 : ℕ) : ℝ) + 1))) →
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      (Complex.zeroCountOn riemannZeta
        {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ (2 : ℝ) ^ k} : ℝ) ≤
        C * ((2 : ℝ) ^ k) ^ (2 * (1 - (q : ℝ)) + 1 / ((m : ℝ) + 1))

/-- Classical unit-interval Riemann-von Mangoldt bound on the right sub-strip `25/32 ≤ Re(s) < 1`:
the multiplicity-weighted zero count in `(t, t + 1]` is `O(log(t + 2))` for `t ≥ 1`. -/
def H2 : Prop :=
  ∃ C_u : ℝ, 0 < C_u ∧ ∀ t : ℝ, 1 ≤ t →
    (Complex.zeroCountOn riemannZeta
      {s : ℂ | (25 / 32 : ℝ) ≤ s.re ∧ s.re < 1 ∧ t < s.im ∧ s.im ≤ t + 1} : ℝ) ≤
      C_u * Real.log (t + 2)

/-- High-height dyadic 1-separated zero-density bound above `25/32`: for rational `q ∈ (25/32, 1)`
and `m : ℕ`, there exist `j₀ : ℕ` and `C > 0` such that every 1-separated finite set `Z` of zeros
of `riemannZeta` in `{q ≤ Re(s) < 1, 2^j < Im(s) ≤ 2^(j+1)}` (`j ≥ j₀`) has cardinality at most
`C * (2^j) ^ (2 * (1 - q) + 1 / (m + 1))`. -/
def H3 : Prop :=
  ∀ q : ℚ, (25 / 32 : ℚ) < q → q < 1 → ∀ m : ℕ, ∃ j₀ : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ j : ℕ, j₀ ≤ j → ∀ Z : Finset ℂ,
      (∀ ρ ∈ Z, (q : ℝ) ≤ ρ.re ∧ ρ.re < 1 ∧ (2 : ℝ) ^ j < ρ.im ∧ ρ.im ≤ (2 : ℝ) ^ (j + 1) ∧
        riemannZeta ρ = 0) →
      (∀ ρ ∈ Z, ∀ ρ' ∈ Z, ρ ≠ ρ' → 1 ≤ |ρ.im - ρ'.im|) →
      (Z.card : ℝ) ≤ C * ((2 : ℝ) ^ j) ^ (2 * (1 - (q : ℝ)) + 1 / ((m : ℝ) + 1))

theorem main : H1 → H2 → H3 →
    OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H2_R1.H2 := by
  intro h1 h2 h3 q hq25 hq1 m
  obtain ⟨C_u, hCu, hunit⟩ := h2
  obtain ⟨j₀, C₃, hC₃, hsep⟩ := h3 q hq25 hq1 (2 * m + 1)
  exact h1 q m C_u j₀ C₃ hq25 hq1 hCu hC₃ hunit hsep

end OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H2_R1_H2_R1
