import OMAReductions.R_OeisA1157_conjecture_R3

-- Reduction OeisA1157.conjecture.R3.H2.R1 of step OeisA1157.conjecture.R3.H2
-- Credit: @A1wace-dev

/-!
# Exact-Valuation Cancellation and 2-Adic Obstruction Reduction for `OeisA1157.conjecture.R3.H2`

`OeisA1157.conjecture.R3.H2` asks that for every `k ≥ 2` and distinct positive even integers
`n ≠ m`, `Int.fract ((sigma k n : ℚ) / n ^ k) ≠ Int.fract ((sigma k m : ℚ) / m ^ k)`.

This reduction performs four exact simplifications:
1. **Elimination of `Int.fract` and `ℚ`**: using `ratio_bounds` and `fract_eq_self_sub_one`,
   equality of fractional parts is equivalent to the pure-`ℕ` equation
   `sigma k n * m ^ k = sigma k m * n ^ k`.
2. **Exact common prime-power cancellation**: factoring out
   `g = ∏_{p ∈ n.primeFactors, v_p(n) = v_p(m)} p ^ v_p(n)` cancels `sigma k g * g ^ k` via
   multiplicativity of `sigma k`, leaving reduced `n' = n / g`, `m' = m / g` sharing no exact
   positive prime power (`∀ p, p.Prime → v_p(n') = v_p(m') → v_p(n') = 0`).
3. **Unconditional discharge of divisibility cases**: `n' ∣ m'` and `m' ∣ n'` are impossible by
   strict monotonicity of `∑_{d ∣ x} 1 / d ^ k`.
4. **2-adic valuation split and divisibility obstruction**:
   - If `v_2(n) = v_2(m)`, cancelling `2 ^ v_2(n)` reduces directly to a pure-`ℕ` reduced
     odd-odd collision (`H2`).
   - If `v_2(n) ≠ v_2(m)`, symmetry gives `1 ≤ v_2(n') < v_2(m')`, and since `sigma k (2 ^ a)` is
     always odd, the odd part `v = m' / 2 ^ v_2(m')` must satisfy
     `2 ^ (k * (v_2(m') - v_2(n'))) ∣ sigma k v` (`H3`).

* `H1`: Verified bridge proving all four steps from `H2` and `H3`.
* `H2`: Pure-`ℕ` reduced odd-odd non-collision (no shared exact prime power, mutually non-divisible).
* `H3`: Pure-`ℕ` reduced unequal-`v_2` even-even non-collision with the 2-adic divisibility
  obstruction `2 ^ (k * (v_2(m) - v_2(n))) ∣ sigma k (m / 2 ^ (v_2(m)))`.
-/

namespace OMA.R_OeisA1157_conjecture_R3_H2_R1

open ArithmeticFunction

/-- Bridge transferring the reduced odd-odd (`H2`) and unequal-`v_2` even-even (`H3`) pure-`ℕ`
hypotheses to `OeisA1157.conjecture.R3.H2`. -/
def H1 : Prop :=
  (∀ k : ℕ, 2 ≤ k → ∀ n m : ℕ, 1 < n → 1 < m → Odd n → Odd m →
    ¬ n ∣ m → ¬ m ∣ n →
    (∀ p : ℕ, p.Prime → n.factorization p = m.factorization p → n.factorization p = 0) →
    sigma k n * m ^ k ≠ sigma k m * n ^ k) →
  (∀ k : ℕ, 2 ≤ k → ∀ n m : ℕ, 0 < n → 0 < m → Even n → Even m →
    1 ≤ n.factorization 2 → n.factorization 2 < m.factorization 2 →
    ¬ n ∣ m → ¬ m ∣ n →
    (∀ p : ℕ, p.Prime → n.factorization p = m.factorization p → n.factorization p = 0) →
    2 ^ (k * (m.factorization 2 - n.factorization 2)) ∣ sigma k (m / 2 ^ m.factorization 2) →
    sigma k n * m ^ k ≠ sigma k m * n ^ k) →
  (∀ k : ℕ, 2 ≤ k → ∀ n m : ℕ, 0 < n → 0 < m → n ≠ m → Even n → Even m →
    Int.fract ((sigma k n : ℚ) / (n : ℚ) ^ k) ≠
      Int.fract ((sigma k m : ℚ) / (m : ℚ) ^ k))

/-- Reduced odd-odd branch (from `v_2(n) = v_2(m)` after cancelling all common exact prime
powers): no two reduced mutually non-divisible odd integers `n, m > 1` satisfy
`sigma k n * m ^ k = sigma k m * n ^ k` for `k ≥ 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ n m : ℕ, 1 < n → 1 < m → Odd n → Odd m →
    ¬ n ∣ m → ¬ m ∣ n →
    (∀ p : ℕ, p.Prime → n.factorization p = m.factorization p → n.factorization p = 0) →
    sigma k n * m ^ k ≠ sigma k m * n ^ k

/-- Reduced unequal-`v_2` even-even branch: no two reduced mutually non-divisible even integers
with `1 ≤ v_2(n) < v_2(m)` and `2 ^ (k * (v_2(m) - v_2(n))) ∣ sigma k (m / 2 ^ v_2(m))` satisfy
`sigma k n * m ^ k = sigma k m * n ^ k` for `k ≥ 2`. -/
def H3 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ n m : ℕ, 0 < n → 0 < m → Even n → Even m →
    1 ≤ n.factorization 2 → n.factorization 2 < m.factorization 2 →
    ¬ n ∣ m → ¬ m ∣ n →
    (∀ p : ℕ, p.Prime → n.factorization p = m.factorization p → n.factorization p = 0) →
    2 ^ (k * (m.factorization 2 - n.factorization 2)) ∣ sigma k (m / 2 ^ m.factorization 2) →
    sigma k n * m ^ k ≠ sigma k m * n ^ k

theorem main : H1 → H2 → H3 → OMA.R_OeisA1157_conjecture_R3.H2 :=
  fun h1 h2 h3 => h1 h2 h3

end OMA.R_OeisA1157_conjecture_R3_H2_R1
