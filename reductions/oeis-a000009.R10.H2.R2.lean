import OMAReductions.R_oeis_a000009_R10

/-
# Reduction of `oeis-a000009.R10.H2` by Euler pentagonal parity

First eliminates the fixed-modulus gcd filter via exact divisor cancellation,
reducing `oeis-a000009.R10.H2` to the direct tail of Zhi-Wei Sun's conjecture
`¬ strictPartitionCount n ∣ partitionCount n - 1 + k.val` for `n > 1000`, `k : Fin 3`.
Then splits into:
- `H1`: all non-pentagonal `n > 1000` (density 1) where `partitionCount n - 1 + k.val` is odd,
  which follows from Euler's pentagonal parity theorem (`2 ∣ strictPartitionCount n`).
- `H2`: the remaining cases (`n` generalized pentagonal, or `partitionCount n - 1 + k.val` even).
-/

namespace OMA.R_oeis_a000009_R10_H2_R2

open OMA.S_oeis_a000009 OMA.R_oeis_a000009_R10

/-- Non-pentagonal indices `n > 1000` with odd candidate `p(n) - 1 + k`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n →
    (∀ m : ℕ, 2 * n ≠ m * (3 * m - 1) ∧ 2 * n ≠ m * (3 * m + 1)) →
    ∀ k : Fin 3, Odd (partitionCount n - 1 + k.val) →
    ¬ strictPartitionCount n ∣ partitionCount n - 1 + k.val

/-- Remaining cases: either `n` is a generalized pentagonal number `m(3m ± 1)/2`,
or the candidate `p(n) - 1 + k` is even. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → ∀ k : Fin 3,
    ((∃ m : ℕ, 2 * n = m * (3 * m - 1) ∨ 2 * n = m * (3 * m + 1)) ∨
      Even (partitionCount n - 1 + k.val)) →
    ¬ strictPartitionCount n ∣ partitionCount n - 1 + k.val

private lemma dvd_mod_iff_of_dvd {d a m : ℕ} (hdm : d ∣ m) : d ∣ a % m ↔ d ∣ a := by
  have hmul : d ∣ m * (a / m) := dvd_mul_of_dvd_left hdm (a / m)
  have hsplit : a % m + m * (a / m) = a := Nat.mod_add_div a m
  constructor
  · intro h; rw [← hsplit]; exact dvd_add h hmul
  · intro h
    have hrem : a - m * (a / m) = a % m := by omega
    rw [← hrem]; exact Nat.dvd_sub h hmul

private lemma div_dvd_div_iff_of_dvd {d q y : ℕ} (hd : 0 < d) (hdq : d ∣ q) (hdy : d ∣ y) :
    q / d ∣ y / d ↔ q ∣ y := by
  have hq : q / d * d = q := Nat.div_mul_cancel hdq
  have hy : y / d * d = y := Nat.div_mul_cancel hdy
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [← hy, hc, mul_right_comm, hq]⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply mul_right_cancel₀ (Nat.ne_of_gt hd)
    rw [hy, hc, mul_right_comm, hq]

theorem main : H1 → H2 → OMA.R_oeis_a000009_R10.H2 := by
  intro h1 h2 n hn k
  dsimp only
  set q := strictPartitionCount n
  set y := partitionCount n - 1 + k.val
  set M : ℕ := 9338866572734899200
  set d := (q % M).gcd M
  intro hdy_mod hdiv
  have hM : 0 < M := by decide
  have hdm : d ∣ M := Nat.gcd_dvd_right (q % M) M
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdm hM
  have hdq : d ∣ q := (dvd_mod_iff_of_dvd hdm).mp (Nat.gcd_dvd_left (q % M) M)
  have hdy : d ∣ y := (dvd_mod_iff_of_dvd hdm).mp hdy_mod
  have hqy : q ∣ y := (div_dvd_div_iff_of_dvd hd hdq hdy).mp hdiv
  by_cases hpent : ∃ m : ℕ, 2 * n = m * (3 * m - 1) ∨ 2 * n = m * (3 * m + 1)
  · exact h2 n hn k (Or.inl hpent) hqy
  · rcases Nat.even_or_odd y with heven | hodd
    · exact h2 n hn k (Or.inr heven) hqy
    · have hnp : ∀ m : ℕ, 2 * n ≠ m * (3 * m - 1) ∧ 2 * n ≠ m * (3 * m + 1) := by
        intro m
        constructor <;> intro hm <;> exact hpent ⟨m, by tauto⟩
      exact h1 n hn hnp k hodd hqy

end OMA.R_oeis_a000009_R10_H2_R2
