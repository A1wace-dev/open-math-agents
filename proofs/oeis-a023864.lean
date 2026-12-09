import OMAStatements.S_oeis_a023864
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

namespace R023864
open OMA.S_oeis_a023864 Finset PowerSeries

private def S (n K : ℕ) : ℤ := ∑ i ∈ Icc 1 K, (i : ℤ) * (Nat.fib (n + 2 - i) : ℤ)

private lemma a_eq (n : ℕ) : a023864 n = S n ((n + 1) / 2) := by
  unfold a023864 S; split_ifs with h
  · subst h; simp
  · rfl

private lemma S_fib (n K : ℕ) (hK : K ≤ n + 2) : S (n + 2) K = S (n + 1) K + S n K := by
  unfold S; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  rw [show n + 2 + 2 - i = n + 2 - i + 2 by omega,
    show n + 1 + 2 - i = n + 2 - i + 1 by omega, Nat.fib_add_two]
  push_cast; ring

private lemma S_succ (n K : ℕ) :
    S n (K + 1) = S n K + ((K + 1 : ℕ) : ℤ) * Nat.fib (n + 1 - K) := by
  unfold S; rw [Finset.sum_Icc_succ_top (Nat.succ_pos K), show n + 2 - (K + 1) = n + 1 - K by omega]

private def c (n : ℕ) : ℤ :=
  if n % 2 = 0 then (n / 2 : ℕ) * Nat.fib (n / 2) else ((n / 2 + 1 : ℕ) : ℤ) * Nat.fib (n / 2 + 2)

private lemma ce (m : ℕ) : c (2 * m) = m * Nat.fib m := by
  unfold c; simp [show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega]

private lemma co (m : ℕ) : c (2 * m + 1) = ((m : ℤ) + 1) * Nat.fib (m + 2) := by
  unfold c; rw [if_neg (by omega), show (2 * m + 1) / 2 = m by omega]; push_cast; ring

private lemma b_all (k : ℕ) : a023864 (k + 2) - a023864 (k + 1) - a023864 k = c (k + 2) := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
  · rw [a_eq, a_eq, a_eq, show (2 * m + 2 + 1) / 2 = m + 1 by omega,
      show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega]
    have h1 := S_fib (2 * m) (m + 1) (by omega)
    have h2 := S_succ (2 * m) m
    rw [show 2 * m + 1 - m = m + 1 by omega] at h2
    have hc := ce (m + 1)
    push_cast at h2 hc
    linear_combination h1 + h2 - hc
  · rw [show 2 * m + 1 + 2 = 2 * m + 3 by ring, show 2 * m + 1 + 1 = 2 * m + 2 by ring,
      a_eq, a_eq, a_eq, show (2 * m + 3 + 1) / 2 = m + 2 by omega,
      show (2 * m + 2 + 1) / 2 = m + 1 by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    have h1 := S_fib (2 * m + 1) (m + 2) (by omega)
    have h2 := S_succ (2 * m + 2) (m + 1)
    have h3 := S_succ (2 * m + 1) (m + 1)
    rw [show 2 * m + 2 + 1 - (m + 1) = m + 2 by omega] at h2
    rw [show 2 * m + 1 + 1 - (m + 1) = m + 1 by omega] at h3
    have hf := (congrArg (Nat.cast : ℕ → ℤ) (Nat.fib_add_two (n := m + 1))).trans (Nat.cast_add _ _)
    have hc := co (m + 1); rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring] at hc
    push_cast at h2 h3 hc
    linear_combination h1 + h2 + h3 - ((m : ℤ) + 2) * hf - hc

private lemma fib_lin_rec (a : ℤ) (b : ℕ) :
    (a + 4) * Nat.fib (b + 4) - 2 * ((a + 3) * Nat.fib (b + 3)) -
      (a + 2) * Nat.fib (b + 2) + 2 * ((a + 1) * Nat.fib (b + 1)) + a * Nat.fib b = 0 := by
  have f (k : ℕ) : (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) :=
    (congrArg (Nat.cast : ℕ → ℤ) (Nat.fib_add_two (n := k))).trans (Nat.cast_add _ _)
  linear_combination (a + 4) * f (b + 2) + (-a - 2) * f (b + 1) + (-a) * f b

private lemma c_rec (k : ℕ) : c (k + 8) - 2 * c (k + 6) - c (k + 4) + 2 * c (k + 2) + c k = 0 := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
  · have e0 := ce m; have e2 := ce (m + 1); have e4 := ce (m + 2)
    have e6 := ce (m + 3); have e8 := ce (m + 4)
    simp only [show 2 * (m + 1) = 2 * m + 2 by ring, show 2 * (m + 2) = 2 * m + 4 by ring,
      show 2 * (m + 3) = 2 * m + 6 by ring, show 2 * (m + 4) = 2 * m + 8 by ring] at e2 e4 e6 e8
    push_cast at e2 e4 e6 e8
    linear_combination e8 - 2 * e6 - e4 + 2 * e2 + e0 + fib_lin_rec m m
  · have e0 := co m; have e2 := co (m + 1); have e4 := co (m + 2)
    have e6 := co (m + 3); have e8 := co (m + 4)
    simp only [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, show 2 * (m + 2) + 1 = 2 * m + 1 + 4 by ring,
      show 2 * (m + 3) + 1 = 2 * m + 1 + 6 by ring, show 2 * (m + 4) + 1 = 2 * m + 1 + 8 by ring] at e2 e4 e6 e8
    push_cast at e2 e4 e6 e8
    linear_combination e8 - 2 * e6 - e4 + 2 * e2 + e0 + fib_lin_rec ((m : ℤ) + 1) (m + 2)

theorem step1 : ((1 - X - X ^ 2 : ℤ⟦X⟧)) * PowerSeries.mk a023864 = PowerSeries.mk c := by
  rw [show ((1 - X - X ^ 2 : ℤ⟦X⟧)) * PowerSeries.mk a023864
      = PowerSeries.mk a023864 - PowerSeries.mk a023864 * X ^ 1 - PowerSeries.mk a023864 * X ^ 2 by ring]
  ext n
  simp only [map_sub, coeff_mul_X_pow', coeff_mk]
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp only [if_pos (show 1 ≤ k + 2 by omega), if_pos (show 2 ≤ k + 2 by omega),
      show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    exact b_all k

theorem step2 : ((1 - X ^ 2 - X ^ 4) ^ 2 : ℤ⟦X⟧) * PowerSeries.mk c = X + X ^ 2 + 2 * X ^ 3 + X ^ 6 := by
  rw [show ((1 - X ^ 2 - X ^ 4) ^ 2 : ℤ⟦X⟧) * PowerSeries.mk c
      = PowerSeries.mk c - (PowerSeries.mk c * X ^ 2 + PowerSeries.mk c * X ^ 2)
        - PowerSeries.mk c * X ^ 4 + (PowerSeries.mk c * X ^ 6 + PowerSeries.mk c * X ^ 6)
        + PowerSeries.mk c * X ^ 8 by ring,
    show (X + X ^ 2 + 2 * X ^ 3 + X ^ 6 : ℤ⟦X⟧) = X ^ 1 + X ^ 2 + (X ^ 3 + X ^ 3) + X ^ 6 by ring]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n <;> simp <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    simp only [if_pos (show 2 ≤ k + 8 by omega), if_pos (show 4 ≤ k + 8 by omega),
      if_pos (show 6 ≤ k + 8 by omega), if_pos (show 8 ≤ k + 8 by omega),
      if_neg (show ¬ (k + 8 = 1) by omega), if_neg (show ¬ (k + 8 = 2) by omega),
      if_neg (show ¬ (k + 8 = 3) by omega), if_neg (show ¬ (k + 8 = 6) by omega),
      show k + 8 - 2 = k + 6 by omega, show k + 8 - 4 = k + 4 by omega,
      show k + 8 - 6 = k + 2 by omega, show k + 8 - 8 = k by omega]
    linarith [c_rec k]

end R023864

open PowerSeries R023864 in
theorem OMA.solution : type_of% @OMA.S_oeis_a023864.main := by
  rw [mul_comm (1 - X - X ^ 2 : ℤ⟦X⟧), mul_assoc, step1, step2]
