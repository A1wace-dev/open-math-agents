import OMAStatements.S_oeis_a018917
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace OpenMath.A018917
open OMA.S_oeis_a018917

def b : ℕ → ℤ
  | 0 => 3
  | 1 => 5
  | 2 => 8
  | 3 => 12
  | n + 4 => b (n + 3) + b (n + 2) - b n

theorem b_aff (n : ℕ) : b (n + 3) = b (n + 1) + b n + 4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [Nat.add_assoc, Nat.reduceAdd]
    have : b (n + 4) = b (n + 3) + b (n + 2) - b n := rfl
    omega

theorem b_pos (n : ℕ) : 0 < b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 3
    · interval_cases n <;> norm_num [b]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [b_aff k]
    have := ih k (by omega); have := ih (k + 1) (by omega); omega

def c (n : ℕ) : ℤ := b n + 4

theorem c_step (n : ℕ) : c (n + 3) = c (n + 1) + c n := by
  unfold c; rw [b_aff]; omega

theorem c_rat (n : ℕ) (hn : 4 ≤ n) : 33 * c n ≤ 25 * c (n + 1) ∧ 3 * c (n + 1) ≤ 4 * c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 7
    · interval_cases n <;> norm_num [c, b]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have := ih k (by omega) (by omega); have := ih (k + 1) (by omega) (by omega)
    have := c_step k; have := c_step (k + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    exact ⟨by omega, by omega⟩

theorem c_big (n : ℕ) (hn : 5 ≤ n) : 28 ≤ c n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => have := (c_rat n (by omega)).1; omega

def err (n : ℕ) : ℤ := c (n + 1) ^ 2 - c n * c (n + 2)

theorem e_step (n : ℕ) : err (n + 3) = err n - err (n + 2) := by
  have h3 := c_step n; have h4 := c_step (n + 1); have h5 := c_step (n + 2)
  unfold err; simp only [Nat.add_assoc, Nat.reduceAdd] at h4 h5 ⊢; rw [h5, h4, h3]; ring

theorem e_five (n : ℕ) : err (n + 5) = err n - err (n + 1) := by
  have h0 := e_step n; have h1 := e_step (n + 1); have h2 := e_step (n + 2)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2; omega

theorem e_bnd (n : ℕ) (hn : 4 ≤ n) : -c n ≤ 3 * err n ∧ 3 * err n ≤ c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 9
    · interval_cases n <;> norm_num [err, c, b]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    have := ih k (by omega) (by omega); have := ih (k + 1) (by omega) (by omega)
    have := e_five k; have := c_step k; have := c_step (k + 2); have := b_pos (k + 2)
    have hcp : c (k + 2) = b (k + 2) + 4 := rfl
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    exact ⟨by omega, by omega⟩

def d (n : ℕ) : ℤ := b (n + 1) ^ 2 - b n * b (n + 2)

theorem d_bnd (n : ℕ) : 0 < d n ∧ d n ≤ b n := by
  by_cases h : n < 5
  · interval_cases n <;> norm_num [d, b]
  have := c_rat n (by omega); have := c_rat (n + 1) (by omega)
  have := e_bnd n (by omega); have := c_big n (by omega)
  have hr : d n = err n + 4 * (c n + c (n + 2) - 2 * c (n + 1)) := by unfold d err c; ring
  have hb : c n = b n + 4 := rfl
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  exact ⟨by omega, by omega⟩

theorem a_eq_b (n : ℕ) : (a n : ℤ) = b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 2
    · interval_cases n <;> rfl
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hi := ih (k + 1) (by omega); have hb := b_pos (k + 1); have ha : 0 < a (k + 1) := by omega
    have hpow : 1 ≤ a (k + 1) ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    change (((a (k + 1) ^ 2 - 1) / a k : ℕ) : ℤ) = b (k + 2)
    rw [Int.natCast_ediv, Int.natCast_sub hpow, Int.natCast_pow, hi, ih k (by omega)]
    obtain ⟨hlo, hhi⟩ := d_bnd k; unfold d at hlo hhi
    apply (Int.ediv_eq_iff_of_pos (b_pos k)).2
    rw [mul_comm (b (k + 2))]
    exact ⟨by omega, by omega⟩

theorem b_pad (n : ℕ) : b (n + 1) - b n = (padovan (n + 9) : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 3
    · interval_cases n <;> norm_num [b, padovan]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have h0 := ih k (by omega); have h1 := ih (k + 1) (by omega)
    have hba0 := b_aff k; have hba1 := b_aff (k + 1)
    have hs : padovan (k + 12) = padovan (k + 10) + padovan (k + 9) := rfl
    simp only [Nat.add_assoc, Nat.reduceAdd] at h1 hba1 ⊢
    rw [show b (k + 4) - b (k + 3) = (b (k + 2) - b (k + 1)) + (b (k + 1) - b k) by omega,
      h1, h0, hs, Int.natCast_add]

open PowerSeries in
theorem gf : (1 - X) * (1 - X ^ 2 - X ^ 3) * mk (fun n => (a n : ℤ)) = (3 + 2 * X - X ^ 3 : ℤ⟦X⟧) := by
  simp only [a_eq_b]
  have hden : ((1 - X) * (1 - X ^ 2 - X ^ 3) : ℤ⟦X⟧) = 1 - X ^ 1 - X ^ 2 + X ^ 4 := by ring
  have hnum : (3 + 2 * X - X ^ 3 : ℤ⟦X⟧) = C 3 + C 2 * X ^ 1 - X ^ 3 := by simp
  rw [hden, hnum]; ext n
  simp only [sub_mul, add_mul, one_mul, map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_X_pow]
  by_cases h : n < 4
  · interval_cases n <;> norm_num [b]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  simp only [if_pos (show 1 ≤ k + 4 by omega), if_pos (show 2 ≤ k + 4 by omega),
    if_pos (show 4 ≤ k + 4 by omega), if_neg (show k + 4 ≠ 0 by omega),
    if_neg (show k + 4 ≠ 1 by omega), if_neg (show k + 4 ≠ 3 by omega)]
  change b (k + 4) - b (k + 3) - b (k + 2) + b k = _
  have hb : b (k + 4) = b (k + 3) + b (k + 2) - b k := rfl
  omega

end OpenMath.A018917

open PowerSeries OpenMath.A018917 OMA.S_oeis_a018917 in
theorem OMA.solution : type_of% @OMA.S_oeis_a018917.main := by
  refine ⟨fun n hn => ?_, gf, fun n hn => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega, show k + 4 - 4 = k by omega]
    simp only [a_eq_b]; rfl
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [show k + 1 - 1 = k by omega, show k + 1 + 8 = k + 9 by omega]
    have := b_pad k; have := a_eq_b k; have := a_eq_b (k + 1); omega
