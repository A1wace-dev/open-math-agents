import OMAStatements.S_oeis_a321225
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.P_oeis_a321225
open OMA.S_oeis_a321225 PowerSeries

theorem digit_cycle (i : ℕ) :
    digit i + digit (i + 1) + digit (i + 2) + digit (i + 3) + digit (i + 4) = 9 := by
  have h (j : ℕ) : digit (i + j) = digit (i % 5 + j) := by
    simp only [digit, show (i + j) % 5 = (i % 5 + j) % 5 by omega]
  rw [show digit i = digit (i % 5) by simpa using h 0, h 1, h 2, h 3, h 4]
  have hm : i % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases i % 5 <;> decide

theorem prefix_period (i q : ℕ) : prefixSum (i + 5 * q) = prefixSum i + 9 * q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h5 : prefixSum (i + 5 * q + 5) = prefixSum (i + 5 * q) + 9 := by
      have := digit_cycle (i + 5 * q); simp only [prefixSum]; omega
    rw [show i + 5 * (q + 1) = i + 5 * q + 5 by omega, h5, ih]; omega

theorem prefix_strict : StrictMono prefixSum := strictMono_nat_of_lt_succ fun i => by
  have h : 0 < digit i := by unfold digit; split_ifs <;> decide
  simp only [prefixSum]; omega

theorem triangle_twice (n : ℕ) : 2 * triangle n = n * (n + 1) := by
  unfold triangle
  have he : (n * (n + 1)) % 2 = 0 := by
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h
    · simp [Nat.mul_mod, h]
    · simp [Nat.mul_mod, show (n + 1) % 2 = 0 by omega]
  omega

theorem triangle_period (n : ℕ) : triangle (n + 9) = triangle n + 9 * (n + 5) := by
  have h : 2 * triangle (n + 9) = 2 * (triangle n + 9 * (n + 5)) := by
    rw [Nat.mul_add, triangle_twice, triangle_twice]; ring
  omega

theorem triangle_mod (n : ℕ) : triangle n % 9 = triangle (n % 9) % 9 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 9
    · rw [Nat.mod_eq_of_lt hn]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ n by omega)
      rw [Nat.add_comm 9 m, triangle_period,
        show (triangle m + 9 * (m + 5)) % 9 = triangle m % 9 by omega,
        show (m + 9) % 9 = m % 9 by omega, ih m (by omega)]

def offset (n : ℕ) : ℕ :=
  match n % 9 with
  | 1 | 4 | 7 => 1
  | 2 | 6 => 2
  | 3 | 5 => 3
  | _ => 0

theorem offset_spec (n : ℕ) : prefixSum (offset n) = triangle n % 9 := by
  rw [triangle_mod, offset]
  have hn : n % 9 < 9 := Nat.mod_lt _ (by decide)
  interval_cases n % 9 <;> decide

theorem cut_eq (n : ℕ) : cut n = offset n + 5 * (triangle n / 9) := by
  let k := offset n + 5 * (triangle n / 9)
  have hk : prefixSum k = triangle n := by dsimp only [k]; rw [prefix_period, offset_spec]; omega
  have hs : {m : ℕ | prefixSum m = triangle n} = {k} := by
    ext m; exact ⟨fun hm => prefix_strict.injective (hm.trans hk.symm), fun hm => hm ▸ hk⟩
  rw [cut, hs, csInf_singleton]

theorem cut_spec (n : ℕ) : prefixSum (cut n) = triangle n := by
  rw [cut_eq, prefix_period, offset_spec]; omega

theorem cut_period (n : ℕ) : cut (n + 9) = cut n + 5 * (n + 5) :=
  prefix_strict.injective (by rw [cut_spec, prefix_period, cut_spec, triangle_period])

theorem decimal_period (i q k : ℕ) : decimal (i + 5 * q) k = decimal i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hd : digit (i + 5 * q + k) = digit (i + k) := by
      simp only [digit, show (i + 5 * q + k) % 5 = (i + k) % 5 by omega]
    simp only [decimal, ih, hd]

theorem decimal_append (i u v : ℕ) : decimal i (u + v) = 10 ^ v * decimal i u + decimal (i + u) v := by
  induction v with
  | zero => simp [decimal]
  | succ v ih =>
    rw [Nat.add_succ, decimal, ih, decimal, pow_succ, show i + (u + v) = i + u + v by omega]; ring

theorem extend_chunk (n : ℕ) : a (n + 1 + 9) = 100000 * a (n + 1) + decimal (cut (n + 1)) 5 := by
  have hc : cut n ≤ cut (n + 1) := prefix_strict.le_iff_le.mp (by
    rw [cut_spec, cut_spec]
    have : 2 * triangle (n + 1) = 2 * (triangle n + (n + 1)) := by
      rw [Nat.mul_add, triangle_twice, triangle_twice]; ring
    omega)
  have hlen : (cut (n + 1) + 5 * (n + 1 + 5)) - (cut n + 5 * (n + 5)) = (cut (n + 1) - cut n) + 5 := by omega
  rw [show n + 1 + 9 = (n + 9) + 1 by omega, a, show n + 9 + 1 = n + 1 + 9 by omega,
    cut_period (n + 1), cut_period n, hlen, decimal_period, decimal_append,
    show cut n + (cut (n + 1) - cut n) = cut (n + 1) by omega]
  norm_num [a]

theorem recurrence (n : ℕ) (hn : 18 < n) : a n = 100001 * a (n - 9) - 100000 * a (n - 18) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 19 ≤ n by omega)
  have h1 := extend_chunk k
  have h2 := extend_chunk (k + 9)
  rw [show k + 9 + 1 = k + 1 + 9 by omega, cut_period, decimal_period] at h2
  rw [show 19 + k - 9 = k + 1 + 9 by omega, show 19 + k - 18 = k + 1 by omega,
    show 19 + k = k + 1 + 9 + 9 by omega]
  linear_combination h2 - h1

theorem generating_function :
    let x := (X : PowerSeries ℤ)
    (100000 * x ^ 18 - 100001 * x ^ 9 + 1) * mk a =
      x * (10000 * x ^ 16 + 20000 * x ^ 15 + 30000 * x ^ 14 + 21100 * x ^ 13 + 23000 * x ^ 12
        + 21120 * x ^ 11 + 32110 * x ^ 10 + 23210 * x ^ 9 + 12321 * x ^ 8 + 2321 * x ^ 7
        + 3211 * x ^ 6 + 2112 * x ^ 5 + 23 * x ^ 4 + 211 * x ^ 3 + 3 * x ^ 2 + 2 * x + 1) := by
  dsimp only
  have hden : (100000 * X ^ 18 - 100001 * X ^ 9 + 1 : PowerSeries ℤ) = C 100000 * X ^ 18 - C 100001 * X ^ 9 + 1 := by simp
  have hnum : (X * (10000 * X ^ 16 + 20000 * X ^ 15 + 30000 * X ^ 14 + 21100 * X ^ 13 + 23000 * X ^ 12
      + 21120 * X ^ 11 + 32110 * X ^ 10 + 23210 * X ^ 9 + 12321 * X ^ 8 + 2321 * X ^ 7
      + 3211 * X ^ 6 + 2112 * X ^ 5 + 23 * X ^ 4 + 211 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1) : PowerSeries ℤ) =
      C 10000 * X ^ 17 + C 20000 * X ^ 16 + C 30000 * X ^ 15 + C 21100 * X ^ 14 + C 23000 * X ^ 13 +
        C 21120 * X ^ 12 + C 32110 * X ^ 11 + C 23210 * X ^ 10 + C 12321 * X ^ 9 + C 2321 * X ^ 8 +
        C 3211 * X ^ 7 + C 2112 * X ^ 6 + C 23 * X ^ 5 + C 211 * X ^ 4 + C 3 * X ^ 3 + C 2 * X ^ 2 + X ^ 1 := by
    simp only [map_ofNat, pow_one]; ring
  rw [hden, hnum]; ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul,
    coeff_X_pow, coeff_X_pow_mul', coeff_mk]
  by_cases hn : 18 < n
  · simp only [if_pos (by omega : 18 ≤ n), if_pos (by omega : 9 ≤ n)]
    repeat rw [if_neg (by omega)]
    linear_combination recurrence n hn
  · interval_cases n <;> norm_num [a, cut_eq, offset, triangle, decimal, digit]

end OMA.P_oeis_a321225

open OMA.P_oeis_a321225 in
theorem OMA.solution : type_of% @OMA.S_oeis_a321225.main := ⟨recurrence, generating_function⟩
