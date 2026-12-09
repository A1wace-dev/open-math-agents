import OMAStatements.S_oeis_a202807
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace A202807Proof

open Finset Matrix PowerSeries OMA.S_oeis_a202807
open scoped PowerSeries

private def weight (r : Row) : ℕ := firstHeight r + secondHeight r

private def strict : Matrix Row Row ℤ := fun a b => if follows a b ∧ a ≠ b then 1 else 0

private theorem power_support (k : ℕ) (i j : Row) (h : weight j < weight i + k) :
    (strict ^ k) i j = 0 := by
  induction k generalizing i with
  | zero =>
    have hn : i ≠ j := by rintro rfl; omega
    simp [hn]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : strict i s = 0
    · simp [hs]
    · have hsi : weight i < weight s := by
        have hf : follows i s ∧ i ≠ s := by by_contra hc; exact hs (by simp [strict, hc])
        by_contra hc; apply hf.2; apply Fin.ext
        have := hf.1.1; have := hf.1.2.2.1; simp only [weight, firstHeight, secondHeight] at *; omega
      rw [ih s (by omega), mul_zero]

private def strictCount (k : ℕ) : ℤ := ∑ r : Row, (strict ^ k) 0 r

private theorem expansion (n : ℕ) :
    a (n + 1) = ∑ j ∈ range 7, (n.choose j : ℤ) * strictCount j := by
  have htr : transition = strict + 1 := by
    ext i j; by_cases h : i = j
    · subst j; simp [transition, strict, follows]
    · simp [transition, strict, h]
  have hc := (Commute.one_right strict).add_pow' n
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => n.choose i • (strict ^ i * (1 : Matrix Row Row ℤ) ^ j))] at hc
  simp only [one_pow, mul_one] at hc
  change (∑ r : Row, (transition ^ n) 0 r) = _
  rw [htr, hc]
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  simp only [nsmul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  change (∑ j ∈ range (n + 1), (n.choose j : ℤ) * strictCount j) = _
  by_cases hn : n + 1 ≤ 7
  · refine Finset.sum_subset (range_mono hn) fun j _ hj => ?_
    have : n < j := by simp only [mem_range] at hj; omega
    simp [Nat.choose_eq_zero_of_lt this]
  · refine (Finset.sum_subset (range_mono (by omega)) fun j _ hj => ?_).symm
    have hw (r : Row) : weight r ≤ 6 := by fin_cases r <;> decide
    have hj' : 7 ≤ j := by simp only [mem_range] at hj; omega
    have h0 : strictCount j = 0 := Finset.sum_eq_zero fun r _ => power_support j 0 r (by have := hw r; omega)
    simp [h0]

private noncomputable def basis (j : ℕ) : ℤ⟦X⟧ := X ^ (j + 1) * (invOneSubPow ℤ (j + 1)).val

private theorem series_expansion : mk a = ∑ j ∈ range 7, C (strictCount j) * basis j := by
  ext n; rw [map_sum, coeff_mk]; simp only [coeff_C_mul]
  cases n with
  | zero => simp [a, basis, coeff_X_pow_mul']
  | succ n =>
    have hb (j : ℕ) : coeff (n + 1) (basis j) = (n.choose j : ℤ) := by
      rw [basis, coeff_X_pow_mul', invOneSubPow_val_succ_eq_mk_add_choose]
      split_ifs with h
      · rw [coeff_mk, show j + (n + 1 - (j + 1)) = n by omega]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    simpa only [hb, mul_comm] using expansion n

private def paths : ℕ → Row → ℤ
  | 0, _ => 1
  | n + 1, r => ∑ s : Row, if follows r s ∧ r ≠ s then paths n s else 0

private theorem paths_eq (n : ℕ) (r : Row) : paths n r = ∑ s : Row, (strict ^ n) r s := by
  induction n generalizing r with
  | zero => simp [paths, Matrix.one_apply]
  | succ n ih =>
    simp only [paths, ih, pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by by_cases h : follows r s ∧ r ≠ s <;> simp [strict, h]

private theorem hsc : strictCount 0 = 1 ∧ strictCount 1 = 5 ∧ strictCount 2 = 21 ∧
    strictCount 3 = 42 ∧ strictCount 4 = 41 ∧ strictCount 5 = 20 ∧ strictCount 6 = 4 := by
  simp only [show ∀ n, strictCount n = paths n 0 from fun n => (paths_eq n 0).symm]; decide

theorem generating_function : ((1 - X) ^ 7 : ℤ⟦X⟧) * mk a = X * (1 - X + 11 * X ^ 2 - 12 * X ^ 3 + 6 * X ^ 4 - X ^ 5) := by
  rw [series_expansion, Finset.mul_sum]
  have h : (∑ j ∈ range 7, ((1 - X) ^ 7 : ℤ⟦X⟧) * (C (strictCount j) * basis j)) =
      ∑ j ∈ range 7, C (strictCount j) * (X ^ (j + 1) * (1 - X) ^ (6 - j)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj7 : j < 7 := mem_range.mp hj
    rw [mul_left_comm]
    congr 1
    calc ((1 - X) ^ 7 : ℤ⟦X⟧) * basis j
        = X ^ (j + 1) * (((1 - X) ^ ((6 - j) + (j + 1)) : ℤ⟦X⟧) * (invOneSubPow ℤ (j + 1)).val) := by
          unfold basis; rw [show (6 - j) + (j + 1) = 7 by omega]; ring
      _ = _ := by rw [one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow]
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hsc]
  norm_num [map_ofNat]; ring

theorem recurrence (n : ℕ) (hn : 7 < n) :
    a n = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) - 35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  let F := mk a
  have hL : ((1 - X) ^ 7 : ℤ⟦X⟧) * F = F - C 7 * (X ^ 1 * F) + C 21 * (X ^ 2 * F) -
      C 35 * (X ^ 3 * F) + C 35 * (X ^ 4 * F) - C 21 * (X ^ 5 * F) + C 7 * (X ^ 6 * F) - X ^ 7 * F := by
    simp only [map_ofNat]; ring
  have hR : (X * (1 - X + 11 * X ^ 2 - 12 * X ^ 3 + 6 * X ^ 4 - X ^ 5) : ℤ⟦X⟧) =
      X ^ 1 - X ^ 2 + C 11 * X ^ 3 - C 12 * X ^ 4 + C 6 * X ^ 5 - X ^ 6 := by
    simp only [map_ofNat]; ring
  have h := generating_function
  change ((1 - X) ^ 7 : ℤ⟦X⟧) * F = _ at h
  rw [hL, hR] at h
  have he := congrArg (coeff n) h
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', F, coeff_mk, coeff_X_pow,
    show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
    show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega,
    show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
    show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, if_true, if_false] at he
  omega

end A202807Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a202807.main :=
  ⟨A202807Proof.generating_function, A202807Proof.recurrence⟩
