import OMAStatements.S_mo_490843
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination

namespace CodexTwo.Mo490843
noncomputable section
open Finset PowerSeries OMA.S_mo_490843
open scoped BigOperators Polynomial

abbrev P := ℤ[X]
abbrev Series := PowerSeries P
abbrev z : P := Polynomial.X
abbrev Z : Series := C z

def tc : ℕ → ℕ → P
  | 0, _ => 1
  | n + 1, h => Polynomial.C (h + 1 : ℤ) * tc n h +
      z * ∑ i ∈ (range (n + 1)).attach, tc i.val h * tc (n - i.val) (h + 1)
termination_by n _h => n
decreasing_by all_goals first | omega | exact mem_range.mp i.property

def T (h : ℕ) : Series := PowerSeries.mk fun n ↦ tc n h

theorem Teq (h : ℕ) :
    T h = 1 + X * (C (Polynomial.C (h + 1 : ℤ)) * T h + Z * (T h * T (h + 1))) := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero => simp [T, tc.eq_1]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, map_add, coeff_C_mul, coeff_C_mul, coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_one, Nat.succ_ne_zero, if_false, zero_add, T, coeff_mk]
    rw [tc.eq_2, Finset.sum_attach (range (n + 1)) fun i ↦ tc i h * tc (n - i) (h + 1)]

def d (S : Series) : Series := PowerSeries.mk fun n ↦ Polynomial.derivative (coeff n S)
@[simp] theorem cd (S : Series) (n : ℕ) : coeff n (d S) = Polynomial.derivative (coeff n S) := coeff_mk _ _
theorem d_add (A B : Series) : d (A + B) = d A + d B := PowerSeries.ext fun _ ↦ by simp
theorem d_sub (A B : Series) : d (A - B) = d A - d B := PowerSeries.ext fun _ ↦ by simp
theorem d_C (p : P) : d (C p) = C (Polynomial.derivative p) := PowerSeries.ext fun n ↦ by by_cases hn : n = 0 <;> simp [coeff_C, hn]
theorem d_X : d X = 0 := PowerSeries.ext fun n ↦ by by_cases hn : n = 1 <;> simp [coeff_X, hn]
theorem d_mul (A B : Series) : d (A * B) = d A * B + A * d B := PowerSeries.ext fun n ↦ by
  simp only [cd, coeff_mul, map_add, Polynomial.derivative_sum, Polynomial.derivative_mul, sum_add_distrib]
theorem d_one : d 1 = 0 := by rw [← map_one C, d_C, Polynomial.derivative_one, map_zero]

theorem dT (h : ℕ) : d (T h) = X * (T h) ^ 2 * (T (h + 1) + Z * d (T (h + 1))) := by
  let K : Series := 1 - X * (C (Polynomial.C (h + 1 : ℤ)) + Z * T (h + 1))
  have hc : K * T h = 1 := by have := Teq h; dsimp [K]; linear_combination this
  have hd : d K = -(X * (T (h + 1) + Z * d (T (h + 1)))) := by
    dsimp [K]; simp only [d_sub, d_one, d_mul, d_X, zero_mul, zero_add, d_add, d_C,
      Polynomial.derivative_C, Polynomial.derivative_X, map_zero, map_one, one_mul, zero_sub]
  have hp : d (K * T h) = 0 := hc ▸ d_one
  rw [d_mul, hd] at hp
  linear_combination T h * hp - d (T h) * hc

theorem Tsub (h : ℕ) : T (h + 1) - T h = X * T h * T (h + 1) * (1 + Z * (T (h + 2) - T (h + 1))) := by
  have h₀ := Teq h; have h₁ := Teq (h + 1)
  rw [Nat.cast_add, Nat.cast_one, map_add, map_one, map_add, map_one] at h₁
  linear_combination T h * h₁ - T (h + 1) * h₀

def err (h : ℕ) : Series := d (T h) - T h * (T (h + 1) - T h)

theorem err0 (h : ℕ) : err h = 0 := by
  have eq (j : ℕ) : err j = X * (Z * (T j) ^ 2 * err (j + 1)) := by unfold err; rw [dT, Tsub j]; ring
  have hz : ∀ n h, coeff n (err h) = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h; cases n with
      | zero => rw [eq]; simp
      | succ n =>
        rw [eq, coeff_succ_X_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        exact sum_eq_zero fun i _ ↦ by rw [ih (n - i) (by omega) (h + 1), mul_zero]
  exact PowerSeries.ext fun n ↦ by simp [hz]

def S : Series := Z * T 0

theorem S_eq : S = Z + X * (Z * d S + S * S) := by
  have h := Teq 0; have he := err0 0
  dsimp [err] at he
  simp only [Nat.cast_zero, zero_add, map_one] at h he
  rw [S, d_mul, d_C, Polynomial.derivative_X, map_one, one_mul]
  linear_combination Z * h - X * Z ^ 2 * he

def M (k : ℕ) : P →ₗ[ℤ] ℤ := Polynomial.lsum fun j ↦ (j : ℤ) ^ k • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)

theorem Mm (k j : ℕ) (a : ℤ) : M k (Polynomial.monomial j a) = (j : ℤ) ^ k * a := by
  change (Polynomial.monomial j a).sum _ = _
  rw [Polynomial.sum_monomial_index]
  · rfl
  · simp

theorem Mmul (k : ℕ) (p q : P) :
    M k (p * q) = ∑ j ∈ range (k + 1), (k.choose j : ℤ) * M j p * M (k - j) q := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' =>
    rw [add_mul, map_add, hp, hp', ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [map_add]; ring
  | monomial a x =>
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' =>
      rw [mul_add, map_add, hq, hq', ← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ by rw [map_add]; ring
    | monomial b y =>
      simp only [Polynomial.monomial_mul_monomial, Mm, Nat.cast_add]
      rw [add_pow, sum_mul]
      exact sum_congr rfl fun j _ ↦ by ring

theorem Meul (k : ℕ) (p : P) : M k (z * Polynomial.derivative p) = M (k + 1) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | monomial j a =>
    cases j with
    | zero => rw [Polynomial.derivative_monomial, Mm]; simp
    | succ j =>
      rw [Polynomial.derivative_monomial_succ, show z = Polynomial.monomial 1 1 from Polynomial.monomial_one_one_eq_X.symm,
        Polynomial.monomial_mul_monomial, one_mul, Nat.add_comm 1 j]
      simp only [Mm, Nat.cast_succ, pow_succ]; ring

theorem M0 (p : P) : M 0 p = Polynomial.eval 1 p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial j a => simp [Mm]

theorem rmom (n k : ℕ) : (R n k : ℤ) = M k (coeff n S) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    cases n with
    | zero =>
      have he := congrArg (coeff 0) S_eq; simp at he
      change constantCoeff S = z at he
      rw [coeff_zero_eq_constantCoeff, he, show z = Polynomial.monomial 1 1 from Polynomial.monomial_one_one_eq_X.symm,
        Mm, R.eq_1]; simp
    | succ n =>
      have he := congrArg (coeff (n + 1)) S_eq
      rw [map_add, coeff_succ_X_mul, map_add, coeff_C_mul, cd, coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
      simp only [coeff_C, Nat.succ_ne_zero, if_false, zero_add] at he
      rw [he, map_add, Meul, map_sum, ← ih n (by omega), R.eq_2]
      push_cast; congr 1
      rw [Finset.sum_attach (range (n + 1)) fun i ↦ ∑ j ∈ range (k + 1), (k.choose j : ℤ) * (R (n - i) j : ℤ) * (R i (k - j) : ℤ)]
      refine sum_congr rfl fun i hi ↦ ?_
      rw [mul_comm (coeff i S) (coeff (n - i) S), Mmul]
      exact sum_congr rfl fun j _ ↦ by rw [← ih i (mem_range.mp hi), ← ih (n - i) (by omega)]

theorem spec (F : ℕ → PowerSeries ℤ)
    (hF : ∀ h : ℕ, F h = 1 + X * (C ((h + 1 : ℕ) : ℤ) * F h + F (h + 1) * F h))
    (n h : ℕ) : Polynomial.eval 1 (coeff n (T h)) = coeff n (F h) := by
  induction n using Nat.strong_induction_on generalizing h with
  | h n ih =>
    cases n with
    | zero =>
      have he := congrArg (coeff 0) (hF h)
      simp only [coeff_zero_eq_constantCoeff, map_add, map_one, map_mul, constantCoeff_X, zero_mul, add_zero] at he
      simp [T, tc.eq_1, coeff_zero_eq_constantCoeff, he]
    | succ n =>
      have he := congrArg (coeff (n + 1)) (hF h); have ht := congrArg (coeff (n + 1)) (Teq h)
      rw [mul_comm (F (h + 1)) (F h)] at he
      rw [map_add, coeff_succ_X_mul, map_add, coeff_C_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
      rw [map_add, coeff_succ_X_mul, map_add, coeff_C_mul, coeff_C_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at ht
      simp only [coeff_one, Nat.succ_ne_zero, if_false, zero_add] at he ht
      rw [ht, he]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        one_mul, Polynomial.eval_finsetSum, ih n (by omega)]
      push_cast; congr 1
      exact sum_congr rfl fun i hi ↦ by rw [ih i (mem_range.mp hi), ih (n - i) (by omega)]

end
end CodexTwo.Mo490843

open CodexTwo.Mo490843 in
theorem OMA.solution : type_of% @OMA.S_mo_490843.main := fun F hF n ↦ by
  rw [rmom, M0, S, PowerSeries.coeff_C_mul, Polynomial.eval_mul, Polynomial.eval_X, one_mul, spec F hF]
