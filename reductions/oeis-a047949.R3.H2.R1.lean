import OMAReductions.R_oeis_a047949_R3
import Mathlib

-- Reduction oeis-a047949.R3.H2.R1 of oeis-a047949.R3.H2
-- Credit: @A1wace-dev

/-!
Discrete Hardy-Littlewood / von Mangoldt Fourier reduction for `oeis-a047949.R3.H2`.

For every even `n > 20000`, we form the discrete exponential sum
`S(n, r) = sum_{0 < a < 2n} Lambda(a) * exp(I * pi * r * a / n)` on `ZMod (2n)`.
This file proves unconditionally:
1. Exact discrete Goldbach-Parseval identity:
   `Re (sum_{r < 2n} S(n, r)^2) = 2n * sum_{0 < a < 2n} Lambda(a) * Lambda(2n - a)`.
2. Exact extraction of the two principal major arcs `r = 0` and `r = n`, yielding
   `Re(S(n, 0)^2) + Re(S(n, n)^2) = 2 * Psi^2 - 4 * Psi * E_2 + 4 * E_2^2`.
3. Conjugate symmetry `S(n, 2n - r) = conj(S(n, r))`, halving the remaining modes to `0 < r < n`.
4. Positivity of the prime-prime von Mangoldt sum implies `exists m <= n, Prime (n - m) /\ Prime (n + m)`.

This reduces `oeis-a047949.R3.H2` to:
- `H1`: unconditional upper bound on the higher-prime-power error and even-power defect `E_2`
  (proved separately in `proofs/oeis-a047949.R3.H2.R1.H1.lean`);
- `H2`: the prime-power-free discrete circle-method lower bound on `0 < r < n`.
-/

namespace OMA.R_oeis_a047949_R3_H2_R1

private noncomputable def expSum (n r : ℕ) : ℂ :=
  ∑ a ∈ Finset.Ioo 0 (2 * n),
    (ArithmeticFunction.vonMangoldt a : ℂ) *
      Complex.exp (Complex.I * Real.pi * (r : ℂ) * (a : ℂ) / (n : ℂ))

private lemma exp_phase_pow (n r k : ℕ) :
    Complex.exp (Complex.I * Real.pi * (r : ℂ) * (k : ℂ) / (n : ℂ)) =
      (Complex.exp (Complex.I * Real.pi * (k : ℂ) / (n : ℂ))) ^ r := by
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma exp_orthogonality (n a b : ℕ) (hn : 0 < n)
    (ha : a ∈ Finset.Ioo 0 (2 * n)) (hb : b ∈ Finset.Ioo 0 (2 * n)) :
    ∑ r ∈ Finset.range (2 * n),
      Complex.exp (Complex.I * Real.pi * (r : ℂ) * ((a + b : ℕ) : ℂ) / (n : ℂ)) =
      if a + b = 2 * n then ((2 * n : ℕ) : ℂ) else 0 := by
  have ha' : 0 < a ∧ a < 2 * n := Finset.mem_Ioo.mp ha
  have hb' : 0 < b ∧ b < 2 * n := Finset.mem_Ioo.mp hb
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let z : ℂ := Complex.exp (Complex.I * Real.pi * ((a + b : ℕ) : ℂ) / (n : ℂ))
  have hsum :
      ∑ r ∈ Finset.range (2 * n),
        Complex.exp (Complex.I * Real.pi * (r : ℂ) * ((a + b : ℕ) : ℂ) / (n : ℂ)) =
      ∑ r ∈ Finset.range (2 * n), z ^ r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    exact exp_phase_pow n r (a + b)
  rw [hsum]
  split_ifs with hab
  · have hz : z = 1 := by
      dsimp only [z]
      rw [hab]
      have harg : Complex.I * Real.pi * ((2 * n : ℕ) : ℂ) / (n : ℂ) =
          (1 : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hnC]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I 1
    simp [hz]
  · have hz_ne : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨k, hk⟩
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hmul : Complex.I * Real.pi * ((a + b : ℕ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) * (n : ℂ) := by
        exact (div_eq_iff hnC).mp hk
      have hmul2 : (Complex.I * Real.pi) * ((a + b : ℕ) : ℂ) =
          (Complex.I * Real.pi) * ((2 * k * (n : ℤ) : ℤ) : ℂ) := by
        push_cast at hmul ⊢
        linear_combination hmul
      have hcast : ((a + b : ℕ) : ℂ) = ((2 * k * (n : ℤ) : ℤ) : ℂ) :=
        mul_left_cancel₀ (mul_ne_zero hI hpi) hmul2
      have hint : ((a + b : ℕ) : ℤ) = 2 * k * (n : ℤ) := by
        exact_mod_cast hcast
      have hlo : (2 : ℤ) ≤ 2 * k * (n : ℤ) := by omega
      have hhi : 2 * k * (n : ℤ) < 4 * (n : ℤ) := by omega
      have hk1 : k = 1 := by nlinarith
      subst hk1
      omega
    have hz_pow : z ^ (2 * n) = 1 := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      have harg : ((2 * n : ℕ) : ℂ) * (Complex.I * Real.pi * ((a + b : ℕ) : ℂ) / (n : ℂ)) =
          ((a + b : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hnC]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (a + b : ℕ)
    rw [geom_sum_eq hz_ne, hz_pow, sub_self, zero_div]

private lemma sum_expSum_sq (n : ℕ) (hn : 0 < n) :
    (∑ r ∈ Finset.range (2 * n), (expSum n r) ^ 2).re =
      (2 * n : ℝ) * ∑ a ∈ Finset.Ioo 0 (2 * n),
        ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (2 * n - a) := by
  have hC :
      ∑ r ∈ Finset.range (2 * n), (expSum n r) ^ 2 =
        ((2 * n : ℕ) : ℂ) * ∑ a ∈ Finset.Ioo 0 (2 * n),
          ((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (2 * n - a) : ℝ) : ℂ) := by
    have hsq : ∀ r : ℕ, (expSum n r) ^ 2 =
        ∑ a ∈ Finset.Ioo 0 (2 * n), ∑ b ∈ Finset.Ioo 0 (2 * n),
          ((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b : ℝ) : ℂ) *
            Complex.exp (Complex.I * Real.pi * (r : ℂ) * ((a + b : ℕ) : ℂ) / (n : ℂ)) := by
      intro r
      rw [sq, expSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      have harg :
          Complex.I * Real.pi * (r : ℂ) * ((a : ℂ) + (b : ℂ)) / (n : ℂ) =
          Complex.I * Real.pi * (r : ℂ) * (a : ℂ) / (n : ℂ) +
            Complex.I * Real.pi * (r : ℂ) * (b : ℂ) / (n : ℂ) := by ring
      rw [harg, Complex.exp_add]
      ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hswap :
        ∑ a ∈ Finset.Ioo 0 (2 * n),
          ∑ r ∈ Finset.range (2 * n),
            ∑ b ∈ Finset.Ioo 0 (2 * n),
              ((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b : ℝ) : ℂ) *
                Complex.exp (Complex.I * Real.pi * (r : ℂ) * ((a + b : ℕ) : ℂ) / (n : ℂ)) =
        ∑ a ∈ Finset.Ioo 0 (2 * n),
          ∑ b ∈ Finset.Ioo 0 (2 * n),
            ((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b : ℝ) : ℂ) *
              ∑ r ∈ Finset.range (2 * n),
                Complex.exp (Complex.I * Real.pi * (r : ℂ) * ((a + b : ℕ) : ℂ) / (n : ℂ)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : 0 < a ∧ a < 2 * n := Finset.mem_Ioo.mp ha
    have hinner :
        ∑ b ∈ Finset.Ioo 0 (2 * n),
          ((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b : ℝ) : ℂ) *
            ∑ r ∈ Finset.range (2 * n),
              Complex.exp (Complex.I * Real.pi * (r : ℂ) * ((a + b : ℕ) : ℂ) / (n : ℂ)) =
        ∑ b ∈ Finset.Ioo 0 (2 * n),
          if b = 2 * n - a then
            ((2 * n : ℕ) : ℂ) *
              ((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt b : ℝ) : ℂ)
          else 0 := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [exp_orthogonality n a b hn ha hb]
      split_ifs with h1 h2 h2
      · ring
      · omega
      · omega
      · simp
    rw [hinner, Finset.sum_ite_eq']
    have hmem : 2 * n - a ∈ Finset.Ioo 0 (2 * n) := Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    rw [if_pos hmem]
  rw [hC]
  have hcast :
      ((2 * n : ℕ) : ℂ) * ∑ a ∈ Finset.Ioo 0 (2 * n),
        ((ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (2 * n - a) : ℝ) : ℂ) =
      (((2 * n : ℝ) * ∑ a ∈ Finset.Ioo 0 (2 * n),
        ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (2 * n - a) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

private lemma expSum_zero (n : ℕ) :
    ((expSum n 0) ^ 2).re =
      (∑ a ∈ Finset.Ioo 0 (2 * n), ArithmeticFunction.vonMangoldt a) ^ 2 := by
  have h0 : expSum n 0 =
      ((∑ a ∈ Finset.Ioo 0 (2 * n), ArithmeticFunction.vonMangoldt a : ℝ) : ℂ) := by
    unfold expSum
    simp [Complex.ofReal_sum]
  rw [h0, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma expSum_half (n : ℕ) (hn : 0 < n) :
    ((expSum n n) ^ 2).re =
      (2 * (∑ a ∈ (Finset.Ioo 0 (2 * n)).filter Even, ArithmeticFunction.vonMangoldt a) -
        ∑ a ∈ Finset.Ioo 0 (2 * n), ArithmeticFunction.vonMangoldt a) ^ 2 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval : expSum n n =
      ((∑ a ∈ Finset.Ioo 0 (2 * n), ArithmeticFunction.vonMangoldt a * (-1 : ℝ) ^ a : ℝ) : ℂ) := by
    unfold expSum
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have harg : Complex.I * Real.pi * (n : ℂ) * (a : ℂ) / (n : ℂ) =
        (a : ℂ) * (Real.pi * Complex.I) := by
      field_simp [hnC]
    rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    push_cast
    rfl
  have halt :
      ∑ a ∈ Finset.Ioo 0 (2 * n), ArithmeticFunction.vonMangoldt a * (-1 : ℝ) ^ a =
      2 * (∑ a ∈ (Finset.Ioo 0 (2 * n)).filter Even, ArithmeticFunction.vonMangoldt a) -
        ∑ a ∈ Finset.Ioo 0 (2 * n), ArithmeticFunction.vonMangoldt a := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioo 0 (2 * n)) Even
      (fun a => ArithmeticFunction.vonMangoldt a * (-1 : ℝ) ^ a)]
    have hev :
        ∑ a ∈ (Finset.Ioo 0 (2 * n)).filter Even,
          ArithmeticFunction.vonMangoldt a * (-1 : ℝ) ^ a =
        ∑ a ∈ (Finset.Ioo 0 (2 * n)).filter Even, ArithmeticFunction.vonMangoldt a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have he : Even a := (Finset.mem_filter.mp ha).2
      rw [he.neg_one_pow, mul_one]
    have hodd :
        ∑ a ∈ (Finset.Ioo 0 (2 * n)).filter (fun a => ¬ Even a),
          ArithmeticFunction.vonMangoldt a * (-1 : ℝ) ^ a =
        - ∑ a ∈ (Finset.Ioo 0 (2 * n)).filter (fun a => ¬ Even a),
          ArithmeticFunction.vonMangoldt a := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ho : Odd a := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp ha).2
      rw [ho.neg_one_pow]
      ring
    have htot := Finset.sum_filter_add_sum_filter_not (Finset.Ioo 0 (2 * n)) Even
      (fun a => ArithmeticFunction.vonMangoldt a)
    linarith
  rw [hval, halt, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma expSum_conj (n r : ℕ) (hn : 0 < n) (hr : r ≤ 2 * n) :
    expSum n (2 * n - r) = starRingEnd ℂ (expSum n r) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold expSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  have hsub : ((2 * n - r : ℕ) : ℂ) = 2 * (n : ℂ) - (r : ℂ) := by
    rw [Nat.cast_sub hr]
    push_cast
    rfl
  rw [hsub]
  have harg :
      Complex.I * Real.pi * (2 * (n : ℂ) - (r : ℂ)) * (a : ℂ) / (n : ℂ) =
      (a : ℤ) * (2 * Real.pi * Complex.I) +
        (starRingEnd ℂ) (Complex.I * Real.pi * (r : ℂ) * (a : ℂ) / (n : ℂ)) := by
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
    push_cast
    field_simp [hnC]
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

private lemma sum_range_split (n : ℕ) (hn : 0 < n) :
    (∑ r ∈ Finset.range (2 * n), (expSum n r) ^ 2).re =
      ((expSum n 0) ^ 2).re + ((expSum n n) ^ 2).re +
        2 * (∑ r ∈ Finset.Ioo 0 n, (expSum n r) ^ 2).re := by
  have hset : Finset.range (2 * n) =
      insert 0 (insert n (Finset.Ioo 0 n ∪ Finset.Ioo n (2 * n))) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]
    omega
  have h0not : (0 : ℕ) ∉ insert n (Finset.Ioo 0 n ∪ Finset.Ioo n (2 * n)) := by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]
    omega
  have hnnot : n ∉ Finset.Ioo 0 n ∪ Finset.Ioo n (2 * n) := by
    simp only [Finset.mem_union, Finset.mem_Ioo]
    omega
  have hdisj : Disjoint (Finset.Ioo 0 n) (Finset.Ioo n (2 * n)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_Ioo] at hr1 hr2
    omega
  rw [hset, Finset.sum_insert h0not, Finset.sum_insert hnnot, Finset.sum_union hdisj]
  simp only [Complex.add_re]
  have hmirror :
      (∑ r ∈ Finset.Ioo n (2 * n), (expSum n r) ^ 2).re =
        (∑ r ∈ Finset.Ioo 0 n, (expSum n r) ^ 2).re := by
    simp only [Complex.re_sum]
    refine Finset.sum_bij (fun r _ => 2 * n - r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Ioo] at hr ⊢
      omega
    · intro r1 hr1 r2 hr2 heq
      simp only [Finset.mem_Ioo] at hr1 hr2
      omega
    · intro s hs
      simp only [Finset.mem_Ioo] at hs
      refine ⟨2 * n - s, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr
      simp only [Finset.mem_Ioo] at hr
      have hconj := expSum_conj n (2 * n - r) hn (by omega)
      have hrr : 2 * n - (2 * n - r) = r := by omega
      rw [hrr] at hconj
      rw [hconj, ← map_pow, Complex.conj_re]
  linarith

/-- Upper bound on the higher-prime-power Goldbach error and the principal even-power defect. -/
def H1 : Prop :=
  ∀ n : ℕ, 20000 < n → Even n →
    (n : ℝ) * ∑ a ∈ (Finset.Ioo 0 (2 * n)).filter (fun a => ¬ (Nat.Prime a ∧ Nat.Prime (2 * n - a))),
      ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (2 * n - a)
      + 2 * (∑ a ∈ Finset.Ioo 0 (2 * n), ArithmeticFunction.vonMangoldt a) *
          (∑ a ∈ (Finset.Ioo 0 (2 * n)).filter Even, ArithmeticFunction.vonMangoldt a)
      ≤ 2 * (∑ a ∈ Finset.Ioo 0 (2 * n), ArithmeticFunction.vonMangoldt a) * Real.log (2 * n)
        + 2 * (n : ℝ) * ((Nat.sqrt (2 * n) / 3 + 3 : ℕ) : ℝ) * (Real.log (2 * n)) ^ 2

/-- Discrete circle-method lower bound over the halved non-principal modes `0 < r < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 20000 < n → Even n →
    2 * (∑ a ∈ Finset.Ioo 0 (2 * n), ArithmeticFunction.vonMangoldt a) * Real.log (2 * n)
      + 2 * (n : ℝ) * ((Nat.sqrt (2 * n) / 3 + 3 : ℕ) : ℝ) * (Real.log (2 * n)) ^ 2
    < (∑ a ∈ Finset.Ioo 0 (2 * n), ArithmeticFunction.vonMangoldt a) ^ 2
      + (∑ r ∈ Finset.Ioo 0 n,
          (∑ a ∈ Finset.Ioo 0 (2 * n),
            (ArithmeticFunction.vonMangoldt a : ℂ) *
              Complex.exp (Complex.I * Real.pi * (r : ℂ) * (a : ℂ) / (n : ℂ))) ^ 2).re

/-- Main reduction: `H1` and `H2` imply `OMA.R_oeis_a047949_R3.H2`. -/
theorem main : H1 → H2 → OMA.R_oeis_a047949_R3.H2 := by
  intro h1 h2 n _ hn20000 heven
  have hn : 0 < n := by omega
  have hparseval := sum_expSum_sq n hn
  have hsplit := sum_range_split n hn
  have h0 := expSum_zero n
  have hhalf := expSum_half n hn
  have hbound := h1 n hn20000 heven
  have hcircle := h2 n hn20000 heven
  set Ψ : ℝ := ∑ a ∈ Finset.Ioo 0 (2 * n), ArithmeticFunction.vonMangoldt a
  set E2 : ℝ := ∑ a ∈ (Finset.Ioo 0 (2 * n)).filter Even, ArithmeticFunction.vonMangoldt a
  set R_all : ℝ := ∑ a ∈ Finset.Ioo 0 (2 * n),
    ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (2 * n - a)
  set R_prime : ℝ := ∑ a ∈ (Finset.Ioo 0 (2 * n)).filter
    (fun a => Nat.Prime a ∧ Nat.Prime (2 * n - a)),
    ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (2 * n - a)
  set R_err : ℝ := ∑ a ∈ (Finset.Ioo 0 (2 * n)).filter
    (fun a => ¬ (Nat.Prime a ∧ Nat.Prime (2 * n - a))),
    ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (2 * n - a)
  have hRsplit : R_prime + R_err = R_all :=
    Finset.sum_filter_add_sum_filter_not (Finset.Ioo 0 (2 * n))
      (fun a => Nat.Prime a ∧ Nat.Prime (2 * n - a))
      (fun a => ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (2 * n - a))
  have hE2sq : 0 ≤ 2 * E2 ^ 2 := by positivity
  have hId : (n : ℝ) * R_all =
      Ψ ^ 2 - 2 * Ψ * E2 + 2 * E2 ^ 2 +
        (∑ r ∈ Finset.Ioo 0 n, (expSum n r) ^ 2).re := by
    have hcomb : (2 * n : ℝ) * R_all =
        Ψ ^ 2 + (2 * E2 - Ψ) ^ 2 + 2 * (∑ r ∈ Finset.Ioo 0 n, (expSum n r) ^ 2).re := by
      linarith
    linarith
  have hprime_pos : 0 < (n : ℝ) * R_prime := by
    have hcircle' :
        2 * Ψ * Real.log (2 * n) +
          2 * (n : ℝ) * ((Nat.sqrt (2 * n) / 3 + 3 : ℕ) : ℝ) * (Real.log (2 * n)) ^ 2 <
        Ψ ^ 2 + (∑ r ∈ Finset.Ioo 0 n, (expSum n r) ^ 2).re := hcircle
    have hdiff : (n : ℝ) * R_prime = (n : ℝ) * R_all - (n : ℝ) * R_err := by
      rw [← hRsplit]
      ring
    linarith
  have hRprime_pos : 0 < R_prime := by
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    nlinarith
  have hRprime_ne : R_prime ≠ 0 := ne_of_gt hRprime_pos
  obtain ⟨a, ha_mem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hRprime_ne
  rw [Finset.mem_filter, Finset.mem_Ioo] at ha_mem
  obtain ⟨⟨ha_pos, ha_lt⟩, ha_p, hna_p⟩ := ha_mem
  by_cases hle : a ≤ n
  · refine ⟨n - a, by omega, ?_, ?_⟩
    · rwa [show n - (n - a) = a by omega]
    · rwa [show n + (n - a) = 2 * n - a by omega]
  · refine ⟨a - n, by omega, ?_, ?_⟩
    · rwa [show n - (a - n) = 2 * n - a by omega]
    · rwa [show n + (a - n) = a by omega]

end OMA.R_oeis_a047949_R3_H2_R1
