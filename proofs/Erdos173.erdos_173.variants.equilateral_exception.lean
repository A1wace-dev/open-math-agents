import FormalConjectures.ErdosProblems.«173»

/-! Simplified 2-coloring of the plane avoiding unit equilateral triangles using horizontal strips. -/

open Affine
open scoped Congruent EuclideanGeometry

namespace OMA.E173

private noncomputable def hh : ℝ := Real.sqrt 3 / 2

private lemma hh_sq : hh ^ 2 = 3 / 4 := by norm_num [hh, div_pow, Real.sq_sqrt]

private lemma cmp (a b : ℝ) (h : Even ⌊a / hh⌋ ↔ Even ⌊b / hh⌋) :
    if ⌊a / hh⌋ = ⌊b / hh⌋ then (a - b) ^ 2 < 3 / 4 else 3 / 4 < (a - b) ^ 2 := by
  have hp : 0 < hh := by unfold hh; positivity
  have hab : a - b = hh * (a / hh - b / hh) := by field_simp [hp.ne']
  rw [hab, mul_pow, hh_sq]
  generalize a / hh = x at h ⊢; generalize b / hh = y at h ⊢
  have hx := Int.floor_le x; have hx' := Int.lt_floor_add_one x
  have hy := Int.floor_le y; have hy' := Int.lt_floor_add_one y
  split_ifs with heq
  · rw [heq] at hx hx'
    have : x - y < 1 := by linarith
    have : -1 < x - y := by linarith
    nlinarith
  · simp only [Int.even_iff] at h
    rcases (show ⌊x⌋ + 2 ≤ ⌊y⌋ ∨ ⌊y⌋ + 2 ≤ ⌊x⌋ by omega) with hc | hc
    · have : (⌊x⌋ : ℝ) + 2 ≤ ⌊y⌋ := by exact_mod_cast hc
      have : x - y < -1 := by linarith
      nlinarith
    · have : (⌊y⌋ : ℝ) + 2 ≤ ⌊x⌋ := by exact_mod_cast hc
      have : 1 < x - y := by linarith
      nlinarith

private lemma dist_one {p q : ℝ²} : dist p q = 1 ↔ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 1 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

end OMA.E173

open OMA.E173 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @Erdos173.erdos_173.variants.equilateral_exception := by
  let col (p : ℝ²) : Fin 2 := if Even ⌊p 1 / hh⌋ then 0 else 1
  let pts : Fin 3 → ℝ² := ![!₂[0, 0], !₂[1, 0], !₂[1 / 2, hh]]
  have dd : dist (pts 0) (pts 1) = 1 ∧ dist (pts 1) (pts 2) = 1 ∧ dist (pts 0) (pts 2) = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> apply dist_one.2 <;> simp [pts] <;> nlinarith [hh_sq]
  have indep : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_not_collinear_set]
    intro hcol
    rw [collinear_iff_of_mem (p₀ := (!₂[0, 0] : ℝ²)) (by simp)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨r1, hr1⟩ := hv (!₂[1, 0]) (by simp)
    obtain ⟨r2, hr2⟩ := hv (!₂[1 / 2, hh]) (by simp)
    have a0 := congrFun (congrArg (fun p : ℝ² => (p : Fin 2 → ℝ)) hr1) 0
    have a1 := congrFun (congrArg (fun p : ℝ² => (p : Fin 2 → ℝ)) hr1) 1
    have b1 := congrFun (congrArg (fun p : ℝ² => (p : Fin 2 → ℝ)) hr2) 1
    simp at a0 a1 b1
    have hv1 := a1.resolve_left (fun h => by simp [h] at a0)
    have hp : 0 < hh := by unfold hh; positivity
    simp [hv1, hp.ne'] at b1
  refine ⟨col, ⟨pts, indep⟩, by rw [dd.1, dd.2.1], by rw [dd.2.1, dist_comm, dd.2.2], ?_⟩
  rintro ⟨⟨P, _⟩, hcong, i, hi⟩
  have col_eq (p q : ℝ²) (h : col p = col q) : Even ⌊p 1 / hh⌋ ↔ Even ⌊q 1 / hh⌋ := by
    dsimp [col] at h; split_ifs at h <;> simp_all [-Int.not_even_iff_odd]
  have e1 := dist_one.1 ((hcong.dist_eq 0 1).trans dd.1)
  have e2 := dist_one.1 ((hcong.dist_eq 1 2).trans dd.2.1)
  have e3 := dist_one.1 ((hcong.dist_eq 0 2).trans dd.2.2)
  have hsum : (P 0 1 - P 1 1) ^ 2 + (P 1 1 - P 2 1) ^ 2 + (P 0 1 - P 2 1) ^ 2 = 3 / 2 := by
    have h4 : (P 0 0 - P 1 0) * (P 1 0 - P 2 0) = -1 / 2 - (P 0 1 - P 1 1) * (P 1 1 - P 2 1) := by
      have : P 0 0 - P 2 0 = (P 0 0 - P 1 0) + (P 1 0 - P 2 0) := by ring
      have : P 0 1 - P 2 1 = (P 0 1 - P 1 1) + (P 1 1 - P 2 1) := by ring
      nlinarith
    have hx := congrArg₂ (· * ·) (show (P 0 0 - P 1 0) ^ 2 = 1 - (P 0 1 - P 1 1) ^ 2 by linarith)
      (show (P 1 0 - P 2 0) ^ 2 = 1 - (P 1 1 - P 2 1) ^ 2 by linarith)
    rw [← mul_pow, h4] at hx
    linear_combination 2 * hx
  have p := cmp (P 0 1) (P 1 1) (col_eq _ _ ((hi 0).trans (hi 1).symm))
  have q := cmp (P 1 1) (P 2 1) (col_eq _ _ ((hi 1).trans (hi 2).symm))
  have r := cmp (P 0 1) (P 2 1) (col_eq _ _ ((hi 0).trans (hi 2).symm))
  split_ifs at p q r
  all_goals try (solve_by_elim [Eq.trans, Eq.symm])
  all_goals nlinarith [sq_nonneg (P 0 1 - P 1 1), sq_nonneg (P 1 1 - P 2 1), sq_nonneg (P 0 1 - P 2 1)]
