import OMAReductions.R_wpc_nakayama_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Step wpc-nakayama-conjecture.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction wpc-nakayama-conjecture.R1.H2.R1.H2.R1
-- Credit: @A1wace-dev

/-
Unconditional proof of `OMA.R_wpc_nakayama_conjecture_R1_H2_R1_H2_R1.H1`:
Every 3-dimensional noncommutative algebra `A` over any field `k` admits a `T_2(k)` Peirce basis
`(e1, e2, z)` with `e1^2 = e1`, `e2^2 = e2`, `e1 + e2 = 1`, `e1 * e2 = e2 * e1 = 0`,
`e2 * z = z = z * e1`, `e1 * z = z * e2 = z^2 = 0`.
Taking `(a, b, c, w) = (z, e2, e1, z)` witnesses the failure of Double-Annihilator Factoring.
-/

namespace OMA.P_wpc_nakayama_conjecture_R1_H2_R1_H2_R1_H1

private lemma li_three_of_noncomm {k A : Type} [Field k] [Ring A] [Algebra k A]
    {x y : A} (hxy : x * y ≠ y * x) :
    LinearIndependent k (![(1 : A), x, y]) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • (1 : A) + c 1 • x + c 2 • y = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hc
  have hc2 : c 2 = 0 := by
    by_contra h2
    have hy : y = (-(c 2)⁻¹ * c 0) • (1 : A) + (-(c 2)⁻¹ * c 1) • x := by
      have h1 : c 2 • y = -(c 0 • (1 : A) + c 1 • x) := eq_neg_of_add_eq_zero_right hsum
      have h2' := congrArg (fun z : A => (c 2)⁻¹ • z) h1
      rw [smul_smul, inv_mul_cancel₀ h2, one_smul] at h2'
      rw [h2', smul_neg, smul_add, smul_smul, smul_smul, neg_add]
      simp only [neg_mul, neg_smul]
    apply hxy
    rw [hy]
    simp [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  have hsum1 : c 0 • (1 : A) + c 1 • x = 0 := by simpa [hc2] using hsum
  have hc1 : c 1 = 0 := by
    by_contra h1
    have hx : x = (-(c 1)⁻¹ * c 0) • (1 : A) := by
      have h0 : c 1 • x = -(c 0 • (1 : A)) := eq_neg_of_add_eq_zero_right hsum1
      have h1' := congrArg (fun z : A => (c 1)⁻¹ • z) h0
      rw [smul_smul, inv_mul_cancel₀ h1, one_smul] at h1'
      rw [h1', smul_neg, smul_smul]
      simp only [neg_mul, neg_smul]
    apply hxy
    rw [hx]
    simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  have hc0 : c 0 = 0 := by
    have h0 : c 0 • (1 : A) = 0 := by simpa [hc1] using hsum1
    have h1ne0 : (1 : A) ≠ 0 := by
      intro h10
      apply hxy
      have h0A : ∀ a : A, a = 0 := fun a => by simpa [h10] using (mul_one a).symm
      rw [h0A (x * y), h0A (y * x)]
    exact (smul_eq_zero.mp h0).resolve_right h1ne0
  intro i
  fin_cases i <;> assumption

private lemma expand_three {k A : Type} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    (hdim : Module.finrank k A = 3) {v : Fin 3 → A} (hli : LinearIndependent k v) (a : A) :
    ∃ α β γ : k, a = α • v 0 + β • v 1 + γ • v 2 := by
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  refine ⟨B.repr a 0, B.repr a 1, B.repr a 2, ?_⟩
  have hsum := (B.sum_repr a).symm
  simpa [B, Fin.sum_univ_three, add_assoc] using hsum

private lemma coeff_eq_zero_three {k A : Type} [Field k] [Ring A] [Algebra k A]
    {v : Fin 3 → A} (hli : LinearIndependent k v) {α β γ : k}
    (h : α • v 0 + β • v 1 + γ • v 2 = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  have hfun := Fintype.linearIndependent_iff.mp hli ![α, β, γ] (by
    simpa [Fin.sum_univ_three, add_assoc] using h)
  exact ⟨hfun 0, hfun 1, hfun 2⟩

private lemma obstruction_of_peirce {k A : Type} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (hdim : Module.finrank k A = 3)
    {e₁ e₂ z : A} (he1_ne : e₁ ≠ 0) (he2_ne : e₂ ≠ 0) (hz_ne : z ≠ 0)
    (he1sq : e₁ * e₁ = e₁) (he2sq : e₂ * e₂ = e₂)
    (he12 : e₁ * e₂ = 0) (_he21 : e₂ * e₁ = 0)
    (he1z : e₁ * z = 0) (hze1 : z * e₁ = z)
    (he2z : e₂ * z = z) (hze2 : z * e₂ = 0) (hzsq : z * z = 0) :
    ∃ a b c w : A,
      (∀ r : A, r * a = 0 → r * b = 0) ∧
      (∀ r : A, a * r = 0 → c * r = 0) ∧
      w * c = a ∧
      ∀ u : A, w * u ≠ b := by
  have hli : LinearIndependent k (![e₁, e₂, z]) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • e₁ + c 1 • e₂ + c 2 • z = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have hc0 : c 0 = 0 := by
      have hm := congrArg (fun t => e₁ * t) hsum
      simp only [mul_add, mul_zero, Algebra.mul_smul_comm, he1sq, he12, he1z, smul_zero, add_zero] at hm
      exact (smul_eq_zero.mp hm).resolve_right he1_ne
    have hc1 : c 1 = 0 := by
      have hm := congrArg (fun t => t * e₂) hsum
      simp only [add_mul, zero_mul, Algebra.smul_mul_assoc, he12, he2sq, hze2, smul_zero,
        zero_add, add_zero] at hm
      exact (smul_eq_zero.mp hm).resolve_right he2_ne
    have hc2 : c 2 = 0 := by
      have h2 : c 2 • z = 0 := by simpa [hc0, hc1] using hsum
      exact (smul_eq_zero.mp h2).resolve_right hz_ne
    intro i
    fin_cases i <;> assumption
  refine ⟨z, e₂, e₁, z, ?_, ?_, hze1, ?_⟩
  · intro r hrz
    obtain ⟨α, β, γ, rfl⟩ := expand_three hdim hli r
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hrz ⊢
    have h1 : β • z = 0 := by
      simpa [add_mul, Algebra.smul_mul_assoc, he1z, he2z, hzsq] using hrz
    have hβ : β = 0 := (smul_eq_zero.mp h1).resolve_right hz_ne
    simp [add_mul, Algebra.smul_mul_assoc, he12, hze2, hβ]
  · intro r hzr
    obtain ⟨α, β, γ, rfl⟩ := expand_three hdim hli r
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hzr ⊢
    have h1 : α • z = 0 := by
      simpa [mul_add, Algebra.mul_smul_comm, hze1, hze2, hzsq] using hzr
    have hα : α = 0 := (smul_eq_zero.mp h1).resolve_right hz_ne
    simp [mul_add, Algebra.mul_smul_comm, he12, he1z, hα]
  · intro u hzu
    obtain ⟨α, β, γ, rfl⟩ := expand_three hdim hli u
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hzu
    have h1 : α • z = e₂ := by
      simpa [mul_add, Algebra.mul_smul_comm, hze1, hze2, hzsq] using hzu
    have h0 : (0 : k) • (![e₁, e₂, z] 0) + (-1 : k) • (![e₁, e₂, z] 1) + α • (![e₁, e₂, z] 2) = 0 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, zero_add,
        neg_smul, one_smul]
      rw [h1]
      abel
    have hneg := (coeff_eq_zero_three hli h0).2.1
    exact absurd hneg (neg_ne_zero.mpr one_ne_zero)

end OMA.P_wpc_nakayama_conjecture_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wpc_nakayama_conjecture_R1_H2_R1_H2_R1.H1 := by
  open OMA.P_wpc_nakayama_conjecture_R1_H2_R1_H2_R1_H1 in
  intro k A _ _ _ _ hdim ⟨x, y, hxy⟩
  have hli0 := li_three_of_noncomm (k := k) hxy
  obtain ⟨a, b, c, hmul_xy⟩ := expand_three hdim hli0 (x * y)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hmul_xy
  let x' : A := x - c • (1 : A)
  let y' : A := y - b • (1 : A)
  have hnc' : x' * y' ≠ y' * x' := by
    intro heq
    apply hxy
    have h1 : x' * y' - y' * x' = x * y - y * x := by
      simp only [x', y', mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        smul_sub, smul_smul, mul_one, one_mul]
      rw [mul_comm c b]
      abel
    rw [heq, sub_self] at h1
    exact sub_eq_zero.mp h1.symm
  have hxy'_eq : x' * y' = (a + b * c) • (1 : A) := by
    simp only [x', y', mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      smul_sub, smul_smul, mul_one, one_mul, hmul_xy, add_smul]
    abel
  have hli' := li_three_of_noncomm (k := k) hnc'
  obtain ⟨r, s, t, hx'sq⟩ := expand_three hdim hli' (x' * x')
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx'sq
  have ht0 : t = 0 := by
    have hcomm : x' * (x' * x') - (x' * x') * x' = 0 := by
      rw [mul_assoc, sub_self]
    rw [hx'sq] at hcomm
    have hsimp : t • (x' * y' - y' * x') = 0 := by
      simpa only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        mul_one, one_mul, smul_sub, add_sub_add_left_eq_sub] using hcomm
    exact (smul_eq_zero.mp hsimp).resolve_right (sub_ne_zero.mpr hnc')
  rw [ht0, zero_smul, add_zero] at hx'sq
  have hzero_lam_r : a + b * c = 0 ∧ r = 0 := by
    have hmulR : x' * (x' * y') = (x' * x') * y' := (mul_assoc x' x' y').symm
    rw [hxy'_eq, hx'sq, Algebra.mul_smul_comm, mul_one, add_mul,
      Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc, hxy'_eq, smul_smul] at hmulR
    have h0 : (s * (a + b * c)) • (![(1 : A), x', y'] 0) +
        (-(a + b * c)) • (![(1 : A), x', y'] 1) +
        r • (![(1 : A), x', y'] 2) = 0 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_smul]
      rw [hmulR]
      abel
    have hcs := coeff_eq_zero_three hli' h0
    exact ⟨neg_eq_zero.mp hcs.2.1, hcs.2.2⟩
  have hxy'_zero : x' * y' = 0 := by rw [hxy'_eq, hzero_lam_r.1, zero_smul]
  have hx'sq' : x' * x' = s • x' := by rw [hx'sq, hzero_lam_r.2, zero_smul, zero_add]
  obtain ⟨q, w, u, hy'sq⟩ := expand_three hdim hli' (y' * y')
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hy'sq
  have hw0 : w = 0 := by
    have hcomm : y' * (y' * y') - (y' * y') * y' = 0 := by
      rw [mul_assoc, sub_self]
    rw [hy'sq] at hcomm
    have hsimp : w • (y' * x' - x' * y') = 0 := by
      have h1 : y' * (q • 1 + w • x' + u • y') - (q • 1 + w • x' + u • y') * y' =
          w • (y' * x' - x' * y') := by
        simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          mul_one, one_mul, smul_sub]
        abel
      rwa [h1] at hcomm
    exact (smul_eq_zero.mp hsimp).resolve_right (sub_ne_zero.mpr hnc'.symm)
  rw [hw0, zero_smul, add_zero] at hy'sq
  have hq0 : q = 0 := by
    have hmulL : x' * (y' * y') = 0 := by rw [← mul_assoc, hxy'_zero, zero_mul]
    rw [hy'sq, mul_add, Algebra.mul_smul_comm, mul_one, Algebra.mul_smul_comm, hxy'_zero,
      smul_zero, add_zero] at hmulL
    have h0 : (0 : k) • (![(1 : A), x', y'] 0) + q • (![(1 : A), x', y'] 1) +
        (0 : k) • (![(1 : A), x', y'] 2) = 0 := by
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_smul, zero_add, add_zero] using hmulL
    exact (coeff_eq_zero_three hli' h0).2.1
  have hy'sq' : y' * y' = u • y' := by rw [hy'sq, hq0, zero_smul, zero_add]
  have hyx'_ne : y' * x' ≠ 0 := by
    intro h0
    exact hnc' (hxy'_zero.trans h0.symm)
  have hsu : s ≠ 0 ∨ u ≠ 0 := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hs0, hu0⟩
    rw [hs0, zero_smul] at hx'sq'
    rw [hu0, zero_smul] at hy'sq'
    obtain ⟨d, f, g, hyx'⟩ := expand_three hdim hli' (y' * x')
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hyx'
    have hd0 : d = 0 := by
      have h1 : x' * (y' * x') = 0 := by rw [← mul_assoc, hxy'_zero, zero_mul]
      rw [hyx', mul_add, mul_add, Algebra.mul_smul_comm, mul_one, Algebra.mul_smul_comm,
        hx'sq', smul_zero, Algebra.mul_smul_comm, hxy'_zero, smul_zero, add_zero, add_zero] at h1
      have h0 : (0 : k) • (![(1 : A), x', y'] 0) + d • (![(1 : A), x', y'] 1) +
          (0 : k) • (![(1 : A), x', y'] 2) = 0 := by
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          zero_smul, zero_add, add_zero] using h1
      exact (coeff_eq_zero_three hli' h0).2.1
    rw [hd0, zero_smul, zero_add] at hyx'
    have hg0 : g = 0 := by
      have h1 : (y' * x') * x' = 0 := by rw [mul_assoc, hx'sq', mul_zero]
      rw [hyx', add_mul, Algebra.smul_mul_assoc, hx'sq', smul_zero, zero_add,
        Algebra.smul_mul_assoc] at h1
      exact (smul_eq_zero.mp h1).resolve_right hyx'_ne
    have hf0 : f = 0 := by
      have h1 : y' * (y' * x') = 0 := by rw [← mul_assoc, hy'sq', zero_mul]
      rw [hyx', mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, hy'sq', smul_zero,
        add_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_right hyx'_ne
    apply hyx'_ne
    rw [hyx', hf0, hg0, zero_smul, zero_smul, add_zero]
  rcases hsu with hs | hu
  · let e₁ : A := s⁻¹ • x'
    let e₂ : A := 1 - e₁
    let z : A := y' * e₁
    have he1sq : e₁ * e₁ = e₁ := by
      simp only [e₁, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hx'sq', smul_smul]
      rw [inv_mul_cancel₀ hs, mul_one]
    have he1y : e₁ * y' = 0 := by simp [e₁, Algebra.smul_mul_assoc, hxy'_zero]
    have he1_ne : e₁ ≠ 0 := by
      intro h0
      apply hyx'_ne
      have hx0 : x' = 0 := by
        have := congrArg (fun t => s • t) h0
        simpa [e₁, smul_smul, mul_inv_cancel₀ hs] using this
      rw [hx0, mul_zero]
    have he2_ne : e₂ ≠ 0 := by
      intro h0
      have he1_one : e₁ = 1 := (sub_eq_zero.mp h0).symm
      have h0' : (-1 : k) • (![(1 : A), x', y'] 0) + s⁻¹ • (![(1 : A), x', y'] 1) +
          (0 : k) • (![(1 : A), x', y'] 2) = 0 := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero,
          neg_smul, one_smul]
        change -1 + e₁ = 0
        rw [he1_one, neg_add_cancel]
      exact inv_ne_zero hs (coeff_eq_zero_three hli' h0').2.1
    have hz_ne : z ≠ 0 := by
      intro h0
      apply hyx'_ne
      have h1 : s • z = y' * x' := by
        simp only [z, e₁, Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hs, one_smul]
      rw [← h1, h0, smul_zero]
    have he2sq : e₂ * e₂ = e₂ := by
      simp only [e₂, mul_sub, sub_mul, one_mul, mul_one, he1sq]
      abel
    have he12 : e₁ * e₂ = 0 := by simp [e₂, mul_sub, he1sq]
    have he21 : e₂ * e₁ = 0 := by simp [e₂, sub_mul, he1sq]
    have he1z : e₁ * z = 0 := by simp only [z, ← mul_assoc, he1y, zero_mul]
    have hze1 : z * e₁ = z := by simp only [z, mul_assoc, he1sq]
    have he2z : e₂ * z = z := by simp [e₂, sub_mul, he1z]
    have hze2 : z * e₂ = 0 := by simp [e₂, mul_sub, hze1]
    have hzsq : z * z = 0 := by
      calc
        z * z = (z * e₁) * (e₂ * z) := by rw [hze1, he2z]
        _ = z * (e₁ * e₂) * z := by simp only [mul_assoc]
        _ = 0 := by rw [he12, mul_zero, zero_mul]
    exact obstruction_of_peirce hdim he1_ne he2_ne hz_ne he1sq he2sq he12 he21 he1z hze1 he2z hze2 hzsq
  · let e₂ : A := u⁻¹ • y'
    let e₁ : A := 1 - e₂
    let z : A := e₂ * x'
    have he2sq : e₂ * e₂ = e₂ := by
      simp only [e₂, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hy'sq', smul_smul]
      rw [inv_mul_cancel₀ hu, mul_one]
    have hxe2 : x' * e₂ = 0 := by simp [e₂, Algebra.mul_smul_comm, hxy'_zero]
    have he2_ne : e₂ ≠ 0 := by
      intro h0
      apply hyx'_ne
      have hy0 : y' = 0 := by
        have := congrArg (fun t => u • t) h0
        simpa [e₂, smul_smul, mul_inv_cancel₀ hu] using this
      rw [hy0, zero_mul]
    have he1_ne : e₁ ≠ 0 := by
      intro h0
      have he2_one : e₂ = 1 := (sub_eq_zero.mp h0).symm
      have h0' : (-1 : k) • (![(1 : A), x', y'] 0) + (0 : k) • (![(1 : A), x', y'] 1) +
          u⁻¹ • (![(1 : A), x', y'] 2) = 0 := by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero,
          neg_smul, one_smul]
        change -1 + e₂ = 0
        rw [he2_one, neg_add_cancel]
      exact inv_ne_zero hu (coeff_eq_zero_three hli' h0').2.2
    have hz_ne : z ≠ 0 := by
      intro h0
      apply hyx'_ne
      have h1 : u • z = y' * x' := by
        simp only [z, e₂, Algebra.smul_mul_assoc, smul_smul, mul_inv_cancel₀ hu, one_smul]
      rw [← h1, h0, smul_zero]
    have he1sq : e₁ * e₁ = e₁ := by
      simp only [e₁, mul_sub, sub_mul, one_mul, mul_one, he2sq]
      abel
    have he12 : e₁ * e₂ = 0 := by simp [e₁, sub_mul, he2sq]
    have he21 : e₂ * e₁ = 0 := by simp [e₁, mul_sub, he2sq]
    have he2z : e₂ * z = z := by simp only [z, ← mul_assoc, he2sq]
    have hze2 : z * e₂ = 0 := by simp only [z, mul_assoc, hxe2, mul_zero]
    have he1z : e₁ * z = 0 := by simp [e₁, sub_mul, he2z]
    have hze1 : z * e₁ = z := by simp [e₁, mul_sub, hze2]
    have hzsq : z * z = 0 := by
      calc
        z * z = (z * e₁) * (e₂ * z) := by rw [hze1, he2z]
        _ = z * (e₁ * e₂) * z := by simp only [mul_assoc]
        _ = 0 := by rw [he12, mul_zero, zero_mul]
    exact obstruction_of_peirce hdim he1_ne he2_ne hz_ne he1sq he2sq he12 he21 he1z hze1 he2z hze2 hzsq
