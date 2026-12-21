import OMAReductions.R_arxiv_1812_04133_R1
import Mathlib

-- Reduction arxiv-1812.04133.R1.H4.R1 of arxiv-1812.04133.R1.H4
-- Credit: @A1wace-dev

/-
Sporadic prime-level reduction and Scalar-Multiplication Orbit Obstruction Theorem for
`arxiv-1812.04133.R1.H4`.

This file proves unconditionally:
1. `not_modSurjective_of_scalar_orbit`: for any `E : RationalCurve`, any `m k : ℕ` with
   `Nat.Coprime k m`, any affine `m`-torsion point `P = some x y h` with `k • P = some x' y' h'`,
   and any `g : Polynomial ℚ` with `aeval x g = 0` and `aeval x' g ≠ 0`, we have
   `¬ ModSurjective E m`.
2. Prime-level reduction: for prime `q ∈ {17, 37}`, the Serre-constant condition in `H4` reduces
   to `¬ ModSurjective E q`.

Splits `arxiv-1812.04133.R1.H4` into:
- `H1`: the two sporadic prime levels `N ∈ {17, 37}` (proved completely with explicit non-CM
  curves `E17` and `E37` and kernel-verified orbit certificates in
  `proofs/arxiv-1812.04133.R1.H4.R1.H1.lean`);
- `H2`: the remaining five composite sporadic levels `N ∈ {36, 44, 60, 120, 168}`.
-/

namespace OMA.R_arxiv_1812_04133_R1_H4_R1

open OMA.S_arxiv_1812_04133
open WeierstrassCurve

noncomputable section

local instance (E : RationalCurve) : E.val.IsElliptic := E.property
local instance : DecidableEq Closure := Classical.decEq Closure

/-- General Scalar-Multiplication Orbit Obstruction Theorem: if `Nat.Coprime k m` and an affine
`m`-torsion point `P` has `x`-coordinate killed by `g ∈ ℚ[X]` while `k • P` is affine with
`x`-coordinate not killed by `g`, then `¬ ModSurjective E m`. -/
lemma not_modSurjective_of_scalar_orbit (E : RationalCurve) {m k : ℕ} (hcop : Nat.Coprime k m)
    {x y x' y' : Closure}
    {h : (E.val.toAffine.baseChange Closure).Nonsingular x y}
    {h' : (E.val.toAffine.baseChange Closure).Nonsingular x' y'}
    (hP : m • (Affine.Point.some x y h : GeometricPoint E) = 0)
    (hkP : k • (Affine.Point.some x y h : GeometricPoint E) = Affine.Point.some x' y' h')
    (g : Polynomial ℚ)
    (h0 : Polynomial.aeval x g = 0)
    (hne : Polynomial.aeval x' g ≠ 0) :
    ¬ ModSurjective E m := by
  intro hsurj
  have hm_ne_1 : m ≠ 1 := by
    intro hm1
    subst hm1
    rw [one_nsmul] at hP
    exact Affine.Point.some_ne_zero h hP
  have hl_ex : ∃ l q : ℕ, k * l = 1 + q * m := by
    by_cases hm0 : m = 0
    · subst hm0
      have hk1 : k = 1 := by simpa [Nat.Coprime] using hcop
      exact ⟨1, 0, by omega⟩
    · have hm_pos : (0 : ℤ) < (m : ℤ) := by omega
      have hbez : (1 : ℤ) = (k : ℤ) * Nat.gcdA k m + (m : ℤ) * Nat.gcdB k m := by
        have h1 := Nat.gcd_eq_gcd_ab k m
        rw [hcop.gcd_eq_one] at h1
        exact_mod_cast h1
      let aZ : ℤ := Nat.gcdA k m % (m : ℤ)
      have haZ_nn : 0 ≤ aZ := Int.emod_nonneg _ (ne_of_gt hm_pos)
      let l : ℕ := aZ.toNat
      have hl_cast : (l : ℤ) = aZ := Int.toNat_of_nonneg haZ_nn
      have hmodZ : ((k * l : ℕ) : ℤ) % (m : ℤ) = 1 % (m : ℤ) := by
        push_cast
        rw [hl_cast]
        dsimp only [aZ]
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
        have hsub : (k : ℤ) * Nat.gcdA k m = 1 + (-(Nat.gcdB k m)) * (m : ℤ) := by linarith
        rw [hsub, Int.add_mul_emod_self_right]
      have hmodN : (k * l) % m = 1 % m := by exact_mod_cast hmodZ
      have hmod1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod1] at hmodN
      refine ⟨l, k * l / m, ?_⟩
      have hdiv := Nat.div_add_mod (k * l) m
      linarith
  rcases hl_ex with ⟨l, q, hkl⟩
  have hmul_tor : ∀ (c : ℕ) (R : Torsion E m), m • (c • R.val) = 0 := by
    intro c R
    rw [← mul_nsmul, mul_comm, mul_nsmul, R.property, nsmul_zero]
  have hinv_act : ∀ (a b : ℕ), a * b = 1 + q * m → ∀ R : Torsion E m,
      a • (b • R.val) = R.val := by
    intro a b hab R
    rw [← mul_nsmul, mul_comm, hab, add_nsmul, one_nsmul, mul_nsmul, hmul_tor q R, add_zero]
  let e : Equiv.Perm (Torsion E m) :=
    { toFun := fun R => ⟨k • R.val, hmul_tor k R⟩
      invFun := fun R => ⟨l • R.val, hmul_tor l R⟩
      left_inv := fun R => Subtype.ext (hinv_act l k (by rw [mul_comm]; exact hkl) R)
      right_inv := fun R => Subtype.ext (hinv_act k l hkl R) }
  have he_add : ∀ P Q R : Torsion E m, P.val + Q.val = R.val →
      (e P).val + (e Q).val = (e R).val := by
    intro P Q R hadd
    change k • P.val + k • Q.val = k • R.val
    rw [← nsmul_add, hadd]
  obtain ⟨σ, hσ⟩ := hsurj e he_add
  let P_tor : Torsion E m := ⟨Affine.Point.some x y h, hP⟩
  have hmap := hσ P_tor
  change Affine.Point.map (W' := E.val.toAffine) σ.toAlgHom (Affine.Point.some x y h) =
    k • (Affine.Point.some x y h : GeometricPoint E) at hmap
  rw [hkP, Affine.Point.map_some] at hmap
  have hx_eq : σ x = x' := by
    injection hmap
  apply hne
  rw [← hx_eq]
  have hcomm : Polynomial.aeval (σ x) g = σ (Polynomial.aeval x g) :=
    Polynomial.aeval_algHom_apply σ.toAlgHom x g
  rw [hcomm, h0, map_zero]

private lemma prime_isLeast_of_not_modSurjective {E : RationalCurve} {q : ℕ}
    (hq : q.Prime) (hns : ¬ ModSurjective E q) :
    ∀ p : ℕ, p.Prime → p ∣ q →
      IsLeast {i : ℕ | 0 < i ∧ ¬ ModSurjective E (p ^ i)} (q.factorization p) := by
  intro p hp hdvd
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd
  subst hpq
  rw [hq.factorization_self]
  refine ⟨⟨by omega, by simpa using hns⟩, ?_⟩
  intro i hi
  exact hi.1

/-- Existence of explicit non-CM rational elliptic curves failing mod-17 and mod-37 surjectivity. -/
def H1 : Prop :=
  (∃ E : RationalCurve, (@WeierstrassCurve.j ℚ _ E.val E.property) ∉ cmInvariants ∧
    ¬ ModSurjective E 17) ∧
  (∃ E : RationalCurve, (@WeierstrassCurve.j ℚ _ E.val E.property) ∉ cmInvariants ∧
    ¬ ModSurjective E 37)

/-- The five remaining composite sporadic levels `N ∈ {36, 44, 60, 120, 168}`. -/
def H2 : Prop :=
  ∀ N ∈ ({36, 44, 60, 120, 168} : Finset ℕ),
    ∃ E : RationalCurve, (@WeierstrassCurve.j ℚ _ E.val E.property) ∉ cmInvariants ∧
      ∀ p : ℕ, p.Prime → p ∣ N →
        IsLeast {i : ℕ | 0 < i ∧ ¬ ModSurjective E (p ^ i)} (N.factorization p)

/-- Main reduction: `H1` and `H2` imply `OMA.R_arxiv_1812_04133_R1.H4`. -/
theorem main : H1 → H2 → OMA.R_arxiv_1812_04133_R1.H4 := by
  intro h1 h2 N hN
  simp only [Finset.mem_insert, Finset.mem_singleton] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases h1.1 with ⟨E, hj, hns⟩
    exact ⟨E, hj, prime_isLeast_of_not_modSurjective (by decide) hns⟩
  · exact h2 36 (by decide)
  · rcases h1.2 with ⟨E, hj, hns⟩
    exact ⟨E, hj, prime_isLeast_of_not_modSurjective (by decide) hns⟩
  · exact h2 44 (by decide)
  · exact h2 60 (by decide)
  · exact h2 120 (by decide)
  · exact h2 168 (by decide)

end

end OMA.R_arxiv_1812_04133_R1_H4_R1
