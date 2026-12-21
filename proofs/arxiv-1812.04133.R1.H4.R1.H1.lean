import OMAReductions.R_arxiv_1812_04133_R1_H4_R1
import Mathlib

-- Step arxiv-1812.04133.R1.H4.R1.H1: hypothesis H1 of reduction arxiv-1812.04133.R1.H4.R1
-- Credit: @A1wace-dev

/-
Kernel-verified proof of `OMA.R_arxiv_1812_04133_R1_H4_R1.H1` (the two sporadic prime levels
N = 17 and N = 37 of Serre constant Conjecture 12 in Daniels and Gonzalez-Jimenez, arXiv:1812.04133):
1. E17: y^2 = x^3 - 95115*x - 12657350 (j = -17*373^3/2^17 not in cmInvariants), with degree-4
   17-isogeny Galois-orbit polynomial g17(x) = x^4 + 2380*x^3 + 655350*x^2 - 294271700*x - 66493048175.
   Four certified doubling steps prove 16*P = -P (so 17*P = 0), and one addition + Bezout step
   proves g17(x(3*P)) != 0, yielding not ModSurjective E17 17 via scalar multiplication by 3.
2. E37: y^2 = x^3 - 1155*x - 16450 (j = -9317 not in cmInvariants), with degree-6 37-isogeny
   Galois-orbit polynomial g37(x) = x^6 + 1050*x^5 + 88515*x^4 + 2806300*x^3 + 38414775*x^2 + 183566250*x - 117054875.
   Five certified doubling steps + one addition prove 36*P = -P (so 37*P = 0), and a Bezout step
   proves g37(x(2*P)) != 0, yielding not ModSurjective E37 37 via scalar multiplication by 2.
-/

namespace OMA.P_arxiv_1812_04133_R1_H4_R1_H1

open OMA.S_arxiv_1812_04133
open OMA.R_arxiv_1812_04133_R1_H4_R1
open WeierstrassCurve

section PolyZ

private def addZ : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: addZ as bs

private def negZ : List ℤ → List ℤ
  | [] => []
  | a :: as => (-a) :: negZ as

private def subZ (p q : List ℤ) : List ℤ := addZ p (negZ q)

private def scaleZ (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => (k * a) :: scaleZ k as

private def mulZ : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: as, q => addZ (scaleZ a q) (0 :: mulZ as q)

private def isZeroZ : List ℤ → Bool
  | [] => true
  | a :: as => decide (a = 0) && isZeroZ as

private def evalHomZ : List ℤ → ℤ → List ℤ → List ℤ
  | [], _, _ => []
  | [c], _, _ => [c]
  | c :: cs, d, px => addZ [c * d ^ cs.length] (mulZ px (evalHomZ cs d px))

private noncomputable def toPolyQ : List ℤ → Polynomial ℚ
  | [] => 0
  | c :: cs => Polynomial.C (c : ℚ) + Polynomial.X * toPolyQ cs

private noncomputable def evalZ (p : List ℤ) (t : Closure) : Closure :=
  Polynomial.aeval t (toPolyQ p)

private lemma evalZ_nil (t : Closure) : evalZ [] t = 0 := by
  simp [evalZ, toPolyQ]

private lemma evalZ_cons (c : ℤ) (cs : List ℤ) (t : Closure) :
    evalZ (c :: cs) t = (c : Closure) + t * evalZ cs t := by
  simp [evalZ, toPolyQ]

private lemma evalZ_singleton (c : ℤ) (t : Closure) : evalZ [c] t = (c : Closure) := by
  simp [evalZ_cons, evalZ_nil]

private lemma evalZ_addZ (p q : List ℤ) (t : Closure) :
    evalZ (addZ p q) t = evalZ p t + evalZ q t := by
  induction p generalizing q with
  | nil => simp [addZ, evalZ_nil]
  | cons a as ih =>
    cases q with
    | nil => simp [addZ, evalZ_nil]
    | cons b bs =>
      simp only [addZ, evalZ_cons, Int.cast_add, ih bs]
      ring

private lemma evalZ_negZ (p : List ℤ) (t : Closure) : evalZ (negZ p) t = -evalZ p t := by
  induction p with
  | nil => simp [negZ, evalZ_nil]
  | cons a as ih =>
    simp only [negZ, evalZ_cons, Int.cast_neg, ih]
    ring

private lemma evalZ_subZ (p q : List ℤ) (t : Closure) :
    evalZ (subZ p q) t = evalZ p t - evalZ q t := by
  rw [subZ, evalZ_addZ, evalZ_negZ, sub_eq_add_neg]

private lemma evalZ_scaleZ (k : ℤ) (p : List ℤ) (t : Closure) :
    evalZ (scaleZ k p) t = (k : Closure) * evalZ p t := by
  induction p with
  | nil => simp [scaleZ, evalZ_nil]
  | cons a as ih =>
    simp only [scaleZ, evalZ_cons, Int.cast_mul, ih]
    ring

private lemma evalZ_mulZ (p q : List ℤ) (t : Closure) :
    evalZ (mulZ p q) t = evalZ p t * evalZ q t := by
  induction p with
  | nil => simp [mulZ, evalZ_nil]
  | cons a as ih =>
    simp only [mulZ, evalZ_addZ, evalZ_scaleZ, evalZ_cons, Int.cast_zero, zero_add, ih]
    ring

private lemma evalZ_of_isZeroZ {p : List ℤ} (h : isZeroZ p = true) (t : Closure) :
    evalZ p t = 0 := by
  induction p with
  | nil => exact evalZ_nil t
  | cons a as ih =>
    simp only [isZeroZ, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [evalZ_cons, h.1, Int.cast_zero, ih h.2, mul_zero, add_zero]

private lemma evalZ_hom (g : List ℤ) (d : ℤ) (hd : (d : Closure) ≠ 0) (px : List ℤ) (t : Closure) :
    evalZ (evalHomZ g d px) t =
      (d : Closure) ^ (g.length - 1) * evalZ g (evalZ px t / (d : Closure)) := by
  induction g with
  | nil => simp [evalHomZ, evalZ_nil]
  | cons c cs ih =>
    cases cs with
    | nil => simp [evalHomZ, evalZ_singleton]
    | cons c2 cs2 =>
      simp only [evalHomZ, List.length_cons, evalZ_addZ, evalZ_mulZ,
        Int.cast_mul, Int.cast_pow, ih, evalZ_cons, evalZ_nil, mul_zero, add_zero,
        Nat.add_sub_cancel]
      field_simp [hd]
      ring

private lemma zero_of_div_cert {p q g : List ℤ} {t : Closure}
    (hg : evalZ g t = 0) (hcert : isZeroZ (subZ p (mulZ q g)) = true) :
    evalZ p t = 0 := by
  have h0 := evalZ_of_isZeroZ hcert t
  rw [evalZ_subZ, evalZ_mulZ, hg, mul_zero, sub_zero] at h0
  exact h0

private lemma ne_zero_of_inv_cert {p pinv q g : List ℤ} {c : ℤ} {t : Closure}
    (hg : evalZ g t = 0) (hc : c ≠ 0)
    (hcert : isZeroZ (subZ (subZ (mulZ pinv p) [c]) (mulZ q g)) = true) :
    evalZ p t ≠ 0 := by
  have h0 := zero_of_div_cert hg hcert
  rw [evalZ_subZ, evalZ_mulZ, evalZ_singleton] at h0
  intro hp0
  rw [hp0, mul_zero, zero_sub, neg_eq_zero] at h0
  exact hc (by exact_mod_cast h0)

end PolyZ

noncomputable section CurveEngine

local instance (E : RationalCurve) : E.val.IsElliptic := E.property
local instance : DecidableEq Closure := Classical.decEq Closure

private def mkShortCurve (A B : ℤ) (hΔ : -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ≠ 0) :
    RationalCurve :=
  ⟨⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩, by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    have hEq : ({ a₁ := 0, a₂ := 0, a₃ := 0, a₄ := (A : ℚ), a₆ := (B : ℚ) } : WeierstrassCurve ℚ).Δ =
        -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [hEq]
    exact hΔ⟩

private lemma shortCurve_a₁ (A B : ℤ) (hΔ : -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ≠ 0) :
    ((mkShortCurve A B hΔ).val.toAffine.baseChange Closure).a₁ = 0 := by
  simp [mkShortCurve]

private lemma shortCurve_a₂ (A B : ℤ) (hΔ : -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ≠ 0) :
    ((mkShortCurve A B hΔ).val.toAffine.baseChange Closure).a₂ = 0 := by
  simp [mkShortCurve]

private lemma shortCurve_a₃ (A B : ℤ) (hΔ : -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ≠ 0) :
    ((mkShortCurve A B hΔ).val.toAffine.baseChange Closure).a₃ = 0 := by
  simp [mkShortCurve]

private lemma shortCurve_a₄ (A B : ℤ) (hΔ : -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ≠ 0) :
    ((mkShortCurve A B hΔ).val.toAffine.baseChange Closure).a₄ = (A : Closure) := by
  simp [mkShortCurve]

private lemma exists_root_of_monic_list {g : List ℤ} {d : ℕ} (hd : 0 < d)
    (hcoeff : (toPolyQ g).coeff d = 1) :
    ∃ t : Closure, evalZ g t = 0 := by
  let pC : Polynomial Closure := (toPolyQ g).map (algebraMap ℚ Closure)
  have hc : pC.coeff d ≠ 0 := by
    rw [Polynomial.coeff_map, hcoeff, map_one]
    exact one_ne_zero
  have hnat : 0 < pC.natDegree := lt_of_lt_of_le hd (Polynomial.le_natDegree_of_ne_zero hc)
  have hdeg : pC.degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root pC hdeg
  refine ⟨t, ?_⟩
  rw [evalZ, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  exact ht

private lemma exists_y0 (A B : ℤ) (t : Closure) :
    ∃ y₀ : Closure, y₀ ^ 2 = t ^ 3 + (A : Closure) * t + (B : Closure) := by
  let r : Closure := t ^ 3 + (A : Closure) * t + (B : Closure)
  let p : Polynomial Closure := Polynomial.X ^ 2 - Polynomial.C r
  have hdeg : p.degree ≠ 0 := by
    have hnat : p.natDegree = 2 := by
      dsimp only [p]
      compute_degree!
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root p hdeg
  refine ⟨y₀, ?_⟩
  have h1 : y₀ ^ 2 - r = 0 := by simpa [p] using hy₀
  exact sub_eq_zero.mp h1

private lemma evalZ_cubic (A B : ℤ) (t : Closure) :
    evalZ [B, A, 0, 1] t = t ^ 3 + (A : Closure) * t + (B : Closure) := by
  simp only [evalZ_cons, evalZ_nil, Int.cast_zero, Int.cast_one]
  ring

private lemma initial_point {A B : ℤ} {hΔ : -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ≠ 0}
    {t y₀ : Closure} (hy0sq : y₀ ^ 2 = t ^ 3 + (A : Closure) * t + (B : Closure))
    (hy0_ne : y₀ ≠ 0) :
    ((mkShortCurve A B hΔ).val.toAffine.baseChange Closure).Nonsingular t y₀ := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  have hEq : ((mkShortCurve A B hΔ).val.toAffine.baseChange Closure).Equation t y₀ := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [mkShortCurve]
    linear_combination hy0sq
  refine ⟨hEq, Or.inr ?_⟩
  simp [mkShortCurve]
  intro heq
  have h2 : (2 : Closure) * y₀ = 0 := by linear_combination heq
  exact hy0_ne ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

private lemma double_step {A B : ℤ} {hΔ : -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ≠ 0}
    {g : List ℤ} {t y₀ : Closure}
    (hg : evalZ g t = 0)
    (hy0sq : y₀ ^ 2 = t ^ 3 + (A : Closure) * t + (B : Closure))
    (hy0_ne : y₀ ≠ 0)
    {dx1 dy1 dx2 dy2 dl c1 : ℤ}
    {Px1 Py1 Px2 Py2 Pl PinvY q1 q2 q3 q4 : List ℤ}
    (h1 : isZeroZ (subZ (subZ (mulZ PinvY Py1) [c1]) (mulZ q1 g)) = true)
    (h2 : isZeroZ (subZ (subZ (scaleZ (2 * dx1 * dx1) (mulZ Py1 Pl))
            (scaleZ (dy1 * dl) (addZ (scaleZ 3 (mulZ Px1 Px1)) [A * dx1 * dx1]))) (mulZ q2 g)) = true)
    (h3 : isZeroZ (subZ (subZ (scaleZ (dl * dl) (mulZ [B, A, 0, 1]
            (addZ (scaleZ dx1 Px2) (scaleZ (2 * dx2) Px1))))
            (scaleZ (dx1 * dx2) (mulZ Pl Pl))) (mulZ q3 g)) = true)
    (h4 : isZeroZ (subZ (subZ (scaleZ (dx1 * dx2 * dl) (mulZ [B, A, 0, 1]
            (addZ (scaleZ dy1 Py2) (scaleZ dy2 Py1))))
            (scaleZ (dy1 * dy2) (mulZ Pl (subZ (scaleZ dx2 Px1) (scaleZ dx1 Px2))))) (mulZ q4 g)) = true)
    (hdx1 : dx1 ≠ 0) (hdy1 : dy1 ≠ 0) (hdx2 : dx2 ≠ 0) (hdy2 : dy2 ≠ 0) (hdl : dl ≠ 0) (hc1 : c1 ≠ 0)
    {hP : ((mkShortCurve A B hΔ).val.toAffine.baseChange Closure).Nonsingular
            (evalZ Px1 t / (dx1 : Closure)) (evalZ Py1 t / (dy1 : Closure) * y₀)} :
    ∃ hQ : ((mkShortCurve A B hΔ).val.toAffine.baseChange Closure).Nonsingular
            (evalZ Px2 t / (dx2 : Closure)) (evalZ Py2 t / (dy2 : Closure) * y₀),
      (2 : ℕ) • (Affine.Point.some (evalZ Px1 t / (dx1 : Closure))
            (evalZ Py1 t / (dy1 : Closure) * y₀) hP : GeometricPoint (mkShortCurve A B hΔ)) =
        Affine.Point.some (evalZ Px2 t / (dx2 : Closure))
          (evalZ Py2 t / (dy2 : Closure) * y₀) hQ := by
  let E := mkShortCurve A B hΔ
  let WC := E.val.toAffine.baseChange Closure
  have hdx1C : (dx1 : Closure) ≠ 0 := Int.cast_ne_zero.mpr hdx1
  have hdy1C : (dy1 : Closure) ≠ 0 := Int.cast_ne_zero.mpr hdy1
  have hdx2C : (dx2 : Closure) ≠ 0 := Int.cast_ne_zero.mpr hdx2
  have hdy2C : (dy2 : Closure) ≠ 0 := Int.cast_ne_zero.mpr hdy2
  have hdlC : (dl : Closure) ≠ 0 := Int.cast_ne_zero.mpr hdl
  have hPy1_ne : evalZ Py1 t ≠ 0 := ne_zero_of_inv_cert hg hc1 h1
  set x1 : Closure := evalZ Px1 t / (dx1 : Closure)
  set y1 : Closure := evalZ Py1 t / (dy1 : Closure) * y₀
  set x2 : Closure := evalZ Px2 t / (dx2 : Closure)
  set y2 : Closure := evalZ Py2 t / (dy2 : Closure) * y₀
  set L : Closure := evalZ Pl t / (dl : Closure)
  have hy1_ne : y1 ≠ 0 := mul_ne_zero (div_ne_zero hPy1_ne hdy1C) hy0_ne
  have hy_ne_neg : y1 ≠ WC.negY x1 y1 := by
    simp only [WC, E, WeierstrassCurve.Affine.negY, shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero]
    intro heq
    have : (2 : Closure) * y1 = 0 := by linear_combination heq
    exact hy1_ne ((mul_eq_zero.mp this).resolve_left two_ne_zero)
  have h2eq : (2 * (dx1 : Closure) * (dx1 : Closure)) * (evalZ Py1 t * evalZ Pl t) -
      ((dy1 : Closure) * (dl : Closure)) * (3 * (evalZ Px1 t * evalZ Px1 t) +
        ((A : Closure) * (dx1 : Closure) * (dx1 : Closure))) = 0 := by
    have hz := zero_of_div_cert hg h2
    simpa only [evalZ_subZ, evalZ_addZ, evalZ_scaleZ, evalZ_mulZ, evalZ_singleton,
      Int.cast_mul, Int.cast_ofNat] using hz
  have h3eq : ((dl : Closure) * (dl : Closure)) * ((t ^ 3 + (A : Closure) * t + (B : Closure)) *
      ((dx1 : Closure) * evalZ Px2 t + (2 * (dx2 : Closure)) * evalZ Px1 t)) -
      ((dx1 : Closure) * (dx2 : Closure)) * (evalZ Pl t * evalZ Pl t) = 0 := by
    have hz := zero_of_div_cert hg h3
    simpa only [evalZ_subZ, evalZ_addZ, evalZ_scaleZ, evalZ_mulZ, evalZ_cubic,
      Int.cast_mul, Int.cast_ofNat] using hz
  have h4eq : ((dx1 : Closure) * (dx2 : Closure) * (dl : Closure)) *
      ((t ^ 3 + (A : Closure) * t + (B : Closure)) *
        ((dy1 : Closure) * evalZ Py2 t + (dy2 : Closure) * evalZ Py1 t)) -
      ((dy1 : Closure) * (dy2 : Closure)) * (evalZ Pl t *
        ((dx2 : Closure) * evalZ Px1 t - (dx1 : Closure) * evalZ Px2 t)) = 0 := by
    have hz := zero_of_div_cert hg h4
    simpa only [evalZ_subZ, evalZ_addZ, evalZ_scaleZ, evalZ_mulZ, evalZ_cubic,
      Int.cast_mul, Int.cast_ofNat] using hz
  have hslope : WC.slope x1 x1 y1 y1 = L / y₀ := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg]
    simp only [WC, E, WeierstrassCurve.Affine.negY, shortCurve_a₁, shortCurve_a₂,
      shortCurve_a₃, shortCurve_a₄, zero_mul, mul_zero, add_zero, sub_zero, sub_neg_eq_add]
    have hy12 : y1 + y1 ≠ 0 := by
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero hy1_ne
    rw [div_eq_div_iff hy12 hy0_ne]
    dsimp only [x1, y1, L]
    field_simp [hdx1C, hdy1C, hdlC]
    linear_combination -h2eq
  have haddX : WC.addX x1 x1 (WC.slope x1 x1 y1 y1) = x2 := by
    rw [hslope]
    simp only [WC, E, WeierstrassCurve.Affine.addX, shortCurve_a₁, shortCurve_a₂,
      zero_mul, add_zero, sub_zero]
    dsimp only [x1, x2, L]
    field_simp [hdx1C, hdx2C, hdlC, hy0_ne]
    linear_combination -h3eq -
      ((dl : Closure) ^ 2 * ((dx1 : Closure) * evalZ Px2 t + 2 * (dx2 : Closure) * evalZ Px1 t)) * hy0sq
  have haddY : WC.addY x1 x1 y1 (WC.slope x1 x1 y1 y1) = y2 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, haddX, hslope]
    simp only [WC, E, WeierstrassCurve.Affine.negY, shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero]
    dsimp only [x1, x2, y1, y2, L]
    field_simp [hdx1C, hdx2C, hdy1C, hdy2C, hdlC, hy0_ne]
    linear_combination -h4eq -
      ((dx1 : Closure) * (dx2 : Closure) * (dl : Closure) *
        ((dy1 : Closure) * evalZ Py2 t + (dy2 : Closure) * evalZ Py1 t)) * hy0sq
  have hstep := Affine.Point.add_self_of_Y_ne (h₁ := hP) hy_ne_neg
  have hns : WC.Nonsingular x2 y2 := by
    rw [← haddX, ← haddY]
    exact WeierstrassCurve.Affine.nonsingular_add hP hP (fun hxy => hy_ne_neg hxy.right)
  refine ⟨hns, ?_⟩
  rw [two_nsmul, hstep, Affine.Point.some.injEq]
  exact ⟨haddX, haddY⟩

private lemma add_step {A B : ℤ} {hΔ : -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ≠ 0}
    {g : List ℤ} {t y₀ : Closure}
    (hg : evalZ g t = 0)
    (hy0sq : y₀ ^ 2 = t ^ 3 + (A : Closure) * t + (B : Closure))
    {dx1 dy1 dx2 dy2 dx3 dy3 dm c1 : ℤ}
    {Px1 Py1 Px2 Py2 Px3 Py3 Pm PinvX q1 q2 q3 q4 : List ℤ}
    (h1 : isZeroZ (subZ (subZ (mulZ PinvX (subZ (scaleZ dx2 Px1) (scaleZ dx1 Px2))) [c1])
            (mulZ q1 g)) = true)
    (h2 : isZeroZ (subZ (subZ (scaleZ (dy1 * dy2) (mulZ (subZ (scaleZ dx2 Px1) (scaleZ dx1 Px2)) Pm))
            (scaleZ (dx1 * dx2 * dm) (subZ (scaleZ dy2 Py1) (scaleZ dy1 Py2)))) (mulZ q2 g)) = true)
    (h3 : isZeroZ (subZ (subZ (scaleZ (dm * dm) (addZ (addZ (scaleZ (dx1 * dx2) Px3)
              (scaleZ (dx2 * dx3) Px1)) (scaleZ (dx1 * dx3) Px2)))
            (scaleZ (dx1 * dx2 * dx3) (mulZ (mulZ Pm Pm) [B, A, 0, 1]))) (mulZ q3 g)) = true)
    (h4 : isZeroZ (subZ (subZ (scaleZ (dx1 * dx3 * dm) (addZ (scaleZ dy1 Py3) (scaleZ dy3 Py1)))
            (scaleZ (dy1 * dy3) (mulZ Pm (subZ (scaleZ dx3 Px1) (scaleZ dx1 Px3))))) (mulZ q4 g)) = true)
    (hdx1 : dx1 ≠ 0) (hdy1 : dy1 ≠ 0) (hdx2 : dx2 ≠ 0) (hdy2 : dy2 ≠ 0)
    (hdx3 : dx3 ≠ 0) (hdy3 : dy3 ≠ 0) (hdm : dm ≠ 0) (hc1 : c1 ≠ 0)
    {hP : ((mkShortCurve A B hΔ).val.toAffine.baseChange Closure).Nonsingular
            (evalZ Px1 t / (dx1 : Closure)) (evalZ Py1 t / (dy1 : Closure) * y₀)}
    {hQ : ((mkShortCurve A B hΔ).val.toAffine.baseChange Closure).Nonsingular
            (evalZ Px2 t / (dx2 : Closure)) (evalZ Py2 t / (dy2 : Closure) * y₀)} :
    ∃ hR : ((mkShortCurve A B hΔ).val.toAffine.baseChange Closure).Nonsingular
            (evalZ Px3 t / (dx3 : Closure)) (evalZ Py3 t / (dy3 : Closure) * y₀),
      (Affine.Point.some (evalZ Px1 t / (dx1 : Closure))
            (evalZ Py1 t / (dy1 : Closure) * y₀) hP : GeometricPoint (mkShortCurve A B hΔ)) +
      Affine.Point.some (evalZ Px2 t / (dx2 : Closure))
            (evalZ Py2 t / (dy2 : Closure) * y₀) hQ =
        Affine.Point.some (evalZ Px3 t / (dx3 : Closure))
          (evalZ Py3 t / (dy3 : Closure) * y₀) hR := by
  let E := mkShortCurve A B hΔ
  let WC := E.val.toAffine.baseChange Closure
  have hdx1C : (dx1 : Closure) ≠ 0 := Int.cast_ne_zero.mpr hdx1
  have hdy1C : (dy1 : Closure) ≠ 0 := Int.cast_ne_zero.mpr hdy1
  have hdx2C : (dx2 : Closure) ≠ 0 := Int.cast_ne_zero.mpr hdx2
  have hdy2C : (dy2 : Closure) ≠ 0 := Int.cast_ne_zero.mpr hdy2
  have hdx3C : (dx3 : Closure) ≠ 0 := Int.cast_ne_zero.mpr hdx3
  have hdy3C : (dy3 : Closure) ≠ 0 := Int.cast_ne_zero.mpr hdy3
  have hdmC : (dm : Closure) ≠ 0 := Int.cast_ne_zero.mpr hdm
  set x1 : Closure := evalZ Px1 t / (dx1 : Closure)
  set y1 : Closure := evalZ Py1 t / (dy1 : Closure) * y₀
  set x2 : Closure := evalZ Px2 t / (dx2 : Closure)
  set y2 : Closure := evalZ Py2 t / (dy2 : Closure) * y₀
  set x3 : Closure := evalZ Px3 t / (dx3 : Closure)
  set y3 : Closure := evalZ Py3 t / (dy3 : Closure) * y₀
  set M : Closure := evalZ Pm t / (dm : Closure)
  have hdiff_ne : (dx2 : Closure) * evalZ Px1 t - (dx1 : Closure) * evalZ Px2 t ≠ 0 := by
    have hne := ne_zero_of_inv_cert hg hc1 h1
    simpa only [evalZ_subZ, evalZ_scaleZ] using hne
  have hx_ne : x1 ≠ x2 := by
    intro heq
    apply hdiff_ne
    dsimp only [x1, x2] at heq
    have hmul := (div_eq_div_iff hdx1C hdx2C).mp heq
    linear_combination hmul
  have h2eq : ((dy1 : Closure) * (dy2 : Closure)) *
      (((dx2 : Closure) * evalZ Px1 t - (dx1 : Closure) * evalZ Px2 t) * evalZ Pm t) -
      ((dx1 : Closure) * (dx2 : Closure) * (dm : Closure)) *
        ((dy2 : Closure) * evalZ Py1 t - (dy1 : Closure) * evalZ Py2 t) = 0 := by
    have hz := zero_of_div_cert hg h2
    simpa only [evalZ_subZ, evalZ_scaleZ, evalZ_mulZ, Int.cast_mul] using hz
  have h3eq : ((dm : Closure) * (dm : Closure)) *
      (((dx1 : Closure) * (dx2 : Closure)) * evalZ Px3 t +
        ((dx2 : Closure) * (dx3 : Closure)) * evalZ Px1 t +
        ((dx1 : Closure) * (dx3 : Closure)) * evalZ Px2 t) -
      ((dx1 : Closure) * (dx2 : Closure) * (dx3 : Closure)) *
        ((evalZ Pm t * evalZ Pm t) * (t ^ 3 + (A : Closure) * t + (B : Closure))) = 0 := by
    have hz := zero_of_div_cert hg h3
    simpa only [evalZ_subZ, evalZ_addZ, evalZ_scaleZ, evalZ_mulZ, evalZ_cubic, Int.cast_mul] using hz
  have h4eq : ((dx1 : Closure) * (dx3 : Closure) * (dm : Closure)) *
      ((dy1 : Closure) * evalZ Py3 t + (dy3 : Closure) * evalZ Py1 t) -
      ((dy1 : Closure) * (dy3 : Closure)) *
        (evalZ Pm t * ((dx3 : Closure) * evalZ Px1 t - (dx1 : Closure) * evalZ Px3 t)) = 0 := by
    have hz := zero_of_div_cert hg h4
    simpa only [evalZ_subZ, evalZ_addZ, evalZ_scaleZ, evalZ_mulZ, Int.cast_mul] using hz
  have hslope : WC.slope x1 x2 y1 y2 = M * y₀ := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx_ne, div_eq_iff (sub_ne_zero.mpr hx_ne)]
    dsimp only [x1, x2, y1, y2, M]
    field_simp [hdx1C, hdx2C, hdy1C, hdy2C, hdmC]
    linear_combination -y₀ * h2eq
  have haddX : WC.addX x1 x2 (WC.slope x1 x2 y1 y2) = x3 := by
    rw [hslope]
    simp only [WC, E, WeierstrassCurve.Affine.addX, shortCurve_a₁, shortCurve_a₂,
      zero_mul, add_zero, sub_zero]
    dsimp only [x1, x2, x3, M]
    field_simp [hdx1C, hdx2C, hdx3C, hdmC]
    linear_combination -h3eq +
      ((dx1 : Closure) * (dx2 : Closure) * (dx3 : Closure) * (evalZ Pm t) ^ 2) * hy0sq
  have haddY : WC.addY x1 x2 y1 (WC.slope x1 x2 y1 y2) = y3 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, haddX, hslope]
    simp only [WC, E, WeierstrassCurve.Affine.negY, shortCurve_a₁, shortCurve_a₃, zero_mul, sub_zero]
    dsimp only [x1, x3, y1, y3, M]
    field_simp [hdx1C, hdx3C, hdy1C, hdy3C, hdmC]
    linear_combination -y₀ * h4eq
  have hstep := Affine.Point.add_of_X_ne (h₁ := hP) (h₂ := hQ) hx_ne
  have hns : WC.Nonsingular x3 y3 := by
    rw [← haddX, ← haddY]
    exact WeierstrassCurve.Affine.nonsingular_add hP hQ (fun hxy => hx_ne hxy.left)
  refine ⟨hns, ?_⟩
  rw [hstep, Affine.Point.some.injEq]
  exact ⟨haddX, haddY⟩

private lemma neg_eq_short {A B : ℤ} {hΔ : -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ≠ 0}
    {x y : Closure}
    {h1 : ((mkShortCurve A B hΔ).val.toAffine.baseChange Closure).Nonsingular x y}
    {h2 : ((mkShortCurve A B hΔ).val.toAffine.baseChange Closure).Nonsingular x (-y)} :
    (Affine.Point.some x (-y) h2 : GeometricPoint (mkShortCurve A B hΔ)) =
      -(Affine.Point.some x y h1 : GeometricPoint (mkShortCurve A B hΔ)) := by
  rw [Affine.Point.neg_some, Affine.Point.some.injEq]
  refine ⟨rfl, ?_⟩
  simp [mkShortCurve, WeierstrassCurve.Affine.negY]

private lemma eval_g_ne_zero_of_hom_cert {g px pu q : List ℤ} {d c : ℤ} {t : Closure}
    (hg : evalZ g t = 0) (hd : d ≠ 0) (hc : c ≠ 0)
    (hcert : isZeroZ (subZ (subZ (mulZ pu (evalHomZ g d px)) [c]) (mulZ q g)) = true) :
    Polynomial.aeval (evalZ px t / (d : Closure)) (toPolyQ g) ≠ 0 := by
  have hne := ne_zero_of_inv_cert hg hc hcert
  rw [evalZ_hom g d (Int.cast_ne_zero.mpr hd) px t] at hne
  exact (mul_ne_zero_iff.mp hne).2

end CurveEngine

/- ### Certificates for N = 17 (E17: y^2 = x^3 - 95115*x - 12657350) -/

private def g17 : List ℤ := [-66493048175, -294271700, 655350, 2380, 1]
private lemma e17_hΔ : -16 * (4 * ((-95115 : ℤ) : ℚ) ^ 3 + 27 * ((-12657350 : ℤ) : ℚ) ^ 2) ≠ 0 := by norm_num
private lemma e17_F_inv : isZeroZ (subZ (subZ (mulZ [-311449885925, 137018595, 1816185, 841] [-12657350, -95115, 0, 1]) [425820237594624000]) (mulZ [-52882370, -185395, 841] g17)) = true := by decide +kernel

private lemma e17_d1_h1 : isZeroZ (subZ (subZ (mulZ [1] [1]) [1]) (mulZ [] g17)) = true := by decide +kernel
private lemma e17_d1_h2 : isZeroZ (subZ (subZ (scaleZ (2 * 1 * 1) (mulZ [1] [-95115, 0, 3])) (scaleZ (1 * 2) (addZ (scaleZ 3 (mulZ [0, 1] [0, 1])) [(-95115) * 1 * 1]))) (mulZ [] g17)) = true := by decide +kernel
private lemma e17_d1_h3 : isZeroZ (subZ (subZ (scaleZ (2 * 2) (mulZ [-12657350, -95115, 0, 1] (addZ (scaleZ 1 [6066365, -905931, -2481, -1]) (scaleZ (2 * 294912) [0, 1])))) (scaleZ (1 * 294912) (mulZ [-95115, 0, 3] [-95115, 0, 3]))) (mulZ [44744, -404, -4] g17)) = true := by decide +kernel
private lemma e17_d1_h4 : isZeroZ (subZ (subZ (scaleZ (1 * 294912 * 2) (mulZ [-12657350, -95115, 0, 1] (addZ (scaleZ 1 [-776424795, -11321635, -23353, -9]) (scaleZ 251658240 [1])))) (scaleZ (1 * 251658240) (mulZ [-95115, 0, 3] (subZ (scaleZ 294912 [0, 1]) (scaleZ 1 [6066365, -905931, -2481, -1]))))) (mulZ [-56735170560, -1895104512, -5308416] g17)) = true := by decide +kernel


private lemma e17_d2_h1 : isZeroZ (subZ (subZ (mulZ [-592390705, -1894665, 9717, 5] [-776424795, -11321635, -23353, -9]) [71248353479884800]) (mulZ [-5845701, -97118, -45] g17)) = true := by decide +kernel
private lemma e17_d2_h2 : isZeroZ (subZ (subZ (scaleZ (2 * 294912 * 294912) (mulZ [-776424795, -11321635, -23353, -9] [411485, -519435, -1041, -1])) (scaleZ (251658240 * 1536) (addZ (scaleZ 3 (mulZ [6066365, -905931, -2481, -1] [6066365, -905931, -2481, -1])) [(-95115) * 294912 * 294912]))) (mulZ [-46612994448162816, -1028253825368064, 405874409472] g17)) = true := by decide +kernel
private lemma e17_d2_h3 : isZeroZ (subZ (subZ (scaleZ (1536 * 1536) (mulZ [-12657350, -95115, 0, 1] (addZ (scaleZ 294912 [-353519165, 61899, 2097, 1]) (scaleZ (2 * 147456) [6066365, -905931, -2481, -1])))) (scaleZ (294912 * 147456) (mulZ [411485, -519435, -1041, -1] [411485, -519435, -1041, -1]))) (mulZ [-46018895781298176, -254222335475712, -43486543872] g17)) = true := by decide +kernel
private lemma e17_d2_h4 : isZeroZ (subZ (subZ (scaleZ (294912 * 147456 * 1536) (mulZ [-12657350, -95115, 0, 1] (addZ (scaleZ 251658240 [-346130015, 205695, 2175, 1]) (scaleZ 4423680 [-776424795, -11321635, -23353, -9])))) (scaleZ (251658240 * 4423680) (mulZ [411485, -519435, -1041, -1] (subZ (scaleZ 147456 [6066365, -905931, -2481, -1]) (scaleZ 294912 [-353519165, 61899, 2097, 1]))))) (mulZ [-1150496159707420912779264000, -4453459386387118140948480, 13657796373948860989440] g17)) = true := by decide +kernel


private lemma e17_d4_h1 : isZeroZ (subZ (subZ (mulZ [-210190915, -443595, 2895, -1] [-346130015, 205695, 2175, 1]) [1252412463513600]) (mulZ [-1075315, 3100, -1] g17)) = true := by decide +kernel
private lemma e17_d4_h2 : isZeroZ (subZ (subZ (scaleZ (2 * 147456 * 147456) (mulZ [-346130015, 205695, 2175, 1] [-232560765, -389045, 2033, 1])) (scaleZ (4423680 * 1024) (addZ (scaleZ 3 (mulZ [-353519165, 61899, 2097, 1] [-353519165, 61899, 2097, 1])) [(-95115) * 147456 * 147456]))) (mulZ [-27243572310835200, 54841967640576, 29896998912] g17)) = true := by decide +kernel
private lemma e17_d4_h3 : isZeroZ (subZ (subZ (scaleZ (1024 * 1024) (mulZ [-12657350, -95115, 0, 1] (addZ (scaleZ 147456 [-918595, 487221, -1713, -1]) (scaleZ (2 * 294912) [-353519165, 61899, 2097, 1])))) (scaleZ (147456 * 294912) (mulZ [-232560765, -389045, 2033, 1] [-232560765, -389045, 2033, 1]))) (mulZ [-6275673605799936, -145216065503232, 420369924096] g17)) = true := by decide +kernel
private lemma e17_d4_h4 : isZeroZ (subZ (subZ (scaleZ (147456 * 294912 * 1024) (mulZ [-12657350, -95115, 0, 1] (addZ (scaleZ 4423680 [-7571802155, 13734285, 22743, 7]) (scaleZ 1132462080 [-346130015, 205695, 2175, 1])))) (scaleZ (4423680 * 1132462080) (mulZ [-232560765, -389045, 2033, 1] (subZ (scaleZ 294912 [-353519165, 61899, 2097, 1]) (scaleZ 147456 [-918595, 487221, -1713, -1]))))) (mulZ [-1782222510691538262451814400, -12734155062919285734113280, 49591589958773448376320] g17)) = true := by decide +kernel


private lemma e17_d8_h1 : isZeroZ (subZ (subZ (mulZ [-59886595, -403275, -1137, -1] [-7571802155, 13734285, 22743, 7]) [160308795329740800]) (mulZ [-4408591, -14042, -7] g17)) = true := by decide +kernel
private lemma e17_d8_h2 : isZeroZ (subZ (subZ (scaleZ (2 * 294912 * 294912) (mulZ [-7571802155, 13734285, 22743, 7] [1105390745, 3741105, -19197, -13])) (scaleZ (1132462080 * 6144) (addZ (scaleZ 3 (mulZ [-918595, 487221, -1713, -1] [-918595, 487221, -1713, -1])) [(-95115) * 294912 * 294912]))) (mulZ [21030076787397230592, -58963926674571264, -36702643027968] g17)) = true := by decide +kernel
private lemma e17_d8_h3 : isZeroZ (subZ (subZ (scaleZ (6144 * 6144) (mulZ [-12657350, -95115, 0, 1] (addZ (scaleZ 294912 [0, 1]) (scaleZ (2 * 1) [-918595, 487221, -1713, -1])))) (scaleZ (294912 * 1) (mulZ [1105390745, 3741105, -19197, -13] [1105390745, 3741105, -19197, -13]))) (mulZ [5406156619776, 21779251200, -125337600] g17)) = true := by decide +kernel
private lemma e17_d8_h4 : isZeroZ (subZ (subZ (scaleZ (294912 * 1 * 6144) (mulZ [-12657350, -95115, 0, 1] (addZ (scaleZ 1132462080 [-1]) (scaleZ 1 [-7571802155, 13734285, 22743, 7])))) (scaleZ (1132462080 * 1) (mulZ [1105390745, 3741105, -19197, -13] (subZ (scaleZ 1 [-918595, 487221, -1713, -1]) (scaleZ 294912 [0, 1]))))) (mulZ [-3019511955456000, -898268921856, -2038431744] g17)) = true := by decide +kernel


private lemma e17_a3_h1 : isZeroZ (subZ (subZ (mulZ [1685643075, -6819125, -1615, 1] (subZ (scaleZ 1 [6066365, -905931, -2481, -1]) (scaleZ 294912 [0, 1]))) [454208253434265600]) (mulZ [6677127, 1514, -1] g17)) = true := by decide +kernel
private lemma e17_a3_h2 : isZeroZ (subZ (subZ (scaleZ (251658240 * 1) (mulZ (subZ (scaleZ 1 [6066365, -905931, -2481, -1]) (scaleZ 294912 [0, 1])) [119242485025, 357670905, 42075, -53])) (scaleZ (294912 * 1 * 18481781145600) (subZ (scaleZ 1 [-776424795, -11321635, -23353, -9]) (scaleZ 251658240 [1])))) (mulZ [-87010708385955840, -9241393889280, 13337886720] g17)) = true := by decide +kernel
private lemma e17_a3_h3 : isZeroZ (subZ (subZ (scaleZ (18481781145600 * 18481781145600) (addZ (addZ (scaleZ (294912 * 1) [-229345725, 638155, 2225, 1]) (scaleZ (1 * 1966080) [6066365, -905931, -2481, -1])) (scaleZ (294912 * 1966080) [0, 1]))) (scaleZ (294912 * 1 * 1966080) (mulZ (mulZ [119242485025, 357670905, 42075, -53] [119242485025, 357670905, 42075, -53]) [-12657350, -95115, 0, 1]))) (mulZ [-1283175979401856877907148800000, -10324569204809352093892608000, -31242421986690682847232000, 6798330195329050214400, 6462314952995635200, -1628716023152640] g17)) = true := by decide +kernel
private lemma e17_a3_h4 : isZeroZ (subZ (subZ (scaleZ (294912 * 1966080 * 18481781145600) (addZ (scaleZ 251658240 [-1580197285, 4509475, 20537, 9]) (scaleZ 1509949440 [-776424795, -11321635, -23353, -9]))) (scaleZ (251658240 * 1509949440) (mulZ [119242485025, 357670905, 42075, -53] (subZ (scaleZ 1966080 [6066365, -905931, -2481, -1]) (scaleZ 294912 [-229345725, 638155, 2225, 1]))))) (mulZ [307246657031535983380433731584000, 33070451166689001360850944000, -45535326577350185425305600] g17)) = true := by decide +kernel

private lemma e17_g_ne : isZeroZ (subZ (subZ (mulZ [-1525850135, 1079585, 7219, 3] (evalHomZ g17 (1966080) [-229345725, 638155, 2225, 1])) [407203041593249345533644822003905986560000000]) (mulZ [-3079170881076560820986218051884375, -19521245162316228485685242934375, -14095778025206248831749425625, 1918624882122699851919375, 86817561396273767280250, 225051760209022520250, 279294514641598350, 253457013674750, 189431368845, 96397725, 26779, 3] g17)) = true := by decide +kernel

noncomputable section Witness17

local instance (E : RationalCurve) : E.val.IsElliptic := E.property
local instance : DecidableEq Closure := Classical.decEq Closure

private lemma witness_17 :
    ∃ E : RationalCurve, (@WeierstrassCurve.j ℚ _ E.val E.property) ∉ cmInvariants ∧
      ¬ ModSurjective E 17 := by
  let E := mkShortCurve (-95115) (-12657350) e17_hΔ
  refine ⟨E, ?_, ?_⟩
  · simp only [cmInvariants, Finset.mem_insert, Finset.mem_singleton]
    have hj : (@WeierstrassCurve.j ℚ _ E.val E.property) = -882216989 / 131072 := by
      rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
      simp only [E, mkShortCurve, WeierstrassCurve.c₄, WeierstrassCurve.Δ,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      norm_num
    rw [hj]
    norm_num
  · have hcoeff : (toPolyQ g17).coeff 4 = 1 := by
      simp only [g17, toPolyQ]
      norm_num
    obtain ⟨t, ht⟩ := exists_root_of_monic_list (by omega : 0 < 4) hcoeff
    obtain ⟨y₀, hy0sq⟩ := exists_y0 (-95115) (-12657350) t
    have hy0_ne : y₀ ≠ 0 := by
      intro h0
      have hFne := ne_zero_of_inv_cert ht (by decide : (425820237594624000 : ℤ) ≠ 0) e17_F_inv
      rw [evalZ_cubic, ← hy0sq, h0, zero_pow (by omega)] at hFne
      exact hFne rfl
    have hP1_raw := initial_point (hΔ := e17_hΔ) hy0sq hy0_ne
    have hP1 : (E.val.toAffine.baseChange Closure).Nonsingular
        (evalZ [0, 1] t / ((1 : ℤ) : Closure)) (evalZ [1] t / ((1 : ℤ) : Closure) * y₀) := by
      simpa [evalZ_cons, evalZ_nil] using hP1_raw
    let P1 : GeometricPoint E := Affine.Point.some (evalZ [0, 1] t / ((1 : ℤ) : Closure))
      (evalZ [1] t / ((1 : ℤ) : Closure) * y₀) hP1
    obtain ⟨hP2, h2eq⟩ := double_step ht hy0sq hy0_ne
      e17_d1_h1 e17_d1_h2 e17_d1_h3 e17_d1_h4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hP := hP1)
    obtain ⟨hP4, h4eq⟩ := double_step ht hy0sq hy0_ne
      e17_d2_h1 e17_d2_h2 e17_d2_h3 e17_d2_h4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hP := hP2)
    obtain ⟨hP8, h8eq⟩ := double_step ht hy0sq hy0_ne
      e17_d4_h1 e17_d4_h2 e17_d4_h3 e17_d4_h4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hP := hP4)
    obtain ⟨hP16, h16eq⟩ := double_step ht hy0sq hy0_ne
      e17_d8_h1 e17_d8_h2 e17_d8_h3 e17_d8_h4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hP := hP8)
    obtain ⟨hP3, h3eq⟩ := add_step ht hy0sq
      e17_a3_h1 e17_a3_h2 e17_a3_h3 e17_a3_h4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hP := hP2) (hQ := hP1)
    have h16_is_neg : (16 : ℕ) • P1 = -P1 := by
      have h16_step : (16 : ℕ) • P1 = Affine.Point.some (evalZ [0, 1] t / ((1 : ℤ) : Closure))
          (evalZ [-1] t / ((1 : ℤ) : Closure) * y₀) hP16 := by
        calc
          (16 : ℕ) • P1 = (2 : ℕ) • ((2 : ℕ) • ((2 : ℕ) • ((2 : ℕ) • P1))) := by
            simp only [← mul_nsmul]
          _ = _ := by rw [h2eq, h4eq, h8eq, h16eq]
      rw [h16_step]
      have hy_neg : evalZ [-1] t / ((1 : ℤ) : Closure) * y₀ =
          -(evalZ [1] t / ((1 : ℤ) : Closure) * y₀) := by
        simp [evalZ_singleton]
      have hP16' : (E.val.toAffine.baseChange Closure).Nonsingular
          (evalZ [0, 1] t / ((1 : ℤ) : Closure))
          (-(evalZ [1] t / ((1 : ℤ) : Closure) * y₀)) := hy_neg ▸ hP16
      have hpt : (Affine.Point.some (evalZ [0, 1] t / ((1 : ℤ) : Closure))
          (evalZ [-1] t / ((1 : ℤ) : Closure) * y₀) hP16 : GeometricPoint E) =
        Affine.Point.some (evalZ [0, 1] t / ((1 : ℤ) : Closure))
          (-(evalZ [1] t / ((1 : ℤ) : Closure) * y₀)) hP16' := by
        rw [Affine.Point.some.injEq]
        exact ⟨rfl, hy_neg⟩
      rw [hpt]
      exact neg_eq_short (h1 := hP1) (h2 := hP16')
    have h17_zero : (17 : ℕ) • P1 = 0 := by
      rw [show (17 : ℕ) = 16 + 1 by rfl, add_nsmul, one_nsmul, h16_is_neg, neg_add_cancel]
    have h3P1 : (3 : ℕ) • P1 = Affine.Point.some
        (evalZ [-229345725, 638155, 2225, 1] t / ((1966080 : ℤ) : Closure))
        (evalZ [-1580197285, 4509475, 20537, 9] t / ((1509949440 : ℤ) : Closure) * y₀) hP3 := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul, h2eq]
      exact h3eq
    have h0_eval : Polynomial.aeval (evalZ [0, 1] t / ((1 : ℤ) : Closure)) (toPolyQ g17) = 0 := by
      have hx : evalZ [0, 1] t / ((1 : ℤ) : Closure) = t := by
        simp [evalZ_cons, evalZ_nil]
      rw [hx]
      exact ht
    have hne_eval := eval_g_ne_zero_of_hom_cert ht (by decide : (1966080 : ℤ) ≠ 0)
      (by decide : (407203041593249345533644822003905986560000000 : ℤ) ≠ 0) e17_g_ne
    exact not_modSurjective_of_scalar_orbit E (by decide : Nat.Coprime 3 17)
      h17_zero h3P1 (toPolyQ g17) h0_eval hne_eval

end Witness17

/- ### Certificates for N = 37 (E37: y^2 = x^3 - 1155*x - 16450) -/

private def g37 : List ℤ := [-117054875, 183566250, 38414775, 2806300, 88515, 1050, 1]
private lemma e37_hΔ : -16 * (4 * ((-1155 : ℤ) : ℚ) ^ 3 + 27 * ((-16450 : ℤ) : ℚ) ^ 2) ≠ 0 := by norm_num
private lemma e37_F_inv : isZeroZ (subZ (subZ (mulZ [52940125, -101198930, -15553790, -706204, -10327, -10] [-16450, -1155, 0, 1]) [164602368000]) (mulZ [8846, 173, -10] g37)) = true := by decide +kernel

private lemma e37_d1_h1 : isZeroZ (subZ (subZ (mulZ [1] [1]) [1]) (mulZ [] g37)) = true := by decide +kernel
private lemma e37_d1_h2 : isZeroZ (subZ (subZ (scaleZ (2 * 1 * 1) (mulZ [1] [-1155, 0, 3])) (scaleZ (1 * 2) (addZ (scaleZ 3 (mulZ [0, 1] [0, 1])) [(-1155) * 1 * 1]))) (mulZ [] g37)) = true := by decide +kernel
private lemma e37_d1_h3 : isZeroZ (subZ (subZ (scaleZ (2 * 2) (mulZ [-16450, -1155, 0, 1] (addZ (scaleZ 1 [-44792125, 42268100, 6417950, 286720, 4135, 4]) (scaleZ (2 * 907200) [0, 1])))) (scaleZ (1 * 907200) (mulZ [-1155, 0, 3] [-1155, 0, 3]))) (mulZ [-14840, -260, 16] g37)) = true := by decide +kernel
private lemma e37_d1_h4 : isZeroZ (subZ (subZ (scaleZ (1 * 907200 * 2) (mulZ [-16450, -1155, 0, 1] (addZ (scaleZ 1 [60526375, -103958225, -17174570, -849490, -13357, -13]) (scaleZ 14515200 [1])))) (scaleZ (1 * 14515200) (mulZ [-1155, 0, 3] (subZ (scaleZ 907200 [0, 1]) (scaleZ 1 [-44792125, 42268100, 6417950, 286720, 4135, 4]))))) (mulZ [12718944000, 705801600, -23587200] g37)) = true := by decide +kernel


private lemma e37_d2_h1 : isZeroZ (subZ (subZ (mulZ [-64769075, -18918725, -1925630, -77050, -1039, -1] [60526375, -103958225, -17174570, -849490, -13357, -13]) [316036546560000]) (mulZ [36190495, 9014210, 703668, 13214, 13] g37)) = true := by decide +kernel
private lemma e37_d2_h2 : isZeroZ (subZ (subZ (scaleZ (2 * 907200 * 907200) (mulZ [60526375, -103958225, -17174570, -849490, -13357, -13] [59896375, -137995025, -19845770, -898450, -13405, -13])) (scaleZ (14515200 * 120960) (addZ (scaleZ 3 (mulZ [-44792125, 42268100, 6417950, 286720, 4135, 4] [-44792125, 42268100, 6417950, 286720, 4135, 4])) [(-1155) * 907200 * 907200]))) (mulZ [25044521885107200000, 73896718771814400000, 8253798096660480000, 194823362764800000, 193901589504000] g37)) = true := by decide +kernel
private lemma e37_d2_h3 : isZeroZ (subZ (subZ (scaleZ (120960 * 120960) (mulZ [-16450, -1155, 0, 1] (addZ (scaleZ 907200 [41163675, -51534665, -7737730, -350658, -5161, -5]) (scaleZ (2 * 241920) [-44792125, 42268100, 6417950, 286720, 4135, 4])))) (scaleZ (907200 * 241920) (mulZ [59896375, -137995025, -19845770, -898450, -13405, -13] [59896375, -137995025, -19845770, -898450, -13405, -13]))) (mulZ [38949721171200000000, -21730374462504960000, -1894916945424384000, -37546897489920000, -37090400256000] g37)) = true := by decide +kernel
private lemma e37_d2_h4 : isZeroZ (subZ (subZ (scaleZ (907200 * 241920 * 120960) (mulZ [-16450, -1155, 0, 1] (addZ (scaleZ 14515200 [-768363575, 1236228525, 183518090, 8386730, 124797, 121]) (scaleZ 14515200 [60526375, -103958225, -17174570, -849490, -13357, -13])))) (scaleZ (14515200 * 14515200) (mulZ [59896375, -137995025, -19845770, -898450, -13405, -13] (subZ (scaleZ 241920 [-44792125, 42268100, 6417950, 286720, 4135, 4]) (scaleZ 907200 [41163675, -51534665, -7737730, -350658, -5161, -5]))))) (mulZ [-43525174034661601443840000000, 8476853884944409165824000000, 815400473120609402880000000, 15279898786428616704000000, 15074488178284953600000] g37)) = true := by decide +kernel


private lemma e37_d4_h1 : isZeroZ (subZ (subZ (mulZ [-56035525, -74685625, -8928850, -367250, -5177, -5] [-768363575, 1236228525, 183518090, 8386730, 124797, 121]) [632073093120000]) (mulZ [-362424745, -466806280, -32983794, -615152, -605] g37)) = true := by decide +kernel
private lemma e37_d4_h2 : isZeroZ (subZ (subZ (scaleZ (2 * 241920 * 241920) (mulZ [-768363575, 1236228525, 183518090, 8386730, 124797, 121] [-535919125, 102222575, 23204510, 1213870, 19495, 19])) (scaleZ (14515200 * 120960) (addZ (scaleZ 3 (mulZ [41163675, -51534665, -7737730, -350658, -5161, -5] [41163675, -51534665, -7737730, -350658, -5161, -5])) [(-1155) * 241920 * 241920]))) (mulZ [-336532149848014848000, 22368331687919616000, 5288590685306880000, 137521313375846400, 137417372467200] g37)) = true := by decide +kernel
private lemma e37_d4_h3 : isZeroZ (subZ (subZ (scaleZ (120960 * 120960) (mulZ [-16450, -1155, 0, 1] (addZ (scaleZ 241920 [-491047375, -150451875, -14343350, -542150, -7275, -7]) (scaleZ (2 * 604800) [41163675, -51534665, -7737730, -350658, -5161, -5])))) (scaleZ (241920 * 604800) (mulZ [-535919125, 102222575, 23204510, 1213870, 19495, 19] [-535919125, 102222575, 23204510, 1213870, 19495, 19]))) (mulZ [217117059934924800000, -9443587540746240000, -2217276417613824000, -52930269020160000, -52819070976000] g37)) = true := by decide +kernel
private lemma e37_d4_h4 : isZeroZ (subZ (subZ (scaleZ (241920 * 604800 * 120960) (mulZ [-16450, -1155, 0, 1] (addZ (scaleZ 14515200 [1098511225, 236427100, 18868150, 651620, 8345, 8]) (scaleZ 5443200 [-768363575, 1236228525, 183518090, 8386730, 124797, 121])))) (scaleZ (14515200 * 5443200) (mulZ [-535919125, 102222575, 23204510, 1213870, 19495, 19] (subZ (scaleZ 604800 [41163675, -51534665, -7737730, -350658, -5161, -5]) (scaleZ 241920 [-491047375, -150451875, -14343350, -542150, -7275, -7]))))) (mulZ [-22721561398068679802880000000, -283773226039243702272000000, 87280617566108123136000000, 1995872428879773696000000, 1997401540106649600000] g37)) = true := by decide +kernel


private lemma e37_d8_h1 : isZeroZ (subZ (subZ (mulZ [-4597075, 7416325, 1237250, 62890, 1025, 1] [1098511225, 236427100, 18868150, 651620, 8345, 8]) [26336378880000]) (mulZ [43366625, 7693875, 447995, 8145, 8] g37)) = true := by decide +kernel
private lemma e37_d8_h2 : isZeroZ (subZ (subZ (scaleZ (2 * 604800 * 604800) (mulZ [1098511225, 236427100, 18868150, 651620, 8345, 8] [561644125, 288312325, 31827250, 1280090, 17633, 17])) (scaleZ (5443200 * 120960) (addZ (scaleZ 3 (mulZ [-491047375, -150451875, -14343350, -542150, -7275, -7] [-491047375, -150451875, -14343350, -542150, -7275, -7])) [(-1155) * 604800 * 604800]))) (mulZ [210565441262131200000, 14249103928012800000, 361563366850560000, 2962111057920000, 2706794496000] g37)) = true := by decide +kernel
private lemma e37_d8_h3 : isZeroZ (subZ (subZ (scaleZ (120960 * 120960) (mulZ [-16450, -1155, 0, 1] (addZ (scaleZ 604800 [-46237625, -13977950, -1539125, -68005, -1030, -1]) (scaleZ (2 * 226800) [-491047375, -150451875, -14343350, -542150, -7275, -7])))) (scaleZ (604800 * 226800) (mulZ [561644125, 288312325, 31827250, 1280090, 17633, 17] [561644125, 288312325, 31827250, 1280090, 17633, 17]))) (mulZ [-145842845301216000000, -43104959809228800000, -2522876131560960000, -40611793582080000, -39641736960000] g37)) = true := by decide +kernel
private lemma e37_d8_h4 : isZeroZ (subZ (subZ (scaleZ (604800 * 226800 * 120960) (mulZ [-16450, -1155, 0, 1] (addZ (scaleZ 5443200 [62958875, 23699375, 2300480, 83200, 1045, 1]) (scaleZ 2721600 [1098511225, 236427100, 18868150, 651620, 8345, 8])))) (scaleZ (5443200 * 2721600) (mulZ [561644125, 288312325, 31827250, 1280090, 17633, 17] (subZ (scaleZ 226800 [-491047375, -150451875, -14343350, -542150, -7275, -7]) (scaleZ 604800 [-46237625, -13977950, -1539125, -68005, -1030, -1]))))) (mulZ [1841707993096810137600000000, 367055930038140887040000000, 17804622446571663360000000, 255488503066288128000000, 247509947123712000000] g37)) = true := by decide +kernel


private lemma e37_d16_h1 : isZeroZ (subZ (subZ (mulZ [-36638175, 60593225, 8385370, 362850, 5173, 5] [62958875, 23699375, 2300480, 83200, 1045, 1]) [39504568320000]) (mulZ [20043615, 6259900, 336660, 5148, 5] g37)) = true := by decide +kernel
private lemma e37_d16_h2 : isZeroZ (subZ (subZ (scaleZ (2 * 226800 * 226800) (mulZ [62958875, 23699375, 2300480, 83200, 1045, 1] [96614525, -6142150, -2284450, -126560, -2051, -2])) (scaleZ (2721600 * 30240) (addZ (scaleZ 3 (mulZ [-46237625, -13977950, -1539125, -68005, -1030, -1] [-46237625, -13977950, -1539125, -68005, -1030, -1])) [(-1155) * 226800 * 226800]))) (mulZ [-878230276257600000, -323236357012800000, -23777120687040000, -459343483200000, -452656512000] g37)) = true := by decide +kernel
private lemma e37_d16_h3 : isZeroZ (subZ (subZ (scaleZ (30240 * 30240) (mulZ [-16450, -1155, 0, 1] (addZ (scaleZ 226800 [-204911875, -46510975, 4546850, 594370, 13105, 13]) (scaleZ (2 * 3628800) [-46237625, -13977950, -1539125, -68005, -1030, -1])))) (scaleZ (226800 * 3628800) (mulZ [96614525, -6142150, -2284450, -126560, -2051, -2] [96614525, -6142150, -2284450, -126560, -2051, -2]))) (mulZ [16532493124492800000, -258154123852800000, -131162573928960000, -3295339407360000, -3292047360000] g37)) = true := by decide +kernel
private lemma e37_d16_h4 : isZeroZ (subZ (subZ (scaleZ (226800 * 3628800 * 30240) (mulZ [-16450, -1155, 0, 1] (addZ (scaleZ 2721600 [-59642625, 135850925, 21701470, 1087170, 17443, 17]) (scaleZ 7257600 [62958875, 23699375, 2300480, 83200, 1045, 1])))) (scaleZ (2721600 * 7257600) (mulZ [96614525, -6142150, -2284450, -126560, -2051, -2] (subZ (scaleZ 3628800 [-46237625, -13977950, -1539125, -68005, -1030, -1]) (scaleZ 226800 [-204911875, -46510975, 4546850, 594370, 13105, 13]))))) (mulZ [-947376129324144844800000000, -47830367719412490240000000, -7375102052489256960000000, -258705012424384512000000, -259829446754304000000] g37)) = true := by decide +kernel


private lemma e37_a36_h1 : isZeroZ (subZ (subZ (mulZ [-11053875, 3804325, 1076450, 62730, 1025, 1] (subZ (scaleZ 241920 [-204911875, -46510975, 4546850, 594370, 13105, 13]) (scaleZ 3628800 [41163675, -51534665, -7737730, -350658, -5161, -5]))) [764555613437952000000]) (mulZ [-12255618816000, 3843818496000, 878692147200, 21366374400, 21288960] g37)) = true := by decide +kernel
private lemma e37_a36_h2 : isZeroZ (subZ (subZ (scaleZ (7257600 * 14515200) (mulZ (subZ (scaleZ 241920 [-204911875, -46510975, 4546850, 594370, 13105, 13]) (scaleZ 3628800 [41163675, -51534665, -7737730, -350658, -5161, -5])) [779669625, -1336750135, -202175750, -9442062, -143171, -139])) (scaleZ (3628800 * 241920 * 1219276800) (subZ (scaleZ 14515200 [-59642625, 135850925, 21701470, 1087170, 17443, 17]) (scaleZ 7257600 [-768363575, 1236228525, 183518090, 8386730, 124797, 121])))) (mulZ [182672761918095341125632000000, -140206455166347660754944000000, -14453920202177538057830400000, -314429306649019888435200000, -311734808785767628800000] g37)) = true := by decide +kernel
private lemma e37_a36_h3 : isZeroZ (subZ (subZ (scaleZ (1219276800 * 1219276800) (addZ (addZ (scaleZ (3628800 * 241920) [0, 1]) (scaleZ (241920 * 1) [-204911875, -46510975, 4546850, 594370, 13105, 13])) (scaleZ (3628800 * 1) [41163675, -51534665, -7737730, -350658, -5161, -5]))) (scaleZ (3628800 * 241920 * 1) (mulZ (mulZ [779669625, -1336750135, -202175750, -9442062, -143171, -139] [779669625, -1336750135, -202175750, -9442062, -143171, -139]) [-16450, -1155, 0, 1]))) (mulZ [-76262545930380532531200000, 134804971018459821219840000, 23215962906221530152960000, 1222935473239134068736000, 11480348950669541376000, -790180916233347072000, -17131364987240448000, -16961505878016000] g37)) = true := by decide +kernel
private lemma e37_a36_h4 : isZeroZ (subZ (subZ (scaleZ (3628800 * 1 * 1219276800) (addZ (scaleZ 7257600 [-1]) (scaleZ 1 [-59642625, 135850925, 21701470, 1087170, 17443, 17]))) (scaleZ (7257600 * 1) (mulZ [779669625, -1336750135, -202175750, -9442062, -143171, -139] (subZ (scaleZ 1 [-204911875, -46510975, 4546850, 594370, 13105, 13]) (scaleZ 3628800 [0, 1]))))) (mulZ [-7376875353792000, -2143987501824000, 340615033113600, 12958212556800, 13114483200] g37)) = true := by decide +kernel

private lemma e37_g_ne : isZeroZ (subZ (subZ (mulZ [-90669184025, -18872567525, -1457394890, -49779130, -650797, -625] (evalHomZ g37 (907200) [-44792125, 42268100, 6417950, 286720, 4135, 4])) [443972527732630682293070065738501324800000000000000000]) (mulZ [-9014451522274969497815595307118067566925048828125, 59172455284044592255596430330917256522564697265625, -124378081990318527059151711706897096227115478515625, 76680719969586365674722508859806533626319580078125, 27088457724201252954598425025135596201350830078125, -15563733069768476676732324589483560954535400390625, -11031105508699924226925773416667315689626708984375, -3289517596466910030115668974685448495194580078125, -637117493502870066840499515237492513554472656250, -91206129093076255089149282978283658489746093750, -10242775571087748440386383147092924109222656250, -929150601818915114426264014522265136761718750, -68959814275658792090865785543648120777343750, -4203576063457166442334133435225794938281250, -210269774347973665176022247708752492968750, -8600725060220068647768157959304415156250, -286060048318236363932346327930044390625, -7675032549396002119050439668719671875, -164267375508459272032450494305578125, -2760943515277139893550154907809375, -35644185054279739821691115424375, -342542424921234667718829958125, -2343807496568509706173120875, -10747390406724624942995625, -30914439654815883127800, -55411840483009110000, -61913379648337920, -41998958114560, -15856064512, -2560000] g37)) = true := by decide +kernel

noncomputable section Witness37

local instance (E : RationalCurve) : E.val.IsElliptic := E.property
local instance : DecidableEq Closure := Classical.decEq Closure

private lemma witness_37 :
    ∃ E : RationalCurve, (@WeierstrassCurve.j ℚ _ E.val E.property) ∉ cmInvariants ∧
      ¬ ModSurjective E 37 := by
  let E := mkShortCurve (-1155) (-16450) e37_hΔ
  refine ⟨E, ?_, ?_⟩
  · simp only [cmInvariants, Finset.mem_insert, Finset.mem_singleton]
    have hj : (@WeierstrassCurve.j ℚ _ E.val E.property) = -9317 := by
      rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
      simp only [E, mkShortCurve, WeierstrassCurve.c₄, WeierstrassCurve.Δ,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      norm_num
    rw [hj]
    norm_num
  · have hcoeff : (toPolyQ g37).coeff 6 = 1 := by
      simp only [g37, toPolyQ]
      norm_num
    obtain ⟨t, ht⟩ := exists_root_of_monic_list (by omega : 0 < 6) hcoeff
    obtain ⟨y₀, hy0sq⟩ := exists_y0 (-1155) (-16450) t
    have hy0_ne : y₀ ≠ 0 := by
      intro h0
      have hFne := ne_zero_of_inv_cert ht (by decide : (164602368000 : ℤ) ≠ 0) e37_F_inv
      rw [evalZ_cubic, ← hy0sq, h0, zero_pow (by omega)] at hFne
      exact hFne rfl
    have hP1_raw := initial_point (hΔ := e37_hΔ) hy0sq hy0_ne
    have hP1 : (E.val.toAffine.baseChange Closure).Nonsingular
        (evalZ [0, 1] t / ((1 : ℤ) : Closure)) (evalZ [1] t / ((1 : ℤ) : Closure) * y₀) := by
      simpa [evalZ_cons, evalZ_nil] using hP1_raw
    let P1 : GeometricPoint E := Affine.Point.some (evalZ [0, 1] t / ((1 : ℤ) : Closure))
      (evalZ [1] t / ((1 : ℤ) : Closure) * y₀) hP1
    obtain ⟨hP2, h2eq⟩ := double_step ht hy0sq hy0_ne
      e37_d1_h1 e37_d1_h2 e37_d1_h3 e37_d1_h4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hP := hP1)
    obtain ⟨hP4, h4eq⟩ := double_step ht hy0sq hy0_ne
      e37_d2_h1 e37_d2_h2 e37_d2_h3 e37_d2_h4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hP := hP2)
    obtain ⟨hP8, h8eq⟩ := double_step ht hy0sq hy0_ne
      e37_d4_h1 e37_d4_h2 e37_d4_h3 e37_d4_h4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hP := hP4)
    obtain ⟨hP16, h16eq⟩ := double_step ht hy0sq hy0_ne
      e37_d8_h1 e37_d8_h2 e37_d8_h3 e37_d8_h4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hP := hP8)
    obtain ⟨hP32, h32eq⟩ := double_step ht hy0sq hy0_ne
      e37_d16_h1 e37_d16_h2 e37_d16_h3 e37_d16_h4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hP := hP16)
    obtain ⟨hP36, h36eq⟩ := add_step ht hy0sq
      e37_a36_h1 e37_a36_h2 e37_a36_h3 e37_a36_h4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hP := hP32) (hQ := hP4)
    have h4P1 : (4 : ℕ) • P1 = Affine.Point.some
        (evalZ [41163675, -51534665, -7737730, -350658, -5161, -5] t / ((241920 : ℤ) : Closure))
        (evalZ [-768363575, 1236228525, 183518090, 8386730, 124797, 121] t / ((14515200 : ℤ) : Closure) * y₀) hP4 := by
      calc
        (4 : ℕ) • P1 = (2 : ℕ) • ((2 : ℕ) • P1) := by simp only [← mul_nsmul]
        _ = _ := by rw [h2eq, h4eq]
    have h32P1 : (32 : ℕ) • P1 = Affine.Point.some
        (evalZ [-204911875, -46510975, 4546850, 594370, 13105, 13] t / ((3628800 : ℤ) : Closure))
        (evalZ [-59642625, 135850925, 21701470, 1087170, 17443, 17] t / ((7257600 : ℤ) : Closure) * y₀) hP32 := by
      calc
        (32 : ℕ) • P1 = (2 : ℕ) • ((2 : ℕ) • ((2 : ℕ) • ((2 : ℕ) • ((2 : ℕ) • P1)))) := by
          simp only [← mul_nsmul]
        _ = _ := by rw [h2eq, h4eq, h8eq, h16eq, h32eq]
    have h36_is_neg : (36 : ℕ) • P1 = -P1 := by
      have h36_step : (36 : ℕ) • P1 = Affine.Point.some (evalZ [0, 1] t / ((1 : ℤ) : Closure))
          (evalZ [-1] t / ((1 : ℤ) : Closure) * y₀) hP36 := by
        rw [show (36 : ℕ) = 32 + 4 by rfl, add_nsmul, h32P1, h4P1]
        exact h36eq
      rw [h36_step]
      have hy_neg : evalZ [-1] t / ((1 : ℤ) : Closure) * y₀ =
          -(evalZ [1] t / ((1 : ℤ) : Closure) * y₀) := by
        simp [evalZ_singleton]
      have hP36' : (E.val.toAffine.baseChange Closure).Nonsingular
          (evalZ [0, 1] t / ((1 : ℤ) : Closure))
          (-(evalZ [1] t / ((1 : ℤ) : Closure) * y₀)) := hy_neg ▸ hP36
      have hpt : (Affine.Point.some (evalZ [0, 1] t / ((1 : ℤ) : Closure))
          (evalZ [-1] t / ((1 : ℤ) : Closure) * y₀) hP36 : GeometricPoint E) =
        Affine.Point.some (evalZ [0, 1] t / ((1 : ℤ) : Closure))
          (-(evalZ [1] t / ((1 : ℤ) : Closure) * y₀)) hP36' := by
        rw [Affine.Point.some.injEq]
        exact ⟨rfl, hy_neg⟩
      rw [hpt]
      exact neg_eq_short (h1 := hP1) (h2 := hP36')
    have h37_zero : (37 : ℕ) • P1 = 0 := by
      rw [show (37 : ℕ) = 36 + 1 by rfl, add_nsmul, one_nsmul, h36_is_neg, neg_add_cancel]
    have h0_eval : Polynomial.aeval (evalZ [0, 1] t / ((1 : ℤ) : Closure)) (toPolyQ g37) = 0 := by
      have hx : evalZ [0, 1] t / ((1 : ℤ) : Closure) = t := by
        simp [evalZ_cons, evalZ_nil]
      rw [hx]
      exact ht
    have hne_eval := eval_g_ne_zero_of_hom_cert ht (by decide : (907200 : ℤ) ≠ 0)
      (by decide : (443972527732630682293070065738501324800000000000000000 : ℤ) ≠ 0) e37_g_ne
    exact not_modSurjective_of_scalar_orbit E (by decide : Nat.Coprime 2 37)
      h37_zero h2eq (toPolyQ g37) h0_eval hne_eval

end Witness37

end OMA.P_arxiv_1812_04133_R1_H4_R1_H1

theorem OMA.solution : OMA.R_arxiv_1812_04133_R1_H4_R1.H1 :=
  ⟨OMA.P_arxiv_1812_04133_R1_H4_R1_H1.witness_17, OMA.P_arxiv_1812_04133_R1_H4_R1_H1.witness_37⟩
