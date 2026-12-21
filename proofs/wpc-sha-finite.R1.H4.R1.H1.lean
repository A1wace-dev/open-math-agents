import OMAReductions.R_wpc_sha_finite_R1_H4_R1

-- Step wpc-sha-finite.R1.H4.R1.H1: hypothesis H1 of reduction wpc-sha-finite.R1.H4.R1
-- Credit: @A1wace-dev

/-
Proof of `OMA.R_wpc_sha_finite_R1_H4_R1.H1`: Kummer shift, finite-Galois normal-core
factorization, and coprime-index corestriction vanishing for local cocycles in
`LocalCocycles E` satisfying `p • c = delta (p • Q)`.

Main ingredients:
1. Openness of the Krull-topology Galois stabilizer of any point `Q` on `E(Qbar)`.
2. Every global coboundary `g ↦ g(Q) - Q` belongs to `LocalCocycles E`, hence the Kummer-shifted
   cochain `d := c - delta Q` is a `p`-torsion element of `LocalCocycles E`.
3. Intersecting the kernel of `d` with the stabilizers of the finitely many values in `range d`
   and taking the normal core yields a normal open finite-index subgroup `U` through which `d`
   factors as a `U`-invariant 1-cocycle on the finite Galois group `G_Q / U`.
4. Averaging over `G_Q / U` gives `[G_Q : U] • d = delta (-S)`, so whenever `p` does not divide
   `[G_Q : U]`, Bezout's identity makes `d` (and hence `c`) an explicit global coboundary.
-/

namespace OMA.P_wpc_sha_finite_R1_H4_R1_H1

open Classical OMA.S_wpc_sha_finite OMA.R_wpc_sha_finite_R1 OMA.R_wpc_sha_finite_R1_H4_R1

private lemma stabilizer_coord_isOpen (x : AlgebraicClosure ℚ) :
    IsOpen {g : Field.absoluteGaloisGroup ℚ | fieldAut g x = x} := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := closure_algebraic _
  have : Algebra.IsIntegral ℚ (AlgebraicClosure ℚ) := Algebra.IsAlgebraic.isIntegral
  unfold Field.absoluteGaloisGroup
  exact stabilizer_isOpen_of_isIntegral x

private lemma stabilizer_point_isOpen (E : WeierstrassCurve ℚ)
    (Q : CurvePoints E (AlgebraicClosure ℚ)) :
    IsOpen {g : Field.absoluteGaloisGroup ℚ | galoisAction E g Q = Q} := by
  cases Q with
  | zero =>
    have hset : {g : Field.absoluteGaloisGroup ℚ |
        galoisAction E g WeierstrassCurve.Affine.Point.zero =
          WeierstrassCurve.Affine.Point.zero} = Set.univ := by
      ext g
      exact iff_true_intro rfl
    rw [hset]
    exact isOpen_univ
  | some x y hxy =>
    have hset : {g : Field.absoluteGaloisGroup ℚ |
        galoisAction E g (WeierstrassCurve.Affine.Point.some x y hxy) =
          WeierstrassCurve.Affine.Point.some x y hxy} =
        {g : Field.absoluteGaloisGroup ℚ | fieldAut g x = x} ∩
          {g : Field.absoluteGaloisGroup ℚ | fieldAut g y = y} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      change WeierstrassCurve.Affine.Point.some (fieldAut g x) (fieldAut g y) _ =
        WeierstrassCurve.Affine.Point.some x y hxy ↔ _
      exact iff_of_eq (WeierstrassCurve.Affine.Point.some.injEq ..)
    rw [hset]
    exact (stabilizer_coord_isOpen x).inter (stabilizer_coord_isOpen y)

private noncomputable def pointStabilizer (E : WeierstrassCurve ℚ)
    (Q : CurvePoints E (AlgebraicClosure ℚ)) : Subgroup (Field.absoluteGaloisGroup ℚ) where
  carrier := {g | galoisAction E g Q = Q}
  one_mem' := act_one Q
  mul_mem' {g h} hg hh := by
    change galoisAction E (g * h) Q = Q
    rw [act_mul, hh, hg]
  inv_mem' {g} hg := by
    change galoisAction E g⁻¹ Q = Q
    have h := congrArg (galoisAction E g⁻¹) hg
    rw [← act_mul, inv_mul_cancel, act_one] at h
    exact h.symm

private lemma local_coboundary_of_global (E : WeierstrassCurve ℚ)
    (Q : CurvePoints E (AlgebraicClosure ℚ))
    (K : Type) [Field K] [CharZero K] :
    IsLocalCoboundary E (fun g => galoisAction E g Q - Q) K := by
  have := closure_algebraic (inferInstance : Algebra ℚ (AlgebraicClosure ℚ))
  let e : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  refine ⟨e, pointMap E e Q, fun g h compat => ?_⟩
  rw [map_sub, compatible_points e g h compat]

private lemma coboundary_isLocalCocycle (E : WeierstrassCurve ℚ)
    (Q : CurvePoints E (AlgebraicClosure ℚ)) :
    ∃ b : LocalCocycles E, b.val = fun g => galoisAction E g Q - Q := by
  refine ⟨⟨fun g => galoisAction E g Q - Q, ?_, ?_,
    local_coboundary_of_global E Q ℝ,
    fun l _ => local_coboundary_of_global E Q (Padic l)⟩, rfl⟩
  · have hset : {g : Field.absoluteGaloisGroup ℚ | galoisAction E g Q - Q = 0} =
        {g : Field.absoluteGaloisGroup ℚ | galoisAction E g Q = Q} := by
      ext g
      exact sub_eq_zero
    rw [hset]
    exact stabilizer_point_isOpen E Q
  · intro g h
    dsimp only
    rw [act_mul, act_sub]
    abel

private lemma normalCore_isOpen {W : Subgroup (Field.absoluteGaloisGroup ℚ)}
    (hW : IsOpen (W : Set (Field.absoluteGaloisGroup ℚ))) :
    IsOpen (W.normalCore : Set (Field.absoluteGaloisGroup ℚ)) := by
  have : CompactSpace (Field.absoluteGaloisGroup ℚ) := by
    unfold Field.absoluteGaloisGroup
    exact closure_compact
  have : Finite (Field.absoluteGaloisGroup ℚ ⧸ W) := W.quotient_finite_of_isOpen hW
  have hEq : (W.normalCore : Set (Field.absoluteGaloisGroup ℚ)) =
      ⋂ q : Field.absoluteGaloisGroup ℚ ⧸ W,
        (fun x : Field.absoluteGaloisGroup ℚ => q.out⁻¹ * x * q.out) ⁻¹'
          (W : Set (Field.absoluteGaloisGroup ℚ)) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage]
    change (∀ g, g * x * g⁻¹ ∈ W) ↔ _
    constructor
    · intro hx q
      simpa [mul_assoc] using hx q.out⁻¹
    · intro hx g
      obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (s := W) g⁻¹
      set q := QuotientGroup.mk (s := W) g⁻¹
      have hq : q.out⁻¹ * x * q.out ∈ W := hx q
      have hg : g = (w : Field.absoluteGaloisGroup ℚ) * q.out⁻¹ := by
        rw [hw, mul_inv_rev, inv_inv, mul_inv_cancel_left]
      rw [hg, mul_inv_rev, inv_inv]
      have hmem : (w : Field.absoluteGaloisGroup ℚ) * (q.out⁻¹ * x * q.out) *
          (w : Field.absoluteGaloisGroup ℚ)⁻¹ ∈ W :=
        W.mul_mem (W.mul_mem w.property hq) (W.inv_mem w.property)
      simpa only [mul_assoc] using hmem
  rw [hEq]
  refine isOpen_iInter_of_finite fun q => ?_
  exact hW.preimage ((continuous_const.mul continuous_id).mul continuous_const)

private lemma act_zsmul (E : WeierstrassCurve ℚ) (g : Field.absoluteGaloisGroup ℚ)
    (z : ℤ) (P : CurvePoints E (AlgebraicClosure ℚ)) :
    galoisAction E g (z • P) = z • galoisAction E g P :=
  map_zsmul _ _ _

private lemma averaging_on_subgroup {E : WeierstrassCurve ℚ} (d : LocalCocycles E)
    (U : Subgroup (Field.absoluteGaloisGroup ℚ))
    [Finite (Field.absoluteGaloisGroup ℚ ⧸ U)]
    (hUvan : ∀ u ∈ U, d.val u = 0) :
    ∃ S : CurvePoints E (AlgebraicClosure ℚ),
      ∀ g, Nat.card (Field.absoluteGaloisGroup ℚ ⧸ U) • d.val g =
        galoisAction E g S - S := by
  let T := Field.absoluteGaloisGroup ℚ ⧸ U
  let : Fintype T := Fintype.ofFinite T
  let v : T → CurvePoints E (AlgebraicClosure ℚ) := fun q => d.val q.out
  have hv (g : Field.absoluteGaloisGroup ℚ) : v (QuotientGroup.mk g) = d.val g := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (s := U) g
    have hz : d.val u = 0 := hUvan u u.property
    simp [v, hu, d.property.2.1, hz, galoisAction]
  let S := ∑ q : T, v q
  refine ⟨-S, fun g => ?_⟩
  have shift (q : T) : v (g • q) = d.val g + galoisAction E g (v q) := by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    change v (QuotientGroup.mk (g * r)) = _
    rw [hv, hv, d.property.2.1]
  have perm := Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm T) v
  change (∑ q : T, v (g • q)) = S at perm
  simp only [shift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at perm
  rw [Nat.card_eq_fintype_card]
  change _ = (pointMap E _) (-S) - (-S)
  rw [map_neg]
  simp only [S, map_sum]
  change _ = -(∑ q : T, galoisAction E g (v q)) - -S
  rw [← perm]
  abel

private lemma proof_H1 : OMA.R_wpc_sha_finite_R1_H4_R1.H1 := by
  intro E p hp c Q hP
  obtain ⟨b, hb⟩ := coboundary_isLocalCocycle E Q
  obtain ⟨L, hL⟩ := cocycle_subgroup E
  have hcL : c.val ∈ L := by
    change c.val ∈ (L : Set (Cochain E))
    rw [hL]
    exact ⟨c, rfl⟩
  have hbL : b.val ∈ L := by
    change b.val ∈ (L : Set (Cochain E))
    rw [hL]
    exact ⟨b, rfl⟩
  have hsubL : c.val - b.val ∈ Set.range (fun x : LocalCocycles E => x.val) :=
    hL ▸ L.sub_mem hcL hbL
  obtain ⟨d, hd⟩ := hsubL
  have hd_apply (g : Field.absoluteGaloisGroup ℚ) :
      d.val g = c.val g - (galoisAction E g Q - Q) := by
    have hg := congrFun hd g
    simpa [hb] using hg
  have hptors (g : Field.absoluteGaloisGroup ℚ) : p • d.val g = 0 := by
    rw [hd_apply g, nsmul_sub, hP g, nsmul_sub, ← act_nsmul, sub_self]
  obtain ⟨V, hV⟩ := cocycle_kernel d.property.2.1
  have hVopen : IsOpen (V : Set (Field.absoluteGaloisGroup ℚ)) := hV ▸ d.property.1
  have : CompactSpace (Field.absoluteGaloisGroup ℚ) := by
    unfold Field.absoluteGaloisGroup
    exact closure_compact
  have : Finite (Field.absoluteGaloisGroup ℚ ⧸ V) := V.quotient_finite_of_isOpen hVopen
  have hfin_range : (Set.range d.val).Finite := by
    let f : Field.absoluteGaloisGroup ℚ ⧸ V → CurvePoints E (AlgebraicClosure ℚ) :=
      fun q => d.val q.out
    have hf (g : Field.absoluteGaloisGroup ℚ) : f (QuotientGroup.mk g) = d.val g := by
      obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul (s := V) g
      have hz : d.val v = 0 := show (v : Field.absoluteGaloisGroup ℚ) ∈ {x | d.val x = 0} from
        hV ▸ v.property
      simp [f, hv, d.property.2.1, hz, galoisAction]
    refine (Set.finite_range f).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨QuotientGroup.mk g, hf g⟩
  let S : Finset (CurvePoints E (AlgebraicClosure ℚ)) := hfin_range.toFinset
  let W : Subgroup (Field.absoluteGaloisGroup ℚ) :=
    V ⊓ ⨅ R ∈ S, pointStabilizer E R
  have hWopen : IsOpen (W : Set (Field.absoluteGaloisGroup ℚ)) := by
    have hWset : (W : Set (Field.absoluteGaloisGroup ℚ)) =
        (V : Set (Field.absoluteGaloisGroup ℚ)) ∩
          ⋂ R ∈ S, (pointStabilizer E R : Set (Field.absoluteGaloisGroup ℚ)) := by
      ext g
      simp [W]
    rw [hWset]
    exact hVopen.inter (S.finite_toSet.isOpen_biInter fun R _ => stabilizer_point_isOpen E R)
  let U : Subgroup (Field.absoluteGaloisGroup ℚ) := W.normalCore
  have hUnorm : U.Normal := W.normalCore_normal
  have hUopen : IsOpen (U : Set (Field.absoluteGaloisGroup ℚ)) := normalCore_isOpen hWopen
  have hUfin : Finite (Field.absoluteGaloisGroup ℚ ⧸ U) := U.quotient_finite_of_isOpen hUopen
  have hUW : U ≤ W := W.normalCore_le
  have hUV : U ≤ V := hUW.trans inf_le_left
  have hUvan (u : Field.absoluteGaloisGroup ℚ) (hu : u ∈ U) : d.val u = 0 :=
    show u ∈ {x | d.val x = 0} from hV ▸ hUV hu
  have hUinv (g u : Field.absoluteGaloisGroup ℚ) (hu : u ∈ U) :
      d.val (g * u) = d.val g ∧ galoisAction E u (d.val g) = d.val g := by
    constructor
    · rw [d.property.2.1 g u, hUvan u hu]
      simp [galoisAction]
    · have hmemS : d.val g ∈ S := hfin_range.mem_toFinset.mpr ⟨g, rfl⟩
      have huW : u ∈ ⨅ R ∈ S, pointStabilizer E R := (hUW hu).2
      rw [Subgroup.mem_iInf] at huW
      have huR := huW (d.val g)
      rw [Subgroup.mem_iInf] at huR
      exact huR hmemS
  have hLift :
      (∃ R : CurvePoints E (AlgebraicClosure ℚ), ∀ g, d.val g = galoisAction E g R - R) →
        ∃ P : CurvePoints E (AlgebraicClosure ℚ), ∀ g, c.val g = galoisAction E g P - P := by
    rintro ⟨R, hR⟩
    refine ⟨R + Q, fun g => ?_⟩
    have hc_eq : c.val g = d.val g + (galoisAction E g Q - Q) := by
      rw [hd_apply g]
      abel
    rw [hc_eq, hR g, act_add]
    abel
  refine ⟨d, U, hptors, hUnorm, hUopen, hUfin, hUvan, hUinv, hLift, ?_⟩
  intro hndvd
  apply hLift
  obtain ⟨Savg, hSavg⟩ := averaging_on_subgroup d U hUvan
  set m := Nat.card (Field.absoluteGaloisGroup ℚ ⧸ U)
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hndvd
  have hbez : (1 : ℤ) = (p : ℤ) * p.gcdA m + (m : ℤ) * p.gcdB m := by
    have h := Nat.gcd_eq_gcd_ab p m
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  refine ⟨p.gcdB m • Savg, fun g => ?_⟩
  have h1 : d.val g = (1 : ℤ) • d.val g := (one_zsmul _).symm
  rw [h1, hbez, add_smul, mul_comm (p : ℤ), mul_comm (m : ℤ), mul_smul, mul_smul,
    natCast_zsmul, natCast_zsmul, hptors g, smul_zero, zero_add, hSavg g,
    smul_sub, ← act_zsmul]

end OMA.P_wpc_sha_finite_R1_H4_R1_H1

theorem OMA.solution : OMA.R_wpc_sha_finite_R1_H4_R1.H1 :=
  OMA.P_wpc_sha_finite_R1_H4_R1_H1.proof_H1
