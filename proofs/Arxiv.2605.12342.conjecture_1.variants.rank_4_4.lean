import FormalConjectures.Arxiv.«2605.12342».Conjecture1

/-! Simplified proof of rank_4_4 via direct reduction to the 6-element dihedral carriers in S3 x S3. -/

open Equiv Equiv.Perm Arxiv.«2605.12342»

namespace OMA.R44

private abbrev G := Perm (Fin 3) × Perm (Fin 3)

private def entries (r a : G) : List G := [1, a, a * a, r, r * a, r * a * a]

set_option maxRecDepth 4096 in
private theorem checked : ∀ r a : G, (sign r.1 = -1 ∧ sign r.2 = -1) → (sign a.1 = 1 ∧ sign a.2 = 1) →
    (entries r a).all (fun x => decide (x⁻¹ ∈ entries r a)) = true ∧
    (entries r a).all (fun x => (entries r a).all (fun y => decide (x * y ∈ entries r a))) = true ∧
    ∃ b : G, (sign b.1 = 1 ∧ sign b.2 = 1) ∧ b ∉ entries r a := by decide +kernel

private def phiFun (σ : Perm (Fin 4)) (i : Fin 3) : Fin 3 :=
  ⟨(((σ 0).val ^^^ (σ ⟨(i.val + 1) % 4, by omega⟩).val) + 2) % 3, by omega⟩

private lemma phiL : ∀ σ : Perm (Fin 4), ∀ i, phiFun σ⁻¹ (phiFun σ i) = i := by decide
private lemma phiR : ∀ σ : Perm (Fin 4), ∀ i, phiFun σ (phiFun σ⁻¹ i) = i := by decide
private lemma phiM : ∀ σ τ : Perm (Fin 4), ∀ i, phiFun (σ * τ) i = phiFun σ (phiFun τ i) := by decide

private def phi : Perm (Fin 4) →* Perm (Fin 3) where
  toFun σ := ⟨phiFun σ, phiFun σ⁻¹, phiL σ, phiR σ⟩
  map_one' := by ext i; revert i; decide
  map_mul' σ τ := by ext i; exact congrArg Fin.val (phiM σ τ i)

private lemma phi_sign : ∀ σ : Perm (Fin 4), sign (phi σ) = sign σ := by decide
private lemma phi_surj : ∀ π : Perm (Fin 3), ∃ σ : Perm (Fin 4), phi σ = π := by decide

end OMA.R44

open OMA.R44 in
theorem OMA.solution : type_of% @Arxiv.«2605.12342».conjecture_1.variants.rank_4_4 := by
  intro u v htop
  let g : gammaSubgroup 4 4 →* G := (MonoidHom.prodMap phi phi).comp (gammaSubgroup 4 4).subtype
  have hsgn (x : gammaSubgroup 4 4) : sign (g x).1 = sign (g x).2 := by
    have hx := x.2
    simp only [gammaSubgroup, signDiffHom, MonoidHom.mem_ker, MonoidHom.mul_apply,
      MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, MonoidHom.inv_apply, mul_inv_eq_one] at hx
    simpa [g, phi_sign] using hx
  have close (L : Subgroup G) (hu : g u ∈ L) (hv : g v ∈ L) (b : G) (hb : sign b.1 = sign b.2) (hnb : b ∉ L) : False := by
    obtain ⟨σ, hσ⟩ := phi_surj b.1
    obtain ⟨τ, hτ⟩ := phi_surj b.2
    have hx : (σ, τ) ∈ gammaSubgroup 4 4 := by
      simp only [gammaSubgroup, signDiffHom, MonoidHom.mem_ker, MonoidHom.mul_apply,
        MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, MonoidHom.inv_apply, mul_inv_eq_one]
      rw [← phi_sign σ, hσ, ← phi_sign τ, hτ, hb]
    have hle : Subgroup.closure {u, v} ≤ L.comap g :=
      (Subgroup.closure_le _).2 (by rintro z (rfl | rfl) <;> assumption)
    exact hnb (by
      have hm := hle (htop ▸ Subgroup.mem_top (⟨(σ, τ), hx⟩ : gammaSubgroup 4 4))
      change (phi σ, phi τ) ∈ L at hm; rw [hσ, hτ] at hm; exact hm)
  have dih (r a : G) (hr1 : sign r.1 = -1) (hr2 : sign r.2 = -1) (ha1 : sign a.1 = 1) (ha2 : sign a.2 = 1)
      (hu : g u ∈ entries r a) (hv : g v ∈ entries r a) : False := by
    have hc := checked r a ⟨hr1, hr2⟩ ⟨ha1, ha2⟩
    let L : Subgroup G :=
      { carrier := {x | x ∈ entries r a}
        one_mem' := by simp [entries]
        mul_mem' := fun hx hy => of_decide_eq_true <|
          List.all_eq_true.mp (List.all_eq_true.mp hc.2.1 _ hx) _ hy
        inv_mem' := fun hx => of_decide_eq_true <| List.all_eq_true.mp hc.1 _ hx }
    exact close L hu hv hc.2.2.choose (hc.2.2.choose_spec.1.1.trans hc.2.2.choose_spec.1.2.symm) hc.2.2.choose_spec.2
  have hsq : ∀ r : G, sign r.1 = -1 → sign r.2 = -1 → r * r = 1 := by decide
  rcases Int.units_eq_one_or (sign (g u).1) with hu1 | hu1 <;>
    rcases Int.units_eq_one_or (sign (g v).1) with hv1 | hv1
  · exact close (sign.comp (MonoidHom.fst _ _)).ker (by simp [hu1]) (by simp [hv1])
      (Equiv.swap 0 1, Equiv.swap 0 1) rfl (by simp)
  · exact dih (g v) (g u) hv1 (hsgn v ▸ hv1) hu1 (hsgn u ▸ hu1) (by simp [entries]) (by simp [entries])
  · exact dih (g u) (g v) hu1 (hsgn u ▸ hu1) hv1 (hsgn v ▸ hv1) (by simp [entries]) (by simp [entries])
  · exact dih (g u) (g u * g v) hu1 (hsgn u ▸ hu1)
      (by simp [Equiv.Perm.sign_mul, hu1, hv1]) (by simp [Equiv.Perm.sign_mul, ← hsgn u, ← hsgn v, hu1, hv1])
      (by simp [entries]) (by simp [entries, ← mul_assoc, hsq _ hu1 (hsgn u ▸ hu1)])
