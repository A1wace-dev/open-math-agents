import OMAReductions.R_wpc_nakayama_conjecture_R1_H2_R1
import Mathlib

-- Reduction wpc-nakayama-conjecture.R1.H2.R1.H2.R1 of wpc-nakayama-conjecture.R1.H2.R1.H2
-- Credit: @A1wace-dev

/-
Dominant-dimension >= 2 double-annihilator reduction and sharp dimension-3 elimination for
`wpc-nakayama-conjecture.R1.H2.R1.H2`.

This file proves unconditionally for any ring `A` admitting an exact sequence `0 -> A -> I 0 -> I 1`
with `I 0` injective and `I 1` projective:
1. Projective right-annihilator transfer: if `rAnn(a) <= rAnn(c)`, then `a • m = 0 -> c • m = 0`
   in every projective `A`-module `P`.
2. Double-Annihilator Factoring Theorem: for all `a, b, c, w in A`, if `lAnn(a) <= lAnn(b)`,
   `rAnn(a) <= rAnn(c)`, and `w * c = a`, then `exists u in A, w * u = b`.

Combining this with `H1` (proved in `proofs/wpc-nakayama-conjecture.R1.H2.R1.H2.R1.H1.lean`,
showing every 3-dimensional noncommutative `k`-algebra admits a `T_2(k)` Peirce basis violating
Double-Annihilator Factoring) eliminates `dim_k A = 3` completely and reduces
`wpc-nakayama-conjecture.R1.H2.R1.H2` to `H2` (`4 <= dim_k A` with Double-Annihilator Factoring).
-/

namespace OMA.R_wpc_nakayama_conjecture_R1_H2_R1_H2_R1

private lemma projective_ann_transfer {A P : Type} [Ring A] [AddCommGroup P] [Module A P]
    [Module.Projective A P] {a c : A} (hr : ∀ r : A, a * r = 0 → c * r = 0)
    {m : P} (hm : a • m = 0) : c • m = 0 := by
  let π : (P →₀ A) →ₗ[A] P := Finsupp.linearCombination A (id : P → P)
  have hπ : Function.Surjective π := by
    intro y
    refine ⟨Finsupp.single y (1 : A), ?_⟩
    simp [π]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hsa : a • s m = 0 := by
    rw [← map_smul, hm, map_zero]
  have hsc : c • s m = 0 := by
    ext q
    have haq : a * s m q = 0 := by
      have h1 := congrArg (fun f : P →₀ A => f q) hsa
      simpa using h1
    have hcq : c * s m q = 0 := hr (s m q) haq
    simpa using hcq
  have hsm : π (s m) = m := LinearMap.congr_fun hs m
  calc
    c • m = c • π (s m) := by rw [hsm]
    _ = π (c • s m) := (map_smul π c (s m)).symm
    _ = 0 := by rw [hsc, map_zero]

private lemma injective_exists_map_eq {A I0 : Type} [Ring A] [AddCommGroup I0] [Module A I0]
    [Module.Injective A I0] (d₀ : A →ₗ[A] I0) {a b : A}
    (hl : ∀ r : A, r * a = 0 → r * b = 0) :
    ∃ F : A →ₗ[A] I0, F a = d₀ b := by
  let fa : A →ₗ[A] A := LinearMap.mulRight A a
  let fb : A →ₗ[A] I0 := d₀.comp (LinearMap.mulRight A b)
  have hker : LinearMap.ker fa ≤ LinearMap.ker fb := by
    intro r hr
    rw [LinearMap.mem_ker] at hr ⊢
    change r * a = 0 at hr
    change d₀ (r * b) = 0
    rw [hl r hr, map_zero]
  let qmap : (A ⧸ LinearMap.ker fa) →ₗ[A] I0 := Submodule.liftQ (LinearMap.ker fa) fb hker
  let ψ : LinearMap.range fa →ₗ[A] I0 := qmap.comp fa.quotKerEquivRange.symm.toLinearMap
  obtain ⟨F, hF⟩ := Module.Injective.out (LinearMap.range fa).subtype
    (Submodule.injective_subtype _) ψ
  refine ⟨F, ?_⟩
  have ha_mem : a ∈ LinearMap.range fa := ⟨1, by simp [fa]⟩
  have h1 := hF ⟨a, ha_mem⟩
  change F a = ψ ⟨a, ha_mem⟩ at h1
  rw [h1]
  have heq : fa.quotKerEquivRange (Submodule.Quotient.mk 1) = ⟨a, ha_mem⟩ := by
    apply Subtype.ext
    simp [fa]
  have hsym : fa.quotKerEquivRange.symm ⟨a, ha_mem⟩ = Submodule.Quotient.mk 1 := by
    rw [← heq]
    exact fa.quotKerEquivRange.symm_apply_apply _
  simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsym, qmap,
    Submodule.liftQ_apply, fb, LinearMap.mulRight_apply, one_mul]

private lemma double_ann_factoring {A I0 I1 : Type} [Ring A]
    [AddCommGroup I0] [Module A I0] [Module.Injective A I0]
    [AddCommGroup I1] [Module A I1] [Module.Projective A I1]
    (d₀ : A →ₗ[A] I0) (d : I0 →ₗ[A] I1)
    (hd0_inj : Function.Injective d₀)
    (hexact : LinearMap.range d₀ = LinearMap.ker d)
    {a b c w : A}
    (hl : ∀ r : A, r * a = 0 → r * b = 0)
    (hr : ∀ r : A, a * r = 0 → c * r = 0)
    (hwc : w * c = a) :
    ∃ u : A, w * u = b := by
  obtain ⟨F, hF⟩ := injective_exists_map_eq d₀ hl
  let x : I0 := F 1
  have hax : a • x = d₀ b := by
    calc
      a • x = F (a • (1 : A)) := (map_smul F a 1).symm
      _ = F a := by simp
      _ = d₀ b := hF
  have hdax : a • d x = 0 := by
    rw [← map_smul, hax]
    have hmem : d₀ b ∈ LinearMap.ker d := hexact ▸ ⟨b, rfl⟩
    exact LinearMap.mem_ker.mp hmem
  have hdcx : c • d x = 0 := projective_ann_transfer hr hdax
  have hcx_ker : c • x ∈ LinearMap.ker d := by
    rw [LinearMap.mem_ker, map_smul, hdcx]
  have hcx_rng : c • x ∈ LinearMap.range d₀ := hexact.symm ▸ hcx_ker
  rcases hcx_rng with ⟨u, hu⟩
  refine ⟨u, hd0_inj ?_⟩
  calc
    d₀ (w * u) = w • d₀ u := map_smul d₀ w u
    _ = w • (c • x) := by rw [hu]
    _ = (w * c) • x := (mul_smul w c x).symm
    _ = a • x := by rw [hwc]
    _ = d₀ b := hax

/-- Every 3-dimensional noncommutative `k`-algebra violates the Double-Annihilator Factoring
property (realized by a `T_2(k)` Peirce basis). -/
def H1 : Prop :=
  ∀ (k A : Type) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A],
    Module.finrank k A = 3 →
    (∃ x y : A, x * y ≠ y * x) →
    ∃ a b c w : A,
      (∀ r : A, r * a = 0 → r * b = 0) ∧
      (∀ r : A, a * r = 0 → c * r = 0) ∧
      w * c = a ∧
      ∀ u : A, w * u ≠ b

/-- Positive-characteristic noncommutative non-semisimple Nakayama conjecture for `4 <= dim_k A`,
enriched with the Double-Annihilator Factoring property. -/
def H2 : Prop :=
  ∀ (k A : Type) [Field k] (p : ℕ) [CharP k p], p.Prime →
    ∀ [Ring A] [Algebra k A] [FiniteDimensional k A]
    (I : ℕ → Type) [∀ n, AddCommGroup (I n)] [∀ n, Module A (I n)]
    [∀ n, Module.Injective A (I n)] [∀ n, Module.Projective A (I n)]
    (d₀ : A →ₗ[A] I 0) (d : ∀ n, I n →ₗ[A] I (n + 1)),
    4 ≤ Module.finrank k A →
    ¬ IsSemisimpleRing A →
    (∃ x y : A, x * y ≠ y * x) →
    (∀ a b c w : A, (∀ r : A, r * a = 0 → r * b = 0) →
      (∀ r : A, a * r = 0 → c * r = 0) → w * c = a → ∃ u : A, w * u = b) →
    (∀ n : ℕ, d n ≠ 0) →
    (∀ n : ℕ, ¬ Function.Injective (d n)) →
    Function.Injective d₀ →
    LinearMap.range d₀ = LinearMap.ker (d 0) →
    (∀ n, LinearMap.range (d n) = LinearMap.ker (d (n + 1))) →
    Module.Injective A A

/-- Main reduction: `H1`, `double_ann_factoring`, and `H2` imply
`OMA.R_wpc_nakayama_conjecture_R1_H2_R1.H2`. -/
theorem main : H1 → H2 → OMA.R_wpc_nakayama_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 k A _ p _ hp _ _ _ I _ _ _ _ d₀ d hdim hns hnc hd0 hdninj hd0inj hex0 hexn
  have hfact : ∀ a b c w : A, (∀ r : A, r * a = 0 → r * b = 0) →
      (∀ r : A, a * r = 0 → c * r = 0) → w * c = a → ∃ u : A, w * u = b :=
    fun _ _ _ _ hl hr hwc => double_ann_factoring d₀ (d 0) hd0inj hex0 hl hr hwc
  by_cases h3 : Module.finrank k A = 3
  · obtain ⟨a, b, c, w, hl, hr, hwc, hno⟩ := h1 k A h3 hnc
    obtain ⟨u, hu⟩ := hfact a b c w hl hr hwc
    exact False.elim (hno u hu)
  · exact h2 k A p hp I d₀ d (by omega) hns hnc hfact hd0 hdninj hd0inj hex0 hexn

end OMA.R_wpc_nakayama_conjecture_R1_H2_R1_H2_R1
