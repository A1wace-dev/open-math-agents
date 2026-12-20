import OMAReductions.R_arxiv_2507_10266_R1_H2_R1
import Mathlib

-- Step arxiv-2507.10266.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2507.10266.R1.H2.R1
-- Credit: @A1wace-dev

/-
Unconditional proof of `OMA.R_arxiv_2507_10266_R1_H2_R1.H1` (Claim 0.8 of arXiv:2507.10266
Section 5, valid for all `Delta >= 9`):
1. Given any `(Delta-1)`-dicoloring `phi` of `D - N^-[v_0]`, extend `phi` to `v_0` and `u_0`
   with a shared color `c_0` avoiding `N^-(u_0) \ N^-[v_0]` (size `<= Delta - 2`).
2. Greedily color `S \ {x}` while reserving `x`; since `u_0, v_0` repeat `c_0` in `N^+(x) cap X`,
   a color `c_x` avoids `N^+(x) cap X`, forcing `x` to have a unique external out-neighbor `w`,
   `phi w = c_x`, and a `phi`-monochromatic path in `D - N^-[v_0]` from `w` to `N^-(x) \ N^-[v_0]`.
3. If `phi w_1 != phi w_2`, either `phi w_2 = c_0` (triple repeat in `N^+(x_2)`) or we pre-color
   `x_1` with `phi w_2` (two disjoint repeated pairs in `N^+(x_2)`), extending `phi` to all of `D`.
-/

namespace OMA.P_arxiv_2507_10266_R1_H2_R1_H1

open OMA.S_arxiv_2507_10266
open OMA.R_arxiv_2507_10266_R1

private def ValidOn {n k : ℕ} (D : Digraph n) (U : Finset (Fin n)) (f : Fin n → Fin k) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ e : Fin m ↪ Fin n, IsCycle D e →
    (∀ i, e i ∈ U) → ∃ i j, f (e i) ≠ f (e j)

private lemma extend_out {n k : ℕ} {D : Digraph n} {U : Finset (Fin n)} {f : Fin n → Fin k}
    (hf : ValidOn D U f) {z : Fin n} (_hz : z ∉ U) {c : Fin k}
    (hc : ∀ y ∈ U, D z y → f y ≠ c) :
    ValidOn D (insert z U) (Function.update f z c) := by
  intro m hm e hcyc hmem
  by_cases hhit : ∃ i : Fin m, e i = z
  · rcases hhit with ⟨i, hi⟩
    have hne : next i ≠ i := next_ne_self hm i
    have hne_z : e (next i) ≠ z := fun h => hne (e.injective (h.trans hi.symm))
    have hnextU : e (next i) ∈ U := (Finset.mem_insert.mp (hmem (next i))).resolve_left hne_z
    have harc : D z (e (next i)) := hi ▸ hcyc i
    refine ⟨i, next i, ?_⟩
    rw [hi, Function.update_self, Function.update_of_ne hne_z]
    exact (hc (e (next i)) hnextU harc).symm
  · push Not at hhit
    have hU : ∀ i, e i ∈ U := fun i => (Finset.mem_insert.mp (hmem i)).resolve_left (hhit i)
    obtain ⟨i, j, hij⟩ := hf m hm e hcyc hU
    refine ⟨i, j, ?_⟩
    rw [Function.update_of_ne (hhit i), Function.update_of_ne (hhit j)]
    exact hij

private lemma extend_in {n k : ℕ} {D : Digraph n} {U : Finset (Fin n)} {f : Fin n → Fin k}
    (hf : ValidOn D U f) {z : Fin n} (_hz : z ∉ U) {c : Fin k}
    (hc : ∀ y ∈ U, D y z → f y ≠ c) :
    ValidOn D (insert z U) (Function.update f z c) := by
  intro m hm e hcyc hmem
  by_cases hhit : ∃ i : Fin m, e i = z
  · rcases hhit with ⟨i, hi⟩
    obtain ⟨p, hp⟩ := exists_next_eq i
    have hne : p ≠ i := by
      intro h
      subst h
      exact next_ne_self hm p hp
    have hne_z : e p ≠ z := fun h => hne (e.injective (h.trans hi.symm))
    have hpU : e p ∈ U := (Finset.mem_insert.mp (hmem p)).resolve_left hne_z
    have harc : D (e p) z := by
      have h1 := hcyc p
      rwa [hp, hi] at h1
    refine ⟨p, i, ?_⟩
    rw [hi, Function.update_self, Function.update_of_ne hne_z]
    exact hc (e p) hpU harc
  · push Not at hhit
    have hU : ∀ i, e i ∈ U := fun i => (Finset.mem_insert.mp (hmem i)).resolve_left (hhit i)
    obtain ⟨i, j, hij⟩ := hf m hm e hcyc hU
    refine ⟨i, j, ?_⟩
    rw [Function.update_of_ne (hhit i), Function.update_of_ne (hhit j)]
    exact hij

private lemma exists_color_not_in {k : ℕ} (S : Finset (Fin k)) (hS : S.card < k) :
    ∃ c : Fin k, c ∉ S := by
  by_contra hall
  push Not at hall
  have hsub : Finset.univ ⊆ S := fun c _ => hall c
  have hle : k ≤ S.card := by
    simpa [Fintype.card_fin] using Finset.card_le_card hsub
  omega

private lemma card_image_le_sub_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A : Finset α} {f : α → β} {a b : α}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hfab : f a = f b) :
    (A.image f).card + 1 ≤ A.card := by
  have hsub : A.image f ⊆ (A.erase a).image f := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    by_cases hxa : x = a
    · subst hxa
      exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hb⟩, hfab.symm⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxa, hx⟩, rfl⟩
  have hcard_er := Finset.card_erase_add_one ha
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

private lemma card_image_le_sub_two {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A : Finset α} {f : α → β} {a b c d : α}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hcd : c ≠ d)
    (hfab : f a = f b) (hfcd : f c = f d) :
    (A.image f).card + 2 ≤ A.card := by
  have hsub : A.image f ⊆ ((A.erase a).erase c).image f := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    by_cases hxa : x = a
    · subst hxa
      exact Finset.mem_image.mpr
        ⟨b, Finset.mem_erase.mpr ⟨hbc, Finset.mem_erase.mpr ⟨hab.symm, hb⟩⟩, hfab.symm⟩
    · by_cases hxc : x = c
      · subst hxc
        exact Finset.mem_image.mpr
          ⟨d, Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_erase.mpr ⟨had.symm, hd⟩⟩, hfcd.symm⟩
      · exact Finset.mem_image.mpr
          ⟨x, Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩, rfl⟩
  have hcard_er : ((A.erase a).erase c).card + 2 = A.card := by
    have hc_mem : c ∈ A.erase a := Finset.mem_erase.mpr ⟨hac.symm, hc⟩
    have h1 := Finset.card_erase_add_one hc_mem
    have h2 := Finset.card_erase_add_one ha
    omega
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

private lemma greedy_extend_reserved {n Δ : ℕ} {D : Digraph n}
    (hout : ∀ v, outDegree D v ≤ Δ)
    {u₀ v₀ x_last : Fin n} (hu0v0_ne : u₀ ≠ v₀)
    (T : Finset (Fin n)) :
    ∀ (U : Finset (Fin n)) (f : Fin n → Fin (Δ - 1)),
      ValidOn D U f →
      Disjoint T U →
      x_last ∉ U →
      x_last ∉ T →
      u₀ ∈ U → v₀ ∈ U → f u₀ = f v₀ →
      (∀ y ∈ T, D y u₀ ∧ D y v₀ ∧ D y x_last) →
      ∃ g : Fin n → Fin (Δ - 1), ValidOn D (T ∪ U) g ∧ ∀ z ∈ U, g z = f z := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro U f hf _ _ _ _ _ _ _
    exact ⟨f, by simpa using hf, fun _ _ => rfl⟩
  | @insert y T' hyT ih =>
    intro U f hf hdisj hxlU hxlT hu0U hv0U hfu0v0 hall
    have hyU : y ∉ U := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self y T')
    have hdisj' : Disjoint T' U :=
      Finset.disjoint_of_subset_left (Finset.subset_insert y T') hdisj
    have hxlT' : x_last ∉ T' := fun h => hxlT (Finset.mem_insert_of_mem h)
    have hxl_ne_y : x_last ≠ y := fun h => hxlT (h ▸ Finset.mem_insert_self y T')
    have hall' : ∀ z ∈ T', D z u₀ ∧ D z v₀ ∧ D z x_last :=
      fun z hz => hall z (Finset.mem_insert_of_mem hz)
    have hyarcs := hall y (Finset.mem_insert_self y T')
    let A : Finset (Fin n) := U.filter (fun z => D y z)
    have hA_card : A.card ≤ Δ - 1 := by
      have hsub : insert x_last A ⊆ Finset.univ.filter (fun z => D y z) := by
        intro z hz
        rw [Finset.mem_insert] at hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
        rcases hz with rfl | hzA
        · exact hyarcs.2.2
        · exact (Finset.mem_filter.mp hzA).2
      have hxlA : x_last ∉ A := fun h => hxlU (Finset.mem_filter.mp h).1
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hxlA, ← outDegree_eq_card_filter D y] at h1
      have h2 := hout y
      omega
    have hImg := card_image_le_sub_one (A := A)
      (Finset.mem_filter.mpr ⟨hu0U, hyarcs.1⟩)
      (Finset.mem_filter.mpr ⟨hv0U, hyarcs.2.1⟩)
      hu0v0_ne hfu0v0
    have hlt : (A.image f).card < Δ - 1 := by omega
    obtain ⟨col, hcol⟩ := exists_color_not_in (A.image f) hlt
    have hc_avoid : ∀ z ∈ U, D y z → f z ≠ col := by
      intro z hz hyz heq
      exact hcol (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hyz⟩, heq⟩)
    have hf1 : ValidOn D (insert y U) (Function.update f y col) := extend_out hf hyU hc_avoid
    have hdisj1 : Disjoint T' (insert y U) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨hyT, hdisj'⟩
    have hxlU1 : x_last ∉ insert y U := by
      rw [Finset.mem_insert]
      push Not
      exact ⟨hxl_ne_y, hxlU⟩
    have hu0_ne_y : u₀ ≠ y := fun h => hyU (h ▸ hu0U)
    have hv0_ne_y : v₀ ≠ y := fun h => hyU (h ▸ hv0U)
    obtain ⟨g, hg, hg_eq⟩ := ih (insert y U) (Function.update f y col) hf1 hdisj1 hxlU1 hxlT'
      (Finset.mem_insert_of_mem hu0U) (Finset.mem_insert_of_mem hv0U)
      (by rw [Function.update_of_ne hu0_ne_y, Function.update_of_ne hv0_ne_y]; exact hfu0v0)
      hall'
    refine ⟨g, ?_, ?_⟩
    · have hunion : insert y T' ∪ U = T' ∪ insert y U := by
        ext z
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      rwa [hunion]
    · intro z hz
      have hzy : z ≠ y := fun h => hyU (h ▸ hz)
      rw [hg_eq z (Finset.mem_insert_of_mem hz), Function.update_of_ne hzy]

private lemma cycle_path_avoiding {n m : ℕ} (hm : 2 ≤ m) {D : Digraph n}
    (e : Fin m ↪ Fin n) (hcyc : IsCycle D e) {P : Fin n → Prop} {i₀ p₀ : Fin m}
    (hp₀ : next p₀ = i₀) (hP : ∀ j : Fin m, j ≠ i₀ → P (e j)) :
    Relation.ReflTransGen (fun a b => P a ∧ P b ∧ D a b) (e (next i₀)) (e p₀) := by
  have hm0 : 0 < m := by omega
  let step : ℕ → Fin m := fun k => ⟨(i₀.val + 1 + k) % m, Nat.mod_lt _ hm0⟩
  have hstep0 : step 0 = next i₀ := by
    apply Fin.ext
    simp [step, next]
  have hstep_ne : ∀ k : ℕ, k ≤ m - 2 → step k ≠ i₀ := by
    intro k hk heq
    have hv : (i₀.val + 1 + k) % m = i₀.val := congrArg Fin.val heq
    have hi := i₀.isLt
    by_cases hlt : i₀.val + 1 + k < m
    · rw [Nat.mod_eq_of_lt hlt] at hv
      omega
    · have hsub : (i₀.val + 1 + k) % m = i₀.val + 1 + k - m := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      omega
  have hstep_next : ∀ k : ℕ, next (step k) = step (k + 1) := by
    intro k
    apply Fin.ext
    simp only [next, step]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
  have hstep_end : step (m - 2) = p₀ := by
    apply Fin.ext
    have hnp := congrArg Fin.val hp₀
    simp only [next] at hnp
    have hp_lt := p₀.isLt
    have hi_lt := i₀.isLt
    simp only [step]
    by_cases hp1 : p₀.val + 1 < m
    · rw [Nat.mod_eq_of_lt hp1] at hnp
      have h1 : i₀.val + 1 + (m - 2) = p₀.val + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hp_lt]
    · have hpm : p₀.val + 1 = m := by omega
      rw [hpm, Nat.mod_self] at hnp
      have h1 : i₀.val + 1 + (m - 2) = p₀.val := by omega
      rw [h1, Nat.mod_eq_of_lt hp_lt]
  have hwalk : ∀ k : ℕ, k ≤ m - 2 →
      Relation.ReflTransGen (fun a b => P a ∧ P b ∧ D a b) (e (step 0)) (e (step k)) := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      refine Relation.ReflTransGen.tail (ih (by omega)) ?_
      refine ⟨hP (step k) (hstep_ne k (by omega)), hP (step (k + 1)) (hstep_ne (k + 1) hk), ?_⟩
      rw [← hstep_next k]
      exact hcyc (step k)
  rw [← hstep0, ← hstep_end]
  exact hwalk (m - 2) le_rfl

private lemma lt_sub_one_of_add_two_le {a b Δ : ℕ} (h1 : a + 2 ≤ b) (h2 : b ≤ Δ) : a < Δ - 1 := by
  omega

end OMA.P_arxiv_2507_10266_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2507_10266_R1_H2_R1.H1 := by
  classical
  open OMA.S_arxiv_2507_10266 OMA.R_arxiv_2507_10266_R1
    OMA.P_arxiv_2507_10266_R1_H2_R1_H1 in
  intro n Δ D hloop hΔ _ _ _ _ hdeg hbic_in hnc v₀ u₀ hinv0 houtv0 hu0v0 hv0u0 hsimpin φ hφ
  have hout : ∀ v, outDegree D v ≤ Δ := fun v => (hdeg v).2.1
  let Nv : Finset (Fin n) := Finset.univ.filter (fun x => D x v₀)
  have hNv_card : Nv.card = Δ - 1 := by
    rw [← inDegree_eq_card_filter D v₀, hinv0]
  have hu0_mem : u₀ ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu0v0⟩
  let S : Finset (Fin n) := Nv.erase u₀
  have hS_card : S.card = Δ - 2 := by
    have h1 : S.card + 1 = Nv.card := Finset.card_erase_add_one hu0_mem
    omega
  have hu0_ne_v0 : u₀ ≠ v₀ := fun h => hloop v₀ (h ▸ hu0v0)
  let U₀ : Finset (Fin n) := Finset.univ.filter (fun z => z ≠ v₀ ∧ ¬ D z v₀)
  have hφ_valid : ValidOn D U₀ φ := by
    intro m hm e hcyc hmem
    exact hφ m hm e hcyc fun i => (Finset.mem_filter.mp (hmem i)).2
  let In_u0_U0 : Finset (Fin n) := U₀.filter (fun y => D y u₀)
  have hIn_u0_disj : Disjoint In_u0_U0 S := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hy1).1).2.2
      (Finset.mem_filter.mp (Finset.mem_erase.mp hy2).2).2
  have hIn_u0_sub : In_u0_U0 ∪ S ⊆ Finset.univ.filter (fun y => D y u₀) := by
    intro y hy
    rw [Finset.mem_union] at hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
    rcases hy with hy1 | hyS
    · exact (Finset.mem_filter.mp hy1).2
    · have hy_er := Finset.mem_erase.mp hyS
      exact hbic_in v₀ hinv0 houtv0 y u₀ (Finset.mem_filter.mp hy_er.2).2 hu0v0 hy_er.1
  have hIn_u0_le : In_u0_U0.card ≤ Δ - 2 := by
    have h1 := Finset.card_le_card hIn_u0_sub
    rw [Finset.card_union_of_disjoint hIn_u0_disj, ← inDegree_eq_card_filter D u₀] at h1
    have h2 := hsimpin u₀ hu0v0 hv0u0
    omega
  have hImg0_lt : (In_u0_U0.image φ).card < Δ - 1 := by
    have h1 : (In_u0_U0.image φ).card ≤ In_u0_U0.card := Finset.card_image_le
    omega
  obtain ⟨c₀, hc₀⟩ := exists_color_not_in (In_u0_U0.image φ) hImg0_lt
  have hv0_not_U0 : v₀ ∉ U₀ := by simp [U₀]
  have hu0_not_v0U0 : u₀ ∉ insert v₀ U₀ := by simp [U₀, hu0_ne_v0, hu0v0]
  have hf_v0 : ValidOn D (insert v₀ U₀) (Function.update φ v₀ c₀) := by
    refine extend_in hφ_valid hv0_not_U0 ?_
    intro y hy hyv0
    exact False.elim ((Finset.mem_filter.mp hy).2.2 hyv0)
  let U₁ : Finset (Fin n) := insert u₀ (insert v₀ U₀)
  let f₁ : Fin n → Fin (Δ - 1) := Function.update (Function.update φ v₀ c₀) u₀ c₀
  have hf₁_valid : ValidOn D U₁ f₁ := by
    refine extend_in hf_v0 hu0_not_v0U0 ?_
    intro y hy hyu0
    rw [Finset.mem_insert] at hy
    rcases hy with rfl | hyU0
    · exact False.elim (hv0u0 hyu0)
    · have hyv0_ne : y ≠ v₀ := (Finset.mem_filter.mp hyU0).2.1
      rw [Function.update_of_ne hyv0_ne]
      intro heq
      exact hc₀ (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyU0, hyu0⟩, heq⟩)
  have hf₁_eq_φ : ∀ z ∈ U₀, f₁ z = φ z := by
    intro z hz
    have hzv0 : z ≠ v₀ := (Finset.mem_filter.mp hz).2.1
    have hzu0 : z ≠ u₀ := fun h => (Finset.mem_filter.mp hz).2.2 (h ▸ hu0v0)
    simp [f₁, Function.update_of_ne hzu0, Function.update_of_ne hzv0]
  have hf₁_u0 : f₁ u₀ = c₀ := by simp [f₁]
  have hf₁_v0 : f₁ v₀ = c₀ := by simp [f₁, hu0_ne_v0.symm]
  have hS_disj_U1 : Disjoint S U₁ := by
    rw [Finset.disjoint_left]
    intro x hxS hxU1
    have hx_er := Finset.mem_erase.mp hxS
    have hxv0 : D x v₀ := (Finset.mem_filter.mp hx_er.2).2
    simp only [U₁, U₀, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hxU1
    rcases hxU1 with rfl | rfl | ⟨_, hnxv0⟩
    · exact hx_er.1 rfl
    · exact hloop _ hxv0
    · exact hnxv0 hxv0
  have hS_at_most_one : ∀ x, D x v₀ → x ≠ u₀ →
      ∀ w₁ w₂, w₁ ≠ v₀ → ¬ D w₁ v₀ → D x w₁ → w₂ ≠ v₀ → ¬ D w₂ v₀ → D x w₂ → w₁ = w₂ := by
    intro x hxv0 hx_ne w₁ w₂ hw1v0 hw1n hxw1 hw2v0 hw2n hxw2
    by_contra hne
    let Xin : Finset (Fin n) := insert v₀ (Nv.erase x)
    have hXin_card : Xin.card = Δ - 1 := by
      have hv0_not : v₀ ∉ Nv.erase x := by
        intro h
        exact hloop v₀ (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
      rw [Finset.card_insert_of_notMem hv0_not]
      have h1 : (Nv.erase x).card + 1 = Nv.card := Finset.card_erase_add_one
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv0⟩)
      omega
    have hw1_not : w₁ ∉ Xin := by
      simp only [Xin, Nv, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and]
      push Not
      exact ⟨hw1v0, fun _ => hw1n⟩
    have hw2_not : w₂ ∉ insert w₁ Xin := by
      simp only [Xin, Nv, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and]
      push Not
      exact ⟨Ne.symm hne, hw2v0, fun _ => hw2n⟩
    have hsub : insert w₂ (insert w₁ Xin) ⊆ Finset.univ.filter (fun z => D x z) := by
      intro z hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
      simp only [Xin, Nv, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and] at hz
      rcases hz with rfl | rfl | rfl | ⟨hzx, hzv0⟩
      · exact hxw2
      · exact hxw1
      · exact hxv0
      · exact hbic_in v₀ hinv0 houtv0 x z hxv0 hzv0 hzx.symm
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hw2_not, Finset.card_insert_of_notMem hw1_not,
      ← outDegree_eq_card_filter D x] at h1
    have h2 := hout x
    omega
  have hpart12 : ∀ x, D x v₀ → x ≠ u₀ →
      ∃ w, w ≠ v₀ ∧ ¬ D w v₀ ∧ D x w ∧
        ∃ y, y ≠ v₀ ∧ ¬ D y v₀ ∧ D y x ∧
          Relation.ReflTransGen
            (fun a b => a ≠ v₀ ∧ ¬ D a v₀ ∧ b ≠ v₀ ∧ ¬ D b v₀ ∧ D a b ∧ φ a = φ b) w y := by
    intro x hxv0 hx_ne
    have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hx_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv0⟩⟩
    have hx_not_U1 : x ∉ U₁ := Finset.disjoint_left.mp hS_disj_U1 hxS
    have hSer_disj : Disjoint (S.erase x) U₁ :=
      Finset.disjoint_of_subset_left (Finset.erase_subset x S) hS_disj_U1
    have hSer_arcs : ∀ y ∈ S.erase x, D y u₀ ∧ D y v₀ ∧ D y x := by
      intro y hy
      have hy_ne_x : y ≠ x := (Finset.mem_erase.mp hy).1
      have hyS := (Finset.mem_erase.mp hy).2
      have hy_ne_u0 : y ≠ u₀ := (Finset.mem_erase.mp hyS).1
      have hyv0 : D y v₀ := (Finset.mem_filter.mp (Finset.mem_erase.mp hyS).2).2
      exact ⟨hbic_in v₀ hinv0 houtv0 y u₀ hyv0 hu0v0 hy_ne_u0, hyv0,
        hbic_in v₀ hinv0 houtv0 y x hyv0 hxv0 hy_ne_x⟩
    obtain ⟨g, hg_valid, hg_eq⟩ := greedy_extend_reserved hout hu0_ne_v0 (S.erase x) U₁ f₁
      hf₁_valid hSer_disj hx_not_U1 (Finset.notMem_erase x S)
      (Finset.mem_insert_self u₀ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self v₀ _))
      (by rw [hf₁_u0, hf₁_v0]) hSer_arcs
    have huniv_er : S.erase x ∪ U₁ = Finset.univ.erase x := by
      ext z
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true,
        U₁, U₀, S, Nv, Finset.mem_insert, Finset.mem_filter, true_and]
      constructor
      · rintro (⟨hzx, _, _⟩ | rfl | rfl | ⟨hzv0, hzn⟩)
        · exact hzx
        · exact hx_ne.symm
        · exact fun h => hloop _ (h ▸ hxv0)
        · exact fun h => hzn (h ▸ hxv0)
      · intro hzx
        by_cases hzu : z = u₀
        · right; left; exact hzu
        by_cases hzv : z = v₀
        · right; right; left; exact hzv
        by_cases hzd : D z v₀
        · left; exact ⟨hzx, hzu, hzd⟩
        · right; right; right; exact ⟨hzv, hzd⟩
    rw [huniv_er] at hg_valid
    let Xin : Finset (Fin n) := insert v₀ (Nv.erase x)
    have hXin_card : Xin.card = Δ - 1 := by
      have hv0_not : v₀ ∉ Nv.erase x := by
        intro h
        exact hloop v₀ (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
      rw [Finset.card_insert_of_notMem hv0_not]
      have h1 : (Nv.erase x).card + 1 = Nv.card := Finset.card_erase_add_one
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv0⟩)
      omega
    have hgu0 : g u₀ = c₀ := by
      rw [hg_eq u₀ (Finset.mem_insert_self u₀ _), hf₁_u0]
    have hgv0 : g v₀ = c₀ := by
      rw [hg_eq v₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self v₀ _)), hf₁_v0]
    have hu0_Xin : u₀ ∈ Xin := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx_ne.symm, hu0_mem⟩)
    have hv0_Xin : v₀ ∈ Xin := Finset.mem_insert_self v₀ _
    have hImgX := card_image_le_sub_one (A := Xin) (f := g) hu0_Xin hv0_Xin hu0_ne_v0 (by rw [hgu0, hgv0])
    have hImgX_lt : (Xin.image g).card < Δ - 1 := by omega
    obtain ⟨cx, hcx⟩ := exists_color_not_in (Xin.image g) hImgX_lt
    let g' := Function.update g x cx
    have hcyc_ex : ∃ m : ℕ, 2 ≤ m ∧ ∃ e : Fin m ↪ Fin n, IsCycle D e ∧ ∀ i j, g' (e i) = g' (e j) := by
      by_contra hno
      push Not at hno
      exact hnc ⟨g', hno⟩
    rcases hcyc_ex with ⟨m, hm, e, hcyc, hmono⟩
    have hhit_x : ∃ i₀ : Fin m, e i₀ = x := by
      by_contra hno
      push Not at hno
      have hmem : ∀ i, e i ∈ Finset.univ.erase x := fun i =>
        Finset.mem_erase.mpr ⟨hno i, Finset.mem_univ _⟩
      obtain ⟨i, j, hij⟩ := hg_valid m hm e hcyc hmem
      have heq := hmono i j
      dsimp only [g'] at heq
      rw [Function.update_of_ne (hno i), Function.update_of_ne (hno j)] at heq
      exact hij heq
    rcases hhit_x with ⟨i₀, hi₀⟩
    have hall_cx : ∀ j : Fin m, g' (e j) = cx := by
      intro j
      rw [hmono j i₀, hi₀]
      simp [g']
    have hall_U0 : ∀ j : Fin m, j ≠ i₀ → e j ∈ U₀ ∧ φ (e j) = cx := by
      intro j hj
      have hne_x : e j ≠ x := fun h => hj (e.injective (h.trans hi₀.symm))
      have hgj : g (e j) = cx := by
        have h1 := hall_cx j
        dsimp only [g'] at h1
        rwa [Function.update_of_ne hne_x] at h1
      have hnot_Xin : e j ∉ Xin := fun hmem => hcx (Finset.mem_image.mpr ⟨e j, hmem, hgj⟩)
      have hjU0 : e j ∈ U₀ := by
        simp only [U₀, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [Xin, Nv, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and] at hnot_Xin
        push Not at hnot_Xin
        exact ⟨hnot_Xin.1, hnot_Xin.2 hne_x⟩
      refine ⟨hjU0, ?_⟩
      have h1 := hg_eq (e j) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hjU0))
      rw [hf₁_eq_φ (e j) hjU0] at h1
      rw [← h1, hgj]
    have hnext_ne : next i₀ ≠ i₀ := next_ne_self hm i₀
    have hw_info := hall_U0 (next i₀) hnext_ne
    have hw_U0 := (Finset.mem_filter.mp hw_info.1).2
    have hxw : D x (e (next i₀)) := hi₀ ▸ hcyc i₀
    obtain ⟨p₀, hp₀⟩ := exists_next_eq i₀
    have hp_ne : p₀ ≠ i₀ := by
      intro h
      subst h
      exact next_ne_self hm p₀ hp₀
    have hy_info := hall_U0 p₀ hp_ne
    have hy_U0 := (Finset.mem_filter.mp hy_info.1).2
    have hyx : D (e p₀) x := by
      have h1 := hcyc p₀
      rwa [hp₀, hi₀] at h1
    have hpath0 := cycle_path_avoiding hm e hcyc hp₀
      (P := fun z => z ≠ v₀ ∧ ¬ D z v₀ ∧ φ z = cx)
      (fun j hj =>
        let info := hall_U0 j hj
        let hu := (Finset.mem_filter.mp info.1).2
        ⟨hu.1, hu.2, info.2⟩)
    have hpath : Relation.ReflTransGen
        (fun a b => a ≠ v₀ ∧ ¬ D a v₀ ∧ b ≠ v₀ ∧ ¬ D b v₀ ∧ D a b ∧ φ a = φ b)
        (e (next i₀)) (e p₀) :=
      Relation.ReflTransGen.mono (fun a b hab =>
        ⟨hab.1.1, hab.1.2.1, hab.2.1.1, hab.2.1.2.1, hab.2.2, hab.1.2.2.trans hab.2.1.2.2.symm⟩)
        (e (next i₀)) (e p₀) hpath0
    exact ⟨e (next i₀), hw_U0.1, hw_U0.2, hxw, e p₀, hy_U0.1, hy_U0.2, hyx, hpath⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hxv0 hx_ne
    obtain ⟨w, hw1, hw2, hxw, _⟩ := hpart12 x hxv0 hx_ne
    exact ⟨w, ⟨hw1, hw2, hxw⟩, fun w' ⟨hw1', hw2', hxw'⟩ =>
      hS_at_most_one x hxv0 hx_ne w' w hw1' hw2' hxw' hw1 hw2 hxw⟩
  · intro x w hxv0 hx_ne hw1 hw2 hxw
    obtain ⟨w', hw1', hw2', hxw', y, hy1, hy2, hyx, hpath⟩ := hpart12 x hxv0 hx_ne
    have hww' : w = w' := hS_at_most_one x hxv0 hx_ne w w' hw1 hw2 hxw hw1' hw2' hxw'
    subst hww'
    exact ⟨y, hy1, hy2, hyx, hpath⟩
  · intro x₁ x₂ w₁ w₂ hx1v0 hx1_ne hx2v0 hx2_ne hw1v0 hw1n hxw1 hw2v0 hw2n hxw2
    by_contra hcol_ne
    have hx1_ne_x2 : x₁ ≠ x₂ := by
      intro heq
      subst heq
      exact hcol_ne (congrArg φ (hS_at_most_one x₁ hx1v0 hx1_ne w₁ w₂ hw1v0 hw1n hxw1 hw2v0 hw2n hxw2))
    have hx1S : x₁ ∈ S := Finset.mem_erase.mpr ⟨hx1_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, hx1v0⟩⟩
    have hx2S : x₂ ∈ S := Finset.mem_erase.mpr ⟨hx2_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ x₂, hx2v0⟩⟩
    have hw2U0 : w₂ ∈ U₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ w₂, hw2v0, hw2n⟩
    have hw2_ne_u0 : w₂ ≠ u₀ := fun h => hw2n (h ▸ hu0v0)
    have hw2_ne_x2 : w₂ ≠ x₂ := fun h => hw2n (h ▸ hx2v0)
    have hw2_ne_x1 : w₂ ≠ x₁ := fun h => hw2n (h ▸ hx1v0)
    have hx2_ne_v0 : x₂ ≠ v₀ := fun h => hloop v₀ (h ▸ hx2v0)
    have hx1_ne_v0 : x₁ ≠ v₀ := fun h => hloop v₀ (h ▸ hx1v0)
    by_cases hcaseA : φ w₂ = c₀
    · have hx2_not_U1 : x₂ ∉ U₁ := Finset.disjoint_left.mp hS_disj_U1 hx2S
      have hSer_disj : Disjoint (S.erase x₂) U₁ :=
        Finset.disjoint_of_subset_left (Finset.erase_subset x₂ S) hS_disj_U1
      have hSer_arcs : ∀ y ∈ S.erase x₂, D y u₀ ∧ D y v₀ ∧ D y x₂ := by
        intro y hy
        have hy_ne_x2 : y ≠ x₂ := (Finset.mem_erase.mp hy).1
        have hyS := (Finset.mem_erase.mp hy).2
        have hy_ne_u0 : y ≠ u₀ := (Finset.mem_erase.mp hyS).1
        have hyv0 : D y v₀ := (Finset.mem_filter.mp (Finset.mem_erase.mp hyS).2).2
        exact ⟨hbic_in v₀ hinv0 houtv0 y u₀ hyv0 hu0v0 hy_ne_u0, hyv0,
          hbic_in v₀ hinv0 houtv0 y x₂ hyv0 hx2v0 hy_ne_x2⟩
      obtain ⟨g, hg_valid, hg_eq⟩ := greedy_extend_reserved hout hu0_ne_v0 (S.erase x₂) U₁ f₁
        hf₁_valid hSer_disj hx2_not_U1 (Finset.notMem_erase x₂ S)
        (Finset.mem_insert_self u₀ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self v₀ _))
        (by rw [hf₁_u0, hf₁_v0]) hSer_arcs
      have huniv_er : S.erase x₂ ∪ U₁ = Finset.univ.erase x₂ := by
        ext z
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true,
          U₁, U₀, S, Nv, Finset.mem_insert, Finset.mem_filter, true_and]
        constructor
        · rintro (⟨hzx, _, _⟩ | rfl | rfl | ⟨hzv0, hzn⟩)
          · exact hzx
          · exact hx2_ne.symm
          · exact hx2_ne_v0.symm
          · exact fun h => hzn (h ▸ hx2v0)
        · intro hzx
          by_cases hzu : z = u₀
          · right; left; exact hzu
          by_cases hzv : z = v₀
          · right; right; left; exact hzv
          by_cases hzd : D z v₀
          · left; exact ⟨hzx, hzu, hzd⟩
          · right; right; right; exact ⟨hzv, hzd⟩
      rw [huniv_er] at hg_valid
      let A : Finset (Fin n) := (Finset.univ.erase x₂).filter (fun z => D x₂ z)
      have hA_card : A.card ≤ Δ := by
        have h1 := Finset.card_le_card (show A ⊆ Finset.univ.filter (fun z => D x₂ z) from
          fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩)
        rw [← outDegree_eq_card_filter D x₂] at h1
        exact h1.trans (hout x₂)
      have hgu0 : g u₀ = c₀ := by rw [hg_eq u₀ (Finset.mem_insert_self u₀ _), hf₁_u0]
      have hgv0 : g v₀ = c₀ := by
        rw [hg_eq v₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self v₀ _)), hf₁_v0]
      have hgw2 : g w₂ = c₀ := by
        rw [hg_eq w₂ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw2U0)),
          hf₁_eq_φ w₂ hw2U0, hcaseA]
      have hImg := card_image_le_sub_two (A := A) (f := g)
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx2_ne.symm, Finset.mem_univ _⟩,
          hbic_in v₀ hinv0 houtv0 x₂ u₀ hx2v0 hu0v0 hx2_ne⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw2_ne_x2, Finset.mem_univ _⟩, hxw2⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx2_ne_v0.symm, Finset.mem_univ _⟩, hx2v0⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw2_ne_x2, Finset.mem_univ _⟩, hxw2⟩)
        hw2_ne_u0.symm hu0_ne_v0 hw2_ne_u0.symm hw2v0 hw2v0.symm
        (by rw [hgu0, hgw2]) (by rw [hgv0, hgw2])
      have hlt : (A.image g).card < Δ - 1 := lt_sub_one_of_add_two_le hImg hA_card
      obtain ⟨col, hcol⟩ := exists_color_not_in (A.image g) hlt
      have hg_all := extend_out hg_valid (Finset.notMem_erase x₂ Finset.univ)
        (fun y hy hxy heq => hcol (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩, heq⟩))
      rw [Finset.insert_erase (Finset.mem_univ x₂)] at hg_all
      exact hnc ⟨Function.update g x₂ col, fun m hm e hcyc =>
        hg_all m hm e hcyc (fun _ => Finset.mem_univ _)⟩
    · let c₂ := φ w₂
      have hx1_not_U1 : x₁ ∉ U₁ := Finset.disjoint_left.mp hS_disj_U1 hx1S
      have hc2_avoid : ∀ y ∈ U₁, D x₁ y → f₁ y ≠ c₂ := by
        intro y hy hx1y
        simp only [U₁, Finset.mem_insert] at hy
        rcases hy with rfl | rfl | hyU0
        · rw [hf₁_u0]; exact Ne.symm hcaseA
        · rw [hf₁_v0]; exact Ne.symm hcaseA
        · have hy_info := (Finset.mem_filter.mp hyU0).2
          have hyw1 : y = w₁ := hS_at_most_one x₁ hx1v0 hx1_ne y w₁ hy_info.1 hy_info.2 hx1y hw1v0 hw1n hxw1
          subst hyw1
          rw [hf₁_eq_φ y hyU0]
          exact hcol_ne
      let U₂ : Finset (Fin n) := insert x₁ U₁
      let f₂ : Fin n → Fin (Δ - 1) := Function.update f₁ x₁ c₂
      have hf₂_valid : ValidOn D U₂ f₂ := extend_out hf₁_valid hx1_not_U1 hc2_avoid
      have hx2_not_U2 : x₂ ∉ U₂ := by
        rw [Finset.mem_insert]
        push Not
        exact ⟨hx1_ne_x2.symm, Finset.disjoint_left.mp hS_disj_U1 hx2S⟩
      let T : Finset (Fin n) := (S.erase x₁).erase x₂
      have hT_disj : Disjoint T U₂ := by
        rw [Finset.disjoint_insert_right]
        refine ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl, ?_⟩
        exact Finset.disjoint_of_subset_left
          ((Finset.erase_subset x₂ _).trans (Finset.erase_subset x₁ S)) hS_disj_U1
      have hT_arcs : ∀ y ∈ T, D y u₀ ∧ D y v₀ ∧ D y x₂ := by
        intro y hy
        have hy_ne_x2 : y ≠ x₂ := (Finset.mem_erase.mp hy).1
        have hyS := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
        have hy_ne_u0 : y ≠ u₀ := (Finset.mem_erase.mp hyS).1
        have hyv0 : D y v₀ := (Finset.mem_filter.mp (Finset.mem_erase.mp hyS).2).2
        exact ⟨hbic_in v₀ hinv0 houtv0 y u₀ hyv0 hu0v0 hy_ne_u0, hyv0,
          hbic_in v₀ hinv0 houtv0 y x₂ hyv0 hx2v0 hy_ne_x2⟩
      have hf₂_u0 : f₂ u₀ = c₀ := by
        simp [f₂, Function.update_of_ne hx1_ne.symm, hf₁_u0]
      have hf₂_v0 : f₂ v₀ = c₀ := by
        simp [f₂, Function.update_of_ne hx1_ne_v0.symm, hf₁_v0]
      have hf₂_x1 : f₂ x₁ = c₂ := by simp [f₂]
      have hf₂_w2 : f₂ w₂ = c₂ := by
        dsimp only [f₂]
        rw [Function.update_of_ne hw2_ne_x1, hf₁_eq_φ w₂ hw2U0]
      obtain ⟨g, hg_valid, hg_eq⟩ := greedy_extend_reserved hout hu0_ne_v0 T U₂ f₂
        hf₂_valid hT_disj hx2_not_U2 (Finset.notMem_erase x₂ _)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self u₀ _))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self v₀ _)))
        (by rw [hf₂_u0, hf₂_v0]) hT_arcs
      have huniv_er : T ∪ U₂ = Finset.univ.erase x₂ := by
        ext z
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true,
          T, U₂, U₁, U₀, S, Nv, Finset.mem_insert, Finset.mem_filter, true_and]
        constructor
        · rintro (⟨hzx2, _, _, _⟩ | rfl | rfl | rfl | ⟨hzv0, hzn⟩)
          · exact hzx2
          · exact hx1_ne_x2
          · exact hx2_ne.symm
          · exact hx2_ne_v0.symm
          · exact fun h => hzn (h ▸ hx2v0)
        · intro hzx2
          by_cases hzx1 : z = x₁
          · right; left; exact hzx1
          by_cases hzu : z = u₀
          · right; right; left; exact hzu
          by_cases hzv : z = v₀
          · right; right; right; left; exact hzv
          by_cases hzd : D z v₀
          · left; exact ⟨hzx2, hzx1, hzu, hzd⟩
          · right; right; right; right; exact ⟨hzv, hzd⟩
      rw [huniv_er] at hg_valid
      let A : Finset (Fin n) := (Finset.univ.erase x₂).filter (fun z => D x₂ z)
      have hA_card : A.card ≤ Δ := by
        have h1 := Finset.card_le_card (show A ⊆ Finset.univ.filter (fun z => D x₂ z) from
          fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2⟩)
        rw [← outDegree_eq_card_filter D x₂] at h1
        exact h1.trans (hout x₂)
      have hgu0 : g u₀ = c₀ := by
        rw [hg_eq u₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self u₀ _)), hf₂_u0]
      have hgv0 : g v₀ = c₀ := by
        rw [hg_eq v₀ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self v₀ _))), hf₂_v0]
      have hgx1 : g x₁ = c₂ := by
        rw [hg_eq x₁ (Finset.mem_insert_self x₁ _), hf₂_x1]
      have hgw2 : g w₂ = c₂ := by
        rw [hg_eq w₂ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw2U0))),
          hf₂_w2]
      have hImg := card_image_le_sub_two (A := A) (f := g)
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx2_ne.symm, Finset.mem_univ _⟩,
          hbic_in v₀ hinv0 houtv0 x₂ u₀ hx2v0 hu0v0 hx2_ne⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx2_ne_v0.symm, Finset.mem_univ _⟩, hx2v0⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx1_ne_x2, Finset.mem_univ _⟩,
          hbic_in v₀ hinv0 houtv0 x₂ x₁ hx2v0 hx1v0 hx1_ne_x2.symm⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw2_ne_x2, Finset.mem_univ _⟩, hxw2⟩)
        hu0_ne_v0 hx1_ne.symm hw2_ne_u0.symm hx1_ne_v0.symm hw2_ne_x1.symm
        (by rw [hgu0, hgv0]) (by rw [hgx1, hgw2])
      have hlt : (A.image g).card < Δ - 1 := lt_sub_one_of_add_two_le hImg hA_card
      obtain ⟨col, hcol⟩ := exists_color_not_in (A.image g) hlt
      have hg_all := extend_out hg_valid (Finset.notMem_erase x₂ Finset.univ)
        (fun y hy hxy heq => hcol (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩, heq⟩))
      rw [Finset.insert_erase (Finset.mem_univ x₂)] at hg_all
      exact hnc ⟨Function.update g x₂ col, fun m hm e hcyc =>
        hg_all m hm e hcyc (fun _ => Finset.mem_univ _)⟩
