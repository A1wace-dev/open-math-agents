import OMAReductions.R_arxiv_2507_10266_R1
import Mathlib

-- Reduction arxiv-2507.10266.R1.H2.R1 of arxiv-2507.10266.R1.H2
-- Credit: @A1wace-dev

/-
Section 5 structural reduction (Claims 0.8 and 0.9 of arXiv:2507.10266) for
`arxiv-2507.10266.R1.H2`, valid for all `Delta >= 9`.

This file proves unconditionally Claim 0.9: in any non-(Delta-1)-dicolorable digraph `D`
satisfying the hypotheses of `arxiv-2507.10266.R1.H2` with discharged pivot `v_0` and simple
in-neighbor `u_0`, no external vertex `w` outside `X = N^-[v_0]` for which `D - (X union {w})`
is `(Delta-1)`-dicolorable can form digons with every vertex of `N^-(v_0) \ {u_0}`.
- Case 1 (no other simple in-neighbor of `v_0`) violates the forbidden `H_3 join K_{Delta-2}`.
- Case 2 (a second simple in-neighbor `u_1`) extends any `(Delta-1)`-dicoloring of
  `D - (X union {w})` by assigning one common color to `{v_0, u_1}` (via `d^-(u_1) <= 2*Delta-4`),
  one common color to `{u_0, w}` (non-digon by `K_Delta`-freeness, using `3 + 3 < Delta - 1`),
  and greedily coloring `N^-(v_0) \ {u_0, u_1}`.

Combined with `H1` (Claim 0.8, proved in `proofs/arxiv-2507.10266.R1.H2.R1.H1.lean`), this reduces
`arxiv-2507.10266.R1.H2` to `H2`, which receives both Claim 0.8 and Claim 0.9 as hypotheses.
-/

namespace OMA.R_arxiv_2507_10266_R1_H2_R1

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
    have hne_z : e (next i) ≠ z := by
      intro h
      exact hne (e.injective (h.trans hi.symm))
    have hnextU : e (next i) ∈ U := by
      have h1 := hmem (next i)
      rw [Finset.mem_insert] at h1
      exact h1.resolve_left hne_z
    have harc : D z (e (next i)) := hi ▸ hcyc i
    refine ⟨i, next i, ?_⟩
    rw [hi, Function.update_self, Function.update_of_ne hne_z]
    exact (hc (e (next i)) hnextU harc).symm
  · push Not at hhit
    have hU : ∀ i, e i ∈ U := by
      intro i
      have h1 := hmem i
      rw [Finset.mem_insert] at h1
      exact h1.resolve_left (hhit i)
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
    have hne_z : e p ≠ z := by
      intro h
      exact hne (e.injective (h.trans hi.symm))
    have hpU : e p ∈ U := by
      have h1 := hmem p
      rw [Finset.mem_insert] at h1
      exact h1.resolve_left hne_z
    have harc : D (e p) z := by
      have h1 := hcyc p
      rwa [hp, hi] at h1
    refine ⟨p, i, ?_⟩
    rw [hi, Function.update_self, Function.update_of_ne hne_z]
    exact hc (e p) hpU harc
  · push Not at hhit
    have hU : ∀ i, e i ∈ U := by
      intro i
      have h1 := hmem i
      rw [Finset.mem_insert] at h1
      exact h1.resolve_left (hhit i)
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

private lemma card_image_le_sub_two_clean {α β : Type*} [DecidableEq α] [DecidableEq β]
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

private lemma greedy_extend_two_pairs {n Δ : ℕ} {D : Digraph n}
    (hout : ∀ v, outDegree D v ≤ Δ)
    {a b c d : Fin n} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hcd : c ≠ d)
    (T : Finset (Fin n)) :
    ∀ (U : Finset (Fin n)) (f : Fin n → Fin (Δ - 1)),
      ValidOn D U f →
      Disjoint T U →
      a ∈ U → b ∈ U → c ∈ U → d ∈ U →
      f a = f b → f c = f d →
      (∀ x ∈ T, D x a ∧ D x b ∧ D x c ∧ D x d) →
      ∃ g : Fin n → Fin (Δ - 1), ValidOn D (T ∪ U) g := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro U f hf _ _ _ _ _ _ _ _
    exact ⟨f, by simpa using hf⟩
  | @insert x T' hxT ih =>
    intro U f hf hdisj haU hbU hcU hdU hfab hfcd hall
    have hxU : x ∉ U := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x T')
    have hdisj' : Disjoint T' U :=
      Finset.disjoint_of_subset_left (Finset.subset_insert x T') hdisj
    have hall' : ∀ y ∈ T', D y a ∧ D y b ∧ D y c ∧ D y d :=
      fun y hy => hall y (Finset.mem_insert_of_mem hy)
    have hxa : D x a ∧ D x b ∧ D x c ∧ D x d := hall x (Finset.mem_insert_self x T')
    let A : Finset (Fin n) := U.filter (fun y => D x y)
    have hA_sub : A ⊆ Finset.univ.filter (fun y => D x y) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2⟩
    have hA_card : A.card ≤ Δ := by
      have h1 := Finset.card_le_card hA_sub
      rw [← outDegree_eq_card_filter D x] at h1
      exact h1.trans (hout x)
    have hImg := card_image_le_sub_two_clean (A := A)
      (Finset.mem_filter.mpr ⟨haU, hxa.1⟩)
      (Finset.mem_filter.mpr ⟨hbU, hxa.2.1⟩)
      (Finset.mem_filter.mpr ⟨hcU, hxa.2.2.1⟩)
      (Finset.mem_filter.mpr ⟨hdU, hxa.2.2.2⟩)
      hab hac had hbc hcd hfab hfcd
    have hlt : (A.image f).card < Δ - 1 := by omega
    obtain ⟨col, hcol⟩ := exists_color_not_in (A.image f) hlt
    have hc_avoid : ∀ y ∈ U, D x y → f y ≠ col := by
      intro y hy hxy heq
      apply hcol
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩, heq⟩
    have hf1 : ValidOn D (insert x U) (Function.update f x col) := extend_out hf hxU hc_avoid
    have hdisj1 : Disjoint T' (insert x U) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨hxT, hdisj'⟩
    have hxa_ne : a ≠ x := fun h => hxU (h ▸ haU)
    have hxb_ne : b ≠ x := fun h => hxU (h ▸ hbU)
    have hxc_ne : c ≠ x := fun h => hxU (h ▸ hcU)
    have hxd_ne : d ≠ x := fun h => hxU (h ▸ hdU)
    obtain ⟨g, hg⟩ := ih (insert x U) (Function.update f x col) hf1 hdisj1
      (Finset.mem_insert_of_mem haU) (Finset.mem_insert_of_mem hbU)
      (Finset.mem_insert_of_mem hcU) (Finset.mem_insert_of_mem hdU)
      (by rw [Function.update_of_ne hxa_ne, Function.update_of_ne hxb_ne]; exact hfab)
      (by rw [Function.update_of_ne hxc_ne, Function.update_of_ne hxd_ne]; exact hfcd)
      hall'
    refine ⟨g, ?_⟩
    have hunion : insert x T' ∪ U = T' ∪ insert x U := by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rwa [hunion]

private lemma claim_0_9 {n Δ : ℕ} {D : Digraph n}
    (hloop : ∀ v, ¬ D v v) (hΔ : 9 ≤ Δ)
    (hno_bic : ∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e)
    (hno_join3 : ∀ (e : Fin (Δ - 2) ↪ Fin n) (t : Fin 3 ↪ Fin n),
      IsBiclique D e → ¬ ∀ i j, e i ≠ t j ∧ D (e i) (t j) ∧ D (t j) (e i))
    (hout : ∀ v, outDegree D v ≤ Δ)
    (hbic_in : ∀ v, inDegree D v = Δ - 1 → outDegree D v = Δ →
      ∀ x y, D x v → D y v → x ≠ y → D x y)
    (hnc : ¬ DiColorable D (Δ - 1))
    {v₀ u₀ : Fin n} (hinv0 : inDegree D v₀ = Δ - 1) (houtv0 : outDegree D v₀ = Δ)
    (hu0v0 : D u₀ v₀) (hv0u0 : ¬ D v₀ u₀)
    (hsimpin : ∀ u, D u v₀ → ¬ D v₀ u → inDegree D u ≤ 2 * Δ - 4)
    {w : Fin n} (hwv0 : w ≠ v₀) (hwnin : ¬ D w v₀)
    (hcol_out : ∃ φ : Fin n → Fin (Δ - 1), ∀ m, 2 ≤ m → ∀ e : Fin m ↪ Fin n, IsCycle D e →
      (∀ i, e i ≠ v₀ ∧ ¬ D (e i) v₀ ∧ e i ≠ w) → ∃ i j, φ (e i) ≠ φ (e j)) :
    ∃ x, D x v₀ ∧ x ≠ u₀ ∧ ¬ (D x w ∧ D w x) := by
  classical
  by_contra hall
  push Not at hall
  have hall_dig : ∀ x, D x v₀ → x ≠ u₀ → D x w ∧ D w x := hall
  let Nv : Finset (Fin n) := Finset.univ.filter (fun x => D x v₀)
  have hNv_card : Nv.card = Δ - 1 := by
    rw [← inDegree_eq_card_filter D v₀, hinv0]
  have hu0_mem : u₀ ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu0v0⟩
  let S : Finset (Fin n) := Nv.erase u₀
  have hS_card : S.card = Δ - 2 := by
    have h1 : S.card + 1 = Nv.card := Finset.card_erase_add_one hu0_mem
    omega
  have hu0_ne_v0 : u₀ ≠ v₀ := fun h => hloop v₀ (h ▸ hu0v0)
  have hw_ne_u0 : w ≠ u₀ := fun h => hwnin (h ▸ hu0v0)
  have heS_ex : ∃ eS : Fin (Δ - 2) ↪ Fin n, ∀ i, eS i ∈ S := by
    refine ⟨((Fin.castOrderIso hS_card.symm).toEquiv.trans S.equivFin.symm).toEmbedding.trans
      (Function.Embedding.subtype _), fun i => ?_⟩
    exact (S.equivFin.symm ((Fin.castOrderIso hS_card.symm).toEquiv i)).2
  rcases heS_ex with ⟨eS, heS_mem⟩
  have heS_bic : IsBiclique D eS := by
    intro i j hij
    have hi := Finset.mem_erase.mp (heS_mem i)
    have hj := Finset.mem_erase.mp (heS_mem j)
    exact hbic_in v₀ hinv0 houtv0 (eS i) (eS j)
      (Finset.mem_filter.mp hi.2).2 (Finset.mem_filter.mp hj.2).2
      (fun h => hij (eS.injective h))
  by_cases hcase1 : ∀ x ∈ S, D v₀ x
  · let t : Fin 3 ↪ Fin n :=
      ⟨fun j => match j with | ⟨0, _⟩ => u₀ | ⟨1, _⟩ => v₀ | ⟨2, _⟩ => w, by
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp only at hab
        · rfl
        · exact absurd hab hu0_ne_v0
        · exact absurd hab hw_ne_u0.symm
        · exact absurd hab hu0_ne_v0.symm
        · rfl
        · exact absurd hab hwv0.symm
        · exact absurd hab hw_ne_u0
        · exact absurd hab hwv0
        · rfl⟩
    apply hno_join3 eS t heS_bic
    intro i j
    have hi := Finset.mem_erase.mp (heS_mem i)
    have hi_in : D (eS i) v₀ := (Finset.mem_filter.mp hi.2).2
    have hi_neu : eS i ≠ u₀ := hi.1
    fin_cases j
    · change eS i ≠ u₀ ∧ D (eS i) u₀ ∧ D u₀ (eS i)
      refine ⟨hi_neu, hbic_in v₀ hinv0 houtv0 (eS i) u₀ hi_in hu0v0 hi_neu,
        hbic_in v₀ hinv0 houtv0 u₀ (eS i) hu0v0 hi_in hi_neu.symm⟩
    · change eS i ≠ v₀ ∧ D (eS i) v₀ ∧ D v₀ (eS i)
      refine ⟨fun h => hloop v₀ (h ▸ hi_in), hi_in, hcase1 (eS i) (heS_mem i)⟩
    · change eS i ≠ w ∧ D (eS i) w ∧ D w (eS i)
      have hdig := hall_dig (eS i) hi_in hi_neu
      exact ⟨fun h => hwnin (h ▸ hi_in), hdig.1, hdig.2⟩
  · push Not at hcase1
    obtain ⟨u₁, hu1S, hv0u1⟩ := hcase1
    have hu1_er := Finset.mem_erase.mp hu1S
    have hu1_ne_u0 : u₁ ≠ u₀ := hu1_er.1
    have hu1v0 : D u₁ v₀ := (Finset.mem_filter.mp hu1_er.2).2
    have hu1_ne_v0 : u₁ ≠ v₀ := fun h => hloop v₀ (h ▸ hu1v0)
    have hw_ne_u1 : w ≠ u₁ := fun h => hwnin (h ▸ hu1v0)
    have hnot_dig_u0w : ¬ (D u₀ w ∧ D w u₀) := by
      intro hdig
      apply not_digon_with_biclique D (by omega) hno_bic eS heS_bic hw_ne_u0.symm hdig.1 hdig.2
      · intro i
        have hi := Finset.mem_erase.mp (heS_mem i)
        have hi_in : D (eS i) v₀ := (Finset.mem_filter.mp hi.2).2
        exact ⟨hi.1, hbic_in v₀ hinv0 houtv0 (eS i) u₀ hi_in hu0v0 hi.1,
          hbic_in v₀ hinv0 houtv0 u₀ (eS i) hu0v0 hi_in hi.1.symm⟩
      · intro i
        have hi := Finset.mem_erase.mp (heS_mem i)
        have hi_in : D (eS i) v₀ := (Finset.mem_filter.mp hi.2).2
        have hdw := hall_dig (eS i) hi_in hi.1
        exact ⟨fun h => hwnin (h ▸ hi_in), hdw.1, hdw.2⟩
    rcases hcol_out with ⟨φ, hφ⟩
    let U₀ : Finset (Fin n) := Finset.univ.filter (fun z => z ≠ v₀ ∧ ¬ D z v₀ ∧ z ≠ w)
    have hφ_valid : ValidOn D U₀ φ := by
      intro m hm e hcyc hmem
      exact hφ m hm e hcyc fun i => (Finset.mem_filter.mp (hmem i)).2
    have hv0_not_U0 : v₀ ∉ U₀ := by simp [U₀]
    have hu1_not_U0 : u₁ ∉ insert v₀ U₀ := by
      simp [U₀, hu1_ne_v0, hu1v0]
    let In_u1_U0 : Finset (Fin n) := U₀.filter (fun y => D y u₁)
    let In_u1_X : Finset (Fin n) := insert w (Nv.erase u₁)
    have hIn_disj : Disjoint In_u1_U0 In_u1_X := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hyU := (Finset.mem_filter.mp (Finset.mem_filter.mp hy1).1).2
      rw [Finset.mem_insert, Finset.mem_erase] at hy2
      rcases hy2 with rfl | ⟨_, hyNv⟩
      · exact hyU.2.2 rfl
      · exact hyU.2.1 (Finset.mem_filter.mp hyNv).2
    have hIn_sub : In_u1_U0 ∪ In_u1_X ⊆ Finset.univ.filter (fun y => D y u₁) := by
      intro y hy
      rw [Finset.mem_union] at hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
      rcases hy with hy1 | hy2
      · exact (Finset.mem_filter.mp hy1).2
      · rw [Finset.mem_insert, Finset.mem_erase] at hy2
        rcases hy2 with rfl | ⟨hne, hyNv⟩
        · exact (hall_dig u₁ hu1v0 hu1_ne_u0).2
        · exact hbic_in v₀ hinv0 houtv0 y u₁ (Finset.mem_filter.mp hyNv).2 hu1v0 hne
    have hIn_X_card : In_u1_X.card = Δ - 1 := by
      have hw_not_er : w ∉ Nv.erase u₁ := by
        intro h
        exact hwnin (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
      rw [Finset.card_insert_of_notMem hw_not_er]
      have h1 : (Nv.erase u₁).card + 1 = Nv.card :=
        Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hu1v0⟩)
      omega
    have hIn_u1_le : In_u1_U0.card ≤ Δ - 3 := by
      have h1 := Finset.card_le_card hIn_sub
      rw [Finset.card_union_of_disjoint hIn_disj, ← inDegree_eq_card_filter D u₁] at h1
      have h2 := hsimpin u₁ hu1v0 hv0u1
      omega
    have hImg1_lt : (In_u1_U0.image φ).card < Δ - 1 := by
      have h1 : (In_u1_U0.image φ).card ≤ In_u1_U0.card := Finset.card_image_le
      omega
    obtain ⟨c₁, hc₁⟩ := exists_color_not_in (In_u1_U0.image φ) hImg1_lt
    have hf_v0 : ValidOn D (insert v₀ U₀) (Function.update φ v₀ c₁) := by
      refine extend_in hφ_valid hv0_not_U0 ?_
      intro y hy hyv0
      exact False.elim ((Finset.mem_filter.mp hy).2.2.1 hyv0)
    let f₁ := Function.update (Function.update φ v₀ c₁) u₁ c₁
    let U₁ : Finset (Fin n) := insert u₁ (insert v₀ U₀)
    have hf₁_valid : ValidOn D U₁ f₁ := by
      refine extend_in hf_v0 hu1_not_U0 ?_
      intro y hy hyu1
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hyU0
      · exact False.elim (hv0u1 hyu1)
      · have hyv0_ne : y ≠ v₀ := (Finset.mem_filter.mp hyU0).2.1
        rw [Function.update_of_ne hyv0_ne]
        intro heq
        exact hc₁ (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyU0, hyu1⟩, heq⟩)
    let T : Finset (Fin n) := S.erase u₁
    have hT_card : T.card = Δ - 3 := by
      have h1 : T.card + 1 = S.card := Finset.card_erase_add_one hu1S
      omega
    have hT_disj_U1 : Disjoint T U₁ := by
      rw [Finset.disjoint_left]
      intro x hxT hxU1
      have hxS := (Finset.mem_erase.mp hxT).2
      have hx_ne_u1 := (Finset.mem_erase.mp hxT).1
      have hxNv := (Finset.mem_erase.mp hxS).2
      have hxv0 : D x v₀ := (Finset.mem_filter.mp hxNv).2
      simp only [U₁, U₀, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hxU1
      rcases hxU1 with rfl | rfl | ⟨_, hnxv0, _⟩
      · exact hx_ne_u1 rfl
      · exact hloop _ hxv0
      · exact hnxv0 hxv0
    have hOut_u0_le : (U₁.filter (fun y => D u₀ y)).card ≤ 3 := by
      have hsub : (U₁.filter (fun y => D u₀ y)) ∪ T ⊆ Finset.univ.filter (fun y => D u₀ y) := by
        intro y hy
        rw [Finset.mem_union] at hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
        rcases hy with hy1 | hyT
        · exact (Finset.mem_filter.mp hy1).2
        · have hyS := (Finset.mem_erase.mp hyT).2
          have hy_er := Finset.mem_erase.mp hyS
          exact hbic_in v₀ hinv0 houtv0 u₀ y hu0v0 (Finset.mem_filter.mp hy_er.2).2 hy_er.1.symm
      have hdisj : Disjoint (U₁.filter (fun y => D u₀ y)) T :=
        Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hT_disj_U1.symm
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, ← outDegree_eq_card_filter D u₀] at h1
      have h2 := hout u₀
      omega
    have hOut_w_le : (U₁.filter (fun y => D w y)).card ≤ 3 := by
      have hsub : (U₁.filter (fun y => D w y)) ∪ T ⊆ Finset.univ.filter (fun y => D w y) := by
        intro y hy
        rw [Finset.mem_union] at hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
        rcases hy with hy1 | hyT
        · exact (Finset.mem_filter.mp hy1).2
        · have hyS := (Finset.mem_erase.mp hyT).2
          have hy_er := Finset.mem_erase.mp hyS
          exact (hall_dig y (Finset.mem_filter.mp hy_er.2).2 hy_er.1).2
      have hdisj : Disjoint (U₁.filter (fun y => D w y)) T :=
        Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hT_disj_U1.symm
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, ← outDegree_eq_card_filter D w] at h1
      have h2 := hout w
      omega
    let Bad2 : Finset (Fin (Δ - 1)) :=
      (U₁.filter (fun y => D u₀ y)).image f₁ ∪ (U₁.filter (fun y => D w y)).image f₁
    have hBad2_lt : Bad2.card < Δ - 1 := by
      have h1 : Bad2.card ≤
          ((U₁.filter (fun y => D u₀ y)).image f₁).card +
          ((U₁.filter (fun y => D w y)).image f₁).card := Finset.card_union_le _ _
      have h2 : ((U₁.filter (fun y => D u₀ y)).image f₁).card ≤
          (U₁.filter (fun y => D u₀ y)).card := Finset.card_image_le
      have h3 : ((U₁.filter (fun y => D w y)).image f₁).card ≤
          (U₁.filter (fun y => D w y)).card := Finset.card_image_le
      omega
    obtain ⟨c₂, hc₂⟩ := exists_color_not_in Bad2 hBad2_lt
    have hc2_u0 : ∀ y ∈ U₁, D u₀ y → f₁ y ≠ c₂ := by
      intro y hy hdy heq
      apply hc₂
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hdy⟩, heq⟩)
    have hc2_w : ∀ y ∈ U₁, D w y → f₁ y ≠ c₂ := by
      intro y hy hdy heq
      apply hc₂
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hdy⟩, heq⟩)
    have hu0_not_U1 : u₀ ∉ U₁ := by
      simp [U₁, U₀, hu1_ne_u0.symm, hu0_ne_v0, hu0v0]
    have hw_not_U1 : w ∉ U₁ := by
      simp [U₁, U₀, hw_ne_u1, hwv0]
    let U₂ : Finset (Fin n) := insert u₀ (insert w U₁)
    have hf2_exists : ∃ f₂ : Fin n → Fin (Δ - 1),
        ValidOn D U₂ f₂ ∧ f₂ u₁ = f₂ v₀ ∧ f₂ u₀ = f₂ w := by
      have hor : ¬ D u₀ w ∨ ¬ D w u₀ := by tauto
      rcases hor with hnu0w | hnwu0
      · have hfw : ValidOn D (insert w U₁) (Function.update f₁ w c₂) :=
          extend_out hf₁_valid hw_not_U1 hc2_w
        have hu0_not_wU1 : u₀ ∉ insert w U₁ := by
          simp [hw_ne_u0.symm, hu0_not_U1]
        have hfu0 : ValidOn D U₂ (Function.update (Function.update f₁ w c₂) u₀ c₂) := by
          refine extend_out hfw hu0_not_wU1 ?_
          intro y hy hu0y
          rw [Finset.mem_insert] at hy
          rcases hy with rfl | hyU1
          · exact False.elim (hnu0w hu0y)
          · have hyw : y ≠ w := fun h => hw_not_U1 (h ▸ hyU1)
            rw [Function.update_of_ne hyw]
            exact hc2_u0 y hyU1 hu0y
        refine ⟨Function.update (Function.update f₁ w c₂) u₀ c₂, hfu0, ?_, ?_⟩
        · rw [Function.update_of_ne hu1_ne_u0, Function.update_of_ne hw_ne_u1.symm,
            Function.update_of_ne hu0_ne_v0.symm, Function.update_of_ne hwv0.symm]
          simp [f₁, hu1_ne_v0.symm]
        · rw [Function.update_self, Function.update_of_ne hw_ne_u0, Function.update_self]
      · have hfu0 : ValidOn D (insert u₀ U₁) (Function.update f₁ u₀ c₂) :=
          extend_out hf₁_valid hu0_not_U1 hc2_u0
        have hw_not_u0U1 : w ∉ insert u₀ U₁ := by
          simp [hw_ne_u0, hw_not_U1]
        have hfw : ValidOn D (insert w (insert u₀ U₁))
            (Function.update (Function.update f₁ u₀ c₂) w c₂) := by
          refine extend_out hfu0 hw_not_u0U1 ?_
          intro y hy hwy
          rw [Finset.mem_insert] at hy
          rcases hy with rfl | hyU1
          · exact False.elim (hnwu0 hwy)
          · have hyu0 : y ≠ u₀ := fun h => hu0_not_U1 (h ▸ hyU1)
            rw [Function.update_of_ne hyu0]
            exact hc2_w y hyU1 hwy
        have hU2_eq : insert w (insert u₀ U₁) = U₂ := Finset.insert_comm w u₀ U₁
        refine ⟨Function.update (Function.update f₁ u₀ c₂) w c₂, hU2_eq ▸ hfw, ?_, ?_⟩
        · rw [Function.update_of_ne hw_ne_u1.symm, Function.update_of_ne hu1_ne_u0,
            Function.update_of_ne hwv0.symm, Function.update_of_ne hu0_ne_v0.symm]
          simp [f₁, hu1_ne_v0.symm]
        · rw [Function.update_of_ne hw_ne_u0.symm, Function.update_self, Function.update_self]
    rcases hf2_exists with ⟨f₂, hf₂_valid, hf2_1, hf2_2⟩
    have hT_disj_U2 : Disjoint T U₂ := by
      rw [Finset.disjoint_insert_right, Finset.disjoint_insert_right]
      refine ⟨?_, ?_, hT_disj_U1⟩
      · intro h
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      · intro h
        exact hwnin (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2).2
    have hT_arcs : ∀ x ∈ T, D x u₁ ∧ D x v₀ ∧ D x u₀ ∧ D x w := by
      intro x hxT
      have hx_ne_u1 : x ≠ u₁ := (Finset.mem_erase.mp hxT).1
      have hxS := (Finset.mem_erase.mp hxT).2
      have hx_ne_u0 : x ≠ u₀ := (Finset.mem_erase.mp hxS).1
      have hxv0 : D x v₀ := (Finset.mem_filter.mp (Finset.mem_erase.mp hxS).2).2
      exact ⟨hbic_in v₀ hinv0 houtv0 x u₁ hxv0 hu1v0 hx_ne_u1, hxv0,
        hbic_in v₀ hinv0 houtv0 x u₀ hxv0 hu0v0 hx_ne_u0, (hall_dig x hxv0 hx_ne_u0).1⟩
    obtain ⟨g, hg⟩ := greedy_extend_two_pairs hout hu1_ne_v0 hu1_ne_u0 hw_ne_u1.symm
      hu0_ne_v0.symm hw_ne_u0.symm T U₂ f₂ hf₂_valid hT_disj_U2
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self u₁ _)))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_self v₀ _))))
      (Finset.mem_insert_self u₀ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self w _))
      hf2_1 hf2_2 hT_arcs
    have huniv : T ∪ U₂ = Finset.univ := by
      ext z
      simp only [Finset.mem_univ, iff_true, Finset.mem_union, U₂, U₁, U₀, T, S, Nv,
        Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, true_and]
      by_cases hz1 : z = u₁
      · right; right; right; left; exact hz1
      by_cases hzv : z = v₀
      · right; right; right; right; left; exact hzv
      by_cases hzu : z = u₀
      · right; left; exact hzu
      by_cases hzw : z = w
      · right; right; left; exact hzw
      by_cases hzd : D z v₀
      · left; exact ⟨hz1, hzu, hzd⟩
      · right; right; right; right; right; exact ⟨hzv, hzd, hzw⟩
    apply hnc
    refine ⟨g, fun m hm e hcyc => hg m hm e hcyc (fun i => by rw [huniv]; exact Finset.mem_univ _)⟩

/-- Claim 0.8 of arXiv:2507.10266 Section 5: unique external out-neighbor, monochromatic path
rigidity, and equal external color on `N^-(v_0) \ {u_0}` for any `(Delta-1)`-dicoloring of
`D - N^-[v_0]`. -/
def H1 : Prop :=
  ∀ (n Δ : ℕ) (D : Digraph n),
    (∀ v, ¬ D v v) → 9 ≤ Δ → Δ + 1 ≤ n →
    (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
    (∀ (e : Fin (Δ - 2) ↪ Fin n) (t : Fin 3 ↪ Fin n),
      IsBiclique D e → ¬ ∀ i j, e i ≠ t j ∧ D (e i) (t j) ∧ D (t j) (e i)) →
    (∀ u w, Relation.ReflTransGen D u w) →
    (∀ v, Δ - 1 ≤ outDegree D v ∧ outDegree D v ≤ Δ ∧ Δ - 1 ≤ inDegree D v) →
    (∀ v, inDegree D v = Δ - 1 → outDegree D v = Δ →
      ∀ x y, D x v → D y v → x ≠ y → D x y) →
    ¬ DiColorable D (Δ - 1) →
    ∀ v₀ u₀, inDegree D v₀ = Δ - 1 → outDegree D v₀ = Δ →
      D u₀ v₀ → ¬ D v₀ u₀ →
      (∀ u, D u v₀ → ¬ D v₀ u → inDegree D u ≤ 2 * Δ - 4) →
      ∀ φ : Fin n → Fin (Δ - 1),
        (∀ m, 2 ≤ m → ∀ e : Fin m ↪ Fin n, IsCycle D e →
          (∀ i, e i ≠ v₀ ∧ ¬ D (e i) v₀) → ∃ i j, φ (e i) ≠ φ (e j)) →
        (∀ x, D x v₀ → x ≠ u₀ →
          ∃! w, w ≠ v₀ ∧ ¬ D w v₀ ∧ D x w) ∧
        (∀ x w, D x v₀ → x ≠ u₀ → w ≠ v₀ → ¬ D w v₀ → D x w →
          ∃ y, y ≠ v₀ ∧ ¬ D y v₀ ∧ D y x ∧
            Relation.ReflTransGen
              (fun a b => a ≠ v₀ ∧ ¬ D a v₀ ∧ b ≠ v₀ ∧ ¬ D b v₀ ∧ D a b ∧ φ a = φ b) w y) ∧
        (∀ x₁ x₂ w₁ w₂, D x₁ v₀ → x₁ ≠ u₀ → D x₂ v₀ → x₂ ≠ u₀ →
          w₁ ≠ v₀ → ¬ D w₁ v₀ → D x₁ w₁ → w₂ ≠ v₀ → ¬ D w₂ v₀ → D x₂ w₂ →
          φ w₁ = φ w₂)

/-- Remaining Section 5 core with both Claim 0.8 and Claim 0.9 attached to the pivot `(v_0, u_0)`. -/
def H2 : Prop :=
  ∀ (n Δ : ℕ) (D : Digraph n),
    (∀ v, ¬ D v v) → 9 ≤ Δ → Δ + 1 ≤ n →
    (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
    (∀ (e : Fin (Δ - 2) ↪ Fin n) (t : Fin 3 ↪ Fin n),
      IsBiclique D e → ¬ ∀ i j, e i ≠ t j ∧ D (e i) (t j) ∧ D (t j) (e i)) →
    (∀ u w, Relation.ReflTransGen D u w) →
    (∀ v, Δ - 1 ≤ outDegree D v ∧ outDegree D v ≤ Δ ∧ Δ - 1 ≤ inDegree D v) →
    (∀ v, inDegree D v = Δ - 1 → outDegree D v = Δ →
      ∀ x y, D x v → D y v → x ≠ y → D x y) →
    (∃ v₀ u₀, inDegree D v₀ = Δ - 1 ∧ outDegree D v₀ = Δ ∧
      D u₀ v₀ ∧ ¬ D v₀ u₀ ∧
      (∀ u, D u v₀ → ¬ D v₀ u → inDegree D u ≤ 2 * Δ - 4) ∧
      (∀ φ : Fin n → Fin (Δ - 1),
        (∀ m, 2 ≤ m → ∀ e : Fin m ↪ Fin n, IsCycle D e →
          (∀ i, e i ≠ v₀ ∧ ¬ D (e i) v₀) → ∃ i j, φ (e i) ≠ φ (e j)) →
        (∀ x, D x v₀ → x ≠ u₀ → ∃! w, w ≠ v₀ ∧ ¬ D w v₀ ∧ D x w) ∧
        (∀ x w, D x v₀ → x ≠ u₀ → w ≠ v₀ → ¬ D w v₀ → D x w →
          ∃ y, y ≠ v₀ ∧ ¬ D y v₀ ∧ D y x ∧
            Relation.ReflTransGen
              (fun a b => a ≠ v₀ ∧ ¬ D a v₀ ∧ b ≠ v₀ ∧ ¬ D b v₀ ∧ D a b ∧ φ a = φ b) w y) ∧
        (∀ x₁ x₂ w₁ w₂, D x₁ v₀ → x₁ ≠ u₀ → D x₂ v₀ → x₂ ≠ u₀ →
          w₁ ≠ v₀ → ¬ D w₁ v₀ → D x₁ w₁ → w₂ ≠ v₀ → ¬ D w₂ v₀ → D x₂ w₂ →
          φ w₁ = φ w₂)) ∧
      (∀ w, w ≠ v₀ → ¬ D w v₀ →
        (∃ φ : Fin n → Fin (Δ - 1), ∀ m, 2 ≤ m → ∀ e : Fin m ↪ Fin n, IsCycle D e →
          (∀ i, e i ≠ v₀ ∧ ¬ D (e i) v₀ ∧ e i ≠ w) → ∃ i j, φ (e i) ≠ φ (e j)) →
        ∃ x, D x v₀ ∧ x ≠ u₀ ∧ ¬ (D x w ∧ D w x))) →
    DiColorable D (Δ - 1)

/-- Main reduction: `H1` (Claim 0.8), `claim_0_9` (Claim 0.9), and `H2` imply
`OMA.R_arxiv_2507_10266_R1.H2`. -/
theorem main : H1 → H2 → OMA.R_arxiv_2507_10266_R1.H2 := by
  intro h1 h2 n Δ D hloop hΔ hn hno_bic hno_join3 hsc hdeg hbic_in hpivot
  by_contra hnc
  rcases hpivot with ⟨v₀, hinv0, houtv0, ⟨u₀, hu0v0, hv0u0⟩, hsimpin⟩
  apply hnc
  refine h2 n Δ D hloop hΔ hn hno_bic hno_join3 hsc hdeg hbic_in
    ⟨v₀, u₀, hinv0, houtv0, hu0v0, hv0u0, hsimpin, ?_, ?_⟩
  · exact h1 n Δ D hloop hΔ hn hno_bic hno_join3 hsc hdeg hbic_in hnc v₀ u₀
      hinv0 houtv0 hu0v0 hv0u0 hsimpin
  · intro w hwv0 hwnin hcol_out
    exact claim_0_9 hloop hΔ hno_bic hno_join3 (fun v => (hdeg v).2.1) hbic_in hnc
      hinv0 houtv0 hu0v0 hv0u0 hsimpin hwv0 hwnin hcol_out

end OMA.R_arxiv_2507_10266_R1_H2_R1
