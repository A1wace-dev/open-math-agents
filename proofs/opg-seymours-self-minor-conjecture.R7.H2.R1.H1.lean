import OMAReductions.R_opg_seymours_self_minor_conjecture_R7_H2_R1
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Basic

/-!
# Proof of `opg-seymours-self-minor-conjecture.R7.H2.R1.H1`

Proves that every countably infinite simple graph `G` satisfying any of the three structural
conditions in `R7.H2.R1.H1` is a proper minor of itself:
1. `proper_of_infiniteCompleteMinor`: any `K_{aleph_0}` minor embeds `G` properly by mapping
   each vertex `v` to branch set `C (e v + 1)`, omitting `C 0`.
2. `ramsey_infinite_clique_or_indep`: Infinite Ramsey's theorem shows every infinite graph has
   either an infinite clique or an infinite independent set; thus no infinite independent set
   implies an infinite clique, hence a `K_{aleph_0}` minor, hence a proper self-minor.
3. `proper_of_finiteModulatorBoundedComponents`: if `S` is finite and every connected component
   of `G - S` has size at most `B`, encoding each component's internal adjacency and
   `S`-attachment profile in a finite type yields infinitely many pairwise `S`-isomorphic
   components `C_0, C_1, ...`; shifting `C_k -> C_{k+1}` while fixing everything else gives a
   non-surjective injective graph endomorphism, hence a proper singleton-branch self-minor.
-/

namespace OMA.P_opg_seymours_self_minor_conjecture_R7_H2_R1_H1

open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

private theorem connected_induce_singleton {V : Type} (G : SimpleGraph V) (x : V) :
    (G.induce ({x} : Set V)).Connected := by
  refine (connected_iff_exists_forall_reachable (G := G.induce ({x} : Set V))).mpr ?_
  refine ⟨⟨x, Set.mem_singleton x⟩, fun y => ?_⟩
  have hy : y = ⟨x, Set.mem_singleton x⟩ := Subtype.ext (Set.mem_singleton_iff.mp y.property)
  rw [hy]

/-- A non-surjective injective graph endomorphism yields a proper self-minor model. -/
private theorem proper_of_nonSurj_inj_hom {V : Type} (G : SimpleGraph V)
    (f : V → V) (hinj : Function.Injective f)
    (hadj : ∀ u v, G.Adj u v → G.Adj (f u) (f v))
    (w : V) (hw : ∀ v, f v ≠ w) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  refine ⟨fun v => {f v}, ⟨?_, ?_, ?_⟩, Or.inl ⟨w, fun v hv => hw v (Set.mem_singleton_iff.mp hv).symm⟩⟩
  · intro v
    exact connected_induce_singleton G (f v)
  · intro u v huv
    rw [Set.disjoint_singleton]
    exact fun h => huv (hinj h)
  · intro u v huv
    exact ⟨f u, Set.mem_singleton _, f v, Set.mem_singleton _, hadj u v huv⟩

/-- Part 1: Every countably infinite graph with a `K_{aleph_0}` minor is a proper self-minor. -/
private theorem proper_of_infiniteCompleteMinor {V : Type} [Countable V]
    (G : SimpleGraph V) (C : ℕ → Set V)
    (hconn : ∀ n, (G.induce (C n)).Connected)
    (hdisj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hadj : ∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨e, he⟩ := exists_injective_nat V
  let B : V → Set V := fun v => C (e v + 1)
  obtain ⟨⟨w, hw⟩⟩ := (hconn 0).nonempty
  refine ⟨B, ⟨?_, ?_, ?_⟩, Or.inl ⟨w, ?_⟩⟩
  · intro v
    exact hconn (e v + 1)
  · intro u v huv
    exact hdisj (fun h => huv (he (Nat.succ.inj h)))
  · intro u v huv
    exact hadj (e u + 1) (e v + 1) (fun h => G.ne_of_adj huv (he (Nat.succ.inj h)))
  · intro v hv
    exact Set.disjoint_left.mp (hdisj (Nat.zero_ne_add_one (e v))) hw hv

/-- One step of the Infinite Ramsey construction: given an infinite set `A`, pick `v ∈ A`,
an infinite subset `S ⊆ A` with `v ∉ S`, and a boolean `c` recording uniform adjacency
between `v` and `S`. -/
private lemma ramsey_step {V : Type} (G : SimpleGraph V) (A : Set V) (hA : A.Infinite) :
    ∃ (v : V) (S : Set V) (c : Bool),
      v ∈ A ∧ S ⊆ A ∧ v ∉ S ∧ S.Infinite ∧
      (∀ w ∈ S, (c = true → G.Adj v w) ∧ (c = false → ¬ G.Adj v w)) := by
  obtain ⟨v, hv⟩ := hA.nonempty
  let A1 : Set V := {w ∈ A | w ≠ v ∧ G.Adj v w}
  let A0 : Set V := {w ∈ A | w ≠ v ∧ ¬ G.Adj v w}
  have hdiff : (A \ {v}).Infinite := hA.sdiff (Set.finite_singleton v)
  have hsub : A \ {v} ⊆ A1 ∪ A0 := by
    intro w hw
    by_cases hadj : G.Adj v w
    · exact Or.inl ⟨hw.1, hw.2, hadj⟩
    · exact Or.inr ⟨hw.1, hw.2, hadj⟩
  have hor : A1.Infinite ∨ A0.Infinite := by
    by_contra h
    push Not at h
    exact hdiff ((h.1.union h.2).subset hsub)
  rcases hor with h1 | h0
  · refine ⟨v, A1, true, hv, fun w hw => hw.1, fun hv1 => hv1.2.1 rfl, h1, ?_⟩
    intro w hw
    exact ⟨fun _ => hw.2.2, fun hf => Bool.noConfusion hf⟩
  · refine ⟨v, A0, false, hv, fun w hw => hw.1, fun hv0 => hv0.2.1 rfl, h0, ?_⟩
    intro w hw
    exact ⟨fun ht => Bool.noConfusion ht, fun _ => hw.2.2⟩

/-- State carried along the recursive Infinite Ramsey sequence. -/
private structure RamseyState {V : Type} (G : SimpleGraph V) where
  v : V
  S : Set V
  c : Bool
  hv : v ∉ S
  hS : S.Infinite
  hrel : ∀ w ∈ S, (c = true → G.Adj v w) ∧ (c = false → ¬ G.Adj v w)

private noncomputable def ramseyNext {V : Type} (G : SimpleGraph V)
    (A : Set V) (hA : A.Infinite) : RamseyState G :=
  let h := ramsey_step G A hA
  { v := Classical.choose h
    S := Classical.choose (Classical.choose_spec h)
    c := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    hv := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.1
    hS := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.2.1
    hrel := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.2.2 }

private lemma ramseyNext_v_mem {V : Type} (G : SimpleGraph V)
    (A : Set V) (hA : A.Infinite) : (ramseyNext G A hA).v ∈ A := by
  unfold ramseyNext
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ramsey_step G A hA)))).1

private lemma ramseyNext_S_subset {V : Type} (G : SimpleGraph V)
    (A : Set V) (hA : A.Infinite) : (ramseyNext G A hA).S ⊆ A := by
  unfold ramseyNext
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ramsey_step G A hA)))).2.1

private noncomputable def ramseySeq {V : Type} [Infinite V] (G : SimpleGraph V) :
    ℕ → RamseyState G
  | 0 => ramseyNext G Set.univ Set.infinite_univ
  | n + 1 => ramseyNext G (ramseySeq G n).S (ramseySeq G n).hS

private lemma ramseySeq_S_subset {V : Type} [Infinite V] (G : SimpleGraph V) :
    ∀ m k, (ramseySeq G (m + k)).S ⊆ (ramseySeq G m).S := by
  intro m k
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
    intro x hx
    exact ih (ramseyNext_S_subset G (ramseySeq G (m + k)).S (ramseySeq G (m + k)).hS hx)

private lemma ramseySeq_v_mem_S {V : Type} [Infinite V] (G : SimpleGraph V)
    {m n : ℕ} (hmn : m < n) : (ramseySeq G n).v ∈ (ramseySeq G m).S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have hv : (ramseySeq G (m + k + 1)).v ∈ (ramseySeq G (m + k)).S :=
    ramseyNext_v_mem G (ramseySeq G (m + k)).S (ramseySeq G (m + k)).hS
  have hsub := ramseySeq_S_subset G m k
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hsub hv

/-- Part 2: Infinite Ramsey's theorem for simple graphs. -/
private theorem ramsey_infinite_clique_or_indep {V : Type} [Infinite V] (G : SimpleGraph V) :
    (∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i ≠ j → G.Adj (f i) (f j)) ∨
    (∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i ≠ j → ¬ G.Adj (f i) (f j)) := by
  let P1 : Set ℕ := {n | (ramseySeq G n).c = true}
  let P0 : Set ℕ := {n | (ramseySeq G n).c = false}
  have huniv : (Set.univ : Set ℕ) ⊆ P1 ∪ P0 := by
    intro n _
    cases hc : (ramseySeq G n).c
    · exact Or.inr hc
    · exact Or.inl hc
  have hor : P1.Infinite ∨ P0.Infinite := by
    by_contra h
    push Not at h
    exact Set.infinite_univ ((h.1.union h.2).subset huniv)
  rcases hor with h1 | h0
  · left
    let idx : ℕ → ℕ := Nat.nth (fun n => (ramseySeq G n).c = true)
    have hmono : StrictMono idx := Nat.nth_strictMono h1
    have hmem : ∀ k, (ramseySeq G (idx k)).c = true := fun k => Nat.nth_mem_of_infinite h1 k
    let f : ℕ → V := fun k => (ramseySeq G (idx k)).v
    have hadj : ∀ i j, i ≠ j → G.Adj (f i) (f j) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hmemS := ramseySeq_v_mem_S G (hmono hlt)
        exact ((ramseySeq G (idx i)).hrel _ hmemS).1 (hmem i)
      · have hmemS := ramseySeq_v_mem_S G (hmono hgt)
        exact (((ramseySeq G (idx j)).hrel _ hmemS).1 (hmem j)).symm
    refine ⟨f, ?_, hadj⟩
    intro i j hij
    by_contra hne
    exact G.ne_of_adj (hadj i j hne) hij
  · right
    let idx : ℕ → ℕ := Nat.nth (fun n => (ramseySeq G n).c = false)
    have hmono : StrictMono idx := Nat.nth_strictMono h0
    have hmem : ∀ k, (ramseySeq G (idx k)).c = false := fun k => Nat.nth_mem_of_infinite h0 k
    let f : ℕ → V := fun k => (ramseySeq G (idx k)).v
    have hne_v : ∀ i j, i ≠ j → f i ≠ f j := by
      intro i j hij heq
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hmemS : f j ∈ (ramseySeq G (idx i)).S := ramseySeq_v_mem_S G (hmono hlt)
        rw [← heq] at hmemS
        exact (ramseySeq G (idx i)).hv hmemS
      · have hmemS : f i ∈ (ramseySeq G (idx j)).S := ramseySeq_v_mem_S G (hmono hgt)
        rw [heq] at hmemS
        exact (ramseySeq G (idx j)).hv hmemS
    have hnonadj : ∀ i j, i ≠ j → ¬ G.Adj (f i) (f j) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hmemS := ramseySeq_v_mem_S G (hmono hlt)
        exact ((ramseySeq G (idx i)).hrel _ hmemS).2 (hmem i)
      · have hmemS := ramseySeq_v_mem_S G (hmono hgt)
        intro hadj
        exact ((ramseySeq G (idx j)).hrel _ hmemS).2 (hmem j) hadj.symm
    refine ⟨f, ?_, hnonadj⟩
    intro i j hij
    by_contra hne
    exact hne_v i j hne hij

private theorem proper_of_noInfiniteIndepSet {V : Type} [Countable V] [Infinite V]
    (G : SimpleGraph V)
    (hno : ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i ≠ j → ¬ G.Adj (f i) (f j)) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  have hclique : ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i ≠ j → G.Adj (f i) (f j) :=
    (ramsey_infinite_clique_or_indep G).resolve_right hno
  obtain ⟨f, hfinj, hfadj⟩ := hclique
  apply proper_of_infiniteCompleteMinor G (fun n => {f n})
  · intro n
    exact connected_induce_singleton G (f n)
  · intro i j hij
    rw [Set.disjoint_singleton]
    exact fun h => hij (hfinj h)
  · intro i j hij
    exact ⟨f i, Set.mem_singleton _, f j, Set.mem_singleton _, hfadj i j hij⟩

/-- Part 3: Finite modulator `S` leaving components of uniformly bounded size `≤ B`. -/
private theorem proper_of_finiteModulatorBoundedComponents {V : Type} [Infinite V]
    (G : SimpleGraph V) (S : Finset V) (B : ℕ)
    (hB : ∀ c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent,
      ∃ T : Finset V, T.card ≤ B ∧
        ∀ x : {v : V // v ∈ (S : Set V)ᶜ}, x ∈ c.supp → x.val ∈ T) :
    ∃ M : V → Set V, IsSelfMinorModel G M ∧ IsProperModel G M := by
  classical
  let H := G.induce ((S : Set V)ᶜ)
  -- Finite vertex set of each connected component c of G - S
  let Vc : H.ConnectedComponent → Finset V := fun c =>
    (Classical.choose (hB c)).filter
      (fun v => ∃ h : v ∈ (S : Set V)ᶜ, (⟨v, h⟩ : {v : V // v ∈ (S : Set V)ᶜ}) ∈ c.supp)
  have hVc_mem : ∀ (c : H.ConnectedComponent) (v : V),
      v ∈ Vc c ↔ ∃ h : v ∈ (S : Set V)ᶜ, (⟨v, h⟩ : {v : V // v ∈ (S : Set V)ᶜ}) ∈ c.supp := by
    intro c v
    constructor
    · intro hv
      exact (Finset.mem_filter.mp hv).2
    · rintro ⟨hvS, hvc⟩
      refine Finset.mem_filter.mpr ⟨?_, hvS, hvc⟩
      exact (Classical.choose_spec (hB c)).2 ⟨v, hvS⟩ hvc
  have hVc_card : ∀ c : H.ConnectedComponent, (Vc c).card ≤ B := by
    intro c
    exact le_trans (Finset.card_filter_le _ _) (Classical.choose_spec (hB c)).1
  have hVc_nonempty : ∀ c : H.ConnectedComponent, (Vc c).Nonempty := by
    intro c
    obtain ⟨x, hx⟩ := c.nonempty_supp
    exact ⟨x.val, (hVc_mem c x.val).mpr ⟨x.property, hx⟩⟩
  have hVc_disjoint : ∀ c1 c2 : H.ConnectedComponent, c1 ≠ c2 → Disjoint (Vc c1) (Vc c2) := by
    intro c1 c2 hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨h1, hc1⟩ := (hVc_mem c1 v).mp hv1
    obtain ⟨h2, hc2⟩ := (hVc_mem c2 v).mp hv2
    have heq1 : H.connectedComponentMk ⟨v, h1⟩ = c1 := by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hc1
    have heq2 : H.connectedComponentMk ⟨v, h1⟩ = c2 := by simpa [SimpleGraph.ConnectedComponent.mem_supp_iff] using hc2
    exact hne (heq1.symm.trans heq2)
  have hVc_not_in_S : ∀ (c : H.ConnectedComponent) (v : V), v ∈ Vc c → v ∉ S := by
    intro c v hv
    obtain ⟨hvS, _⟩ := (hVc_mem c v).mp hv
    exact hvS
  have hVc_adj_closed : ∀ (c : H.ConnectedComponent) (u v : V),
      u ∈ Vc c → G.Adj u v → v ∈ S ∨ v ∈ Vc c := by
    intro c u v hu huv
    by_cases hvS : v ∈ S
    · exact Or.inl hvS
    · right
      obtain ⟨huS, huc⟩ := (hVc_mem c u).mp hu
      have hvS' : v ∈ (S : Set V)ᶜ := hvS
      have hHadj : H.Adj ⟨u, huS⟩ ⟨v, hvS'⟩ := huv
      have hreach : H.Reachable ⟨u, huS⟩ ⟨v, hvS'⟩ := hHadj.reachable
      have hmk : H.connectedComponentMk ⟨u, huS⟩ = H.connectedComponentMk ⟨v, hvS'⟩ :=
        SimpleGraph.ConnectedComponent.eq.mpr hreach
      have huc' : H.connectedComponentMk ⟨u, huS⟩ = c :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff c ⟨u, huS⟩).mp huc
      exact (hVc_mem c v).mpr ⟨hvS',
        (SimpleGraph.ConnectedComponent.mem_supp_iff c ⟨v, hvS'⟩).mpr (hmk.symm.trans huc')⟩
  -- H.ConnectedComponent is infinite
  have hCompInf : Infinite H.ConnectedComponent := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
    let U : Finset V := S ∪ Finset.univ.biUnion Vc
    have hcov : ∀ v : V, v ∈ U := by
      intro v
      by_cases hvS : v ∈ S
      · exact Finset.mem_union_left _ hvS
      · apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨H.connectedComponentMk ⟨v, hvS⟩, Finset.mem_univ _, ?_⟩
        exact (hVc_mem _ v).mpr ⟨hvS, SimpleGraph.ConnectedComponent.mem_supp_iff _ _ |>.mpr rfl⟩
    have huniv_fin : (Set.univ : Set V).Finite :=
      U.finite_toSet.subset (fun v _ => hcov v)
    exact Set.infinite_univ huniv_fin
  -- Encode each component into a finite non-dependent profile type
  let enum : ∀ c : H.ConnectedComponent, Fin (Vc c).card ≃ ↥(Vc c) :=
    fun c => (Vc c).equivFin.symm
  let prof : H.ConnectedComponent → Fin (B + 1) × (Fin B → Fin B → Bool) × (Fin B → ↥S → Bool) :=
    fun c =>
      ( ⟨(Vc c).card, Nat.lt_succ_of_le (hVc_card c)⟩,
        fun i j =>
          if hi : i.val < (Vc c).card then
            if hj : j.val < (Vc c).card then
              decide (G.Adj (enum c ⟨i.val, hi⟩).val (enum c ⟨j.val, hj⟩).val)
            else false
          else false,
        fun i s =>
          if hi : i.val < (Vc c).card then
            decide (G.Adj (enum c ⟨i.val, hi⟩).val s.val)
          else false )
  -- Infinite pigeonhole principle
  have _ : Infinite H.ConnectedComponent := hCompInf
  obtain ⟨p, hpInf⟩ := Finite.exists_infinite_fiber prof
  have _ : Infinite ↥(prof ⁻¹' {p}) := hpInf
  let emb : ℕ ↪ ↥(prof ⁻¹' {p}) := Infinite.natEmbedding ↥(prof ⁻¹' {p})
  let seq : ℕ → H.ConnectedComponent := fun k => (emb k).val
  have hseq_inj : Function.Injective seq := fun i j hij => emb.injective (Subtype.ext hij)
  have hseq_prof : ∀ k, prof (seq k) = p := fun k => (emb k).property
  have hseq_card : ∀ k, (Vc (seq k)).card = (Vc (seq (k + 1))).card := by
    intro k
    have h1 := congrArg (fun x => x.1.val) ((hseq_prof k).trans (hseq_prof (k + 1)).symm)
    simpa [prof] using h1
  -- Build S-attachment-preserving graph isomorphisms phi k : Vc (seq k) -> Vc (seq (k + 1))
  let phi : ∀ k, ↥(Vc (seq k)) → ↥(Vc (seq (k + 1))) := fun k x =>
    let idx := (enum (seq k)).symm x
    enum (seq (k + 1)) ⟨idx.val, hseq_card k ▸ idx.isLt⟩
  have hphi_inj : ∀ k, Function.Injective (phi k) := by
    intro k x y hxy
    have h1 := (enum (seq (k + 1))).injective hxy
    have h2 := congrArg (fun a : Fin (Vc (seq (k + 1))).card => a.val) h1
    exact (enum (seq k)).symm.injective (Fin.ext h2)
  have hphi_adj : ∀ k (x y : ↥(Vc (seq k))),
      G.Adj x.val y.val → G.Adj (phi k x).val (phi k y).val := by
    intro k x y hxy
    let ix := (enum (seq k)).symm x
    let iy := (enum (seq k)).symm y
    have hixB : ix.val < B := lt_of_lt_of_le ix.isLt (hVc_card (seq k))
    have hiyB : iy.val < B := lt_of_lt_of_le iy.isLt (hVc_card (seq k))
    have hprofEq := (hseq_prof k).trans (hseq_prof (k + 1)).symm
    have hmat := congrFun (congrFun (congrArg (fun q => q.2.1) hprofEq) ⟨ix.val, hixB⟩) ⟨iy.val, hiyB⟩
    have hix1 : ix.val < (Vc (seq k)).card := ix.isLt
    have hiy1 : iy.val < (Vc (seq k)).card := iy.isLt
    have hix2 : ix.val < (Vc (seq (k + 1))).card := hseq_card k ▸ hix1
    have hiy2 : iy.val < (Vc (seq (k + 1))).card := hseq_card k ▸ hiy1
    have hx_eq : enum (seq k) ⟨ix.val, hix1⟩ = x := (enum (seq k)).apply_symm_apply x
    have hy_eq : enum (seq k) ⟨iy.val, hiy1⟩ = y := (enum (seq k)).apply_symm_apply y
    have hdec : decide (G.Adj x.val y.val) =
        decide (G.Adj (phi k x).val (phi k y).val) := by
      simpa [prof, hix1, hiy1, hix2, hiy2, hx_eq, hy_eq, phi, ix, iy] using hmat
    have htrue : decide (G.Adj (phi k x).val (phi k y).val) = true := by
      rw [← hdec]
      exact decide_eq_true hxy
    exact of_decide_eq_true htrue
  have hphi_att : ∀ k (x : ↥(Vc (seq k))) (s : ↥S),
      G.Adj x.val s.val → G.Adj (phi k x).val s.val := by
    intro k x s hxs
    let ix := (enum (seq k)).symm x
    have hixB : ix.val < B := lt_of_lt_of_le ix.isLt (hVc_card (seq k))
    have hprofEq := (hseq_prof k).trans (hseq_prof (k + 1)).symm
    have hatt := congrFun (congrFun (congrArg (fun q => q.2.2) hprofEq) ⟨ix.val, hixB⟩) s
    have hix1 : ix.val < (Vc (seq k)).card := ix.isLt
    have hix2 : ix.val < (Vc (seq (k + 1))).card := hseq_card k ▸ hix1
    have hx_eq : enum (seq k) ⟨ix.val, hix1⟩ = x := (enum (seq k)).apply_symm_apply x
    have hdec : decide (G.Adj x.val s.val) = decide (G.Adj (phi k x).val s.val) := by
      simpa [prof, hix1, hix2, hx_eq, phi, ix] using hatt
    have htrue : decide (G.Adj (phi k x).val s.val) = true := by
      rw [← hdec]
      exact decide_eq_true hxs
    exact of_decide_eq_true htrue
  -- Define the global shift endomorphism f : V -> V
  let f : V → V := fun v =>
    if h : ∃ k : ℕ, v ∈ Vc (seq k) then
      (phi (Classical.choose h) ⟨v, Classical.choose_spec h⟩).val
    else v
  have hf_on_seq : ∀ k (v : V) (hv : v ∈ Vc (seq k)), f v = (phi k ⟨v, hv⟩).val := by
    intro k v hv
    have hex : ∃ n : ℕ, v ∈ Vc (seq n) := ⟨k, hv⟩
    simp only [f, dif_pos hex]
    have hkeq : Classical.choose hex = k := by
      by_contra hne
      have hdis := hVc_disjoint _ _ (fun heq => hne (hseq_inj heq))
      exact Finset.disjoint_left.mp hdis (Classical.choose_spec hex) hv
    subst hkeq
    rfl
  have hf_outside : ∀ v : V, (∀ k, v ∉ Vc (seq k)) → f v = v := by
    intro v hv
    have hnot : ¬ ∃ k : ℕ, v ∈ Vc (seq k) := fun ⟨k, hk⟩ => hv k hk
    simp [f, dif_neg hnot]
  -- 1. Injectivity of f
  have hf_inj : Function.Injective f := by
    intro u v huv
    by_cases hu : ∃ k, u ∈ Vc (seq k) <;> by_cases hv : ∃ l, v ∈ Vc (seq l)
    · obtain ⟨k, huk⟩ := hu
      obtain ⟨l, hvl⟩ := hv
      rw [hf_on_seq k u huk, hf_on_seq l v hvl] at huv
      have hkl : k = l := by
        by_contra hne
        have hdis := hVc_disjoint _ _ (fun heq => hne (Nat.succ.inj (hseq_inj heq)))
        exact Finset.disjoint_left.mp hdis (phi k ⟨u, huk⟩).property
          (huv ▸ (phi l ⟨v, hvl⟩).property)
      subst hkl
      have hsub := hphi_inj k (Subtype.ext huv)
      exact congrArg Subtype.val hsub
    · obtain ⟨k, huk⟩ := hu
      push Not at hv
      rw [hf_on_seq k u huk, hf_outside v hv] at huv
      exfalso
      exact hv (k + 1) (huv ▸ (phi k ⟨u, huk⟩).property)
    · obtain ⟨l, hvl⟩ := hv
      push Not at hu
      rw [hf_outside u hu, hf_on_seq l v hvl] at huv
      exfalso
      exact hu (l + 1) (huv.symm ▸ (phi l ⟨v, hvl⟩).property)
    · push Not at hu hv
      rw [hf_outside u hu, hf_outside v hv] at huv
      exact huv
  -- 2. Edge preservation of f
  have hf_adj : ∀ u v, G.Adj u v → G.Adj (f u) (f v) := by
    intro u v huv
    by_cases hu : ∃ k, u ∈ Vc (seq k)
    · obtain ⟨k, huk⟩ := hu
      rcases hVc_adj_closed (seq k) u v huk huv with hvS | hvk
      · have hv_out : ∀ l, v ∉ Vc (seq l) := fun l hvl => hVc_not_in_S (seq l) v hvl hvS
        rw [hf_on_seq k u huk, hf_outside v hv_out]
        exact hphi_att k ⟨u, huk⟩ ⟨v, hvS⟩ huv
      · rw [hf_on_seq k u huk, hf_on_seq k v hvk]
        exact hphi_adj k ⟨u, huk⟩ ⟨v, hvk⟩ huv
    · push Not at hu
      by_cases hv : ∃ l, v ∈ Vc (seq l)
      · obtain ⟨l, hvl⟩ := hv
        rcases hVc_adj_closed (seq l) v u hvl huv.symm with huS | hul
        · rw [hf_outside u hu, hf_on_seq l v hvl]
          exact (hphi_att l ⟨v, hvl⟩ ⟨u, huS⟩ huv.symm).symm
        · exact False.elim (hu l hul)
      · push Not at hv
        rw [hf_outside u hu, hf_outside v hv]
        exact huv
  -- 3. Non-surjectivity of f (misses every vertex of Vc (seq 0))
  obtain ⟨w, hw0⟩ := hVc_nonempty (seq 0)
  have hf_miss : ∀ u, f u ≠ w := by
    intro u heq
    by_cases hu : ∃ k, u ∈ Vc (seq k)
    · obtain ⟨k, huk⟩ := hu
      rw [hf_on_seq k u huk] at heq
      have hdis := hVc_disjoint _ _ (fun h => Nat.succ_ne_zero k (hseq_inj h))
      exact Finset.disjoint_left.mp hdis (phi k ⟨u, huk⟩).property (heq ▸ hw0)
    · push Not at hu
      rw [hf_outside u hu] at heq
      exact hu 0 (heq ▸ hw0)
  exact proper_of_nonSurj_inj_hom G f hf_inj hf_adj w hf_miss

end OMA.P_opg_seymours_self_minor_conjecture_R7_H2_R1_H1

theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R7_H2_R1.H1 := by
  intro V _ _ G hS
  rcases hS with ⟨C, hconn, hdisj, hadj⟩ | hno | ⟨S, B, hB⟩
  · exact OMA.P_opg_seymours_self_minor_conjecture_R7_H2_R1_H1.proper_of_infiniteCompleteMinor G C hconn hdisj hadj
  · exact OMA.P_opg_seymours_self_minor_conjecture_R7_H2_R1_H1.proper_of_noInfiniteIndepSet G hno
  · exact OMA.P_opg_seymours_self_minor_conjecture_R7_H2_R1_H1.proper_of_finiteModulatorBoundedComponents G S B hB
