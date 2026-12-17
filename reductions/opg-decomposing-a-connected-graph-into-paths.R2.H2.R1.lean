import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2

/-
# Odd-degree hub-splicing bridge and tree/unicyclic/even-clique reduction for Gallai's conjecture

Eliminates the replicated `star` graph completely from `R2.H2`:
whenever a connected graph `G` has an odd-degree vertex `root` and admits a path decomposition
into `m` paths with `2 * m ≤ |V| + 1`, parity forces at least one path `P i0` to have `root` as
an endpoint. Splicing `P i0` across three disjoint pairs of hub bonds `(2j, 2j+1)` inside
`star (I := Fin 6) G root` yields `6 * m - 3` edge-disjoint simple paths covering all edges of
`star (I := Fin 6) G root`, satisfying `4 * (6 * m - 3) ≤ 2 * (6 * |V|) + 6 + 4`.

This reduces `R2.H2` directly to Gallai's path bound `2 * m ≤ |V| + 1` on `G`, split into:
- `H1`: trees and connected unicyclic graphs (`G.edgeSet.ncard ≤ |V|`) and even-order complete
  graphs (`G = ⊤ ∧ Even |V|`),
- `H2`: remaining connected graphs with an odd-degree vertex (`|V| < G.edgeSet.ncard` and not
  an even-order complete graph).
-/

open SimpleGraph OMA.S_opg_decomposing_a_connected_graph_into_paths
open scoped Sym2

open private OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star from
  OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2
open private OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.starAdj from
  OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2
open private OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.pin from
  OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2
open private OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.box from
  OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2
open private OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.bond from
  OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2
open private OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.ReplicatedBound from
  OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2

namespace OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H2_R1

private lemma not_mem_edges_of_not_mem_support {V : Type*} {G : SimpleGraph V} {x : V} :
    ∀ {u v : V} (p : G.Walk u v), x ∉ p.support → ∀ e ∈ p.edges, x ∉ e
  | _, _, .nil, _, _, he => by simp at he
  | u, _, .cons h q, hnot, e, he => by
    simp only [Walk.support_cons, List.mem_cons, not_or] at hnot
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · intro hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hnot.1 rfl
      · exact hnot.2 (Walk.start_mem_support q)
    · exact not_mem_edges_of_not_mem_support q hnot.2 e he'

private lemma count_incident_edges_parity {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (x : V) :
    ∀ {u v : V} (p : G.Walk u v), p.IsPath →
      (p.edges.countP (fun e => decide (x ∈ e))) % 2 = if (x = u) ≠ (x = v) then 1 else 0
  | u, _, .nil, _ => by simp
  | u, v, .cons h q, hp => by
    have hnodup : (u :: q.support).Nodup := hp.support_nodup
    rw [List.nodup_cons] at hnodup
    have hq : q.IsPath := hp.of_cons
    have ih := count_incident_edges_parity x q hq
    have huv : u ≠ v := fun heq => hnodup.1 (heq ▸ Walk.end_mem_support q)
    rename_i w
    have huw : u ≠ w := G.ne_of_adj h
    rw [Walk.edges_cons, List.countP_cons]
    by_cases hxu : x = u
    · subst hxu
      have hcnt0 : q.edges.countP (fun e => decide (x ∈ e)) = 0 := by
        rw [List.countP_eq_zero]
        intro e he
        simp [not_mem_edges_of_not_mem_support q hnodup.1 e he]
      simp [hcnt0, huv]
    · by_cases hxw : x = w
      · subst hxw
        have hmem : x ∈ s(u, x) := by simp
        simp only [hmem, decide_true, ↓reduceIte, hxu] at ih ⊢
        by_cases hxv : x = v <;> simp [hxv] at ih ⊢ <;> omega
      · have hnmem : x ∉ s(u, w) := by
          intro hm; rcases Sym2.mem_iff.mp hm with rfl | rfl
          · exact hxu rfl
          · exact hxw rfl
        simp only [hnmem, decide_false, Bool.false_eq_true, ↓reduceIte, hxu, hxw] at ih ⊢
        exact ih

private lemma exists_endpoint_path {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (root : V) (hodd : Odd (G.neighborSet root).ncard)
    {m : ℕ} (hdec : HasPathDecomposition G m) :
    ∃ i0 : Fin m, ∃ u0 : V, ∃ q0 : G.Walk u0 root,
      q0.IsPath ∧ u0 ≠ root ∧
      ∀ e : Sym2 V, e ∈ q0.edges ↔ e ∈ (Classical.choose hdec i0).2.2.edges := by
  classical
  let P := Classical.choose hdec
  have hP := Classical.choose_spec hdec
  have hpaths : ∀ i, (P i).2.2.IsPath := hP.1
  have hpart : ∀ e ∈ G.edgeSet, ∃! i, e ∈ (P i).2.2.edges := hP.2
  -- Show total count of edges incident to root across all paths equals (G.neighborSet root).ncard
  let incEdges : Finset (Sym2 V) :=
    (G.edgeFinset).filter (fun e => root ∈ e)
  have hinc_card' : incEdges.card = (G.neighborSet root).ncard := by
    symm
    rw [Set.ncard_eq_toFinset_card']
    apply Finset.card_bij (fun w _ => s(root, w))
    · intro w hw
      have hadj : G.Adj root w := Set.mem_toFinset.mp hw
      exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, by simp⟩
    · intro w1 _ w2 _ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · rw [← h1, h2]
    · intro e he
      have heG : e ∈ G.edgeSet := G.mem_edgeFinset.mp (Finset.mem_filter.mp he).1
      have hre : root ∈ e := (Finset.mem_filter.mp he).2
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hre
      exact ⟨w, Set.mem_toFinset.mpr (G.mem_edgeSet.mp heG), rfl⟩
  have hsum_eq : ∑ i : Fin m, (P i).2.2.edges.countP (fun e => decide (root ∈ e)) =
      incEdges.card := by
    have hpart_inc : ∀ e ∈ incEdges, ∃! i : Fin m, e ∈ (P i).2.2.edges := fun e he =>
      hpart e (G.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
    have hpath_sub : ∀ (i : Fin m) (e : Sym2 V),
        e ∈ (P i).2.2.edges → root ∈ e → e ∈ incEdges := fun i e he hre =>
      Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr ((P i).2.2.edges_subset_edgeSet he), hre⟩
    have hcnt_eq : ∀ i : Fin m,
        (P i).2.2.edges.countP (fun e => decide (root ∈ e)) =
          (incEdges.filter (fun e => e ∈ (P i).2.2.edges)).card := by
      intro i
      have hnodup : (P i).2.2.edges.Nodup := (hpaths i).edges_nodup
      rw [List.countP_eq_length_filter]
      have hfilt_nodup : ((P i).2.2.edges.filter (fun e => decide (root ∈ e))).Nodup :=
        hnodup.filter _
      rw [← List.toFinset_card_of_nodup hfilt_nodup]
      congr 1
      ext e
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]
      constructor
      · rintro ⟨he, hre⟩; exact ⟨hpath_sub i e he hre, he⟩
      · rintro ⟨heinc, he⟩; exact ⟨he, (Finset.mem_filter.mp heinc).2⟩
    simp_rw [hcnt_eq]
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m))
        (fun i => incEdges.filter (fun e => e ∈ (P i).2.2.edges)) := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e hei hej
      have h1 := Finset.mem_filter.mp hei
      have h2 := Finset.mem_filter.mp hej
      obtain ⟨k, _, hkuniq⟩ := hpart_inc e h1.1
      exact hij ((hkuniq i h1.2).trans (hkuniq j h2.2).symm)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨_, heinc, _⟩; exact heinc
    · intro heinc
      obtain ⟨i, hi, _⟩ := hpart_inc e heinc
      exact ⟨i, heinc, hi⟩
  have hex : ∃ i0 : Fin m, (root = (P i0).1) ≠ (root = (P i0).2.1) := by
    by_contra hall
    push Not at hall
    have heven_each : ∀ i : Fin m, Even ((P i).2.2.edges.countP (fun e => decide (root ∈ e))) := by
      intro i
      have hp := count_incident_edges_parity root (P i).2.2 (hpaths i)
      rw [if_neg (by intro hc; exact hc (hall i))] at hp
      exact Nat.even_iff.mpr hp
    have heven_sum : Even (∑ i : Fin m, (P i).2.2.edges.countP (fun e => decide (root ∈ e))) :=
      Finset.even_sum _ fun i _ => heven_each i
    rw [hsum_eq, hinc_card'] at heven_sum
    exact Nat.not_even_iff_odd.mpr hodd heven_sum
  obtain ⟨i0, hi0⟩ := hex
  have hpi0_path : (P i0).2.2.IsPath := hpaths i0
  rcases hPi : P i0 with ⟨u1, v1, p1⟩
  rw [hPi] at hi0 hpi0_path
  dsimp only at hi0 hpi0_path
  by_cases hrend : root = v1
  · subst hrend
    have hne : u1 ≠ root := fun h => hi0 (by simp [h])
    refine ⟨i0, u1, p1, hpi0_path, hne, ?_⟩
    intro e
    change e ∈ p1.edges ↔ e ∈ (P i0).2.2.edges
    rw [hPi]
  · have hrstart : root = u1 := by
      by_contra hns; exact hi0 (by simp [hns, hrend])
    subst hrstart
    have hne : v1 ≠ root := fun h => hrend h.symm
    refine ⟨i0, v1, p1.reverse, hpi0_path.reverse, hne, ?_⟩
    intro e
    change e ∈ p1.reverse.edges ↔ e ∈ (P i0).2.2.edges
    rw [hPi, Walk.edges_reverse, List.mem_reverse]

private theorem hub_splice_bridge {V : Type} [Fintype V] (G : SimpleGraph V) (root : V)
    (hodd : Odd (G.neighborSet root).ncard) {m : ℕ} (hm : 2 * m ≤ Fintype.card V + 1)
    (hdec : HasPathDecomposition G m) :
    OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.ReplicatedBound G root := by
  classical
  let P := Classical.choose hdec
  have hP := Classical.choose_spec hdec
  have hpaths : ∀ i, (P i).2.2.IsPath := hP.1
  have hpart : ∀ e ∈ G.edgeSet, ∃! i, e ∈ (P i).2.2.edges := hP.2
  obtain ⟨i0, u0, q0, hq0_path, hu0_ne, hq0_edges⟩ := exists_endpoint_path G root hodd hdec
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 i0
  let S := OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 6) G root
  let p := OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.pin (V := V) (I := Fin 6)
  let bx := OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.box (I := Fin 6) G root
  let bd := OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.bond (I := Fin 6) root
  let Idx := Fin 3 × (Unit ⊕ (Fin 2 × {i : Fin m // i ≠ i0}))
  have hcard_idx : Fintype.card Idx = 6 * m - 3 := by
    have hsub_card : Fintype.card {i : Fin m // i ≠ i0} = m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    simp only [Idx, Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
      hsub_card]
    omega
  let eIdx : Fin (6 * m - 3) ≃ Idx := (finCongr hcard_idx.symm).trans (Fintype.equivFin Idx).symm
  let c0 (j : Fin 3) : Fin 6 := ⟨2 * j.1, by omega⟩
  let c1 (j : Fin 3) : Fin 6 := ⟨2 * j.1 + 1, by omega⟩
  have hc01_ne : ∀ j : Fin 3, c0 j ≠ c1 j := fun j h => by
    have := congrArg Fin.val h; dsimp [c0, c1] at this; omega
  have h_to_hub : ∀ c : Fin 6, S.Adj ((bx c).toHom root) none := fun _ => rfl
  have h_from_hub : ∀ c : Fin 6, S.Adj none ((bx c).toHom root) := fun _ => rfl
  have hbx_ne_none : ∀ (c : Fin 6) (v : V), (bx c).toHom v ≠ none := fun c v h => by
    change some (c, v) = none at h; cases h
  let spliceWalk (j : Fin 3) :
      (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 6) G root).Walk
        ((bx (c0 j)).toHom u0) ((bx (c1 j)).toHom u0) :=
    (q0.map (bx (c0 j)).toHom).append
      (.cons (h_to_hub (c0 j))
        (.cons (h_from_hub (c1 j))
          (q0.reverse.map (bx (c1 j)).toHom)))
  have hsplice_path : ∀ j : Fin 3, (spliceWalk j).IsPath := by
    intro j
    rw [Walk.isPath_def]
    have hsup : (spliceWalk j).support =
        (q0.support.map (p (c0 j))) ++ (none :: q0.reverse.support.map (p (c1 j))) := by
      dsimp only [spliceWalk]
      rw [Walk.support_append, Walk.support_cons, Walk.support_cons,
        Walk.support_map, Walk.support_map]
      have hbx : ∀ c, ((bx c).toHom : V → Option (Fin 6 × V)) = p c := fun _ => rfl
      rw [hbx, hbx]
      simp [List.tail_cons]
    rw [hsup, List.nodup_append]
    refine ⟨hq0_path.support_nodup.map (fun a b h => congrArg Prod.snd (Option.some.inj h)), ?_, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨?_, hq0_path.reverse.support_nodup.map
          (fun a b h => congrArg Prod.snd (Option.some.inj h))⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨_, _, hEq⟩
      cases hEq
    · intro x hx y hy hxy
      subst hxy
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      simp only [List.mem_cons, List.mem_map] at hy
      rcases hy with hnone | ⟨b, _, hEq⟩
      · cases hnone
      · have hpair := Option.some.inj hEq
        exact hc01_ne j (congrArg Prod.fst hpair).symm
  have hsplice_edges : ∀ (j : Fin 3) (e : Sym2 (Option (Fin 6 × V))),
      e ∈ (spliceWalk j).edges ↔
        e = bd (c0 j) ∨ e = bd (c1 j) ∨
        (∃ e0 ∈ (P i0).2.2.edges, e = Sym2.map (p (c0 j)) e0) ∨
        (∃ e0 ∈ (P i0).2.2.edges, e = Sym2.map (p (c1 j)) e0) := by
    intro j e
    dsimp only [spliceWalk]
    rw [Walk.edges_append, Walk.edges_cons, Walk.edges_cons, Walk.edges_map, Walk.edges_map,
      Walk.edges_reverse]
    have hbd0 : s((bx (c0 j)).toHom root, none) = bd (c0 j) := Sym2.eq_swap
    have hbd1 : s(none, (bx (c1 j)).toHom root) = bd (c1 j) := rfl
    have hbox_eq : ∀ c, ((bx c).toHom : V → Option (Fin 6 × V)) = p c := fun _ => rfl
    rw [hbd0, hbd1, hbox_eq, hbox_eq]
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_reverse, hq0_edges]
    constructor
    · rintro (⟨e0, he0, rfl⟩ | rfl | rfl | ⟨e0, he0, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨e0, he0, rfl⟩))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨e0, he0, rfl⟩))
    · rintro (rfl | rfl | ⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl ⟨e0, he0, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨e0, he0, rfl⟩))
  let Qraw : Idx → Σ u v : Option (Fin 6 × V),
      (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 6) G root).Walk u v :=
    fun idx =>
    match idx with
    | (j, Sum.inl ()) => ⟨(bx (c0 j)).toHom u0, (bx (c1 j)).toHom u0, spliceWalk j⟩
    | (j, Sum.inr (b, ⟨i, _⟩)) =>
      let c := if b.1 = 0 then c0 j else c1 j
      ⟨(bx c).toHom (P i).1, (bx c).toHom (P i).2.1, (P i).2.2.map (bx c).toHom⟩
  have hQraw_path : ∀ idx : Idx, (Qraw idx).2.2.IsPath := by
    rintro ⟨j, ⟨⟩ | ⟨b, ⟨i, _⟩⟩⟩
    · exact hsplice_path j
    · exact (hpaths i).map (fun a b h => congrArg Prod.snd (Option.some.inj h))
  have hQraw_part : ∀ e ∈ S.edgeSet, ∃! idx : Idx, e ∈ (Qraw idx).2.2.edges := by
    intro e he
    rcases e with ⟨x, y⟩
    have hadj : S.Adj x y := he
    rcases x with _ | ⟨cx, vx⟩ <;> rcases y with _ | ⟨cy, vy⟩
    · exact False.elim hadj
    · -- bond cy
      have hvy : vy = root := hadj
      subst vy
      let j : Fin 3 := ⟨cy.1 / 2, by omega⟩
      refine ⟨(j, Sum.inl ()), ?_, ?_⟩
      · dsimp [Qraw]
        rw [hsplice_edges]
        by_cases hev : cy.1 % 2 = 0
        · left
          have hcy : cy = c0 j := Fin.ext (by dsimp [c0, j]; omega)
          rw [hcy]; rfl
        · right; left
          have hcy : cy = c1 j := Fin.ext (by dsimp [c1, j]; omega)
          rw [hcy]; rfl
      · rintro ⟨j', ⟨⟩ | ⟨b', ⟨i', _⟩⟩⟩ hmem
        · dsimp [Qraw] at hmem
          rw [hsplice_edges] at hmem
          rcases hmem with h1 | h2 | ⟨e0, _, h3⟩ | ⟨e0, _, h4⟩
          · have hcy : cy = c0 j' := by
              rcases Sym2.eq_iff.mp h1 with ⟨_, h⟩ | ⟨h, _⟩
              · exact congrArg Prod.fst (Option.some.inj h)
              · cases h
            have hjj' : j' = j := Fin.ext (by have := congrArg Fin.val hcy; dsimp [c0, j] at *; omega)
            subst hjj'; rfl
          · have hcy : cy = c1 j' := by
              rcases Sym2.eq_iff.mp h2 with ⟨_, h⟩ | ⟨h, _⟩
              · exact congrArg Prod.fst (Option.some.inj h)
              · cases h
            have hjj' : j' = j := Fin.ext (by have := congrArg Fin.val hcy; dsimp [c1, j] at *; omega)
            subst hjj'; rfl
          · rcases e0 with ⟨a, b⟩
            rcases Sym2.eq_iff.mp h3 with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
          · rcases e0 with ⟨a, b⟩
            rcases Sym2.eq_iff.mp h4 with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        · dsimp [Qraw] at hmem
          rw [Walk.edges_map, List.mem_map] at hmem
          rcases hmem with ⟨e0, _, hEq⟩
          rcases e0 with ⟨a, b⟩
          rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact (hbx_ne_none _ _ h).elim
    · -- symmetric bond cx
      have hvx : vx = root := hadj
      subst vx
      let j : Fin 3 := ⟨cx.1 / 2, by omega⟩
      refine ⟨(j, Sum.inl ()), ?_, ?_⟩
      · dsimp [Qraw]
        rw [hsplice_edges]
        by_cases hev : cx.1 % 2 = 0
        · left
          have hcx : cx = c0 j := Fin.ext (by dsimp [c0, j]; omega)
          rw [hcx]; exact Sym2.eq_swap
        · right; left
          have hcx : cx = c1 j := Fin.ext (by dsimp [c1, j]; omega)
          rw [hcx]; exact Sym2.eq_swap
      · rintro ⟨j', ⟨⟩ | ⟨b', ⟨i', _⟩⟩⟩ hmem
        · dsimp [Qraw] at hmem
          rw [hsplice_edges] at hmem
          rcases hmem with h1 | h2 | ⟨e0, _, h3⟩ | ⟨e0, _, h4⟩
          · have hcx : cx = c0 j' := by
              rcases Sym2.eq_iff.mp h1 with ⟨h, _⟩ | ⟨h, _⟩
              · cases h
              · exact congrArg Prod.fst (Option.some.inj h)
            have hjj' : j' = j := Fin.ext (by have := congrArg Fin.val hcx; dsimp [c0, j] at *; omega)
            subst hjj'; rfl
          · have hcx : cx = c1 j' := by
              rcases Sym2.eq_iff.mp h2 with ⟨h, _⟩ | ⟨h, _⟩
              · cases h
              · exact congrArg Prod.fst (Option.some.inj h)
            have hjj' : j' = j := Fin.ext (by have := congrArg Fin.val hcx; dsimp [c1, j] at *; omega)
            subst hjj'; rfl
          · rcases e0 with ⟨a, b⟩
            rcases Sym2.eq_iff.mp h3 with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          · rcases e0 with ⟨a, b⟩
            rcases Sym2.eq_iff.mp h4 with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        · dsimp [Qraw] at hmem
          rw [Walk.edges_map, List.mem_map] at hmem
          rcases hmem with ⟨e0, _, hEq⟩
          rcases e0 with ⟨a, b⟩
          rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact (hbx_ne_none _ _ h).elim
    · -- internal edge in copy cx = cy
      rcases hadj with ⟨rfl, hadjG⟩
      obtain ⟨i, hi_mem, hi_uniq⟩ := hpart s(vx, vy) hadjG
      let j : Fin 3 := ⟨cx.1 / 2, by omega⟩
      have hmap_inj : ∀ {c c' : Fin 6} {e0 : Sym2 V},
          s(some (c, vx), some (c, vy)) = Sym2.map (p c') e0 →
          c = c' ∧ e0 = s(vx, vy) := by
        intro c c' e0 hEq
        rcases e0 with ⟨a, b⟩
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have p1 := Option.some.inj h1
          have p2 := Option.some.inj h2
          have ha : a = vx := (congrArg Prod.snd p1).symm
          have hb : b = vy := (congrArg Prod.snd p2).symm
          exact ⟨congrArg Prod.fst p1, by rw [ha, hb]⟩
        · have p1 := Option.some.inj h1
          have p2 := Option.some.inj h2
          have hb : b = vx := (congrArg Prod.snd p1).symm
          have ha : a = vy := (congrArg Prod.snd p2).symm
          exact ⟨congrArg Prod.fst p1, by rw [ha, hb]; exact Sym2.eq_swap⟩
      by_cases hii0 : i = i0
      · subst hii0
        refine ⟨(j, Sum.inl ()), ?_, ?_⟩
        · dsimp [Qraw]
          rw [hsplice_edges]
          by_cases hev : cx.1 % 2 = 0
          · right; right; left
            have hcx : cx = c0 j := Fin.ext (by dsimp [c0, j]; omega)
            rw [hcx]; exact ⟨s(vx, vy), hi_mem, rfl⟩
          · right; right; right
            have hcx : cx = c1 j := Fin.ext (by dsimp [c1, j]; omega)
            rw [hcx]; exact ⟨s(vx, vy), hi_mem, rfl⟩
        · rintro ⟨j', ⟨⟩ | ⟨b', ⟨i', hi'⟩⟩⟩ hmem
          · dsimp [Qraw] at hmem
            rw [hsplice_edges] at hmem
            rcases hmem with h1 | h2 | ⟨e0, _, h3⟩ | ⟨e0, _, h4⟩
            · rcases Sym2.eq_iff.mp h1 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
            · rcases Sym2.eq_iff.mp h2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
            · have hc := (hmap_inj h3).1
              have hjj' : j' = j := Fin.ext (by have := congrArg Fin.val hc; dsimp [c0, j] at *; omega)
              subst hjj'; rfl
            · have hc := (hmap_inj h4).1
              have hjj' : j' = j := Fin.ext (by have := congrArg Fin.val hc; dsimp [c1, j] at *; omega)
              subst hjj'; rfl
          · dsimp [Qraw] at hmem
            rw [Walk.edges_map, List.mem_map] at hmem
            rcases hmem with ⟨e0, he0, hEq⟩
            have he0_eq := (hmap_inj hEq.symm).2
            subst he0_eq
            exact absurd (hi_uniq i' he0) hi'
      · let b : Fin 2 := ⟨cx.1 % 2, by omega⟩
        have hcb : (if b.1 = 0 then c0 j else c1 j) = cx := by
          apply Fin.ext; dsimp only [b, c0, c1, j]; split_ifs <;> dsimp only <;> omega
        refine ⟨(j, Sum.inr (b, ⟨i, hii0⟩)), ?_, ?_⟩
        · dsimp [Qraw]
          rw [Walk.edges_map, List.mem_map]
          refine ⟨s(vx, vy), hi_mem, ?_⟩
          rw [hcb]; rfl
        · rintro ⟨j', ⟨⟩ | ⟨b', ⟨i', hi'⟩⟩⟩ hmem
          · dsimp [Qraw] at hmem
            rw [hsplice_edges] at hmem
            rcases hmem with h1 | h2 | ⟨e0, he0, h3⟩ | ⟨e0, he0, h4⟩
            · rcases Sym2.eq_iff.mp h1 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
            · rcases Sym2.eq_iff.mp h2 with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
            · have he0_eq := (hmap_inj h3).2
              subst he0_eq
              exact absurd (hi_uniq i0 he0).symm hii0
            · have he0_eq := (hmap_inj h4).2
              subst he0_eq
              exact absurd (hi_uniq i0 he0).symm hii0
          · dsimp [Qraw] at hmem
            rw [Walk.edges_map, List.mem_map] at hmem
            rcases hmem with ⟨e0, he0, hEq⟩
            obtain ⟨hc, he0_eq⟩ := hmap_inj hEq.symm
            subst he0_eq
            have hi_eq : i' = i := hi_uniq i' he0
            subst hi_eq
            have hval := congrArg Fin.val hc
            have hjj' : j' = j := Fin.ext (by
              dsimp only [c0, c1, j] at hval ⊢; split_ifs at hval <;> dsimp only at hval ⊢ <;> omega)
            have hbb' : b' = b := Fin.ext (by
              dsimp only [c0, c1, b] at hval ⊢; split_ifs at hval <;> dsimp only at hval ⊢ <;> omega)
            subst hjj'; subst hbb'; rfl
  refine ⟨6, by decide, 6 * m - 3, by omega, ?_⟩
  refine ⟨fun k => Qraw (eIdx k), fun k => hQraw_path (eIdx k), ?_⟩
  intro e he
  obtain ⟨idx, hidx, huniq⟩ := hQraw_part e he
  refine ⟨eIdx.symm idx, ?_, fun k hk => ?_⟩
  · dsimp only; rw [eIdx.apply_symm_apply]; exact hidx
  · dsimp only at hk
    have := huniq (eIdx k) hk
    exact eIdx.injective (by rw [eIdx.apply_symm_apply]; exact this)

/-- Trees and connected unicyclic graphs (`|E(G)| ≤ |V|`) plus even-order complete graphs
`K_{2k}`, reduced directly to Gallai's path decomposition bound `2 * m ≤ |V| + 1`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∃ root : V, Odd (G.neighborSet root).ncard) →
    (G.edgeSet.ncard ≤ Fintype.card V ∨ (G = ⊤ ∧ Even (Fintype.card V))) →
    ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m

/-- Remaining connected graphs with an odd-degree vertex (`|V| < |E(G)|` and not an even-order
complete graph), reduced directly to Gallai's path decomposition bound `2 * m ≤ |V| + 1`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∃ root : V, Odd (G.neighborSet root).ncard) →
    Fintype.card V < G.edgeSet.ncard →
    ¬ (G = ⊤ ∧ Even (Fintype.card V)) →
    ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m

theorem main : H1 → H2 → OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.H2 := by
  intro h1 h2 V _ G hc hodd_ex
  obtain ⟨root, hroot⟩ := hodd_ex
  have hgallai : ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m := by
    by_cases hsp : G.edgeSet.ncard ≤ Fintype.card V
    · exact h1 V G hc ⟨root, hroot⟩ (Or.inl hsp)
    · by_cases htop : G = ⊤ ∧ Even (Fintype.card V)
      · exact h1 V G hc ⟨root, hroot⟩ (Or.inr htop)
      · exact h2 V G hc ⟨root, hroot⟩ (by omega) htop
  obtain ⟨m, hm, hdec⟩ := hgallai
  exact ⟨root, hroot, hub_splice_bridge G root hroot hm hdec⟩

end OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H2_R1
