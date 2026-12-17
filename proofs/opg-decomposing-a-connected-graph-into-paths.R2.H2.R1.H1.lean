import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2_H2_R1

/-
# Proof of `opg-decomposing-a-connected-graph-into-paths.R2.H2.R1.H1`

Proves Gallai's path decomposition bound `2 * m ≤ |V| + 1` for:
1. All finite forests (exact decomposition into `(oddVerts G).card / 2` paths via greedy
   longest-path extraction: both endpoints of a longest path in a forest have degree 1).
2. All connected unicyclic graphs (`|E(G)| ≤ |V|`): deleting a suitably chosen cycle edge
   leaves a connected spanning tree with at least one even-degree vertex, yielding
   `(oddVerts T).card / 2 + 1 ≤ (|V| + 1) / 2` paths.
3. All even-order complete graphs `K_{2k}`: Walecki's zigzag Hamiltonian path decomposition
   partitions all edges of `K_{2k}` into exactly `k = |V| / 2` Hamiltonian paths.
-/

namespace OMA.P_opg_decomposing_a_connected_graph_into_paths_R2_H2_R1_H1

open SimpleGraph OMA.S_opg_decomposing_a_connected_graph_into_paths
open OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H2_R1
open scoped Sym2

/- ### 1. General path-decomposition helpers -/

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

private lemma hasPathDecomp_add_path {V : Type*} {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) {m : ℕ}
    (hdec : HasPathDecomposition (G.deleteEdges {e | e ∈ p.edges}) m) :
    HasPathDecomposition G (m + 1) := by
  let G' := G.deleteEdges {e | e ∈ p.edges}
  have hle : G' ≤ G := G.deleteEdges_le _
  let emb : G' →g G := Hom.ofLE hle
  obtain ⟨P, hP_path, hP_part⟩ := hdec
  let Q : Fin (m + 1) → Σ a b : V, G.Walk a b := fun i =>
    if h : i.1 < m then
      ⟨(P ⟨i.1, h⟩).1, (P ⟨i.1, h⟩).2.1, (P ⟨i.1, h⟩).2.2.map emb⟩
    else ⟨u, v, p⟩
  have hQ_edges : ∀ i : Fin (m + 1),
      (Q i).2.2.edges = if h : i.1 < m then (P ⟨i.1, h⟩).2.2.edges else p.edges := by
    intro i
    by_cases h : i.1 < m
    · have h1 : Q i = ⟨(P ⟨i.1, h⟩).1, (P ⟨i.1, h⟩).2.1, (P ⟨i.1, h⟩).2.2.map emb⟩ := dif_pos h
      rw [h1, dif_pos h, Walk.edges_map]
      simp [emb]
    · have h1 : Q i = ⟨u, v, p⟩ := dif_neg h
      rw [h1, dif_neg h]
  refine ⟨Q, ?_, ?_⟩
  · intro i
    by_cases h : i.1 < m
    · have h1 : Q i = ⟨(P ⟨i.1, h⟩).1, (P ⟨i.1, h⟩).2.1, (P ⟨i.1, h⟩).2.2.map emb⟩ := dif_pos h
      rw [h1]
      exact (hP_path ⟨i.1, h⟩).map Function.injective_id
    · have h1 : Q i = ⟨u, v, p⟩ := dif_neg h
      rw [h1]
      exact hp
  · intro e he
    by_cases hep : e ∈ p.edges
    · refine ⟨Fin.last m, ?_, ?_⟩
      · dsimp only
        rw [hQ_edges, dif_neg (by simp)]
        exact hep
      · intro i hi
        rw [hQ_edges] at hi
        split_ifs at hi with h
        · have heG' : e ∈ G'.edgeSet := (P ⟨i.1, h⟩).2.2.edges_subset_edgeSet hi
          rw [SimpleGraph.edgeSet_deleteEdges] at heG'
          exact absurd hep heG'.2
        · apply Fin.ext; simp only [Fin.val_last]; omega
    · have heG' : e ∈ G'.edgeSet := by
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact ⟨he, hep⟩
      obtain ⟨j, hj_mem, hj_uniq⟩ := hP_part e heG'
      refine ⟨j.castSucc, ?_, ?_⟩
      · dsimp only
        rw [hQ_edges]
        simp only [Fin.val_castSucc, dif_pos j.isLt, Fin.eta]
        exact hj_mem
      · intro i hi
        rw [hQ_edges] at hi
        split_ifs at hi with h
        · have hjeq := hj_uniq ⟨i.1, h⟩ hi
          have hval : i.1 = j.1 := congrArg Fin.val hjeq
          exact Fin.ext hval
        · exact absurd hi hep

private lemma walk_isCycle_of_chord {V : Type*} {G : SimpleGraph V}
    {u w z : V} (huv : G.Adj u w) (huz : G.Adj u z) (hzw : z ≠ w)
    (q : G.Walk w z) (hq_path : q.IsPath) (hu_not : u ∉ q.support) :
    (Walk.cons huz.symm (Walk.cons huv q)).IsCycle := by
  let q2 : G.Walk u z := Walk.cons huv q
  have hq2_path : q2.IsPath := Walk.IsPath.cons hq_path hu_not
  have hzu_not : s(z, u) ∉ q2.edges := by
    simp only [q2, Walk.edges_cons, List.mem_cons, not_or]
    refine ⟨?_, ?_⟩
    · intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact G.ne_of_adj huz h1.symm
      · exact hzw h1
    · intro hmem
      exact not_mem_edges_of_not_mem_support q hu_not s(z, u) hmem (by simp)
  have hnodup_edges : (Walk.cons huz.symm q2).edges.Nodup := by
    rw [Walk.edges_cons, List.nodup_cons]
    exact ⟨hzu_not, hq2_path.edges_nodup⟩
  exact ⟨⟨⟨hnodup_edges⟩, by simp⟩,
    by rw [Walk.support_cons, List.tail_cons]; exact hq2_path.support_nodup⟩

/- ### 2. Forest Path Decomposition Theorem -/

private lemma longest_path_endpoint_deg_one {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hacyc : G.IsAcyclic)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hlen : 1 ≤ p.length)
    (hmax : ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ p.length) :
    G.degree u = 1 := by
  cases p with
  | nil => simp at hlen
  | @cons _ w _ huv q =>
    have hnodup : (u :: q.support).Nodup := hp.support_nodup
    rw [List.nodup_cons] at hnodup
    have hq_path : q.IsPath := hp.of_cons
    have hnei : G.neighborFinset u = {w} := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro huz
        by_contra hzw
        by_cases hzs : z ∈ q.support
        · let q1 := q.takeUntil z hzs
          have hq1_path : q1.IsPath := hq_path.takeUntil hzs
          have hu_not1 : u ∉ q1.support := fun h =>
            hnodup.1 (Walk.support_takeUntil_subset_support q hzs h)
          have hcyc := walk_isCycle_of_chord huv huz hzw q1 hq1_path hu_not1
          exact hacyc _ hcyc
        · have hz_not : z ∉ (Walk.cons huv q).support := by
            rw [Walk.support_cons, List.mem_cons]
            rintro (rfl | h)
            · exact G.loopless.irrefl z huz
            · exact hzs h
          have hlonger := hmax z v (Walk.cons huz.symm (Walk.cons huv q))
            (Walk.IsPath.cons hp hz_not)
          simp only [Walk.length_cons] at hlonger
          omega
      · rintro rfl; exact huv
    rw [SimpleGraph.degree, hnei, Finset.card_singleton]

open Classical in
private lemma degree_deleteEdges_path {V : Type} [Fintype V]
    (G : SimpleGraph V)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (x : V) :
    G.degree x = (G.deleteEdges {e | e ∈ p.edges}).degree x +
      p.edges.countP (fun e => decide (x ∈ e)) := by
  let G' := G.deleteEdges {e | e ∈ p.edges}
  let S1 : Finset V := (G.neighborFinset x).filter (fun y => s(x, y) ∉ p.edges)
  let S2 : Finset V := (G.neighborFinset x).filter (fun y => s(x, y) ∈ p.edges)
  have hsplit : (G.neighborFinset x).card = S1.card + S2.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext y; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro y hy1 hy2
      simp only [S1, S2, Finset.mem_filter] at hy1 hy2; exact hy1.2 hy2.2
  have hS1 : S1 = G'.neighborFinset x := by
    ext y
    simp only [S1, G', Finset.mem_filter, SimpleGraph.mem_neighborFinset,
      SimpleGraph.deleteEdges_adj]
    rfl
  have hS2 : S2.card = p.edges.countP (fun e => decide (x ∈ e)) := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hp.edges_nodup.filter _)]
    apply Finset.card_bij (fun y _ => s(x, y))
    · intro y hy
      simp only [S2, Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨hy.2, by simp⟩
    · intro y1 _ y2 _ hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · rw [← h1, h2]
    · intro e he
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at he
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp he.2
      have hadj : G.Adj x y := p.edges_subset_edgeSet he.1
      exact ⟨y, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr hadj, he.1⟩, rfl⟩
  rw [SimpleGraph.degree, SimpleGraph.degree, hsplit, hS1, hS2]

private lemma degree_congr {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    (i1 i2 : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v i1 = @SimpleGraph.degree V G v i2 := by
  cases Subsingleton.elim i1 i2; rfl

private lemma edgeFinset_card_congr {V : Type} [Fintype V] (G : SimpleGraph V)
    (i1 i2 : Fintype G.edgeSet) :
    (@SimpleGraph.edgeFinset V G i1).card = (@SimpleGraph.edgeFinset V G i2).card := by
  cases Subsingleton.elim i1 i2; rfl

open Classical in
private lemma forest_path_decomp {V : Type} [Fintype V] :
    ∀ (m : ℕ) (G : SimpleGraph V),
      G.edgeFinset.card ≤ m → G.IsAcyclic →
      HasPathDecomposition G ((Finset.univ.filter (fun v : V => Odd (G.degree v))).card / 2) := by
  intro m
  induction m with
  | zero =>
    intro G hm _
    have hempty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (by omega)
    have hodd0 : (Finset.univ.filter (fun v : V => Odd (G.degree v))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _
      have hdeg0 : G.degree v = 0 := by
        rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have he : s(v, w) ∈ G.edgeFinset := G.mem_edgeFinset.mpr ((G.mem_neighborFinset v w).mp hw)
        rw [hempty] at he; exact Finset.notMem_empty _ he
      rw [hdeg0]; decide
    rw [hodd0]
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun e he => ?_⟩
    have : e ∈ G.edgeFinset := G.mem_edgeFinset.mpr he
    rw [hempty] at this; exact False.elim (Finset.notMem_empty _ this)
  | succ m' ih =>
    intro G hm hacyc
    by_cases hempty : G.edgeFinset = ∅
    · have hodd0 : (Finset.univ.filter (fun v : V => Odd (G.degree v))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _
        have hdeg0 : G.degree v = 0 := by
          rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          have he : s(v, w) ∈ G.edgeFinset := G.mem_edgeFinset.mpr ((G.mem_neighborFinset v w).mp hw)
          rw [hempty] at he; exact Finset.notMem_empty _ he
        rw [hdeg0]; decide
      rw [hodd0]
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun e he => ?_⟩
      have : e ∈ G.edgeFinset := G.mem_edgeFinset.mpr he
      rw [hempty] at this; exact False.elim (Finset.notMem_empty _ this)
    · obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      rcases e0 with ⟨a0, b0⟩
      have hab0 : G.Adj a0 b0 := G.mem_edgeFinset.mp he0
      let P_len : ℕ → Prop := fun k => ∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ p.length = k
      have hP1 : P_len 1 := ⟨a0, b0, Walk.cons hab0 .nil,
        Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hab0]), rfl⟩
      have hlen_le : ∀ k, P_len k → k ≤ Fintype.card V := by
        rintro k ⟨u, v, p, hp, rfl⟩
        have h1 := hp.support_nodup.length_le_card
        rw [Walk.length_support] at h1
        omega
      let L := Nat.findGreatest P_len (Fintype.card V)
      have hL1 : 1 ≤ L := Nat.le_findGreatest (hlen_le 1 hP1) hP1
      have hPL : P_len L := Nat.findGreatest_spec (P := P_len) (m := 1) (hlen_le 1 hP1) hP1
      have hLmax : ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ L := by
        intro a b q hq
        exact Nat.le_findGreatest (hlen_le q.length ⟨a, b, q, hq, rfl⟩) ⟨a, b, q, hq, rfl⟩
      obtain ⟨u, v, p, hp, hplen⟩ := hPL
      have huv : u ≠ v := by
        intro heq; subst heq
        cases p with
        | nil => simp at hplen; omega
        | cons _ q =>
          have hn := hp.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hn
          exact hn.1 (Walk.end_mem_support q)
      have hdegu : G.degree u = 1 :=
        longest_path_endpoint_deg_one hacyc p hp (by omega)
          (fun a b q hq => by rw [hplen]; exact hLmax a b q hq)
      have hdegv : G.degree v = 1 :=
        longest_path_endpoint_deg_one hacyc p.reverse hp.reverse (by simp [hplen]; omega)
          (fun a b q hq => by simp [hplen]; exact hLmax a b q hq)
      let G' := G.deleteEdges {e | e ∈ p.edges}
      have hacyc' : G'.IsAcyclic := by
        intro w c hc
        exact hacyc (c.map (Hom.ofLE (G.deleteEdges_le _)))
          (hc.map Function.injective_id)
      have hlt_edges : G'.edgeFinset.card < G.edgeFinset.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e he => ?_, fun heq => ?_⟩
        · exact G.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono (G.deleteEdges_le _) (G'.mem_edgeFinset.mp he))
        · cases p with
          | nil => simp at hplen; omega
          | @cons _ w _ h_uw q =>
            have h1 : s(u, w) ∈ G.edgeFinset := G.mem_edgeFinset.mpr h_uw
            rw [← heq] at h1
            have h2 := G'.mem_edgeFinset.mp h1
            rw [SimpleGraph.edgeSet_deleteEdges] at h2
            exact h2.2 (by simp)
      have hodd_eq : Finset.univ.filter (fun x : V => Odd (G'.degree x)) =
          ((Finset.univ.filter (fun x : V => Odd (G.degree x))).erase u).erase v := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        have hd_raw := degree_deleteEdges_path G p hp x
        have hd : G.degree x = G'.degree x + p.edges.countP (fun e => decide (x ∈ e)) := by
          convert hd_raw using 2
        have hpar := count_incident_edges_parity x p hp
        by_cases hxu : x = u
        · subst hxu
          have hcnt_odd : (p.edges.countP (fun e => decide (x ∈ e))) % 2 = 1 := by
            rw [hpar, if_pos (by simp [huv])]
          have hdeg'0 : G'.degree x = 0 := by omega
          simp [hdeg'0]
        · by_cases hxv : x = v
          · subst hxv
            have hcnt_odd : (p.edges.countP (fun e => decide (x ∈ e))) % 2 = 1 := by
              rw [hpar, if_pos (by simp [hxu])]
            have hdeg'0 : G'.degree x = 0 := by omega
            simp [hdeg'0]
          · have hcnt_ev : (p.edges.countP (fun e => decide (x ∈ e))) % 2 = 0 := by
              rw [hpar, if_neg (by simp [hxu, hxv])]
            simp only [ne_eq, hxv, hxu, not_false_eq_true, true_and]
            constructor <;> intro h <;> rcases h with ⟨t, ht⟩ <;> exact Nat.odd_iff.mpr (by omega)
      have hodd_card :
          (Finset.univ.filter (fun x : V => Odd (G'.degree x))).card + 2 =
            (Finset.univ.filter (fun x : V => Odd (G.degree x))).card := by
        rw [hodd_eq]
        have hu_mem : u ∈ Finset.univ.filter (fun x : V => Odd (G.degree x)) := by
          simp [hdegu, odd_one]
        have hv_mem : v ∈ (Finset.univ.filter (fun x : V => Odd (G.degree x))).erase u := by
          simp [huv.symm, hdegv, odd_one]
        have h1 := Finset.card_erase_add_one hv_mem
        have h2 := Finset.card_erase_add_one hu_mem
        omega
      have hm' : G'.edgeFinset.card ≤ m' := by omega
      have hdec_raw := ih G' (by convert hm' using 1; exact edgeFinset_card_congr G' _ _) hacyc'
      have hdec' : HasPathDecomposition G'
          ((Finset.univ.filter (fun x : V => Odd (G'.degree x))).card / 2) := by
        convert hdec_raw using 2
        congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Iff.of_eq (congrArg Odd (degree_congr G' x _ _))
      have hdiv : (Finset.univ.filter (fun x : V => Odd (G'.degree x))).card / 2 + 1 =
          (Finset.univ.filter (fun x : V => Odd (G.degree x))).card / 2 := by omega
      rw [← hdiv]
      exact hasPathDecomp_add_path p hp hdec'

/- ### 3. Connected Unicyclic Graphs (`|E(G)| ≤ |V|`) -/

private lemma connected_deleteEdge_of_alt_walk {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u w : V} (q : (G.deleteEdges {s(u, w)}).Walk u w) :
    (G.deleteEdges {s(u, w)}).Connected := by
  have hreach_uw : (G.deleteEdges {s(u, w)}).Reachable u w := ⟨q⟩
  have hreach_step : ∀ {a b : V}, G.Adj a b → (G.deleteEdges {s(u, w)}).Reachable a b := by
    intro a b hab
    by_cases he : s(a, b) = s(u, w)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hreach_uw
      · exact hreach_uw.symm
    · exact Adj.reachable (by rw [SimpleGraph.deleteEdges_adj]; exact ⟨hab, he⟩)
  have : Nonempty V := hconn.nonempty
  refine ⟨fun a b => ?_⟩
  obtain ⟨p⟩ := hconn a b
  induction p with
  | nil => exact Reachable.refl _
  | cons hab _ ih => exact (hreach_step hab).trans ih

private lemma card_odd_even {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Even (Finset.univ.filter (fun v : V => Odd (G.degree v))).card := by
  have hhand : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hmod : (∑ v : V, G.degree v) % 2 =
      (Finset.univ.filter (fun v : V => Odd (G.degree v))).card % 2 := by
    have h1 : ∀ v : V, G.degree v % 2 = if Odd (G.degree v) then 1 else 0 := by
      intro v
      by_cases h : Odd (G.degree v)
      · rw [if_pos h]; exact Nat.odd_iff.mp h
      · rw [if_neg h]; exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp h)
    calc
      (∑ v : V, G.degree v) % 2 = (∑ v : V, G.degree v % 2) % 2 := by
        rw [Finset.sum_nat_mod]
      _ = (∑ v : V, if Odd (G.degree v) then 1 else 0) % 2 := by
        congr 1; exact Finset.sum_congr rfl fun v _ => h1 v
      _ = (Finset.univ.filter (fun v : V => Odd (G.degree v))).card % 2 := by
        rw [Finset.sum_boole]; simp
  rw [Nat.even_iff, ← hmod, hhand]
  omega

private lemma connected_card_le_edges_add_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 := by
  -- Use spanning tree from Mathlib or minimal connected subgraph induction on edge count
  induction hm : G.edgeFinset.card using Nat.strong_induction_on generalizing G with
  | h m ih =>
    by_cases hacyc : G.IsAcyclic
    · have htree : G.IsTree := ⟨hconn, hacyc⟩
      have hcard := htree.card_edgeFinset
      omega
    · unfold IsAcyclic at hacyc
      push Not at hacyc
      obtain ⟨v0, c, hc⟩ := hacyc
      cases c with
      | nil => exact absurd rfl hc.ne_nil
      | @cons _ v1 _ h01 q =>
        have hnot : s(v0, v1) ∉ q.edges := by
          have hn := hc.edges_nodup
          rw [Walk.edges_cons, List.nodup_cons] at hn
          exact hn.1
        let G' := G.deleteEdges {s(v0, v1)}
        let q' : G'.Walk v1 v0 := q.transfer G' fun e he => by
          rw [SimpleGraph.edgeSet_deleteEdges]
          refine ⟨q.edges_subset_edgeSet he, ?_⟩
          intro hEq; rw [Set.mem_singleton_iff] at hEq; subst hEq; exact hnot he
        have hconn' : G'.Connected := connected_deleteEdge_of_alt_walk hconn q'.reverse
        have hlt : G'.edgeFinset.card < G.edgeFinset.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun e he => G.mem_edgeFinset.mpr
            (SimpleGraph.edgeSet_mono (G.deleteEdges_le _) (G'.mem_edgeFinset.mp he)),
            fun heq => ?_⟩
          have h1 : s(v0, v1) ∈ G.edgeFinset := G.mem_edgeFinset.mpr h01
          rw [← heq] at h1
          have h2 := G'.mem_edgeFinset.mp h1
          rw [SimpleGraph.edgeSet_deleteEdges] at h2
          exact h2.2 rfl
        have := ih G'.edgeFinset.card (by omega) G' hconn' rfl
        omega

open Classical in
private lemma sparse_gallai {V : Type} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hsparse : G.edgeSet.ncard ≤ Fintype.card V) :
    ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m := by
  have hedg : G.edgeFinset.card ≤ Fintype.card V := by
    rwa [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hsparse
  by_cases hacyc : G.IsAcyclic
  · refine ⟨(Finset.univ.filter (fun v : V => Odd (G.degree v))).card / 2, ?_,
      forest_path_decomp G.edgeFinset.card G le_rfl hacyc⟩
    have hle : (Finset.univ.filter (fun v : V => Odd (G.degree v))).card ≤ Fintype.card V := by
      simpa using Finset.card_filter_le (Finset.univ : Finset V) (fun v => Odd (G.degree v))
    omega
  · unfold IsAcyclic at hacyc
    push Not at hacyc
    obtain ⟨v0, c, hc⟩ := hacyc
    have hlen3 : 3 ≤ c.length := hc.three_le_length
    cases c with
    | nil => simp at hlen3
    | @cons _ v1 _ h01 q1 =>
      cases q1 with
      | nil => simp at hlen3
      | @cons _ v2 _ h12 q2 =>
        have hnodup_edges := hc.edges_nodup
        simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup_edges
        have hnodup_tail := hc.support_nodup
        simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hnodup_tail
        have hv12 : v1 ≠ v2 := G.ne_of_adj h12
        have hv01 : v0 ≠ v1 := G.ne_of_adj h01
        have hv20 : v2 ≠ v0 := by
          cases q2 with
          | nil => simp at hlen3
          | cons h23 q3 =>
            have hlast : v0 ∈ q3.support := Walk.end_mem_support q3
            have hn2 := hnodup_tail.2
            rw [Walk.support_cons, List.nodup_cons] at hn2
            intro heq; subst heq
            exact hn2.1 hlast
        -- Choose edge e on cycle so that v2 has even degree in G' = G.deleteEdges {e}
        have hchoose : ∃ a b : V, ∃ hab : G.Adj a b,
            (G.deleteEdges {s(a, b)}).Connected ∧
            Even ((G.deleteEdges {s(a, b)}).degree v2) := by
          by_cases hev2 : Even (G.degree v2)
          · refine ⟨v0, v1, h01, ?_, ?_⟩
            · let G' := G.deleteEdges {s(v0, v1)}
              let alt : G'.Walk v1 v0 := (Walk.cons h12 q2).transfer G' fun e he => by
                rw [SimpleGraph.edgeSet_deleteEdges]
                refine ⟨(Walk.cons h12 q2).edges_subset_edgeSet he, ?_⟩
                intro hEq; rw [Set.mem_singleton_iff] at hEq; subst hEq
                simp only [Walk.edges_cons, List.mem_cons] at he
                rcases he with he1 | he2
                · exact hnodup_edges.1.1 he1
                · exact hnodup_edges.1.2 he2
              exact connected_deleteEdge_of_alt_walk hconn alt.reverse
            · have hp01 : (Walk.cons h01 .nil).IsPath :=
                Walk.IsPath.cons Walk.IsPath.nil (by simp [hv01])
              have hd := degree_deleteEdges_path G (Walk.cons h01 .nil) hp01 v2
              have hnot : v2 ∉ s(v0, v1) := by
                intro hm; rcases Sym2.mem_iff.mp hm with rfl | rfl
                · exact hv20 rfl
                · exact hv12 rfl
              have hdeg_eq : (G.deleteEdges {e | e ∈ (Walk.cons h01 .nil).edges}).degree v2 =
                  (G.deleteEdges {s(v0, v1)}).degree v2 := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree,
                  ← SimpleGraph.card_neighborFinset_eq_degree]
                congr 1; ext w
                rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
                  SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj]
                simp
              rw [hdeg_eq] at hd
              simp only [Walk.edges_cons, Walk.edges_nil, List.countP_cons, List.countP_nil,
                hnot, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero] at hd
              rwa [← hd]
          · refine ⟨v1, v2, h12, ?_, ?_⟩
            · let G' := G.deleteEdges {s(v1, v2)}
              let alt : G'.Walk v2 v1 := (q2.append (Walk.cons h01 .nil)).transfer G' fun e he => by
                rw [SimpleGraph.edgeSet_deleteEdges]
                refine ⟨(q2.append (Walk.cons h01 .nil)).edges_subset_edgeSet he, ?_⟩
                intro hEq; rw [Set.mem_singleton_iff] at hEq; subst hEq
                rw [Walk.edges_append, List.mem_append] at he
                rcases he with he1 | he2
                · exact hnodup_edges.2.1 he1
                · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he2
                  exact hnodup_edges.1.1 he2.symm
              exact connected_deleteEdge_of_alt_walk hconn alt.reverse
            · have hp12 : (Walk.cons h12 .nil).IsPath :=
                Walk.IsPath.cons Walk.IsPath.nil (by simp [hv12])
              have hd := degree_deleteEdges_path G (Walk.cons h12 .nil) hp12 v2
              have hmem : v2 ∈ s(v1, v2) := by simp
              have hdeg_eq : (G.deleteEdges {e | e ∈ (Walk.cons h12 .nil).edges}).degree v2 =
                  (G.deleteEdges {s(v1, v2)}).degree v2 := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree,
                  ← SimpleGraph.card_neighborFinset_eq_degree]
                congr 1; ext w
                rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
                  SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj]
                simp
              rw [hdeg_eq] at hd
              simp only [Walk.edges_cons, Walk.edges_nil, List.countP_cons, List.countP_nil,
                hmem, decide_true, ↓reduceIte] at hd
              have hodd2 : Odd (G.degree v2) := Nat.not_even_iff_odd.mp hev2
              rcases hodd2 with ⟨t, ht⟩
              exact ⟨t, by omega⟩
        obtain ⟨a, b, hab, hconn', hev2'⟩ := hchoose
        let G' := G.deleteEdges {s(a, b)}
        have hedg' : G'.edgeFinset.card + 1 = G.edgeFinset.card := by
          have hmem : s(a, b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hab
          have heq : G'.edgeFinset = G.edgeFinset.erase s(a, b) := by
            ext e
            simp only [G', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
              Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase, and_comm]
          rw [heq]
          exact Finset.card_erase_add_one hmem
        have hacyc' : G'.IsAcyclic := by
          by_contra hnot
          unfold IsAcyclic at hnot
          push Not at hnot
          obtain ⟨w0, c', hc'⟩ := hnot
          cases c' with
          | nil => exact absurd rfl hc'.ne_nil
          | @cons _ w1 _ hw01 qw =>
            have hnotw : s(w0, w1) ∉ qw.edges := by
              have hn := hc'.edges_nodup
              rw [Walk.edges_cons, List.nodup_cons] at hn
              exact hn.1
            let G'' := G'.deleteEdges {s(w0, w1)}
            let qw' : G''.Walk w1 w0 := qw.transfer G'' fun e he => by
              rw [SimpleGraph.edgeSet_deleteEdges]
              refine ⟨qw.edges_subset_edgeSet he, ?_⟩
              intro hEq; rw [Set.mem_singleton_iff] at hEq; subst hEq; exact hnotw he
            have hconn'' : G''.Connected := connected_deleteEdge_of_alt_walk hconn' qw'.reverse
            have hedg'' : G''.edgeFinset.card + 1 = G'.edgeFinset.card := by
              have hmem : s(w0, w1) ∈ G'.edgeFinset := G'.mem_edgeFinset.mpr hw01
              have heq : G''.edgeFinset = G'.edgeFinset.erase s(w0, w1) := by
                ext e
                simp only [G'', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
                  Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase, and_comm]
              rw [heq]
              exact Finset.card_erase_add_one hmem
            have hge := connected_card_le_edges_add_one G'' hconn''
            omega
        have hdec_raw := forest_path_decomp G'.edgeFinset.card G'
          (le_of_eq (congrArg Finset.card (by ext e; simp [SimpleGraph.mem_edgeFinset]))) hacyc'
        have hdec' : HasPathDecomposition G'
            ((Finset.univ.filter (fun v : V => Odd (G'.degree v))).card / 2) := by
          convert hdec_raw using 2
          congr 1
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          apply Iff.of_eq; congr 2; ext w
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        have hlt_odd : (Finset.univ.filter (fun v : V => Odd (G'.degree v))).card < Fintype.card V := by
          have hsub : Finset.univ.filter (fun v : V => Odd (G'.degree v)) ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_univ _, fun heq => ?_⟩
            have hmem : v2 ∈ Finset.univ.filter (fun v : V => Odd (G'.degree v)) := by
              rw [heq]; exact Finset.mem_univ v2
            rw [Finset.mem_filter] at hmem
            exact Nat.not_even_iff_odd.mpr hmem.2 hev2'
          simpa using Finset.card_lt_card hsub
        have heven_odd : Even (Finset.univ.filter (fun v : V => Odd (G'.degree v))).card :=
          card_odd_even G'
        have hp_ab : (Walk.cons hab .nil).IsPath :=
          Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hab])
        have hdel_eq : G.deleteEdges {e | e ∈ (Walk.cons hab .nil).edges} = G' := by
          congr 1; ext e; simp
        refine ⟨(Finset.univ.filter (fun v : V => Odd (G'.degree v))).card / 2 + 1, ?_, ?_⟩
        · rcases heven_odd with ⟨t, ht⟩; omega
        · exact hasPathDecomp_add_path (Walk.cons hab .nil) hp_ab (hdel_eq.symm ▸ hdec')

/- ### 4. Walecki's Zigzag Hamiltonian Path Decomposition of `K_{2k}` -/

private def zig (k : ℕ) (hk : 0 < k) (j : Fin k) (t : ℕ) : Fin (2 * k) :=
  ⟨(j.1 + if t % 2 = 0 then (2 * k - (t / 2) % (2 * k)) else (t / 2 + 1)) % (2 * k),
    Nat.mod_lt _ (by omega)⟩

private lemma mod_eq_ite {M u : ℕ} (hu : u < 2 * M) :
    u % M = if u < M then u else u - M := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have h1 : u = M + (u - M) := by omega
    conv_lhs => rw [h1]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma mod_add_cancel {M a x y : ℕ} (ha : a < M) (hx : x < M) (hy : y < M)
    (h : (a + x) % M = (a + y) % M) : x = y := by
  rw [mod_eq_ite (by omega), mod_eq_ite (by omega)] at h
  split_ifs at h <;> omega

private lemma zig_inj {k : ℕ} (hk : 0 < k) (j : Fin k) {t1 t2 : ℕ}
    (ht1 : t1 < 2 * k) (ht2 : t2 < 2 * k) (heq : zig k hk j t1 = zig k hk j t2) :
    t1 = t2 := by
  have hv := congrArg Fin.val heq
  dsimp only [zig] at hv
  have h1 : t1 / 2 < k := by omega
  have h2 : t2 / 2 < k := by omega
  have hm1 : (t1 / 2) % (2 * k) = t1 / 2 := Nat.mod_eq_of_lt (by omega)
  have hm2 : (t2 / 2) % (2 * k) = t2 / 2 := Nat.mod_eq_of_lt (by omega)
  rw [hm1, hm2] at hv
  by_cases hp1 : t1 % 2 = 0 <;> by_cases hp2 : t2 % 2 = 0
  · simp only [if_pos hp1, if_pos hp2] at hv
    rw [mod_eq_ite (by omega), mod_eq_ite (by omega)] at hv
    split_ifs at hv <;> omega
  · simp only [if_pos hp1, if_neg hp2] at hv
    rw [mod_eq_ite (by omega), mod_eq_ite (by omega)] at hv
    split_ifs at hv <;> omega
  · simp only [if_neg hp1, if_pos hp2] at hv
    rw [mod_eq_ite (by omega), mod_eq_ite (by omega)] at hv
    split_ifs at hv <;> omega
  · simp only [if_neg hp1, if_neg hp2] at hv
    rw [mod_eq_ite (by omega), mod_eq_ite (by omega)] at hv
    split_ifs at hv <;> omega

private lemma zig_adj {k : ℕ} (hk : 0 < k) (j : Fin k) {t : ℕ} (ht : t + 1 < 2 * k) :
    (⊤ : SimpleGraph (Fin (2 * k))).Adj (zig k hk j t) (zig k hk j (t + 1)) := by
  show zig k hk j t ≠ zig k hk j (t + 1)
  intro heq
  have := zig_inj hk j (by omega) ht heq
  omega

private def zigWalk {k : ℕ} (hk : 0 < k) (j : Fin k) :
    ∀ (t : ℕ) (ht : t < 2 * k),
      (⊤ : SimpleGraph (Fin (2 * k))).Walk (zig k hk j t) (zig k hk j (2 * k - 1))
  | t, ht =>
    if h : t + 1 < 2 * k then
      Walk.cons (zig_adj hk j h) (zigWalk hk j (t + 1) h)
    else
      have heq : t = 2 * k - 1 := by omega
      heq ▸ Walk.nil
termination_by t => 2 * k - 1 - t

private lemma zigWalk_support {k : ℕ} (hk : 0 < k) (j : Fin k) :
    ∀ (t : ℕ) (ht : t < 2 * k),
      (zigWalk hk j t ht).support =
        (List.range (2 * k - t)).map (fun d => zig k hk j (t + d)) := by
  intro t ht
  induction hrem : 2 * k - 1 - t generalizing t with
  | zero =>
    have heq : t = 2 * k - 1 := by omega
    subst heq
    unfold zigWalk
    rw [dif_neg (by omega)]
    have h1 : 2 * k - (2 * k - 1) = 1 := by omega
    rw [h1]
    simp
  | succ r ih =>
    have hlt : t + 1 < 2 * k := by omega
    unfold zigWalk
    rw [dif_pos hlt, Walk.support_cons, ih (t + 1) hlt (by omega)]
    have h1 : 2 * k - t = (2 * k - (t + 1)) + 1 := by omega
    rw [h1, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro d _
    simp only [Function.comp_def]
    congr 1
    omega

private lemma zigWalk_edges {k : ℕ} (hk : 0 < k) (j : Fin k) :
    ∀ (t : ℕ) (ht : t < 2 * k) (e : Sym2 (Fin (2 * k))),
      e ∈ (zigWalk hk j t ht).edges ↔
        ∃ s : ℕ, t ≤ s ∧ s + 1 < 2 * k ∧ e = s(zig k hk j s, zig k hk j (s + 1)) := by
  intro t ht e
  induction hrem : 2 * k - 1 - t generalizing t with
  | zero =>
    have heq : t = 2 * k - 1 := by omega
    subst heq
    unfold zigWalk
    rw [dif_neg (by omega)]
    simp only [Walk.edges_nil, List.not_mem_nil, false_iff, not_exists, not_and]
    intro s hs1 hs2; omega
  | succ r ih =>
    have hlt : t + 1 < 2 * k := by omega
    unfold zigWalk
    rw [dif_pos hlt, Walk.edges_cons, List.mem_cons, ih (t + 1) hlt (by omega)]
    constructor
    · rintro (rfl | ⟨s, hs1, hs2, rfl⟩)
      · exact ⟨t, le_rfl, hlt, rfl⟩
      · exact ⟨s, by omega, hs2, rfl⟩
    · rintro ⟨s, hs1, hs2, rfl⟩
      rcases eq_or_lt_of_le hs1 with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr ⟨s, by omega, hs2, rfl⟩

private lemma zig_edge_sum {k : ℕ} (hk : 0 < k) (j : Fin k) {s : ℕ} (hs : s + 1 < 2 * k) :
    ((zig k hk j s).1 + (zig k hk j (s + 1)).1) % (2 * k) =
      if s % 2 = 0 then 2 * j.1 + 1 else 2 * j.1 := by
  dsimp only [zig]
  have hm1 : (s / 2) % (2 * k) = s / 2 := Nat.mod_eq_of_lt (by omega)
  have hm2 : ((s + 1) / 2) % (2 * k) = (s + 1) / 2 := Nat.mod_eq_of_lt (by omega)
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, hm1, hm2]
  by_cases hev : s % 2 = 0
  · have hodd : ¬ (s + 1) % 2 = 0 := by omega
    have hdiv : (s + 1) / 2 = s / 2 := by omega
    simp only [if_pos hev, if_neg hodd, hdiv]
    have hsum : j.1 + (2 * k - s / 2) + (j.1 + (s / 2 + 1)) = 2 * k + (2 * j.1 + 1) := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · have hev2 : (s + 1) % 2 = 0 := by omega
    have hdiv : (s + 1) / 2 = s / 2 + 1 := by omega
    simp only [if_neg hev, if_pos hev2, hdiv]
    have hsum : j.1 + (s / 2 + 1) + (j.1 + (2 * k - (s / 2 + 1))) = 2 * k + 2 * j.1 := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma complete_even_path_decomp {k : ℕ} (hk : 0 < k) :
    HasPathDecomposition (⊤ : SimpleGraph (Fin (2 * k))) k := by
  refine ⟨fun j => ⟨zig k hk j 0, zig k hk j (2 * k - 1), zigWalk hk j 0 (by omega)⟩, ?_, ?_⟩
  · intro j
    rw [Walk.isPath_def, zigWalk_support]
    have h1 : 2 * k - 0 = 2 * k := Nat.sub_zero _
    rw [h1]
    apply List.Nodup.map_on
    · intro d1 hd1 d2 hd2 hEq
      rw [List.mem_range] at hd1 hd2
      have := zig_inj hk j (by omega) (by omega) hEq
      omega
    · exact List.nodup_range
  · intro e he
    rcases e with ⟨a, b⟩
    have hab : a ≠ b := he
    let S := (a.1 + b.1) % (2 * k)
    have hSlt : S < 2 * k := Nat.mod_lt _ (by omega)
    let j0 : Fin k := ⟨S / 2, by omega⟩
    have huniq_j : ∀ j : Fin k, s(a, b) ∈ (zigWalk hk j 0 (by omega)).edges → j = j0 := by
      intro j hmem
      rw [zigWalk_edges] at hmem
      rcases hmem with ⟨s, _, hs, hEq⟩
      have hsum_eq : (a.1 + b.1) % (2 * k) = ((zig k hk j s).1 + (zig k hk j (s + 1)).1) % (2 * k) := by
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rw [Nat.add_comm]
      rw [zig_edge_sum hk j hs] at hsum_eq
      apply Fin.ext
      dsimp only [j0, S]
      split_ifs at hsum_eq <;> omega
    refine ⟨j0, ?_, huniq_j⟩
    dsimp only
    rw [zigWalk_edges]
    -- Find s with s(a, b) = s(zig j0 s, zig j0 (s + 1))
    -- Every vertex of Fin (2 * k) is zig j0 t for some t < 2 * k (since zig is injective on Fin (2*k))
    have hsurj : ∀ x : Fin (2 * k), ∃ t < 2 * k, zig k hk j0 t = x := by
      let f : Fin (2 * k) → Fin (2 * k) := fun t => zig k hk j0 t.1
      have hinj : Function.Injective f := fun t1 t2 h => Fin.ext (zig_inj hk j0 t1.isLt t2.isLt h)
      have hbij := Finite.injective_iff_surjective.mp hinj
      intro x
      obtain ⟨t, ht⟩ := hbij x
      exact ⟨t.1, t.isLt, ht⟩
    obtain ⟨ta, hta, hza⟩ := hsurj a
    by_cases hS : S % 2 = 1
    · -- S = 2 * j0 + 1; pair is {2*r, 2*r + 1}
      let r := ta / 2
      have hr : 2 * r + 1 < 2 * k := by omega
      have hsum := zig_edge_sum hk j0 hr
      have hev : (2 * r) % 2 = 0 := by omega
      rw [if_pos hev] at hsum
      have hS_eq : S = 2 * j0.1 + 1 := by dsimp [j0, S]; omega
      refine ⟨2 * r, Nat.zero_le _, hr, ?_⟩
      by_cases hta_ev : ta % 2 = 0
      · have hta_eq : ta = 2 * r := by omega
        rw [hta_eq] at hza
        have hzb : zig k hk j0 (2 * r + 1) = b := by
          apply Fin.ext
          have ha_val : (zig k hk j0 (2 * r)).1 = a.1 := congrArg Fin.val hza
          exact mod_add_cancel a.isLt (zig k hk j0 (2 * r + 1)).isLt b.isLt
            (by rw [← ha_val, hsum, ← hS_eq, ha_val])
        rw [hza, hzb]
      · have hta_eq : ta = 2 * r + 1 := by omega
        rw [hta_eq] at hza
        have hzb : zig k hk j0 (2 * r) = b := by
          apply Fin.ext
          have ha_val : (zig k hk j0 (2 * r + 1)).1 = a.1 := congrArg Fin.val hza
          exact mod_add_cancel a.isLt (zig k hk j0 (2 * r)).isLt b.isLt
            (by rw [Nat.add_comm a.1 (zig k hk j0 (2 * r)).1, ← ha_val, hsum, ← hS_eq, ha_val])
        rw [hza, hzb]; exact Sym2.eq_swap
    · -- S = 2 * j0; ta cannot be 0 or 2*k - 1 (since those satisfy 2*zig = 2*j0 mod 2k, forcing a = b)
      have hS_eq : S = 2 * j0.1 := by dsimp [j0, S]; omega
      have hta_ne0 : ta ≠ 0 := by
        intro h0; subst h0
        have ha_val : a.1 = j0.1 := by
          rw [← hza]; dsimp [zig]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hb_val : b.1 = j0.1 := by
          dsimp [S] at hS_eq
          have := b.isLt; have := j0.isLt
          rw [ha_val, mod_eq_ite (by omega)] at hS_eq
          split_ifs at hS_eq <;> omega
        exact hab (Fin.ext (by omega))
      have hta_ne_last : ta ≠ 2 * k - 1 := by
        intro hl; subst hl
        have ha_val : a.1 = j0.1 + k := by
          rw [← hza]; dsimp [zig]
          have hodd : ¬ (2 * k - 1) % 2 = 0 := by omega
          have hdiv : (2 * k - 1) / 2 = k - 1 := by omega
          rw [if_neg hodd, hdiv]
          have : j0.1 + (k - 1 + 1) = j0.1 + k := by omega
          rw [this]; exact Nat.mod_eq_of_lt (by omega)
        have hb_val : b.1 = j0.1 + k := by
          dsimp [S] at hS_eq
          have := b.isLt; have := j0.isLt
          rw [ha_val, mod_eq_ite (by omega)] at hS_eq
          split_ifs at hS_eq <;> omega
        exact hab (Fin.ext (by omega))
      let s := if ta % 2 = 1 then ta else ta - 1
      have hs_odd : s % 2 = 1 := by dsimp [s]; split_ifs <;> omega
      have hs_lt : s + 1 < 2 * k := by dsimp [s]; split_ifs <;> omega
      have hsum := zig_edge_sum hk j0 hs_lt
      rw [if_neg (by omega : ¬ s % 2 = 0)] at hsum
      refine ⟨s, Nat.zero_le _, hs_lt, ?_⟩
      by_cases hta_odd : ta % 2 = 1
      · have hta_eq : ta = s := by dsimp [s]; rw [if_pos hta_odd]
        rw [hta_eq] at hza
        have hzb : zig k hk j0 (s + 1) = b := by
          apply Fin.ext
          have ha_val : (zig k hk j0 s).1 = a.1 := congrArg Fin.val hza
          exact mod_add_cancel a.isLt (zig k hk j0 (s + 1)).isLt b.isLt
            (by rw [← ha_val, hsum, ← hS_eq, ha_val])
        rw [hza, hzb]
      · have hta_eq : ta = s + 1 := by dsimp [s]; rw [if_neg hta_odd]; omega
        rw [hta_eq] at hza
        have hzb : zig k hk j0 s = b := by
          apply Fin.ext
          have ha_val : (zig k hk j0 (s + 1)).1 = a.1 := congrArg Fin.val hza
          exact mod_add_cancel a.isLt (zig k hk j0 s).isLt b.isLt
            (by rw [Nat.add_comm a.1 (zig k hk j0 s).1, ← ha_val, hsum, ← hS_eq, ha_val])
        rw [hza, hzb]; exact Sym2.eq_swap

private lemma complete_even_gallai {V : Type} [Fintype V] (hconn : (⊤ : SimpleGraph V).Connected)
    (heven : Even (Fintype.card V)) :
    ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition (⊤ : SimpleGraph V) m := by
  rcases heven with ⟨k, hk_eq⟩
  have hcard : Fintype.card V = 2 * k := by omega
  have hk_pos : 0 < k := by
    obtain ⟨v0⟩ := hconn.nonempty
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v0⟩
    omega
  let e : Fin (2 * k) ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let iso : (⊤ : SimpleGraph (Fin (2 * k))) ≃g (⊤ : SimpleGraph V) :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [SimpleGraph.top_adj] }
  obtain ⟨P, hP_path, hP_part⟩ := complete_even_path_decomp hk_pos
  refine ⟨k, by omega, fun j => ⟨e (P j).1, e (P j).2.1, (P j).2.2.map iso.toHom⟩, ?_, ?_⟩
  · intro j
    exact (hP_path j).map e.injective
  · intro ed hed
    rcases ed with ⟨u, v⟩
    have huv : u ≠ v := hed
    have hne : e.symm u ≠ e.symm v := fun h => huv (e.symm.injective h)
    obtain ⟨j, hj_mem, hj_uniq⟩ := hP_part s(e.symm u, e.symm v) hne
    refine ⟨j, ?_, ?_⟩
    · dsimp only
      rw [Walk.edges_map, List.mem_map]
      refine ⟨s(e.symm u, e.symm v), hj_mem, ?_⟩
      simp [iso]
    · intro j' hj'
      dsimp only at hj'
      rw [Walk.edges_map, List.mem_map] at hj'
      rcases hj' with ⟨e0, he0, hEq⟩
      have he0_eq : e0 = s(e.symm u, e.symm v) := by
        rcases e0 with ⟨a, b⟩
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ha : a = e.symm u := e.injective (by simpa [iso] using h1)
          have hb : b = e.symm v := e.injective (by simpa [iso] using h2)
          rw [ha, hb]
        · have ha : a = e.symm v := e.injective (by simpa [iso] using h1)
          have hb : b = e.symm u := e.injective (by simpa [iso] using h2)
          rw [ha, hb]; exact Sym2.eq_swap
      subst he0_eq
      exact hj_uniq j' he0

private lemma main_aux : OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H2_R1.H1 := by
  intro V _ G hconn _ hcase
  rcases hcase with hsparse | ⟨rfl, heven⟩
  · exact sparse_gallai G hconn hsparse
  · exact complete_even_gallai hconn heven

end OMA.P_opg_decomposing_a_connected_graph_into_paths_R2_H2_R1_H1

theorem OMA.solution : OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H2_R1.H1 :=
  OMA.P_opg_decomposing_a_connected_graph_into_paths_R2_H2_R1_H1.main_aux
