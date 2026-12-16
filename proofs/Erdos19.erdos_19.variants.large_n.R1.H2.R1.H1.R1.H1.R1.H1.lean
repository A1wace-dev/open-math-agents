import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1_H1_R1

-- Problem: Step H1 of Erdos19.erdos_19.variants.large_n.R1.H2.R1.H1.R1.H1.R1
-- Credit: @A1wace-dev
-- Deterministic n-coloring of any linear-space subfamily S with a line L satisfying
-- 2 * n <= 3 * |L| + 2:
--   1. Assign color c0 to L (if in S) and greedily color all non-crossing blocks
--      (those B != L with |B \ L| >= 2) in decreasing order of |B \ L| using Fin n \ {c0}.
--   2. Color the remaining crossing 2-edges one vertex y in L^c at a time using
--      Hall's marriage theorem (Finset.all_card_le_biUnion_card_iff_exists_injective).

open Filter Finset

namespace Erdos19LargeLineProof

private lemma card_inter_le_one {n : ℕ} {K : Finset (Finset (Fin n))}
    (hunique : ∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A)
    {A B : Finset (Fin n)} (hA : A ∈ K) (hB : B ∈ K) (hne : A ≠ B) :
    (A ∩ B).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  by_contra hij
  obtain ⟨C, _, hCuniq⟩ := hunique i j hij
  have h1 : A = C := hCuniq A ⟨hA, (Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hj).1⟩
  have h2 : B = C := hCuniq B ⟨hB, (Finset.mem_inter.mp hi).2, (Finset.mem_inter.mp hj).2⟩
  exact hne (h1.trans h2.symm)

private lemma not_mem_of_two_mem {n : ℕ} {K : Finset (Finset (Fin n))}
    (hunique : ∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A)
    {A B : Finset (Fin n)} (hA : A ∈ K) (hB : B ∈ K) (hne : A ≠ B)
    {i j : Fin n} (hij : i ≠ j) (hiA : i ∈ A) (hiB : i ∈ B) (hjA : j ∈ A) :
    j ∉ B := by
  intro hjB
  have hle := card_inter_le_one hunique hA hB hne
  have heq := Finset.card_le_one.mp hle i (Finset.mem_inter.mpr ⟨hiA, hiB⟩)
    j (Finset.mem_inter.mpr ⟨hjA, hjB⟩)
  exact hij heq

private lemma card_mul_le_of_pairwiseDisjoint {α β : Type*} [DecidableEq β]
    (F : Finset α) (U : Finset β) (g : α → Finset β) (d : ℕ)
    (hsub : ∀ a ∈ F, g a ⊆ U)
    (hcard : ∀ a ∈ F, d ≤ (g a).card)
    (hdisj : (F : Set α).PairwiseDisjoint g) :
    F.card * d ≤ U.card := by
  calc
    F.card * d = ∑ _a ∈ F, d := by simp
    _ ≤ ∑ a ∈ F, (g a).card := Finset.sum_le_sum hcard
    _ = (F.biUnion g).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.card := Finset.card_le_card (Finset.biUnion_subset.mpr hsub)

private def ValidPartial {n : ℕ} (L : Finset (Fin n)) (c₀ : Fin n)
    (P : Finset (Finset (Fin n))) (c : Finset (Fin n) → Fin n) : Prop :=
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) ∧
  (∀ A ∈ P, A ≠ L → c A ≠ c₀) ∧
  c L = c₀

private lemma sdiff_card_ge_one {n : ℕ} {K : Finset (Finset (Fin n))}
    (hcard : ∀ A ∈ K, 2 ≤ A.card)
    (hunique : ∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A)
    {L A : Finset (Fin n)} (hL : L ∈ K) (hA : A ∈ K) (hne : A ≠ L) :
    1 ≤ (A \ L).card := by
  have hinter : (A ∩ L).card ≤ 1 := card_inter_le_one hunique hA hL hne
  have hsum : (A ∩ L).card + (A \ L).card = A.card := Finset.card_inter_add_card_sdiff A L
  have hAc : 2 ≤ A.card := hcard A hA
  omega

private lemma cross_eq_pair {n : ℕ} {K : Finset (Finset (Fin n))}
    (hcard : ∀ A ∈ K, 2 ≤ A.card)
    (hunique : ∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A)
    {L B : Finset (Fin n)} (hL : L ∈ K) (hB : B ∈ K) (hne : B ≠ L)
    (hlt : (B \ L).card < 2) :
    ∃ x ∈ L, ∃ y ∈ Finset.univ \ L, B = {x, y} := by
  have hinter : (B ∩ L).card ≤ 1 := card_inter_le_one hunique hB hL hne
  have hsum : (B ∩ L).card + (B \ L).card = B.card := Finset.card_inter_add_card_sdiff B L
  have hBc : 2 ≤ B.card := hcard B hB
  have h1 : (B ∩ L).card = 1 := by omega
  have h2 : (B \ L).card = 1 := by omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h2
  have hxmem : x ∈ B ∩ L := hx ▸ Finset.mem_singleton_self x
  have hymem : y ∈ B \ L := hy ▸ Finset.mem_singleton_self y
  refine ⟨x, (Finset.mem_inter.mp hxmem).2, y, ?_, ?_⟩
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, (Finset.mem_sdiff.mp hymem).2⟩
  · ext z
    by_cases hz : z ∈ L
    · constructor
      · intro hzB
        have : z ∈ ({x} : Finset (Fin n)) := hx ▸ Finset.mem_inter.mpr ⟨hzB, hz⟩
        simp only [Finset.mem_singleton] at this
        simp [this]
      · intro hzxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzxy
        rcases hzxy with rfl | rfl
        · exact (Finset.mem_inter.mp hxmem).1
        · exact False.elim ((Finset.mem_sdiff.mp hymem).2 hz)
    · constructor
      · intro hzB
        have : z ∈ ({y} : Finset (Fin n)) := hy ▸ Finset.mem_sdiff.mpr ⟨hzB, hz⟩
        simp only [Finset.mem_singleton] at this
        simp [this]
      · intro hzxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzxy
        rcases hzxy with rfl | rfl
        · exact False.elim (hz (Finset.mem_inter.mp hxmem).2)
        · exact (Finset.mem_sdiff.mp hymem).1

private lemma pair_eq_pair_left {n : ℕ} {L : Finset (Fin n)} {x₁ x₂ y : Fin n}
    (hx₁ : x₁ ∈ L) (hy : y ∉ L) (h : ({x₁, y} : Finset (Fin n)) = {x₂, y}) : x₁ = x₂ := by
  have hmem : x₁ ∈ ({x₂, y} : Finset (Fin n)) := h ▸ Finset.mem_insert_self x₁ {y}
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · rfl
  · exact False.elim (hy hx₁)

private lemma step1_neighbor_bound {n : ℕ} {K : Finset (Finset (Fin n))}
    (hunique : ∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A)
    {L B : Finset (Fin n)} (hL : L ∈ K) (hB : B ∈ K) (hBL : B ≠ L)
    (hL3 : 2 * n ≤ 3 * L.card + 2)
    (T : Finset (Finset (Fin n))) (hTK : T ⊆ K)
    (hBnotT : B ∉ T)
    (hge : ∀ A ∈ T, (B \ L).card ≤ (A \ L).card)
    (hs2 : 2 ≤ (B \ L).card) :
    (T.filter fun A => (A ∩ B).Nonempty).card < n - 1 := by
  let M : Finset (Fin n) := Finset.univ \ L
  let N : Finset (Finset (Fin n)) := T.filter fun A => (A ∩ B).Nonempty
  let s : ℕ := (B \ L).card
  have hLM : L.card + M.card = n := by
    have h1 := Finset.card_inter_add_card_sdiff (Finset.univ : Finset (Fin n)) L
    simpa [M] using h1
  have hM3 : 3 * M.card ≤ n + 2 := by omega
  have hBLsubM : B \ L ⊆ M := by
    intro z hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, (Finset.mem_sdiff.mp hz).2⟩
  have hMsdiff : (M \ B).card = M.card - s := by
    have h1 : M ∩ B = B \ L := by
      ext z
      simp [M, and_comm]
    have h2 := Finset.card_inter_add_card_sdiff M B
    rw [h1] at h2
    change s + (M \ B).card = M.card at h2
    omega
  have hNcover : N ⊆ (B ∩ L).biUnion (fun v => N.filter fun A => v ∈ A) ∪
      (B \ L).biUnion (fun y => N.filter fun A => y ∈ A) := by
    intro A hA
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hA).2
    have hvA : v ∈ A := (Finset.mem_inter.mp hv).1
    have hvB : v ∈ B := (Finset.mem_inter.mp hv).2
    by_cases hvL : v ∈ L
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨v, Finset.mem_inter.mpr ⟨hvB, hvL⟩, Finset.mem_filter.mpr ⟨hA, hvA⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨v, Finset.mem_sdiff.mpr ⟨hvB, hvL⟩, Finset.mem_filter.mpr ⟨hA, hvA⟩⟩)
  have hNcard : N.card ≤
      (∑ v ∈ B ∩ L, (N.filter fun A => v ∈ A).card) +
      (∑ y ∈ B \ L, (N.filter fun A => y ∈ A).card) := by
    calc
      N.card ≤ ((B ∩ L).biUnion (fun v => N.filter fun A => v ∈ A) ∪
          (B \ L).biUnion (fun y => N.filter fun A => y ∈ A)).card :=
        Finset.card_le_card hNcover
      _ ≤ ((B ∩ L).biUnion (fun v => N.filter fun A => v ∈ A)).card +
          ((B \ L).biUnion (fun y => N.filter fun A => y ∈ A)).card :=
        Finset.card_union_le _ _
      _ ≤ (∑ v ∈ B ∩ L, (N.filter fun A => v ∈ A).card) +
          (∑ y ∈ B \ L, (N.filter fun A => y ∈ A).card) :=
        Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
  have hboundL : ∀ v ∈ B ∩ L, (N.filter fun A => v ∈ A).card * s ≤ M.card - s := by
    intro v hv
    rw [← hMsdiff]
    refine card_mul_le_of_pairwiseDisjoint _ (M \ B) (fun A => A \ L) s ?_ ?_ ?_
    · intro A hA z hz
      have hAT : A ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
      have hvA : v ∈ A := (Finset.mem_filter.mp hA).2
      have hne : A ≠ B := fun heq => hBnotT (heq ▸ hAT)
      have hzL : z ∉ L := (Finset.mem_sdiff.mp hz).2
      have hvL : v ∈ L := (Finset.mem_inter.mp hv).2
      have hzv : v ≠ z := fun heq => hzL (heq ▸ hvL)
      have hznotB : z ∉ B := not_mem_of_two_mem hunique (hTK hAT) hB hne hzv
        hvA (Finset.mem_inter.mp hv).1 (Finset.mem_sdiff.mp hz).1
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzL⟩, hznotB⟩
    · intro A hA
      have hAT : A ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
      exact hge A hAT
    · intro A₁ hA₁ A₂ hA₂ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro z hz₁ hz₂
      have hA₁T : A₁ ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hA₁).1).1
      have hA₂T : A₂ ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hA₂).1).1
      have hvA₁ : v ∈ A₁ := (Finset.mem_filter.mp hA₁).2
      have hvA₂ : v ∈ A₂ := (Finset.mem_filter.mp hA₂).2
      have hzL : z ∉ L := (Finset.mem_sdiff.mp hz₁).2
      have hzv : v ≠ z := fun heq => hzL (heq ▸ (Finset.mem_inter.mp hv).2)
      exact not_mem_of_two_mem hunique (hTK hA₁T) (hTK hA₂T) hne hzv hvA₁ hvA₂
        (Finset.mem_sdiff.mp hz₁).1 (Finset.mem_sdiff.mp hz₂).1
  have hboundM : ∀ y ∈ B \ L, (N.filter fun A => y ∈ A).card * (s - 1) ≤ M.card - s := by
    intro y hy
    rw [← hMsdiff]
    refine card_mul_le_of_pairwiseDisjoint _ (M \ B) (fun A => (A \ L).erase y) (s - 1) ?_ ?_ ?_
    · intro A hA z hz
      have hAT : A ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
      have hyA : y ∈ A := (Finset.mem_filter.mp hA).2
      have hne : A ≠ B := fun heq => hBnotT (heq ▸ hAT)
      have hzy : y ≠ z := (Finset.mem_erase.mp hz).1.symm
      have hzAL : z ∈ A \ L := (Finset.mem_erase.mp hz).2
      have hznotB : z ∉ B := not_mem_of_two_mem hunique (hTK hAT) hB hne hzy
        hyA (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hzAL).1
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, (Finset.mem_sdiff.mp hzAL).2⟩, hznotB⟩
    · intro A hA
      have hAT : A ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1
      have hyA : y ∈ A := (Finset.mem_filter.mp hA).2
      have hyAL : y ∈ A \ L := Finset.mem_sdiff.mpr ⟨hyA, (Finset.mem_sdiff.mp hy).2⟩
      rw [Finset.card_erase_of_mem hyAL]
      exact Nat.sub_le_sub_right (hge A hAT) 1
    · intro A₁ hA₁ A₂ hA₂ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro z hz₁ hz₂
      have hA₁T : A₁ ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hA₁).1).1
      have hA₂T : A₂ ∈ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hA₂).1).1
      have hyA₁ : y ∈ A₁ := (Finset.mem_filter.mp hA₁).2
      have hyA₂ : y ∈ A₂ := (Finset.mem_filter.mp hA₂).2
      have hzy : y ≠ z := (Finset.mem_erase.mp hz₁).1.symm
      exact not_mem_of_two_mem hunique (hTK hA₁T) (hTK hA₂T) hne hzy hyA₁ hyA₂
        (Finset.mem_sdiff.mp (Finset.mem_erase.mp hz₁).2).1
        (Finset.mem_sdiff.mp (Finset.mem_erase.mp hz₂).2).1
  have hsumL : (∑ v ∈ B ∩ L, (N.filter fun A => v ∈ A).card) * s ≤ M.card - s := by
    have hBL1 : (B ∩ L).card ≤ 1 := card_inter_le_one hunique hB hL hBL
    rw [Finset.sum_mul]
    calc
      ∑ v ∈ B ∩ L, (N.filter fun A => v ∈ A).card * s
          ≤ ∑ _v ∈ B ∩ L, (M.card - s) := Finset.sum_le_sum hboundL
      _ = (B ∩ L).card * (M.card - s) := by simp
      _ ≤ 1 * (M.card - s) := Nat.mul_le_mul_right _ hBL1
      _ = M.card - s := one_mul _
  have hsumM : (∑ y ∈ B \ L, (N.filter fun A => y ∈ A).card) * (s - 1) ≤ s * (M.card - s) := by
    rw [Finset.sum_mul]
    calc
      ∑ y ∈ B \ L, (N.filter fun A => y ∈ A).card * (s - 1)
          ≤ ∑ _y ∈ B \ L, (M.card - s) := Finset.sum_le_sum hboundM
      _ = s * (M.card - s) := by simp [s]
  have hprod : N.card * (s * (s - 1)) ≤ (M.card - s) * (s * s + s - 1) := by
    have h1 : (∑ v ∈ B ∩ L, (N.filter fun A => v ∈ A).card) * (s * (s - 1)) ≤
        (M.card - s) * (s - 1) := by
      have := Nat.mul_le_mul_right (s - 1) hsumL
      linarith
    have h2 : (∑ y ∈ B \ L, (N.filter fun A => y ∈ A).card) * (s * (s - 1)) ≤
        s * s * (M.card - s) := by
      have := Nat.mul_le_mul_left s hsumM
      linarith
    have h3 : N.card * (s * (s - 1)) ≤
        (∑ v ∈ B ∩ L, (N.filter fun A => v ∈ A).card) * (s * (s - 1)) +
        (∑ y ∈ B \ L, (N.filter fun A => y ∈ A).card) * (s * (s - 1)) := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ hNcard
    have hs1 : 1 ≤ s := by omega
    have hss : (M.card - s) * (s - 1) + s * s * (M.card - s) = (M.card - s) * (s * s + s - 1) := by
      zify [hs1, show 1 ≤ s * s + s by nlinarith]
      ring
    omega
  have hsleM : s ≤ M.card := Finset.card_le_card hBLsubM
  change N.card < n - 1
  by_cases hs2eq : s = 2
  · rw [hs2eq] at hprod hsleM
    have hprod' : N.card * 2 ≤ (M.card - 2) * 5 := by simpa using hprod
    omega
  · have hs3 : 3 ≤ s := by omega
    have hquad : s * s + s - 1 ≤ 2 * (s * (s - 1)) := by
      zify [show 1 ≤ s by omega, show 1 ≤ s * s + s by nlinarith]
      nlinarith
    have h4 : N.card * (s * (s - 1)) ≤ (M.card - s) * (2 * (s * (s - 1))) :=
      hprod.trans (Nat.mul_le_mul_left _ hquad)
    have hpos : 0 < s * (s - 1) := Nat.mul_pos (by omega) (by omega)
    have hNle : N.card ≤ 2 * (M.card - s) := by
      have : N.card * (s * (s - 1)) ≤ (2 * (M.card - s)) * (s * (s - 1)) := by linarith
      exact Nat.le_of_mul_le_mul_right this hpos
    omega

private lemma color_noncross {n : ℕ} (hn : 4 ≤ n) {K : Finset (Finset (Fin n))}
    (hunique : ∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A)
    {L : Finset (Fin n)} (hL : L ∈ K) (hL3 : 2 * n ≤ 3 * L.card + 2)
    {S : Finset (Finset (Fin n))} (hSK : S ⊆ K) :
    let c₀ : Fin n := ⟨0, by omega⟩
    let S_nc : Finset (Finset (Fin n)) := S.filter fun B => B ≠ L ∧ 2 ≤ (B \ L).card
    ∃ c : Finset (Fin n) → Fin n, ValidPartial L c₀ ((S.filter (· = L)) ∪ S_nc) c := by
  classical
  intro c₀ S_nc
  suffices h : ∀ r : ℕ, ∀ T : Finset (Finset (Fin n)),
      T ⊆ S_nc →
      (S_nc \ T).card = r →
      (∀ A ∈ T, ∀ B ∈ S_nc \ T, (B \ L).card ≤ (A \ L).card) →
      (∃ c : Finset (Fin n) → Fin n, ValidPartial L c₀ ((S.filter (· = L)) ∪ T) c) →
      ∃ c : Finset (Fin n) → Fin n, ValidPartial L c₀ ((S.filter (· = L)) ∪ S_nc) c by
    refine h S_nc.card ∅ (Finset.empty_subset _) (by simp) (by simp) ?_
    refine ⟨fun _ => c₀, ?_, ?_, rfl⟩
    · intro A hA B hB hne _
      simp only [Finset.union_empty, Finset.mem_filter] at hA hB
      exact False.elim (hne (hA.2.trans hB.2.symm))
    · intro A hA hAL
      simp only [Finset.union_empty, Finset.mem_filter] at hA
      exact False.elim (hAL hA.2)
  intro r
  induction r with
  | zero =>
    intro T hTsub hrem _ hc
    have hTeq : T = S_nc := by
      have hempty : S_nc \ T = ∅ := Finset.card_eq_zero.mp hrem
      exact Finset.Subset.antisymm hTsub (Finset.sdiff_eq_empty_iff_subset.mp hempty)
    simpa [hTeq] using hc
  | succ r ih =>
    intro T hTsub hrem hord ⟨c, hcvalid⟩
    have hne : (S_nc \ T).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_max_image (S_nc \ T) (fun A => (A \ L).card) hne
    have hBSnc : B ∈ S_nc := (Finset.mem_sdiff.mp hBmem).1
    have hBnotT : B ∉ T := (Finset.mem_sdiff.mp hBmem).2
    have hBS : B ∈ S := (Finset.mem_filter.mp hBSnc).1
    have hBL : B ≠ L := (Finset.mem_filter.mp hBSnc).2.1
    have hBs2 : 2 ≤ (B \ L).card := (Finset.mem_filter.mp hBSnc).2.2
    have hTK : T ⊆ K := fun A hA => hSK (Finset.mem_filter.mp (hTsub hA)).1
    have hge : ∀ A ∈ T, (B \ L).card ≤ (A \ L).card := fun A hA => hord A hA B hBmem
    have hlt := step1_neighbor_bound hunique hL (hSK hBS) hBL hL3 T hTK hBnotT hge hBs2
    let N : Finset (Finset (Fin n)) := T.filter fun A => (A ∩ B).Nonempty
    change N.card < n - 1 at hlt
    have himg : (N.image c).card < (Finset.univ.erase c₀).card := by
      have h1 : (N.image c).card ≤ N.card := Finset.card_image_le
      have h2 : (Finset.univ.erase c₀).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin]
      omega
    have hfree : ((Finset.univ.erase c₀) \ N.image c).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have := Finset.card_le_card hsub
      omega
    obtain ⟨col, hcol⟩ := hfree
    have hcol_ne0 : col ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hcol).1).1
    have hcol_notN : col ∉ N.image c := (Finset.mem_sdiff.mp hcol).2
    let T' : Finset (Finset (Fin n)) := insert B T
    have hT'sub : T' ⊆ S_nc := Finset.insert_subset hBSnc hTsub
    have hrem' : (S_nc \ T').card = r := by
      have h1 : S_nc \ T' = (S_nc \ T).erase B := by
        ext A; simp only [T', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
      rw [h1, Finset.card_erase_of_mem hBmem, hrem]
      omega
    have hord' : ∀ A ∈ T', ∀ B' ∈ S_nc \ T', (B' \ L).card ≤ (A \ L).card := by
      intro A hA B' hB'
      have hB'mem : B' ∈ S_nc \ T :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hB').1,
          fun h => (Finset.mem_sdiff.mp hB').2 (Finset.mem_insert_of_mem h)⟩
      rcases Finset.mem_insert.mp hA with rfl | hAT
      · exact hBmax B' hB'mem
      · exact hord A hAT B' hB'mem
    refine ih T' hT'sub hrem' hord' ⟨Function.update c B col, ?_, ?_, ?_⟩
    · intro A₁ hA₁ A₂ hA₂ hne12 hinter
      have hmem_iff : ∀ A, A ∈ (S.filter (· = L)) ∪ T' ↔ A = B ∨ A ∈ (S.filter (· = L)) ∪ T := by
        intro A
        simp only [T', Finset.mem_union, Finset.mem_insert]
        tauto
      rcases (hmem_iff A₁).mp hA₁ with rfl | hA₁old <;>
        rcases (hmem_iff A₂).mp hA₂ with rfl | hA₂old
      · exact False.elim (hne12 rfl)
      · rw [Function.update_self, Function.update_of_ne hne12.symm]
        rcases Finset.mem_union.mp hA₂old with hA₂L | hA₂T
        · have hA₂eq : A₂ = L := (Finset.mem_filter.mp hA₂L).2
          subst hA₂eq
          rw [hcvalid.2.2]
          exact hcol_ne0
        · intro heq
          have hA₂N : A₂ ∈ N := Finset.mem_filter.mpr ⟨hA₂T, by rwa [Finset.inter_comm]⟩
          exact hcol_notN (Finset.mem_image.mpr ⟨A₂, hA₂N, heq.symm⟩)
      · rw [Function.update_of_ne hne12, Function.update_self]
        rcases Finset.mem_union.mp hA₁old with hA₁L | hA₁T
        · have hA₁eq : A₁ = L := (Finset.mem_filter.mp hA₁L).2
          subst hA₁eq
          rw [hcvalid.2.2]
          exact hcol_ne0.symm
        · intro heq
          have hA₁N : A₁ ∈ N := Finset.mem_filter.mpr ⟨hA₁T, hinter⟩
          exact hcol_notN (Finset.mem_image.mpr ⟨A₁, hA₁N, heq⟩)
      · have hne1 : A₁ ≠ B := by
          intro heq; subst heq
          rcases Finset.mem_union.mp hA₁old with h1 | h1
          · exact hBL (Finset.mem_filter.mp h1).2
          · exact hBnotT h1
        have hne2 : A₂ ≠ B := by
          intro heq; subst heq
          rcases Finset.mem_union.mp hA₂old with h2 | h2
          · exact hBL (Finset.mem_filter.mp h2).2
          · exact hBnotT h2
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact hcvalid.1 A₁ hA₁old A₂ hA₂old hne12 hinter
    · intro A hA hAL
      by_cases hAB : A = B
      · subst hAB; simpa using hcol_ne0
      · rw [Function.update_of_ne hAB]
        have hAold : A ∈ (S.filter (· = L)) ∪ T := by
          simp only [T', Finset.mem_union, Finset.mem_insert] at hA ⊢
          rcases hA with h1 | (rfl | h2)
          · exact Or.inl h1
          · exact False.elim (hAB rfl)
          · exact Or.inr h2
        exact hcvalid.2.1 A hAold hAL
    · rw [Function.update_of_ne hBL.symm, hcvalid.2.2]

private lemma extend_one_vertex {n : ℕ} (hn : 4 ≤ n) {K : Finset (Finset (Fin n))}
    (hcard : ∀ A ∈ K, 2 ≤ A.card)
    (hunique : ∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A)
    {L : Finset (Fin n)} (hL : L ∈ K) (hL3 : 2 * n ≤ 3 * L.card + 2)
    {S : Finset (Finset (Fin n))} (hSK : S ⊆ K)
    {Y : Finset (Fin n)} (hYM : Y ⊆ Finset.univ \ L)
    {y : Fin n} (hyM : y ∈ Finset.univ \ L) (hyY : y ∉ Y)
    {c : Finset (Fin n) → Fin n}
    (hc :
      let c₀ : Fin n := ⟨0, by omega⟩
      let S_nc : Finset (Finset (Fin n)) := S.filter fun B => B ≠ L ∧ 2 ≤ (B \ L).card
      let S_cr : Finset (Finset (Fin n)) := S.filter fun B => B ≠ L ∧ (B \ L).card < 2
      let P : Finset (Finset (Fin n)) :=
        (S.filter (· = L)) ∪ S_nc ∪ (S_cr.filter fun B => ∃ y' ∈ Y, y' ∈ B)
      ValidPartial L c₀ P c) :
    let c₀ : Fin n := ⟨0, by omega⟩
    let S_nc : Finset (Finset (Fin n)) := S.filter fun B => B ≠ L ∧ 2 ≤ (B \ L).card
    let S_cr : Finset (Finset (Fin n)) := S.filter fun B => B ≠ L ∧ (B \ L).card < 2
    let P' : Finset (Finset (Fin n)) :=
      (S.filter (· = L)) ∪ S_nc ∪ (S_cr.filter fun B => ∃ y' ∈ insert y Y, y' ∈ B)
    ∃ c' : Finset (Fin n) → Fin n, ValidPartial L c₀ P' c' := by
  classical
  dsimp only at hc ⊢
  let c₀ : Fin n := ⟨0, by omega⟩
  let M : Finset (Fin n) := Finset.univ \ L
  let S_nc : Finset (Finset (Fin n)) := S.filter fun B => B ≠ L ∧ 2 ≤ (B \ L).card
  let S_cr : Finset (Finset (Fin n)) := S.filter fun B => B ≠ L ∧ (B \ L).card < 2
  let P : Finset (Finset (Fin n)) :=
    (S.filter (· = L)) ∪ S_nc ∪ (S_cr.filter fun B => ∃ y' ∈ Y, y' ∈ B)
  let P' : Finset (Finset (Fin n)) :=
    (S.filter (· = L)) ∪ S_nc ∪ (S_cr.filter fun B => ∃ y' ∈ insert y Y, y' ∈ B)
  have hyL : y ∉ L := (Finset.mem_sdiff.mp hyM).2
  have hLM : L.card + M.card = n := by
    have h1 := Finset.card_inter_add_card_sdiff (Finset.univ : Finset (Fin n)) L
    simpa [M] using h1
  have hMerase : (M.erase y).card = M.card - 1 := Finset.card_erase_of_mem hyM
  have hMpos : 1 ≤ M.card := Finset.one_le_card.mpr ⟨y, hyM⟩
  have hPK : P ⊆ K := by
    intro A hA
    simp only [P, S_nc, S_cr, Finset.mem_union, Finset.mem_filter] at hA
    rcases hA with (⟨hAS, _⟩ | ⟨hAS, _⟩) | ⟨⟨hAS, _⟩, _⟩ <;> exact hSK hAS
  have hcr_not_y : ∀ A ∈ S_cr, (∃ y' ∈ Y, y' ∈ A) → y ∉ A := by
    intro A hA ⟨y', hy'Y, hy'A⟩ hyA
    have hAS : A ∈ S := (Finset.mem_filter.mp hA).1
    have hAL : A ≠ L := (Finset.mem_filter.mp hA).2.1
    have hAlt : (A \ L).card < 2 := (Finset.mem_filter.mp hA).2.2
    obtain ⟨x, hxL, y'', _, hAeq⟩ := cross_eq_pair hcard hunique hL (hSK hAS) hAL hAlt
    rw [hAeq] at hy'A hyA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy'A hyA
    have hy'L : y' ∉ L := (Finset.mem_sdiff.mp (hYM hy'Y)).2
    have h1 : y' = y'' := by
      rcases hy'A with rfl | rfl
      · exact False.elim (hy'L hxL)
      · rfl
    have h2 : y = y'' := by
      rcases hyA with rfl | rfl
      · exact False.elim (hyL hxL)
      · rfl
    exact hyY (h2.trans h1.symm ▸ hy'Y)
  let N_y : Finset (Fin n) := L.filter fun x => ({x, y} : Finset (Fin n)) ∈ S_cr
  have hxy_not_P : ∀ x ∈ N_y, ({x, y} : Finset (Fin n)) ∉ P := by
    intro x hx hmem
    have hxL : x ∈ L := (Finset.mem_filter.mp hx).1
    simp only [P, S_nc, S_cr, Finset.mem_union, Finset.mem_filter] at hmem
    rcases hmem with (⟨_, hEqL⟩ | ⟨_, _, hge2⟩) | ⟨hcr, hex⟩
    · exact hyL (hEqL ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    · have hsd : ({x, y} : Finset (Fin n)) \ L = {y} := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hzL⟩
          · exact False.elim (hzL hxL)
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, hyL⟩
      rw [hsd, Finset.card_singleton] at hge2
      omega
    · exact hcr_not_y {x, y} (Finset.mem_filter.mpr hcr) hex
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  let U_y : Finset (Fin n) := (S_nc.filter (y ∈ ·)).image c
  have hUy_card : U_y.card ≤ M.card - 1 := by
    have h1 : U_y.card ≤ (S_nc.filter (y ∈ ·)).card := Finset.card_image_le
    have h2 : (S_nc.filter (y ∈ ·)).card * 1 ≤ (M.erase y).card := by
      refine card_mul_le_of_pairwiseDisjoint _ (M.erase y) (fun A => (A \ L).erase y) 1 ?_ ?_ ?_
      · intro A hA z hz
        have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
        have hzL : z ∉ L := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hz).2).2
        exact Finset.mem_erase.mpr ⟨hzy, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzL⟩⟩
      · intro A hA
        have hASnc : A ∈ S_nc := (Finset.mem_filter.mp hA).1
        have hyA : y ∈ A := (Finset.mem_filter.mp hA).2
        have hge2 : 2 ≤ (A \ L).card := (Finset.mem_filter.mp hASnc).2.2
        have hyAL : y ∈ A \ L := Finset.mem_sdiff.mpr ⟨hyA, hyL⟩
        rw [Finset.card_erase_of_mem hyAL]
        omega
      · intro A₁ hA₁ A₂ hA₂ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro z hz₁ hz₂
        have hA₁S : A₁ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hA₁).1).1
        have hA₂S : A₂ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hA₂).1).1
        have hyA₁ : y ∈ A₁ := (Finset.mem_filter.mp hA₁).2
        have hyA₂ : y ∈ A₂ := (Finset.mem_filter.mp hA₂).2
        have hzy : y ≠ z := (Finset.mem_erase.mp hz₁).1.symm
        exact not_mem_of_two_mem hunique (hSK hA₁S) (hSK hA₂S) hne hzy hyA₁ hyA₂
          (Finset.mem_sdiff.mp (Finset.mem_erase.mp hz₁).2).1
          (Finset.mem_sdiff.mp (Finset.mem_erase.mp hz₂).2).1
    rw [hMerase] at h2
    omega
  let F_y : Finset (Fin n) := (Finset.univ.erase c₀) \ U_y
  have hFy_card : L.card ≤ F_y.card := by
    have h1 : (Finset.univ.erase c₀).card - U_y.card ≤ F_y.card := Finset.le_card_sdiff U_y _
    have h2 : (Finset.univ.erase c₀).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin]
    omega
  let U_x : Fin n → Finset (Fin n) := fun x =>
    (P.filter fun A => A ≠ L ∧ x ∈ A).image c
  have hUx_card : ∀ x ∈ N_y, (U_x x).card ≤ M.card - 1 := by
    intro x hx
    have hxL : x ∈ L := (Finset.mem_filter.mp hx).1
    have hxyScr : ({x, y} : Finset (Fin n)) ∈ S_cr := (Finset.mem_filter.mp hx).2
    have hxyK : ({x, y} : Finset (Fin n)) ∈ K := hSK (Finset.mem_filter.mp hxyScr).1
    have h1 : (U_x x).card ≤ (P.filter fun A => A ≠ L ∧ x ∈ A).card := Finset.card_image_le
    have h2 : (P.filter fun A => A ≠ L ∧ x ∈ A).card * 1 ≤ (M.erase y).card := by
      refine card_mul_le_of_pairwiseDisjoint _ (M.erase y) (fun A => A \ L) 1 ?_ ?_ ?_
      · intro A hA z hz
        have hAP : A ∈ P := (Finset.mem_filter.mp hA).1
        have hxA : x ∈ A := (Finset.mem_filter.mp hA).2.2
        have hne : A ≠ {x, y} := fun heq => hxy_not_P x hx (heq ▸ hAP)
        have hxy : x ≠ y := fun heq => hyL (heq ▸ hxL)
        have hyA : y ∉ A := not_mem_of_two_mem hunique hxyK (hPK hAP) hne.symm hxy
          (Finset.mem_insert_self x {y}) hxA (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
        have hzy : z ≠ y := fun heq => hyA (heq ▸ (Finset.mem_sdiff.mp hz).1)
        exact Finset.mem_erase.mpr ⟨hzy, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, (Finset.mem_sdiff.mp hz).2⟩⟩
      · intro A hA
        have hAP : A ∈ P := (Finset.mem_filter.mp hA).1
        have hAL : A ≠ L := (Finset.mem_filter.mp hA).2.1
        exact sdiff_card_ge_one hcard hunique hL (hPK hAP) hAL
      · intro A₁ hA₁ A₂ hA₂ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro z hz₁ hz₂
        have hA₁P : A₁ ∈ P := (Finset.mem_filter.mp hA₁).1
        have hA₂P : A₂ ∈ P := (Finset.mem_filter.mp hA₂).1
        have hxA₁ : x ∈ A₁ := (Finset.mem_filter.mp hA₁).2.2
        have hxA₂ : x ∈ A₂ := (Finset.mem_filter.mp hA₂).2.2
        have hxz : x ≠ z := fun heq => (Finset.mem_sdiff.mp hz₁).2 (heq ▸ hxL)
        exact not_mem_of_two_mem hunique (hPK hA₁P) (hPK hA₂P) hne hxz hxA₁ hxA₂
          (Finset.mem_sdiff.mp hz₁).1 (Finset.mem_sdiff.mp hz₂).1
    rw [hMerase] at h2
    omega
  let avail : {x : Fin n // x ∈ N_y} → Finset (Fin n) := fun x => F_y \ U_x x.1
  have hHall : ∀ T : Finset {x : Fin n // x ∈ N_y}, T.card ≤ (T.biUnion avail).card := by
    intro T
    by_cases hT0 : T.card = 0
    · omega
    · by_cases hTsmall : T.card ≤ L.card - (M.card - 1)
      · obtain ⟨x, hxT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        have hsub : avail x ⊆ T.biUnion avail := Finset.subset_biUnion_of_mem avail hxT
        have hav : L.card - (M.card - 1) ≤ (avail x).card := by
          have h1 : F_y.card - (U_x x.1).card ≤ (avail x).card := Finset.le_card_sdiff _ _
          have h2 := hUx_card x.1 x.2
          omega
        exact (hTsmall.trans hav).trans (Finset.card_le_card hsub)
      · have hTbig : M.card ≤ T.card := by omega
        have hFsub : F_y ⊆ T.biUnion avail := by
          intro col hcol
          by_contra hmiss
          have hall : ∀ x ∈ T, ∃ A ∈ P, A ≠ L ∧ x.1 ∈ A ∧ c A = col := by
            intro x hxT
            have hnotav : col ∉ avail x := fun h => hmiss (Finset.mem_biUnion.mpr ⟨x, hxT, h⟩)
            have hcolUx : col ∈ U_x x.1 := by
              by_contra hnotUx
              exact hnotav (Finset.mem_sdiff.mpr ⟨hcol, hnotUx⟩)
            obtain ⟨A, hAfilt, hAc⟩ := Finset.mem_image.mp hcolUx
            exact ⟨A, (Finset.mem_filter.mp hAfilt).1, (Finset.mem_filter.mp hAfilt).2.1,
              (Finset.mem_filter.mp hAfilt).2.2, hAc⟩
          let pick : {x : Fin n // x ∈ N_y} → Finset (Fin n) := fun x =>
            if hx : x ∈ T then (hall x hx).choose else ∅
          have hpick : ∀ x ∈ T, pick x ∈ P ∧ pick x ≠ L ∧ x.1 ∈ pick x ∧ c (pick x) = col := by
            intro x hx
            simpa [pick, hx] using (hall x hx).choose_spec
          have hTle : T.card * 1 ≤ (M.erase y).card := by
            refine card_mul_le_of_pairwiseDisjoint T (M.erase y) (fun x => pick x \ L) 1 ?_ ?_ ?_
            · intro x hxT z hz
              obtain ⟨hAP, hAL, _, hAc⟩ := hpick x hxT
              have hynotA : y ∉ pick x := by
                intro hyA
                simp only [P, Finset.mem_union] at hAP
                rcases hAP with (hAL' | hAnc) | hAcr
                · exact hAL (Finset.mem_filter.mp hAL').2
                · have hcolUy : col ∈ U_y :=
                    Finset.mem_image.mpr ⟨pick x, Finset.mem_filter.mpr ⟨hAnc, hyA⟩, hAc⟩
                  exact (Finset.mem_sdiff.mp hcol).2 hcolUy
                · exact hcr_not_y (pick x) (Finset.mem_filter.mp hAcr).1
                    (Finset.mem_filter.mp hAcr).2 hyA
              have hzy : z ≠ y := fun heq => hynotA (heq ▸ (Finset.mem_sdiff.mp hz).1)
              exact Finset.mem_erase.mpr
                ⟨hzy, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, (Finset.mem_sdiff.mp hz).2⟩⟩
            · intro x hxT
              obtain ⟨hAP, hAL, _, _⟩ := hpick x hxT
              exact sdiff_card_ge_one hcard hunique hL (hPK hAP) hAL
            · intro x₁ hx₁ x₂ hx₂ hne
              simp only [Function.onFun, Finset.disjoint_left]
              intro z hz₁ hz₂
              obtain ⟨hA₁P, hA₁L, hx₁A₁, hA₁c⟩ := hpick x₁ hx₁
              obtain ⟨hA₂P, _, hx₂A₂, hA₂c⟩ := hpick x₂ hx₂
              have hvalne : x₁.1 ≠ x₂.1 := fun h => hne (Subtype.ext h)
              have hAne : pick x₁ ≠ pick x₂ := by
                intro heq
                have hx₂A₁ : x₂.1 ∈ pick x₁ := heq ▸ hx₂A₂
                have hx₁L : x₁.1 ∈ L := (Finset.mem_filter.mp x₁.2).1
                have hx₂L : x₂.1 ∈ L := (Finset.mem_filter.mp x₂.2).1
                exact not_mem_of_two_mem hunique hL (hPK hA₁P) hA₁L.symm hvalne
                  hx₁L hx₁A₁ hx₂L hx₂A₁
              have hdisj : ¬ (pick x₁ ∩ pick x₂).Nonempty := fun hinter =>
                hc.1 (pick x₁) hA₁P (pick x₂) hA₂P hAne hinter (hA₁c.trans hA₂c.symm)
              exact hdisj ⟨z, Finset.mem_inter.mpr
                ⟨(Finset.mem_sdiff.mp hz₁).1, (Finset.mem_sdiff.mp hz₂).1⟩⟩
          rw [hMerase] at hTle
          omega
        have hTleNy : T.card ≤ N_y.card := by
          have h1 : T.card ≤ Fintype.card {x : Fin n // x ∈ N_y} := Finset.card_le_univ T
          simpa [Fintype.card_coe] using h1
        have hNyleL : N_y.card ≤ L.card := Finset.card_filter_le L _
        exact ((hTleNy.trans hNyleL).trans hFy_card).trans (Finset.card_le_card hFsub)
  obtain ⟨f, hfinj, hfav⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective avail).mp hHall
  let c' : Finset (Fin n) → Fin n := fun B =>
    if h : ∃ x : {x : Fin n // x ∈ N_y}, B = {x.1, y} then f h.choose else c B
  have hc'_new : ∀ x : {x : Fin n // x ∈ N_y}, c' {x.1, y} = f x := by
    intro x
    have hex : ∃ x' : {x : Fin n // x ∈ N_y}, ({x.1, y} : Finset (Fin n)) = {x'.1, y} := ⟨x, rfl⟩
    simp only [c', dif_pos hex]
    have hch := hex.choose_spec
    have heq : x.1 = hex.choose.1 :=
      pair_eq_pair_left (Finset.mem_filter.mp x.2).1 hyL hch
    have hsub : hex.choose = x := Subtype.ext heq.symm
    rw [hsub]
  have hc'_old : ∀ A ∈ P, c' A = c A := by
    intro A hAP
    have hnot : ¬ ∃ x : {x : Fin n // x ∈ N_y}, A = {x.1, y} := by
      rintro ⟨x, rfl⟩
      exact hxy_not_P x.1 x.2 hAP
    simp only [c', dif_neg hnot]
  have hP'_split : ∀ A ∈ P', A ∈ P ∨ ∃ x : {x : Fin n // x ∈ N_y}, A = {x.1, y} := by
    intro A hA
    simp only [P', P, Finset.mem_union, Finset.mem_filter] at hA ⊢
    rcases hA with (h1 | h2) | ⟨hAcr, y', hy'ins, hy'A⟩
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr h2))
    · rcases Finset.mem_insert.mp hy'ins with hy'eq | hy'Y
      · rw [hy'eq] at hy'A
        have hAS : A ∈ S := (Finset.mem_filter.mp hAcr).1
        have hAL : A ≠ L := (Finset.mem_filter.mp hAcr).2.1
        have hAlt : (A \ L).card < 2 := (Finset.mem_filter.mp hAcr).2.2
        obtain ⟨x, hxL, y'', _, hAeq⟩ := cross_eq_pair hcard hunique hL (hSK hAS) hAL hAlt
        have hyy'' : y = y'' := by
          rw [hAeq] at hy'A
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy'A
          rcases hy'A with rfl | rfl
          · exact False.elim (hyL hxL)
          · rfl
        subst hyy''
        have hxNy : x ∈ N_y := Finset.mem_filter.mpr ⟨hxL, hAeq ▸ hAcr⟩
        exact Or.inr ⟨⟨x, hxNy⟩, hAeq⟩
      · exact Or.inl (Or.inr ⟨hAcr, y', hy'Y, hy'A⟩)
  have hnew_vs_old : ∀ (x : {x : Fin n // x ∈ N_y}) (A : Finset (Fin n)),
      A ∈ P → (({x.1, y} : Finset (Fin n)) ∩ A).Nonempty → f x ≠ c A := by
    intro x A hAP ⟨v, hv⟩
    have hvxy : v ∈ ({x.1, y} : Finset (Fin n)) := (Finset.mem_inter.mp hv).1
    have hvA : v ∈ A := (Finset.mem_inter.mp hv).2
    have hfx : f x ∈ F_y \ U_x x.1 := hfav x
    have hfxFy : f x ∈ F_y := (Finset.mem_sdiff.mp hfx).1
    have hfxUx : f x ∉ U_x x.1 := (Finset.mem_sdiff.mp hfx).2
    have hfx0 : f x ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hfxFy).1).1
    have hfxUy : f x ∉ U_y := (Finset.mem_sdiff.mp hfxFy).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvxy
    rcases hvxy with rfl | rfl
    · by_cases hAL : A = L
      · subst hAL
        rw [hc.2.2]
        exact hfx0
      · intro heq
        have : f x ∈ U_x x.1 :=
          Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAP, hAL, hvA⟩, heq.symm⟩
        exact hfxUx this
    · simp only [P, Finset.mem_union] at hAP
      rcases hAP with (hAL | hAnc) | hAcr
      · exact False.elim (hyL ((Finset.mem_filter.mp hAL).2 ▸ hvA))
      · intro heq
        have : f x ∈ U_y :=
          Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAnc, hvA⟩, heq.symm⟩
        exact hfxUy this
      · exact False.elim (hcr_not_y A (Finset.mem_filter.mp hAcr).1
          (Finset.mem_filter.mp hAcr).2 hvA)
  refine ⟨c', ?_, ?_, ?_⟩
  · intro A₁ hA₁ A₂ hA₂ hne hinter
    rcases hP'_split A₁ hA₁ with h1 | ⟨x₁, rfl⟩ <;>
      rcases hP'_split A₂ hA₂ with h2 | ⟨x₂, rfl⟩
    · rw [hc'_old A₁ h1, hc'_old A₂ h2]
      exact hc.1 A₁ h1 A₂ h2 hne hinter
    · rw [hc'_old A₁ h1, hc'_new x₂]
      exact (hnew_vs_old x₂ A₁ h1 (by rwa [Finset.inter_comm])).symm
    · rw [hc'_new x₁, hc'_old A₂ h2]
      exact hnew_vs_old x₁ A₂ h2 hinter
    · rw [hc'_new x₁, hc'_new x₂]
      have hxne : x₁ ≠ x₂ := fun h => hne (by rw [h])
      exact hfinj.ne hxne
  · intro A hA hAL
    rcases hP'_split A hA with h1 | ⟨x, rfl⟩
    · rw [hc'_old A h1]
      exact hc.2.1 A h1 hAL
    · rw [hc'_new x]
      have hfxFy : f x ∈ F_y := (Finset.mem_sdiff.mp (hfav x)).1
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hfxFy).1).1
  · have hLnot : ¬ ∃ x : {x : Fin n // x ∈ N_y}, L = {x.1, y} := by
      rintro ⟨x, hEq⟩
      exact hyL (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    simp only [c', dif_neg hLnot]
    exact hc.2.2

private lemma color_all_blocks {n : ℕ} (hn : 4 ≤ n) {K : Finset (Finset (Fin n))}
    (hcard : ∀ A ∈ K, 2 ≤ A.card)
    (hunique : ∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A)
    {L : Finset (Fin n)} (hL : L ∈ K) (hL3 : 2 * n ≤ 3 * L.card + 2)
    {S : Finset (Finset (Fin n))} (hSK : S ⊆ K) :
    ∃ c : Finset (Fin n) → Fin n,
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  classical
  let c₀ : Fin n := ⟨0, by omega⟩
  let M : Finset (Fin n) := Finset.univ \ L
  let S_nc : Finset (Finset (Fin n)) := S.filter fun B => B ≠ L ∧ 2 ≤ (B \ L).card
  let S_cr : Finset (Finset (Fin n)) := S.filter fun B => B ≠ L ∧ (B \ L).card < 2
  let P_of : Finset (Fin n) → Finset (Finset (Fin n)) := fun Y =>
    (S.filter (· = L)) ∪ S_nc ∪ (S_cr.filter fun B => ∃ y' ∈ Y, y' ∈ B)
  have hbase : ∃ c : Finset (Fin n) → Fin n, ValidPartial L c₀ (P_of ∅) c := by
    obtain ⟨c, hc⟩ := color_noncross hn hunique hL hL3 hSK
    refine ⟨c, ?_⟩
    have hP0 : P_of ∅ = (S.filter (· = L)) ∪ S_nc := by
      simp [P_of]
    simpa [hP0] using hc
  have hind : ∀ Y : Finset (Fin n), Y ⊆ M →
      ∃ c : Finset (Fin n) → Fin n, ValidPartial L c₀ (P_of Y) c := by
    intro Y
    induction Y using Finset.induction_on with
    | empty =>
      intro _
      exact hbase
    | @insert y Y hyY ih =>
      intro hsub
      have hyM : y ∈ M := hsub (Finset.mem_insert_self y Y)
      have hYM : Y ⊆ M := fun z hz => hsub (Finset.mem_insert_of_mem hz)
      obtain ⟨c, hc⟩ := ih hYM
      exact extend_one_vertex hn hcard hunique hL hL3 hSK hYM hyM hyY hc
  obtain ⟨c, hc⟩ := hind M (Finset.Subset.refl M)
  refine ⟨c, ?_⟩
  have hPM : S ⊆ P_of M := by
    intro A hAS
    by_cases hAL : A = L
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAS, hAL⟩))
    · by_cases hge2 : 2 ≤ (A \ L).card
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hAS, hAL, hge2⟩))
      · have hlt : (A \ L).card < 2 := by omega
        obtain ⟨x, _, y, hyM, hAeq⟩ := cross_eq_pair hcard hunique hL (hSK hAS) hAL hlt
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hAS, hAL, hlt⟩, y, hyM,
            hAeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩)
  intro A hA B hB hne hinter
  exact hc.1 A (hPM hA) B (hPM hB) hne hinter

end Erdos19LargeLineProof

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1_H1_R1.H1 := by
  filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with n hn
  intro K hcard hbig hunique S hsub _ _ _
  rcases hbig with ⟨L, hL, _, hL3⟩
  exact Erdos19LargeLineProof.color_all_blocks hn hcard hunique hL hL3 hsub
