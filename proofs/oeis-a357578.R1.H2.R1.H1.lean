import OMAReductions.R_oeis_a357578_R1_H2_R1

/-!
Complete proof of `OMA.R_oeis_a357578_R1_H2_R1.H1`: the XOR Hamming weights of OEIS A357578
exceed every threshold `K` infinitely often.

Purely combinatorial `ℕ` proof without real analysis:
1. Exact Hamming-weight identity `wt(x ^^^ y) + 2 * wt(x &&& y) = wt(x) + wt(y)` via
   `Nat.mem_bitIndices`, yielding the period-3 parity law (`odd, odd, even ≥ 2`).
2. Strict monotonicity of `a` within each fixed weight class, giving the exact bit-range bound:
   if `N ≤ B.choose u`, then every index `i < N` with `wt(a i) = u` satisfies `a i < 2 ^ B`.
3. For `1 ≤ u < v`, every weight-`u` term in `a[0..N)` sharing a bit with some weight-`v` term
   in `a[0..N)` has a bit below `B_v`, bounding the number of such indices by
   `B_v * B_u.choose (u - 1)`.
4. Taking `P = K.factorial`, `M = t ^ P`, `N = 3 * M`, and `B_u = u * (3 * t ^ (P / u)) + u`,
   the exponent for any unequal pair `1 ≤ u < v ≤ K` satisfies `P / v + (u - 1) * (P / u) ≤ P - 1`,
   so only `O(t ^ (P - 1))` blocks can have bit-overlapping mixed-parity pairs. Every remaining
   block increases `wt(a (3 * m + 1))` by at least `4`, forcing weights above `K` for large `t`.
-/

open Finset OMA.S_oeis_a357578

private def wt (x : ℕ) : ℕ := x.bitIndices.length

private lemma wt_eq_card_toFinset (x : ℕ) : wt x = x.bitIndices.toFinset.card :=
  (List.toFinset_card_of_nodup Nat.bitIndices_nodup).symm

private lemma wt_xor_add_two_and (x y : ℕ) :
    wt (Nat.xor x y) + 2 * wt (x &&& y) = wt x + wt y := by
  simp only [wt_eq_card_toFinset]
  set A := x.bitIndices.toFinset
  set B := y.bitIndices.toFinset
  have hxor : (Nat.xor x y).bitIndices.toFinset = (A \ B) ∪ (B \ A) := by
    ext b
    simp only [List.mem_toFinset, Nat.mem_bitIndices, mem_union, mem_sdiff, A, B]
    have htb : (Nat.xor x y).testBit b = xor (x.testBit b) (y.testBit b) :=
      Nat.testBit_xor x y b
    rw [htb]
    cases x.testBit b <;> cases y.testBit b <;> simp
  have hand : (x &&& y).bitIndices.toFinset = A ∩ B := by
    ext b
    simp only [List.mem_toFinset, Nat.mem_bitIndices, mem_inter, A, B, Nat.testBit_and,
      Bool.and_eq_true]
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    simp only [mem_sdiff] at hb1 hb2
    exact hb1.2 hb2.1
  rw [hxor, hand, Finset.card_union_of_disjoint hdisj]
  have h1 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have h2 : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  omega

private lemma a_pos {a : ℕ → ℕ} (ha : FollowsRule a) : ∀ n : ℕ, 0 < a n := by
  rcases ha with ⟨h0, h1, hrec⟩
  intro n
  match n with
  | 0 => omega
  | 1 => omega
  | n + 2 => exact (hrec n).1.1

private lemma a_wt_succ2 {a : ℕ → ℕ} (ha : FollowsRule a) (n : ℕ) :
    wt (a (n + 2)) = wt (Nat.xor (a n) (a (n + 1))) :=
  (ha.2.2 n).1.2.2

private lemma a_inj {a : ℕ → ℕ} (ha : FollowsRule a) : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    rcases ha with ⟨h0, h1, hrec⟩
    match j with
    | 0 => omega
    | 1 =>
      have hi0 : i = 0 := by omega
      subst hi0
      omega
    | k + 2 => exact (hrec k).1.2.1 i hlt hij
  · rfl
  · exfalso
    rcases ha with ⟨h0, h1, hrec⟩
    match i with
    | 0 => omega
    | 1 =>
      have hj0 : j = 0 := by omega
      subst hj0
      omega
    | k + 2 => exact (hrec k).1.2.1 j hgt hij.symm

private lemma wt_pos_of_pos {x : ℕ} (hx : 0 < x) : 1 ≤ wt x := by
  unfold wt
  by_contra h0
  have hlen : x.bitIndices.length = 0 := by omega
  have hnil : x.bitIndices = [] := List.eq_nil_of_length_eq_zero hlen
  have hsum := Nat.sum_map_two_pow_bitIndices x
  rw [hnil] at hsum
  simp at hsum
  omega

private lemma a_parity {a : ℕ → ℕ} (ha : FollowsRule a) :
    ∀ m : ℕ, wt (a (3 * m)) % 2 = 1 ∧ wt (a (3 * m + 1)) % 2 = 1 ∧ wt (a (3 * m + 2)) % 2 = 0 := by
  intro m
  induction m with
  | zero =>
    have h0 : wt (a 0) = 1 := by rw [ha.1]; rfl
    have h1 : wt (a 1) = 1 := by rw [ha.2.1]; rfl
    have h2 : wt (a 2) = wt (Nat.xor (a 0) (a 1)) := a_wt_succ2 ha 0
    have h2' : wt (a 2) % 2 = 0 := by
      have := wt_xor_add_two_and (a 0) (a 1)
      omega
    exact ⟨by simp only [mul_zero]; omega, by simp only [mul_zero, zero_add]; omega,
      by simp only [mul_zero, zero_add]; exact h2'⟩
  | succ m ih =>
    rcases ih with ⟨p0, p1, p2⟩
    have q0 : wt (a (3 * m + 3)) % 2 = 1 := by
      have h := a_wt_succ2 ha (3 * m + 1)
      rw [show 3 * m + 1 + 2 = 3 * m + 3 by omega, show 3 * m + 1 + 1 = 3 * m + 2 by omega] at h
      have hx := wt_xor_add_two_and (a (3 * m + 1)) (a (3 * m + 2))
      omega
    have q1 : wt (a (3 * m + 4)) % 2 = 1 := by
      have h := a_wt_succ2 ha (3 * m + 2)
      rw [show 3 * m + 2 + 2 = 3 * m + 4 by omega, show 3 * m + 2 + 1 = 3 * m + 3 by omega] at h
      have hx := wt_xor_add_two_and (a (3 * m + 2)) (a (3 * m + 3))
      omega
    have q2 : wt (a (3 * m + 5)) % 2 = 0 := by
      have h := a_wt_succ2 ha (3 * m + 3)
      rw [show 3 * m + 3 + 2 = 3 * m + 5 by omega, show 3 * m + 3 + 1 = 3 * m + 4 by omega] at h
      have hx := wt_xor_add_two_and (a (3 * m + 3)) (a (3 * m + 4))
      omega
    exact ⟨by simpa [Nat.mul_add] using q0, by simpa [Nat.mul_add] using q1,
      by simpa [Nat.mul_add] using q2⟩

private lemma wt_three_mul_add_two_ge_two {a : ℕ → ℕ} (ha : FollowsRule a) (m : ℕ) :
    2 ≤ wt (a (3 * m + 2)) := by
  have hpos := wt_pos_of_pos (a_pos ha (3 * m + 2))
  have hpar := (a_parity ha m).2.2
  omega

private lemma a_lt_two_pow_of_card_le_choose {a : ℕ → ℕ} (ha : FollowsRule a)
    {N u B : ℕ} (hu : 1 ≤ u) (hB : 2 ≤ B) (hNB : N ≤ B.choose u)
    {i : ℕ} (hi : i < N) (hw : wt (a i) = u) :
    a i < 2 ^ B := by
  match i with
  | 0 =>
    rw [ha.1]
    have : 2 ^ 2 ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB
    omega
  | 1 =>
    rw [ha.2.1]
    have : 2 ^ 2 ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB
    omega
  | n + 2 =>
    by_contra hge
    have hle : 2 ^ B ≤ a (n + 2) := by omega
    let g : Finset ℕ → ℕ := fun s => ((s.sort (· ≤ ·)).map (fun b => 2 ^ b)).sum
    have hg_bits : ∀ s ∈ (range B).powersetCard u, (g s).bitIndices = s.sort (· ≤ ·) := by
      intro s _
      apply Nat.bitIndices_sum_map_two_pow
      rw [List.sortedLT_iff_pairwise]
      have hp := s.pairwise_sort (· ≤ ·)
      have hnd := s.sort_nodup (· ≤ ·)
      exact (hp.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2
    have hg_wt : ∀ s ∈ (range B).powersetCard u, wt (g s) = u := by
      intro s hs
      rw [wt, hg_bits s hs, Finset.length_sort]
      exact (mem_powersetCard.mp hs).2
    have hg_pos : ∀ s ∈ (range B).powersetCard u, 0 < g s := by
      intro s hs
      by_contra h0
      have hg0 : g s = 0 := by omega
      have := hg_wt s hs
      rw [hg0, wt, Nat.bitIndices_zero] at this
      simp at this
      omega
    have hg_lt : ∀ s ∈ (range B).powersetCard u, g s < 2 ^ B := by
      intro s hs
      have hsub : s ⊆ range B := (mem_powersetCard.mp hs).1
      have hsum_eq : g s = ∑ b ∈ s, 2 ^ b := by
        dsimp [g]
        have hperm : (s.sort (· ≤ ·)).Perm s.toList := by
          apply (List.perm_ext_iff_of_nodup (s.sort_nodup (· ≤ ·)) s.nodup_toList).mpr
          intro x
          simp
        rw [(hperm.map (fun b => 2 ^ b)).sum_eq]
        rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]
      rw [hsum_eq]
      have hle_sum : ∑ b ∈ s, 2 ^ b ≤ ∑ b ∈ range B, 2 ^ b :=
        Finset.sum_le_sum_of_subset hsub
      have hgeom : ∀ k : ℕ, ∑ b ∈ range k, 2 ^ b + 1 = 2 ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
      have hBgeom := hgeom B
      omega
    have hg_inj : Set.InjOn g ((range B).powersetCard u : Set (Finset ℕ)) := by
      intro s₁ hs₁ s₂ hs₂ hEq
      have h1 := hg_bits s₁ hs₁
      have h2 := hg_bits s₂ hs₂
      rw [hEq] at h1
      ext x
      have hx : x ∈ s₁.sort (· ≤ ·) ↔ x ∈ s₂.sort (· ≤ ·) := by rw [← h1, h2]
      simpa using hx
    have hg_used : ∀ s ∈ (range B).powersetCard u, ∃ j < n + 2, a j = g s := by
      intro s hs
      by_contra hnot
      push Not at hnot
      have hmem : g s ∈ {m : ℕ | 0 < m ∧ (∀ j < n + 2, a j ≠ m) ∧
          m.bitIndices.length = (Nat.xor (a n) (a (n + 1))).bitIndices.length} := by
        refine ⟨hg_pos s hs, hnot, ?_⟩
        change wt (g s) = wt (Nat.xor (a n) (a (n + 1)))
        rw [← a_wt_succ2 ha n, hw]
        exact hg_wt s hs
      have hleast := (ha.2.2 n).2 hmem
      have hlt := hg_lt s hs
      omega
    have hcard_le : ((range B).powersetCard u).card ≤ (range (n + 2)).card := by
      have hsub : ((range B).powersetCard u).image g ⊆ (range (n + 2)).image a := by
        intro m hm
        rcases mem_image.mp hm with ⟨s, hs, rfl⟩
        obtain ⟨j, hj, hjEq⟩ := hg_used s hs
        exact mem_image.mpr ⟨j, mem_range.mpr hj, hjEq⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hg_inj] at h1
      exact h1.trans Finset.card_image_le
    rw [Finset.card_powersetCard, Finset.card_range, Finset.card_range] at hcard_le
    omega

private lemma card_overlap_u_le {a : ℕ → ℕ} (ha : FollowsRule a)
    {N u v Bu Bv : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hBu : 2 ≤ Bu) (hBv : 2 ≤ Bv)
    (hNBu : N ≤ Bu.choose u) (hNBv : N ≤ Bv.choose v) :
    ((range N).filter (fun i => wt (a i) = u ∧
      ∃ j < N, wt (a j) = v ∧ (a i &&& a j) ≠ 0)).card ≤
      Bv * Bu.choose (u - 1) := by
  set S := (range N).filter (fun i => wt (a i) = u ∧
    ∃ j < N, wt (a j) = v ∧ (a i &&& a j) ≠ 0)
  set T := (range Bv ×ˢ (range Bu).powersetCard (u - 1)).image (fun p => insert p.1 p.2)
  let φ : ℕ → Finset ℕ := fun i => (a i).bitIndices.toFinset
  have hmaps : ∀ i ∈ S, φ i ∈ T := by
    intro i hi
    simp only [S, mem_filter, mem_range] at hi
    rcases hi with ⟨hiN, hwu, j, hjN, hwv, hand⟩
    have hai_lt : a i < 2 ^ Bu := a_lt_two_pow_of_card_le_choose ha hu hBu hNBu hiN hwu
    have haj_lt : a j < 2 ^ Bv := a_lt_two_pow_of_card_le_choose ha hv hBv hNBv hjN hwv
    have hbit : ∃ b, b ∈ (a i).bitIndices ∧ b ∈ (a j).bitIndices := by
      have hpos : 0 < a i &&& a j := Nat.pos_of_ne_zero hand
      have hwt := wt_pos_of_pos hpos
      cases hbi : (a i &&& a j).bitIndices with
      | nil => rw [wt, hbi] at hwt; simp at hwt
      | cons b bs =>
        have hmem : b ∈ (a i &&& a j).bitIndices := by rw [hbi]; simp
        rw [Nat.mem_bitIndices, Nat.testBit_and, Bool.and_eq_true] at hmem
        exact ⟨b, Nat.mem_bitIndices.mpr hmem.1, Nat.mem_bitIndices.mpr hmem.2⟩
    obtain ⟨b, hbi, hbj⟩ := hbit
    have hb_lt_Bv : b < Bv := by
      have hpow : 2 ^ b ≤ a j := Nat.two_pow_le_of_mem_bitIndices hbj
      by_contra hge
      have : 2 ^ Bv ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hφ_sub : φ i ⊆ range Bu := by
      intro c hc
      rw [mem_range]
      have hci : c ∈ (a i).bitIndices := List.mem_toFinset.mp hc
      have hpow : 2 ^ c ≤ a i := Nat.two_pow_le_of_mem_bitIndices hci
      by_contra hge
      have : 2 ^ Bu ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hφ_card : (φ i).card = u := by rw [← wt_eq_card_toFinset, hwu]
    have hb_mem : b ∈ φ i := List.mem_toFinset.mpr hbi
    refine mem_image.mpr ⟨(b, (φ i).erase b), ?_, Finset.insert_erase hb_mem⟩
    rw [mem_product, mem_range, mem_powersetCard]
    refine ⟨hb_lt_Bv, (Finset.erase_subset b (φ i)).trans hφ_sub, ?_⟩
    rw [Finset.card_erase_of_mem hb_mem, hφ_card]
  have hinj : Set.InjOn φ S := by
    intro i₁ _ i₂ _ hEq
    apply a_inj ha
    apply Nat.eq_of_testBit_eq
    intro b
    have hmem : b ∈ φ i₁ ↔ b ∈ φ i₂ := by rw [hEq]
    simp only [φ, List.mem_toFinset, Nat.mem_bitIndices] at hmem
    exact Bool.eq_iff_iff.mpr hmem
  have h1 : S.card ≤ T.card := Finset.card_le_card_of_injOn φ hmaps hinj
  have h2 : T.card ≤ (range Bv ×ˢ (range Bu).powersetCard (u - 1)).card := Finset.card_image_le
  rw [Finset.card_product, Finset.card_range, Finset.card_powersetCard, Finset.card_range] at h2
  exact h1.trans h2

private lemma factorial_le_pow (u : ℕ) : u.factorial ≤ u ^ u := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.factorial_succ, pow_succ']
    have hpow : u ^ u ≤ (u + 1) ^ u := Nat.pow_le_pow_left (by omega) u
    exact Nat.mul_le_mul_left (u + 1) (ih.trans hpow)

private lemma pow_le_descFactorial (a k : ℕ) (hka : k ≤ a) :
    (a - k) ^ k ≤ a.descFactorial k := by
  have hgen : ∀ j ≤ k, (a - k) ^ j ≤ a.descFactorial j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hjk
      rw [pow_succ, Nat.descFactorial_succ, mul_comm (a - j)]
      exact Nat.mul_le_mul (ih (by omega)) (by omega)
  exact hgen k le_rfl

private lemma pow_le_choose_linear (u m : ℕ) (_hu : 1 ≤ u) :
    m ^ u ≤ (u * m + u).choose u := by
  have hdesc := pow_le_descFactorial (u * m + u) u (by omega)
  rw [show u * m + u - u = u * m by omega, Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hfac : u.factorial * m ^ u ≤ u.factorial * (u * m + u).choose u := by
    calc
      u.factorial * m ^ u ≤ u ^ u * m ^ u := Nat.mul_le_mul_right _ (factorial_le_pow u)
      _ = (u * m) ^ u := (Nat.mul_pow u m u).symm
      _ ≤ u.factorial * (u * m + u).choose u := hdesc
  exact Nat.le_of_mul_le_mul_left hfac (Nat.factorial_pos u)

private lemma choose_le_pow (B k : ℕ) : B.choose k ≤ B ^ k := by
  have h1 : B.choose k ≤ B.descFactorial k := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
  exact h1.trans (Nat.descFactorial_le_pow B k)

private lemma card_blocks_bad_pair_le {a : ℕ → ℕ} (ha : FollowsRule a)
    {K t u v : ℕ} (hK : 2 ≤ K) (ht : 1 ≤ t) (hu : 1 ≤ u) (huv : u < v) (hvK : v ≤ K) :
    let P := K.factorial
    let M := t ^ P
    ((range M).filter (fun m =>
      (wt (a (3 * m + 1)) = u ∧ wt (a (3 * m + 2)) = v ∧ (a (3 * m + 1) &&& a (3 * m + 2)) ≠ 0) ∨
      (wt (a (3 * m + 1)) = v ∧ wt (a (3 * m + 2)) = u ∧ (a (3 * m + 1) &&& a (3 * m + 2)) ≠ 0) ∨
      (wt (a (3 * m + 2)) = u ∧ wt (a (3 * m + 3)) = v ∧ (a (3 * m + 2) &&& a (3 * m + 3)) ≠ 0) ∨
      (wt (a (3 * m + 2)) = v ∧ wt (a (3 * m + 3)) = u ∧ (a (3 * m + 2) &&& a (3 * m + 3)) ≠ 0))).card ≤
      3 * (5 * K) ^ K * t ^ (P - 1) := by
  intro P M
  set N := 3 * M + 1
  have hu_dvd : u ∣ P := Nat.dvd_factorial (by omega) (by omega)
  have hv_dvd : v ∣ P := Nat.dvd_factorial (by omega) (by omega)
  have hP_pos : 1 ≤ P := Nat.factorial_pos K
  set Bu := u * (4 * t ^ (P / u)) + u
  set Bv := v * (4 * t ^ (P / v)) + v
  have hN_le_u : N ≤ Bu.choose u := by
    have hpow : (4 * t ^ (P / u)) ^ u ≤ Bu.choose u := pow_le_choose_linear u _ hu
    have hpow_eq : (4 * t ^ (P / u)) ^ u = 4 ^ u * t ^ P := by
      rw [Nat.mul_pow, ← pow_mul, Nat.div_mul_cancel hu_dvd]
    have h4u : 4 ≤ 4 ^ u := by
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ u := Nat.pow_le_pow_right (by decide) hu
    have hM_pos : 1 ≤ M := Nat.one_le_pow P t (by omega)
    have hN_le : N ≤ 4 ^ u * M := by dsimp [N]; nlinarith
    rw [← hpow_eq] at hN_le
    exact hN_le.trans hpow
  have hN_le_v : N ≤ Bv.choose v := by
    have hpow : (4 * t ^ (P / v)) ^ v ≤ Bv.choose v := pow_le_choose_linear v _ (by omega)
    have hpow_eq : (4 * t ^ (P / v)) ^ v = 4 ^ v * t ^ P := by
      rw [Nat.mul_pow, ← pow_mul, Nat.div_mul_cancel hv_dvd]
    have h4v : 4 ≤ 4 ^ v := by
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ 4 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
    have hM_pos : 1 ≤ M := Nat.one_le_pow P t (by omega)
    have hN_le : N ≤ 4 ^ v * M := by dsimp [N]; nlinarith
    rw [← hpow_eq] at hN_le
    exact hN_le.trans hpow
  have hBu2 : 2 ≤ Bu := by
    have : 1 ≤ t ^ (P / u) := Nat.one_le_pow _ _ (by omega)
    dsimp [Bu]; nlinarith
  have hBv2 : 2 ≤ Bv := by
    have : 1 ≤ t ^ (P / v) := Nat.one_le_pow _ _ (by omega)
    dsimp [Bv]; nlinarith
  set O := (range N).filter (fun i => wt (a i) = u ∧
    ∃ j < N, wt (a j) = v ∧ (a i &&& a j) ≠ 0)
  have hO_card : O.card ≤ Bv * Bu.choose (u - 1) :=
    card_overlap_u_le ha hu (by omega) hBu2 hBv2 hN_le_u hN_le_v
  have hBv_le : Bv ≤ 5 * K * t ^ (P / v) := by
    have : 1 ≤ t ^ (P / v) := Nat.one_le_pow _ _ (by omega)
    dsimp [Bv]; nlinarith
  have hBu_le : Bu ≤ 5 * K * t ^ (P / u) := by
    have : 1 ≤ t ^ (P / u) := Nat.one_le_pow _ _ (by omega)
    dsimp [Bu]; nlinarith
  have hexp_le : P / v + (u - 1) * (P / u) ≤ P - 1 := by
    have hmul_u : u * (P / u) = P := Nat.mul_div_cancel' hu_dvd
    have hmul_v : v * (P / v) = P := Nat.mul_div_cancel' hv_dvd
    have hpu_pos : 0 < P / u :=
      Nat.div_pos (Nat.le_of_dvd hP_pos hu_dvd) (by omega)
    have hlt : P / v < P / u := by nlinarith
    have hsum_eq : u * (P / u) = P / u + (u - 1) * (P / u) := by
      cases u with
      | zero => omega
      | succ u' => simp [Nat.succ_mul, Nat.add_comm]
    omega
  have hO_bound : O.card ≤ (5 * K) ^ K * t ^ (P - 1) := by
    have h1 : Bu.choose (u - 1) ≤ (5 * K) ^ (u - 1) * t ^ ((u - 1) * (P / u)) := by
      calc
        Bu.choose (u - 1) ≤ Bu ^ (u - 1) := choose_le_pow Bu (u - 1)
        _ ≤ (5 * K * t ^ (P / u)) ^ (u - 1) := Nat.pow_le_pow_left hBu_le (u - 1)
        _ = (5 * K) ^ (u - 1) * t ^ ((u - 1) * (P / u)) := by
            rw [Nat.mul_pow, ← pow_mul, mul_comm (P / u)]
    have h2 : Bv * Bu.choose (u - 1) ≤
        (5 * K) ^ u * t ^ (P / v + (u - 1) * (P / u)) := by
      calc
        Bv * Bu.choose (u - 1)
          ≤ (5 * K * t ^ (P / v)) * ((5 * K) ^ (u - 1) * t ^ ((u - 1) * (P / u))) :=
            Nat.mul_le_mul hBv_le h1
        _ = ((5 * K) * (5 * K) ^ (u - 1)) * (t ^ (P / v) * t ^ ((u - 1) * (P / u))) := by ring
        _ = (5 * K) ^ u * t ^ (P / v + (u - 1) * (P / u)) := by
            rw [← pow_succ', show u - 1 + 1 = u by omega, ← pow_add]
    have h3 : (5 * K) ^ u ≤ (5 * K) ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : t ^ (P / v + (u - 1) * (P / u)) ≤ t ^ (P - 1) :=
      Nat.pow_le_pow_right ht hexp_le
    exact hO_card.trans (h2.trans (Nat.mul_le_mul h3 h4))
  set B1 := (range M).filter (fun m => 3 * m + 1 ∈ O)
  set B2 := (range M).filter (fun m => 3 * m + 2 ∈ O)
  set B3 := (range M).filter (fun m => 3 * m + 3 ∈ O)
  have hB1 : B1.card ≤ O.card :=
    Finset.card_le_card_of_injOn (fun m => 3 * m + 1)
      (fun m hm => (mem_filter.mp hm).2) (fun _ _ _ _ h => by dsimp at h; omega)
  have hB2 : B2.card ≤ O.card :=
    Finset.card_le_card_of_injOn (fun m => 3 * m + 2)
      (fun m hm => (mem_filter.mp hm).2) (fun _ _ _ _ h => by dsimp at h; omega)
  have hB3 : B3.card ≤ O.card :=
    Finset.card_le_card_of_injOn (fun m => 3 * m + 3)
      (fun m hm => (mem_filter.mp hm).2) (fun _ _ _ _ h => by dsimp at h; omega)
  have hsub : (range M).filter (fun m =>
      (wt (a (3 * m + 1)) = u ∧ wt (a (3 * m + 2)) = v ∧ (a (3 * m + 1) &&& a (3 * m + 2)) ≠ 0) ∨
      (wt (a (3 * m + 1)) = v ∧ wt (a (3 * m + 2)) = u ∧ (a (3 * m + 1) &&& a (3 * m + 2)) ≠ 0) ∨
      (wt (a (3 * m + 2)) = u ∧ wt (a (3 * m + 3)) = v ∧ (a (3 * m + 2) &&& a (3 * m + 3)) ≠ 0) ∨
      (wt (a (3 * m + 2)) = v ∧ wt (a (3 * m + 3)) = u ∧ (a (3 * m + 2) &&& a (3 * m + 3)) ≠ 0)) ⊆
      B1 ∪ (B2 ∪ B3) := by
    intro m hm
    simp only [mem_filter, mem_range] at hm
    rcases hm with ⟨hmM, h1 | h2 | h3 | h4⟩
    · apply mem_union_left
      refine mem_filter.mpr ⟨mem_range.mpr hmM, mem_filter.mpr ⟨mem_range.mpr (by omega), h1.1,
        ⟨3 * m + 2, by omega, h1.2.1, h1.2.2⟩⟩⟩
    · apply mem_union_right
      apply mem_union_left
      refine mem_filter.mpr ⟨mem_range.mpr hmM, mem_filter.mpr ⟨mem_range.mpr (by omega), h2.2.1,
        ⟨3 * m + 1, by omega, h2.1, by rw [Nat.and_comm]; exact h2.2.2⟩⟩⟩
    · apply mem_union_right
      apply mem_union_left
      refine mem_filter.mpr ⟨mem_range.mpr hmM, mem_filter.mpr ⟨mem_range.mpr (by omega), h3.1,
        ⟨3 * m + 3, by omega, h3.2.1, h3.2.2⟩⟩⟩
    · apply mem_union_right
      apply mem_union_right
      refine mem_filter.mpr ⟨mem_range.mpr hmM, mem_filter.mpr ⟨mem_range.mpr (by omega), h4.2.1,
        ⟨3 * m + 2, by omega, h4.1, by rw [Nat.and_comm]; exact h4.2.2⟩⟩⟩
  have hcard := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le B1 (B2 ∪ B3)).trans (Nat.add_le_add_left (Finset.card_union_le B2 B3) _))
  nlinarith

theorem OMA.solution : OMA.R_oeis_a357578_R1_H2_R1.H1 := by
  intro a ha K
  rw [Set.infinite_iff_exists_gt]
  intro N₀
  by_contra hbounded
  push Not at hbounded
  set N₁ := N₀ + 3
  set K' := max K 2
  have hK'2 : 2 ≤ K' := le_max_right K 2
  have hwt_le : ∀ n : ℕ, N₁ ≤ n → wt (a n) ≤ K' := by
    intro n hn
    have hstep := a_wt_succ2 ha (n - 2)
    rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at hstep
    have hleK : wt (Nat.xor (a (n - 2)) (a (n - 1))) ≤ K := by
      by_contra hgt
      have hmem : n - 2 ∈ {j : ℕ | K < (Nat.xor (a j) (a (j + 1))).bitIndices.length} := by
        change K < wt (Nat.xor (a (n - 2)) (a (n - 2 + 1)))
        rw [show n - 2 + 1 = n - 1 by omega]
        omega
      have := hbounded (n - 2) hmem
      omega
    rw [hstep]
    exact hleK.trans (le_max_left K 2)
  set P := K'.factorial
  have hP2 : 2 ≤ P := by
    have : (2 : ℕ).factorial ≤ K'.factorial := Nat.factorial_le hK'2
    norm_num at this
    exact this
  set t := (K' + 1) * (N₁ + 1 + 3 * K' ^ 2 * (5 * K') ^ K') + 1
  have ht1 : 1 ≤ t := by omega
  set M := t ^ P
  have hM_eq : M = t * t ^ (P - 1) := by
    dsimp [M]
    rw [← pow_succ', show P - 1 + 1 = P by omega]
  set pairPred : ℕ → ℕ → ℕ → Prop := fun u v m =>
    (wt (a (3 * m + 1)) = u ∧ wt (a (3 * m + 2)) = v ∧ (a (3 * m + 1) &&& a (3 * m + 2)) ≠ 0) ∨
    (wt (a (3 * m + 1)) = v ∧ wt (a (3 * m + 2)) = u ∧ (a (3 * m + 1) &&& a (3 * m + 2)) ≠ 0) ∨
    (wt (a (3 * m + 2)) = u ∧ wt (a (3 * m + 3)) = v ∧ (a (3 * m + 2) &&& a (3 * m + 3)) ≠ 0) ∨
    (wt (a (3 * m + 2)) = v ∧ wt (a (3 * m + 3)) = u ∧ (a (3 * m + 2) &&& a (3 * m + 3)) ≠ 0)
  set pairs := (Icc 1 K' ×ˢ Icc 1 K').filter (fun p => p.1 < p.2)
  set Bad := (range M).filter (fun m => m < N₁) ∪
    pairs.biUnion (fun p => (range M).filter (fun m => pairPred p.1 p.2 m))
  have hBad_card : Bad.card ≤ N₁ + 3 * K' ^ 2 * (5 * K') ^ K' * t ^ (P - 1) := by
    have h1 : ((range M).filter (fun m => m < N₁)).card ≤ N₁ := by
      have hsub : (range M).filter (fun m => m < N₁) ⊆ range N₁ := fun m hm =>
        mem_range.mpr (mem_filter.mp hm).2
      exact (Finset.card_le_card hsub).trans (by simp)
    have hpairs_card : pairs.card ≤ K' ^ 2 := by
      have hsub : pairs ⊆ Icc 1 K' ×ˢ Icc 1 K' := Finset.filter_subset _ _
      exact (Finset.card_le_card hsub).trans (by simp [sq])
    have h2 : (pairs.biUnion (fun p => (range M).filter (fun m => pairPred p.1 p.2 m))).card ≤
        3 * K' ^ 2 * (5 * K') ^ K' * t ^ (P - 1) := by
      refine Finset.card_biUnion_le.trans ?_
      have hsum : ∑ p ∈ pairs, ((range M).filter (fun m => pairPred p.1 p.2 m)).card ≤
          ∑ _p ∈ pairs, (3 * (5 * K') ^ K' * t ^ (P - 1)) := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [pairs, mem_filter, mem_product, mem_Icc] at hp
        exact card_blocks_bad_pair_le ha hK'2 ht1 hp.1.1.1 hp.2 hp.1.2.2
      refine hsum.trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      calc
        pairs.card * (3 * (5 * K') ^ K' * t ^ (P - 1))
          ≤ K' ^ 2 * (3 * (5 * K') ^ K' * t ^ (P - 1)) := Nat.mul_le_mul_right _ hpairs_card
        _ = 3 * K' ^ 2 * (5 * K') ^ K' * t ^ (P - 1) := by ring
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  have hgood_step : ∀ m < M, m ∉ Bad →
      wt (a (3 * m + 1)) + 4 ≤ wt (a (3 * (m + 1) + 1)) := by
    intro m hmM hnbad
    have hmN₁ : N₁ ≤ m := by
      by_contra hlt
      apply hnbad
      exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hmM, by omega⟩)
    have hdisj1 : a (3 * m + 1) &&& a (3 * m + 2) = 0 := by
      by_contra hne
      set u := wt (a (3 * m + 1))
      set v := wt (a (3 * m + 2))
      have hu1 : 1 ≤ u := wt_pos_of_pos (a_pos ha _)
      have hv1 : 1 ≤ v := wt_pos_of_pos (a_pos ha _)
      have huK : u ≤ K' := hwt_le (3 * m + 1) (by omega)
      have hvK : v ≤ K' := hwt_le (3 * m + 2) (by omega)
      have hne_uv : u ≠ v := by
        have h1 := (a_parity ha m).2.1
        have h2 := (a_parity ha m).2.2
        omega
      apply hnbad
      apply mem_union_right
      rcases lt_or_gt_of_ne hne_uv with hlt | hgt
      · refine mem_biUnion.mpr ⟨(u, v), ?_, mem_filter.mpr ⟨mem_range.mpr hmM, Or.inl ⟨rfl, rfl, hne⟩⟩⟩
        simp only [pairs, mem_filter, mem_product, mem_Icc]; exact ⟨⟨⟨hu1, huK⟩, ⟨hv1, hvK⟩⟩, hlt⟩
      · refine mem_biUnion.mpr ⟨(v, u), ?_, mem_filter.mpr ⟨mem_range.mpr hmM, Or.inr (Or.inl ⟨rfl, rfl, hne⟩)⟩⟩
        simp only [pairs, mem_filter, mem_product, mem_Icc]; exact ⟨⟨⟨hv1, hvK⟩, ⟨hu1, huK⟩⟩, hgt⟩
    have hdisj2 : a (3 * m + 2) &&& a (3 * m + 3) = 0 := by
      by_contra hne
      set u := wt (a (3 * m + 2))
      set v := wt (a (3 * m + 3))
      have hu1 : 1 ≤ u := wt_pos_of_pos (a_pos ha _)
      have hv1 : 1 ≤ v := wt_pos_of_pos (a_pos ha _)
      have huK : u ≤ K' := hwt_le (3 * m + 2) (by omega)
      have hvK : v ≤ K' := hwt_le (3 * m + 3) (by omega)
      have hne_uv : u ≠ v := by
        have h1 := (a_parity ha m).2.2
        have h2 := (a_parity ha (m + 1)).1
        rw [show 3 * (m + 1) = 3 * m + 3 by omega] at h2
        omega
      apply hnbad
      apply mem_union_right
      rcases lt_or_gt_of_ne hne_uv with hlt | hgt
      · refine mem_biUnion.mpr ⟨(u, v), ?_,
          mem_filter.mpr ⟨mem_range.mpr hmM, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hne⟩))⟩⟩
        simp only [pairs, mem_filter, mem_product, mem_Icc]; exact ⟨⟨⟨hu1, huK⟩, ⟨hv1, hvK⟩⟩, hlt⟩
      · refine mem_biUnion.mpr ⟨(v, u), ?_,
          mem_filter.mpr ⟨mem_range.mpr hmM, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hne⟩))⟩⟩
        simp only [pairs, mem_filter, mem_product, mem_Icc]; exact ⟨⟨⟨hv1, hvK⟩, ⟨hu1, huK⟩⟩, hgt⟩
    have h3 : wt (a (3 * m + 3)) = wt (a (3 * m + 1)) + wt (a (3 * m + 2)) := by
      have hx := wt_xor_add_two_and (a (3 * m + 1)) (a (3 * m + 2))
      rw [hdisj1] at hx
      have hw0 : wt 0 = 0 := rfl
      rw [hw0, mul_zero, add_zero] at hx
      have hrec := a_wt_succ2 ha (3 * m + 1)
      rw [show 3 * m + 1 + 2 = 3 * m + 3 by omega, show 3 * m + 1 + 1 = 3 * m + 2 by omega] at hrec
      omega
    have h4 : wt (a (3 * (m + 1) + 1)) = wt (a (3 * m + 2)) + wt (a (3 * m + 3)) := by
      have hx := wt_xor_add_two_and (a (3 * m + 2)) (a (3 * m + 3))
      rw [hdisj2] at hx
      have hw0 : wt 0 = 0 := rfl
      rw [hw0, mul_zero, add_zero] at hx
      have hrec := a_wt_succ2 ha (3 * m + 2)
      rw [show 3 * m + 2 + 2 = 3 * (m + 1) + 1 by omega,
        show 3 * m + 2 + 1 = 3 * m + 3 by omega] at hrec
      omega
    have heven := wt_three_mul_add_two_ge_two ha m
    omega
  have hgroup_hit : ∀ q < M / (K' + 1), ∃ r < K' + 1, q * (K' + 1) + r ∈ Bad := by
    intro q hq
    by_contra hnone
    push Not at hnone
    have hq_bound : (q + 1) * (K' + 1) ≤ M := by
      have h1 : q + 1 ≤ M / (K' + 1) := by omega
      exact (Nat.mul_le_mul_right (K' + 1) h1).trans (Nat.div_mul_le_self M (K' + 1))
    have hgrow : ∀ j ≤ K', 4 * j ≤ wt (a (3 * (q * (K' + 1) + j) + 1)) := by
      intro j
      induction j with
      | zero => intro _; omega
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hstep := hgood_step (q * (K' + 1) + j) (by nlinarith) (hnone j (by omega))
        rw [show q * (K' + 1) + j + 1 = q * (K' + 1) + (j + 1) by omega] at hstep
        omega
    have hbig := hgrow K' le_rfl
    have hqN₁ : N₁ ≤ q * (K' + 1) + K' := by
      have hnb : q * (K' + 1) + K' ∉ Bad := hnone K' (by omega)
      by_contra hlt
      apply hnb
      exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by nlinarith), by omega⟩)
    have hsmall := hwt_le (3 * (q * (K' + 1) + K') + 1) (by omega)
    omega
  have hdiv_le_Bad : M / (K' + 1) ≤ Bad.card := by
    let pick : ℕ → ℕ := fun q =>
      if h : q < M / (K' + 1) then q * (K' + 1) + (hgroup_hit q h).choose else 0
    have hmaps : ∀ q ∈ range (M / (K' + 1)), pick q ∈ Bad := by
      intro q hq
      have hq' := mem_range.mp hq
      simp only [pick, dif_pos hq']
      exact (hgroup_hit q hq').choose_spec.2
    have hinj : Set.InjOn pick (range (M / (K' + 1)) : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ hEq
      have h1 := mem_range.mp hq₁
      have h2 := mem_range.mp hq₂
      simp only [pick, dif_pos h1, dif_pos h2] at hEq
      have hr1 := (hgroup_hit q₁ h1).choose_spec.1
      have hr2 := (hgroup_hit q₂ h2).choose_spec.1
      nlinarith
    have hcard := Finset.card_le_card_of_injOn pick hmaps hinj
    simpa using hcard
  have hM_lt : M < (K' + 1) * (Bad.card + 1) := by
    have hlt := Nat.lt_div_mul_add (a := M) (b := K' + 1) (by omega)
    nlinarith
  have htp1 : 1 ≤ t ^ (P - 1) := Nat.one_le_pow _ _ ht1
  have hBad_plus : Bad.card + 1 ≤ (N₁ + 1 + 3 * K' ^ 2 * (5 * K') ^ K') * t ^ (P - 1) := by
    calc
      Bad.card + 1 ≤ (N₁ + 1) + 3 * K' ^ 2 * (5 * K') ^ K' * t ^ (P - 1) := by omega
      _ ≤ (N₁ + 1) * t ^ (P - 1) + 3 * K' ^ 2 * (5 * K') ^ K' * t ^ (P - 1) :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_right _ htp1) _
      _ = (N₁ + 1 + 3 * K' ^ 2 * (5 * K') ^ K') * t ^ (P - 1) := by ring
  have hfinal : (K' + 1) * (Bad.card + 1) ≤ M := by
    rw [hM_eq]
    calc
      (K' + 1) * (Bad.card + 1)
        ≤ (K' + 1) * ((N₁ + 1 + 3 * K' ^ 2 * (5 * K') ^ K') * t ^ (P - 1)) :=
          Nat.mul_le_mul_left _ hBad_plus
      _ = ((K' + 1) * (N₁ + 1 + 3 * K' ^ 2 * (5 * K') ^ K')) * t ^ (P - 1) := by ring
      _ ≤ t * t ^ (P - 1) := Nat.mul_le_mul_right _ (by dsimp [t]; omega)
  omega
