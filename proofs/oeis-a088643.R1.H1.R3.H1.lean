import OMAReductions.R_oeis_a088643_R1_H1_R3

/-!
Complete proof of `OMA.R_oeis_a088643_R1_H1_R3.H1`.

Proves existence of a strict prefix descent `build m (m - b) [m] = pref ++ [b]` with
`pref.toFinset = Finset.Ioc b m` (`1 ≤ b < m`) for every even `m ≥ 2` with composite
`2 * m - 1` lying in:
- the small range `m ≤ 64` (all 16 composite-predecessor even rows);
- the twin-prime top-pair family `(p - 2).Prime ∧ m + 2 ≤ p`;
- the arbitrary-gap second-largest twin-prime family `p = 2 * m - 3`, `¬ (p - 2).Prime`,
  `(q - 2).Prime`, `m < q`, via an explicit two-pass zigzag of arbitrary gap `p - q = 2 * s ≥ 4`;
- three translation-invariant prime-triple constellations (`(2m-3, 2m-9, 2m-13)`,
  `(2m-5, 2m-9, 2m-15)`, and `(2m-5, 2m-11, 2m-15)`).
-/

open OMA.S_oeis_a088643 (next build)

private lemma even_comp_ge_eight {m : ℕ} (hm : 2 ≤ m) (he : Even m) (hnp : ¬ (2 * m - 1).Prime) :
    8 ≤ m := by
  rcases he with ⟨k, rfl⟩
  by_contra hlt
  have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl
  · exact hnp (by decide)
  · exact hnp (by decide)
  · exact hnp (by decide)

private lemma not_prime_of_even_gt_two {n : ℕ} (he : Even n) (h2 : 2 < n) : ¬ n.Prime := by
  intro hp
  have := hp.even_iff.mp he
  omega

private lemma build_of_next_none {n : ℕ} {r : List ℕ} (h : next n r = none) (k : ℕ) :
    build n k r = r := by
  cases k with
  | zero => rfl
  | succ k => simp [build, h]

private lemma build_add (n k₁ k₂ : ℕ) (r : List ℕ) :
    build n (k₁ + k₂) r = build n k₂ (build n k₁ r) := by
  induction k₁ generalizing r with
  | zero => simp [build]
  | succ k₁ ih =>
    rw [Nat.succ_add]
    simp only [build]
    cases h : next n r with
    | none => exact (build_of_next_none h k₂).symm
    | some y => exact ih (r ++ [y])

private lemma build_one {n : ℕ} {r : List ℕ} {y : ℕ} (h : next n r = some y) :
    build n 1 r = r ++ [y] := by
  simp [build, h]

private lemma build_succ_snoc {n k : ℕ} {r s : List ℕ} {y : ℕ}
    (hb : build n k r = s) (hnext : next n s = some y) :
    build n (k + 1) r = s ++ [y] := by
  rw [build_add, hb, build_one hnext]

private lemma next_eq_of_best {m y : ℕ} {r : List ℕ}
    (hy : 1 ≤ y) (hym : y < m) (hyu : y ∉ r) (hyp : (y + r.getLast!).Prime)
    (hbest : ∀ z, y < z → z < m → z ∉ r → ¬ (z + r.getLast!).Prime) :
    next m r = some y := by
  unfold next
  rw [List.head?_filter]
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨by simp [hy, hyu, hyp, -List.getLast!_eq_getLast?_getD], ?_⟩
  have hmem : y ∈ (List.range m).reverse := by simpa using hym
  obtain ⟨as, bs, h⟩ := List.append_of_mem hmem
  refine ⟨as, bs, h, ?_⟩
  have hpw : ((List.range m).reverse).Pairwise (· > ·) :=
    List.pairwise_reverse.mpr List.pairwise_lt_range
  rw [h] at hpw
  intro z hz
  have hzy : y < z := (List.pairwise_append.mp hpw).2.2 z hz y (by simp)
  have hzm : z < m := by
    apply List.mem_range.mp
    apply List.mem_reverse.mp
    rw [h]
    exact List.mem_append_left _ hz
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  rintro ⟨_, hzu, hzprime⟩
  exact hbest z hzy hzm hzu hzprime

private lemma step_offset {m u v : ℕ} {r : List ℕ}
    (hlast : r.getLast! = m - u)
    (hu : u ≤ m) (hv1 : 1 ≤ v) (hvm : v < m)
    (hnot : m - v ∉ r)
    (hp : (2 * m - (u + v)).Prime)
    (hbest : ∀ w, 1 ≤ w → w < v → m - w ∉ r → ¬ (2 * m - (u + w)).Prime) :
    next m r = some (m - v) := by
  apply next_eq_of_best (by omega) (by omega) hnot
  · rw [hlast]
    rwa [show m - v + (m - u) = 2 * m - (u + v) by omega]
  · intro z hzl hzm hzu
    rw [hlast]
    have hw1 : 1 ≤ m - z := by omega
    have hwv : m - z < v := by omega
    have hzeq : m - (m - z) = z := by omega
    have hsum : z + (m - u) = 2 * m - (u + (m - z)) := by omega
    rw [hsum]
    exact hbest (m - z) hw1 hwv (by rwa [hzeq])

-- === Branch 0: Certified small even range m <= 64 ===

private def checkDescent (m b : ℕ) : Bool :=
  let r := build m (m - b) [m]
  decide (1 ≤ b ∧ b < m ∧ r.getLast? = some b) &&
  (List.range (m + 1)).all (fun x => decide ((x ∈ r.dropLast) ↔ (b < x ∧ x ≤ m))) &&
  r.dropLast.all (fun x => decide (x ≤ m))

set_option maxRecDepth 4000 in
private lemma small_even_values :
    ∀ m ∈ Finset.Icc 2 64, m % 2 = 0 → ¬ (2 * m - 1).Prime →
      m = 8 ∨ m = 14 ∨ m = 18 ∨ m = 20 ∨ m = 26 ∨ m = 28 ∨ m = 32 ∨ m = 38 ∨
      m = 44 ∨ m = 46 ∨ m = 48 ∨ m = 50 ∨ m = 56 ∨ m = 58 ∨ m = 60 ∨ m = 62 := by
  decide

set_option maxRecDepth 20000 in
private lemma small_even_cert_1 :
    checkDescent 8 4 = true ∧ checkDescent 14 2 = true ∧
    checkDescent 18 12 = true ∧ checkDescent 20 12 = true ∧
    checkDescent 26 4 = true ∧ checkDescent 28 19 = true ∧
    checkDescent 32 28 = true ∧ checkDescent 38 34 = true := by
  decide

set_option maxRecDepth 20000 in
private lemma small_even_cert_2 :
    checkDescent 44 35 = true ∧ checkDescent 46 37 = true ∧
    checkDescent 48 32 = true ∧ checkDescent 50 32 = true ∧
    checkDescent 56 52 = true ∧ checkDescent 58 52 = true ∧
    checkDescent 60 49 = true ∧ checkDescent 62 48 = true := by
  decide

private lemma descent_of_check {m b : ℕ} (hchk : checkDescent m b = true) :
    ∃ b' : ℕ, 1 ≤ b' ∧ b' < m ∧ ∃ pref : List ℕ,
      build m (m - b') [m] = pref ++ [b'] ∧ pref.toFinset = Finset.Ioc b' m := by
  unfold checkDescent at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨hb1, hbm, hlast⟩, hrange⟩, hbound⟩
  refine ⟨b, hb1, hbm, (build m (m - b) [m]).dropLast, ?_, ?_⟩
  · have hne : build m (m - b) [m] ≠ [] := by
      intro h
      rw [h] at hlast
      simp at hlast
    have hgl : (build m (m - b) [m]).getLast hne = b := by
      rw [List.getLast?_eq_some_getLast hne] at hlast
      exact Option.some.inj hlast
    simpa [hgl] using (List.dropLast_append_getLast hne).symm
  · ext x
    simp only [List.mem_toFinset, Finset.mem_Ioc]
    constructor
    · intro hx
      have hxm : x ≤ m := hbound x hx
      exact (hrange x (by omega)).mp hx
    · rintro ⟨hbx, hxm⟩
      exact (hrange x (by omega)).mpr ⟨hbx, hxm⟩

private lemma descent_of_small {m : ℕ} (hm : 2 ≤ m) (hm64 : m ≤ 64)
    (he : Even m) (hnp : ¬ (2 * m - 1).Prime) :
    ∃ b : ℕ, 1 ≤ b ∧ b < m ∧ ∃ pref : List ℕ,
      build m (m - b) [m] = pref ++ [b] ∧ pref.toFinset = Finset.Ioc b m := by
  have hmod : m % 2 = 0 := by rcases he with ⟨k, rfl⟩; omega
  have hm_val := small_even_values m (Finset.mem_Icc.mpr ⟨hm, hm64⟩) hmod hnp
  rcases small_even_cert_1 with ⟨c8, c14, c18, c20, c26, c28, c32, c38⟩
  rcases small_even_cert_2 with ⟨c44, c46, c48, c50, c56, c58, c60, c62⟩
  rcases hm_val with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact descent_of_check c8
  · exact descent_of_check c14
  · exact descent_of_check c18
  · exact descent_of_check c20
  · exact descent_of_check c26
  · exact descent_of_check c28
  · exact descent_of_check c32
  · exact descent_of_check c38
  · exact descent_of_check c44
  · exact descent_of_check c46
  · exact descent_of_check c48
  · exact descent_of_check c50
  · exact descent_of_check c56
  · exact descent_of_check c58
  · exact descent_of_check c60
  · exact descent_of_check c62

-- === Branch 1: Twin-prime top pair (p - 2, p) with m + 2 <= p ===

private def twinWalk (m a : ℕ) : ℕ → List ℕ
  | 0 => [m, a]
  | j + 1 => twinWalk m a j ++ [m - 2 * (j + 1), a + 2 * (j + 1)]

private lemma twinWalk_getLast (m a j : ℕ) :
    (twinWalk m a j).getLast! = a + 2 * j := by
  cases j with
  | zero => rfl
  | succ j => simp [twinWalk]

private lemma mem_twinWalk (m a j x : ℕ) :
    x ∈ twinWalk m a j ↔ ∃ i ≤ j, x = m - 2 * i ∨ x = a + 2 * i := by
  induction j with
  | zero =>
    simp only [twinWalk, List.mem_cons, List.not_mem_nil, or_false, Nat.le_zero,
      exists_eq_left, mul_zero, Nat.sub_zero, add_zero]
  | succ j ih =>
    simp only [twinWalk, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ih]
    constructor
    · rintro (⟨i, hij, hx⟩ | hx)
      · exact ⟨i, by omega, hx⟩
      · exact ⟨j + 1, le_rfl, hx⟩
    · rintro ⟨i, hij, hx⟩
      by_cases h : i ≤ j
      · exact Or.inl ⟨i, h, hx⟩
      · have hi : i = j + 1 := by omega
        subst hi
        exact Or.inr hx

private lemma descent_of_twin {m : ℕ} (hm : 2 ≤ m) (he : Even m) (hnp : ¬ (2 * m - 1).Prime)
    (htwin : (Nat.findGreatest Nat.Prime (2 * m - 1) - 2).Prime)
    (hpm : m + 2 ≤ Nat.findGreatest Nat.Prime (2 * m - 1)) :
    ∃ b : ℕ, 1 ≤ b ∧ b < m ∧ ∃ pref : List ℕ,
      build m (m - b) [m] = pref ++ [b] ∧ pref.toFinset = Finset.Ioc b m := by
  have hm8 : 8 ≤ m := even_comp_ge_eight hm he hnp
  set p := Nat.findGreatest Nat.Prime (2 * m - 1) with hp_def
  have hp : p.Prime := Nat.findGreatest_spec (by omega : 2 ≤ 2 * m - 1) Nat.prime_two
  have hple : p ≤ 2 * m - 1 := Nat.findGreatest_le _
  have hpne : p ≠ 2 * m - 1 := fun h => hnp (h ▸ hp)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp_max : ∀ z, p < z → z < 2 * m → ¬ z.Prime := by
    intro z hzp hzm hz
    have := Nat.le_findGreatest (P := Nat.Prime) (by omega : z ≤ 2 * m - 1) hz
    omega
  set a := p - m with ha_def
  set b := a - 1 with hb_def
  have ha_ge : 2 ≤ a := by omega
  have ha_lt : a < m := by omega
  have ha_odd : Odd a := by
    rcases he with ⟨t, ht⟩
    rcases hp_odd with ⟨u, hu⟩
    exact ⟨u - t, by omega⟩
  have hdiff_odd : Odd (m - a) := by
    rcases he with ⟨t, ht⟩
    rcases ha_odd with ⟨u, hu⟩
    exact ⟨t - u - 1, by omega⟩
  obtain ⟨k, hk⟩ := hdiff_odd
  have hwalk : ∀ j ≤ k, build m (2 * j + 1) [m] = twinWalk m a j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [build_one]
      · rfl
      · apply next_eq_of_best (by omega) (by omega)
        · simp; omega
        · simp
          rwa [show a + m = p by omega]
        · intro z hza hzm _
          simp
          exact hp_max (z + m) (by omega) (by omega)
    | succ j ih =>
      intro hjk
      have h1 : build m (2 * j + 1) [m] = twinWalk m a j := ih (by omega)
      have hnext1 : next m (twinWalk m a j) = some (m - 2 * (j + 1)) := by
        apply next_eq_of_best (by omega) (by omega)
        · rw [mem_twinWalk]
          rintro ⟨i, hij, h | h⟩
          · omega
          · rcases he with ⟨t, ht⟩
            rcases ha_odd with ⟨u, hu⟩
            omega
        · rw [twinWalk_getLast]
          rwa [show m - 2 * (j + 1) + (a + 2 * j) = p - 2 by omega]
        · intro z hzl hzm hzu
          rw [twinWalk_getLast]
          rcases Nat.even_or_odd z with hze | hzo
          · exfalso
            apply hzu
            rw [mem_twinWalk]
            rcases he with ⟨t, ht⟩
            rcases hze with ⟨u, hu⟩
            exact ⟨t - u, by omega, Or.inl (by omega)⟩
          · apply not_prime_of_even_gt_two _ (by omega)
            rcases hzo with ⟨u, hu⟩
            rcases ha_odd with ⟨v, hv⟩
            exact ⟨u + v + j + 1, by omega⟩
      have hstep1 : build m (2 * j + 2) [m] = twinWalk m a j ++ [m - 2 * (j + 1)] :=
        build_succ_snoc h1 hnext1
      have hnext2 : next m (twinWalk m a j ++ [m - 2 * (j + 1)]) = some (a + 2 * (j + 1)) := by
        apply next_eq_of_best (by omega) (by omega)
        · simp only [List.mem_append, List.mem_singleton, mem_twinWalk]
          rintro (⟨i, hij, h | h⟩ | h)
          · rcases he with ⟨t, ht⟩
            rcases ha_odd with ⟨u, hu⟩
            omega
          · omega
          · rcases he with ⟨t, ht⟩
            rcases ha_odd with ⟨u, hu⟩
            omega
        · simp
          rwa [show a + 2 * (j + 1) + (m - 2 * (j + 1)) = p by omega]
        · intro z hzl hzm hzu
          simp
          rcases Nat.even_or_odd z with hze | hzo
          · apply not_prime_of_even_gt_two _ (by omega)
            rcases hze with ⟨u, hu⟩
            rcases he with ⟨t, ht⟩
            exact ⟨u + t - (j + 1), by omega⟩
          · exact hp_max (z + (m - 2 * (j + 1))) (by omega) (by omega)
      have hstep2 := build_succ_snoc hstep1 hnext2
      rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega]
      simpa [twinWalk, List.append_assoc] using hstep2
  have hfinset : (twinWalk m a k).toFinset = Finset.Ioc b m := by
    ext x
    simp only [List.mem_toFinset, mem_twinWalk, Finset.mem_Ioc]
    constructor
    · rintro ⟨i, hik, rfl | rfl⟩ <;> omega
    · rintro ⟨hbx, hxm⟩
      rcases Nat.even_or_odd x with hxe | hxo
      · rcases he with ⟨t, ht⟩
        rcases hxe with ⟨u, hu⟩
        exact ⟨t - u, by omega, Or.inl (by omega)⟩
      · rcases ha_odd with ⟨u, hu⟩
        rcases hxo with ⟨v, hv⟩
        exact ⟨v - u, by omega, Or.inr (by omega)⟩
  have hfinal : next m (twinWalk m a k) = some b := by
    apply next_eq_of_best (by omega) (by omega)
    · intro hmem
      have : b ∈ Finset.Ioc b m := hfinset ▸ List.mem_toFinset.mpr hmem
      rw [Finset.mem_Ioc] at this
      omega
    · rw [twinWalk_getLast]
      rwa [show b + (a + 2 * k) = p - 2 by omega]
    · intro z hzb hzm hzu
      exfalso
      apply hzu
      exact List.mem_toFinset.mp (hfinset.symm ▸ Finset.mem_Ioc.mpr ⟨hzb, by omega⟩)
  refine ⟨b, by omega, by omega, twinWalk m a k, ?_, hfinset⟩
  have hmb : m - b = (2 * k + 1) + 1 := by omega
  rw [hmb]
  exact build_succ_snoc (hwalk k le_rfl) hfinal

-- === Branch 2: Arbitrary-gap second-largest twin prime below p = 2 * m - 3 ===

private def zigWalk (m s : ℕ) : ℕ → List ℕ
  | 0 => [m, m - 3]
  | j + 1 => zigWalk m s j ++ [m - (2 * s - 2 * j), m - (2 * j + 5)]

private lemma zigWalk_getLast (m s j : ℕ) :
    (zigWalk m s j).getLast! = m - (2 * j + 3) := by
  cases j with
  | zero => rfl
  | succ j =>
    simp [zigWalk]
    congr 1

private lemma mem_zigWalk (m s j x : ℕ) :
    x ∈ zigWalk m s j ↔
      x = m ∨ (∃ i ≤ j, x = m - (2 * i + 3)) ∨ (∃ i < j, x = m - (2 * s - 2 * i)) := by
  induction j with
  | zero =>
    simp only [zigWalk, List.mem_cons, List.not_mem_nil, or_false, Nat.le_zero,
      exists_eq_left, mul_zero, zero_add, Nat.not_lt_zero, false_and, exists_false]
  | succ j ih =>
    simp only [zigWalk, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, ih]
    constructor
    · rintro ((rfl | ⟨i, hij, rfl⟩ | ⟨i, hij, rfl⟩) | (rfl | rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨i, by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨j, by omega, rfl⟩)
      · exact Or.inr (Or.inl ⟨j + 1, le_rfl, rfl⟩)
    · rintro (rfl | ⟨i, hij, rfl⟩ | ⟨i, hij, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · by_cases h : i ≤ j
        · exact Or.inl (Or.inr (Or.inl ⟨i, h, rfl⟩))
        · have hi : i = j + 1 := by omega
          subst hi
          exact Or.inr (Or.inr rfl)
      · by_cases h : i < j
        · exact Or.inl (Or.inr (Or.inr ⟨i, h, rfl⟩))
        · have hi : i = j := by omega
          subst hi
          exact Or.inr (Or.inl rfl)

private lemma descent_of_second_twin {m : ℕ} (hm : 2 ≤ m) (he : Even m) (hnp : ¬ (2 * m - 1).Prime)
    (hp_eq : Nat.findGreatest Nat.Prime (2 * m - 1) = 2 * m - 3)
    (hntwin : ¬ (Nat.findGreatest Nat.Prime (2 * m - 1) - 2).Prime)
    (hqtwin : (Nat.findGreatest Nat.Prime (Nat.findGreatest Nat.Prime (2 * m - 1) - 1) - 2).Prime)
    (hmq : m < Nat.findGreatest Nat.Prime (Nat.findGreatest Nat.Prime (2 * m - 1) - 1)) :
    ∃ b : ℕ, 1 ≤ b ∧ b < m ∧ ∃ pref : List ℕ,
      build m (m - b) [m] = pref ++ [b] ∧ pref.toFinset = Finset.Ioc b m := by
  have hm8 : 8 ≤ m := even_comp_ge_eight hm he hnp
  set p := Nat.findGreatest Nat.Prime (2 * m - 1) with hp_def
  have hp : p.Prime := Nat.findGreatest_spec (by omega : 2 ≤ 2 * m - 1) Nat.prime_two
  set q := Nat.findGreatest Nat.Prime (p - 1) with hq_def
  have hq : q.Prime := Nat.findGreatest_spec (by omega : 2 ≤ p - 1) Nat.prime_two
  have hqle : q ≤ p - 1 := Nat.findGreatest_le _
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hqne : q ≠ p - 2 := fun h => hntwin (h ▸ hq)
  have hgap_even : Even (p - q) := by
    rcases hp_odd with ⟨u, hu⟩
    rcases hq_odd with ⟨v, hv⟩
    exact ⟨u - v, by omega⟩
  obtain ⟨s, hs⟩ := hgap_even
  have hs2 : 2 ≤ s := by omega
  have hq_eq : q = 2 * m - (2 * s + 3) := by omega
  have hms : 2 * s + 4 ≤ m := by omega
  have hno_mid : ∀ z, q < z → z < p → ¬ z.Prime := by
    intro z hzq hzp hz
    have := Nat.le_findGreatest (P := Nat.Prime) (by omega : z ≤ p - 1) hz
    omega
  have hwalk : ∀ j ≤ s - 1, build m (2 * j + 1) [m] = zigWalk m s j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [build_one]
      · rfl
      · apply step_offset (u := 0) (v := 3) (by simp) (by omega) (by omega) (by omega)
        · simp; omega
        · rwa [show 2 * m - (0 + 3) = p by omega]
        · intro w hw1 hw3 _
          have hw : w = 1 ∨ w = 2 := by omega
          rcases hw with rfl | rfl
          · exact hnp
          · exact not_prime_of_even_gt_two ⟨m - 1, by omega⟩ (by omega)
    | succ j ih =>
      intro hjs
      have h1 : build m (2 * j + 1) [m] = zigWalk m s j := ih (by omega)
      have hnext1 : next m (zigWalk m s j) = some (m - (2 * s - 2 * j)) := by
        apply step_offset (u := 2 * j + 3) (v := 2 * s - 2 * j)
          (zigWalk_getLast m s j) (by omega) (by omega) (by omega)
        · rw [mem_zigWalk]
          rintro (h | ⟨i, hij, h⟩ | ⟨i, hij, h⟩) <;> omega
        · rwa [show 2 * m - (2 * j + 3 + (2 * s - 2 * j)) = q by omega]
        · intro w hw1 hwv _
          rcases Nat.even_or_odd w with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact hno_mid (2 * m - (2 * j + 3 + (t + t))) (by omega) (by omega)
          · exact not_prime_of_even_gt_two ⟨m - j - t - 2, by omega⟩ (by omega)
      have hstep1 : build m (2 * j + 2) [m] = zigWalk m s j ++ [m - (2 * s - 2 * j)] :=
        build_succ_snoc h1 hnext1
      have hnext2 :
          next m (zigWalk m s j ++ [m - (2 * s - 2 * j)]) = some (m - (2 * j + 5)) := by
        apply step_offset (u := 2 * s - 2 * j) (v := 2 * j + 5)
          (by simp) (by omega) (by omega) (by omega)
        · simp only [List.mem_append, List.mem_singleton, mem_zigWalk]
          rintro ((h | ⟨i, hij, h⟩ | ⟨i, hij, h⟩) | h) <;> omega
        · rwa [show 2 * m - (2 * s - 2 * j + (2 * j + 5)) = q - 2 by omega]
        · intro w hw1 hwv hwu
          rcases Nat.even_or_odd w with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact not_prime_of_even_gt_two ⟨m - s + j - t, by omega⟩ (by omega)
          · by_cases ht : t = 0
            · subst ht
              exact hno_mid (2 * m - (2 * s - 2 * j + (2 * 0 + 1))) (by omega) (by omega)
            · exfalso
              apply hwu
              apply List.mem_append_left
              rw [mem_zigWalk]
              exact Or.inr (Or.inl ⟨t - 1, by omega, by congr 1; omega⟩)
      have hstep2 := build_succ_snoc hstep1 hnext2
      rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega]
      simpa [zigWalk, List.append_assoc] using hstep2
  set W := zigWalk m s (s - 1) with hW_def
  have hW_build : build m (2 * s - 1) [m] = W := by
    have := hwalk (s - 1) le_rfl
    rwa [show 2 * (s - 1) + 1 = 2 * s - 1 by omega] at this
  have hW_mem : ∀ w, w ≤ 2 * s + 1 → w ≠ 1 → w ≠ 2 → m - w ∈ W := by
    intro w hw h1 h2
    rw [hW_def, mem_zigWalk]
    by_cases hw0 : w = 0
    · subst hw0; exact Or.inl (by simp)
    · rcases Nat.even_or_odd w with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact Or.inr (Or.inr ⟨s - t, by omega, by congr 1; omega⟩)
      · exact Or.inr (Or.inl ⟨t - 1, by omega, by congr 1; omega⟩)
  have hm2_not : m - 2 ∉ W := by
    rw [hW_def, mem_zigWalk]
    rintro (h | ⟨i, hij, h⟩ | ⟨i, hij, h⟩) <;> omega
  have hm1_not : m - 1 ∉ W := by
    rw [hW_def, mem_zigWalk]
    rintro (h | ⟨i, hij, h⟩ | ⟨i, hij, h⟩) <;> omega
  have hnext_m2 : next m W = some (m - 2) := by
    apply step_offset (u := 2 * s + 1) (v := 2)
      (by rw [hW_def, zigWalk_getLast]; congr 1; omega)
      (by omega) (by omega) (by omega) hm2_not
    · rwa [show 2 * m - (2 * s + 1 + 2) = q by omega]
    · intro w hw1 hw2 _
      have hw : w = 1 := by omega
      subst hw
      exact not_prime_of_even_gt_two ⟨m - s - 1, by omega⟩ (by omega)
  have hstep_m2 : build m (2 * s) [m] = W ++ [m - 2] := by
    have := build_succ_snoc hW_build hnext_m2
    rwa [show 2 * s - 1 + 1 = 2 * s by omega] at this
  have hnext_m1 : next m (W ++ [m - 2]) = some (m - 1) := by
    apply step_offset (u := 2) (v := 1) (by simp) (by omega) (by omega) (by omega)
    · simp [hm1_not]; omega
    · rwa [show 2 * m - (2 + 1) = p by omega]
    · intro w hw1 hwv _
      omega
  have hstep_m1 : build m (2 * s + 1) [m] = W ++ [m - 2, m - 1] := by
    simpa [List.append_assoc] using build_succ_snoc hstep_m2 hnext_m1
  set b := m - (2 * s + 2) with hb_def
  set pref := W ++ [m - 2, m - 1] with hpref_def
  have hpref_set : pref.toFinset = Finset.Ioc b m := by
    ext x
    simp only [hpref_def, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_union, List.mem_toFinset, Finset.mem_insert, Finset.notMem_empty, or_false,
      Finset.mem_Ioc]
    constructor
    · rintro (hx | rfl | rfl)
      · rw [hW_def, mem_zigWalk] at hx
        rcases hx with rfl | ⟨i, hij, rfl⟩ | ⟨i, hij, rfl⟩ <;> omega
      · omega
      · omega
    · rintro ⟨hbx, hxm⟩
      have hx_eq : x = m - (m - x) := by omega
      by_cases h1 : m - x = 1
      · right; right; omega
      · by_cases h2 : m - x = 2
        · right; left; omega
        · left
          rw [hx_eq]
          exact hW_mem (m - x) (by omega) h1 h2
  have hnext_b : next m pref = some b := by
    apply step_offset (u := 1) (v := 2 * s + 2)
      (by simp [hpref_def]) (by omega) (by omega) (by omega)
    · intro hmem
      have : b ∈ Finset.Ioc b m := hpref_set ▸ List.mem_toFinset.mpr hmem
      rw [Finset.mem_Ioc] at this
      omega
    · rwa [show 2 * m - (1 + (2 * s + 2)) = q by omega]
    · intro w hw1 hwv hwu
      exfalso
      apply hwu
      exact List.mem_toFinset.mp (hpref_set.symm ▸ Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  refine ⟨b, by omega, by omega, pref, ?_, hpref_set⟩
  have hmb : m - b = (2 * s + 1) + 1 := by omega
  rw [hmb]
  exact build_succ_snoc hstep_m1 hnext_b

-- === Branches 3a, 3b, 3c: Translation-invariant prime-triple constellations ===

private lemma descent_of_triple_3a {m : ℕ} (hm : 10 ≤ m)
    (hc1 : ¬ (2 * m - 1).Prime)
    (hp3 : (2 * m - 3).Prime) (hp9 : (2 * m - 9).Prime) (hp13 : (2 * m - 13).Prime)
    (hc5 : ¬ (2 * m - 5).Prime) (hc7 : ¬ (2 * m - 7).Prime) (hc11 : ¬ (2 * m - 11).Prime) :
    ∃ b : ℕ, 1 ≤ b ∧ b < m ∧ ∃ pref : List ℕ,
      build m (m - b) [m] = pref ++ [b] ∧ pref.toFinset = Finset.Ioc b m := by
  have h0 : build m 0 [m] = [m] := rfl
  have h1 : build m 1 [m] = [m, m - 3] :=
    build_succ_snoc h0 <| step_offset (u := 0) (v := 3) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp3) fun w hw1 hwv _ => by
        interval_cases w
        · exact hc1
        · exact not_prime_of_even_gt_two ⟨m - 1, by omega⟩ (by omega)
  have h2 : build m 2 [m] = [m, m - 3, m - 6] :=
    build_succ_snoc h1 <| step_offset (u := 3) (v := 6) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp9) fun w hw1 hwv hwu => by
        interval_cases w
        · exact not_prime_of_even_gt_two ⟨m - 2, by omega⟩ (by omega)
        · exact hc5
        · exact (hwu (by simp)).elim
        · exact hc7
        · exact not_prime_of_even_gt_two ⟨m - 4, by omega⟩ (by omega)
  have h3 : build m 3 [m] = [m, m - 3, m - 6, m - 7] :=
    build_succ_snoc h2 <| step_offset (u := 6) (v := 7) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp13) fun w hw1 hwv hwu => by
        interval_cases w
        · exact hc7
        · exact not_prime_of_even_gt_two ⟨m - 4, by omega⟩ (by omega)
        · exact (hwu (by simp)).elim
        · exact not_prime_of_even_gt_two ⟨m - 5, by omega⟩ (by omega)
        · exact hc11
        · exact (hwu (by simp)).elim
  have h4 : build m 4 [m] = [m, m - 3, m - 6, m - 7, m - 2] :=
    build_succ_snoc h3 <| step_offset (u := 7) (v := 2) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp9) fun w hw1 hwv _ => by
        interval_cases w
        exact not_prime_of_even_gt_two ⟨m - 4, by omega⟩ (by omega)
  have h5 : build m 5 [m] = [m, m - 3, m - 6, m - 7, m - 2, m - 1] :=
    build_succ_snoc h4 <| step_offset (u := 2) (v := 1) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp3) fun w hw1 hwv _ => by omega
  have h6 : build m 6 [m] = [m, m - 3, m - 6, m - 7, m - 2, m - 1, m - 8] :=
    build_succ_snoc h5 <| step_offset (u := 1) (v := 8) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp9) fun w hw1 hwv hwu => by
        interval_cases w
        · exact (hwu (by simp)).elim
        · exact (hwu (by simp)).elim
        · exact (hwu (by simp)).elim
        · exact hc5
        · exact not_prime_of_even_gt_two ⟨m - 3, by omega⟩ (by omega)
        · exact (hwu (by simp)).elim
        · exact (hwu (by simp)).elim
  have h7 : build m 7 [m] = [m, m - 3, m - 6, m - 7, m - 2, m - 1, m - 8, m - 5] :=
    build_succ_snoc h6 <| step_offset (u := 8) (v := 5) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp13) fun w hw1 hwv hwu => by
        interval_cases w
        · exact (hwu (by simp)).elim
        · exact (hwu (by simp)).elim
        · exact (hwu (by simp)).elim
        · exact not_prime_of_even_gt_two ⟨m - 6, by omega⟩ (by omega)
  have h8 : build m 8 [m] = [m, m - 3, m - 6, m - 7, m - 2, m - 1, m - 8, m - 5, m - 4] :=
    build_succ_snoc h7 <| step_offset (u := 5) (v := 4) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp9) fun w hw1 hwv hwu => by
        interval_cases w
        · exact (hwu (by simp)).elim
        · exact (hwu (by simp)).elim
        · exact (hwu (by simp)).elim
  have h9 :
      build m 9 [m] = [m, m - 3, m - 6, m - 7, m - 2, m - 1, m - 8, m - 5, m - 4] ++ [m - 9] :=
    build_succ_snoc h8 <| step_offset (u := 4) (v := 9) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp13) fun w hw1 hwv hwu => by
        interval_cases w <;> exact (hwu (by simp)).elim
  refine ⟨m - 9, by omega, by omega,
    [m, m - 3, m - 6, m - 7, m - 2, m - 1, m - 8, m - 5, m - 4], ?_, ?_⟩
  · rwa [show m - (m - 9) = 9 by omega]
  · ext x
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false, Finset.mem_Ioc]
    omega

private lemma descent_of_triple_3b {m : ℕ} (hm : 10 ≤ m)
    (hc1 : ¬ (2 * m - 1).Prime)
    (hp5 : (2 * m - 5).Prime) (hp9 : (2 * m - 9).Prime) (hp15 : (2 * m - 15).Prime)
    (hc3 : ¬ (2 * m - 3).Prime) (hc7 : ¬ (2 * m - 7).Prime)
    (hc11 : ¬ (2 * m - 11).Prime) (_hc13 : ¬ (2 * m - 13).Prime) :
    ∃ b : ℕ, 1 ≤ b ∧ b < m ∧ ∃ pref : List ℕ,
      build m (m - b) [m] = pref ++ [b] ∧ pref.toFinset = Finset.Ioc b m := by
  have h0 : build m 0 [m] = [m] := rfl
  have h1 : build m 1 [m] = [m, m - 5] :=
    build_succ_snoc h0 <| step_offset (u := 0) (v := 5) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp5) fun w hw1 hwv _ => by
        interval_cases w
        · exact hc1
        · exact not_prime_of_even_gt_two ⟨m - 1, by omega⟩ (by omega)
        · exact hc3
        · exact not_prime_of_even_gt_two ⟨m - 2, by omega⟩ (by omega)
  have h2 : build m 2 [m] = [m, m - 5, m - 4] :=
    build_succ_snoc h1 <| step_offset (u := 5) (v := 4) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp9) fun w hw1 hwv _ => by
        interval_cases w
        · exact not_prime_of_even_gt_two ⟨m - 3, by omega⟩ (by omega)
        · exact hc7
        · exact not_prime_of_even_gt_two ⟨m - 4, by omega⟩ (by omega)
  have h3 : build m 3 [m] = [m, m - 5, m - 4, m - 1] :=
    build_succ_snoc h2 <| step_offset (u := 4) (v := 1) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp5) fun w hw1 hwv _ => by omega
  have h4 : build m 4 [m] = [m, m - 5, m - 4, m - 1, m - 8] :=
    build_succ_snoc h3 <| step_offset (u := 1) (v := 8) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp9) fun w hw1 hwv hwu => by
        interval_cases w
        · exact (hwu (by simp)).elim
        · exact hc3
        · exact not_prime_of_even_gt_two ⟨m - 2, by omega⟩ (by omega)
        · exact (hwu (by simp)).elim
        · exact (hwu (by simp)).elim
        · exact hc7
        · exact not_prime_of_even_gt_two ⟨m - 4, by omega⟩ (by omega)
  have h5 : build m 5 [m] = [m, m - 5, m - 4, m - 1, m - 8, m - 7] :=
    build_succ_snoc h4 <| step_offset (u := 8) (v := 7) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp15) fun w hw1 hwv hwu => by
        interval_cases w
        · exact (hwu (by simp)).elim
        · exact not_prime_of_even_gt_two ⟨m - 5, by omega⟩ (by omega)
        · exact hc11
        · exact (hwu (by simp)).elim
        · exact (hwu (by simp)).elim
        · exact not_prime_of_even_gt_two ⟨m - 7, by omega⟩ (by omega)
  have h6 : build m 6 [m] = [m, m - 5, m - 4, m - 1, m - 8, m - 7, m - 2] :=
    build_succ_snoc h5 <| step_offset (u := 7) (v := 2) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp9) fun w hw1 hwv hwu => by
        interval_cases w
        exact (hwu (by simp)).elim
  have h7 : build m 7 [m] = [m, m - 5, m - 4, m - 1, m - 8, m - 7, m - 2, m - 3] :=
    build_succ_snoc h6 <| step_offset (u := 2) (v := 3) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp5) fun w hw1 hwv hwu => by
        interval_cases w <;> exact (hwu (by simp)).elim
  have h8 : build m 8 [m] = [m, m - 5, m - 4, m - 1, m - 8, m - 7, m - 2, m - 3, m - 6] :=
    build_succ_snoc h7 <| step_offset (u := 3) (v := 6) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp9) fun w hw1 hwv hwu => by
        interval_cases w <;> exact (hwu (by simp)).elim
  have h9 :
      build m 9 [m] = [m, m - 5, m - 4, m - 1, m - 8, m - 7, m - 2, m - 3, m - 6] ++ [m - 9] :=
    build_succ_snoc h8 <| step_offset (u := 6) (v := 9) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp15) fun w hw1 hwv hwu => by
        interval_cases w <;> exact (hwu (by simp)).elim
  refine ⟨m - 9, by omega, by omega,
    [m, m - 5, m - 4, m - 1, m - 8, m - 7, m - 2, m - 3, m - 6], ?_, ?_⟩
  · rwa [show m - (m - 9) = 9 by omega]
  · ext x
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false, Finset.mem_Ioc]
    omega

private lemma descent_of_triple_3c {m : ℕ} (hm : 12 ≤ m)
    (hc1 : ¬ (2 * m - 1).Prime)
    (hp5 : (2 * m - 5).Prime) (hp11 : (2 * m - 11).Prime) (hp15 : (2 * m - 15).Prime)
    (hc3 : ¬ (2 * m - 3).Prime) (hc7 : ¬ (2 * m - 7).Prime)
    (hc9 : ¬ (2 * m - 9).Prime) (hc13 : ¬ (2 * m - 13).Prime) :
    ∃ b : ℕ, 1 ≤ b ∧ b < m ∧ ∃ pref : List ℕ,
      build m (m - b) [m] = pref ++ [b] ∧ pref.toFinset = Finset.Ioc b m := by
  have h0 : build m 0 [m] = [m] := rfl
  have h1 : build m 1 [m] = [m, m - 5] :=
    build_succ_snoc h0 <| step_offset (u := 0) (v := 5) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp5) fun w hw1 hwv _ => by
        interval_cases w
        · exact hc1
        · exact not_prime_of_even_gt_two ⟨m - 1, by omega⟩ (by omega)
        · exact hc3
        · exact not_prime_of_even_gt_two ⟨m - 2, by omega⟩ (by omega)
  have h2 : build m 2 [m] = [m, m - 5, m - 6] :=
    build_succ_snoc h1 <| step_offset (u := 5) (v := 6) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp11) fun w hw1 hwv hwu => by
        interval_cases w
        · exact not_prime_of_even_gt_two ⟨m - 3, by omega⟩ (by omega)
        · exact hc7
        · exact not_prime_of_even_gt_two ⟨m - 4, by omega⟩ (by omega)
        · exact hc9
        · exact (hwu (by simp)).elim
  have h3 : build m 3 [m] = [m, m - 5, m - 6, m - 9] :=
    build_succ_snoc h2 <| step_offset (u := 6) (v := 9) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp15) fun w hw1 hwv hwu => by
        interval_cases w
        · exact hc7
        · exact not_prime_of_even_gt_two ⟨m - 4, by omega⟩ (by omega)
        · exact hc9
        · exact not_prime_of_even_gt_two ⟨m - 5, by omega⟩ (by omega)
        · exact (hwu (by simp)).elim
        · exact (hwu (by simp)).elim
        · exact hc13
        · exact not_prime_of_even_gt_two ⟨m - 7, by omega⟩ (by omega)
  have h4 : build m 4 [m] = [m, m - 5, m - 6, m - 9, m - 2] :=
    build_succ_snoc h3 <| step_offset (u := 9) (v := 2) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp11) fun w hw1 hwv _ => by
        interval_cases w
        exact not_prime_of_even_gt_two ⟨m - 5, by omega⟩ (by omega)
  have h5 : build m 5 [m] = [m, m - 5, m - 6, m - 9, m - 2, m - 3] :=
    build_succ_snoc h4 <| step_offset (u := 2) (v := 3) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp5) fun w hw1 hwv hwu => by
        interval_cases w
        · exact hc3
        · exact (hwu (by simp)).elim
  have h6 : build m 6 [m] = [m, m - 5, m - 6, m - 9, m - 2, m - 3, m - 8] :=
    build_succ_snoc h5 <| step_offset (u := 3) (v := 8) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp11) fun w hw1 hwv hwu => by
        interval_cases w
        · exact not_prime_of_even_gt_two ⟨m - 2, by omega⟩ (by omega)
        · exact (hwu (by simp)).elim
        · exact (hwu (by simp)).elim
        · exact hc7
        · exact (hwu (by simp)).elim
        · exact (hwu (by simp)).elim
        · exact not_prime_of_even_gt_two ⟨m - 5, by omega⟩ (by omega)
  have h7 : build m 7 [m] = [m, m - 5, m - 6, m - 9, m - 2, m - 3, m - 8, m - 7] :=
    build_succ_snoc h6 <| step_offset (u := 8) (v := 7) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp15) fun w hw1 hwv hwu => by
        interval_cases w
        · exact hc9
        · exact (hwu (by simp)).elim
        · exact (hwu (by simp)).elim
        · exact not_prime_of_even_gt_two ⟨m - 6, by omega⟩ (by omega)
        · exact (hwu (by simp)).elim
        · exact (hwu (by simp)).elim
  have h8 : build m 8 [m] = [m, m - 5, m - 6, m - 9, m - 2, m - 3, m - 8, m - 7, m - 4] :=
    build_succ_snoc h7 <| step_offset (u := 7) (v := 4) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp11) fun w hw1 hwv hwu => by
        interval_cases w
        · exact not_prime_of_even_gt_two ⟨m - 4, by omega⟩ (by omega)
        · exact (hwu (by simp)).elim
        · exact (hwu (by simp)).elim
  have h9 : build m 9 [m] = [m, m - 5, m - 6, m - 9, m - 2, m - 3, m - 8, m - 7, m - 4, m - 1] :=
    build_succ_snoc h8 <| step_offset (u := 4) (v := 1) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp5) fun w hw1 hwv _ => by omega
  have h10 :
      build m 10 [m] =
        [m, m - 5, m - 6, m - 9, m - 2, m - 3, m - 8, m - 7, m - 4, m - 1] ++ [m - 10] :=
    build_succ_snoc h9 <| step_offset (u := 1) (v := 10) (by simp) (by omega) (by omega) (by omega)
      (by simp; omega) (by simpa using hp11) fun w hw1 hwv hwu => by
        interval_cases w <;> exact (hwu (by simp)).elim
  refine ⟨m - 10, by omega, by omega,
    [m, m - 5, m - 6, m - 9, m - 2, m - 3, m - 8, m - 7, m - 4, m - 1], ?_, ?_⟩
  · rwa [show m - (m - 10) = 10 by omega]
  · ext x
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false, Finset.mem_Ioc]
    omega

theorem OMA.solution : OMA.R_oeis_a088643_R1_H1_R3.H1 := by
  intro m hm he hnp
  dsimp only
  intro hcases
  rcases hcases with hm64 | ⟨htwin, hpm⟩ | ⟨hp_eq, hntwin, hqtwin, hmq⟩ |
    ⟨hm10, hp3, hp9, hp13, hc5, hc7, hc11⟩ |
    ⟨hm10, hp5, hp9, hp15, hc3, hc7, hc11, hc13⟩ |
    ⟨hm12, hp5, hp11, hp15, hc3, hc7, hc9, hc13⟩
  · exact descent_of_small hm hm64 he hnp
  · exact descent_of_twin hm he hnp htwin hpm
  · exact descent_of_second_twin hm he hnp hp_eq hntwin hqtwin hmq
  · exact descent_of_triple_3a hm10 hnp hp3 hp9 hp13 hc5 hc7 hc11
  · exact descent_of_triple_3b hm10 hnp hp5 hp9 hp15 hc3 hc7 hc11 hc13
  · exact descent_of_triple_3c hm12 hnp hp5 hp11 hp15 hc3 hc7 hc9 hc13
