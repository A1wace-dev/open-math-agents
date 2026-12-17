import OMAReductions.R_oeis_a000009_R10_H2_R1

/-
# Proof of `oeis-a000009.R10.H2.R1.H1` via Franklin's involution

Proves Euler's pentagonal parity theorem: for every natural number `n` that is not a
generalized pentagonal number `m(3m ± 1)/2`, the distinct-part partition count
`strictPartitionCount n` is even.

Using `strictPartitionCount_eq_subsetCount` from `OMAReductions.R_oeis_a000009_R10`,
we exhibit Franklin's involution directly on subsets `S ⊆ Finset.Icc 1 n` summing to `n`:
let `s = min S`, `m = max S`, and `r = stair S m` (length of the contiguous descending run
from `m`). Incrementing the top `s` elements collapses to erasing `m - s + 1` and inserting
`m + 1`; decrementing the top `r` elements collapses to erasing `m` and inserting `m - r`.
For non-pentagonal `n`, this yields a fixed-point-free involution changing cardinality by `±1`,
forcing `Even (strictPartitionCount n)` and hence ruling out divisibility of any odd candidate.
-/

namespace OMA.P_oeis_a000009_R10_H2_R1_H1

open OMA.S_oeis_a000009 OMA.R_oeis_a000009_R10 OMA.R_oeis_a000009_R10_H2_R1

private lemma even_card_of_fpf_inv {α : Type*} [DecidableEq α]
    (T : Finset α) (f : α → α)
    (hmem : ∀ x ∈ T, f x ∈ T)
    (hinv : ∀ x ∈ T, f (f x) = x)
    (hne : ∀ x ∈ T, f x ≠ x) : Even T.card := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simp at hn; omega⟩
    · set y := f x
      have hy : y ∈ T := hmem x hx
      have hxy : y ≠ x := hne x hx
      set T' := (T.erase x).erase y
      have hcard : T.card = T'.card + 2 := by
        have hy' : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hxy, hy⟩
        have h1 : T'.card + 1 = (T.erase x).card := Finset.card_erase_add_one hy'
        have h2 := Finset.card_erase_add_one hx
        omega
      have hT'_even : Even T'.card := by
        apply ih T'.card (by omega) T'
        · intro z hz
          have hzT : z ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
          have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
          have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
          have hfz_ne_x : f z ≠ x := by
            intro heq; apply hzy; rw [← hinv z hzT, heq]
          have hfz_ne_y : f z ≠ y := by
            intro heq; apply hzx; rw [← hinv z hzT, heq, hinv x hx]
          exact Finset.mem_erase.mpr ⟨hfz_ne_y, Finset.mem_erase.mpr ⟨hfz_ne_x, hmem z hzT⟩⟩
        · intro z hz
          exact hinv z (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
        · intro z hz
          exact hne z (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
        · rfl
      rcases hT'_even with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

private def stair (S : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if k + 1 ∈ S then stair S k + 1 else 0

private lemma stair_le (S : Finset ℕ) (m : ℕ) : stair S m ≤ m := by
  induction m with
  | zero => simp [stair]
  | succ k ih =>
    unfold stair
    split_ifs <;> omega

private lemma stair_pos {S : Finset ℕ} {m : ℕ} (hm : 1 ≤ m) (hmem : m ∈ S) : 1 ≤ stair S m := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  simp [stair, hmem]

private lemma mem_of_stair {S : Finset ℕ} {m x : ℕ}
    (h1 : m - stair S m < x) (h2 : x ≤ m) : x ∈ S := by
  induction m with
  | zero => omega
  | succ k ih =>
    unfold stair at h1
    by_cases hk : k + 1 ∈ S
    · rw [if_pos hk] at h1
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact hk
      · exact ih (by omega) (by omega)
    · rw [if_neg hk] at h1
      omega

private lemma not_mem_sub_stair {S : Finset ℕ} {m : ℕ} (hlt : stair S m < m) :
    m - stair S m ∉ S := by
  induction m with
  | zero => omega
  | succ k ih =>
    unfold stair at hlt ⊢
    by_cases hk : k + 1 ∈ S
    · rw [if_pos hk] at hlt ⊢
      have hsub : k + 1 - (stair S k + 1) = k - stair S k := by omega
      rw [hsub]
      exact ih (by omega)
    · rw [if_neg hk]
      simpa using hk

private lemma stair_eq_of_mem_not_mem {S : Finset ℕ} {m r : ℕ} (hr : r ≤ m)
    (hin : ∀ x, m - r < x → x ≤ m → x ∈ S)
    (hout : r < m → m - r ∉ S) : stair S m = r := by
  induction m generalizing r with
  | zero => simp [stair]; omega
  | succ k ih =>
    unfold stair
    cases r with
    | zero =>
      have hk : k + 1 ∉ S := hout (by omega)
      rw [if_neg hk]
    | succ r' =>
      have hk : k + 1 ∈ S := hin (k + 1) (by omega) le_rfl
      rw [if_pos hk]
      have hrec : stair S k = r' := ih (by omega)
        (fun x h1 h2 => hin x (by omega) (by omega))
        (fun hlt => by
          have := hout (by omega)
          simpa [show k + 1 - (r' + 1) = k - r' by omega] using this)
      omega

private lemma stair_ge_of_mem {S : Finset ℕ} {m r : ℕ} (hr : r ≤ m)
    (hin : ∀ x, m - r < x → x ≤ m → x ∈ S) : r ≤ stair S m := by
  induction m generalizing r with
  | zero => omega
  | succ k ih =>
    cases r with
    | zero => exact Nat.zero_le _
    | succ r' =>
      unfold stair
      have hk : k + 1 ∈ S := hin (k + 1) (by omega) le_rfl
      rw [if_pos hk]
      have hrec : r' ≤ stair S k := ih (by omega) (fun x h1 h2 => hin x (by omega) (by omega))
      omega

private lemma two_mul_sum_Icc (a b : ℕ) (hab : a ≤ b) :
    2 * (∑ x ∈ Finset.Icc a b, x) = (b - a + 1) * (a + b) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp [Finset.Icc_self]
    omega
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h1 : k + 1 - a + 1 = (k - a + 1) + 1 := by omega
    rw [h1]
    have h2 : k - a + a = k := Nat.sub_add_cancel hk
    nlinarith

private lemma sum_eq_Icc_of_min_eq {S : Finset ℕ} (hne : S.Nonempty)
    (hge1 : ∀ x ∈ S, 1 ≤ x)
    (heq : S.min' hne = S.max' hne - stair S (S.max' hne) + 1) :
    S = Finset.Icc (S.min' hne) (S.max' hne) := by
  set s := S.min' hne
  set m := S.max' hne
  set r := stair S m
  have hr_pos : 1 ≤ r := stair_pos (hge1 m (Finset.max'_mem S hne)) (Finset.max'_mem S hne)
  have hr_le : r ≤ m := stair_le S m
  ext x
  simp only [Finset.mem_Icc]
  constructor
  · intro hx
    exact ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
  · rintro ⟨h1, h2⟩
    exact mem_of_stair (by omega) h2

private def franklin (S : Finset ℕ) : Finset ℕ :=
  if h : S.Nonempty then
    let s := S.min' h
    let m := S.max' h
    let r := stair S m
    if s ≤ r then insert (m + 1) ((S.erase s).erase (m - s + 1))
    else insert r (insert (m - r) (S.erase m))
  else S

private lemma franklin_props {n : ℕ} (hn : 1 ≤ n)
    (hnp : ∀ k : ℕ, 2 * n ≠ k * (3 * k - 1) ∧ 2 * n ≠ k * (3 * k + 1))
    (S : Finset ℕ)
    (hS : S ∈ (Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n)) :
    franklin S ∈ (Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n) ∧
    franklin (franklin S) = S ∧
    franklin S ≠ S := by
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  rcases hS with ⟨hsub, hsum⟩
  have hge1 : ∀ x ∈ S, 1 ≤ x := fun x hx => (Finset.mem_Icc.mp (hsub hx)).1
  have hlen : ∀ x ∈ S, x ≤ n := fun x hx => (Finset.mem_Icc.mp (hsub hx)).2
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h; simp at hsum; omega
  set s := S.min' hne
  set m := S.max' hne
  set r := stair S m
  have hs_mem : s ∈ S := Finset.min'_mem S hne
  have hm_mem : m ∈ S := Finset.max'_mem S hne
  have hs1 : 1 ≤ s := hge1 s hs_mem
  have hsm : s ≤ m := Finset.min'_le S m hm_mem
  have hmn : m ≤ n := hlen m hm_mem
  have hr1 : 1 ≤ r := stair_pos (by omega) hm_mem
  have hrm : r ≤ m := stair_le S m
  have hbot_mem : m - r + 1 ∈ S := mem_of_stair (m := m) (by omega) (by omega)
  have hs_le_bot : s ≤ m - r + 1 := Finset.min'_le S (m - r + 1) hbot_mem
  have hno_pent1 : ¬ (s = r ∧ s = m - r + 1) := by
    rintro ⟨hsr, hbot⟩
    have hIcc : S = Finset.Icc s m := sum_eq_Icc_of_min_eq hne hge1 hbot
    have h2n := two_mul_sum_Icc s m hsm
    rw [← hIcc, hsum] at h2n
    have hm_eq : m = 2 * r - 1 := by omega
    have hcalc : (m - s + 1) * (s + m) = r * (3 * r - 1) := by
      have : m - s + 1 = r := by omega
      have : s + m = 3 * r - 1 := by omega
      rw [‹m - s + 1 = r›, ‹s + m = 3 * r - 1›]
    exact (hnp r).1 (by omega)
  have hno_pent2 : ¬ (s = r + 1 ∧ s = m - r + 1) := by
    rintro ⟨hsr, hbot⟩
    have hIcc : S = Finset.Icc s m := sum_eq_Icc_of_min_eq hne hge1 hbot
    have h2n := two_mul_sum_Icc s m hsm
    rw [← hIcc, hsum] at h2n
    have hcalc : (m - s + 1) * (s + m) = r * (3 * r + 1) := by
      have : m - s + 1 = r := by omega
      have : s + m = 3 * r + 1 := by omega
      rw [‹m - s + 1 = r›, ‹s + m = 3 * r + 1›]
    exact (hnp r).2 (by omega)
  by_cases hcase : s ≤ r
  · -- Case A: s ≤ r
    have hS'eq : franklin S = insert (m + 1) ((S.erase s).erase (m - s + 1)) := by
      unfold franklin; rw [dif_pos hne]; exact if_pos hcase
    set S' := insert (m + 1) ((S.erase s).erase (m - s + 1))
    have hs_lt_a : s < m - s + 1 := by
      by_contra h
      have h1 : s = r := by omega
      have h2 : s = m - r + 1 := by omega
      exact hno_pent1 ⟨h1, h2⟩
    set a := m - s + 1
    have ha_mem : a ∈ S := mem_of_stair (m := m) (by omega) (by omega)
    have ha_ne_s : a ≠ s := by omega
    have hmp1_not_mem : m + 1 ∉ S := fun h => by have := Finset.le_max' S (m + 1) h; omega
    have hmp1_le_n : m + 1 ≤ n := by
      have h2sub : ({s, m} : Finset ℕ) ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum_le : ∑ x ∈ ({s, m} : Finset ℕ), x ≤ ∑ x ∈ S, x :=
        Finset.sum_le_sum_of_subset h2sub
      rw [Finset.sum_pair (by omega : s ≠ m), hsum] at hsum_le
      omega
    have hS'_sub : S' ⊆ Finset.Icc 1 n := by
      intro x hx
      simp only [S', Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | ⟨_, _, hxS⟩
      · exact Finset.mem_Icc.mpr ⟨by omega, hmp1_le_n⟩
      · exact hsub hxS
    have hS'_sum : ∑ x ∈ S', x = n := by
      have hm1_not : m + 1 ∉ (S.erase s).erase a := by
        intro h; exact hmp1_not_mem (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have ha_in_er : a ∈ S.erase s := Finset.mem_erase.mpr ⟨ha_ne_s, ha_mem⟩
      rw [Finset.sum_insert hm1_not]
      have h1 := Finset.add_sum_erase (S.erase s) id ha_in_er
      have h2 := Finset.add_sum_erase S id hs_mem
      dsimp only [id] at h1 h2
      omega
    have hS'_card : S'.card + 1 = S.card := by
      have hm1_not : m + 1 ∉ (S.erase s).erase a := by
        intro h; exact hmp1_not_mem (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have ha_in_er : a ∈ S.erase s := Finset.mem_erase.mpr ⟨ha_ne_s, ha_mem⟩
      rw [Finset.card_insert_of_notMem hm1_not]
      have h1 := Finset.card_erase_add_one ha_in_er
      have h2 := Finset.card_erase_add_one hs_mem
      omega
    have hS'_ne : S'.Nonempty := ⟨m + 1, Finset.mem_insert_self _ _⟩
    have hmax' : S'.max' hS'_ne = m + 1 := by
      apply le_antisymm
      · apply Finset.max'_le
        intro x hx
        simp only [S', Finset.mem_insert, Finset.mem_erase] at hx
        rcases hx with rfl | ⟨_, _, hxS⟩
        · exact le_rfl
        · have := Finset.le_max' S x hxS; omega
      · exact Finset.le_max' S' (m + 1) (Finset.mem_insert_self _ _)
    have hstair' : stair S' (m + 1) = s := by
      apply stair_eq_of_mem_not_mem (by omega)
      · intro x h1 h2
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact Finset.mem_insert_self _ _
        · have hxS : x ∈ S := mem_of_stair (m := m) (by omega) (by omega)
          exact Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hxS⟩⟩)
      · intro _ hx
        simp only [S', Finset.mem_insert, Finset.mem_erase] at hx
        rcases hx with h | ⟨h, _, _⟩ <;> omega
    have hmin'_gt : s < S'.min' hS'_ne := by
      set s' := S'.min' hS'_ne
      have hmin_mem : s' ∈ S' := Finset.min'_mem S' hS'_ne
      simp only [S', Finset.mem_insert, Finset.mem_erase] at hmin_mem
      rcases hmin_mem with h | ⟨_, hne_s, hxS⟩
      · omega
      · have := Finset.min'_le S s' hxS; omega
    have hinv' : franklin S' = S := by
      unfold franklin
      rw [dif_pos hS'_ne]
      dsimp only
      rw [hmax', hstair', if_neg (by omega)]
      have hsub_eq : m + 1 - s = a := by omega
      rw [hsub_eq]
      ext x
      simp only [S', Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | rfl | ⟨hnm, h1 | ⟨_, _, hxS⟩⟩)
        · exact hs_mem
        · exact ha_mem
        · exact absurd h1 hnm
        · exact hxS
      · intro hxS
        by_cases hxs : x = s
        · exact Or.inl hxs
        · by_cases hxa : x = a
          · exact Or.inr (Or.inl hxa)
          · refine Or.inr (Or.inr ⟨?_, Or.inr ⟨hxa, hxs, hxS⟩⟩)
            intro hxm; subst hxm; exact hmp1_not_mem hxS
    rw [hS'eq]
    refine ⟨⟨hS'_sub, hS'_sum⟩, hinv', ?_⟩
    intro heq; rw [heq] at hS'_card; omega
  · -- Case B: r < s
    push Not at hcase
    have hS'eq : franklin S = insert r (insert (m - r) (S.erase m)) := by
      unfold franklin; rw [dif_pos hne]
      change (if s ≤ r then _ else _) = _
      exact if_neg (by omega)
    set S' := insert r (insert (m - r) (S.erase m))
    have hr_lt_b : r < m - r := by
      by_contra h
      have h1 : s = r + 1 := by omega
      have h2 : s = m - r + 1 := by omega
      exact hno_pent2 ⟨h1, h2⟩
    set b := m - r
    have hr_not_mem : r ∉ S := fun h => by have := Finset.min'_le S r h; omega
    have hb_not_mem : b ∉ S := not_mem_sub_stair (by omega)
    have hS'_sub : S' ⊆ Finset.Icc 1 n := by
      intro x hx
      simp only [S', Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | rfl | ⟨_, hxS⟩
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · exact hsub hxS
    have hS'_sum : ∑ x ∈ S', x = n := by
      have hr_not : r ∉ insert b (S.erase m) := by
        simp only [Finset.mem_insert, Finset.mem_erase]
        rintro (h | ⟨_, h⟩)
        · omega
        · exact hr_not_mem h
      have hb_not : b ∉ S.erase m := fun h => hb_not_mem (Finset.mem_of_mem_erase h)
      rw [Finset.sum_insert hr_not, Finset.sum_insert hb_not]
      have h1 := Finset.add_sum_erase S id hm_mem
      dsimp only [id] at h1
      omega
    have hS'_card : S'.card = S.card + 1 := by
      have hr_not : r ∉ insert b (S.erase m) := by
        simp only [Finset.mem_insert, Finset.mem_erase]
        rintro (h | ⟨_, h⟩)
        · omega
        · exact hr_not_mem h
      have hb_not : b ∉ S.erase m := fun h => hb_not_mem (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hr_not, Finset.card_insert_of_notMem hb_not]
      have h1 := Finset.card_erase_add_one hm_mem
      omega
    have hS'_ne : S'.Nonempty := ⟨r, Finset.mem_insert_self _ _⟩
    have hmin' : S'.min' hS'_ne = r := by
      apply le_antisymm
      · exact Finset.min'_le S' r (Finset.mem_insert_self _ _)
      · apply Finset.le_min'
        intro x hx
        simp only [S', Finset.mem_insert, Finset.mem_erase] at hx
        rcases hx with rfl | rfl | ⟨_, hxS⟩
        · exact le_rfl
        · omega
        · have := Finset.min'_le S x hxS; omega
    have hmm1_mem : m - 1 ∈ S' := by
      rcases eq_or_lt_of_le hr1 with hr_eq | hr_gt
      · have : m - 1 = b := by omega
        rw [this]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hmem1 : m - 1 ∈ S := mem_of_stair (m := m) (by omega) (by omega)
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨by omega, hmem1⟩))
    have hmax' : S'.max' hS'_ne = m - 1 := by
      apply le_antisymm
      · apply Finset.max'_le
        intro x hx
        simp only [S', Finset.mem_insert, Finset.mem_erase] at hx
        rcases hx with rfl | rfl | ⟨hxm, hxS⟩
        · omega
        · omega
        · have := Finset.le_max' S x hxS; omega
      · exact Finset.le_max' S' (m - 1) hmm1_mem
    have hstair'_ge : r ≤ stair S' (m - 1) := by
      apply stair_ge_of_mem (by omega)
      intro x h1 h2
      rcases eq_or_lt_of_le (show b ≤ x by omega) with rfl | hlt
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hxS : x ∈ S := mem_of_stair (m := m) (by omega) (by omega)
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨by omega, hxS⟩))
    have hinv' : franklin S' = S := by
      unfold franklin
      rw [dif_pos hS'_ne]
      dsimp only
      rw [hmin', hmax', if_pos hstair'_ge]
      have h1 : m - 1 + 1 = m := by omega
      have h2 : m - 1 - r + 1 = b := by omega
      rw [h1, h2]
      ext x
      simp only [S', Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hxb, hxr, h1 | h2 | ⟨_, hxS⟩⟩)
        · exact hm_mem
        · exact absurd h1 hxr
        · exact absurd h2 hxb
        · exact hxS
      · intro hxS
        by_cases hxm : x = m
        · exact Or.inl hxm
        · refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨hxm, hxS⟩)⟩
          · intro heq; subst heq; exact hb_not_mem hxS
          · intro heq; subst heq; exact hr_not_mem hxS
    rw [hS'eq]
    refine ⟨⟨hS'_sub, hS'_sum⟩, hinv', ?_⟩
    intro heq; rw [heq] at hS'_card; omega

private lemma strictPartitionCount_even_of_non_pentagonal {n : ℕ} (hn : 1 ≤ n)
    (hnp : ∀ k : ℕ, 2 * n ≠ k * (3 * k - 1) ∧ 2 * n ≠ k * (3 * k + 1)) :
    Even (strictPartitionCount n) := by
  rw [strictPartitionCount_eq_subsetCount]
  set T := (Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n)
  exact even_card_of_fpf_inv T franklin
    (fun S hS => (franklin_props hn hnp S hS).1)
    (fun S hS => (franklin_props hn hnp S hS).2.1)
    (fun S hS => (franklin_props hn hnp S hS).2.2)

private lemma main_aux : OMA.R_oeis_a000009_R10_H2_R1.H1 := by
  intro n hn hnp k hodd hdiv
  have heven : Even (strictPartitionCount n) :=
    strictPartitionCount_even_of_non_pentagonal (by omega) hnp
  have h2q : 2 ∣ strictPartitionCount n := even_iff_two_dvd.mp heven
  have h2y : 2 ∣ partitionCount n - 1 + k.val := dvd_trans h2q hdiv
  rcases hodd with ⟨t, ht⟩
  omega

end OMA.P_oeis_a000009_R10_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a000009_R10_H2_R1.H1 :=
  OMA.P_oeis_a000009_R10_H2_R1_H1.main_aux
