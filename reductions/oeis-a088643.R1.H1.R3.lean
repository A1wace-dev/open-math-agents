import OMAReductions.R_oeis_a088643_R1

/-!
General prefix-descent replay reduction for `oeis-a088643.R1.H1`.

Whenever the greedy prime-sum walk from `m` exhausts the upper interval `(b, m]`
and lands on `b` after `m - b` steps (`build m (m - b) [m] = pref ++ [b]` with
`pref.toFinset = Finset.Ioc b m`), every subsequent step agrees with `row b`,
giving `row m = pref ++ row b`.

Strong induction therefore reduces `oeis-a088643.R1.H1` with no loss of generality to:
- `H1`: existence of a strict prefix descent for all even `m ≤ 64` and five infinite
  prime-constellation families (twin-prime top pairs, arbitrary-gap second-largest twin
  primes below `p = 2 * m - 3`, and three prime-triple constellations);
- `H2`: completeness of residual even rows `m > 64` outside those five families;
- `H3`: completeness of odd rows with composite predecessor sum.
-/

namespace OMA.R_oeis_a088643_R1_H1_R3

open OMA.S_oeis_a088643 (next build row)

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

private lemma getLast_append_of_ne_nil {α : Type*} [Inhabited α] (l₁ l₂ : List α) (h : l₂ ≠ []) :
    (l₁ ++ l₂).getLast! = l₂.getLast! := by
  induction l₁ with
  | nil => rfl
  | cons a t ih =>
    have hne : t ++ l₂ ≠ [] := by simp [h]
    cases htl : t ++ l₂ with
    | nil => exact (hne htl).elim
    | cons b bs =>
      change (a :: (t ++ l₂)).getLast! = l₂.getLast!
      rw [htl]
      change (b :: bs).getLast! = l₂.getLast!
      rw [← htl]
      exact ih

private lemma filter_range_shrink (f : ℕ → Bool) {s m : ℕ} (hsm : s ≤ m)
    (hf : ∀ x, s ≤ x → x < m → f x = false) :
    ((List.range m).reverse.filter f) = ((List.range s).reverse.filter f) := by
  induction m, hsm using Nat.le_induction with
  | base => rfl
  | succ m hsm ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.filter_cons, hf m hsm (by omega), Bool.false_eq_true, if_false]
    exact ih (fun x hx hx' => hf x hx (by omega))

private lemma next_replay {m b : ℕ} (hbm : b ≤ m) {pref r : List ℕ}
    (hpref : pref.toFinset = Finset.Ioc b m) (hr : r ≠ []) (hb : b ∈ r) :
    next m (pref ++ r) = next b r := by
  unfold next
  rw [getLast_append_of_ne_nil pref r hr]
  rw [filter_range_shrink _ hbm]
  · apply congrArg List.head?
    apply List.filter_congr
    intro x hx
    have hxb : x < b := List.mem_range.mp (List.mem_reverse.mp hx)
    have hxpref : x ∉ pref := by
      intro hmem
      have hmem' : x ∈ Finset.Ioc b m := hpref ▸ List.mem_toFinset.mpr hmem
      rw [Finset.mem_Ioc] at hmem'
      omega
    simp [hxpref]
  · intro x hbx hxm
    have hxmem : x ∈ pref ++ r := by
      by_cases hxb : x = b
      · subst hxb
        exact List.mem_append_right _ hb
      · apply List.mem_append_left
        exact List.mem_toFinset.mp (hpref.symm ▸ Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
    simp [hxmem]

private lemma build_replay {m b : ℕ} (hbm : b ≤ m) {pref : List ℕ}
    (hpref : pref.toFinset = Finset.Ioc b m) (fuel : ℕ) (r : List ℕ)
    (hr : r ≠ []) (hb : b ∈ r) :
    build m fuel (pref ++ r) = pref ++ build b fuel r := by
  induction fuel generalizing r with
  | zero => rfl
  | succ fuel ih =>
    simp only [build, next_replay hbm hpref hr hb]
    cases h : next b r with
    | none => rfl
    | some y =>
      dsimp only
      rw [List.append_assoc]
      exact ih (r ++ [y]) (by simp) (by simp [hb])

private lemma complete_of_prefix_descent {m b : ℕ} (hb1 : 1 ≤ b) (hbm : b < m)
    {pref : List ℕ} (hbuild : build m (m - b) [m] = pref ++ [b])
    (hpref : pref.toFinset = Finset.Ioc b m)
    (hrowb : (row b).toFinset = Finset.Icc 1 b) :
    (row m).toFinset = Finset.Icc 1 m := by
  have hrow : row m = pref ++ row b := by
    have hm_eq : (m - b) + b = m := by omega
    calc
      row m = build m ((m - b) + b) [m] := by rw [row, hm_eq]
      _ = build m b (build m (m - b) [m]) := build_add m (m - b) b [m]
      _ = build m b (pref ++ [b]) := by rw [hbuild]
      _ = pref ++ row b := build_replay (by omega) hpref b [b] (by simp) (by simp)
  rw [hrow, List.toFinset_append, hpref, hrowb]
  ext x
  simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Icc]
  omega

/-- Strict prefix-descent existence for even starts with composite predecessor sum in the
small range (`m ≤ 64`) or any of five infinite prime-constellation families. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → Even m → ¬ (2 * m - 1).Prime →
    let p := Nat.findGreatest Nat.Prime (2 * m - 1)
    let q := Nat.findGreatest Nat.Prime (p - 1)
    (m ≤ 64 ∨
     ((p - 2).Prime ∧ m + 2 ≤ p) ∨
     (p = 2 * m - 3 ∧ ¬ (p - 2).Prime ∧ (q - 2).Prime ∧ m < q) ∨
     (10 ≤ m ∧ (2 * m - 3).Prime ∧ (2 * m - 9).Prime ∧ (2 * m - 13).Prime ∧
       ¬ (2 * m - 5).Prime ∧ ¬ (2 * m - 7).Prime ∧ ¬ (2 * m - 11).Prime) ∨
     (10 ≤ m ∧ (2 * m - 5).Prime ∧ (2 * m - 9).Prime ∧ (2 * m - 15).Prime ∧
       ¬ (2 * m - 3).Prime ∧ ¬ (2 * m - 7).Prime ∧ ¬ (2 * m - 11).Prime ∧ ¬ (2 * m - 13).Prime) ∨
     (12 ≤ m ∧ (2 * m - 5).Prime ∧ (2 * m - 11).Prime ∧ (2 * m - 15).Prime ∧
       ¬ (2 * m - 3).Prime ∧ ¬ (2 * m - 7).Prime ∧ ¬ (2 * m - 9).Prime ∧ ¬ (2 * m - 13).Prime)) →
    ∃ b : ℕ, 1 ≤ b ∧ b < m ∧ ∃ pref : List ℕ,
      build m (m - b) [m] = pref ++ [b] ∧ pref.toFinset = Finset.Ioc b m

/-- Completeness of residual even starts above `64` outside the five certified families,
assuming all smaller rows are complete. -/
def H2 : Prop :=
  ∀ m : ℕ, 64 < m → Even m → ¬ (2 * m - 1).Prime →
    let p := Nat.findGreatest Nat.Prime (2 * m - 1)
    let q := Nat.findGreatest Nat.Prime (p - 1)
    ¬ ((p - 2).Prime ∧ m + 2 ≤ p) →
    ¬ (p = 2 * m - 3 ∧ ¬ (p - 2).Prime ∧ (q - 2).Prime ∧ m < q) →
    ¬ (10 ≤ m ∧ (2 * m - 3).Prime ∧ (2 * m - 9).Prime ∧ (2 * m - 13).Prime ∧
        ¬ (2 * m - 5).Prime ∧ ¬ (2 * m - 7).Prime ∧ ¬ (2 * m - 11).Prime) →
    ¬ (10 ≤ m ∧ (2 * m - 5).Prime ∧ (2 * m - 9).Prime ∧ (2 * m - 15).Prime ∧
        ¬ (2 * m - 3).Prime ∧ ¬ (2 * m - 7).Prime ∧ ¬ (2 * m - 11).Prime ∧ ¬ (2 * m - 13).Prime) →
    ¬ (12 ≤ m ∧ (2 * m - 5).Prime ∧ (2 * m - 11).Prime ∧ (2 * m - 15).Prime ∧
        ¬ (2 * m - 3).Prime ∧ ¬ (2 * m - 7).Prime ∧ ¬ (2 * m - 9).Prime ∧ ¬ (2 * m - 13).Prime) →
    (∀ c : ℕ, 1 ≤ c → c < m → (row c).toFinset = Finset.Icc 1 c) →
    (row m).toFinset = Finset.Icc 1 m

/-- Completeness of odd starts with composite predecessor sum, assuming all smaller rows
are complete. -/
def H3 : Prop :=
  ∀ c : ℕ, 3 ≤ c → Odd c → ¬ (2 * c - 1).Prime →
    (∀ d : ℕ, 1 ≤ d → d < c → (row d).toFinset = Finset.Icc 1 d) →
    (row c).toFinset = Finset.Icc 1 c

theorem main : H1 → H2 → H3 → OMA.R_oeis_a088643_R1.H1 := by
  intro h1 h2 h3
  have hall : ∀ m : ℕ, 1 ≤ m → (row m).toFinset = Finset.Icc 1 m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases hm1 : m = 1
      · subst hm1
        decide
      have hm2 : 2 ≤ m := by omega
      by_cases hp : (2 * m - 1).Prime
      · have hsucc := OMA.R_oeis_a088643_R1.complete_succ_of_prime (m - 1) (by omega)
          (by rwa [show 2 * (m - 1) + 1 = 2 * m - 1 by omega]) (ih (m - 1) (by omega) (by omega))
        rwa [show m - 1 + 1 = m by omega] at hsucc
      · rcases Nat.even_or_odd m with he | ho
        · let p := Nat.findGreatest Nat.Prime (2 * m - 1)
          let q := Nat.findGreatest Nat.Prime (p - 1)
          by_cases hcov :
              m ≤ 64 ∨
              ((p - 2).Prime ∧ m + 2 ≤ p) ∨
              (p = 2 * m - 3 ∧ ¬ (p - 2).Prime ∧ (q - 2).Prime ∧ m < q) ∨
              (10 ≤ m ∧ (2 * m - 3).Prime ∧ (2 * m - 9).Prime ∧ (2 * m - 13).Prime ∧
                ¬ (2 * m - 5).Prime ∧ ¬ (2 * m - 7).Prime ∧ ¬ (2 * m - 11).Prime) ∨
              (10 ≤ m ∧ (2 * m - 5).Prime ∧ (2 * m - 9).Prime ∧ (2 * m - 15).Prime ∧
                ¬ (2 * m - 3).Prime ∧ ¬ (2 * m - 7).Prime ∧ ¬ (2 * m - 11).Prime ∧ ¬ (2 * m - 13).Prime) ∨
              (12 ≤ m ∧ (2 * m - 5).Prime ∧ (2 * m - 11).Prime ∧ (2 * m - 15).Prime ∧
                ¬ (2 * m - 3).Prime ∧ ¬ (2 * m - 7).Prime ∧ ¬ (2 * m - 9).Prime ∧ ¬ (2 * m - 13).Prime)
          · obtain ⟨b, hb1, hbm, pref, hbuild, hpref⟩ := h1 m hm2 he hp hcov
            exact complete_of_prefix_descent hb1 hbm hbuild hpref (ih b hbm hb1)
          · exact h2 m (by have : ¬ m ≤ 64 := fun h => hcov (Or.inl h); omega) he hp
              (fun h => hcov (Or.inr (Or.inl h)))
              (fun h => hcov (Or.inr (Or.inr (Or.inl h))))
              (fun h => hcov (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              (fun h => hcov (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
              (fun h => hcov (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
              (fun c hc1 hcm => ih c hcm hc1)
        · have hm3 : 3 ≤ m := by
            rcases ho with ⟨k, rfl⟩
            omega
          exact h3 m hm3 ho hp (fun d hd1 hdm => ih d hdm hd1)
  intro n hn _ _
  exact hall (n + 1) (by omega)

end OMA.R_oeis_a088643_R1_H1_R3
