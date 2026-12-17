import OMAStatements.S_oeis_a269539
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-
# Compact polynomial-counting proof of OEIS A269539

Counts `good` length-5 arrays `x : Fin 5 → Fin (n + 1)` directly by the 4-bit adjacent-equality
pattern `(x 0 = x 1, x 1 = x 2, x 2 = x 3, x 3 = x 4)`. Two consecutive equalities force an
identical consecutive pair in `reps x`, violating `|c - p| = 1`. The remaining 8 disjoint
patterns sum directly to `(a n : ℤ) = n^5 + 5*n^4 + 4*n^3 + 6*n^2 - 2*n` for `n ≥ 1`, from
which both Barker's generating function and order-6 linear recurrence follow immediately.
-/

namespace OMA.P_oeis_a269539

open OMA.S_oeis_a269539 PowerSeries Finset

private def adj {n : ℕ} (u v : Fin (n + 1)) : Prop :=
  (v : ℕ) = (u : ℕ) + 1 ∨ (u : ℕ) = (v : ℕ) + 1

private instance {n : ℕ} (u v : Fin (n + 1)) : Decidable (adj u v) := by
  unfold adj; infer_instance

private lemma adj_ne {n : ℕ} {u v : Fin (n + 1)} (h : adj u v) : u ≠ v := by
  intro heq; subst heq; rcases h with h | h <;> omega

private lemma not_adj_self {n : ℕ} (u : Fin (n + 1)) : ¬ adj u u := fun h => adj_ne h rfl

private lemma reps_five {n : ℕ} (x0 x1 x2 x3 x4 : Fin (n + 1)) :
    reps ![x0, x1, x2, x3, x4] =
      (if x0 = x1 then [x0] else []) ++
      (if x1 = x2 then [x1] else []) ++
      (if x2 = x3 then [x2] else []) ++
      (if x3 = x4 then [x3] else []) := by
  have hfr : List.finRange 4 = [0, 1, 2, 3] := rfl
  unfold reps
  rw [hfr]
  simp only [List.filterMap_cons, List.filterMap_nil]
  have e0 : ![x0, x1, x2, x3, x4] (Fin.castSucc (0 : Fin 4)) = x0 := rfl
  have e1 : ![x0, x1, x2, x3, x4] (Fin.succ (0 : Fin 4)) = x1 := rfl
  have e2 : ![x0, x1, x2, x3, x4] (Fin.castSucc (1 : Fin 4)) = x1 := rfl
  have e3 : ![x0, x1, x2, x3, x4] (Fin.succ (1 : Fin 4)) = x2 := rfl
  have e4 : ![x0, x1, x2, x3, x4] (Fin.castSucc (2 : Fin 4)) = x2 := rfl
  have e5 : ![x0, x1, x2, x3, x4] (Fin.succ (2 : Fin 4)) = x3 := rfl
  have e6 : ![x0, x1, x2, x3, x4] (Fin.castSucc (3 : Fin 4)) = x3 := rfl
  have e7 : ![x0, x1, x2, x3, x4] (Fin.succ (3 : Fin 4)) = x4 := rfl
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
  split_ifs <;> rfl

private lemma good_iff_patterns {n : ℕ} (x0 x1 x2 x3 x4 : Fin (n + 1)) :
    good ![x0, x1, x2, x3, x4] ↔
      (x0 ≠ x1 ∧ x1 ≠ x2 ∧ x2 ≠ x3 ∧ x3 ≠ x4) ∨
      (x0 = x1 ∧ x1 ≠ x2 ∧ x2 ≠ x3 ∧ x3 ≠ x4) ∨
      (x0 ≠ x1 ∧ x1 = x2 ∧ x2 ≠ x3 ∧ x3 ≠ x4) ∨
      (x0 ≠ x1 ∧ x1 ≠ x2 ∧ x2 = x3 ∧ x3 ≠ x4) ∨
      (x0 ≠ x1 ∧ x1 ≠ x2 ∧ x2 ≠ x3 ∧ x3 = x4) ∨
      (x0 = x1 ∧ x1 ≠ x2 ∧ x2 = x3 ∧ x3 ≠ x4 ∧ adj x0 x2) ∨
      (x0 ≠ x1 ∧ x1 = x2 ∧ x2 ≠ x3 ∧ x3 = x4 ∧ adj x1 x3) ∨
      (x0 = x1 ∧ x1 ≠ x2 ∧ x2 ≠ x3 ∧ x3 = x4 ∧ adj x0 x3) := by
  unfold good
  rw [reps_five]
  simp only [ne_eq]
  by_cases h0 : x0 = x1 <;> (first | simp only [eq_false h0] | simp only [eq_true h0]) <;>
  by_cases h1 : x1 = x2 <;> (first | simp only [eq_false h1] | simp only [eq_true h1]) <;>
  by_cases h2 : x2 = x3 <;> (first | simp only [eq_false h2] | simp only [eq_true h2]) <;>
  by_cases h3 : x3 = x4 <;> (first | simp only [eq_false h3] | simp only [eq_true h3])
  all_goals
    simp only [↓reduceIte, not_true_eq_false, not_false_eq_true,
      true_and, false_and, and_true, and_false, or_false, false_or,
      List.nil_append, List.cons_append, List.isChain_nil, List.isChain_singleton,
      List.isChain_cons_cons, adj]
    try exact Iff.rfl
  all_goals
    subst_vars
    exact ⟨fun h => by omega, False.elim⟩

private lemma sum_ite_ne_const {n : ℕ} (u : Fin (n + 1)) (c : ℤ) :
    ∑ v : Fin (n + 1), (if u ≠ v then c else 0) = (n : ℤ) * c := by
  have h1 : ∀ v : Fin (n + 1), (if u ≠ v then c else 0) = (if v ≠ u then (1 : ℤ) else 0) * c := by
    intro v; by_cases h : u = v <;> simp [h, eq_comm]
  simp only [h1, ← Finset.sum_mul, Finset.sum_boole, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  have : (((n + 1 - 1 : ℕ) : ℤ)) = (n : ℤ) := by omega
  rw [this]

private lemma sum_ite_eq_val {n : ℕ} (u : Fin (n + 1)) (f : Fin (n + 1) → ℤ) :
    ∑ v : Fin (n + 1), (if u = v then f v else 0) = f u := by
  simp [Finset.sum_ite_eq]

private lemma sum_ne2 {n : ℕ} {u w : Fin (n + 1)} (huw : u ≠ w) :
    ∑ v : Fin (n + 1), (if u ≠ v ∧ v ≠ w then (1 : ℤ) else 0) = (n : ℤ) - 1 := by
  rw [Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun v : Fin (n + 1) => u ≠ v ∧ v ≠ w) =
      (Finset.univ.erase u).erase w := by
    ext v; simp [and_comm, eq_comm]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ w⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  have h1 : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    exact huw (Fin.ext (by have := u.isLt; have := w.isLt; omega))
  omega

private lemma sum_adj {n : ℕ} :
    ∑ u : Fin (n + 1), ∑ v : Fin (n + 1), (if adj u v then (1 : ℤ) else 0) = 2 * (n : ℤ) := by
  have hsplit : ∀ u v : Fin (n + 1),
      (if adj u v then (1 : ℤ) else 0) =
        (if (v : ℕ) = (u : ℕ) + 1 then (1 : ℤ) else 0) +
        (if (u : ℕ) = (v : ℕ) + 1 then (1 : ℤ) else 0) := by
    intro u v
    by_cases h1 : (v : ℕ) = (u : ℕ) + 1 <;> by_cases h2 : (u : ℕ) = (v : ℕ) + 1
    · omega
    · have ha : adj u v := Or.inl h1
      rw [if_pos ha, if_pos h1, if_neg h2]; ring
    · have ha : adj u v := Or.inr h2
      rw [if_pos ha, if_neg h1, if_pos h2]; ring
    · have ha : ¬ adj u v := fun h => h.elim h1 h2
      rw [if_neg ha, if_neg h1, if_neg h2]; ring
  simp only [hsplit, Finset.sum_add_distrib]
  have hup : ∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
      (if (v : ℕ) = (u : ℕ) + 1 then (1 : ℤ) else 0) = (n : ℤ) := by
    have hinner : ∀ u : Fin (n + 1),
        ∑ v : Fin (n + 1), (if (v : ℕ) = (u : ℕ) + 1 then (1 : ℤ) else 0) =
          if (u : ℕ) < n then (1 : ℤ) else 0 := by
      intro u
      by_cases hu : (u : ℕ) < n
      · rw [if_pos hu]
        let v0 : Fin (n + 1) := ⟨(u : ℕ) + 1, by omega⟩
        rw [Finset.sum_eq_single v0]
        · simp [v0]
        · intro v _ hv
          rw [if_neg]
          intro heq
          exact hv (Fin.ext (by simpa [v0] using heq))
        · intro h; exact absurd (Finset.mem_univ v0) h
      · rw [if_neg hu]
        apply Finset.sum_eq_zero
        intro v _
        rw [if_neg]
        omega
    simp only [hinner, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun u : Fin (n + 1) => (u : ℕ) < n).card = n := by
      have : (Finset.univ.filter fun u : Fin (n + 1) => (u : ℕ) < n) =
          Finset.univ.erase (Fin.last n) := by
        ext u
        have hu := u.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
        constructor
        · intro h heq; rw [heq, Fin.val_last] at h; omega
        · intro h
          by_contra hge
          exact h (Fin.ext (by rw [Fin.val_last]; omega))
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    exact_mod_cast hcard
  have hdn : ∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
      (if (u : ℕ) = (v : ℕ) + 1 then (1 : ℤ) else 0) = (n : ℤ) := by
    rw [Finset.sum_comm]
    exact hup
  linarith

private lemma a_formula (n : ℕ) :
    (a n : ℤ) = (n : ℤ) ^ 5 + 5 * (n : ℤ) ^ 4 + 4 * (n : ℤ) ^ 3 + 6 * (n : ℤ) ^ 2 - 2 * (n : ℤ) := by
  have heq_sum : (a n : ℤ) =
      ∑ x0 : Fin (n + 1), ∑ x1 : Fin (n + 1), ∑ x2 : Fin (n + 1),
        ∑ x3 : Fin (n + 1), ∑ x4 : Fin (n + 1),
          (if good ![x0, x1, x2, x3, x4] then (1 : ℤ) else 0) := by
    unfold a
    rw [← Finset.sum_boole]
    let e : (Fin 5 → Fin (n + 1)) ≃
        Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
      { toFun := fun x => (x 0, x 1, x 2, x 3, x 4)
        invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]
        left_inv := fun x => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _, _, _⟩ => rfl }
    rw [Fintype.sum_equiv e _
      (fun t => if good ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2] then (1 : ℤ) else 0)]
    · simp only [Fintype.sum_prod_type]
    · intro x; simp [e, show ![x 0, x 1, x 2, x 3, x 4] = x by funext i; fin_cases i <;> rfl]
  rw [heq_sum]
  have hpoint : ∀ x0 x1 x2 x3 x4 : Fin (n + 1),
      (if good ![x0, x1, x2, x3, x4] then (1 : ℤ) else 0) =
        (if x0 ≠ x1 then if x1 ≠ x2 then if x2 ≠ x3 then if x3 ≠ x4 then (1 : ℤ) else 0 else 0 else 0 else 0) +
        (if x0 = x1 then if x1 ≠ x2 then if x2 ≠ x3 then if x3 ≠ x4 then (1 : ℤ) else 0 else 0 else 0 else 0) +
        (if x0 ≠ x1 then if x1 = x2 then if x2 ≠ x3 then if x3 ≠ x4 then (1 : ℤ) else 0 else 0 else 0 else 0) +
        (if x0 ≠ x1 then if x1 ≠ x2 then if x2 = x3 then if x3 ≠ x4 then (1 : ℤ) else 0 else 0 else 0 else 0) +
        (if x0 ≠ x1 then if x1 ≠ x2 then if x2 ≠ x3 then if x3 = x4 then (1 : ℤ) else 0 else 0 else 0 else 0) +
        (if x0 = x1 then if x2 = x3 then if adj x0 x2 then if x3 ≠ x4 then (1 : ℤ) else 0 else 0 else 0 else 0) +
        (if x0 ≠ x1 then if x1 = x2 then if x3 = x4 then if adj x1 x3 then (1 : ℤ) else 0 else 0 else 0 else 0) +
        (if x0 = x1 then if x1 ≠ x2 then if x2 ≠ x3 then if x3 = x4 then if adj x0 x3 then (1 : ℤ) else 0 else 0 else 0 else 0 else 0) := by
    intro x0 x1 x2 x3 x4
    simp only [good_iff_patterns]
    by_cases h0 : x0 = x1 <;> by_cases h1 : x1 = x2 <;>
    by_cases h2 : x2 = x3 <;> by_cases h3 : x3 = x4
    all_goals
      subst_vars
      simp [*, not_adj_self]
  simp only [hpoint, Finset.sum_add_distrib]
  have hS0 : ∑ x0 : Fin (n + 1), ∑ x1 : Fin (n + 1), ∑ x2 : Fin (n + 1),
      ∑ x3 : Fin (n + 1), ∑ x4 : Fin (n + 1),
        (if x0 ≠ x1 then if x1 ≠ x2 then if x2 ≠ x3 then if x3 ≠ x4 then (1 : ℤ) else 0 else 0 else 0 else 0) =
      ((n : ℤ) + 1) * (n : ℤ) ^ 4 := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, sum_ite_ne_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hS1 : ∑ x0 : Fin (n + 1), ∑ x1 : Fin (n + 1), ∑ x2 : Fin (n + 1),
      ∑ x3 : Fin (n + 1), ∑ x4 : Fin (n + 1),
        (if x0 = x1 then if x1 ≠ x2 then if x2 ≠ x3 then if x3 ≠ x4 then (1 : ℤ) else 0 else 0 else 0 else 0) =
      ((n : ℤ) + 1) * (n : ℤ) ^ 3 := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, sum_ite_ne_const, sum_ite_eq_val,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hS2 : ∑ x0 : Fin (n + 1), ∑ x1 : Fin (n + 1), ∑ x2 : Fin (n + 1),
      ∑ x3 : Fin (n + 1), ∑ x4 : Fin (n + 1),
        (if x0 ≠ x1 then if x1 = x2 then if x2 ≠ x3 then if x3 ≠ x4 then (1 : ℤ) else 0 else 0 else 0 else 0) =
      ((n : ℤ) + 1) * (n : ℤ) ^ 3 := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, sum_ite_ne_const, sum_ite_eq_val,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hS3 : ∑ x0 : Fin (n + 1), ∑ x1 : Fin (n + 1), ∑ x2 : Fin (n + 1),
      ∑ x3 : Fin (n + 1), ∑ x4 : Fin (n + 1),
        (if x0 ≠ x1 then if x1 ≠ x2 then if x2 = x3 then if x3 ≠ x4 then (1 : ℤ) else 0 else 0 else 0 else 0) =
      ((n : ℤ) + 1) * (n : ℤ) ^ 3 := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, sum_ite_ne_const, sum_ite_eq_val,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hS4 : ∑ x0 : Fin (n + 1), ∑ x1 : Fin (n + 1), ∑ x2 : Fin (n + 1),
      ∑ x3 : Fin (n + 1), ∑ x4 : Fin (n + 1),
        (if x0 ≠ x1 then if x1 ≠ x2 then if x2 ≠ x3 then if x3 = x4 then (1 : ℤ) else 0 else 0 else 0 else 0) =
      ((n : ℤ) + 1) * (n : ℤ) ^ 3 := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, sum_ite_ne_const, sum_ite_eq_val,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hS5 : ∑ x0 : Fin (n + 1), ∑ x1 : Fin (n + 1), ∑ x2 : Fin (n + 1),
      ∑ x3 : Fin (n + 1), ∑ x4 : Fin (n + 1),
        (if x0 = x1 then if x2 = x3 then if adj x0 x2 then if x3 ≠ x4 then (1 : ℤ) else 0 else 0 else 0 else 0) =
      2 * (n : ℤ) ^ 2 := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, sum_ite_ne_const, sum_ite_eq_val,
      mul_one]
    have hmul : ∀ x0 x2 : Fin (n + 1),
        (if adj x0 x2 then (n : ℤ) else 0) = (if adj x0 x2 then (1 : ℤ) else 0) * (n : ℤ) := by
      intro x0 x2; by_cases h : adj x0 x2 <;> simp [h]
    simp only [hmul, ← Finset.sum_mul, sum_adj]
    ring
  have hS6 : ∑ x0 : Fin (n + 1), ∑ x1 : Fin (n + 1), ∑ x2 : Fin (n + 1),
      ∑ x3 : Fin (n + 1), ∑ x4 : Fin (n + 1),
        (if x0 ≠ x1 then if x1 = x2 then if x3 = x4 then if adj x1 x3 then (1 : ℤ) else 0 else 0 else 0 else 0) =
      2 * (n : ℤ) ^ 2 := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, sum_ite_eq_val]
    rw [Finset.sum_comm]
    have hstep : ∀ x1 : Fin (n + 1),
        ∑ x0 : Fin (n + 1), (if x0 ≠ x1 then ∑ x3 : Fin (n + 1), (if adj x1 x3 then (1 : ℤ) else 0) else 0) =
        (n : ℤ) * ∑ x3 : Fin (n + 1), (if adj x1 x3 then (1 : ℤ) else 0) := by
      intro x1
      have hne : ∀ x0 : Fin (n + 1),
          (if x0 ≠ x1 then ∑ x3 : Fin (n + 1), (if adj x1 x3 then (1 : ℤ) else 0) else 0) =
          (if x1 ≠ x0 then ∑ x3 : Fin (n + 1), (if adj x1 x3 then (1 : ℤ) else 0) else 0) := by
        intro x0
        by_cases h : x0 = x1
        · rw [if_neg (not_not.mpr h), if_neg (not_not.mpr h.symm)]
        · rw [if_pos h, if_pos (Ne.symm h)]
      simp only [hne, sum_ite_ne_const]
    simp only [hstep, ← Finset.mul_sum, sum_adj]
    ring
  have hS7 : ∑ x0 : Fin (n + 1), ∑ x1 : Fin (n + 1), ∑ x2 : Fin (n + 1),
      ∑ x3 : Fin (n + 1), ∑ x4 : Fin (n + 1),
        (if x0 = x1 then if x1 ≠ x2 then if x2 ≠ x3 then if x3 = x4 then if adj x0 x3 then (1 : ℤ) else 0 else 0 else 0 else 0 else 0) =
      2 * (n : ℤ) * ((n : ℤ) - 1) := by
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, sum_ite_eq_val]
    have hswap : ∀ x0 : Fin (n + 1),
        ∑ x2 : Fin (n + 1), (if x0 ≠ x2 then ∑ x3 : Fin (n + 1), (if x2 ≠ x3 then if adj x0 x3 then (1 : ℤ) else 0 else 0) else 0) =
        ∑ x3 : Fin (n + 1), (if adj x0 x3 then (1 : ℤ) else 0) * ((n : ℤ) - 1) := by
      intro x0
      have hpush : ∀ x2 : Fin (n + 1),
          (if x0 ≠ x2 then ∑ x3 : Fin (n + 1), (if x2 ≠ x3 then if adj x0 x3 then (1 : ℤ) else 0 else 0) else 0) =
          ∑ x3 : Fin (n + 1), (if adj x0 x3 then if x0 ≠ x2 ∧ x2 ≠ x3 then (1 : ℤ) else 0 else 0) := by
        intro x2
        by_cases h1 : x0 = x2
        · simp [h1]
        · rw [if_pos h1]
          congr 1; funext x3
          by_cases h2 : x2 = x3 <;> by_cases ha : adj x0 x3 <;> simp [h1, h2, ha]
      simp only [hpush]
      rw [Finset.sum_comm]
      congr 1; funext x3
      by_cases ha : adj x0 x3
      · simp only [ha, ↓reduceIte, one_mul]
        exact sum_ne2 (adj_ne ha)
      · simp [ha]
    simp only [hswap, ← Finset.sum_mul, sum_adj]
  rw [hS0, hS1, hS2, hS3, hS4, hS5, hS6, hS7]
  ring

private lemma rec_proof :
    ∀ n : ℕ, 6 < n →
      (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) -
        15 * a (n - 4) + 6 * a (n - 5) - a (n - 6) := by
  intro n hn
  rw [a_formula n, a_formula (n - 1), a_formula (n - 2), a_formula (n - 3),
    a_formula (n - 4), a_formula (n - 5), a_formula (n - 6)]
  have c1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have c2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have c3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
  have c4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
  have c5 : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by omega
  have c6 : ((n - 6 : ℕ) : ℤ) = (n : ℤ) - 6 := by omega
  rw [c1, c2, c3, c4, c5, c6]
  ring

private lemma gf_proof :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 6 =
      2 * X * (7 + 40 * X + 15 * X ^ 2 + 2 * X ^ 3 - 4 * X ^ 4) := by
  let f : ℚ⟦X⟧ := mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ))
  have hL : f * (1 - X) ^ 6 =
      f - C (6 : ℚ) * (X ^ 1 * f) + C (15 : ℚ) * (X ^ 2 * f) - C (20 : ℚ) * (X ^ 3 * f) +
        C (15 : ℚ) * (X ^ 4 * f) - C (6 : ℚ) * (X ^ 5 * f) + X ^ 6 * f := by
    simp only [map_ofNat]; ring
  have hR : (2 * X * (7 + 40 * X + 15 * X ^ 2 + 2 * X ^ 3 - 4 * X ^ 4) : ℚ⟦X⟧) =
      C (14 : ℚ) * X ^ 1 + C (80 : ℚ) * X ^ 2 + C (30 : ℚ) * X ^ 3 +
        C (4 : ℚ) * X ^ 4 - C (8 : ℚ) * X ^ 5 := by
    simp only [map_ofNat]; ring
  have haq : ∀ k : ℕ,
      (a k : ℚ) = (k : ℚ) ^ 5 + 5 * (k : ℚ) ^ 4 + 4 * (k : ℚ) ^ 3 + 6 * (k : ℚ) ^ 2 - 2 * (k : ℚ) := by
    intro k
    exact_mod_cast a_formula k
  change f * (1 - X) ^ 6 = _
  rw [hL, hR]
  ext n
  simp only [f, map_add, map_sub, coeff_C_mul, coeff_mk, coeff_X_pow_mul', coeff_X_pow]
  rcases Nat.lt_or_ge n 7 with h | h
  · interval_cases n <;> simp [haq 1, haq 2, haq 3, haq 4, haq 5, haq 6] <;> norm_num
  · have hrec : (a n : ℚ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) -
        15 * a (n - 4) + 6 * a (n - 5) - a (n - 6) := by
      exact_mod_cast rec_proof n h
    simp [show n ≠ 0 by omega, show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega,
      show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n ≠ 4 by omega, show n ≠ 5 by omega,
      show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega, show n - 3 ≠ 0 by omega,
      show n - 4 ≠ 0 by omega, show n - 5 ≠ 0 by omega, show n - 6 ≠ 0 by omega]
    linarith

end OMA.P_oeis_a269539

theorem OMA.solution : type_of% @OMA.S_oeis_a269539.main :=
  ⟨OMA.P_oeis_a269539.gf_proof, OMA.P_oeis_a269539.rec_proof⟩
