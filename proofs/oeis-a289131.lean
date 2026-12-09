import OMAStatements.S_oeis_a289131
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

namespace OMA.Helpers
open OMA.S_oeis_a289131

def Spl (u : List Bool) : Prop := ∀ v, rewrite (u ++ v) = rewrite u ++ rewrite v

lemma spl_app {u w} (hu : Spl u) (hw : Spl w) : Spl (u ++ w) := fun v => by
  rw [List.append_assoc, hu, hw, hu w, List.append_assoc]

def rep (p : List Bool) : ℕ → List Bool
  | 0 => []
  | m + 1 => p ++ rep p m

abbrev X := rep [false, true]
abbrev Y := rep [true, true, false]
abbrev Z := rep [false, true, true]
abbrev W := rep [true, false, true, false]

lemma len_rep (p) (m) : (rep p m).length = p.length * m := by
  induction m <;> simp [rep, *, Nat.mul_succ]; try ring

lemma rw_rep {p q} (h : ∀ v, rewrite (p ++ v) = q ++ rewrite v) (m v) :
    rewrite (rep p m ++ v) = rep q m ++ rewrite v := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [rep, List.append_assoc]; rw [h, ih]

lemma spl_rep {p q} (h : ∀ v, rewrite (p ++ v) = q ++ rewrite v) (m) : Spl (rep p m) := fun v => by
  have e := rw_rep h m []
  simp only [List.append_nil, show rewrite [] = [] by simp [rewrite]] at e
  rw [rw_rep h, e]

lemma hx (v) : rewrite ([false, true] ++ v) = [false, true, true] ++ rewrite v := by
  simp only [List.cons_append, List.nil_append]; rw [rewrite]; rfl

lemma hy (v) : rewrite ([true, true, false] ++ v) = [true, false, true, false] ++ rewrite v := by
  simp only [List.cons_append, List.nil_append]; rw [rewrite, rewrite]; rfl

lemma rw00 (v) : rewrite (false :: false :: v) = false :: false :: true :: false :: rewrite v := by
  rw [rewrite]; rfl

lemma zf (m r) : Z m ++ false :: r = false :: (Y m ++ r) := by
  induction m <;> simp [Z, Y, rep, *]

lemma xw0 (m r) : X (2 * m) ++ false :: r = false :: (W m ++ r) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]; simp [X, W, rep, ih]

lemma xw (m r) : X (2 * m + 1) ++ false :: r = false :: true :: false :: (W m ++ r) := by
  simp [X, rep, xw0]

def M : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * M k + 1

lemma M_eq (k) : (M k : ℤ) = 2 ^ (k + 1) - 1 := by
  induction k <;> simp [M, *]; try ring

lemma w1 : word 1 = [false, false, true, false] := by
  rw [word, word, rw00]; simp [rewrite]

lemma key (k) : Spl (word (2 * k + 1)) ∧
    word (2 * k + 2) = word (2 * k + 1) ++ (X (M k) ++ [false]) ∧
    word (2 * k + 3) = word (2 * k + 1) ++ (X (M k) ++ (false :: false :: Y (M k))) := by
  induction k with
  | zero =>
    refine ⟨fun v => by rw [w1]; simp only [List.cons_append, List.nil_append]; rw [rw00, rw00]; simp [rewrite],
      by rw [word, w1, rw00]; simp [rewrite, X, rep, M],
      by rw [word, word, w1, rw00]; simp [rewrite, X, Y, rep, M]⟩
  | succ k ih =>
    obtain ⟨hs, h2, h3⟩ := ih
    have s00 : Spl [false, false] := fun v => by
      simp only [List.cons_append, List.nil_append]; rw [rw00, rw00]; simp [rewrite]
    have hs3 : Spl (word (2 * k + 3)) := by
      rw [h3]; exact spl_app hs (spl_app (spl_rep hx _) (spl_app s00 (spl_rep hy _)))
    have ry : rewrite (Y (M k)) = W (M k) := by
      simpa [show rewrite [] = [] by simp [rewrite]] using rw_rep hy (M k) []
    have h4 : word (2 * k + 4) = word (2 * k + 3) ++ (X (M (k + 1)) ++ [false]) := by
      rw [word, h3, hs, ← word, h2, rw_rep hx, rw00, ry]
      simp only [M, xw, List.append_assoc, List.cons_append, List.nil_append, zf, List.append_nil]
    have e1 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
    have e2 : 2 * (k + 1) + 2 = 2 * k + 4 := by ring
    have e3 : 2 * (k + 1) + 3 = 2 * k + 5 := by ring
    refine ⟨e1 ▸ hs3, e1 ▸ e2 ▸ h4, ?_⟩
    rw [e1, e3, word, h4, hs3, ← word, h4, rw_rep hx, show rewrite [false] = [false] by simp [rewrite]]
    simp only [List.append_assoc, List.cons_append, List.nil_append, zf, List.append_nil]

lemma lenO (k) : ((word (2 * k + 1)).length : ℤ) = 10 * 2 ^ k - 6 - 3 * k := by
  induction k with
  | zero => rw [w1]; rfl
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, (key k).2.2]
    simp only [List.length_append, List.length_cons, List.length_nil, len_rep]
    push_cast; rw [ih, M_eq]; ring

lemma lenE (k) : ((word (2 * k + 2)).length : ℤ) = 14 * 2 ^ k - 7 - 3 * k := by
  rw [(key k).2.1]
  simp only [List.length_append, List.length_cons, List.length_nil, len_rep]
  push_cast; rw [lenO, M_eq]; ring

end OMA.Helpers

open OMA.S_oeis_a289131 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a289131.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [word]; rfl
    | 1 => rw [w1]; rfl
    | 2 => rw [show (2 : ℕ) = 2 * 0 + 2 by rfl, lenE]; rfl
    | 3 => rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, lenO]; rfl
    | 4 => rw [show (4 : ℕ) = 2 * 1 + 2 by rfl, lenE]; rfl
    | 5 => rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, lenO]; rfl
    | m + 6 =>
      rw [reference, ← ih (m + 5) (by omega), ← ih (m + 4) (by omega), ← ih (m + 3) (by omega),
        ← ih (m + 2) (by omega), ← ih (m + 1) (by omega)]
      obtain ⟨k, rfl | rfl⟩ : ∃ k, m = 2 * k ∨ m = 2 * k + 1 := ⟨m / 2, by omega⟩ <;>
        have := lenE (k + 2) <;> have := lenO (k + 2) <;> have := lenE (k + 1) <;>
        have := lenO (k + 1) <;> have := lenE k <;> have := lenO k <;>
        have := lenO (k + 3) <;> push_cast at * <;> ring_nf at * <;> linarith
