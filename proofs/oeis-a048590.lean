import OMAStatements.S_oeis_a048590
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace OMA.P_oeis_a048590

def u : ℕ → ℕ
  | 0 => 6
  | 1 => 8
  | 2 => 11
  | 3 => 15
  | n + 4 => u (n + 3) + u n

def b : ℕ → ℕ
  | 0 => 8
  | n + 1 => u n + 3

lemma u_mono (n : ℕ) : u n ≤ u (n + 1) := by
  match n with
  | 0 | 1 | 2 => decide
  | k + 3 => change u (k + 3) ≤ u (k + 3) + u k; omega

lemma u_dbl (n : ℕ) : 2 * u n ≤ u (n + 3) := by
  match n with
  | 0 | 1 | 2 | 3 => decide
  | k + 4 =>
    have h1 := u_dbl (k + 3); have h2 := u_dbl k
    have h4 : u (k + 4) = u (k + 3) + u k := rfl
    have h7 : u (k + 7) = u (k + 6) + u (k + 3) := rfl
    simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h4 h7 ⊢; omega

lemma u_23 (n : ℕ) : 2 * u (n + 1) ≤ 3 * u n := by
  match n with
  | 0 | 1 | 2 => decide
  | k + 3 =>
    have := u_dbl k; have h4 : u (k + 4) = u (k + 3) + u k := rfl
    simp only [Nat.add_assoc, Nat.reduceAdd] at h4 ⊢; omega

def Q (n : ℕ) : ℤ := (u n : ℤ) * u (n + 2) - (u (n + 1) : ℤ) ^ 2

lemma Q_rec6 (n : ℕ) : Q (n + 6) = Q n + Q (n + 2) - Q (n + 3) - Q (n + 4) := by
  have u4 (k : ℕ) : (u (k + 4) : ℤ) = u (k + 3) + u k := Int.natCast_add _ _
  have h4 := u4 n; have h5 := u4 (n + 1); have h6 := u4 (n + 2)
  have h7 := u4 (n + 3); have h8 := u4 (n + 4)
  simp only [Q, Nat.add_assoc, Nat.reduceAdd] at h5 h6 h7 h8 ⊢
  rw [h8, h7, h6, h5, h4]; ring

lemma Q_rec10 (n : ℕ) :
    Q (n + 10) = Q (n + 6) + 2 * Q (n + 5) - 2 * Q (n + 3) - Q (n + 1) + Q n := by
  have h0 := Q_rec6 n; have h1 := Q_rec6 (n + 1)
  have h2 := Q_rec6 (n + 2); have h4 := Q_rec6 (n + 4)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2 h4; linarith

lemma abs4 {x y : ℤ} (h : 4 * |x| ≤ y) : -y ≤ 4 * x ∧ 4 * x ≤ y := by
  rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> linarith

lemma Q_bound : ∀ k : ℕ, 4 * |Q (k + 7)| ≤ (u (k + 7) : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
    | m + 10 =>
      have p0 := abs4 (ih m (by omega)); have p1 := abs4 (ih (m + 1) (by omega))
      have p3 := abs4 (ih (m + 3) (by omega)); have p5 := abs4 (ih (m + 5) (by omega))
      have p6 := abs4 (ih (m + 6) (by omega))
      have hrec := Q_rec10 (m + 7); have hmono := u_mono (m + 8)
      have u4 (j : ℕ) : u (j + 4) = u (j + 3) + u j := rfl
      have := u4 (m + 7); have := u4 (m + 8); have := u4 (m + 9)
      have := u4 (m + 10); have := u4 (m + 11); have := u4 (m + 12); have := u4 (m + 13)
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      rcases abs_cases (Q (m + 17)) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

def D (n : ℕ) : ℤ := (b n : ℤ) * b (n + 2) - (b (n + 1) : ℤ) ^ 2

lemma D_bounds (n : ℕ) : 0 ≤ D n ∧ D n < (b n : ℤ) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | m + 8 =>
    have u4 (k : ℕ) : (u (k + 4) : ℤ) = u (k + 3) + u k := Int.natCast_add _ _
    have hu8 := u4 (m + 4); have hu9 := u4 (m + 5); have hu5 := u4 (m + 1)
    have hb0 : (b (m + 8) : ℤ) = u (m + 7) + 3 := rfl
    have hb1 : (b (m + 9) : ℤ) = u (m + 8) + 3 := rfl
    have hb2 : (b (m + 10) : ℤ) = u (m + 9) + 3 := rfl
    simp only [Nat.add_assoc, Nat.reduceAdd] at hb0 hb1 hb2 hu8 hu9 hu5 ⊢
    have hds : D (m + 8) = Q (m + 7) + 3 * (u (m + 1) : ℤ) := by
      simp only [D, Q]; rw [hb0, hb1, hb2]; linear_combination 3 * hu9 - 3 * hu8 + 3 * hu5
    have hq := abs4 (Q_bound m)
    have h4 : 4 * u (m + 1) ≤ u (m + 7) := by
      have := u_dbl (m + 1); have := u_dbl (m + 4)
      simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega
    have h12 : u (m + 7) ≤ 12 * u (m + 1) := by
      have := u_23 (m + 1); have := u_23 (m + 2); have := u_23 (m + 3)
      have e7 : u (m + 7) = u (m + 6) + u (m + 3) := rfl
      have e6 : u (m + 6) = u (m + 5) + u (m + 2) := rfl
      have e5 : u (m + 5) = u (m + 4) + u (m + 1) := rfl
      simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega
    rw [hb0]
    omega

lemma a_eq_b : ∀ n : ℕ, OMA.S_oeis_a048590.a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => rfl
    | k + 2 =>
      have hk := ih k (by omega); have hk1 := ih (k + 1) (by omega)
      change ⌈(OMA.S_oeis_a048590.a (k + 1) : ℚ) ^ 2 / (OMA.S_oeis_a048590.a k : ℚ)⌉₊ = b (k + 2)
      rw [hk, hk1]
      have hbp (j : ℕ) : 0 < b j := by match j with | 0 => decide | i + 1 => change 0 < u i + 3; omega
      have hb0 : (0 : ℚ) < (b k : ℚ) := Nat.cast_pos.mpr (hbp k)
      have ⟨hd0, hd1⟩ := D_bounds k
      have hd0q : (0 : ℚ) ≤ ((D k : ℤ) : ℚ) := Int.cast_nonneg hd0
      have hd1q : ((D k : ℤ) : ℚ) < (((b k : ℕ) : ℤ) : ℚ) := Int.cast_lt.mpr hd1
      simp only [D, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hd0q hd1q
      rw [Nat.ceil_eq_iff (hbp (k + 2)).ne']
      exact ⟨by rw [lt_div_iff₀ hb0, Nat.cast_sub (hbp (k + 2)), Nat.cast_one]; linarith,
        by rw [div_le_iff₀ hb0]; linarith⟩

end OMA.P_oeis_a048590

open OMA.P_oeis_a048590 in
theorem OMA.solution : type_of% @OMA.S_oeis_a048590.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  rw [show k + 6 - 1 = k + 5 by omega, show k + 6 - 2 = k + 4 by omega,
    show k + 6 - 4 = k + 2 by omega, show k + 6 - 5 = k + 1 by omega,
    a_eq_b, a_eq_b, a_eq_b, a_eq_b, a_eq_b]
  have hu4 : u (k + 4) = u (k + 3) + u k := rfl
  have hu5 : u (k + 5) = u (k + 4) + u (k + 1) := rfl
  change ((u (k + 5) + 3 : ℕ) : ℤ) =
    2 * (u (k + 4) + 3 : ℕ) - (u (k + 3) + 3 : ℕ) + (u (k + 1) + 3 : ℕ) - (u k + 3 : ℕ)
  omega
