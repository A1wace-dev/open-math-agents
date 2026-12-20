import OMAReductions.R_OeisA234642_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Step OeisA234642.conjecture.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA234642.conjecture.R1.H2.R1.H2.R1
-- Credit: @A1wace-dev

/-
Kernel-verified proof of `OMA.R_OeisA234642_conjecture_R1_H2_R1_H2_R1.H1`.
Every odd non-prime-power `m > 1` satisfies `m >= 15`, and every even `N = m + 1` in `[16, 4000]`
is certified as `p + q` with primes `5 <= p < q` via a verified trial-division witness table.
-/

namespace OMA.P_OeisA234642_conjecture_R1_H2_R1_H2_R1_H1

private def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if Nat.blt n (d * d) then true else if Nat.beq (n % d) 0 then false else noDiv n f (d + 1)

private def isPrimeFast (n : ℕ) : Bool := Nat.ble 2 n && noDiv n 65 2

private lemma noDiv_sound (n : ℕ) : ∀ f d, noDiv n f d = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h m hdm hmm hdvd
    simp only [noDiv] at h
    by_cases h1 : Nat.blt n (d * d) = true
    · rw [Nat.blt_eq] at h1
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : Nat.beq (n % d) 0 = true
      · rw [if_pos h2] at h; exact Bool.false_ne_true h
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
        · exact h2 (by rw [Nat.beq_eq]; exact Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h m hlt hmm hdvd

private lemma isPrimeFast_sound {n : ℕ} (h : isPrimeFast n = true) : Nat.Prime n := by
  simp only [isPrimeFast, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h2, hnd⟩ := h
  have hdiv := noDiv_sound n 65 2 hnd
  by_contra hnp
  have hn1 : n ≠ 1 := by omega
  have hmf := Nat.minFac_prime hn1
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  exact hdiv n.minFac hmf.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd n)

private def checkOne (N p : ℕ) : Bool :=
  Nat.ble 5 p && Nat.blt p (N - p) && isPrimeFast p && isPrimeFast (N - p)

private def checkList : ℕ → List ℕ → Bool
  | _, [] => true
  | N, p :: ps => checkOne N p && checkList (N + 2) ps

private lemma checkOne_sound {N p : ℕ} (h : checkOne N p = true) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5 ≤ p ∧ p < q ∧ p + q = N := by
  simp only [checkOne, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨hp5, hlt⟩, hpp⟩, hqp⟩ := h
  exact ⟨p, N - p, isPrimeFast_sound hpp, isPrimeFast_sound hqp, hp5, hlt, by omega⟩

private lemma checkList_sound : ∀ (l : List ℕ) (N : ℕ), checkList N l = true →
    ∀ i < l.length, ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5 ≤ p ∧ p < q ∧ p + q = N + 2 * i := by
  intro l
  induction l with
  | nil => intro N _ i hi; simp at hi
  | cons p ps ih =>
    intro N h i hi
    simp only [checkList, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using checkOne_sound h.1
    | succ i =>
      obtain ⟨a, b, ha, hb, ha5, hab, hsum⟩ := ih (N + 2) h.2 i (by simpa using hi)
      exact ⟨a, b, ha, hb, ha5, hab, by omega⟩

private def tab0 : List ℕ := [5, 5, 7, 5, 5, 7, 5, 7, 13, 5, 5, 7, 11, 5, 7, 5, 5, 7, 5, 7, 13, 5, 7, 19, 5, 5, 7, 11, 5, 7, 5, 5, 7, 11, 5, 7, 5, 7, 13, 5, 7, 19, 11, 5, 7, 5, 5, 7, 5, 5, 7, 5, 7, 13, 11, 13, 19, 17, 5, 7, 5, 7, 13, 5, 5, 7, 11, 11, 13, 5, 5, 7, 11, 5, 7, 17, 5, 7, 5, 7, 13, 5, 7, 19, 5, 5, 7, 11, 11, 13, 5, 5, 7, 5, 5, 7, 11, 11, 13, 17, 5, 7, 23, 11, 13, 29, 5, 7, 5, 5, 7, 5, 7, 13, 5, 5, 7, 11, 11, 13, 5, 7, 19, 5, 7, 37, 5, 7, 31, 5, 5, 7, 11, 5, 7, 5, 5, 7, 11, 11, 13, 5, 7, 19, 11, 13, 31, 17, 5, 7, 5, 5, 7, 5, 7, 13, 11, 13, 19, 17, 5, 7, 23, 5, 7, 29, 11, 13, 5, 5, 7, 5, 7, 13, 5, 7, 19, 11, 5, 7, 17, 5, 7, 23, 5, 7, 5, 7, 13, 5, 7, 19, 11, 5, 7, 5, 7, 13, 11, 5, 7, 17, 11, 13, 5, 5, 7, 11, 11, 13, 5, 5, 7, 11, 5, 7, 5, 7, 13, 5, 7, 19, 11, 5, 7, 5, 5, 7, 5, 7, 13, 11, 13, 19, 5, 7, 31, 11, 5, 7, 5, 7, 13, 11, 5, 7, 5, 7, 13, 5]
set_option maxRecDepth 40000 in
private lemma tab0_ok : checkList 16 tab0 = true := by decide +kernel
set_option maxRecDepth 40000 in
private lemma tab0_len : tab0.length = 250 := by decide +kernel

private def tab1 : List ℕ := [7, 19, 11, 13, 37, 5, 5, 7, 11, 11, 13, 17, 17, 19, 23, 5, 7, 29, 5, 7, 47, 11, 13, 5, 7, 19, 5, 7, 31, 5, 5, 7, 11, 5, 7, 17, 11, 13, 5, 7, 19, 5, 7, 31, 5, 5, 7, 11, 5, 7, 17, 5, 7, 5, 5, 7, 11, 11, 13, 17, 5, 7, 23, 11, 13, 5, 5, 7, 5, 7, 13, 5, 7, 19, 5, 5, 7, 11, 11, 13, 17, 5, 7, 5, 7, 13, 5, 7, 19, 11, 5, 7, 17, 11, 13, 5, 7, 19, 11, 5, 7, 17, 11, 13, 5, 7, 19, 11, 5, 7, 17, 5, 7, 23, 5, 7, 5, 7, 13, 11, 5, 7, 17, 5, 7, 5, 7, 13, 11, 5, 7, 5, 7, 13, 11, 13, 19, 17, 5, 7, 23, 11, 13, 5, 7, 19, 11, 13, 43, 5, 5, 7, 11, 11, 13, 5, 5, 7, 5, 5, 7, 11, 11, 13, 5, 7, 19, 11, 13, 31, 17, 5, 7, 5, 5, 7, 5, 7, 13, 11, 13, 19, 17, 5, 7, 5, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19, 31, 23, 5, 7, 5, 7, 13, 11, 5, 7, 17, 11, 13, 5, 7, 19, 11, 5, 7, 5, 7, 13, 5, 7, 19, 5, 7, 43, 11, 13, 31, 17, 5, 7, 5, 7, 13, 5, 7, 19, 5, 7, 73, 11, 5, 7, 17, 5, 7, 23, 11, 13, 29, 5]
set_option maxRecDepth 40000 in
private lemma tab1_ok : checkList 516 tab1 = true := by decide +kernel
set_option maxRecDepth 40000 in
private lemma tab1_len : tab1.length = 250 := by decide +kernel

private def tab2 : List ℕ := [7, 5, 7, 13, 5, 5, 7, 11, 11, 13, 5, 5, 7, 11, 5, 7, 17, 11, 13, 5, 5, 7, 11, 11, 13, 5, 5, 7, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 5, 7, 5, 5, 7, 5, 7, 13, 5, 7, 19, 5, 7, 31, 11, 5, 7, 17, 5, 7, 23, 5, 7, 29, 11, 13, 41, 17, 19, 41, 23, 31, 5, 5, 7, 11, 11, 13, 5, 7, 19, 11, 5, 7, 17, 11, 13, 5, 7, 19, 5, 7, 43, 5, 7, 31, 11, 5, 7, 17, 11, 13, 23, 5, 7, 5, 7, 13, 5, 7, 19, 5, 5, 7, 11, 5, 7, 17, 11, 13, 23, 5, 7, 29, 11, 13, 5, 7, 19, 11, 13, 37, 17, 19, 31, 5, 5, 7, 5, 7, 13, 5, 5, 7, 11, 5, 7, 5, 5, 7, 5, 7, 13, 11, 13, 19, 5, 5, 7, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 31, 47, 29, 31, 41, 41, 37, 5, 7, 43, 5, 7, 73, 5, 7, 61, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 5, 7, 41, 11, 13, 5, 7, 19, 11, 13, 43, 17, 5, 7, 5, 5, 7, 5, 7, 13, 5, 7, 19, 11, 5, 7, 5, 5, 7, 11, 5, 7, 17, 11, 13, 23, 5, 7, 29, 11, 13, 5, 5, 7, 5, 5, 7, 5, 7, 13, 5, 7, 19, 11, 13, 31]
set_option maxRecDepth 40000 in
private lemma tab2_ok : checkList 1016 tab2 = true := by decide +kernel
set_option maxRecDepth 40000 in
private lemma tab2_len : tab2.length = 250 := by decide +kernel

private def tab3 : List ℕ := [5, 7, 31, 11, 13, 37, 5, 7, 43, 11, 5, 7, 17, 11, 13, 23, 5, 7, 29, 5, 7, 5, 7, 13, 5, 7, 19, 11, 5, 7, 5, 7, 13, 11, 5, 7, 5, 7, 13, 11, 13, 19, 17, 5, 7, 5, 7, 13, 5, 5, 7, 5, 7, 13, 5, 5, 7, 11, 5, 7, 17, 11, 13, 5, 7, 19, 11, 13, 31, 17, 19, 31, 23, 5, 7, 29, 5, 7, 5, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 31, 29, 5, 7, 5, 5, 7, 11, 11, 13, 5, 7, 19, 11, 13, 31, 5, 5, 7, 11, 11, 13, 5, 7, 19, 11, 5, 7, 17, 5, 7, 23, 5, 7, 29, 5, 7, 47, 11, 13, 41, 17, 19, 47, 5, 7, 53, 5, 7, 5, 5, 7, 11, 11, 13, 17, 5, 7, 23, 11, 13, 5, 7, 19, 11, 13, 37, 5, 7, 31, 11, 5, 7, 17, 11, 13, 23, 17, 19, 5, 7, 67, 11, 13, 31, 17, 5, 7, 23, 5, 7, 5, 5, 7, 5, 5, 7, 11, 11, 13, 5, 7, 19, 11, 13, 31, 5, 7, 31, 5, 7, 37, 5, 7, 43, 11, 13, 61, 17, 19, 61, 5, 5, 7, 11, 11, 13, 17, 17, 19, 5, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 43, 5, 7, 31, 5, 7, 37, 11, 5, 7, 17, 5, 7, 5, 5, 7, 5, 7, 13, 11]
set_option maxRecDepth 40000 in
private lemma tab3_ok : checkList 1516 tab3 = true := by decide +kernel
set_option maxRecDepth 40000 in
private lemma tab3_len : tab3.length = 250 := by decide +kernel

private def tab4 : List ℕ := [5, 7, 17, 5, 7, 23, 11, 13, 5, 5, 7, 11, 11, 13, 5, 7, 19, 11, 13, 37, 17, 5, 7, 23, 11, 13, 5, 7, 19, 5, 7, 61, 11, 13, 31, 5, 5, 7, 5, 5, 7, 11, 11, 13, 5, 7, 19, 11, 13, 31, 5, 5, 7, 11, 11, 13, 17, 17, 19, 5, 5, 7, 11, 5, 7, 5, 5, 7, 11, 11, 13, 5, 7, 19, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 5, 7, 47, 11, 13, 41, 17, 19, 47, 23, 43, 53, 5, 7, 5, 7, 13, 5, 7, 19, 11, 5, 7, 17, 11, 13, 23, 17, 19, 5, 5, 7, 5, 7, 13, 11, 5, 7, 17, 11, 13, 23, 17, 19, 5, 5, 7, 5, 7, 13, 11, 5, 7, 17, 5, 7, 23, 5, 7, 5, 7, 13, 11, 13, 19, 5, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 43, 5, 7, 31, 5, 5, 7, 11, 5, 7, 5, 7, 13, 5, 7, 19, 11, 13, 31, 17, 5, 7, 23, 5, 7, 5, 5, 7, 11, 5, 7, 5, 7, 13, 5, 7, 19, 11, 13, 31, 5, 7, 31, 5, 7, 37, 5, 7, 43, 11, 13, 61, 17, 5, 7, 5, 7, 13, 5, 7, 19, 11, 13, 73, 5, 7, 31, 11, 5, 7, 17, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19, 31, 23, 29, 31, 29, 5, 7, 53, 11]
set_option maxRecDepth 40000 in
private lemma tab4_ok : checkList 2016 tab4 = true := by decide +kernel
set_option maxRecDepth 40000 in
private lemma tab4_len : tab4.length = 250 := by decide +kernel

private def tab5 : List ℕ := [13, 41, 17, 19, 47, 5, 7, 53, 11, 13, 5, 7, 19, 11, 5, 7, 5, 7, 13, 5, 5, 7, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 31, 5, 7, 31, 11, 13, 37, 5, 5, 7, 11, 11, 13, 17, 17, 19, 5, 7, 61, 11, 5, 7, 5, 7, 13, 11, 13, 19, 5, 7, 103, 11, 13, 31, 17, 5, 7, 23, 11, 13, 5, 5, 7, 5, 7, 13, 11, 5, 7, 17, 5, 7, 23, 5, 7, 5, 5, 7, 5, 7, 13, 5, 7, 19, 11, 5, 7, 5, 5, 7, 11, 5, 7, 17, 11, 13, 5, 5, 7, 11, 11, 13, 5, 7, 19, 11, 5, 7, 5, 7, 13, 11, 13, 19, 17, 5, 7, 23, 11, 13, 5, 7, 19, 11, 13, 43, 5, 5, 7, 11, 5, 7, 5, 5, 7, 11, 11, 13, 17, 17, 19, 5, 7, 31, 11, 13, 31, 17, 5, 7, 5, 7, 13, 5, 7, 19, 11, 5, 7, 17, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19, 31, 5, 7, 31, 11, 5, 7, 17, 11, 13, 5, 7, 19, 5, 7, 61, 5, 7, 31, 11, 5, 7, 17, 11, 13, 5, 7, 19, 11, 13, 109, 5, 7, 31, 11, 13, 37, 17, 5, 7, 5, 7, 13, 5, 7, 19, 5, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 43, 29, 29, 31, 5, 5, 7, 11, 11, 13]
set_option maxRecDepth 40000 in
private lemma tab5_ok : checkList 2516 tab5 = true := by decide +kernel
set_option maxRecDepth 40000 in
private lemma tab5_len : tab5.length = 250 := by decide +kernel

private def tab6 : List ℕ := [5, 7, 19, 11, 5, 7, 5, 7, 13, 11, 13, 19, 17, 5, 7, 5, 7, 13, 11, 5, 7, 17, 11, 13, 23, 5, 7, 29, 5, 7, 53, 11, 13, 41, 5, 7, 5, 7, 13, 5, 7, 19, 11, 13, 37, 17, 19, 31, 23, 5, 7, 29, 11, 13, 5, 5, 7, 11, 11, 13, 17, 17, 19, 5, 7, 37, 11, 13, 31, 17, 19, 37, 23, 41, 43, 29, 5, 7, 5, 5, 7, 11, 11, 13, 17, 5, 7, 23, 5, 7, 5, 7, 13, 11, 13, 19, 5, 7, 31, 5, 7, 31, 11, 5, 7, 5, 7, 13, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 23, 37, 5, 5, 7, 5, 5, 7, 11, 11, 13, 17, 5, 7, 23, 11, 13, 29, 17, 19, 41, 23, 37, 41, 29, 31, 5, 5, 7, 11, 5, 7, 17, 5, 7, 23, 5, 7, 5, 7, 13, 5, 5, 7, 11, 11, 13, 17, 5, 7, 5, 7, 13, 11, 13, 19, 5, 5, 7, 11, 11, 13, 5, 5, 7, 11, 11, 13, 17, 17, 19, 5, 5, 7, 11, 11, 13, 17, 17, 19, 5, 7, 43, 5, 7, 31, 11, 13, 37, 17, 19, 43, 23, 5, 7, 29, 11, 13, 41, 17, 19, 5, 7, 67, 11, 5, 7, 5, 5, 7, 5, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 31, 5, 7, 31, 11, 5, 7, 17, 11, 13, 23]
set_option maxRecDepth 40000 in
private lemma tab6_ok : checkList 3016 tab6 = true := by decide +kernel
set_option maxRecDepth 40000 in
private lemma tab6_len : tab6.length = 250 := by decide +kernel

private def tab7 : List ℕ := [5, 7, 29, 5, 7, 59, 11, 13, 5, 5, 7, 5, 7, 13, 5, 5, 7, 11, 5, 7, 17, 11, 13, 5, 5, 7, 11, 11, 13, 17, 5, 7, 23, 11, 13, 5, 5, 7, 11, 11, 13, 5, 7, 19, 11, 13, 37, 17, 5, 7, 23, 5, 7, 5, 7, 13, 5, 7, 19, 11, 5, 7, 17, 5, 7, 23, 5, 7, 29, 11, 13, 41, 17, 19, 5, 7, 31, 11, 13, 31, 5, 5, 7, 5, 7, 13, 11, 13, 19, 17, 5, 7, 23, 5, 7, 5, 7, 13, 11, 5, 7, 17, 11, 13, 5, 7, 19, 11, 5, 7, 17, 5, 7, 23, 5, 7, 29, 11, 13, 53, 17, 19, 41, 23, 31, 5, 7, 31, 5, 5, 7, 11, 11, 13, 5, 7, 19, 11, 13, 61, 17, 5, 7, 5, 7, 13, 5, 7, 19, 11, 13, 79, 17, 19, 31, 5, 5, 7, 11, 11, 13, 5, 7, 19, 11, 13, 79, 17, 5, 7, 5, 5, 7, 11, 11, 13, 5, 7, 19, 11, 13, 31, 17, 5, 7, 5, 7, 13, 11, 5, 7, 17, 11, 13, 23, 17, 19, 29, 5, 7, 5, 7, 13, 5, 5, 7, 5, 7, 13, 5, 5, 7, 11, 11, 13, 17, 5, 7, 5, 7, 13, 11, 13, 19, 17, 19, 37, 23, 5, 7, 29, 11, 13, 53, 17, 19, 41, 23, 61, 5, 7, 31, 11]
set_option maxRecDepth 40000 in
private lemma tab7_ok : checkList 3516 tab7 = true := by decide +kernel
set_option maxRecDepth 40000 in
private lemma tab7_len : tab7.length = 243 := by decide +kernel

private lemma odd_not_primePow_ge_15 {m : ℕ} (hm : Odd m) (h1 : 1 < m) (hnpp : ¬ IsPrimePow m) :
    15 ≤ m := by
  by_contra hlt
  rcases hm with ⟨k, rfl⟩
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hnpp (Nat.Prime.isPrimePow (by decide))
  · exact hnpp (Nat.Prime.isPrimePow (by decide))
  · exact hnpp (Nat.Prime.isPrimePow (by decide))
  · exact hnpp (by rw [show 2 * 4 + 1 = 3 ^ 2 by norm_num]; exact (Nat.prime_three.isPrimePow).pow (by omega))
  · exact hnpp (Nat.Prime.isPrimePow (by decide))
  · exact hnpp (Nat.Prime.isPrimePow (by decide))

private lemma goldbach_range (i : ℕ) (hi : i < 1993) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5 ≤ p ∧ p < q ∧ p + q = 16 + 2 * i := by
  by_cases h0 : i < 250
  · have hres := checkList_sound tab0 16 tab0_ok (i - 0) (by rw [tab0_len]; omega)
    rcases hres with ⟨p, q, hp, hq, hp5, hpq, hsum⟩
    exact ⟨p, q, hp, hq, hp5, hpq, by omega⟩
  by_cases h1 : i < 500
  · have hres := checkList_sound tab1 516 tab1_ok (i - 250) (by rw [tab1_len]; omega)
    rcases hres with ⟨p, q, hp, hq, hp5, hpq, hsum⟩
    exact ⟨p, q, hp, hq, hp5, hpq, by omega⟩
  by_cases h2 : i < 750
  · have hres := checkList_sound tab2 1016 tab2_ok (i - 500) (by rw [tab2_len]; omega)
    rcases hres with ⟨p, q, hp, hq, hp5, hpq, hsum⟩
    exact ⟨p, q, hp, hq, hp5, hpq, by omega⟩
  by_cases h3 : i < 1000
  · have hres := checkList_sound tab3 1516 tab3_ok (i - 750) (by rw [tab3_len]; omega)
    rcases hres with ⟨p, q, hp, hq, hp5, hpq, hsum⟩
    exact ⟨p, q, hp, hq, hp5, hpq, by omega⟩
  by_cases h4 : i < 1250
  · have hres := checkList_sound tab4 2016 tab4_ok (i - 1000) (by rw [tab4_len]; omega)
    rcases hres with ⟨p, q, hp, hq, hp5, hpq, hsum⟩
    exact ⟨p, q, hp, hq, hp5, hpq, by omega⟩
  by_cases h5 : i < 1500
  · have hres := checkList_sound tab5 2516 tab5_ok (i - 1250) (by rw [tab5_len]; omega)
    rcases hres with ⟨p, q, hp, hq, hp5, hpq, hsum⟩
    exact ⟨p, q, hp, hq, hp5, hpq, by omega⟩
  by_cases h6 : i < 1750
  · have hres := checkList_sound tab6 3016 tab6_ok (i - 1500) (by rw [tab6_len]; omega)
    rcases hres with ⟨p, q, hp, hq, hp5, hpq, hsum⟩
    exact ⟨p, q, hp, hq, hp5, hpq, by omega⟩
  have hres := checkList_sound tab7 3516 tab7_ok (i - 1750) (by rw [tab7_len]; omega)
  rcases hres with ⟨p, q, hp, hq, hp5, hpq, hsum⟩
  exact ⟨p, q, hp, hq, hp5, hpq, by omega⟩

end OMA.P_OeisA234642_conjecture_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_OeisA234642_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro m hm h1m hm4000 hnpp
  have h15 := OMA.P_OeisA234642_conjecture_R1_H2_R1_H2_R1_H1.odd_not_primePow_ge_15 hm h1m hnpp
  rcases hm with ⟨k, rfl⟩
  have hres := OMA.P_OeisA234642_conjecture_R1_H2_R1_H2_R1_H1.goldbach_range (k - 7) (by omega)
  rcases hres with ⟨p, q, hp, hq, hp5, hpq, hsum⟩
  exact ⟨p, q, hp, hq, hp5, hpq, by omega⟩
