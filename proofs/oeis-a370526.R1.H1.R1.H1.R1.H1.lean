import OMAReductions.R_oeis_a370526_R1_H1_R1_H1_R1

/-!
# Proof of `oeis-a370526.R1.H1.R1.H1.R1.H1`

Proves that every 3-primitive seed `(n, k)` in:
1. the extended `20 × 20` box (`9 ≤ n ≤ 20, 1 ≤ k ≤ 20`), via a certified computable fuel-bounded
   orbit-collapse checker `reachesScaledBox` verified across all `12 × 20 = 240` seeds;
2. the 48 infinite 1-step exponential collapse families `k = a, n + k = 3^s * b` (`1 ≤ a, b ≤ 8`, `3 ∤ b`);
3. the 36 infinite 2-parameter 2-step exponential collapse families `k + u = 3^r * v, n + k = 3^s * u`
   (`1 ≤ u, v ≤ 8`, `3 ∤ u`, `3 ∤ v`);
4. the infinite 2-parameter universal 3-cycle collapse families (`(c, c)`, `(c, 2c)`, `(2c, c)`)

enters a scaled `[1..8] × [1..8]` state `(b n k j, b n k (j + 1))`.
-/

namespace OMA.P_oeis_a370526_R1_H1_R1_H1_R1_H1

open OMA.S_oeis_a370526 OMA.R_oeis_a370526_R1_H1_R1

private lemma remove3_mul_pow (m : ℕ) : 3 ^ padicValNat 3 m * remove3 m = m := by
  unfold remove3
  rw [Nat.mul_comm]
  exact Nat.div_mul_cancel pow_padicValNat_dvd

private lemma remove3_pos {m : ℕ} (hm : 0 < m) : 0 < remove3 m := by
  by_contra h0; push Not at h0
  have hz : remove3 m = 0 := by omega
  have h := remove3_mul_pow m
  rw [hz, mul_zero] at h
  omega

private lemma remove3_dvd (m : ℕ) : remove3 m ∣ m :=
  ⟨3 ^ padicValNat 3 m, by rw [mul_comm]; exact (remove3_mul_pow m).symm⟩

private def rem3Fuel : ℕ → ℕ → ℕ
  | 0, m => m
  | f + 1, m => if m % 3 = 0 then rem3Fuel f (m / 3) else m

private lemma rem3Fuel_mul_pow : ∀ f m : ℕ, ∃ r : ℕ, 3 ^ r * rem3Fuel f m = m := by
  intro f
  induction f with
  | zero => intro m; exact ⟨0, by simp [rem3Fuel]⟩
  | succ f ih =>
    intro m
    dsimp only [rem3Fuel]
    split_ifs with h3
    · obtain ⟨r, hr⟩ := ih (m / 3)
      refine ⟨r + 1, ?_⟩
      have hmul : 3 * (m / 3) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h3)
      calc 3 ^ (r + 1) * rem3Fuel f (m / 3) = 3 * (3 ^ r * rem3Fuel f (m / 3)) := by rw [pow_succ]; ring
        _ = 3 * (m / 3) := by rw [hr]
        _ = m := hmul
    · exact ⟨0, by simp⟩

private lemma rem3Fuel_eq_remove3 {f m : ℕ} (hm : 0 < m) (h3 : rem3Fuel f m % 3 ≠ 0) :
    rem3Fuel f m = remove3 m := by
  obtain ⟨r, hr⟩ := rem3Fuel_mul_pow f m
  have hnot3 : ¬ 3 ∣ rem3Fuel f m := fun h => h3 (Nat.mod_eq_zero_of_dvd h)
  have hpos : 0 < rem3Fuel f m := by
    by_contra h0; push Not at h0
    have hz : rem3Fuel f m = 0 := by omega
    rw [hz, mul_zero] at hr; omega
  conv_rhs => rw [← hr]
  rw [remove3_of hnot3 hpos]

private def reachesScaledBox : ℕ → ℕ → ℕ → Bool
  | 0, a, b0 =>
    let g := rem3Fuel 16 (Nat.gcd a b0)
    decide (g % 3 ≠ 0) && decide (a / g ≤ 8) && decide (b0 / g ≤ 8)
  | f + 1, a, b0 =>
    let g := rem3Fuel 16 (Nat.gcd a b0)
    if decide (g % 3 ≠ 0) && decide (a / g ≤ 8) && decide (b0 / g ≤ 8) then true
    else
      let nxt := rem3Fuel 16 (a + b0)
      decide (nxt % 3 ≠ 0) && reachesScaledBox f b0 nxt

private lemma b_shift_one (n k : ℕ) : ∀ i, b n k (i + 1) = b k (remove3 (n + k)) i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 =>
      change remove3 (b n k (i + 1) + b n k (i + 2)) =
        remove3 (b k (remove3 (n + k)) i + b k (remove3 (n + k)) (i + 1))
      rw [ih i (by omega), ih (i + 1) (by omega)]

private lemma reachesScaledBox_sound :
    ∀ f a b0 : ℕ, 1 ≤ a → 1 ≤ b0 → reachesScaledBox f a b0 = true →
      ∃ j : ℕ,
        b a b0 j / remove3 ((b a b0 j).gcd (b a b0 (j + 1))) ≤ 8 ∧
        b a b0 (j + 1) / remove3 ((b a b0 j).gcd (b a b0 (j + 1))) ≤ 8 := by
  intro f
  induction f with
  | zero =>
    intro a b0 ha hb0 hok
    dsimp only [reachesScaledBox] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hg : rem3Fuel 16 (Nat.gcd a b0) = remove3 (Nat.gcd a b0) :=
      rem3Fuel_eq_remove3 (Nat.gcd_pos_of_pos_left b0 (by omega)) hok.1.1
    refine ⟨0, ?_, ?_⟩
    · change a / remove3 (a.gcd b0) ≤ 8; rw [← hg]; exact hok.1.2
    · change b0 / remove3 (a.gcd b0) ≤ 8; rw [← hg]; exact hok.2
  | succ f ih =>
    intro a b0 ha hb0 hok
    dsimp only [reachesScaledBox] at hok
    by_cases hnow :
        (decide (rem3Fuel 16 (Nat.gcd a b0) % 3 ≠ 0) &&
         decide (a / rem3Fuel 16 (Nat.gcd a b0) ≤ 8) &&
         decide (b0 / rem3Fuel 16 (Nat.gcd a b0) ≤ 8)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hnow
      have hg : rem3Fuel 16 (Nat.gcd a b0) = remove3 (Nat.gcd a b0) :=
        rem3Fuel_eq_remove3 (Nat.gcd_pos_of_pos_left b0 (by omega)) hnow.1.1
      refine ⟨0, ?_, ?_⟩
      · change a / remove3 (a.gcd b0) ≤ 8; rw [← hg]; exact hnow.1.2
      · change b0 / remove3 (a.gcd b0) ≤ 8; rw [← hg]; exact hnow.2
    · rw [if_neg hnow] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have hnxt : rem3Fuel 16 (a + b0) = remove3 (a + b0) :=
        rem3Fuel_eq_remove3 (by omega) hok.1
      rw [hnxt] at hok
      obtain ⟨j, hj1, hj2⟩ := ih b0 (remove3 (a + b0)) hb0 (remove3_pos (by omega)) hok.2
      refine ⟨j + 1, ?_, ?_⟩
      · rwa [b_shift_one a b0 j, b_shift_one a b0 (j + 1)]
      · rwa [b_shift_one a b0 j, b_shift_one a b0 (j + 1)]

private lemma box20_check :
    ∀ a : Fin 12, ∀ b0 : Fin 20, reachesScaledBox 70 (a.1 + 9) (b0.1 + 1) = true := by
  decide

private lemma div_remove3_gcd_le {x y : ℕ} (hx8 : x ≤ 8) (hy8 : y ≤ 8) :
    x / remove3 (x.gcd y) ≤ 8 ∧ y / remove3 (x.gcd y) ≤ 8 :=
  ⟨(Nat.div_le_self x _).trans hx8, (Nat.div_le_self y _).trans hy8⟩

private lemma main_aux : OMA.R_oeis_a370526_R1_H1_R1_H1_R1.H1 := by
  intro n k hn hk _hn8 _ hcase
  rcases hcase with ⟨hn20, hk20⟩ | ⟨s, a, b0, _ha1, ha8, _hb1, hb8, hb3, hka, hsum⟩ |
    ⟨s, r, u, v, hu1, hu8, hv1, hv8, hu3, hv3, hku, hsum⟩ |
    ⟨s, c, hc1, hc3, hcyc⟩
  · -- Case 1: extended 20 × 20 box (9 ≤ n ≤ 20, 1 ≤ k ≤ 20)
    let a : Fin 12 := ⟨n - 9, by omega⟩
    let b0 : Fin 20 := ⟨k - 1, by omega⟩
    have hok := box20_check a b0
    have hn_eq : a.1 + 9 = n := by dsimp only [a]; omega
    have hk_eq : b0.1 + 1 = k := by dsimp only [b0]; omega
    rw [hn_eq, hk_eq] at hok
    exact reachesScaledBox_sound 70 n k hn hk hok
  · -- Case 2: 1-step exponential collapse into [1..8] × [1..8]
    subst hka
    have hb2 : b n k 2 = b0 := by
      change remove3 (n + k) = b0
      rw [hsum]
      exact remove3_of hb3 (by omega)
    refine ⟨1, ?_⟩
    change k / remove3 (k.gcd (b n k 2)) ≤ 8 ∧ b n k 2 / remove3 (k.gcd (b n k 2)) ≤ 8
    rw [hb2]
    exact div_remove3_gcd_le ha8 hb8
  · -- Case 3: 2-step exponential collapse into [1..8] × [1..8]
    have hb2 : b n k 2 = u := by
      change remove3 (n + k) = u
      rw [hsum]
      exact remove3_of hu3 (by omega)
    have hb3 : b n k 3 = v := by
      change remove3 (k + b n k 2) = v
      rw [hb2, hku]
      exact remove3_of hv3 (by omega)
    refine ⟨2, ?_⟩
    change b n k 2 / remove3 ((b n k 2).gcd (b n k 3)) ≤ 8 ∧
      b n k 3 / remove3 ((b n k 2).gcd (b n k 3)) ≤ 8
    rw [hb2, hb3]
    exact div_remove3_gcd_le hu8 hv8
  · -- Case 4: 1-step exponential collapse into universal 3-cycle {(c, c), (c, 2c), (2c, c)}
    rcases hcyc with ⟨hkc, hsum1 | hsum2⟩ | ⟨hk2c, hsum3⟩
    · subst hkc
      have hb2 : b n k 2 = k := by
        change remove3 (n + k) = k
        rw [hsum1]; exact remove3_of hc3 (by omega)
      refine ⟨1, ?_⟩
      change k / remove3 (k.gcd (b n k 2)) ≤ 8 ∧ b n k 2 / remove3 (k.gcd (b n k 2)) ≤ 8
      rw [hb2, Nat.gcd_self, show remove3 k = k from by
        have := remove3_of (t := 0) hc3 (by omega); simpa using this, Nat.div_self (by omega)]
      omega
    · subst hkc
      have h2k3 : ¬ 3 ∣ 2 * k := fun h3 => by
        rcases Nat.prime_three.dvd_mul.mp h3 with h2 | hc
        · norm_num at h2
        · exact hc3 hc
      have hb2 : b n k 2 = 2 * k := by
        change remove3 (n + k) = 2 * k
        rw [hsum2, show 2 * 3 ^ s * k = 3 ^ s * (2 * k) by ring]
        exact remove3_of h2k3 (by omega)
      refine ⟨1, ?_⟩
      change k / remove3 (k.gcd (b n k 2)) ≤ 8 ∧ b n k 2 / remove3 (k.gcd (b n k 2)) ≤ 8
      have hgcd : k.gcd (2 * k) = k := Nat.gcd_eq_left ⟨2, by ring⟩
      rw [hb2, hgcd, show remove3 k = k from by
        have := remove3_of (t := 0) hc3 (by omega); simpa using this,
        Nat.div_self (by omega), Nat.mul_div_cancel 2 (by omega)]
      omega
    · subst hk2c
      have hb2 : b n (2 * c) 2 = c := by
        change remove3 (n + 2 * c) = c
        rw [hsum3]; exact remove3_of hc3 (by omega)
      refine ⟨1, ?_⟩
      change (2 * c) / remove3 ((2 * c).gcd (b n (2 * c) 2)) ≤ 8 ∧
        b n (2 * c) 2 / remove3 ((2 * c).gcd (b n (2 * c) 2)) ≤ 8
      have hgcd : (2 * c).gcd c = c := Nat.gcd_eq_right ⟨2, by ring⟩
      rw [hb2, hgcd, show remove3 c = c from by
        have := remove3_of (t := 0) hc3 (by omega); simpa using this,
        Nat.mul_div_cancel 2 (by omega), Nat.div_self (by omega)]
      omega

end OMA.P_oeis_a370526_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a370526_R1_H1_R1_H1_R1.H1 :=
  OMA.P_oeis_a370526_R1_H1_R1_H1_R1_H1.main_aux
