import OMAStatements.S_oeis_a061078

open OMA.S_oeis_a061078

theorem OMA.solution : type_of% @OMA.S_oeis_a061078.main := by
  have low : ∀ k m, 10 ^ k ≤ m → 0 ∉ Nat.digits 10 m → 10 ^ k ≤ 9 * (m % 10 ^ k) + 1 := by
    intro k; induction k with
    | zero => intros; simp
    | succ k ih =>
      intro m hm h
      have : 0 < 10 ^ k := Nat.pow_pos (by omega)
      rw [Nat.pow_succ] at hm
      rw [Nat.digits_def' (by omega) (by omega)] at h
      simp only [List.mem_cons, not_or] at h
      have := ih (m / 10) (by omega) h.2
      rw [Nat.pow_succ', Nat.mod_mul]; omega
  have hf : ∀ r, 9 * fives r + 5 = 5 * 10 ^ r := fun r => by
    induction r with
    | zero => rfl
    | succ r ih => simp only [fives, List.replicate_succ, Nat.ofDigits_cons, Nat.pow_succ] at ih ⊢; omega
  intro a b p ha h2 _ j hj
  set r := min (a - 1) b; set N := 5 ^ a * 2 ^ b * p
  have hN : 0 < N := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
    (Nat.pos_of_ne_zero fun h => h2 (h ▸ dvd_zero 2))
  have hd : 10 ^ (r + 1) ∣ 2 * N := by
    rw [show 2 * N = 5 ^ a * 2 ^ (b + 1) * p by simp [N, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm],
      Nat.mul_pow 5 2]
    exact (Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 (by omega)) (Nat.pow_dvd_pow 2 (by omega))).mul_right p
  have hle := Nat.le_of_dvd (by omega) hd
  rw [partialSum, partialSum, show N + j = N - 1 + (j + 1) by omega, Finset.sum_range_add, Nat.add_eq_left]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_range] at hx; rw [show 2 * (N - 1 + x + 1) = 2 * N + 2 * x by omega]
  by_contra h
  have hlow := low (r + 1) (2 * N + 2 * x) (by omega) fun hm => h (List.prod_eq_zero hm)
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod, Nat.pow_succ] at hlow
  have := hf r; have := Nat.mod_le (2 * x) (10 ^ r * 10); omega
