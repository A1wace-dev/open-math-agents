import OMAReductions.R_oeis_a370526_R1_H1_R1

/-!
# Scaling Invariance, 3-Primitive Reduction, and Scaled-Box Entry Bridge for A370526

For the remove-3 Fibonacci recurrence `b n k (i + 2) = remove3 (b n k i + b n k (i + 1))`:
1. **Coprime-to-3 Scaling Invariance**: for every `c ≥ 1` with `¬ 3 ∣ c`,
   `b (c * n) (c * k) i = c * b n k i` for all `i`, preserving divisibility by `3^t`.
2. **Orbit-Tail Bridge**: if the shifted orbit from `(b n k j, b n k (j + 1))` avoids some `3^t0`,
   then `(n, k)` avoids `3^t` for `t = max t0 (prefixMax + 1)`.
3. **3-Primitive Reduction**: factoring out `c = remove3 (n.gcd k)` reduces every `(n, k)` with
   `8 < n` either directly to `box_omit` (when `n / c ≤ 8 ∧ k / c ≤ 8`), or to a 3-primitive pair
   `(n', k')` with `8 < n'` and `remove3 (n'.gcd k') = 1` (shifting one step when `n / c ≤ 8 < k / c`,
   which preserves 3-primitivity since `gcd(k', remove3(n' + k'))` shares no prime factor `≠ 3` with `1`).
4. **Scaled-Box Bridge & Split**:
   * `H1`: 3-primitive seeds in the extended `20 × 20` box or in the explicit 1-step / 2-step
     exponential collapse families reach a scaled `[1..8] × [1..8]` state.
   * `H2`: remaining 3-primitive seeds outside the `20 × 20` box and outside those collapse families.
-/

namespace OMA.R_oeis_a370526_R1_H1_R1_H1_R1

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

private lemma remove3_not_dvd_three {m : ℕ} (hm : 0 < m) : ¬ 3 ∣ remove3 m := by
  intro h3
  obtain ⟨q, hq⟩ := h3
  have hdiv : 3 ^ (padicValNat 3 m + 1) ∣ m := by
    refine ⟨q, ?_⟩
    have h := remove3_mul_pow m
    rw [hq] at h
    rw [pow_succ]; linarith
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hle := (padicValNat_dvd_iff_le (by omega : m ≠ 0)).mp hdiv
  omega

private lemma remove3_dvd (m : ℕ) : remove3 m ∣ m :=
  ⟨3 ^ padicValNat 3 m, by rw [mul_comm]; exact (remove3_mul_pow m).symm⟩

private lemma remove3_mul_coprime {c m : ℕ} (hc0 : 0 < c) (hc3 : ¬ 3 ∣ c) :
    remove3 (c * m) = c * remove3 m := by
  by_cases hm0 : m = 0
  · subst hm0; simp [remove3]
  · have hmpos : 0 < m := by omega
    have hcm_not3 : ¬ 3 ∣ c * remove3 m := by
      intro h3
      rcases Nat.prime_three.dvd_mul.mp h3 with h3c | h3m
      · exact hc3 h3c
      · exact remove3_not_dvd_three hmpos h3m
    have hcm_pos : 0 < c * remove3 m := Nat.mul_pos hc0 (remove3_pos hmpos)
    have hrew : c * m = 3 ^ padicValNat 3 m * (c * remove3 m) := by
      calc c * m = c * (3 ^ padicValNat 3 m * remove3 m) := by rw [remove3_mul_pow]
        _ = 3 ^ padicValNat 3 m * (c * remove3 m) := by ring
    rw [hrew]
    exact remove3_of hcm_not3 hcm_pos

private lemma b_mul_coprime {c n k : ℕ} (hc0 : 0 < c) (hc3 : ¬ 3 ∣ c) :
    ∀ i, b (c * n) (c * k) i = c * b n k i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => rfl
    | 1 => rfl
    | i + 2 =>
      change remove3 (b (c * n) (c * k) i + b (c * n) (c * k) (i + 1)) =
        c * remove3 (b n k i + b n k (i + 1))
      rw [ih i (by omega), ih (i + 1) (by omega), ← mul_add, remove3_mul_coprime hc0 hc3]

private lemma omit_of_mul_coprime {c n k : ℕ} (hc0 : 0 < c) (hc3 : ¬ 3 ∣ c)
    (h : ∃ t, ∀ i, ¬ 3 ^ t ∣ b n k i + b n k (i + 1)) :
    ∃ t, ∀ i, ¬ 3 ^ t ∣ b (c * n) (c * k) i + b (c * n) (c * k) (i + 1) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, fun i hdiv => ?_⟩
  rw [b_mul_coprime hc0 hc3 i, b_mul_coprime hc0 hc3 (i + 1), ← mul_add] at hdiv
  have hcop : Nat.Coprime (3 ^ t) c :=
    Nat.Coprime.pow_left t (Nat.prime_three.coprime_iff_not_dvd.mpr hc3)
  exact ht i (hcop.dvd_of_dvd_mul_left hdiv)

private lemma b_shift (n k j : ℕ) : ∀ i, b n k (j + i) = b (b n k j) (b n k (j + 1)) i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => simp [b]
    | 1 => simp [b]
    | i + 2 =>
      have h1 : j + (i + 2) = (j + i) + 2 := by omega
      rw [h1]
      change remove3 (b n k (j + i) + b n k (j + i + 1)) =
        remove3 (b (b n k j) (b n k (j + 1)) i + b (b n k j) (b n k (j + 1)) (i + 1))
      rw [ih i (by omega), show j + i + 1 = j + (i + 1) by omega, ih (i + 1) (by omega)]

private lemma omit_of_shift {n k j : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (h : ∃ t, ∀ i, ¬ 3 ^ t ∣ b (b n k j) (b n k (j + 1)) i + b (b n k j) (b n k (j + 1)) (i + 1)) :
    ∃ t, ∀ i, ¬ 3 ^ t ∣ b n k i + b n k (i + 1) := by
  obtain ⟨t0, ht0⟩ := h
  let M : ℕ := (Finset.range j).sup (fun i => b n k i + b n k (i + 1))
  refine ⟨max t0 (M + 1), fun i hdiv => ?_⟩
  by_cases hij : i < j
  · have hle : b n k i + b n k (i + 1) ≤ M :=
      Finset.le_sup (f := fun r => b n k r + b n k (r + 1)) (Finset.mem_range.mpr hij)
    have hpos : 0 < b n k i + b n k (i + 1) :=
      Nat.add_pos_left (term_pos (by omega) (by omega) i) _
    have hdiv_le : 3 ^ max t0 (M + 1) ≤ b n k i + b n k (i + 1) := Nat.le_of_dvd hpos hdiv
    have hlt_pow : M + 1 < 3 ^ (M + 1) := Nat.lt_pow_self (by omega : 1 < 3)
    have hpow_le : 3 ^ (M + 1) ≤ 3 ^ max t0 (M + 1) :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    omega
  · obtain ⟨r, rfl⟩ : ∃ r, i = j + r := ⟨i - j, by omega⟩
    have hdiv0 : 3 ^ t0 ∣ b n k (j + r) + b n k (j + r + 1) :=
      (Nat.pow_dvd_pow 3 (le_max_left _ _)).trans hdiv
    rw [b_shift n k j r, show j + r + 1 = j + (r + 1) by omega, b_shift n k j (r + 1)] at hdiv0
    exact ht0 r hdiv0

private lemma omit_of_scaled_box_zero {a b0 : ℕ} (ha : 1 ≤ a) (hb0 : 1 ≤ b0)
    (h1 : a / remove3 (a.gcd b0) ≤ 8) (h2 : b0 / remove3 (a.gcd b0) ≤ 8) :
    ∃ t, ∀ i, ¬ 3 ^ t ∣ b a b0 i + b a b0 (i + 1) := by
  let c := remove3 (a.gcd b0)
  have hgpos : 0 < a.gcd b0 := Nat.gcd_pos_of_pos_left b0 (by omega)
  have hcpos : 0 < c := remove3_pos hgpos
  have hc3 : ¬ 3 ∣ c := remove3_not_dvd_three hgpos
  have hca : c ∣ a := (remove3_dvd _).trans (Nat.gcd_dvd_left a b0)
  have hcb : c ∣ b0 := (remove3_dvd _).trans (Nat.gcd_dvd_right a b0)
  have ha_eq : c * (a / c) = a := Nat.mul_div_cancel' hca
  have hb_eq : c * (b0 / c) = b0 := Nat.mul_div_cancel' hcb
  have ha'_pos : 1 ≤ a / c := Nat.div_pos (Nat.le_of_dvd (by omega) hca) hcpos
  have hb'_pos : 1 ≤ b0 / c := Nat.div_pos (Nat.le_of_dvd (by omega) hcb) hcpos
  have hbox := box_omit (a / c) (b0 / c) ha'_pos hb'_pos h1 h2
  have hmul := omit_of_mul_coprime hcpos hc3 hbox
  rwa [ha_eq, hb_eq] at hmul

private lemma omit_of_scaled_box {n k j : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (h1 : b n k j / remove3 ((b n k j).gcd (b n k (j + 1))) ≤ 8)
    (h2 : b n k (j + 1) / remove3 ((b n k j).gcd (b n k (j + 1))) ≤ 8) :
    ∃ t, ∀ i, ¬ 3 ^ t ∣ b n k i + b n k (i + 1) :=
  omit_of_shift hn hk (omit_of_scaled_box_zero (term_pos (by omega) (by omega) j)
    (term_pos (by omega) (by omega) (j + 1)) h1 h2)

private lemma remove3_gcd_div_eq_one {n k : ℕ} (hn : 1 ≤ n) (_hk : 1 ≤ k) :
    let c := remove3 (n.gcd k)
    remove3 ((n / c).gcd (k / c)) = 1 := by
  intro c
  have hgpos : 0 < n.gcd k := Nat.gcd_pos_of_pos_left k (by omega)
  have hcpos : 0 < c := remove3_pos hgpos
  have hc3 : ¬ 3 ∣ c := remove3_not_dvd_three hgpos
  have hcn : c ∣ n := (remove3_dvd _).trans (Nat.gcd_dvd_left n k)
  have hck : c ∣ k := (remove3_dvd _).trans (Nat.gcd_dvd_right n k)
  have hgcd : c * ((n / c).gcd (k / c)) = n.gcd k := by
    rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hcn, Nat.mul_div_cancel' hck]
  have hrem := congrArg remove3 hgcd
  rw [remove3_mul_coprime hcpos hc3] at hrem
  have h1 : c * remove3 ((n / c).gcd (k / c)) = c * 1 := by rw [mul_one]; exact hrem
  exact Nat.eq_of_mul_eq_mul_left hcpos h1

private lemma remove3_gcd_shift_eq_one {n k : ℕ} (_hn : 1 ≤ n) (hk : 1 ≤ k)
    (hprim : remove3 (n.gcd k) = 1) :
    remove3 (k.gcd (remove3 (n + k))) = 1 := by
  let g := k.gcd (remove3 (n + k))
  let c := remove3 g
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hcpos : 0 < c := remove3_pos hgpos
  have hc3 : ¬ 3 ∣ c := remove3_not_dvd_three hgpos
  have hck : c ∣ k := (remove3_dvd g).trans (Nat.gcd_dvd_left k _)
  have hcsum : c ∣ n + k := (remove3_dvd g).trans ((Nat.gcd_dvd_right k _).trans (remove3_dvd (n + k)))
  have hcn : c ∣ n := (Nat.dvd_add_left hck).mp hcsum
  have hcg : c ∣ n.gcd k := Nat.dvd_gcd hcn hck
  have hcop : Nat.Coprime c (3 ^ padicValNat 3 (n.gcd k)) :=
    Nat.Coprime.pow_right _ (Nat.prime_three.coprime_iff_not_dvd.mpr hc3).symm
  rw [← remove3_mul_pow (n.gcd k), hprim, mul_one] at hcg
  have hc1 : c ∣ 1 := hcop.dvd_of_dvd_mul_left (by simpa using hcg)
  exact Nat.dvd_one.mp hc1

/-- 3-primitive seeds `(n, k)` (`8 < n`, `remove3 (n.gcd k) = 1`) in the extended `20 × 20` box
or in the explicit 1-step / 2-step exponential collapse families reach a scaled `8 × 8` state. -/
def H1 : Prop := ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → 8 < n → remove3 (n.gcd k) = 1 →
  ((n ≤ 20 ∧ k ≤ 20) ∨
   (∃ s a b : ℕ, 1 ≤ a ∧ a ≤ 8 ∧ 1 ≤ b ∧ b ≤ 8 ∧ ¬ 3 ∣ b ∧ k = a ∧ n + k = 3 ^ s * b) ∨
   (∃ s r u v : ℕ, 1 ≤ u ∧ u ≤ 8 ∧ 1 ≤ v ∧ v ≤ 8 ∧ ¬ 3 ∣ u ∧ ¬ 3 ∣ v ∧
     k + u = 3 ^ r * v ∧ n + k = 3 ^ s * u) ∨
   (∃ s c : ℕ, 1 ≤ c ∧ ¬ 3 ∣ c ∧
     ((k = c ∧ (n + k = 3 ^ s * c ∨ n + k = 2 * 3 ^ s * c)) ∨
      (k = 2 * c ∧ n + k = 3 ^ s * c)))) →
  ∃ j : ℕ,
    b n k j / remove3 ((b n k j).gcd (b n k (j + 1))) ≤ 8 ∧
    b n k (j + 1) / remove3 ((b n k j).gcd (b n k (j + 1))) ≤ 8

/-- Remaining 3-primitive seeds (`8 < n`, `remove3 (n.gcd k) = 1`) outside the `20 × 20` box
and outside the explicit 1-step / 2-step exponential collapse families. -/
def H2 : Prop := ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → 8 < n → remove3 (n.gcd k) = 1 →
  ¬ (n ≤ 20 ∧ k ≤ 20) →
  (∀ s a b : ℕ, 1 ≤ a → a ≤ 8 → 1 ≤ b → b ≤ 8 → ¬ 3 ∣ b → k = a → n + k ≠ 3 ^ s * b) →
  (∀ s r u v : ℕ, 1 ≤ u → u ≤ 8 → 1 ≤ v → v ≤ 8 → ¬ 3 ∣ u → ¬ 3 ∣ v →
    k + u = 3 ^ r * v → n + k ≠ 3 ^ s * u) →
  (∀ s c : ℕ, 1 ≤ c → ¬ 3 ∣ c →
    ¬ ((k = c ∧ (n + k = 3 ^ s * c ∨ n + k = 2 * 3 ^ s * c)) ∨
       (k = 2 * c ∧ n + k = 3 ^ s * c))) →
  ∃ t : ℕ, ∀ i, ¬ 3 ^ t ∣ b n k i + b n k (i + 1)

theorem main : H1 → H2 → OMA.R_oeis_a370526_R1_H1_R1.H1 := by
  intro h1 h2 n k hn hk hn8
  have hprim_solve : ∀ a b0 : ℕ, 1 ≤ a → 1 ≤ b0 → 8 < a → remove3 (a.gcd b0) = 1 →
      ∃ t : ℕ, ∀ i, ¬ 3 ^ t ∣ b a b0 i + b a b0 (i + 1) := by
    intro a b0 ha hb0 ha8 hprim
    by_cases hcase :
        (a ≤ 20 ∧ b0 ≤ 20) ∨
        (∃ s x y : ℕ, 1 ≤ x ∧ x ≤ 8 ∧ 1 ≤ y ∧ y ≤ 8 ∧ ¬ 3 ∣ y ∧ b0 = x ∧ a + b0 = 3 ^ s * y) ∨
        (∃ s r u v : ℕ, 1 ≤ u ∧ u ≤ 8 ∧ 1 ≤ v ∧ v ≤ 8 ∧ ¬ 3 ∣ u ∧ ¬ 3 ∣ v ∧
          b0 + u = 3 ^ r * v ∧ a + b0 = 3 ^ s * u) ∨
        (∃ s c : ℕ, 1 ≤ c ∧ ¬ 3 ∣ c ∧
          ((b0 = c ∧ (a + b0 = 3 ^ s * c ∨ a + b0 = 2 * 3 ^ s * c)) ∨
           (b0 = 2 * c ∧ a + b0 = 3 ^ s * c)))
    · obtain ⟨j, hj1, hj2⟩ := h1 a b0 ha hb0 ha8 hprim hcase
      exact omit_of_scaled_box ha hb0 hj1 hj2
    · exact h2 a b0 ha hb0 ha8 hprim
        (fun h => hcase (Or.inl h))
        (fun s x y hx1 hx8 hy1 hy8 hy3 hbx hsum =>
          hcase (Or.inr (Or.inl ⟨s, x, y, hx1, hx8, hy1, hy8, hy3, hbx, hsum⟩)))
        (fun s r u v hu1 hu8 hv1 hv8 hu3 hv3 hku hsum =>
          hcase (Or.inr (Or.inr (Or.inl ⟨s, r, u, v, hu1, hu8, hv1, hv8, hu3, hv3, hku, hsum⟩))))
        (fun s c hc1 hc3 hcyc =>
          hcase (Or.inr (Or.inr (Or.inr ⟨s, c, hc1, hc3, hcyc⟩))))
  let c := remove3 (n.gcd k)
  have hgpos : 0 < n.gcd k := Nat.gcd_pos_of_pos_left k (by omega)
  have hcpos : 0 < c := remove3_pos hgpos
  have hc3 : ¬ 3 ∣ c := remove3_not_dvd_three hgpos
  have hcn : c ∣ n := (remove3_dvd _).trans (Nat.gcd_dvd_left n k)
  have hck : c ∣ k := (remove3_dvd _).trans (Nat.gcd_dvd_right n k)
  have hn_eq : c * (n / c) = n := Nat.mul_div_cancel' hcn
  have hk_eq : c * (k / c) = k := Nat.mul_div_cancel' hck
  have hn'_pos : 1 ≤ n / c := Nat.div_pos (Nat.le_of_dvd (by omega) hcn) hcpos
  have hk'_pos : 1 ≤ k / c := Nat.div_pos (Nat.le_of_dvd (by omega) hck) hcpos
  have hprim' : remove3 ((n / c).gcd (k / c)) = 1 := remove3_gcd_div_eq_one hn hk
  have hred : ∃ t, ∀ i, ¬ 3 ^ t ∣ b (n / c) (k / c) i + b (n / c) (k / c) (i + 1) := by
    by_cases hn'8 : 8 < n / c
    · exact hprim_solve (n / c) (k / c) hn'_pos hk'_pos hn'8 hprim'
    · by_cases hk'8 : k / c ≤ 8
      · exact box_omit (n / c) (k / c) hn'_pos hk'_pos (by omega) hk'8
      · apply omit_of_shift (j := 1) hn'_pos hk'_pos
        have hb1 : b (n / c) (k / c) 1 = k / c := rfl
        have hb2 : b (n / c) (k / c) 2 = remove3 (n / c + k / c) := rfl
        rw [hb1, hb2]
        exact hprim_solve (k / c) (remove3 (n / c + k / c)) hk'_pos
          (remove3_pos (by omega)) (by omega) (remove3_gcd_shift_eq_one hn'_pos hk'_pos hprim')
  have hmul := omit_of_mul_coprime hcpos hc3 hred
  rwa [hn_eq, hk_eq] at hmul

end OMA.R_oeis_a370526_R1_H1_R1_H1_R1
