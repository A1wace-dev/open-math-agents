import FormalConjectures.ErdosProblems.«329»

/-! Simplified lower bound for maximum density of Sidon sets via direct block-max argument. -/

open Filter

namespace OMA329

private def point (p k : ℕ) : ℕ := 2 * p ^ 2 + 2 * p * k + k ^ 2 % p
private def blk (p x : ℕ) : Prop := ∃ k < p, x = point p k

private lemma blk_bounds {p x : ℕ} (hp : 1 ≤ p) (h : blk p x) :
    2 * p ^ 2 ≤ x ∧ x + p + 1 ≤ 4 * p ^ 2 := by
  obtain ⟨k, hk, rfl⟩ := h
  have := Nat.mod_lt (k ^ 2) hp
  have : p * (k + 1) ≤ p * p := Nat.mul_le_mul_left _ hk
  unfold point; constructor <;> [omega; nlinarith]

private lemma point_gap {p k l : ℕ} (hp : 0 < p) (h : k < l) : point p k + p ≤ point p l := by
  have := Nat.mod_lt (k ^ 2) hp
  have := Nat.mul_le_mul_left (2 * p) (Nat.succ_le_of_lt h)
  simp only [Nat.succ_eq_add_one, mul_add, mul_one] at this
  unfold point; omega

private lemma blk_sid {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a b c d : ℕ}
    (ha : blk p a) (hb : blk p b) (hc : blk p c) (hd : blk p d) (h : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k1, hk1, rfl⟩ := ha; obtain ⟨k2, hk2, rfl⟩ := hb
  obtain ⟨k3, hk3, rfl⟩ := hc; obtain ⟨k4, hk4, rfl⟩ := hd
  have r1 := Nat.mod_lt (k1 ^ 2) hp.pos; have r2 := Nat.mod_lt (k2 ^ 2) hp.pos
  have r3 := Nat.mod_lt (k3 ^ 2) hp.pos; have r4 := Nat.mod_lt (k4 ^ 2) hp.pos
  have packed : k1 ^ 2 % p + k2 ^ 2 % p + (2 * p) * (k1 + k2) =
      k3 ^ 2 % p + k4 ^ 2 % p + (2 * p) * (k3 + k4) := by
    unfold point at h; simp only [mul_add]; omega
  have hs : k1 + k2 = k3 + k4 := by
    have eq := congrArg (fun v => v / (2 * p)) packed
    simpa only [Nat.add_mul_div_left, Nat.div_eq_of_lt (by omega : k1 ^ 2 % p + k2 ^ 2 % p < 2 * p),
      Nat.div_eq_of_lt (by omega : k3 ^ 2 % p + k4 ^ 2 % p < 2 * p), zero_add,
      show 0 < 2 * p by omega] using eq
  have hr : k1 ^ 2 % p + k2 ^ 2 % p = k3 ^ 2 % p + k4 ^ 2 % p := by rw [hs] at packed; omega
  have e1 : ((k1 : ZMod p) + k2) = k3 + k4 := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) hs
  have e2 : ((k1 : ZMod p) ^ 2 + k2 ^ 2) = k3 ^ 2 + k4 ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ZMod p) hr
    simpa only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow] using this
  have two : (2 : ZMod p) ≠ 0 := fun h0 => by
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this; have := hp.two_le; omega
  have hab : (k1 : ZMod p) * k2 = k3 * k4 := mul_left_cancel₀ two
    (by linear_combination ((k1 : ZMod p) + k2 + k3 + k4) * e1 - e2)
  have inj (i j : ℕ) (hi : i < p) (hj : j < p) (e : (i : ZMod p) = j) : i = j := by
    have := congrArg ZMod.val e; rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this
  rcases mul_eq_zero.1 (by linear_combination (k1 : ZMod p) * e1 - hab :
      ((k1 : ZMod p) - k3) * ((k1 : ZMod p) - k4) = 0) with h0 | h0
  · have h13 := inj _ _ hk1 hk3 (sub_eq_zero.mp h0)
    have h24 := inj _ _ hk2 hk4 (by linear_combination e1 - h0)
    rw [h13, h24]; exact Or.inl ⟨rfl, rfl⟩
  · have h14 := inj _ _ hk1 hk4 (sub_eq_zero.mp h0)
    have h23 := inj _ _ hk2 hk3 (by linear_combination e1 - h0)
    rw [h14, h23]; exact Or.inr ⟨rfl, rfl⟩

private noncomputable def P : ℕ → ℕ
  | 0 => 3
  | n + 1 => Classical.choose (Nat.exists_infinite_primes (4 * P n ^ 2 + 1))

private lemma P_spec (n : ℕ) : 4 * P n ^ 2 + 1 ≤ P (n + 1) ∧ (P (n + 1)).Prime :=
  Classical.choose_spec (Nat.exists_infinite_primes _)

private lemma P_prime : ∀ n, (P n).Prime | 0 => Nat.prime_three | n + 1 => (P_spec n).2

private lemma P_ge3 : ∀ n, 3 ≤ P n
  | 0 => le_rfl | n + 1 => by have := (P_spec n).1; have := P_ge3 n; nlinarith

private lemma P_lt {n m : ℕ} (h : n < m) : 4 * P n ^ 2 < P m :=
  (by have := (P_spec n).1; omega : 4 * P n ^ 2 < P (n + 1)).trans_le
    ((monotone_nat_of_le_succ fun k => by have := (P_spec k).1; have := P_ge3 k; nlinarith) h)

private lemma P_ge_n : ∀ n, n ≤ P n
  | 0 => Nat.zero_le _ | n + 1 => by have := (P_spec n).1; have := P_ge_n n; nlinarith

private def A : Set ℕ := {x | ∃ n, blk (P n) x}

private lemma A_sidon : IsSidon A := by
  rintro a ⟨n1, ha⟩ c ⟨n3, hc⟩ b ⟨n2, hb⟩ d ⟨n4, hd⟩ h
  let M := max (max n1 n2) (max n3 n4)
  let p := P M
  have hp3 : 3 ≤ p := P_ge3 M
  have hpp : p ≤ p ^ 2 := by nlinarith
  have bnd {n x : ℕ} (hx : blk (P n) x) (hn : n ≤ M) :
      (n = M ∧ 2 * p ^ 2 ≤ x ∧ x + p + 1 ≤ 4 * p ^ 2) ∨ (n < M ∧ x < p) := by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · exact Or.inl ⟨rfl, blk_bounds (by omega) hx⟩
    · exact Or.inr ⟨hlt, by have := (blk_bounds (by have := P_ge3 n; omega) hx).2; have := P_lt hlt; omega⟩
  have gap_eq {x y : ℕ} (hx : blk p x) (hy : blk p y) (hxy : x < y + p) (hyx : y < x + p) : x = y := by
    obtain ⟨k, _, rfl⟩ := hx; obtain ⟨l, _, rfl⟩ := hy
    rcases lt_trichotomy k l with hkl | rfl | hkl
    · exact False.elim (not_lt_of_ge (point_gap (by omega) hkl) hyx)
    · rfl
    · exact False.elim (not_lt_of_ge (point_gap (by omega) hkl) hxy)
  rcases bnd ha (by omega) with ⟨hn1, ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
    rcases bnd hb (by omega) with ⟨hn2, hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
    rcases bnd hc (by omega) with ⟨hn3, hc1, hc2⟩ | ⟨hc1, hc2⟩ <;>
    rcases bnd hd (by omega) with ⟨hn4, hd1, hd2⟩ | ⟨hd1, hd2⟩
  · exact blk_sid (P_prime M) (by omega) (hn1 ▸ ha) (hn2 ▸ hb) (hn3 ▸ hc) (hn4 ▸ hd) h
  case inl.inl.inl.inr | inl.inl.inr.inl | inl.inl.inr.inr | inl.inr.inl.inl | inl.inr.inr.inr |
       inr.inl.inl.inl | inr.inl.inr.inr | inr.inr.inl.inl | inr.inr.inl.inr | inr.inr.inr.inl |
       inr.inr.inr.inr =>
    exfalso; generalize p ^ 2 = q at *; omega
  · have := gap_eq (hn1 ▸ ha) (hn3 ▸ hc) (by omega) (by omega); exact Or.inl ⟨this, by omega⟩
  · have := gap_eq (hn1 ▸ ha) (hn4 ▸ hd) (by omega) (by omega); exact Or.inr ⟨this, by omega⟩
  · have := gap_eq (hn2 ▸ hb) (hn3 ▸ hc) (by omega) (by omega); exact Or.inr ⟨by omega, this⟩
  · have := gap_eq (hn2 ▸ hb) (hn4 ▸ hd) (by omega) (by omega); exact Or.inl ⟨by omega, this⟩

private lemma sidon_bound (N : ℕ) : Erdos329.sqrtPartialDensity A N ≤ 3 := by
  unfold Erdos329.sqrtPartialDensity
  have hfin : (A ∩ Set.Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  rw [Set.ncard_eq_toFinset_card _ hfin]
  set s := hfin.toFinset with hs
  have hmem (x) : x ∈ s ↔ x ∈ A ∧ 1 ≤ x ∧ x ≤ N := by rw [hs, Set.Finite.mem_toFinset]; simp
  have hcard : s.offDiag.card ≤ (Finset.Icc (-(N : ℤ)) N).card :=
    Finset.card_le_card_of_injOn (fun q : ℕ × ℕ => (q.2 : ℤ) - q.1)
      (fun q hq => by
        rw [Finset.mem_coe, Finset.mem_offDiag] at hq
        have := (hmem _).1 hq.1; have := (hmem _).1 hq.2.1; simp; omega)
      fun q hq q' hq' e => by
        simp only [Finset.mem_coe, Finset.mem_offDiag] at hq hq'
        rcases A_sidon q.2 ((hmem _).1 hq.2.1).1 q'.2 ((hmem _).1 hq'.2.1).1 q'.1
          ((hmem _).1 hq'.1).1 q.1 ((hmem _).1 hq.1).1 (by simp at e; omega) with ⟨x1, x2⟩ | ⟨x1, x2⟩
        · exact Prod.ext x2.symm x1
        · exact absurd x1.symm hq.2.2
  rw [Finset.offDiag_card, Int.card_Icc] at hcard
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hk2 : s.card ^ 2 ≤ 9 * N := by
    have hk : s.card * s.card ≤ 2 * N + 1 + s.card := by omega
    rcases le_or_gt s.card 3 with h3 | h3 <;> nlinarith
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hN))]
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
  have hk3 : (s.card : ℝ) ^ 2 ≤ 9 * (N : ℝ) := by exact_mod_cast hk2
  nlinarith [show (0 : ℝ) ≤ s.card by positivity, Real.sqrt_nonneg (N : ℝ)]

private lemma density (n : ℕ) : 1 / 2 ≤ Erdos329.sqrtPartialDensity A (4 * P n ^ 2) := by
  unfold Erdos329.sqrtPartialDensity
  let p := P n
  have hp3 : 3 ≤ p := P_ge3 n
  have finj : Function.Injective (point p) := (show StrictMono (point p) from fun k l h =>
    (Nat.lt_add_of_pos_right (by omega : 0 < p)).trans_le (point_gap (by omega) h)).injective
  have hsub : (((Finset.range p).image (point p) : Finset ℕ) : Set ℕ) ⊆ A ∩ Set.Icc 1 (4 * p ^ 2) := by
    rintro x hx; simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have := blk_bounds (by omega) (⟨k, hk, rfl⟩ : blk p (point p k))
    refine ⟨⟨n, k, hk, rfl⟩, ?_, ?_⟩ <;> [nlinarith; omega]
  have hle := Set.ncard_le_ncard hsub ((Set.finite_Icc _ _).subset Set.inter_subset_right)
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ finj, Finset.card_range] at hle
  have hsq : Real.sqrt ((4 * p ^ 2 : ℕ) : ℝ) = 2 * p := by
    rw [show ((4 * p ^ 2 : ℕ) : ℝ) = (2 * p) ^ 2 by push_cast; ring, Real.sqrt_sq (by positivity)]
  rw [hsq, le_div_iff₀ (by positivity)]
  linarith [show (p : ℝ) ≤ (A ∩ Set.Icc 1 (4 * p ^ 2)).ncard by exact_mod_cast hle]

end OMA329

theorem OMA.solution : type_of% @Erdos329.erdos_329.variants.lower_bound :=
  ⟨OMA329.A, OMA329.A_sidon, le_limsup_of_frequently_le
    (Filter.frequently_atTop.2 fun a => ⟨4 * OMA329.P a ^ 2,
      by have := OMA329.P_ge_n a; nlinarith, OMA329.density a⟩)
    (isBoundedUnder_of ⟨3, OMA329.sidon_bound⟩)⟩
