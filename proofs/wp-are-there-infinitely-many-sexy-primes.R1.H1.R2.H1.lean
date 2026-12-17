import OMAReductions.R_wp_are_there_infinitely_many_sexy_primes_R1_H1_R2

/-!
Complete proof of `OMA.R_wp_are_there_infinitely_many_sexy_primes_R1_H1_R2.H1`.

Proves that the omitted square-divisor tail `e > ⌊(Real.log N)^4⌋₊` normalized by `N`
tends to `0` as `N → ∞`:
1. Bounds `|S_tail N|` by `(Real.log (N + 6))^2` times the cardinality of squarefree
   triples `(m, d, e)` with `1 ≤ m ≤ N + 6`, `d ∣ m`, `e^2 ∣ m`, `e > W`.
2. Maps each triple injectively to `(a, r, b, j)` with `a = gcd d e`, `d = a * b`,
   `e = a * r`, `m = (a * r)^2 * b * j` (using `b.Coprime (e^2)` from squarefreeness).
3. Applies elementary telescoping bounds `∑_{k=1}^X 1/k ≤ 1 + log X` and
   `∑_{a*r > W} 1/(a*r)^2 ≤ (4 + 2 log W)/W` to obtain `O(log(log N) / log N) → 0`.
-/

open Filter Finset
open scoped Topology

private lemma sum_inv_Icc_le : ∀ n : ℕ, 1 ≤ n →
    ∑ k ∈ Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hexp := Real.add_one_le_exp (-1 / ((n + 1 : ℕ) : ℝ))
      have hfrac : -1 / ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp [hn1_pos.ne']
        ring
      rw [hfrac] at hexp
      have hlog := Real.log_le_log (div_pos hn_pos hn1_pos) hexp
      rw [Real.log_div hn_pos.ne' hn1_pos.ne', Real.log_exp, neg_div] at hlog
      linarith
    have hsum : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsum, Finset.sum_insert (by simp)]
    linarith

private lemma inv_sq_tail_sub (M K : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Ioc M K, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / (M : ℝ) - 1 / ((max M K : ℕ) : ℝ) := by
  induction K with
  | zero =>
    have hI : Ioc M 0 = ∅ := by ext x; simp
    rw [hI, Finset.sum_empty, Nat.max_eq_left (by omega : 0 ≤ M), sub_self]
  | succ K ih =>
    by_cases hMK : K < M
    · have hI : Ioc M (K + 1) = ∅ := by ext x; simp only [mem_Ioc, notMem_empty, iff_false]; omega
      rw [hI, Finset.sum_empty, Nat.max_eq_left (by omega : K + 1 ≤ M), sub_self]
    · have hMK' : M ≤ K := by omega
      have hI : Ioc M (K + 1) = insert (K + 1) (Ioc M K) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), Nat.max_eq_right (by omega : M ≤ K + 1)]
      rw [Nat.max_eq_right hMK'] at ih
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
      have htel : (1 : ℝ) / (((K + 1 : ℕ) : ℝ) ^ 2) ≤
          1 / (K : ℝ) - 1 / ((K + 1 : ℕ) : ℝ) := by
        have hdiff : 1 / (K : ℝ) - 1 / ((K + 1 : ℕ) : ℝ) =
            1 / ((K : ℝ) * ((K + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hK_pos.ne', hK1_pos.ne']
          ring
        rw [hdiff]
        have hle : (K : ℝ) * ((K + 1 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ 2 := by
          push_cast; nlinarith
        exact one_div_le_one_div_of_le (mul_pos hK_pos hK1_pos) hle
      linarith

private lemma inv_sq_tail_le (M K : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Ioc M K, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
  have h := inv_sq_tail_sub M K hM
  have hnn : (0 : ℝ) ≤ 1 / ((max M K : ℕ) : ℝ) := by positivity
  linarith

private lemma inv_sq_Icc_le_two (K : ℕ) :
    ∑ k ∈ Icc 1 K, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  by_cases hK : K = 0
  · subst hK; simp
  · have hpart : Icc 1 K = insert 1 (Ioc 1 K) := by
      ext x; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
    rw [hpart, Finset.sum_insert (by simp)]
    have htail := inv_sq_tail_le 1 K le_rfl
    norm_num at htail ⊢
    linarith

private lemma sum_inv_mul_sq_gt_W {W X : ℕ} (hW : 1 ≤ W) :
    ∑ a ∈ Icc 1 X, ∑ r ∈ (Icc 1 X).filter (fun r => W < a * r),
        (1 : ℝ) / (((a * r : ℕ) : ℝ) ^ 2) ≤
      (4 + 2 * Real.log (W : ℝ)) / (W : ℝ) := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hsplit : Icc 1 X = (Icc 1 X).filter (fun a => a ≤ W) ∪ (Icc 1 X).filter (fun a => W < a) := by
    ext a; simp only [mem_union, mem_filter, mem_Icc]; omega
  have hdisj : Disjoint ((Icc 1 X).filter (fun a => a ≤ W)) ((Icc 1 X).filter (fun a => W < a)) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [mem_filter] at ha1 ha2
    omega
  have hsum_split :
      (∑ a ∈ Icc 1 X, ∑ r ∈ (Icc 1 X).filter (fun r => W < a * r),
          (1 : ℝ) / (((a * r : ℕ) : ℝ) ^ 2)) =
        (∑ a ∈ (Icc 1 X).filter (fun a => a ≤ W),
          ∑ r ∈ (Icc 1 X).filter (fun r => W < a * r), (1 : ℝ) / (((a * r : ℕ) : ℝ) ^ 2)) +
        (∑ a ∈ (Icc 1 X).filter (fun a => W < a),
          ∑ r ∈ (Icc 1 X).filter (fun r => W < a * r), (1 : ℝ) / (((a * r : ℕ) : ℝ) ^ 2)) := by
    rw [← Finset.sum_union hdisj, ← hsplit]
  rw [hsum_split]
  have hlarge :
      ∑ a ∈ (Icc 1 X).filter (fun a => W < a),
        ∑ r ∈ (Icc 1 X).filter (fun r => W < a * r), (1 : ℝ) / (((a * r : ℕ) : ℝ) ^ 2) ≤
      2 / (W : ℝ) := by
    have hsub : (Icc 1 X).filter (fun a => W < a) = Ioc W X := by
      ext a; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
    rw [hsub]
    calc
      ∑ a ∈ Ioc W X, ∑ r ∈ (Icc 1 X).filter (fun r => W < a * r), (1 : ℝ) / (((a * r : ℕ) : ℝ) ^ 2)
        ≤ ∑ a ∈ Ioc W X, ∑ r ∈ Icc 1 X, (1 : ℝ) / ((a : ℝ) ^ 2) * (1 / ((r : ℝ) ^ 2)) := by
          apply Finset.sum_le_sum
          intro a _
          calc
            ∑ r ∈ (Icc 1 X).filter (fun r => W < a * r), (1 : ℝ) / (((a * r : ℕ) : ℝ) ^ 2)
              ≤ ∑ r ∈ Icc 1 X, (1 : ℝ) / (((a * r : ℕ) : ℝ) ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => by positivity)
            _ = ∑ r ∈ Icc 1 X, (1 : ℝ) / ((a : ℝ) ^ 2) * (1 / ((r : ℝ) ^ 2)) := by
                apply Finset.sum_congr rfl
                intro r _
                push_cast
                ring
      _ = (∑ a ∈ Ioc W X, (1 : ℝ) / ((a : ℝ) ^ 2)) * (∑ r ∈ Icc 1 X, (1 : ℝ) / ((r : ℝ) ^ 2)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (1 / (W : ℝ)) * 2 := by
          apply mul_le_mul (inv_sq_tail_le W X hW) (inv_sq_Icc_le_two X)
          · exact Finset.sum_nonneg fun _ _ => by positivity
          · positivity
      _ = 2 / (W : ℝ) := by ring
  have hsmall :
      ∑ a ∈ (Icc 1 X).filter (fun a => a ≤ W),
        ∑ r ∈ (Icc 1 X).filter (fun r => W < a * r), (1 : ℝ) / (((a * r : ℕ) : ℝ) ^ 2) ≤
      (2 + 2 * Real.log (W : ℝ)) / (W : ℝ) := by
    have hsub : (Icc 1 X).filter (fun a => a ≤ W) ⊆ Icc 1 W := by
      intro a ha
      simp only [mem_filter, mem_Icc] at ha ⊢
      omega
    calc
      ∑ a ∈ (Icc 1 X).filter (fun a => a ≤ W),
          ∑ r ∈ (Icc 1 X).filter (fun r => W < a * r), (1 : ℝ) / (((a * r : ℕ) : ℝ) ^ 2)
        ≤ ∑ a ∈ (Icc 1 X).filter (fun a => a ≤ W), (2 / (W : ℝ)) * (1 / (a : ℝ)) := by
          apply Finset.sum_le_sum
          intro a ha
          simp only [mem_filter, mem_Icc] at ha
          have ha1 : 1 ≤ a := ha.1.1
          have haW : a ≤ W := ha.2
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
          have hq1 : 1 ≤ W / a := Nat.div_pos haW (by omega)
          have hq_pos : (0 : ℝ) < ((W / a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < W / a)
          have hrsub : (Icc 1 X).filter (fun r => W < a * r) ⊆ Ioc (W / a) X := by
            intro r hr
            simp only [mem_filter, mem_Icc, mem_Ioc] at hr ⊢
            refine ⟨?_, hr.1.2⟩
            by_contra hle
            have h1 : a * r ≤ a * (W / a) := Nat.mul_le_mul_left a (by omega)
            have h2 : a * (W / a) ≤ W := Nat.mul_div_le W a
            omega
          have hq_lower : (W : ℝ) ≤ 2 * (a : ℝ) * ((W / a : ℕ) : ℝ) := by
            have hlt : W < a * (W / a + 1) := by
              have := Nat.lt_div_mul_add (a := W) (b := a) (by omega)
              nlinarith
            have hle : W ≤ 2 * a * (W / a) := by nlinarith
            exact_mod_cast hle
          have hinv_q : 1 / ((W / a : ℕ) : ℝ) ≤ 2 * (a : ℝ) / (W : ℝ) := by
            rw [div_le_div_iff₀ hq_pos hW_pos]
            linarith
          calc
            ∑ r ∈ (Icc 1 X).filter (fun r => W < a * r), (1 : ℝ) / (((a * r : ℕ) : ℝ) ^ 2)
              ≤ ∑ r ∈ Ioc (W / a) X, (1 : ℝ) / ((a : ℝ) ^ 2) * (1 / ((r : ℝ) ^ 2)) := by
                calc
                  ∑ r ∈ (Icc 1 X).filter (fun r => W < a * r), (1 : ℝ) / (((a * r : ℕ) : ℝ) ^ 2)
                    ≤ ∑ r ∈ Ioc (W / a) X, (1 : ℝ) / (((a * r : ℕ) : ℝ) ^ 2) :=
                      Finset.sum_le_sum_of_subset_of_nonneg hrsub (fun _ _ _ => by positivity)
                  _ = ∑ r ∈ Ioc (W / a) X, (1 : ℝ) / ((a : ℝ) ^ 2) * (1 / ((r : ℝ) ^ 2)) := by
                      apply Finset.sum_congr rfl
                      intro r _; push_cast; ring
            _ = (1 / ((a : ℝ) ^ 2)) * ∑ r ∈ Ioc (W / a) X, (1 : ℝ) / ((r : ℝ) ^ 2) := by
                rw [← Finset.mul_sum]
            _ ≤ (1 / ((a : ℝ) ^ 2)) * (1 / ((W / a : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left (inv_sq_tail_le (W / a) X hq1) (by positivity)
            _ ≤ (1 / ((a : ℝ) ^ 2)) * (2 * (a : ℝ) / (W : ℝ)) :=
                mul_le_mul_of_nonneg_left hinv_q (by positivity)
            _ = (2 / (W : ℝ)) * (1 / (a : ℝ)) := by
                field_simp [ha_pos.ne', hW_pos.ne']
      _ ≤ ∑ a ∈ Icc 1 W, (2 / (W : ℝ)) * (1 / (a : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (2 / (W : ℝ)) * ∑ a ∈ Icc 1 W, (1 : ℝ) / (a : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (2 / (W : ℝ)) * (1 + Real.log (W : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le W hW) (by positivity)
      _ = (2 + 2 * Real.log (W : ℝ)) / (W : ℝ) := by ring
  exact (add_le_add hsmall hlarge).trans_eq (by ring)

private lemma coprime_of_squarefree_mul {a b : ℕ} (hsf : Squarefree (a * b)) : a.Coprime b := by
  by_contra hnc
  have hg : a.gcd b ≠ 1 := hnc
  have hg_pos : 0 < a.gcd b := by
    by_contra h0
    have ha0 : a = 0 := by
      have : a.gcd b = 0 := by omega
      exact (Nat.gcd_eq_zero_iff.mp this).1
    subst ha0
    simp at hsf
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpa : p ∣ a := hpg.trans (Nat.gcd_dvd_left a b)
  have hpb : p ∣ b := hpg.trans (Nat.gcd_dvd_right a b)
  have hp2 : p * p ∣ a * b := mul_dvd_mul hpa hpb
  exact absurd (Nat.isUnit_iff.mp (hsf p hp2)) hp.ne_one

private lemma card_tail_triples_le {W X : ℕ} (hW : 1 ≤ W) (hX : 1 ≤ X) :
    (((Icc 1 X ×ˢ (Icc 1 X ×ˢ Ioc W X)).filter
      (fun t => Squarefree t.2.1 ∧ Squarefree t.2.2 ∧ t.2.1 ∣ t.1 ∧ t.2.2 ^ 2 ∣ t.1)).card : ℝ) ≤
      (X : ℝ) * (1 + Real.log (X : ℝ)) * (4 + 2 * Real.log (W : ℝ)) / (W : ℝ) := by
  set S := (Icc 1 X ×ˢ (Icc 1 X ×ˢ Ioc W X)).filter
    (fun t => Squarefree t.2.1 ∧ Squarefree t.2.2 ∧ t.2.1 ∣ t.1 ∧ t.2.2 ^ 2 ∣ t.1)
  set T := (Icc 1 X).biUnion fun a =>
    ((Icc 1 X).filter (fun r => W < a * r)).biUnion fun r =>
      (Icc 1 X).biUnion fun b =>
        (Icc 1 (X / ((a * r) ^ 2 * b))).image fun j => (a, r, b, j)
  let f : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun t =>
    let a := Nat.gcd t.2.1 t.2.2
    (a, t.2.2 / a, t.2.1 / a, t.1 / (t.2.2 ^ 2 * (t.2.1 / a)))
  have hdecomp : ∀ t ∈ S,
      let a := Nat.gcd t.2.1 t.2.2
      let r := t.2.2 / a
      let b := t.2.1 / a
      let j := t.1 / (t.2.2 ^ 2 * b)
      t.2.1 = a * b ∧ t.2.2 = a * r ∧ t.1 = (a * r) ^ 2 * b * j ∧
        1 ≤ a ∧ a ≤ X ∧ 1 ≤ r ∧ r ≤ X ∧ W < a * r ∧
        1 ≤ b ∧ b ≤ X ∧ 1 ≤ j ∧ j ≤ X / ((a * r) ^ 2 * b) := by
    rintro ⟨m, d, e⟩ ht
    simp only [S, mem_filter, mem_product, mem_Icc, mem_Ioc] at ht
    rcases ht with ⟨⟨⟨hm1, hmX⟩, ⟨⟨hd1, hdX⟩, ⟨hWe, heX⟩⟩⟩, hdsf, hesf, hdm, he2m⟩
    set a := Nat.gcd d e
    set r := e / a
    set b := d / a
    have ha_pos : 0 < a := Nat.gcd_pos_of_pos_left e (by omega)
    have had : a ∣ d := Nat.gcd_dvd_left d e
    have hae : a ∣ e := Nat.gcd_dvd_right d e
    have hd_eq : d = a * b := (Nat.mul_div_cancel' had).symm
    have he_eq : e = a * r := (Nat.mul_div_cancel' hae).symm
    have hb_pos : 1 ≤ b := by
      have : 0 < a * b := by omega
      nlinarith
    have hr_pos : 1 ≤ r := by
      have : 0 < a * r := by omega
      nlinarith
    have hcop_br : b.Coprime r := Nat.coprime_div_gcd_div_gcd ha_pos
    have hcop_ab : a.Coprime b := coprime_of_squarefree_mul (hd_eq ▸ hdsf)
    have hcop_be : b.Coprime e := by
      rw [he_eq]
      exact hcop_ab.symm.mul_right hcop_br
    have hcop_be2 : b.Coprime (e ^ 2) := hcop_be.pow_right 2
    have hbm : b ∣ m := (dvd_mul_left b a).trans (hd_eq ▸ hdm)
    have hprod_dvd : e ^ 2 * b ∣ m := hcop_be2.symm.mul_dvd_of_dvd_of_dvd he2m hbm
    have hm_eq : m = (a * r) ^ 2 * b * (m / (e ^ 2 * b)) := by
      rw [← he_eq]
      exact (Nat.mul_div_cancel' hprod_dvd).symm
    have hj1 : 1 ≤ m / (e ^ 2 * b) :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hprod_dvd) (Nat.mul_pos (pow_pos (by omega) 2) hb_pos)
    have hjle : m / (e ^ 2 * b) ≤ X / ((a * r) ^ 2 * b) := by
      rw [← he_eq]
      exact Nat.div_le_div_right hmX
    have haX : a ≤ X := (Nat.le_of_dvd (by omega) had).trans hdX
    have hrX : r ≤ X := (Nat.div_le_self e a).trans heX
    have hbX : b ≤ X := (Nat.div_le_self d a).trans hdX
    have hWar : W < a * r := by rw [← he_eq]; exact hWe
    refine ⟨hd_eq, he_eq, hm_eq, by omega, haX, hr_pos, hrX, hWar, hb_pos, hbX, hj1, hjle⟩
  have hmaps : ∀ t ∈ S, f t ∈ T := by
    intro t ht
    obtain ⟨_, _, _, ha1, haX, hr1, hrX, hWar, hb1, hbX, hj1, hjle⟩ := hdecomp t ht
    simp only [T, mem_biUnion, mem_filter, mem_Icc, mem_image, f]
    exact ⟨Nat.gcd t.2.1 t.2.2, ⟨ha1, haX⟩, t.2.2 / Nat.gcd t.2.1 t.2.2, ⟨⟨hr1, hrX⟩, hWar⟩,
      t.2.1 / Nat.gcd t.2.1 t.2.2, ⟨hb1, hbX⟩, t.1 / (t.2.2 ^ 2 * (t.2.1 / Nat.gcd t.2.1 t.2.2)),
      ⟨hj1, hjle⟩, rfl⟩
  have hinj : Set.InjOn f S := by
    intro t₁ ht₁ t₂ ht₂ hfeq
    obtain ⟨hd1, he1, hm1, _⟩ := hdecomp t₁ ht₁
    obtain ⟨hd2, he2, hm2, _⟩ := hdecomp t₂ ht₂
    simp only [f, Prod.mk.injEq] at hfeq
    rcases hfeq with ⟨ha, hr, hb, hj⟩
    rcases t₁ with ⟨m₁, d₁, e₁⟩
    rcases t₂ with ⟨m₂, d₂, e₂⟩
    dsimp at hd1 he1 hm1 hd2 he2 hm2 ha hr hb hj
    have hd : d₁ = d₂ := by rw [hd1, hd2, hb, ha]
    have he : e₁ = e₂ := by rw [he1, he2, hr, ha]
    have hm : m₁ = m₂ := by rw [hm1, hm2, hj, hb, hr, ha]
    rw [hm, hd, he]
  have hcard_le : S.card ≤ T.card := Finset.card_le_card_of_injOn f hmaps hinj
  have hT_le : (T.card : ℝ) ≤
      ∑ a ∈ Icc 1 X, ∑ r ∈ (Icc 1 X).filter (fun r => W < a * r),
        ∑ b ∈ Icc 1 X, ((X / ((a * r) ^ 2 * b) : ℕ) : ℝ) := by
    have hTnat : T.card ≤
        ∑ a ∈ Icc 1 X, ∑ r ∈ (Icc 1 X).filter (fun r => W < a * r),
          ∑ b ∈ Icc 1 X, (X / ((a * r) ^ 2 * b)) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _ => ?_)
      refine Finset.card_image_le.trans ?_
      simp
    exact_mod_cast hTnat
  have hdiv_le : ∀ a r b : ℕ, 1 ≤ a → 1 ≤ r → 1 ≤ b →
      ((X / ((a * r) ^ 2 * b) : ℕ) : ℝ) ≤
        (X : ℝ) * (1 / (b : ℝ)) * (1 / (((a * r : ℕ) : ℝ) ^ 2)) := by
    intro a r b ha hr hb
    have hpos : (0 : ℝ) < (((a * r) ^ 2 * b : ℕ) : ℝ) := by positivity
    have hmul : ((X / ((a * r) ^ 2 * b) : ℕ) : ℝ) * (((a * r) ^ 2 * b : ℕ) : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self X ((a * r) ^ 2 * b)
    calc
      ((X / ((a * r) ^ 2 * b) : ℕ) : ℝ)
        ≤ (X : ℝ) / (((a * r) ^ 2 * b : ℕ) : ℝ) := (le_div_iff₀ hpos).mpr hmul
      _ = (X : ℝ) * (1 / (b : ℝ)) * (1 / (((a * r : ℕ) : ℝ) ^ 2)) := by
          push_cast
          simp only [div_eq_mul_inv, mul_inv]
          ring
  calc
    (S.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard_le
    _ ≤ ∑ a ∈ Icc 1 X, ∑ r ∈ (Icc 1 X).filter (fun r => W < a * r),
          ∑ b ∈ Icc 1 X, ((X / ((a * r) ^ 2 * b) : ℕ) : ℝ) := hT_le
    _ ≤ ∑ a ∈ Icc 1 X, ∑ r ∈ (Icc 1 X).filter (fun r => W < a * r),
          ∑ b ∈ Icc 1 X, (X : ℝ) * (1 / (b : ℝ)) * (1 / (((a * r : ℕ) : ℝ) ^ 2)) := by
        apply Finset.sum_le_sum; intro a ha
        apply Finset.sum_le_sum; intro r hr
        apply Finset.sum_le_sum; intro b hb
        simp only [mem_filter, mem_Icc] at ha hr hb
        exact hdiv_le a r b ha.1 hr.1.1 hb.1
    _ = (X : ℝ) * (∑ b ∈ Icc 1 X, (1 : ℝ) / (b : ℝ)) *
          (∑ a ∈ Icc 1 X, ∑ r ∈ (Icc 1 X).filter (fun r => W < a * r),
            (1 : ℝ) / (((a * r : ℕ) : ℝ) ^ 2)) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) * ((4 + 2 * Real.log (W : ℝ)) / (W : ℝ)) := by
        have h1 : (X : ℝ) * (∑ b ∈ Icc 1 X, (1 : ℝ) / (b : ℝ)) ≤
            (X : ℝ) * (1 + Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le X hX) (by positivity)
        have h2 := sum_inv_mul_sq_gt_W (W := W) (X := X) hW
        have hsum_nn : 0 ≤ ∑ a ∈ Icc 1 X, ∑ r ∈ (Icc 1 X).filter (fun r => W < a * r),
            (1 : ℝ) / (((a * r : ℕ) : ℝ) ^ 2) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
        have hlogX : 0 ≤ 1 + Real.log (X : ℝ) := by
          have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
          linarith
        exact mul_le_mul h1 h2 hsum_nn (by positivity)
    _ = (X : ℝ) * (1 + Real.log (X : ℝ)) * (4 + 2 * Real.log (W : ℝ)) / (W : ℝ) := by ring

private lemma abs_moebius_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  by_cases hsf : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    simp [abs_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    simp

private lemma tail_abs_le_triples (N : ℕ) (hN : 2 ≤ N) :
    |∑ n ∈ range (N + 1), (if n.Prime then Real.log n else 0) *
        (∑ e ∈ (Ioc ⌊(Real.log N) ^ 4⌋₊ (N + 6)).filter (fun e => e ^ 2 ∣ n + 6),
          (ArithmeticFunction.moebius e : ℝ)) *
        (-∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ ⌊Real.sqrt N / (Real.log N) ^ 20⌋₊),
          (ArithmeticFunction.moebius d : ℝ) * Real.log d)| ≤
      (Real.log ((N + 6 : ℕ) : ℝ)) ^ 2 *
        (((Icc 1 (N + 6) ×ˢ (Icc 1 (N + 6) ×ˢ Ioc ⌊(Real.log N) ^ 4⌋₊ (N + 6))).filter
          (fun t => Squarefree t.2.1 ∧ Squarefree t.2.2 ∧
            t.2.1 ∣ t.1 ∧ t.2.2 ^ 2 ∣ t.1)).card : ℝ) := by
  set X := N + 6
  set W := ⌊(Real.log N) ^ 4⌋₊
  set D := ⌊Real.sqrt N / (Real.log N) ^ 20⌋₊
  set S := (Icc 1 X ×ˢ (Icc 1 X ×ˢ Ioc W X)).filter
    (fun t => Squarefree t.2.1 ∧ Squarefree t.2.2 ∧ t.2.1 ∣ t.1 ∧ t.2.2 ^ 2 ∣ t.1)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hterm : ∀ n ∈ range (N + 1),
      |(if n.Prime then Real.log n else 0) *
        (∑ e ∈ (Ioc W X).filter (fun e => e ^ 2 ∣ n + 6),
          (ArithmeticFunction.moebius e : ℝ)) *
        (-∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ D),
          (ArithmeticFunction.moebius d : ℝ) * Real.log d)| ≤
      (Real.log (X : ℝ)) ^ 2 *
        (((Icc 1 X ×ˢ Ioc W X).filter (fun p =>
          Squarefree p.1 ∧ Squarefree p.2 ∧ p.1 ∣ n + 6 ∧ p.2 ^ 2 ∣ n + 6)).card : ℝ) := by
    intro n hn
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hn)
    by_cases hp : n.Prime
    · rw [if_pos hp, abs_mul, abs_mul, abs_neg]
      have hlogn : |Real.log (n : ℝ)| ≤ Real.log (X : ℝ) := by
        have h1 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
        rw [abs_of_nonneg h1]
        exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (by omega : n ≤ X))
      have he_le : |∑ e ∈ (Ioc W X).filter (fun e => e ^ 2 ∣ n + 6),
          (ArithmeticFunction.moebius e : ℝ)| ≤
          (((Ioc W X).filter (fun e => Squarefree e ∧ e ^ 2 ∣ n + 6)).card : ℝ) := by
        calc
          |∑ e ∈ (Ioc W X).filter (fun e => e ^ 2 ∣ n + 6), (ArithmeticFunction.moebius e : ℝ)|
            ≤ ∑ e ∈ (Ioc W X).filter (fun e => e ^ 2 ∣ n + 6),
                |(ArithmeticFunction.moebius e : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ e ∈ (Ioc W X).filter (fun e => e ^ 2 ∣ n + 6),
                (if Squarefree e then (1 : ℝ) else 0) := by
              apply Finset.sum_le_sum
              intro e _
              by_cases hsf : Squarefree e
              · rw [if_pos hsf]; exact abs_moebius_le_one e
              · rw [if_neg hsf, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
          _ = (((Ioc W X).filter (fun e => Squarefree e ∧ e ^ 2 ∣ n + 6)).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              congr 2
              ext e; simp only [mem_filter]; tauto
      have hd_le : |∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ D),
          (ArithmeticFunction.moebius d : ℝ) * Real.log d| ≤
          Real.log (X : ℝ) * (((Icc 1 X).filter (fun d => Squarefree d ∧ d ∣ n + 6)).card : ℝ) := by
        calc
          |∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ D),
              (ArithmeticFunction.moebius d : ℝ) * Real.log d|
            ≤ ∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ D),
                |(ArithmeticFunction.moebius d : ℝ) * Real.log d| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ D),
                if Squarefree d then Real.log (X : ℝ) else 0 := by
              apply Finset.sum_le_sum
              intro d hd
              simp only [mem_filter, Nat.mem_divisors] at hd
              have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 (by omega)
              have hdX : d ≤ X := (Nat.le_of_dvd (by omega) hd.1.1).trans (by omega)
              by_cases hsf : Squarefree d
              · rw [if_pos hsf, abs_mul]
                have hlogd : |Real.log (d : ℝ)| ≤ Real.log (X : ℝ) := by
                  rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hd1))]
                  exact Real.log_le_log (by exact_mod_cast (by omega : 0 < d))
                    (by exact_mod_cast hdX)
                calc
                  |(ArithmeticFunction.moebius d : ℝ)| * |Real.log (d : ℝ)|
                    ≤ 1 * Real.log (X : ℝ) :=
                      mul_le_mul (abs_moebius_le_one d) hlogd (abs_nonneg _) zero_le_one
                  _ = Real.log (X : ℝ) := one_mul _
              · rw [if_neg hsf, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
          _ ≤ ∑ d ∈ (Icc 1 X).filter (fun d => d ∣ n + 6),
                if Squarefree d then Real.log (X : ℝ) else 0 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro d hd
                simp only [mem_filter, Nat.mem_divisors, mem_Icc] at hd ⊢
                exact ⟨⟨Nat.pos_of_dvd_of_pos hd.1.1 (by omega),
                  (Nat.le_of_dvd (by omega) hd.1.1).trans (by omega)⟩, hd.1.1⟩
              · intro d _ _; split_ifs <;> linarith
          _ = Real.log (X : ℝ) *
                (((Icc 1 X).filter (fun d => Squarefree d ∧ d ∣ n + 6)).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
              congr 3
              ext d; simp only [mem_filter]; tauto
      have hcard_prod :
          (((Icc 1 X).filter (fun d => Squarefree d ∧ d ∣ n + 6)).card : ℝ) *
          (((Ioc W X).filter (fun e => Squarefree e ∧ e ^ 2 ∣ n + 6)).card : ℝ) =
          (((Icc 1 X ×ˢ Ioc W X).filter (fun p =>
            Squarefree p.1 ∧ Squarefree p.2 ∧ p.1 ∣ n + 6 ∧ p.2 ^ 2 ∣ n + 6)).card : ℝ) := by
        have hset : ((Icc 1 X).filter (fun d => Squarefree d ∧ d ∣ n + 6)) ×ˢ
            ((Ioc W X).filter (fun e => Squarefree e ∧ e ^ 2 ∣ n + 6)) =
            (Icc 1 X ×ˢ Ioc W X).filter (fun p =>
              Squarefree p.1 ∧ Squarefree p.2 ∧ p.1 ∣ n + 6 ∧ p.2 ^ 2 ∣ n + 6) := by
          ext ⟨d, e⟩
          simp only [mem_product, mem_filter]
          tauto
        rw [← hset, Finset.card_product, Nat.cast_mul]
      calc
        |Real.log (n : ℝ)| * |∑ e ∈ (Ioc W X).filter (fun e => e ^ 2 ∣ n + 6),
              (ArithmeticFunction.moebius e : ℝ)| *
            |∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ D),
              (ArithmeticFunction.moebius d : ℝ) * Real.log d|
          ≤ (Real.log (X : ℝ) * (((Ioc W X).filter (fun e => Squarefree e ∧ e ^ 2 ∣ n + 6)).card : ℝ)) *
              (Real.log (X : ℝ) * (((Icc 1 X).filter (fun d => Squarefree d ∧ d ∣ n + 6)).card : ℝ)) := by
            apply mul_le_mul
            · exact mul_le_mul hlogn he_le (abs_nonneg _) hlogX_nn
            · exact hd_le
            · exact abs_nonneg _
            · positivity
        _ = (Real.log (X : ℝ)) ^ 2 *
              ((((Icc 1 X).filter (fun d => Squarefree d ∧ d ∣ n + 6)).card : ℝ) *
               (((Ioc W X).filter (fun e => Squarefree e ∧ e ^ 2 ∣ n + 6)).card : ℝ)) := by ring
        _ = (Real.log (X : ℝ)) ^ 2 *
              (((Icc 1 X ×ˢ Ioc W X).filter (fun p =>
                Squarefree p.1 ∧ Squarefree p.2 ∧ p.1 ∣ n + 6 ∧ p.2 ^ 2 ∣ n + 6)).card : ℝ) := by
            rw [hcard_prod]
    · simp only [if_neg hp, zero_mul, abs_zero]
      positivity
  have hsum_card :
      (∑ n ∈ range (N + 1),
        (((Icc 1 X ×ˢ Ioc W X).filter (fun p =>
          Squarefree p.1 ∧ Squarefree p.2 ∧ p.1 ∣ n + 6 ∧ p.2 ^ 2 ∣ n + 6)).card : ℝ)) ≤
      (S.card : ℝ) := by
    have hnat : (∑ n ∈ range (N + 1),
        ((Icc 1 X ×ˢ Ioc W X).filter (fun p =>
          Squarefree p.1 ∧ Squarefree p.2 ∧ p.1 ∣ n + 6 ∧ p.2 ^ 2 ∣ n + 6)).card) ≤ S.card := by
      have hsub : (range (N + 1)).biUnion (fun n =>
          ((Icc 1 X ×ˢ Ioc W X).filter (fun p =>
            Squarefree p.1 ∧ Squarefree p.2 ∧ p.1 ∣ n + 6 ∧ p.2 ^ 2 ∣ n + 6)).image
            (fun p => (n + 6, p.1, p.2))) ⊆ S := by
        intro t ht
        simp only [mem_biUnion, mem_image, mem_filter, mem_range, mem_product, mem_Icc, mem_Ioc, S] at ht ⊢
        rcases ht with ⟨n, hn, ⟨d, e⟩, ⟨⟨hd, he⟩, hdsf, hesf, hdn, he2n⟩, rfl⟩
        exact ⟨⟨⟨by omega, by omega⟩, ⟨hd, he⟩⟩, hdsf, hesf, hdn, he2n⟩
      have hdisj : Set.PairwiseDisjoint (range (N + 1) : Set ℕ) (fun n =>
          ((Icc 1 X ×ˢ Ioc W X).filter (fun p =>
            Squarefree p.1 ∧ Squarefree p.2 ∧ p.1 ∣ n + 6 ∧ p.2 ^ 2 ∣ n + 6)).image
            (fun p => (n + 6, p.1, p.2))) := by
        intro n₁ _ n₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro t ht₁ ht₂
        simp only [mem_image] at ht₁ ht₂
        rcases ht₁ with ⟨p₁, _, rfl⟩
        rcases ht₂ with ⟨p₂, _, heq⟩
        simp only [Prod.mk.injEq] at heq
        omega
      calc
        ∑ n ∈ range (N + 1),
            ((Icc 1 X ×ˢ Ioc W X).filter (fun p =>
              Squarefree p.1 ∧ Squarefree p.2 ∧ p.1 ∣ n + 6 ∧ p.2 ^ 2 ∣ n + 6)).card
          = ∑ n ∈ range (N + 1),
              (((Icc 1 X ×ˢ Ioc W X).filter (fun p =>
                Squarefree p.1 ∧ Squarefree p.2 ∧ p.1 ∣ n + 6 ∧ p.2 ^ 2 ∣ n + 6)).image
                (fun p => (n + 6, p.1, p.2))).card := by
            apply Finset.sum_congr rfl
            intro n _
            symm
            apply Finset.card_image_of_injective
            intro p₁ p₂ h
            simp only [Prod.mk.injEq] at h
            exact Prod.ext h.2.1 h.2.2
        _ = ((range (N + 1)).biUnion (fun n =>
              ((Icc 1 X ×ˢ Ioc W X).filter (fun p =>
                Squarefree p.1 ∧ Squarefree p.2 ∧ p.1 ∣ n + 6 ∧ p.2 ^ 2 ∣ n + 6)).image
                (fun p => (n + 6, p.1, p.2)))).card := (Finset.card_biUnion hdisj).symm
        _ ≤ S.card := Finset.card_le_card hsub
    exact_mod_cast hnat
  calc
    |∑ n ∈ range (N + 1), (if n.Prime then Real.log n else 0) *
        (∑ e ∈ (Ioc W X).filter (fun e => e ^ 2 ∣ n + 6),
          (ArithmeticFunction.moebius e : ℝ)) *
        (-∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ D),
          (ArithmeticFunction.moebius d : ℝ) * Real.log d)|
      ≤ ∑ n ∈ range (N + 1), |(if n.Prime then Real.log n else 0) *
          (∑ e ∈ (Ioc W X).filter (fun e => e ^ 2 ∣ n + 6),
            (ArithmeticFunction.moebius e : ℝ)) *
          (-∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ D),
            (ArithmeticFunction.moebius d : ℝ) * Real.log d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ range (N + 1), (Real.log (X : ℝ)) ^ 2 *
          (((Icc 1 X ×ˢ Ioc W X).filter (fun p =>
            Squarefree p.1 ∧ Squarefree p.2 ∧ p.1 ∣ n + 6 ∧ p.2 ^ 2 ∣ n + 6)).card : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (Real.log (X : ℝ)) ^ 2 * ∑ n ∈ range (N + 1),
          (((Icc 1 X ×ˢ Ioc W X).filter (fun p =>
            Squarefree p.1 ∧ Squarefree p.2 ∧ p.1 ∣ n + 6 ∧ p.2 ^ 2 ∣ n + 6)).card : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (Real.log (X : ℝ)) ^ 2 * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_card (sq_nonneg _)

theorem OMA.solution : OMA.R_wp_are_there_infinitely_many_sexy_primes_R1_H1_R2.H1 := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_div : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
    have hinv : Tendsto (fun y : ℝ => y / Real.log y) atTop atTop := by
      refine ((tendsto_exp_mul_div_rpow_atTop 1 1 one_pos).comp
        Real.tendsto_log_atTop).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      dsimp
      rw [one_mul, Real.exp_log hy, Real.rpow_one]
    have hzero := tendsto_inv_atTop_zero.comp hinv
    refine hzero.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with y _
    simp [inv_div]
  have hupper_tendsto :
      Tendsto (fun N : ℕ => 576 * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)))
        atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (576 : ℝ))).mul (hlog_div.comp hlog)
  refine squeeze_zero_norm' ?_ hupper_tendsto
  filter_upwards [hlog.eventually_ge_atTop (3 : ℝ), eventually_ge_atTop (10 : ℕ)] with N hL3 hN10
  set L := Real.log (N : ℝ)
  set X := N + 6
  set W := ⌊L ^ 4⌋₊
  have hL_pos : 0 < L := by linarith
  have hL2 : (9 : ℝ) ≤ L ^ 2 := by nlinarith
  have hL4 : (81 : ℝ) ≤ L ^ 4 := by
    have : L ^ 4 = (L ^ 2) ^ 2 := by ring
    nlinarith
  have hW_ge2 : 2 ≤ W := Nat.le_floor (by linarith : (2 : ℝ) ≤ L ^ 4)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hW_half : L ^ 4 / 2 ≤ (W : ℝ) := by
    have hlt : L ^ 4 < (W : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hW_le : (W : ℝ) ≤ L ^ 4 := Nat.floor_le (by positivity)
  have hlogX_le : Real.log (X : ℝ) ≤ 2 * L := by
    have hX_le : (X : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : N + 6 ≤ N * N := by nlinarith
      exact_mod_cast (by simpa [sq] using this : X ≤ N ^ 2)
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (X : ℝ)) hX_le
    rw [Real.log_pow] at h1
    simpa [L] using h1
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have h1logX : 1 + Real.log (X : ℝ) ≤ 3 * L := by linarith
  have hlogW_le : Real.log (W : ℝ) ≤ 4 * Real.log L := by
    have h1 := Real.log_le_log hW_pos hW_le
    rwa [Real.log_pow] at h1
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have h2 : Real.exp 1 ≤ L := by
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h2
    rwa [Real.log_exp] at this
  have h4logW : 4 + 2 * Real.log (W : ℝ) ≤ 12 * Real.log L := by linarith
  have hXN_le : (X : ℝ) / (N : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hN_pos]
    have : N + 6 ≤ 2 * N := by omega
    exact_mod_cast this
  have habs1 := tail_abs_le_triples N (by omega)
  have habs2 := card_tail_triples_le (W := W) (X := X) (by omega) (by omega)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hN_pos]
  calc
    |∑ n ∈ range (N + 1), (if n.Prime then Real.log n else 0) *
        (∑ e ∈ (Ioc W X).filter (fun e => e ^ 2 ∣ n + 6),
          (ArithmeticFunction.moebius e : ℝ)) *
        (-∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ ⌊Real.sqrt N / L ^ 20⌋₊),
          (ArithmeticFunction.moebius d : ℝ) * Real.log d)| / (N : ℝ)
      ≤ ((Real.log (X : ℝ)) ^ 2 *
          ((X : ℝ) * (1 + Real.log (X : ℝ)) * (4 + 2 * Real.log (W : ℝ)) / (W : ℝ))) / (N : ℝ) := by
        apply div_le_div_of_nonneg_right _ hN_pos.le
        exact habs1.trans (mul_le_mul_of_nonneg_left habs2 (sq_nonneg _))
    _ = ((X : ℝ) / (N : ℝ)) * ((Real.log (X : ℝ)) ^ 2 * (1 + Real.log (X : ℝ))) *
          ((4 + 2 * Real.log (W : ℝ)) / (W : ℝ)) := by ring
    _ ≤ 2 * ((2 * L) ^ 2 * (3 * L)) * ((12 * Real.log L) / (L ^ 4 / 2)) := by
        have hpart1 : (Real.log (X : ℝ)) ^ 2 * (1 + Real.log (X : ℝ)) ≤ (2 * L) ^ 2 * (3 * L) :=
          mul_le_mul (by nlinarith) h1logX (by linarith) (by positivity)
        have hpart2 : (4 + 2 * Real.log (W : ℝ)) / (W : ℝ) ≤ (12 * Real.log L) / (L ^ 4 / 2) := by
          have hlogW_nn : 0 ≤ Real.log (W : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ W))
          exact div_le_div₀ (by linarith) h4logW (by positivity) hW_half
        have h12 : ((X : ℝ) / (N : ℝ)) * ((Real.log (X : ℝ)) ^ 2 * (1 + Real.log (X : ℝ))) ≤
            2 * ((2 * L) ^ 2 * (3 * L)) :=
          mul_le_mul hXN_le hpart1 (by positivity) (by norm_num)
        exact mul_le_mul h12 hpart2 (by
          have : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ W))
          positivity) (by positivity)
    _ = 576 * (Real.log L / L) := by
        field_simp [hL_pos.ne']
        ring
