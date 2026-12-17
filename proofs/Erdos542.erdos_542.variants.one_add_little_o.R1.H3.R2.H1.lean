import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H3_R2
import Mathlib.Analysis.Complex.ExponentialBounds

/-
# Proof of `Erdos542.erdos_542.variants.one_add_little_o.R1.H3.R2.H1`

Proves the `1 + o(1)` bound with explicit error `o n = if n < 2000 then n else 1 / (Nat.log 2 n + 1)`:
1. Small-cardinality regime (`A.card * (Nat.log 2 n + 1) ≤ n`):
   The multiple sets `M(a) = {k * a | 1 ≤ k ≤ n / a} ⊆ Icc 1 n` are pairwise disjoint for
   `a ∈ A` by `IsLcmFree n A`, so `∑ a ∈ A, n / a ≤ n`, hence
   `∑ a ∈ A, 1 / a ≤ 1 + A.card / n ≤ 1 + 1 / (Nat.log 2 n + 1)`.
2. Quarter-range regime (`∀ a ∈ A, n < 4 * a`, `n ≥ 2000`):
   Partition `A` into `A1 = A ∩ (n/2, n]`, `A2 = A ∩ (n/3, n/2]`, `A3e = even A ∩ (n/4, n/3]`,
   and `A3o = odd A ∩ (n/4, n/3]`. Then `A1`, `2 · (A2 ∪ A3e ∪ A3o)`, and `3 · A3o` are
   pairwise disjoint subsets of `Ioc (n/2) n`, yielding
   `∑_{A} 1/a ≤ ∑_{(n/2, n]} 1/x + (1/2) ∑_{(n/3, n/2]} 1/x + (1/2) ∑_{A3e} 1/a + (1/6) ∑_{A3o} 1/a`.
   By telescoping `1/k ≤ log k - log (k - 1)`, this is bounded by `(1/6) log 384 + O(1/n) < 1`
   for all `n ≥ 2000`.
-/

namespace OMA.P_Erdos542_erdos_542_variants_one_add_little_o_R1_H3_R2_H1

open Filter Finset
open scoped Topology
open OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H3_R2

private lemma sum_Ioc_inv_le_log {L R : ℕ} (hL : 1 ≤ L) (hLR : L ≤ R) :
    ∑ k ∈ Finset.Ioc L R, (1 : ℝ) / k ≤ Real.log ((R : ℝ) / L) := by
  induction R, hLR using Nat.le_induction with
  | base =>
    simp only [Finset.Ioc_self, Finset.sum_empty]
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    rw [div_self (ne_of_gt hLpos), Real.log_one]
  | succ k hk ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk1pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) / k) := by
      have hratio : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / k := by positivity
      have hlog := Real.one_sub_inv_le_log_of_pos hratio
      have heq : 1 - (((k + 1 : ℕ) : ℝ) / k)⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      linarith
    have hadd : Real.log ((k : ℝ) / L) + Real.log (((k + 1 : ℕ) : ℝ) / k) =
        Real.log (((k + 1 : ℕ) : ℝ) / L) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    linarith

private lemma sum_div_le_of_lcmFree {n : ℕ} {A : Finset ℕ} (hA : Erdos542.IsLcmFree n A) :
    ∑ a ∈ A, (n / a) ≤ n := by
  let M : ℕ → Finset ℕ := fun a => (Finset.Icc 1 (n / a)).image (fun k => k * a)
  have hsub : A.biUnion M ⊆ Finset.Icc 1 n := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨a, ha, hxM⟩
    simp only [M, Finset.mem_image, Finset.mem_Icc] at hxM ⊢
    rcases hxM with ⟨k, ⟨hk1, hkle⟩, rfl⟩
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hA.1 ha)).1
    exact ⟨by nlinarith, (Nat.mul_le_mul_right a hkle).trans (Nat.div_mul_le_self n a)⟩
  have hdisj : Set.PairwiseDisjoint (A : Set ℕ) M := by
    intro a ha b hb hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [M, Finset.mem_image, Finset.mem_Icc] at hxa hxb
    rcases hxa with ⟨ka, ⟨hka1, hka_le⟩, rfl⟩
    rcases hxb with ⟨kb, ⟨hkb1, _⟩, hxeq⟩
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hA.1 ha)).1
    have hpos : 0 < ka * a := by nlinarith
    have hle_n : ka * a ≤ n := (Nat.mul_le_mul_right a hka_le).trans (Nat.div_mul_le_self n a)
    have hdvd_a : a ∣ ka * a := dvd_mul_left a ka
    have hdvd_b : b ∣ ka * a := by rw [← hxeq]; exact dvd_mul_left b kb
    have hlcm_dvd : Nat.lcm a b ∣ ka * a := Nat.lcm_dvd hdvd_a hdvd_b
    have hlcm_le : Nat.lcm a b ≤ ka * a := Nat.le_of_dvd hpos hlcm_dvd
    have hlcm_gt : n < Nat.lcm a b := hA.2 ha hb hab
    omega
  have hcard_M : ∀ a ∈ A, (M a).card = n / a := by
    intro a ha
    have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp (hA.1 ha)).1; omega
    rw [Finset.card_image_of_injective _ (fun x y hxy => mul_right_cancel₀ ha0 hxy)]
    simp
  calc
    ∑ a ∈ A, (n / a) = ∑ a ∈ A, (M a).card := Finset.sum_congr rfl fun a ha => (hcard_M a ha).symm
    _ = (A.biUnion M).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
    _ = n := by simp

private lemma small_card_bound {n : ℕ} {A : Finset ℕ} (hn : 1 ≤ n)
    (hA : Erdos542.IsLcmFree n A) (hcard : A.card * (Nat.log 2 n + 1) ≤ n) :
    ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + 1 / ((Nat.log 2 n : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsum_div : ∑ a ∈ A, (n / a) ≤ n := sum_div_le_of_lcmFree hA
  have hterm : ∀ a ∈ A, (n : ℝ) / a ≤ ((n / a : ℕ) : ℝ) + 1 := by
    intro a ha
    have ha_pos : 0 < a := by have := (Finset.mem_Icc.mp (hA.1 ha)).1; omega
    have ha_rpos : (0 : ℝ) < a := by exact_mod_cast ha_pos
    rw [div_le_iff₀ ha_rpos]
    have hnat : n ≤ (n / a + 1) * a := by
      have := Nat.lt_div_mul_add ha_pos (a := n)
      linarith
    exact_mod_cast hnat
  have hmul : (n : ℝ) * ∑ a ∈ A, (1 : ℝ) / a ≤ (n : ℝ) + (A.card : ℝ) := by
    calc
      (n : ℝ) * ∑ a ∈ A, (1 : ℝ) / a = ∑ a ∈ A, (n : ℝ) / a := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ∑ a ∈ A, (((n / a : ℕ) : ℝ) + 1) := Finset.sum_le_sum hterm
      _ = ((∑ a ∈ A, (n / a) : ℕ) : ℝ) + (A.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_sum]
      _ ≤ (n : ℝ) + (A.card : ℝ) := by
        gcongr
  have h1 : ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + (A.card : ℝ) / n := by
    rw [le_iff_lt_or_eq]
    have hdiv := (le_div_iff₀' hn_pos).mpr hmul
    rw [add_div, div_self (ne_of_gt hn_pos)] at hdiv
    exact le_iff_lt_or_eq.mp hdiv
  have hlog_pos : (0 : ℝ) < (Nat.log 2 n : ℝ) + 1 := by positivity
  have h2 : (A.card : ℝ) / n ≤ 1 / ((Nat.log 2 n : ℝ) + 1) := by
    rw [div_le_div_iff₀ hn_pos hlog_pos, one_mul]
    exact_mod_cast hcard
  linarith

private lemma log_const_lt_one :
    Real.log (2001 / 1000 : ℝ) + (1 / 2) * Real.log (1502 / 1000 : ℝ) +
      (1 / 4) * Real.log (1339 / 1000 : ℝ) + (1 / 12) * Real.log (1345 / 1000 : ℝ) < 1 := by
  have he : (271828 / 100000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : ((271828 / 100000 : ℝ)) ^ 12 < Real.exp 12 := by
    calc
      ((271828 / 100000 : ℝ)) ^ 12 < (Real.exp 1) ^ 12 :=
        pow_lt_pow_left₀ he (by norm_num) (by decide)
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
  have hrat : (2001 / 1000 : ℝ) ^ 12 * (1502 / 1000 : ℝ) ^ 6 *
      (1339 / 1000 : ℝ) ^ 3 * (1345 / 1000 : ℝ) < ((271828 / 100000 : ℝ)) ^ 12 := by
    norm_num
  have hprod : (2001 / 1000 : ℝ) ^ 12 * (1502 / 1000 : ℝ) ^ 6 *
      (1339 / 1000 : ℝ) ^ 3 * (1345 / 1000 : ℝ) < Real.exp 12 := hrat.trans hpow
  have hlog := Real.log_lt_log (by positivity) hprod
  rw [Real.log_exp] at hlog
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma quarter_range_bound {n : ℕ} {A : Finset ℕ} (hn : 2000 ≤ n)
    (hA : Erdos542.IsLcmFree n A) (hq : ∀ a ∈ A, n < 4 * a) :
    ∑ a ∈ A, (1 : ℝ) / a ≤ 1 := by
  let A1 := A.filter (fun a => n < 2 * a)
  let A2 := A.filter (fun a => 2 * a ≤ n ∧ n < 3 * a)
  let A3e := A.filter (fun a => 3 * a ≤ n ∧ a % 2 = 0)
  let A3o := A.filter (fun a => 3 * a ≤ n ∧ a % 2 = 1)
  let Asmall := A.filter (fun a => 2 * a ≤ n)
  let B := Asmall.image (fun a => 2 * a)
  let C := A3o.image (fun a => 3 * a)
  have hA_le_n : ∀ a ∈ A, 1 ≤ a ∧ a ≤ n := fun a ha => Finset.mem_Icc.mp (hA.1 ha)
  -- Disjointness of A1, B, C inside Ioc (n / 2) n
  have hA1_sub : A1 ⊆ Finset.Ioc (n / 2) n := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have := hA_le_n a ha.1
    exact Finset.mem_Ioc.mpr ⟨by omega, this.2⟩
  have hB_sub : B ⊆ Finset.Ioc (n / 2) n := by
    intro x hx
    simp only [B, Asmall, Finset.mem_image, Finset.mem_filter] at hx
    rcases hx with ⟨a, ⟨ha, h2a⟩, rfl⟩
    have h4 := hq a ha
    exact Finset.mem_Ioc.mpr ⟨by omega, h2a⟩
  have hC_sub : C ⊆ Finset.Ioc (n / 2) n := by
    intro x hx
    simp only [C, A3o, Finset.mem_image, Finset.mem_filter] at hx
    rcases hx with ⟨a, ⟨ha, h3a, _⟩, rfl⟩
    have h4 := hq a ha
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hA1_B : Disjoint A1 B := by
    rw [Finset.disjoint_left]
    intro x hx1 hxB
    rw [Finset.mem_filter] at hx1
    simp only [B, Asmall, Finset.mem_image, Finset.mem_filter] at hxB
    rcases hxB with ⟨a, ⟨ha, h2a⟩, rfl⟩
    have ha1 := (hA_le_n a ha).1
    have hne : a ≠ 2 * a := by omega
    have hlcm : Nat.lcm a (2 * a) = 2 * a := Nat.lcm_eq_right (dvd_mul_left a 2)
    have hgt := hA.2 ha hx1.1 hne
    omega
  have hA1_C : Disjoint A1 C := by
    rw [Finset.disjoint_left]
    intro x hx1 hxC
    rw [Finset.mem_filter] at hx1
    simp only [C, A3o, Finset.mem_image, Finset.mem_filter] at hxC
    rcases hxC with ⟨a, ⟨ha, h3a, _⟩, rfl⟩
    have ha1 := (hA_le_n a ha).1
    have hne : a ≠ 3 * a := by omega
    have hlcm : Nat.lcm a (3 * a) = 3 * a := Nat.lcm_eq_right (dvd_mul_left a 3)
    have hgt := hA.2 ha hx1.1 hne
    omega
  have hB_C : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro x hxB hxC
    simp only [B, Asmall, Finset.mem_image, Finset.mem_filter] at hxB
    simp only [C, A3o, Finset.mem_image, Finset.mem_filter] at hxC
    rcases hxB with ⟨a, _, rfl⟩
    rcases hxC with ⟨b, ⟨_, _, hbodd⟩, hEq⟩
    omega
  have hunion_sub : A1 ∪ B ∪ C ⊆ Finset.Ioc (n / 2) n :=
    Finset.union_subset (Finset.union_subset hA1_sub hB_sub) hC_sub
  have hsum_union :
      ∑ x ∈ A1, (1 : ℝ) / x + ∑ x ∈ B, (1 : ℝ) / x + ∑ x ∈ C, (1 : ℝ) / x ≤
        ∑ x ∈ Finset.Ioc (n / 2) n, (1 : ℝ) / x := by
    have h1 : ∑ x ∈ A1 ∪ B ∪ C, (1 : ℝ) / x =
        ∑ x ∈ A1, (1 : ℝ) / x + ∑ x ∈ B, (1 : ℝ) / x + ∑ x ∈ C, (1 : ℝ) / x := by
      rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hA1_C, hB_C⟩),
        Finset.sum_union hA1_B]
    rw [← h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hunion_sub (fun _ _ _ => by positivity)
  have hsum_B : ∑ x ∈ B, (1 : ℝ) / x = (1 / 2) * ∑ a ∈ Asmall, (1 : ℝ) / a := by
    rw [Finset.sum_image (fun x _ y _ hxy => by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast; ring
  have hsum_C : ∑ x ∈ C, (1 : ℝ) / x = (1 / 3) * ∑ a ∈ A3o, (1 : ℝ) / a := by
    rw [Finset.sum_image (fun x _ y _ hxy => by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast; ring
  -- Partition A = A1 ⊔ Asmall and Asmall = A2 ⊔ A3e ⊔ A3o
  have hA_part : ∑ a ∈ A, (1 : ℝ) / a = ∑ a ∈ A1, (1 : ℝ) / a + ∑ a ∈ Asmall, (1 : ℝ) / a := by
    have heq : A = A1 ∪ Asmall := by
      ext a; simp only [A1, Asmall, Finset.mem_union, Finset.mem_filter]
      by_cases ha : a ∈ A <;> simp [ha]; omega
    have hdisj : Disjoint A1 Asmall := by
      rw [Finset.disjoint_left]; intro a ha1 ha2
      simp only [A1, Asmall, Finset.mem_filter] at ha1 ha2; omega
    conv_lhs => rw [heq]
    exact Finset.sum_union hdisj
  have hAsmall_part : ∑ a ∈ Asmall, (1 : ℝ) / a =
      ∑ a ∈ A2, (1 : ℝ) / a + ∑ a ∈ A3e, (1 : ℝ) / a + ∑ a ∈ A3o, (1 : ℝ) / a := by
    have heq : Asmall = A2 ∪ A3e ∪ A3o := by
      ext a; simp only [Asmall, A2, A3e, A3o, Finset.mem_union, Finset.mem_filter]
      by_cases ha : a ∈ A <;> simp [ha]; omega
    have hd1 : Disjoint A2 A3e := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [A2, A3e, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (A2 ∪ A3e) A3o := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [A2, A3e, A3o, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    conv_lhs => rw [heq]
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
  have hcomb : ∑ a ∈ A, (1 : ℝ) / a ≤
      ∑ x ∈ Finset.Ioc (n / 2) n, (1 : ℝ) / x +
      (1 / 2) * ∑ a ∈ A2, (1 : ℝ) / a +
      (1 / 2) * ∑ a ∈ A3e, (1 : ℝ) / a +
      (1 / 6) * ∑ a ∈ A3o, (1 : ℝ) / a := by
    linarith [hsum_union, hsum_B, hsum_C, hA_part, hAsmall_part]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 2)
  have hn3_pos : (0 : ℝ) < ((n / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 3)
  have hn6_pos : (0 : ℝ) < ((n / 6 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 6)
  have hn8_pos : (0 : ℝ) < ((n / 8 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 8)
  have hn8m_pos : (0 : ℝ) < ((n / 8 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 8 - 1)
  -- Bound each of the four sums using sum_Ioc_inv_le_log
  have hI1 : ∑ x ∈ Finset.Ioc (n / 2) n, (1 : ℝ) / x ≤ Real.log (2001 / 1000 : ℝ) := by
    refine (sum_Ioc_inv_le_log (by omega) (Nat.div_le_self n 2)).trans ?_
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hn2_pos (by norm_num)]
    have : n * 1000 ≤ 2001 * (n / 2) := by omega
    exact_mod_cast this
  have hI2 : ∑ a ∈ A2, (1 : ℝ) / a ≤ Real.log (1502 / 1000 : ℝ) := by
    have hsub2 : A2 ⊆ Finset.Ioc (n / 3) (n / 2) := by
      intro a ha
      simp only [A2, Finset.mem_filter] at ha
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)).trans ?_
    refine (sum_Ioc_inv_le_log (by omega) (by omega)).trans ?_
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hn3_pos (by norm_num)]
    have : (n / 2) * 1000 ≤ 1502 * (n / 3) := by omega
    exact_mod_cast this
  have hI3e : ∑ a ∈ A3e, (1 : ℝ) / a ≤ (1 / 2) * Real.log (1339 / 1000 : ℝ) := by
    have hle : ∑ a ∈ A3e, (1 : ℝ) / a ≤
        (1 / 2) * ∑ m ∈ A3e.image (fun a : ℕ => a / 2), (1 : ℝ) / (m : ℝ) := by
      rw [Finset.sum_image, Finset.mul_sum]
      · refine Finset.sum_le_sum fun a ha => ?_
        simp only [A3e, Finset.mem_filter] at ha
        have ha_eq : (a : ℝ) = 2 * ((a / 2 : ℕ) : ℝ) := by
          have : a = 2 * (a / 2) := by omega
          exact_mod_cast this
        rw [ha_eq]; ring_nf; exact le_rfl
      · intro x hx y hy hxy
        dsimp only at hxy
        simp only [A3e, Finset.mem_coe, Finset.mem_filter] at hx hy
        omega
    have hsube : A3e.image (fun a : ℕ => a / 2) ⊆ Finset.Ioc (n / 8) (n / 6) := by
      intro m hm
      simp only [A3e, Finset.mem_image, Finset.mem_filter] at hm
      rcases hm with ⟨a, ⟨ha, h3a, haev⟩, rfl⟩
      have h4 := hq a ha
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    refine hle.trans ?_
    gcongr
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsube (fun _ _ _ => by positivity)).trans ?_
    refine (sum_Ioc_inv_le_log (by omega) (by omega)).trans ?_
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hn8_pos (by norm_num)]
    have : (n / 6) * 1000 ≤ 1339 * (n / 8) := by omega
    exact_mod_cast this
  have hI3o : ∑ a ∈ A3o, (1 : ℝ) / a ≤ (1 / 2) * Real.log (1345 / 1000 : ℝ) := by
    have hle : ∑ a ∈ A3o, (1 : ℝ) / a ≤
        (1 / 2) * ∑ m ∈ A3o.image (fun a : ℕ => a / 2), (1 : ℝ) / (m : ℝ) := by
      rw [Finset.sum_image, Finset.mul_sum]
      · refine Finset.sum_le_sum fun a ha => ?_
        simp only [A3o, Finset.mem_filter] at ha
        have h4 := hq a ha.1
        have hm_pos : (0 : ℝ) < ((a / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a / 2)
        have ha_ge : 2 * ((a / 2 : ℕ) : ℝ) ≤ (a : ℝ) := by
          exact_mod_cast (by omega : 2 * (a / 2) ≤ a)
        calc
          (1 : ℝ) / a ≤ 1 / (2 * ((a / 2 : ℕ) : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) ha_ge
          _ = 1 / 2 * (1 / ((a / 2 : ℕ) : ℝ)) := by ring
      · intro x hx y hy hxy
        dsimp only at hxy
        simp only [A3o, Finset.mem_coe, Finset.mem_filter] at hx hy
        omega
    have hsubo : A3o.image (fun a : ℕ => a / 2) ⊆ Finset.Ioc (n / 8 - 1) (n / 6) := by
      intro m hm
      simp only [A3o, Finset.mem_image, Finset.mem_filter] at hm
      rcases hm with ⟨a, ⟨ha, h3a, haod⟩, rfl⟩
      have h4 := hq a ha
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    refine hle.trans ?_
    gcongr
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsubo (fun _ _ _ => by positivity)).trans ?_
    refine (sum_Ioc_inv_le_log (by omega) (by omega)).trans ?_
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ hn8m_pos (by norm_num)]
    have : (n / 6) * 1000 ≤ 1345 * (n / 8 - 1) := by omega
    exact_mod_cast this
  linarith [log_const_lt_one]

private lemma tendsto_err :
    Tendsto (fun n : ℕ => if n < 2000 then (n : ℝ) else 1 / ((Nat.log 2 n : ℝ) + 1))
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => (Nat.log 2 n : ℝ) + 1) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨K, hK⟩ := exists_nat_gt b
    refine ⟨2 ^ K, fun n hn => ?_⟩
    have h1 : K ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
    have h2 : (K : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast h1
    linarith
  have hinv : Tendsto (fun n : ℕ => 1 / ((Nat.log 2 n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hlog
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 2000] with n hn
  rw [if_neg (by omega)]

private lemma main_aux :
    OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H3_R2.H1 := by
  refine ⟨fun n => if n < 2000 then (n : ℝ) else 1 / ((Nat.log 2 n : ℝ) + 1), tendsto_err, ?_⟩
  intro n A hA _ hcase
  dsimp only
  by_cases hn : n < 2000
  · rw [if_pos hn]
    have hle : ∑ a ∈ A, (1 : ℝ) / a ≤ (n : ℝ) := by
      calc
        ∑ a ∈ A, (1 : ℝ) / a ≤ ∑ _a ∈ A, (1 : ℝ) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (Finset.mem_Icc.mp (hA.1 ha)).1
          exact div_le_one_of_le₀ ha1 (by positivity)
        _ = (A.card : ℝ) := by simp
        _ ≤ ((Finset.Icc 1 n).card : ℝ) := by exact_mod_cast Finset.card_le_card hA.1
        _ = (n : ℝ) := by simp
    linarith
  · rw [if_neg hn]
    have hn2000 : 2000 ≤ n := by omega
    rcases hcase with hq | hcard
    · have hq1 := quarter_range_bound hn2000 hA hq
      have hpos : (0 : ℝ) ≤ 1 / ((Nat.log 2 n : ℝ) + 1) := by positivity
      linarith
    · exact small_card_bound (by omega) hA hcard

end OMA.P_Erdos542_erdos_542_variants_one_add_little_o_R1_H3_R2_H1

theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H3_R2.H1 :=
  OMA.P_Erdos542_erdos_542_variants_one_add_little_o_R1_H3_R2_H1.main_aux
