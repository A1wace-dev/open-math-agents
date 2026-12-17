import OMAReductions.R_Erdos13_erdos_13_variants_general_R1_H1_R2
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-
# Proof of `Erdos13.erdos_13.variants.general.R1.H1.R2.H1`

Proves `H1` with `K = 0` for all `r ≥ 2` across all four additive-combinatorial regimes:
1. Erdős 1935 odd-part pigeonhole: every element of `A ⊆ Icc 1 N` has its odd part
   `x / 2^(v_2(x))` among the `(N + 1) / 2` odd numbers in `Icc 1 N`, so `|A| > (N + 1) / 2`
   forces `a < x` in `A` with `a ∣ x`, hence `a ∣ r * x`.
2. Direct `r`-multiple divisibility: constant map `b := fun _ => x` has sum `r * x`.
3. Coprime complementary residue pigeonhole: for `a ∈ A` with `Nat.Coprime a (r - 1)` and
   `2 * |R| > a`, the bijection `u ↦ -(r - 1) * u` in `ZMod a` forces `R ∩ (-(r - 1) • R) ≠ ∅`,
   giving `x, y ∈ A.filter (a < ·)` with `a ∣ (r - 1) * x + y`.
4. Iterated Cauchy-Davenport in `ZMod p`: for prime `p ∈ A`, the `r`-fold sumset of
   `R = (A.filter (p < ·)).image ((· : ℕ) : ZMod p)` satisfies
   `|r • R| ≥ min p (r * |R| - r + 1)`, so `p + r - 1 ≤ r * |R|` yields `0 ∈ r • R`.
-/

namespace OMA.P_Erdos13_erdos_13_variants_general_R1_H1_R2_H1

open Finset
open scoped Pointwise
open OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R2

private lemma witness_of_r_dvd {r : ℕ} {A : Finset ℕ} {a x : ℕ}
    (ha : a ∈ A) (hx : x ∈ A) (hlt : a < x) (hdvd : a ∣ r * x) :
    ∃ a' ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a' < b i) ∧ a' ∣ ∑ i, b i := by
  refine ⟨a, ha, fun _ => x, fun _ => ⟨hx, hlt⟩, ?_⟩
  simpa [Finset.sum_const, smul_eq_mul] using hdvd

private lemma oddPart_pigeonhole {N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Icc 1 N) (hcard : (N + 1) / 2 < A.card) :
    ∃ a ∈ A, ∃ x ∈ A, a < x ∧ a ∣ x := by
  let oddPart : ℕ → ℕ := fun x => x / 2 ^ (x.factorization 2)
  let odds : Finset ℕ := (Finset.range ((N + 1) / 2)).image (fun k => 2 * k + 1)
  have hmaps : ∀ x ∈ A, oddPart x ∈ odds := by
    intro x hx
    have hxI := Finset.mem_Icc.mp (hsub hx)
    have hx0 : x ≠ 0 := by omega
    have hdvd2 : 2 ^ (x.factorization 2) ∣ x := Nat.ordProj_dvd x 2
    have hmul : 2 ^ (x.factorization 2) * oddPart x = x := Nat.mul_div_cancel' hdvd2
    have hnot2 : ¬ 2 ∣ oddPart x := Nat.not_dvd_ordCompl Nat.prime_two hx0
    have hodd : oddPart x % 2 = 1 := by omega
    have hle : oddPart x ≤ N := by
      have : oddPart x ≤ x := Nat.div_le_self x _
      omega
    refine Finset.mem_image.mpr ⟨oddPart x / 2, Finset.mem_range.mpr (by omega), by omega⟩
  have hcard_lt : odds.card < A.card :=
    lt_of_le_of_lt (Finset.card_image_le.trans (by simp)) hcard
  obtain ⟨x, hx, y, hy, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
  have hmulx : 2 ^ (x.factorization 2) * oddPart x = x :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd x 2)
  have hmuly : 2 ^ (y.factorization 2) * oddPart y = y :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd y 2)
  have hpow_le : ∀ {u v : ℕ},
      u.factorization 2 ≤ v.factorization 2 → oddPart u = oddPart v → u ∣ v := by
    intro u v hle_e huv
    have h1 : 2 ^ (u.factorization 2) * oddPart u = u := Nat.mul_div_cancel' (Nat.ordProj_dvd u 2)
    have h2 : 2 ^ (v.factorization 2) * oddPart v = v := Nat.mul_div_cancel' (Nat.ordProj_dvd v 2)
    have h3 : 2 ^ (u.factorization 2) ∣ 2 ^ (v.factorization 2) := pow_dvd_pow 2 hle_e
    rw [← h1, ← h2, huv]
    exact mul_dvd_mul_right h3 _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have he_le : x.factorization 2 ≤ y.factorization 2 := by
      by_contra h
      have hgt_e : y.factorization 2 < x.factorization 2 := by omega
      have hpow_gt : 2 ^ (y.factorization 2) < 2 ^ (x.factorization 2) :=
        Nat.pow_lt_pow_right (by decide) hgt_e
      have hpos_o : 0 < oddPart x := by
        have := (Finset.mem_Icc.mp (hsub hx)).1
        by_contra h0; have : oddPart x = 0 := by omega
        rw [this, mul_zero] at hmulx; omega
      have : y < x := by rw [← hmulx, ← hmuly, ← heq]; exact Nat.mul_lt_mul_of_pos_right hpow_gt hpos_o
      omega
    exact ⟨x, hx, y, hy, hlt, hpow_le he_le heq⟩
  · have he_le : y.factorization 2 ≤ x.factorization 2 := by
      by_contra h
      have hgt_e : x.factorization 2 < y.factorization 2 := by omega
      have hpow_gt : 2 ^ (x.factorization 2) < 2 ^ (y.factorization 2) :=
        Nat.pow_lt_pow_right (by decide) hgt_e
      have hpos_o : 0 < oddPart y := by
        have := (Finset.mem_Icc.mp (hsub hy)).1
        by_contra h0; have : oddPart y = 0 := by omega
        rw [this, mul_zero] at hmuly; omega
      have : x < y := by rw [← hmulx, ← hmuly, heq]; exact Nat.mul_lt_mul_of_pos_right hpow_gt hpos_o
      omega
    exact ⟨y, hy, x, hx, hgt, hpow_le he_le heq.symm⟩

private lemma card_image_zmod_eq_mod {a : ℕ} (ha : 0 < a) (S : Finset ℕ) :
    (S.image (fun x : ℕ => (x : ZMod a))).card = (S.image (· % a)).card := by
  have : NeZero a := ⟨by omega⟩
  apply Finset.card_bij (fun z _ => z.val)
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact Finset.mem_image.mpr ⟨x, hx, (ZMod.val_natCast a x).symm⟩
  · intro z1 _ z2 _ h
    exact ZMod.val_injective a h
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
    exact ⟨(x : ZMod a), Finset.mem_image.mpr ⟨x, hx, rfl⟩, ZMod.val_natCast a x⟩

private lemma coprime_complementary_witness {r : ℕ} (hr : 2 ≤ r) {A : Finset ℕ} {a : ℕ}
    (ha_pos : 0 < a) (ha : a ∈ A) (hcop : Nat.Coprime a (r - 1))
    (hcard : a < 2 * ((A.filter (a < ·)).image (· % a)).card) :
    ∃ a' ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a' < b i) ∧ a' ∣ ∑ i, b i := by
  have : NeZero a := ⟨by omega⟩
  set S := A.filter (a < ·)
  set R : Finset (ZMod a) := S.image (fun x : ℕ => (x : ZMod a))
  have hR_card : a < 2 * R.card := by
    rw [card_image_zmod_eq_mod ha_pos S]; exact hcard
  let c : ZMod a := ((r - 1 : ℕ) : ZMod a)
  have hc_unit : IsUnit c := (ZMod.isUnit_iff_coprime (r - 1) a).mpr hcop.symm
  let f : ZMod a → ZMod a := fun u => -(c * u)
  have hf_inj : Function.Injective f := by
    intro u v huv
    have h1 : c * u = c * v := neg_inj.mp huv
    exact hc_unit.mul_left_cancel h1
  have hRf_card : (R.image f).card = R.card := Finset.card_image_of_injective R hf_inj
  have hnot_disj : ¬ Disjoint R (R.image f) := by
    intro hdisj
    have hle : (R ∪ R.image f).card ≤ Fintype.card (ZMod a) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hRf_card, ZMod.card] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨z, hzR, hzRf⟩
  rcases Finset.mem_image.mp hzR with ⟨y, hyS, hyz⟩
  rcases Finset.mem_image.mp hzRf with ⟨u, huR, huz⟩
  rcases Finset.mem_image.mp huR with ⟨x, hxS, hxu⟩
  have hsum_zero : (((r - 1) * x + y : ℕ) : ZMod a) = 0 := by
    push_cast
    change c * (x : ZMod a) + (y : ZMod a) = 0
    rw [hxu, hyz, ← huz]
    simp [f]
  have hdvd : a ∣ (r - 1) * x + y := (ZMod.natCast_eq_zero_iff _ _).mp hsum_zero
  have hxA : x ∈ A ∧ a < x := Finset.mem_filter.mp hxS
  have hyA : y ∈ A ∧ a < y := Finset.mem_filter.mp hyS
  let b : Fin r → ℕ := fun i => if i.1 = 0 then y else x
  refine ⟨a, ha, b, fun i => by dsimp [b]; split_ifs <;> assumption, ?_⟩
  have hsum_b : ∑ i : Fin r, b i = (r - 1) * x + y := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', rfl⟩
    rw [Fin.sum_univ_succ]
    have h0 : b 0 = y := rfl
    have hrest : ∀ i : Fin r', b i.succ = x := fun i => by simp [b]
    simp [h0, hrest, Finset.sum_const, smul_eq_mul]
    omega
  rw [hsum_b]
  exact hdvd

private def sumSet {p : ℕ} (R : Finset (ZMod p)) : ℕ → Finset (ZMod p)
  | 0 => {0}
  | k + 1 => sumSet R k + R

private lemma mem_sumSet_iff {p : ℕ} (R : Finset (ZMod p)) :
    ∀ (k : ℕ) (z : ZMod p),
      z ∈ sumSet R k ↔ ∃ f : Fin k → ZMod p, (∀ i, f i ∈ R) ∧ ∑ i, f i = z
  | 0, z => by
    simp only [sumSet, Finset.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty]
    constructor
    · rintro rfl; exact ⟨Fin.elim0, fun i => Fin.elim0 i, rfl⟩
    · rintro ⟨_, _, h⟩; exact h.symm
  | k + 1, z => by
    simp only [sumSet, Finset.mem_add]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      obtain ⟨f, hfR, hfu⟩ := (mem_sumSet_iff R k u).mp hu
      refine ⟨Fin.snoc f v, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using hv
        · simpa using hfR j
      · rw [Fin.sum_univ_castSucc]
        simp [hfu]
    · rintro ⟨f, hfR, rfl⟩
      refine ⟨∑ i : Fin k, f i.castSucc, ?_, f (Fin.last k), hfR (Fin.last k), ?_⟩
      · exact (mem_sumSet_iff R k _).mpr ⟨fun i => f i.castSucc, fun i => hfR i.castSucc, rfl⟩
      · exact (Fin.sum_univ_castSucc f).symm

private lemma card_sumSet_ge {p : ℕ} [Fact p.Prime] (R : Finset (ZMod p)) (hR : R.Nonempty) :
    ∀ k : ℕ, 1 ≤ k → min p (k * R.card - k + 1) ≤ (sumSet R k).card
  | 0, hk => by omega
  | 1, _ => by
    have heq : sumSet R 1 = R := by
      ext z; simp [sumSet, Finset.mem_add]
    rw [heq]
    have hRpos : 1 ≤ R.card := Finset.Nonempty.card_pos hR
    have : 1 * R.card - 1 + 1 = R.card := by omega
    rw [this]
    exact min_le_right p R.card
  | k + 2, _ => by
    have ih := card_sumSet_ge R hR (k + 1) (by omega)
    have hRpos : 1 ≤ R.card := Finset.Nonempty.card_pos hR
    have hp_pos : 1 ≤ p := Nat.Prime.one_le Fact.out
    have hne : (sumSet R (k + 1)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, Finset.card_empty] at ih
      have : 1 ≤ min p ((k + 1) * R.card - (k + 1) + 1) := by
        apply le_min hp_pos
        have : k + 1 ≤ (k + 1) * R.card := Nat.le_mul_of_pos_right _ hRpos
        omega
      omega
    have hcd := ZMod.cauchy_davenport (Fact.out : p.Prime) hne hR
    change min p ((k + 2) * R.card - (k + 2) + 1) ≤ (sumSet R (k + 1) + R).card
    refine le_trans ?_ hcd
    have h1 : k + 1 ≤ (k + 1) * R.card := Nat.le_mul_of_pos_right _ hRpos
    have h2 : k + 2 ≤ (k + 2) * R.card := Nat.le_mul_of_pos_right _ hRpos
    have h3 : (k + 2) * R.card = (k + 1) * R.card + R.card := by ring
    rcases le_total p ((k + 1) * R.card - (k + 1) + 1) with hle | hge
    · rw [min_eq_left hle] at ih
      apply le_min (min_le_left _ _)
      have : p ≤ (sumSet R (k + 1)).card + R.card - 1 := by omega
      exact (min_le_left _ _).trans this
    · rw [min_eq_right hge] at ih
      apply le_min (min_le_left _ _)
      have : (k + 2) * R.card - (k + 2) + 1 ≤ (sumSet R (k + 1)).card + R.card - 1 := by omega
      exact (min_le_right _ _).trans this

private lemma prime_cauchy_davenport_witness {r : ℕ} (hr : 2 ≤ r) {A : Finset ℕ} {p : ℕ}
    (hp : p ∈ A) (hprime : p.Prime)
    (hcard : p + r - 1 ≤ r * ((A.filter (p < ·)).image (· % p)).card) :
    ∃ a' ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a' < b i) ∧ a' ∣ ∑ i, b i := by
  have : Fact p.Prime := ⟨hprime⟩
  set S := A.filter (p < ·)
  set R : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
  have hR_card : p + r - 1 ≤ r * R.card := by
    rw [card_image_zmod_eq_mod hprime.pos S]; exact hcard
  have hR_ne : R.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0; rw [h0, Finset.card_empty, mul_zero] at hR_card
    have := hprime.two_le; omega
  have hsum_card : p ≤ (sumSet R r).card := by
    have h1 := card_sumSet_ge R hR_ne r (by omega)
    have h2 : p ≤ r * R.card - r + 1 := by omega
    rwa [min_eq_left h2] at h1
  have huniv : sumSet R r = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle : (sumSet R r).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [ZMod.card] at hle ⊢
    omega
  have h0_mem : (0 : ZMod p) ∈ sumSet R r := by rw [huniv]; exact Finset.mem_univ 0
  obtain ⟨f, hfR, hfsum⟩ := (mem_sumSet_iff R r 0).mp h0_mem
  have hlift : ∀ i : Fin r, ∃ x ∈ S, (x : ZMod p) = f i := fun i => Finset.mem_image.mp (hfR i)
  choose b hbS hbf using hlift
  refine ⟨p, hp, b, fun i => Finset.mem_filter.mp (hbS i), ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  simp only [hbf]
  exact hfsum

private lemma main_aux : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R2.H1 := by
  intro r hr
  refine ⟨0, fun m A hsub _ _ _ hcases => ?_⟩
  rcases hcases with hdense | ⟨a, ha, x, hx, hlt, hdvd⟩ | ⟨a, ha, hcop, hcard⟩ | ⟨p, hp, hprime, hcard⟩
  · obtain ⟨a, ha, x, hx, hlt, hdvd⟩ := oddPart_pigeonhole hsub hdense
    exact witness_of_r_dvd ha hx hlt (dvd_mul_of_dvd_right hdvd r)
  · exact witness_of_r_dvd ha hx hlt hdvd
  · have ha_pos : 0 < a := (Finset.mem_Icc.mp (hsub ha)).1
    exact coprime_complementary_witness hr ha_pos ha hcop hcard
  · exact prime_cauchy_davenport_witness hr hp hprime hcard

end OMA.P_Erdos13_erdos_13_variants_general_R1_H1_R2_H1

theorem OMA.solution : OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R2.H1 :=
  OMA.P_Erdos13_erdos_13_variants_general_R1_H1_R2_H1.main_aux
