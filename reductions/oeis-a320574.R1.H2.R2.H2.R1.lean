import OMAReductions.R_oeis_a320574_R1_H2_R2

/-!
# Permutation-Elimination Unique-Leg Bridge for `oeis-a320574.R1.H2.R2.H2`

Eliminates `σ : Equiv.Perm (Fin n)`, `Fin.revPerm`, `Equiv.swap`, and `colors` from
`oeis-a320574.R1.H2.R2.H2` by proving the two-sided unique-leg lower bound for swaps at row `0`:

For any `n ≥ 201`, any centrally symmetric `σ` (`Fin.revPerm * σ * Fin.revPerm = σ`), and any
family `legs : ℕ → Finset ℕ` of uniquely representable sums of two squares (`g^2 + b^2`,
`n / 2 < g < n`, `1 ≤ b < g`):
1. Taking `x = 0` and `s = { y : Fin n | y ≠ 0 ∧ y ≠ x.rev ∧ y ≠ y.rev }` gives legal swaps with
   `s.card ≤ n - 2` and `(Finset.univ \ s).card ≤ 3`.
2. Central symmetry pairs `(i, i + g)` with `(n - 1 - g - i, n - 1 - i)` (and similarly for `σ⁻¹`),
   so at most `n - g + 1` unique legs `b ∈ legs g` can already appear in `colors σ`.
3. Counting fresh legal partners `y ∈ s` via both the one-sided bound (`b ≤ (n - 1) / 2`) and the
   two-sided bound (`b ≤ σ(g)` and `b ≤ n - 1 - σ(g)`) yields a pure number-theoretic budget
   condition independent of `σ`.

Splits the resulting pure two-square unique-leg budget condition into:
* `H1`: `201 ≤ n ≤ 212`;
* `H2`: `213 ≤ n`.
-/

namespace OMA.R_oeis_a320574_R1_H2_R2_H2_R1

open Finset

private def finDist {n : ℕ} (a b : Fin n) : ℕ :=
  Int.natAbs ((a : ℤ) - (b : ℤ))

private lemma finDist_sq {n : ℕ} (a b : Fin n) :
    ((finDist a b : ℤ)) ^ 2 = ((a : ℤ) - (b : ℤ)) ^ 2 := by
  dsimp only [finDist]
  exact Int.natAbs_sq _

private lemma finDist_rev {n : ℕ} (a b : Fin n) :
    finDist a.rev b.rev = finDist a b := by
  dsimp only [finDist]
  have ha : (a.rev : ℤ) = (n : ℤ) - 1 - (a : ℤ) := by
    simp only [Fin.val_rev]; omega
  have hb : (b.rev : ℤ) = (n : ℤ) - 1 - (b : ℤ) := by
    simp only [Fin.val_rev]; omega
  rw [ha, hb]
  have hsub : (n : ℤ) - 1 - (a : ℤ) - ((n : ℤ) - 1 - (b : ℤ)) = -((a : ℤ) - (b : ℤ)) := by ring
  rw [hsub, Int.natAbs_neg]

private lemma finDist_comm {n : ℕ} (a b : Fin n) : finDist a b = finDist b a := by
  dsimp only [finDist]
  rw [← Int.natAbs_neg, neg_sub]

private lemma finDist_pos_of_ne {n : ℕ} {a b : Fin n} (h : a ≠ b) : 1 ≤ finDist a b := by
  dsimp only [finDist]
  have : (a : ℤ) ≠ (b : ℤ) := fun heq => h (Fin.ext (by omega))
  omega

private lemma finDist_lt {n : ℕ} (a b : Fin n) : finDist a b < n := by
  dsimp only [finDist]
  have := a.isLt; have := b.isLt; omega

private lemma perm_comm_rev {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : Fin.revPerm * σ * Fin.revPerm = σ) (i : Fin n) :
    σ i.rev = (σ i).rev := by
  have h := DFunLike.congr_fun hσ i.rev
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev] at h
  exact h.symm

private lemma perm_apply_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

private lemma perm_inv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

private lemma perm_inv_comm_rev {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : Fin.revPerm * σ * Fin.revPerm = σ) :
    Fin.revPerm * σ⁻¹ * Fin.revPerm = σ⁻¹ := by
  refine Equiv.ext fun i => ?_
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
  apply σ.injective
  rw [perm_comm_rev hσ, perm_apply_inv, perm_apply_inv, Fin.rev_rev]

private lemma horiz_image_card_le {n g : ℕ} (hg : g < n)
    {σ : Equiv.Perm (Fin n)} (hσ : Fin.revPerm * σ * Fin.revPerm = σ) :
    ((Finset.range (n - g)).image (fun i =>
      if h : i + g < n then finDist (σ ⟨i, by omega⟩) (σ ⟨i + g, h⟩) else 0)).card ≤
      (n - g + 1) / 2 := by
  let f : ℕ → ℕ := fun i =>
    if h : i + g < n then finDist (σ ⟨i, by omega⟩) (σ ⟨i + g, h⟩) else 0
  have hsub : (Finset.range (n - g)).image f ⊆ (Finset.range ((n - g + 1) / 2)).image f := by
    intro d hd
    rw [Finset.mem_image] at hd ⊢
    rcases hd with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    by_cases hle : i < (n - g + 1) / 2
    · exact ⟨i, Finset.mem_range.mpr hle, rfl⟩
    · let j := n - 1 - g - i
      have hj : j < (n - g + 1) / 2 := by omega
      refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
      dsimp only [f]
      rw [dif_pos (by omega), dif_pos (by omega)]
      have h1 : (⟨j, by omega⟩ : Fin n) = (⟨i + g, by omega⟩ : Fin n).rev := by
        apply Fin.ext; simp only [Fin.val_rev]; omega
      have h2 : (⟨j + g, by omega⟩ : Fin n) = (⟨i, by omega⟩ : Fin n).rev := by
        apply Fin.ext; simp only [Fin.val_rev]; omega
      rw [h1, h2, perm_comm_rev hσ, perm_comm_rev hσ, finDist_rev, finDist_comm]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private def permColors {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset ℤ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ) - p.2) ^ 2 + ((π p.1 : ℤ) - π p.2) ^ 2)

private lemma old_colors_card_le {n g : ℕ} (hg_lt : g < n)
    {σ : Equiv.Perm (Fin n)} (hσ : Fin.revPerm * σ * Fin.revPerm = σ)
    (L : Finset ℕ)
    (huniq : ∀ b ∈ L, 1 ≤ b ∧ b < g ∧
      ∀ u v : ℕ, 1 ≤ u → u ≤ v → v < n → u ^ 2 + v ^ 2 = g ^ 2 + b ^ 2 → u = b ∧ v = g) :
    (L.filter (fun b : ℕ => ((g : ℤ) ^ 2 + (b : ℤ) ^ 2) ∈ permColors σ)).card ≤ n - g + 1 := by
  let H := (Finset.range (n - g)).image (fun i =>
    if h : i + g < n then finDist (σ ⟨i, by omega⟩) (σ ⟨i + g, h⟩) else 0)
  let V := (Finset.range (n - g)).image (fun k =>
    if h : k + g < n then finDist (σ⁻¹ ⟨k, by omega⟩) (σ⁻¹ ⟨k + g, h⟩) else 0)
  have hsub : L.filter (fun b : ℕ => ((g : ℤ) ^ 2 + (b : ℤ) ^ 2) ∈ permColors σ) ⊆ H ∪ V := by
    intro b hb
    simp only [Finset.mem_filter] at hb
    obtain ⟨hb_legs, hcol⟩ := hb
    obtain ⟨hb1, hbg, huniq_gb⟩ := huniq b hb_legs
    simp only [permColors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hcol
    rcases hcol with ⟨⟨p1, p2⟩, hp_lt, hp_eq⟩
    let dx := finDist p1 p2
    let dy := finDist (σ p1) (σ p2)
    have hdx1 : 1 ≤ dx := finDist_pos_of_ne (ne_of_lt hp_lt)
    have hdy1 : 1 ≤ dy := finDist_pos_of_ne (fun h => ne_of_lt hp_lt (σ.injective h))
    have hdx_lt : dx < n := finDist_lt p1 p2
    have hdy_lt : dy < n := finDist_lt (σ p1) (σ p2)
    have hsqZ : (dx : ℤ) ^ 2 + (dy : ℤ) ^ 2 = (g : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
      rw [finDist_sq, finDist_sq]; exact hp_eq
    have hsqN : dx ^ 2 + dy ^ 2 = g ^ 2 + b ^ 2 := by exact_mod_cast hsqZ
    by_cases hle : dx ≤ dy
    · obtain ⟨hdx_b, hdy_g⟩ := huniq_gb dx dy hdx1 hle hdy_lt hsqN
      apply Finset.mem_union_right
      simp only [V, Finset.mem_image, Finset.mem_range]
      let k := min (σ p1).1 (σ p2).1
      have hk_lt : k < n - g := by
        dsimp only [k, dy, finDist] at hdy_g ⊢
        have := (σ p1).isLt; have := (σ p2).isLt; omega
      refine ⟨k, hk_lt, ?_⟩
      rw [dif_pos (by omega)]
      have hpair : (⟨k, by omega⟩ : Fin n) = σ p1 ∧ (⟨k + g, by omega⟩ : Fin n) = σ p2 ∨
          (⟨k, by omega⟩ : Fin n) = σ p2 ∧ (⟨k + g, by omega⟩ : Fin n) = σ p1 := by
        dsimp only [k, dy, finDist] at hdy_g ⊢
        by_cases h12 : (σ p1).1 ≤ (σ p2).1
        · left; constructor <;> apply Fin.ext <;> dsimp only <;> omega
        · right; constructor <;> apply Fin.ext <;> dsimp only <;> omega
      rcases hpair with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
      · rw [hk1, hk2, perm_inv_apply, perm_inv_apply]; exact hdx_b
      · rw [hk1, hk2, perm_inv_apply, perm_inv_apply, finDist_comm]; exact hdx_b
    · obtain ⟨hdy_b, hdx_g⟩ := huniq_gb dy dx hdy1 (by omega) hdx_lt (by linarith)
      apply Finset.mem_union_left
      simp only [H, Finset.mem_image, Finset.mem_range]
      have hp2_eq : p2.1 = p1.1 + g := by
        dsimp only [dx, finDist] at hdx_g
        have : p1.1 < p2.1 := hp_lt
        omega
      refine ⟨p1.1, by have := p2.isLt; omega, ?_⟩
      rw [dif_pos (by have := p2.isLt; omega)]
      have hp2_fin : (⟨p1.1 + g, by have := p2.isLt; omega⟩ : Fin n) = p2 := Fin.ext hp2_eq.symm
      rw [Fin.eta, hp2_fin]
      exact hdy_b
  have hH : H.card ≤ (n - g + 1) / 2 := horiz_image_card_le hg_lt hσ
  have hV : V.card ≤ (n - g + 1) / 2 := horiz_image_card_le hg_lt (perm_inv_comm_rev hσ)
  have hun := (Finset.card_le_card hsub).trans (Finset.card_union_le H V)
  omega

private lemma row_goodY_card_ge {n g : ℕ} (hn : 201 ≤ n) (hg_lt : g < n)
    {σ : Equiv.Perm (Fin n)} (hσ : Fin.revPerm * σ * Fin.revPerm = σ)
    (s : Finset (Fin n)) (hcompl_le : (Finset.univ \ s).card ≤ 3)
    (L : Finset ℕ)
    (huniq : ∀ b ∈ L, 1 ≤ b ∧ b < g ∧
      ∀ u v : ℕ, 1 ≤ u → u ≤ v → v < n → u ^ 2 + v ^ 2 = g ^ 2 + b ^ 2 → u = b ∧ v = g) :
    max ((L.filter (· ≤ (n - 1) / 2)).card - (n - g + 1))
        (((Finset.range n).inf' (Finset.nonempty_range_iff.mpr (by omega)) fun c =>
            (L.filter (· ≤ c)).card + (L.filter (· ≤ n - 1 - c)).card) -
          2 * (n - g + 1)) - 3 ≤
      (s.filter (fun y =>
        let b := finDist (σ y) (σ ⟨g, hg_lt⟩)
        b ∈ L ∧ ((g : ℤ) ^ 2 + (b : ℤ) ^ 2) ∉ permColors σ)).card := by
  let x0 : Fin n := ⟨0, by omega⟩
  let c : Fin n := σ ⟨g, hg_lt⟩
  let Old : Finset ℕ := L.filter (fun b : ℕ => ((g : ℤ) ^ 2 + (b : ℤ) ^ 2) ∈ permColors σ)
  let Fresh : Finset ℕ := L.filter (fun b : ℕ => ((g : ℤ) ^ 2 + (b : ℤ) ^ 2) ∉ permColors σ)
  let GoodY : Finset (Fin n) := s.filter (fun y =>
    let b := finDist (σ y) c
    b ∈ L ∧ ((g : ℤ) ^ 2 + (b : ℤ) ^ 2) ∉ permColors σ)
  have hOld_le : Old.card ≤ n - g + 1 := old_colors_card_le hg_lt hσ L huniq
  have hGood_eq : GoodY = s.filter (fun y => finDist (σ y) c ∈ Fresh) := by
    ext y; simp only [GoodY, Fresh, Finset.mem_filter]
  -- Bound 1: One-sided bound via b ≤ (n - 1) / 2
  have hb1 : (L.filter (· ≤ (n - 1) / 2)).card - (n - g + 1) - 3 ≤ GoodY.card := by
    let Fhalf := Fresh.filter (· ≤ (n - 1) / 2)
    let Yfresh := Finset.univ.filter (fun y : Fin n => finDist (σ y) c ∈ Fresh)
    have hFhalf_le : (L.filter (· ≤ (n - 1) / 2)).card - (n - g + 1) ≤ Fhalf.card := by
      have hsub : L.filter (· ≤ (n - 1) / 2) ⊆ Fhalf ∪ Old := by
        intro b hb
        simp only [Finset.mem_filter] at hb
        by_cases hcol : ((g : ℤ) ^ 2 + (b : ℤ) ^ 2) ∈ permColors σ
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb.1, hcol⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb.1, hcol⟩, hb.2⟩)
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le Fhalf Old)
      omega
    have hFhalf_Y : Fhalf.card ≤ Yfresh.card := by
      let φ : ℕ → Fin n := fun b =>
        if h : b ≤ c.1 then σ⁻¹ ⟨c.1 - b, by have := c.isLt; omega⟩
        else if h2 : c.1 + b < n then σ⁻¹ ⟨c.1 + b, h2⟩
        else x0
      have hdist : ∀ b, b ≤ (n - 1) / 2 → finDist (σ (φ b)) c = b := by
        intro b hbh
        dsimp only [φ]
        by_cases h1 : b ≤ c.1
        · rw [dif_pos h1, perm_apply_inv]; dsimp only [finDist]; omega
        · have h2 : c.1 + b < n := by omega
          rw [dif_neg h1, dif_pos h2, perm_apply_inv]; dsimp only [finDist]; omega
      apply Finset.card_le_card_of_injOn φ
      · intro b hb
        simp only [Finset.mem_coe, Fhalf, Finset.mem_filter] at hb
        simp only [Finset.mem_coe, Yfresh, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hdist b hb.2]; exact hb.1
      · intro b1 hb1 b2 hb2 heq
        simp only [Finset.mem_coe, Fhalf, Finset.mem_filter] at hb1 hb2
        rw [← hdist b1 hb1.2, ← hdist b2 hb2.2, heq]
    have hY_Good : Yfresh.card - 3 ≤ GoodY.card := by
      have hsub : Yfresh ⊆ GoodY ∪ (Finset.univ \ s) := by
        intro y hy
        rw [hGood_eq]
        simp only [Yfresh, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        by_cases hys : y ∈ s
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hys, hy⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hys⟩)
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le GoodY (Finset.univ \ s))
      omega
    omega
  -- Bound 2: Two-sided bound via c = σ g
  have hb2 :
      (((Finset.range n).inf' (Finset.nonempty_range_iff.mpr (by omega)) fun c0 =>
          (L.filter (· ≤ c0)).card + (L.filter (· ≤ n - 1 - c0)).card) -
        2 * (n - g + 1)) - 3 ≤ GoodY.card := by
    have hinf_le : ((Finset.range n).inf' (Finset.nonempty_range_iff.mpr (by omega)) fun c0 =>
          (L.filter (· ≤ c0)).card + (L.filter (· ≤ n - 1 - c0)).card) ≤
        (L.filter (· ≤ c.1)).card + (L.filter (· ≤ n - 1 - c.1)).card :=
      Finset.inf'_le _ (Finset.mem_range.mpr c.isLt)
    let Yall := Finset.univ.filter (fun y : Fin n => finDist (σ y) c ∈ L)
    let Ylo := Yall.filter (fun y => (σ y).1 < c.1)
    let Yhi := Yall.filter (fun y => c.1 < (σ y).1)
    have hdisj : Disjoint Ylo Yhi := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Ylo, Yhi, Finset.mem_filter] at hy1 hy2
      omega
    have hYlo : (L.filter (· ≤ c.1)).card ≤ Ylo.card := by
      let fLo : ℕ → Fin n := fun b =>
        if h : b ≤ c.1 then σ⁻¹ ⟨c.1 - b, by have := c.isLt; omega⟩ else x0
      apply Finset.card_le_card_of_injOn fLo
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_filter] at hb
        obtain ⟨hb1, _, _⟩ := huniq b hb.1
        simp only [Finset.mem_coe, Ylo, Yall, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [fLo]
        rw [dif_pos hb.2, perm_apply_inv]
        have hd : finDist ⟨c.1 - b, by have := c.isLt; omega⟩ c = b := by dsimp only [finDist]; omega
        exact ⟨by rw [hd]; exact hb.1, by dsimp only; omega⟩
      · intro b1 hb1 b2 hb2 heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hb1 hb2
        dsimp only [fLo] at heq
        rw [dif_pos hb1.2, dif_pos hb2.2] at heq
        have hv := congrArg (fun z : Fin n => (σ z).1) heq
        simp only [perm_apply_inv] at hv
        omega
    have hYhi : (L.filter (· ≤ n - 1 - c.1)).card ≤ Yhi.card := by
      let fHi : ℕ → Fin n := fun b =>
        if h : c.1 + b < n then σ⁻¹ ⟨c.1 + b, h⟩ else x0
      apply Finset.card_le_card_of_injOn fHi
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_filter] at hb
        obtain ⟨hb1, _, _⟩ := huniq b hb.1
        have hc_lt : c.1 + b < n := by have := c.isLt; omega
        simp only [Finset.mem_coe, Yhi, Yall, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [fHi]
        rw [dif_pos hc_lt, perm_apply_inv]
        have hd : finDist ⟨c.1 + b, hc_lt⟩ c = b := by dsimp only [finDist]; omega
        exact ⟨by rw [hd]; exact hb.1, by dsimp only; omega⟩
      · intro b1 hb1 b2 hb2 heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hb1 hb2
        have h1 : c.1 + b1 < n := by have := c.isLt; omega
        have h2 : c.1 + b2 < n := by have := c.isLt; omega
        dsimp only [fHi] at heq
        rw [dif_pos h1, dif_pos h2] at heq
        have hv := congrArg (fun z : Fin n => (σ z).1) heq
        simp only [perm_apply_inv] at hv
        omega
    have hYall_ge : (L.filter (· ≤ c.1)).card + (L.filter (· ≤ n - 1 - c.1)).card ≤ Yall.card := by
      have hsub : Ylo ∪ Yhi ⊆ Yall := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hsub)
      omega
    let Yold := Finset.univ.filter (fun y : Fin n => finDist (σ y) c ∈ Old)
    have hYold_le : Yold.card ≤ 2 * Old.card := by
      let YoldLo := Yold.filter (fun y => (σ y).1 ≤ c.1)
      let YoldHi := Yold.filter (fun y => c.1 < (σ y).1)
      have hsub : Yold ⊆ YoldLo ∪ YoldHi := by
        intro y hy
        by_cases hle : (σ y).1 ≤ c.1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, hle⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, by omega⟩)
      have hLo_le : YoldLo.card ≤ Old.card := by
        apply Finset.card_le_card_of_injOn (fun y => finDist (σ y) c)
        · intro y hy
          simp only [Finset.mem_coe, YoldLo, Yold, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact hy.1
        · intro y1 hy1 y2 hy2 heq
          simp only [Finset.mem_coe, YoldLo, Finset.mem_filter] at hy1 hy2
          dsimp only [finDist] at heq
          apply σ.injective; apply Fin.ext; omega
      have hHi_le : YoldHi.card ≤ Old.card := by
        apply Finset.card_le_card_of_injOn (fun y => finDist (σ y) c)
        · intro y hy
          simp only [Finset.mem_coe, YoldHi, Yold, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact hy.1
        · intro y1 hy1 y2 hy2 heq
          simp only [Finset.mem_coe, YoldHi, Finset.mem_filter] at hy1 hy2
          dsimp only [finDist] at heq
          apply σ.injective; apply Fin.ext; omega
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le YoldLo YoldHi)
      omega
    have hYall_sub : Yall ⊆ GoodY ∪ Yold ∪ (Finset.univ \ s) := by
      intro y hy
      simp only [Yall, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      by_cases hys : y ∈ s
      · by_cases hcol : ((g : ℤ) ^ 2 + (finDist (σ y) c : ℤ) ^ 2) ∈ permColors σ
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ y, Finset.mem_filter.mpr ⟨hy, hcol⟩⟩))
        · rw [hGood_eq]
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hys, Finset.mem_filter.mpr ⟨hy, hcol⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hys⟩)
    have hYall_ub : Yall.card ≤ GoodY.card + Yold.card + (Finset.univ \ s).card :=
      (Finset.card_le_card hYall_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega
  rcases le_total
      ((L.filter (· ≤ (n - 1) / 2)).card - (n - g + 1))
      (((Finset.range n).inf' (Finset.nonempty_range_iff.mpr (by omega)) fun c0 =>
          (L.filter (· ≤ c0)).card + (L.filter (· ≤ n - 1 - c0)).card) - 2 * (n - g + 1))
      with hle | hle
  · rw [max_eq_right hle]; exact hb2
  · rw [max_eq_left hle]; exact hb1

private lemma col_y_card_ge {n : ℕ} (hn : 201 ≤ n)
    (σ : Equiv.Perm (Fin n)) (legs : ℕ → Finset ℕ)
    (huniq : ∀ g ∈ Finset.Ioo (n / 2) n, ∀ b ∈ legs g,
      1 ≤ b ∧ b < g ∧
      ∀ u v : ℕ, 1 ≤ u → u ≤ v → v < n → u ^ 2 + v ^ 2 = g ^ 2 + b ^ 2 → u = b ∧ v = g)
    (s : Finset (Fin n)) (y : Fin n) (_hy : y ∈ s) :
    let GoodY : ℕ → Finset (Fin n) := fun g =>
      if hg : g < n then
        s.filter (fun z =>
          let b := finDist (σ z) (σ ⟨g, hg⟩)
          b ∈ legs g ∧ ((g : ℤ) ^ 2 + (b : ℤ) ^ 2) ∉ permColors σ)
      else ∅
    ((Finset.Ioo (n / 2) n).filter (fun g => y ∈ GoodY g)).card ≤
      (permColors (σ * Equiv.swap ⟨0, by omega⟩ y) \ permColors σ).card := by
  intro GoodY
  let x0 : Fin n := ⟨0, by omega⟩
  let ψ : ℕ → ℤ := fun g =>
    if hg : g < n then (g : ℤ) ^ 2 + (finDist (σ y) (σ ⟨g, hg⟩) : ℤ) ^ 2 else 0
  apply Finset.card_le_card_of_injOn ψ
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at hg
    have hg_lt : g < n := hg.1.2
    have hgy := hg.2
    dsimp only [GoodY] at hgy
    rw [dif_pos hg_lt] at hgy
    simp only [Finset.mem_filter] at hgy
    obtain ⟨_, hb_legs, hb_not⟩ := hgy
    obtain ⟨hb1, _, _⟩ := huniq g (Finset.mem_Ioo.mpr hg.1) _ hb_legs
    simp only [Finset.mem_coe, Finset.mem_sdiff]
    dsimp only [ψ]
    rw [dif_pos hg_lt]
    refine ⟨?_, hb_not⟩
    simp only [permColors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    let zg : Fin n := ⟨g, hg_lt⟩
    have hx0_lt : x0 < zg := by
      show (0 : ℕ) < g; omega
    have hzg_ne_x0 : zg ≠ x0 := ne_of_gt hx0_lt
    have hzg_ne_y : zg ≠ y := by
      intro heq
      have h0 : finDist (σ y) (σ ⟨g, hg_lt⟩) = 0 := by
        rw [← heq]; simp [finDist, zg]
      omega
    have hsw1 : Equiv.swap (⟨0, by omega⟩ : Fin n) y x0 = y := Equiv.swap_apply_left _ _
    have hsw2 : Equiv.swap (⟨0, by omega⟩ : Fin n) y zg = zg :=
      Equiv.swap_apply_of_ne_of_ne hzg_ne_x0 hzg_ne_y
    refine ⟨(x0, zg), hx0_lt, ?_⟩
    simp only [Equiv.Perm.mul_apply, hsw1, hsw2]
    rw [finDist_sq]
    have hx0v : (x0 : ℤ) = 0 := rfl
    have hzgv : (zg : ℤ) = g := rfl
    rw [hx0v, hzgv]
    ring
  · intro g1 hg1 g2 hg2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at hg1 hg2
    have hg1_lt : g1 < n := hg1.1.2
    have hg2_lt : g2 < n := hg2.1.2
    dsimp only [ψ] at heq
    rw [dif_pos hg1_lt, dif_pos hg2_lt] at heq
    have hgy1 := hg1.2; dsimp only [GoodY] at hgy1; rw [dif_pos hg1_lt] at hgy1
    have hgy2 := hg2.2; dsimp only [GoodY] at hgy2; rw [dif_pos hg2_lt] at hgy2
    simp only [Finset.mem_filter] at hgy1 hgy2
    obtain ⟨_, _, huniq1⟩ := huniq g1 (Finset.mem_Ioo.mpr hg1.1) _ hgy1.2.1
    obtain ⟨hb2_ge, hb2_lt, _⟩ := huniq g2 (Finset.mem_Ioo.mpr hg2.1) _ hgy2.2.1
    have hsqN : (finDist (σ y) (σ ⟨g2, hg2_lt⟩)) ^ 2 + g2 ^ 2 =
        g1 ^ 2 + (finDist (σ y) (σ ⟨g1, hg1_lt⟩)) ^ 2 := by
      have : ((finDist (σ y) (σ ⟨g2, hg2_lt⟩) : ℤ)) ^ 2 + (g2 : ℤ) ^ 2 =
          (g1 : ℤ) ^ 2 + ((finDist (σ y) (σ ⟨g1, hg1_lt⟩) : ℤ)) ^ 2 := by linarith
      exact_mod_cast this
    exact (huniq1 _ g2 hb2_ge (le_of_lt hb2_lt) hg2_lt hsqN).2.symm

private lemma unique_leg_bridge {n : ℕ} (hn : 201 ≤ n)
    (σ : Equiv.Perm (Fin n)) (hσ : Fin.revPerm * σ * Fin.revPerm = σ)
    (legs : ℕ → Finset ℕ)
    (huniq : ∀ g ∈ Finset.Ioo (n / 2) n, ∀ b ∈ legs g,
      1 ≤ b ∧ b < g ∧
      ∀ u v : ℕ, 1 ≤ u → u ≤ v → v < n → u ^ 2 + v ^ 2 = g ^ 2 + b ^ 2 → u = b ∧ v = g)
    (hbud : 3 * (n - 2) <
      ∑ g ∈ Finset.Ioo (n / 2) n,
        (max (((legs g).filter (· ≤ (n - 1) / 2)).card - (n - g + 1))
             (((Finset.range n).inf' (Finset.nonempty_range_iff.mpr (by omega)) fun c =>
                 ((legs g).filter (· ≤ c)).card + ((legs g).filter (· ≤ n - 1 - c)).card) -
               2 * (n - g + 1)) - 3)) :
    let colors := fun π : Equiv.Perm (Fin n) =>
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
        (fun p => ((p.1 : ℤ) - p.2) ^ 2 + ((π p.1 : ℤ) - π p.2) ^ 2)
    ∃ x : Fin n, ∃ s : Finset (Fin n),
      (∀ y ∈ s, x ≠ y ∧ ∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      3 * s.card < ∑ y ∈ s, (colors (σ * Equiv.swap x y) \ colors σ).card := by
  intro colors
  let x0 : Fin n := ⟨0, by omega⟩
  let s : Finset (Fin n) := Finset.univ.filter (fun y : Fin n => y ≠ x0 ∧ y ≠ x0.rev ∧ y ≠ y.rev)
  have hx0_ne_rev : x0 ≠ x0.rev := by
    intro h; have := congrArg Fin.val h; simp only [x0, Fin.val_rev] at this; omega
  have hlegal : ∀ y ∈ s, x0 ≠ y ∧ ∀ i : Fin n, (i = x0 ∨ i = y) → ¬ (i.rev = x0 ∨ i.rev = y) := by
    intro y hy
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨hy.1.symm, fun i hi => ?_⟩
    rcases hi with rfl | rfl
    · rintro (h | h)
      · exact hx0_ne_rev h.symm
      · exact hy.2.1 h.symm
    · rintro (h | h)
      · exact hy.2.1 (by rw [← h, Fin.rev_rev])
      · exact hy.2.2 h.symm
  have hs_le : s.card ≤ n - 2 := by
    have hsub : s ⊆ (Finset.univ.erase x0).erase x0.rev := by
      intro y hy
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨hy.2.1, hy.1⟩
    have h1 : x0.rev ∈ (Finset.univ : Finset (Fin n)).erase x0 := by
      simp [hx0_ne_rev.symm]
    have hcard : ((Finset.univ.erase x0).erase x0.rev).card = n - 2 := by
      rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ x0),
        Finset.card_univ, Fintype.card_fin]
      omega
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard)
  have hcompl_le : (Finset.univ \ s).card ≤ 3 := by
    let bad : Finset (Fin n) := {x0, x0.rev, ⟨(n - 1) / 2, by omega⟩}
    have hsub : Finset.univ \ s ⊆ bad := by
      intro y hy
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, s, Finset.mem_filter, not_and,
        not_ne_iff] at hy
      simp only [bad, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : y = x0
      · exact Or.inl h1
      · by_cases h2 : y = x0.rev
        · exact Or.inr (Or.inl h2)
        · right; right
          have h3 : y = y.rev := hy h1 h2
          have hv := congrArg Fin.val h3
          simp only [Fin.val_rev] at hv
          apply Fin.ext; dsimp only; omega
    have hbad : bad.card ≤ 3 := by
      dsimp only [bad]
      calc ({x0, x0.rev, ⟨(n - 1) / 2, by omega⟩} : Finset (Fin n)).card
          ≤ ({x0.rev, ⟨(n - 1) / 2, by omega⟩} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({⟨(n - 1) / 2, by omega⟩} : Finset (Fin n)).card + 1 + 1 := by
            gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    exact (Finset.card_le_card hsub).trans hbad
  let GoodY : ℕ → Finset (Fin n) := fun g =>
    if hg : g < n then
      s.filter (fun y =>
        let b := finDist (σ y) (σ ⟨g, hg⟩)
        b ∈ legs g ∧ ((g : ℤ) ^ 2 + (b : ℤ) ^ 2) ∉ permColors σ)
    else ∅
  have hbud_le :
      ∑ g ∈ Finset.Ioo (n / 2) n,
        (max (((legs g).filter (· ≤ (n - 1) / 2)).card - (n - g + 1))
             (((Finset.range n).inf' (Finset.nonempty_range_iff.mpr (by omega)) fun c =>
                 ((legs g).filter (· ≤ c)).card + ((legs g).filter (· ≤ n - 1 - c)).card) -
               2 * (n - g + 1)) - 3) ≤
      ∑ g ∈ Finset.Ioo (n / 2) n, (GoodY g).card := by
    apply Finset.sum_le_sum
    intro g hg_mem
    have hg_lt : g < n := (Finset.mem_Ioo.mp hg_mem).2
    dsimp only [GoodY]
    rw [dif_pos hg_lt]
    exact row_goodY_card_ge hn hg_lt hσ s hcompl_le (legs g) (huniq g hg_mem)
  have hdouble :
      ∑ g ∈ Finset.Ioo (n / 2) n, (GoodY g).card =
        ∑ y ∈ s, ((Finset.Ioo (n / 2) n).filter (fun g => y ∈ GoodY g)).card := by
    have h1 : ∀ g ∈ Finset.Ioo (n / 2) n,
        (GoodY g).card = ∑ y ∈ s, if y ∈ GoodY g then 1 else 0 := by
      intro g _
      have hsub : GoodY g ⊆ s := by
        dsimp only [GoodY]
        split_ifs
        · exact Finset.filter_subset _ _
        · exact Finset.empty_subset _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext y; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.card_filter]
  have hsum_ge :
      ∑ g ∈ Finset.Ioo (n / 2) n, (GoodY g).card ≤
        ∑ y ∈ s, (colors (σ * Equiv.swap x0 y) \ colors σ).card := by
    rw [hdouble]
    exact Finset.sum_le_sum (fun y hy => col_y_card_ge hn σ legs huniq s y hy)
  refine ⟨x0, s, hlegal, ?_⟩
  omega

/-- Pure number-theoretic unique-leg two-square budget condition for `201 ≤ n ≤ 212`. -/
def H1 : Prop :=
  ∀ n : ℕ, (_hn : 201 ≤ n) → n ≤ 212 →
    ∃ legs : ℕ → Finset ℕ,
      (∀ g ∈ Finset.Ioo (n / 2) n, ∀ b ∈ legs g,
        1 ≤ b ∧ b < g ∧
        ∀ u v : ℕ, 1 ≤ u → u ≤ v → v < n → u ^ 2 + v ^ 2 = g ^ 2 + b ^ 2 → u = b ∧ v = g) ∧
      3 * (n - 2) <
        ∑ g ∈ Finset.Ioo (n / 2) n,
          (max (((legs g).filter (· ≤ (n - 1) / 2)).card - (n - g + 1))
               (((Finset.range n).inf' (Finset.nonempty_range_iff.mpr (by omega)) fun c =>
                   ((legs g).filter (· ≤ c)).card + ((legs g).filter (· ≤ n - 1 - c)).card) -
                 2 * (n - g + 1)) - 3)

/-- Pure number-theoretic unique-leg two-square budget condition for `213 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, (_hn : 213 ≤ n) →
    ∃ legs : ℕ → Finset ℕ,
      (∀ g ∈ Finset.Ioo (n / 2) n, ∀ b ∈ legs g,
        1 ≤ b ∧ b < g ∧
        ∀ u v : ℕ, 1 ≤ u → u ≤ v → v < n → u ^ 2 + v ^ 2 = g ^ 2 + b ^ 2 → u = b ∧ v = g) ∧
      3 * (n - 2) <
        ∑ g ∈ Finset.Ioo (n / 2) n,
          (max (((legs g).filter (· ≤ (n - 1) / 2)).card - (n - g + 1))
               (((Finset.range n).inf' (Finset.nonempty_range_iff.mpr (by omega)) fun c =>
                   ((legs g).filter (· ≤ c)).card + ((legs g).filter (· ≤ n - 1 - c)).card) -
                 2 * (n - g + 1)) - 3)

theorem main : H1 → H2 → OMA.R_oeis_a320574_R1_H2_R2.H2 := by
  intro h1 h2 n hn σ hσ
  by_cases hle : n ≤ 212
  · obtain ⟨legs, huniq, hbud⟩ := h1 n hn hle
    exact unique_leg_bridge hn σ hσ legs huniq hbud
  · obtain ⟨legs, huniq, hbud⟩ := h2 n (by omega)
    exact unique_leg_bridge hn σ hσ legs huniq hbud

end OMA.R_oeis_a320574_R1_H2_R2_H2_R1
