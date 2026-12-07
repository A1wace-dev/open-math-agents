import FormalConjectures.ErdosProblems.«506»

/-! Simplified 8-point double-square configuration showing at most 17 circles contain 3 points. -/

open EuclideanGeometry

namespace OMA.Segre

private abbrev PP := EuclideanSpace ℝ (Fin 2)

private def x : Fin 8 → ℤ := ![-1, -1, 1, 1, -2, -2, 2, 2]
private def y : Fin 8 → ℤ := ![-1, 1, -1, 1, -2, 2, -2, 2]
private def den : Fin 18 → ℤ := ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2]
private def cu : Fin 18 → ℤ := ![-6, -3, -3, -2, 0, 0, 0, 0, 0, 0, 2, 3, 3, 6, -3, -3, 3, 3]
private def cv : Fin 18 → ℤ := ![0, -3, 3, 0, -6, -2, 0, 0, 2, 6, 0, -3, 3, 0, -3, 3, -3, 3]
private def cw : Fin 18 → ℤ := ![-4, 8, 8, 4, -4, 4, 2, 8, 4, -4, 4, 8, 8, -4, 4, 4, 4, 4]

private def q (i : Fin 8) : ℤ := x i ^ 2 + y i ^ 2
private def det (i j k : Fin 8) : ℤ := (x j - x i) * (y k - y i) - (x k - x i) * (y j - y i)
private def uN (i j k : Fin 8) : ℤ := (q j - q i) * (y k - y i) - (q k - q i) * (y j - y i)
private def vN (i j k : Fin 8) : ℤ := (x j - x i) * (q k - q i) - (x k - x i) * (q j - q i)
private def wN (i j k : Fin 8) : ℤ := q i * det i j k - x i * uN i j k - y i * vN i j k

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem tc : ∀ i j k : Fin 8, i ≠ j → i ≠ k → j ≠ k →
    (uN i j k ≠ 0 ∨ vN i j k ≠ 0 ∨ det i j k ≠ 0) ∧
    (det i j k ≠ 0 → ∃ m : Fin 18, den m ≠ 0 ∧
      uN i j k * den m = cu m * det i j k ∧
      vN i j k * den m = cv m * det i j k ∧
      wN i j k * den m = cw m * det i j k) := by decide

private def point (i : Fin 8) : PP := !₂[(x i : ℝ), (y i : ℝ)]

private lemma pj : Function.Injective point := by
  have hc : ∀ i j : Fin 8, x i = x j → y i = y j → i = j := by decide
  exact fun i j h => hc i j (Int.cast_injective (congrArg (fun p : PP => p 0) h))
    (Int.cast_injective (congrArg (fun p : PP => p 1) h))

private def pts : Finset PP := Finset.univ.map ⟨point, pj⟩

private lemma ce (s : Sphere PP) (i : Fin 8) (hi : point i ∈ s) :
    (q i : ℝ) = (x i : ℝ) * (2 * s.center 0) + (y i : ℝ) * (2 * s.center 1) +
      (s.radius ^ 2 - s.center 0 ^ 2 - s.center 1 ^ 2) := by
  have h := EuclideanSpace.dist_sq_eq (point i) s.center
  rw [mem_sphere.mp hi, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs] at h
  change s.radius ^ 2 = ((x i : ℝ) - s.center 0) ^ 2 + ((y i : ℝ) - s.center 1) ^ 2 at h
  push_cast [q]; linear_combination -h

private noncomputable def cd (m : Fin 18) : Sphere PP :=
  let u : ℝ := (cu m : ℝ) / (den m : ℝ)
  let v : ℝ := (cv m : ℝ) / (den m : ℝ)
  let w : ℝ := (cw m : ℝ) / (den m : ℝ)
  ⟨!₂[u / 2, v / 2], Real.sqrt (w + (u / 2) ^ 2 + (v / 2) ^ 2)⟩

end OMA.Segre

open OMA.Segre in
theorem OMA.solution : type_of% @Erdos506.erdos_506.variants.segre_n_eq_eight := by
  have pnl : ¬ Collinear ℝ (pts : Set PP) := by
    rw [collinear_iff_of_mem (by simp [pts] : point 0 ∈ (pts : Set PP))]
    rintro ⟨v, hv⟩
    obtain ⟨a, ha⟩ := hv (point 1) (by simp [pts])
    obtain ⟨b, hb⟩ := hv (point 2) (by simp [pts])
    have ha0 := congrArg (fun p : PP => p 0) ha
    have ha1 := congrArg (fun p : PP => p 1) ha
    have hb0 := congrArg (fun p : PP => p 0) hb
    change (x 1 : ℝ) = a * v 0 + x 0 at ha0
    change (y 1 : ℝ) = a * v 1 + y 0 at ha1
    change (x 2 : ℝ) = b * v 0 + x 0 at hb0
    dsimp [x, y] at ha0 ha1 hb0; norm_num at ha0 ha1 hb0
    rcases ha0 with h | h
    · norm_num [h] at ha1
    · norm_num [h] at hb0
  have pnc : ¬ Cospherical (pts : Set PP) := by
    rw [cospherical_iff_exists_sphere]; rintro ⟨s, hs⟩
    have h0 := ce s 0 (hs (by simp [pts]))
    have h3 := ce s 3 (hs (by simp [pts]))
    have h7 := ce s 7 (hs (by simp [pts]))
    dsimp [q, x, y] at h0 h3 h7; norm_num at h0 h3 h7; linarith
  refine ⟨pts, by simp [pts], pnl, pnc, ?_⟩
  have hsub : {s : Sphere PP | 3 ≤ {p ∈ (pts : Set PP) | p ∈ s}.ncard} ⊆ Set.range cd := by
    intro s hs
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
      (Set.two_lt_ncard_iff (pts.finite_toSet.sep _)).1 hs
    obtain ⟨i, rfl⟩ := by simpa [pts] using ha.1
    obtain ⟨j, rfl⟩ := by simpa [pts] using hb.1
    obtain ⟨k, rfl⟩ := by simpa [pts] using hc.1
    have hij : i ≠ j := fun h => hab (congrArg point h)
    have hik : i ≠ k := fun h => hac (congrArg point h)
    have hjk : j ≠ k := fun h => hbc (congrArg point h)
    let U := 2 * s.center 0; let V := 2 * s.center 1
    let W := s.radius ^ 2 - s.center 0 ^ 2 - s.center 1 ^ 2
    have e₁ := ce s i ha.2; have e₂ := ce s j hb.2; have e₃ := ce s k hc.2
    have hU : (uN i j k : ℝ) = U * (det i j k : ℝ) := by
      push_cast [uN, det]; linear_combination ((y k : ℝ) - y i) * (e₂ - e₁) - ((y j : ℝ) - y i) * (e₃ - e₁)
    have hV : (vN i j k : ℝ) = V * (det i j k : ℝ) := by
      push_cast [vN, det]; linear_combination ((x j : ℝ) - x i) * (e₃ - e₁) - ((x k : ℝ) - x i) * (e₂ - e₁)
    have hW : (wN i j k : ℝ) = W * (det i j k : ℝ) := by
      push_cast [wN]; rw [hU, hV, e₁]; ring
    have hd : det i j k ≠ 0 := fun h => by
      have hd' : (det i j k : ℝ) = 0 := by exact_mod_cast h
      rw [hd', mul_zero] at hU hV
      exact (tc i j k hij hik hjk).1.elim (fun hn => hn (by exact_mod_cast hU))
        (fun h' => h'.elim (fun hn => hn (by exact_mod_cast hV)) (fun hn => hn h))
    obtain ⟨m, hm, hu, hv, hw⟩ := (tc i j k hij hik hjk).2 hd
    have hd' : (det i j k : ℝ) ≠ 0 := by exact_mod_cast hd
    have hm' : (den m : ℝ) ≠ 0 := by exact_mod_cast hm
    have cancel {a b z : ℝ} (h₁ : a = z * det i j k) (h₂ : a * den m = b * det i j k) : b / den m = z :=
      (div_eq_iff hm').2 (mul_right_cancel₀ hd' (by rw [← h₂, h₁]; ring))
    have hu' : (cu m : ℝ) / den m = U := cancel hU (by exact_mod_cast hu)
    have hv' : (cv m : ℝ) / den m = V := cancel hV (by exact_mod_cast hv)
    have hw' : (cw m : ℝ) / den m = W := cancel hW (by exact_mod_cast hw)
    refine ⟨m, Sphere.ext ?_ ?_⟩
    · dsimp [cd]; rw [hu', hv']; ext t; fin_cases t <;> [change U / 2 = _; change V / 2 = _] <;> [dsimp [U]; dsimp [V]] <;> ring
    · dsimp [cd]; rw [hw', hu', hv', show W + (U / 2) ^ 2 + (V / 2) ^ 2 = s.radius ^ 2 by dsimp [U, V, W]; ring,
        Real.sqrt_sq (mem_sphere.mp ha.2 ▸ dist_nonneg)]
  exact lt_of_le_of_lt ((Set.ncard_le_ncard hsub).trans (by simpa using Finite.card_range_le cd)) (by decide)
