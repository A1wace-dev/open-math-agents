import OMAStatements.S_oeis_a284386
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

namespace Conjectures.KimberlingWord
open OMA.S_oeis_a284386
open List hiding iter
noncomputable section

private lemma image_counts (l : List Bool) :
    (morph l).length = l.length + 3 * l.count true ∧
    (morph l).count true = l.length + 2 * l.count true ∧
    (morph l).count false = l.count true := by
  induction l with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons b l ih => cases b <;> simp [morph, tile] at * <;> omega

private lemma increasing (t : ℕ) : iter t <+: iter (t + 1) := by
  induction t with
  | zero => exact ⟨[true, false, true], rfl⟩
  | succ _ ih => exact ih.flatMap tile

private lemma nested {s t : ℕ} (h : s ≤ t) : iter s <+: iter t := by
  induction h with
  | refl => exact prefix_refl _
  | step _ ih => exact ih.trans (increasing _)

private lemma many_ones (t : ℕ) : t + 1 ≤ (iter t).count true := by
  induction t with
  | zero => decide
  | succ t ih => rw [iter, (image_counts _).2.1]; omega

private lemma cut (l : List Bool) (k : ℕ) :
    ∃ a r, a <+: l ∧ (r = [] ∨ r = [true] ∨ r = [true, true] ∨ r = [true, true, false]) ∧
      (morph l).take k = morph a ++ r := by
  induction l generalizing k with
  | nil => exact ⟨[], [], prefix_refl _, Or.inl rfl, by simp [morph]⟩
  | cons b l ih =>
    by_cases hk : (tile b).length ≤ k
    · obtain ⟨a, r, ⟨z, ez⟩, fr, eq⟩ := ih (k - (tile b).length)
      refine ⟨b :: a, r, ⟨z, by simp [ez]⟩, fr, ?_⟩
      change (tile b ++ morph l).take k = (tile b ++ morph a) ++ r
      rw [take_append, take_of_length_le hk, eq, append_assoc]
    · refine ⟨[], (tile b).take k, ⟨b :: l, rfl⟩, ?_, ?_⟩
      · have hb : k < (tile b).length := by omega
        cases b
        · have : k = 0 := by simp [tile] at hb; omega
          simp [this]
        · simp [tile] at hb
          match k with
          | 0 | 1 | 2 | 3 => simp [tile]
          | _ + 4 => omega
      · change (tile b ++ morph l).take k = [] ++ (tile b).take k
        rw [take_append_of_le_length (by omega), nil_append]

private lemma split_at_rank (b : Bool) (l : List Bool) (j : ℕ) (h : j < l.count b) :
    ∃ a z, l = a ++ b :: z ∧ a.count b = j := by
  induction l generalizing j with
  | nil => simp at h
  | cons c l ih =>
    by_cases eq : c = b
    · subst c
      rcases j with _ | j
      · exact ⟨[], l, rfl, rfl⟩
      · have ⟨a, z, h₁, h₂⟩ := ih j (by simp at h; omega)
        exact ⟨b :: a, z, by simp [h₁], by simp [h₂]⟩
    · have ⟨a, z, h₁, h₂⟩ := ih j (by simpa [eq] using h)
      exact ⟨c :: a, z, by simp [h₁], by simp [eq, h₂]⟩

private lemma exists_occurs (b : Bool) (j : ℕ) (h : 1 ≤ j) : ∃ p, occurs b j p := by
  have rich : j - 1 < (iter (j + 1)).count b := by
    cases b
    · rw [iter, (image_counts _).2.2]; have := many_ones j; omega
    · have := many_ones (j + 1); omega
  obtain ⟨a, z, h₁, h₂⟩ := split_at_rank b _ _ rich
  exact ⟨a.length + 1, j + 1, a, z, h₁, by omega, rfl⟩

private lemma same_split (b : Bool) (a c : List Bool) {u v : List Bool}
    (e : a ++ b :: u = c ++ b :: v) (h : a.count b = c.count b) : a = c := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => rfl
    | cons d c => obtain rfl := (cons.inj e).1; simp at h
  | cons d a ih =>
    cases c with
    | nil => obtain rfl := (cons.inj e).1; simp at h
    | cons k c =>
      obtain ⟨rfl, tail⟩ := cons.inj e
      simp only [count_cons] at h
      exact congrArg (cons d) (ih c tail (by omega))

private lemma occurs_unique (b : Bool) {j p q : ℕ} (hp : occurs b j p) (hq : occurs b j q) : p = q := by
  obtain ⟨t, a, u, e, h, len⟩ := hp
  obtain ⟨s, c, v, f, g, len'⟩ := hq
  obtain ⟨z, hz⟩ := nested (Nat.le_max_left t s)
  obtain ⟨y, hy⟩ := nested (Nat.le_max_right t s)
  have eq := hz.trans hy.symm
  rw [e, f] at eq
  simp only [append_assoc, cons_append] at eq
  have := same_split b a c eq (by omega)
  subst c; omega

private lemma match_positions {j v : ℕ} (h : occurs true j v) : occurs false j (v + 3 * j - 1) := by
  obtain ⟨t, a, z, e, one, len⟩ := h
  refine ⟨t + 1, morph a ++ [true, true], true :: morph z, ?_, ?_, ?_⟩
  · rw [iter, e]; simp [morph, tile, append_assoc]
  · simp [(image_counts _).2.2, one]
  · simp [(image_counts _).1]; omega

private def err (a : List Bool) : ℝ := a.length - s * a.count true

private lemma slope : (5 : ℝ) / 4 < s ∧ s < 4 / 3 ∧ s ^ 2 + s = 3 := by
  have a := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
  have b := Real.sqrt_nonneg (13 : ℝ)
  unfold s; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma err_image (a : List Bool) : err (morph a) = (1 - s) * err a := by
  rw [err, err, (image_counts _).1, (image_counts _).2.1]; push_cast
  nlinarith [congrArg (fun t : ℝ => (a.count true : ℝ) * t) slope.2.2]

private lemma prefix_err (t : ℕ) (p : List Bool) (hp : p <+: iter t) : -1 < err p ∧ err p < 1 := by
  induction t generalizing p with
  | zero =>
    match p with
    | [] => norm_num [err]
    | [true] => norm_num [err]; constructor <;> linarith [slope.1, slope.2.1]
    | [false] => rcases hp with ⟨_, h⟩; cases h
    | _ :: _ :: _ => have := hp.length_le; simp [iter] at this
  | succ t ih =>
    obtain ⟨a, b, pa, fr, eq⟩ := cut (iter t) p.length
    have ep : p = morph a ++ b := (prefix_iff_eq_take.mp hp).trans eq
    have herr : err p = (1 - s) * err a + err b := by rw [ep, ← err_image a]; simp [err]; ring
    have ⟨hl, hr⟩ := ih a pa
    have hn : 1 - s < 0 := by linarith [slope.1]
    have hc : -(1 : ℝ) / 3 < (1 - s) * err a ∧ (1 - s) * err a < 1 / 3 :=
      ⟨by linarith [mul_lt_mul_of_neg_left hr hn, slope.2.1],
       by linarith [mul_lt_mul_of_neg_left hl hn, slope.2.1]⟩
    rw [herr]; unfold err at hc
    rcases fr with rfl | rfl | rfl | rfl <;> norm_num [err] <;> constructor <;> linarith [slope.1, slope.2.1]

private lemma one_bound {j v : ℕ} (hv : occurs true j v) : -1 < j * s - v ∧ j * s - v < 1 := by
  obtain ⟨t, a, z, e, h, len⟩ := hv
  have q := prefix_err t (a ++ [true]) ⟨z, by simp [e]⟩
  rw [← h, ← len]; simp [err] at q; push_cast; constructor <;> linarith

private lemma slopes_add : r = s + 3 := by unfold r s; ring

private lemma complementary : 1 / r + 1 / s = 1 := by
  have hs : 0 < s := by linarith [slope.1]
  rw [slopes_add]; field_simp [hs.ne', show s + 3 ≠ 0 by linarith]; nlinarith [slope.2.2]

private lemma printed_counterexamples :
    2 ≤ printedR - prefixCount false 1 ∧ 1 ≤ 3 * s - prefixCount true 3 ∧ 1 / printedR + 1 / s ≠ 1 := by
  have h₁ : prefixCount false 1 = 0 := by decide
  have h₃ : prefixCount true 3 = 2 := by decide
  rw [h₁, h₃]; refine ⟨?_, ?_, ?_⟩
  · unfold printedR; push_cast; linarith [Real.sqrt_nonneg (3 : ℝ)]
  · push_cast; linarith [slope.1]
  · intro eq
    have e := inv_injective (by simpa only [one_div] using add_right_cancel (eq.trans complementary.symm))
    unfold printedR r at e
    have hh : Real.sqrt 3 = Real.sqrt 13 := by linarith
    have a := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    rw [hh, Real.sq_sqrt (by norm_num)] at a; norm_num at a

private lemma estimates (j u v : ℕ) (hu : occurs false j u) (hv : occurs true j v) :
    0 < j * r - u ∧ j * r - u < 2 ∧ -1 < j * s - v ∧ j * s - v < 1 := by
  have hu' := occurs_unique false hu (match_positions hv)
  obtain ⟨t, a, z, _, h, len⟩ := hv
  have eq : (u : ℝ) + 1 = v + 3 * j := by exact_mod_cast (show u + 1 = v + 3 * j by omega)
  have bounds := one_bound ⟨t, a, z, ‹_›, h, len⟩
  rw [slopes_add]
  exact ⟨by nlinarith [bounds.1], by nlinarith [bounds.2], bounds⟩

end
end Conjectures.KimberlingWord

open Conjectures.KimberlingWord in
theorem OMA.solution : type_of% @OMA.S_oeis_a284386.main :=
  ⟨printed_counterexamples, complementary, fun b j hj =>
    let ⟨p, hp⟩ := exists_occurs b j hj; ⟨p, hp, fun _ h => occurs_unique b h hp⟩, estimates⟩
