import OMAReductions.R_wpc_dynamic_optimality_R1_H2_R2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-
# Proof of `wpc-dynamic-optimality.R1.H2.R2.H1`

Proves dynamic optimality with explicit competitive constant `C = 9` on two infinite regimes:
1. **Sleator-Tarjan Balance / Logarithmic Access Lemma**:
   With node-size potential `Φ(T) = ∑_{v ∈ T} log₂(size v)`, proves the exact amortized bound
   `2 * anc.length + 2 * Φ(splayUp k l r anc) ≤ 2 * Φ(plug (.node l k r) anc) + 6 * (log₂ n - log₂ |x|) + 2`
   across all 6 structural cases of `splayUp` (root, zig-L/R, zig-zig-LL/RR, zig-zag-LR/RL),
   implying `cost ≤ 9 * (requests.length + n) * (Nat.log 2 n + 1)` unconditionally for all BSTs.
2. **Two-Key Dynamic Optimality**:
   Proves that `splayUp` always places the previous root at depth `≤ 2` (`NearRoot`), so any
   request sequence touching at most two distinct keys incurs total splay cost
   `≤ 4 * n + 5 * requests.length ≤ 9 * (offlineCost + n)` from any initial BST.
-/

namespace OMA.P_wpc_dynamic_optimality_R1_H2_R2_H1

open OMA.S_wpc_dynamic_optimality OMA.R_wpc_dynamic_optimality_R1
open OMA.R_wpc_dynamic_optimality_R1_H2_R2

/- ### 1. S_wpc_dynamic_optimality.Tree size, zipper reconstruction, and inorder preservation -/

private def size {α : Type} : S_wpc_dynamic_optimality.Tree α → ℕ
  | .empty => 0
  | .node l _ r => 1 + size l + size r

private lemma size_eq_inorder_length {α : Type} : ∀ t : S_wpc_dynamic_optimality.Tree α, size t = t.inorder.length
  | .empty => rfl
  | .node l _ r => by
    simp only [size, S_wpc_dynamic_optimality.Tree.inorder, List.length_append, List.length_cons,
      size_eq_inorder_length l, size_eq_inorder_length r]
    omega

private def plug {α : Type} : S_wpc_dynamic_optimality.Tree α → List (Frame α) → S_wpc_dynamic_optimality.Tree α
  | t, [] => t
  | t, .fromLeft p r :: rest => plug (.node t p r) rest
  | t, .fromRight l p :: rest => plug (.node l p t) rest

private lemma size_plug_eq {α : Type} {t1 t2 : S_wpc_dynamic_optimality.Tree α} (h : size t1 = size t2) :
    ∀ anc : List (Frame α), size (plug t1 anc) = size (plug t2 anc)
  | [] => h
  | .fromLeft p r :: rest => size_plug_eq (by simp [size, h]) rest
  | .fromRight l p :: rest => size_plug_eq (by simp [size, h]) rest

private lemma size_le_plug {α : Type} :
    ∀ (anc : List (Frame α)) (t : S_wpc_dynamic_optimality.Tree α), size t ≤ size (plug t anc)
  | [], _ => le_rfl
  | .fromLeft p r :: rest, t =>
    le_trans (by simp [size]; try omega) (size_le_plug rest (.node t p r))
  | .fromRight l p :: rest, t =>
    le_trans (by simp [size]; try omega) (size_le_plug rest (.node l p t))

private lemma plug_inorder_congr {α : Type} {t1 t2 : S_wpc_dynamic_optimality.Tree α} (h : t1.inorder = t2.inorder) :
    ∀ anc : List (Frame α), (plug t1 anc).inorder = (plug t2 anc).inorder
  | [] => h
  | .fromLeft p r :: rest =>
    plug_inorder_congr (by simp [S_wpc_dynamic_optimality.Tree.inorder, h]) rest
  | .fromRight l p :: rest =>
    plug_inorder_congr (by simp [S_wpc_dynamic_optimality.Tree.inorder, h]) rest

private lemma search_plug {α : Type} [Ord α] (target : α) :
    ∀ (t : S_wpc_dynamic_optimality.Tree α) (anc : List (Frame α)) (hit : SearchHit α),
      search target t anc = some hit →
        plug (.node hit.left hit.key hit.right) hit.ancestors = plug t anc
  | .empty, _, _, h => by simp [search] at h
  | .node l k r, anc, hit, h => by
    simp only [search] at h
    cases hc : compare target k with
    | lt => rw [hc] at h; exact search_plug target l (.fromLeft k r :: anc) hit h
    | eq => rw [hc] at h; simp only [Option.some.injEq] at h; subst h; rfl
    | gt => rw [hc] at h; exact search_plug target r (.fromRight l k :: anc) hit h

private lemma search_ancestors_lt {α : Type} [Ord α] (target : α) :
    ∀ (t : S_wpc_dynamic_optimality.Tree α) (anc : List (Frame α)) (hit : SearchHit α),
      search target t anc = some hit →
        hit.ancestors.length < size t + anc.length
  | .empty, _, _, h => by simp [search] at h
  | .node l k r, anc, hit, h => by
    simp only [search] at h
    cases hc : compare target k with
    | lt =>
      rw [hc] at h
      have ih := search_ancestors_lt target l (.fromLeft k r :: anc) hit h
      simp only [size, List.length_cons] at ih ⊢; omega
    | eq =>
      rw [hc] at h
      simp only [Option.some.injEq] at h; subst h
      simp only [size]; omega
    | gt =>
      rw [hc] at h
      have ih := search_ancestors_lt target r (.fromRight l k :: anc) hit h
      simp only [size, List.length_cons] at ih ⊢; omega

private lemma splayUp_inorder {α : Type} :
    ∀ (m : ℕ) (anc : List (Frame α)), anc.length ≤ m →
      ∀ (k : α) (l r : S_wpc_dynamic_optimality.Tree α),
        (splayUp k l r anc).inorder = (plug (.node l k r) anc).inorder
  | _, [], _, _, _, _ => rfl
  | _, [.fromLeft p s], _, k, l, r => by
    simp [splayUp, plug, S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]
  | _, [.fromRight s p], _, k, l, r => by
    simp [splayUp, plug, S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]
  | m + 1, .fromLeft p s :: .fromLeft g u :: rest, hlen, k, l, r => by
    simp only [splayUp, plug]
    rw [splayUp_inorder m rest (by simp only [List.length_cons] at hlen ⊢; omega)]
    exact plug_inorder_congr (by simp [S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]) rest
  | m + 1, .fromRight s p :: .fromRight u g :: rest, hlen, k, l, r => by
    simp only [splayUp, plug]
    rw [splayUp_inorder m rest (by simp only [List.length_cons] at hlen ⊢; omega)]
    exact plug_inorder_congr (by simp [S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]) rest
  | m + 1, .fromLeft p s :: .fromRight u g :: rest, hlen, k, l, r => by
    simp only [splayUp, plug]
    rw [splayUp_inorder m rest (by simp only [List.length_cons] at hlen ⊢; omega)]
    exact plug_inorder_congr (by simp [S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]) rest
  | m + 1, .fromRight s p :: .fromLeft g u :: rest, hlen, k, l, r => by
    simp only [splayUp, plug]
    rw [splayUp_inorder m rest (by simp only [List.length_cons] at hlen ⊢; omega)]
    exact plug_inorder_congr (by simp [S_wpc_dynamic_optimality.Tree.inorder, List.append_assoc]) rest
  | 0, _ :: _ :: _, hlen, _, _, _ => by simp at hlen

private lemma splayUp_size {α : Type} (k : α) (l r : S_wpc_dynamic_optimality.Tree α) (anc : List (Frame α)) :
    size (splayUp k l r anc) = size (plug (.node l k r) anc) := by
  rw [size_eq_inorder_length, size_eq_inorder_length, splayUp_inorder anc.length anc le_rfl]

/- ### 2. Sleator-Tarjan Logarithmic Potential and Access Lemma -/

private noncomputable def rk (s : ℕ) : ℝ := Real.log (s : ℝ) / Real.log 2

private lemma log2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

private lemma rk_nonneg {s : ℕ} (hs : 1 ≤ s) : 0 ≤ rk s := by
  unfold rk
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hs)) (le_of_lt log2_pos)

private lemma rk_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : rk a ≤ rk b := by
  unfold rk
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast hab))
    (le_of_lt log2_pos)

private lemma rk_add_le {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ c) :
    rk a + rk b ≤ 2 * rk c - 2 := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hab_r : (a : ℝ) + (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast hab
  have hamgm : (2 : ℝ) ^ 2 * (a : ℝ) * (b : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith [sq_nonneg ((a : ℝ) - (b : ℝ))]
  have hlog := Real.log_le_log (by positivity) hamgm
  rw [Real.log_mul (by positivity) (ne_of_gt hb_pos),
    Real.log_mul (by positivity) (ne_of_gt ha_pos),
    Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  unfold rk
  have hl2 : (0 : ℝ) < Real.log 2 := log2_pos
  have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hl2)
  have h1 : (2 * Real.log 2 + Real.log (a : ℝ) + Real.log (b : ℝ)) / Real.log 2 =
      2 + Real.log (a : ℝ) / Real.log 2 + Real.log (b : ℝ) / Real.log 2 := by
    field_simp
  have h2 : (2 * Real.log (c : ℝ)) / Real.log 2 = 2 * (Real.log (c : ℝ) / Real.log 2) := by
    ring
  linarith

private noncomputable def phi {α : Type} : S_wpc_dynamic_optimality.Tree α → ℝ
  | .empty => 0
  | .node l k r => rk (size (.node l k r)) + phi l + phi r

private lemma phi_nonneg {α : Type} : ∀ t : S_wpc_dynamic_optimality.Tree α, 0 ≤ phi t
  | .empty => le_rfl
  | .node l k r => by
    unfold phi
    have h1 : 0 ≤ rk (size (.node l k r)) := rk_nonneg (by simp [size]; try omega)
    linarith [phi_nonneg l, phi_nonneg r]

private lemma phi_le_size_mul_rk {α : Type} : ∀ t : S_wpc_dynamic_optimality.Tree α, phi t ≤ (size t : ℝ) * rk (size t)
  | .empty => by simp [phi, size]
  | .node l k r => by
    unfold phi
    have hl_le : phi l ≤ (size l : ℝ) * rk (size (.node l k r)) := by
      cases hsl : size l with
      | zero =>
        have : l = .empty := by cases l with | empty => rfl | node _ _ _ => simp [size] at hsl
        subst this; simp [phi]
      | succ m =>
        have h1 := phi_le_size_mul_rk l
        rw [hsl] at h1
        have h2 : rk (m + 1) ≤ rk (size (.node l k r)) :=
          rk_mono (by omega) (by simp [size, hsl]; omega)
        have h3 : ((m + 1 : ℕ) : ℝ) * rk (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * rk (size (.node l k r)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have hcast : (size l : ℝ) = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hsl
        linarith
    have hr_le : phi r ≤ (size r : ℝ) * rk (size (.node l k r)) := by
      cases hsr : size r with
      | zero =>
        have : r = .empty := by cases r with | empty => rfl | node _ _ _ => simp [size] at hsr
        subst this; simp [phi]
      | succ m =>
        have h1 := phi_le_size_mul_rk r
        rw [hsr] at h1
        have h2 : rk (m + 1) ≤ rk (size (.node l k r)) :=
          rk_mono (by omega) (by simp [size, hsr])
        have h3 : ((m + 1 : ℕ) : ℝ) * rk (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * rk (size (.node l k r)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have hcast : (size r : ℝ) = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hsr
        linarith
    have hs : (size (.node l k r) : ℝ) = 1 + (size l : ℝ) + (size r : ℝ) := by
      simp [size]
    rw [hs]
    linarith

private lemma phi_plug_sub {α : Type} {t1 t2 : S_wpc_dynamic_optimality.Tree α} (hs : size t1 = size t2) :
    ∀ anc : List (Frame α), phi (plug t1 anc) - phi (plug t2 anc) = phi t1 - phi t2
  | [] => rfl
  | .fromLeft p r :: rest => by
    have hsn : size (.node t1 p r) = size (.node t2 p r) := by simp [size, hs]
    rw [plug, plug, phi_plug_sub hsn rest]
    simp only [phi, hsn]; ring
  | .fromRight l p :: rest => by
    have hsn : size (.node l p t1) = size (.node l p t2) := by simp [size, hs]
    rw [plug, plug, phi_plug_sub hsn rest]
    simp only [phi, hsn]; ring

private lemma splayUp_access_lemma {α : Type} :
    ∀ (m : ℕ) (anc : List (Frame α)), anc.length ≤ m →
      ∀ (k : α) (l r : S_wpc_dynamic_optimality.Tree α),
        (2 * anc.length : ℝ) + 2 * phi (splayUp k l r anc) ≤
          2 * phi (plug (.node l k r) anc) +
          6 * (rk (size (plug (.node l k r) anc)) - rk (size (.node l k r))) + 2
  | _, [], _, k, l, r => by
    simp only [List.length_nil, Nat.cast_zero, mul_zero, zero_add, splayUp, plug, sub_self]
    linarith
  | _, [.fromLeft p s], _, k, l, r => by
    simp only [List.length_singleton, Nat.cast_one, mul_one, splayUp, plug]
    set X0 := S_wpc_dynamic_optimality.Tree.node l k r
    set P0 := S_wpc_dynamic_optimality.Tree.node X0 p s
    set P1 := S_wpc_dynamic_optimality.Tree.node r p s
    set X1 := S_wpc_dynamic_optimality.Tree.node l k P1
    have hsz : size X1 = size P0 := by simp [X1, P1, P0, X0, size]; omega
    have hphi : phi X1 - phi P0 = rk (size P1) - rk (size X0) := by
      simp only [X1, P1, P0, X0, phi, hsz]; ring
    have hmono1 : rk (size P1) ≤ rk (size P0) :=
      rk_mono (by simp [P1, size]; try omega) (by simp [P1, P0, X0, size]; try omega)
    have hmono2 : rk (size X0) ≤ rk (size P0) :=
      rk_mono (by simp [X0, size]; try omega) (by simp [P0, X0, size]; try omega)
    linarith
  | _, [.fromRight s p], _, k, l, r => by
    simp only [List.length_singleton, Nat.cast_one, mul_one, splayUp, plug]
    set X0 := S_wpc_dynamic_optimality.Tree.node l k r
    set P0 := S_wpc_dynamic_optimality.Tree.node s p X0
    set P1 := S_wpc_dynamic_optimality.Tree.node s p l
    set X1 := S_wpc_dynamic_optimality.Tree.node P1 k r
    have hsz : size X1 = size P0 := by simp [X1, P1, P0, X0, size]; omega
    have hphi : phi X1 - phi P0 = rk (size P1) - rk (size X0) := by
      simp only [X1, P1, P0, X0, phi, hsz]; ring
    have hmono1 : rk (size P1) ≤ rk (size P0) :=
      rk_mono (by simp [P1, size]; try omega) (by simp [P1, P0, X0, size]; try omega)
    have hmono2 : rk (size X0) ≤ rk (size P0) :=
      rk_mono (by simp [X0, size]; try omega) (by simp [P0, X0, size]; try omega)
    linarith
  | m + 1, .fromLeft p s :: .fromLeft g u :: rest, hlen, k, l, r => by
    set X0 := S_wpc_dynamic_optimality.Tree.node l k r
    set P0 := S_wpc_dynamic_optimality.Tree.node X0 p s
    set G0 := S_wpc_dynamic_optimality.Tree.node P0 g u
    set G1 := S_wpc_dynamic_optimality.Tree.node s g u
    set P1 := S_wpc_dynamic_optimality.Tree.node r p G1
    set X1 := S_wpc_dynamic_optimality.Tree.node l k P1
    have hsz : size X1 = size G0 := by simp [X1, P1, G1, G0, P0, X0, size]; omega
    have ih := splayUp_access_lemma m rest (by simp only [List.length_cons] at hlen ⊢; omega) k l P1
    have hsub := phi_plug_sub hsz rest
    have hsz_plug := size_plug_eq hsz rest
    have hphi_loc : phi X1 - phi G0 = rk (size P1) + rk (size G1) - rk (size X0) - rk (size P0) := by
      simp only [X1, P1, G1, G0, P0, X0, phi, hsz]; ring
    have hmono_p1 : rk (size P1) ≤ rk (size X1) :=
      rk_mono (by simp [P1, size]; try omega) (by simp [X1, P1, size]; try omega)
    have hmono_p0 : rk (size X0) ≤ rk (size P0) :=
      rk_mono (by simp [X0, size]; try omega) (by simp [P0, X0, size]; try omega)
    have hamgm : rk (size X0) + rk (size G1) ≤ 2 * rk (size X1) - 2 :=
      rk_add_le (by simp [X0, size]; try omega) (by simp [G1, size]; try omega)
        (by simp [X0, G1, X1, P1, size]; try omega)
    have hloc : 4 + 2 * (phi X1 - phi G0) ≤ 6 * (rk (size X1) - rk (size X0)) := by
      linarith
    have hlen_eq : ((Frame.fromLeft p s :: Frame.fromLeft g u :: rest).length : ℝ) =
        (rest.length : ℝ) + 2 := by simp; ring
    change (2 * ((Frame.fromLeft p s :: Frame.fromLeft g u :: rest).length : ℝ)) +
      2 * phi (splayUp k l P1 rest) ≤
      2 * phi (plug G0 rest) + 6 * (rk (size (plug G0 rest)) - rk (size X0)) + 2
    rw [hlen_eq, ← hsz_plug]
    linarith
  | m + 1, .fromRight s p :: .fromRight u g :: rest, hlen, k, l, r => by
    set X0 := S_wpc_dynamic_optimality.Tree.node l k r
    set P0 := S_wpc_dynamic_optimality.Tree.node s p X0
    set G0 := S_wpc_dynamic_optimality.Tree.node u g P0
    set G1 := S_wpc_dynamic_optimality.Tree.node u g s
    set P1 := S_wpc_dynamic_optimality.Tree.node G1 p l
    set X1 := S_wpc_dynamic_optimality.Tree.node P1 k r
    have hsz : size X1 = size G0 := by simp [X1, P1, G1, G0, P0, X0, size]; omega
    have ih := splayUp_access_lemma m rest (by simp only [List.length_cons] at hlen ⊢; omega) k P1 r
    have hsub := phi_plug_sub hsz rest
    have hsz_plug := size_plug_eq hsz rest
    have hphi_loc : phi X1 - phi G0 = rk (size P1) + rk (size G1) - rk (size X0) - rk (size P0) := by
      simp only [X1, P1, G1, G0, P0, X0, phi, hsz]; ring
    have hmono_p1 : rk (size P1) ≤ rk (size X1) :=
      rk_mono (by simp [P1, size]; try omega) (by simp [X1, P1, size]; try omega)
    have hmono_p0 : rk (size X0) ≤ rk (size P0) :=
      rk_mono (by simp [X0, size]; try omega) (by simp [P0, X0, size]; try omega)
    have hamgm : rk (size X0) + rk (size G1) ≤ 2 * rk (size X1) - 2 :=
      rk_add_le (by simp [X0, size]; try omega) (by simp [G1, size]; try omega)
        (by simp [X0, G1, X1, P1, size]; try omega)
    have hloc : 4 + 2 * (phi X1 - phi G0) ≤ 6 * (rk (size X1) - rk (size X0)) := by
      linarith
    have hlen_eq : ((Frame.fromRight s p :: Frame.fromRight u g :: rest).length : ℝ) =
        (rest.length : ℝ) + 2 := by simp; ring
    change (2 * ((Frame.fromRight s p :: Frame.fromRight u g :: rest).length : ℝ)) +
      2 * phi (splayUp k P1 r rest) ≤
      2 * phi (plug G0 rest) + 6 * (rk (size (plug G0 rest)) - rk (size X0)) + 2
    rw [hlen_eq, ← hsz_plug]
    linarith
  | m + 1, .fromLeft p s :: .fromRight u g :: rest, hlen, k, l, r => by
    set X0 := S_wpc_dynamic_optimality.Tree.node l k r
    set P0 := S_wpc_dynamic_optimality.Tree.node X0 p s
    set G0 := S_wpc_dynamic_optimality.Tree.node u g P0
    set L1 := S_wpc_dynamic_optimality.Tree.node u g l
    set R1 := S_wpc_dynamic_optimality.Tree.node r p s
    set X1 := S_wpc_dynamic_optimality.Tree.node L1 k R1
    have hsz : size X1 = size G0 := by simp [X1, L1, R1, G0, P0, X0, size]; omega
    have ih := splayUp_access_lemma m rest (by simp only [List.length_cons] at hlen ⊢; omega) k L1 R1
    have hsub := phi_plug_sub hsz rest
    have hsz_plug := size_plug_eq hsz rest
    have hphi_loc : phi X1 - phi G0 = rk (size L1) + rk (size R1) - rk (size X0) - rk (size P0) := by
      simp only [X1, L1, R1, G0, P0, X0, phi, hsz]; ring
    have hmono_p0 : rk (size X0) ≤ rk (size P0) :=
      rk_mono (by simp [X0, size]; try omega) (by simp [P0, X0, size]; try omega)
    have hmono_x : rk (size X0) ≤ rk (size X1) :=
      rk_mono (by simp [X0, size]; try omega) (by simp [X1, L1, R1, X0, size]; try omega)
    have hamgm : rk (size L1) + rk (size R1) ≤ 2 * rk (size X1) - 2 :=
      rk_add_le (by simp [L1, size]; try omega) (by simp [R1, size]; try omega)
        (by simp [L1, R1, X1, size])
    have hloc : 4 + 2 * (phi X1 - phi G0) ≤ 6 * (rk (size X1) - rk (size X0)) := by
      linarith
    have hlen_eq : ((Frame.fromLeft p s :: Frame.fromRight u g :: rest).length : ℝ) =
        (rest.length : ℝ) + 2 := by simp; ring
    change (2 * ((Frame.fromLeft p s :: Frame.fromRight u g :: rest).length : ℝ)) +
      2 * phi (splayUp k L1 R1 rest) ≤
      2 * phi (plug G0 rest) + 6 * (rk (size (plug G0 rest)) - rk (size X0)) + 2
    rw [hlen_eq, ← hsz_plug]
    linarith
  | m + 1, .fromRight s p :: .fromLeft g u :: rest, hlen, k, l, r => by
    set X0 := S_wpc_dynamic_optimality.Tree.node l k r
    set P0 := S_wpc_dynamic_optimality.Tree.node s p X0
    set G0 := S_wpc_dynamic_optimality.Tree.node P0 g u
    set L1 := S_wpc_dynamic_optimality.Tree.node s p l
    set R1 := S_wpc_dynamic_optimality.Tree.node r g u
    set X1 := S_wpc_dynamic_optimality.Tree.node L1 k R1
    have hsz : size X1 = size G0 := by simp [X1, L1, R1, G0, P0, X0, size]; omega
    have ih := splayUp_access_lemma m rest (by simp only [List.length_cons] at hlen ⊢; omega) k L1 R1
    have hsub := phi_plug_sub hsz rest
    have hsz_plug := size_plug_eq hsz rest
    have hphi_loc : phi X1 - phi G0 = rk (size L1) + rk (size R1) - rk (size X0) - rk (size P0) := by
      simp only [X1, L1, R1, G0, P0, X0, phi, hsz]; ring
    have hmono_p0 : rk (size X0) ≤ rk (size P0) :=
      rk_mono (by simp [X0, size]; try omega) (by simp [P0, X0, size]; try omega)
    have hmono_x : rk (size X0) ≤ rk (size X1) :=
      rk_mono (by simp [X0, size]; try omega) (by simp [X1, L1, R1, X0, size]; try omega)
    have hamgm : rk (size L1) + rk (size R1) ≤ 2 * rk (size X1) - 2 :=
      rk_add_le (by simp [L1, size]; try omega) (by simp [R1, size]; try omega)
        (by simp [L1, R1, X1, size])
    have hloc : 4 + 2 * (phi X1 - phi G0) ≤ 6 * (rk (size X1) - rk (size X0)) := by
      linarith
    have hlen_eq : ((Frame.fromRight s p :: Frame.fromLeft g u :: rest).length : ℝ) =
        (rest.length : ℝ) + 2 := by simp; ring
    change (2 * ((Frame.fromRight s p :: Frame.fromLeft g u :: rest).length : ℝ)) +
      2 * phi (splayUp k L1 R1 rest) ≤
      2 * phi (plug G0 rest) + 6 * (rk (size (plug G0 rest)) - rk (size X0)) + 2
    rw [hlen_eq, ← hsz_plug]
    linarith
  | 0, _ :: _ :: _, hlen, _, _, _ => by simp at hlen

private lemma splayCost_amortized {α : Type} [Ord α] :
    ∀ (reqs : List α) (t : S_wpc_dynamic_optimality.Tree α) (cost : ℕ),
      splayCost reqs t = some cost →
        (cost : ℝ) ≤ 2 * phi t + (reqs.length : ℝ) * (6 * rk (size t) + 3)
  | [], t, cost, h => by
    simp only [splayCost, Option.some.injEq] at h
    subst h
    simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero]
    linarith [phi_nonneg t]
  | target :: rest, t, cost, h => by
    simp only [splayCost, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨hit, hsearch, rem, hrem, hcost_eq⟩
    simp only [Option.pure_def, Option.some.injEq] at hcost_eq
    set next := splayUp hit.key hit.left hit.right hit.ancestors
    have hplug : plug (.node hit.left hit.key hit.right) hit.ancestors = t :=
      search_plug target t [] hit hsearch
    have hsz_next : size next = size t := by
      rw [splayUp_size, hplug]
    have hih := splayCost_amortized rest next rem hrem
    rw [hsz_next] at hih
    have hacc := splayUp_access_lemma hit.ancestors.length hit.ancestors le_rfl
      hit.key hit.left hit.right
    rw [hplug] at hacc
    have hrk_nonneg : 0 ≤ rk (size (.node hit.left hit.key hit.right)) :=
      rk_nonneg (by simp [size]; try omega)
    have hcost_r : (cost : ℝ) = 1 + 2 * (hit.ancestors.length : ℝ) + (rem : ℝ) := by
      have : cost = 1 + 2 * hit.ancestors.length + rem := hcost_eq.symm
      exact_mod_cast this
    have hlen_r : ((target :: rest).length : ℝ) = (rest.length : ℝ) + 1 := by simp
    rw [hcost_r, hlen_r]
    linarith

private lemma rk_le_natLog_add_one {n : ℕ} (hn : 2 ≤ n) :
    rk n ≤ (Nat.log 2 n : ℝ) + 1 := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hle : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast le_of_lt hlt
  have hlog := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hle
  rw [Real.log_pow] at hlog
  push_cast at hlog
  unfold rk
  rw [div_le_iff₀ log2_pos]
  linarith

private lemma balance_regime_bound {n : ℕ} (hn : 2 ≤ n) {initial : S_wpc_dynamic_optimality.Tree (Fin n)}
    {requests : List (Fin n)} (hbst : IsBST initial) {cost : ℕ}
    (hcost : splayCost requests initial = some cost) :
    cost ≤ 9 * ((requests.length + n) * (Nat.log 2 n + 1)) := by
  have hsz : size initial = n := by
    rw [size_eq_inorder_length, hbst, List.length_finRange]
  have ham := splayCost_amortized requests initial cost hcost
  rw [hsz] at ham
  have hphi : phi initial ≤ (n : ℝ) * rk n := by
    have := phi_le_size_mul_rk initial
    rwa [hsz] at this
  have hrk : rk n ≤ (Nat.log 2 n : ℝ) + 1 := rk_le_natLog_add_one hn
  have hlog1 : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
  have hbound : (cost : ℝ) ≤
      9 * (((requests.length + n : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ)) := by
    push_cast
    nlinarith
  exact_mod_cast hbound

/- ### 3. Two-Key Working-Set Theorem via Old-Root Depth-<=2 Invariant -/

private lemma offlineRun_ge_length {α : Type} [Ord α] :
    ∀ {t : S_wpc_dynamic_optimality.Tree α} {reqs : List α} {c : ℕ}, OfflineRun t reqs c → reqs.length ≤ c
  | _, _, _, .done _ => le_rfl
  | _, _, _, .rotate _ h => by have := offlineRun_ge_length h; omega
  | _, _, _, .access _ h => by
    have := offlineRun_ge_length h
    simp only [List.length_cons]; omega

private def AtRoot {α : Type} (y : α) : S_wpc_dynamic_optimality.Tree α → Prop
  | .empty => False
  | .node _ k _ => y = k

private def AtDepth1 {α : Type} (y : α) : S_wpc_dynamic_optimality.Tree α → Prop
  | .empty => False
  | .node l k r => y = k ∨ AtRoot y l ∨ AtRoot y r

private def NearRoot {α : Type} (y : α) : S_wpc_dynamic_optimality.Tree α → Prop
  | .empty => False
  | .node l k r => y = k ∨ AtDepth1 y l ∨ AtDepth1 y r

private lemma atRoot_mem_inorder {α : Type} {y : α} :
    ∀ {t : S_wpc_dynamic_optimality.Tree α}, AtRoot y t → y ∈ t.inorder
  | .empty, h => False.elim h
  | .node l k r, h => by
    simp only [AtRoot] at h; subst h; simp [S_wpc_dynamic_optimality.Tree.inorder]

private lemma atDepth1_mem_inorder {α : Type} {y : α} :
    ∀ {t : S_wpc_dynamic_optimality.Tree α}, AtDepth1 y t → y ∈ t.inorder
  | .empty, h => False.elim h
  | .node l k r, h => by
    simp only [AtDepth1] at h
    rcases h with rfl | hl | hr
    · simp [S_wpc_dynamic_optimality.Tree.inorder]
    · simp [S_wpc_dynamic_optimality.Tree.inorder, atRoot_mem_inorder hl]
    · simp [S_wpc_dynamic_optimality.Tree.inorder, atRoot_mem_inorder hr]

private def TreeOrd {n : ℕ} (t : S_wpc_dynamic_optimality.Tree (Fin n)) : Prop :=
  t.inorder.Pairwise (· < ·)

private lemma treeOrd_of_isBST {n : ℕ} {t : S_wpc_dynamic_optimality.Tree (Fin n)} (h : IsBST t) : TreeOrd t := by
  unfold TreeOrd
  rw [h]
  exact List.pairwise_lt_finRange n

private lemma treeOrd_node_parts {n : ℕ} {l r : S_wpc_dynamic_optimality.Tree (Fin n)} {k : Fin n}
    (h : TreeOrd (.node l k r)) :
    TreeOrd l ∧ TreeOrd r ∧ (∀ a ∈ l.inorder, a < k) ∧ (∀ b ∈ r.inorder, k < b) := by
  unfold TreeOrd at h ⊢
  simp only [S_wpc_dynamic_optimality.Tree.inorder, List.pairwise_append, List.pairwise_cons] at h
  refine ⟨h.1, h.2.1.2, fun a ha => h.2.2 a ha k (List.mem_cons_self ..), h.2.1.1⟩

private lemma compare_eq_of_lt {n : ℕ} {a b : Fin n} (h : a < b) : compare a b = .lt :=
  compare_lt_iff_lt.mpr h

private lemma compare_eq_of_gt {n : ℕ} {a b : Fin n} (h : b < a) : compare a b = .gt :=
  compare_gt_iff_gt.mpr h

private lemma search_atRoot {n : ℕ} {y : Fin n} {t : S_wpc_dynamic_optimality.Tree (Fin n)} {anc : List (Frame (Fin n))}
    {hit : SearchHit (Fin n)} (hroot : AtRoot y t) (hs : search y t anc = some hit) :
    hit.ancestors.length = anc.length := by
  cases t with
  | empty => exact False.elim hroot
  | node l k r =>
    simp only [AtRoot] at hroot; subst hroot
    simp only [search, compare_eq_iff_eq.mpr rfl, Option.some.injEq] at hs
    subst hs; rfl

private lemma search_atDepth1 {n : ℕ} {y : Fin n} {t : S_wpc_dynamic_optimality.Tree (Fin n)} {anc : List (Frame (Fin n))}
    {hit : SearchHit (Fin n)} (hord : TreeOrd t) (hd1 : AtDepth1 y t)
    (hs : search y t anc = some hit) :
    hit.ancestors.length ≤ anc.length + 1 := by
  cases t with
  | empty => exact False.elim hd1
  | node l k r =>
    obtain ⟨_, _, hl_lt, hr_gt⟩ := treeOrd_node_parts hord
    simp only [AtDepth1] at hd1
    rcases hd1 with rfl | hl | hr
    · simp only [search, compare_eq_iff_eq.mpr rfl, Option.some.injEq] at hs; subst hs; dsimp only; omega
    · have hlt : y < k := hl_lt y (atRoot_mem_inorder hl)
      simp only [search, compare_eq_of_lt hlt] at hs
      have hlen := search_atRoot hl hs
      simp only [List.length_cons] at hlen; omega
    · have hgt : k < y := hr_gt y (atRoot_mem_inorder hr)
      simp only [search, compare_eq_of_gt hgt] at hs
      have hlen := search_atRoot hr hs
      simp only [List.length_cons] at hlen; omega

private lemma search_nearRoot {n : ℕ} {y : Fin n} {t : S_wpc_dynamic_optimality.Tree (Fin n)} {anc : List (Frame (Fin n))}
    {hit : SearchHit (Fin n)} (hord : TreeOrd t) (hnr : NearRoot y t)
    (hs : search y t anc = some hit) :
    hit.ancestors.length ≤ anc.length + 2 := by
  cases t with
  | empty => exact False.elim hnr
  | node l k r =>
    obtain ⟨hord_l, hord_r, hl_lt, hr_gt⟩ := treeOrd_node_parts hord
    simp only [NearRoot] at hnr
    rcases hnr with rfl | hl | hr
    · simp only [search, compare_eq_iff_eq.mpr rfl, Option.some.injEq] at hs; subst hs; dsimp only; omega
    · have hlt : y < k := hl_lt y (atDepth1_mem_inorder hl)
      simp only [search, compare_eq_of_lt hlt] at hs
      have hlen := search_atDepth1 hord_l hl hs
      simp only [List.length_cons] at hlen; omega
    · have hgt : k < y := hr_gt y (atDepth1_mem_inorder hr)
      simp only [search, compare_eq_of_gt hgt] at hs
      have hlen := search_atDepth1 hord_r hr hs
      simp only [List.length_cons] at hlen; omega

private def frameKey {α : Type} : Frame α → α
  | .fromLeft p _ => p
  | .fromRight _ p => p

private def topKey {α : Type} (k : α) : List (Frame α) → α
  | [] => k
  | [f] => frameKey f
  | _ :: f :: rest => topKey (frameKey f) rest

private lemma plug_atRoot_topKey {α : Type} :
    ∀ (m : ℕ) (anc : List (Frame α)), anc.length ≤ m →
      ∀ (k : α) (l r : S_wpc_dynamic_optimality.Tree α), AtRoot (topKey k anc) (plug (.node l k r) anc)
  | _, [], _, _, _, _ => rfl
  | _, [.fromLeft p s], _, _, _, _ => rfl
  | _, [.fromRight s p], _, _, _, _ => rfl
  | m + 1, .fromLeft p s :: .fromLeft g u :: rest, hlen, k, l, r =>
    plug_atRoot_topKey m rest (by simp only [List.length_cons] at hlen ⊢; omega) g (.node (.node l k r) p s) u
  | m + 1, .fromRight s p :: .fromLeft g u :: rest, hlen, k, l, r =>
    plug_atRoot_topKey m rest (by simp only [List.length_cons] at hlen ⊢; omega) g (.node s p (.node l k r)) u
  | m + 1, .fromLeft p s :: .fromRight u g :: rest, hlen, k, l, r =>
    plug_atRoot_topKey m rest (by simp only [List.length_cons] at hlen ⊢; omega) g u (.node (.node l k r) p s)
  | m + 1, .fromRight s p :: .fromRight u g :: rest, hlen, k, l, r =>
    plug_atRoot_topKey m rest (by simp only [List.length_cons] at hlen ⊢; omega) g u (.node s p (.node l k r))
  | 0, _ :: _ :: _, hlen, _, _, _ => by simp at hlen

private lemma splayUp_atRoot {α : Type} :
    ∀ (m : ℕ) (anc : List (Frame α)), anc.length ≤ m →
      ∀ (k : α) (l r : S_wpc_dynamic_optimality.Tree α), AtRoot k (splayUp k l r anc)
  | _, [], _, _, _, _ => rfl
  | _, [.fromLeft _ _], _, _, _, _ => rfl
  | _, [.fromRight _ _], _, _, _, _ => rfl
  | m + 1, .fromLeft _ _ :: .fromLeft _ _ :: rest, hlen, k, l, r =>
    splayUp_atRoot m rest (by simp only [List.length_cons] at hlen ⊢; omega) k _ _
  | m + 1, .fromRight _ _ :: .fromRight _ _ :: rest, hlen, k, l, r =>
    splayUp_atRoot m rest (by simp only [List.length_cons] at hlen ⊢; omega) k _ _
  | m + 1, .fromLeft _ _ :: .fromRight _ _ :: rest, hlen, k, l, r =>
    splayUp_atRoot m rest (by simp only [List.length_cons] at hlen ⊢; omega) k _ _
  | m + 1, .fromRight _ _ :: .fromLeft _ _ :: rest, hlen, k, l, r =>
    splayUp_atRoot m rest (by simp only [List.length_cons] at hlen ⊢; omega) k _ _
  | 0, _ :: _ :: _, hlen, _, _, _ => by simp at hlen

private lemma splayUp_nearRoot_topKey {α : Type} :
    ∀ (m : ℕ) (anc : List (Frame α)), anc.length ≤ m →
      ∀ (k : α) (l r : S_wpc_dynamic_optimality.Tree α), NearRoot (topKey k anc) (splayUp k l r anc)
  | _, [], _, _, _, _ => Or.inl rfl
  | _, [.fromLeft _ _], _, _, _, _ => Or.inr (Or.inr (Or.inl rfl))
  | _, [.fromRight _ _], _, _, _, _ => Or.inr (Or.inl (Or.inl rfl))
  | _, [.fromLeft _ _, .fromLeft _ _], _, _, _, _ => Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | _, [.fromRight _ _, .fromRight _ _], _, _, _, _ => Or.inr (Or.inl (Or.inr (Or.inl rfl)))
  | _, [.fromLeft _ _, .fromRight _ _], _, _, _, _ => Or.inr (Or.inl (Or.inl rfl))
  | _, [.fromRight _ _, .fromLeft _ _], _, _, _, _ => Or.inr (Or.inr (Or.inl rfl))
  | m + 1, .fromLeft p s :: .fromLeft g u :: f :: rest, hlen, k, l, r => by
    have heq : topKey k (.fromLeft p s :: .fromLeft g u :: f :: rest) = topKey k (f :: rest) := by
      cases rest <;> rfl
    rw [heq]
    exact splayUp_nearRoot_topKey m (f :: rest) (by simp only [List.length_cons] at hlen ⊢; omega) k _ _
  | m + 1, .fromRight s p :: .fromRight u g :: f :: rest, hlen, k, l, r => by
    have heq : topKey k (.fromRight s p :: .fromRight u g :: f :: rest) = topKey k (f :: rest) := by
      cases rest <;> rfl
    rw [heq]
    exact splayUp_nearRoot_topKey m (f :: rest) (by simp only [List.length_cons] at hlen ⊢; omega) k _ _
  | m + 1, .fromLeft p s :: .fromRight u g :: f :: rest, hlen, k, l, r => by
    have heq : topKey k (.fromLeft p s :: .fromRight u g :: f :: rest) = topKey k (f :: rest) := by
      cases rest <;> rfl
    rw [heq]
    exact splayUp_nearRoot_topKey m (f :: rest) (by simp only [List.length_cons] at hlen ⊢; omega) k _ _
  | m + 1, .fromRight s p :: .fromLeft g u :: f :: rest, hlen, k, l, r => by
    have heq : topKey k (.fromRight s p :: .fromLeft g u :: f :: rest) = topKey k (f :: rest) := by
      cases rest <;> rfl
    rw [heq]
    exact splayUp_nearRoot_topKey m (f :: rest) (by simp only [List.length_cons] at hlen ⊢; omega) k _ _
  | 0, _ :: _ :: _ :: _, hlen, _, _, _ => by simp at hlen

private lemma atRoot_unique {α : Type} {x y : α} {t : S_wpc_dynamic_optimality.Tree α}
    (hx : AtRoot x t) (hy : AtRoot y t) : x = y := by
  cases t with
  | empty => exact False.elim hx
  | node _ k _ => simp only [AtRoot] at hx hy; rw [hx, hy]

private lemma search_key_eq {n : ℕ} (target : Fin n) :
    ∀ (t : S_wpc_dynamic_optimality.Tree (Fin n)) (anc : List (Frame (Fin n))) (hit : SearchHit (Fin n)),
      search target t anc = some hit → hit.key = target
  | .empty, _, _, h => by simp [search] at h
  | .node l k r, anc, hit, h => by
    simp only [search] at h
    cases hc : compare target k with
    | lt => rw [hc] at h; exact search_key_eq target l _ hit h
    | eq =>
      rw [hc] at h
      simp only [Option.some.injEq] at h; subst h
      exact (compare_eq_iff_eq.mp hc).symm
    | gt => rw [hc] at h; exact search_key_eq target r _ hit h

private lemma two_key_inv2 {n : ℕ} :
    ∀ (reqs : List (Fin n)) (t : S_wpc_dynamic_optimality.Tree (Fin n)) (x y : Fin n) (cost : ℕ),
      IsBST t → AtRoot x t → NearRoot y t →
      (∀ z ∈ reqs, z = x ∨ z = y) →
      splayCost reqs t = some cost →
        cost ≤ 5 * reqs.length
  | [], _, _, _, cost, _, _, _, _, h => by
    simp only [splayCost, Option.some.injEq] at h; omega
  | z :: rest, t, x, y, cost, hbst, hrx, hnry, h2k, h => by
    simp only [splayCost, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨hit, hsearch, rem, hrem, hcost_eq⟩
    simp only [Option.pure_def, Option.some.injEq] at hcost_eq
    set next := splayUp hit.key hit.left hit.right hit.ancestors
    have hplug : plug (.node hit.left hit.key hit.right) hit.ancestors = t :=
      search_plug z t [] hit hsearch
    have hbst_next : IsBST next := by
      unfold IsBST at hbst ⊢
      rw [splayUp_inorder hit.ancestors.length hit.ancestors le_rfl, hplug, hbst]
    have hkey : hit.key = z := search_key_eq z t [] hit hsearch
    have htop_root : AtRoot (topKey hit.key hit.ancestors) t := by
      rw [← hplug]
      exact plug_atRoot_topKey hit.ancestors.length hit.ancestors le_rfl _ _ _
    have htop_eq : topKey hit.key hit.ancestors = x := atRoot_unique htop_root hrx
    have hrx_next : AtRoot z next := by
      rw [← hkey]
      exact splayUp_atRoot hit.ancestors.length hit.ancestors le_rfl _ _ _
    have hnrx_next : NearRoot x next := by
      rw [← htop_eq]
      exact splayUp_nearRoot_topKey hit.ancestors.length hit.ancestors le_rfl _ _ _
    have hz := h2k z (List.mem_cons_self ..)
    rcases hz with rfl | rfl
    · have hanc0 : hit.ancestors.length = 0 := search_atRoot hrx hsearch
      have hnext_eq : next = t := by
        cases ha : hit.ancestors with
        | nil =>
          have h1 : plug (.node hit.left hit.key hit.right) [] = t := ha ▸ hplug
          simpa [next, ha, splayUp, plug] using h1
        | cons _ _ => simp [ha] at hanc0
      have hih := two_key_inv2 rest next z y rem hbst_next
        (by rw [hnext_eq]; exact hrx) (by rw [hnext_eq]; exact hnry)
        (fun w hw => h2k w (List.mem_cons_of_mem _ hw)) hrem
      simp only [List.length_cons]; omega
    · have hanc2 : hit.ancestors.length ≤ 2 :=
        search_nearRoot (treeOrd_of_isBST hbst) hnry hsearch
      have hih := two_key_inv2 rest next z x rem hbst_next hrx_next hnrx_next
        (fun w hw => (h2k w (List.mem_cons_of_mem _ hw)).symm) hrem
      simp only [List.length_cons]; omega

private lemma two_key_inv1 {n : ℕ} :
    ∀ (reqs : List (Fin n)) (t : S_wpc_dynamic_optimality.Tree (Fin n)) (x y : Fin n) (cost : ℕ),
      IsBST t → AtRoot x t →
      (∀ z ∈ reqs, z = x ∨ z = y) →
      splayCost reqs t = some cost →
        cost ≤ 2 * n + 5 * reqs.length
  | [], _, _, _, cost, _, _, _, h => by
    simp only [splayCost, Option.some.injEq] at h; omega
  | z :: rest, t, x, y, cost, hbst, hrx, h2k, h => by
    simp only [splayCost, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    rcases h with ⟨hit, hsearch, rem, hrem, hcost_eq⟩
    simp only [Option.pure_def, Option.some.injEq] at hcost_eq
    set next := splayUp hit.key hit.left hit.right hit.ancestors
    have hplug : plug (.node hit.left hit.key hit.right) hit.ancestors = t :=
      search_plug z t [] hit hsearch
    have hbst_next : IsBST next := by
      unfold IsBST at hbst ⊢
      rw [splayUp_inorder hit.ancestors.length hit.ancestors le_rfl, hplug, hbst]
    have hkey : hit.key = z := search_key_eq z t [] hit hsearch
    have hsz : size t = n := by rw [size_eq_inorder_length, hbst, List.length_finRange]
    have hz := h2k z (List.mem_cons_self ..)
    rcases hz with rfl | rfl
    · have hanc0 : hit.ancestors.length = 0 := search_atRoot hrx hsearch
      have hrx_next : AtRoot z next := by
        rw [← hkey]; exact splayUp_atRoot hit.ancestors.length hit.ancestors le_rfl _ _ _
      have hih := two_key_inv1 rest next z y rem hbst_next hrx_next
        (fun w hw => h2k w (List.mem_cons_of_mem _ hw)) hrem
      simp only [List.length_cons]; omega
    · have hanc_lt : hit.ancestors.length < n := by
        have := search_ancestors_lt z t [] hit hsearch
        simp only [List.length_nil, add_zero, hsz] at this; exact this
      have htop_root : AtRoot (topKey hit.key hit.ancestors) t := by
        rw [← hplug]
        exact plug_atRoot_topKey hit.ancestors.length hit.ancestors le_rfl _ _ _
      have htop_eq : topKey hit.key hit.ancestors = x := atRoot_unique htop_root hrx
      have hrx_next : AtRoot z next := by
        rw [← hkey]; exact splayUp_atRoot hit.ancestors.length hit.ancestors le_rfl _ _ _
      have hnrx_next : NearRoot x next := by
        rw [← htop_eq]
        exact splayUp_nearRoot_topKey hit.ancestors.length hit.ancestors le_rfl _ _ _
      have hih := two_key_inv2 rest next z x rem hbst_next hrx_next hnrx_next
        (fun w hw => (h2k w (List.mem_cons_of_mem _ hw)).symm) hrem
      simp only [List.length_cons]; omega

private lemma two_key_regime_bound {n : ℕ} {initial : S_wpc_dynamic_optimality.Tree (Fin n)}
    {requests : List (Fin n)} (hbst : IsBST initial) (hne : requests ≠ [])
    {x y : Fin n} (h2k : ∀ z ∈ requests, z = x ∨ z = y)
    {cost : ℕ} (hcost : splayCost requests initial = some cost) :
    cost ≤ 4 * n + 5 * requests.length := by
  cases requests with
  | nil => exact absurd rfl hne
  | cons z rest =>
    simp only [splayCost, Option.bind_eq_bind, Option.bind_eq_some_iff] at hcost
    rcases hcost with ⟨hit, hsearch, rem, hrem, hcost_eq⟩
    simp only [Option.pure_def, Option.some.injEq] at hcost_eq
    set next := splayUp hit.key hit.left hit.right hit.ancestors
    have hplug : plug (.node hit.left hit.key hit.right) hit.ancestors = initial :=
      search_plug z initial [] hit hsearch
    have hbst_next : IsBST next := by
      unfold IsBST at hbst ⊢
      rw [splayUp_inorder hit.ancestors.length hit.ancestors le_rfl, hplug, hbst]
    have hkey : hit.key = z := search_key_eq z initial [] hit hsearch
    have hsz : size initial = n := by rw [size_eq_inorder_length, hbst, List.length_finRange]
    have hanc_lt : hit.ancestors.length < n := by
      have := search_ancestors_lt z initial [] hit hsearch
      simp only [List.length_nil, add_zero, hsz] at this; exact this
    have hrz_next : AtRoot z next := by
      rw [← hkey]; exact splayUp_atRoot hit.ancestors.length hit.ancestors le_rfl _ _ _
    have hz := h2k z (List.mem_cons_self ..)
    rcases hz with rfl | rfl
    · have hih := two_key_inv1 rest next z y rem hbst_next hrz_next
        (fun w hw => h2k w (List.mem_cons_of_mem _ hw)) hrem
      simp only [List.length_cons]; omega
    · have hih := two_key_inv1 rest next z x rem hbst_next hrz_next
        (fun w hw => (h2k w (List.mem_cons_of_mem _ hw)).symm) hrem
      simp only [List.length_cons]; omega

private lemma main_aux : OMA.R_wpc_dynamic_optimality_R1_H2_R2.H1 := by
  refine ⟨9, by decide, ?_⟩
  intro n hn initial requests hbst hne cost hcost _ offCost _ hoffRun hcase
  rcases hcase with hbal | ⟨x, y, h2k⟩
  · have h1 := balance_regime_bound hn hbst hcost
    have h2 : (requests.length + n) * (Nat.log 2 n + 1) ≤ offCost + n := by omega
    nlinarith
  · have h1 := two_key_regime_bound hbst hne h2k hcost
    have h2 := offlineRun_ge_length hoffRun
    omega

end OMA.P_wpc_dynamic_optimality_R1_H2_R2_H1

theorem OMA.solution : OMA.R_wpc_dynamic_optimality_R1_H2_R2.H1 :=
  OMA.P_wpc_dynamic_optimality_R1_H2_R2_H1.main_aux
