import OMAStatements.S_oeis_a264123
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Compact transfer-matrix proof of OEIS A264123

Computes the 378 reachable bitmask states via 3 BFS rounds from `255` using a structurally
recursive merge sort and sorted deduplication, indexes them in a balanced binary tree for
`O(log n)` kernel lookup, verifies closure and `vec 7 = 10 • vec 6` in one kernel pass, and
applies a purely symbolic induction lemma to deduce both the closed form and generating function.
-/

namespace OMA.P_oeis_a264123

open OMA.S_oeis_a264123 PowerSeries

private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
  deriving DecidableEq

private def BTree.get {α : Type} (d : α) : BTree α → ℕ → ℕ → α
  | .leaf v, _, _ => v
  | .node l _, 0, _ => l.get d 0 0
  | .node l r, depth + 1, i =>
    if i % 2 = 0 then l.get d depth (i / 2) else r.get d depth (i / 2)

private def BTree.map {α β : Type} (g : α → β) : BTree α → BTree β
  | .leaf v => .leaf (g v)
  | .node l r => .node (l.map g) (r.map g)

private lemma BTree.get_map {α β : Type} (d : α) (g : α → β) (t : BTree α) (depth i : ℕ) :
    (t.map g).get (g d) depth i = g (t.get d depth i) := by
  induction t generalizing depth i with
  | leaf v => rfl
  | node l r ihl ihr =>
    cases depth with
    | zero => exact ihl 0 0
    | succ depth =>
      dsimp only [BTree.map, BTree.get]
      split_ifs
      · exact ihl depth (i / 2)
      · exact ihr depth (i / 2)

private def splitList {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    let p := splitList rest
    (x :: p.1, y :: p.2)

private def ofListGo {α : Type} (d : α) : ℕ → List α → BTree α
  | 0, x :: _ => .leaf x
  | 0, [] => .leaf d
  | depth + 1, ys =>
    let p := splitList ys
    .node (ofListGo d depth p.1) (ofListGo d depth p.2)

private def BTree.ofList {α : Type} (d : α) (xs : List α) : BTree α :=
  ofListGo d 9 xs

private def mergeDedup : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, _ => xs
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x == y then x :: mergeDedup fuel xs ys
    else if x < y then x :: mergeDedup fuel xs (y :: ys)
    else y :: mergeDedup fuel (x :: xs) ys

private def msortDedup : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, xs =>
    let p := splitList xs
    let a := msortDedup fuel p.1
    let b := msortDedup fuel p.2
    mergeDedup (a.length + b.length) a b

private def succWith (rm : List ℕ) (s : ℕ) : List ℕ :=
  rm.filterMap fun r =>
    if (s &&& r) = 0 ∧ (s ||| r) % 16 = 15 then some ((s ||| r) / 16) else none

private def stepReach (rm : List ℕ) (xs : List ℕ) : List ℕ :=
  msortDedup 13 (xs ++ xs.flatMap (succWith rm))

private def reachWith (rm : List ℕ) : List ℕ :=
  stepReach rm (stepReach rm (stepReach rm [255]))

private def bsearch (t : BTree ℕ) (x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if t.get 0 9 mid < x then bsearch t x fuel (mid + 1) hi else bsearch t x fuel lo mid
    else lo

private def adjWith (rm rs : List ℕ) (rsTree : BTree ℕ) : List (List ℕ) :=
  let n := rs.length
  rs.map fun s => (succWith rm s).map fun u => bsearch rsTree u 10 0 n

private def nextTree (adj : BTree (List ℕ)) (v : BTree ℕ) : BTree ℕ :=
  adj.map fun us => (us.map fun j => v.get 0 9 j).sum

private def vecTree (rsTree : BTree ℕ) (adjTree : BTree (List ℕ)) : ℕ → BTree ℕ
  | 0 => rsTree.map fun s => if s = 255 then 1 else 0
  | k + 1 => nextTree adjTree (vecTree rsTree adjTree k)

private def checkTables (rm : List ℕ) (n : ℕ) (rsTree : BTree ℕ) (adjTree : BTree (List ℕ)) : Bool :=
  let v0 := rsTree.map fun s => if s = 255 then 1 else 0
  let v1 := nextTree adjTree v0
  let v2 := nextTree adjTree v1
  let v3 := nextTree adjTree v2
  let v4 := nextTree adjTree v3
  let v5 := nextTree adjTree v4
  let v6 := nextTree adjTree v5
  let v7 := nextTree adjTree v6
  decide (rsTree.get 0 9 0 = 255) &&
  decide (0 < n) &&
  (List.range n).all (fun i =>
    (adjTree.get [] 9 i).all (fun j => decide (j < n)) &&
    decide ((adjTree.get [] 9 i).map (fun j => rsTree.get 0 9 j) =
      succWith rm (rsTree.get 0 9 i))) &&
  decide (v2.get 0 9 0 = 4) &&
  decide (v3.get 0 9 0 = 45) &&
  decide (v4.get 0 9 0 = 576) &&
  decide (v5.get 0 9 0 = 5733) &&
  decide (v6.get 0 9 0 = 53361) &&
  decide (v7 = v6.map (10 * ·))

private def verifyKernel (rm : List ℕ) : Bool :=
  let rs := reachWith rm
  let rsTree := BTree.ofList 0 rs
  let adjTree := BTree.ofList [] (adjWith rm rs rsTree)
  checkTables rm rs.length rsTree adjTree

private lemma hverify : verifyKernel rowMasks = true := by decide +kernel

private lemma sum_map_mul (us : List ℕ) (f : ℕ → ℕ) :
    (us.map fun j => 10 * f j).sum = 10 * (us.map f).sum := by
  induction us with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private lemma nextTree_scale (adj : BTree (List ℕ)) (v : BTree ℕ) :
    nextTree adj (v.map (10 * ·)) = (nextTree adj v).map (10 * ·) := by
  unfold nextTree
  induction adj with
  | leaf us =>
    simp only [BTree.map]
    congr 1
    have hget : ∀ j, (v.map (10 * ·)).get 0 9 j = 10 * v.get 0 9 j := fun j => by
      simpa using BTree.get_map 0 (10 * ·) v 9 j
    simp only [hget]
    exact sum_map_mul us (fun j => v.get 0 9 j)
  | node l r ihl ihr =>
    simp only [BTree.map] at ihl ihr ⊢
    rw [ihl, ihr]

private lemma main_of_check (n : ℕ) (rsTree : BTree ℕ) (adjTree : BTree (List ℕ))
    (hv : checkTables rowMasks n rsTree adjTree = true) :
    (PowerSeries.mk (fun k => if k = 0 then (0 : ℤ) else (a k : ℤ)) * (1 - 10 * X) =
      X * (4 + 5 * X + 126 * X ^ 2 - 27 * X ^ 3 - 3969 * X ^ 4)) ∧
    (∀ k : ℕ, 4 < k → a k = 53361 * 10 ^ (k - 5)) := by
  unfold checkTables at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨hhead, hlen⟩, hclosed⟩, hv2⟩, hv3⟩, hv4⟩, hv5⟩, hv6⟩, hv76⟩
  have hvec_eq : ∀ k i, i < n →
      (vecTree rsTree adjTree k).get 0 9 i = completions k (rsTree.get 0 9 i) := by
    intro k
    induction k with
    | zero =>
      intro i _
      change (rsTree.map (fun s => if s = 255 then 1 else 0)).get 0 9 i =
        if rsTree.get 0 9 i = 255 then 1 else 0
      simpa using BTree.get_map 0 (fun s => if s = 255 then 1 else 0) rsTree 9 i
    | succ k ih =>
      intro i hi
      change (adjTree.map fun us => (us.map fun j => (vecTree rsTree adjTree k).get 0 9 j).sum).get
          0 9 i = ((successors (rsTree.get 0 9 i)).map (completions k)).sum
      have hm := BTree.get_map ([] : List ℕ)
        (fun us => (us.map fun j => (vecTree rsTree adjTree k).get 0 9 j).sum) adjTree 9 i
      simp only [List.map_nil, List.sum_nil] at hm
      rw [hm]
      obtain ⟨hbnd, hsucc⟩ := hclosed i (List.mem_range.mpr hi)
      have hsucc' : (adjTree.get [] 9 i).map (fun j => rsTree.get 0 9 j) =
          successors (rsTree.get 0 9 i) := hsucc
      rw [← hsucc', List.map_map]
      congr 1
      apply List.map_congr_left
      intro j hj
      exact ih j (hbnd j hj)
  have ha_eq : ∀ k, a k = (vecTree rsTree adjTree (k + 1)).get 0 9 0 := by
    intro k
    unfold a
    rw [← hhead, hvec_eq (k + 1) 0 hlen]
  have hshift : ∀ m, vecTree rsTree adjTree (m + 7) = (vecTree rsTree adjTree (m + 6)).map (10 * ·) := by
    intro m
    induction m with
    | zero => exact hv76
    | succ m ih =>
      change nextTree adjTree (vecTree rsTree adjTree (m + 7)) =
        (nextTree adjTree (vecTree rsTree adjTree (m + 6))).map (10 * ·)
      rw [ih, nextTree_scale]
  have ha_form : ∀ k : ℕ, 4 < k → a k = 53361 * 10 ^ (k - 5) := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
    induction m with
    | zero => rw [ha_eq]; exact hv6
    | succ m ih =>
      have hstep : a (m + 6) = 10 * a (m + 5) := by
        rw [ha_eq, ha_eq]
        change (vecTree rsTree adjTree (m + 7)).get 0 9 0 =
          10 * (vecTree rsTree adjTree (m + 6)).get 0 9 0
        rw [hshift m]
        simpa using BTree.get_map 0 (10 * ·) (vecTree rsTree adjTree (m + 6)) 9 0
      have hprev := ih (by omega)
      rw [show m + 1 + 5 = m + 6 by omega, hstep, hprev,
        show m + 6 - 5 = (m + 5 - 5) + 1 by omega, pow_succ]
      ring
  refine ⟨?_, ha_form⟩
  have hL :
      (mk (fun k => if k = 0 then (0 : ℤ) else (a k : ℤ)) * (1 - 10 * X) : ℤ⟦X⟧) =
        mk (fun k => if k = 0 then (0 : ℤ) else (a k : ℤ)) -
          C (10 : ℤ) * (X ^ 1 * mk (fun k => if k = 0 then (0 : ℤ) else (a k : ℤ))) := by
    simp only [map_ofNat]; ring
  have hR :
      (X * (4 + 5 * X + 126 * X ^ 2 - 27 * X ^ 3 - 3969 * X ^ 4) : ℤ⟦X⟧) =
        C (4 : ℤ) * X ^ 1 + C (5 : ℤ) * X ^ 2 + C (126 : ℤ) * X ^ 3 -
          C (27 : ℤ) * X ^ 4 - C (3969 : ℤ) * X ^ 5 := by
    simp only [map_ofNat]; ring
  have h1 : a 1 = 4 := by rw [ha_eq]; exact hv2
  have h2 : a 2 = 45 := by rw [ha_eq]; exact hv3
  have h3 : a 3 = 576 := by rw [ha_eq]; exact hv4
  have h4 : a 4 = 5733 := by rw [ha_eq]; exact hv5
  have h5 : a 5 = 53361 := by simpa using ha_form 5 (by omega)
  have h6 : a 6 = 533610 := by simpa using ha_form 6 (by omega)
  rw [hL, hR]
  ext k
  simp only [map_sub, map_add, coeff_C_mul, coeff_mk, coeff_X_pow_mul', coeff_X_pow]
  rcases Nat.lt_or_ge k 7 with h | h
  · interval_cases k <;> simp only [h1, h2, h3, h4, h5, h6, Nat.reduceSub, Nat.reduceLeDiff,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.one_le_ofNat,
      Nat.reduceEqDiff, Nat.cast_ofNat, zero_sub, sub_zero, mul_zero, mul_one, zero_add, add_zero,
      OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.one_ne_zero,
      Nat.zero_le, not_true_eq_false, lt_self_iff_false, not_le] <;> norm_num
  · have e1 := ha_form k (by omega)
    have e2 := ha_form (k - 1) (by omega)
    have e3 : 53361 * 10 ^ (k - 5) = 10 * (53361 * 10 ^ (k - 1 - 5)) := by
      rw [show k - 5 = (k - 1 - 5) + 1 by omega, pow_succ]; ring
    have hk0 : k ≠ 0 := by omega
    have hk1 : 1 ≤ k := by omega
    have hk1' : k ≠ 1 := by omega
    have hk2 : k ≠ 2 := by omega
    have hk3 : k ≠ 3 := by omega
    have hk4 : k ≠ 4 := by omega
    have hk5 : k ≠ 5 := by omega
    have hkm1 : k - 1 ≠ 0 := by omega
    simp only [hk0, hk1, hk1', hk2, hk3, hk4, hk5, hkm1, ↓reduceIte, mul_zero, add_zero, sub_zero]
    have hrec : (a k : ℤ) = 10 * (a (k - 1) : ℤ) := by
      rw [e1, e2]; exact_mod_cast e3
    linarith

private lemma main_aux :
    (PowerSeries.mk (fun k => if k = 0 then (0 : ℤ) else (a k : ℤ)) * (1 - 10 * X) =
      X * (4 + 5 * X + 126 * X ^ 2 - 27 * X ^ 3 - 3969 * X ^ 4)) ∧
    (∀ k : ℕ, 4 < k → a k = 53361 * 10 ^ (k - 5)) := by
  let rs := reachWith rowMasks
  let rsTree := BTree.ofList 0 rs
  let adjTree := BTree.ofList [] (adjWith rowMasks rs rsTree)
  exact main_of_check rs.length rsTree adjTree hverify

end OMA.P_oeis_a264123

theorem OMA.solution : type_of% @OMA.S_oeis_a264123.main := OMA.P_oeis_a264123.main_aux
