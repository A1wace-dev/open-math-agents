import OMAStatements.S_oeis_a288511

namespace BinaryRewriteLength
open OMA.S_oeis_a288511

def digits (k : Fin 3) : List Bool := true :: List.replicate (k.val + 1) false

def subst : Fin 3 → List (Fin 3)
  | 0 => [1]
  | 1 => [2]
  | 2 => [0, 0, 1]

def suffix : ℕ → List (Fin 3)
  | 0 => [0, 0, 1] | 1 => [1, 1, 0] | 2 => [2, 2] | 3 => [1, 0, 0] | 4 => [2, 1]
  | 5 => [0, 1, 0] | 6 => [1, 2] | 7 => [2, 0, 0] | 8 => [0, 1, 1] | _ => [1, 2, 0]

def emitted : ℕ → List (Fin 3)
  | 2 => [0, 0] | 4 | 7 => [0] | 9 => [2] | _ => []

def extra (p : ℕ) : ℕ := if p % 4 = 0 then 0 else 1
def front (p : ℕ) : List Bool := if p % 2 = 0 then [false, false, false] else [false]
def emittedFront (p : ℕ) : List (Fin 3) := if p % 2 = 0 then [0, 2] else []
def encode (w : List (Fin 3)) := w.flatMap digits

structure State where
  phase : Fin 10
  blocks : List (Fin 3)
  ones : ℕ

def State.bits (s : State) :=
  front s.phase.val ++ encode s.blocks ++ encode (suffix s.phase.val) ++ List.replicate s.ones true

def State.step (s : State) : State :=
  ⟨⟨(s.phase.val + 1) % 10, Nat.mod_lt _ (by decide)⟩,
    emittedFront s.phase.val ++ s.blocks.flatMap subst ++ emitted s.phase.val,
    extra s.phase.val + s.ones⟩

private theorem append_one (a z : List Bool) :
    rewrite (a ++ true :: z) = rewrite a ++ rewrite (true :: z) := by
  induction a using rewrite.induct with
  | case1 => simp [rewrite]
  | case2 b => cases b <;> simp [rewrite]
  | case3 w ih | case4 w ih => simp [rewrite, ih]
  | case5 w ih => simpa [rewrite] using congrArg (false :: ·) ih
  | case6 w ih => simpa [rewrite] using congrArg (true :: ·) ih

private lemma ones_rewrite : ∀ t : ℕ, rewrite (List.replicate t true) = List.replicate t true
  | 0 | 1 => by simp [rewrite]
  | t + 2 => by simpa [List.replicate_succ, rewrite] using congrArg (true :: ·) (ones_rewrite (t + 1))

private lemma append_ones (a : List Bool) : ∀ t : ℕ,
    rewrite (a ++ List.replicate t true) = rewrite a ++ List.replicate t true
  | 0 => by simp
  | t + 1 => by
    rw [List.replicate_succ, append_one]
    exact congrArg (rewrite a ++ ·) (ones_rewrite (t + 1))

private lemma start_head (bs : List (Fin 3)) (p : Fin 10) :
    ∃ t, encode bs ++ encode (suffix p.val) = true :: t := by
  rcases bs with _ | ⟨k, ks⟩
  · rcases p with ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => exact ⟨_, rfl⟩
    | _ + 10 => omega
  · exact ⟨_, rfl⟩

private lemma block_shift (k : Fin 3) :
    rewrite (digits k) ++ [false, false] = [false, false] ++ encode (subst k) := by
  match k with | 0 | 1 | 2 => simp [digits, subst, encode, rewrite]

private lemma suffix_shift (p : Fin 10) : rewrite (encode (suffix p.val)) =
    [false, false] ++ encode (emitted p.val) ++ encode (suffix ((p.val + 1) % 10)) ++
    List.replicate (extra p.val) true := by
  rcases p with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp [encode, suffix, emitted, digits, extra, rewrite]
  | _ + 10 => omega

private lemma front_shift (p : Fin 10) :
    rewrite (front p.val) ++ [false, false] = front ((p.val + 1) % 10) ++ encode (emittedFront p.val) := by
  rcases p with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => simp [front, emittedFront, encode, digits, rewrite]
  | _ + 10 => omega

private lemma inner_shift (bs : List (Fin 3)) (p : Fin 10) :
    rewrite (encode bs ++ encode (suffix p.val)) =
    [false, false] ++ encode (bs.flatMap subst) ++ encode (emitted p.val) ++
    encode (suffix ((p.val + 1) % 10)) ++ List.replicate (extra p.val) true := by
  induction bs with
  | nil => simpa [encode] using suffix_shift p
  | cons k ks ih =>
    obtain ⟨t, ht⟩ := start_head ks p
    change rewrite ((digits k ++ encode ks) ++ encode (suffix p.val)) = _
    rw [List.append_assoc, ht, append_one, ← ht, ih]
    simp only [encode, List.flatMap_cons, List.flatMap_append, List.append_assoc] at *
    rw [← List.append_assoc _ [false, false], block_shift]
    simp [encode]

private lemma step_correct (s : State) : rewrite s.bits = s.step.bits := by
  obtain ⟨p, bs, t⟩ := s
  obtain ⟨z, hz⟩ := start_head bs p
  simp only [State.bits, State.step]
  rw [append_ones, List.append_assoc (front p.val), hz, append_one, ← hz, inner_shift]
  simp only [encode, List.flatMap_append, List.replicate_append_replicate, List.append_assoc]
  rw [← List.append_assoc (rewrite (front p.val)) [false, false], front_shift]
  simp [encode, List.append_assoc]

def states : ℕ → State
  | 0 => ⟨0, [1], 4⟩
  | n + 1 => (states n).step

private theorem represents (n : ℕ) : word (n + 6) = (states n).bits := by
  induction n with
  | zero => simp [word, rewrite, states, State.bits, front, encode, digits, suffix]
  | succ n ih => exact (congrArg rewrite ih).trans (step_correct _)

private lemma sum_flatMap (f : Fin 3 → ℤ) (a : List (Fin 3)) :
    ((a.flatMap subst).map f).sum = (a.map fun k => ((subst k).map f).sum).sum := by
  induction a with
  | nil => rfl
  | cons k ks ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

def blockWeight : ℕ → Fin 3 → ℤ
  | 0, k => (digits k).length
  | n + 1, k => ((subst k).map (blockWeight n)).sum

def boundaryWeight : ℕ → ℕ → ℤ
  | 0, p => (front p).length + (encode (suffix p)).length
  | n + 1, p => boundaryWeight n ((p + 1) % 10) +
      ((emittedFront p).map (blockWeight n)).sum + ((emitted p).map (blockWeight n)).sum +
      extra p

def future (n : ℕ) (s : State) : ℤ :=
  boundaryWeight n s.phase.val + (s.blocks.map (blockWeight n)).sum + s.ones

private lemma encode_length (ks : List (Fin 3)) :
    ((encode ks).length : ℤ) = (ks.map (blockWeight 0)).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change ((digits k ++ encode ks).length : ℤ) = blockWeight 0 k + (ks.map (blockWeight 0)).sum
    simp [ih, blockWeight]

private lemma future_zero (s : State) : (s.bits.length : ℤ) = future 0 s := by
  simp only [State.bits, future, boundaryWeight, List.length_append, List.length_replicate,
    Int.natCast_add, encode_length]
  omega

private lemma future_succ (n : ℕ) (s : State) : future n s.step = future (n + 1) s := by
  simp only [future, State.step, List.map_append, List.sum_append, sum_flatMap, Int.natCast_add,
    boundaryWeight]
  change _ = _ + (s.blocks.map fun k => ((subst k).map (blockWeight n)).sum).sum + _
  omega

private lemma future_word (m t : ℕ) : ((word (m + t + 6)).length : ℤ) = future t (states m) := by
  induction t generalizing m with
  | zero => simpa [represents] using future_zero (states m)
  | succ t ih => rw [show m + (t + 1) + 6 = (m + 1) + t + 6 by omega, ih]; exact future_succ _ _

def recurrence (f : ℕ → ℤ) :=
  2 * f 12 - f 11 + 2 * f 10 - 4 * f 9 + 4 * f 8 - 4 * f 7 +
  4 * f 6 - 4 * f 5 + 4 * f 4 - 3 * f 3 + 2 * f 2 - 3 * f 1 + 2 * f 0

def satisfies (f : ℕ → ℤ) : Prop := f 13 = recurrence f

private lemma add_satisfies {f g : ℕ → ℤ} (hf : satisfies f) (hg : satisfies g) :
    satisfies (fun i => f i + g i) := by simp only [satisfies, recurrence] at *; omega

private lemma const_satisfies (z : ℤ) : satisfies (fun _ => z) := by dsimp [satisfies, recurrence]; omega

private lemma list_satisfies (ks : List (Fin 3)) :
    satisfies (fun i => (ks.map (blockWeight i)).sum) := by
  have hb (k : Fin 3) : satisfies (fun i => blockWeight i k) := by
    match k with | 0 | 1 | 2 => unfold satisfies; decide
  induction ks with
  | nil => exact const_satisfies 0
  | cons k ks ih => simpa using add_satisfies (hb k) ih

private lemma state_satisfies (s : State) : satisfies (fun i => future i s) := by
  have bp (p : ℕ) (hp : p < 10) : satisfies (fun i => boundaryWeight i p) := by
    match p with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => unfold satisfies; decide
    | _ + 10 => omega
  exact add_satisfies (add_satisfies (bp s.phase.val s.phase.isLt) (list_satisfies _))
    (const_satisfies _)

private lemma word_rec (m : ℕ) : ((word (m + 6 + 13)).length : ℤ) =
    recurrence (fun i => (word (m + 6 + i)).length) := by
  have h (i : ℕ) : ((word (m + 6 + i)).length : ℤ) = future i (states m) := by
    rw [show m + 6 + i = m + i + 6 by omega, future_word]
  simpa only [satisfies, h, recurrence] using state_satisfies (states m)

private theorem all_lengths (n : ℕ) : ((word n).length : ℤ) = source n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [word, rewrite, source]
    | n + 6 =>
      by_cases hn : n < 13
      · rw [show n + 6 = 0 + n + 6 by omega, future_word, Nat.zero_add]
        match n with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => decide
        | _ + 13 => omega
      · let m := n - 13
        have hn' : n = m + 13 := by omega
        have hi (i : ℕ) (hi : i < 13) : ((word (m + 6 + i)).length : ℤ) = source (m + 6 + i) :=
          ih _ (by omega)
        rw [show n + 6 = m + 6 + 13 by omega, word_rec]
        have hs : source (m + 6 + 13) = recurrence (fun i => source (m + 6 + i)) := by
          change source ((m + 3) + 16) = _; rw [source.eq_17]; rfl
        rw [hs]
        simp (disch := decide) only [recurrence, hi]

end BinaryRewriteLength

theorem OMA.solution : type_of% @OMA.S_oeis_a288511.main :=
  BinaryRewriteLength.all_lengths
