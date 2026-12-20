import OMAReductions.R_oeis_a357578_R1

/-!
# Unbounded-weights and period-3 parity reduction for `oeis-a357578.R1.H2`

Splits `OMA.R_oeis_a357578_R1.H2` by separating the provable unboundedness of XOR Hamming
weights from the open individual-weight recurrence for even and odd weights along their
forced residue classes modulo `3`:
- `H1`: XOR Hamming weights exceed every threshold `K` infinitely often;
- `H2`: given unbounded weights, every even weight `2 * k ≥ 2` occurs infinitely often at
  indices `3 * m`;
- `H3`: given unbounded weights, every odd weight `2 * k + 1 ≥ 3` occurs infinitely often
  at indices `3 * m + 1` or `3 * m + 2`.
-/

namespace OMA.R_oeis_a357578_R1_H2_R1

open OMA.S_oeis_a357578

/-- XOR Hamming weights exceed every threshold `K` infinitely often. -/
def H1 : Prop := ∀ a : ℕ → ℕ, FollowsRule a → ∀ K : ℕ,
  {n : ℕ | K < (Nat.xor (a n) (a (n + 1))).bitIndices.length}.Infinite

/-- Given unbounded XOR weights, every even weight `2 * k` (`k ≥ 1`) occurs infinitely often
at indices `3 * m`. -/
def H2 : Prop := ∀ a : ℕ → ℕ, FollowsRule a →
  (∀ K : ℕ, {n : ℕ | K < (Nat.xor (a n) (a (n + 1))).bitIndices.length}.Infinite) →
  ∀ k : ℕ, 1 ≤ k →
    {m : ℕ | (Nat.xor (a (3 * m)) (a (3 * m + 1))).bitIndices.length = 2 * k}.Infinite

/-- Given unbounded XOR weights, every odd weight `2 * k + 1` (`k ≥ 1`) occurs infinitely often
at indices `3 * m + 1` or `3 * m + 2`. -/
def H3 : Prop := ∀ a : ℕ → ℕ, FollowsRule a →
  (∀ K : ℕ, {n : ℕ | K < (Nat.xor (a n) (a (n + 1))).bitIndices.length}.Infinite) →
  ∀ k : ℕ, 1 ≤ k →
    {m : ℕ | (Nat.xor (a (3 * m + 1)) (a (3 * m + 2))).bitIndices.length = 2 * k + 1 ∨
      (Nat.xor (a (3 * m + 2)) (a (3 * m + 3))).bitIndices.length = 2 * k + 1}.Infinite

theorem main : H1 → H2 → H3 → OMA.R_oeis_a357578_R1.H2 := by
  intro hUnb hEven hOdd a ha w hw
  have hunb : ∀ K : ℕ, {n : ℕ | K < (Nat.xor (a n) (a (n + 1))).bitIndices.length}.Infinite :=
    hUnb a ha
  rcases Nat.even_or_odd w with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : 2 * k = k + k := by omega
    have hinf := hEven a ha hunb k (by omega)
    have hinj : Function.Injective (fun m : ℕ => 3 * m) := fun _ _ h => by dsimp at h; omega
    refine (hinf.image hinj.injOn).mono ?_
    rintro n ⟨m, hm, rfl⟩
    simpa [h2k] using hm
  · have hinf := hOdd a ha hunb k (by omega)
    have hunion :
        {m : ℕ | (Nat.xor (a (3 * m + 1)) (a (3 * m + 2))).bitIndices.length = 2 * k + 1 ∨
          (Nat.xor (a (3 * m + 2)) (a (3 * m + 3))).bitIndices.length = 2 * k + 1} =
        {m : ℕ | (Nat.xor (a (3 * m + 1)) (a (3 * m + 2))).bitIndices.length = 2 * k + 1} ∪
        {m : ℕ | (Nat.xor (a (3 * m + 2)) (a (3 * m + 3))).bitIndices.length = 2 * k + 1} := rfl
    rw [hunion, Set.infinite_union] at hinf
    rcases hinf with h1 | h2
    · have hinj : Function.Injective (fun m : ℕ => 3 * m + 1) := fun _ _ h => by dsimp at h; omega
      refine (h1.image hinj.injOn).mono ?_
      rintro n ⟨m, hm, rfl⟩
      exact hm
    · have hinj : Function.Injective (fun m : ℕ => 3 * m + 2) := fun _ _ h => by dsimp at h; omega
      refine (h2.image hinj.injOn).mono ?_
      rintro n ⟨m, hm, rfl⟩
      exact hm

end OMA.R_oeis_a357578_R1_H2_R1
