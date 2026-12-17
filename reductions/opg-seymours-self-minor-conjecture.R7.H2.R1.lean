import OMAReductions.R_opg_seymours_self_minor_conjecture_R7
import Mathlib.Data.Finset.Card

/-!
# Reduction of `opg-seymours-self-minor-conjecture.R7.H2`

Splits the non-Cartesian-factorable residual of Seymour's self-minor conjecture into:
- `H1`: countable infinite graphs satisfying at least one of three structural conditions:
  1. containing a countably infinite complete minor `K_{aleph_0}`,
  2. having no infinite independent set (resolved via Infinite Ramsey's theorem),
  3. admitting a finite vertex modulator `S` such that every connected component of `G - S`
     has cardinality at most some uniform bound `B` (resolved via pigeonhole on
     `S`-attached component isomorphism types and an isomorphism-shift embedding).
- `H2`: remaining countable infinite graphs with an infinite independent set, no
  `K_{aleph_0}` minor, and no finite modulator to bounded-size components.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R7_H2_R1

open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

/-- Every countably infinite graph with either a `K_{aleph_0}` minor, no infinite independent set,
or a finite modulator `S` leaving components of uniformly bounded size `≤ B` is a proper minor
of itself. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    ((∃ C : ℕ → Set V,
        (∀ n, (G.induce (C n)).Connected) ∧
        Pairwise (fun i j => Disjoint (C i) (C j)) ∧
        ∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y) ∨
      (¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i ≠ j → ¬ G.Adj (f i) (f j)) ∨
      (∃ (S : Finset V) (B : ℕ),
        ∀ c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent,
          ∃ T : Finset V, T.card ≤ B ∧
            ∀ x : {v : V // v ∈ (S : Set V)ᶜ}, x ∈ c.supp → x.val ∈ T)) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- Residual case: countably infinite graphs with no `K_{aleph_0}` minor, an infinite
independent set, and no finite modulator to bounded-size components. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    ¬ ((∃ C : ℕ → Set V,
        (∀ n, (G.induce (C n)).Connected) ∧
        Pairwise (fun i j => Disjoint (C i) (C j)) ∧
        ∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y) ∨
      (¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i ≠ j → ¬ G.Adj (f i) (f j)) ∨
      (∃ (S : Finset V) (B : ℕ),
        ∀ c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent,
          ∃ T : Finset V, T.card ≤ B ∧
            ∀ x : {v : V // v ∈ (S : Set V)ᶜ}, x ∈ c.supp → x.val ∈ T)) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R7.H2 := by
  intro h1 h2 V _ _ G _
  by_cases hS :
      (∃ C : ℕ → Set V,
        (∀ n, (G.induce (C n)).Connected) ∧
        Pairwise (fun i j => Disjoint (C i) (C j)) ∧
        ∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y) ∨
      (¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ i j, i ≠ j → ¬ G.Adj (f i) (f j)) ∨
      (∃ (S : Finset V) (B : ℕ),
        ∀ c : (G.induce ((S : Set V)ᶜ)).ConnectedComponent,
          ∃ T : Finset V, T.card ≤ B ∧
            ∀ x : {v : V // v ∈ (S : Set V)ᶜ}, x ∈ c.supp → x.val ∈ T)
  · exact h1 V G hS
  · exact h2 V G hS

end OMA.R_opg_seymours_self_minor_conjecture_R7_H2_R1
