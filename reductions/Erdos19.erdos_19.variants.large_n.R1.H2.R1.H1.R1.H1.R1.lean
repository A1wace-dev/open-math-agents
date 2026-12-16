import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1

-- Reduction Erdos19.erdos_19.variants.large_n.R1.H2.R1.H1.R1.H1.R1 of step Erdos19.erdos_19.variants.large_n.R1.H2.R1.H1.R1.H1
-- Credit: @A1wace-dev
-- Split the large-line regime n <= 2 * |L| at the deterministic threshold 2 * n <= 3 * |L| + 2.
-- H1 handles the very-large-line regime 2 * n <= 3 * |L| + 2 (provable deterministically via
-- decreasing-|B \ L| greedy coloring of non-crossing blocks and per-vertex Hall marriage coloring
-- of crossing 2-edges). H2 isolates the remaining intermediate band n <= 2 * |L| and
-- 3 * |L| + 2 < 2 * n.

open Filter

namespace OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1_H1_R1

/-- Very-large-line regime: there is a block L of size at least (2n - 2) / 3. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ K : Finset (Finset (Fin n)),
    (∀ A ∈ K, 2 ≤ A.card) →
    (∃ L ∈ K, n < L.card * L.card ∧ 2 * n ≤ 3 * L.card + 2) →
    (∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A) →
    ∀ S ⊆ K, (∃ A ∈ S, A.card * A.card < n) →
      (∀ A ∈ S, n ≤ ((S.erase A).filter fun B => (A ∩ B).Nonempty).card) →
      (∀ A ∈ S, A.card = 2 →
        2 ≤ ((S.erase A).filter fun B => (A ∩ B).Nonempty ∧ B.card = 2).card) →
        ∃ c : Finset (Fin n) → Fin n,
          ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

/-- Intermediate-line regime: there is a block L with n / 2 <= |L| < (2n - 2) / 3. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ K : Finset (Finset (Fin n)),
    (∀ A ∈ K, 2 ≤ A.card) →
    (∃ L ∈ K, n < L.card * L.card ∧ n ≤ 2 * L.card ∧ 3 * L.card + 2 < 2 * n) →
    (∀ i j : Fin n, i ≠ j → ∃! A, A ∈ K ∧ i ∈ A ∧ j ∈ A) →
    ∀ S ⊆ K, (∃ A ∈ S, A.card * A.card < n) →
      (∀ A ∈ S, n ≤ ((S.erase A).filter fun B => (A ∩ B).Nonempty).card) →
      (∀ A ∈ S, A.card = 2 →
        2 ≤ ((S.erase A).filter fun B => (A ∩ B).Nonempty ∧ B.card = 2).card) →
        ∃ c : Finset (Fin n) → Fin n,
          ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2] with n hn1 hn2
  intro K hcard hbig hunique S hsub hsmall hdeg htwo
  rcases hbig with ⟨L, hL, hLsq, hLhalf⟩
  by_cases h3 : 2 * n ≤ 3 * L.card + 2
  · exact hn1 K hcard ⟨L, hL, hLsq, h3⟩ hunique S hsub hsmall hdeg htwo
  · exact hn2 K hcard ⟨L, hL, hLsq, hLhalf, by omega⟩ hunique S hsub hsmall hdeg htwo

end OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1_H1_R1
