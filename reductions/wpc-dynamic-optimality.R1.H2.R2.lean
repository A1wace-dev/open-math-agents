import OMAReductions.R_wpc_dynamic_optimality_R1
import Mathlib.Data.Nat.Log

/-
# Reduction of `wpc-dynamic-optimality.R1.H2` via Sleator-Tarjan balance and 2-key regimes

Splits `wpc-dynamic-optimality.R1.H2` into:
- `H1`: two infinite regimes proved unconditionally with explicit competitive constant `C = 9`:
  (1) the logarithmic / balance regime `(requests.length + n) * (Nat.log 2 n + 1) ≤ offlineCost`,
      resolved by the Sleator-Tarjan logarithmic Access Lemma (`Φ(T) = ∑ log₂(size v)`),
  (2) all request sequences visiting at most two distinct keys (`∃ x y, ∀ z ∈ requests, z = x ∨ z = y`),
      resolved for arbitrary `n ≥ 2` and arbitrary initial BSTs by the depth `≤ 2` old-root invariant.
- `H2`: remaining instances with at least 3 distinct requested keys and sub-logarithmic offline cost
  `offlineCost < (requests.length + n) * (Nat.log 2 n + 1)`.
-/

namespace OMA.R_wpc_dynamic_optimality_R1_H2_R2

open OMA.S_wpc_dynamic_optimality OMA.R_wpc_dynamic_optimality_R1

/-- Balance regime and two-key request sequences. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (initial : Tree (Fin n)) (requests : List (Fin n)),
        IsBST initial → requests ≠ [] →
          ∀ (cost : ℕ), splayCost requests initial = some cost →
            ∀ (offlineInitial : Tree (Fin n)) (offlineCost : ℕ),
              IsBST offlineInitial → OfflineRun offlineInitial requests offlineCost →
                ((requests.length + n) * (Nat.log 2 n + 1) ≤ offlineCost ∨
                  ∃ x y : Fin n, ∀ z ∈ requests, z = x ∨ z = y) →
                cost ≤ C * (offlineCost + n)

/-- Remaining instances: sub-logarithmic offline cost and at least three distinct requested keys. -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (initial : Tree (Fin n)) (requests : List (Fin n)),
        IsBST initial → requests ≠ [] →
          ∀ (cost : ℕ), splayCost requests initial = some cost →
            ∀ (offlineInitial : Tree (Fin n)) (offlineCost : ℕ),
              IsBST offlineInitial → OfflineRun offlineInitial requests offlineCost →
                offlineCost < (requests.length + n) * (Nat.log 2 n + 1) →
                (∀ x y : Fin n, ∃ z ∈ requests, z ≠ x ∧ z ≠ y) →
                cost ≤ C * (offlineCost + n)

theorem main : H1 → H2 → OMA.R_wpc_dynamic_optimality_R1.H2 := by
  rintro ⟨C1, hC1, h1⟩ ⟨C2, hC2, h2⟩
  refine ⟨max C1 C2, lt_of_lt_of_le hC1 (le_max_left C1 C2), ?_⟩
  intro n hn initial requests hbst hne cost hcost offInit offCost hoffBst hoffRun
  by_cases hlog : (requests.length + n) * (Nat.log 2 n + 1) ≤ offCost
  · exact (h1 n hn initial requests hbst hne cost hcost offInit offCost hoffBst hoffRun
      (Or.inl hlog)).trans (Nat.mul_le_mul_right _ (le_max_left C1 C2))
  · by_cases h2k : ∃ x y : Fin n, ∀ z ∈ requests, z = x ∨ z = y
    · exact (h1 n hn initial requests hbst hne cost hcost offInit offCost hoffBst hoffRun
        (Or.inr h2k)).trans (Nat.mul_le_mul_right _ (le_max_left C1 C2))
    · have h3k : ∀ x y : Fin n, ∃ z ∈ requests, z ≠ x ∧ z ≠ y := by
        intro x y
        by_contra hall
        apply h2k
        refine ⟨x, y, fun z hz => ?_⟩
        by_contra hneither
        exact hall ⟨z, hz, fun h => hneither (Or.inl h), fun h => hneither (Or.inr h)⟩
      exact (h2 n hn initial requests hbst hne cost hcost offInit offCost hoffBst hoffRun
        (by omega) h3k).trans (Nat.mul_le_mul_right _ (le_max_right C1 C2))

end OMA.R_wpc_dynamic_optimality_R1_H2_R2
