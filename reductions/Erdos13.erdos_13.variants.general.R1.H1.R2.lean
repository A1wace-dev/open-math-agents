import OMAReductions.R_Erdos13_erdos_13_variants_general_R1

/-
# Reduction of `Erdos13.erdos_13.variants.general.R1.H1` by additive-combinatorial regimes

Splits `Erdos13.erdos_13.variants.general.R1.H1` for every `r ≥ 2` into:
- `H1`: four classic regimes resolved unconditionally with `K = 0`:
  (1) Erdős 1935 odd-part pigeonhole for dense sets `((r + 1) * m + 1) / 2 < A.card`,
  (2) direct `r`-multiple divisibility (`∃ a ∈ A, ∃ x ∈ A, a < x ∧ a ∣ r * x`),
  (3) coprime complementary residue pigeonhole
      (`∃ a ∈ A, Nat.Coprime a (r - 1) ∧ a < 2 * ((A.filter (a < ·)).image (· % a)).card`),
  (4) iterated Cauchy-Davenport in `ZMod p` for any prime `p ∈ A` with
      `p + r - 1 ≤ r * ((A.filter (p < ·)).image (· % p)).card`.
- `H2`: remaining sets `A` avoiding all four additive-combinatorial obstructions.
-/

namespace OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R2

open Finset OMA.R_Erdos13_erdos_13_variants_general_R1

/-- Four additive-combinatorial regimes resolved unconditionally with `K = 0`. -/
def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r + 1) * m) → m + K < A.card →
    (∀ j < m, m - j < (A.filter fun a => (r + 1) * j < a).card) →
    2 * (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m →
    (((r + 1) * m + 1) / 2 < A.card ∨
     (∃ a ∈ A, ∃ x ∈ A, a < x ∧ a ∣ r * x) ∨
     (∃ a ∈ A, Nat.Coprime a (r - 1) ∧ a < 2 * ((A.filter (a < ·)).image (· % a)).card) ∨
     (∃ p ∈ A, p.Prime ∧ p + r - 1 ≤ r * ((A.filter (p < ·)).image (· % p)).card)) →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i

/-- Remaining sets avoiding odd-part density, `r`-multiples, coprime residue halves,
and prime Cauchy-Davenport coverage. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r + 1) * m) → m + K < A.card →
    (∀ j < m, m - j < (A.filter fun a => (r + 1) * j < a).card) →
    2 * (Ioc (r * m) ((r + 1) * m) ∩ A).card ≤ m →
    A.card ≤ ((r + 1) * m + 1) / 2 →
    (∀ a ∈ A, ∀ x ∈ A, a < x → ¬ a ∣ r * x) →
    (∀ a ∈ A, Nat.Coprime a (r - 1) → 2 * ((A.filter (a < ·)).image (· % a)).card ≤ a) →
    (∀ p ∈ A, p.Prime → r * ((A.filter (p < ·)).image (· % p)).card < p + r - 1) →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i

theorem main : H1 → H2 → OMA.R_Erdos13_erdos_13_variants_general_R1.H1 := by
  intro h1 h2 r hr
  obtain ⟨K1, hK1⟩ := h1 r hr
  obtain ⟨K2, hK2⟩ := h2 r hr
  refine ⟨max K1 K2, fun m A hsub hcard hsuf htop => ?_⟩
  have hc1 : m + K1 < A.card := lt_of_le_of_lt (Nat.add_le_add_left (le_max_left K1 K2) m) hcard
  have hc2 : m + K2 < A.card := lt_of_le_of_lt (Nat.add_le_add_left (le_max_right K1 K2) m) hcard
  by_cases hA : ((r + 1) * m + 1) / 2 < A.card
  · exact hK1 m A hsub hc1 hsuf htop (Or.inl hA)
  · by_cases hB : ∃ a ∈ A, ∃ x ∈ A, a < x ∧ a ∣ r * x
    · exact hK1 m A hsub hc1 hsuf htop (Or.inr (Or.inl hB))
    · by_cases hC : ∃ a ∈ A, Nat.Coprime a (r - 1) ∧
          a < 2 * ((A.filter (a < ·)).image (· % a)).card
      · exact hK1 m A hsub hc1 hsuf htop (Or.inr (Or.inr (Or.inl hC)))
      · by_cases hD : ∃ p ∈ A, p.Prime ∧
            p + r - 1 ≤ r * ((A.filter (p < ·)).image (· % p)).card
        · exact hK1 m A hsub hc1 hsuf htop (Or.inr (Or.inr (Or.inr hD)))
        · refine hK2 m A hsub hc2 hsuf htop (by omega) ?_ ?_ ?_
          · intro a ha x hx hlt hdvd; exact hB ⟨a, ha, x, hx, hlt, hdvd⟩
          · intro a ha hcop; by_contra hgt; exact hC ⟨a, ha, hcop, by omega⟩
          · intro p hp hpr; by_contra hge; exact hD ⟨p, hp, hpr, by omega⟩

end OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R2
