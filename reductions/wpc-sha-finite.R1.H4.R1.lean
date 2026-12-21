import OMAReductions.R_wpc_sha_finite_R1

-- Reduction wpc-sha-finite.R1.H4.R1 of step wpc-sha-finite.R1.H4
-- Credit: @A1wace-dev
-- Thanks to @hafidh561 (note #826235) for suggesting the Kummer-descent reduction
-- from LocalCocycles to finite-module E[p]-valued cocycles.

/-!
# Kummer p-descent, finite-Galois normal-core factorization, and coprime-index vanishing

Splits `OMA.R_wpc_sha_finite_R1.H4` (eventual absence of prime torsion in `Sha(E)` in the
analytic rank `>= 2` branch) into three clean components:

1. `H1` (profinite Galois-cohomology descent): given a local cocycle `c` with `p • c = delta(p • Q)`,
   the Kummer-shifted cochain `d := c - delta Q` is a `p`-torsion local cocycle factoring through a
   finite Galois quotient `G_Q / U` (`U` open and normal) with `U`-invariant values; moreover, `c` is
   a global coboundary whenever `d` is a global coboundary OR whenever `p` does not divide `[G_Q : U]`
   (coprime-index corestriction vanishing).
2. `H2` (divisibility of geometric points): multiplication by every prime `p` is surjective on
   `E(Qbar)` for every elliptic curve `E` over `Q`.
3. `H3` (bounded prime support for finite-Galois `p`-torsion Selmer-Sha cocycles): in the analytic
   rank `>= 2` branch, for all sufficiently large primes `p`, every `p`-torsion local cocycle `d`
   factoring through a finite Galois quotient of order divisible by `p` is a global coboundary.
-/

namespace OMA.R_wpc_sha_finite_R1_H4_R1

open Classical OMA.S_wpc_sha_finite OMA.R_wpc_sha_finite_R1

/-- Kummer shift, finite-Galois normal-core factorization, and coprime-index corestriction
vanishing for local cocycles whose `p`-multiple is the coboundary of `p • Q`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) (p : ℕ), p.Prime →
    ∀ (c : LocalCocycles E) (Q : CurvePoints E (AlgebraicClosure ℚ)),
      (∀ g, p • c.val g = galoisAction E g (p • Q) - p • Q) →
      ∃ (d : LocalCocycles E) (U : Subgroup (Field.absoluteGaloisGroup ℚ)),
        (∀ g, p • d.val g = 0) ∧
        U.Normal ∧
        IsOpen (U : Set (Field.absoluteGaloisGroup ℚ)) ∧
        Finite (Field.absoluteGaloisGroup ℚ ⧸ U) ∧
        (∀ u ∈ U, d.val u = 0) ∧
        (∀ g, ∀ u ∈ U, d.val (g * u) = d.val g ∧ galoisAction E u (d.val g) = d.val g) ∧
        ((∃ R : CurvePoints E (AlgebraicClosure ℚ),
            ∀ g, d.val g = galoisAction E g R - R) →
          ∃ P : CurvePoints E (AlgebraicClosure ℚ),
            ∀ g, c.val g = galoisAction E g P - P) ∧
        (¬ p ∣ Nat.card (Field.absoluteGaloisGroup ℚ ⧸ U) →
          ∃ P : CurvePoints E (AlgebraicClosure ℚ),
            ∀ g, c.val g = galoisAction E g P - P)

/-- Divisibility of the geometric Mordell-Weil group `E(Qbar)` by every prime `p`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    ∀ P : CurvePoints E (AlgebraicClosure ℚ),
      ∃ Q : CurvePoints E (AlgebraicClosure ℚ), p • Q = P

/-- Bounded prime support of finite-Galois `p`-torsion Selmer-Sha cocycles whose splitting
Galois group has order divisible by `p`, in the analytic rank `>= 2` branch. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0 →
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p →
      ∀ (d : LocalCocycles E) (U : Subgroup (Field.absoluteGaloisGroup ℚ)),
        (∀ g, p • d.val g = 0) →
        U.Normal →
        IsOpen (U : Set (Field.absoluteGaloisGroup ℚ)) →
        Finite (Field.absoluteGaloisGroup ℚ ⧸ U) →
        (∀ u ∈ U, d.val u = 0) →
        (∀ g, ∀ u ∈ U, d.val (g * u) = d.val g ∧ galoisAction E u (d.val g) = d.val g) →
        p ∣ Nat.card (Field.absoluteGaloisGroup ℚ ⧸ U) →
        ∃ R : CurvePoints E (AlgebraicClosure ℚ),
          ∀ g, d.val g = galoisAction E g R - R

theorem main : H1 → H2 → H3 → OMA.R_wpc_sha_finite_R1.H4 := by
  intro hKummer hDiv hSelmer E hE N hN f hf hL0 hL1
  obtain ⟨B, hB⟩ := hSelmer E N f hf hL0 hL1
  refine ⟨B, fun p hp hBp c ⟨P, hP⟩ => ?_⟩
  obtain ⟨Q, rfl⟩ := hDiv E p hp P
  obtain ⟨d, U, hptors, hUnorm, hUopen, hUfin, hUvan, hUinv, hLift, hCoprime⟩ :=
    hKummer E p hp c Q hP
  by_cases hdiv : p ∣ Nat.card (Field.absoluteGaloisGroup ℚ ⧸ U)
  · exact hLift (hB p hp hBp d U hptors hUnorm hUopen hUfin hUvan hUinv hdiv)
  · exact hCoprime hdiv

end OMA.R_wpc_sha_finite_R1_H4_R1
