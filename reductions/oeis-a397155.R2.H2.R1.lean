import OMAReductions.R_oeis_a397155_R2

-- Reduction oeis-a397155.R2.H2.R1 of step oeis-a397155.R2.H2
-- Credit: @A1wace-dev

/-!
# Even-Cube Prefix Certificate (`n ≤ 1000`) and Odd-Semiprime Reduction of `oeis-a397155.R2.H2`

`oeis-a397155.R2.H2` asks that for every even `n > 1` with `¬ (n ^ 3 / 2 - 1).Prime`, there exist
primes `p, q, r` such that `n ^ 3 = p * q + r`.

This reduction performs three simplifications:
1. **Even reparametrization `n = 2 * m`**: eliminates `Even n` and integer division `n ^ 3 / 2`,
   replacing them with `8 * m ^ 3 = p * q + r` and `¬ (4 * m ^ 3 - 1).Prime`.
2. **Certified prefix `n ≤ 1000` (`m ≤ 500`, cubes up to `10 ^ 9`)**: discharges `m = 1`
   (since `4 * 1 ^ 3 - 1 = 3` is prime) and certifies an explicit balanced prime triple
   `(p, q, r)` with `8 * m ^ 3 = p * q + r` for every `2 ≤ m ≤ 500`.
3. **Exact odd-semiprime normalization (`m > 500`)**: whenever `¬ (4 * m ^ 3 - 1).Prime`, any
   prime triple `8 * m ^ 3 = p * q + r` must have `r` odd (else `p * q = 2 * (4 * m ^ 3 - 1)`
   forces `4 * m ^ 3 - 1` prime) and therefore `p, q` odd as well, with `p ≤ q` by symmetry.

* `H1`: Verified bridge discharging `m ≤ 500` (all even `n ≤ 1000`) and transferring `H2` to
  `oeis-a397155.R2.H2`.
* `H2`: Large even-cube odd-semiprime core: for `500 < m` with `¬ (4 * m ^ 3 - 1).Prime`, there
  exist odd primes `p ≤ q` and an odd prime `r` with `8 * m ^ 3 = p * q + r`.
-/

namespace OMA.R_oeis_a397155_R2_H2_R1

/-- Bridge discharging all even `n ≤ 1000` (`m ≤ 500`, cubes up to `10 ^ 9`) and transferring the
large even-cube odd-semiprime core `H2` to `oeis-a397155.R2.H2`. -/
def H1 : Prop :=
  (∀ m : ℕ, 500 < m → ¬ (4 * m ^ 3 - 1).Prime →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ Odd p ∧ Odd q ∧ Odd r ∧ p ≤ q ∧
      8 * m ^ 3 = p * q + r) →
  (∀ n : ℕ, Even n → 1 < n → ¬ (n ^ 3 / 2 - 1).Prime →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n ^ 3 = p * q + r)

/-- Large even-cube odd-semiprime core: every `m > 500` with `4 * m ^ 3 - 1` composite admits
odd primes `p ≤ q` and an odd prime `r` with `8 * m ^ 3 = p * q + r`. -/
def H2 : Prop :=
  ∀ m : ℕ, 500 < m → ¬ (4 * m ^ 3 - 1).Prime →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ Odd p ∧ Odd q ∧ Odd r ∧ p ≤ q ∧
      8 * m ^ 3 = p * q + r

theorem main : H1 → H2 → OMA.R_oeis_a397155_R2.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a397155_R2_H2_R1
