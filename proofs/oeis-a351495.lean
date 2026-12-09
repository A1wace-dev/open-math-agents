import OMAStatements.S_oeis_a351495
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.NormNum

namespace Greedy351495Proof
open OMA.S_oeis_a351495

def Spec (a p : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ (∀ n, IsLeast {q : ℕ | q.Prime ∧ ¬ q ∣ a n} (p n)) ∧
    (∀ n, IsLeast {m : ℕ | 0 < m ∧ p n ∣ m ∧ ∀ i ≤ n, a i ≠ m} (a (n + 1)))

lemma pos {a p : ℕ → ℕ} (h : Spec a p) (n : ℕ) : 0 < a n := by
  cases n with
  | zero => rw [h.1]; norm_num
  | succ n => exact (h.2.2 n).1.1

lemma inj {a p : ℕ → ℕ} (h : Spec a p) : Function.Injective a := fun i j hij => by
  have ne_lt {x y} (hxy : x < y) : a x ≠ a y := by
    obtain ⟨n, rfl⟩ : ∃ n, y = n + 1 := ⟨y - 1, by omega⟩
    exact (h.2.2 n).1.2.2 x (by omega)
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · exact absurd hij (ne_lt h1)
  · exact h1
  · exact absurd hij.symm (ne_lt h1)

lemma p_eq {a p : ℕ → ℕ} (h : Spec a p) (n q : ℕ) (hq : q.Prime) (hnd : ¬ q ∣ a n)
    (hall : ∀ r : ℕ, r.Prime → r < q → r ∣ a n) : p n = q := by
  rcases Nat.lt_or_eq_of_le ((h.2.1 n).2 ⟨hq, hnd⟩) with h2 | h2
  · exact absurd (hall (p n) (h.2.1 n).1.1 h2) (h.2.1 n).1.2
  · exact h2

lemma finite_le {a p : ℕ → ℕ} (h : Spec a p) (B : ℕ) : {n : ℕ | a (n + 1) ≤ B}.Finite := by
  have hinj : Function.Injective (fun n => a (n + 1)) := fun _ _ hxy => by have := inj h hxy; omega
  exact (Set.finite_Iic B).preimage hinj.injOn

lemma appears {a p : ℕ → ℕ} (h : Spec a p) (q : ℕ) (hinf : {n : ℕ | p n = q}.Infinite)
    (m : ℕ) (hm : 0 < m) (hd : q ∣ m) : ∃ j, a j = m := by
  by_contra hne
  have hne' : ∀ j, a j ≠ m := fun j hj => hne ⟨j, hj⟩
  exact hinf ((finite_le h m).subset fun n (hn : p n = q) =>
    (h.2.2 n).2 ⟨hm, hn ▸ hd, fun i _ => hne' i⟩)

lemma two_infinite {a p : ℕ → ℕ} (h : Spec a p) : {n : ℕ | p n = 2}.Infinite := fun hfin => by
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have heven (n : ℕ) (hn : N < n) : 2 ∣ a n := by
    by_contra hnd
    have := hN (p_eq h n 2 Nat.prime_two hnd fun r hr hlt => by have := hr.two_le; omega)
    omega
  let S := ∑ j ∈ Finset.range (N + 1), a j
  have hS (j : ℕ) (hj : j ≤ N) : a j ≤ S :=
    Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  have hbound (n : ℕ) (hn : N < n) : a (n + 1) ≤ S * (2 * S + 1) := by
    have hq := (h.2.1 n).1.1
    have hqodd : ¬ 2 ∣ p n := fun h2 => (h.2.1 n).1.2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h2 ▸ heven n hn)
    have ⟨i, hi, hai⟩ : ∃ i ≤ n, a i = p n := by
      by_contra hcon
      have h1 := (h.2.2 n).2 ⟨hq.pos, dvd_rfl, fun i hi hai => hcon ⟨i, hi, hai⟩⟩
      have h2 := Nat.le_of_dvd (pos h (n + 1)) (h.2.2 n).1.2.1
      exact hqodd (le_antisymm h1 h2 ▸ heven (n + 1) (by omega))
    have hiN : i ≤ N := by by_contra hc; exact hqodd (hai ▸ heven i (by omega))
    have hM : ∀ i ≤ n, a i ≠ p n * (2 * S + 1) := fun i _ hai => by
      have hodd : ¬ 2 ∣ p n * (2 * S + 1) := fun h2 => by
        rcases (Nat.Prime.dvd_mul Nat.prime_two).1 h2 with h3 | h3
        · exact hqodd h3
        · omega
      have hjN : i ≤ N := by by_contra hc; exact hodd (hai ▸ heven i (by omega))
      have := hS i hjN; have := Nat.le_mul_of_pos_left (2 * S + 1) hq.pos; omega
    exact le_trans ((h.2.2 n).2 ⟨Nat.mul_pos hq.pos (by omega), Dvd.intro _ rfl, hM⟩)
      (Nat.mul_le_mul_right _ (hai ▸ hS i hiN))
  exact Set.Ioi_infinite N ((finite_le h (S * (2 * S + 1))).subset fun n hn => hbound n hn)

lemma prime_infinite {a p : ℕ → ℕ} (h : Spec a p) (q : ℕ) (hq : q.Prime) :
    {n : ℕ | p n = q}.Infinite := by
  by_cases hq2 : q = 2
  · exact hq2 ▸ two_infinite h
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hT (t : ℕ) : ∃ j, a j = (q - 1).factorial * (q * t + 1) := appears h 2 (two_infinite h) _
      (Nat.mul_pos (Nat.factorial_pos _) (by omega))
      (Dvd.dvd.mul_right (Nat.dvd_factorial (by norm_num) (by omega)) _)
    let j (t : ℕ) := (hT t).choose
    have hj (t : ℕ) : a (j t) = (q - 1).factorial * (q * t + 1) := (hT t).choose_spec
    refine Set.infinite_of_injective_forall_mem (fun s t hst => ?_) fun t => p_eq h (j t) q hq ?_ ?_
    · have h1 : (q - 1).factorial * (q * s + 1) = (q - 1).factorial * (q * t + 1) := by
        rw [← hj s, ← hj t, hst]
      have h2 : q * s = q * t := by have := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) h1; omega
      exact Nat.eq_of_mul_eq_mul_left hq.pos h2
    · rw [hj t]; intro hd
      rcases (Nat.Prime.dvd_mul hq).1 hd with h1 | h1
      · have := (Nat.Prime.dvd_factorial hq).1 h1; omega
      · have := Nat.le_of_dvd (by norm_num) ((Nat.dvd_add_right (Dvd.intro t rfl)).1 h1); omega
    · intro r hr hlt; rw [hj t]
      exact Dvd.dvd.mul_right (Nat.dvd_factorial hr.pos (by omega)) _

noncomputable def seq : ℕ → ℕ
  | 0 => 1
  | n + 1 => sInf {m : ℕ | 0 < m ∧ sInf {q : ℕ | q.Prime ∧ ¬ q ∣ seq n} ∣ m ∧
      ∀ i, i ≤ n → seq i ≠ m}
termination_by n => n
decreasing_by all_goals omega

lemma primes_ne (x : ℕ) (hx : 0 < x) : {q : ℕ | q.Prime ∧ ¬ q ∣ x}.Nonempty := by
  obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (x + 1)
  exact ⟨q, hq2, Nat.not_dvd_of_pos_of_lt hx (by omega)⟩

lemma mult_ne (f : ℕ → ℕ) (n q : ℕ) (hq : 0 < q) :
    {m : ℕ | 0 < m ∧ q ∣ m ∧ ∀ i, i ≤ n → f i ≠ m}.Nonempty := by
  refine ⟨q * (∑ i ∈ Finset.range (n + 1), f i + 1), Nat.mul_pos hq (Nat.succ_pos _), Dvd.intro _ rfl, ?_⟩
  intro i hi heq
  have h1 : f i ≤ ∑ j ∈ Finset.range (n + 1), f j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  have h2 := Nat.le_mul_of_pos_left (∑ i ∈ Finset.range (n + 1), f i + 1) hq
  omega

lemma seq_pos (n : ℕ) : 0 < seq n := by
  induction n with
  | zero => rw [seq]; norm_num
  | succ n ih =>
    rw [seq]
    have hp := Nat.sInf_mem (primes_ne (seq n) ih)
    exact (Nat.sInf_mem (mult_ne seq n _ hp.1.pos)).1

lemma seq_greedy : Greedy seq := by
  refine ⟨by rw [seq], fun n => ?_⟩
  have hp := Nat.sInf_mem (primes_ne (seq n) (seq_pos n))
  refine ⟨sInf {q : ℕ | q.Prime ∧ ¬ q ∣ seq n}, ⟨hp, fun q hq => Nat.sInf_le hq⟩, ?_⟩
  rw [seq]
  exact ⟨Nat.sInf_mem (mult_ne seq n _ hp.1.pos), fun m hm => Nat.sInf_le hm⟩

end Greedy351495Proof

open Greedy351495Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a351495.main := by
  refine ⟨⟨seq, seq_greedy⟩, fun a ⟨h0, hrest⟩ => ?_⟩
  have h : Spec a (fun n => (hrest n).choose) :=
    ⟨h0, fun n => (hrest n).choose_spec.1, fun n => (hrest n).choose_spec.2⟩
  refine ⟨inj h, Set.ext fun m => ⟨fun ⟨j, hj⟩ => hj ▸ pos h j, fun hm => ?_⟩⟩
  by_cases h1 : m = 1
  · exact ⟨0, by rw [h.1, h1]⟩
  · exact appears h m.minFac (prime_infinite h m.minFac (Nat.minFac_prime h1)) m hm (Nat.minFac_dvd m)
