import OMAStatements.S_oeis_a342158
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

namespace DecimalRemainder
open OMA.S_oeis_a342158

lemma prefix_large {q r x : ℕ} (h : Prefix q r x) : 10 ≤ x := by
  rcases h with ⟨hq, _, _, e, m, _, rfl⟩
  have := Nat.one_le_pow e 10 (by omega); nlinarith

lemma prefix_leading {q r x : ℕ} (h : Prefix q r x) : Leading q x := by
  rcases h with ⟨hq, hq', hr, e, m, hm, rfl⟩
  refine ⟨hq, hq', e + 1, ?_, ?_⟩ <;> rw [pow_succ] <;> nlinarith

structure State where
  seen : Finset ℕ
  last : ℕ
  required : ℕ
  required_lt : required < 10

def Candidate (s : State) (x : ℕ) : Prop :=
  x ∉ s.seen ∧ (s.required ≠ 0 → Leading s.required x) ∧ Admissible s.last x

lemma hasCandidate (s : State) : ∃ x, Candidate s x := by
  let d := if s.required = 0 then 1 else s.required
  have hd : 0 < d ∧ d < 10 := by dsimp [d]; split <;> have := s.required_lt <;> omega
  let e := s.seen.sup id
  let x := (10 * d + s.last % d) * 10 ^ e
  have hp : Prefix d (s.last % d) x :=
    ⟨hd.1, hd.2, by have := Nat.mod_lt s.last hd.1; omega, e, 0, by positivity, by simp [x]⟩
  refine ⟨x, fun hx => ?_, fun h => by simpa [d, h] using prefix_leading hp, Or.inr ⟨d, s.last % d, hp, rfl⟩⟩
  have hle : x ≤ e := Finset.le_sup (f := id) hx
  have hpow : e < 10 ^ e := Nat.lt_pow_self (by decide)
  have hscale : 10 ^ e ≤ x := by simpa [x] using Nat.mul_le_mul_right (10 ^ e) (show 1 ≤ 10 * d + s.last % d by omega)
  omega

noncomputable def pick (s : State) : ℕ := by classical exact Nat.find (hasCandidate s)
lemma pick_cand (s : State) : Candidate s (pick s) := by classical exact Nat.find_spec (hasCandidate s)

lemma candidate_pos {s : State} {x : ℕ} (h : Candidate s x) : 0 < x := by
  rcases h.2.2 with h | ⟨q, r, h, _⟩
  · exact h.1
  · have := prefix_large h; omega

noncomputable def state : ℕ → State
  | 0 => ⟨{1}, 1, 0, by decide⟩
  | n + 1 =>
    let s := state n
    { seen := insert (pick s) s.seen
      last := pick s
      required := if pick s < 10 then s.last % pick s else 0
      required_lt := by
        split
        · have := Nat.mod_lt s.last (candidate_pos (pick_cand s)); omega
        · omega }

noncomputable def seq (n : ℕ) : ℕ := (state n).last

lemma seq_cand (n : ℕ) : Candidate (state n) (seq (n + 1)) := by
  classical exact Nat.find_spec (hasCandidate (state n))

lemma mem_seen {x n : ℕ} : x ∈ (state n).seen ↔ ∃ i ≤ n, seq i = x := by
  induction n with
  | zero => simp [state, seq, eq_comm]
  | succ n ih =>
    change x ∈ insert (seq (n + 1)) (state n).seen ↔ _
    rw [Finset.mem_insert, ih]
    constructor
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, h⟩
      by_cases he : i = n + 1
      · exact .inl (he ▸ h).symm
      · exact .inr ⟨i, by omega, h⟩

lemma seq_inj : Function.Injective seq := by
  have h (i j) (hij : i < j) : seq i ≠ seq j := fun he => by
    cases j with
    | zero => omega
    | succ j => exact (seq_cand j).1 (mem_seen.mpr ⟨i, by omega, he⟩)
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (h i j hij he).elim
  · exact hij
  · exact (h j i hij he.symm).elim

lemma seq_valid : Valid seq := by
  refine ⟨seq_inj, fun | 0 => by simp [state, seq] | n + 1 => candidate_pos (seq_cand n), fun n => ?_⟩
  rcases (seq_cand n).2.2 with ⟨_, hx, hr⟩ | h
  · have hn : (state (n + 1)).required = seq n % seq (n + 1) := if_pos hx
    refine .inl ⟨hx, ?_⟩
    change 0 < seq n % seq (n + 1) at hr
    simpa only [hn] using (seq_cand (n + 1)).2.1 (hn.symm ▸ hr.ne')
  · exact .inr h

lemma seq_earliest : Earliest seq := by
  refine ⟨seq_valid, fun a ha n h => ?_⟩
  cases n with
  | zero => exact ha.2.1 0
  | succ n =>
    classical
    refine Nat.find_min' (hasCandidate (state n)) ⟨fun hs => ?_, fun hn => ?_, ?_⟩
    · obtain ⟨i, hi, he⟩ := mem_seen.mp hs
      have := ha.1 ((h i (by omega)).symm.trans he); omega
    · cases n with
      | zero => exact (hn rfl).elim
      | succ k =>
        have hk : seq (k + 1) < 10 := by by_contra hh; exact hn (if_neg hh)
        have hreq : (state (k + 1)).required = seq k % seq (k + 1) := if_pos hk
        rw [hreq, h k (by omega), h (k + 1) (by omega)]
        rcases ha.2.2 k with ⟨_, hd⟩ | ⟨q, r, hp, _⟩
        · exact hd
        · have := prefix_large hp; have := h (k + 1) (by omega); omega
    · change Admissible (seq n) (a (n + 1))
      rw [h n (by omega)]
      rcases ha.2.2 n with ⟨hn', hl⟩ | hp
      · exact .inl ⟨ha.2.1 _, hn', hl.1⟩
      · exact .inr hp

lemma eventually_large (x : ℕ) : ∃ N : ℕ, ∀ n ≥ N, x < seq n := by
  obtain ⟨b, hb⟩ := ((Set.finite_Iic x).preimage seq_inj.injOn).bddAbove
  refine ⟨b + 1, fun n hn => ?_⟩
  by_contra h; have := hb (show n ∈ seq ⁻¹' Set.Iic x from Nat.le_of_not_lt h); omega

lemma appears_if_often (x : ℕ) (h : ∀ N, ∃ n ≥ N, 10 ≤ seq n ∧ Admissible (seq n) x) :
    ∃ i, seq i = x := by
  by_contra hx; push Not at hx
  obtain ⟨N, hN⟩ := eventually_large x
  obtain ⟨n, hn, hlarge, ha⟩ := h (N + 1)
  have hneed : (state n).required = 0 := match n with | 0 => rfl | _ + 1 => if_neg (not_lt.mpr hlarge)
  have hc : Candidate (state n) x := ⟨fun hs => by obtain ⟨i, _, he⟩ := mem_seen.mp hs; exact hx i he,
    by simp [hneed], ha⟩
  have hle : seq (n + 1) ≤ x := by classical exact Nat.find_min' (hasCandidate (state n)) hc
  exact absurd hle (not_le_of_gt (hN (n + 1) (by omega)))

lemma often_residue {q r : ℕ} (hr : r < q) (N : ℕ) :
    ∃ n ≥ N, 10 ≤ seq n ∧ seq n % q = r := by
  let B := (Finset.range N).sup seq
  let e := B + 2 * q
  let p := 10 ^ e
  let base := 10 * p
  let x := q * (base / q + 1) + r
  have hpow : e < p := Nat.lt_pow_self (by omega)
  have hdiv := Nat.mod_add_div base q
  have hmod : base % q < q := Nat.mod_lt _ (by omega)
  have hx : x = q * (base / q) + q + r := by simp [x, Nat.mul_add]
  have hgap : base ≤ x ∧ x - base < p := by dsimp [e] at hpow; omega
  have hp : Prefix 1 0 x := ⟨by omega, by omega, by omega, e, x - base, hgap.2, by change x = base + (x - base); omega⟩
  obtain ⟨B', hB'⟩ := eventually_large 9
  obtain ⟨n, hn⟩ := appears_if_often x fun M => ⟨max M B', le_max_left _ _, hB' _ (le_max_right _ _), .inr ⟨1, 0, hp, Nat.mod_one _⟩⟩
  refine ⟨n, ?_, hn ▸ prefix_large hp, by rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
  by_contra h; have hle : seq n ≤ B := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_of_not_le h))
  dsimp [e] at hpow; omega

lemma seq_range (x : ℕ) : (∃ n, seq n = x) ↔ Allowed x := by
  constructor
  · rintro ⟨n, rfl⟩
    cases n with
    | zero => exact .inl ⟨by simp [seq, state], by simp [seq, state]⟩
    | succ n =>
      rcases (seq_cand n).2.2 with ⟨hp, hl, _⟩ | ⟨q, r, hq, hr⟩
      · exact .inl ⟨hp, hl⟩
      · exact .inr ⟨q, r, hq, hr ▸ Nat.mod_lt _ hq.1⟩
  · rintro (⟨hp, hl⟩ | ⟨q, r, hp, hr⟩)
    · by_cases he : x = 1
      · exact ⟨0, he.symm⟩
      · exact appears_if_often x fun N =>
          let ⟨n, hn, hl', hm⟩ := often_residue (q := x) (r := 1) (by omega) N
          ⟨n, hn, hl', .inl ⟨hp, hl, by omega⟩⟩
    · exact appears_if_often x fun N =>
        let ⟨n, hn, hl', hm⟩ := often_residue hr N
        ⟨n, hn, hl', .inr ⟨q, r, hp, hm⟩⟩

end DecimalRemainder

open DecimalRemainder OMA.S_oeis_a342158 in
theorem OMA.solution : type_of% @OMA.S_oeis_a342158.main :=
  ⟨seq, ⟨seq_earliest, seq_range⟩, fun a ha => funext fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih => exact le_antisymm (ha.1.2 seq seq_valid n ih) (seq_earliest.2 a ha.1.1 n fun i hi => (ih i hi).symm)⟩
