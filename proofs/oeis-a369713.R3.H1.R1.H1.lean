import OMAReductions.R_oeis_a369713_R3_H1_R1

-- Proof of oeis-a369713.R3.H1.R1.H1
-- Credit: @A1wace-dev

/-
# Proof of `oeis-a369713.R3.H1.R1.H1`

We prove:
1. Strict cardinality drop under proper additive coarsening of `Nat.Partition k`.
2. Existence of the Möbius function `muPart k : Nat.Partition k → ℤ` via `WellFounded.fix` on
   `p.parts.card`.
3. Exact poset isomorphism `p ↦ p.parts.map (2 ^ ·)` between `Nat.Partition k` (additive
   refinement) and `factorizations (2 ^ k)` (multiplicative `Refines`) for `k ≥ 1`.
4. Base cases `k = 0` (`2^0 = 1`) and `k = 1` (`2^1 = 2`), plus pure-`ℕ` to `Real.rpow` transfer.
-/

open Finset OMA.S_oeis_a369713 A369713CanonicalPrimes
open scoped BigOperators Classical

private def AddRefines {k : ℕ} (p q : Nat.Partition k) : Prop :=
  ∃ blocks : Multiset (Multiset ℕ), blocks.sum = p.parts ∧ blocks.map Multiset.sum = q.parts

private lemma blocks_add_card_le (blocks : Multiset (Multiset ℕ))
    (hpos : ∀ b ∈ blocks, 1 ≤ b.card) :
    blocks.card ≤ blocks.sum.card ∧
      (blocks.card = blocks.sum.card → blocks.sum = blocks.map Multiset.sum) := by
  induction blocks using Multiset.induction_on with
  | empty => simp
  | cons b bs ih =>
    have hb : 1 ≤ b.card := hpos b (Multiset.mem_cons_self _ _)
    have hbs : ∀ c ∈ bs, 1 ≤ c.card := fun c hc => hpos c (Multiset.mem_cons_of_mem hc)
    obtain ⟨hle, heq⟩ := ih hbs
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add, Multiset.map_cons]
    refine ⟨by omega, fun h => ?_⟩
    have hb1 : b.card = 1 := by omega
    have hbs_eq : bs.card = bs.sum.card := by omega
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hb1
    rw [heq hbs_eq]
    simp

private lemma addRefines_card_lt {k : ℕ} {p q : Nat.Partition k}
    (hne : p ≠ q) (href : AddRefines p q) : q.parts.card < p.parts.card := by
  obtain ⟨blocks, hp, hq⟩ := href
  have hpos : ∀ b ∈ blocks, 1 ≤ b.card := by
    intro b hb
    have hmem : b.sum ∈ q.parts := by
      rw [← hq]
      exact Multiset.mem_map_of_mem _ hb
    have hsum_pos : 0 < b.sum := q.parts_pos hmem
    by_contra h0
    have hcard0 : b.card = 0 := by omega
    have hb0 : b = 0 := Multiset.card_eq_zero.mp hcard0
    rw [hb0] at hsum_pos
    simp at hsum_pos
  obtain ⟨hle, heq⟩ := blocks_add_card_le blocks hpos
  rw [← hq, Multiset.card_map, ← hp]
  refine lt_of_le_of_ne hle fun hcard => hne ?_
  ext
  rw [← hp, ← hq, heq hcard]

private lemma exists_muPart (k : ℕ) :
    ∃ mu : Nat.Partition k → ℤ,
      (∀ p : Nat.Partition k, p.parts = {k} → mu p = 1) ∧
      (∀ p : Nat.Partition k, p.parts ≠ {k} →
        mu p = -∑ q ∈ Finset.univ.filter (fun q : Nat.Partition k =>
          p ≠ q ∧ AddRefines p q), mu q) := by
  let wf : WellFounded (InvImage (· < ·) (fun p : Nat.Partition k => p.parts.card)) :=
    measure (fun p : Nat.Partition k => p.parts.card) |>.wf
  let F : ∀ p : Nat.Partition k,
      (∀ q : Nat.Partition k, q.parts.card < p.parts.card → ℤ) → ℤ :=
    fun p rec =>
      if p.parts = {k} then 1
      else -∑ q ∈ (Finset.univ.filter (fun q : Nat.Partition k => p ≠ q ∧ AddRefines p q)).attach,
        rec q.1 (addRefines_card_lt (mem_filter.mp q.2).2.1 (mem_filter.mp q.2).2.2)
  let mu : Nat.Partition k → ℤ := WellFounded.fix wf F
  refine ⟨mu, ?_, ?_⟩
  · intro p hp
    have hfix : mu p = F p (fun q _ => mu q) := WellFounded.fix_eq wf F p
    rw [hfix]
    dsimp only [F]
    rw [if_pos hp]
  · intro p hp
    have hfix : mu p = F p (fun q _ => mu q) := WellFounded.fix_eq wf F p
    rw [hfix]
    dsimp only [F]
    rw [if_neg hp]
    congr 1
    exact Finset.sum_attach (Finset.univ.filter (fun q : Nat.Partition k =>
      p ≠ q ∧ AddRefines p q)) mu

private lemma multiset_prod_two_pow (s : Multiset ℕ) :
    (s.map (fun a => 2 ^ a)).prod = 2 ^ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp [ih, pow_add]

private lemma multiset_map_sum_two_pow (blocks : Multiset (Multiset ℕ)) :
    (blocks.map (Multiset.map (fun a => 2 ^ a))).sum = blocks.sum.map (fun a => 2 ^ a) := by
  induction blocks using Multiset.induction_on with
  | empty => simp
  | cons b bs ih =>
    simp [Multiset.map_add, ih]

private lemma multiset_map_sum_log2 (blocks : Multiset (Multiset ℕ)) :
    (blocks.map (Multiset.map (Nat.log 2))).sum = blocks.sum.map (Nat.log 2) := by
  induction blocks using Multiset.induction_on with
  | empty => simp
  | cons b bs ih =>
    simp [Multiset.map_add, ih]

private lemma map_two_pow_log2_id {s : Multiset ℕ} (hs : ∀ m ∈ s, ∃ a : ℕ, 1 ≤ a ∧ m = 2 ^ a) :
    (s.map (Nat.log 2)).map (fun a => 2 ^ a) = s := by
  rw [Multiset.map_map]
  have hcongr : ∀ m ∈ s, ((fun a => 2 ^ a) ∘ Nat.log 2) m = m := by
    intro m hm
    obtain ⟨a, _, rfl⟩ := hs m hm
    simp [Nat.log_pow (by norm_num : 1 < 2)]
  calc s.map ((fun a => 2 ^ a) ∘ Nat.log 2) = s.map id := Multiset.map_congr rfl hcongr
    _ = s := Multiset.map_id s

private lemma map_log2_two_pow_id (s : Multiset ℕ) :
    (s.map (fun a => 2 ^ a)).map (Nat.log 2) = s := by
  rw [Multiset.map_map]
  have hcongr : ∀ a ∈ s, (Nat.log 2 ∘ fun b => 2 ^ b) a = a := by
    intro a _
    simp [Nat.log_pow (by norm_num : 1 < 2)]
  calc s.map (Nat.log 2 ∘ fun b => 2 ^ b) = s.map id := Multiset.map_congr rfl hcongr
    _ = s := Multiset.map_id s

private lemma pow_two_of_mem_factorizations {k m : ℕ} {x : Multiset ℕ}
    (hx : x ∈ factorizations (2 ^ k)) (hm : m ∈ x) :
    ∃ a : ℕ, 1 ≤ a ∧ m = 2 ^ a := by
  have hm2 : 2 ≤ m := factor_ge_two hx m hm
  have hprod : x.prod = 2 ^ k := (mem_filter.mp hx).2
  have hdvd : m ∣ 2 ^ k := hprod ▸ Multiset.dvd_prod hm
  obtain ⟨a, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have ha : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0
    simp at hm2
  exact ⟨a, ha, rfl⟩

private def toFact {k : ℕ} (p : Nat.Partition k) : Multiset ℕ :=
  p.parts.map (fun a => 2 ^ a)

private lemma toFact_injective (k : ℕ) : Function.Injective (@toFact k) := by
  intro p q h
  have hpow : Function.Injective (fun a : ℕ => 2 ^ a) :=
    Nat.pow_right_injective (by norm_num)
  have hparts : p.parts = q.parts := Multiset.map_injective hpow h
  exact Nat.Partition.ext hparts

private lemma toFact_mem {k : ℕ} (p : Nat.Partition k) : toFact p ∈ factorizations (2 ^ k) := by
  refine mem_factors ?_ ?_
  · dsimp only [toFact]
    rw [multiset_prod_two_pow, p.parts_sum]
  · intro m hm
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hm
    have hapos : 0 < a := p.parts_pos ha
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hapos)

private lemma toFact_surj {k : ℕ} {x : Multiset ℕ} (hx : x ∈ factorizations (2 ^ k)) :
    ∃ p : Nat.Partition k, toFact p = x := by
  have hall : ∀ m ∈ x, ∃ a : ℕ, 1 ≤ a ∧ m = 2 ^ a := fun m hm =>
    pow_two_of_mem_factorizations hx hm
  let s : Multiset ℕ := x.map (Nat.log 2)
  have hs_pos : ∀ {a : ℕ}, a ∈ s → 0 < a := by
    intro a ha
    obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨b, hb, rfl⟩ := hall m hm
    rw [Nat.log_pow (by norm_num : 1 < 2)]
    omega
  have hs_map : s.map (fun a => 2 ^ a) = x := map_two_pow_log2_id hall
  have hs_sum : s.sum = k := by
    have hpow : 2 ^ s.sum = 2 ^ k := by
      rw [← multiset_prod_two_pow, hs_map]
      exact (mem_filter.mp hx).2
    exact Nat.pow_right_injective (by norm_num) hpow
  exact ⟨⟨s, hs_pos, hs_sum⟩, hs_map⟩

private lemma refines_toFact_iff {k : ℕ} (p q : Nat.Partition k) :
    Refines (toFact p) (toFact q) ↔ AddRefines p q := by
  constructor
  · rintro ⟨blocks', hsum', hprod'⟩
    refine ⟨blocks'.map (Multiset.map (Nat.log 2)), ?_, ?_⟩
    · rw [multiset_map_sum_log2, hsum', toFact, map_log2_two_pow_id]
    · rw [Multiset.map_map]
      have hcongr : ∀ b ∈ blocks', (Multiset.sum ∘ Multiset.map (Nat.log 2)) b =
          Nat.log 2 b.prod := by
        intro b hb
        have hb_pow : ∀ m ∈ b, ∃ a : ℕ, 1 ≤ a ∧ m = 2 ^ a := by
          intro m hm
          have hmsum : m ∈ toFact p := by
            obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem hb
            rw [← hsum', hrest, Multiset.sum_cons]
            exact Multiset.mem_add.mpr (Or.inl hm)
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hmsum
          exact ⟨a, p.parts_pos ha, rfl⟩
        have hb_eq : ((b.map (Nat.log 2)).map (fun a => 2 ^ a)).prod = b.prod := by
          rw [map_two_pow_log2_id hb_pow]
        have hprod_eq : b.prod = 2 ^ (b.map (Nat.log 2)).sum := by
          rw [← hb_eq, multiset_prod_two_pow]
        dsimp only [Function.comp]
        rw [hprod_eq, Nat.log_pow (by norm_num : 1 < 2)]
      calc blocks'.map (Multiset.sum ∘ Multiset.map (Nat.log 2))
          = blocks'.map (Nat.log 2 ∘ Multiset.prod) := Multiset.map_congr rfl hcongr
        _ = (blocks'.map Multiset.prod).map (Nat.log 2) := (Multiset.map_map _ _ _).symm
        _ = (toFact q).map (Nat.log 2) := by rw [hprod']
        _ = q.parts := map_log2_two_pow_id q.parts
  · rintro ⟨blocks, hsum, hmap⟩
    refine ⟨blocks.map (Multiset.map (fun a => 2 ^ a)), ?_, ?_⟩
    · rw [multiset_map_sum_two_pow, hsum]
      rfl
    · rw [Multiset.map_map]
      have hcongr : ∀ b ∈ blocks, (Multiset.prod ∘ Multiset.map (fun a => 2 ^ a)) b =
          ((fun a => 2 ^ a) ∘ Multiset.sum) b := fun b _ => multiset_prod_two_pow b
      calc blocks.map (Multiset.prod ∘ Multiset.map (fun a => 2 ^ a))
          = blocks.map ((fun a => 2 ^ a) ∘ Multiset.sum) := Multiset.map_congr rfl hcongr
        _ = (blocks.map Multiset.sum).map (fun a => 2 ^ a) := (Multiset.map_map _ _ _).symm
        _ = toFact q := by rw [hmap]; rfl

private lemma base_k_zero (C : ℕ) :
    ∃ mu : Multiset ℕ → ℤ, FollowsMoebius (2 ^ 0) mu ∧
      (∑ x ∈ factorizations (2 ^ 0), ((mu x).natAbs : ℝ)) ≤
        Real.rpow ((2 ^ 0 : ℕ) : ℝ) (C : ℝ) := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · constructor
    · simp
    · intro x hx hne
      simp only [pow_zero, ↓reduceIte] at hne
      exfalso
      have hprod : x.prod = 1 := by simpa using (mem_filter.mp hx).2
      have hge2 : ∀ a ∈ x, 2 ≤ a := factor_ge_two hx
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
      have ha2 : 2 ≤ a := hge2 a ha
      have hdvd : a ∣ 1 := hprod ▸ Multiset.dvd_prod ha
      have hle1 : a ≤ 1 := Nat.le_of_dvd one_pos hdvd
      omega
  · have hfact1 : factorizations (2 ^ 0) = {0} := by
      ext x
      simp only [mem_singleton]
      constructor
      · intro hx
        have hprod : x.prod = 1 := by simpa using (mem_filter.mp hx).2
        by_contra hne
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        have ha2 : 2 ≤ a := factor_ge_two hx a ha
        have hdvd : a ∣ 1 := hprod ▸ Multiset.dvd_prod ha
        have hle1 : a ≤ 1 := Nat.le_of_dvd one_pos hdvd
        omega
      · rintro rfl
        exact mem_factors (by simp) (by simp)
    rw [hfact1]
    simp

private lemma base_k_one (C : ℕ) :
    ∃ mu : Multiset ℕ → ℤ, FollowsMoebius (2 ^ 1) mu ∧
      (∑ x ∈ factorizations (2 ^ 1), ((mu x).natAbs : ℝ)) ≤
        Real.rpow ((2 ^ 1 : ℕ) : ℝ) (C : ℝ) := by
  have hfact2 : factorizations (2 ^ 1) = {{2}} := by
    ext x
    simp only [mem_singleton]
    constructor
    · intro hx
      obtain ⟨p, rfl⟩ := toFact_surj hx
      have hp_eq : p.parts = {1} := by
        have hsum : p.parts.sum = 1 := p.parts_sum
        have hp_ne : p.parts ≠ 0 := by
          intro h0
          rw [h0] at hsum
          simp at hsum
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hp_ne
        obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ha
        rw [hs, Multiset.sum_cons] at hsum
        have hapos : 0 < a := p.parts_pos ha
        have ha1 : a = 1 := by omega
        have hs0 : s = 0 := by
          by_contra hsne
          obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hsne
          have hbpos : 0 < b := p.parts_pos (by rw [hs]; exact Multiset.mem_cons_of_mem hb)
          have hbsum : b ≤ s.sum := Multiset.le_sum_of_mem hb
          omega
        rw [hs, ha1, hs0]
        rfl
      rw [toFact, hp_eq]
      simp
    · rintro rfl
      exact mem_factors (by simp) (by simp)
  refine ⟨fun _ => 1, ?_, ?_⟩
  · constructor
    · simp
    · intro x hx hne
      rw [hfact2, mem_singleton] at hx
      subst hx
      simp at hne
  · rw [hfact2]
    simp only [sum_singleton, Int.natAbs_one, Nat.cast_one, pow_one, Nat.cast_ofNat]
    change (1 : ℝ) ≤ (2 : ℝ) ^ (C : ℝ)
    rw [Real.rpow_natCast]
    exact one_le_pow₀ (by norm_num)

theorem OMA.solution : OMA.R_oeis_a369713_R3_H1_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨(C : ℝ), Nat.cast_nonneg C, fun k => ?_⟩
  rcases lt_or_ge k 2 with hk2 | hk2
  · interval_cases k
    · exact base_k_zero C
    · exact base_k_one C
  · obtain ⟨muP, htop, hrec⟩ := exists_muPart k
    have hbound_nat : (∑ p : Nat.Partition k, (muP p).natAbs) ≤ 2 ^ (C * k) :=
      hC k hk2 muP htop hrec
    let invP : ∀ {x : Multiset ℕ}, x ∈ factorizations (2 ^ k) → Nat.Partition k :=
      fun hx => Classical.choose (toFact_surj hx)
    have hinv_spec : ∀ {x : Multiset ℕ} (hx : x ∈ factorizations (2 ^ k)),
        toFact (invP hx) = x := fun hx => Classical.choose_spec (toFact_surj hx)
    have hinv_toFact : ∀ p : Nat.Partition k, invP (toFact_mem p) = p := fun p =>
      toFact_injective k (hinv_spec (toFact_mem p))
    let mu : Multiset ℕ → ℤ := fun x =>
      if hx : x ∈ factorizations (2 ^ k) then muP (invP hx) else 0
    have hmu_toFact : ∀ p : Nat.Partition k, mu (toFact p) = muP p := by
      intro p
      dsimp only [mu]
      rw [dif_pos (toFact_mem p), hinv_toFact p]
    have h2k_ne1 : 2 ^ k ≠ 1 := by
      have : 4 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk2)
      omega
    have htop_part : ∃ p₀ : Nat.Partition k, p₀.parts = {k} := by
      refine ⟨⟨{k}, ?_, by simp⟩, rfl⟩
      intro a ha
      have ha_eq : a = k := Multiset.mem_singleton.mp ha
      omega
    refine ⟨mu, ?_, ?_⟩
    · constructor
      · rw [if_neg h2k_ne1]
        obtain ⟨p₀, hp₀⟩ := htop_part
        have htf : toFact p₀ = {2 ^ k} := by simp [toFact, hp₀]
        rw [← htf, hmu_toFact p₀, htop p₀ hp₀]
      · intro x hx hne
        rw [if_neg h2k_ne1] at hne
        obtain ⟨p, rfl⟩ := toFact_surj hx
        have hp_ne_top : p.parts ≠ {k} := by
          intro hp_eq
          apply hne
          simp [toFact, hp_eq]
        rw [hmu_toFact p, hrec p hp_ne_top]
        congr 1
        refine Finset.sum_bij (fun q _ => toFact q) ?_ ?_ ?_ ?_
        · intro q hq
          obtain ⟨_, hpq, href⟩ := mem_filter.mp hq
          refine mem_filter.mpr ⟨toFact_mem q, ?_, (refines_toFact_iff p q).mpr href⟩
          intro hfeq
          exact hpq (toFact_injective k hfeq)
        · intro q₁ _ q₂ _ heq
          exact toFact_injective k heq
        · intro y hy
          obtain ⟨hy_mem, hne_y, href_y⟩ := mem_filter.mp hy
          obtain ⟨q, rfl⟩ := toFact_surj hy_mem
          refine ⟨q, mem_filter.mpr ⟨mem_univ q, ?_, (refines_toFact_iff p q).mp href_y⟩, rfl⟩
          intro hpq
          exact hne_y (congrArg toFact hpq)
        · intro q _
          exact (hmu_toFact q).symm
    · have hsum_eq :
          (∑ x ∈ factorizations (2 ^ k), ((mu x).natAbs : ℝ)) =
            ((∑ p : Nat.Partition k, (muP p).natAbs : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        symm
        refine Finset.sum_bij (fun p _ => toFact p) ?_ ?_ ?_ ?_
        · intro p _
          exact toFact_mem p
        · intro p₁ _ p₂ _ heq
          exact toFact_injective k heq
        · intro x hx
          obtain ⟨p, rfl⟩ := toFact_surj hx
          exact ⟨p, mem_univ p, rfl⟩
        · intro p _
          rw [hmu_toFact p]
      rw [hsum_eq]
      change ((∑ p : Nat.Partition k, (muP p).natAbs : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (C : ℝ)
      rw [Real.rpow_natCast]
      have hrhs_eq : ((2 ^ k : ℕ) : ℝ) ^ C = ((2 ^ (C * k) : ℕ) : ℝ) := by
        push_cast
        rw [← pow_mul, mul_comm k C]
      rw [hrhs_eq]
      exact_mod_cast hbound_nat
