import OMAReductions.R_OeisA242775_conjecture_R1_H2_R2

/-
Complete proof of `OMA.R_OeisA242775_conjecture_R1_H2_R2.H1`.

Proves that every prime `p` with `127 ≤ p ≤ 1000` (indices `31 ≤ n ≤ 168` of OEIS A242775)
admits a positive prefix length `k` such that `concatThrees k p` is prime.

The 59 primes with `k = 1` (`3000 + p < 4000`) are verified directly, while all 79 primes
requiring `k ≥ 2` (including the 37-digit witness `concatThrees 34 443`, 30-digit
`concatThrees 27 859`, 29-digit `concatThrees 26 983`, and 17-digit `concatThrees 14 743`)
are certified via a self-contained recursive Pratt/Lucas primality certificate verifier
using structural-recursion binary modular exponentiation.
-/

open OeisA242775

private def noDivLoop : ℕ → ℕ → ℕ → Bool
  | 0, d, n => decide (d * d > n)
  | fuel + 1, d, n =>
    if d * d > n then true
    else if n % d = 0 then false
    else noDivLoop fuel (d + 1) n

private def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivLoop 65 2 n

private lemma noDivLoop_true_spec : ∀ (fuel d n : ℕ),
    noDivLoop fuel d n = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n
  | 0, d, n, h => by
    simp only [noDivLoop, decide_eq_true_eq] at h
    intro m hdm hm2
    have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    omega
  | fuel + 1, d, n, h => by
    unfold noDivLoop at h
    by_cases hgt : d * d > n
    · intro m hdm hm2
      have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg hgt] at h
      by_cases hdvd : n % d = 0
      · rw [if_pos hdvd] at h
        exact absurd h (by decide)
      · rw [if_neg hdvd] at h
        intro m hdm hm2 hmdvd
        by_cases hmd : m = d
        · subst hmd
          exact hdvd (Nat.mod_eq_zero_of_dvd hmdvd)
        · exact noDivLoop_true_spec fuel (d + 1) n h m (by omega) hm2 hmdvd

private lemma prime_of_isPrimeFast {n : ℕ} (h : isPrimeFast n = true) : n.Prime := by
  unfold isPrimeFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hn2, hloop⟩
  have hnodiv := noDivLoop_true_spec 65 2 n hloop
  rw [Nat.prime_def_lt']
  refine ⟨hn2, fun d hd2 hdn hdvd => ?_⟩
  rcases hdvd with ⟨q, hq⟩
  by_cases hdq : d ≤ q
  · exact hnodiv d hd2 (by nlinarith) ⟨q, hq⟩
  · have hq2 : 2 ≤ q := by nlinarith
    exact hnodiv q hq2 (by nlinarith) ⟨d, by linarith⟩

private lemma noDivLoop_of_prime : ∀ (fuel d n : ℕ),
    n.Prime → 2 ≤ d → n < (d + fuel) * (d + fuel) → noDivLoop fuel d n = true
  | 0, d, n, _, _, hlt => by
    simp only [noDivLoop, decide_eq_true_eq]
    simpa using hlt
  | fuel + 1, d, n, hp, hd2, hlt => by
    unfold noDivLoop
    split_ifs with hgt hdvd
    · rfl
    · exfalso
      have hddvd : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
      rcases hp.eq_one_or_self_of_dvd d hddvd with h1 | hself
      · omega
      · subst hself
        have : 4 ≤ d * d := by nlinarith
        nlinarith
    · exact noDivLoop_of_prime fuel (d + 1) n hp (by omega) (by
        have : d + 1 + fuel = d + (fuel + 1) := by omega
        rwa [this])

private lemma isPrimeFast_of_prime {n : ℕ} (hp : n.Prime) (hn : n ≤ 4000) :
    isPrimeFast n = true := by
  unfold isPrimeFast
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDivLoop_of_prime 65 2 n hp (by omega) (by omega)⟩

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

private lemma powModFuel_eq : ∀ (fuel a e m : ℕ), e < 2 ^ fuel →
    powModFuel fuel a e m = a ^ e % m
  | 0, a, e, m, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | fuel + 1, a, e, m, he => by
    unfold powModFuel
    split_ifs with h0 hev
    · subst h0; simp
    · have hhalf : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      rw [powModFuel_eq fuel a (e / 2) m hhalf]
      have he_eq : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he_eq, pow_add]
      rw [Nat.mul_mod]
    · have hhalf : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      rw [powModFuel_eq fuel a (e / 2) m hhalf]
      have he_eq : e = (e / 2 + e / 2) + 1 := by omega
      conv_rhs => rw [he_eq, pow_succ, pow_add]
      dsimp only
      rw [← Nat.mul_mod (a ^ (e / 2)), ← Nat.mul_mod]

private inductive PrattCert : Type
  | small (n : ℕ)
  | lucas (n a : ℕ) (facs : List (PrattCert × ℕ))

private def PrattCert.val : PrattCert → ℕ
  | .small n => n
  | .lucas n _ _ => n

mutual
  private def PrattCert.valid : PrattCert → Bool
    | .small n => decide (n ≤ 4000) && isPrimeFast n
    | .lucas n a facs =>
      decide (2 ≤ n ∧ n < 2 ^ 130 ∧ powModFuel 130 a (n - 1) n = 1 ∧
        (facs.map (fun x => x.1.val ^ x.2)).prod = n - 1) &&
      PrattCert.validList n a facs

  private def PrattCert.validList (n a : ℕ) : List (PrattCert × ℕ) → Bool
    | [] => true
    | (c, e) :: rest =>
      decide (0 < e ∧ powModFuel 130 a ((n - 1) / c.val) n ≠ 1) &&
      c.valid &&
      PrattCert.validList n a rest
end

private lemma prime_dvd_list_prod_mem {q : ℕ} (hq : q.Prime) :
    ∀ (l : List (PrattCert × ℕ)),
      q ∣ (l.map (fun x => x.1.val ^ x.2)).prod →
      (∀ x ∈ l, x.1.val.Prime) →
      ∃ x ∈ l, q = x.1.val
  | [], hdvd, _ => by
    simp only [List.map_nil, List.prod_nil] at hdvd
    exact absurd (Nat.dvd_one.mp hdvd) hq.ne_one
  | x :: rest, hdvd, hprimes => by
    simp only [List.map_cons, List.prod_cons] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hqdx : q ∣ x.1.val := hq.dvd_of_dvd_pow h1
      have hxp : x.1.val.Prime := hprimes x (by simp)
      rcases hxp.eq_one_or_self_of_dvd q hqdx with hq1 | hqx
      · exact absurd hq1 hq.ne_one
      · exact ⟨x, by simp, hqx⟩
    · obtain ⟨y, hy, hqy⟩ :=
        prime_dvd_list_prod_mem hq rest h2 (fun z hz => hprimes z (by simp [hz]))
      exact ⟨y, by simp [hy], hqy⟩

private lemma prime_of_sub_one_le_totient {n : ℕ} (hn : 2 ≤ n) (htot : n - 1 ≤ n.totient) :
    n.Prime := by
  have hsub : (Finset.range n).filter (Nat.Coprime n) ⊆ Finset.Ico 1 n := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range] at hd
    rw [Finset.mem_Ico]
    refine ⟨?_, hd.1⟩
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have := hd.2
    rw [Nat.coprime_zero_right] at this
    omega
  have hcard : (Finset.Ico 1 n).card ≤ ((Finset.range n).filter (Nat.Coprime n)).card := by
    rw [Nat.card_Ico, ← Nat.totient_eq_card_coprime]
    exact htot
  have heq : (Finset.range n).filter (Nat.Coprime n) = Finset.Ico 1 n :=
    Finset.eq_of_subset_of_card_le hsub hcard
  rw [Nat.prime_def_lt']
  refine ⟨hn, fun d hd2 hdn hdvd => ?_⟩
  have hmem : d ∈ (Finset.range n).filter (Nat.Coprime n) := by
    rw [heq, Finset.mem_Ico]
    omega
  have hcop : n.Coprime d := (Finset.mem_filter.mp hmem).2
  have hg : n.gcd d = d := Nat.gcd_eq_right hdvd
  rw [Nat.Coprime, hg] at hcop
  omega

private lemma lucas_prime {n a : ℕ} {facs : List (PrattCert × ℕ)}
    (hn : 2 ≤ n) (hnb : n < 2 ^ 130)
    (hpow1 : powModFuel 130 a (n - 1) n = 1)
    (hprod : (facs.map (fun x => x.1.val ^ x.2)).prod = n - 1)
    (hfacs : ∀ x ∈ facs, x.1.val.Prime ∧ powModFuel 130 a ((n - 1) / x.1.val) n ≠ 1) :
    n.Prime := by
  have : NeZero n := ⟨by omega⟩
  rw [powModFuel_eq 130 a (n - 1) n (by omega)] at hpow1
  have ha_pow : (a : ZMod n) ^ (n - 1) = 1 := by
    calc
      (a : ZMod n) ^ (n - 1) = ((a ^ (n - 1) : ℕ) : ZMod n) := by push_cast; rfl
      _ = ((a ^ (n - 1) % n : ℕ) : ZMod n) := (ZMod.natCast_mod _ _).symm
      _ = (1 : ZMod n) := by rw [hpow1]; norm_num
  let u : (ZMod n)ˣ :=
    ⟨(a : ZMod n), (a : ZMod n) ^ (n - 2),
      by rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]; exact ha_pow,
      by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]; exact ha_pow⟩
  have hu_val : (u : ZMod n) = (a : ZMod n) := rfl
  have hu_pow : u ^ (n - 1) = 1 := by
    apply Units.ext
    simp [hu_val, ha_pow]
  have hord : orderOf u = n - 1 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega : 0 < n - 1) hu_pow
    intro q hq hqdvd
    rw [← hprod] at hqdvd
    obtain ⟨x, hx, rfl⟩ :=
      prime_dvd_list_prod_mem hq facs hqdvd (fun y hy => (hfacs y hy).1)
    have hdiv_lt : (n - 1) / x.1.val < 2 ^ 130 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have hne : a ^ ((n - 1) / x.1.val) % n ≠ 1 := by
      simpa [powModFuel_eq 130 a ((n - 1) / x.1.val) n hdiv_lt] using (hfacs x hx).2
    intro h1
    apply hne
    have hz : ((a ^ ((n - 1) / x.1.val) : ℕ) : ZMod n) = (1 : ZMod n) := by
      have h1' := congrArg Units.val h1
      simpa [hu_val] using h1'
    have : Fact (1 < n) := ⟨by omega⟩
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_one] at hval
    exact hval
  have hdvd_card : n - 1 ∣ Fintype.card (ZMod n)ˣ := by
    rw [← hord]
    exact orderOf_dvd_card
  rw [ZMod.card_units_eq_totient] at hdvd_card
  have htot_le : n - 1 ≤ n.totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd_card
  exact prime_of_sub_one_le_totient hn htot_le

mutual
  private lemma pratt_prime : ∀ (c : PrattCert), c.valid = true → c.val.Prime
    | .small n, h => by
      simp only [PrattCert.valid, Bool.and_eq_true, decide_eq_true_eq] at h
      exact prime_of_isPrimeFast h.2
    | .lucas n a facs, h => by
      simp only [PrattCert.valid, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hn, hnb, hpow1, hprod⟩, hlist⟩
      exact lucas_prime hn hnb hpow1 hprod (pratt_validList_spec n a facs hlist)

  private lemma pratt_validList_spec (n a : ℕ) :
      ∀ (l : List (PrattCert × ℕ)),
        PrattCert.validList n a l = true →
        ∀ x ∈ l, x.1.val.Prime ∧ powModFuel 130 a ((n - 1) / x.1.val) n ≠ 1
    | [], _, _, hx => by simp at hx
    | (c, e) :: rest, h, x, hx => by
      simp only [PrattCert.validList, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨_, hne⟩, hc⟩, hrest⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨pratt_prime c hc, hne⟩
      · exact pratt_validList_spec n a rest hrest x hmem
end

private lemma concatThrees_three_digits {k p : ℕ} (h1 : 100 ≤ p) (h2 : p < 1000) :
    concatThrees k p = ((10 ^ k - 1) / 3) * 1000 + p := by
  have hlen : (Nat.digits 10 p).length = 3 := by
    rw [Nat.length_digits 10 p (by decide) (by omega)]
    have hlog : Nat.log 10 p = 2 := by
      rw [Nat.log_eq_iff (by norm_num)]
      omega
    omega
  simp [concatThrees, hlen]

private def hardCert (p : ℕ) : Option (ℕ × PrattCert) :=
  match p with
  | 127 => some (7, .lucas 3333333127 3 [(.small 2, 1), (.small 3, 1), (.lucas 555555521 3 [(.small 2, 6), (.small 5, 1), (.small 13, 1), (.small 83, 1), (.small 1609, 1)], 1)])
  | 131 => some (3, .lucas 333131 2 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.lucas 4759 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 61, 1)], 1)])
  | 139 => some (3, .lucas 333139 3 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.lucas 4271 7 [(.small 2, 1), (.small 5, 1), (.small 7, 1), (.small 61, 1)], 1)])
  | 149 => some (2, .lucas 33149 2 [(.small 2, 2), (.lucas 8287 3 [(.small 2, 1), (.small 3, 1), (.small 1381, 1)], 1)])
  | 151 => some (2, .lucas 33151 3 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 13, 1), (.small 17, 1)])
  | 157 => some (8, .lucas 33333333157 5 [(.small 2, 2), (.small 3, 2), (.small 503, 1), (.small 653, 1), (.small 2819, 1)])
  | 173 => some (7, .lucas 3333333173 2 [(.small 2, 2), (.small 13, 1), (.small 19, 1), (.small 877, 1), (.small 3847, 1)])
  | 179 => some (2, .lucas 33179 2 [(.small 2, 1), (.small 53, 1), (.small 313, 1)])
  | 193 => some (5, .lucas 33333193 5 [(.small 2, 3), (.small 3, 2), (.small 17, 1), (.small 113, 1), (.small 241, 1)])
  | 197 => some (3, .lucas 333197 2 [(.small 2, 2), (.lucas 83299 2 [(.small 2, 1), (.small 3, 1), (.lucas 13883 2 [(.small 2, 1), (.small 11, 1), (.small 631, 1)], 1)], 1)])
  | 199 => some (2, .lucas 33199 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.small 503, 1)])
  | 211 => some (2, .lucas 33211 2 [(.small 2, 1), (.small 3, 4), (.small 5, 1), (.small 41, 1)])
  | 223 => some (2, .lucas 33223 10 [(.small 2, 1), (.small 3, 1), (.small 7, 2), (.small 113, 1)])
  | 227 => some (3, .lucas 333227 2 [(.small 2, 1), (.lucas 166613 2 [(.small 2, 2), (.small 23, 1), (.small 1811, 1)], 1)])
  | 233 => some (3, .lucas 333233 3 [(.small 2, 4), (.small 59, 1), (.small 353, 1)])
  | 239 => some (8, .lucas 33333333239 13 [(.small 2, 1), (.lucas 16666666619 6 [(.small 2, 1), (.small 7, 1), (.small 17, 1), (.small 29, 1), (.small 571, 1), (.lucas 4229 2 [(.small 2, 2), (.small 7, 1), (.small 151, 1)], 1)], 1)])
  | 241 => some (5, .lucas 33333241 11 [(.small 2, 3), (.small 3, 1), (.small 5, 1), (.small 229, 1), (.small 1213, 1)])
  | 263 => some (4, .lucas 3333263 5 [(.small 2, 1), (.small 263, 1), (.lucas 6337 10 [(.small 2, 6), (.small 3, 2), (.small 11, 1)], 1)])
  | 269 => some (3, .lucas 333269 2 [(.small 2, 2), (.small 13, 2), (.small 17, 1), (.small 29, 1)])
  | 277 => some (4, .lucas 3333277 2 [(.small 2, 2), (.small 3, 2), (.small 53, 1), (.small 1747, 1)])
  | 281 => some (5, .lucas 33333281 3 [(.small 2, 5), (.small 5, 1), (.lucas 208333 2 [(.small 2, 2), (.small 3, 4), (.small 643, 1)], 1)])
  | 283 => some (3, .lucas 333283 11 [(.small 2, 1), (.small 3, 1), (.lucas 55547 2 [(.small 2, 1), (.lucas 27773 2 [(.small 2, 2), (.small 53, 1), (.small 131, 1)], 1)], 1)])
  | 293 => some (6, .lucas 333333293 2 [(.small 2, 2), (.small 2053, 1), (.lucas 40591 13 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.small 41, 1)], 1)])
  | 311 => some (2, .lucas 33311 11 [(.small 2, 1), (.small 5, 1), (.small 3331, 1)])
  | 317 => some (2, .lucas 33317 2 [(.small 2, 2), (.lucas 8329 7 [(.small 2, 3), (.small 3, 1), (.small 347, 1)], 1)])
  | 337 => some (3, .lucas 333337 5 [(.small 2, 3), (.small 3, 1), (.small 17, 1), (.small 19, 1), (.small 43, 1)])
  | 349 => some (2, .lucas 33349 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 397, 1)])
  | 353 => some (2, .lucas 33353 3 [(.small 2, 3), (.small 11, 1), (.small 379, 1)])
  | 367 => some (3, .lucas 333367 3 [(.small 2, 1), (.small 3, 1), (.small 11, 1), (.lucas 5051 2 [(.small 2, 1), (.small 5, 2), (.small 101, 1)], 1)])
  | 379 => some (6, .lucas 333333379 3 [(.small 2, 1), (.small 3, 2), (.small 7, 2), (.small 19, 1), (.lucas 19891 2 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 13, 1), (.small 17, 1)], 1)])
  | 383 => some (3, .lucas 333383 5 [(.small 2, 1), (.small 7, 1), (.lucas 23813 2 [(.small 2, 2), (.lucas 5953 7 [(.small 2, 6), (.small 3, 1), (.small 31, 1)], 1)], 1)])
  | 397 => some (3, .lucas 333397 2 [(.small 2, 2), (.small 3, 5), (.small 7, 3)])
  | 401 => some (4, .lucas 3333401 6 [(.small 2, 3), (.small 5, 2), (.small 7, 1), (.small 2381, 1)])
  | 409 => some (2, .lucas 33409 7 [(.small 2, 7), (.small 3, 2), (.small 29, 1)])
  | 419 => some (3, .lucas 333419 2 [(.small 2, 1), (.small 47, 1), (.small 3547, 1)])
  | 421 => some (8, .lucas 33333333421 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 31, 1), (.small 47, 1), (.lucas 381301 6 [(.small 2, 2), (.small 3, 1), (.small 5, 2), (.small 31, 1), (.small 41, 1)], 1)])
  | 431 => some (4, .lucas 3333431 17 [(.small 2, 1), (.small 5, 1), (.small 31, 1), (.lucas 10753 11 [(.small 2, 9), (.small 3, 1), (.small 7, 1)], 1)])
  | 439 => some (3, .lucas 333439 6 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.small 467, 1)])
  | 443 => some (34, .lucas 3333333333333333333333333333333333443 2 [(.small 2, 1), (.small 7, 1), (.small 71, 1), (.lucas 21013 2 [(.small 2, 2), (.small 3, 1), (.small 17, 1), (.small 103, 1)], 1), (.lucas 294922628865331 2 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 229, 1), (.lucas 42929058059 2 [(.small 2, 1), (.small 47, 1), (.lucas 456692107 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 509, 1), (.lucas 11503 3 [(.small 2, 1), (.small 3, 4), (.small 71, 1)], 1)], 1)], 1)], 1), (.lucas 541123261982431 3 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 131, 1), (.small 1733, 1), (.lucas 79452047 5 [(.small 2, 1), (.small 43, 1), (.lucas 923861 2 [(.small 2, 2), (.small 5, 1), (.small 7, 1), (.lucas 6599 13 [(.small 2, 1), (.small 3299, 1)], 1)], 1)], 1)], 1)])
  | 479 => some (2, .lucas 33479 17 [(.small 2, 1), (.small 19, 1), (.small 881, 1)])
  | 487 => some (2, .lucas 33487 6 [(.small 2, 1), (.small 3, 1), (.lucas 5581 6 [(.small 2, 2), (.small 3, 2), (.small 5, 1), (.small 31, 1)], 1)])
  | 503 => some (2, .lucas 33503 5 [(.small 2, 1), (.small 7, 1), (.small 2393, 1)])
  | 509 => some (4, .lucas 3333509 2 [(.small 2, 2), (.lucas 833377 5 [(.small 2, 5), (.small 3, 1), (.lucas 8681 15 [(.small 2, 3), (.small 5, 1), (.small 7, 1), (.small 31, 1)], 1)], 1)])
  | 521 => some (2, .lucas 33521 6 [(.small 2, 4), (.small 5, 1), (.small 419, 1)])
  | 523 => some (5, .lucas 33333523 3 [(.small 2, 1), (.small 3, 1), (.small 37, 1), (.lucas 150151 6 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 11, 1), (.small 13, 1)], 1)])
  | 563 => some (2, .lucas 33563 2 [(.small 2, 1), (.small 97, 1), (.small 173, 1)])
  | 569 => some (2, .lucas 33569 3 [(.small 2, 5), (.small 1049, 1)])
  | 577 => some (2, .lucas 33577 5 [(.small 2, 3), (.small 3, 1), (.small 1399, 1)])
  | 587 => some (2, .lucas 33587 6 [(.small 2, 1), (.small 7, 1), (.small 2399, 1)])
  | 599 => some (2, .lucas 33599 11 [(.small 2, 1), (.small 107, 1), (.small 157, 1)])
  | 601 => some (2, .lucas 33601 29 [(.small 2, 6), (.small 3, 1), (.small 5, 2), (.small 7, 1)])
  | 619 => some (2, .lucas 33619 2 [(.small 2, 1), (.small 3, 1), (.small 13, 1), (.small 431, 1)])
  | 641 => some (2, .lucas 33641 3 [(.small 2, 3), (.small 5, 1), (.small 29, 2)])
  | 647 => some (2, .lucas 33647 5 [(.small 2, 1), (.lucas 16823 5 [(.small 2, 1), (.small 13, 1), (.small 647, 1)], 1)])
  | 653 => some (4, .lucas 3333653 2 [(.small 2, 2), (.small 7, 1), (.small 67, 1), (.small 1777, 1)])
  | 661 => some (6, .lucas 333333661 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.small 11, 1), (.lucas 505051 2 [(.small 2, 1), (.small 3, 1), (.small 5, 2), (.small 7, 1), (.small 13, 1), (.small 37, 1)], 1)])
  | 683 => some (5, .lucas 33333683 2 [(.small 2, 1), (.lucas 16666841 3 [(.small 2, 3), (.small 5, 1), (.small 31, 1), (.lucas 13441 11 [(.small 2, 7), (.small 3, 1), (.small 5, 1), (.small 7, 1)], 1)], 1)])
  | 743 => some (14, .lucas 33333333333333743 5 [(.small 2, 1), (.lucas 9431 7 [(.small 2, 1), (.small 5, 1), (.small 23, 1), (.small 41, 1)], 1), (.lucas 31039 7 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 739, 1)], 1), (.lucas 56935519 3 [(.small 2, 1), (.small 3, 1), (.small 47, 1), (.small 101, 1), (.small 1999, 1)], 1)])
  | 751 => some (2, .lucas 33751 6 [(.small 2, 1), (.small 3, 3), (.small 5, 4)])
  | 757 => some (2, .lucas 33757 2 [(.small 2, 2), (.small 3, 1), (.small 29, 1), (.small 97, 1)])
  | 773 => some (2, .lucas 33773 2 [(.small 2, 2), (.lucas 8443 2 [(.small 2, 1), (.small 3, 2), (.small 7, 1), (.small 67, 1)], 1)])
  | 787 => some (3, .lucas 333787 2 [(.small 2, 1), (.small 3, 1), (.lucas 55631 7 [(.small 2, 1), (.small 5, 1), (.lucas 5563 2 [(.small 2, 1), (.small 3, 3), (.small 103, 1)], 1)], 1)])
  | 809 => some (2, .lucas 33809 3 [(.small 2, 4), (.small 2113, 1)])
  | 811 => some (2, .lucas 33811 15 [(.small 2, 1), (.small 3, 1), (.small 5, 1), (.small 7, 2), (.small 23, 1)])
  | 827 => some (2, .lucas 33827 2 [(.small 2, 1), (.small 13, 1), (.small 1301, 1)])
  | 829 => some (2, .lucas 33829 2 [(.small 2, 2), (.small 3, 1), (.small 2819, 1)])
  | 839 => some (6, .lucas 333333839 11 [(.small 2, 1), (.lucas 166666919 17 [(.small 2, 1), (.small 11, 1), (.small 89, 1), (.lucas 85121 6 [(.small 2, 7), (.small 5, 1), (.small 7, 1), (.small 19, 1)], 1)], 1)])
  | 857 => some (2, .lucas 33857 3 [(.small 2, 6), (.small 23, 2)])
  | 859 => some (27, .lucas 333333333333333333333333333859 2 [(.small 2, 1), (.small 3, 1), (.small 7, 1), (.small 157, 1), (.lucas 50551005965018703872207057 3 [(.small 2, 4), (.lucas 571261 2 [(.small 2, 2), (.small 3, 1), (.small 5, 1), (.lucas 9521 3 [(.small 2, 4), (.small 5, 1), (.small 7, 1), (.small 17, 1)], 1)], 1), (.lucas 36424589 2 [(.small 2, 2), (.small 293, 1), (.lucas 31079 11 [(.small 2, 1), (.small 41, 1), (.small 379, 1)], 1)], 1), (.lucas 151838038229 2 [(.small 2, 2), (.small 23, 1), (.small 1031, 1), (.lucas 1600789 2 [(.small 2, 2), (.small 3, 1), (.small 7, 1), (.small 17, 1), (.small 19, 1), (.small 59, 1)], 1)], 1)], 1)])
  | 883 => some (8, .lucas 33333333883 3 [(.small 2, 1), (.small 3, 1), (.small 17, 1), (.small 67, 1), (.lucas 4877573 3 [(.small 2, 2), (.small 7, 1), (.small 17, 1), (.lucas 10247 5 [(.small 2, 1), (.small 47, 1), (.small 109, 1)], 1)], 1)])
  | 887 => some (5, .lucas 33333887 5 [(.small 2, 1), (.small 751, 1), (.lucas 22193 3 [(.small 2, 4), (.small 19, 1), (.small 73, 1)], 1)])
  | 937 => some (2, .lucas 33937 5 [(.small 2, 4), (.small 3, 1), (.small 7, 1), (.small 101, 1)])
  | 941 => some (2, .lucas 33941 2 [(.small 2, 2), (.small 5, 1), (.small 1697, 1)])
  | 953 => some (9, .lucas 333333333953 3 [(.small 2, 6), (.small 31, 1), (.lucas 168010753 15 [(.small 2, 10), (.small 3, 1), (.small 7, 1), (.small 13, 1), (.small 601, 1)], 1)])
  | 971 => some (4, .lucas 3333971 2 [(.small 2, 1), (.small 5, 1), (.lucas 333397 2 [(.small 2, 2), (.small 3, 5), (.small 7, 3)], 1)])
  | 977 => some (4, .lucas 3333977 3 [(.small 2, 3), (.small 347, 1), (.small 1201, 1)])
  | 983 => some (26, .lucas 33333333333333333333333333983 5 [(.small 2, 1), (.small 13, 1), (.small 61, 1), (.lucas 21017234131988230348886087 5 [(.small 2, 1), (.small 7, 1), (.small 43, 1), (.small 1873, 1), (.lucas 18639801952193728991 11 [(.small 2, 1), (.small 5, 1), (.lucas 36807041 3 [(.small 2, 7), (.small 5, 1), (.small 17, 2), (.small 199, 1)], 1), (.lucas 50641946339 2 [(.small 2, 1), (.lucas 80233 7 [(.small 2, 3), (.small 3, 1), (.small 3343, 1)], 1), (.lucas 315593 3 [(.small 2, 3), (.small 103, 1), (.small 383, 1)], 1)], 1)], 1)], 1)])
  | 991 => some (6, .lucas 333333991 3 [(.small 2, 1), (.small 3, 2), (.small 5, 1), (.small 11, 1), (.small 109, 1), (.small 3089, 1)])
  | 997 => some (2, .lucas 33997 2 [(.small 2, 2), (.small 3, 1), (.small 2833, 1)])
  | _ => none

private def checkOne (p : ℕ) : Bool :=
  if isPrimeFast p then
    match hardCert p with
    | some (k, c) => decide (0 < k ∧ c.val = ((10 ^ k - 1) / 3) * 1000 + p) && c.valid
    | none => isPrimeFast (3000 + p)
  else true

private def checkRange (lo len : ℕ) : Bool :=
  (List.range' lo len).all checkOne

private lemma witness_of_checkOne {p : ℕ} (hp : p.Prime)
    (h100 : 100 ≤ p) (h1000 : p < 1000) (h : checkOne p = true) :
    ∃ k : ℕ, 0 < k ∧ (concatThrees k p).Prime := by
  unfold checkOne at h
  rw [isPrimeFast_of_prime hp (by omega), if_pos rfl] at h
  cases hc : hardCert p with
  | none =>
    rw [hc] at h
    refine ⟨1, by decide, ?_⟩
    rw [concatThrees_three_digits h100 h1000]
    simpa using prime_of_isPrimeFast h
  | some kc =>
    rcases kc with ⟨k, c⟩
    rw [hc] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hk, hval⟩, hvalid⟩
    refine ⟨k, hk, ?_⟩
    rw [concatThrees_three_digits h100 h1000, ← hval]
    exact pratt_prime c hvalid

private lemma witness_of_checkRange {lo len p : ℕ} (hp : p.Prime)
    (h100 : 100 ≤ p) (h1000 : p < 1000)
    (hlo : lo ≤ p) (hhi : p < lo + len) (h : checkRange lo len = true) :
    ∃ k : ℕ, 0 < k ∧ (concatThrees k p).Prime := by
  unfold checkRange at h
  rw [List.all_eq_true] at h
  exact witness_of_checkOne hp h100 h1000 (h p (List.mem_range'.mpr ⟨p - lo, by omega, by omega⟩))

set_option maxRecDepth 20000 in
private lemma range_cert_1 : checkRange 127 110 = true := by decide

set_option maxRecDepth 20000 in
private lemma range_cert_2 : checkRange 237 110 = true := by decide

set_option maxRecDepth 20000 in
private lemma range_cert_3 : checkRange 347 110 = true := by decide

set_option maxRecDepth 20000 in
private lemma range_cert_4 : checkRange 457 110 = true := by decide

set_option maxRecDepth 20000 in
private lemma range_cert_5 : checkRange 567 110 = true := by decide

set_option maxRecDepth 20000 in
private lemma range_cert_6 : checkRange 677 110 = true := by decide

set_option maxRecDepth 20000 in
private lemma range_cert_7 : checkRange 787 110 = true := by decide

set_option maxRecDepth 20000 in
private lemma range_cert_8 : checkRange 897 103 = true := by decide

theorem OMA.solution : OMA.R_OeisA242775_conjecture_R1_H2_R2.H1 := by
  intro p hp h127 h1000
  have hlt1000 : p < 1000 := by
    by_contra hge
    have hp1000 : p = 1000 := by omega
    subst hp1000
    exact absurd hp (by norm_num)
  by_cases h1 : p < 237
  · exact witness_of_checkRange hp (by omega) hlt1000 h127 h1 range_cert_1
  · by_cases h2 : p < 347
    · exact witness_of_checkRange hp (by omega) hlt1000 (by omega) h2 range_cert_2
    · by_cases h3 : p < 457
      · exact witness_of_checkRange hp (by omega) hlt1000 (by omega) h3 range_cert_3
      · by_cases h4 : p < 567
        · exact witness_of_checkRange hp (by omega) hlt1000 (by omega) h4 range_cert_4
        · by_cases h5 : p < 677
          · exact witness_of_checkRange hp (by omega) hlt1000 (by omega) h5 range_cert_5
          · by_cases h6 : p < 787
            · exact witness_of_checkRange hp (by omega) hlt1000 (by omega) h6 range_cert_6
            · by_cases h7 : p < 897
              · exact witness_of_checkRange hp (by omega) hlt1000 (by omega) h7 range_cert_7
              · exact witness_of_checkRange hp (by omega) hlt1000 (by omega) (by omega) range_cert_8
