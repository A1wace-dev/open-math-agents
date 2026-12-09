import OMAStatements.S_mo_363248

namespace OMA.P_mo_363248
open OMA.S_mo_363248 Classical

noncomputable section

abbrev qmk (a b c d : ℝ) : Quaternion ℝ := ⟨a, b, c, d⟩

lemma qmk_mul (a b c d e f g h : ℝ) : qmk a b c d * qmk e f g h =
    qmk (a * e - b * f - c * g - d * h) (a * f + b * e + c * h - d * g)
      (a * g - b * h + c * e + d * f) (a * h + b * g - c * f + d * e) := by
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

lemma qmk_star (a b c d : ℝ) : star (qmk a b c d) = qmk a (-b) (-c) (-d) := by ext <;> simp
lemma qmk_neg (a b c d : ℝ) : -(qmk a b c d) = qmk (-a) (-b) (-c) (-d) := by ext <;> simp
lemma qmk_add (a b c d e f g h : ℝ) : qmk a b c d + qmk e f g h = qmk (a + e) (b + f) (c + g) (d + h) := by
  ext <;> simp
lemma qmk_sub (a b c d e f g h : ℝ) : qmk a b c d - qmk e f g h = qmk (a - e) (b - f) (c - g) (d - h) := by
  ext <;> simp

lemma qmk_inj {a b c d e f g h : ℝ} : qmk a b c d = qmk e f g h ↔ a = e ∧ b = f ∧ c = g ∧ d = h :=
  ⟨fun H => ⟨congrArg QuaternionAlgebra.re H, congrArg QuaternionAlgebra.imI H,
    congrArg QuaternionAlgebra.imJ H, congrArg QuaternionAlgebra.imK H⟩,
   fun ⟨rfl, rfl, rfl, rfl⟩ => rfl⟩

lemma qmk_normSq (a b c d : ℝ) : Quaternion.normSq (qmk a b c d) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  simp [Quaternion.normSq_def']

lemma qmk_one : (1 : Quaternion ℝ) = qmk 1 0 0 0 := by
  ext <;> simp [Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]

lemma qmk_zero : (0 : Quaternion ℝ) = qmk 0 0 0 0 := by
  ext <;> simp [Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero]

def Q8 : Finset (Quaternion ℝ) :=
  {qmk 1 0 0 0, qmk (-1) 0 0 0, qmk 0 1 0 0, qmk 0 (-1) 0 0,
   qmk 0 0 1 0, qmk 0 0 (-1) 0, qmk 0 0 0 1, qmk 0 0 0 (-1)}

lemma mem_Q8 {q : Quaternion ℝ} :
    q ∈ Q8 ↔ q = qmk 1 0 0 0 ∨ q = qmk (-1) 0 0 0 ∨ q = qmk 0 1 0 0 ∨ q = qmk 0 (-1) 0 0 ∨
      q = qmk 0 0 1 0 ∨ q = qmk 0 0 (-1) 0 ∨ q = qmk 0 0 0 1 ∨ q = qmk 0 0 0 (-1) := by
  simp [Q8]

lemma Q8_mul : ∀ p ∈ Q8, ∀ q ∈ Q8, p * q ∈ Q8 := by
  intro p hp q hq; rw [mem_Q8] at hp hq ⊢
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [qmk_mul, qmk_inj] <;> norm_num

lemma Q8_star : ∀ p ∈ Q8, star p ∈ Q8 := by
  intro p hp; rw [mem_Q8] at hp ⊢
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [qmk_star, qmk_inj] <;> norm_num

lemma Q8_neg : ∀ p ∈ Q8, -p ∈ Q8 := by
  intro p hp; rw [mem_Q8] at hp ⊢
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [qmk_neg, qmk_inj] <;> norm_num

lemma Q8_normSq : ∀ p ∈ Q8, Quaternion.normSq p = 1 := by
  intro p hp; rw [mem_Q8] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [qmk_normSq] <;> norm_num

def L16 : Finset Oct := Q8.image (fun q => (q, 0)) ∪ Q8.image (fun q => (0, q))

lemma mem_L16 {a : Oct} : a ∈ L16 ↔ (a.2 = 0 ∧ a.1 ∈ Q8) ∨ (a.1 = 0 ∧ a.2 ∈ Q8) := by
  simp only [L16, Finset.mem_union, Finset.mem_image]
  exact ⟨fun | .inl ⟨q, h, e⟩ => .inl ⟨e ▸ rfl, e ▸ h⟩ | .inr ⟨q, h, e⟩ => .inr ⟨e ▸ rfl, e ▸ h⟩,
    fun | .inl ⟨h2, h1⟩ => .inl ⟨a.1, h1, by rw [← h2]⟩ | .inr ⟨h1, h2⟩ => .inr ⟨a.2, h2, by rw [← h1]⟩⟩

lemma normSq_L16 : ∀ a ∈ L16, normSq a = 1 := by
  intro a ha
  rcases mem_L16.1 ha with ⟨h2, h1⟩ | ⟨h1, h2⟩ <;> simp [normSq, h2, h1, Q8_normSq]

lemma subloop : IsSubloop L16 := by
  refine ⟨mem_L16.2 (.inl ⟨rfl, by rw [mem_Q8]; simp [one, qmk_one]⟩), fun a ha => ⟨fun h0 => ?_, ?_⟩, fun a ha b hb => ?_⟩
  · have := normSq_L16 a ha; rw [h0] at this; simp [normSq] at this
  · rw [show inv a = conj a by simp [inv, normSq_L16 _ ha]]
    rcases mem_L16.1 ha with ⟨h2, h1⟩ | ⟨h1, h2⟩
    · exact mem_L16.2 (.inl ⟨by simp [conj, h2], Q8_star _ h1⟩)
    · exact mem_L16.2 (.inr ⟨by simp [conj, h1], Q8_neg _ h2⟩)
  · rcases mem_L16.1 ha with ⟨a2, a1⟩ | ⟨a1, a2⟩ <;> rcases mem_L16.1 hb with ⟨b2, b1⟩ | ⟨b1, b2⟩
    · exact mem_L16.2 (.inl ⟨by simp [mul, a2, b2], by simpa [mul, a2, b2] using Q8_mul _ a1 _ b1⟩)
    · exact mem_L16.2 (.inr ⟨by simp [mul, a2, b1], by simpa [mul, a2, b1] using Q8_mul _ b2 _ a1⟩)
    · exact mem_L16.2 (.inr ⟨by simp [mul, a1, b2], by simpa [mul, a1, b2] using Q8_mul _ a2 _ (Q8_star _ b1)⟩)
    · exact mem_L16.2 (.inl ⟨by simp [mul, a1, b1], by simpa [mul, a1, b1] using Q8_neg _ (Q8_mul _ (Q8_star _ b2) _ a2)⟩)

lemma assoc_conj_self (a b : Oct) : assoc a (conj b) b = 0 := by
  rcases a with ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7, a8⟩⟩
  rcases b with ⟨⟨b1, b2, b3, b4⟩, ⟨b5, b6, b7, b8⟩⟩
  simp only [assoc, mul, conj, qmk_star, qmk_neg, qmk_mul, qmk_add, qmk_sub, qmk_zero,
    Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, qmk_inj]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> ring

abbrev h0 : Oct := (qmk 0 1 0 0, 0)
abbrev l0 : Oct := (qmk 0 0 1 0, 0)
abbrev x0 : Oct := (0, qmk 2 0 0 0)

end
end OMA.P_mo_363248

open OMA.S_mo_363248 OMA.P_mo_363248 Classical in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363248.main) := by
  intro H
  have hm : h0 ∈ L16 := mem_L16.2 (.inl ⟨rfl, by rw [mem_Q8]; simp⟩)
  have lm : l0 ∈ L16 := mem_L16.2 (.inl ⟨rfl, by rw [mem_Q8]; simp⟩)
  have xnm : x0 ∉ L16 := fun h => by
    have := normSq_L16 x0 h
    simp only [normSq, qmk_zero, qmk_normSq] at this; norm_num at this
  have invl0 : inv l0 = conj l0 := by simp [inv, normSq_L16 l0 lm]
  have hna : NonAssociative L16 := by
    refine ⟨h0, hm, inv l0, (subloop.2.1 l0 lm).2, (0, qmk 1 0 0 0),
      mem_L16.2 (.inr ⟨rfl, by rw [mem_Q8]; simp⟩), ?_⟩
    rw [invl0]
    simp only [assoc, mul, conj, qmk_zero, qmk_star, qmk_neg, qmk_mul, qmk_add, qmk_sub,
      Ne, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, qmk_inj]
    norm_num
  let xs (l : Oct) : Oct := if l = l0 then x0 else l
  have xinj : Set.InjOn xs (L16 : Set Oct) := fun a ha b hb hab => by
    simp only [Finset.mem_coe] at ha hb
    by_cases hal : a = l0 <;> by_cases hbl : b = l0 <;> simp [xs, hal, hbl] at hab
    · rw [hal, hbl]
    · exact absurd (hab ▸ hb) xnm
    · exact absurd (hab ▸ ha) xnm
    · exact hab
  have heq := H L16 subloop hna h0 hm xs xinj
  have hsum : ∑ l ∈ L16, assoc h0 (inv l) (xs l) = (0, qmk 0 0 0 4) := by
    rw [Finset.sum_eq_single l0]
    · simp only [xs, if_true]
      rw [invl0]
      simp only [assoc, mul, conj, qmk_zero, qmk_star, qmk_neg, qmk_mul, qmk_add, qmk_sub,
        Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, qmk_inj]
      norm_num
    · intro b hb hbl
      simp only [xs, hbl, if_false]
      rw [show inv b = conj b by simp [inv, normSq_L16 b hb]]
      exact assoc_conj_self _ _
    · exact fun h => absurd lm h
  rw [hsum] at heq
  have hc : (L16.card : ℝ) ≠ 0 := by have : 0 < L16.card := Finset.card_pos.2 ⟨l0, lm⟩; positivity
  have h2 := congrArg (fun p : Oct => p.2.imK) heq
  simp only [Prod.smul_snd, Prod.snd_zero, qmk_zero] at h2
  simp [hc] at h2
