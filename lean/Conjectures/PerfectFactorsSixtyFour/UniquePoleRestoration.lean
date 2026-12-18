import Mathlib

private lemma z2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma z2_add_self (x : ZMod 2) : x + x = 0 := by
  rcases z2_cases x with rfl | rfl <;> rfl

private lemma z2p_add_self (x : ZMod 2 × ZMod 2) : x + x = 0 := by
  rcases x with ⟨a, b⟩
  exact Prod.ext (z2_add_self a) (z2_add_self b)

private lemma z59_ne_zero {x : ZMod 59} (hx1 : 1 ≤ x.val) : x ≠ 0 := by
  intro h
  rw [h, ZMod.val_zero] at hx1
  omega

private lemma z59_add_ne_zero {x y : ZMod 59}
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 29)
    (hy1 : 1 ≤ y.val) (hy2 : y.val ≤ 29) : x + y ≠ 0 := by
  intro h
  have hv : (x + y).val = 0 := by rw [h]; rfl
  rw [ZMod.val_add] at hv
  omega

private lemma z59_ne_neg_self {x : ZMod 59}
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 29) : x ≠ -x := by
  intro h
  have h0 : x + x = 0 := by
    calc x + x = x + (-x) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel x
  exact z59_add_ne_zero hx1 hx2 hx1 hx2 h0

private lemma z59_ne_neg {x y : ZMod 59}
    (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 29)
    (hy1 : 1 ≤ y.val) (hy2 : y.val ≤ 29) : x ≠ -y := by
  intro h
  have h0 : x + y = 0 := by
    rw [h, neg_add_cancel]
  exact z59_add_ne_zero hx1 hx2 hy1 hy2 h0

private def signed59 (a : ZMod 59) (e : ZMod 2) : ZMod 59 :=
  if e = 0 then a else -a

private lemma signed59_zero (a : ZMod 59) : signed59 a 0 = a := by
  simp [signed59]

private lemma signed59_add_one (a : ZMod 59) (e : ZMod 2) :
    signed59 a (e + 1) = -signed59 a e := by
  rcases z2_cases e with rfl | rfl <;> simp [signed59, z2_add_self]

private lemma signed59_eq_or (a : ZMod 59) (e : ZMod 2) :
    signed59 a e = a ∨ signed59 a e = -a := by
  rcases z2_cases e with rfl | rfl
  · left; simp [signed59]
  · right; simp [signed59]

private lemma signed59_ne_zero {a : ZMod 59} (ha : a ≠ 0) (e : ZMod 2) :
    signed59 a e ≠ 0 := by
  rcases signed59_eq_or a e with h | h <;> rw [h]
  · exact ha
  · exact neg_ne_zero.mpr ha

private lemma signed59_ne_neg_self {a : ZMod 59} (ha : a ≠ -a) (e : ZMod 2) :
    signed59 a e ≠ -signed59 a e := by
  rcases signed59_eq_or a e with h | h <;> rw [h]
  · exact ha
  · intro hneg
    rw [neg_neg] at hneg
    exact ha hneg.symm

private lemma signed59_ne_signed59 {a b : ZMod 59} (hab : a ≠ b) (hanb : a ≠ -b)
    (e1 e2 : ZMod 2) : signed59 a e1 ≠ signed59 b e2 := by
  rcases signed59_eq_or a e1 with h1 | h1 <;> rcases signed59_eq_or b e2 with h2 | h2
  · rw [h1, h2]; exact hab
  · rw [h1, h2]; exact hanb
  · rw [h1, h2]; intro h; exact hanb (by rw [← neg_neg a, h])
  · rw [h1, h2]; intro h; exact hab (neg_inj.mp h)

private lemma signed59_ne_neg_signed59 {a b : ZMod 59} (hab : a ≠ b) (hanb : a ≠ -b)
    (e1 e2 : ZMod 2) : signed59 a e1 ≠ -signed59 b e2 := by
  rw [← signed59_add_one b e2]
  exact signed59_ne_signed59 hab hanb e1 (e2 + 1)

private lemma eq_add_or_sub_signed59 (v i a : ZMod 59) (e : ZMod 2) :
    (v = i + signed59 a e ∨ v = i - signed59 a e) ↔ (v = i + a ∨ v = i - a) := by
  rcases z2_cases e with rfl | rfl
  · simp [signed59]
  · simp [signed59, sub_eq_add_neg, or_comm]

private def inv59 : ZMod 59 → ZMod 59 → ZMod 59 → ((ZMod 59 ⊕ Fin 5) → Bool) → Prop :=
  fun i x y c =>
    c (.inl i) = c (.inr 0) ∧
    c (.inl (i+x)) = c (.inr 1) ∧ c (.inl (i-x)) = c (.inr 2) ∧
    c (.inl (i+y)) = c (.inr 3) ∧ c (.inl (i-y)) = c (.inr 4) ∧
    ∀ v : ZMod 59, v ≠ i → v ≠ i+x → v ≠ i-x → v ≠ i+y → v ≠ i-y →
      c (.inl v) = c (.inl (2*i-v))

private def swapPole (z : ZMod 2 × ZMod 2) : ZMod 59 ⊕ Fin 5 → ZMod 59 ⊕ Fin 5
  | .inl v => .inl v
  | .inr 0 => .inr 0
  | .inr 1 => if z.1 = 0 then .inr 1 else .inr 2
  | .inr 2 => if z.1 = 0 then .inr 2 else .inr 1
  | .inr 3 => if z.2 = 0 then .inr 3 else .inr 4
  | .inr 4 => if z.2 = 0 then .inr 4 else .inr 3

private lemma swapPole_invol (z : ZMod 2 × ZMod 2) (p : ZMod 59 ⊕ Fin 5) :
    swapPole z (swapPole z p) = p := by
  rcases z with ⟨z1, z2⟩
  cases p with
  | inl v => rfl
  | inr k =>
    fin_cases k <;> rcases z2_cases z1 with rfl | rfl <;> rcases z2_cases z2 with rfl | rfl <;> rfl

private lemma inv59_swapPole (i a b : ZMod 59) (s z : ZMod 2 × ZMod 2)
    (c : (ZMod 59 ⊕ Fin 5) → Bool)
    (h : inv59 i (signed59 a (s.1 + z.1)) (signed59 b (s.2 + z.2)) c) :
    inv59 i (signed59 a s.1) (signed59 b s.2) (c ∘ swapPole z) := by
  rcases z with ⟨z1, z2⟩
  rcases z2_cases z1 with rfl | rfl <;> rcases z2_cases z2 with rfl | rfl
  · simpa [inv59, swapPole, Function.comp] using h
  · rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
    simp only [add_zero, signed59_add_one] at h1 h2 h3 h4 h5
    refine ⟨h0, h1, h2, ?_, ?_, ?_⟩
    · simpa [swapPole, sub_eq_add_neg] using h4
    · simpa [swapPole, sub_eq_add_neg] using h3
    · intro v hv0 hv1 hv2 hv3 hv4
      exact h5 v hv0 hv1 hv2 (by simpa [sub_eq_add_neg] using hv4)
        (by simpa [sub_eq_add_neg] using hv3)
  · rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
    simp only [add_zero, signed59_add_one] at h1 h2 h3 h4 h5
    refine ⟨h0, ?_, ?_, h3, h4, ?_⟩
    · simpa [swapPole, sub_eq_add_neg] using h2
    · simpa [swapPole, sub_eq_add_neg] using h1
    · intro v hv0 hv1 hv2 hv3 hv4
      exact h5 v hv0 (by simpa [sub_eq_add_neg] using hv2)
        (by simpa [sub_eq_add_neg] using hv1) hv3 hv4
  · rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
    simp only [signed59_add_one] at h1 h2 h3 h4 h5
    refine ⟨h0, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [swapPole, sub_eq_add_neg] using h2
    · simpa [swapPole, sub_eq_add_neg] using h1
    · simpa [swapPole, sub_eq_add_neg] using h4
    · simpa [swapPole, sub_eq_add_neg] using h3
    · intro v hv0 hv1 hv2 hv3 hv4
      exact h5 v hv0 (by simpa [sub_eq_add_neg] using hv2)
        (by simpa [sub_eq_add_neg] using hv1)
        (by simpa [sub_eq_add_neg] using hv4)
        (by simpa [sub_eq_add_neg] using hv3)

private def joined59 (A B : ZMod 59 → ZMod 59)
    (i : ZMod 59) (s : ZMod 2 × ZMod 2)
    (j : ZMod 59) (t : ZMod 2 × ZMod 2) : Prop :=
  ∀ c, inv59 i (signed59 (A i) s.1) (signed59 (B i) s.2) c →
    inv59 j (signed59 (A j) t.1) (signed59 (B j) t.2) c → ∀ a b, c a = c b

private lemma joined59_symm {A B : ZMod 59 → ZMod 59}
    {i j : ZMod 59} {s t : ZMod 2 × ZMod 2}
    (h : joined59 A B i s j t) : joined59 A B j t i s :=
  fun c hc1 hc2 => h c hc2 hc1

private lemma joined59_shift {A B : ZMod 59 → ZMod 59}
    {i j : ZMod 59} {s t : ZMod 2 × ZMod 2} (z : ZMod 2 × ZMod 2)
    (h : joined59 A B i s j t) : joined59 A B i (s + z) j (t + z) := by
  intro c hci hcj a b
  have hci' := inv59_swapPole i (A i) (B i) s z c hci
  have hcj' := inv59_swapPole j (A j) (B j) t z c hcj
  have heq := h (c ∘ swapPole z) hci' hcj' (swapPole z a) (swapPole z b)
  simpa [Function.comp, swapPole_invol] using heq

private lemma inv59_pole1 {i x y : ZMod 59}
    (hx0 : x ≠ 0) (hxx : x ≠ -x) (hyx : y ≠ x) (hynx : y ≠ -x) :
    inv59 i x y (fun p => decide (p = .inl (i + x) ∨ p = .inr 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : i ≠ i + x := fun h => hx0 (by linear_combination -h)
    simp [h1]
  · simp
  · have h1 : i - x ≠ i + x := fun h => hxx (by linear_combination -h)
    simp [h1]
  · have h1 : i + y ≠ i + x := fun h => hyx (by linear_combination h)
    simp [h1]
  · have h1 : i - y ≠ i + x := fun h => hynx (by linear_combination -h)
    simp [h1]
  · intro v _ hv1 hv2 _ _
    have h2 : 2 * i - v ≠ i + x := fun h => hv2 (by linear_combination -h)
    simp [hv1, h2]

private lemma inv59_pole3 {i x y : ZMod 59}
    (hy0 : y ≠ 0) (hyy : y ≠ -y) (hxy : x ≠ y) (hxny : x ≠ -y) :
    inv59 i x y (fun p => decide (p = .inl (i + y) ∨ p = .inr 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : i ≠ i + y := fun h => hy0 (by linear_combination -h)
    simp [h1]
  · have h1 : i + x ≠ i + y := fun h => hxy (by linear_combination h)
    simp [h1]
  · have h1 : i - x ≠ i + y := fun h => hxny (by linear_combination -h)
    simp [h1]
  · simp
  · have h1 : i - y ≠ i + y := fun h => hyy (by linear_combination -h)
    simp [h1]
  · intro v _ _ _ hv3 hv4
    have h2 : 2 * i - v ≠ i + y := fun h => hv4 (by linear_combination -h)
    simp [hv3, h2]

private def valid59 (A B : ZMod 59 → ZMod 59) : Prop :=
  ∀ i : ZMod 59, 1 ≤ (A i).val ∧ (A i).val ≤ 29 ∧
    1 ≤ (B i).val ∧ (B i).val ≤ 29 ∧ A i ≠ B i

private lemma joined59_ne_add_A {A B : ZMod 59 → ZMod 59} (hvalid : valid59 A B)
    {i j : ZMod 59} {s t : ZMod 2 × ZMod 2}
    (h : joined59 A B i s j t) :
    i + signed59 (A i) s.1 ≠ j + signed59 (A j) t.1 := by
  intro heq
  rcases hvalid i with ⟨ha1i, ha2i, hb1i, hb2i, habi⟩
  rcases hvalid j with ⟨ha1j, ha2j, hb1j, hb2j, habj⟩
  have hi : inv59 i (signed59 (A i) s.1) (signed59 (B i) s.2)
      (fun p => decide (p = .inl (i + signed59 (A i) s.1) ∨ p = .inr 1)) :=
    inv59_pole1
      (signed59_ne_zero (z59_ne_zero ha1i) s.1)
      (signed59_ne_neg_self (z59_ne_neg_self ha1i ha2i) s.1)
      (signed59_ne_signed59 habi.symm (z59_ne_neg hb1i hb2i ha1i ha2i) s.2 s.1)
      (signed59_ne_neg_signed59 habi.symm (z59_ne_neg hb1i hb2i ha1i ha2i) s.2 s.1)
  have hj : inv59 j (signed59 (A j) t.1) (signed59 (B j) t.2)
      (fun p => decide (p = .inl (i + signed59 (A i) s.1) ∨ p = .inr 1)) := by
    rw [heq]
    exact inv59_pole1
      (signed59_ne_zero (z59_ne_zero ha1j) t.1)
      (signed59_ne_neg_self (z59_ne_neg_self ha1j ha2j) t.1)
      (signed59_ne_signed59 habj.symm (z59_ne_neg hb1j hb2j ha1j ha2j) t.2 t.1)
      (signed59_ne_neg_signed59 habj.symm (z59_ne_neg hb1j hb2j ha1j ha2j) t.2 t.1)
  have hcontr := h _ hi hj (.inr 1) (.inr 0)
  simp at hcontr

private lemma joined59_ne_sub_A {A B : ZMod 59 → ZMod 59} (hvalid : valid59 A B)
    {i j : ZMod 59} {s t : ZMod 2 × ZMod 2}
    (h : joined59 A B i s j t) :
    i - signed59 (A i) s.1 ≠ j - signed59 (A j) t.1 := by
  have h' := joined59_ne_add_A hvalid (joined59_shift (1, 0) h)
  simpa [signed59_add_one, sub_eq_add_neg] using h'

private lemma joined59_ne_add_B {A B : ZMod 59 → ZMod 59} (hvalid : valid59 A B)
    {i j : ZMod 59} {s t : ZMod 2 × ZMod 2}
    (h : joined59 A B i s j t) :
    i + signed59 (B i) s.2 ≠ j + signed59 (B j) t.2 := by
  intro heq
  rcases hvalid i with ⟨ha1i, ha2i, hb1i, hb2i, habi⟩
  rcases hvalid j with ⟨ha1j, ha2j, hb1j, hb2j, habj⟩
  have hi : inv59 i (signed59 (A i) s.1) (signed59 (B i) s.2)
      (fun p => decide (p = .inl (i + signed59 (B i) s.2) ∨ p = .inr 3)) :=
    inv59_pole3
      (signed59_ne_zero (z59_ne_zero hb1i) s.2)
      (signed59_ne_neg_self (z59_ne_neg_self hb1i hb2i) s.2)
      (signed59_ne_signed59 habi (z59_ne_neg ha1i ha2i hb1i hb2i) s.1 s.2)
      (signed59_ne_neg_signed59 habi (z59_ne_neg ha1i ha2i hb1i hb2i) s.1 s.2)
  have hj : inv59 j (signed59 (A j) t.1) (signed59 (B j) t.2)
      (fun p => decide (p = .inl (i + signed59 (B i) s.2) ∨ p = .inr 3)) := by
    rw [heq]
    exact inv59_pole3
      (signed59_ne_zero (z59_ne_zero hb1j) t.2)
      (signed59_ne_neg_self (z59_ne_neg_self hb1j hb2j) t.2)
      (signed59_ne_signed59 habj (z59_ne_neg ha1j ha2j hb1j hb2j) t.1 t.2)
      (signed59_ne_neg_signed59 habj (z59_ne_neg ha1j ha2j hb1j hb2j) t.1 t.2)
  have hcontr := h _ hi hj (.inr 3) (.inr 0)
  simp at hcontr

private lemma joined59_ne_sub_B {A B : ZMod 59 → ZMod 59} (hvalid : valid59 A B)
    {i j : ZMod 59} {s t : ZMod 2 × ZMod 2}
    (h : joined59 A B i s j t) :
    i - signed59 (B i) s.2 ≠ j - signed59 (B j) t.2 := by
  have h' := joined59_ne_add_B hvalid (joined59_shift (0, 1) h)
  simpa [signed59_add_one, sub_eq_add_neg] using h'

private lemma regular_of_bijective {F : ZMod 59 → ZMod 59} {w : ZMod 59 → ZMod 2}
    (hF : ∀ i, F i ≠ -F i)
    (hadd : Function.Bijective (fun i => i + signed59 (F i) (w i)))
    (hsub : Function.Bijective (fun i => i - signed59 (F i) (w i))) :
    ∀ v : ZMod 59,
      (Finset.univ.filter (fun i : ZMod 59 => v = i + F i ∨ v = i - F i)).card = 2 := by
  intro v
  obtain ⟨i1, hi1⟩ := hadd.surjective v
  obtain ⟨i2, hi2⟩ := hsub.surjective v
  have hne : i1 ≠ i2 := by
    intro heq
    subst heq
    have h12 : i1 + signed59 (F i1) (w i1) = i1 - signed59 (F i1) (w i1) :=
      hi1.trans hi2.symm
    have hs : signed59 (F i1) (w i1) = -signed59 (F i1) (w i1) := by
      linear_combination h12
    exact signed59_ne_neg_self (hF i1) (w i1) hs
  have hset : Finset.univ.filter (fun i : ZMod 59 => v = i + F i ∨ v = i - F i) = {i1, i2} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [← eq_add_or_sub_signed59 v i (F i) (w i)]
    constructor
    · rintro (h | h)
      · left; exact hadd.injective (h.symm.trans hi1.symm)
      · right; exact hsub.injective (h.symm.trans hi2.symm)
    · rintro (rfl | rfl)
      · left; exact hi1.symm
      · right; exact hi2.symm
  rw [hset, Finset.card_pair hne]

private lemma bijective_iff_eq_missing
    {f g : ZMod 59 → ZMod 59} {m : ZMod 59}
    (hf_inj : Set.InjOn f (Finset.univ.erase (0 : ZMod 59)))
    (hm : ∀ v : ZMod 59, v ∈ (Finset.univ.erase (0 : ZMod 59)).image f ↔ v ≠ m)
    (hg : ∀ i : ZMod 59, i ≠ 0 → g i = f i) :
    Function.Bijective g ↔ g 0 = m := by
  rw [← Finite.injective_iff_bijective]
  constructor
  · intro hginj
    by_contra hne
    have hmem : g 0 ∈ (Finset.univ.erase (0 : ZMod 59)).image f := (hm (g 0)).mpr hne
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hfj⟩
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    have hgj : g j = g 0 := (hg j hj0).trans hfj
    exact hj0 (hginj hgj)
  · intro hg0 i j hij
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · exfalso
      have hmem : m ∈ (Finset.univ.erase (0 : ZMod 59)).image f := by
        refine Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, ?_⟩
        rw [← hg j hj, ← hij, hi, hg0]
      exact (hm m).mp hmem rfl
    · exfalso
      have hmem : m ∈ (Finset.univ.erase (0 : ZMod 59)).image f := by
        refine Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, ?_⟩
        rw [← hg i hi, hij, hj, hg0]
      exact (hm m).mp hmem rfl
    · exact hf_inj (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        (by rw [← hg i hi, ← hg j hj, hij])

private lemma unique_bit_for_color
    {F : ZMod 59 → ZMod 59} {b : ZMod 59 → ZMod 2}
    (hF : ∀ i, F i ≠ -F i)
    (hreg : ∀ v : ZMod 59,
      (Finset.univ.filter (fun i : ZMod 59 => v = i + F i ∨ v = i - F i)).card = 2)
    (hinj_add : Set.InjOn (fun i => i + signed59 (F i) (b i)) (Finset.univ.erase (0 : ZMod 59)))
    (hinj_sub : Set.InjOn (fun i => i - signed59 (F i) (b i)) (Finset.univ.erase (0 : ZMod 59))) :
    ∃! e : ZMod 2,
      Function.Bijective (fun i => i + signed59 (F i) (if i = 0 then 0 else b i + e)) ∧
      Function.Bijective (fun i => i - signed59 (F i) (if i = 0 then 0 else b i + e)) := by
  let S0 : Finset (ZMod 59) := Finset.univ.erase 0
  let fp : ZMod 59 → ZMod 59 := fun i => i + signed59 (F i) (b i)
  let fm : ZMod 59 → ZMod 59 := fun i => i - signed59 (F i) (b i)
  let Imp : Finset (ZMod 59) := S0.image fp
  let Imm : Finset (ZMod 59) := S0.image fm
  have hS0_card : S0.card = 58 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hImp_card : Imp.card = 58 := by
    rw [Finset.card_image_of_injOn hinj_add, hS0_card]
  have hImm_card : Imm.card = 58 := by
    rw [Finset.card_image_of_injOn hinj_sub, hS0_card]
  have hsdiff_p : (Finset.univ \ Imp).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Imp), Finset.card_univ, ZMod.card, hImp_card]
  have hsdiff_m : (Finset.univ \ Imm).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Imm), Finset.card_univ, ZMod.card, hImm_card]
  obtain ⟨mp, hmp_eq⟩ := Finset.card_eq_one.mp hsdiff_p
  obtain ⟨mm, hmm_eq⟩ := Finset.card_eq_one.mp hsdiff_m
  have hmp : ∀ v : ZMod 59, v ∈ Imp ↔ v ≠ mp := by
    intro v
    have hv : v ∉ Imp ↔ v = mp := by
      have h1 : v ∈ Finset.univ \ Imp ↔ v = mp := by rw [hmp_eq, Finset.mem_singleton]
      simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using h1
    exact ⟨fun h1 h2 => hv.mpr h2 h1, fun hne => Classical.byContradiction fun hnin => hne (hv.mp hnin)⟩
  have hmm : ∀ v : ZMod 59, v ∈ Imm ↔ v ≠ mm := by
    intro v
    have hv : v ∉ Imm ↔ v = mm := by
      have h1 : v ∈ Finset.univ \ Imm ↔ v = mm := by rw [hmm_eq, Finset.mem_singleton]
      simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and] using h1
    exact ⟨fun h1 h2 => hv.mpr h2 h1, fun hne => Classical.byContradiction fun hnin => hne (hv.mp hnin)⟩
  have hfp_ne_fm : ∀ i : ZMod 59, fp i ≠ fm i := by
    intro i h
    have hs : signed59 (F i) (b i) = -signed59 (F i) (b i) := by
      dsimp [fp, fm] at h
      linear_combination h
    exact signed59_ne_neg_self (hF i) (b i) hs
  have hfilter_card : ∀ (f : ZMod 59 → ZMod 59) (m : ZMod 59),
      Set.InjOn f S0 → (∀ v, v ∈ S0.image f ↔ v ≠ m) →
      ∀ v : ZMod 59, (S0.filter (fun i => v = f i)).card = if v = m then 0 else 1 := by
    intro f m hfinj hm v
    by_cases hvm : v = m
    · simp only [hvm, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi hfi
      have hmem : m ∈ S0.image f := Finset.mem_image.mpr ⟨i, hi, hfi.symm⟩
      exact (hm m).mp hmem rfl
    · simp only [hvm, ↓reduceIte]
      rcases Finset.mem_image.mp ((hm v).mpr hvm) with ⟨i0, hi0, hfi0⟩
      have hset : S0.filter (fun i => v = f i) = {i0} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, hfi⟩
          exact hfinj hi hi0 (hfi.symm.trans hfi0.symm)
        · rintro rfl
          exact ⟨hi0, hfi0.symm⟩
      rw [hset, Finset.card_singleton]
  have hcount : ∀ v : ZMod 59,
      ((if v = mp then 0 else 1) + (if v = mm then 0 else 1) : ℕ) =
        if v = F 0 ∨ v = -F 0 then 1 else 2 := by
    intro v
    have hway1 : (S0.filter (fun i => v = i + F i ∨ v = i - F i)).card =
        (if v = mp then 0 else 1) + (if v = mm then 0 else 1) := by
      have hunion : S0.filter (fun i => v = i + F i ∨ v = i - F i) =
          (S0.filter (fun i => v = fp i)) ∪ (S0.filter (fun i => v = fm i)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hi, h⟩
          rcases (eq_add_or_sub_signed59 v i (F i) (b i)).mpr h with h1 | h2
          · left; exact ⟨hi, h1⟩
          · right; exact ⟨hi, h2⟩
        · rintro (⟨hi, h1⟩ | ⟨hi, h2⟩)
          · exact ⟨hi, (eq_add_or_sub_signed59 v i (F i) (b i)).mp (Or.inl h1)⟩
          · exact ⟨hi, (eq_add_or_sub_signed59 v i (F i) (b i)).mp (Or.inr h2)⟩
      have hdisj : Disjoint (S0.filter (fun i => v = fp i)) (S0.filter (fun i => v = fm i)) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        exact hfp_ne_fm i ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        hfilter_card fp mp hinj_add hmp v, hfilter_card fm mm hinj_sub hmm v]
    have hway2 : (S0.filter (fun i => v = i + F i ∨ v = i - F i)).card =
        if v = F 0 ∨ v = -F 0 then 1 else 2 := by
      let T := Finset.univ.filter (fun i : ZMod 59 => v = i + F i ∨ v = i - F i)
      have herase : S0.filter (fun i => v = i + F i ∨ v = i - F i) = T.erase 0 := by
        ext i
        simp only [S0, T, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, trivial⟩, h2⟩⟩
      have hmem0 : (0 : ZMod 59) ∈ T ↔ v = F 0 ∨ v = -F 0 := by
        simp [T]
      rw [herase]
      by_cases h0 : v = F 0 ∨ v = -F 0
      · simp only [h0, ↓reduceIte]
        rw [Finset.card_erase_of_mem (hmem0.mpr h0), hreg v]
      · simp only [h0, ↓reduceIte]
        rw [Finset.erase_eq_of_notMem (mt hmem0.mp h0), hreg v]
    exact hway1.symm.trans hway2
  have hmp_ne_mm : mp ≠ mm := by
    intro heq
    have h := hcount mp
    simp only [heq, ↓reduceIte] at h
    split_ifs at h <;> omega
  have hmp_mem : mp = F 0 ∨ mp = -F 0 := by
    have h := hcount mp
    simp only [↓reduceIte, hmp_ne_mm] at h
    by_contra hnot
    simp only [hnot, ↓reduceIte] at h
    omega
  have hmm_mem : mm = F 0 ∨ mm = -F 0 := by
    have h := hcount mm
    simp only [hmp_ne_mm.symm, ↓reduceIte] at h
    by_contra hnot
    simp only [hnot, ↓reduceIte] at h
    omega
  have hbij0_p : Function.Bijective (fun i => i + signed59 (F i) (if i = 0 then 0 else b i + 0)) ↔ F 0 = mp := by
    have h := bijective_iff_eq_missing hinj_add hmp
      (g := fun i => i + signed59 (F i) (if i = 0 then 0 else b i + 0))
      (fun i hi => by simp [hi])
    simpa [signed59_zero] using h
  have hbij0_m : Function.Bijective (fun i => i - signed59 (F i) (if i = 0 then 0 else b i + 0)) ↔ -F 0 = mm := by
    have h := bijective_iff_eq_missing hinj_sub hmm
      (g := fun i => i - signed59 (F i) (if i = 0 then 0 else b i + 0))
      (fun i hi => by simp [hi])
    simpa [signed59_zero] using h
  have hbij1_p : Function.Bijective (fun i => i + signed59 (F i) (if i = 0 then 0 else b i + 1)) ↔ F 0 = mm := by
    have h := bijective_iff_eq_missing hinj_sub hmm
      (g := fun i => i + signed59 (F i) (if i = 0 then 0 else b i + 1))
      (fun i hi => by simp [hi, signed59_add_one, sub_eq_add_neg])
    simpa [signed59_zero] using h
  have hbij1_m : Function.Bijective (fun i => i - signed59 (F i) (if i = 0 then 0 else b i + 1)) ↔ -F 0 = mp := by
    have h := bijective_iff_eq_missing hinj_add hmp
      (g := fun i => i - signed59 (F i) (if i = 0 then 0 else b i + 1))
      (fun i hi => by simp [hi, signed59_add_one, sub_eq_add_neg])
    simpa [signed59_zero] using h
  rcases hmp_mem with hmp0 | hmp0
  · have hmm0 : mm = -F 0 := by
      rcases hmm_mem with h | h
      · exact absurd (hmp0.trans h.symm) hmp_ne_mm
      · exact h
    refine ⟨0, ⟨hbij0_p.mpr hmp0.symm, hbij0_m.mpr hmm0.symm⟩, ?_⟩
    intro e ⟨hep, _⟩
    rcases z2_cases e with rfl | rfl
    · rfl
    · exfalso
      have hcontr : F 0 = -F 0 := (hbij1_p.mp hep).trans hmm0
      exact hF 0 hcontr
  · have hmm0 : mm = F 0 := by
      rcases hmm_mem with h | h
      · exact h
      · exact absurd (hmp0.trans h.symm) hmp_ne_mm
    refine ⟨1, ⟨hbij1_p.mpr hmm0.symm, hbij1_m.mpr hmp0.symm⟩, ?_⟩
    intro e ⟨hep, _⟩
    rcases z2_cases e with rfl | rfl
    · exfalso
      have hcontr : F 0 = -F 0 := (hbij0_p.mp hep).trans hmp0
      exact hF 0 hcontr
    · rfl

theorem Conjectures.PerfectFactorsSixtyFour.UniquePoleRestoration : (by
    classical
    exact ∀ (A B : ZMod 59 → ZMod 59) (q : ZMod 59 → (ZMod 2 × ZMod 2)),
      let signed := fun (a : ZMod 59) (e : ZMod 2) => if e = 0 then a else -a
      let inv : ZMod 59 → ZMod 59 → ZMod 59 → ((ZMod 59 ⊕ Fin 5) → Bool) → Prop :=
        fun i x y c =>
          c (.inl i) = c (.inr 0) ∧
          c (.inl (i+x)) = c (.inr 1) ∧ c (.inl (i-x)) = c (.inr 2) ∧
          c (.inl (i+y)) = c (.inr 3) ∧ c (.inl (i-y)) = c (.inr 4) ∧
          ∀ v : ZMod 59, v ≠ i → v ≠ i+x → v ≠ i-x → v ≠ i+y → v ≠ i-y →
            c (.inl v) = c (.inl (2*i-v))
      let row := fun (i : ZMod 59) (s : ZMod 2 × ZMod 2) =>
        inv i (signed (A i) s.1) (signed (B i) s.2)
      let joined := fun (i : ZMod 59) (s : ZMod 2 × ZMod 2)
          (j : ZMod 59) (t : ZMod 2 × ZMod 2) =>
        ∀ c, row i s c → row j t c → ∀ a b, c a = c b
      let D := fun (i j : ZMod 59) (d : ZMod 2 × ZMod 2) =>
        if i = j then d = 0 else joined i 0 j d ∧ joined j 0 i d
      let regular := fun f : ZMod 59 → ZMod 59 =>
        ∀ v : ZMod 59,
          (Finset.univ.filter (fun i : ZMod 59 => v = i + f i ∨ v = i - f i)).card = 2
      let valid : Prop :=
        ∀ i : ZMod 59, 1 ≤ (A i).val ∧ (A i).val ≤ 29 ∧
          1 ≤ (B i).val ∧ (B i).val ≤ 29 ∧ A i ≠ B i
      let full := fun z : ZMod 2 × ZMod 2 =>
        let word := fun i : ZMod 59 => if i = 0 then (0 : ZMod 2 × ZMod 2) else q i + z
        let u := fun i : ZMod 59 => signed (A i) (word i).1
        let v := fun i : ZMod 59 => signed (B i) (word i).2
        Function.Bijective (fun i => i + u i) ∧ Function.Bijective (fun i => i - u i) ∧
        Function.Bijective (fun i => i + v i) ∧ Function.Bijective (fun i => i - v i) ∧
        ∀ i j : ZMod 59, i ≠ 0 → j ≠ 0 → i ≠ j → joined i (word i) j (word j)
      valid →
        ((regular A ∧ regular B ∧
          (∀ i j : ZMod 59, i ≠ 0 → j ≠ 0 → D i j (q i + q j))) ↔
        (∃! z : ZMod 2 × ZMod 2, full z))) := by
  intro A B q
  dsimp only
  intro hvalid
  have hvalid' : valid59 A B := hvalid
  have hA_ne_neg : ∀ i : ZMod 59, A i ≠ -A i := fun i =>
    z59_ne_neg_self (hvalid' i).1 (hvalid' i).2.1
  have hB_ne_neg : ∀ i : ZMod 59, B i ≠ -B i := fun i =>
    z59_ne_neg_self (hvalid' i).2.2.1 (hvalid' i).2.2.2.1
  constructor
  · rintro ⟨hregA, hregB, hD⟩
    have hregA' : ∀ v : ZMod 59,
        (Finset.univ.filter (fun i : ZMod 59 => v = i + A i ∨ v = i - A i)).card = 2 := by
      intro v
      have h := hregA v
      convert h using 2
    have hregB' : ∀ v : ZMod 59,
        (Finset.univ.filter (fun i : ZMod 59 => v = i + B i ∨ v = i - B i)).card = 2 := by
      intro v
      have h := hregB v
      convert h using 2
    have hjoin_shift : ∀ (z : ZMod 2 × ZMod 2) (i j : ZMod 59),
        i ≠ 0 → j ≠ 0 → i ≠ j → joined59 A B i (q i + z) j (q j + z) := by
      intro z i j hi hj hij
      have hd := hD i j hi hj
      simp only [hij, ↓reduceIte] at hd
      have h0 : joined59 A B i 0 j (q i + q j) := hd.1
      have hs := joined59_shift (q i + z) h0
      have hleft : (0 : ZMod 2 × ZMod 2) + (q i + z) = q i + z := zero_add _
      have hright : (q i + q j) + (q i + z) = q j + z := by
        calc (q i + q j) + (q i + z) = (q i + q i) + (q j + z) := by abel
          _ = 0 + (q j + z) := by rw [z2p_add_self]
          _ = q j + z := zero_add _
      rwa [hleft, hright] at hs
    have hjoin0 : ∀ i j : ZMod 59, i ≠ 0 → j ≠ 0 → i ≠ j → joined59 A B i (q i) j (q j) := by
      intro i j hi hj hij
      simpa using hjoin_shift 0 i j hi hj hij
    have hinjA_add : Set.InjOn (fun i => i + signed59 (A i) (q i).1)
        (Finset.univ.erase (0 : ZMod 59)) := by
      intro i hi j hj heq
      by_contra hij
      exact joined59_ne_add_A hvalid' (hjoin0 i j (Finset.mem_erase.mp hi).1
        (Finset.mem_erase.mp hj).1 hij) heq
    have hinjA_sub : Set.InjOn (fun i => i - signed59 (A i) (q i).1)
        (Finset.univ.erase (0 : ZMod 59)) := by
      intro i hi j hj heq
      by_contra hij
      exact joined59_ne_sub_A hvalid' (hjoin0 i j (Finset.mem_erase.mp hi).1
        (Finset.mem_erase.mp hj).1 hij) heq
    have hinjB_add : Set.InjOn (fun i => i + signed59 (B i) (q i).2)
        (Finset.univ.erase (0 : ZMod 59)) := by
      intro i hi j hj heq
      by_contra hij
      exact joined59_ne_add_B hvalid' (hjoin0 i j (Finset.mem_erase.mp hi).1
        (Finset.mem_erase.mp hj).1 hij) heq
    have hinjB_sub : Set.InjOn (fun i => i - signed59 (B i) (q i).2)
        (Finset.univ.erase (0 : ZMod 59)) := by
      intro i hi j hj heq
      by_contra hij
      exact joined59_ne_sub_B hvalid' (hjoin0 i j (Finset.mem_erase.mp hi).1
        (Finset.mem_erase.mp hj).1 hij) heq
    obtain ⟨z1, ⟨hz1_add, hz1_sub⟩, hz1_uniq⟩ :=
      unique_bit_for_color hA_ne_neg hregA' hinjA_add hinjA_sub
    obtain ⟨z2, ⟨hz2_add, hz2_sub⟩, hz2_uniq⟩ :=
      unique_bit_for_color hB_ne_neg hregB' hinjB_add hinjB_sub
    have hword1 : ∀ (z : ZMod 2 × ZMod 2) (i : ZMod 59),
        (if i = 0 then (0 : ZMod 2 × ZMod 2) else q i + z).1 =
          if i = 0 then 0 else (q i).1 + z.1 := by
      intro z i
      by_cases hi : i = 0 <;> simp [hi]
    have hword2 : ∀ (z : ZMod 2 × ZMod 2) (i : ZMod 59),
        (if i = 0 then (0 : ZMod 2 × ZMod 2) else q i + z).2 =
          if i = 0 then 0 else (q i).2 + z.2 := by
      intro z i
      by_cases hi : i = 0 <;> simp [hi]
    refine ⟨(z1, z2), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa only [signed59, hword1 (z1, z2)] using hz1_add
      · simpa only [signed59, hword1 (z1, z2)] using hz1_sub
      · simpa only [signed59, hword2 (z1, z2)] using hz2_add
      · simpa only [signed59, hword2 (z1, z2)] using hz2_sub
      · intro i j hi hj hij
        simp only [hi, hj, ↓reduceIte]
        exact hjoin_shift (z1, z2) i j hi hj hij
    · rintro ⟨w1, w2⟩ ⟨hw1_add, hw1_sub, hw2_add, hw2_sub, _⟩
      have heq1 : w1 = z1 := hz1_uniq w1 ⟨by simpa only [signed59, hword1 (w1, w2)] using hw1_add,
        by simpa only [signed59, hword1 (w1, w2)] using hw1_sub⟩
      have heq2 : w2 = z2 := hz2_uniq w2 ⟨by simpa only [signed59, hword2 (w1, w2)] using hw2_add,
        by simpa only [signed59, hword2 (w1, w2)] using hw2_sub⟩
      exact Prod.ext heq1 heq2
  · rintro ⟨z, ⟨hu_add, hu_sub, hv_add, hv_sub, hjoin⟩, _⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v
      have h := regular_of_bijective hA_ne_neg hu_add hu_sub v
      convert h using 2
    · intro v
      have h := regular_of_bijective hB_ne_neg hv_add hv_sub v
      convert h using 2
    · intro i j hi hj
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        exact z2p_add_self (q j)
      · simp only [hij, ↓reduceIte]
        have hij_join : joined59 A B i (q i + z) j (q j + z) := by
          have h := hjoin i j hi hj hij
          simp only [hi, hj, ↓reduceIte] at h
          exact h
        constructor
        · have hs := joined59_shift (q i + z) hij_join
          have hleft : (q i + z) + (q i + z) = 0 := z2p_add_self _
          have hright : (q j + z) + (q i + z) = q i + q j := by
            calc (q j + z) + (q i + z) = (q i + q j) + (z + z) := by abel
              _ = (q i + q j) + 0 := by rw [z2p_add_self]
              _ = q i + q j := add_zero _
          rwa [hleft, hright] at hs
        · have hs := joined59_shift (q j + z) (joined59_symm hij_join)
          have hleft : (q j + z) + (q j + z) = 0 := z2p_add_self _
          have hright : (q i + z) + (q j + z) = q i + q j := by
            calc (q i + z) + (q j + z) = (q i + q j) + (z + z) := by abel
              _ = (q i + q j) + 0 := by rw [z2p_add_self]
              _ = q i + q j := add_zero _
          rwa [hleft, hright] at hs
