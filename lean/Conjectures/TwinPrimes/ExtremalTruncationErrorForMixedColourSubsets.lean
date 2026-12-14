import Mathlib

open Finset

noncomputable section
namespace TruncMix


def C (a b : ℕ) : ℝ := (a.choose b : ℝ)
def F (k a : ℕ) := C (a-1) k
def G (k a : ℕ) := C a (k+1)
def P (k : ℕ) (q : ℝ) (a : ℕ) := F k a - q * G k a
def D (k : ℕ) (q : ℝ) (a : ℕ) := C (a-1) (k-1) - q * C a k
def W (k a : ℕ) := C (a-1) (k-2)
def L (k : ℕ) (q : ℝ) (a : ℕ) := (k:ℝ) - 1 - q * a
def E (k : ℕ) (q : ℝ) (a : ℕ) := W k a * L k q a

variable {k a b n m : ℕ} {q : ℝ}

lemma cz (h : a < b) : C a b = 0 := by
  simp [C, Nat.choose_eq_zero_of_lt h]

lemma cp (h : b ≤ a) : 0 < C a b := by
  unfold C
  exact_mod_cast Nat.choose_pos h

lemma cm (k : ℕ) (h : a ≤ b) : C a k ≤ C b k := by
  unfold C
  exact_mod_cast Nat.choose_le_choose k h

lemma stepC (a : ℕ) (hb : 0 < b) :
    C (a+1) b = C a (b-1) + C a b := by
  unfold C
  rw [Nat.choose_succ_left _ _ hb, Nat.cast_add]

lemma scaleC (ha : 0 < a) (hb : 0 < b) :
    (a:ℝ) * C (a-1) (b-1) = C a b * b := by
  unfold C
  exact_mod_cast (show a * (a-1).choose (b-1) = a.choose b * b by
    simpa only [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] using
      Nat.add_one_mul_choose_eq (a-1) (b-1))

lemma small (hk : 2 ≤ k) (h : a ≤ k) (q : ℝ) : P k q a = 0 := by
  unfold P F G
  rw [cz (show a-1 < k by omega), cz (show a < k+1 by omega)]
  ring

lemma stepP (hk : 2 ≤ k) (q : ℝ) (ha : 0 < a) :
    P k q (a+1) = P k q a + D k q a := by
  unfold P F G D
  rw [Nat.add_one_sub_one, stepC a (show 0 < k+1 by omega), Nat.add_one_sub_one]
  have e := stepC (a-1) (show 0 < k by omega)
  rw [Nat.sub_add_cancel ha] at e
  rw [e]
  ring

lemma scaleD (hk : 2 ≤ k) (q : ℝ) (ha : 0 < a) :
    (a:ℝ) * D k q a = C a k * ((k:ℝ) - q*a) := by
  unfold D
  rw [mul_sub, scaleC ha (show 0 < k by omega)]
  ring

lemma stepD (hk : 2 ≤ k) (q : ℝ) (ha : 0 < a) :
    ((k:ℝ)-1) * (D k q (a+1) - D k q a) = E k q a := by
  have e := stepC (a-1) (show 0 < k-1 by omega)
  rw [Nat.sub_add_cancel ha, Nat.sub_sub] at e
  have f := scaleC ha (show 0 < k-1 by omega)
  rw [Nat.sub_sub, Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at f
  unfold D E W L
  rw [Nat.add_one_sub_one, e, stepC a (show 0 < k by omega)]
  linear_combination q * f

lemma inward {u v s t : ℕ} (hq : 0 ≤ q)
    (hu : u ≤ s) (hs : s ≤ t) (ht : t ≤ v) (he : u+v = s+t)
    (hw : 0 < W k t) (h : 0 < E k q u + E k q v) :
    0 < E k q s + E k q t := by
  have w₀ : 0 ≤ W k u := by unfold W C; positivity
  have w₁ : W k u ≤ W k s := cm _ (by omega)
  have w₂ : W k s ≤ W k t := cm _ (by omega)
  have w₃ : W k t ≤ W k v := cm _ (by omega)
  have el : L k q u + L k q v = L k q s + L k q t := by
    unfold L
    have hh : (u:ℝ)+v = (s:ℝ)+t := by exact_mod_cast he
    linear_combination -q * hh
  have lv : L k q v ≤ L k q t :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hq) _
  have ls : L k q t ≤ L k q s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) hq) _
  unfold E at h ⊢
  rcases lt_or_ge 0 (L k q t) with hp | hp
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (w₀.trans w₁) (hp.le.trans ls)) (mul_pos hw hp)
  · have m₁ := mul_le_mul_of_nonpos_right (w₁.trans (w₂.trans w₃)) (lv.trans hp)
    have hsum : 0 < L k q s + L k q t := by
      by_contra! hn
      have hn' := mul_nonpos_of_nonneg_of_nonpos w₀ (el.le.trans hn)
      linarith only [h, m₁, hn']
    have m₄ := mul_le_mul_of_nonneg_right w₁ (show 0 ≤ L k q s by linarith only [hsum,hp])
    have m₆ := mul_le_mul_of_nonpos_right
      (show W k t - W k u ≤ W k v - W k u by linarith only [w₃]) (lv.trans hp)
    have m₇ := mul_le_mul_of_nonneg_left lv (sub_nonneg.mpr (w₁.trans w₂))
    have m₈ : W k u * (L k q u + L k q v) = W k u * (L k q s + L k q t) :=
      congrArg (fun z => W k u * z) el
    linarith only [h, m₄, m₆, m₇, m₈]

lemma innerSum (hk : 2 ≤ k) (hq : 0 ≤ q) {u v : ℕ}
    (hu : 0 < u) (huv : u ≤ v) (h : 0 < E k q u + E k q v) :
    D k q u < D k q (v+1) := by
  revert u
  induction v using Nat.strong_induction_on with | ind v ih
  intro u hu huv h
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have eu := stepD hk q hu
  have ev := stepD hk q (show 0 < v by omega)
  have mid : D k q (u+1) ≤ D k q v ∨ u = v := by
    by_cases h₁ : u+1 < v
    · left
      by_cases h₂ : v < k
      · unfold D
        rw [cz (show u+1-1 < k-1 by omega), cz (show v-1 < k-1 by omega),
          cz (show u+1 < k by omega), cz h₂]
      have hw : 0 < W k (v-1) := cp (by omega)
      have hh := inward hq (show u ≤ u+1 by omega) (show u+1 ≤ v-1 by omega)
        (show v-1 ≤ v by omega) (by omega) hw h
      have hi := ih (v-1) (by omega) (u := u+1) (show 0 < u+1 by omega)
        (show u+1 ≤ v-1 by omega) hh
      rw [Nat.sub_add_cancel (by omega : 1 ≤ v)] at hi
      exact hi.le
    · rcases show u+1 = v ∨ u = v by omega with he | he
      · exact Or.inl (le_of_eq (congrArg (D k q) he))
      · exact Or.inr he
  rcases mid with hm | rfl
  · by_contra! hn
    have hle := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk'.le)
      (show D k q (u+1) - D k q u + (D k q (v+1) - D k q v) ≤ 0 by linarith only [hm,hn])
    linarith only [hle,eu,ev,h]
  · by_contra! hn
    have hle := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk'.le) (sub_nonpos.mpr hn)
    linarith only [hle,eu,h]

lemma outward (hk : 2 ≤ k) (hq : 0 ≤ q) (ha : k ≤ a)
    (hb : 0 < b) (hab : b+1 < a) (h : D k q a ≤ D k q (b+1)) :
    D k q (a+1) ≤ D k q b := by
  have hn : E k q b + E k q a ≤ 0 := by
    by_contra! he
    have hw : 0 < W k (a-1) := cp (by omega)
    have hh := inward hq (show b ≤ b+1 by omega) (show b+1 ≤ a-1 by omega)
      (show a-1 ≤ a by omega) (by omega) hw he
    have hi := innerSum hk hq (show 0 < b+1 by omega) (show b+1 ≤ a-1 by omega) hh
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at hi
    exact h.not_gt hi
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  by_contra! hh
  have hh' := mul_pos (sub_pos.mpr hk')
    (show 0 < D k q (b+1) - D k q b + (D k q (a+1) - D k q a) by linarith only [hh,h])
  linarith only [hh', hn, stepD hk q hb, stepD hk q (show 0 < a by omega)]

lemma bad (hk : 2 ≤ k) (hq : 0 ≤ q) (ha : k ≤ a)
    (hb : 0 < b) (hab : b < a) (h : D k q a ≤ D k q b) :
    (k:ℝ) < q * ((a:ℝ)+b) ∧ P k q (a+1+b) < P k q (a+1) + P k q b := by
  induction b generalizing a with
  | zero => omega
  | succ b ih =>
    by_cases hz : b = 0
    · subst b
      have hd : D k q 1 = 0 := by
        unfold D
        rw [cz (show 1-1 < k-1 by omega), cz (show 1 < k by omega)]
        ring
      have h₁ : (k:ℝ) ≤ q * a := by
        by_contra! hl
        have h₂ := mul_pos (cp ha) (sub_pos.mpr hl)
        rw [← scaleD hk q (show 0 < a by omega)] at h₂
        exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (h.trans hd.le)).not_gt h₂
      have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hq' : 0 < q := by
        by_contra! hle
        linarith only [hk', h₁, mul_nonpos_of_nonpos_of_nonneg hle (Nat.cast_nonneg (α := ℝ) a)]
      have h₃ : (k:ℝ) < q * ((a+1:ℕ):ℝ) := by push_cast; linarith only [h₁,hq']
      refine ⟨by simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_succ, Nat.cast_zero, zero_add] using h₃, ?_⟩
      rw [stepP hk q (show 0 < a+1 by omega), small hk (show 1 ≤ k by omega)]
      have h₄ := mul_neg_of_pos_of_neg (cp (show k ≤ a+1 by omega)) (sub_neg.mpr h₃)
      rw [← scaleD hk q (show 0 < a+1 by omega)] at h₄
      have h₅ := neg_of_mul_neg_right h₄ (by positivity)
      linarith only [h₅]
    · have ho := outward hk hq ha (by omega : 0 < b) hab h
      obtain ⟨h₁,h₂⟩ := ih (a := a+1) (by omega) (by omega) (by omega) ho
      constructor
      · push_cast at h₁ ⊢
        linarith only [h₁]
      · rw [show a+1+b.succ = a+1+1+b by omega]
        rw [stepP hk q (show 0 < a+1 by omega)] at h₂
        rw [stepP hk q (show 0 < b by omega)]
        linarith only [h₂, ho]

lemma lowPairAux (hk : 2 ≤ k) (hq : 0 ≤ q) (hb : 0 < b) (hab : b ≤ a)
    (hl : q * ((a:ℝ)+b-1) ≤ k) :
    P k q a + P k q b ≤ P k q (a+b) := by
  induction b generalizing a with
  | zero => omega
  | succ b ih =>
    by_cases hz : b = 0
    · subst b
      rw [stepP hk q (show 0 < a by omega), small hk (show 1 ≤ k by omega)]
      have h₁ : q * a ≤ (k:ℝ) := by simpa using hl
      have h₂ := mul_nonneg (show 0 ≤ C a k by unfold C; positivity) (sub_nonneg.mpr h₁)
      rw [← scaleD hk q (show 0 < a by omega)] at h₂
      by_contra! hn
      exact h₂.not_gt (mul_neg_of_pos_of_neg (by exact_mod_cast (show 0 < a by omega)) (by linarith))
    · have h₁ : q * ((a:ℝ)+b) ≤ k := by push_cast at hl; linarith
      have h₂ := ih (a := a+1) (by omega) (by omega) (by push_cast; linarith only [h₁])
      rw [show a+b.succ = a+1+b by omega]
      apply le_trans _ h₂
      rw [stepP hk q (show 0 < b by omega), stepP hk q (show 0 < a by omega)]
      by_cases ha : k ≤ a
      · have hd : D k q b < D k q a := by
          by_contra! hn
          exact h₁.not_gt (bad hk hq ha (by omega : 0 < b) (by omega) hn).1
        linarith
      · unfold D
        rw [cz (show b-1 < k-1 by omega), cz (show b < k by omega),
          cz (show a-1 < k-1 by omega), cz (show a < k by omega)]
        linarith

lemma lowPair (hk : 2 ≤ k) (hq : 0 ≤ q) (ha : 0 < a) (hb : 0 < b)
    (hl : q * (((a+b:ℕ):ℝ)-1) ≤ k) :
    P k q a + P k q b ≤ P k q (a+b) := by
  push_cast at hl
  rcases le_total b a with h | h
  · exact lowPairAux hk hq hb h hl
  · rw [add_comm a b, add_comm (P k q a)]
    exact lowPairAux hk hq ha h (by rwa [add_comm (b:ℝ)])

lemma highStep (hk : 2 ≤ k) (hq : 0 ≤ q) (ha : 0 < a) (hb : 0 < b)
    (hl : (k:ℝ) ≤ q * a) : D k q (a+b) ≤ D k q b := by
  have hb' : (0:ℝ) < b := by positivity
  have hn' : (0:ℝ) < ((a+b:ℕ):ℝ) := by positivity
  have e := scaleD hk q (show 0 < a+b by omega)
  have f := scaleD hk q hb
  have hc : C b k ≤ C (a+b) k := cm _ (by omega)
  have h₁ : (k:ℝ) - q * ((a+b:ℕ):ℝ) ≤ 0 := by
    push_cast
    linarith [mul_nonneg hq hb'.le]
  have h₂ := mul_le_mul_of_nonpos_right hc h₁
  have h₃ := mul_nonneg (show 0 ≤ C b k by unfold C; positivity)
    (show 0 ≤ (a:ℝ)*k by positivity)
  by_contra! hn
  have h₄ := mul_pos (mul_pos hb' hn') (sub_pos.mpr hn)
  have h₅ := mul_le_mul_of_nonneg_left (e.le.trans h₂) hb'.le
  have h₆ : ((a+b:ℕ):ℝ) * ((b:ℝ) * D k q b) =
      ((a+b:ℕ):ℝ) * (C b k * ((k:ℝ) - q*b)) :=
    congrArg (fun z => ((a+b:ℕ):ℝ) * z) f
  push_cast at h₄ h₅ h₆
  linarith only [h₃,h₄,h₅,h₆]

lemma highPair (hk : 2 ≤ k) (hq : 0 ≤ q) (ha : 0 < a) (hb : 0 < b)
    (hl : (k:ℝ) ≤ q * a) :
    P k q (a+b) ≤ P k q a + P k q b ∧
      (k ≤ a → (k:ℝ) < q * a → P k q (a+b) < P k q a + P k q b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hz : b = 0
    · subst b
      rw [stepP hk q ha, small hk (show 1 ≤ k by omega)]
      have e := scaleD hk q ha
      constructor
      · have h₁ := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ C a k by unfold C; positivity)
          (sub_nonpos.mpr hl)
        by_contra! hn
        have h₂ := mul_pos (show 0 < (a:ℝ) by positivity) (show 0 < D k q a by linarith)
        linarith
      · intro h₁ h₂
        have h₃ := mul_neg_of_pos_of_neg (cp h₁) (sub_neg.mpr h₂)
        rw [← e] at h₃
        have h₄ := neg_of_mul_neg_right h₃ (by positivity)
        linarith
    · obtain ⟨h₁,h₂⟩ := ih (by omega)
      have h₃ := highStep hk hq ha (by omega : 0 < b) hl
      rw [show a+b.succ = a+b+1 by omega, stepP hk q (show 0 < a+b by omega), stepP hk q (show 0 < b by omega)]
      exact ⟨by linarith, fun h₄ h₅ => by linarith [h₂ h₄ h₅]⟩

variable {I J : Finset ℕ} {x y : ℕ → ℕ} {i j : ℕ}

def Good (n : ℕ) (I : Finset ℕ) (x : ℕ → ℕ) :=
  2 ≤ I.card ∧ (∀ i ∈ I, 0 < x i) ∧ (∑ i ∈ I, x i) = n

def den (k n : ℕ) (I : Finset ℕ) (x : ℕ → ℕ) :=
  G k n - ∑ i ∈ I, G k (x i)

def num (k n : ℕ) (I : Finset ℕ) (x : ℕ → ℕ) :=
  F k n - ∑ i ∈ I, F k (x i)

def R (k n : ℕ) (I : Finset ℕ) (x : ℕ → ℕ) :=
  num k n I x / den k n I x

lemma cardBound (hx : ∀ i ∈ I, 0 < x i) : I.card ≤ ∑ i ∈ I, x i := by
  simpa using (sum_le_sum (s := I) (f := fun _ => 1) (g := x) hx)

lemma nonemp (hx : Good n I x) : I.Nonempty :=
  card_pos.mp (by have := hx.1; omega)

lemma bound (hx : Good n I x) (hi : i ∈ I) :
    x i ≤ n-I.card+1 ∧ x i < n := by
  have h := cardBound (x := x) (I := I.erase i)
    (fun l hl => hx.2.1 l (mem_erase.mp hl).2)
  have hc := card_erase_add_one hi
  have hs := sum_erase_add _ x hi
  have hsum := hx.2.2
  have hcard := hx.1
  omega

lemma denPos (hk : 2 ≤ k) (hn : k+1 ≤ n) (hx : Good n I x) :
    0 < den k n I x := by
  have h : (∑ i ∈ I, G k (x i) * ((k+1:ℕ):ℝ)) <
      ∑ i ∈ I, (x i:ℝ) * C (n-1) k := by
    apply sum_lt_sum_of_nonempty (nonemp hx)
    intro l hl
    have hp := hx.2.1 l hl
    have ht := (bound hx hl).2
    unfold G
    have e := scaleC hp (show 0 < k+1 by omega)
    rw [Nat.add_one_sub_one] at e
    rw [← e]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    have h₁ := cm k (show x l-1 ≤ n-2 by omega)
    have h₂ := cp (show k-1 ≤ n-2 by omega)
    have h₃ := stepC (n-2) (show 0 < k by omega)
    rw [show n-2+1 = n-1 by omega] at h₃
    linarith
  rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, hx.2.2] at h
  have e := scaleC (show 0 < n by omega) (show 0 < k+1 by omega)
  rw [Nat.add_one_sub_one] at e
  rw [e] at h
  unfold den G
  exact sub_pos.mpr (lt_of_mul_lt_mul_right h (by positivity))

lemma lowSum (hk : 2 ≤ k) (hq : 0 ≤ q) (hx : ∀ i ∈ I, 0 < x i)
    (hl : q * (((∑ i ∈ I, x i : ℕ):ℝ)-1) ≤ k) :
    ∑ i ∈ I, P k q (x i) ≤ P k q (∑ i ∈ I, x i) := by
  induction I using Finset.induction_on with
  | empty => simp [small hk (show 0 ≤ k by omega)]
  | @insert i I hi ih =>
    have hp := hx i (mem_insert_self _ _)
    have hr : ∀ j ∈ I, 0 < x j := fun j hj => hx j (mem_insert_of_mem hj)
    rw [sum_insert hi] at hl
    rw [sum_insert hi, sum_insert hi]
    by_cases he : I = ∅
    · simp [he]
    have ht : 0 < ∑ j ∈ I, x j :=
      lt_of_lt_of_le (card_pos.mpr (nonempty_iff_ne_empty.mpr he)) (cardBound hr)
    have hl' : q * (((∑ j ∈ I, x j:ℕ):ℝ)-1) ≤ k := by
      apply le_trans _ hl
      apply mul_le_mul_of_nonneg_left _ hq
      have he' : (∑ j ∈ I, x j) ≤ x i + ∑ j ∈ I, x j := by omega
      exact sub_le_sub (by exact_mod_cast he') le_rfl
    exact (add_le_add le_rfl (ih hr hl')).trans (lowPair hk hq hp ht hl)

lemma highSum (hk : 2 ≤ k) (hq : 0 ≤ q) (ha : 0 < a) (hl : (k:ℝ) ≤ q*a)
    (hx : ∀ i ∈ I, 0 < x i) :
    P k q (a + (∑ i ∈ I, x i)) ≤ P k q a + ∑ i ∈ I, P k q (x i) := by
  induction I using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i I hi ih =>
    have hp := hx i (mem_insert_self _ _)
    have hr : ∀ j ∈ I, 0 < x j := fun j hj => hx j (mem_insert_of_mem hj)
    have hl' : (k:ℝ) ≤ q * ((a+x i:ℕ):ℝ) := by
      apply le_trans hl
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right a (x i)) hq
    rw [sum_insert hi, sum_insert hi, ← Nat.add_assoc, ← add_assoc (P k q a)]
    exact (ih (a := a+x i) (by omega) hl' hr).trans
      (add_le_add (highPair hk hq ha hp hl).1 le_rfl)

lemma pot (k n : ℕ) (I : Finset ℕ) (x : ℕ → ℕ) (q : ℝ) :
    P k q n - ∑ i ∈ I, P k q (x i) = num k n I x - q * den k n I x := by
  unfold P num den
  rw [sum_sub_distrib, ← mul_sum]
  ring

lemma atR (hk : 2 ≤ k) (hn : k+1 ≤ n) (hx : Good n I x) :
    P k (R k n I x) n = ∑ i ∈ I, P k (R k n I x) (x i) := by
  apply sub_eq_zero.mp
  rw [pot, R, div_mul_cancel₀ _ (denPos hk hn hx).ne', sub_self]

lemma lower (hk : 2 ≤ k) (hn : k+1 ≤ n) (hx : Good n I x) :
    0 ≤ R k n I x ∧ (k:ℝ) ≤ R k n I x * ((n:ℝ)-1) := by
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hq : 0 ≤ (k:ℝ) / (n-1:ℝ) := div_nonneg (by positivity) (by linarith)
  have hl := lowSum hk hq hx.2.1 (by
    rw [hx.2.2, div_mul_cancel₀ _ (by linarith : (n:ℝ)-1 ≠ 0)])
  rw [hx.2.2] at hl
  have e := pot k n I x ((k:ℝ)/(n-1:ℝ))
  have h : (k:ℝ)/(n-1:ℝ) ≤ R k n I x := by
    change _ ≤ num k n I x / den k n I x
    apply (le_div_iff₀ (denPos hk hn hx)).mpr
    linarith only [e,hl]
  exact ⟨hq.trans h, (div_le_iff₀ (by linarith : 0 < (n:ℝ)-1)).mp h⟩

lemma alt (ha : 0 < a) (hk : 1 ≤ k) :
    (∑ j ∈ Icc 2 k, (-1:ℝ)^j * C a j) = (-1:ℝ)^k * F k a + a - 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have he : Icc 2 1 = (∅ : Finset ℕ) := by ext j; simp
    rw [he, sum_empty]
    simp only [F, C, Nat.choose_one_right, Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_one]
    ring
  | succ k hk ih =>
    rw [sum_Icc_succ_top (by omega : 2 ≤ k+1), ih, pow_succ]
    have e := stepC (a-1) (show 0 < k+1 by omega)
    rw [Nat.sub_add_cancel ha, Nat.add_one_sub_one] at e
    unfold F
    rw [e]
    ring

def raw (k n : ℕ) (I : Finset ℕ) (x : ℕ → ℕ) :=
  (-1:ℝ)^k * ((∑ j ∈ Icc 2 k, (-1:ℝ)^j *
    (C n j - ∑ i ∈ I, C (x i) j)) - ((I.card:ℝ)-1)) / den k n I x

lemma truncEq (hk : 2 ≤ k) (hn : k+1 ≤ n) (hx : Good n I x) :
    raw k n I x = R k n I x := by
  have h₁ : (∑ j ∈ Icc 2 k, (-1:ℝ)^j * (∑ i ∈ I, C (x i) j)) =
      (-1:ℝ)^k * (∑ i ∈ I, F k (x i)) + n - I.card := by
    simp only [mul_sum]
    rw [sum_comm]
    have e : (∑ i ∈ I, (x i:ℝ)) = n := by rw [← Nat.cast_sum, hx.2.2]
    calc
      _ = ∑ i ∈ I, ((-1:ℝ)^k * F k (x i) + x i - 1) :=
        sum_congr rfl (fun i hi => alt (hx.2.1 i hi) (by omega : 1 ≤ k))
      _ = _ := by rw [sum_sub_distrib, sum_add_distrib, e]; simp
  unfold raw R num
  rw [show (∑ j ∈ Icc 2 k, (-1:ℝ)^j * (C n j - ∑ i ∈ I, C (x i) j)) =
      (∑ j ∈ Icc 2 k, (-1:ℝ)^j * C n j) -
      ∑ j ∈ Icc 2 k, (-1:ℝ)^j * (∑ i ∈ I, C (x i) j) by
        simp only [mul_sub, sum_sub_distrib]]
  rw [h₁, alt (by omega : 0 < n) (by omega : 1 ≤ k)]
  have hp : (-1:ℝ)^k * (-1:ℝ)^k = 1 := by rw [← mul_pow]; norm_num
  congr 1
  linear_combination (F k n - ∑ i ∈ I, F k (x i)) * hp

abbrev rest (I : Finset ℕ) (i j : ℕ) := (I.erase j).erase i

lemma restMem (hl : a ∈ rest I i j) : a ≠ i ∧ a ≠ j ∧ a ∈ I := by
  simpa [rest] using hl

lemma splitSum {M : Type} [AddCommMonoid M] (f : ℕ → M)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) :
    ∑ l ∈ I, f l = (∑ l ∈ rest I i j, f l) + f i + f j := by
  unfold rest
  rw [sum_erase_add _ _ (mem_erase.mpr ⟨hne,hi⟩), sum_erase_add _ _ hj]

lemma pairLt (hk : 2 ≤ k) (hn : k+1 ≤ n) (hx : Good n I x)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (ha : x i = a+1) (hka : k ≤ a) (hab : x j < a) :
    D k (R k n I x) (x j) < D k (R k n I x) a := by
  by_contra! hd
  have hq := (lower hk hn hx).1
  obtain ⟨h₁,h₂⟩ := bad hk hq hka (hx.2.1 j hj) hab hd
  have h₃ : (k:ℝ) ≤ R k n I x * ((a+1+x j:ℕ):ℝ) := by
    push_cast
    linarith
  have h₄ := highSum hk hq (show 0 < a+1+x j by omega) h₃
    (x := x) (I := rest I i j) (fun l hl => hx.2.1 l (restMem hl).2.2)
  have e := hx.2.2
  rw [splitSum x hi hj hne, ha] at e
  rw [show a+1+x j + (∑ l ∈ rest I i j, x l) = n by omega] at h₄
  have h₅ := atR hk hn hx
  rw [splitSum _ hi hj hne, ha] at h₅
  linarith only [h₂,h₄,h₅]

lemma changeTwo (hx : Good n I x) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (ha : 0 < a) (hb : 0 < b) (he : x i+x j = a+b) :
    ∃ y, Good n I y ∧ y i = a ∧ y j = b ∧ ∀ l ∈ rest I i j, y l = x l := by
  let y := Function.update (Function.update x i a) j b
  have hyi : y i = a := by simp [y, hne]
  have hyj : y j = b := by simp [y]
  have hr : ∀ l ∈ rest I i j, y l = x l := by
    intro l hl
    obtain ⟨h₁,h₂,_⟩ := restMem hl
    simp [y,h₁,h₂]
  refine ⟨y, ⟨hx.1, ?_, ?_⟩, hyi, hyj, hr⟩
  · intro l hl
    by_cases h₁ : l = i
    · simpa [h₁,hyi] using ha
    by_cases h₂ : l = j
    · simpa [h₂,hyj] using hb
    rw [hr l (mem_erase.mpr ⟨h₁,mem_erase.mpr ⟨h₂,hl⟩⟩)]
    exact hx.2.1 l hl
  · rw [splitSum y hi hj hne, hyi, hyj, sum_congr rfl hr, ← hx.2.2, splitSum x hi hj hne]
    rw [Nat.add_assoc _ a b, ← he, ← Nat.add_assoc]

lemma improve (hk : 2 ≤ k) (hn : k+1 ≤ n) (hx : Good n I x) (hy : Good n I y)
    (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (ha : x i = a+1) (hka : k ≤ a) (hab : x j < a)
    (hyi : y i = a) (hyj : y j = x j+1) (hr : ∀ l ∈ rest I i j, y l = x l) :
    R k n I x < R k n I y := by
  let q := R k n I x
  have hd : D k q (x j) < D k q a := pairLt hk hn hx hi hj hne ha hka hab
  have he : P k q n = ∑ l ∈ I, P k q (x l) := atR hk hn hx
  have hh : 0 < P k q n - ∑ l ∈ I, P k q (y l) := by
    rw [he, splitSum (fun l => P k q (x l)) hi hj hne,
      splitSum (fun l => P k q (y l)) hi hj hne, hyi, hyj, ha,
      sum_congr (s₁ := rest I i j) (f := fun l => P k q (y l)) rfl
        (fun l hl => congrArg (P k q) (hr l hl)),
      stepP hk q (show 0 < a by omega), stepP hk q (hx.2.1 j hj)]
    linarith
  rw [pot] at hh
  exact (lt_div_iff₀ (denPos hk hn hy)).mpr (sub_pos.mp hh)

lemma largeBlock (hk : 2 ≤ k) (hq : 0 ≤ q) (ha : k < a)
    (hx : ∀ i ∈ I, 0 < x i) (hI : I.Nonempty)
    (he : P k q (a + (∑ i ∈ I, x i)) = P k q a + ∑ i ∈ I, P k q (x i)) :
    q * ((a:ℝ)-1) < k := by
  by_contra! hl
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hq' : 0 < q := by
    by_contra! h
    rw [le_antisymm h hq] at hl
    linarith
  have h₁ : (k:ℝ) < q * a := by linarith
  obtain ⟨i,hi⟩ := hI
  have hp := hx i hi
  have h₂ := (highPair hk hq (by omega : 0 < a) hp h₁.le).2 ha.le h₁
  have h₃ : (k:ℝ) ≤ q * ((a+x i:ℕ):ℝ) := by
    apply le_trans h₁.le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right a (x i)) hq
  have h₄ := highSum hk hq (by omega : 0 < a+x i) h₃ (I := I.erase i) (x := x)
    (fun l hl' => hx l (mem_erase.mp hl').2)
  have h₅ := sum_erase_add I x hi
  have h₆ := sum_erase_add I (fun l => P k q (x l)) hi
  rw [show a+x i+(∑ l ∈ I.erase i, x l) = a + (∑ l ∈ I, x l) by omega] at h₄
  linarith only [h₂,h₄,he,h₆]

lemma strictPair (hk : 2 ≤ k) (ha : 0 < a) (hb : 0 < b) (hm : k < a+b)
    (hl : q * (((a+b:ℕ):ℝ)-1) < k) :
    P k q a + P k q b < P k q (a+b) := by
  let z : ℕ → ℕ := fun i => if i = 0 then a else b
  have hz : Good (a+b) {0,1} z := by
    refine ⟨by simp, ?_, by simp [z]⟩
    intro i _
    unfold z
    split <;> assumption
  have hd := denPos hk hm hz
  rw [den, sum_insert (by simp : (0:ℕ) ∉ ({1} : Finset ℕ)), sum_singleton,
    show z 0 = a by simp [z], show z 1 = b by simp [z]] at hd
  have hm' : (1:ℝ) < ((a+b:ℕ):ℝ) := by exact_mod_cast (show 1 < a+b by omega)
  let t := (k:ℝ) / (((a+b:ℕ):ℝ)-1)
  have ht : 0 ≤ t := div_nonneg (by positivity) (by linarith)
  have h₁ := lowPair hk ht ha hb (by
    unfold t
    rw [div_mul_cancel₀ _ (by linarith : ((a+b:ℕ):ℝ)-1 ≠ 0)])
  have h₂ : q < t := (lt_div_iff₀ (by linarith : 0 < ((a+b:ℕ):ℝ)-1)).mpr hl
  have h₃ := mul_pos (sub_pos.mpr h₂) hd
  unfold P at h₁ ⊢
  linarith only [h₁,h₃]

lemma merge (hk : 2 ≤ k) (hn : k+1 ≤ n) (hx : Good n I x)
    (hc : 3 ≤ I.card) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) :
    let y := Function.update x i (x i+x j)
    Good n (I.erase j) y ∧ R k n (I.erase j) y ≤ R k n I x ∧
      (R k n (I.erase j) y = R k n I x ↔ x i+x j ≤ k) := by
  let y := Function.update x i (x i+x j)
  let m := x i+x j
  have h₁ := card_erase_add_one hj
  have hi' : i ∈ I.erase j := mem_erase.mpr ⟨hne,hi⟩
  have h₂ := card_erase_add_one hi'
  have hJ : (rest I i j).Nonempty := by unfold rest; exact card_pos.mp (by omega)
  have ha := hx.2.1 i hi
  have hb := hx.2.1 j hj
  have hyi : y i = m := by simp [y,m]
  have hr : ∀ l ∈ rest I i j, y l = x l := by
    intro l hl
    exact Function.update_of_ne (restMem hl).1 _ _
  have hs : m + (∑ l ∈ rest I i j, x l) = n := by
    have h := hx.2.2
    rw [splitSum x hi hj hne] at h
    unfold m
    omega
  have hy : Good n (I.erase j) y := by
    refine ⟨by omega, ?_, ?_⟩
    · intro l hl
      by_cases h : l = i
      · rw [h,hyi]; unfold m; omega
      rw [hr l (mem_erase.mpr ⟨h,hl⟩)]
      exact hx.2.1 l (mem_erase.mp hl).2
    · rw [← sum_erase_add _ y hi', hyi, sum_congr rfl hr, add_comm]
      exact hs
  refine ⟨hy, ?_⟩
  let q := R k n (I.erase j) y
  have he : P k q n = ∑ l ∈ I.erase j, P k q (y l) := atR hk hn hy
  have he' : P k q n = P k q m + ∑ l ∈ rest I i j, P k q (x l) := by
    rw [he, ← sum_erase_add _ _ hi', hyi, add_comm]
    exact congrArg (P k q m + ·) (sum_congr rfl (fun l hl => congrArg (P k q) (hr l hl)))
  have hp := pot k n I x q
  rw [he', splitSum _ hi hj hne] at hp
  by_cases hm : m ≤ k
  · have hm₁ := small hk (show x i ≤ k by unfold m at hm; omega) q
    have hm₂ := small hk (show x j ≤ k by unfold m at hm; omega) q
    have hq : q = R k n I x := by
      change q = num k n I x / den k n I x
      apply (eq_div_iff (denPos hk hn hx).ne').mpr
      linarith only [hp, hm₁, hm₂, small hk hm q]
    exact ⟨hq.le, iff_of_true hq hm⟩
  · have hl := largeBlock hk (lower hk hn hy).1 (lt_of_not_ge hm)
      (x := x) (fun l hl => hx.2.1 l (restMem hl).2.2) hJ (by rw [hs]; exact he')
    have hg := strictPair hk ha hb (lt_of_not_ge hm) hl
    have hq : q < R k n I x := by
      change q < num k n I x / den k n I x
      apply (lt_div_iff₀ (denPos hk hn hx)).mpr
      change P k q (x i) + P k q (x j) < P k q m at hg
      linarith only [hp,hg]
    exact ⟨hq.le, iff_of_false hq.ne hm⟩

def vals (k n : ℕ) (I : Finset ℕ) : Set ℝ :=
  {z | ∃ y, Good n I y ∧ R k n I y = z}

lemma sameR (k n : ℕ) (h : ∀ i ∈ I, x i = y i) : R k n I x = R k n I y := by
  unfold R num den
  rw [show (∑ i ∈ I, F k (x i)) = ∑ i ∈ I, F k (y i) from
    sum_congr rfl (fun i hi => congrArg (F k) (h i hi)),
    show (∑ i ∈ I, G k (x i)) = ∑ i ∈ I, G k (y i) from
    sum_congr rfl (fun i hi => congrArg (G k) (h i hi))]

lemma finiteVals (k n : ℕ) (I : Finset ℕ) : (vals k n I).Finite := by
  let f : (↥I → Fin (n+1)) → ℝ := fun v =>
    R k n I (fun i => if h : i ∈ I then (v ⟨i,h⟩).val else 0)
  apply (Set.finite_range f).subset
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨fun i => ⟨x i, Nat.lt_succ_of_lt (bound hx i.property).2⟩, ?_⟩
  unfold f
  apply sameR
  intro i hi
  simp [hi]

def leastCond (k n : ℕ) (I : Finset ℕ) (x : ℕ → ℕ) :=
  n-I.card+1 ≤ k ∨ ∃ i ∈ I, x i = n-I.card+1

def greatestCond (k n : ℕ) (I : Finset ℕ) (x : ℕ → ℕ) :=
  if n ≤ I.card*k then ∀ i ∈ I, x i ≤ k else ∀ i ∈ I, ∀ j ∈ I, x i ≤ x j+1

lemma allSmall (hk : 2 ≤ k) (h : ∀ i ∈ I, x i ≤ k) (q : ℝ) :
    ∑ i ∈ I, P k q (x i) = 0 := sum_eq_zero (fun i hi => small hk (h i hi) q)

lemma eqByPot (hk : 2 ≤ k) (hn : k+1 ≤ n) (hx : Good n I x) (hy : Good n I y)
    (h : ∀ q, (∑ i ∈ I, P k q (x i)) = ∑ i ∈ I, P k q (y i)) :
    R k n I x = R k n I y := by
  have he := atR hk hn hx
  rw [h] at he
  have hh := pot k n I y (R k n I x)
  change R k n I x = num k n I y / den k n I y
  apply (eq_div_iff (denPos hk hn hy).ne').mpr
  linarith only [he,hh]

lemma extremeSum (hk : 2 ≤ k) (hx : Good n I x) (hi : i ∈ I)
    (he : x i = n-I.card+1) (q : ℝ) :
    (∑ l ∈ I, P k q (x l)) = P k q (n-I.card+1) := by
  have hcard := card_erase_add_one hi
  have hs := sum_erase_add I x hi
  have hn := hx.2.2
  have hzero : ∑ l ∈ I.erase i, P k q (x l) = 0 := by
    apply allSmall hk
    intro j hj
    by_contra! ht
    have hlt : (∑ _l ∈ I.erase i, (1:ℕ)) < ∑ l ∈ I.erase i, x l :=
      sum_lt_sum (fun l hl => hx.2.1 l (mem_erase.mp hl).2) ⟨j,hj,by omega⟩
    simp at hlt
    omega
  rw [← sum_erase_add _ _ hi, hzero, zero_add, he]

lemma scaleP (ha : 0 < a) (k : ℕ) (q : ℝ) :
    (a:ℝ) * P k q a = G k a * (((k+1:ℕ):ℝ) - q*a) := by
  have e := scaleC ha (show 0 < k+1 by omega)
  rw [Nat.add_one_sub_one] at e
  unfold P F G
  rw [mul_sub,e]
  ring

lemma leastLarge (hk : 2 ≤ k) (hn : k+1 ≤ n) (hx : Good n I x)
    (hl : IsLeast (vals k n I) (R k n I x)) (hm : k < n-I.card+1) :
    ∃ i ∈ I, k < x i := by
  by_contra! hs
  obtain ⟨i,hi⟩ := nonemp hx
  let m := n-I.card+1
  let y : ℕ → ℕ := fun j => if j = i then m else 1
  have hyi : y i = m := by simp [y]
  have hy : Good n I y := by
    refine ⟨hx.1, ?_, ?_⟩
    · intro j _
      unfold y m
      split <;> omega
    · have h₁ : ∑ l ∈ I.erase i, y l = (I.erase i).card := by
        calc
          _ = ∑ _l ∈ I.erase i, (1:ℕ) := sum_congr rfl (fun l hl => by
            simp [y,(mem_erase.mp hl).1])
          _ = _ := by simp
      have h₂ := card_erase_add_one hi
      have h₃ := cardBound hx.2.1
      rw [hx.2.2] at h₃
      rw [← sum_erase_add _ y hi, h₁, hyi]
      unfold m
      omega
  let q := R k n I x
  have he : P k q n = 0 := (atR hk hn hx).trans (allSmall hk hs q)
  have e := scaleP (show 0 < n by omega) k q
  rw [he, mul_zero] at e
  have hp : 0 < G k n := cp hn
  have hq := (mul_eq_zero.mp e.symm).resolve_left hp.ne'
  have hmn : m < n := by rw [← hyi]; exact (bound hy hi).2
  have hq' : 0 < q := by
    by_contra! ht
    have h₁ := mul_nonpos_of_nonpos_of_nonneg ht (Nat.cast_nonneg (α := ℝ) n)
    have h₂ : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
    linarith only [hq,h₁,h₂]
  have hpm : 0 < P k q m := by
    have h₁ := mul_lt_mul_of_pos_left (show (m:ℝ) < n by exact_mod_cast hmn) hq'
    have h₂ : 0 < G k m := cp hm
    have h₃ := mul_pos h₂ (show 0 < ((k+1:ℕ):ℝ) - q*m by linarith only [hq,h₁])
    rw [← scaleP (show 0 < m by unfold m; omega)] at h₃
    exact pos_of_mul_pos_right h₃ (by positivity)
  have hr : q ≤ R k n I y := hl.2 ⟨y,hy,rfl⟩
  have hr' := (le_div_iff₀ (denPos hk hn hy)).mp hr
  have h₄ := pot k n I y q
  rw [he, extremeSum hk hy hi hyi] at h₄
  change 0 - P k q m = _ at h₄
  linarith only [hr',h₄,hpm]

lemma leastNec (hk : 2 ≤ k) (hn : k+1 ≤ n) (hx : Good n I x)
    (hl : IsLeast (vals k n I) (R k n I x)) : leastCond k n I x := by
  by_cases hm : n-I.card+1 ≤ k
  · exact Or.inl hm
  obtain ⟨i,hi,hmax⟩ := I.exists_max_image x (nonemp hx)
  obtain ⟨l,hl',ht⟩ := leastLarge hk hn hx hl (lt_of_not_ge hm)
  have ha := ht.trans_le (hmax l hl')
  have h₁ : ∀ j ∈ I.erase i, x j = (fun _ : ℕ => (1:ℕ)) j := by
    intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    have hb := hx.2.1 j hj'
    have hc := hmax j hj'
    change x j = 1
    by_contra h
    obtain ⟨y,hy,hyi,hyj,hr⟩ := changeTwo hx hi hj' hne.symm
      (show 0 < x i+1 by omega) (show 0 < x j-1 by omega) (by omega)
    have hlt := improve hk hn hy hx hi hj' hne.symm hyi ha.le
      (by omega) rfl (by omega) (fun t ht' => (hr t ht').symm)
    exact hlt.not_ge (hl.2 ⟨y,hy,rfl⟩)
  have h₂ := sum_erase_add I x hi
  rw [sum_congr rfl h₁, hx.2.2] at h₂
  simp at h₂
  have h₃ := card_erase_add_one hi
  exact Or.inr ⟨i,hi,by omega⟩

lemma greatestNec (hk : 2 ≤ k) (hn : k+1 ≤ n) (hx : Good n I x)
    (hl : IsGreatest (vals k n I) (R k n I x)) : greatestCond k n I x := by
  have hgap : ∀ i ∈ I, k < x i → ∀ j ∈ I, x i ≤ x j+1 := by
    intro i hi ha j hj
    by_contra! ht
    have hne : i ≠ j := by rintro rfl; omega
    obtain ⟨y,hy,hyi,hyj,hr⟩ := changeTwo hx hi hj hne
      (show 0 < x i-1 by omega) (show 0 < x j+1 by omega) (by omega)
    have hlt := improve hk hn hx hy hi hj hne (a := x i-1)
      (by omega) (by omega) (by omega) hyi hyj hr
    exact hlt.not_ge (hl.2 ⟨y,hy,rfl⟩)
  unfold greatestCond
  split
  next h =>
    intro i hi
    by_contra! ht
    have h₁ : (∑ _j ∈ I, k) < ∑ j ∈ I, x j :=
      sum_lt_sum (fun j hj => by have := hgap i hi ht j hj; omega) ⟨i,hi,ht⟩
    rw [hx.2.2] at h₁
    simp at h₁
    omega
  next h =>
    have h₁ : ∃ i ∈ I, k < x i := by
      by_contra! h₂
      have h₃ : (∑ i ∈ I, x i) ≤ ∑ _i ∈ I, k := sum_le_sum h₂
      rw [hx.2.2] at h₃
      simp at h₃
      omega
    obtain ⟨l,hl',ht⟩ := h₁
    intro i hi j hj
    by_cases ha : k < x i
    · exact hgap i hi ha j hj
    have := hgap l hl' ht j hj
    omega

lemma minOrder (hx : Good n I x) (hy : Good n I y)
    (_hi : i ∈ I) (hmin : ∀ l ∈ I, x i ≤ x l) (hj : j ∈ I)
    (hbal : ∀ l ∈ I, y l ≤ y j + 1) : x i ≤ y j := by
  by_contra! hn
  have hlt : (∑ l ∈ I, y l) < ∑ l ∈ I, x l :=
    sum_lt_sum (fun l hl => by have h₁ := hmin l hl; have h₂ := hbal l hl; omega)
      ⟨j,hj,hn.trans_le (hmin j hj)⟩
  rw [hx.2.2, hy.2.2] at hlt
  exact lt_irrefl _ hlt

lemma affineSum (hx : Good n I x) (h : ∀ l ∈ I, a ≤ x l ∧ x l ≤ a+1)
    (f : ℕ → ℝ) :
    (∑ l ∈ I, f (x l)) = (I.card:ℝ) * f a + ((n:ℝ)-(I.card:ℝ)*a) * (f (a+1)-f a) := by
  calc
    _ = ∑ l ∈ I, (f a + ((x l:ℝ)-a) * (f (a+1)-f a)) := by
      apply sum_congr rfl
      intro l hl
      have := h l hl
      rcases show x l = a ∨ x l = a+1 by omega with he | he
      · rw [he]; ring
      · rw [he]; push_cast; ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, ← Nat.cast_sum, hx.2.2]
      simp [nsmul_eq_mul]

lemma leastEq (hk : 2 ≤ k) (hn : k+1 ≤ n) (hx : Good n I x) (hy : Good n I y)
    (h₁ : leastCond k n I x) (h₂ : leastCond k n I y) : R k n I x = R k n I y := by
  apply eqByPot hk hn hx hy
  intro q
  by_cases hm : n-I.card+1 ≤ k
  · rw [allSmall hk (fun l hl => (bound hx hl).1.trans hm) q,
      allSmall hk (fun l hl => (bound hy hl).1.trans hm) q]
  obtain ⟨i,hi,he⟩ := Or.resolve_left h₁ hm
  obtain ⟨j,hj,hf⟩ := Or.resolve_left h₂ hm
  rw [extremeSum hk hx hi he, extremeSum hk hy hj hf]

lemma greatestEq (hk : 2 ≤ k) (hn : k+1 ≤ n) (hx : Good n I x) (hy : Good n I y)
    (h₁ : greatestCond k n I x) (h₂ : greatestCond k n I y) : R k n I x = R k n I y := by
  apply eqByPot hk hn hx hy
  intro q
  unfold greatestCond at h₁ h₂
  by_cases hm : n ≤ I.card*k
  · rw [ite_eq_left hm] at h₁ h₂
    rw [allSmall hk h₁, allSmall hk h₂]
  rw [ite_eq_right hm] at h₁ h₂
  obtain ⟨i,hi,hmin⟩ := I.exists_min_image x (nonemp hx)
  obtain ⟨j,hj,hmin'⟩ := I.exists_min_image y (nonemp hy)
  have he := le_antisymm (minOrder hx hy hi hmin hj (fun l hl => h₂ l hl j hj))
    (minOrder hy hx hj hmin' hi (fun l hl => h₁ l hl i hi))
  rw [affineSum hx (a := x i) (fun l hl => ⟨hmin l hl,h₁ l hl i hi⟩) (P k q),
      affineSum hy (a := y j) (fun l hl => ⟨hmin' l hl,h₂ l hl j hj⟩) (P k q), he]

lemma leastIff (hk : 2 ≤ k) (hn : k+1 ≤ n) (hx : Good n I x) :
    IsLeast (vals k n I) (R k n I x) ↔ leastCond k n I x := by
  refine ⟨leastNec hk hn hx, fun h => ?_⟩
  obtain ⟨z,hz,hmin⟩ := Set.exists_min_image (vals k n I) id (finiteVals k n I)
    ⟨R k n I x,x,hx,rfl⟩
  obtain ⟨y,hy,rfl⟩ := hz
  have hl : IsLeast (vals k n I) (R k n I y) := ⟨⟨y,hy,rfl⟩, by intro t hm; exact hmin t hm⟩
  rw [leastEq hk hn hx hy h (leastNec hk hn hy hl)]
  exact hl

lemma greatestIff (hk : 2 ≤ k) (hn : k+1 ≤ n) (hx : Good n I x) :
    IsGreatest (vals k n I) (R k n I x) ↔ greatestCond k n I x := by
  refine ⟨greatestNec hk hn hx, fun h => ?_⟩
  obtain ⟨z,hz,hmax⟩ := Set.exists_max_image (vals k n I) id (finiteVals k n I)
    ⟨R k n I x,x,hx,rfl⟩
  obtain ⟨y,hy,rfl⟩ := hz
  have hl : IsGreatest (vals k n I) (R k n I y) := ⟨⟨y,hy,rfl⟩, by intro t hm; exact hmax t hm⟩
  rw [greatestEq hk hn hx hy h (greatestNec hk hn hy hl)]
  exact hl

lemma rawVals (hk : 2 ≤ k) (hn : k+1 ≤ n) (I : Finset ℕ) :
    {z : ℝ | ∃ y, Good n I y ∧ raw k n I y = z} = vals k n I := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,(truncEq hk hn hy).symm⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y,hy,truncEq hk hn hy⟩

end TruncMix
end

open TruncMix

theorem Conjectures.TwinPrimes.ExtremalTruncationErrorForMixedColourSubsets : (by
  classical
  exact
    ∀ k n : ℕ, 2 ≤ k → k+1 ≤ n →
    let ok := fun (I : Finset ℕ) (x : ℕ → ℕ) => 2 ≤ I.card ∧ (∀ i ∈ I, 0 < x i) ∧ (∑ i ∈ I, x i)=n
    let B := fun (I : Finset ℕ) (x : ℕ → ℕ) (j : ℕ) => (Nat.choose n j:ℝ)-∑ i ∈ I, (Nat.choose (x i) j:ℝ)
    let R := fun (I : Finset ℕ) (x : ℕ → ℕ) =>
     (-1:ℝ)^k*((∑ j ∈ Finset.Icc 2 k, (-1:ℝ)^j*B I x j)-((I.card:ℝ)-1))/B I x (k+1)
    ∀ I x, ok I x →
    let r := I.card
    let values := {z : ℝ | ∃ y, ok I y ∧ R I y=z}
    0 < B I x (k+1) ∧
    (R I x=((Nat.choose (n-1) k:ℝ)-∑ i ∈ I, (Nat.choose (x i-1) k:ℝ))/B I x (k+1)) ∧
    (IsLeast values (R I x) ↔ (n-r+1 ≤ k ∨ ∃ i ∈ I, x i=n-r+1)) ∧
    (IsGreatest values (R I x) ↔ (if n ≤ r*k then ∀ i ∈ I, x i ≤ k else ∀ i ∈ I, ∀ j ∈ I, x i ≤ x j+1)) ∧
    (3 ≤ r → ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
     let y := Function.update x i (x i+x j)
     R (I.erase j) y ≤ R I x ∧ (R (I.erase j) y=R I x ↔ x i+x j ≤ k))) := by
  classical
  intro k n hk hn
  dsimp only
  intro I x hx
  change Good n I x at hx
  change 0 < den k n I x ∧ raw k n I x = R k n I x ∧
    (IsLeast {z : ℝ | ∃ y, Good n I y ∧ raw k n I y = z} (raw k n I x) ↔
      leastCond k n I x) ∧
    (IsGreatest {z : ℝ | ∃ y, Good n I y ∧ raw k n I y = z} (raw k n I x) ↔
      greatestCond k n I x) ∧
    (3 ≤ I.card → ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      let y := Function.update x i (x i+x j)
      raw k n (I.erase j) y ≤ raw k n I x ∧
      (raw k n (I.erase j) y = raw k n I x ↔ x i+x j ≤ k))
  rw [rawVals hk hn I, truncEq hk hn hx]
  refine ⟨denPos hk hn hx, rfl, leastIff hk hn hx, greatestIff hk hn hx, ?_⟩
  intro hc i hi j hj hne
  obtain ⟨hy,hm⟩ := merge hk hn hx hc hi hj hne
  change raw k n (I.erase j) (Function.update x i (x i+x j)) ≤ R k n I x ∧
    (raw k n (I.erase j) (Function.update x i (x i+x j)) = R k n I x ↔ x i+x j ≤ k)
  rw [truncEq hk hn hy]
  exact hm
