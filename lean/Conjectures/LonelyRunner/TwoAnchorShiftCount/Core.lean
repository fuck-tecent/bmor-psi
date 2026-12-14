import Mathlib

namespace Conjectures.LonelyRunner.TwoAnchorShiftCountAux

abbrev F := ZMod 401

instance : Fact (Nat.Prime 401) := ⟨by norm_num⟩

def arc (a s : F) : Finset F :=
  Finset.univ.filter (fun x : F => (a * (x - s)).val < 41)

def lo (f : F → ℕ) : ℕ :=
  (Finset.univ : Finset F).inf' ⟨0, Finset.mem_univ 0⟩ f

lemma lo_le (f : F → ℕ) (x : F) : lo f ≤ f x :=
  Finset.inf'_le f (Finset.mem_univ x)

lemma le_lo {f : F → ℕ} {n : ℕ} (h : ∀ x : F, n ≤ f x) : n ≤ lo f :=
  Finset.le_inf' _ _ fun x _ => h x

lemma lt_lo {f : F → ℕ} {n : ℕ} (h : ∀ x : F, n < f x) : n < lo f :=
  (Finset.lt_inf'_iff _).mpr fun x _ => h x

def q (a : F) : ℕ :=
  lo (fun h => ((arc 1 0) ∩ (arc a h)).card)

def Q (a : F) : ℕ :=
  lo (fun s => ((arc 1 0) ∩ (arc 2 s)).card +
    9 * lo (fun h => (((arc 1 0) ∪ (arc 2 s)) ∩ (arc a h)).card))

noncomputable def ρ (y : ℝ) : ℝ :=
  min (Int.fract y) (1 - Int.fract y)

def block (c L : ℕ) : Finset F :=
  (Finset.range L).image (fun i => ((c + i : ℕ) : F))

lemma zmod_401_zero : ((401 : ℕ) : F) = 0 := by decide

lemma zmod_two_mul_201 : (2 : F) * (201 : F) = 1 := by decide

lemma zmod_two_ne_zero : (2 : F) ≠ 0 := by decide

lemma zmod_sub_val (x s : ℕ) (hx : x < 401) (hs : s < 401) :
    (((x : F) - (s : F)).val) = (x + 401 - s) % 401 := by
  have hcast : ((x : F) - (s : F)) = (((x + 401 - s : ℕ) : F)) := by
    have h1 : (x + 401 - s : ℕ) + s = x + 401 := by omega
    have h2 : (((x + 401 - s : ℕ) : F) + (s : F)) = ((x : F) + ((401 : ℕ) : F)) := by
      rw [← Nat.cast_add, h1, Nat.cast_add]
    rw [zmod_401_zero, add_zero] at h2
    exact (eq_sub_of_add_eq h2).symm
  rw [hcast, ZMod.val_natCast]

lemma zmod_mul_sub_val (t x s : ℕ) (hx : x < 401) (hs : s < 401) :
    (((t : F) * ((x : F) - (s : F))).val) = (t * (x + 401 - s)) % 401 := by
  have hcast : ((x : F) - (s : F)) = (((x + 401 - s : ℕ) : F)) := by
    have h1 : (x + 401 - s : ℕ) + s = x + 401 := by omega
    have h2 : (((x + 401 - s : ℕ) : F) + (s : F)) = ((x : F) + ((401 : ℕ) : F)) := by
      rw [← Nat.cast_add, h1, Nat.cast_add]
    rw [zmod_401_zero, add_zero] at h2
    exact (eq_sub_of_add_eq h2).symm
  rw [hcast, ← Nat.cast_mul, ZMod.val_natCast]

lemma mem_arc_iff (a s x : F) :
    x ∈ arc a s ↔ (a * (x - s)).val < 41 := by
  simp [arc]

lemma mem_arc_nat_iff (t s x : ℕ) (hs : s < 401) (hx : x < 401) :
    ((x : F) ∈ arc (t : F) (s : F)) ↔ (t * (x + 401 - s)) % 401 < 41 := by
  rw [mem_arc_iff, zmod_mul_sub_val t x s hx hs]

lemma card_arc (a s : F) (ha : a ≠ 0) : (arc a s).card = 41 := by
  have hbij : (arc a s).card = (Finset.univ.filter (fun y : F => y.val < 41)).card := by
    refine Finset.card_bij (fun x _ => a * (x - s)) ?_ ?_ ?_
    · intro x hx
      simp only [arc, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h
      exact sub_left_inj.mp (mul_left_cancel₀ ha h)
    · intro y hy
      refine ⟨a⁻¹ * y + s, ?_, ?_⟩
      · simp only [arc, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [add_sub_cancel_right, mul_inv_cancel_left₀ ha]
        exact hy
      · rw [add_sub_cancel_right, mul_inv_cancel_left₀ ha]
  rw [hbij]
  have hset : (Finset.univ.filter (fun y : F => y.val < 41)) =
      (Finset.range 41).image (fun k : ℕ => (k : F)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hy
      exact ⟨y.val, hy, ZMod.natCast_zmod_val y⟩
    · rintro ⟨k, hk, rfl⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact hk
  rw [hset, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  have h1 := congrArg ZMod.val hij
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  exact h1

lemma arc_one_zero_eq_block : arc 1 0 = block 0 41 := by
  ext x
  simp only [arc, block, Finset.mem_filter, Finset.mem_univ, true_and, sub_zero, one_mul,
    Finset.mem_image, Finset.mem_range, zero_add]
  constructor
  · intro hx
    exact ⟨x.val, hx, ZMod.natCast_zmod_val x⟩
  · rintro ⟨k, hk, rfl⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact hk

lemma arc_shift_image (a s c : F) :
    (arc a s).image (· + c) = arc a (s + c) := by
  ext x
  simp only [Finset.mem_image, mem_arc_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : y + c - (s + c) = y - s := by ring
    rw [this]; exact hy
  · intro hx
    refine ⟨x - c, ?_, sub_add_cancel x c⟩
    have : x - c - s = x - (s + c) := by ring
    rw [this]; exact hx

lemma card_shift_inter_arc (S : Finset F) (c a h : F) :
    ((S.image (· + c)) ∩ arc a h).card = (S ∩ arc a (h - c)).card := by
  have h1 : (S ∩ arc a (h - c)).image (· + c) = (S.image (· + c)) ∩ arc a h := by
    rw [Finset.image_inter _ _ (add_left_injective c), arc_shift_image, sub_add_cancel]
  rw [← h1, Finset.card_image_of_injective _ (add_left_injective c)]

lemma lo_shift_eq (S : Finset F) (c a : F) :
    lo (fun h => ((S.image (· + c)) ∩ arc a h).card) = lo (fun h => (S ∩ arc a h).card) := by
  apply le_antisymm
  · refine le_lo fun h => ?_
    calc lo (fun h' => ((S.image (· + c)) ∩ arc a h').card)
        ≤ ((S.image (· + c)) ∩ arc a (h + c)).card := lo_le _ _
      _ = (S ∩ arc a h).card := by rw [card_shift_inter_arc, add_sub_cancel_right]
  · refine le_lo fun h => ?_
    calc lo (fun h' => (S ∩ arc a h').card)
        ≤ (S ∩ arc a (h - c)).card := lo_le _ _
      _ = ((S.image (· + c)) ∩ arc a h).card := (card_shift_inter_arc S c a h).symm

lemma block_eq_shift (c L : ℕ) :
    block c L = (block 0 L).image (· + (c : F)) := by
  ext x
  simp only [block, Finset.mem_image, Finset.mem_range, zero_add]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(i : F), ⟨i, hi, rfl⟩, ?_⟩
    push_cast; ring
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    refine ⟨i, hi, ?_⟩
    push_cast; ring

lemma lo_block_eq (c L : ℕ) (a : F) :
    lo (fun h => (block c L ∩ arc a h).card) = lo (fun h => (block 0 L ∩ arc a h).card) := by
  rw [block_eq_shift, lo_shift_eq]

lemma lo_arc2_eq_q (s t : F) :
    lo (fun h => (arc 2 s ∩ arc t h).card) = q (t * (201 : F)) := by
  have h2inv : (2 : F) * (201 : F) = 1 := zmod_two_mul_201
  have h2ne : (2 : F) ≠ 0 := zmod_two_ne_zero
  have hbij : ∀ h : F, (arc 2 s ∩ arc t h).card =
      (arc 1 0 ∩ arc (t * 201) (2 * (h - s))).card := by
    intro h
    refine Finset.card_bij (fun x _ => 2 * (x - s)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_inter, mem_arc_iff, sub_zero, one_mul] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have heq : t * 201 * (2 * (x - s) - 2 * (h - s)) = t * (x - h) := by
        calc t * 201 * (2 * (x - s) - 2 * (h - s))
            = t * (2 * 201) * (x - h) := by ring
          _ = t * 1 * (x - h) := by rw [h2inv]
          _ = t * (x - h) := by ring
      rw [heq]; exact hx.2
    · intro x₁ _ x₂ _ hEq
      exact sub_left_inj.mp (mul_left_cancel₀ h2ne hEq)
    · intro y hy
      simp only [Finset.mem_inter, mem_arc_iff, sub_zero, one_mul] at hy
      refine ⟨201 * y + s, ?_, ?_⟩
      · simp only [Finset.mem_inter, mem_arc_iff]
        have h1 : 2 * (201 * y + s - s) = y := by
          calc 2 * (201 * y + s - s) = (2 * 201) * y := by ring
            _ = 1 * y := by rw [h2inv]
            _ = y := one_mul y
        refine ⟨by rw [h1]; exact hy.1, ?_⟩
        have h2 : t * (201 * y + s - h) = t * 201 * (y - 2 * (h - s)) := by
          calc t * (201 * y + s - h)
              = t * 201 * y - t * (2 * 201) * (h - s) := by rw [h2inv]; ring
            _ = t * 201 * (y - 2 * (h - s)) := by ring
        rw [h2]; exact hy.2
      · calc 2 * (201 * y + s - s) = (2 * 201) * y := by ring
          _ = 1 * y := by rw [h2inv]
          _ = y := one_mul y
  apply le_antisymm
  · refine le_lo fun h' => ?_
    calc lo (fun h => (arc 2 s ∩ arc t h).card)
        ≤ (arc 2 s ∩ arc t (201 * h' + s)).card := lo_le _ _
      _ = (arc 1 0 ∩ arc (t * 201) (2 * (201 * h' + s - s))).card := hbij _
      _ = (arc 1 0 ∩ arc (t * 201) h').card := by
        congr 3
        calc 2 * (201 * h' + s - s) = (2 * 201) * h' := by ring
          _ = 1 * h' := by rw [h2inv]
          _ = h' := one_mul h'
  · refine le_lo fun h => ?_
    rw [hbij h]
    exact lo_le _ _

lemma arc2_eq_blocks (s : ℕ) :
    arc 2 (s : F) = block s 21 ∪ block (s + 201) 20 := by
  have h2inv : (2 : F) * (201 : F) = 1 := zmod_two_mul_201
  have h2ne : (2 : F) ≠ 0 := zmod_two_ne_zero
  ext x
  simp only [mem_arc_iff, Finset.mem_union, block, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hx
    set y := 2 * (x - (s : F))
    have hy : y.val < 41 := hx
    by_cases heven : y.val % 2 = 0
    · left
      refine ⟨y.val / 2, by omega, ?_⟩
      have h2m : (2 : F) * ((y.val / 2 : ℕ) : F) = y := by
        have hmul : 2 * (y.val / 2) = y.val := by omega
        calc (2 : F) * ((y.val / 2 : ℕ) : F)
            = ((2 * (y.val / 2) : ℕ) : F) := by push_cast; ring
          _ = ((y.val : ℕ) : F) := by rw [hmul]
          _ = y := ZMod.natCast_zmod_val y
      have hxs : x - (s : F) = ((y.val / 2 : ℕ) : F) := mul_left_cancel₀ h2ne h2m.symm
      push_cast
      linear_combination -hxs
    · right
      refine ⟨y.val / 2, by omega, ?_⟩
      have h2m : (2 : F) * (((201 + y.val / 2 : ℕ) : F)) = y := by
        have hodd : 2 * (y.val / 2) + 1 = y.val := by omega
        calc (2 : F) * ((201 + y.val / 2 : ℕ) : F)
            = (2 : F) * (201 : F) + (2 : F) * ((y.val / 2 : ℕ) : F) := by push_cast; ring
          _ = 1 + ((2 * (y.val / 2) : ℕ) : F) := by rw [h2inv]; push_cast; ring
          _ = ((2 * (y.val / 2) + 1 : ℕ) : F) := by push_cast; ring
          _ = ((y.val : ℕ) : F) := by rw [hodd]
          _ = y := ZMod.natCast_zmod_val y
      have hxs : x - (s : F) = ((201 + y.val / 2 : ℕ) : F) := mul_left_cancel₀ h2ne h2m.symm
      push_cast
      have hsplit : ((201 + y.val / 2 : ℕ) : F) = (201 : F) + ((y.val / 2 : ℕ) : F) := by
        push_cast; ring
      rw [hsplit] at hxs
      linear_combination -hxs
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · have hsub : (((s + i : ℕ) : F) - (s : F)) = (i : F) := by push_cast; ring
      rw [hsub, show (2 : F) * (i : F) = ((2 * i : ℕ) : F) by push_cast; ring,
        ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hsub : (((s + 201 + i : ℕ) : F) - (s : F)) = (201 : F) + (i : F) := by push_cast; ring
      rw [hsub]
      have hmul : (2 : F) * ((201 : F) + (i : F)) = ((2 * i + 1 : ℕ) : F) := by
        calc (2 : F) * ((201 : F) + (i : F)) = (2 : F) * (201 : F) + (2 : F) * (i : F) := by ring
          _ = 1 + (2 : F) * (i : F) := by rw [h2inv]
          _ = ((2 * i + 1 : ℕ) : F) := by push_cast; ring
      rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega

lemma reflection_symm (t s : F) (ht : t ≠ 0) :
    ((arc 1 0) ∩ (arc 2 s)).card +
      9 * lo (fun h => (((arc 1 0) ∪ (arc 2 s)) ∩ (arc t h)).card) =
    ((arc 1 0) ∩ (arc 2 (20 - s))).card +
      9 * lo (fun h => (((arc 1 0) ∪ (arc 2 (20 - s))) ∩ (arc t h)).card) := by
  have h40 : ∀ z : F, (40 - z).val < 41 ↔ z.val < 41 := by
    intro z
    have hz : z.val < 401 := z.val_lt
    by_cases hlt : z.val < 41
    · have heq : (40 : F) - z = (((40 - z.val : ℕ) : F)) := by
        have h1 : (40 - z.val : ℕ) + z.val = 40 := by omega
        have h2 : (((40 - z.val : ℕ) : F) + ((z.val : ℕ) : F)) = (40 : F) := by
          rw [← Nat.cast_add, h1]; norm_num
        rw [ZMod.natCast_zmod_val] at h2
        exact (eq_sub_of_add_eq h2).symm
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
    · have heq : (40 : F) - z = (((441 - z.val : ℕ) : F)) := by
        have h1 : (441 - z.val : ℕ) + z.val = 40 + 401 := by omega
        have h2 : (((441 - z.val : ℕ) : F) + ((z.val : ℕ) : F)) = ((40 : F) + ((401 : ℕ) : F)) := by
          rw [← Nat.cast_add, h1, Nat.cast_add]; norm_num
        rw [ZMod.natCast_zmod_val, zmod_401_zero, add_zero] at h2
        exact (eq_sub_of_add_eq h2).symm
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
  have h1 : ∀ x : F, (40 - x) ∈ arc 1 0 ↔ x ∈ arc 1 0 := by
    intro x
    simp only [mem_arc_iff, sub_zero, one_mul]
    exact h40 x
  have h2 : ∀ x : F, (40 - x) ∈ arc 2 (20 - s) ↔ x ∈ arc 2 s := by
    intro x
    simp only [mem_arc_iff]
    have : (2 : F) * (40 - x - (20 - s)) = 40 - (2 * (x - s)) := by ring
    rw [this]; exact h40 _
  have h3 : ∀ (h x : F), (40 - x) ∈ arc t (40 - 40 * t⁻¹ - h) ↔ x ∈ arc t h := by
    intro h x
    simp only [mem_arc_iff]
    have : t * (40 - x - (40 - 40 * t⁻¹ - h)) = 40 - t * (x - h) := by
      calc t * (40 - x - (40 - 40 * t⁻¹ - h))
          = 40 * (t * t⁻¹) - t * (x - h) := by ring
        _ = 40 * 1 - t * (x - h) := by rw [mul_inv_cancel₀ ht]
        _ = 40 - t * (x - h) := by ring
    rw [this]; exact h40 _
  have h_inter : ((arc 1 0) ∩ (arc 2 s)).card = ((arc 1 0) ∩ (arc 2 (20 - s))).card := by
    refine Finset.card_bij (fun x _ => 40 - x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_inter] at hx ⊢
      exact ⟨(h1 x).mpr hx.1, (h2 x).mpr hx.2⟩
    · intro x₁ _ x₂ _ hEq
      linear_combination -hEq
    · intro y hy
      refine ⟨40 - y, ?_, by ring⟩
      simp only [Finset.mem_inter] at hy ⊢
      exact ⟨(h1 (40 - y)).mp (by simpa [sub_sub_cancel] using hy.1),
             (h2 (40 - y)).mp (by simpa [sub_sub_cancel] using hy.2)⟩
  have h_uinter : ∀ h : F,
      (((arc 1 0) ∪ (arc 2 s)) ∩ (arc t h)).card =
      (((arc 1 0) ∪ (arc 2 (20 - s))) ∩ (arc t (40 - 40 * t⁻¹ - h))).card := by
    intro h
    refine Finset.card_bij (fun x _ => 40 - x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢
      exact ⟨hx.1.imp (h1 x).mpr (h2 x).mpr, (h3 h x).mpr hx.2⟩
    · intro x₁ _ x₂ _ hEq
      linear_combination -hEq
    · intro y hy
      refine ⟨40 - y, ?_, by ring⟩
      simp only [Finset.mem_inter, Finset.mem_union] at hy ⊢
      refine ⟨hy.1.imp ?_ ?_, ?_⟩
      · intro hy1; exact (h1 (40 - y)).mp (by simpa [sub_sub_cancel] using hy1)
      · intro hy2; exact (h2 (40 - y)).mp (by simpa [sub_sub_cancel] using hy2)
      · exact (h3 h (40 - y)).mp (by simpa [sub_sub_cancel] using hy.2)
  have h_lo : lo (fun h => (((arc 1 0) ∪ (arc 2 s)) ∩ (arc t h)).card) =
      lo (fun h => (((arc 1 0) ∪ (arc 2 (20 - s))) ∩ (arc t h)).card) := by
    apply le_antisymm
    · refine le_lo fun h => ?_
      have := lo_le (fun h' => (((arc 1 0) ∪ (arc 2 s)) ∩ (arc t h')).card) (40 - 40 * t⁻¹ - h)
      rw [h_uinter] at this
      have hinv : 40 - 40 * t⁻¹ - (40 - 40 * t⁻¹ - h) = h := by ring
      rwa [hinv] at this
    · refine le_lo fun h => ?_
      rw [h_uinter h]
      exact lo_le _ _
  rw [h_inter, h_lo]

/-! ### Cyclic Gap Certificate Soundness -/

def strictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictInc (b :: rest)

def zipLe41 : List ℕ → List ℕ → Bool
  | a :: as, b :: bs => decide (b ≤ a + 41) && zipLe41 as bs
  | [], [] => true
  | _, _ => false

lemma strictInc_getElem {ys : List ℕ} (h : strictInc ys = true) :
    ∀ i j (hi : i < ys.length) (hj : j < ys.length), i < j → ys[i] < ys[j] := by
  induction ys with
  | nil => intro i _ hi; simp at hi
  | cons a rest ih =>
    cases rest with
    | nil => intro i j hi hj hij; simp at hi hj; omega
    | cons b tail =>
      simp only [strictInc, Bool.and_eq_true, decide_eq_true_eq] at h
      intro i j hi hj hij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => exact h.1
          | succ j'' =>
            have hj'' : j'' + 1 < (b :: tail).length := by
              simp only [List.length_cons] at hj ⊢; omega
            have hstep := ih h.2 0 (j'' + 1) (by simp) hj'' (by omega)
            exact lt_trans h.1 hstep
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          have hi' : i' < (b :: tail).length := by simp only [List.length_cons] at hi ⊢; omega
          have hj' : j' < (b :: tail).length := by simp only [List.length_cons] at hj ⊢; omega
          exact ih h.2 i' j' hi' hj' (by omega)

lemma zipLe41_getElem {as bs : List ℕ} (h : zipLe41 as bs = true) :
    as.length = bs.length ∧ ∀ i (hi : i < as.length) (hi' : i < bs.length), bs[i] ≤ as[i] + 41 := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => exact ⟨rfl, fun i hi => by simp at hi⟩
    | cons _ _ => simp [zipLe41] at h
  | cons a rest ih =>
    cases bs with
    | nil => simp [zipLe41] at h
    | cons b rest' =>
      simp only [zipLe41, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hlen, hget⟩ := ih h.2
      refine ⟨by simp [hlen], fun i hi hi' => ?_⟩
      cases i with
      | zero => exact h.1
      | succ i' => exact hget i' (by simp at hi; omega) (by simp at hi'; omega)

lemma cyclic_gap_sound {t k : ℕ} {xs : List ℕ} {U : Finset F}
    (hk : 0 < k)
    (hlen : k < xs.length)
    (hmem : ∀ x ∈ xs, x < 401 ∧ (x : F) ∈ U)
    (hinc : strictInc (xs.map (fun x => (t * x) % 401)) = true)
    (hgap : zipLe41 (xs.map (fun x => (t * x) % 401))
      ((xs.map (fun x => (t * x) % 401)).drop k ++
        ((xs.map (fun x => (t * x) % 401)).take k).map (· + 401)) = true) :
    ∀ h : F, k ≤ (U ∩ arc (t : F) h).card := by
  set ys := xs.map (fun x => (t * x) % 401)
  have hys_len : ys.length = xs.length := List.length_map ..
  set m := ys.length
  have hm_pos : 0 < m := by omega
  have hys_lt : ∀ i (hi : i < m), ys[i] < 401 := by
    intro i hi
    simp only [ys, List.getElem_map]
    exact Nat.mod_lt _ (by omega)
  have hys_inc : ∀ i j (hi : i < m) (hj : j < m), i < j → ys[i] < ys[j] :=
    strictInc_getElem hinc
  have hys_gap : ∀ i (hi : i < m),
      (if h1 : i + k < m then ys[i + k] else ys[i + k - m] + 401) ≤ ys[i] + 41 := by
    have ⟨_, hget⟩ := zipLe41_getElem hgap
    intro i hi
    have hi' : i < (ys.drop k ++ (ys.take k).map (· + 401)).length := by
      simp [List.length_drop, List.length_take]; omega
    have hgi := hget i hi hi'
    by_cases h1 : i + k < m
    · simp only [dite_eq_left, h1]
      have hdrop : i < (ys.drop k).length := by simp [List.length_drop]; omega
      rw [List.getElem_append_left hdrop, List.getElem_drop] at hgi
      have hidx : k + i = i + k := Nat.add_comm k i
      simpa [hidx] using hgi
    · simp only [h1, ↓reduceDIte]
      have hdrop : ¬ i < (ys.drop k).length := by simp [List.length_drop]; omega
      rw [List.getElem_append_right (Nat.le_of_not_lt hdrop), List.getElem_map, List.getElem_take] at hgi
      have hidx : i - (ys.drop k).length = i + k - m := by
        simp only [List.length_drop]; omega
      have heq_el : ys[i - (ys.drop k).length]'(by simp [List.length_drop]; omega) =
          ys[i + k - m]'(by omega) := by congr 1
      rw [heq_el] at hgi
      exact hgi
  let Y : ℕ → ℕ := fun n => ys[n % m]'(Nat.mod_lt n hm_pos) + 401 * (n / m)
  have hY_mono : StrictMono Y := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    dsimp only [Y]
    have hdm : m * (n / m) + n % m = n := Nat.div_add_mod n m
    by_cases hmod : n % m + 1 < m
    · have hm1 : (n + 1) % m = n % m + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hmod]
      have hd1 : (n + 1) / m = n / m := by
        have hlt : n + 1 < (n / m + 1) * m := by nlinarith
        have hge : (n / m) * m ≤ n + 1 := by rw [Nat.mul_comm]; omega
        exact Nat.div_eq_of_lt_le hge hlt
      have hel : ys[(n + 1) % m]'(Nat.mod_lt _ hm_pos) = ys[n % m + 1]'hmod := by congr 1
      rw [hel, hd1]
      have := hys_inc (n % m) (n % m + 1) (Nat.mod_lt n hm_pos) hmod (by omega)
      omega
    · have hmod_eq : n % m = m - 1 := by have := Nat.mod_lt n hm_pos; omega
      have hn1 : n + 1 = m * (n / m + 1) := by
        calc n + 1 = m * (n / m) + n % m + 1 := by rw [hdm]
          _ = m * (n / m) + (m - 1) + 1 := by rw [hmod_eq]
          _ = m * (n / m) + m := by omega
          _ = m * (n / m + 1) := by ring
      have hm1 : (n + 1) % m = 0 := by rw [hn1, Nat.mul_mod_right]
      have hd1 : (n + 1) / m = n / m + 1 := by rw [hn1, Nat.mul_div_cancel_left _ hm_pos]
      have hel : ys[(n + 1) % m]'(Nat.mod_lt _ hm_pos) = ys[0]'hm_pos := by congr 1
      rw [hel, hd1]
      have := hys_lt (n % m) (Nat.mod_lt n hm_pos)
      omega
  have hY_gap : ∀ n : ℕ, Y (n + k) ≤ Y n + 41 := by
    intro n
    dsimp only [Y]
    set i := n % m with hi_def
    have hi : i < m := Nat.mod_lt n hm_pos
    have hgi := hys_gap i hi
    have hdm : m * (n / m) + i = n := Nat.div_add_mod n m
    by_cases h1 : i + k < m
    · simp only [h1, ↓reduceDIte] at hgi
      have hnk : n + k = m * (n / m) + (i + k) := by omega
      have hmod' : (n + k) % m = i + k := by
        rw [hnk, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
      have hdiv' : (n + k) / m = n / m := by
        rw [hnk, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt h1, add_zero]
      have hel : ys[(n + k) % m]'(Nat.mod_lt _ hm_pos) = ys[i + k]'h1 := by congr 1
      have hgi' : ys[i + k]'h1 ≤ ys[n % m]'(Nat.mod_lt n hm_pos) + 41 := hgi
      rw [hel, hdiv']; linarith
    · simp only [h1, ↓reduceDIte] at hgi
      have hsub_lt : i + k - m < m := by omega
      have hnk : n + k = m * (n / m + 1) + (i + k - m) := by
        calc n + k = m * (n / m) + i + k := by rw [hdm]
          _ = m * (n / m) + m + (i + k - m) := by omega
          _ = m * (n / m + 1) + (i + k - m) := by ring
      have hmod' : (n + k) % m = i + k - m := by
        rw [hnk, Nat.mul_add_mod, Nat.mod_eq_of_lt hsub_lt]
      have hdiv' : (n + k) / m = n / m + 1 := by
        rw [hnk, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hsub_lt, add_zero]
      have hel : ys[(n + k) % m]'(Nat.mod_lt _ hm_pos) = ys[i + k - m]'hsub_lt := by congr 1
      have hgi' : ys[i + k - m]'hsub_lt + 401 ≤ ys[n % m]'(Nat.mod_lt n hm_pos) + 41 := hgi
      rw [hel, hdiv']; linarith
  intro h
  set r := ((t : F) * h).val
  have hr : r < 401 := ((t : F) * h).val_lt
  have h0 : Y 0 < r + 401 := by
    dsimp only [Y]
    have := hys_lt 0 hm_pos
    simp only [Nat.zero_mod, Nat.zero_div, mul_zero, add_zero]
    omega
  have hub : ∃ N, ∀ n, Y n < r + 401 → n ≤ N := by
    refine ⟨m * 2, fun n hn => ?_⟩
    have : 401 * (n / m) ≤ Y n := Nat.le_add_left _ _
    have hdiv : n / m ≤ 1 := by omega
    have := Nat.div_add_mod n m
    have := Nat.mod_lt n hm_pos
    nlinarith
  have hfin : {n : ℕ | Y n < r + 401}.Finite := by
    obtain ⟨N, hN⟩ := hub
    exact Set.Finite.subset (Set.finite_le_nat N) hN
  have hne : {n : ℕ | Y n < r + 401}.Nonempty := ⟨0, h0⟩
  set n₀ := hfin.toFinset.max' (by simpa using hne)
  have hn₀_mem : Y n₀ < r + 401 := by
    have := Finset.max'_mem hfin.toFinset (by simpa using hne)
    simpa using this
  have hn₁_ge : r + 401 ≤ Y (n₀ + 1) := by
    by_contra hlt
    push Not at hlt
    have hmem' : n₀ + 1 ∈ hfin.toFinset := by simpa using hlt
    have hle := Finset.le_max' hfin.toFinset (n₀ + 1) hmem'
    omega
  have hcard : (Finset.Icc 1 k).card ≤ (U ∩ arc (t : F) h).card := by
    refine Finset.card_le_card_of_injOn
      (fun j => ((xs[(n₀ + j) % m]'(by rw [← hys_len]; exact Nat.mod_lt _ hm_pos)) : F)) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      set idx := (n₀ + j) % m
      have hidx : idx < xs.length := by rw [← hys_len]; exact Nat.mod_lt _ hm_pos
      have hx_mem := hmem (xs[idx]'hidx) (List.getElem_mem hidx)
      simp only [Finset.mem_coe, Finset.mem_inter, mem_arc_iff]
      refine ⟨hx_mem.2, ?_⟩
      have hY_lo : r + 401 ≤ Y (n₀ + j) :=
        le_trans hn₁_ge (hY_mono.monotone (by omega))
      have hY_hi : Y (n₀ + j) ≤ r + 401 + 40 := by
        have h1 : Y (n₀ + j) ≤ Y (n₀ + k) := hY_mono.monotone (by omega)
        have h2 : Y (n₀ + k) ≤ Y n₀ + 41 := hY_gap n₀
        omega
      have hcast_eq : (t : F) * ((xs[idx]'hidx : F) - h) = ((Y (n₀ + j) - (r + 401) : ℕ) : F) := by
        have hdiff : ((Y (n₀ + j) - (r + 401) : ℕ) : F) + ((r + 401 : ℕ) : F) = ((Y (n₀ + j) : ℕ) : F) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hY_lo]
        have hr_cast : ((r + 401 : ℕ) : F) = (t : F) * h := by
          rw [Nat.cast_add, zmod_401_zero, add_zero, ZMod.natCast_zmod_val]
        have hY_cast : ((Y (n₀ + j) : ℕ) : F) = (t : F) * (xs[idx]'hidx : F) := by
          dsimp only [Y]
          rw [Nat.cast_add, Nat.cast_mul, zmod_401_zero, zero_mul, add_zero]
          have hys_idx : ys[idx]'(Nat.mod_lt _ hm_pos) = (t * xs[idx]'hidx) % 401 := by
            simp only [ys, List.getElem_map]
          rw [hys_idx, ZMod.natCast_mod, Nat.cast_mul]
        rw [hr_cast, hY_cast] at hdiff
        have hgoal := eq_sub_of_add_eq hdiff
        rw [← mul_sub] at hgoal
        exact hgoal.symm
      rw [hcast_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      omega
    · intro j₁ hj₁ j₂ hj₂ hEq
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
      dsimp only at hEq
      set i₁ := (n₀ + j₁) % m
      set i₂ := (n₀ + j₂) % m
      have hi₁ : i₁ < m := Nat.mod_lt _ hm_pos
      have hi₂ : i₂ < m := Nat.mod_lt _ hm_pos
      have hmul : ((t : F) * (xs[i₁]'(by rw [← hys_len]; exact hi₁) : F)).val =
                  ((t : F) * (xs[i₂]'(by rw [← hys_len]; exact hi₂) : F)).val := by
        rw [hEq]
      rw [← Nat.cast_mul, ZMod.val_natCast, ← Nat.cast_mul, ZMod.val_natCast] at hmul
      have hy_eq : ys[i₁]'hi₁ = ys[i₂]'hi₂ := by simpa [ys] using hmul
      have hi_eq : i₁ = i₂ := by
        rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
        · exact absurd hy_eq (ne_of_lt (hys_inc i₁ i₂ hi₁ hi₂ hlt))
        · exact heq
        · exact absurd hy_eq (ne_of_gt (hys_inc i₂ i₁ hi₂ hi₁ hgt))
      have hdvd : (m : ℤ) ∣ ((n₀ + j₁ : ℕ) : ℤ) - ((n₀ + j₂ : ℕ) : ℤ) := by
        rw [← Int.modEq_iff_dvd]
        exact_mod_cast (show (n₀ + j₁) % m = (n₀ + j₂) % m from hi_eq).symm
      have hdvd2 : (m : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) := by
        convert hdvd using 1; push_cast; ring
      rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
      · have hdvd3 : (m : ℤ) ∣ ((j₂ : ℤ) - (j₁ : ℤ)) := by
          obtain ⟨q', hq'⟩ := hdvd2; exact ⟨-q', by linarith⟩
        have hle := Int.le_of_dvd (by omega) hdvd3
        omega
      · exact heq
      · have hle := Int.le_of_dvd (by omega) hdvd2
        omega
  simpa using hcard

/-! ### Boolean Checkers and Certificate Soundness -/

def inArc2Nat (s x : ℕ) : Bool :=
  decide ((2 * (x + 401 - s)) % 401 < 41)

def inUnionNat (s x : ℕ) : Bool :=
  decide (x < 41) || inArc2Nat s x

def checkGap (t k : ℕ) (xs : List ℕ) (mem : ℕ → Bool) : Bool :=
  if k == 0 then true
  else
    decide (k < xs.length) &&
    xs.all (fun x => decide (x < 401) && mem x) &&
    let ys := xs.map (fun x => (t * x) % 401)
    strictInc ys && zipLe41 ys (ys.drop k ++ (ys.take k).map (· + 401))

def checkGapBlock (t L k : ℕ) (xs : List ℕ) : Bool :=
  checkGap t k xs (fun x => decide (x < L))

def checkGapUnion (t s k : ℕ) (xs : List ℕ) : Bool :=
  checkGap t k xs (inUnionNat s)

lemma checkGapBlock_sound {t L k : ℕ} {xs : List ℕ}
    (h : checkGapBlock t L k xs = true) :
    k ≤ lo (fun h' => (block 0 L ∩ arc (t : F) h').card) := by
  by_cases hk : k = 0
  · subst hk; exact Nat.zero_le _
  · simp only [checkGapBlock, checkGap, beq_iff_eq, hk, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hlen, hmem⟩, ⟨hinc, hgap⟩⟩ := h
    refine le_lo fun h' => ?_
    refine cyclic_gap_sound (Nat.pos_of_ne_zero hk) hlen (fun x hx => ?_) hinc hgap h'
    obtain ⟨hx401, hxL⟩ := hmem x hx
    refine ⟨hx401, ?_⟩
    simp only [block, Finset.mem_image, Finset.mem_range, zero_add]
    exact ⟨x, hxL, rfl⟩

lemma checkGapUnion_sound {t s k : ℕ} {xs : List ℕ}
    (hs : s < 401) (h : checkGapUnion t s k xs = true) :
    k ≤ lo (fun h' => (((arc 1 0) ∪ (arc 2 (s : F))) ∩ arc (t : F) h').card) := by
  by_cases hk : k = 0
  · subst hk; exact Nat.zero_le _
  · simp only [checkGapUnion, checkGap, beq_iff_eq, hk, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hlen, hmem⟩, ⟨hinc, hgap⟩⟩ := h
    refine le_lo fun h' => ?_
    refine cyclic_gap_sound (Nat.pos_of_ne_zero hk) hlen (fun x hx => ?_) hinc hgap h'
    obtain ⟨hx401, hxU⟩ := hmem x hx
    refine ⟨hx401, ?_⟩
    simp only [inUnionNat, inArc2Nat, Bool.or_eq_true, decide_eq_true_eq] at hxU
    simp only [Finset.mem_union]
    rcases hxU with h1 | h2
    · left
      rw [arc_one_zero_eq_block]
      simp only [block, Finset.mem_image, Finset.mem_range, zero_add]
      exact ⟨x, h1, rfl⟩
    · right
      exact (mem_arc_nat_iff 2 s x hs hx401).mpr h2

lemma lo_mono_subset {S U : Finset F} (hSU : S ⊆ U) (t : F) :
    lo (fun h => (S ∩ arc t h).card) ≤ lo (fun h => (U ∩ arc t h).card) := by
  refine le_lo fun h => ?_
  calc lo (fun h' => (S ∩ arc t h').card)
      ≤ (S ∩ arc t h).card := lo_le _ h
    _ ≤ (U ∩ arc t h).card := Finset.card_le_card (Finset.inter_subset_inter_right hSU)

lemma lo_add_disjoint {A B U : Finset F} (hdisj : Disjoint A B) (hsub : A ∪ B ⊆ U) (t : F) :
    lo (fun h => (A ∩ arc t h).card) + lo (fun h => (B ∩ arc t h).card) ≤
      lo (fun h => (U ∩ arc t h).card) := by
  refine le_lo fun h => ?_
  have h1 : lo (fun h' => (A ∩ arc t h').card) ≤ (A ∩ arc t h).card := lo_le _ h
  have h2 : lo (fun h' => (B ∩ arc t h').card) ≤ (B ∩ arc t h).card := lo_le _ h
  have hdisj' : Disjoint (A ∩ arc t h) (B ∩ arc t h) :=
    hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
  have hunion : (A ∩ arc t h) ∪ (B ∩ arc t h) ⊆ U ∩ arc t h := by
    rw [← Finset.union_inter_distrib_right]
    exact Finset.inter_subset_inter_right hsub
  have hcard : (A ∩ arc t h).card + (B ∩ arc t h).card ≤ (U ∩ arc t h).card := by
    rw [← Finset.card_union_of_disjoint hdisj']
    exact Finset.card_le_card hunion
  omega

lemma block_subset_of_le {c L₁ L₂ : ℕ} (h : L₁ ≤ L₂) : block c L₁ ⊆ block c L₂ :=
  Finset.image_subset_image (Finset.range_mono h)

lemma block_disjoint_nat {c₁ L₁ c₂ L₂ : ℕ}
    (h1 : c₁ + L₁ ≤ c₂) (h2 : c₂ + L₂ ≤ c₁ + 401) :
    Disjoint (block c₁ L₁) (block c₂ L₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [block, Finset.mem_image, Finset.mem_range] at hx1 hx2
  obtain ⟨i, hi, rfl⟩ := hx1
  obtain ⟨j, hj, hEq⟩ := hx2
  have hval := congrArg ZMod.val hEq
  rw [ZMod.val_natCast, ZMod.val_natCast] at hval
  have hmod : (c₁ + i) % 401 = (c₂ + j) % 401 := hval.symm
  have hdvd : (401 : ℤ) ∣ ((c₂ + j : ℕ) : ℤ) - ((c₁ + i : ℕ) : ℤ) := by
    rw [← Int.modEq_iff_dvd]
    exact_mod_cast hmod
  have hpos : 0 < ((c₂ + j : ℕ) : ℤ) - ((c₁ + i : ℕ) : ℤ) := by omega
  have hlt : ((c₂ + j : ℕ) : ℤ) - ((c₁ + i : ℕ) : ℤ) < 401 := by omega
  have hge := Int.le_of_dvd hpos hdvd
  omega

lemma card_inter_block_zero_41_block (c L : ℕ)
    (a b : ℕ) (hiff : ∀ x : ℕ, x < 401 → ((x < 41 ∧ ((x : F) ∈ block c L)) ↔ a ≤ x ∧ x < b))
    (hb : b ≤ 401) :
    (block 0 41 ∩ block c L).card = b - a := by
  have heq : block 0 41 ∩ block c L = (Finset.Ico a b).image (fun k : ℕ => (k : F)) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_Ico]
    have hx401 : x.val < 401 := x.val_lt
    have hx_block0 : x ∈ block 0 41 ↔ x.val < 41 := by
      rw [← arc_one_zero_eq_block, mem_arc_iff, sub_zero, one_mul]
    rw [hx_block0]
    have hx_cast : ((x.val : ℕ) : F) = x := ZMod.natCast_zmod_val x
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (hiff x.val hx401).mp ⟨h1, by rwa [hx_cast]⟩
      exact ⟨x.val, h3, hx_cast⟩
    · rintro ⟨k, hk, rfl⟩
      have hk401 : k < 401 := by omega
      have hval : ((k : F)).val = k := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk401]
      rw [hval]
      exact (hiff k hk401).mpr hk
  rw [heq, Finset.card_image_of_injOn, Nat.card_Ico]
  intro i hi j hj hij
  simp only [Finset.mem_coe, Finset.mem_Ico] at hi hj
  have h1 := congrArg ZMod.val hij
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  exact h1

lemma mem_block_nat (c L x : ℕ) (hL : L ≤ 401) (hx : x < 401) :
    ((x : F) ∈ block c L) ↔ (x + 401 - c % 401) % 401 < L := by
  simp only [block, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, hEq⟩
    have hi401 : i < 401 := by omega
    have hsub : ((x : F) - ((c % 401 : ℕ) : F)) = (i : F) := by
      have hc : ((c : ℕ) : F) = ((c % 401 : ℕ) : F) := by rw [ZMod.natCast_mod]
      rw [← hEq, Nat.cast_add, hc]; ring
    have hval := congrArg ZMod.val hsub
    rw [zmod_sub_val x (c % 401) hx (Nat.mod_lt c (by omega)),
      ZMod.val_natCast, Nat.mod_eq_of_lt hi401] at hval
    rw [hval]; exact hi
  · intro hlt
    refine ⟨(x + 401 - c % 401) % 401, hlt, ?_⟩
    have h1 : (((x : F) - ((c % 401 : ℕ) : F)).val) = (x + 401 - c % 401) % 401 :=
      zmod_sub_val x (c % 401) hx (Nat.mod_lt c (by omega))
    have hc : ((c : ℕ) : F) = ((c % 401 : ℕ) : F) := by rw [ZMod.natCast_mod]
    rw [Nat.cast_add, hc, ← h1, ZMod.natCast_zmod_val, add_sub_cancel]

lemma card_inter_1_2_rep (s : ℕ) (hs1 : 10 ≤ s) (hs2 : s ≤ 210) :
    ((arc 1 0) ∩ (arc 2 (s : F))).card =
      if s ≤ 20 then 21 else if s ≤ 40 then 41 - s else if s ≤ 180 then 0
      else if s ≤ 200 then s - 180 else 20 := by
  rw [arc_one_zero_eq_block, arc2_eq_blocks, Finset.inter_union_distrib_left]
  have hdisj_b : Disjoint (block s 21) (block (s + 201) 20) :=
    block_disjoint_nat (by omega) (by omega)
  rw [Finset.card_union_of_disjoint (hdisj_b.mono Finset.inter_subset_right Finset.inter_subset_right)]
  have hB1 : ∀ x : ℕ, x < 401 → ((x < 41 ∧ ((x : F) ∈ block s 21)) ↔
      (if s ≤ 40 then s ≤ x ∧ x < min 41 (s + 21) else False)) := by
    intro x hx
    rw [mem_block_nat s 21 x (by omega) hx, show s % 401 = s by omega]
    split_ifs <;> constructor <;> intro h <;> first | exact False.elim h | omega
  have hB2 : ∀ x : ℕ, x < 401 → ((x < 41 ∧ ((x : F) ∈ block (s + 201) 20)) ↔
      (if 181 ≤ s then (if s ≤ 200 then 0 ≤ x ∧ x < s - 180 else s - 200 ≤ x ∧ x < s - 180) else False)) := by
    intro x hx
    rw [mem_block_nat (s + 201) 20 x (by omega) hx]
    by_cases h200 : s + 201 < 401
    · rw [show (s + 201) % 401 = s + 201 by omega]
      split_ifs <;> constructor <;> intro h <;> first | exact False.elim h | omega
    · rw [show (s + 201) % 401 = s - 200 by omega]
      split_ifs <;> constructor <;> intro h <;> first | exact False.elim h | omega
  split_ifs with h20 h40 h180 h200
  · have c1 : (block 0 41 ∩ block s 21).card = 21 := by
      have := card_inter_block_zero_41_block s 21 s (s + 21)
        (fun x hx => by simp [hB1 x hx, show s ≤ 40 by omega, show min 41 (s + 21) = s + 21 by omega])
        (by omega)
      omega
    have c2 : (block 0 41 ∩ block (s + 201) 20).card = 0 := by
      have := card_inter_block_zero_41_block (s + 201) 20 0 0
        (fun x hx => by simp [hB2 x hx, show ¬ (181 ≤ s) by omega])
        (by omega)
      omega
    omega
  · have c1 : (block 0 41 ∩ block s 21).card = 41 - s :=
      card_inter_block_zero_41_block s 21 s 41
        (fun x hx => by simp [hB1 x hx, h40, show min 41 (s + 21) = 41 by omega])
        (by omega)
    have c2 : (block 0 41 ∩ block (s + 201) 20).card = 0 := by
      have := card_inter_block_zero_41_block (s + 201) 20 0 0
        (fun x hx => by simp [hB2 x hx, show ¬ (181 ≤ s) by omega])
        (by omega)
      omega
    omega
  · have c1 : (block 0 41 ∩ block s 21).card = 0 := by
      have := card_inter_block_zero_41_block s 21 0 0
        (fun x hx => by simp [hB1 x hx, h40])
        (by omega)
      omega
    have c2 : (block 0 41 ∩ block (s + 201) 20).card = 0 := by
      have := card_inter_block_zero_41_block (s + 201) 20 0 0
        (fun x hx => by simp [hB2 x hx, show ¬ (181 ≤ s) by omega])
        (by omega)
      omega
    omega
  · have c1 : (block 0 41 ∩ block s 21).card = 0 := by
      have := card_inter_block_zero_41_block s 21 0 0
        (fun x hx => by simp [hB1 x hx, h40])
        (by omega)
      omega
    have c2 : (block 0 41 ∩ block (s + 201) 20).card = s - 180 := by
      have := card_inter_block_zero_41_block (s + 201) 20 0 (s - 180)
        (fun x hx => by simp [hB2 x hx, show 181 ≤ s by omega, h200])
        (by omega)
      omega
    omega
  · have c1 : (block 0 41 ∩ block s 21).card = 0 := by
      have := card_inter_block_zero_41_block s 21 0 0
        (fun x hx => by simp [hB1 x hx, h40])
        (by omega)
      omega
    have c2 : (block 0 41 ∩ block (s + 201) 20).card = 20 := by
      have := card_inter_block_zero_41_block (s + 201) 20 (s - 200) (s - 180)
        (fun x hx => by simp [hB2 x hx, show 181 ≤ s by omega, h200])
        (by omega)
      omega
    omega

lemma block_union_21_40 (s : ℕ) (hs1 : 21 ≤ s) (hs2 : s ≤ 40) :
    block 0 (s + 21) ⊆ arc 1 0 ∪ arc 2 (s : F) := by
  rw [arc_one_zero_eq_block, arc2_eq_blocks]
  intro x hx
  simp only [block, Finset.mem_image, Finset.mem_range, zero_add] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  simp only [Finset.mem_union, block, Finset.mem_image, Finset.mem_range, zero_add]
  by_cases h41 : i < 41
  · left; exact ⟨i, h41, rfl⟩
  · right; left; exact ⟨i - s, by omega, by congr 1; omega⟩

lemma block_union_181_200 (s : ℕ) (hs1 : 181 ≤ s) (hs2 : s ≤ 200) :
    block (s + 201) (241 - s) ⊆ arc 1 0 ∪ arc 2 (s : F) := by
  rw [arc_one_zero_eq_block, arc2_eq_blocks]
  intro x hx
  simp only [block, Finset.mem_image, Finset.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  simp only [Finset.mem_union, block, Finset.mem_image, Finset.mem_range, zero_add]
  by_cases h20 : i < 20
  · right; right; exact ⟨i, h20, rfl⟩
  · left
    refine ⟨s + 201 + i - 401, by omega, ?_⟩
    have hadd : (s + 201 + i - 401) + 401 = s + 201 + i := by omega
    have hcast : (((s + 201 + i - 401 : ℕ) : F) + ((401 : ℕ) : F)) = ((s + 201 + i : ℕ) : F) := by
      rw [← Nat.cast_add, hadd]
    rw [zmod_401_zero, add_zero] at hcast
    exact hcast

/-! ### Packed QPosCert Verifier and Soundness -/

def unpackList : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, v => (v % 512) :: unpackList n (v / 512)

def checkGapBlockP (t L k n v : ℕ) : Bool :=
  checkGapBlock t L k (unpackList n v)

def checkGapUnionP (t s k n v : ℕ) : Bool :=
  checkGapUnion t s k (unpackList n v)

structure QPosCert where
  t : ℕ
  qt : ℕ
  qt2 : ℕ
  n_qt : ℕ
  v_qt : ℕ
  n_qt2 : ℕ
  v_qt2 : ℕ
  ql : List (ℕ × ℕ × ℕ × ℕ)
  hard : List (ℕ × ℕ × ℕ × ℕ)

def bOfS (s : ℕ) : ℕ :=
  if s ≤ 20 then 21 else if s ≤ 40 then 41 - s else if s ≤ 180 then 0
  else if s ≤ 200 then s - 180 else 20

def checkS (c : QPosCert) (s : ℕ) : Bool :=
  let b := bOfS s
  c.hard.any (fun p => p.1 == s && decide (50 < b + 9 * p.2.1)) ||
  (if s ≤ 20 then
    decide (50 < 21 + 9 * max c.qt c.qt2) ||
    c.ql.any (fun p => p.1 == 20 && decide (50 < 21 + 9 * (c.qt + p.2.1)))
  else if s ≤ 40 then
    decide (50 < b + 9 * max c.qt c.qt2) ||
    c.ql.any (fun p => decide (p.1 ≤ s + 21) &&
      (decide (50 < b + 9 * p.2.1) ||
        c.ql.any (fun q => q.1 == 20 && decide (50 < b + 9 * (p.2.1 + q.2.1))))) ||
    c.ql.any (fun q => q.1 == 20 && decide (50 < b + 9 * q.2.1))
  else if s ≤ 180 then
    decide (50 < 9 * (c.qt + c.qt2)) ||
    c.ql.any (fun p => p.1 == 20 &&
      c.ql.any (fun q => q.1 == 21 && decide (50 < 9 * (c.qt + p.2.1 + q.2.1))))
  else if s ≤ 200 then
    decide (50 < b + 9 * max c.qt c.qt2) ||
    c.ql.any (fun p => decide (p.1 ≤ 241 - s) &&
      (decide (50 < b + 9 * p.2.1) ||
        c.ql.any (fun q => q.1 == 21 && decide (50 < b + 9 * (p.2.1 + q.2.1))))) ||
    c.ql.any (fun q => q.1 == 21 && decide (50 < b + 9 * q.2.1))
  else
    decide (50 < 20 + 9 * max c.qt c.qt2) ||
    c.ql.any (fun p => p.1 == 21 && decide (50 < 20 + 9 * (c.qt + p.2.1))))

def checkQPosCert (c : QPosCert) : Bool :=
  decide (0 < c.t) && decide (c.t < 401) &&
  checkGapBlockP c.t 41 c.qt c.n_qt c.v_qt &&
  checkGapBlockP ((c.t * 201) % 401) 41 c.qt2 c.n_qt2 c.v_qt2 &&
  c.ql.all (fun p => checkGapBlockP c.t p.1 p.2.1 p.2.2.1 p.2.2.2) &&
  c.hard.all (fun p => decide (p.1 < 401) && checkGapUnionP c.t p.1 p.2.1 p.2.2.1 p.2.2.2) &&
  (List.range 201).all (fun i => checkS c (10 + i))

lemma Q_gt_50_of_cert (c : QPosCert) (hc : checkQPosCert c = true) :
    50 < Q (c.t : F) := by
  simp only [checkQPosCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨ht0, ht401⟩, hqt_chk⟩, hqt2_chk⟩, hql_chk⟩, hhard_chk⟩, hs_chk⟩ := hc
  have ht_ne : (c.t : F) ≠ 0 := by
    intro h0
    have := congrArg ZMod.val h0
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt ht401] at this
    omega
  have hqt : c.qt ≤ q (c.t : F) := by
    simpa only [q, arc_one_zero_eq_block] using checkGapBlock_sound hqt_chk
  have hqt2 : c.qt2 ≤ q ((c.t : F) * 201) := by
    have hcast : (((c.t * 201) % 401 : ℕ) : F) = (c.t : F) * (201 : F) := by
      rw [ZMod.natCast_mod, Nat.cast_mul]; norm_num
    have := checkGapBlock_sound hqt2_chk
    simpa only [q, arc_one_zero_eq_block, hcast] using this
  have hql : ∀ p ∈ c.ql, p.2.1 ≤ lo (fun h => (block 0 p.1 ∩ arc (c.t : F) h).card) :=
    fun p hp => checkGapBlock_sound (hql_chk p hp)
  have hhard : ∀ p ∈ c.hard,
      p.2.1 ≤ lo (fun h => (((arc 1 0) ∪ (arc 2 (p.1 : F))) ∩ arc (c.t : F) h).card) :=
    fun p hp => checkGapUnion_sound (hhard_chk p hp).1 (hhard_chk p hp).2
  have hrep : ∀ s : ℕ, 10 ≤ s → s ≤ 210 →
      50 < ((arc 1 0) ∩ (arc 2 (s : F))).card +
        9 * lo (fun h => (((arc 1 0) ∪ (arc 2 (s : F))) ∩ arc (c.t : F) h).card) := by
    intro s hs1 hs2
    have hcs : checkS c s = true := by
      have := hs_chk (s - 10) (by simp; omega)
      rwa [show 10 + (s - 10) = s by omega] at this
    have hb_eq : ((arc 1 0) ∩ (arc 2 (s : F))).card = bOfS s :=
      card_inter_1_2_rep s hs1 hs2
    rw [hb_eq]
    set U := arc 1 0 ∪ arc 2 (s : F)
    have hlo_qt : c.qt ≤ lo (fun h => (U ∩ arc (c.t : F) h).card) :=
      le_trans hqt (lo_mono_subset Finset.subset_union_left _)
    have hlo_qt2 : c.qt2 ≤ lo (fun h => (U ∩ arc (c.t : F) h).card) := by
      calc c.qt2 ≤ q ((c.t : F) * 201) := hqt2
        _ = lo (fun h => (arc 2 (s : F) ∩ arc (c.t : F) h).card) := (lo_arc2_eq_q _ _).symm
        _ ≤ lo (fun h => (U ∩ arc (c.t : F) h).card) := lo_mono_subset Finset.subset_union_right _
    unfold checkS at hcs
    rw [Bool.or_eq_true] at hcs
    rcases hcs with hhard_case | hbranch
    · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhard_case
      obtain ⟨p, hp_mem, hps, hlt⟩ := hhard_case
      have hp_lo := hhard p hp_mem
      rw [hps] at hp_lo
      change p.2.1 ≤ lo (fun h => (U ∩ arc (c.t : F) h).card) at hp_lo
      omega
    · split_ifs at hbranch with h20 h40 h180 h200
      · -- 10 ≤ s ≤ 20, b = 21
        have hb : bOfS s = 21 := by simp [bOfS, h20]
        rw [hb]
        simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hbranch
        rcases hbranch with hmax | ⟨p, hp_mem, hp1, hlt⟩
        · omega
        · have hp_lo : p.2.1 ≤ lo (fun h => (block (s + 201) 20 ∩ arc (c.t : F) h).card) := by
            rw [lo_block_eq, ← hp1]; exact hql p hp_mem
          have hdisj : Disjoint (block 0 41) (block (s + 201) 20) :=
            block_disjoint_nat (by omega) (by omega)
          have hsub : block 0 41 ∪ block (s + 201) 20 ⊆ U := by
            dsimp only [U]
            rw [← arc_one_zero_eq_block]
            exact Finset.union_subset Finset.subset_union_left
              (by rw [arc2_eq_blocks]; exact Finset.subset_union_right.trans Finset.subset_union_right)
          have hsum := lo_add_disjoint hdisj hsub (c.t : F)
          have hqt' : c.qt ≤ lo (fun h => (block 0 41 ∩ arc (c.t : F) h).card) := by
            simpa [q, arc_one_zero_eq_block] using hqt
          omega
      · -- 21 ≤ s ≤ 40
        simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hbranch
        rcases hbranch with (hmax | ⟨p, hp_mem, hpL, hinner⟩) | ⟨q', hq_mem, hq1, hlt⟩
        · omega
        · have hp_lo : p.2.1 ≤ lo (fun h => (block 0 (s + 21) ∩ arc (c.t : F) h).card) :=
            le_trans (hql p hp_mem) (lo_mono_subset (block_subset_of_le hpL) _)
          have hdisj : Disjoint (block 0 (s + 21)) (block (s + 201) 20) :=
            block_disjoint_nat (by omega) (by omega)
          have hsub : block 0 (s + 21) ∪ block (s + 201) 20 ⊆ U := by
            dsimp only [U]
            exact Finset.union_subset (block_union_21_40 s (by omega) h40)
              (by rw [arc2_eq_blocks]; exact Finset.subset_union_right.trans Finset.subset_union_right)
          rcases hinner with hlt | ⟨q', hq_mem, hq1, hlt⟩
          · have hmono : lo (fun h => (block 0 (s + 21) ∩ arc (c.t : F) h).card) ≤
                lo (fun h => (U ∩ arc (c.t : F) h).card) :=
              lo_mono_subset (block_union_21_40 s (by omega) h40) (c.t : F)
            omega
          · have hq_lo : q'.2.1 ≤ lo (fun h => (block (s + 201) 20 ∩ arc (c.t : F) h).card) := by
              rw [lo_block_eq, ← hq1]; exact hql q' hq_mem
            have hsum := lo_add_disjoint hdisj hsub (c.t : F)
            omega
        · have hq_lo : q'.2.1 ≤ lo (fun h => (block (s + 201) 20 ∩ arc (c.t : F) h).card) := by
            rw [lo_block_eq, ← hq1]; exact hql q' hq_mem
          have hsub : block (s + 201) 20 ⊆ U := by
            dsimp only [U]
            rw [arc2_eq_blocks]; exact Finset.subset_union_right.trans Finset.subset_union_right
          have := lo_mono_subset hsub (c.t : F)
          omega
      · -- 41 ≤ s ≤ 180, b = 0
        have hb : bOfS s = 0 := by simp [bOfS, h20, h40, h180]
        rw [hb, zero_add]
        have hdisj12 : Disjoint (arc 1 0) (arc 2 (s : F)) := by
          rw [arc_one_zero_eq_block, arc2_eq_blocks, Finset.disjoint_union_right]
          exact ⟨block_disjoint_nat (by omega) (by omega), block_disjoint_nat (by omega) (by omega)⟩
        have hqt_lo : c.qt ≤ lo (fun h => (arc 1 0 ∩ arc (c.t : F) h).card) := hqt
        simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hbranch
        rcases hbranch with hsum0 | ⟨p, hp_mem, hp1, q', hq_mem, hq1, hlt⟩
        · have hsum : lo (fun h => (arc 1 0 ∩ arc (c.t : F) h).card) +
              lo (fun h => (arc 2 (s : F) ∩ arc (c.t : F) h).card) ≤
              lo (fun h => (U ∩ arc (c.t : F) h).card) :=
            lo_add_disjoint hdisj12 Finset.Subset.rfl (c.t : F)
          rw [lo_arc2_eq_q] at hsum
          omega
        · have hdisj_b : Disjoint (block s 21) (block (s + 201) 20) :=
            block_disjoint_nat (by omega) (by omega)
          have hlo2 : p.2.1 + q'.2.1 ≤ lo (fun h => (arc 2 (s : F) ∩ arc (c.t : F) h).card) := by
            have h1 : q'.2.1 ≤ lo (fun h => (block s 21 ∩ arc (c.t : F) h).card) := by
              rw [lo_block_eq, ← hq1]; exact hql q' hq_mem
            have h2 : p.2.1 ≤ lo (fun h => (block (s + 201) 20 ∩ arc (c.t : F) h).card) := by
              rw [lo_block_eq, ← hp1]; exact hql p hp_mem
            have hsum2 : lo (fun h => (block s 21 ∩ arc (c.t : F) h).card) +
                lo (fun h => (block (s + 201) 20 ∩ arc (c.t : F) h).card) ≤
                lo (fun h => (arc 2 (s : F) ∩ arc (c.t : F) h).card) :=
              lo_add_disjoint hdisj_b (by rw [arc2_eq_blocks]) (c.t : F)
            omega
          have hsum : lo (fun h => (arc 1 0 ∩ arc (c.t : F) h).card) +
              lo (fun h => (arc 2 (s : F) ∩ arc (c.t : F) h).card) ≤
              lo (fun h => (U ∩ arc (c.t : F) h).card) :=
            lo_add_disjoint hdisj12 Finset.Subset.rfl (c.t : F)
          omega
      · -- 181 ≤ s ≤ 200
        simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hbranch
        rcases hbranch with (hmax | ⟨p, hp_mem, hpL, hinner⟩) | ⟨q', hq_mem, hq1, hlt⟩
        · omega
        · have hp_lo : p.2.1 ≤ lo (fun h => (block (s + 201) (241 - s) ∩ arc (c.t : F) h).card) := by
            rw [lo_block_eq]
            exact le_trans (hql p hp_mem) (lo_mono_subset (block_subset_of_le hpL) _)
          have hdisj : Disjoint (block s 21) (block (s + 201) (241 - s)) :=
            block_disjoint_nat (by omega) (by omega)
          have hsub : block s 21 ∪ block (s + 201) (241 - s) ⊆ U := by
            dsimp only [U]
            exact Finset.union_subset
              (by rw [arc2_eq_blocks]; exact Finset.subset_union_left.trans Finset.subset_union_right)
              (block_union_181_200 s (by omega) h200)
          rcases hinner with hlt | ⟨q', hq_mem, hq1, hlt⟩
          · have hmono : lo (fun h => (block (s + 201) (241 - s) ∩ arc (c.t : F) h).card) ≤
                lo (fun h => (U ∩ arc (c.t : F) h).card) :=
              lo_mono_subset (block_union_181_200 s (by omega) h200) (c.t : F)
            omega
          · have hq_lo : q'.2.1 ≤ lo (fun h => (block s 21 ∩ arc (c.t : F) h).card) := by
              rw [lo_block_eq, ← hq1]; exact hql q' hq_mem
            have hsum := lo_add_disjoint hdisj hsub (c.t : F)
            omega
        · have hq_lo : q'.2.1 ≤ lo (fun h => (block s 21 ∩ arc (c.t : F) h).card) := by
            rw [lo_block_eq, ← hq1]; exact hql q' hq_mem
          have hsub : block s 21 ⊆ U := by
            dsimp only [U]
            rw [arc2_eq_blocks]; exact Finset.subset_union_left.trans Finset.subset_union_right
          have := lo_mono_subset hsub (c.t : F)
          omega
      · -- 201 ≤ s ≤ 210, b = 20
        have hb : bOfS s = 20 := by simp [bOfS, h20, h40, h180, h200]
        rw [hb]
        simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hbranch
        rcases hbranch with hmax | ⟨p, hp_mem, hp1, hlt⟩
        · omega
        · have hp_lo : p.2.1 ≤ lo (fun h => (block s 21 ∩ arc (c.t : F) h).card) := by
            rw [lo_block_eq, ← hp1]; exact hql p hp_mem
          have hdisj : Disjoint (block 0 41) (block s 21) :=
            block_disjoint_nat (by omega) (by omega)
          have hsub : block 0 41 ∪ block s 21 ⊆ U := by
            dsimp only [U]
            rw [← arc_one_zero_eq_block]
            exact Finset.union_subset Finset.subset_union_left
              (by rw [arc2_eq_blocks]; exact Finset.subset_union_left.trans Finset.subset_union_right)
          have hsum := lo_add_disjoint hdisj hsub (c.t : F)
          have hqt' : c.qt ≤ lo (fun h => (block 0 41 ∩ arc (c.t : F) h).card) := by
            simpa [q, arc_one_zero_eq_block] using hqt
          omega
  refine lt_lo fun s => ?_
  by_cases h1 : 10 ≤ s.val ∧ s.val ≤ 210
  · have := hrep s.val h1.1 h1.2
    rwa [ZMod.natCast_zmod_val] at this
  · rw [reflection_symm (c.t : F) s ht_ne]
    set s' : F := 20 - s
    have hs'_val : 10 ≤ s'.val ∧ s'.val ≤ 210 := by
      have hsv : s.val < 401 := s.val_lt
      by_cases hlt10 : s.val < 10
      · have heq : s' = (((20 - s.val : ℕ) : F)) := by
          have h1' : (20 - s.val : ℕ) + s.val = 20 := by omega
          have h2' : (((20 - s.val : ℕ) : F) + ((s.val : ℕ) : F)) = (20 : F) := by
            rw [← Nat.cast_add, h1']; norm_num
          rw [ZMod.natCast_zmod_val] at h2'
          exact (eq_sub_of_add_eq h2').symm
        rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hgt210 : 211 ≤ s.val := by omega
        have heq : s' = (((421 - s.val : ℕ) : F)) := by
          have h1' : (421 - s.val : ℕ) + s.val = 20 + 401 := by omega
          have h2' : (((421 - s.val : ℕ) : F) + ((s.val : ℕ) : F)) = ((20 : F) + ((401 : ℕ) : F)) := by
            rw [← Nat.cast_add, h1', Nat.cast_add]; norm_num
          rw [ZMod.natCast_zmod_val, zmod_401_zero, add_zero] at h2'
          exact (eq_sub_of_add_eq h2').symm
        rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        omega
    have := hrep s'.val hs'_val.1 hs'_val.2
    rwa [ZMod.natCast_zmod_val] at this

/-! ### Negative Witnesses for q < 3 and Q ≤ 50 -/

def countInter1 (t h : ℕ) : ℕ :=
  ((List.range 41).filter (fun x => decide ((t * (x + 401 - h)) % 401 < 41))).length

lemma card_inter_1_eq (t h : ℕ) (hh : h < 401) :
    ((arc 1 0) ∩ (arc (t : F) (h : F))).card = countInter1 t h := by
  have h1 : (arc 1 0) ∩ (arc (t : F) (h : F)) =
      (((List.range 41).filter (fun x => decide ((t * (x + 401 - h)) % 401 < 41))).toFinset).image
        (fun x : ℕ => (x : F)) := by
    ext x
    simp only [Finset.mem_inter, arc_one_zero_eq_block, block, Finset.mem_image, Finset.mem_range,
      zero_add, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, h2⟩
      exact ⟨k, ⟨hk, (mem_arc_nat_iff t h k hh (by omega)).mp h2⟩, rfl⟩
    · rintro ⟨k, ⟨hk, h2⟩, rfl⟩
      exact ⟨⟨k, hk, rfl⟩, (mem_arc_nat_iff t h k hh (by omega)).mpr h2⟩
  rw [h1, Finset.card_image_of_injOn, List.toFinset_card_of_nodup]
  · rfl
  · exact (List.nodup_range).filter _
  · intro i hi j hj hij
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range] at hi hj
    have hv := congrArg ZMod.val hij
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact hv

lemma q_lt_3_of_witness (t h : ℕ) (hh : h < 401) (hlt : countInter1 t h < 3) :
    q (t : F) < 3 := by
  calc q (t : F) ≤ ((arc 1 0) ∩ (arc (t : F) (h : F))).card := lo_le _ _
    _ = countInter1 t h := card_inter_1_eq t h hh
    _ < 3 := hlt

def countUnionInter (t s h : ℕ) : ℕ :=
  countInter1 t h +
    ((List.range 41).filter (fun y =>
      let x := (s + 201 * y) % 401
      decide (41 ≤ x) && decide ((t * (x + 401 - h)) % 401 < 41))).length

def countInter12Nat (s : ℕ) : ℕ :=
  ((List.range 41).filter (fun x => inArc2Nat s x)).length

lemma card_inter_12_eq (s : ℕ) (hs : s < 401) :
    ((arc 1 0) ∩ (arc 2 (s : F))).card = countInter12Nat s := by
  have h2 : ((2 : ℕ) : F) = (2 : F) := by norm_num
  have := card_inter_1_eq 2 s hs
  rw [h2] at this
  exact this

lemma card_union_inter_eq (t s h : ℕ) (hh : h < 401) :
    (((arc 1 0) ∪ (arc 2 (s : F))) ∩ (arc (t : F) (h : F))).card = countUnionInter t s h := by
  have hdisj : Disjoint ((arc 1 0) ∩ (arc (t : F) (h : F)))
      (((arc 2 (s : F)) \ (arc 1 0)) ∩ (arc (t : F) (h : F))) :=
    Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left disjoint_sdiff_self_right
  have hunion : ((arc 1 0) ∪ (arc 2 (s : F))) ∩ (arc (t : F) (h : F)) =
      ((arc 1 0) ∩ (arc (t : F) (h : F))) ∪ (((arc 2 (s : F)) \ (arc 1 0)) ∩ (arc (t : F) (h : F))) := by
    ext x; simp; tauto
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_inter_1_eq t h hh]
  unfold countUnionInter
  congr 1
  have h2inv : (2 : F) * (201 : F) = 1 := zmod_two_mul_201
  have h2ne : (2 : F) ≠ 0 := zmod_two_ne_zero
  have hset : ((arc 2 (s : F)) \ (arc 1 0)) ∩ (arc (t : F) (h : F)) =
      (((List.range 41).filter (fun y =>
        let x := (s + 201 * y) % 401
        decide (41 ≤ x) && decide ((t * (x + 401 - h)) % 401 < 41))).toFinset).image
        (fun y : ℕ => (((s + 201 * y) % 401 : ℕ) : F)) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_image, List.mem_toFinset,
      List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h2, hn1⟩, ht⟩
      set y := (2 * (x - (s : F))).val
      have hy41 : y < 41 := (mem_arc_iff 2 (s : F) x).mp h2
      have hx_eq : (((s + 201 * y) % 401 : ℕ) : F) = x := by
        rw [ZMod.natCast_mod]
        have : (2 : F) * (((s + 201 * y : ℕ) : F) - (s : F)) = 2 * (x - (s : F)) := by
          calc (2 : F) * (((s + 201 * y : ℕ) : F) - (s : F))
              = (2 * 201 : F) * (y : F) := by push_cast; ring
            _ = 1 * (y : F) := by rw [h2inv]
            _ = (y : F) := one_mul _
            _ = 2 * (x - (s : F)) := ZMod.natCast_zmod_val _
        exact sub_left_inj.mp (mul_left_cancel₀ h2ne this)
      have hval_eq : (s + 201 * y) % 401 = x.val := by
        rw [← hx_eq, ZMod.val_natCast, Nat.mod_mod]
      refine ⟨y, ⟨hy41, ?_, ?_⟩, hx_eq⟩
      · rw [hval_eq]
        rw [mem_arc_iff, sub_zero, one_mul] at hn1
        omega
      · rw [hval_eq]
        exact (mem_arc_nat_iff t h x.val hh x.val_lt).mp (by rwa [ZMod.natCast_zmod_val])
    · rintro ⟨y, ⟨hy41, hge41, hth⟩, rfl⟩
      set xv := (s + 201 * y) % 401
      have hxv : xv < 401 := Nat.mod_lt _ (by omega)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [mem_arc_iff, ZMod.natCast_mod]
        have : (2 : F) * (((s + 201 * y : ℕ) : F) - (s : F)) = (y : F) := by
          calc (2 : F) * (((s + 201 * y : ℕ) : F) - (s : F))
              = (2 * 201 : F) * (y : F) := by push_cast; ring
            _ = 1 * (y : F) := by rw [h2inv]
            _ = (y : F) := one_mul _
        rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        exact hy41
      · rw [mem_arc_iff, sub_zero, one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hxv]
        omega
      · exact (mem_arc_nat_iff t h xv hh hxv).mpr hth
  rw [hset, Finset.card_image_of_injOn, List.toFinset_card_of_nodup]
  · exact (List.nodup_range).filter _
  · intro y₁ hy₁ y₂ hy₂ hEq
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range] at hy₁ hy₂
    dsimp only at hEq
    rw [ZMod.natCast_mod, ZMod.natCast_mod] at hEq
    have hmul : (2 : F) * (((s + 201 * y₁ : ℕ) : F) - (s : F)) =
                (2 : F) * (((s + 201 * y₂ : ℕ) : F) - (s : F)) := by
      rw [hEq]
    have hsim : ∀ y : ℕ, (2 : F) * (((s + 201 * y : ℕ) : F) - (s : F)) = (y : F) := fun y => by
      calc (2 : F) * (((s + 201 * y : ℕ) : F) - (s : F))
          = (2 * 201 : F) * (y : F) := by push_cast; ring
        _ = 1 * (y : F) := by rw [h2inv]
        _ = (y : F) := one_mul _
    rw [hsim y₁, hsim y₂] at hmul
    have hv := congrArg ZMod.val hmul
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact hv

lemma Q_le_50_of_witness (t s h : ℕ) (hs : s < 401) (hh : h < 401)
    (hle : countInter12Nat s + 9 * countUnionInter t s h ≤ 50) :
    Q (t : F) ≤ 50 := by
  calc Q (t : F)
      ≤ ((arc 1 0) ∩ (arc 2 (s : F))).card +
        9 * lo (fun h' => (((arc 1 0) ∪ (arc 2 (s : F))) ∩ (arc (t : F) h')).card) :=
        lo_le _ (s : F)
    _ ≤ ((arc 1 0) ∩ (arc 2 (s : F))).card +
        9 * (((arc 1 0) ∪ (arc 2 (s : F))) ∩ (arc (t : F) (h : F))).card := by
        gcongr
        exact lo_le _ (h : F)
    _ = countInter12Nat s + 9 * countUnionInter t s h := by
        rw [card_inter_12_eq s hs, card_union_inter_eq t s h hh]
    _ ≤ 50 := hle

/-! ### Parts 3 & 4 (Realization & Covering Bounds) -/

lemma rho_add_int (x : ℝ) (k : ℤ) : ρ (x + (k : ℝ)) = ρ x := by
  simp only [ρ, Int.fract_add_intCast]

lemma rho_le_iff (y c : ℝ) (hc : c < 1 / 2) :
    ρ y ≤ c ↔ ∃ k : ℤ, |y - (k : ℝ)| ≤ c := by
  unfold ρ
  have hf0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have hf1 : Int.fract y < 1 := Int.fract_lt_one y
  have hfl : Int.fract y = y - (⌊y⌋ : ℝ) := rfl
  constructor
  · intro h
    rcases min_le_iff.mp h with h1 | h2
    · refine ⟨⌊y⌋, ?_⟩
      rw [← hfl, abs_of_nonneg hf0]
      exact h1
    · refine ⟨⌊y⌋ + 1, ?_⟩
      have heq : y - ((⌊y⌋ + 1 : ℤ) : ℝ) = Int.fract y - 1 := by
        push_cast; rw [hfl]; ring
      rw [heq, abs_of_nonpos (by linarith)]
      linarith
  · rintro ⟨k, hk⟩
    rw [abs_le] at hk
    have hdiff : ⌊y⌋ = k ∨ ⌊y⌋ = k - 1 := by
      have h1 : (k : ℝ) - 2 < (⌊y⌋ : ℝ) := by
        have := Int.lt_floor_add_one y; linarith
      have h2 : (⌊y⌋ : ℝ) < (k : ℝ) + 1 := by
        have := Int.floor_le y; linarith
      have h1' : k - 2 < ⌊y⌋ := by exact_mod_cast h1
      have h2' : ⌊y⌋ < k + 1 := by exact_mod_cast h2
      omega
    rcases hdiff with hEq | hEq
    · exact min_le_of_left_le (by rw [hfl, hEq]; linarith)
    · exact min_le_of_right_le (by rw [hfl, hEq]; push_cast; linarith)

lemma part3 (a : F) (ha : a ≠ 0) :
    (∀ α : ℝ, ∃ s : F, ∀ x : F,
      (ρ ((((a * x).val : ℕ) : ℝ) / 401 + α) ≤ 1 / 20 → x ∈ arc a s)) ∧
    (∀ s : F, ∃ α : ℝ, ∀ x : F,
      (ρ ((((a * x).val : ℕ) : ℝ) / 401 + α) ≤ 1 / 20 ↔ x ∈ arc a s)) := by
  constructor
  · intro α
    set m : ℤ := ⌈-401 * α - 401 / 20⌉
    refine ⟨a⁻¹ * (m : F), fun x hx => ?_⟩
    rw [rho_le_iff _ (1 / 20) (by norm_num)] at hx
    obtain ⟨k, hk⟩ := hx
    rw [abs_le] at hk
    set z : ℤ := ((a * x).val : ℤ) - 401 * k
    have hzR : (z : ℝ) = (((a * x).val : ℕ) : ℝ) - 401 * (k : ℝ) := by
      simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    have hz_lo : -401 * α - 401 / 20 ≤ (z : ℝ) := by linarith
    have hz_hi : (z : ℝ) ≤ -401 * α + 401 / 20 := by linarith
    have hm_le : m ≤ z := Int.ceil_le.mpr hz_lo
    have hm_gt : -401 * α - 401 / 20 ≤ (m : ℝ) := Int.le_ceil _
    have hzm_lt : ((z - m : ℤ) : ℝ) < 41 := by push_cast; linarith
    have hzm_le40 : z - m ≤ 40 := by
      have : z - m < 41 := by exact_mod_cast hzm_lt
      omega
    have hzm_nn : 0 ≤ z - m := by omega
    rw [mem_arc_iff]
    have hcast : a * (x - a⁻¹ * (m : F)) = (((z - m).toNat : ℕ) : F) := by
      have h1 : a * (x - a⁻¹ * (m : F)) = a * x - (m : F) := by
        rw [mul_sub, mul_inv_cancel_left₀ ha]
      rw [h1]
      have h401 : ((401 : ℤ) : F) = 0 := by decide
      have h2 : ((z : ℤ) : F) = a * x := by
        simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_natCast, h401, zero_mul, sub_zero,
          ZMod.natCast_zmod_val]
      rw [← h2, ← Int.cast_sub, ← Int.cast_natCast ((z - m).toNat), Int.toNat_of_nonneg hzm_nn]
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro s
    set t : F := a * s
    refine ⟨-(((t.val : ℕ) : ℝ) + 20) / 401, fun x => ?_⟩
    set r : ℕ := (a * (x - s)).val
    have hr401 : r < 401 := (a * (x - s)).val_lt
    have hax_eq : a * (x - s) = a * x - t := by simp only [t]; ring
    have hr_val : (a * x - t).val = r := by rw [← hax_eq]
    have hmod_int : ∃ k : ℤ,
        (((a * x).val : ℕ) : ℝ) / 401 + -(((t.val : ℕ) : ℝ) + 20) / 401 =
          ((r : ℝ) - 20) / 401 + (k : ℝ) := by
      have hdvd : ((401 : ℕ) : ℤ) ∣ (((a * x).val : ℤ) - (t.val : ℤ)) - (r : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← hr_val,
          ZMod.natCast_zmod_val, sub_self]
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨k, ?_⟩
      have hkR : (((a * x).val : ℕ) : ℝ) - ((t.val : ℕ) : ℝ) - (r : ℝ) = 401 * (k : ℝ) := by
        exact_mod_cast hk
      linarith
    obtain ⟨k, hk⟩ := hmod_int
    rw [hk, rho_add_int, mem_arc_iff, rho_le_iff _ (1 / 20) (by norm_num)]
    change (∃ m : ℤ, |((r : ℝ) - 20) / 401 - (m : ℝ)| ≤ 1 / 20) ↔ r < 41
    constructor
    · rintro ⟨m, hm⟩
      rw [abs_le] at hm
      by_contra hge
      have hge' : (41 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 41 ≤ r by omega)
      have hle' : (r : ℝ) ≤ 400 := by exact_mod_cast (show r ≤ 400 by omega)
      have hm_gt : (0 : ℝ) < (m : ℝ) := by linarith
      have hm_lt : (m : ℝ) < 1 := by linarith
      have h1 : (0 : ℤ) < m := by exact_mod_cast hm_gt
      have h2 : m < (1 : ℤ) := by exact_mod_cast hm_lt
      omega
    · intro hlt
      refine ⟨0, ?_⟩
      have hle' : (r : ℝ) ≤ 40 := by exact_mod_cast (show r ≤ 40 by omega)
      have hge' : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      rw [Int.cast_zero, sub_zero, abs_le]
      constructor <;> linarith

lemma cover_bound_Q (v : Fin 9 → F) (hv : ∀ i, v i ≠ 0) (s : F) (h : Fin 9 → F)
    (hcov : ∀ x : F, x ∈ arc 1 0 ∨ x ∈ arc 2 s ∨ ∃ i, x ∈ arc (v i) (h i)) :
    ∑ i, Q (v i) ≤ 450 := by
  set U := arc 1 0 ∪ arc 2 s
  have huniv : (Finset.univ : Finset F) ⊆ U ∪ Finset.univ.biUnion (fun i : Fin 9 => arc (v i) (h i) \ U) := by
    intro x _
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
    by_cases hxU : x ∈ U
    · left; exact hxU
    · right
      rcases hcov x with h1 | h2 | ⟨i, hi⟩
      · exact absurd (Finset.mem_union_left _ h1) hxU
      · exact absurd (Finset.mem_union_right _ h2) hxU
      · exact ⟨i, hi, hxU⟩
  have h401 : 401 ≤ U.card + ∑ i : Fin 9, (arc (v i) (h i) \ U).card := by
    calc 401 = (Finset.univ : Finset F).card := by simp
      _ ≤ (U ∪ Finset.univ.biUnion (fun i : Fin 9 => arc (v i) (h i) \ U)).card :=
        Finset.card_le_card huniv
      _ ≤ U.card + (Finset.univ.biUnion (fun i : Fin 9 => arc (v i) (h i) \ U)).card :=
        Finset.card_union_le _ _
      _ ≤ U.card + ∑ i : Fin 9, (arc (v i) (h i) \ U).card := by
        gcongr; exact Finset.card_biUnion_le
  have hU : U.card + ((arc 1 0) ∩ (arc 2 s)).card = 82 := by
    have := Finset.card_union_add_card_inter (arc 1 0) (arc 2 s)
    rw [card_arc 1 0 (by decide), card_arc 2 s zmod_two_ne_zero] at this
    exact this
  have hdiff : ∀ i : Fin 9, (arc (v i) (h i) \ U).card + (U ∩ arc (v i) (h i)).card = 41 := by
    intro i
    rw [Finset.inter_comm]
    have := Finset.card_sdiff_add_card_inter (arc (v i) (h i)) U
    rwa [card_arc (v i) (h i) (hv i)] at this
  have hsum_diff : (∑ i : Fin 9, (arc (v i) (h i) \ U).card) +
      (∑ i : Fin 9, (U ∩ arc (v i) (h i)).card) = 369 := by
    rw [← Finset.sum_add_distrib]
    simp [hdiff]
  have h50 : ((arc 1 0) ∩ (arc 2 s)).card + ∑ i : Fin 9, (U ∩ arc (v i) (h i)).card ≤ 50 := by
    omega
  have hQ_le : ∀ i : Fin 9,
      Q (v i) ≤ ((arc 1 0) ∩ (arc 2 s)).card + 9 * (U ∩ arc (v i) (h i)).card := by
    intro i
    calc Q (v i)
        ≤ ((arc 1 0) ∩ (arc 2 s)).card +
          9 * lo (fun h' => (U ∩ arc (v i) h').card) := lo_le _ s
      _ ≤ ((arc 1 0) ∩ (arc 2 s)).card + 9 * (U ∩ arc (v i) (h i)).card := by
          gcongr; exact lo_le _ (h i)
  calc ∑ i : Fin 9, Q (v i)
      ≤ ∑ i : Fin 9, (((arc 1 0) ∩ (arc 2 s)).card + 9 * (U ∩ arc (v i) (h i)).card) :=
        Finset.sum_le_sum fun i _ => hQ_le i
    _ = 9 * ((arc 1 0) ∩ (arc 2 s)).card + 9 * ∑ i : Fin 9, (U ∩ arc (v i) (h i)).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, ← Finset.mul_sum]
    _ ≤ 450 := by omega

lemma enlarge_disjoint_arc1 (s : F) :
    ∃ s' : F, arc 1 0 ∪ arc 1 s ⊆ arc 1 0 ∪ arc 1 s' ∧ Disjoint (arc 1 0) (arc 1 s') := by
  have hs401 : s.val < 401 := s.val_lt
  by_cases h1 : s.val < 41
  · refine ⟨(41 : F), ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with h0 | hs
      · left; exact h0
      · by_cases hx41 : x.val < 41
        · left; rw [mem_arc_iff, sub_zero, one_mul]; exact hx41
        · right
          rw [mem_arc_iff, one_mul] at hs ⊢
          have hsub1 : (x - s).val = (x.val + 401 - s.val) % 401 := by
            simpa [ZMod.natCast_zmod_val] using zmod_sub_val x.val s.val x.val_lt hs401
          have hsub2 : (x - (41 : F)).val = (x.val + 401 - 41) % 401 := by
            simpa [ZMod.natCast_zmod_val] using zmod_sub_val x.val 41 x.val_lt (by omega)
          rw [hsub1] at hs; rw [hsub2]
          have := x.val_lt; omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [mem_arc_iff, sub_zero, one_mul] at hx1
      rw [mem_arc_iff, one_mul] at hx2
      have hsub2 : (x - (41 : F)).val = (x.val + 401 - 41) % 401 := by
        simpa [ZMod.natCast_zmod_val] using zmod_sub_val x.val 41 x.val_lt (by omega)
      rw [hsub2] at hx2
      omega
  · by_cases h2 : s.val ≤ 360
    · refine ⟨s, Finset.Subset.rfl, ?_⟩
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [mem_arc_iff, sub_zero, one_mul] at hx1
      rw [mem_arc_iff, one_mul] at hx2
      have hsub : (x - s).val = (x.val + 401 - s.val) % 401 := by
        simpa [ZMod.natCast_zmod_val] using zmod_sub_val x.val s.val x.val_lt hs401
      rw [hsub] at hx2
      omega
    · refine ⟨(360 : F), ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_union] at hx ⊢
        rcases hx with h0 | hs
        · left; exact h0
        · by_cases hx41 : x.val < 41
          · left; rw [mem_arc_iff, sub_zero, one_mul]; exact hx41
          · right
            rw [mem_arc_iff, one_mul] at hs ⊢
            have hsub1 : (x - s).val = (x.val + 401 - s.val) % 401 := by
              simpa [ZMod.natCast_zmod_val] using zmod_sub_val x.val s.val x.val_lt hs401
            have hsub2 : (x - (360 : F)).val = (x.val + 401 - 360) % 401 := by
              simpa [ZMod.natCast_zmod_val] using zmod_sub_val x.val 360 x.val_lt (by omega)
            rw [hsub1] at hs; rw [hsub2]
            have := x.val_lt; omega
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [mem_arc_iff, sub_zero, one_mul] at hx1
        rw [mem_arc_iff, one_mul] at hx2
        have hsub2 : (x - (360 : F)).val = (x.val + 401 - 360) % 401 := by
          simpa [ZMod.natCast_zmod_val] using zmod_sub_val x.val 360 x.val_lt (by omega)
        rw [hsub2] at hx2
        omega

lemma cover_bound_q (v : Fin 9 → F) (hv : ∀ i, v i ≠ 0) (s : F) (h : Fin 9 → F)
    (hcov : ∀ x : F, x ∈ arc 1 0 ∨ x ∈ arc 1 s ∨ ∃ i, x ∈ arc (v i) (h i)) :
    2 * (∑ i, q (v i)) ≤ 50 := by
  obtain ⟨s', hsub, hdisj⟩ := enlarge_disjoint_arc1 s
  set U := arc 1 0 ∪ arc 1 s'
  have huniv : (Finset.univ : Finset F) ⊆ U ∪ Finset.univ.biUnion (fun i : Fin 9 => arc (v i) (h i) \ U) := by
    intro x _
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
    by_cases hxU : x ∈ U
    · left; exact hxU
    · right
      rcases hcov x with h1 | h2 | ⟨i, hi⟩
      · exact absurd (hsub (Finset.mem_union_left _ h1)) hxU
      · exact absurd (hsub (Finset.mem_union_right _ h2)) hxU
      · exact ⟨i, hi, hxU⟩
  have h401 : 401 ≤ U.card + ∑ i : Fin 9, (arc (v i) (h i) \ U).card := by
    calc 401 = (Finset.univ : Finset F).card := by simp
      _ ≤ (U ∪ Finset.univ.biUnion (fun i : Fin 9 => arc (v i) (h i) \ U)).card :=
        Finset.card_le_card huniv
      _ ≤ U.card + (Finset.univ.biUnion (fun i : Fin 9 => arc (v i) (h i) \ U)).card :=
        Finset.card_union_le _ _
      _ ≤ U.card + ∑ i : Fin 9, (arc (v i) (h i) \ U).card := by
        gcongr; exact Finset.card_biUnion_le
  have hU : U.card = 82 := by
    rw [Finset.card_union_of_disjoint hdisj, card_arc 1 0 (by decide), card_arc 1 s' (by decide)]
  have hdiff : ∀ i : Fin 9, (arc (v i) (h i) \ U).card + (U ∩ arc (v i) (h i)).card = 41 := by
    intro i
    rw [Finset.inter_comm]
    have := Finset.card_sdiff_add_card_inter (arc (v i) (h i)) U
    rwa [card_arc (v i) (h i) (hv i)] at this
  have hsum_diff : (∑ i : Fin 9, (arc (v i) (h i) \ U).card) +
      (∑ i : Fin 9, (U ∩ arc (v i) (h i)).card) = 369 := by
    rw [← Finset.sum_add_distrib]
    simp [hdiff]
  have h50 : ∑ i : Fin 9, (U ∩ arc (v i) (h i)).card ≤ 50 := by omega
  have h2q : ∀ i : Fin 9, 2 * q (v i) ≤ (U ∩ arc (v i) (h i)).card := by
    intro i
    have h1 : q (v i) ≤ (arc 1 0 ∩ arc (v i) (h i)).card := lo_le _ (h i)
    have h2 : q (v i) ≤ (arc 1 s' ∩ arc (v i) (h i)).card := by
      have hs'_eq : arc 1 s' = (arc 1 0).image (· + s') := by
        rw [arc_shift_image, zero_add]
      rw [hs'_eq, card_shift_inter_arc]
      exact lo_le _ (h i - s')
    have hcard_u : (U ∩ arc (v i) (h i)).card =
        (arc 1 0 ∩ arc (v i) (h i)).card + (arc 1 s' ∩ arc (v i) (h i)).card := by
      rw [Finset.union_inter_distrib_right,
        Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left)]
    omega
  have hsum_2q : 2 * ∑ i : Fin 9, q (v i) ≤ ∑ i : Fin 9, (U ∩ arc (v i) (h i)).card := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => h2q i
  omega


end Conjectures.LonelyRunner.TwoAnchorShiftCountAux
