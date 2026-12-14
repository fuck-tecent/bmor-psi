import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DirectionalDefs

/-! A weighted Cauchy inequality along a direction with finite support.
The outer domain contains the inverse translations of the original domain.
Translation invariance is used before the square is expanded, so the majorant
for an invariant factor occurs only once in the new average. -/

noncomputable section
namespace ShortAP.Directional
open Finset
open scoped BigOperators

variable {α : Type} {S T : Finset α} {H : Finset ℤ}

theorem exp_sq (s : Finset α) (f : α → ℝ) :
    (𝔼 i ∈ s, f i)^2 ≤ 𝔼 i ∈ s, (f i)^2 := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  simpa only [one_mul, one_pow, expect_const h] using
    expect_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

structure Direction (S T : Finset α) (H : Finset ℤ) where
  τ : ℤ → α → α
  zero : ∀ x, τ 0 x = x
  comp : ∀ h k x, τ h (τ k x) = τ (h+k) x
  cover : ∀ h ∈ H, ∀ x ∈ S, τ (-h) x ∈ T

namespace Direction
variable (d : Direction S T H)

private theorem undo (g : α → ℝ) (hs : ∀ x, g x ≠ 0 → x ∈ S) {a : ℤ} (ha : a ∈ H) :
    (∑ x ∈ T, g (d.τ a x)) = ∑ x ∈ S, g x := by
  have hc (h : ℤ) (x : α) : d.τ (-h) (d.τ h x) = x := by rw [d.comp, neg_add_cancel, d.zero]
  refine sum_bij_ne_zero (fun x _ _ => d.τ a x) (fun _ _ h => hs _ h) ?_ ?_
    (fun _ _ _ => rfl)
  · intro x _ _ y _ _ hxy
    exact Function.LeftInverse.injective (hc a) hxy
  · intro y hy hg
    have he : d.τ a (d.τ (-a) y) = y := by rw [d.comp, add_neg_cancel, d.zero]
    exact ⟨d.τ (-a) y, d.cover _ ha _ hy, by rw [he]; exact hg, he⟩

private theorem shift (u g : α → ℝ) (hu : ∀ a x, u (d.τ a x) = u x)
    (hs : ∀ x, g x ≠ 0 → x ∈ S) (hn : H.Nonempty) :
    (∑ x ∈ T, u x * (𝔼 a ∈ H, g (d.τ a x))) = ∑ x ∈ S, u x * g x := by
  simp_rw [mul_expect, ← expect_sum_comm]
  refine (expect_congr rfl fun a ha => ?_).trans (expect_const hn _)
  have ht : ∀ x, u x * g x ≠ 0 → x ∈ S :=
    fun x h => hs x (right_ne_zero_of_mul h)
  simpa only [hu] using d.undo (fun x => u x * g x) ht ha

private theorem expand (w g : α → ℝ) (hw : ∀ a x, w (d.τ a x) = w x)
    (hs : ∀ x, g x ≠ 0 → x ∈ S) :
    (∑ x ∈ T, w x * (𝔼 a ∈ H, g (d.τ a x))^2) =
      𝔼 a ∈ H, 𝔼 b ∈ H, ∑ x ∈ S, w x * (g x * g (d.τ (b-a) x)) := by
  simp_rw [sq, expect_mul_expect, mul_expect, ← expect_sum_comm]
  refine expect_congr rfl fun a ha => expect_congr rfl fun b _ => ?_
  have ht : ∀ x, w x * (g x * g (d.τ (b-a) x)) ≠ 0 → x ∈ S :=
    fun x h => hs x (left_ne_zero_of_mul (right_ne_zero_of_mul h))
  simpa only [hw, d.comp, sub_add_cancel] using
    d.undo (fun x => w x * (g x * g (d.τ (b-a) x))) ht ha

theorem step (u w g : α → ℝ) (hu : ∀ a x, u (d.τ a x) = u x)
    (hw : ∀ a x, w (d.τ a x) = w x) (hu₀ : ∀ x, 0 ≤ u x)
    (huw : ∀ x, u x ≤ w x) (hs : ∀ x, g x ≠ 0 → x ∈ S) (hn : H.Nonempty)
    {V C : ℝ} (hV : 0 < V) (hm : ∑ x ∈ T, w x ≤ C * V) :
    ((∑ x ∈ S, u x * g x) / V)^2 ≤
      C * (𝔼 a ∈ H, 𝔼 b ∈ H, (∑ x ∈ S, w x * (g x * g (d.τ (b-a) x))) / V) := by
  simp_rw [← expect_div, ← d.expand w g hw hs, ← d.shift u g hu hs hn]
  let F (x : α) := 𝔼 a ∈ H, g (d.τ a x)
  have hw₀ (x : α) : 0 ≤ w x := (hu₀ x).trans (huw x)
  have he : (∑ x ∈ T, u x * F x)^2 ≤ (∑ x ∈ T, w x) * (∑ x ∈ T, w x * (F x)^2) := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul T (fun x _ => hw₀ x)
      (fun x _ => mul_nonneg (hw₀ x) (sq_nonneg _)) ?_
    intro x _
    rw [mul_pow, ← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hu₀ x) (huw x) _) (sq_nonneg _)
  rw [div_pow]
  refine (div_le_div_of_nonneg_right
    (he.trans (mul_le_mul_of_nonneg_right hm
      (sum_nonneg fun x _ => mul_nonneg (hw₀ x) (sq_nonneg _)))) (sq_nonneg V)).trans_eq ?_
  change (C * V) * (∑ x ∈ T, w x * (F x)^2) / V^2 =
    C * ((∑ x ∈ T, w x * (F x)^2) / V)
  field_simp

end Direction

variable {m q : ℕ}

def wide (m q : ℕ) : Finset (Vec m) := by
  classical
  exact (Fintype.piFinset fun _ : Fin m => Ico (-(q:ℤ)) (q:ℤ)).filter
    fun l => ∃ h ∈ segment q, move h l ∈ box m q

theorem wide_mem (l : Vec m) (hl : l ∈ wide m q) :
    ∃ h ∈ segment q, move h l ∈ box m q :=
  (mem_filter.mp hl).2

theorem card_box (m q : ℕ) : (box m q).card = q^m := by
  simp [box, segment, Fintype.card_piFinset]

theorem card_wide (m q : ℕ) : (wide m q).card ≤ 2^m * (box m q).card := by
  unfold wide
  refine (card_filter_le _ _).trans_eq ?_
  have h : (Ico (-(q:ℤ)) (q:ℤ)).card = 2*q := by rw [Int.card_Ico]; omega
  rw [card_box, Fintype.card_piFinset]
  simp [h, mul_pow]

theorem box_ne (m : ℕ) (hq : 0 < q) : (box m q).Nonempty :=
  card_pos.mp (by rw [card_box]; positivity)

theorem seg_ne (hq : 0 < q) : (segment q).Nonempty :=
  ⟨0, mem_Ico.mpr ⟨le_rfl,by exact_mod_cast hq⟩⟩

variable {J U : Finset ℤ} {W r : ℤ}

def Cover (q : ℕ) (W r : ℤ) (J U : Finset ℤ) : Prop :=
  ∀ h ∈ segment q, ∀ x ∈ J, x + W*(r*h) ∈ U

def along (m : ℕ) (hJ : Cover q W r J U) :
    Direction (box m q ×ˢ J) (wide m q ×ˢ U) (segment q) where
  τ h p := (move h p.1,p.2 - W*(r*h))
  zero := by
    rintro ⟨l,x⟩
    simp [show move 0 l = l by funext i; simp [move]]
  comp := by
    rintro h k ⟨l,x⟩
    apply Prod.ext
    · funext i; dsimp only [move]; ring
    · dsimp only; ring
  cover := by
    rintro h hh ⟨l,x⟩ hp
    obtain ⟨hl, hx⟩ := mem_product.mp hp
    apply mem_product.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨?_,h,hh,?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        obtain ⟨hi,hi'⟩ := mem_Ico.mp (Fintype.mem_piFinset.mp hl i)
        obtain ⟨hh,hh'⟩ := mem_Ico.mp hh
        rw [mem_Ico]
        dsimp only [move] at *
        omega
      · change move h (move (-h) l) ∈ _
        simpa only [show move h (move (-h) l) = l by funext i; simp [move]] using hl
    · simpa only [mul_neg,sub_neg_eq_add] using hJ _ hh _ hx

variable {ι : Type} [Fintype ι]

open scoped Classical in
def weight (A : Vec m → ι → ℤ) (W : ℤ) (f : ℤ → ℝ) (l : Vec m) (x : ℤ) : ℝ :=
  if Function.Injective (A l) then ∏ i, f (x + W*A l i) else 0

theorem weight_move {A : Vec m → ι → ℤ}
    (ha : ∀ l h i, A (move h l) i = A l i + r*h) (f : ℤ → ℝ) (l : Vec m) (x h W : ℤ) :
    weight A W f (move h l) (x-W*(r*h)) = weight A W f l x := by
  have hi : Function.Injective (A (move h l)) ↔ Function.Injective (A l) := by
    simp only [Function.Injective, ha, add_left_inj]
  unfold weight
  simp only [hi, ha, mul_add, sub_add_add_cancel]

theorem weight_nonneg {f : ℤ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (A : Vec m → ι → ℤ) (W : ℤ) (l : Vec m) (x : ℤ) : 0 ≤ weight A W f l x := by
  unfold weight
  split
  · exact prod_nonneg fun _ _ => hf _
  · exact le_rfl

theorem weight_le {f ν : ℤ → ℝ} (hf : ∀ x, 0 ≤ f x) (hv : ∀ x, f x ≤ ν x)
    (A : Vec m → ι → ℤ) (W : ℤ) (l : Vec m) (x : ℤ) :
    weight A W f l x ≤ weight A W ν l x := by
  unfold weight
  split
  · exact prod_le_prod₀ (fun _ _ => hf _) (fun _ _ => hv _)
  · exact le_rfl

theorem avg_grid (F : Vec m × ℤ → ℝ) (J : Finset ℤ) (q : ℕ) (Z : ℝ) :
    (𝔼 l ∈ box m q, (∑ x ∈ J, F (l,x)) / Z) =
      (∑ p ∈ box m q ×ˢ J, F p) / (Z * (box m q).card) := by
  rw [expect_eq_sum_div_card, sum_product, ← sum_div, ← div_mul_eq_div_div]

theorem box_step {A : Vec m → ι → ℤ} {f ν : ℤ → ℝ} {Z C : ℝ}
    (g : Vec m → ℤ → ℝ) (hZ : 0 < Z) (hq : 0 < q)
    (hJ : Cover q W r J U) (ha : ∀ l h i, A (move h l) i = A l i + r*h)
    (hf : ∀ x, 0 ≤ f x) (hv : ∀ x, f x ≤ ν x) (hC : 0 ≤ C)
    (hm : ∀ l ∈ wide m q, ∑ x ∈ U, weight A W ν l x ≤ C*Z)
    (hg : ∀ l x, g l x ≠ 0 → l ∈ box m q ∧ x ∈ J) :
    (𝔼 l ∈ box m q, (∑ x ∈ J, weight A W f l x * g l x) / Z)^2 ≤
      (2^m*C) * (𝔼 a ∈ segment q, 𝔼 b ∈ segment q, 𝔼 l ∈ box m q,
        (∑ x ∈ J, weight A W ν l x * (g l x * g (move (b-a) l) (x-W*(r*(b-a)))))/Z) := by
  let d := along m hJ
  have hm' : ∑ p ∈ wide m q ×ˢ U, weight A W ν p.1 p.2 ≤
      2^m*C * (Z * (box m q).card) := by
    rw [sum_product]
    refine (sum_le_sum hm).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hc : ((wide m q).card:ℝ) ≤ 2^m * (box m q).card := by exact_mod_cast card_wide m q
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ C*Z)).trans_eq (by ring)
  have he := d.step (fun p => weight A W f p.1 p.2) (fun p => weight A W ν p.1 p.2)
    (fun p => g p.1 p.2)
    (fun a p => weight_move ha f p.1 p.2 a W) (fun a p => weight_move ha ν p.1 p.2 a W)
    (fun p => weight_nonneg hf A W p.1 p.2) (fun p => weight_le hf hv A W p.1 p.2)
    (fun p hp => mem_product.mpr (hg _ _ hp)) (seg_ne hq)
    (mul_pos hZ (by exact_mod_cast card_pos.mpr (box_ne m hq))) hm'
  simpa only [← avg_grid, d, along] using he

end ShortAP.Directional
