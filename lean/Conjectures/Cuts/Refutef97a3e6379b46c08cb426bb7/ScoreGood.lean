import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.GoodPairs
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanCutoffGap.Helpers

/-!
# Removing terms with a small prime

For each shifted prime x, group partners y according to d = gcd(x,y).
The contribution for each divisor d of x is at most X. Use the elementary
divisor bound from AlpogeAquilaSourceVaughanRamanujanCutoffGap.Helpers.
Both the number of bad rows and the divisor count are bounded using the
fourth root of X.
-/

noncomputable section
namespace PreGcd
open Finset

namespace RemoveSmall

variable {W X t : ℕ}

private def root (X : ℕ) := ⌊(X:ℝ) ^ (1/4:ℝ)⌋₊

private def bad (X W t : ℕ) :=
  Icc 1 X ∩ (Icc 1 (root X) ∪ (Icc 1 (root X)).image (fun y => W*t - y))

private theorem bad_card (X W t : ℕ) :
    ((bad X W t).card:ℝ) ≤ 2 * (X:ℝ) ^ (1/4:ℝ) := by
  have h : (bad X W t).card ≤ root X + root X := by
    refine (card_le_card inter_subset_right).trans ((card_union_le _ _).trans ?_)
    have he : (Icc 1 (root X)).card = root X := by rw [Nat.card_Icc]; omega
    exact Nat.add_le_add he.le (card_image_le.trans he.le)
  have h' : (root X:ℝ) ≤ (X:ℝ) ^ (1/4:ℝ) := Nat.floor_le (by positivity)
  calc
    _ ≤ (root X:ℝ) + root X := by exact_mod_cast h
    _ ≤ _ := by linarith

private theorem small_root {x : ℕ} (hx : 0 < x) (h : x^16 ≤ X) :
    x ≤ root X := by
  have h4 : x^4 ≤ X := (Nat.pow_le_pow_right hx (by decide : 4 ≤ 16)).trans h
  rw [root, Nat.le_floor_iff (by positivity), one_div,
    Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)]
  norm_cast

private theorem assess (ht : t ∈ times W X) {x : ℕ}
    (hx : x ∈ (S (target W t)).image (fun z => z - 1)) :
    x ∈ Icc 1 X ∧ (pairOK X W t 1 x ∨ x ∈ bad X W t) := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
  obtain ⟨hz, hp, hq⟩ := mem_filter.mp hz
  have hwt : W*t ≤ X := by
    have ht' := (mem_Icc.mp (mem_filter.mp ht).1).2
    exact (Nat.mul_le_mul_left W ht').trans (Nat.mul_div_le X W)
  have hp' := hp.two_le
  have hq' := hq.two_le
  unfold target at hq hq'
  have hy : W*t - (z-1) = 1 + W*t - z := by omega
  have hmem : z-1 ∈ Icc 1 X := mem_Icc.mpr (by omega)
  refine ⟨hmem, ?_⟩
  rcases le_or_gt (z^16) X with hu | hu
  · have hs := small_root hp.pos hu
    exact Or.inr (mem_inter.mpr ⟨hmem, mem_union.mpr (Or.inl (mem_Icc.mpr (by omega)))⟩)
  rcases le_or_gt ((1 + W*t - z)^16) X with hv | hv
  · have hs := small_root hq.pos hv
    refine Or.inr (mem_inter.mpr ⟨hmem, mem_union.mpr (Or.inr ?_)⟩)
    exact mem_image.mpr ⟨1 + W*t - z, mem_Icc.mpr (by omega), by omega⟩
  left
  rw [pairOK, one_mul, hy, Nat.sub_add_cancel (by omega : 1 ≤ z)]
  exact ⟨hp, hq, hu, hv⟩

private theorem row {x : ℕ} (hx : 0 < x) (X : ℕ) :
    ∑ y ∈ Icc 1 X, (Nat.gcd x y : ℝ) ≤ (x.divisors.card:ℝ) * X := by
  let e : ℕ → Σ _ : ℕ, ℕ := fun y => ⟨Nat.gcd x y, y / Nat.gcd x y⟩
  have hi : Set.InjOn e ↑(Icc 1 X) := by
    intro m _ n _ he
    have h := congrArg (fun z : Σ _ : ℕ, ℕ => z.1 * z.2) he
    simpa only [e, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] using h
  have ht : (Icc 1 X).image e ⊆ x.divisors.sigma (fun d => Icc 1 (X/d)) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hy₁, hy₂⟩ := mem_Icc.mp hy
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left x y, hx.ne'⟩,
      mem_Icc.mpr ⟨Nat.div_pos (Nat.gcd_le_right x hy₁) (Nat.gcd_pos_of_pos_left y hx),
        Nat.div_le_div_right hy₂⟩⟩
  calc
    _ ≤ ∑ z ∈ x.divisors.sigma (fun d => Icc 1 (X/d)), (z.1:ℝ) :=
      sum_le_sum_of_injOn e hi ht (fun _ _ => le_rfl) (fun _ _ _ => by positivity)
    _ ≤ ∑ _d ∈ x.divisors, (X:ℝ) := by
      rw [sum_sigma]
      refine sum_le_sum fun d _ => ?_
      change (∑ _s ∈ Icc 1 (X/d), (d:ℝ)) ≤ (X:ℝ)
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      exact_mod_cast Nat.div_mul_le_self X d
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private def value (A : Finset (ℕ × ℕ)) : ℝ := ∑ z ∈ A, (Nat.gcd z.1 z.2 : ℝ)

private theorem value_union (A B : Finset (ℕ × ℕ)) :
    value (A ∪ B) ≤ value A + value B := by
  unfold value
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

private theorem split (ht : t ∈ times W X) :
    score (target W t) ≤
      value (bad X W t ×ˢ Icc 1 X) + value (Icc 1 X ×ˢ bad X W t) +
        value (goodPairs X W t) := by
  refine le_trans ?_ ((value_union _ _).trans (add_le_add_left (value_union _ _) _))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro z hz
  obtain ⟨hz, hne⟩ := mem_filter.mp hz
  obtain ⟨hx, h1⟩ := assess ht (mem_product.mp hz).1
  obtain ⟨hy, h2⟩ := assess ht (mem_product.mp hz).2
  rw [mem_union, mem_union]
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hne, h1, h2⟩)
    · exact Or.inl (Or.inr (mem_product.mpr ⟨hx, h2⟩))
  · exact Or.inl (Or.inl (mem_product.mpr ⟨h1, hy⟩))

private theorem small_score {C : ℝ} (hC : 0 < C)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n:ℝ) ^ (1/4:ℝ))
    (hX : 1 ≤ X) (W t : ℕ) :
    value (bad X W t ×ˢ Icc 1 X) ≤ 2*C*X*Real.sqrt X := by
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  unfold value
  rw [sum_product]
  calc
    _ ≤ ∑ _x ∈ bad X W t, C * (X:ℝ) ^ (1/4:ℝ) * X := by
      refine sum_le_sum fun x h => ?_
      obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_inter.mp h).1
      exact (row h1 X).trans (mul_le_mul_of_nonneg_right ((hτ x h1).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h2)
          (by norm_num)) hC.le)) (by positivity))
    _ ≤ 2 * (X:ℝ) ^ (1/4:ℝ) * (C * (X:ℝ) ^ (1/4:ℝ) * X) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (bad_card _ _ _) (by positivity)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, show (1/2:ℝ) = 1/4 + 1/4 by norm_num, Real.rpow_add hx]
      ring

private theorem at_target {C : ℝ} (hC : 0 < C)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n:ℝ) ^ (1/4:ℝ))
    (hX : 1 ≤ X) (ht : t ∈ times W X) :
    score (target W t) ≤ 4*C*X*Real.sqrt X + value (goodPairs X W t) := by
  have he : value (Icc 1 X ×ˢ bad X W t) = value (bad X W t ×ˢ Icc 1 X) := by
    rw [value, value, sum_product, sum_product, sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [Nat.gcd_comm y x]
  refine (split ht).trans (add_le_add_left ?_ _)
  rw [he]
  linarith [small_score hC hτ hX W t]

end RemoveSmall

open RemoveSmall in
theorem score_good : ∃ C : ℝ, 0 < C ∧ ∀ W : ℕ, Suitable W →
    ∀ᶠ X : ℕ in Filter.atTop, (∑ t ∈ times W X, score (target W t)) ≤
      C * ((X:ℝ)^2 * Real.sqrt X) +
      ∑ t ∈ times W X, ∑ z ∈ goodPairs X W t, (Nat.gcd z.1 z.2 : ℝ) := by
  obtain ⟨C, hC, hτ⟩ := AlpogeAquilaCutoffGap.card_divisors_le_const_rpow (1/4) (by norm_num)
  refine ⟨4*C, by positivity, fun W _ => ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with X hX
  have ht : (times W X).card ≤ X := by
    exact (card_filter_le _ _).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.div_le_self _ _)
  refine (sum_le_sum fun t h => at_target hC hτ hX h).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  refine add_le_add_left ?_ _
  calc
    _ ≤ (X:ℝ) * (4*C*X*Real.sqrt X) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
    _ = _ := by ring

end PreGcd
