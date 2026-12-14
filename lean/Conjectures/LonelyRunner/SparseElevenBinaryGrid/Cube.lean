import Mathlib

-- The band split and numerical estimates are adapted from
-- Conjectures.LonelyRunner.TwoSupportRelationComponents.
open Finset
namespace SGrid
noncomputable section
private abbrev band : Finset ℤ := Icc (-189) 189

private theorem sum_band {R : Type*} [AddCommMonoid R] (f : ℤ → R) :
    (∑ k ∈ band, f k) = f 0 +
      ∑ j ∈ range 189, (f ((j : ℤ)+1) + f (-((j : ℤ)+1))) := by
  have hpos : (∑ k ∈ Icc (1 : ℤ) 189, f k) = ∑ j ∈ range 189, f ((j : ℤ) + 1) := by
    apply Finset.sum_bij (fun k _ => (k-1).toNat)
    · intro k hk
      have hh := mem_Icc.mp hk
      simp only [mem_range]
      omega
    · intro k hk l hl he
      have h1 := mem_Icc.mp hk
      have h2 := mem_Icc.mp hl
      omega
    · intro j hj
      have h := mem_range.mp hj
      exact ⟨(j : ℤ)+1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hh := mem_Icc.mp hk
      rw [Int.toNat_of_nonneg (by omega)]
      congr 1
      omega
  have hneg : (∑ k ∈ Icc (-189 : ℤ) (-1), f k) = ∑ j ∈ range 189, f (-((j : ℤ) + 1)) := by
    apply Finset.sum_bij (fun k _ => (-k-1).toNat)
    · intro k hk
      have hh := mem_Icc.mp hk
      simp only [mem_range]
      omega
    · intro k hk l hl he
      have h1 := mem_Icc.mp hk
      have h2 := mem_Icc.mp hl
      omega
    · intro j hj
      have h := mem_range.mp hj
      exact ⟨-((j : ℤ)+1), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hh := mem_Icc.mp hk
      rw [Int.toNat_of_nonneg (by omega)]
      congr 1
      omega
  have hdis : Disjoint (Icc (1 : ℤ) 189) (Icc (-189) (-1)) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    have ha := Finset.mem_Icc.mp hk
    have hb := Finset.mem_Icc.mp hk'
    omega
  have h0 : (0 : ℤ) ∉ Icc 1 189 ∪ Icc (-189) (-1) := by simp
  have hU : band = insert 0 (Icc 1 189 ∪ Icc (-189) (-1)) := by
    ext k
    simp only [band, mem_Icc, mem_insert, mem_union]
    omega
  rw [hU, sum_insert h0, sum_union hdis, hpos, hneg, sum_add_distrib]

/-! ## The rational bound for the sum of coefficient cubes -/

private def sinBound (n : ℕ) : ℝ :=
  match n % 10 with
  | 0 => 0
  | 1 | 9 => 310 / 1000
  | 2 | 8 => 588 / 1000
  | 3 | 7 => 810 / 1000
  | 4 | 6 => 952 / 1000
  | _ => 1

private theorem sinBound_aux :
    |Real.sin (Real.pi / 10)| ≤ 310 / 1000 ∧
    |Real.sin (2 * Real.pi / 10)| ≤ 588 / 1000 ∧
    |Real.sin (3 * Real.pi / 10)| ≤ 810 / 1000 ∧
    |Real.sin (4 * Real.pi / 10)| ≤ 952 / 1000 := by
  have hp := Real.pi_pos
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have h0 := Real.sqrt_nonneg (5 : ℝ)
  have hL : (2236 / 1000 : ℝ) ≤ Real.sqrt 5 := by
    by_contra! h
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr h.le)
      (show 0 ≤ Real.sqrt 5 + (2236 / 1000 : ℝ) by positivity)]
  have hU : Real.sqrt 5 ≤ (2237 / 1000 : ℝ) := by
    by_contra! h
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr h.le)
      (show 0 ≤ Real.sqrt 5 + (2237 / 1000 : ℝ) by positivity)]
  have hc₁ := Real.cos_pi_div_five
  have hc₂ : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, hc₁]
    nlinarith only [hs]
  have h₁ : Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 := by
    rw [show Real.pi / 10 = Real.pi / 2 - 2 * Real.pi / 5 by ring,
      Real.sin_pi_div_two_sub, hc₂]
  have h₂ := Real.sin_sq_add_cos_sq (Real.pi / 5)
  rw [hc₁] at h₂
  have h₂' : Real.sin (Real.pi / 5) ^ 2 = (5 - Real.sqrt 5) / 8 := by
    nlinarith only [hs, h₂]
  have h₃ : Real.sin (3 * Real.pi / 10) = (1 + Real.sqrt 5) / 4 := by
    rw [show 3 * Real.pi / 10 = Real.pi / 2 - Real.pi / 5 by ring,
      Real.sin_pi_div_two_sub, hc₁]
  have h₄ := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
  rw [hc₂] at h₄
  have h₄' : Real.sin (2 * Real.pi / 5) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    nlinarith only [hs, h₄]
  constructor
  · rw [h₁, abs_le]
    constructor <;> linarith only [hL, hU]
  constructor
  · rw [show 2 * Real.pi / 10 = Real.pi / 5 by ring,
      ← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 588 / 1000), ← sq_le_sq]
    nlinarith only [h₂', hL]
  constructor
  · rw [h₃, abs_le]
    constructor <;> linarith only [hL, hU]
  · rw [show 4 * Real.pi / 10 = 2 * Real.pi / 5 by ring,
      ← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 952 / 1000), ← sq_le_sq]
    nlinarith only [h₄', hU]

private theorem sinBound_correct (k : ℕ) : |Real.sin (Real.pi * (k : ℝ) / 10)| ≤ sinBound k := by
  let r := k % 10
  have hr : r < 10 := Nat.mod_lt _ (by decide)
  have he : Real.pi * (k : ℝ) / 10 = (r : ℝ) * Real.pi / 10 + (k / 10 : ℕ) * Real.pi := by
    have hk := Nat.mod_add_div k 10
    have hR : (r : ℝ) + 10 * ((k / 10 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hk
    linarith only [congrArg (fun a : ℝ => Real.pi * a) hR]
  rw [he, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  change |Real.sin ((r : ℝ) * Real.pi / 10)| ≤ _
  have hE (j : ℕ) : Real.sin ((j : ℝ) * Real.pi / 10) =
      Real.sin ((10 - (j : ℝ)) * Real.pi / 10) := by
    rw [show (10 - (j : ℝ)) * Real.pi / 10 = Real.pi - (j : ℝ) * Real.pi / 10 by ring,
      Real.sin_pi_sub]
  unfold sinBound
  dsimp only [r] at hr ⊢
  generalize k % 10 = r at hr ⊢
  rcases sinBound_aux with ⟨h₁, h₂, h₃, h₄⟩
  interval_cases r
  · norm_num
  · simpa using h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact Real.abs_sin_le_one _
  · rw [hE 6]; norm_num at h₄ ⊢; exact h₄
  · rw [hE 7]; norm_num at h₃ ⊢; exact h₃
  · rw [hE 8]; norm_num at h₂ ⊢; exact h₂
  · rw [hE 9]; norm_num at h₁ ⊢; exact h₁

private theorem cube_tail_step (n : ℕ) (hn : 0 < n) :
    1 / ((n : ℝ) + 1)^3 ≤ 1 / (2 * (n : ℝ)^2) - 1 / (2 * ((n : ℝ)+1)^2) := by
  have hR : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp
  nlinarith only [hR, sq_nonneg (n : ℝ)]

private theorem cube_tail (a b : ℕ) (ha : 0 < a) :
    (∑ j ∈ range b, 1 / ((a : ℝ) + (j : ℝ) + 1)^3) ≤
      1 / (2 * (a : ℝ)^2) - 1 / (2 * ((a : ℝ)+(b : ℝ))^2) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h := cube_tail_step (a+b) (by omega)
    push_cast at h
    rw [← add_assoc (a : ℝ) (b : ℝ) 1]
    linarith only [ih, h]

private theorem coefficient_sum_positive :
    (∑ j ∈ range 189, (|Real.sin (Real.pi * ((j : ℝ) + 1) / 10)| /
      (Real.pi * ((j : ℝ) + 1)))^3) ≤ (31/4000 - (1/10)^3) / 2 := by
  have hpi : (314 / 100 : ℝ) < Real.pi := by convert Real.pi_gt_d2 using 1; norm_num
  have hcmp (j : ℕ) : |Real.sin (Real.pi * ((j : ℝ) + 1) / 10)| /
      (Real.pi * ((j : ℝ) + 1)) ≤ sinBound (j+1) / ((314/100) * ((j : ℝ) + 1)) := by
    have h := sinBound_correct (j+1)
    push_cast at h
    exact div_le_div₀ ((abs_nonneg _).trans h) h (by positivity) (by gcongr)
  have hcmp' (j : ℕ) : |Real.sin (Real.pi * ((j : ℝ) + 1) / 10)| /
      (Real.pi * ((j : ℝ) + 1)) ≤ 1 / ((314/100) * ((j : ℝ) + 1)) :=
    div_le_div₀ zero_le_one (Real.abs_sin_le_one _) (by positivity) (by gcongr)
  have hcut : (∑ j ∈ range 40, (sinBound (j+1) / ((314/100) * ((j : ℝ) + 1)))^3)
      ≤ (38619 / 10000000 : ℝ) - (1/10)^3 / 2 := by
    norm_num [Finset.sum_range_succ, sinBound]
  rw [show 189 = 40 + 149 by decide, Finset.sum_range_add]
  have ha := Finset.sum_le_sum (s := range 40) (fun j _ =>
    pow_le_pow_left₀ (by positivity : 0 ≤ |Real.sin (Real.pi * ((j : ℝ)+1)/10)| /
      (Real.pi * ((j : ℝ)+1))) (hcmp j) 3)
  have hb := Finset.sum_le_sum (s := range 149) (fun j _ =>
    pow_le_pow_left₀ (by positivity : 0 ≤ |Real.sin (Real.pi * (((40+j : ℕ) : ℝ)+1)/10)| /
      (Real.pi * (((40+j : ℕ) : ℝ)+1))) (hcmp' (40+j)) 3)
  have htail := cube_tail 40 149 (by decide)
  simp only [Nat.cast_ofNat] at htail
  have hb' : (∑ j ∈ range 149, (1 / ((314/100 : ℝ) * (((40+j : ℕ) : ℝ)+1)))^3)
      = ((314/100 : ℝ)^3)⁻¹ * ∑ j ∈ range 149, 1 / ((40 : ℝ)+(j : ℝ)+1)^3 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    simp only [div_pow, mul_pow, one_div, mul_inv, inv_pow]
  rw [hb'] at hb
  have htail' := htail.trans (show 1 / (2*(40:ℝ)^2) - 1/(2*(40+149:ℝ)^2) ≤ 1/3200 by norm_num)
  have hfac := mul_le_mul_of_nonneg_left htail' (by norm_num : 0 ≤ (((314/100 : ℝ)^3)⁻¹))
  have hK : (((314/100 : ℝ)^3)⁻¹) = 125000/3869893 := by norm_num
  rw [hK] at hb hfac
  linarith only [ha, hb, hcut, hfac]

theorem cube (v : ℤ → ℂ) (h0 : v 0 = 1/10)
    (hv : ∀ k : ℤ, k ≠ 0 → ‖v k‖ ≤ |Real.sin (Real.pi * (k : ℝ) * (1/10))| /
      (Real.pi * (k.natAbs : ℝ))) :
    (∑ k ∈ Finset.Icc (-189 : ℤ) 189, ‖v k‖^3) ≤ 31/4000 := by
  change (∑ k ∈ band, ‖v k‖ ^ 3) ≤ _
  rw [sum_band, h0, norm_div, norm_one, Complex.norm_ofNat]
  let f := fun j : ℕ => |Real.sin (Real.pi * ((j : ℝ) + 1) / 10)| / (Real.pi * ((j : ℝ) + 1))
  have bound (j : ℕ) : ‖v ((j : ℤ)+1)‖ ^ 3 + ‖v (-((j : ℤ)+1))‖ ^ 3 ≤ f j ^ 3 + f j ^ 3 := by
    apply add_le_add
    · apply pow_le_pow_left₀ (norm_nonneg _)
      have h := hv ((j : ℤ)+1) (by omega)
      rw [show ((j : ℤ)+1).natAbs = j+1 by omega] at h
      push_cast at h
      simpa only [f, mul_one_div] using h
    · apply pow_le_pow_left₀ (norm_nonneg _)
      have h := hv (-((j : ℤ)+1)) (by omega)
      rw [show (-((j : ℤ)+1)).natAbs = j+1 by omega] at h
      push_cast at h
      rw [mul_neg, neg_mul, Real.sin_neg, abs_neg, mul_one_div] at h
      exact h
  have ht := Finset.sum_le_sum (s := range 189) (fun j _ => bound j)
  rw [sum_add_distrib (f := fun j => f j ^ 3) (g := fun j => f j ^ 3)] at ht
  unfold f at ht
  linarith only [ht, coefficient_sum_positive]

end
end SGrid
