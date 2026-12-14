import Mathlib

namespace Conjectures.Goldbach.Anon12Factor_aux

open Finset
open scoped Classical
noncomputable section

def afPowers (N : ℕ) : Finset ℕ := (Icc 1 N).filter fun d => IsPrimePow d ∧ ¬d.Prime

lemma afPowers_cover (N : ℕ) : afPowers N ⊆
    ((Icc 1 N) ×ˢ (Icc 1 N)).image (fun z : ℕ × ℕ => z.1^2*z.2^3) := by
  intro d hd
  obtain ⟨hm,hpow,hnp⟩ := mem_filter.mp hd
  obtain ⟨hd1,hdN⟩ := mem_Icc.mp hm
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
  have hk' : k ≠ 1 := by rintro rfl; exact hnp (by simpa using hp)
  obtain ⟨r,s,he⟩ : ∃ r s : ℕ, r*2 + s*3 = k := by
    by_cases he : k % 2 = 0
    · exact ⟨k/2,0,by omega⟩
    · exact ⟨(k-3)/2,1,by omega⟩
  have hle (u : ℕ) (hu : u ≤ k) : p^u ∈ Icc 1 N :=
    mem_Icc.mpr ⟨pow_pos hp.pos _,(Nat.pow_le_pow_right hp.pos hu).trans hdN⟩
  exact mem_image.mpr ⟨(p^r,p^s),mem_product.mpr ⟨hle r (by omega),hle s (by omega)⟩,
    by simp only [← pow_mul,← pow_add,he]⟩

lemma afPowers_converge : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (D : Finset ℕ), D ⊆ afPowers N →
    (∑ d ∈ D, Real.log d / (d:ℝ)^(3/4:ℝ)) ≤ C := by
  let f := fun d : ℕ => 1 / (d:ℝ)^(5/4:ℝ)
  let g := fun d : ℕ => 1 / (d:ℝ)^(15/8:ℝ)
  have hf (d : ℕ) : 0 ≤ f d := by unfold f; positivity
  have hg (d : ℕ) : 0 ≤ g d := by unfold g; positivity
  have hf' : Summable f := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hg' : Summable g := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine ⟨8 * ((∑' x, f x) * (∑' y, g y)),mul_nonneg (by norm_num)
    (mul_nonneg (tsum_nonneg hf) (tsum_nonneg hg)),?_⟩
  intro N D hD
  have bound (d : ℕ) (hd : d ∈ D) :
      Real.log d / (d:ℝ)^(3/4:ℝ) ≤ 8 * (1 / (d:ℝ)^(5/8:ℝ)) := by
    have hd' : 0 < d := (mem_Icc.mp (mem_filter.mp (hD hd)).1).1
    have hr : (0:ℝ) < d := by positivity
    rw [div_le_iff₀ (by positivity)]
    refine (Real.log_le_rpow_div hr.le (show (0:ℝ) < 1/8 by norm_num)).trans ?_
    rw [show (3/4:ℝ) = 1/8 + 5/8 by norm_num, Real.rpow_add hr]
    apply le_of_eq
    field_simp
  refine (sum_le_sum bound).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let A := Icc 1 N
  have he : (∑ x ∈ A, f x) * (∑ y ∈ A, g y) ≤ (∑' x, f x) * (∑' y, g y) :=
    mul_le_mul (hf'.sum_le_tsum A (fun d _ => hf d)) (hg'.sum_le_tsum A (fun d _ => hg d))
      (sum_nonneg fun d _ => hg d) (tsum_nonneg hf)
  refine le_trans ?_ he
  refine (sum_le_sum_of_subset_of_nonneg (hD.trans (afPowers_cover N))
    (fun _ _ _ => by positivity)).trans ?_
  refine (sum_image_le_of_nonneg (by intros; positivity)).trans ?_
  rw [sum_product, sum_mul]
  refine sum_le_sum fun x hx => ?_
  rw [mul_sum]
  refine sum_le_sum fun y hy => le_of_eq ?_
  unfold f g
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (Nat.cast_nonneg x),← Real.rpow_natCast_mul (Nat.cast_nonneg y),
      div_mul_div_comm]
  norm_num

end
end Conjectures.Goldbach.Anon12Factor_aux
