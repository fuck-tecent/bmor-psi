import Conjectures.Goldbach.Ogp12SmallPrimes.Angular
import Conjectures.Goldbach.Ogp12SmallPrimes.EulerBridge
import Conjectures.Goldbach.Ogp12SmallPrimes.Strip

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Filter Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardIdealAnalytic MaynardRiesz MaynardHeckeBoundary MaynardFiniteRay
open scoped Classical nonZeroDivisors
noncomputable section

def InverseFamily : Prop := ∀ k : ℕ, ∃ (B p : ℕ) (C : ℕ → ℝ), (∀ i, 0 < C i) ∧
  ∀ᶠ X : ℝ in atTop, ∀ (D : ℕ) [NeZero D], B ≤ D → (D : ℝ) ≤ Real.log X ^ k →
    ∀ d : Ideal (𝓞 (ImagQuad D)), d ≠ 0 → (d.absNorm : ℝ) ≤ Real.log X ^ k →
    ∀ χ : MulChar (𝓞 (ImagQuad D) ⧸ d) ℂ, ∀ m : ℤ, |(m : ℝ)| ≤ Real.log X ^ k →
    ∀ ξ : Ideal (𝓞 (ImagQuad D)) →*₀ ℂ, AngularRealizes χ (imagQuadMode D m) ξ →
      InverseControl ξ C (Real.log X ^ p)

lemma convolution_scale {X : ℝ} (hx : 0 < X) {N r : ℕ} (hn : (N : ℝ) ≤ X) (hr : 1 ≤ r) :
    ((N / r : ℕ) : ℝ) ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) ≤ (r : ℝ) ^ (-(3 / 4 : ℝ)) * X := by
  have hr0 : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hdiv : ((N / r : ℕ) : ℝ) ≤ X / r := (le_div_iff₀ hr0).mpr
    ((show ((N / r : ℕ) : ℝ) * (r : ℝ) ≤ N by exact_mod_cast Nat.div_mul_le_self N r).trans hn)
  refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hdiv
    (by norm_num : (0 : ℝ) ≤ 3 / 4)) (by positivity : 0 ≤ X ^ (1 / 4 : ℝ))).trans_eq ?_
  rw [Real.div_rpow hx.le hr0.le, Real.rpow_neg hr0.le, div_eq_mul_inv, mul_comm _ (_ : ℝ)⁻¹,
    mul_assoc, ← Real.rpow_add hx]; norm_num

theorem angular_of_inverse (hf : InverseFamily) : AngularSaving := by
  intro k j
  obtain ⟨B, p, C, hC, he⟩ := hf k
  obtain ⟨A, hA, hmass⟩ := bridge_mass
  refine ⟨B, ?_⟩
  filter_upwards [he, sharp_layer_bound hC p (j + 1), eventually_gt_atTop 0, log_large A]
    with X hX hs hx hL
  intro D _ hb hdX N hn d hd hdx χ m hm ξ hξ
  have hl := hA.trans_le hL
  have hbound : ∀ I, ‖ξ I‖ ≤ 1 := hξ.norm_le hd (imagQuadMode_good D m)
  have hc := hX D hb hdX d hd hdx χ m hm ξ hξ
  have hsharp := hs (ImagQuad D) (imagQuad_finrank D) ξ hbound hc
  rw [sum_idealBall_natMu, sum_Icc_qNatMuCoeff_eq_conv ξ ξ N]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ Icc 1 N, (‖qConvBridge ξ ξ r‖ * (r : ℝ) ^ (-(3 / 4 : ℝ))) *
        (X / Real.log X ^ (j + 1)) := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨hr, hr'⟩ := mem_Icc.mp hr
      have hn1 : 1 ≤ N / r := (Nat.le_div_iff_mul_le hr).mpr (by simpa)
      have hnx : ((N / r : ℕ) : ℝ) ≤ X := (Nat.cast_le.mpr (Nat.div_le_self N r)).trans hn
      rw [norm_mul, mul_assoc, ← mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((hsharp _ (Nat.one_le_cast.mpr hn1) hnx).trans
        (div_le_div_of_nonneg_right (convolution_scale hx hn hr) (by positivity))) (norm_nonneg _)
    _ ≤ Real.log X * (X / Real.log X ^ (j + 1)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ((hmass _ (imagQuad_finrank D) ξ hbound N).trans hL)
        (by positivity)
    _ = _ := by rw [pow_succ]; field_simp

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
