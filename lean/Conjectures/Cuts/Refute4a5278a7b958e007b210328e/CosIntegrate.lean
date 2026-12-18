import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.CosTrace

open scoped Classical
open MeasureTheory Set Filter Real
noncomputable section
namespace Shift18.CosGrid

lemma tile_sum (P B : ℝ) (hB : 0 < B) (f : ℝ → ℂ)
    (hf : Continuous f) (h0 : ∀ x : ℝ, 7 < |x| → f x = 0) :
    (∫ σ in seg, ∑ k ∈ s P B, f (pt P B σ k)) = (B:ℂ)*(2*∫ x, f x) := by
  have hpi : (0:ℝ) ≤ 2*π := by positivity
  have hpt (k : ℤ) : Continuous (fun σ => f (pt P B σ k)) :=
    hf.comp (by unfold pt;fun_prop)
  have ht (k : ℤ) : pt P B (2*π) k ≤ pt P B 0 k := by
    unfold pt
    exact sub_le_sub_left (div_le_div_of_nonneg_right hpi hB.le) _
  have hi (k : ℤ) : Integrable ((tile P B k).indicator f) := by
    unfold tile
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he (k : ℤ) :
      (∫ σ in seg, f (pt P B σ k)) = (B:ℂ) * ∫ x, (tile P B k).indicator f x := by
    unfold seg tile pt
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hpi,
      intervalIntegral.integral_comp_sub_div f hB.ne', Complex.real_smul,
      intervalIntegral.integral_of_le (show base P B k - 2*π / B ≤ base P B k - 0 / B from ht k), integral_indicator measurableSet_Ioc]
  have hv (x : ℝ) : (∑ k ∈ s P B, (tile P B k).indicator f x) = 2*f x := by
    by_cases hx : |x| ≤ 7
    · rw [show (∑ k ∈ s P B, (tile P B k).indicator f x) =
          ∑ k ∈ (s P B).filter (fun k => x ∈ tile P B k), f x by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ => by simp only [Set.indicator]]
      rw [Finset.sum_const,tile_twice P B x hB hx]
      simp [two_mul]
    · simp [Set.indicator, h0 x (lt_of_not_ge hx)]
  rw [integral_finsetSum (μ := volume.restrict seg) (s P B) (f := fun k σ => f (pt P B σ k)) (fun k _ =>
    (hpt k).integrableOn_Icc)]
  simp_rw [he]
  rw [←Finset.mul_sum,←integral_finsetSum (s P B) (fun k _ => hi k)]
  simp_rw [hv]
  rw [integral_const_mul]

lemma wave_term (P B L σ : ℝ) (hB : 0 < B) (k : ℤ) :
    e (4*σ)*((g (pt P B σ k + 0):ℂ)*e (L*pt P B σ k)) =
    e (-4*P)*((g (pt P B σ k):ℂ)*e ((L-4*B)*pt P B σ k)) := by
  have hw := phase P B σ hB k
  let x := pt P B σ k
  have h1 : 4*σ+L*x = -4*P + (L-4*B)*x + (2*(k:ℝ)+1)*(2*π) := by
    unfold x;linarith
  have h2 : e (4*σ)*e (L*x) = e (-4*P)*e ((L-4*B)*x) := by
    unfold e
    rw [←Complex.exp_add,←Complex.exp_add,←mul_add,←mul_add,←Complex.ofReal_add,
      ←Complex.ofReal_add,h1,Complex.ofReal_add,mul_add,Complex.exp_add]
    have ht : Complex.I * (((2*(k:ℝ)+1)*(2*π):ℝ):ℂ) =
        (↑(2*k+1:ℤ):ℂ) * (2*(π:ℂ)*Complex.I) := by
      push_cast; ring
    rw [ht,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [add_zero,mul_left_comm, mul_left_comm (e (-4*P)), h2]

lemma flat (P B L : ℝ) (hB : 0 < B) :
    (∫ σ in seg, e (4*σ)*sumG P B L 0 σ) =
    e (-4*P)*((B:ℂ)*(2*wave (fun _ => 1) 0 (L-4*B))) := by
  let f := fun x => (g x:ℂ)*e ((L-4*B)*x)
  have hc : Continuous f :=
    (Complex.continuous_ofReal.comp g_cont).mul (e_cont.comp (by fun_prop))
  have he (x : ℝ) (hx : 7 < |x|) : f x = 0 := by
    simp only [f,g_zero (by linarith [a_bounds.2] : a ≤ |x|),Complex.ofReal_zero,zero_mul]
  have hs (σ : ℝ) : e (4*σ)*sumG P B L 0 σ =
      e (-4*P)*∑ k ∈ s P B, f (pt P B σ k) := by
    rw [sumG,Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => wave_term P B L σ hB k)
  have hw : wave (fun _ => 1) 0 (L-4*B) = ∫ x, f x := by
    simp [wave,f]
  simp_rw [hs]
  rw [integral_const_mul,tile_sum P B hB f hc he,hw]

end Shift18.CosGrid
