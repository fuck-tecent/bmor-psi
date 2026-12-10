import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.SplitKernel
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.KernelEstimate

open Finset Set Real
namespace IwaniecShift

theorem discrete_kernel_split : ∃ C : ℝ, 0 < C ∧ ∀ (upper : Bool) (m k n : ℕ) (L : ℝ),
    2 ≤ m → m ≤ k → k ≤ n → Real.log n < L →
    (upper = false → 1 ≤ sieveCoordinate L n) →
    let W (t : ℝ) := profile upper (sieveCoordinate L t) / Real.sqrt (L-Real.log t)
    (∑ p ∈ Finset.Ioc m n, primeDensity p*W p) ≤
      (19/20:ℝ) / ((1+(sieveCoordinate L n)^2)*Real.sqrt L) +
        C / Real.log m * W k + C / Real.log k * W n := by
  obtain ⟨C,hC,hQ⟩ := prime_kernel_split
  refine ⟨C,hC,?_⟩
  intro upper m k n L hm hmk hkn hn ha
  have hmn := hmk.trans hkn
  have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hml := Real.log_pos hm'
  have hln := Real.log_le_log (zero_lt_one.trans hm') (by exact_mod_cast hmn : (m:ℝ)≤n)
  have hL := (hml.trans_le hln).trans hn
  have hc : ContinuousOn (profile upper) (Set.Ioi 0) := by
    intro v hv
    have hv' : 0 < v := hv
    apply ContinuousAt.continuousWithinAt
    cases upper
    · change ContinuousAt (fun v : ℝ => 1/v^2) v
      fun_prop (disch := positivity)
    · change ContinuousAt (fun v : ℝ => 1/max 2 (v^2)) v
      fun_prop (disch := exact (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left ..)).ne')
  have hmon : AntitoneOn (profile upper) (Set.Ioi 0) := by
    intro x hx y hy hxy
    have h : x^2 ≤ y^2 := by gcongr; exact hx.le
    cases upper <;> simp only [profile,Bool.false_eq_true,ite_false,ite_true]
    · exact one_div_le_one_div_of_le (sq_pos_of_pos hx) h
    · exact one_div_le_one_div_of_le (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left ..)) (max_le_max_left _ h)
  have hp (v : ℝ) (hv : 0<v) : 0 ≤ profile upper v := by
    cases upper <;> simp only [profile,Bool.false_eq_true,ite_false,ite_true]
    · positivity
    · exact one_div_nonneg.mpr ((by norm_num : (0:ℝ) ≤ 2).trans (le_max_left ..))
  have h := hQ m k n L (profile upper) hm hmk hkn hn hc hmon hp
  dsimp only at h ⊢
  apply h.trans (add_le_add (add_le_add _ le_rfl) le_rfl)
  let u := sieveCoordinate L n
  let b := sieveCoordinate L m
  have hub : u ≤ b := Real.sqrt_le_sqrt
    (sub_le_sub_right (div_le_div_of_nonneg_left hL.le hml hln) _)
  have H := kernel_contraction (u:=u) (b:=b) (Real.sqrt_nonneg _) hub
  have HK : (∫ v in u..b, profile upper v / Real.sqrt (1+v^2)) ≤ (19/20:ℝ)/(1+u^2) := by
    cases upper with
    | false =>
      apply le_trans _ (H.1 (ha rfl))
      apply le_of_eq
      apply intervalIntegral.integral_congr; intro x _; change (1/x^2)/_ = 1/(x^2*Real.sqrt (1+x^2))
      ring
    | true =>
      apply le_trans _ H.2
      apply le_of_eq
      apply intervalIntegral.integral_congr; intro x _; change (1/max 2 (x^2))/_ = 1/(max 2 (x^2)*Real.sqrt (1+x^2))
      ring
  exact (div_le_div_of_nonneg_right HK (Real.sqrt_nonneg L)).trans_eq (div_div ..)

end IwaniecShift
