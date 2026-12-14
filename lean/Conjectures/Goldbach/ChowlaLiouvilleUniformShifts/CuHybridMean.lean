import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuWt

/-! Hybrid means with a finite exceptional set on a short interval. -/
open MeasureTheory Finset Filter
open scoped Classical
noncomputable section
namespace CU.MA.Hybrid

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem pointwise (A B : ι → ℝ) (Bad : Finset ι) {q : ℕ} (hq : Bad.card ≤ q)
    {δ V W t : ℝ} (hδ : 0 ≤ δ) (hW : 0 ≤ W) (hb : ∀ i, 0 ≤ B i)
    (hgood : ∀ i, i ∉ Bad ∨ V ≤ |t| → A i ≤ δ)
    (hbad : ∀ i ∈ Bad, |t| ≤ V → A i * B i ≤ W) :
    (∑ i, A i * B i) ≤ δ * (∑ i, B i) +
      (Set.Icc (-V) V).indicator (fun _ => (q:ℝ) * W) t := by
  rw [mul_sum]
  by_cases ht : |t| ≤ V
  · rw [Set.indicator_of_mem (show t ∈ Set.Icc (-V) V from abs_le.mp ht)]
    have hw : (∑ i : ι, if i ∈ Bad then W else 0) ≤ (q:ℝ)*W := by
      rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hW
    refine le_trans ?_ (add_le_add le_rfl hw)
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split
    · rename_i hi
      exact (hbad i hi ht).trans (le_add_of_nonneg_left (mul_nonneg hδ (hb i)))
    · rename_i hi
      rw [add_zero]
      exact mul_le_mul_of_nonneg_right (hgood i (.inl hi)) (hb i)
  · rw [Set.indicator_of_notMem (show t ∉ Set.Icc (-V) V from mt abs_le.mpr ht),add_zero]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (hgood i (.inr (le_of_not_ge ht))) (hb i)

theorem mean (A B : ι → ℝ → ℝ) (Bad : Finset ι) {q : ℕ} (hq : Bad.card ≤ q)
    {T δ V W φ K X : ℝ} (hφ : 0 < φ) (hδ : 0 ≤ δ) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ i, Continuous (B i))
    (hb : ∀ i t, 0 ≤ B i t)
    (hgood : ∀ i t, |t| ≤ T → i ∉ Bad ∨ V ≤ |t| → A i t ≤ δ)
    (hbad : ∀ i ∈ Bad, ∀ t, |t| ≤ V → A i t * B i t ≤ W)
    (hls : (∑ i, ∫ t in Set.Icc (-T) T, B i t) ≤ φ * K * T / X) :
    on (fun t => φ⁻¹ * ∑ i, A i t * B i t) T ≤
      δ * (K*T/X) + φ⁻¹ * ((q:ℝ) * ((2*V)*W)) := by
  let g := (Set.Icc (-V) V).indicator (fun _ => (q:ℝ) * W)
  have hconst : IntegrableOn (fun _ : ℝ => (q:ℝ) * W) (Set.Icc (-V) V) volume :=
    continuous_const.integrableOn_Icc
  have hg : Integrable g volume := hconst.integrable_indicator measurableSet_Icc
  have hgn : 0 ≤ᵐ[volume] g := Eventually.of_forall fun t =>
    Set.indicator_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg q) hW) t
  have hcost : (∫ t in Set.Icc (-T) T, g t) ≤ (q:ℝ)*((2*V)*W) := by
    refine (setIntegral_le_integral hg hgn).trans_eq ?_
    unfold g
    rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
      Real.volume_real_Icc_of_le (show -V ≤ V by linarith)]
    ring
  have hf : IntegrableOn (fun t => ∑ i, A i t * B i t) (Set.Icc (-T) T) volume :=
    (continuous_finsetSum _ (fun i _ => (hA i).mul (hB i))).integrableOn_Icc
  have hr : IntegrableOn (fun t => δ * ∑ i, B i t) (Set.Icc (-T) T) volume :=
    (continuous_const.mul (continuous_finsetSum _ (fun i _ => hB i))).integrableOn_Icc
  have hi : (∫ t in Set.Icc (-T) T, ∑ i, A i t * B i t) ≤
      δ * (φ * K * T / X) + (q:ℝ)*((2*V)*W) := by
    refine le_trans (setIntegral_mono_on hf (hr.add hg.integrableOn) measurableSet_Icc ?_) ?_
    · intro t ht
      exact pointwise (fun i => A i t) (fun i => B i t) Bad hq hδ hW (fun i => hb i t)
        (fun i => hgood i t (abs_le.mpr ht)) (fun i hi => hbad i hi t)
    simp only [Pi.add_apply]
    rw [integral_add hr hg.integrableOn,integral_const_mul,
      integral_finsetSum _ (f := B) (fun i _ => (hB i).integrableOn_Icc)]
    exact add_le_add (mul_le_mul_of_nonneg_left hls hδ) hcost
  rw [on,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ φ⁻¹)).trans_eq ?_
  rw [mul_add]
  congr 1
  field_simp

theorem trivial_pay {L X C T : ℝ} (hL : 16 ≤ L) (hT : 0 ≤ T) (hX : 0 ≤ X) :
    16 * (L^(2*C+9) * T / X) ≤ L^(2*C+10) * T / X := by
  have hLp : 0 < L := by linarith
  calc
    _ ≤ L * (L^(2*C+9) * T / X) := mul_le_mul_of_nonneg_right hL (by positivity)
    _ = _ := by
      rw [show 2*C+10 = 1+(2*C+9) by ring,Real.rpow_add hLp 1 (2*C+9),Real.rpow_one]
      ring

theorem saving_pay {L X R C A1 D : ℝ} (hL : 16 ≤ L) (hR : 0 ≤ R) (hX : 0 ≤ X) :
    L^(-(D+A1+2*C+20)) * (L^(2*C+9) * (R * L^A1) / X) ≤ (L^(-D)*R/X)/2 := by
  have hLp : 0 < L := by linarith
  have hs : 2 * L^(-D-11) ≤ L^(-D) := by
    calc
      _ ≤ L * L^(-D-11) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = L^(1+(-D-11)) := by rw [Real.rpow_add hLp,Real.rpow_one]
      _ ≤ L^(-D) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc
    _ = (L^(-(D+A1+2*C+20)) * L^(2*C+9) * L^A1) * R / X := by ring
    _ = L^(-D-11)*R/X := by
      rw [← Real.rpow_add hLp,← Real.rpow_add hLp,show -(D+A1+2*C+20)+(2*C+9)+A1 = -D-11 by ring]
    _ = ((2 * L^(-D-11))*R/X)/2 := by ring
    _ ≤ _ := by gcongr

theorem log_le (A1 : ℝ) :
    ∀ᶠ H : ℕ in atTop, Real.log (H:ℝ)^A1 ≤ H := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually ((isLittleO_log_rpow_rpow_atTop A1 (show (0:ℝ)<1 by norm_num)).bound
    (show (0:ℝ)<1 by norm_num)), eventually_ge_atTop 1] with H h hH
  have hl := Real.log_nonneg (show (1:ℝ) ≤ H by exact_mod_cast hH)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hl A1),Real.rpow_one,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) H),one_mul] using h

end CU.MA.Hybrid
end
