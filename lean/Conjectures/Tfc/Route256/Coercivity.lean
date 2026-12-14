import Conjectures.Tfc.Route256.MinimizingSequence
import Conjectures.Tfc.Tf000.LocalIntegrability
namespace GroundTilt
open TfcRoute251 MeasureTheory RedRadius
theorem minimum_energy_pos : 0 < minimumEnergy := by
  let K := CHLS * (4:ℝ)^(4/3:ℝ)
  have hK : 0 < K := mul_pos CHLS_pos (Real.rpow_pos_of_pos (by norm_num) _)
  let δ := ((9/4:ℝ)/K)^3/4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨w,hw,_⟩ := sequence_to_infimum
  apply lt_of_lt_of_le hδ
  refine le_csInf ⟨_,w 0,hw 0,rfl⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  have hc : 0 < TfcRoute251.CFun u := ((admissible_iff _).2 hu).localEnergy_pos params_ok
  have hp := hu.2.2.2
  unfold TfcRoute251.PFun at hp
  have hD : TfcRoute251.DFun u = 9/4*TfcRoute251.CFun u := by linarith
  have he : TfcRoute251.EFun u = TfcRoute251.CFun u/4 := by unfold TfcRoute251.EFun; linarith
  have h2 := hu.1
  have h4 := hu.2.1
  have hI := integral_mono (integrable_rpow_between (r := (9/4:ℝ)) (by norm_num) (by norm_num) h2 h4)
    ((integrable_sq_of_memLp h2).add (integrable_rpow_of_memLp (by norm_num : (0:ℝ)<4) h4))
    (fun x => rpow_le_sq_add_rpow (abs_nonneg (u x)) (by norm_num) (by norm_num))
  simp only [Pi.add_apply] at hI
  rw [integral_add (integrable_sq_of_memLp h2) (integrable_rpow_of_memLp (by norm_num : (0:ℝ)<4) h4)] at hI
  have hi : (∫ x, |u x|^(9/4:ℝ)) ≤ 4*TfcRoute251.CFun u := by
    unfold TfcRoute251.CFun
    linarith [show 0 ≤ ∫ x, |u x|^2 from integral_nonneg (fun _ => sq_nonneg _)]
  have hh := (hls_spec (density_mem h2 h4) (density_mem h2 h4)).2.1
  have hposI : 0 ≤ ∫ x, |u x|^(9/4:ℝ) := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  rw [←density_pair,hD,abs_of_nonneg (by positivity),norm_density h2 h4,mul_assoc,←sq,
    ← Real.rpow_natCast _ 2,←Real.rpow_mul hposI,show (2/3:ℝ)*((2:ℕ):ℝ) = 4/3 by norm_num] at hh
  have hm := Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg (u x)) _) hi (by norm_num : (0:ℝ) ≤ 4/3)
  rw [Real.mul_rpow (by norm_num) hc.le] at hm
  have hc4 : TfcRoute251.CFun u^(4/3:ℝ) = TfcRoute251.CFun u * TfcRoute251.CFun u^(1/3:ℝ) := by
    conv_rhs => lhs; rw [←Real.rpow_one (TfcRoute251.CFun u)]
    rw [←Real.rpow_add hc]; norm_num
  have hr : 9/4 ≤ K*(TfcRoute251.CFun u^(1/3:ℝ)) := by
    rw [hc4] at hm
    apply (mul_le_mul_iff_left₀ hc).mp
    dsimp only [K]
    nlinarith [mul_le_mul_of_nonneg_left hm CHLS_pos.le]
  have hdiv : (9/4:ℝ)/K ≤ TfcRoute251.CFun u^(1/3:ℝ) := (div_le_iff₀ hK).mpr (by simpa [mul_comm] using hr)
  have hh' := pow_le_pow_left₀ (show (0:ℝ) ≤ (9/4:ℝ)/K by positivity) hdiv 3
  have cub : (TfcRoute251.CFun u^(1/3:ℝ))^3 = TfcRoute251.CFun u := by
    rw [←Real.rpow_natCast _ 3,←Real.rpow_mul hc.le]; norm_num
  rw [cub] at hh'
  dsimp only [δ]
  linarith
end GroundTilt
