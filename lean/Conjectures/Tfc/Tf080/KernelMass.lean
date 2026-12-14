import Conjectures.Tfc.Tf080.KernelReduce
import Conjectures.Tfc.Tf080.KernelLimit
import Conjectures.Tfc.Tf080.KernelInt

open MeasureTheory Filter Real Topology Set TfcTf000.AlphaZero Tf086LocalProof.DotSpherical
namespace TF080

theorem K_mass :
    Tendsto (fun a : ℝ => ((∫ d, K a d)-1)/a) (𝓝[>] 0) (𝓝 (-mellinConst/2)) := by
  have hf : firstCoefficient 3 = physicalKappa := by
    unfold firstCoefficient kernelMassFactor physicalKappa
    simp only [Nat.cast_ofNat,mul_comm (Real.Gamma (3 / 2)) _]
  have h0 : (∫ u in Ioo (0:ℝ) 1, rest 0 u) = 2*log 2-π/2 := by
    rw [← kernelInt,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    simp only [rest,add_zero,zero_sub,neg_div,Real.rpow_neg_one]
  have hq := kernelMassFactor_first_order (N:=3) (by decide)
  have hm := (kernelMassFactor_tendsto_zero (N:=3) (by decide)).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have ht : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ((hq.add (hm.mul rest_lim)).add_const 1).div (ht.const_sub 1) (by norm_num)
  rw [hf,h0,sub_zero,div_one,one_mul,show physicalKappa + (2*log 2-π/2) + 1 =
    -mellinConst/2 by linarith only [kappa_mellin_identity]] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with a ha hb
  have ha' : 0<a := ha
  have hn : 0<1-a := by linarith
  simp only [Pi.div_apply,K_eval ha' hb.le]
  field_simp
  ring

end TF080
