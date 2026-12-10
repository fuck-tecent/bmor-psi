import Conjectures.TwinPrimes.GouRatiosFixedShifts.TimeWeight

open scoped Topology SchwartzMap FourierTransform
open Complex Real Set MeasureTheory Filter
namespace GouFixed.Detector
noncomputable section

def weightSch (h m : ℕ) : 𝓢(ℝ,ℂ) := timePacket h m +
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E:=ℝ)) (timePacket h m)

lemma weightSch_apply (h m : ℕ) (x:ℝ) : weightSch h m x = weight h m x := rfl

lemma weight_mellin (h m : ℕ) {s:ℂ} (hs : 0<s.re) : MellinConvergent (weight h m) s := by
  let g := weightSch h m
  have ht : (g:ℝ → ℂ) =O[atTop] (fun x:ℝ => x ^ (-(s.re+1))) := by
    refine ((g.isBigO_cocompact_rpow (-(s.re+1))).mono atTop_le_cocompact).congr' .rfl ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simp [Real.norm_of_nonneg hx]
  have hb : (g:ℝ → ℂ) =O[𝓝[>] (0:ℝ)] (fun x:ℝ=>x^(-(0:ℝ))) := by
    simpa using (g.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  exact mellinConvergent_of_isBigO_rpow (g.continuous.locallyIntegrable.locallyIntegrableOn _) ht
    (by linarith : s.re < s.re+1) hb hs

lemma kernel_identity {h m : ℕ} (hh : 0 < h) {z : ℂ} (hz : 0<z.re) (hz1 : z.re<1) :
    GouLegendre.Cfun z * mellin (weight h m) (1-z) =
      Model.D z * mellin (fun u => (lobe h m u : ℂ)) z := by
  have hp : 0<(1-z).re := by simp; linarith
  have hs := (CompactMellin.compact_mellin_regular (lobe h m) (smooth_iter (smooth_seed h m) m).continuous _ _ (supp_lobe h m) z hz).1
  have e : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), CosineMellin.spectrum (weight h m) t = (lobe h m t : ℂ) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact weight_spectrum hh ht.le
  have hspec : MellinConvergent (CosineMellin.spectrum (weight h m)) z := by
    refine hs.congr ?_
    filter_upwards [e] with t ht
    rw [ht]
  have hid := CosineMellin.spectrum_mellin hz (weight_integrable h m).integrableOn
    (weight_mellin h m hp) hspec
  have hme : mellin (CosineMellin.spectrum (weight h m)) z = mellin (fun t => (lobe h m t:ℂ)) z := by
    apply integral_congr_ae
    filter_upwards [e] with t ht
    rw [ht]
  rw [Model.cfun_eq hz (by intro e; simp [e] at hz1), ← hme,hid]
  ring

theorem fixed_swap_integral {η x : ℝ} (hη : 0<η) (hη' : 2*η<1)
    {h m : ℕ} (hh : 0 < h) (hm : 0 < m)
    (hx : 1≤x) (hx' : x≤1+1/(8*((h:ℝ)+1))) :
    (1/(2*Real.pi):ℝ) • (∫ y:ℝ, let z := ((2*η:ℝ):ℂ)+(y:ℂ)*I
        (x:ℂ)^z * GouLegendre.Cfun z * mellin (weight h m) (1-z)) = seriesCoeff h := by
  rw [← model_lobe (by linarith : 0<2*η) hη' hh hm hx hx']
  congr 1
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  let z := ((2*η:ℝ):ℂ)+(y:ℂ)*I
  have hz : z.re=2*η := by simp [z]
  change (x:ℂ)^z * GouLegendre.Cfun z * _ = Model.D z * ((x:ℂ)^z * _)
  rw [mul_assoc, kernel_identity hh (by linarith : 0<z.re) (by linarith)]
  ring

end
end GouFixed.Detector
