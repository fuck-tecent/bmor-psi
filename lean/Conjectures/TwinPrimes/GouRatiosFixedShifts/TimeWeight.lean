import Conjectures.TwinPrimes.GouRatiosFixedShifts.FourierSum
import Conjectures.TwinPrimes.GouRatiosFixedShifts.LobeModel

open scoped Topology FourierTransform SchwartzMap ContDiff
open Complex Real MeasureTheory Set
namespace GouFixed.Detector
noncomputable section

def packet (h m : ℕ) : 𝓢(ℝ, ℂ) :=
  let f (t:ℝ) : ℂ := lobe h m t
  have hs : HasCompactSupport f := HasCompactSupport.intro
    (K:=Icc ((h:ℝ)-1/3) ((h:ℝ)+1/3)) isCompact_Icc (fun t ht => by
      have he : lobe h m t = 0 := by
        by_contra hn
        exact ht (supp_lobe h m hn)
      simp [f,he])
  hs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp (smooth_iter (smooth_seed h m) m))

def timePacket (h m : ℕ) : 𝓢(ℝ, ℂ) := 𝓕⁻ (packet h m)

theorem timePacket_fourier (h m : ℕ) (v : ℝ) :
    𝓕 (timePacket h m : ℝ → ℂ) v = lobe h m v := by
  change (𝓕 (𝓕⁻ (packet h m)) : 𝓢(ℝ,ℂ)) v = _
  rw [FourierTransform.fourier_fourierInv_eq]
  rfl

def weight (h m : ℕ) (t : ℝ) := timePacket h m t + timePacket h m (-t)

theorem weight_even (h m : ℕ) (t:ℝ) : weight h m (-t)=weight h m t := by
  simp only [weight,neg_neg,add_comm]

theorem weight_integrable (h m : ℕ) : Integrable (weight h m) :=
  (timePacket h m).integrable.add (timePacket h m).integrable.comp_neg

private lemma evenized_fourier (q : 𝓢(ℝ,ℂ)) (v:ℝ) :
    𝓕 (fun t:ℝ => q t+q (-t)) v = 𝓕 (q : ℝ→ℂ) v + 𝓕 (q : ℝ→ℂ) (-v) := by
  let r : 𝓢(ℝ,ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E:=ℝ)) q
  change (𝓕 (q+r) : 𝓢(ℝ,ℂ)) v = _
  rw [FourierTransform.fourier_add]
  change 𝓕 (q:ℝ→ℂ) v + 𝓕 (fun x:ℝ => q (-x)) v = _
  rw [← Real.fourierInv_eq_fourier_comp_neg, Real.fourierInv_eq_fourier_neg]

theorem weight_spectrum {h m : ℕ} (hh : 0 < h) {v : ℝ} (hv : 0 ≤ v) :
    CosineMellin.spectrum (weight h m) v = lobe h m v := by
  rw [CosineMellin.spectrum_eq_fourier (weight_integrable h m) (weight_even h m)]
  change 𝓕 (fun t : ℝ => timePacket h m t + timePacket h m (-t)) v = _
  rw [
    evenized_fourier, timePacket_fourier, timePacket_fourier]
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hneg : lobe h m (-v)=0 := deriv_vanish (lt_abs.mpr (.inr (by linarith)))
  simp [hneg]

theorem weight_mean_zero {h m : ℕ} (hh : 0 < h) :
    ∫ t in Ioi (0:ℝ), weight h m t = 0 := by
  have H := weight_spectrum (m:=m) hh (v:=0) le_rfl
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have h0 : lobe h m 0=0 := deriv_vanish (lt_abs.mpr (.inr (by linarith)))
  rw [h0, Complex.ofReal_zero] at H
  unfold CosineMellin.spectrum at H
  change (∫ t in Ioi (0:ℝ), weight h m t*Complex.exp (_*t*(0:ℂ)))+
    (∫ t in Ioi (0:ℝ), weight h m t*Complex.exp (_*t*(0:ℂ)))=0 at H
  simp only [mul_zero,Complex.exp_zero,mul_one] at H
  linear_combination H/2

private lemma iter_cast (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    iteratedDeriv m (fun x=> (f x:ℂ)) = fun x=> ((iteratedDeriv m f x:ℝ):ℂ) := by
  induction m with
  | zero => simp only [iteratedDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext x
    exact (((smooth_iter hf m).differentiable (by simp) x).hasDerivAt.ofReal_comp).deriv

private def seedC (h m : ℕ) (x : ℝ) : ℂ := seed h m x
private lemma seedC_int (h m k : ℕ) : Integrable (iteratedDeriv k (seedC h m)) := by
  have hcast : iteratedDeriv k (seedC h m) = fun t => ((iteratedDeriv k (seed h m) t : ℝ):ℂ) :=
    iter_cast _ (smooth_seed h m) k
  rw [hcast]
  have hc : Continuous (fun t => ((iteratedDeriv k (seed h m) t : ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp (smooth_iter (smooth_seed h m) k).continuous
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K:=Icc ((h:ℝ)-1/3) ((h:ℝ)+1/3)) isCompact_Icc
  intro t ht
  rw [deriv_vanish,Complex.ofReal_zero]
  by_contra! he
  obtain ⟨_,_⟩ := abs_le.mp he
  exact ht ⟨by linarith,by linarith⟩

private lemma packet_fourier_deriv (h m : ℕ) (t:ℝ) :
    timePacket h m t = (2*(Real.pi:ℂ)*I*((-t:ℝ):ℂ))^m * 𝓕 (seedC h m) (-t) := by
  have hs : ContDiff ℝ ∞ (seedC h m) := Complex.ofRealCLM.contDiff.comp (smooth_seed h m)
  have hft := Real.fourier_iteratedDeriv (f:=seedC h m) (N:=(⊤:ℕ∞)) (n:=m) hs
    (fun k _ => seedC_int h m k) le_top
  have heq : (packet h m : ℝ→ℂ) = iteratedDeriv m (seedC h m) := (iter_cast _ (smooth_seed h m) m).symm
  rw [show timePacket h m t = 𝓕⁻ (packet h m : ℝ→ℂ) t from congrFun (SchwartzMap.fourierInv_coe (packet h m)) t]
  rw [Real.fourierInv_eq_fourier_neg,heq]
  exact congrFun hft (-t)

theorem timePacket_small (h m : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ t:ℝ, ‖timePacket h m t‖ ≤ C*|t|^m := by
  let q := seedC h m
  let C := (2*Real.pi)^m * (∫ x, ‖q x‖)
  have hC : 0≤C := mul_nonneg (by positivity) (integral_nonneg (fun _=>norm_nonneg _))
  refine ⟨C+1,by linarith,fun t=>?_⟩
  rw [packet_fourier_deriv]
  simp only [norm_mul,norm_pow, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_neg]
  have hn := Real.norm_fourier_le_integral_norm q (-t)
  calc _ ≤ ((2*Real.pi)*|t|)^m * (∫ x, ‖q x‖) := by gcongr
       _ = C*|t|^m := by dsimp [C]; rw [mul_pow]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end
end GouFixed.Detector
