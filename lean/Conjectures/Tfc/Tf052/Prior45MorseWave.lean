import Conjectures.Tfc.Tf052.Prior45MorseBase

-- Apply the bounded relative waves of Tf011SmoothTests to a local density quotient.
noncomputable section
namespace TF45
open N11.Morse MeasureTheory TfcTf000 TfcTf000.CriticalProfile TfcTf000.AlphaZero Filter Topology

theorem waveQ {P : Parameters} (hp : P.IsAdmissible) (hq : P.q = 2*P.p)
    {U h : Profile P.N} (hu : AdmissibleFunction P U) (hn : NonzeroAE U)
    (H : AEMeasurable h volume) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ᵐ x ∂volume, |h x| ≤ B)
    (L : MorseQ P.p P.alpha (absPow P.p U)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), let z := wave P U h (Real.sqrt t);
                         AdmissibleFunction P z ∧ NonzeroAE z ∧
                           densityRestoringQuotient P.p (absPow P.p z) P.alpha ≤
                             densityRestoringQuotient P.p (absPow P.p U) P.alpha := by
  obtain ⟨δ,hδ,hL⟩ := L
  have hw : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1/(2*(B+1)) :=
    continuous_abs.continuousAt.eventually (gt_mem_nhds (by rw [abs_zero]; positivity))
  let F := absPow P.p U
  let a := absPow (2/P.p) F
  have hp0 := hp.p_pos
  have hm : MemLp F (ENNReal.ofReal (2/P.p)) (lebesgue P.N) :=
    memLp_absPow hp0 (by simpa only [ENNReal.ofReal_ofNat] using hu.1)
  have hi : Integrable a volume := by
    simpa only [a,absPow,lebesgue,Real.norm_eq_abs,ENNReal.toReal_ofReal (by positivity : 0 ≤ 2/P.p)]
      using! hm.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  have hd := (power hi (fun _ => Real.rpow_nonneg (abs_nonneg _) _) H hB hb (2/P.p)).1.self_of_nhds
  have h0 : I volume a h (2/P.p) 0 = localLq (2/P.p) F := by
    simp only [I,zero_mul,add_zero,Real.one_rpow,mul_one,localLq,a,lebesgue]
  have hmid := hd.continuousAt.tendsto
  rw [h0] at hmid
  have hmid' := (hmid.sub_const (localLq (2/P.p) F)).abs
  rw [sub_self,abs_zero] at hmid'
  let D := massL2 (fun x => F x*h x)
  have ht : Tendsto (fun t : ℝ => t^2*D) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id (x:=𝓝 (0:ℝ))).pow 2).mul_const D
  have hs : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  suffices hmain : ∀ᶠ t in 𝓝 (0:ℝ), let z := wave P U h t;
      AdmissibleFunction P z ∧ NonzeroAE z ∧
      densityRestoringQuotient P.p (absPow P.p z) P.alpha ≤
        densityRestoringQuotient P.p (absPow P.p U) P.alpha from hs.eventually hmain
  filter_upwards [hw,ht.eventually (gt_mem_nhds hδ),hmid'.eventually (gt_mem_nhds hδ)] with t h1 h2 h3
  let z := wave P U h t
  obtain ⟨⟨hz,hz0⟩,_,hz'⟩ := trial hp0 hu hn H hB hb h1
  refine ⟨hz,hz0,hL _ (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    (memLp_absPow hp0 (by simpa only [ENNReal.ofReal_ofNat] using hz.1))
    (density_memLp_two hp hz hq.ge) ?_ ?_⟩
  · refine lt_of_eq_of_lt ?_ h2
    unfold D massL2
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hz'] with x hx
    simp only [Pi.sub_apply,F,absPow,hx,sq_abs]
    ring
  · have he : localLq (2/P.p) (absPow P.p z) = I volume a h (2/P.p) t := by
      apply integral_congr_ae
      filter_upwards [hz',hb] with x hx hy
      have hpos : 0 ≤ 1+t*h x := by
        have hu' : |t| * B < 1 := by
          have hx' := (lt_div_iff₀ (by positivity : 0 < 2*(B+1))).mp h1
          nlinarith [abs_nonneg t]
        have hw' := (mul_le_mul_of_nonneg_left hy (abs_nonneg t)).trans_lt hu'
        rw [←abs_mul] at hw'
        linarith [(abs_lt.mp hw').1]
      change abs (|z x|^P.p) ^ (2/P.p) = |F x|^(2/P.p)*(1+t*h x)^(2/P.p)
      rw [show |z x|^P.p = F x * (1+t*h x) from hx,abs_mul,abs_of_nonneg hpos,
        Real.mul_rpow (abs_nonneg _) hpos]
    rw [he]
    exact h3
end TF45
