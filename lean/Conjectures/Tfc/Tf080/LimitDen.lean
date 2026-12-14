import Conjectures.Tfc.Tf080.Limit

/- Adapted from the compactness and energy comparisons of
Tf082SmoothTests.Estimates (TF082.Seq.upper_sub and upper_join).
Keep the logarithmic denominator as a separate cost in the comparison. -/
open MeasureTheory Filter Topology Set
open TF082 TF082.Seq Tf086LocalProof.DotSpherical
open TF082Q (profile data scaled profile_regular)
noncomputable section
namespace TF080

def loss : ℝ := TF082Q.M trialBubble / 2 + 5
theorem loss_pos : 0 < loss := by
  have hm : 0 ≤ TF082Q.M trialBubble := integral_nonneg fun _ => sq_nonneg _
  unfold loss
  positivity

private theorem budget {K N R W T E G B A b t : ℝ} (ht : 0 < t)
    (hv : K + (R - N/2) / σ ≤ A)
    (hT : T < K+t) (hN : N-2*σ*t < E) (hR : G < R+σ*t)
    (hw : W + B ≤ T + (G - E/2)/σ) (hl : A - t*b/2 - t < W) :
    B < t * (b/2 + 5) := by
  have hσ := sigma_pos
  have hh : (G-E/2)/σ < (R-N/2)/σ + 2*t := by
    rw [div_lt_iff₀ hσ,add_mul,div_mul_cancel₀ _ hσ.ne']
    linarith only [hN,hR]
  linarith only [ht,hv,hT,hw,hh,hl]

set_option maxHeartbeats 900000 in
theorem denEventually {t : ℝ} {e : ℕ → ℝ} {u : ℕ → X → ℝ} {y : ℕ → X}
    (sharp : RadialSharp) (ht : 0 < t) (ht1 : t ≤ 1) (he : Tendsto e atTop (𝓝 0))
    (hd : data t t e (fun _ => t) u y) :
    ∀ᶠ n in atTop, Real.log (den (e n) t (profile e u y n)) / (e n)^2 < t * loss := by
  by_contra h
  obtain ⟨sub,hsub,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  obtain ⟨C,hC⟩ := profile_M_budget ht he tendsto_const_nhds hd
  obtain ⟨D,hD⟩ := edge_budget ht he tendsto_const_nhds hd
  obtain ⟨j,f,hj,hf,hr,_,hl,hn⟩ := profile_compact ht hd he hC hD hsub
  let i := fun n => sub (j n)
  have hi : StrictMono i := hsub.comp hj
  have he' : Tendsto (fun n => e (i n)) atTop (𝓝 0) := he.comp hi.tendsto_atTop
  have hp (n : ℕ) := (hd (i n)).1
  have hF (n : ℕ) := (profile_regular ht hd (i n)).1
  have hR (n : ℕ) := profile_decreasing ht hd (i n)
  have hcap (n : ℕ) := profile_caps ht hd (i n)
  have hfar (n : ℕ) := (profile_identity ht hd (i n)).2.1
  have hm : Tendsto (fun n => excess (e (i n)) t (profile e u y (i n)))
      atTop (𝓝 1) := (excess_limit ht he tendsto_const_nhds hd).comp hi.tendsto_atTop
  have hfar' := hiFar_pass (s := fun _ => t) ht ht1 he' hp (fun _ => le_rfl)
    hF hR hf hcap hfar (fun n => hC (i n)) hl hm
  have hσ := sigma_pos
  have hjet := (jet_limit he' hp).eventually_lt_const (lt_add_of_pos_right _ ht)
  have hn' := hn _ (sub_lt_self _ (show 0 < 2*σ*t by positivity))
  have hr' := hfar' _ (lt_add_of_pos_right _ (show 0 < σ*t by positivity))
  have hb : TF082.valid trialBubble :=
    (Tf086LocalProof.TF086transfer.adm_iff _).mp trialBubble_admissible
  have hu := TF082Q.lower_all ht he tendsto_const_nhds hd hb (sub_lt_self _ ht)
  have hv : TF082Q.κ + ((∫ z, fr 1 f z) - (H f).toReal/2) / σ ≤
      TF082Q.J trialBubble := by
    have h' : TF082Q.J f ≤ TF082Q.J trialBubble := by
      unfold TF082Q.J
      rw [coef]
      exact (sharp f hf hr).1
    have hval := value_eq hf 0
    rw [TF082Q.F,zero_mul,zero_div,sub_zero,zero_mul,zero_div,sub_zero] at hval
    exact hval.ge.trans h'
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ := (hjet.and (hn'.and (hr'.and (hi.tendsto_atTop.eventually hu)))).exists
  exact hbad (j n) (budget ht hv h₁ h₂ h₃ (sharp_upper ht hd (i n)) h₄)
end TF080
