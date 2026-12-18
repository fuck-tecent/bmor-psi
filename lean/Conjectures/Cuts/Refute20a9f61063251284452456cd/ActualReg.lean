import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Orbit
import Conjectures.TriangleLogSaving.SM12.Remainder

open Set Filter Complex

noncomputable section
namespace Shift20

open Shift18

private theorem F_analytic (K : ℕ) (z : ℂ) : AnalyticAt ℂ (F K) z := by
  unfold F
  apply Finset.analyticAt_fun_sum
  intro n hn
  have h : (n:ℂ) ∈ Complex.slitPlane := Or.inl (by
    rw [Complex.natCast_re]
    exact_mod_cast (Finset.mem_Icc.mp hn).1)
  have ha : AnalyticAt ℂ (fun v : ℂ => -1/2-Complex.I*v) z := by fun_prop
  exact analyticAt_const.cpow ha h

private theorem F_reflect_analytic (K : ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun v => star (F K (star v))) z := by
  apply Differentiable.analyticAt
  intro v
  have h := (F_analytic K ((starRingEnd ℂ) v)).differentiableAt.hasDerivAt.conj_conj
  rw [Complex.conj_conj] at h
  exact h.differentiableAt

private def shift (K : ℕ) (c : ℝ) (p : ℝ × ℂ) : ℂ :=
  (c:ℂ)+p.2+(p.1:ℂ)/(Real.log K:ℂ)

private theorem shift_cont (K : ℕ) (c : ℝ) : Continuous (shift K c) := by
  unfold shift
  fun_prop

private theorem shift_mem {K : ℕ} (hK : 1000 ≤ K) (hk : 200 ≤ Real.log K)
    {c L : ℝ} (hc : base K+(49/10)*(K:ℝ)≤c) (hc' : c≤base K+(247/50)*(K:ℝ))
    (hL : Real.log K ≤ L) (p : ℝ × ℂ) (hp : p ∈ seg ×ˢ D L) :
    shift K c p ∈ SM23.Dom K := by
  have hL0 : 0 < L := by linarith
  have hp1 : 0 ≤ p.1 ∧ p.1 ≤ 2*Real.pi := hp.1
  have hp2 : |p.2.re| ≤ 7 ∧ |p.2.im| ≤ 2/L := hp.2
  have hσ : p.1 / Real.log K ≤ 1 := (div_le_one (by linarith)).2 (by linarith [Real.pi_lt_four])
  have hσ0 : 0 ≤ p.1 / Real.log K := div_nonneg hp1.1 (by linarith)
  have hkr : (1000:ℝ) ≤ K := by exact_mod_cast hK
  have hπK : 3*(K:ℝ) ≤ Real.pi*(K:ℝ) :=
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (Nat.cast_nonneg _)
  have him : |p.2.im| < 1/3 := hp2.2.trans_lt <|
    (div_lt_iff₀ hL0).2 (by linarith)
  have he : (shift K c p).re = c+p.2.re+p.1/Real.log K := by
    unfold shift
    simp only [← Complex.ofReal_div,Complex.add_re,Complex.ofReal_re]
  have hef : (shift K c p).im = p.2.im := by
    unfold shift
    simp only [← Complex.ofReal_div,Complex.add_im,Complex.ofReal_im,zero_add,add_zero]
  refine ⟨?_,?_,by simpa only [hef] using him⟩
  · rw [he]
    unfold base at hc
    linarith only [hc,(abs_le.mp hp2.1).1,hσ0,hkr]
  · rw [he]
    unfold base at hc'
    nlinarith only [hc',(abs_le.mp hp2.1).2,hσ,hkr,hπK,Real.pi_gt_three]

private theorem D_convex (L : ℝ) : Convex ℝ (D L) := by
  have hr1 := convex_halfSpace_re_le 7
  have hr2 := convex_halfSpace_re_ge (-7)
  have hi1 := convex_halfSpace_im_le (2/L)
  have hi2 := convex_halfSpace_im_ge (-(2/L))
  convert (hr2.inter hr1).inter (hi2.inter hi1) using 1
  ext z
  simp only [D,mem_ofPred_eq,abs_le,mem_inter_iff]

private theorem phase_cont {K : ℕ} (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (a : ℂ) :
    ContinuousOn (fun z => Complex.exp (a*SM23.th G z)) (SM23.Dom K) := by
  intro z hz
  exact ((analyticAt_const.mul (Mesh12.theta_analytic G hG z
    (hz.2.2.trans (by norm_num)))).cexp').continuousAt.continuousWithinAt

private theorem actual_cont (G : ℂ → ℂ) (hG : SM23.IsLogGamma G)
    {K : ℕ} (hK : 1000 ≤ K) (c y L : ℝ)
    (hdom : MapsTo (shift K c) (seg ×ˢ D L) (SM23.Dom K)) :
    ContinuousOn (fun p : ℝ × ℂ => actual G K c y p.1 p.2) (seg ×ˢ D L) := by
  have hR : ContinuousOn (SM23.Rr K) (SM23.Dom K) := fun z hz =>
    (SM23.analyticAt_Rr K hK z hz).continuousAt.continuousWithinAt
  have hS : Continuous (fun p : ℝ × ℂ => (y:ℂ)+p.2) := continuous_const.add continuous_snd
  have hF₁ : Continuous (fun p : ℝ × ℂ => F K ((y:ℂ)+p.2)) := (F_cont K).comp hS
  have hF₂ : Continuous (fun p : ℝ × ℂ => star (F K (star ((y:ℂ)+p.2)))) :=
    continuous_star.comp ((F_cont K).comp (continuous_star.comp hS))
  have hr := hR.comp (shift_cont K c).continuousOn hdom
  have h₁ := (phase_cont G hG Complex.I).comp (shift_cont K c).continuousOn hdom
  have h₂ := (phase_cont G hG (-Complex.I)).comp (shift_cont K c).continuousOn hdom
  exact (hr.add (h₁.mul hF₁.continuousOn)).add (h₂.mul hF₂.continuousOn)

private theorem actual_an (G : ℂ → ℂ) (hG : SM23.IsLogGamma G)
    {K : ℕ} (hK : 1000 ≤ K) (c y σ : ℝ) {z : ℂ}
    (hdom : shift K c (σ,z) ∈ SM23.Dom K) :
    AnalyticAt ℂ (actual G K c y σ) z := by
  let s (v : ℂ) := shift K c (σ,v)
  let t (v : ℂ) := (y:ℂ)+v
  have hs : AnalyticAt ℂ s z := by
    change AnalyticAt ℂ (fun v : ℂ => (c:ℂ)+v+(σ:ℂ)/(Real.log K:ℂ)) z
    exact (analyticAt_const.add analyticAt_id).add analyticAt_const
  have ht : AnalyticAt ℂ t z := analyticAt_const.add analyticAt_id
  have hθ : AnalyticAt ℂ (fun v => SM23.th G (s v)) z :=
    (Mesh12.theta_analytic G hG (s z) (hdom.2.2.trans (by norm_num))).comp hs
  have hr : AnalyticAt ℂ (fun v => SM23.Rr K (s v)) z :=
    (SM23.analyticAt_Rr K hK (s z) hdom).comp hs
  have h₁ : AnalyticAt ℂ (fun v => Complex.exp (Complex.I*SM23.th G (s v))) z :=
    (analyticAt_const.mul hθ).cexp'
  have h₂ : AnalyticAt ℂ (fun v => Complex.exp (-Complex.I*SM23.th G (s v))) z :=
    (analyticAt_const.mul hθ).cexp'
  exact (hr.add (h₁.mul ((F_analytic K (t z)).comp ht))).add
    (h₂.mul ((F_reflect_analytic K (t z)).comp ht))

theorem actual_reg (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) :
    ∀ᶠ K : ℕ in atTop, ∀ c y L : ℝ,
      base K+(49/10)*(K:ℝ)≤c → c≤base K+(247/50)*(K:ℝ) → Real.log K ≤ L →
      ContinuousOn (fun p : ℝ × ℂ => actual G K c y p.1 p.2) (seg ×ˢ D L) ∧
      ∀ σ ∈ seg, actual G K c y σ 0 ≠ 0 → ∀ z ∈ D L,
        AnalyticAt ℂ (actual G K c y σ) z ∧ analyticOrderAt (actual G K c y σ) z ≠ ⊤ := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1000:ℕ),hlog.eventually_ge_atTop (200:ℝ)] with K hK hk
  change 200 ≤ Real.log (K:ℝ) at hk
  intro c y L hc hc' hL
  have hdom : MapsTo (shift K c) (seg ×ˢ D L) (SM23.Dom K) :=
    fun p hp => shift_mem hK hk hc hc' hL p hp
  refine ⟨actual_cont G hG hK c y L hdom,?_⟩
  intro σ hσ hne z hz
  have hA : AnalyticOnNhd ℂ (actual G K c y σ) (D L) :=
    fun v hv => actual_an G hG hK c y σ (hdom ⟨hσ,hv⟩)
  have h0 : (0:ℂ) ∈ D L := by
    simp [D,div_nonneg (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ L)]
  have ho : analyticOrderAt (actual G K c y σ) 0 ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr (Or.inr hne)]
    simp
  exact ⟨hA z hz, hA.analyticOrderAt_ne_top_of_isPreconnected (D_convex L).isPreconnected h0 hz ho⟩

end Shift20
