import Conjectures.Tfc.Tf047.JumpBall
open MeasureTheory Set Filter Topology Real TfcTf000 TfcTf000.AlphaZero
namespace TF47
noncomputable section
variable {N : ℕ} {α b : ℕ → ℝ} {A : ℝ}

private lemma jumpInner (hN : 1≤N) (ha : ∀ i, 0<α i) (ta : Tendsto α atTop (𝓝 0))
    (hb : ∀ i, 0<b i) (tb : Tendsto (fun i => b i ^ α i) atTop (𝓝 A))
    (ρ : ℕ → Profile N)
    (hi : ∀ i x, Integrable (fun z => rieszKernel N (α i) (x-z)*ρ i z) volume)
    (x : ℕ → Space N) {a : ℝ}
    (hx : ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, ∀ z∈Metric.ball (x i) (b i/4), |ρ i z-a| ≤ ε) :
    Tendsto (fun i => ∫ z in Metric.ball (x i) (b i/4), rieszKernel N (α i) (x i-z)*ρ i z)
      atTop (𝓝 (A*a)) := by
  have hk := kernelLimit hN ha ta hb tb x (show (0:ℝ)<1/4 by norm_num)
  simp only [one_div,inv_mul_eq_div] at hk
  have hα := ta.eventually (gt_mem_nhds (show 0<(N:ℝ) by exact_mod_cast hN))
  have et : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro u hu
    have he := ((et.const_sub a).const_mul A)
    rw [sub_zero] at he
    obtain ⟨ε,hε,hu'⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0<ε from self_mem_nhdsWithin).and (he.eventually (lt_mem_nhds hu))).exists
    filter_upwards [hx ε hε,hα,(hk.mul_const (a-ε)).eventually (lt_mem_nhds hu')] with i h1 h2 h3
    have hj := (kernelBall hN (ha i) h2 (x i) (div_pos (hb i) (by norm_num : (0:ℝ)<4))).1
    refine lt_of_lt_of_le h3 ?_
    rw [← integral_mul_const]
    exact setIntegral_mono_on (hj.mul_const _) (hi i _).integrableOn measurableSet_ball
      (fun z hz => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (h1 z hz)).1])
        (rieszKernel_nonneg (ha i) h2 _))
  · intro u hu
    have he := ((et.const_add a).const_mul A)
    rw [add_zero] at he
    obtain ⟨ε,hε,hu'⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0<ε from self_mem_nhdsWithin).and (he.eventually (gt_mem_nhds hu))).exists
    filter_upwards [hx ε hε,hα,(hk.mul_const (a+ε)).eventually (gt_mem_nhds hu')] with i h1 h2 h3
    have hj := (kernelBall hN (ha i) h2 (x i) (div_pos (hb i) (by norm_num : (0:ℝ)<4))).1
    refine lt_of_le_of_lt ?_ h3
    rw [← integral_mul_const]
    exact setIntegral_mono_on (hi i _).integrableOn (hj.mul_const _) measurableSet_ball
      (fun z hz => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (h1 z hz)).2])
        (rieszKernel_nonneg (ha i) h2 _))

theorem jumpOuter (hN : 1≤N) (ha : ∀ i, 0<α i) (ta : Tendsto α atTop (𝓝 0))
    (hb : ∀ i, 0<b i) (tb : Tendsto (fun i => b i ^ α i) atTop (𝓝 A))
    (ρ : ℕ → Profile N) (hn : ∀ i z, 0≤ρ i z)
    (hu : ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z, ρ i z ≤ C)
    (hi : ∀ i x, Integrable (fun z => rieszKernel N (α i) (x-z)*ρ i z) volume)
    (x : ℕ → Space N) {a f : ℝ}
    (hx : ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, ∀ z∈Metric.ball (x i) (b i/4), |ρ i z-a| ≤ ε)
    (hf : Tendsto (fun i => ∫ z, rieszKernel N (α i) (x i-z)*ρ i z) atTop (𝓝 f))
    {M : ℝ} (hm : 1/4≤M) :
    Tendsto (fun i => ∫ z in (Metric.ball (x i) (M*b i))ᶜ, rieszKernel N (α i) (x i-z)*ρ i z)
      atTop (𝓝 (f-A*a)) := by
  obtain ⟨C,hC⟩ := hu
  let U := fun i => Metric.ball (x i) (b i/4)
  let V := fun i => Metric.ball (x i) (M*b i)
  let K := fun i (z : Space N) => rieszKernel N (α i) (x i-z)
  let F := fun i z => K i z * ρ i z
  have hm' : 0<M := by linarith
  have hk := kernelLimit hN ha ta hb tb x (show (0:ℝ)<1/4 by norm_num)
  simp only [one_div,inv_mul_eq_div] at hk
  have he := ((kernelLimit hN ha ta hb tb x hm').sub hk).mul_const C
  rw [sub_self,zero_mul] at he
  have hl : Tendsto (fun i => (∫ z in V i, F i z)-(∫ z in U i, F i z)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [hC,ta.eventually (gt_mem_nhds (show 0<(N:ℝ) by exact_mod_cast hN))] with i hc han
    have hv : IntegrableOn (K i) (V i) volume := (kernelBall hN (ha i) han _ (mul_pos hm' (hb i))).1
    have hs : U i ⊆ V i := Metric.ball_subset_ball (by nlinarith [hb i])
    have hF : IntegrableOn (F i) (V i) volume := (hi i _).integrableOn
    change ‖_‖ ≤ ((∫ z in V i, K i z)-(∫ z in U i, K i z))*C
    rw [← setIntegral_sdiff (show MeasurableSet (U i) from measurableSet_ball) hF hs,
      ← setIntegral_sdiff (show MeasurableSet (U i) from measurableSet_ball) hv hs,← integral_mul_const]
    refine norm_integral_le_of_norm_le (hv.mono_set sdiff_subset |>.mul_const C) ?_
    filter_upwards with z
    have h0 : 0 ≤ K i z := rieszKernel_nonneg (ha i) han _
    rw [Real.norm_of_nonneg (mul_nonneg h0 (hn i z))]
    exact mul_le_mul_of_nonneg_left (hc z) h0
  have h := (hf.sub (jumpInner hN ha ta hb tb ρ hi x hx)).sub hl
  rw [sub_zero] at h
  exact h.congr fun i => by
    rw [setIntegral_compl measurableSet_ball (hi i _)]
    unfold F K U V
    ring
end
end TF47
