import Conjectures.Tfc.Tf052.Prior45BoundCorr

noncomputable section
namespace TF45
open MeasureTheory Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
variable {N : ℕ} {γ a b : ℝ}

def env (N : ℕ) (γ : ℝ) (z : Space N) : ℝ :=
  (2:ℝ)^((N:ℝ)+γ/4) * (2:ℝ)^(γ/2) * (1+‖z‖)^(-((N:ℝ)+γ/4))

lemma env_pos (z : Space N) : 0 ≤ env N γ z := by unfold env; positivity

lemma env_int (N : ℕ) (hg : 0<γ) : Integrable (env N γ) volume := by
  exact (integrable_one_add_norm (E:=Space N) (r:=(N:ℝ)+γ/4)
    (by simp; linarith)).const_mul _

lemma cost_nonneg (γ : ℝ) (h : Profile N) : 0 ≤ ∫ x,(1+‖x‖)^γ*h x^2 :=
  integral_nonneg fun _ => by positivity

lemma farPoint (hg : 0<γ) (h : Profile N) (hf : MemLp h 2 volume)
    (hm : massL2 h=1) (hi : Integrable (fun x=>(1+‖x‖)^γ*h x^2) volume)
    (hb : 0 < b) (ha : a≤γ/4) (z : Space N) :
    b*‖criticalFarKernel N a z * correlation h z‖ ≤
    env N γ z * ((∫ x,(1+‖x‖)^γ*h x^2)+b^2) := by
  have hm' := cost_nonneg γ h
  by_cases hz : z ∈ Metric.ball (0 : Space N) 1
  · simp only [criticalFarKernel,Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz),zero_mul,
      norm_zero,mul_zero]
    exact mul_nonneg (env_pos _) (by positivity)
  have h1 : 1≤‖z‖ := by simpa [Metric.mem_ball] using hz
  have h0 : 0<‖z‖ := one_pos.trans_le h1
  rw [criticalFarKernel,Set.indicator_of_mem (Set.mem_compl hz),Real.norm_eq_abs,abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos h0 _)]
  let r := (N:ℝ)+γ/4
  have hr : 0<r := by unfold r; positivity
  have hr' : ‖z‖^(a-(N:ℝ)) ≤ (2:ℝ)^r*(1+‖z‖)^(-r)*‖z‖^(γ/2) := by
    calc
      _ ≤ ‖z‖^(-r+γ/2) := Real.rpow_le_rpow_of_exponent_le h1 (by unfold r; linarith)
      _ = ‖z‖^(-r)*‖z‖^(γ/2) := Real.rpow_add h0 _ _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [Real.rpow_neg h0.le,Real.rpow_neg (by positivity : 0 ≤ 1+‖z‖),← div_eq_mul_inv,
          ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        rw [← Real.mul_rpow (by norm_num) h0.le]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hr.le
  have hb' := corrBound hg h hf hm hi hb z
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr' (abs_nonneg _)) hb.le).trans ?_
  have hz' := mul_le_mul_of_nonneg_left hb' (show 0 ≤ (2:ℝ)^r*(1+‖z‖)^(-r) by positivity)
  unfold env
  unfold r at *
  linarith only [hz']

lemma far_meas {h : Profile N} (hf : MemLp h 2 volume) (a : ℝ) :
    AEStronglyMeasurable (fun z => criticalFarKernel N a z * correlation h z) volume :=
  ((criticalFarKernel_measurable N a).mul (continuous_correlation hf).measurable).aestronglyMeasurable

lemma farEst (hg : 0<γ) (h : Profile N) (hf : MemLp h 2 volume)
    (hm : massL2 h=1) (hi : Integrable (fun x=>(1+‖x‖)^γ*h x^2) volume)
    (hb : 0 < b) (ha : a≤γ/4) :
    b*farCorrelationIntegral a h ≤ (∫ z,env N γ z) * ((∫ x,(1+‖x‖)^γ*h x^2)+b^2) := by
  let F := fun z => criticalFarKernel N a z * correlation h z
  have he := (env_int N hg).mul_const ((∫ x,(1+‖x‖)^γ*h x^2)+b^2)
  have hh (z) := farPoint hg h hf hm hi hb ha z
  have hm' : Integrable (fun z=>b*F z) volume :=
    he.mono' ((far_meas hf a).const_mul b) (Eventually.of_forall fun z => by
      rw [norm_mul,Real.norm_of_nonneg hb.le]; exact hh z)
  unfold farCorrelationIntegral lebesgue
  rw [← integral_const_mul,← integral_mul_const]
  exact integral_mono hm' he fun z =>
    (mul_le_mul_of_nonneg_left (le_abs_self (F z)) hb.le).trans (by simpa only [Real.norm_eq_abs] using hh z)

theorem farLimit {B : ℝ} {a : ℕ→ℝ} {f : ℕ→Profile N} {h : Profile N}
    (_hn : 1≤N) (hg : 0<γ) (ha : Tendsto a atTop (𝓝 0))
    (hf : ∀ i, MemLp (f i) 2 volume ∧ massL2 (f i)=1) (hh : MemLp h 2 volume)
    (hm : massL2 h=1) (hs : Tendsto (fun i=>massL2 (f i-h)) atTop (𝓝 0))
    (hi : ∀ i, Integrable (fun x=>(1+‖x‖)^γ*f i x^2) volume)
    (hb : ∀ i,(∫ x,(1+‖x‖)^γ*f i x^2)≤B) :
    Tendsto (fun i=>farCorrelationIntegral (a i) (f i)) atTop (𝓝 (farCorrelationIntegral 0 h)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun z=>env N γ z*(B+1^2))
    (Eventually.of_forall fun i=>far_meas (hf i).1 _) ?_ ((env_int N hg).mul_const _) ?_
  · filter_upwards [ha.eventually (gt_mem_nhds (show 0<γ/4 by positivity))] with i he
    refine Eventually.of_forall fun z => ?_
    have hu := farPoint hg (f i) (hf i).1 (hf i).2 (hi i) one_pos he.le z
    rw [one_mul] at hu
    exact hu.trans (mul_le_mul_of_nonneg_left (add_le_add_left (hb i) _) (env_pos _))
  · exact Eventually.of_forall fun z => (criticalFarKernel_tendsto ha z).mul
      (unit_correlation_tendsto hf hh hm hs z)
end TF45
