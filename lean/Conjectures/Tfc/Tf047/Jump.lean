import Conjectures.Tfc.Tf047.JumpNear

open MeasureTheory Set Filter Topology Real TfcTf000 TfcTf000.AlphaZero
namespace TF47
noncomputable section
variable {N : ℕ} {α b : ℕ → ℝ} {A : ℝ}

/- Compare the two exterior rows by a multiplicative kernel bound. -/
private lemma compareRows {α b M : ℝ} (ha : 0<α) (han : α<N)
    (hb : 0<b) (hm : 3≤M) {x y : Space N} (hd : ‖x-y‖ ≤ 2*b)
    (ρ : Profile N) (hn : ∀ z, 0≤ρ z)
    (hi : ∀ x, Integrable (fun z => rieszKernel N α (x-z)*ρ z) volume) :
    (1+2/M)^(-(N:ℝ)) * (∫ z in (Metric.ball x (M*b))ᶜ, rieszKernel N α (x-z)*ρ z)
      ≤ ∫ z in (Metric.ball y ((1/4)*b))ᶜ, rieszKernel N α (y-z)*ρ z := by
  have hm0 : 0<M := by linarith
  have hxy (z : Space N) (hz : z ∈ (Metric.ball x (M*b))ᶜ) :
      z ∈ (Metric.ball y ((1/4)*b))ᶜ ∧ ‖y-z‖ ≤ (1+2/M)*‖x-z‖ := by
    have h : M*b ≤ ‖x-z‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball,dist_comm z x,dist_eq_norm,not_lt] using hz
    have h₁ := dist_triangle x y z
    have h₂ := dist_triangle y x z
    rw [dist_comm y x] at h₂
    simp only [dist_eq_norm] at h₁ h₂
    constructor
    · simp only [mem_compl_iff,Metric.mem_ball,dist_comm z y,dist_eq_norm,not_lt]
      nlinarith
    · have hc := mul_le_mul_of_nonneg_left h (show 0≤2/M by positivity)
      rw [← mul_assoc,div_mul_cancel₀ _ hm0.ne'] at hc
      linarith
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set (hi y).integrableOn
    (.of_forall fun z => mul_nonneg (rieszKernel_nonneg ha han _) (hn z))
    (.of_forall fun z hz => (hxy z hz).1))
  refine setIntegral_mono_on ((hi x).integrableOn.const_mul _) (hi y).integrableOn
    measurableSet_ball.compl ?_
  intro z hz
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hn z)
  obtain ⟨h₁,h₂⟩ := hxy z hz
  have h0 : 0<‖y-z‖ := by
    simp only [mem_compl_iff,Metric.mem_ball,dist_comm z y,dist_eq_norm,not_lt] at h₁
    exact lt_of_lt_of_le (by positivity) h₁
  have h := rpow_le_rpow_of_nonpos h0 h₂ (sub_nonpos.mpr han.le)
  rw [mul_rpow (by positivity) (norm_nonneg _)] at h
  have hc : (1+2/M)^(-(N:ℝ)) ≤ (1+2/M)^(α-N) :=
    rpow_le_rpow_of_exponent_le (by linarith [show 0<2/M by positivity]) (by linarith)
  rw [rieszKernel_eq_norm_rpow han,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans h) (rieszConstant_pos ha han).le

private lemma jumpLe (hN : 1≤N) (ha : ∀ i, 0<α i) (ta : Tendsto α atTop (𝓝 0))
    (hb : ∀ i, 0<b i) (tb : Tendsto (fun i => b i ^ α i) atTop (𝓝 A))
    (ρ : ℕ → Profile N) (hn : ∀ i z, 0≤ρ i z)
    (hu : ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z, ρ i z ≤ C)
    (hi : ∀ i x, Integrable (fun z => rieszKernel N (α i) (x-z)*ρ i z) volume)
    (x y : ℕ → Space N) (hd : ∀ᶠ i in atTop, ‖x i-y i‖ ≤ 2*b i)
    {a d f g : ℝ}
    (hx : ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, ∀ z∈Metric.ball (x i) (b i/4), |ρ i z-a| ≤ ε)
    (hy : ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, ∀ z∈Metric.ball (y i) (b i/4), |ρ i z-d| ≤ ε)
    (hf : Tendsto (fun i => ∫ z, rieszKernel N (α i) (x i-z)*ρ i z) atTop (𝓝 f))
    (hg : Tendsto (fun i => ∫ z, rieszKernel N (α i) (y i-z)*ρ i z) atTop (𝓝 g)) :
    f-A*a ≤ g-A*d := by
  have ht : Tendsto (fun M : ℝ => 1+2/M) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (2:ℝ))).div_atTop
      (show Tendsto (fun M : ℝ => M) atTop atTop from tendsto_id)).const_add 1
  have hu' := (ht.rpow_const (p := -(N:ℝ)) (Or.inl one_ne_zero)).mul_const (f-A*a)
  rw [one_rpow,one_mul] at hu'
  refine le_of_tendsto hu' ?_
  filter_upwards [eventually_ge_atTop 3] with M hm
  refine le_of_tendsto_of_tendsto
    ((jumpOuter hN ha ta hb tb ρ hn hu hi x hx hf (show 1/4≤M by linarith)).const_mul _)
    (jumpOuter hN ha ta hb tb ρ hn hu hi y hy hg le_rfl) ?_
  filter_upwards [hd,ta.eventually (gt_mem_nhds (show 0<(N:ℝ) by exact_mod_cast hN))] with i hd' han
  exact compareRows (ha i) han (hb i) hm hd' _ (hn i) (hi i)

theorem jumpRows (hN : 1≤N) (ha : ∀ i, 0<α i) (ta : Tendsto α atTop (𝓝 0))
    (hb : ∀ i, 0<b i) (tb : Tendsto (fun i => b i ^ α i) atTop (𝓝 A))
    (ρ : ℕ → Profile N) (hn : ∀ i z, 0≤ρ i z)
    (hu : ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z, ρ i z ≤ C)
    (hi : ∀ i x, Integrable (fun z => rieszKernel N (α i) (x-z)*ρ i z) volume)
    (x y : ℕ → Space N) (hd : ∀ᶠ i in atTop, ‖x i-y i‖ ≤ 2*b i)
    {a d f g : ℝ}
    (hx : ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, ∀ z∈Metric.ball (x i) (b i/4), |ρ i z-a| ≤ ε)
    (hy : ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, ∀ z∈Metric.ball (y i) (b i/4), |ρ i z-d| ≤ ε)
    (hf : Tendsto (fun i => ∫ z, rieszKernel N (α i) (x i-z)*ρ i z) atTop (𝓝 f))
    (hg : Tendsto (fun i => ∫ z, rieszKernel N (α i) (y i-z)*ρ i z) atTop (𝓝 g)) :
    f-A*a = g-A*d := by
  exact le_antisymm (jumpLe hN ha ta hb tb ρ hn hu hi x y hd hx hy hf hg)
    (jumpLe hN ha ta hb tb ρ hn hu hi y x
      (hd.mono fun i h => by rw [norm_sub_rev];exact h) hy hx hg hf)
end
end TF47
