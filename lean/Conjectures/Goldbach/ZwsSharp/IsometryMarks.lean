import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: IsometryVariance, IsometryDensity, IsometryMarks. Grouped and scoped for this proof. -/
/- IsometryVariance.lean -/
section
noncomputable section
open MeasureTheory Set Filter Topology Polynomial
namespace SpectralChen.Shape

abbrev seg (z : ℝ) : Measure ℝ := volume.restrict (Ioc 0 z)

private theorem ae_neq (μ : Measure ℝ) [NullSingletonClass μ] (t : ℝ) : ∀ᵐ x ∂μ, x ≠ t := by
  rw [ae_iff]
  simp

private theorem on_square {z : ℝ} {F : ℝ → ℝ → ℝ}
    (h : Continuous (Function.uncurry F)) :
    Integrable (Function.uncurry F) ((seg z).prod (seg z)) := by
  unfold seg
  rw [Measure.prod_restrict]
  exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      h.continuousOn).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem variance_integrable {z : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun x => ∫ t, (f t - f (t+x))^2 ∂seg (z-x)) (seg z) := by
  let F := fun x t => (f t - f (t+x))^2
  let H := fun x t => if x + t ≤ z then F x t else 0
  have h : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  have hh : Integrable (Function.uncurry H) ((seg z).prod (seg z)) :=
    (on_square h).indicator (s := {p : ℝ × ℝ | p.1 + p.2 ≤ z})
      (measurableSet_le (by fun_prop) measurable_const)
  apply hh.integral_prod_left.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have he : H x = (Iic (z-x)).indicator (F x) := by
    ext t
    simp [H, Set.indicator, le_sub_iff_add_le']
  change (∫ t, H x t ∂seg z) = ∫ t, F x t ∂seg (z-x)
  rw [he, seg, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
    inf_eq_right.mpr (sub_le_self _ hx.1.le)]

private theorem triangle_swap {z : ℝ} {F : ℝ → ℝ → ℝ}
    (h : Continuous (Function.uncurry F)) :
    (∫ x, ∫ t, F x t ∂seg (z-x) ∂seg z) =
      ∫ t, ∫ x, F x t ∂seg (z-t) ∂seg z := by
  let H := fun x t => if x + t ≤ z then F x t else 0
  have hh : Integrable (Function.uncurry H) ((seg z).prod (seg z)) := by
    exact (on_square h).indicator (s := {p : ℝ × ℝ | p.1 + p.2 ≤ z})
      (measurableSet_le (by fun_prop) measurable_const)
  calc
    _ = ∫ x, ∫ t, H x t ∂seg z ∂seg z := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      have he : H x = (Iic (z-x)).indicator (F x) := by
        ext t
        simp [H, Set.indicator, le_sub_iff_add_le']
      dsimp only [seg]
      rw [he, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
        inf_eq_right.mpr (sub_le_self _ hx.1.le)]
    _ = ∫ t, ∫ x, H x t ∂seg z ∂seg z := integral_integral_swap hh
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have he : (fun x => H x t) = (Iic (z-t)).indicator (fun x => F x t) := by
        ext x
        simp [H, Set.indicator, le_sub_iff_add_le]
      dsimp only [seg]
      rw [he, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
        inf_eq_right.mpr (sub_le_self _ ht.1.le)]

private theorem twice_triangle {z : ℝ} {F : ℝ → ℝ → ℝ}
    (h : Continuous (Function.uncurry F)) (hs : ∀ t u, F t u = F u t) :
    2 * (∫ x, ∫ t, F t (t+x) ∂seg (z-x) ∂seg z) =
    ∫ t, ∫ u, F t u ∂seg z ∂seg z := by
  let H := fun t u => if t < u then F t u else 0
  have hi : Integrable (Function.uncurry H) ((seg z).prod (seg z)) := by
    exact (on_square h).indicator (s := {p : ℝ × ℝ | p.1 < p.2})
      (measurableSet_lt measurable_fst measurable_snd)
  have hu : (∫ x, ∫ t, F t (t+x) ∂seg (z-x) ∂seg z) = ∫ t, ∫ u, H t u ∂seg z ∂seg z := by
    rw [triangle_swap (F := fun x t => F t (t+x))
      (h.comp (show Continuous (fun p : ℝ × ℝ => (p.2, p.2+p.1)) by fun_prop))]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have he : H t = (Ioi t).indicator (F t) := by ext; simp [H, Set.indicator]
    dsimp only [seg]
    rw [he, setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi,
      max_eq_right ht.1.le, ← intervalIntegral.integral_of_le (sub_nonneg.mpr ht.2),
      intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel,
      intervalIntegral.integral_of_le ht.2]
  rw [hu, two_mul]
  conv_lhs => rhs; rw [integral_integral_swap hi]
  refine (integral_add hi.integral_prod_left hi.integral_prod_right).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with t
  have h1 : Integrable (H t) (seg z) := by
    have hc : Continuous (F t) := h.comp (show Continuous (fun u => (t,u)) by fun_prop)
    exact Integrable.indicator (μ := seg z) (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (s := Ioi t) measurableSet_Ioi
  have h2 : Integrable (fun u => H u t) (seg z) := by
    have hc : Continuous (fun u => F u t) := h.comp (show Continuous (fun u => (u,t)) by fun_prop)
    exact Integrable.indicator (μ := seg z) (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (s := Iio t) measurableSet_Iio
  refine (integral_add h1 h2).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [ae_neq (seg z) t] with u hne
  rcases hne.lt_or_gt with hu' | hu'
  · simp [H, hu', hu'.not_gt, hs u t]
  · simp [H, hu', hu'.not_gt]

theorem variance {f : ℝ → ℝ} {z : ℝ} (hz : 0 ≤ z) (hf : Continuous f) :
    z * (∫ t, f t ^ 2 ∂seg z) = (∫ t, f t ∂seg z)^2 +
      ∫ x, ∫ t, (f t - f (t+x))^2 ∂seg (z-x) ∂seg z := by
  let F := fun t u => (f t - f u)^2
  have he := twice_triangle (z := z) (F := F)
    (by unfold F Function.uncurry; fun_prop) (fun t u => by unfold F; ring)
  have hc (g : ℝ → ℝ) (hg : Continuous g) : Integrable g (seg z) :=
    hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hconst (c : ℝ) : (∫ _ : ℝ, c ∂seg z) = z*c := by
    rw [seg, setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hz, smul_eq_mul]
  have hi (t : ℝ) : (∫ u, F t u ∂seg z) =
      z * f t ^ 2 + (∫ u, f u ^ 2 ∂seg z) - (2 * (∫ u, f u ∂seg z)) * f t := by
    have hr : F t = fun u => (f t)^2 + (f u)^2 - (2*f t)*f u := by
      ext u; unfold F; ring
    rw [hr, integral_sub (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)), hconst, integral_const_mul]
    ring
  simp_rw [hi] at he
  rw [integral_sub (hc _ (by fun_prop)) (hc _ (by fun_prop)),
    integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)), hconst,
    integral_const_mul, integral_const_mul] at he
  unfold F at he
  linarith only [he]

theorem unique_poly (J : ℝ → ℝ[X] → ℝ) (zero : ∀ z > 0, J z 0 = 0)
    (rec : ∀ z > 0, ∀ p : ℝ[X], z * J z p = (∫ t, p.eval t ∂seg z)^2 +
      ∫ x, J (z-x) (p - taylor x p) ∂seg z)
    (p : ℝ[X]) (z : ℝ) (hz : 0 < z) :
    J z p = ∫ t, (p.eval t)^2 ∂seg z := by
  induction p using Polynomial.degree_lt_wf.induction generalizing z with
  | h p ih =>
    by_cases hp : p = 0
    · simp [hp, zero z hz]
    apply mul_left_cancel₀ hz.ne'
    rw [rec z hz, variance hz.le p.continuous]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_neq (seg z) z] with x hx hne
    rw [ih (p - taylor x p)
      (degree_sub_lt_left (degree_taylor p x).symm hp (leadingCoeff_taylor x p).symm)
      _ (sub_pos.mpr (lt_of_le_of_ne hx.2 hne))]
    simp only [eval_sub, taylor_eval]

end SpectralChen.Shape
end
end


/- IsometryDensity.lean -/
section
noncomputable section
open MeasureTheory Set Filter Topology Polynomial
open scoped RealInnerProductSpace ENNReal
namespace SpectralChen.Shape

abbrev Profile (z : ℝ) := Lp ℝ 2 (seg z)

theorem polynomial_mem (z : ℝ) (p : ℝ[X]) : MemLp (fun x => p.eval x) 2 (seg z) :=
  (memLp_two_iff_integrable_sq p.continuous.aestronglyMeasurable).mpr
    ((p.continuous.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

def poly (z : ℝ) (p : ℝ[X]) : Profile z := (polynomial_mem z p).toLp _

theorem poly_sub (z : ℝ) (p q : ℝ[X]) : poly z (p-q) = poly z p - poly z q := by
  unfold poly
  rw [← MemLp.toLp_sub]
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun t => eval_sub p q t)

theorem dense_poly (z : ℝ) : DenseRange (poly z) := by
  intro f
  apply (BoundedContinuousFunction.toLp_denseRange ℝ (seg z) (p := 2) ℝ
    (by norm_num)).induction_on (p := fun g => g ∈ closure (range (poly z))) f isClosed_closure
  intro g
  rw [Metric.mem_closure_range_iff]
  intro ε hε
  let v := Lp.const 2 (seg z) (1 : ℝ)
  let δ := ε / (‖v‖+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 z g g.continuous.continuousOn δ hd
  use p
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (Lp.norm_le_mul_norm_of_ae_le_mul (c := δ) (g := v) ?_) ?_
  · filter_upwards [Lp.coeFn_sub (poly z p) (BoundedContinuousFunction.toLp 2 (seg z) ℝ g),
      (polynomial_mem z p).coeFn_toLp, BoundedContinuousFunction.coeFn_toLp 2 (seg z) ℝ g,
      Lp.coeFn_const 2 (seg z) (1 : ℝ), ae_restrict_mem measurableSet_Ioc] with t h1 h2 h3 h4 h5
    unfold poly v at *
    rw [h1, Pi.sub_apply, h2, h3, h4, Function.const_apply, norm_one, mul_one, Real.norm_eq_abs]
    exact (hp t (Ioc_subset_Icc_self h5)).le
  · calc
      _ < δ * (‖v‖+1) := by linarith
      _ = ε := div_mul_cancel₀ _ (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem inner_integral {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ w, f w * g w ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with w hw hw'
  rw [hw, hw', Real.inner_apply]

theorem sq_integral {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ w, f w ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_integral]
  simp only [pow_two]

variable {z : ℝ}

theorem extend_norm (T : Ω → Profile z →L[ℝ] ℝ)
    (hmem : ∀ p, MemLp (fun w => T w (poly z p)) 2 μ)
    (heq : ∀ p, (∫ w, (T w (poly z p)) ^ 2 ∂μ) = ∫ t, p.eval t ^ 2 ∂seg z)
    (f : Profile z) :
    ∃ h : MemLp (fun w => T w f) 2 μ, ‖h.toLp _‖ = ‖f‖ := by
  let Q := fun p => (hmem p).toLp _
  have normQ (p : ℝ[X]) : ‖Q p‖ = ‖poly z p‖ := by
    have e : ‖Q p‖ ^ 2 = ‖poly z p‖ ^ 2 :=
      (sq_integral (hmem p)).trans ((heq p).trans (sq_integral (polynomial_mem z p)).symm)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
  have subQ (p q : ℝ[X]) : Q (p-q) = Q p - Q q := by
    unfold Q
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun w => by simp [poly_sub])
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (dense_poly z f)
  choose p hp using hu
  have ht' : Tendsto (fun n => poly z (p n)) atTop (𝓝 f) := by simp_rw [hp]; exact ht
  have hq : CauchySeq (fun n => Q (p n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht'.cauchySeq ε hε
    use N
    intro i hi j hj
    simpa only [dist_eq_norm, ← subQ, normQ, poly_sub] using hN i hi j hj
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hq
  obtain ⟨s,hs,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have he : ⇑g =ᵐ[μ] fun w => T w f := by
    filter_upwards [hlim, ae_all_iff.mpr (fun n => (hmem (p (s n))).coeFn_toLp)]
      with w hw hew
    apply tendsto_nhds_unique hw
    exact (((T w).continuous.tendsto f).comp (ht'.comp hs.tendsto_atTop)).congr'
      (Eventually.of_forall fun n => (hew n).symm)
  have hm := (Lp.memLp g).ae_eq he
  refine ⟨hm, ?_⟩
  have e : hm.toLp _ = g := Lp.ext (hm.coeFn_toLp.trans he.symm)
  rw [e]
  exact tendsto_nhds_unique hg.norm
    (ht'.norm.congr' (Eventually.of_forall fun n => (normQ (p n)).symm))

theorem extend_inner (T : Ω → Profile z →L[ℝ] ℝ)
    (hmem : ∀ p, MemLp (fun w => T w (poly z p)) 2 μ)
    (heq : ∀ p, (∫ w, (T w (poly z p)) ^ 2 ∂μ) = ∫ t, p.eval t ^ 2 ∂seg z)
    (f g : Profile z) :
    (∫ w, T w f * T w g ∂μ) = ⟪f,g⟫ := by
  obtain ⟨hf,ef⟩ := extend_norm T hmem heq f
  obtain ⟨hg,eg⟩ := extend_norm T hmem heq g
  obtain ⟨hs,es⟩ := extend_norm T hmem heq (f-g)
  have e : hs.toLp _ = hf.toLp _ - hg.toLp _ := by
    rw [← MemLp.toLp_sub]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun w => map_sub (T w) f g)
  rw [e] at es
  have h := congrArg (fun x : ℝ => x ^ 2) es
  rw [norm_sub_sq_real, norm_sub_sq_real, ef, eg, inner_integral] at h
  linarith only [h]

end SpectralChen.Shape
end
end


/- IsometryMarks.lean -/
section
noncomputable section
open MeasureTheory Set Filter Topology Polynomial
open scoped RealInnerProductSpace ENNReal
namespace SpectralChen.Shape

abbrev Stream := ℕ → ℝ
abbrev Sample := ℕ × Stream

def push (p : ℝ × Stream) : Stream
  | 0 => p.1
  | i+1 => p.2 i

theorem measurable_push : Measurable push := by
  apply Measurable.of_eval
  intro i
  cases i with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

def cube : ℕ → Measure Stream
  | 0 => Measure.dirac 0
  | n+1 => ((seg 1).prod (cube n)).map push

instance (n : ℕ) : IsFiniteMeasure (cube n) := by
  induction n with
  | zero => rw [cube]; infer_instance
  | succ n ih => rw [cube]; infer_instance

def law : Measure Sample := Measure.sum fun n => (cube n).map (Prod.mk n)

def clip (u : ℝ) := min (max u 0) 1

def stopped {E : Type*} [Sub E] [SMul ℝ E] :
    ℕ → Stream → ℝ → (ℝ → E) → E
  | 0, _, z, A => (Real.sqrt z)⁻¹ • (A z - A 0)
  | n+1, r, z, A =>
    let x := z * clip (r 0)
    stopped n (fun i => r (i+1)) (z-x) (fun t => A t - A (t+x))

def step (t : ℝ) := (Iic t).indicator (fun _ : ℝ => (1:ℝ))

theorem step_mem (z t : ℝ) : MemLp (step t) 2 (seg z) :=
  (memLp_const (1 : ℝ)).indicator measurableSet_Iic.nullMeasurableSet

def stepClass (z t : ℝ) : Profile z := (step_mem z t).toLp _

def observe (z : ℝ) (w : Sample) : Profile z →L[ℝ] ℝ :=
  stopped w.1 w.2 z (fun t => innerSL ℝ (stepClass z t))

theorem observe_apply (z : ℝ) (w : Sample) (f : Profile z) :
    observe z w f = stopped w.1 w.2 z (fun t => ⟪stepClass z t, f⟫) := by
  suffices h : ∀ n r s (A : ℝ → Profile z →L[ℝ] ℝ),
      stopped n r s A f = stopped n r s (fun t => A t f) from h _ _ _ _
  intro n
  induction n with
  | zero => intro r s A; simp only [stopped, smul_apply,
      sub_apply]
  | succ n ih =>
    intro r s A
    simp only [stopped, ih, sub_apply]

theorem step_inner (z t : ℝ) {f : ℝ → ℝ} (hf : MemLp f 2 (seg z)) :
    ⟪stepClass z t, hf.toLp _⟫ = ∫ u, f u ∂seg (min z t) := by
  unfold stepClass
  rw [inner_integral]
  have he : (fun u => step t u * f u) = (Iic t).indicator f := by
    ext u
    by_cases hu : u ≤ t <;> simp [step, hu]
  rw [he, seg, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic]

private theorem measurable_stopped {α : Type*} [MeasurableSpace α] (n : ℕ)
    (r : α → Stream) (s : α → ℝ) (A : α → ℝ → ℝ)
    (hr : Measurable r) (hs : Measurable s)
    (hA : ∀ t : α → ℝ, Measurable t → Measurable (fun a => A a (t a))) :
    Measurable fun a => stopped n (r a) (s a) (A a) := by
  induction n generalizing r s A with
  | zero =>
    simp only [stopped, smul_eq_mul]
    exact hs.sqrt.inv.mul ((hA s hs).sub (hA _ measurable_const))
  | succ n ih =>
    let x := fun a => s a * clip (r a 0)
    have hx : Measurable x := by unfold x clip; fun_prop
    exact ih (fun a i => r a (i+1)) (fun a => s a - x a)
      (fun a t => A a t - A a (t + x a)) (by fun_prop) (hs.sub hx)
      (fun t ht => (hA _ ht).sub (hA _ (ht.add hx)))

theorem measurable_poly (z : ℝ) (p : ℝ[X]) :
    Measurable fun w => observe z w (poly z p) := by
  simp_rw [observe_apply, poly, step_inner]
  apply measurable_from_prod_countable_right
  intro n
  apply measurable_stopped n id (fun _ => z) (fun _ t => ∫ u, p.eval u ∂seg (min z t))
    measurable_id measurable_const
  intro t ht
  have h : Continuous (fun b => ∫ u in (0:ℝ)..b, p.eval u) :=
    intervalIntegral.continuous_primitive p.continuous.intervalIntegrable 0
  have he (b : ℝ) : (∫ u, p.eval u ∂seg b) = ∫ u in (0:ℝ)..max b 0, p.eval u := by
    rcases le_total b 0 with hb | hb
    · simp [seg, Ioc_eq_empty_of_le hb, max_eq_right hb]
    · rw [max_eq_left hb, intervalIntegral.integral_of_le hb]
  simp_rw [he]
  exact h.measurable.comp ((measurable_const.min ht).max measurable_const)

end SpectralChen.Shape
end
end
