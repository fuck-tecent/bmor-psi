import Conjectures.Goldbach.ZwsCentral.Part03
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

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, chen-spectral/lean/SpectralChen.

-- IsometryVariance.lean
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

-- IsometryDensity.lean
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

-- IsometryMarks.lean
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

-- IsometryCore.lean
section
noncomputable section
open MeasureTheory Set Filter Topology Polynomial
open scoped RealInnerProductSpace ENNReal
namespace SpectralChen.Shape

def prepend (u : ℝ) (w : Sample) : Sample := (w.1+1, push (u,w.2))


theorem restart {F : Sample → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ w, F w ∂law) = F (0,0) + ∫⁻ u, ∫⁻ w, F (prepend u w) ∂law ∂seg 1 := by
  have hmap (n : ℕ) : Measurable (Prod.mk n : Stream → Sample) :=
    measurable_const.prodMk measurable_id
  have hm (n : ℕ) : Measurable (fun p : ℝ × Stream => F (n+1, push p)) :=
    hf.comp (measurable_const.prodMk measurable_push)
  have hrec (n : ℕ) : (∫⁻ w, F w ∂(cube (n+1)).map (Prod.mk (n+1))) =
      ∫⁻ u, ∫⁻ r, F (n+1, push (u,r)) ∂cube n ∂seg 1 := by
    have hF : Measurable (fun r => F (n+1,r)) := hf.comp (hmap _)
    rw [lintegral_map hf (hmap _), cube, lintegral_map hF measurable_push]
    exact lintegral_prod _ (hm n).aemeasurable
  have htail (u : ℝ) : (∫⁻ w, F (prepend u w) ∂law) =
      ∑' n, ∫⁻ r, F (n+1, push (u,r)) ∂cube n := by
    have hp : Measurable (prepend u) := by
      unfold prepend
      exact (measurable_fst.add_const 1).prodMk
        (measurable_push.comp (measurable_const.prodMk measurable_snd))
    rw [law, lintegral_sum_measure]
    exact tsum_congr fun n => lintegral_map (hf.comp hp) (hmap n)
  simp_rw [htail]
  rw [law, lintegral_sum_measure, tsum_eq_zero_add' CompleteLattice.summable,
    lintegral_map hf (hmap _), cube, lintegral_dirac]
  apply congrArg (F (0,0) + ·)
  simp_rw [hrec]
  exact (lintegral_tsum (f := fun n u => ∫⁻ r, F (n+1, push (u,r)) ∂cube n)
    fun n => (Measurable.lintegral_prod_right (f := fun u r => F (n+1, push (u,r)))
      (hm n)).aemeasurable).symm

theorem stopped_congr (n : ℕ) (r : Stream) {s : ℝ} (hs : 0 ≤ s)
    {A B : ℝ → ℝ} {c : ℝ} (h : ∀ t ∈ Icc 0 s, A t = B t + c) :
    stopped n r s A = stopped n r s B := by
  induction n generalizing r s A B c with
  | zero =>
    rw [stopped, stopped, h s ⟨hs, le_rfl⟩, h 0 ⟨le_rfl,hs⟩, add_sub_add_right_eq_sub]
  | succ n ih =>
    let x := s * clip (r 0)
    have hx : 0 ≤ x := mul_nonneg hs (le_min (le_max_right _ _) zero_le_one)
    have hx' : x ≤ s := mul_le_of_le_one_right hs (min_le_right _ _)
    apply ih _ (sub_nonneg.mpr hx') (c := 0)
    intro t ht
    change A t - A (t+x) = B t - B (t+x) + 0
    rw [h t ⟨ht.1, ht.2.trans (sub_le_self s hx)⟩,
      h (t+x) ⟨add_nonneg ht.1 hx, (le_sub_iff_add_le.mp ht.2)⟩]
    ring

theorem observe_mark {z u : ℝ} (hz : 0 < z) (hu : u ∈ Ioo (0:ℝ) 1)
    (w : Sample) (p : ℝ[X]) :
    observe z (prepend u w) (poly z p) =
    observe (z-z*u) w (poly (z-z*u) (p - taylor (z*u) p)) := by
  have hx := mul_pos hz hu.1
  have hx' := mul_lt_of_lt_one_right hz hu.2
  have he : clip u = u := min_eq_left (by rw [max_eq_left hu.1.le]; exact hu.2.le) |>.trans
    (max_eq_left hu.1.le)
  simp only [observe_apply, poly, step_inner, prepend, stopped, push, he]
  apply stopped_congr w.1 w.2 (sub_nonneg.mpr hx'.le)
    (c := -(∫ v in (0:ℝ)..z*u, p.eval v))
  intro t ht
  have ht' := le_sub_iff_add_le.mp ht.2
  rw [min_eq_right (ht.2.trans (sub_le_self _ hx.le)), min_eq_right ht',
      min_eq_right ht.2]
  simp only [seg, ← intervalIntegral.integral_of_le ht.1,
    ← intervalIntegral.integral_of_le (add_nonneg ht.1 hx.le), eval_sub, taylor_eval]
  have h := p.continuous
  rw [intervalIntegral.integral_sub (h.intervalIntegrable _ _)
      ((show Continuous (fun v => p.eval (v+z*u)) from
        h.comp (continuous_id.add continuous_const)).intervalIntegrable _ _),
    intervalIntegral.integral_comp_add_right (fun v => p.eval v) (z*u), zero_add]
  linarith only [intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 (z*u) (μ := volume)) (h.intervalIntegrable _ (t+z*u))]

theorem observe_single {z : ℝ} (hz : 0 < z) (p : ℝ[X]) :
    (observe z (0,0) (poly z p))^2 = (∫ t, p.eval t ∂seg z)^2 / z := by
  simp only [observe_apply, poly, step_inner, min_self, min_eq_right hz.le, stopped,
    seg, Ioc_self, Measure.restrict_empty, integral_zero_measure, sub_zero,
    smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hz.le, div_eq_mul_inv, mul_comm]


theorem energy_poly (p : ℝ[X]) {z : ℝ} (hz : 0 < z) :
    (∫⁻ w, ENNReal.ofReal (observe z w (poly z p) ^ 2) ∂law) =
      ENNReal.ofReal (∫ t, p.eval t ^ 2 ∂seg z) := by
  induction p using Polynomial.degree_lt_wf.induction generalizing z with
  | h p ih =>
    by_cases hp : p = 0
    · have h0 : poly z 0 = 0 := by
        apply Lp.ext
        filter_upwards with t
        simp [poly]
      simp [hp, h0]
    let G := fun x => ∫ t, (p.eval t - p.eval (t+x)) ^ 2 ∂seg (z-x)
    have hn : 0 ≤ G := fun _ => integral_nonneg (fun _ => sq_nonneg _)
    have hg : Integrable (fun u => G (z*u)) (seg 1) := by
      have hi : IntervalIntegrable G volume 0 z :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mpr
          (variance_integrable p.continuous)
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      simpa only [zero_div, div_self hz.ne'] using hi.comp_mul_left (c := z)
    have hscale : z * (∫ u, G (z*u) ∂seg 1) = ∫ x, G x ∂seg z := by
      simpa only [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_of_le hz.le,
        intervalIntegral.integral_of_le zero_le_one] using
        intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) G z
    have e : (∫ t, p.eval t ^ 2 ∂seg z) =
        (∫ t, p.eval t ∂seg z)^2 / z + ∫ u, G (z*u) ∂seg 1 := by
      apply mul_left_cancel₀ hz.ne'
      rw [variance hz.le p.continuous, mul_add, mul_div_cancel₀ _ hz.ne', hscale]
    rw [restart ((measurable_poly z p).pow_const 2).ennreal_ofReal, observe_single hz,
      e, ENNReal.ofReal_add (by positivity) (integral_nonneg fun u => hn (z*u)),
      ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun u => hn (z*u))]
    congr 1
    apply lintegral_congr_ae
    have hu : ∀ᵐ u ∂seg 1, u ∈ Ioo (0:ℝ) 1 := by
      rw [seg, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hu] with u hu
    simp only [observe_mark hz hu]
    rw [ih (p - taylor (z*u) p)
      (degree_sub_lt_left (degree_taylor _ _).symm hp (leadingCoeff_taylor _ _).symm)
      (sub_pos.mpr (mul_lt_of_lt_one_right hz hu.2))]
    simp only [G, eval_sub, taylor_eval]

private theorem polynomial_square {z : ℝ} (hz : 0 < z) (p : ℝ[X]) :
    Integrable (fun w => (observe z w (poly z p))^2) law := by
  refine ⟨((measurable_poly z p).pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)).mpr ?_⟩
  rw [energy_poly p hz]
  exact ENNReal.ofReal_lt_top

private theorem polynomial_domain {z : ℝ} (hz : 0 < z) (p : ℝ[X]) :
    MemLp (fun w => observe z w (poly z p)) 2 law :=
  (memLp_two_iff_integrable_sq (measurable_poly z p).aestronglyMeasurable).mpr
    (polynomial_square hz p)

private theorem polynomial_isometry {z : ℝ} (hz : 0 < z) (p : ℝ[X]) :
    (∫ w, (observe z w (poly z p))^2 ∂law) = ∫ t, (p.eval t)^2 ∂seg z := by
  have h := energy_poly p hz
  rw [← ofReal_integral_eq_lintegral_ofReal (polynomial_square hz p)
      (Eventually.of_forall fun _ => sq_nonneg _)] at h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] using
    congrArg ENNReal.toReal h

variable {z : ℝ}

theorem observation_mem (hz : 0 < z) (f : Profile z) :
    MemLp (fun w => observe z w f) 2 law :=
  (extend_norm (observe z) (polynomial_domain hz) (polynomial_isometry hz) f).choose


theorem isometry (hz : 0 < z) (f g : Profile z) :
    (∫ w, observe z w f * observe z w g ∂law) = ⟪f,g⟫ :=
  extend_inner (observe z) (polynomial_domain hz) (polynomial_isometry hz) f g

theorem gram (hz : 0 < z) {f g : ℝ → ℝ} (hf : MemLp f 2 (seg z)) (hg : MemLp g 2 (seg z)) :
    (∫ w, observe z w (hf.toLp _) * observe z w (hg.toLp _) ∂law) =
      ∫ t, f t * g t ∂seg z :=
  (isometry hz _ _).trans (inner_integral hf hg)


theorem step_gram (hz : 0 < z) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ w, observe z w (stepClass z a) * observe z w (stepClass z b) ∂law) =
      min (min z a) b := by
  rw [isometry hz]
  unfold stepClass
  rw [← stepClass, step_inner]
  unfold step seg
  rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc, sub_zero, smul_eq_mul, mul_one]
  exact max_eq_left (le_min (le_min hz.le ha) hb)


theorem projection_le (hz : 0 < z) (f : Profile z) (S : Set Sample) :
    (∫ w in S, (observe z w f)^2 ∂law) ≤ ‖f‖^2 := by
  have h := observation_mem hz f
  refine (setIntegral_le_integral
    ((memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h)
    (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq ?_
  simp_rw [sq]
  exact (isometry hz f f).trans (by rw [real_inner_self_eq_norm_sq, sq])


theorem truncations (hz : 0 < z) (f g : Profile z) :
    Tendsto (fun n : ℕ => ∫ w in {w : Sample | w.1 < n},
      observe z w f * observe z w g ∂law) atTop (𝓝 ⟪f,g⟫) := by
  let S := fun n : ℕ => {w : Sample | w.1 < n}
  have hs (n : ℕ) : MeasurableSet (S n) := measurableSet_lt measurable_fst measurable_const
  have hm : Monotone S := fun _ _ h _ hw => lt_of_lt_of_le hw h
  have hu : ⋃ n, S n = univ := eq_univ_of_forall fun w =>
    mem_iUnion.mpr ⟨w.1+1, Nat.lt_succ_self _⟩
  have hi : Integrable (fun w => observe z w f * observe z w g) law :=
    (observation_mem hz f).integrable_mul (observation_mem hz g)
  have he := tendsto_setIntegral_of_monotone hs hm (hi.integrableOn (s := ⋃ n, S n))
  rw [hu, setIntegral_univ, isometry hz] at he
  exact he




def lengths : ℕ → Stream → ℝ → List ℝ
  | 0, _, z => [z]
  | n+1, r, z =>
    let x := z * clip (r 0)
    x :: lengths n (fun i => r (i+1)) (z-x)

def residual : ℕ → Stream → ℝ → ℝ
  | 0, _, z => z
  | n+1, r, z => residual n (fun i => r (i+1)) (z - z * clip (r 0))

theorem lengths_sum (n : ℕ) (r : Stream) (z : ℝ) :
    (lengths n r z).sum = z := by
  induction n generalizing r z with
  | zero => simp [lengths]
  | succ n ih => simp only [lengths, List.sum_cons, ih]; ring

private theorem first_difference (x : ℝ) (φ : ℝ → ℝ) (l : List ℝ) (t : ℝ) :
    Wave.diff (fun v => φ v - φ (v-x)) l t = Wave.diff φ (x :: l) t := by
  induction l generalizing t with
  | nil => simp only [Wave.diff]
  | cons y l ih =>
    rw [Wave.diff, ih, ih, ← Wave.diff, Wave.diff_perm _ (List.Perm.swap x y l)]

theorem stopped_difference (n : ℕ) (r : Stream) (z a : ℝ) (φ : ℝ → ℝ) :
    stopped n r z (fun t => -φ (a-t)) =
      Wave.diff φ (lengths n r z) a / Real.sqrt (residual n r z) := by
  induction n generalizing r z φ with
  | zero =>
    simp only [stopped, lengths, residual, Wave.diff, smul_eq_mul, sub_zero, div_eq_mul_inv]
    ring
  | succ n ih =>
    let x := z * clip (r 0)
    have h : (fun t => -φ (a-t) - -φ (a-(t+x))) =
        (fun t => -(φ (a-t) - φ (a-t-x))) := by
      ext t
      rw [← sub_sub]
      ring
    rw [stopped, h, ih _ _ (fun v => φ v - φ (v-x)), first_difference]
    rfl

theorem step_observation (hz : 0 < z) {a : ℝ} (ha : 0 ≤ a) (w : Sample) :
    observe z w (stepClass z a) =
      Wave.X (lengths w.1 w.2 z) a / Real.sqrt (residual w.1 w.2 z) := by
  unfold Wave.X
  rw [observe_apply, ← stopped_difference _ _ _ _ Wave.ramp]
  apply stopped_congr _ _ hz.le (c := a)
  intro t ht
  rw [← isometry hz, step_gram hz ht.1 ha, min_eq_right ht.2]
  unfold Wave.ramp
  simp only [min_def, max_def]
  split_ifs <;> linarith


theorem ramp_gram (hz : 0 < z) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ w : Sample, Wave.X (lengths w.1 w.2 z) a * Wave.X (lengths w.1 w.2 z) b /
      residual w.1 w.2 z ∂law) = min (min z a) b := by
  rw [← step_gram hz ha hb]
  apply integral_congr_ae
  filter_upwards with w
  have hn (n : ℕ) (r : Stream) (s : ℝ) (hs : 0 ≤ s) : 0 ≤ residual n r s := by
    induction n generalizing r s with
    | zero => exact hs
    | succ n ih =>
      exact ih _ _ (sub_nonneg.mpr (mul_le_of_le_one_right hs (min_le_right _ _)))
  rw [step_observation hz ha, step_observation hz hb, div_mul_div_comm, ← sq,
    Real.sq_sqrt (hn _ _ _ hz.le)]


theorem singleton_mass : law.restrict {w : Sample | w.1 = 0} = Measure.dirac (0,0) := by
  have hm : MeasurableSet {w : Sample | w.1 = 0} :=
    measurable_fst (measurableSet_singleton 0)
  have hmap (n : ℕ) : Measurable (Prod.mk n : Stream → Sample) :=
    measurable_const.prodMk measurable_id
  ext s hs
  rw [Measure.restrict_apply hs, law, Measure.sum_apply _ (hs.inter hm), tsum_eq_single 0]
  · rw [Measure.map_apply (hmap _) (hs.inter hm), cube, Measure.dirac_apply, Measure.dirac_apply]
    by_cases h : (0, (0 : Stream)) ∈ s
    · rw [indicator_of_mem (show (0 : Stream) ∈ Prod.mk 0 ⁻¹' (s ∩ {w | w.1 = 0}) from ⟨h,rfl⟩),
        indicator_of_mem h]; rfl
    · rw [indicator_of_notMem (show (0 : Stream) ∉ Prod.mk 0 ⁻¹' (s ∩ {w | w.1 = 0}) from
        fun h' => h h'.1), indicator_of_notMem h]
  · intro i hi
    rw [Measure.map_apply (hmap _) (hs.inter hm)]
    have he : Prod.mk i ⁻¹' (s ∩ {w : Sample | w.1 = 0}) = ∅ := by
      ext r
      simp [hi]
    rw [he, measure_empty]

theorem observe_terminal (hz : 0 < z) {f : ℝ → ℝ} (hf : MemLp f 2 (seg z)) :
    observe z (0,0) (hf.toLp _) = (∫ t, f t ∂seg z) / Real.sqrt z := by
  simp only [observe_apply, step_inner, min_self, min_eq_right hz.le, stopped,
    seg, Ioc_self, Measure.restrict_empty, integral_zero_measure, sub_zero,
    smul_eq_mul, div_eq_mul_inv, mul_comm]


theorem covariance (hz : 0 < z) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (seg z)) (hg : MemLp g 2 (seg z)) :
    (∫ w in {w : Sample | w.1 ≠ 0}, observe z w (hf.toLp _) * observe z w (hg.toLp _) ∂law) =
    (∫ t, f t * g t ∂seg z) - (∫ t, f t ∂seg z) * (∫ t, g t ∂seg z) / z := by
  have hm : MeasurableSet {w : Sample | w.1 = 0} :=
    measurable_fst (measurableSet_singleton 0)
  have hi : Integrable (fun w => observe z w (hf.toLp _) * observe z w (hg.toLp _)) law :=
    (observation_mem hz _).integrable_mul (observation_mem hz _)
  have h := integral_add_compl hm hi
  rw [singleton_mass, integral_dirac, observe_terminal hz, observe_terminal hz,
    div_mul_div_comm, ← sq, Real.sq_sqrt hz.le, gram hz hf hg] at h
  exact eq_sub_of_add_eq' h

end SpectralChen.Shape
end
end
