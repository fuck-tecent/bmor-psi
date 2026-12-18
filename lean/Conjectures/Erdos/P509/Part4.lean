import Mathlib
import Conjectures.Erdos.P509.Part3
/-
Erdős 509, ported to Goldbach (toolchain v4.36.0, Mathlib fc4f59e5).
Source: lefttosolve2/open-math-agents pull request 298833, author ksepehr,
file proofs/Erdos509.erdos_509.lean at commit 20df56514ddfece41847a827cc3bfc15aedffc86.
https://github.com/lefttosolve2/open-math-agents/pull/298833
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Changes: the statement of Erdos509.BoundedDiscCover is inlined as ECover.Goal,
the file is split into modules, and the final theorem is named for the task.
-/
section

/- Linear perturbations of a quadratic functional on continuous test functions. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

def quadY (μ : Measure ℂ) (f q : ℂ → ℝ) := ∫ z, q z ^ 2 * f z ∂μ

def objY (μ ν : Measure ℂ) (f q : ℂ → ℝ) :=
  2 * (∫ z, q z * f z ∂ν) - quadY μ f q

variable {μ ν : Measure ℂ} {U V f q g : ℂ → ℝ} {B : ℝ}

set_option maxHeartbeats 2000000 in
theorem lin_step (s : Regular ν V) (hf : Continuous f)
    (hq : Continuous q) (hg : Continuous g) (t : ℝ) :
    (∫ z, (q z + t*g z) * f z ∂ν) =
      (∫ z, q z * f z ∂ν) + t * ∫ z, g z * f z ∂ν := by
  let := s.prob
  have hi : Integrable (fun z => q z * f z) ν := int_cont s.bounded (by fun_prop)
  have hj : Integrable (fun z => g z * f z) ν := int_cont s.bounded (by fun_prop)
  rw [← integral_const_mul,← integral_add hi (hj.const_mul _)]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by ring

set_option maxHeartbeats 2000000 in
theorem quad_step (r : Regular μ U) (hf : Continuous f)
    (hq : Continuous q) (hg : Continuous g) (t : ℝ) :
    quadY μ f (fun z => q z + t*g z) =
      quadY μ f q + 2*t*(∫ z, q z * g z * f z ∂μ) + t^2 * quadY μ f g := by
  let := r.prob
  unfold quadY
  have hi : Integrable (fun z => q z ^ 2 * f z) μ := int_cont r.bounded (by fun_prop)
  have hj : Integrable (fun z => q z * g z * f z) μ := int_cont r.bounded (by fun_prop)
  have hk : Integrable (fun z => g z ^ 2 * f z) μ := int_cont r.bounded (by fun_prop)
  rw [← integral_const_mul,← integral_const_mul,← integral_add hi (hj.const_mul _),
    ← integral_add (hi.fun_add (hj.const_mul _)) (hk.const_mul _)]
  apply integral_congr_ae
  exact ae_of_all _ fun _ => by ring

set_option maxHeartbeats 2000000 in
theorem obj_step (r : Regular μ U) (s : Regular ν V) (hf : Continuous f)
    (hq : Continuous q) (hg : Continuous g) (t : ℝ) :
    objY μ ν f (fun z => q z + t * g z) =
      objY μ ν f q + 2*t*((∫ z, g z * f z ∂ν) - ∫ z, q z * g z * f z ∂μ)
      - t^2 * quadY μ f g := by
  rw [objY,lin_step s hf hq hg,quad_step r hf hq hg,objY]
  ring

set_option maxHeartbeats 2000000 in
theorem quad_smul (μ : Measure ℂ) (f q : ℂ → ℝ) (t : ℝ) :
    quadY μ f (fun z => t * q z) = t^2 * quadY μ f q := by
  unfold quadY
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

set_option maxHeartbeats 2000000 in
theorem adjust_quad (hB : 0 ≤ B) (hall : ∀ q, Continuous q → objY μ ν f q ≤ B)
    (hq : Continuous q) :
    ∃ p, Continuous p ∧ quadY μ f p ≤ B ∧ objY μ ν f q ≤ objY μ ν f p := by
  by_cases h : quadY μ f q ≤ B
  · exact ⟨q,hq,h,le_rfl⟩
  have hp : 0 < quadY μ f q := hB.trans_lt (lt_of_not_ge h)
  let L := ∫ z, q z * f z ∂ν
  let t := L / quadY μ f q
  let p := fun z => t * q z
  have hc : Continuous p := continuous_const.mul hq
  have ht : t * quadY μ f q = L := div_mul_cancel₀ _ hp.ne'
  have hl : (∫ z, p z * f z ∂ν) = t * L := by
    unfold p L
    simp only [mul_assoc,integral_const_mul]
  have he : objY μ ν f p = quadY μ f p := by
    rw [objY,hl,← ht,quad_smul]
    ring
  refine ⟨p,hc,he.ge.trans (hall p hc),?_⟩
  rw [he,quad_smul,objY]
  change 2 * L - _ ≤ _
  rw [← ht]
  nlinarith [mul_nonneg (sq_nonneg (t-1)) hp.le]

end ECover
end

end

section

/- Nearly optimal tests recover the target integrals of continuous functions. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

set_option maxHeartbeats 2000000 in
theorem first_variation_seq {A G : ℕ → ℝ} {D C H : ℝ}
    (ha : Tendsto A atTop (𝓝 D))
    (hb : ∀ n t, A n + 2*t*(H - G n) - t^2*C ≤ D) :
    Tendsto G atTop (𝓝 H) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht0 : Tendsto (fun t : ℝ => t * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t * C) (𝓝[>] 0) (𝓝 (0*C)) from
      (tendsto_nhdsWithin_of_tendsto_nhds (f := fun t : ℝ => t) tendsto_id).mul_const C)
  obtain ⟨t,ht,htc⟩ := (eventually_mem_nhdsWithin.and
    (ht0.eventually (gt_mem_nhds he))).exists
  change 0 < t at ht
  change t*C < ε at htc
  filter_upwards [ha.eventually (lt_mem_nhds (show D-t*ε < D by
    linarith [mul_pos ht he]))] with n hn
  change D - t*ε < A n at hn
  rw [Real.dist_eq,abs_lt]
  constructor
  · exact (mul_lt_mul_iff_right₀ ht).mp (by nlinarith [hb n t,mul_lt_mul_of_pos_left htc ht])
  · exact (mul_lt_mul_iff_right₀ ht).mp (by nlinarith [hb n (-t),mul_lt_mul_of_pos_left htc ht])

set_option maxHeartbeats 2000000 in
theorem weak_tests {μ ν : Measure ℂ} {U V f : ℂ → ℝ} {B : ℝ}
    (r : Regular μ U) (s : Regular ν V)
    (hf : Continuous f) (hp : ∀ z, 0 < f z) (hB : 0 ≤ B)
    (hall : ∀ q, Continuous q → objY μ ν f q ≤ B) :
    ∃ q : ℕ → ℂ → ℝ, (∀ n, Continuous (q n)) ∧ (∀ n, quadY μ f (q n) ≤ B) ∧
      ∀ g : ℂ → ℝ, Continuous g → Tendsto (fun n => ∫ z, q n z * g z ∂μ) atTop
        (𝓝 (∫ z, g z ∂ν)) := by
  let S := {x | ∃ p : ℂ → ℝ, Continuous p ∧ objY μ ν f p = x}
  have hn : S.Nonempty := ⟨_,fun _ => 0,continuous_const,rfl⟩
  have hu : BddAbove S := by
    refine ⟨B,?_⟩
    rintro x ⟨p,hp',rfl⟩
    exact hall p hp'
  obtain ⟨u,_,ht,hm⟩ := exists_seq_tendsto_sSup hn hu
  choose p hpc he using hm
  choose q hqc hqb hq using fun n => adjust_quad hB hall (hpc n)
  have hsup (a : ℂ → ℝ) (ha : Continuous a) : objY μ ν f a ≤ sSup S :=
    le_csSup hu ⟨a,ha,rfl⟩
  have hlim : Tendsto (fun n => objY μ ν f (q n)) atTop (𝓝 (sSup S)) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun n => (he n).ge.trans (hq n)) (fun n => hsup _ (hqc n))
  refine ⟨q,hqc,hqb,?_⟩
  intro g hg
  let h := fun z => g z / f z
  have hc : Continuous h := hg.div hf fun z => (hp z).ne'
  have hk (z : ℂ) : h z * f z = g z := div_mul_cancel₀ _ (hp z).ne'
  refine first_variation_seq (C := quadY μ f h) hlim ?_
  intro n t
  have he' := hsup (fun z => q n z + t * h z) (by fun_prop)
  rw [obj_step r s hf (hqc n) hc] at he'
  simpa only [mul_assoc,hk] using he'

end ECover
end

end

section

/- Symmetric integration of the first variation kernel. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

def mixY (μ : Measure ℂ) (p : ℂ → ℝ) (z : ℂ) := ∫ w, p w * slopeY (z-w) ∂μ

variable {μ ν : Measure ℂ} {U V p q : ℂ → ℝ}

set_option maxHeartbeats 2000000 in
theorem int_mixY (r : Regular μ U) (hp : Continuous p) (z : ℂ) :
    Integrable (fun w => p w * slopeY (z-w)) μ := by
  let := r.prob
  exact (int_cont r.bounded hp).mul_bdd (int_slopeY μ z).aestronglyMeasurable
    (ae_of_all _ fun _ => slopeY_norm _)

set_option maxHeartbeats 2000000 in
theorem cont_mixY (r : Regular μ U) (hp : Continuous p) :
    Continuous (mixY μ p) := by
  let := r.prob
  let := r.na
  apply continuous_iff_continuousAt.mpr
  intro z
  unfold mixY
  apply continuousAt_of_dominated (bound := fun w => ‖p w‖)
    (Eventually.of_forall fun x => (int_mixY r hp x).aestronglyMeasurable)
    _ (int_cont r.bounded hp.norm)
  · exact (μ.ae_ne z).mono fun w h => continuousAt_const.mul (slopeY_cont_at h)
  · refine Eventually.of_forall fun x => ae_of_all _ fun w => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (slopeY_norm _)

set_option maxHeartbeats 2000000 in
theorem swap_mixY (r : Regular μ U) (s : Regular ν V) (hp : Continuous p)
    (hq : Continuous q) :
    (∫ z, p z * mixY ν q z ∂μ) = ∫ w, q w * mixY μ p w ∂ν := by
  let := r.prob
  let := s.prob
  have hi : Integrable (fun x : ℂ × ℂ => p x.1 * q x.2) (μ.prod ν) :=
    int_cont_prod r.bounded s.bounded (by fun_prop)
  have hm : Measurable (fun x : ℂ × ℂ => slopeY (x.1-x.2)) :=
    meas_slopeY.comp (continuous_fst.sub continuous_snd).measurable
  have hprod := hi.mul_bdd hm.aestronglyMeasurable (ae_of_all _ fun _ => slopeY_norm _)
  calc
    _ = ∫ z, ∫ w, p z * q w * slopeY (z-w) ∂ν ∂μ := by
      simp only [mixY,mul_assoc,integral_const_mul]
    _ = ∫ w, ∫ z, p z * q w * slopeY (z-w) ∂μ ∂ν :=
      integral_integral_swap hprod
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun w => ?_
      change (∫ z, p z * q w * slopeY (z-w) ∂μ) = q w * mixY μ p w
      rw [mixY,← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => by dsimp; rw [slopeY_symm z w]; ring)

set_option maxHeartbeats 2000000 in
theorem swap_avgY (r : Regular μ U) (s : Regular ν V) (hp : Continuous p) :
    (∫ z, p z * avgY ν z ∂μ) = ∫ w, mixY μ p w ∂ν := by
  simpa only [avgY,mixY,one_mul] using
    swap_mixY r s hp (show Continuous (fun _ : ℂ => (1:ℝ)) from continuous_const)

set_option maxHeartbeats 2000000 in
theorem mix_bound (r : Regular μ U) (hp : Continuous p) (hq : Continuous q) :
    2 * (∫ z, p z * mixY μ q z ∂μ) ≤ quadY μ (avgY μ) p + quadY μ (avgY μ) q := by
  let := r.prob
  let := r.na
  have hc : Continuous (fun z => q z ^ 2) := by fun_prop
  have he := swap_avgY r r hc
  have hj : Integrable (fun z => p z ^ 2 * avgY μ z) μ :=
    int_cont r.bounded (by have := cont_avgY μ; fun_prop)
  have hi : Integrable (fun z => p z * mixY μ q z) μ :=
    int_cont r.bounded (hp.mul (cont_mixY r hq))
  have hk := int_cont (μ := μ) r.bounded (cont_mixY r hc)
  unfold quadY
  rw [he,← integral_add hj hk,← integral_const_mul]
  refine integral_mono (hi.const_mul _) (hj.add hk) fun z => ?_
  change 2 * (p z * mixY μ q z) ≤ p z ^ 2 * avgY μ z + mixY μ (fun w => q w ^ 2) z
  rw [mixY,avgY,mixY,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add ((int_slopeY μ z).const_mul _) (int_mixY r hc z)]
  refine integral_mono (((int_mixY r hq z).const_mul _).const_mul _)
    (((int_slopeY μ z).const_mul _).add (int_mixY r hc z)) fun w => ?_
  dsimp
  nlinarith [mul_nonneg (sq_nonneg (p z-q w)) (slopeY_mem (z-w)).1]

end ECover
end

end

section

/- A strict test function from two successive weak limits of signed trials. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {μ ν : Measure ℂ} {U V b : ℂ → ℝ}

set_option maxHeartbeats 2000000 in
theorem strict_obj (r : Regular μ U) (s : Regular ν V)
    (hp : ∀ z, 0 < avgY μ z) (hb : Continuous b)
    (hz : ∀ᵐ z ∂ν, b z = 0) (hg : 0 < ∫ z, b z * avgY ν z ∂μ) :
    ∃ q, Continuous q ∧ (∫ z, avgY ν z ∂ν) < objY μ ν (avgY μ) q := by
  let := r.prob
  let := s.prob
  let := r.na
  let := s.na
  let J := ∫ z, avgY ν z ∂ν
  let G := ∫ z, b z * avgY ν z ∂μ
  let f := avgY μ
  have hf := cont_avgY μ
  have hh := cont_avgY ν
  have hj : 0 ≤ J := integral_nonneg fun z => avgY_nonneg _ _
  by_contra! h
  obtain ⟨q,hq,hbq,hw⟩ := weak_tests r s hf hp hj h
  have hlim (p : ℂ → ℝ) (hc : Continuous p) :
      2 * (∫ z, p z * avgY ν z ∂μ) ≤ quadY μ f p + J := by
    rw [swap_avgY r s hc]
    apply le_of_tendsto ((hw (mixY μ p) (cont_mixY r hc)).const_mul 2)
    refine Eventually.of_forall fun n => ?_
    rw [swap_mixY r r (hq n) hc]
    exact (mix_bound r hc (hq n)).trans (add_le_add le_rfl (hbq n))
  have hzero : (∫ z, b z * f z ∂ν) = 0 := by
    exact integral_eq_zero_of_ae (hz.mono fun z he => show b z * f z = 0 by rw [he,zero_mul])
  have htail : Tendsto (fun n => ∫ z, q n z * b z * f z ∂μ) atTop (𝓝 0) := by
    have he := hw (fun z => b z * f z) (hb.mul hf)
    rw [hzero] at he
    simpa only [mul_assoc] using he
  have hineq (t : ℝ) : 2 * (J + t*G) ≤ J + 2*t*0 + t^2 * quadY μ f b + J := by
    apply le_of_tendsto_of_tendsto (((hw _ hh).add_const (t*G)).const_mul 2)
      ((((htail.const_mul (2*t)).const_add J).add_const (t^2 * quadY μ f b)).add_const J)
    refine Eventually.of_forall fun n => ?_
    have hr := hlim (fun z => q n z + t * b z) (by fun_prop)
    rw [lin_step r hh (hq n) hb,quad_step r hf (hq n) hb] at hr
    exact hr.trans (add_le_add_left (add_le_add_left (add_le_add_left (hbq n) _) _) _)
  have he : Tendsto (fun t : ℝ => t * quadY μ f b) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t * quadY μ f b) (𝓝[>] 0)
      (𝓝 (0 * quadY μ f b)) from
        (tendsto_nhdsWithin_of_tendsto_nhds (f := fun t : ℝ => t) tendsto_id).mul_const _)
  obtain ⟨t,ht,htg⟩ := (eventually_mem_nhdsWithin.and (he.eventually (gt_mem_nhds hg))).exists
  change 0 < t at ht
  change t * quadY μ f b < G at htg
  nlinarith [hineq t,mul_lt_mul_of_pos_left htg ht,show 0 < t*G from mul_pos ht hg]

end ECover
end

end

section

/- Strict positivity of the vertical variation and its cross terms. -/
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace ECover

def StrictY : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : ι → Set ℂ) (μ : Measure ℂ) (U : ℂ → ℝ),
    (∀ i, Piece (A i)) → Apart A → (0 : ℂ) ∈ ⋃ i, A i →
    Cert (⋃ i, A i) μ U (level (⋃ i, A i)) →
    Full (⋃ i, A i) U (level (⋃ i, A i)) →
    (∃ z ∈ ⋃ i, A i, z.im ≠ 0) →
    (∀ z, 0 < avgY μ z) ∧ ∀ J, Proper J →
      ∀ (ν : Measure ℂ) (V : ℂ → ℝ), Cert (Block A J) ν V (level (Block A J)) →
        0 < ∫ z, avgY (μ.restrict (Block A J)ᶜ) z ∂ν

end ECover
end

end

section

/- An equilibrium carried by a horizontal line has all its minimum points on that line. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {μ : Measure ℂ} {U : ℂ → ℝ} {K : Set ℂ} {M b : ℝ}

set_option maxHeartbeats 2000000 in
theorem horizontal_nearer {x w : ℂ} (hw : w.im = b) (hx : x.im ≠ b) :
    ‖(⟨x.re,b⟩ : ℂ) - w‖ < ‖x-w‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,hw,sub_self,mul_zero,add_zero]
  linarith [mul_self_pos.mpr (sub_ne_zero.mpr hx)]

set_option maxHeartbeats 2000000 in
theorem Cert.on_line (c : Cert K μ U M) (hc : ∀ᵐ w ∂μ, w.im = b) :
    ∀ x ∈ K, x.im = b := by
  let := c.prob
  intro x hx
  by_contra hbad
  let y : ℂ := ⟨x.re,b⟩
  let d := |x.im-b|/2
  have hd : 0 < d := half_pos (abs_pos.mpr (sub_ne_zero.mpr hbad))
  have ha : ∀ᵐ w ∂μ, d < ‖x-w‖ := by
    filter_upwards [hc] with w hw
    have hi := Complex.abs_im_le_norm (x-w)
    rw [Complex.sub_im,hw] at hi
    unfold d
    exact (half_lt_self (abs_pos.mpr (sub_ne_zero.mpr hbad))).trans_le hi
  have hl : ∀ᵐ w ∂μ, cut d (y-w) < cut d (x-w) := by
    filter_upwards [hc,ha] with w hw hg
    rw [cut,cut,max_eq_right hg.le]
    exact Real.log_lt_log (hd.trans_le (le_max_left _ _))
      (max_lt hg (horizontal_nearer hw hbad))
  have hi := int_cut c.bounded hd y
  have hj := int_cut c.bounded hd x
  have hle : (fun w => cut d (y-w)) ≤ᵐ[μ] (fun w => cut d (x-w)) :=
    hl.mono fun _ h => h.le
  have hh : pot d μ x ≤ pot d μ y := by
    rw [← c.toRegular.away hd (ha.mono fun _ h => h.le),c.eq _ hx]
    exact (c.low y).trans (c.toRegular.le_pot hd y)
  have he := (integral_eq_iff_of_ae_le hi hj hle).mp
    (le_antisymm (integral_mono_ae hi hj hle) hh)
  obtain ⟨w,hw,hw'⟩ := (hl.and he).exists
  exact hw.ne hw'

set_option maxHeartbeats 2000000 in
theorem zero_avgY [IsFiniteMeasure μ] {x : ℂ} (h : avgY μ x = 0) :
    ∀ᵐ w ∂μ, w.im = x.im := by
  have hz := (integral_eq_zero_iff_of_nonneg
    (fun w => (slopeY_mem (x-w)).1) (int_slopeY μ x)).mp h
  filter_upwards [hz] with w hw
  by_contra hne
  have hn : x ≠ w := fun hh => hne (congrArg Complex.im hh.symm)
  have hi : (x-w).im ≠ 0 := by rw [Complex.sub_im]; exact sub_ne_zero.mpr (Ne.symm hne)
  have hp : 0 < slopeY (x-w) :=
    div_pos (sq_pos_of_ne_zero hi) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr hn)))
  exact hp.ne' hw

set_option maxHeartbeats 2000000 in
theorem Cert.pos_avgY (c : Cert K μ U M) (hz : (0:ℂ) ∈ K)
    (hx : ∃ z ∈ K, z.im ≠ 0) : ∀ z, 0 < avgY μ z := by
  let := c.prob
  intro z
  by_contra! hn
  have hh := c.on_line (zero_avgY (hn.antisymm (avgY_nonneg μ z)))
  obtain ⟨w,hw,hne⟩ := hx
  exact hne ((hh w hw).trans (hh _ hz).symm)

end ECover
end

end

section

/- Positive cross interactions with the omitted components. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

-- Adapted from the real line to the complex plane.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afb40598c4ac244daec7f6b5602b7db8f96d583d/proofs/mo-452283.lean#L189-L200 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
private lemma frontier_closed_union {s t : Set ℂ}
    (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t) :
    frontier (s ∪ t) = frontier s ∪ frontier t := by
  have hi : interior (s ∪ t) = interior s ∪ interior t :=
    interior_union_of_disjoint_closure (by rwa [hs.closure_eq, ht.closure_eq])
  rw [(hs.union ht).frontier_eq, hs.frontier_eq, ht.frontier_eq, hi]
  ext x
  have hx : ¬ (x ∈ s ∧ x ∈ t) := fun h => (Set.disjoint_left.mp hd h.1) h.2
  have hsx : x ∈ interior s → x ∈ s := fun h => interior_subset h
  have htx : x ∈ interior t → x ∈ t := fun h => interior_subset h
  simp only [Set.mem_sdiff, mem_union]
  tauto

variable {K X : Set ℂ} {μ ν : Measure ℂ} {U V : ℂ → ℝ} {M N : ℝ}

set_option maxHeartbeats 2000000 in
theorem omitted_charge {ι : Type} [Finite ι] [Nonempty ι] {A : ι → Set ℂ}
    (hA : ∀ i, Piece (A i)) (ha : Apart A)
    (c : Cert (⋃ i, A i) μ U M) (hf : Full (⋃ i, A i) U M)
    {J : Set ι} (hJ : Proper J) : 0 < μ (Block A J)ᶜ := by
  let X := Block A J
  let Y := Block A Jᶜ
  have hx : Family X := family_block hA hJ.1
  have hy : Family Y := family_block hA hJ.2
  have hd : Disjoint X Y := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hw
    have hne : (i : ι) ≠ (j : ι) := fun h => j.2 (h ▸ i.2)
    exact disjoint_left.mp (ha _ _ hne) hi hj
  have he : (⋃ i, A i) = X ∪ Y := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      by_cases hj : i ∈ J
      · exact Or.inl (mem_iUnion.mpr ⟨⟨i,hj⟩,hi⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨i,hj⟩,hi⟩)
    · rintro (hz|hz) <;> obtain ⟨i,hi⟩ := mem_iUnion.mp hz <;>
        exact mem_iUnion.mpr ⟨i.val,hi⟩
  have hu : Y ≠ univ := by
    obtain ⟨x,hx'⟩ := hx.nonempty
    intro h
    exact disjoint_left.mp hd hx' (h.symm ▸ mem_univ x)
  obtain ⟨y,hy'⟩ := nonempty_frontier_iff.mpr ⟨hy.nonempty,hu⟩
  have hm : y ∈ frontier (⋃ i, A i) := by
    rw [he,frontier_closed_union hx.compact.isClosed hy.compact.isClosed hd]
    exact Or.inr hy'
  have hsup := c.support_frontier hf (family_union hA).compact hm
  have hyx : y ∈ Xᶜ := fun h => disjoint_left.mp hd h (hy.compact.isClosed.frontier_subset hy')
  exact (Measure.mem_support_iff_forall y).mp hsup Xᶜ (hx.compact.isClosed.isOpen_compl.mem_nhds hyx)

set_option maxHeartbeats 2000000 in
theorem cross_avgY_pos (c : Cert K μ U M) (d : Cert X ν V N)
    (hX : IsCompact X) (hμ : 0 < μ Xᶜ)
    (hz : (0:ℂ) ∈ K) (hx : ∃ z ∈ K, z.im ≠ 0) :
    0 < ∫ z, avgY (μ.restrict Xᶜ) z ∂ν := by
  let := c.prob
  let := d.prob
  let := c.na
  have hne : NeZero (μ Xᶜ) := ⟨hμ.ne'⟩
  let ρ := μ.restrict Xᶜ
  have hi := int_cont d.bounded (cont_avgY ρ)
  have hge : 0 ≤ avgY ρ := fun z => avgY_nonneg ρ z
  by_contra! hbad
  have he := (integral_eq_zero_iff_of_nonneg hge hi).mp
    (le_antisymm hbad (integral_nonneg hge))
  obtain ⟨x,hx0⟩ := he.exists
  have hρ := zero_avgY (μ := ρ) (x := x) hx0
  have hν : ∀ᵐ z ∂ν, z.im = x.im := by
    filter_upwards [he] with z hz'
    obtain ⟨w,hw,hw'⟩ := (hρ.and (zero_avgY (μ := ρ) (x := z) hz')).exists
    exact hw'.symm.trans hw
  have hm : ∀ᵐ z ∂μ, z.im = x.im := by
    apply ae_of_ae_restrict_of_ae_restrict_compl X _ hρ
    exact (ae_restrict_mem hX.measurableSet).mono (d.on_line hν)
  obtain ⟨z,hz',hbad'⟩ := hx
  exact hbad' (((c.on_line hm) z hz').trans ((c.on_line hm) 0 hz).symm)

set_option maxHeartbeats 2000000 in
theorem strictY : StrictY := by
  intro ι fi ne A μ U ha hap hz c hf hx
  refine ⟨c.pos_avgY hz hx,?_⟩
  intro J hJ ν V d
  exact cross_avgY_pos c d (family_block ha hJ.1).compact
    (omitted_charge ha hap c hf hJ) hz hx

end ECover
end

end

section

/- Approximating the quadratic objective by globally Lipschitz trial functions. -/
open MeasureTheory Set Filter Topology Metric Real
open scoped NNReal
noncomputable section
namespace ECover

set_option maxHeartbeats 2000000 in
theorem lip_close {K : Set ℂ} (hk : IsCompact K) (hn : K.Nonempty)
    {q : ℂ → ℝ} (hq : Continuous q) {ε : ℝ} (he : 0 < ε) :
    ∃ (p : ℂ → ℝ) (L : ℝ≥0), LipschitzWith L p ∧ ∀ x ∈ K, |p x - q x| ≤ ε := by
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hk.uniformContinuousOn_of_continuous hq.continuousOn) ε he
  obtain ⟨B,hB⟩ := hk.bddAbove_image hq.abs.continuousOn
  have hbd : ∀ x ∈ K, |q x| ≤ B := fun _ hx => hB (mem_image_of_mem _ hx)
  have hb := (abs_nonneg _).trans (hbd _ hn.some_mem)
  let L : ℝ≥0 := ⟨2*B/δ,by positivity⟩
  have hl : (0 : ℝ) ≤ L := L.coe_nonneg
  have hlδ : (L : ℝ)*δ = 2*B := div_mul_cancel₀ _ hd.ne'
  let F := fun x y : ℂ => q y + L * dist x y
  have hc (x : ℂ) : Continuous (F x) := by unfold F; fun_prop
  choose a ha hm using fun x => hk.exists_isMinOn hn (hc x).continuousOn
  let p := fun x => F x (a x)
  have hs (x y : ℂ) : p x - p y ≤ L * dist x y := by
    have hm' : F x (a x) ≤ F x (a y) := hm x (ha y)
    have ht := mul_le_mul_of_nonneg_left (dist_triangle x y (a y)) hl
    unfold p F
    unfold F at hm'
    linarith
  refine ⟨p,L,LipschitzWith.of_dist_le_mul (fun x y => ?_),?_⟩
  · rw [Real.dist_eq,abs_le]
    have h := hs y x
    rw [dist_comm y x] at h
    exact ⟨by linarith,hs x y⟩
  intro x hx
  have hu : p x ≤ q x := by
    have hm' : F x (a x) ≤ F x x := hm x hx
    simpa [p,F] using hm'
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  unfold p F
  rcases le_total (dist x (a x)) δ with hh|hh
  · have he' := hδ x hx (a x) (ha x) hh
    rw [Real.dist_eq] at he'
    linarith [(abs_le.mp he').2,mul_nonneg hl (dist_nonneg (x := x) (y := a x))]
  · linarith [(abs_le.mp (hbd x hx)).2,(abs_le.mp (hbd _ (ha x))).1,
      mul_le_mul_of_nonneg_left hh hl]

set_option maxHeartbeats 2000000 in
theorem lip_pow_limit {μ : Measure ℂ} {U f q : ℂ → ℝ} {p : ℕ → ℂ → ℝ}
    (r : Regular μ U) (hf : Continuous f) (hq : Continuous q) (hp : ∀ n, Continuous (p n))
    (hh : ∀ᵐ z ∂μ, ∀ n, |p n z - q z| ≤ 1 / ((n:ℝ)+1)) (d : ℕ) :
    Tendsto (fun n => ∫ z, (p n z)^d * f z ∂μ) atTop (𝓝 (∫ z, (q z)^d * f z ∂μ)) := by
  let := r.prob
  refine tendsto_integral_of_dominated_convergence (fun z => (|q z|+1)^d * |f z|)
    (fun n => ((hp n).pow d |>.mul hf).aestronglyMeasurable)
    (int_cont r.bounded (by fun_prop)) ?_ ?_
  · intro n
    filter_upwards [hh] with z hz
    have hn : 1 / ((n:ℝ)+1) ≤ 1 := div_le_self zero_le_one (by simp)
    have hu : |p n z| ≤ |q z| + 1 := by
      linarith [abs_sub_abs_le_abs_sub (p n z) (q z), hz n]
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu _) (abs_nonneg _)
  · filter_upwards [hh] with z hz
    have hc : Tendsto (fun n => p n z) atTop (𝓝 (q z)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simp only [Real.dist_eq]
      exact squeeze_zero (fun _ => abs_nonneg _) hz tendsto_one_div_add_atTop_nhds_zero_nat
    exact (hc.pow d).mul_const _

set_option maxHeartbeats 2000000 in
theorem lip_obj {μ ν : Measure ℂ} {U V f q : ℂ → ℝ} {B : ℝ}
    (r : Regular μ U) (s : Regular ν V) (hf : Continuous f) (hq : Continuous q)
    (h : B < objY μ ν f q) :
    ∃ (p : ℂ → ℝ) (L : ℝ≥0), LipschitzWith L p ∧ B < objY μ ν f p := by
  let := r.prob
  obtain ⟨R,hR⟩ := r.bounded
  obtain ⟨S,hS⟩ := s.bounded
  let K := closedBall (0 : ℂ) (max R S)
  have hm : ∀ᵐ z ∂μ, z ∈ K := ae_closedBall (hR.mono fun _ hz => hz.trans (le_max_left _ _))
  have hn : ∀ᵐ z ∂ν, z ∈ K := ae_closedBall (hS.mono fun _ hz => hz.trans (le_max_right _ _))
  have hk : IsCompact K := isCompact_closedBall _ _
  choose p L hp he using fun n : ℕ =>
    lip_close hk (show K.Nonempty from hm.exists) hq (by positivity : 0 < 1/((n:ℝ)+1))
  have hc (n : ℕ) := (hp n).continuous
  have h1 := lip_pow_limit (p := p) s hf hq hc (hn.mono fun z hz n => he n z hz) 1
  have h2 := lip_pow_limit (p := p) r hf hq hc (hm.mono fun z hz n => he n z hz) 2
  simp only [pow_one] at h1
  have ht : Tendsto (fun n => objY μ ν f (p n)) atTop (𝓝 (objY μ ν f q)) :=
    (h1.const_mul 2).sub h2
  obtain ⟨n,hne⟩ := (ht.eventually (lt_mem_nhds h)).exists
  exact ⟨p n,L n,hp n,hne⟩

end ECover
end

end

section

/- Every proper subfamily admits a Lipschitz trial with a strict margin. -/
open MeasureTheory Set Filter Topology Metric Real
open scoped NNReal
noncomputable section
namespace ECover

variable {ι : Type} [Finite ι] {A : ι → Set ℂ} {μ ν : Measure ℂ} {U V : ℂ → ℝ}
  {J : Set ι} {M N : ℝ}

set_option maxHeartbeats 2000000 in
theorem block_trial (ha : ∀ i, Piece (A i)) (hd : Apart A)
    (c : Cert (⋃ i, A i) μ U M) (hJ : Proper J) (d : Cert (Block A J) ν V N)
    (hp : ∀ z, 0 < avgY μ z)
    (hg : 0 < ∫ z, avgY (μ.restrict (Block A J)ᶜ) z ∂ν) :
    ∃ (p : ℂ → ℝ) (L : ℝ≥0), LipschitzWith L p ∧
      (∫ z, avgY ν z ∂ν) < objY μ ν (avgY μ) p := by
  let := c.prob
  let := c.na
  let X := Block A J
  let Y := Block A Jᶜ
  have hx : IsClosed X := (family_block ha hJ.1).compact.isClosed
  have hy : IsClosed Y := (family_block (S := Jᶜ) ha hJ.2).compact.isClosed
  have hdis : Disjoint X Y := by
    rw [disjoint_left]
    intro z h h'
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h'
    have hne : (i : ι) ≠ (j : ι) := fun h => j.2 (h ▸ i.2)
    exact disjoint_left.mp (hd _ _ hne) hi hj
  obtain ⟨b,hb0,hb1,_⟩ := exists_continuous_zero_one_of_isClosed hx hy hdis
  have he : mixY μ b = avgY (μ.restrict Xᶜ) := by
    ext z
    rw [mixY,avgY,← integral_indicator hx.measurableSet.compl]
    apply integral_congr_ae
    filter_upwards [c.onK] with w hw
    by_cases hi : w ∈ X
    · rw [show b w = 0 from hb0 hi,zero_mul,indicator_of_notMem (notMem_compl_iff.mpr hi)]
    · have hw' : w ∈ Y := by
        obtain ⟨i,hi'⟩ := mem_iUnion.mp hw
        exact mem_iUnion.mpr ⟨⟨i,fun hj => hi (mem_iUnion.mpr ⟨⟨i,hj⟩,hi'⟩)⟩,hi'⟩
      rw [show b w = 1 from hb1 hw',one_mul,indicator_of_mem (show w ∈ Xᶜ from hi)]
  have hgap : 0 < ∫ z, b z * avgY ν z ∂μ := by
    rw [swap_avgY c.toRegular d.toRegular b.continuous,he]
    exact hg
  obtain ⟨q,hq,hobj⟩ := strict_obj c.toRegular d.toRegular hp b.continuous
    (d.onK.mono fun _ h => hb0 h) hgap
  exact lip_obj c.toRegular d.toRegular (cont_avgY μ) hq hobj

end ECover
end

end

section

/- Geometric statement for the enlargement of compressed continua. -/
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace ECover

def Sublevel : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (A : ι → Set ℂ) (μ : Measure ℂ) (U : ℂ → ℝ),
    (∀ i, Piece (A i)) → Apart A → (0 : ℂ) ∈ ⋃ i, A i →
    Cert (⋃ i, A i) μ U (level (⋃ i, A i)) →
    Full (⋃ i, A i) U (level (⋃ i, A i)) →
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ (S : ℂ → ℝ) (L : ℝ),
      Continuous S → L ≤ level (⋃ i, A i) →
      (∀ z, |S (press t z) - U z| ≤ 2*t) →
      (∀ z ∈ ⋃ i, A i, S (press t z) < L) →
      ∃ B : ι → Set ℂ, (∀ i, Piece (B i)) ∧
        (∀ i, press t '' A i ⊆ B i) ∧
        (∀ i, ∀ z ∈ B i, S z ≤ L) ∧
        (∀ i, ∀ z ∈ frontier (B i), S z = L) ∧
        (∀ i, ∀ z ∈ B i, ‖z‖ ≤ R)

end ECover
end

end

section

/- Compact continua between the open and closed sublevels, with explicit frontier control. -/
open MeasureTheory Set Filter Topology Metric
noncomputable section
namespace ECover

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afb40598c4ac244daec7f6b5602b7db8f96d583d/proofs/mo-188420.lean#L508-L523 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
lemma frontier_component_subset {α : Set ℂ} (hα : IsClosed α) {p : ℂ} (_hp : p ∈ αᶜ) :
    frontier (connectedComponentIn (αᶜ) p) ⊆ α := by
  have hopen : IsOpen (connectedComponentIn (αᶜ) p) :=
    hα.isOpen_compl.connectedComponentIn
  intro z hz
  by_contra hz_not
  have hz_mem : z ∈ αᶜ := hz_not
  have hopen_z : IsOpen (connectedComponentIn (αᶜ) z) := hα.isOpen_compl.connectedComponentIn
  have hz_in_cl : z ∈ closure (connectedComponentIn (αᶜ) p) := hz.1
  have hne : (connectedComponentIn (αᶜ) z ∩ connectedComponentIn (αᶜ) p).Nonempty :=
    mem_closure_iff.mp hz_in_cl _ hopen_z (mem_connectedComponentIn hz_mem)
  obtain ⟨w, hwz, hwp⟩ := hne
  have heq : connectedComponentIn (αᶜ) z = connectedComponentIn (αᶜ) p :=
    (connectedComponentIn_eq hwz).trans (connectedComponentIn_eq hwp).symm
  have hz_in_U : z ∈ connectedComponentIn (αᶜ) p := heq ▸ mem_connectedComponentIn hz_mem
  exact hz.2 (hopen.interior_eq.symm ▸ hz_in_U)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afb40598c4ac244daec7f6b5602b7db8f96d583d/proofs/mo-307121.lean#L7-L11 (via LTS Wiki)
set_option maxHeartbeats 2000000 in
theorem frontier_union_fin {ι : Type*} [Finite ι] (A : ι → Set ℂ) :
    frontier (⋃ i, A i) ⊆ ⋃ i, frontier (A i) := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp ((closure_iUnion_of_finite A) ▸ hx.1)
  exact mem_iUnion.mpr ⟨i, hi, fun h => hx.2 (interior_mono (subset_iUnion A i) h)⟩

set_option maxHeartbeats 2000000 in
theorem block_frontier {ι : Type} [Finite ι] {B : ι → Set ℂ}
    (_hp : ∀ i, Piece (B i)) (S : Set ι) :
    frontier (Block B S) ⊆ ⋃ i : S, frontier (B i) :=
  frontier_union_fin (fun i : S => B i)

set_option maxHeartbeats 2000000 in
theorem sublevel_piece {S : ℂ → ℝ} {L R : ℝ} {A : Set ℂ} (ha : Piece A)
    (hc : Continuous S) (hin : ∀ z ∈ A, S z < L)
    (hb : ∀ z, S z ≤ L → ‖z‖ ≤ R) :
    ∃ B : Set ℂ, Piece B ∧ A ⊆ B ∧ (∀ z ∈ B, S z ≤ L) ∧
        (∀ z ∈ frontier B, S z = L) ∧ ∀ z ∈ B, ‖z‖ ≤ R := by
  let F := {z | L ≤ S z}
  have hf : IsClosed F := isClosed_le continuous_const hc
  have hsub : A ⊆ Fᶜ := fun z hz => not_le.mpr (hin z hz)
  obtain ⟨x,hx⟩ := ha.2.1.nonempty
  let C := connectedComponentIn Fᶜ x
  have hC : IsConnected C := isConnected_connectedComponentIn_iff.mpr (hsub hx)
  have hAC : A ⊆ C := ha.2.1.isPreconnected.subset_connectedComponentIn hx hsub
  have hBC : A ⊆ closure C := hAC.trans subset_closure
  have he : closure C ⊆ {z | S z ≤ L} := by
    apply closure_minimal _ (isClosed_le hc continuous_const)
    intro z hz
    have hn : ¬ L ≤ S z := connectedComponentIn_subset _ _ hz
    exact (lt_of_not_ge hn).le
  have hr : ∀ z ∈ closure C, ‖z‖ ≤ R := fun z hz => hb z (he hz)
  have hcomp : IsCompact (closure C) :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset isClosed_closure fun z hz => by
      simpa only [mem_closedBall,dist_zero_right] using hr z hz
  refine ⟨closure C, ⟨hcomp,hC.closure,ha.2.2.mono hBC⟩,hBC,fun _ hz => he hz,?_,hr⟩
  intro z hz
  exact le_antisymm (he (isClosed_closure.frontier_subset hz))
    (frontier_component_subset hf (hsub hx) (frontier_closure_subset hz))

set_option maxHeartbeats 2000000 in
theorem sublevel : Sublevel := by
  intro ι fi ne A μ U hA _ _ c _
  obtain ⟨R,hR⟩ := (c.toRegular.isCompact_le (level (⋃ i, A i)+1)).isBounded.subset_closedBall 0
  refine ⟨max 0 R, le_max_left _ _, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with t ht0 ht
  intro S L hS hL hclose hin
  have hbound : ∀ z, S z ≤ L → ‖z‖ ≤ max 0 R := by
    intro z hz
    obtain ⟨y,rfl⟩ := press_onto ht z
    have hu : U y ≤ level (⋃ i, A i)+1 := by linarith [(abs_le.mp (hclose y)).1]
    have hy : ‖y‖ ≤ R := by
      simpa only [mem_closedBall, dist_zero_right] using
        hR (show y ∈ {w | U w ≤ level (⋃ i, A i)+1} from hu)
    exact (press_hi (le_of_lt ht0) ht y).trans (hy.trans (le_max_right _ _))
  have hi : ∀ i, ∀ z ∈ press t '' A i, S z < L := by
    rintro i _ ⟨z,hz,rfl⟩
    exact hin z (mem_iUnion.mpr ⟨i,hz⟩)
  choose B hb hc hd he hf using fun i =>
    sublevel_piece ((hA i).map (cont_press t) (press_inj ht)) hS (hi i) hbound
  exact ⟨B,hb,hc,hd,he,hf⟩

end ECover
end

end

section

/- Recover the new level, exterior potential and centroid from the boundary data. -/
open MeasureTheory Set Filter Topology Metric Real Bornology
noncomputable section
namespace ECover

variable {X : Set ℂ} {σ ω : Measure ℂ} {S W : ℂ → ℝ} {N L : ℝ}

set_option maxHeartbeats 2000000 in
theorem boundary_cert (r : Regular σ S) (c : Cert X ω W N) (hx : IsCompact X)
    (he : ∀ᵐ z ∂σ, z ∈ X) (hs : ∀ z ∈ frontier X, S z = L) :
    N = L ∧ (∀ z ∉ X, W z = S z) ∧ cen ω = cen σ := by
  let := r.prob
  let := c.prob
  have hn : N = L := calc
    N = ∫ z, W z ∂σ := (integral_eq_const (he.mono fun z hz => c.eq z hz)).symm
    _ = ∫ z, S z ∂ω := c.toRegular.mutual r
    _ = L := integral_eq_const ((c.frontier_ae hx).mono fun z hz => hs z hz)
  have ho := c.toRegular.eq_exterior r hx c.onK he
    (fun z hz => (c.eq z (hx.isClosed.frontier_subset hz)).trans (hn.trans (hs z hz).symm))
  exact ⟨hn,ho,moment _ _ _ _ c.toRegular r
    ((show ∀ᶠ z in cobounded ℂ, z ∉ X from isBounded_def.mp hx.isBounded).mono ho)⟩

variable {ι : Type} {A B : ι → Set ℂ} {t : ℝ}

set_option maxHeartbeats 2000000 in
theorem press_union (hi : ∀ i, press t '' A i ⊆ B i) :
    press t '' (⋃ i, A i) ⊆ ⋃ i, B i := by
  rw [image_iUnion]
  exact iUnion_mono hi

set_option maxHeartbeats 2000000 in
theorem press_block (hi : ∀ i, press t '' A i ⊆ B i) (J : Set ι) :
    press t '' Block A J ⊆ Block B J :=
  press_union (A := fun i : J => A i) (B := fun i : J => B i) fun i => hi i

set_option maxHeartbeats 2000000 in
theorem block_sub (A : ι → Set ℂ) (J : Set ι) : Block A J ⊆ ⋃ i, A i :=
  iUnion_subset fun i : J => subset_iUnion A i

set_option maxHeartbeats 2000000 in
theorem union_boundary [Finite ι] {P : ℂ → Prop} (h : ∀ i, ∀ z ∈ frontier (B i), P z) :
    ∀ z ∈ frontier (⋃ i, B i), P z := by
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp (frontier_union_fin B hz)
  exact h i z hi

end ECover
end

end

section

/- Joint constraints for a family after compression and enlargement. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

structure Expansion {ι : Type} (A : ι → Set ℂ) (μ : Measure ℂ) (R e t : ℝ) where
  B : ι → Set ℂ
  pieces : ∀ i, Piece (B i)
  image : ∀ i, press t '' A i ⊆ B i
  S : ℂ → ℝ
  reg : Regular (μ.map (press t)) S
  ω : Measure ℂ
  W : ℂ → ℝ
  cert : Cert (⋃ i, B i) ω W (level (⋃ i, B i))
  drop : level (⋃ i, B i) < level (⋃ i, A i)
  center : (cen ω).re = (cen μ).re
  bound : ∀ z, |W z - S z| ≤ 2*t
  large : ∀ z, R < ‖z‖ → W z = S z
  edge : ∀ i, ∀ z ∈ frontier (B i), W z = S z
  variation : ∀ z ∈ ⋃ i, A i, |(W (press t z) - S (press t z)) - t * (avgY μ z - e)| ≤ t^2

variable {ι : Type} [Fintype ι] [Nonempty ι] {A B : ι → Set ℂ} {μ : Measure ℂ}
  {U S : ℂ → ℝ} {R e t : ℝ}

set_option maxHeartbeats 2000000 in
theorem build_expansion (ha : ∀ i, Piece (A i))
    (c : Cert (⋃ i, A i) μ U (level (⋃ i, A i)))
    (he : 0 < e) (ht : 0 < t) (ht' : t ≤ 1/2) (s : Pressed μ U t S)
    (hb : ∀ i, Piece (B i)) (hi : ∀ i, press t '' A i ⊆ B i)
    (hl : ∀ i, ∀ z ∈ B i, S z ≤ level (⋃ j, A j) - e*t)
    (hs : ∀ i, ∀ z ∈ frontier (B i), S z = level (⋃ j, A j) - e*t)
    (hr : ∀ i, ∀ z ∈ B i, ‖z‖ ≤ R) : Nonempty (Expansion A μ R e t) := by
  have hv := family_union hb
  obtain ⟨ω,W,d⟩ := hv.cert existence_proof
  have him := (ae_image (family_union ha).compact c.onK (cont_press t)).mono
    (fun _ h => press_union hi h)
  obtain ⟨hn,ho,hcen⟩ := boundary_cert s.reg d hv.compact him (union_boundary hs)
  have hdrop : level (⋃ i, B i) < level (⋃ i, A i) := by rw [hn]; linarith [mul_pos he ht]
  refine ⟨⟨B,hb,hi,S,s.reg,ω,W,d,hdrop,by rw [hcen,cen_press c.toRegular],?_,?_,?_,?_⟩⟩
  · intro z
    by_cases hz : z ∈ ⋃ i, B i
    · have hle : S z ≤ level (⋃ i, B i) := by
        rw [hn]
        obtain ⟨i,hi'⟩ := mem_iUnion.mp hz
        exact hl i z hi'
      rw [d.eq z hz,abs_of_nonneg (sub_nonneg.mpr hle)]
      obtain ⟨x,rfl⟩ := press_onto ht' z
      linarith [c.low x,(abs_le.mp (s.bound x)).1]
    · rw [ho z hz,sub_self,abs_zero]
      positivity
  · intro z h
    apply ho
    intro hz
    obtain ⟨i,hi'⟩ := mem_iUnion.mp hz
    exact h.not_ge (hr i z hi')
  · intro i z hz
    have hzb := subset_iUnion B i ((hb i).1.isClosed.frontier_subset hz)
    rw [d.eq z hzb,hn,hs i z hz]
  · intro z hz
    have hzb := press_union hi (mem_image_of_mem _ hz)
    have hv' := s.taylor z
    rw [c.eq z hz] at hv'
    rw [d.eq _ hzb,hn]
    convert hv' using 1
    rw [← abs_neg (S _ - _ + _)]
    congr 1
    ring

set_option maxHeartbeats 2000000 in
theorem expansions (ha : ∀ i, Piece (A i)) (hd : Apart A) (hz : (0:ℂ) ∈ ⋃ i, A i)
    (c : Cert (⋃ i, A i) μ U (level (⋃ i, A i)))
    (hf : Full (⋃ i, A i) U (level (⋃ i, A i))) (hp : ∀ z, 0 < avgY μ z) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
      Nonempty (Expansion A μ R e t) := by
  let := c.prob
  let := c.na
  have hK := family_union ha
  obtain ⟨x,_,hmin⟩ := hK.compact.exists_isMinOn hK.nonempty (cont_avgY μ).continuousOn
  obtain ⟨R,hR,hg⟩ := sublevel ι A μ U ha hd hz c hf
  refine ⟨R,hR,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hp x))]
    with e he he'
  have he0 : 0 < avgY μ x - e := sub_pos.mpr he'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he0),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2)),hg]
    with t ht hte ht' hgt
  change 0 < t at ht
  change 0 < e at he
  have hts : t ≤ 1/2 := le_of_lt ht'
  obtain ⟨V,hv⟩ := c.toRegular.pressed ht.le hts
  have hi : ∀ z ∈ ⋃ i, A i, V (press t z) < level (⋃ i, A i) - e*t := by
    intro z hzk
    have hle : avgY μ x ≤ avgY μ z := hmin hzk
    have hlt : t < avgY μ z - e := lt_of_lt_of_le hte (sub_le_sub hle le_rfl)
    have heq := (abs_le.mp (hv.taylor z)).2
    rw [c.eq z hzk] at heq
    nlinarith [mul_lt_mul_of_pos_left hlt ht]
  obtain ⟨B,hb,him,hl,hs,hr⟩ := hgt V _ hv.reg.cont
    (sub_le_self _ (mul_pos he ht).le) hv.bound hi
  exact build_expansion ha c he ht hts hv hb him hl hs hr

end ECover
end

end

section

/- Jointly continuous lower estimates for the two terms of a fixed trial function. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover

variable {μ ν : Measure ℂ} {U V p f u : ℂ → ℝ} {e t : ℝ}

def trialLower (p f : ℂ → ℝ) (a : ℝ × ℝ) (z : ℂ) : ℝ :=
  p (press a.2 z) * (f z - a.1) - |p (press a.2 z)| * a.2

def trialUpper (p f : ℂ → ℝ) (a : ℝ × ℝ) (z : ℂ) : ℝ :=
  p (press a.2 z) ^ 2 * (f z - a.1 + a.2)

def trialObjective (μ ν : Measure ℂ) (p f : ℂ → ℝ) (a : ℝ × ℝ) : ℝ :=
  2 * (∫ z, trialLower p f a z ∂ν) - ∫ z, trialUpper p f a z ∂μ

set_option maxHeartbeats 2000000 in
theorem continuous_trial_int (r : Regular μ U) {F : ℝ × ℝ → ℂ → ℝ}
    (hf : Continuous (Function.uncurry F)) :
    Continuous (fun a => ∫ z, F a z ∂μ) := by
  let := r.prob
  obtain ⟨R,hR⟩ := r.bounded
  have hc := continuous_parametric_integral_of_continuous (μ := μ) hf
    (isCompact_closedBall (0 : ℂ) R)
  rw [Measure.restrict_eq_self_of_ae_mem (ae_closedBall hR)] at hc
  exact hc

set_option maxHeartbeats 2000000 in
theorem continuous_trial (r : Regular μ U) (s : Regular ν V)
    (hp : Continuous p) (hf : Continuous f) : Continuous (trialObjective μ ν p f) := by
  have h1 : Continuous (Function.uncurry (trialLower p f)) := by
    unfold Function.uncurry trialLower press
    fun_prop
  have h2 : Continuous (Function.uncurry (trialUpper p f)) := by
    unfold Function.uncurry trialUpper press
    fun_prop
  exact (continuous_const.mul (continuous_trial_int s h1)).sub (continuous_trial_int r h2)

set_option maxHeartbeats 2000000 in
theorem trial_zero (μ ν : Measure ℂ) (f p : ℂ → ℝ) :
    trialObjective μ ν p f (0,0) = objY μ ν f p := by
  simp [trialObjective,trialLower,trialUpper,press,objY,quadY]

set_option maxHeartbeats 2000000 in
theorem trial_lower_ineq {a b y : ℝ} (h : |y - t*b| ≤ t^2) :
    t * (a*b - |a| * t) ≤ a*y := by
  have hb := mul_le_mul_of_nonneg_left h (abs_nonneg a)
  rw [← abs_mul] at hb
  linarith only [(abs_le.mp hb).1]

set_option maxHeartbeats 2000000 in
theorem trial_upper_ineq {a b y : ℝ} (h : |y - t*b| ≤ t^2) :
    a^2*y ≤ t * (a^2*(b+t)) := by
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h).2 (sq_nonneg a)]

set_option maxHeartbeats 2000000 in
theorem trial_map_lower (s : Regular ν V) (hp : Continuous p) (hf : Continuous f)
    (hu : Continuous u) (h : ∀ᵐ z ∂ν, |u (press t z) - t * (f z - e)| ≤ t^2) :
    t * (∫ z, trialLower p f (e,t) z ∂ν) ≤ ∫ z, p z * u z ∂ν.map (press t) := by
  let := s.prob
  rw [← integral_const_mul, integral_map (cont_press t).measurable.aemeasurable
    (show AEStronglyMeasurable (fun z => p z * u z) _ from
      (hp.mul hu).aestronglyMeasurable)]
  have hc : Continuous (trialLower p f (e,t)) := by
    unfold trialLower press
    fun_prop
  apply integral_mono_ae ((int_cont s.bounded hc).const_mul t)
    (int_cont s.bounded ((hp.mul hu).comp (cont_press t)))
  filter_upwards [h] with z hz
  exact trial_lower_ineq (a := p (press t z)) hz

set_option maxHeartbeats 2000000 in
theorem trial_map_upper (r : Regular μ U) (hp : Continuous p) (hf : Continuous f)
    (hu : Continuous u) (h : ∀ᵐ z ∂μ, |u (press t z) - t * (f z - e)| ≤ t^2) :
    (∫ z, p z ^ 2 * u z ∂μ.map (press t)) ≤ t * ∫ z, trialUpper p f (e,t) z ∂μ := by
  let := r.prob
  rw [← integral_const_mul, integral_map (cont_press t).measurable.aemeasurable
    (show AEStronglyMeasurable (fun z => p z ^ 2 * u z) _ from
      ((hp.pow 2).mul hu).aestronglyMeasurable)]
  have hc : Continuous (trialUpper p f (e,t)) := by
    unfold trialUpper press
    fun_prop
  apply integral_mono_ae (int_cont r.bounded (((hp.pow 2).mul hu).comp (cont_press t)))
    ((int_cont r.bounded hc).const_mul t)
  filter_upwards [h] with z hz
  exact trial_upper_ineq (a := p (press t z)) hz

set_option maxHeartbeats 2000000 in
theorem press_trial (r : Regular μ U) (s : Regular ν V) (hp : Continuous p) (C : ℝ)
    (h : (∫ z, avgY ν z ∂ν) < objY μ ν (avgY μ) p) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u : ℂ → ℝ,
      Continuous u →
      (∀ᵐ z ∂μ, |u (press t z) - t * (avgY μ z - e)| ≤ t^2) →
      (∀ᵐ z ∂ν, |u (press t z) - t * (avgY μ z - e)| ≤ t^2) →
      t * (∫ z, avgY ν z ∂ν) + C * t^2 ≤
        2 * (∫ z, p z * u z ∂ν.map (press t)) - (∫ z, p z ^ 2 * u z ∂μ.map (press t)) := by
  let := r.prob
  let := r.na
  have hf := cont_avgY μ
  have he : ∀ᶠ a : ℝ × ℝ in 𝓝 (0,0), (∫ z, avgY ν z ∂ν) + C*a.2 <
      trialObjective μ ν p (avgY μ) a := by
    apply (isOpen_lt (continuous_const.add (continuous_const.mul continuous_snd))
      (continuous_trial r s hp hf)).mem_nhds
    simpa [trial_zero] using h
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds he.curry_nhds] with e he'
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds he'] with t ht ht'
  intro u hu hm hn
  have hs : (∫ z, avgY ν z ∂ν) + C*t ≤ trialObjective μ ν p (avgY μ) (e,t) := ht'.le
  unfold trialObjective at hs
  linarith only [mul_le_mul_of_nonneg_left hs (le_of_lt (show 0 < t from ht)),
    trial_map_lower s hp hf hu hn, trial_map_upper r hp hf hu hm]

end ECover
end

end

section

/- Compactly supported real tests, integration on the plane, and bounded displacement kernels. -/
open MeasureTheory Set Filter Topology Metric Real
open scoped NNReal ENNReal
noncomputable section

namespace ECover.Shift

def Local (f : ℂ → ℝ) : Prop := ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → f z = 0

variable {f g : ℂ → ℝ} {μ : Measure ℂ} {R h : ℝ}

set_option maxHeartbeats 2000000 in
theorem Local.integrable (h : Local f) (hf : Continuous f) : Integrable f volume := by
  obtain ⟨R,hR⟩ := h
  have hi : IntegrableOn f (closedBall (0 : ℂ) R) volume :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  apply hi.integrable_of_forall_notMem_eq_zero
  intro x hx
  exact hR x (by simpa only [mem_closedBall, dist_zero_right, not_le] using hx)

set_option maxHeartbeats 2000000 in
theorem Local.sub (hf : Local f) (hg : Local g) : Local (fun x => f x - g x) := by
  obtain ⟨R,hR⟩ := hf
  obtain ⟨S,hS⟩ := hg
  refine ⟨max R S, fun z hz => ?_⟩
  simp only [hR z ((le_max_left _ _).trans_lt hz), hS z ((le_max_right _ _).trans_lt hz), sub_self]

set_option maxHeartbeats 2000000 in
theorem Local.mul_l (hf : Local f) (p : ℂ → ℝ) : Local (fun x => p x * f x) := by
  obtain ⟨R,hR⟩ := hf
  exact ⟨R,fun z hz => by simp only [hR z hz,mul_zero]⟩

set_option maxHeartbeats 2000000 in
theorem Local.mul_r (hf : Local f) (p : ℂ → ℝ) : Local (fun x => f x * p x) := by
  obtain ⟨R,hR⟩ := hf
  exact ⟨R,fun z hz => by simp only [hR z hz,zero_mul]⟩

set_option maxHeartbeats 2000000 in
theorem int_area {R : ℝ} (h : ∀ x : ℂ, R < ‖x‖ → f x = 0) (hf : Continuous f) :
    Integrable f volume :=
  (show Local f from ⟨R,h⟩).integrable hf

set_option maxHeartbeats 2000000 in
theorem int_mixed [IsFiniteMeasure μ] {F : ℂ → ℂ → ℝ}
    (hb : ∃ S : ℝ, ∀ᵐ v ∂μ, ‖v‖ ≤ S)
    (hc : Continuous (Function.uncurry F))
    (ho : ∃ R : ℝ, ∀ᵐ v ∂μ, ∀ x : ℂ, R < ‖x‖ → F x v = 0) :
    Integrable (Function.uncurry F) (volume.prod μ) := by
  obtain ⟨R,hR⟩ := ho
  obtain ⟨S,hS⟩ := hb
  let B := closedBall (0 : ℂ) R ×ˢ closedBall (0 : ℂ) S
  have hi : IntegrableOn (Function.uncurry F) B (volume.prod μ) :=
    hc.continuousOn.integrableOn_compact
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  apply hi.integrable_of_ae_notMem_eq_zero
  have hs : ∀ᵐ p ∂(volume : Measure ℂ).prod μ,
      ‖p.2‖ ≤ S ∧ ∀ x : ℂ, R < ‖x‖ → F x p.2 = 0 :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (hS.and hR)
  filter_upwards [hs] with p hp
  intro hn
  apply hp.2 p.1
  by_contra! h
  exact hn ⟨by simpa using h,by simpa using hp.1⟩

set_option maxHeartbeats 2000000 in
theorem area_ball (R : ℝ) (hr : 0 ≤ R) :
    volume.real (closedBall (0 : ℂ) R) = R^2 * π := by
  rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi]

end ECover.Shift
end

end

section

/- Translation and reflection identities for ring averages on the plane. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover.Shift

def avg (h : ℝ) (f : ℂ → ℝ) (x : ℂ) := ∫ z, f (x+z) ∂ringLaw 0 h

def delta (h : ℝ) (f : ℂ → ℝ) (x : ℂ) := f x - avg h f x

def form (h : ℝ) (p q : ℂ → ℝ) := ∫ x, p x * delta h q x

variable {p q : ℂ → ℝ} {μ : Measure ℂ} {h : ℝ}

set_option maxHeartbeats 2000000 in
theorem int_translate (h : ℝ) (hp : Continuous p) (x : ℂ) :
    Integrable (fun z => p (x+z)) (ringLaw 0 h) :=
  int_cont (ringLaw_bounded 0 h) (hp.comp (continuous_const.add continuous_id))

set_option maxHeartbeats 2000000 in
theorem continuous_avg (h : ℝ) (hp : Continuous p) : Continuous (avg h p) := by
  obtain ⟨R,hR⟩ := ringLaw_bounded 0 h
  have hc := continuous_parametric_integral_of_continuous (μ := ringLaw 0 h)
    (f := fun x z : ℂ => p (x+z)) (hp.comp (continuous_fst.add continuous_snd))
    (isCompact_closedBall (0 : ℂ) R)
  rw [Measure.restrict_eq_self_of_ae_mem (ae_closedBall hR)] at hc
  exact hc

set_option maxHeartbeats 2000000 in
theorem continuous_delta (h : ℝ) (hp : Continuous p) : Continuous (delta h p) :=
  hp.sub (continuous_avg h hp)

set_option maxHeartbeats 2000000 in
theorem avg_circle (h : ℝ) (hp : Continuous p) (x : ℂ) :
    avg h p x = circleAverage p x h := by
  unfold avg
  rw [integral_ringLaw (f := fun z => p (x+z)) (hp.comp (continuous_const.add continuous_id)).measurable]
  simpa only [add_comm] using
    (circleAverage_map_add_const (f := p) (c := x) (R := h))

set_option maxHeartbeats 2000000 in
theorem avg_neg (h : ℝ) (hp : Continuous p) :
    (∫ z, p (-z) ∂ringLaw 0 h) = ∫ z, p z ∂ringLaw 0 h := by
  rw [integral_ringLaw (f := fun z => p (-z)) (hp.comp continuous_neg).measurable,
    integral_ringLaw hp.measurable, ← circleAverage_neg_radius (f := p)]
  simp only [circleAverage_def,circleMap,zero_add,
    Complex.ofReal_neg,neg_mul]

set_option maxHeartbeats 2000000 in
theorem ring_norm (h : ℝ) : ∀ᵐ z ∂ringLaw 0 h, ‖z‖ = |h| := by
  filter_upwards [ringLaw_sphere 0 h] with z hz
  simpa only [mem_sphere_iff_norm,sub_zero] using hz

set_option maxHeartbeats 2000000 in
theorem delta_sub (h : ℝ) (hp : Continuous p) (hq : Continuous q) (x : ℂ) :
    delta h (fun y => p y - q y) x = delta h p x - delta h q x := by
  unfold delta avg
  rw [integral_sub (int_translate h hp x) (int_translate h hq x)]
  ring

set_option maxHeartbeats 2000000 in
theorem Local.avg_local (h : ℝ) (ht : Local p) : Local (avg h p) := by
  obtain ⟨R,hR⟩ := ht
  refine ⟨R+|h|,fun x hx => ?_⟩
  apply integral_eq_const
  filter_upwards [ring_norm h] with v hv
  have hn := norm_le_norm_sub_add x (-v)
  rw [sub_neg_eq_add,norm_neg,hv] at hn
  exact hR _ (by linarith)

set_option maxHeartbeats 2000000 in
theorem Local.delta_local (h : ℝ) (ht : Local p) : Local (delta h p) :=
  ht.sub (ht.avg_local h)

set_option maxHeartbeats 2000000 in
theorem regular_avg (hh : 0 < h) (c : Regular μ p) (x : ℂ) :
    avg h p x = pot h μ x :=
  (avg_circle h c.cont x).trans (c.circle hh x)

set_option maxHeartbeats 2000000 in
theorem regular_local (hh : 0 < h) (c : Regular μ p) : Local (delta h p) := by
  obtain ⟨R,hR⟩ := c.bounded
  refine ⟨R+h,fun x hx => ?_⟩
  have hs : ∀ᵐ z ∂μ, h ≤ ‖x-z‖ := by
    filter_upwards [hR] with z hz
    linarith [norm_le_norm_sub_add x z]
  rw [delta,avg_circle h c.cont,← integral_ringLaw c.cont.measurable,
    c.mean_far hh hs,sub_self]

end ECover.Shift
end

end

section

/- Elementary kernels for the mass created by averaging a logarithmic potential. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover.Shift

variable {r h : ℝ} {p : ℂ → ℝ} {μ : Measure ℂ}

def bump (h r : ℝ) (x : ℂ) := cut h x - cut r x

def mass (h r : ℝ) := ∫ x, bump h r x

set_option maxHeartbeats 2000000 in
theorem bump_cont (hr : 0 < r) (hh : 0 < h) : Continuous (bump h r) :=
  (continuous_cut hh).sub (continuous_cut hr)

set_option maxHeartbeats 2000000 in
theorem bump_nonneg (hr : 0 < r) (hrh : r ≤ h) (x : ℂ) : 0 ≤ bump h r x :=
  sub_nonneg.mpr (cut_mono hr hrh x)

set_option maxHeartbeats 2000000 in
theorem bump_zero (hrh : r ≤ h) {x : ℂ} (hx : h ≤ ‖x‖) : bump h r x = 0 := by
  simp only [bump,cut,max_eq_right hx,max_eq_right (hrh.trans hx),sub_self]

set_option maxHeartbeats 2000000 in
theorem bump_local (hrh : r ≤ h) : Local (bump h r) :=
  ⟨h,fun _ hx => bump_zero hrh hx.le⟩

set_option maxHeartbeats 2000000 in
theorem mass_lower (hr : 0 < r) (hh : 0 < h) (hrh : r ≤ h/2) :
    π * h^2/8 ≤ mass h r := by
  have hs := hrh.trans (half_le_self hh.le)
  let B := closedBall (0 : ℂ) (h/2)
  have hi : Integrable (B.indicator (fun _ => (1/2 : ℝ))) volume :=
    (integrableOn_const (isCompact_closedBall _ _).measure_ne_top).integrable_indicator
      measurableSet_closedBall
  have hle : B.indicator (fun _ => (1/2 : ℝ)) ≤ bump h r := by
    intro z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      have ht : ‖z‖ ≤ h/2 := by simpa [B] using hz
      have hp : 0 < max r ‖z‖ := hr.trans_le (le_max_left _ _)
      have hq : max r ‖z‖ ≤ h/2 := max_le hrh ht
      have hv : (1/2 : ℝ) ≤ log 2 := by
        linarith [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
      unfold bump cut
      rw [max_eq_left (ht.trans (half_le_self hh.le)),← log_div hh.ne' hp.ne']
      exact hv.trans (log_le_log (by norm_num) ((le_div_iff₀ hp).mpr (by linarith)))
    rw [indicator_of_notMem hz]
    exact bump_nonneg hr hs z
  have he := integral_mono hi ((bump_local hs).integrable (bump_cont hr hh)) hle
  unfold B at he
  rw [integral_indicator_const _ measurableSet_closedBall,area_ball _ (half_pos hh).le,
    smul_eq_mul] at he
  unfold mass
  linarith

end ECover.Shift
end

end

section

/- Pairing compact cutoff differences against continuous tests. -/
open MeasureTheory Set Filter Topology Metric Real
noncomputable section
namespace ECover.Shift

variable {r h : ℝ} {p U : ℂ → ℝ} {μ : Measure ℂ}

def dual (p : ℂ → ℝ) (h r : ℝ) (y : ℂ) := ∫ x, p (x+y) * bump h r x

def weight (p : ℂ → ℝ) (h r : ℝ) (μ : Measure ℂ) :=
  ∫ x, p x * (pot h μ x - pot r μ x)

set_option maxHeartbeats 2000000 in
theorem dual_int (hp : Continuous p) (hr : 0 < r) (hrh : r ≤ h) (y : ℂ) :
    Integrable (fun x => p (x+y) * bump h r x) volume :=
  ((bump_local hrh).mul_l _).integrable
    ((hp.comp (continuous_id.add continuous_const)).mul (bump_cont hr (hr.trans_le hrh)))

set_option maxHeartbeats 2000000 in
theorem dual_shift (p : ℂ → ℝ) (h r : ℝ) (y : ℂ) :
    dual p h r y = ∫ x, p x * bump h r (x-y) := by
  rw [← integral_add_right_eq_self (μ := volume) (fun x => p x * bump h r (x-y)) y]
  simp only [dual,add_sub_cancel_right]

set_option maxHeartbeats 2000000 in
theorem dual_mixed [IsProbabilityMeasure μ] (hb : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hp : Continuous p) (hr : 0 < r) (hrh : r ≤ h) :
    Integrable (Function.uncurry (fun x y => p x * bump h r (x-y))) (volume.prod μ) := by
  apply int_mixed (F := fun x y => p x * bump h r (x-y)) hb ((hp.comp continuous_fst).mul
    ((bump_cont hr (hr.trans_le hrh)).comp (continuous_fst.sub continuous_snd)))
  obtain ⟨R,hR⟩ := hb
  refine ⟨R+h,?_⟩
  filter_upwards [hR] with y hy
  intro x hx
  simp only [bump_zero hrh (show h ≤ ‖x-y‖ by linarith [norm_le_norm_sub_add x y]),mul_zero]

set_option maxHeartbeats 2000000 in
theorem weight_dual [IsProbabilityMeasure μ] (hb : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hp : Continuous p) (hr : 0 < r) (hrh : r ≤ h) :
    weight p h r μ = ∫ y, dual p h r y ∂μ := by
  have hi := dual_mixed hb hp hr hrh
  calc
    _ = ∫ x, ∫ y, p x * bump h r (x-y) ∂μ := by
      unfold weight
      apply integral_congr_ae
      filter_upwards with x
      rw [integral_const_mul]
      simp only [bump,pot,integral_sub (int_cut hb (hr.trans_le hrh) x) (int_cut hb hr x)]
    _ = ∫ y, (∫ x, p x * bump h r (x-y)) ∂μ := integral_integral_swap hi
    _ = _ := integral_congr_ae (Eventually.of_forall fun y => (dual_shift p h r y).symm)

set_option maxHeartbeats 2000000 in
theorem dual_integrable [IsProbabilityMeasure μ] (hb : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hp : Continuous p) (hr : 0 < r) (hrh : r ≤ h) :
    Integrable (dual p h r) μ := by
  have hi := dual_mixed hb hp hr hrh
  exact hi.integral_prod_right.congr (Eventually.of_forall fun y => (dual_shift p h r y).symm)

set_option maxHeartbeats 2000000 in
theorem dual_one [IsProbabilityMeasure μ] (hb : ∃ R : ℝ, ∀ᵐ z ∂μ, ‖z‖ ≤ R)
    (hr : 0 < r) (hrh : r ≤ h) :
    weight (fun _ => 1) h r μ = mass h r := by
  rw [weight_dual hb continuous_const hr hrh]
  simp [dual,mass]

set_option maxHeartbeats 2000000 in
theorem dual_error (hp : Continuous p) (hr : 0 < r) (hrh : r ≤ h)
    (y : ℂ) {ε : ℝ}
    (hu : ∀ x : ℂ, ‖x‖ ≤ h → |p (x+y)-p y| ≤ ε) :
    |dual p h r y - p y * mass h r| ≤ ε * mass h r := by
  have hi := (bump_local hrh).integrable (bump_cont hr (hr.trans_le hrh))
  have hj := dual_int hp hr hrh y
  have hk := hi.const_mul (p y)
  unfold dual mass
  rw [← integral_const_mul,← integral_sub hj hk,← integral_const_mul]
  apply le_trans abs_integral_le_integral_abs
  apply integral_mono (hj.sub hk).abs (hi.const_mul ε)
  intro x
  change |p (x+y) * bump h r x - p y * bump h r x| ≤ ε * bump h r x
  rcases le_total ‖x‖ h with hx|hx
  · rw [← sub_mul, abs_mul, abs_of_nonneg (bump_nonneg hr hrh x)]
    exact mul_le_mul_of_nonneg_right (hu x hx) (bump_nonneg hr hrh x)
  rw [bump_zero hrh hx]
  simp

end ECover.Shift
end

end
