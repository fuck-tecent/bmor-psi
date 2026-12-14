import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Shape

open NumberField Filter Topology
open scoped ContDiff Classical

noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K]

/-- The absolute norm polynomial in complex coordinates. -/
def shapeProduct (x : Arch K) : ℝ := ∏ v, ‖x v‖ ^ 2

theorem shapeProduct_pos {x : Arch K} (hx : ∀ v, x v ≠ 0) : 0 < shapeProduct x :=
  Finset.prod_pos (fun v _ => sq_pos_of_pos (norm_pos_iff.mpr (hx v)))

theorem contDiff_shapeProduct (K : Type) [Field K] [NumberField K] :
    ContDiff ℝ ∞ (shapeProduct (K := K)) := by
  unfold shapeProduct
  exact contDiff_prod fun v _ => (contDiff_apply ℝ (fun _ : InfinitePlace K => ℂ) v).norm_sq ℝ

/-- The angular partition times the complex power of the norm, clipped
smoothly at the origin. The clip equals one at all nonzero lattice points. -/
def shapeKernel (s : ℂ) (x : Arch K) : ℂ :=
  ((Real.smoothTransition (2 * shapeEnergy x - 1) * shape x : ℝ) : ℂ) *
    Complex.exp (((Real.log (shapeProduct x)) : ℂ) * (-s))

theorem shapeKernel_zero (s : ℂ) : shapeKernel s (0 : Arch K) = 0 := by
  rw [shapeKernel, shape_zero, mul_zero, Complex.ofReal_zero, zero_mul]

theorem differentiable_shapeKernel (x : Arch K) :
    Differentiable ℂ (fun s => shapeKernel s x) := by
  unfold shapeKernel
  exact (differentiable_const _).mul ((differentiable_const _).mul differentiable_neg).cexp

private theorem shape_cutoff_one {x : Arch K} (hx : 1 ≤ ‖x‖) :
    Real.smoothTransition (2 * shapeEnergy x - 1) = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith only [pi_norm_sq_le_shapeEnergy x, one_le_pow₀ hx (n := 2)]

theorem shapeKernel_eq_of_one_le {x : Arch K} (hx : 1 ≤ ‖x‖) (s : ℂ) :
    shapeKernel s x =
      (shape x : ℂ) * Complex.exp (((Real.log (shapeProduct x)) : ℂ) * (-s)) := by
  rw [shapeKernel, shape_cutoff_one hx, one_mul]

variable [IsTotallyComplex K]

theorem shapeProduct_smul (r : ℝ) (x : Arch K) :
    shapeProduct (r • x) = r ^ deg K * shapeProduct x := by
  simp only [shapeProduct, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, two_mul_card_inf]

private theorem shape_emb_one_le {z : 𝓞 K} (hz : z ≠ 0) : 1 ≤ ‖emb z‖ := by
  have hn : 1 ≤ (nrm z : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt nrm_eq_zero.mp hz)
  by_contra! h
  have hlt : (∏ v, ‖emb z v‖ ^ 2) < ∏ _v : InfinitePlace K, (1 : ℝ) :=
    Finset.prod_lt_prod_of_nonempty₀
      (fun i _ => sq_pos_of_pos (norm_pos_iff.mpr (emb_ne_zero hz i)))
      (fun i _ => pow_lt_one₀ (norm_nonneg _) ((norm_le_pi_norm (emb z) i).trans_lt h)
        (by decide)) Finset.univ_nonempty
  rw [prod_norm_emb_sq, Finset.prod_const_one] at hlt
  exact hn.not_gt hlt

theorem shapeKernel_emb (s : ℂ) {z : 𝓞 K} (hz : z ≠ 0) :
    shapeKernel s (emb z) = (shape (emb z) : ℂ) * (nrm z : ℂ) ^ (-s) := by
  have hn : (nrm z : ℂ) ≠ 0 := by exact_mod_cast mt nrm_eq_zero.mp hz
  rw [shapeKernel_eq_of_one_le (shape_emb_one_le hz), shapeProduct, prod_norm_emb_sq,
    Complex.ofReal_log (by positivity), Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero hn]

/-- Outside the unit ball the kernel is homogeneous of complex degree
minus the dimension times the parameter. -/
theorem shapeKernel_scale (s : ℂ) (r : ℝ) (hr : 1 ≤ r) (x : Arch K) (hx : 1 < ‖x‖) :
    shapeKernel s (r • x) = (((r ^ deg K : ℝ) : ℂ) ^ (-s)) * shapeKernel s x := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hh : 1 ≤ ‖r • x‖ := by
    rw [norm_smul_of_nonneg hr0.le]
    exact one_le_mul_of_one_le_of_one_le hr hx.le
  rw [shapeKernel_eq_of_one_le hh, shapeKernel_eq_of_one_le hx.le, shape_smul hr0]
  by_cases h : ∀ v, x v ≠ 0
  · have hr' := pow_pos hr0 (deg K)
    rw [shapeProduct_smul, Real.log_mul hr'.ne' (shapeProduct_pos h).ne', Complex.ofReal_add,
      Complex.ofReal_log hr'.le, add_mul, Complex.exp_add,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr'.ne')]
    ring
  push Not at h
  obtain ⟨_, hv⟩ := h
  rw [shape_of_zero hv, Complex.ofReal_zero, zero_mul, zero_mul, mul_zero]

/-- Smoothness holds jointly in the spatial variable and the two real
components of the parameter, including on all coordinate hyperplanes. -/
theorem contDiff_uncurry_shapeKernel (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ContDiff ℝ ∞ (Function.uncurry (shapeKernel (K := K))) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨s, x⟩
  by_cases hx : x = 0
  · subst x
    have hc : ContinuousAt (fun p : ℂ × Arch K => shapeEnergy p.2) (s,0) :=
      ((contDiff_shapeEnergy K).continuous.comp continuous_snd).continuousAt
    have hlt : shapeEnergy (0 : Arch K) < 1 / 2 := by rw [shapeEnergy_zero]; norm_num
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (gt_mem_nhds hlt)] with p hp
    have hzero : Real.smoothTransition (2 * shapeEnergy p.2 - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith only [hp])
    rw [Function.uncurry_apply_pair, shapeKernel, hzero, zero_mul, Complex.ofReal_zero, zero_mul]
  by_cases h : ∀ v, x v ≠ 0
  · have hc : ContDiffAt ℝ ∞ (fun p : ℂ × Arch K =>
        Real.smoothTransition (2 * shapeEnergy p.2 - 1) * shape p.2) (s,x) := by
      have he : ContDiffAt ℝ ∞ (fun p : ℂ × Arch K => 2 * shapeEnergy p.2 - 1) (s,x) :=
        (contDiffAt_const.mul ((contDiff_shapeEnergy K).contDiffAt.comp _ contDiffAt_snd)).sub
          contDiffAt_const
      exact (Real.smoothTransition.contDiffAt.comp _ he).mul
        ((contDiffAt_shape hx).comp (f := fun p : ℂ × Arch K => p.2) (s,x) contDiffAt_snd)
    have hl : ContDiffAt ℝ ∞ (fun p : ℂ × Arch K => Real.log (shapeProduct p.2)) (s,x) :=
      ((contDiff_shapeProduct K).contDiffAt.comp _ contDiffAt_snd).log (shapeProduct_pos h).ne'
    have hneg : ContDiffAt ℝ ∞ (fun p : ℂ × Arch K => -p.1) (s,x) := contDiffAt_fst.neg
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hc).mul
      (((Complex.ofRealCLM.contDiff.contDiffAt.comp _ hl).mul hneg).cexp)
  push Not at h
  obtain ⟨_, hv⟩ := h
  have heq : (fun p : ℂ × Arch K => shape p.2) =ᶠ[𝓝 (s,x)] fun _ => 0 :=
    (shape_eventually_zero hx hv).comp_tendsto continuous_snd.continuousAt
  refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [heq] with p hp
  rw [Function.uncurry_apply_pair, shapeKernel, hp, mul_zero, Complex.ofReal_zero, zero_mul]

theorem contDiff_shapeKernel (s : ℂ) : ContDiff ℝ ∞ (shapeKernel (K := K) s) :=
  (contDiff_uncurry_shapeKernel K).comp (f := fun x : Arch K => (s,x))
    (contDiff_const.prodMk contDiff_id)

end CMGoldNine
end
