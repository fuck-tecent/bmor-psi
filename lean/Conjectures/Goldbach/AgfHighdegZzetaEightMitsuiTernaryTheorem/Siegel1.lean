import Mathlib
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.ModePNT
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.SiegelLattice
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Units
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.FiniteChars
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.CycloZeta

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.HomogeneousBounds (Apache-2.0). -/

open Filter Topology
open scoped ContDiff

noncomputable section
namespace CMGold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth dependence of each spatial derivative on the parameter and the point. -/
theorem fiber_iteratedFDeriv_contDiff {f : ℂ → E → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : ℂ × E => iteratedFDeriv ℝ k (f p.1) p.2) := by
  induction k with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E ℂ).symm.contDiff.comp hf
  | succ k ih =>
    let F := fun (p : ℂ × E) (x : E) => iteratedFDeriv ℝ k (f p.1) x
    have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
      ih.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    have hD : ContDiff ℝ ∞ (fun p : ℂ × E => fderiv ℝ (F p) p.2) :=
      hF.fderiv contDiff_snd (by simp)
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℂ).symm.contDiff.comp hD

/-- Spatial derivatives of a homogeneous family gain one power of decay
at every order. The homogeneity is only required outside the unit ball. -/
theorem homogeneous_deriv_norm {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (d k : ℕ)
    (s : ℂ) {r : ℝ} (hr : 1 ≤ r)
    (hscale : ∀ x : E, 1 < ‖x‖ → f (r • x) = (((r ^ d : ℝ) : ℂ) ^ (-s)) * f x)
    {x : E} (hx : 1 < ‖x‖) :
    ‖iteratedFDeriv ℝ k f (r • x)‖ =
      r ^ (-((d : ℝ) * s.re + k)) * ‖iteratedFDeriv ℝ k f x‖ := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hfk : ContDiff ℝ k f := hf.of_le (by simp)
  have heq : (fun y => f (r • y)) =ᶠ[𝓝 x] (fun y => (((r ^ d : ℝ) : ℂ) ^ (-s)) • f y) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact hscale y hy
  have h := (heq.iteratedFDeriv ℝ k).eq_of_nhds
  rw [iteratedFDeriv_comp_const_smul r hfk, iteratedFDeriv_const_smul_apply' hfk.contDiffAt] at h
  have hn := congrArg norm h
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hr0 k),
    Complex.norm_cpow_eq_rpow_re_of_pos (pow_pos hr0 d), Complex.neg_re,
    ← Real.rpow_natCast_mul hr0.le] at hn
  rw [← mul_right_inj' (pow_pos hr0 k).ne', hn, ← mul_assoc,
    ← Real.rpow_natCast r k, ← Real.rpow_add hr0]
  congr 2
  ring

/-- A compact family of kernels which scale outside the unit ball has a
uniform polynomial tail. The exponent retains its dependence on the parameter. -/
theorem homogeneous_deriv_bound [ProperSpace E] {f : ℂ → E → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (d k : ℕ)
    (hscale : ∀ (s : ℂ) (r : ℝ), 1 ≤ r → ∀ x : E, 1 < ‖x‖ →
      f s (r • x) = (((r ^ d : ℝ) : ℂ) ^ (-s)) * f s x) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 0 < s.re → ‖s‖ ≤ R → ∀ x : E,
      ‖iteratedFDeriv ℝ k (f s) x‖ ≤ C * (1 + ‖x‖) ^ (-((d : ℝ) * s.re + k)) := by
  have hcomp := (isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : E) 2)
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
    (fiber_iteratedFDeriv_contDiff hf k).continuous.continuousOn
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨M * (3 : ℝ) ^ ((d : ℝ) * R + k), by positivity, fun s hs hsR x => ?_⟩
  have hloc (y : E) (hy : ‖y‖ ≤ 2) : ‖iteratedFDeriv ℝ k (f s) y‖ ≤ M := by
    refine (hB (s,y) ⟨?_, ?_⟩).trans (le_max_left _ _)
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hsR
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  let p := (d : ℝ) * s.re + k
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hpR : p ≤ (d : ℝ) * R + k := by
    exact add_le_add (mul_le_mul_of_nonneg_left
      ((le_abs_self s.re).trans ((Complex.abs_re_le_norm s).trans hsR)) (by positivity)) le_rfl
  have hrescale : ∃ r : ℝ, 1 ≤ r ∧ 1 + ‖x‖ ≤ 3 * r ∧
      ‖iteratedFDeriv ℝ k (f s) x‖ ≤ r ^ (-p) * M := by
    by_cases hx : ‖x‖ ≤ 2
    · exact ⟨1, le_rfl, by linarith only [hx], by simpa using hloc x hx⟩
    push Not at hx
    let r := ‖x‖ / 2
    let y := r⁻¹ • x
    have hr : 1 ≤ r := by dsimp [r]; linarith only [hx]
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hy : ‖y‖ = 2 := by
      dsimp only [y]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), inv_mul_eq_div, div_eq_iff hr0.ne']
      dsimp [r]; ring
    have hxy : r • y = x := smul_inv_smul₀ hr0.ne' x
    have hfs : ContDiff ℝ ∞ (f s) := hf.comp (contDiff_const.prodMk contDiff_id)
    have heq := homogeneous_deriv_norm hfs d k s hr (hscale s r hr)
      (x := y) (by rw [hy]; norm_num)
    rw [hxy] at heq
    refine ⟨r, hr, by dsimp [r]; linarith only [hx], ?_⟩
    exact heq.trans_le (mul_le_mul_of_nonneg_left (hloc y hy.le) (Real.rpow_nonneg hr0.le _))
  obtain ⟨r, _, hxr, hderiv⟩ := hrescale
  have hrpow : r ^ (-p) ≤ (3 : ℝ) ^ ((d : ℝ) * R + k) * (1 + ‖x‖) ^ (-p) := by
    calc r ^ (-p) ≤ ((1 + ‖x‖) / 3) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [hxr]) (neg_nonpos.mpr hp)
      _ = (3 : ℝ) ^ p * (1 + ‖x‖) ^ (-p) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpR) (by positivity)
  refine hderiv.trans ((mul_le_mul_of_nonneg_right hrpow hM).trans_eq ?_)
  dsimp only [p]; ring

/-- On a compact subset of the open half-plane, taking as many derivatives
as the dimension gives a strictly positive gain in the decay exponent. -/
theorem compact_deriv_bound {f : ℂ → E → ℂ} {d : ℕ} (hd : 0 < d)
    (hbound : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 0 < s.re → ‖s‖ ≤ R → ∀ x : E,
      ‖iteratedFDeriv ℝ d (f s) x‖ ≤ C * (1 + ‖x‖) ^ (-((d : ℝ) * s.re + d)))
    (S : Set ℂ) (hS : IsCompact S) (hpos : ∀ s ∈ S, 0 < s.re) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ s ∈ S, ∀ x : E,
      ‖iteratedFDeriv ℝ d (f s) x‖ ≤ C * (1 + ‖x‖) ^ (-(d : ℝ) - σ) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun _ h => (Set.notMem_empty _ h).elim⟩
  obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hne Complex.continuous_re.continuousOn
  obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨C, hC, hB⟩ := hbound R
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨C + 1, (d : ℝ) * z.re, by positivity, mul_pos hd' (hpos z hz), fun s hs x => ?_⟩
  refine (hB s (hpos s hs) (hR s hs) x).trans (mul_le_mul (by linarith only) ?_ (by positivity)
    (by positivity))
  apply Real.rpow_le_rpow_of_exponent_le (by linarith only [norm_nonneg x])
  have hzle : z.re ≤ s.re := hmin hs
  linarith only [mul_le_mul_of_nonneg_left hzle hd'.le]

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ShapeKernel (Apache-2.0). -/

open NumberField Filter Topology
open scoped ContDiff Classical

noncomputable section
namespace CMGold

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

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ShapeBounds (Apache-2.0). -/

open NumberField

noncomputable section
namespace CMGold

/-- Spatial derivatives of all orders have the expected homogeneous decay,
uniformly in bounded parts of the right half-plane. -/
theorem shapeKernel_deriv_bound (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (k : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 0 < s.re → ‖s‖ ≤ R → ∀ x : Arch K,
      ‖iteratedFDeriv ℝ k (shapeKernel s) x‖ ≤ C * (1 + ‖x‖)^(-((deg K : ℝ) * s.re + k)) :=
  homogeneous_deriv_bound (contDiff_uncurry_shapeKernel K) (deg K) k shapeKernel_scale R

/-- Taking as many spatial differences as the lattice dimension will
give a summable majorant throughout each compact part of the half-plane. -/
theorem shapeKernel_deriv_compact (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (S : Set ℂ) (hS : IsCompact S) (hpos : ∀ s ∈ S, 0 < s.re) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ s ∈ S, ∀ x : Arch K,
      ‖iteratedFDeriv ℝ (deg K) (shapeKernel s) x‖ ≤ C * (1 + ‖x‖)^(-(deg K : ℝ) - σ) :=
  compact_deriv_bound (deg_pos K) (shapeKernel_deriv_bound K (deg K)) S hS hpos

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SiegelOrbits (Apache-2.0). -/

/- Sum the archimedean partition first over generators of each ideal and
then over ideals of a fixed norm. This identifies the continued function
with the original Dirichlet series in its domain of absolute convergence. -/

open NumberField Finset
open scoped ContDiff Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]
variable {ξ : Ideal (𝓞 K) →*₀ ℂ} {d : 𝓞 K} {χ : QChar d}

private lemma tsum_ideal_norm (ξ : Ideal (𝓞 K) →*₀ ℂ) (s : ℂ) (n : ℕ) :
    ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
      ξ I.val * (Ideal.absNorm I.val : ℂ) ^ (-s) =
      LSeries.term (qDirCoeff ξ) s n := by
  by_cases hn : n = 0
  · subst n
    rw [LSeries.term_zero]
    refine (tsum_congr (g := fun _ => (0 : ℂ)) fun I => ?_).trans tsum_zero
    have hI : I.val = 0 := Ideal.absNorm_eq_zero_iff.mp I.property
    rw [hI, map_zero, zero_mul]
  have he : {I : Ideal (𝓞 K) | Ideal.absNorm I = n} =
      (idealLayer K n : Set (Ideal (𝓞 K))) := by
    ext I
    rw [Set.mem_ofPred_eq, Finset.mem_coe, mem_idealLayer]
    refine ⟨fun h => ⟨?_,h⟩, And.right⟩
    rintro rfl
    exact hn (h.symm.trans (map_zero _))
  let f : Ideal (𝓞 K) → ℂ := fun I => ξ I * (Ideal.absNorm I : ℂ) ^ (-s)
  change ∑' I : {I : Ideal (𝓞 K) | Ideal.absNorm I = n}, f I.val = _
  rw [he]
  change ∑' I : ↥(idealLayer K n), f I.val = _
  rw [Finset.tsum_subtype (idealLayer K n) f, LSeries.term_of_ne_zero hn, div_eq_mul_inv,
    ← Complex.cpow_neg, qDirCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [f, (mem_idealLayer.mp hI).2]

variable [IsPrincipalIdealRing (𝓞 K)]

private def unitOrbitEquiv {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    (𝓞 K)ˣ ≃ {z : 𝓞 K // spanI z = I} :=
  Equiv.ofBijective (fun u => ⟨gen I * (u : 𝓞 K),
    spanI_eq_iff_exists_unit.mpr ⟨u,rfl⟩⟩) (by
      constructor
      · intro u v h
        exact Units.ext (mul_left_cancel₀ (gen_ne_zero hI) (congrArg Subtype.val h))
      · intro z
        obtain ⟨u,hu⟩ := spanI_eq_iff_exists_unit.mp z.property
        exact ⟨u, Subtype.ext hu.symm⟩)

/-- In a principal ideal ring, equality of squares of ideals implies equality
by integral closure applied to their generators. -/
lemma ideal_square_injective (K : Type) [Field K] [NumberField K]
    [IsPrincipalIdealRing (𝓞 K)] :
    Function.Injective (fun I : Ideal (𝓞 K) => I ^ 2) := by
  intro I J h
  have he (A : Ideal (𝓞 K)) : Ideal.span {gen A ^ 2} = A ^ 2 := by
    rw [← Ideal.span_singleton_pow]
    exact congrArg (· ^ 2) (spanI_gen A)
  have ha : Associated (gen I ^ 2) (gen J ^ 2) :=
    Ideal.span_singleton_eq_span_singleton.mp ((he I).trans (h.trans (he J).symm))
  have ha' : Associated (gen I) (gen J) := associated_of_dvd_dvd
    ((IsIntegrallyClosed.pow_dvd_pow_iff (n := 2) (by decide)).mp ha.dvd)
    ((IsIntegrallyClosed.pow_dvd_pow_iff (n := 2) (by decide)).mp ha.symm.dvd)
  exact (spanI_gen I).symm.trans
    ((Ideal.span_singleton_eq_span_singleton.mpr ha').trans (spanI_gen J))

lemma ideal_quadratic_values (hχ2 : χ ^ 2 = 1)
    (hχξ : ∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z)
    (I : Ideal (𝓞 K)) : ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1 := by
  by_cases hI : I = 0
  · exact Or.inl (by rw [hI,map_zero])
  rw [← spanI_gen I, hχξ _ (gen_ne_zero hI)]
  exact MulChar.isQuadratic_iff_sq_eq_one.mpr hχ2 (qModMk d (gen I))

variable [IsTotallyComplex K]

private lemma tsum_ideal_generators
    (hχξ : ∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z)
    {s : ℂ} {g : Arch K → ℂ} (hzero : g 0 = 0)
    (hg : ∀ z : 𝓞 K, z ≠ 0 → g (emb z) = (shape (emb z) : ℂ) * (nrm z : ℂ) ^ (-s))
    (I : Ideal (𝓞 K)) :
    ∑' z : {z : 𝓞 K // spanI z = I}, qCharEval χ z.val * g (emb z.val) =
      ξ I * (Ideal.absNorm I : ℂ) ^ (-s) := by
  by_cases hI : I = 0
  · subst I
    rw [map_zero, zero_mul]
    refine (tsum_congr (g := fun _ => (0 : ℂ)) fun z => ?_).trans tsum_zero
    rw [spanI_eq_zero.mp z.property, emb_zero, hzero, mul_zero]
  rw [← (unitOrbitEquiv hI).tsum_eq]
  have he (u : (𝓞 K)ˣ) : qCharEval χ (gen I * (u : 𝓞 K)) *
      g (emb (gen I * (u : 𝓞 K))) =
      ξ I * ((shape (emb (u : 𝓞 K) * emb (gen I)) : ℂ) * (Ideal.absNorm I : ℂ) ^ (-s)) := by
    have hz := mul_ne_zero (gen_ne_zero hI) u.ne_zero
    have hspan : spanI (gen I * (u : 𝓞 K)) = I := spanI_eq_iff_exists_unit.mpr ⟨u,rfl⟩
    rw [← hχξ _ hz, hg _ hz, ← absNorm_spanI, hspan, emb_mul, mul_comm (emb (gen I))]
  change ∑' u : (𝓞 K)ˣ, qCharEval χ (gen I * (u : 𝓞 K)) * g (emb (gen I * (u : 𝓞 K))) = _
  simp_rw [he]
  rw [tsum_mul_left, tsum_mul_right, ← Complex.ofReal_tsum, (shape_hasSum (gen_ne_zero hI)).tsum_eq,
    Complex.ofReal_one, one_mul]

lemma lattice_sum_eq_LSeries (hd : d ≠ 0)
    (hχξ : ∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z)
    {s : ℂ} {g : Arch K → ℂ} (hzero : g 0 = 0)
    (hg : ∀ z : 𝓞 K, z ≠ 0 → g (emb z) = (shape (emb z) : ℂ) * (nrm z : ℂ) ^ (-s))
    (hsum : Summable (fun z : 𝓞 K => g (emb z))) :
    ∑' z : 𝓞 K, qCharEval χ z * g (emb z) = LSeries (qDirCoeff ξ) s := by
  have hf : Summable (fun z : 𝓞 K => qCharEval χ z * g (emb z)) := by
    refine Summable.of_norm_bounded hsum.norm fun z => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_qCharEval_le_one hd χ z)
  have h₁ := hf.hasSum.tsum_fiberwise spanI
  change HasSum (fun I : Ideal (𝓞 K) => ∑' z : {z : 𝓞 K // spanI z = I},
    qCharEval χ z.val * g (emb z.val)) _ at h₁
  simp_rw [tsum_ideal_generators hχξ hzero hg] at h₁
  have h₂ := h₁.tsum_fiberwise Ideal.absNorm
  change HasSum (fun n : ℕ => ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
    ξ I.val * (Ideal.absNorm I.val : ℂ) ^ (-s)) _ at h₂
  simp_rw [tsum_ideal_norm ξ s] at h₂
  exact h₂.tsum_eq.symm

private lemma summable_shapeKernel (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (s : ℂ) (hs : 1 < s.re) :
    Summable (fun z : 𝓞 K => shapeKernel s (emb z)) := by
  obtain ⟨C,_,hb⟩ := shapeKernel_deriv_bound K 0 ‖s‖
  have hd : 0 < (deg K : ℝ) := by exact_mod_cast deg_pos K
  have hr : -((deg K : ℝ) * s.re) < -(deg K : ℝ) := by nlinarith
  refine Summable.of_norm_bounded ((summable_one_add_norm_emb_rpow K hr).mul_left C) fun z => ?_
  simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] using
    hb s (zero_lt_one.trans hs) le_rfl (emb z)

/-- The ideal character induced by a nontrivial finite character has
a Dirichlet series extending holomorphically to the right half-plane. -/
theorem analytic_ideal_character (hd : d ≠ 0) (hχ : χ ≠ 1)
    (hχξ : ∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z) :
    ∃ Lext : ℂ → ℂ, DifferentiableOn ℂ Lext {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → Lext s = LSeries (qDirCoeff ξ) s := by
  obtain ⟨Lext,hdiff,he⟩ := analytic_lattice_sum hd hχ shapeKernel
    differentiable_shapeKernel contDiff_shapeKernel (shapeKernel_deriv_compact K)
    (summable_shapeKernel K)
  refine ⟨Lext,hdiff,fun s hs => (he s hs).trans ?_⟩
  exact lattice_sum_eq_LSeries hd hχξ (shapeKernel_zero s) (fun _ => shapeKernel_emb s)
    (summable_shapeKernel K s hs)

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SiegelLandau (Apache-2.0). -/

/- Adapted from zc635, QGold5Siegel1, Apache-2.0.
Taylor positivity gives a uniform upper bound at one half. On square
ideals the logarithmic coefficients dominate those of the zeta function
at one, which is incompatible with its pole. -/

open NumberField Filter Topology Finset
open scoped Classical
noncomputable section
namespace CMGold

open scoped ComplexOrder in
private lemma landau_series_half_bound {b : ℕ → ℂ} (hb_nn : ∀ n : ℕ, 0 ≤ b n)
    (hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F {s : ℂ | 0 < s.re})
    (hF_exp : F =ᶠ[𝓝 (2 : ℂ)] fun s => Complex.exp (LSeries b s)) :
    ∃ M : ℝ, ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M := by
  have hG_an : AnalyticAt ℂ (LSeries b) 2 := LSeries_analyticOnNhd b 2 (by simpa using hb_absc)
  have hG_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (LSeries b) 2 :=
    fun n => LSeries.iteratedDeriv_alternating hb_nn hb_absc n
  have hexp_ge := signedTaylorCoeff_exp_ge hG_an hG_nn
  have hF_coeff_ge : ∀ m : ℕ,
      OAI.LargePrimeGaps.signedTaylorCoeff (LSeries b) m ≤
        OAI.LargePrimeGaps.signedTaylorCoeff F m := by
    intro m
    have heq : OAI.LargePrimeGaps.signedTaylorCoeff F m =
        OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (LSeries b s)) m := by
      unfold OAI.LargePrimeGaps.signedTaylorCoeff
      rw [hF_exp.iteratedDeriv_eq]
    rw [heq]
    exact hexp_ge.2.2 m
  have hF_coeff_nn : ∀ m : ℕ, 0 ≤ OAI.LargePrimeGaps.signedTaylorCoeff F m := fun m =>
    (OAI.LargePrimeGaps.signedTaylorCoeff_LSeries_nonneg hb_nn hb_absc m).trans (hF_coeff_ge m)
  have hball_sub : Metric.ball (2 : ℂ) 2 ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    have hdist : ‖s - 2‖ < 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev] at h
    simp only [Complex.re_ofNat] at h
    show 0 < s.re
    linarith only [h, hdist]
  have hhasSum := OAI.LargePrimeGaps.signedTaylorCoeff_hasSum
    (hF_diff.mono hball_sub) (z := (3 / 2 : ℝ)) (by norm_num)
  have hval_bound : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, OAI.LargePrimeGaps.signedTaylorCoeff F m * (3 / 2 : ℝ) ^ m ≤
        (F ((2 - 3 / 2 : ℝ) : ℂ)).re := fun M =>
    (hhasSum.summable.sum_le_tsum _ fun m _ =>
      mul_nonneg (hF_coeff_nn m) (by positivity)).trans_eq hhasSum.tsum_eq
  have hS_bound : ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (F ((2 - 3 / 2 : ℝ) : ℂ)).re := by
    intro S hS0
    have hstep : ∀ M : ℕ,
        ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
          (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)) ≤
          (F ((2 - 3 / 2 : ℝ) : ℂ)).re := by
      intro M
      have hswap : ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
            (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)) =
          ∑ m ∈ Finset.range M,
            (∑ n ∈ S, (b n).re * (Real.log (n : ℝ)) ^ m / ((m.factorial : ℝ) * (n : ℝ) ^ 2)) *
              (3 / 2 : ℝ) ^ m := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n hn => ?_
        have hn_pos : (0 : ℝ) < n := by
          have : n ≠ 0 := fun h => hS0 (h ▸ hn)
          exact_mod_cast Nat.pos_of_ne_zero this
        rw [mul_pow, show (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_natCast]]
        ring
      rw [hswap]
      refine (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right
        ((finite_sum_le_signedTaylorCoeff_LSeries hb_nn hb_absc m S hS0).trans (hF_coeff_ge m))
        (by positivity)).trans (hval_bound M)
    have htend : Tendsto (fun M : ℕ => ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
          (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)))
        atTop (𝓝 (∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
      refine tendsto_sum_finset S fun n hn => ?_
      have hn_pos : (0 : ℝ) < n := by
        have : n ≠ 0 := fun h => hS0 (h ▸ hn)
        exact_mod_cast Nat.pos_of_ne_zero this
      have hexp_n : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M,
            ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ))
          atTop (𝓝 (Real.exp ((3 / 2 : ℝ) * Real.log (n : ℝ)))) := by
        have hhs := NormedSpace.expSeries_div_hasSum_exp ((3 / 2 : ℝ) * Real.log (n : ℝ))
        rw [Real.exp_eq_exp_ℝ]
        exact hhs.tendsto_sum_nat
      have hmul := hexp_n.const_mul ((b n).re * (n : ℝ) ^ (-2 : ℝ))
      convert hmul using 2
      rw [mul_comm (3 / 2 : ℝ), ← Real.rpow_def_of_pos hn_pos, mul_assoc, ← Real.rpow_add hn_pos]
      congr 2; ring
    exact le_of_tendsto htend (Eventually.of_forall hstep)
  exact ⟨_,hS_bound⟩

variable {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}

private lemma vm_square_ge (I : Ideal (𝓞 K)) : vm I ≤ vm (I ^ 2) := by
  by_cases h : IsPrimePow I
  · obtain ⟨P,k,hp,hk,rfl⟩ := h
    rw [← pow_mul, vm_prime_pow hp hk, vm_prime_pow hp (Nat.mul_pos hk (by decide))]
  · rw [vm, dite_eq_right h]
    exact vm_nonneg _

private lemma qLogCoeff_idealOne_eq {n : ℕ} (hn : 1 < n) :
    qLogCoeff (idealOne K) n =
      (((∑ I ∈ idealLayer K n, vm I) / Real.log (n : ℝ) : ℝ) : ℂ) := by
  rw [qLogCoeff, ite_eq_right hn.not_ge, qPrimeCoeff, Complex.ofReal_div, Complex.ofReal_sum]
  congr 1
  exact Finset.sum_congr rfl fun I hI => by rw [idealOne_apply (mem_idealLayer.mp hI).1, mul_one]

private lemma qLogCoeff_pair_eq (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1)
    {n : ℕ} (hn : 1 < n) :
    (qLogCoeff (idealOne K) + qLogCoeff ξ) n =
      (((∑ I ∈ idealLayer K n, vm I * (1 + (ξ I).re)) / Real.log (n : ℝ) : ℝ) : ℂ) := by
  rw [Pi.add_apply, qLogCoeff, qLogCoeff, ite_eq_right hn.not_ge, ite_eq_right hn.not_ge,
    ← add_div, qPrimeCoeff, qPrimeCoeff, ← Finset.sum_add_distrib,
    Complex.ofReal_div, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [idealOne_apply (mem_idealLayer.mp hI).1, ← mul_add, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_one]
  rcases hval I with h | h | h <;> simp [h]

private lemma vm_pair_nonneg (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1)
    (I : Ideal (𝓞 K)) : 0 ≤ vm I * (1 + (ξ I).re) := by
  refine mul_nonneg (vm_nonneg _) ?_
  rcases hval I with h | h | h <;> simp [h]

open scoped ComplexOrder in
private lemma qLogCoeff_pair_nonneg (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1)
    (n : ℕ) : 0 ≤ (qLogCoeff (idealOne K) + qLogCoeff ξ) n := by
  by_cases hn : 1 < n
  · rw [qLogCoeff_pair_eq hval hn, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨div_nonneg (sum_nonneg fun I _ => vm_pair_nonneg hval I)
      (Real.log_nonneg (by exact_mod_cast hn.le)), rfl⟩
  · simp [qLogCoeff, le_of_not_gt hn]

variable [IsPrincipalIdealRing (𝓞 K)]

private lemma vm_layer_square_le (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1) (n : ℕ) :
    ∑ I ∈ idealLayer K n, vm I ≤
      ∑ J ∈ idealLayer K (n ^ 2), vm J * (1 + (ξ J).re) := by
  have hsub : (idealLayer K n).image (fun I => I ^ 2) ⊆ idealLayer K (n ^ 2) := by
    intro J hJ
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨hi,hn⟩ := mem_idealLayer.mp hI
    exact mem_idealLayer.mpr ⟨pow_ne_zero _ hi, by rw [map_pow,hn]⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun I _ _ => vm_pair_nonneg hval I))
  rw [Finset.sum_image (ideal_square_injective K).injOn]
  refine Finset.sum_le_sum fun I _ => (vm_square_ge I).trans ?_
  refine le_mul_of_one_le_right (vm_nonneg _) ?_
  rw [map_pow]
  rcases hval I with h | h | h <;> simp [h]

private lemma qLogCoeff_square_le (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1) (n : ℕ) :
    ‖qLogCoeff (idealOne K) n‖ ≤
      2 * ((qLogCoeff (idealOne K) + qLogCoeff ξ) (n ^ 2)).re := by
  by_cases hn : 1 < n
  · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    rw [qLogCoeff_idealOne_eq hn,
      Complex.norm_of_nonneg (div_nonneg (sum_nonneg fun I _ => vm_nonneg I) hlog.le),
      qLogCoeff_pair_eq hval (one_lt_pow₀ hn (by decide)), Complex.ofReal_re,
      Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    refine (div_le_div_of_nonneg_right (vm_layer_square_le hval n) hlog.le).trans_eq ?_
    field_simp
  · have h := (Complex.nonneg_iff.mp (qLogCoeff_pair_nonneg hval (n ^ 2))).1
    rw [qLogCoeff, ite_eq_left (le_of_not_gt hn), norm_zero]
    exact mul_nonneg (by norm_num) h

private lemma term_square_le (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1)
    {s : ℂ} (hs : 1 < s.re) {n : ℕ} (hn : n ≠ 0) :
    ‖LSeries.term (qLogCoeff (idealOne K)) s n‖ ≤
      2 * (((qLogCoeff (idealOne K) + qLogCoeff ξ) (n ^ 2)).re *
        ((n ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ s.re := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' hs.le
  rw [LSeries.norm_term_eq, ite_eq_right hn, Nat.cast_pow, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg _), ← mul_assoc, ← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (zero_lt_one.trans_le hn') hpow).trans
    (div_le_div_of_nonneg_right (qLogCoeff_square_le hval n) (Nat.cast_nonneg _))

private lemma zeta_log_bound (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1)
    {M : ℝ} (hM : ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, ((qLogCoeff (idealOne K) + qLogCoeff ξ) n).re *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M)
    {s : ℂ} (hs : 1 < s.re) : ‖LSeries (qLogCoeff (idealOne K)) s‖ ≤ 2 * M := by
  have hsum := (LSeriesSummable_qLogCoeff (norm_idealOne_le_one (K := K)) hs).norm
  refine (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_of_sum_le fun S => ?_)
  have hzero : ‖LSeries.term (qLogCoeff (idealOne K)) s 0‖ = 0 := by
    rw [LSeries.term_zero,norm_zero]
  rw [← Finset.sum_erase S hzero]
  have hS : 0 ∉ (S.erase 0).image (fun n => n ^ 2) := by
    intro h
    obtain ⟨n,hn,hne⟩ := Finset.mem_image.mp h
    exact pow_ne_zero 2 (Finset.mem_erase.mp hn).1 hne
  have h := hM _ hS
  rw [Finset.sum_image (Nat.pow_left_injective (by decide : 2 ≠ 0)).injOn] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ hn => term_square_le hval hs (Finset.mem_erase.mp hn).1

/-- If an ideal character takes only quadratic values, holomorphy of the
product of its series and the zeta series would bound the latter at one. -/
lemma landau_ideal_bound (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1)
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F {s : ℂ | 0 < s.re})
    (hF : ∀ s : ℂ, 1 < s.re → F s =
      LSeries (qDirCoeff (idealOne K)) s * LSeries (qDirCoeff ξ) s) :
    ∃ M : ℝ, ∀ s : ℂ, 1 < s.re → ‖LSeries (qDirCoeff (idealOne K)) s‖ ≤ M := by
  let b := qLogCoeff (idealOne K) + qLogCoeff ξ
  have h1 := norm_idealOne_le_one (K := K)
  have hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ) := by
    have hle : LSeries.abscissaOfAbsConv b ≤ 1 := by
      refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun s hs => ?_
      exact (LSeriesSummable_qLogCoeff h1 (s := s) hs).add
        (LSeriesSummable_qLogCoeff hξ (s := s) hs)
    exact lt_of_le_of_lt hle (by exact_mod_cast (by norm_num : (1 : ℝ) < 2))
  have hF_exp : F =ᶠ[𝓝 (2 : ℂ)] fun s => Complex.exp (LSeries b s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)] with s hs
    rw [hF s hs, LSeries_qDirCoeff_eq_exp_qLogCoeff h1 hs,
      LSeries_qDirCoeff_eq_exp_qLogCoeff hξ hs, ← Complex.exp_add]
    congr 1
    exact (LSeries_add (LSeriesSummable_qLogCoeff h1 hs)
      (LSeriesSummable_qLogCoeff hξ hs)).symm
  obtain ⟨M,hM⟩ := landau_series_half_bound (qLogCoeff_pair_nonneg hval) hb_absc hF_diff hF_exp
  refine ⟨Real.exp (2 * M), fun s hs => ?_⟩
  rw [LSeries_qDirCoeff_eq_exp_qLogCoeff h1 hs, Complex.norm_exp, Real.exp_le_exp]
  exact (Complex.re_le_norm _).trans (zeta_log_bound hval hM hs)

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Siegel1 (Apache-2.0). -/

/- Adapted from zc635, QGold5Siegel1, Apache-2.0.
A putative zero at one would cancel the zeta pole, allowing the Landau
argument on the entire right half-plane. -/

open NumberField Filter Topology
noncomputable section
namespace CMGold

private lemma tendsto_real_right_one :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) := by
  simpa using (Complex.continuous_ofReal.continuousWithinAt
    (x := (1 : ℝ)) (s := Set.Ioi 1)).tendsto

private lemma unbounded_zeta_product {A : ℂ → ℂ} (hA : ContinuousAt A 1) (hA1 : A 1 ≠ 0)
    {M : ℝ} (hb : ∀ s : ℂ, 1 < s.re → ‖riemannZeta s * A s‖ ≤ M) : False := by
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_real_right_one, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun h => (show 1 < x from hx).ne' (Complex.ofReal_eq_one.mp h)
  have h₁ := ((riemannZeta_residue_one.comp ht).mul (hA.tendsto.comp tendsto_real_right_one)).norm
  have h₂ := (tendsto_real_right_one.sub_const (1 : ℂ)).norm.mul_const M
  have h : ‖(1 : ℂ) * A 1‖ ≤ ‖(1 : ℂ) - 1‖ * M := by
    refine le_of_tendsto_of_tendsto h₁ h₂ ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change ‖((x : ℂ) - 1) * riemannZeta x * A x‖ ≤ ‖(x : ℂ) - 1‖ * M
    rw [mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _)
  rw [one_mul,sub_self,norm_zero,zero_mul] at h
  exact (norm_pos_iff.mpr hA1).not_ge h

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  [IsPrincipalIdealRing (𝓞 K)]

/-- Nonvanishing criterion in terms of an entire zeta factor nonzero at one. -/
lemma ideal_LSeries_ne_zero_of_quadratic {d : 𝓞 K} (hd : d ≠ 0)
    {χ : QChar d} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
    {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    (hχξ : ∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z)
    {F : ℂ → ℂ} (hF1 : ContinuousAt F 1)
    (hF : ∀ s : ℂ, 1 < s.re → F s = LSeries (qDirCoeff ξ) s)
    {A : ℂ → ℂ} (hA : Differentiable ℂ A) (hA1 : A 1 ≠ 0)
    (hzeta : ∀ s : ℂ, 1 < s.re →
      LSeries (qDirCoeff (idealOne K)) s = riemannZeta s * A s) : F 1 ≠ 0 := by
  intro hzero
  obtain ⟨Lext,hdiff,he⟩ := analytic_ideal_character hd hχ hχξ
  have hc : ContinuousAt Lext 1 :=
    (hdiff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num))).continuousAt
  have hL1 : Lext 1 = 0 := by
    refine Eq.trans ?_ hzero
    refine tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.comp tendsto_real_right_one)
      (hF1.tendsto.comp tendsto_real_right_one) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (he x hx).trans (hF x hx).symm
  let P : ℂ → ℂ := fun s => A s * Lext s
  have hP : DifferentiableOn ℂ P {s : ℂ | 0 < s.re} := hA.differentiableOn.mul hdiff
  have hP1 : P 1 = 0 := by rw [show P 1 = A 1 * Lext 1 from rfl, hL1, mul_zero]
  have hreg := OAI.LargePrimeGaps.regularizedZetaProduct_differentiableOn hP
  have hprod : ∀ s : ℂ, 1 < s.re → OAI.LargePrimeGaps.regularizedZetaProduct P s =
      LSeries (qDirCoeff (idealOne K)) s * LSeries (qDirCoeff ξ) s := by
    intro s hs
    have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
    rw [OAI.LargePrimeGaps.regularizedZetaProduct_eq (zero_lt_one.trans hs) hs1,
      hP1, zero_div, sub_zero, hzeta s hs, ← he s hs, mul_assoc]
  obtain ⟨M,hM⟩ := landau_ideal_bound hξ (ideal_quadratic_values hχ2 hχξ) hreg hprod
  refine unbounded_zeta_product hA.continuous.continuousAt hA1 (M := M) ?_
  intro s hs
  rw [← hzeta s hs]
  exact hM s hs

/-- A nonprincipal quadratic character descending to ideals gives a
nonvanishing Hecke function at one. -/
theorem qLFunction_ne_zero_at_one_of_quadratic
    (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)]
    (p : ℕ) [Fact (p = 8)] [NeZero p] [IsCyclotomicExtension {p} ℚ K]
    {d : 𝓞 K} (hd : d ≠ 0) {χ : QChar d} (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1)
    {ξ : Ideal (𝓞 K) →*₀ ℂ} (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    (hχξ : ∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z)
    (hF1 : ContinuousAt (qLFunction ξ) 1) : qLFunction ξ 1 ≠ 0 := by
  refine ideal_LSeries_ne_zero_of_quadratic hd hχ hχ2 hξ hχξ hF1
    (fun _ hs => qLFunction_eq_LSeries hξ hs) (cycloFactor_differentiable p)
    (cycloFactor_ne_zero_of_one_le_re p (by norm_num)) ?_
  intro s hs
  rw [qDirCoeff_idealOne, LSeries_qRepCount_eq_qZeta K p hs]
  rfl

end CMGold
end

end
