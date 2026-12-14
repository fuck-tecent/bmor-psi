import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart2

/-
Bundled number-field lattice, character, and Hecke L-function helpers
from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary in
https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
Modules included: HomogeneousBounds, ShapeBump, Shape, ShapeKernel, ShapeBounds, SiegelOrbits, CycloCoeffs, Hecke.
-/

section
-- Bundled module HomogeneousBounds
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
-- Bundled module ShapeBump
open NumberField Filter Topology
open scoped ContDiff Classical

noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

/-- The squared Euclidean length, used to cut off the origin smoothly. -/
def shapeEnergy (x : Arch K) : ℝ := ∑ v, ‖x v‖ ^ 2

theorem shapeEnergy_zero (K : Type) [Field K] [NumberField K] :
    shapeEnergy (0 : Arch K) = 0 := by simp [shapeEnergy]

theorem shapeEnergy_smul (r : ℝ) (x : Arch K) :
    shapeEnergy (r • x) = r ^ 2 * shapeEnergy x := by
  simp only [shapeEnergy, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Finset.mul_sum]

theorem contDiff_shapeEnergy (K : Type) [Field K] [NumberField K] :
    ContDiff ℝ ∞ (shapeEnergy (K := K)) := by
  unfold shapeEnergy
  exact ContDiff.sum fun v _ => (contDiff_apply ℝ (fun _ : InfinitePlace K => ℂ) v).norm_sq ℝ

theorem norm_sq_le_shapeEnergy (x : Arch K) (v : InfinitePlace K) :
    ‖x v‖ ^ 2 ≤ shapeEnergy x :=
  Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ v)

theorem pi_norm_sq_le_shapeEnergy (x : Arch K) : ‖x‖ ^ 2 ≤ shapeEnergy x := by
  have hE : 0 ≤ shapeEnergy x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖x‖ ≤ Real.sqrt (shapeEnergy x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun v => ?_
    exact (Real.le_sqrt (norm_nonneg _) hE).mpr (norm_sq_le_shapeEnergy x v)
  exact (Real.le_sqrt (norm_nonneg _) hE).mp h

theorem shapeEnergy_pos {x : Arch K} (hx : x ≠ 0) : 0 < shapeEnergy x :=
  (sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_le (pi_norm_sq_le_shapeEnergy x)

/-- A smooth angular cutoff on a cone with all coordinates comparable. -/
def shapeBump (B : ℝ) (x : Arch K) : ℝ :=
  ∏ v, Real.smoothTransition (B * ‖x v‖ ^ 2 / shapeEnergy x - 1)

theorem shapeBump_nonneg (B : ℝ) (x : Arch K) : 0 ≤ shapeBump B x :=
  Finset.prod_nonneg (fun _ _ => Real.smoothTransition.nonneg _)

theorem shapeBump_of_zero (B : ℝ) {x : Arch K} {v : InfinitePlace K} (hv : x v = 0) :
    shapeBump B x = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ v) (Real.smoothTransition.zero_of_nonpos ?_)
  simp [hv]

theorem shapeBump_zero (B : ℝ) : shapeBump B (0 : Arch K) = 0 :=
  shapeBump_of_zero B (v := Classical.arbitrary (InfinitePlace K)) rfl

theorem shapeBump_smul (B : ℝ) {r : ℝ} (hr : 0 < r) (x : Arch K) :
    shapeBump B (r • x) = shapeBump B x := by
  unfold shapeBump
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [shapeEnergy_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ← mul_assoc, mul_comm B (r ^ 2), mul_assoc, mul_div_mul_left _ _ (pow_pos hr 2).ne']

theorem contDiffAt_shapeBump (B : ℝ) {x : Arch K} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (shapeBump B) x := by
  unfold shapeBump
  refine contDiffAt_prod fun v _ => ?_
  have h : ContDiffAt ℝ ∞ (fun y : Arch K => B * ‖y v‖ ^ 2 / shapeEnergy y - 1) x :=
    ((contDiffAt_const.mul
      ((contDiff_apply ℝ (fun _ : InfinitePlace K => ℂ) v).norm_sq ℝ).contDiffAt).div
        (contDiff_shapeEnergy K).contDiffAt (shapeEnergy_pos hx).ne').sub contDiffAt_const
  exact Real.smoothTransition.contDiffAt.comp x h

/-- The cutoff vanishes on a neighborhood of every nonzero vector with
a zero coordinate. No reciprocal is taken near these boundary points. -/
theorem shapeBump_eventually_zero (B : ℝ) {x : Arch K} (hx : x ≠ 0)
    {v : InfinitePlace K} (hv : x v = 0) :
    shapeBump B =ᶠ[𝓝 x] fun _ => 0 := by
  have hc : ContinuousAt (fun y : Arch K => B * ‖y v‖ ^ 2 / shapeEnergy y) x :=
    (continuousAt_const.mul ((continuous_apply _).continuousAt.norm.pow 2)).div
      (contDiff_shapeEnergy K).continuous.continuousAt (shapeEnergy_pos hx).ne'
  have hlt : B * ‖x v‖ ^ 2 / shapeEnergy x < 1 := by simp [hv]
  filter_upwards [hc.eventually (gt_mem_nhds hlt)] with y hy
  exact Finset.prod_eq_zero (Finset.mem_univ v)
    (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le))

theorem shapeBump_support {B : ℝ} (hB : 1 ≤ B) {x : Arch K} (hx : shapeBump B x ≠ 0)
    (v : InfinitePlace K) : ‖x‖ ≤ B * ‖x v‖ := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ shapeBump_zero B)
  have h : 1 ≤ B * ‖x v‖ ^ 2 / shapeEnergy x := by
    by_contra! h
    exact hx (Finset.prod_eq_zero (Finset.mem_univ v)
      (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le)))
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hB2 : B ≤ B ^ 2 := by nlinarith only [hB]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB0 (norm_nonneg _))).mp
  rw [mul_pow]
  have hE := (le_div_iff₀ (shapeEnergy_pos hx0)).mp h
  rw [one_mul] at hE
  exact (pi_norm_sq_le_shapeEnergy x).trans
    (hE.trans (mul_le_mul_of_nonneg_right hB2 (sq_nonneg _)))

/-- Balanced points belong to the plateau of a sufficiently wide cutoff. -/
theorem shapeBump_eq_one {C : ℝ} {x : Arch K} (hx : x ≠ 0)
    (hbal : ∀ i j, ‖x i‖ ≤ C * ‖x j‖) :
    shapeBump (2 * (Fintype.card (InfinitePlace K) : ℝ) * C ^ 2) x = 1 := by
  refine Finset.prod_eq_one fun v _ => Real.smoothTransition.one_of_one_le ?_
  have hE : shapeEnergy x ≤ (Fintype.card (InfinitePlace K) : ℝ) * (C * ‖x v‖) ^ 2 := by
    have h := Finset.sum_le_card_nsmul Finset.univ (fun i => ‖x i‖ ^ 2) ((C * ‖x v‖) ^ 2)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hbal i v) 2)
    simpa only [Finset.card_univ, nsmul_eq_mul, shapeEnergy] using h
  rw [le_sub_iff_add_le, le_div_iff₀ (shapeEnergy_pos hx)]
  linarith only [hE]

end CMGold
end
end

section
-- Bundled module Shape
open NumberField Filter Topology
open scoped ContDiff Classical

noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

/-- Choose the opening so that every regular orbit meets the plateau. -/
private def shapeOpening (K : Type) [Field K] [NumberField K] : ℝ :=
  2 * (Fintype.card (InfinitePlace K) : ℝ) * (Classical.choose (balance_arch K)) ^ 2

private theorem shapeOpening_ge_one (K : Type) [Field K] [NumberField K] :
    1 ≤ shapeOpening K := by
  have hc : 1 ≤ (Fintype.card (InfinitePlace K) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (InfinitePlace K) from Fintype.card_pos)
  have hC := (Classical.choose_spec (balance_arch K)).1
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hc)
    (one_le_pow₀ hC)

private def shapeDen (x : Arch K) : ℝ :=
  ∑' u : (𝓞 K)ˣ, shapeBump (shapeOpening K) (emb (u : 𝓞 K) * x)

/-- Smooth partition of unity for the action of the unit group. -/
def shape (x : Arch K) : ℝ := shapeBump (shapeOpening K) x / shapeDen x

theorem shape_nonneg (x : Arch K) : 0 ≤ shape x :=
  div_nonneg (shapeBump_nonneg _ _) (tsum_nonneg (fun _ => shapeBump_nonneg _ _))

theorem shape_zero (K : Type) [Field K] [NumberField K] : shape (0 : Arch K) = 0 := by
  rw [shape, shapeBump_zero, zero_div]

theorem shape_of_zero {x : Arch K} {v : InfinitePlace K} (hv : x v = 0) : shape x = 0 := by
  rw [shape, shapeBump_of_zero _ hv, zero_div]

theorem shape_smul {r : ℝ} (hr : 0 < r) (x : Arch K) : shape (r • x) = shape x := by
  unfold shape shapeDen
  simp only [mul_smul_comm, shapeBump_smul _ hr]

theorem shape_support (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : Arch K, shape x ≠ 0 → ∀ v, ‖x‖ ≤ C * ‖x v‖ := by
  refine ⟨shapeOpening K, shapeOpening_ge_one K, fun x hx =>
    shapeBump_support (shapeOpening_ge_one K) ?_⟩
  intro h
  exact hx (by rw [shape, h, zero_div])

theorem shape_eventually_zero {x : Arch K} (hx : x ≠ 0)
    {v : InfinitePlace K} (hv : x v = 0) :
    shape =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [shapeBump_eventually_zero (shapeOpening K) hx hv] with y hy
  rw [shape, hy, zero_div]

private theorem regular_ne_zero {x : Arch K} (hx : ∀ v, x v ≠ 0) : x ≠ 0 := by
  intro h
  exact hx (Classical.arbitrary _) (by rw [h]; rfl)

private theorem regular_unit_mul {x : Arch K} (hx : ∀ v, x v ≠ 0)
    (u : (𝓞 K)ˣ) (v : InfinitePlace K) : (emb (u : 𝓞 K) * x) v ≠ 0 :=
  mul_ne_zero (emb_ne_zero u.ne_zero v) (hx v)

private theorem shapeDen_unit_mul (u : (𝓞 K)ˣ) (x : Arch K) :
    shapeDen (emb (u : 𝓞 K) * x) = shapeDen x := by
  have h := (Equiv.mulRight u).tsum_eq
    (fun w : (𝓞 K)ˣ => shapeBump (shapeOpening K) (emb (w : 𝓞 K) * x))
  simpa only [Equiv.coe_mulRight, Units.val_mul, emb_mul, mul_assoc, shapeDen] using h

variable [IsTotallyComplex K]

private theorem unit_small_place (u : (𝓞 K)ˣ) :
    ∃ v, ‖emb (u : 𝓞 K) v‖ ≤ 1 := by
  have hnorm : nrm (u : 𝓞 K) = 1 := by
    rw [← absNorm_spanI, spanI, Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.absNorm_top]
  by_contra! h
  have hlt : (∏ _v : InfinitePlace K, (1 : ℝ)) < ∏ v, ‖emb (u : 𝓞 K) v‖ ^ 2 :=
    Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => zero_lt_one)
      (fun v _ => one_lt_pow₀ (h v) (by decide)) Finset.univ_nonempty
  simp only [Finset.prod_const_one, prod_norm_emb_sq, hnorm, Nat.cast_one, lt_self_iff_false] at hlt

/-- Only finitely many translates of the cutoff meet a neighborhood
of any given point with every component nonzero. -/
private theorem shape_local_finite {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    ∃ S : Finset (𝓞 K)ˣ, ∀ᶠ y in 𝓝 x, ∀ u : (𝓞 K)ˣ, u ∉ S →
      shapeBump (shapeOpening K) (emb (u : 𝓞 K) * y) = 0 := by
  obtain ⟨v, _, hv⟩ :=
    Finset.exists_min_image Finset.univ (fun i => ‖x i‖) Finset.univ_nonempty
  let m := ‖x v‖ / 2
  have hm : 0 < m := half_pos (norm_pos_iff.mpr (hx v))
  have hlo : ∀ᶠ y in 𝓝 x, ∀ i, m < ‖y i‖ := by
    apply eventually_all.mpr
    intro i
    have hmi : m < ‖x i‖ :=
      (half_lt_self (norm_pos_iff.mpr (hx v))).trans_le (hv i (Finset.mem_univ i))
    exact (continuous_apply i).continuousAt.norm.eventually (lt_mem_nhds hmi)
  have hhi : ∀ᶠ y in 𝓝 x, ‖y‖ < ‖x‖ + 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith))
  let M := shapeOpening K * (‖x‖ + 1) / m
  refine ⟨(finite_bounded_units K M).toFinset, ?_⟩
  filter_upwards [hlo, hhi] with y hy hy'
  intro u hu
  by_contra hn
  obtain ⟨w, hw⟩ := unit_small_place u
  apply hu
  rw [Set.Finite.mem_toFinset]
  intro i
  apply (le_div_iff₀ hm).mpr
  calc ‖emb (u : 𝓞 K) i‖ * m
      ≤ ‖emb (u : 𝓞 K) i‖ * ‖y i‖ := mul_le_mul_of_nonneg_left (hy i).le (norm_nonneg _)
    _ = ‖(emb (u : 𝓞 K) * y) i‖ := (norm_mul _ _).symm
    _ ≤ ‖emb (u : 𝓞 K) * y‖ := norm_le_pi_norm _ _
    _ ≤ shapeOpening K * ‖(emb (u : 𝓞 K) * y) w‖ :=
      shapeBump_support (shapeOpening_ge_one K) hn w
    _ ≤ shapeOpening K * (‖x‖ + 1) := by
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (shapeOpening_ge_one K))
      rw [Pi.mul_apply, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans ((norm_le_pi_norm y w).trans hy'.le)

private theorem shape_bump_summable {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    Summable (fun u : (𝓞 K)ˣ => shapeBump (shapeOpening K) (emb (u : 𝓞 K) * x)) := by
  obtain ⟨_, h⟩ := shape_local_finite hx
  exact summable_of_ne_finset_zero h.self_of_nhds

private theorem shapeDen_ge_one {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    1 ≤ shapeDen x := by
  obtain ⟨u, hbal⟩ := (Classical.choose_spec (balance_arch K)).2 x hx
  have h := (shape_bump_summable hx).le_tsum u (fun _ _ => shapeBump_nonneg _ _)
  have heq : shapeBump (shapeOpening K) (emb (u : 𝓞 K) * x) = 1 :=
    shapeBump_eq_one (regular_ne_zero (regular_unit_mul hx u)) hbal
  rw [heq] at h
  exact h

theorem shape_le_one (x : Arch K) : shape x ≤ 1 := by
  by_cases h : ∀ v, x v ≠ 0
  · have hd := shapeDen_ge_one h
    have hb : shapeBump (shapeOpening K) x ≤ 1 := Finset.prod_le_one₀
      (fun _ _ => Real.smoothTransition.nonneg _) (fun _ _ => Real.smoothTransition.le_one _)
    exact (div_le_one (zero_lt_one.trans_le hd)).mpr (hb.trans hd)
  push Not at h
  obtain ⟨v, hv⟩ := h
  rw [shape_of_zero hv]
  exact zero_le_one

theorem shape_hasSum_arch {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    HasSum (fun ε : (𝓞 K)ˣ => shape (emb (ε : 𝓞 K) * x)) 1 := by
  have h : HasSum (fun u : (𝓞 K)ˣ => shapeBump (shapeOpening K) (emb (u : 𝓞 K) * x))
      (shapeDen x) := (shape_bump_summable hx).hasSum
  simp only [shape, shapeDen_unit_mul]
  simpa only [div_self (zero_lt_one.trans_le (shapeDen_ge_one hx)).ne'] using h.div_const (shapeDen x)

theorem shape_hasSum {z : 𝓞 K} (hz : z ≠ 0) :
    HasSum (fun ε : (𝓞 K)ˣ => shape (emb (ε : 𝓞 K) * emb z)) 1 :=
  shape_hasSum_arch (emb_ne_zero hz)

theorem shape_finite_arch (x : Arch K) :
    Set.Finite (Function.support (fun ε : (𝓞 K)ˣ => shape (emb (ε : 𝓞 K) * x))) := by
  by_cases hx : ∀ v, x v ≠ 0
  · obtain ⟨S, hS⟩ := shape_local_finite hx
    refine S.finite_toSet.subset fun u hu => ?_
    by_contra h
    change shape (emb (u : 𝓞 K) * x) ≠ 0 at hu
    exact hu (by rw [shape, hS.self_of_nhds u h, zero_div])
  push Not at hx
  obtain ⟨v, hv⟩ := hx
  refine Set.finite_empty.subset fun u hu => False.elim (hu ?_)
  exact shape_of_zero (v := v) (by rw [Pi.mul_apply, hv, mul_zero])

theorem shape_finite (z : 𝓞 K) :
    Set.Finite (Function.support (fun ε : (𝓞 K)ˣ => shape (emb (ε : 𝓞 K) * emb z))) :=
  shape_finite_arch (emb z)

private theorem contDiffAt_shapeDen {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    ContDiffAt ℝ ∞ shapeDen x := by
  obtain ⟨S, hS⟩ := shape_local_finite hx
  have heq : shapeDen =ᶠ[𝓝 x] fun y =>
      ∑ u ∈ S, shapeBump (shapeOpening K) (emb (u : 𝓞 K) * y) := by
    filter_upwards [hS] with y hy
    exact tsum_eq_sum hy
  refine ContDiffAt.congr_of_eventuallyEq (ContDiffAt.sum fun u _ => ?_) heq
  exact (contDiffAt_shapeBump (shapeOpening K)
    (regular_ne_zero (regular_unit_mul hx u))).comp x (contDiffAt_const.mul contDiffAt_id)

theorem contDiffAt_shape {x : Arch K} (hx : x ≠ 0) : ContDiffAt ℝ ∞ shape x := by
  by_cases h : ∀ v, x v ≠ 0
  · exact (contDiffAt_shapeBump (shapeOpening K) hx).div (contDiffAt_shapeDen h)
      (zero_lt_one.trans_le (shapeDen_ge_one h)).ne'
  push Not at h
  obtain ⟨_, hv⟩ := h
  exact contDiffAt_const.congr_of_eventuallyEq (shape_eventually_zero hx hv)

omit [IsTotallyComplex K] in
/-- Normalization is Lipschitz at the scale of its first argument. -/
private theorem unit_directions_dist {x y : Arch K} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖x‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ := by
  let b := ‖y‖⁻¹ • y
  have hb : ‖b‖ = 1 := by
    rw [show b = ‖y‖⁻¹ • y from rfl, norm_smul_of_nonneg (inv_pos.mpr hy).le, inv_mul_cancel₀ hy.ne']
  have heq : ‖y‖ • b = y := smul_inv_smul₀ hy.ne' y
  have he : y - ‖x‖ • b = (‖y‖ - ‖x‖) • b := by rw [sub_smul, heq]
  rw [← norm_smul_of_nonneg hx.le, smul_sub, smul_inv_smul₀ hx.ne']
  calc ‖x - ‖x‖ • b‖
      ≤ ‖x - y‖ + ‖y - ‖x‖ • b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖x - y‖ + |‖x‖ - ‖y‖| := by rw [he, norm_smul, hb, mul_one, Real.norm_eq_abs, abs_sub_comm]
    _ ≤ 2 * ‖x - y‖ := by linarith only [abs_norm_sub_norm_le x y]

/-- Uniform angular Lipschitz control, including the case of a zero second point. -/
theorem shape_lipschitz (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : Arch K, 0 < ‖x‖ →
      |shape x - shape y| ≤ C * ‖x - y‖ / ‖x‖ := by
  have hl : LocallyLipschitzOn (Metric.sphere (0 : Arch K) 1) shape := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
    obtain ⟨C, t, ht, hC⟩ := ((contDiffAt_shape hx0).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  obtain ⟨L, hL⟩ := hl.exists_lipschitzOnWith_of_compact (isCompact_sphere _ _)
  refine ⟨max 1 (2 * (L : ℝ)), le_max_left _ _, fun x y hx => ?_⟩
  by_cases hy : y = 0
  · rw [hy, shape_zero K, sub_zero, sub_zero, abs_of_nonneg (shape_nonneg _), mul_div_cancel_right₀ _ hx.ne']
    exact (shape_le_one x).trans (le_max_left _ _)
  have hy' := norm_pos_iff.mpr hy
  have hunit (z : Arch K) (hz : 0 < ‖z‖) : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : Arch K) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul_of_nonneg (inv_pos.mpr hz).le,
      inv_mul_cancel₀ hz.ne']
  have h := hL.dist_le_mul _ (hunit x hx) _ (hunit y hy')
  rw [Real.dist_eq, shape_smul (inv_pos.mpr hx), shape_smul (inv_pos.mpr hy'), dist_eq_norm_sub] at h
  rw [le_div_iff₀ hx]
  calc |shape x - shape y| * ‖x‖
      ≤ (L : ℝ) * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ * ‖x‖ := mul_le_mul_of_nonneg_right h hx.le
    _ = (L : ℝ) * (‖x‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖) := by ring
    _ ≤ (L : ℝ) * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left (unit_directions_dist hx hy') L.2
    _ = 2 * (L : ℝ) * ‖x - y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

end CMGold
end
end

section
-- Bundled module ShapeKernel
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
-- Bundled module ShapeBounds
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
-- Bundled module SiegelOrbits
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
-- Bundled module CycloCoeffs
/-! Arithmetic coefficients of the logarithmic derivative.
At a prime q different from p the residue degree is the order of q modulo p.
Thus the powers contributing at norm q^k are counted by character orthogonality.
The prime p is totally ramified and contributes once at each positive power. -/

open NumberField Ideal Finset
open scoped Classical
noncomputable section
namespace CMGold

section
variable {K : Type} [Field K] [NumberField K] {I : Ideal (𝓞 K)}

private lemma isPrimePow_of_vm_ne_zero (hv : vm I ≠ 0) : IsPrimePow I := by
  by_contra h
  exact hv (by rw [vm, dite_eq_right h])

private lemma isPrimePow_absNorm_of_vm_ne_zero (hv : vm I ≠ 0) :
    IsPrimePow (absNorm I) := by
  obtain ⟨P, k, hP, hk, rfl⟩ := isPrimePow_of_vm_ne_zero hv
  have := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  obtain ⟨q, n, hn, _, hq, he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  rw [map_pow, he]
  exact (hq.isPrimePow.pow hn.ne').pow hk.ne'

variable (p : ℕ) [hp : Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]

private lemma idealLayer_vm_data {q k : ℕ} (hq : Nat.Prime q) (hk : 0 < k)
    (hI : I ∈ idealLayer K (q ^ k)) (hv : vm I ≠ 0) :
    ∃ P ∈ idealOver K q, ∃ j : ℕ, P ^ j = I ∧ cycloInertia p q * j = k := by
  obtain ⟨P, j, hP, hj, rfl⟩ := isPrimePow_of_vm_ne_zero hv
  have hn := (mem_idealLayer.mp hI).2
  have hm := mem_idealOver_of_prime_pow hq hP hk (dvd_pow_self P hj.ne') hn
  refine ⟨P, hm, j, rfl, Nat.pow_right_injective hq.two_le ?_⟩
  rw [map_pow, absNorm_of_mem_idealOver p hq hm, ← pow_mul] at hn
  exact hn

end

variable (K : Type) [Field K] [NumberField K]

section
variable (p : ℕ) [hp : Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]

private lemma vm_sum_prime_power_dvd {q k : ℕ} (hq : Nat.Prime q) (hk : 0 < k)
    (hd : cycloInertia p q ∣ k) :
    (∑ I ∈ idealLayer K (q ^ k), vm I) =
      ((idealOver K q).card * cycloInertia p q : ℕ) * Real.log (q : ℝ) := by
  obtain ⟨j, hj⟩ := hd
  have hjp : 0 < j := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, mul_zero] at hj
    exact hk.ne' hj)
  have hsum : (∑ P ∈ idealOver K q, Real.log (absNorm P : ℝ)) =
      ∑ I ∈ idealLayer K (q ^ k), vm I := by
    refine Finset.sum_of_injOn (fun P => P ^ j) ?_ ?_ ?_ ?_
    · intro P hP Q hQ he
      change P ^ j = Q ^ j at he
      have hpP := prime_of_mem_idealOver hq hP
      have hpQ := prime_of_mem_idealOver hq hQ
      have hd : P ∣ Q := hpP.dvd_of_dvd_pow (he ▸ dvd_pow_self P hjp.ne')
      have ha := (hpP.dvd_prime_iff_associated hpQ).mp hd
      exact dvd_antisymm ha.dvd ha.symm.dvd
    · intro P hP
      refine mem_idealLayer.mpr
        ⟨pow_ne_zero _ (prime_of_mem_idealOver hq hP).ne_zero, ?_⟩
      rw [map_pow, absNorm_of_mem_idealOver p hq hP, ← pow_mul, ← hj]
    · intro I hI hne
      by_contra hv
      obtain ⟨P, hP, r, hr, he⟩ := idealLayer_vm_data p hq hk hI hv
      have hrj := Nat.eq_of_mul_eq_mul_left (cycloInertia_pos_of_mem p hq hP) (he.trans hj)
      exact hne ⟨P, hP, hrj ▸ hr⟩
    · intro P hP
      exact (vm_prime_pow (prime_of_mem_idealOver hq hP) hjp).symm
  rw [← hsum]
  have hterm : ∀ P ∈ idealOver K q,
      Real.log (absNorm P : ℝ) = (cycloInertia p q : ℝ) * Real.log (q : ℝ) := by
    intro P hP
    rw [absNorm_of_mem_idealOver p hq hP, Nat.cast_pow, Real.log_pow]
  rw [Finset.sum_congr rfl hterm, sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

private lemma vm_sum_prime_power {q k : ℕ} (hq : Nat.Prime q) (hk : 0 < k) :
    (∑ I ∈ idealLayer K (q ^ k), vm I) =
      ((if cycloInertia p q ∣ k then (if q = p then 1 else p - 1) else 0 : ℕ) : ℝ) *
        Real.log (q : ℝ) := by
  by_cases hd : cycloInertia p q ∣ k
  · rw [ite_eq_left hd, vm_sum_prime_power_dvd K p hq hk hd, card_idealOver_mul_inertia K p hq]
  · rw [ite_eq_right hd, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun I hI => ?_
    by_contra hv
    obtain ⟨_, _, j, _, he⟩ := idealLayer_vm_data p hq hk hI hv
    exact hd ⟨j, he.symm⟩

omit [IsCyclotomicExtension {p} ℚ K] in
private lemma character_sum_prime_power {q k : ℕ} (hq : Nat.Prime q) (hk : 0 < k) :
    1 + ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1, χ ((q ^ k : ℕ) : ZMod p) =
      ((if cycloInertia p q ∣ k then (if q = p then 1 else p - 1) else 0 : ℕ) : ℂ) := by
  by_cases hqp : q = p
  · subst q
    have hz : ((p ^ k : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self p hk.ne')
    simp only [hz, MulChar.map_zero, Finset.sum_const_zero, add_zero]
    simp [cycloInertia]
  · have hu : IsUnit ((q ^ k : ℕ) : ZMod p) := by
      rw [Nat.cast_pow]
      exact ((ZMod.isUnit_iff_coprime q p).mpr (hq.coprime_iff_not_dvd.mpr
        (mt (Nat.prime_dvd_prime_iff_eq hq hp.out).mp hqp))).pow _
    have hs := Finset.add_sum_erase (univ : Finset (DirichletCharacter ℂ p))
      (fun χ => χ ((q ^ k : ℕ) : ZMod p)) (mem_univ 1)
    rw [MulChar.one_apply hu, DirichletCharacter.sum_characters_eq] at hs
    rw [hs, Nat.cast_pow, cycloInertia, ite_eq_right hqp, ite_eq_right hqp]
    simp only [orderOf_dvd_iff_pow_eq_one, Nat.totient_prime hp.out, Nat.cast_ite, Nat.cast_zero]

theorem sum_idealLayer_vm_eq (n : ℕ) :
    (∑ I ∈ idealLayer K n, (vm I : ℂ)) =
      (1 + ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1, χ (n : ZMod p)) *
        (ArithmeticFunction.vonMangoldt n : ℂ) := by
  by_cases hn : IsPrimePow n
  · obtain ⟨q, k, hq, hk, rfl⟩ := hn
    have hpq := Nat.prime_iff.mpr hq
    rw [← Complex.ofReal_sum, vm_sum_prime_power K p hpq hk,
      character_sum_prime_power p hpq hk, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hpq, Complex.ofReal_mul, Complex.ofReal_natCast]
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn, Complex.ofReal_zero, mul_zero]
    refine Finset.sum_eq_zero fun I hI => ?_
    have hv : vm I = 0 := by
      by_contra h
      exact hn ((mem_idealLayer.mp hI).2 ▸ isPrimePow_absNorm_of_vm_ne_zero h)
    rw [hv, Complex.ofReal_zero]

end

/-- Every ideal of norm n divides the principal ideal generated by n. -/
lemma sum_idealLayer_vm_le (n : ℕ) :
    (∑ I ∈ idealLayer K n, vm I) ≤ (deg K : ℝ) * Real.log (n : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp [idealLayer_zero]
  have hI : spanI (n : 𝓞 K) ≠ 0 := mt spanI_eq_zero.mp (Nat.cast_ne_zero.mpr hn)
  have hsub : idealLayer K n ⊆ idealDivisors (spanI (n : 𝓞 K)) := by
    intro D hD
    rw [mem_idealDivisors hI, Ideal.dvd_iff_le, ← (mem_idealLayer.mp hD).2]
    exact Ideal.span_singleton_absNorm_le D
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun I _ _ => vm_nonneg I)).trans ?_
  rw [sum_idealDivisors_vm hI, absNorm_spanI, nrm_natCast, Nat.cast_pow, Real.log_pow]

end CMGold
end
end

section
-- Bundled module Hecke
/- Adapted from zc635, QGold5HeckeL2 (Apache-2.0).
The multiplicative functions are defined on all ideals, including zero.
Their values on nonzero ideals need only have modulus at most one. -/
open NumberField Finset Complex Filter Topology Set
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

def qMuCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  ∑ J ∈ idealLayer K n, (idealMu J : ℂ) * ξ J

lemma qDirCoeff_zero (ξ : Ideal (𝓞 K) →*₀ ℂ) : qDirCoeff ξ 0 = 0 := by
  simp [qDirCoeff, idealLayer_zero]

lemma qDirCoeff_one (ξ : Ideal (𝓞 K) →*₀ ℂ) : qDirCoeff ξ 1 = 1 := by
  rw [qDirCoeff, idealLayer_one, Finset.sum_singleton, map_one]

lemma qMuCoeff_zero (ξ : Ideal (𝓞 K) →*₀ ℂ) : qMuCoeff ξ 0 = 0 := by
  simp [qMuCoeff, idealLayer_zero]

lemma qPrimeCoeff_zero (ξ : Ideal (𝓞 K) →*₀ ℂ) : qPrimeCoeff ξ 0 = 0 := by
  simp [qPrimeCoeff, idealLayer_zero]

lemma qPrimeCoeff_one (ξ : Ideal (𝓞 K) →*₀ ℂ) : qPrimeCoeff ξ 1 = 0 := by
  rw [qPrimeCoeff, idealLayer_one, Finset.sum_singleton, vm_one, Complex.ofReal_zero, zero_mul]

lemma qLogCoeff_zero (ξ : Ideal (𝓞 K) →*₀ ℂ) : qLogCoeff ξ 0 = 0 := by
  simp [qLogCoeff]

lemma qLogCoeff_one (ξ : Ideal (𝓞 K) →*₀ ℂ) : qLogCoeff ξ 1 = 0 := by
  simp [qLogCoeff]

lemma qDirCoeff_idealOne (K : Type) [Field K] [NumberField K] :
    qDirCoeff (idealOne K) = fun n => (qRepCount K n : ℂ) := by
  funext n
  unfold qDirCoeff qRepCount
  rw [Finset.sum_congr rfl (fun J hJ => idealOne_apply (mem_idealLayer.mp hJ).1)]
  simp

variable {ξ ξ₂ : Ideal (𝓞 K) →*₀ ℂ}

lemma norm_qDirCoeff_le (hξ : ∀ J, ‖ξ J‖ ≤ 1) (n : ℕ) :
    ‖qDirCoeff ξ n‖ ≤ (qRepCount K n : ℝ) := by
  unfold qDirCoeff qRepCount
  calc ‖∑ J ∈ idealLayer K n, ξ J‖
      ≤ ∑ J ∈ idealLayer K n, ‖ξ J‖ := norm_sum_le _ _
    _ ≤ ∑ _J ∈ idealLayer K n, (1 : ℝ) := Finset.sum_le_sum fun J _ => hξ J
    _ = ((idealLayer K n).card : ℝ) := by simp

lemma norm_qMuCoeff_le (hξ : ∀ J, ‖ξ J‖ ≤ 1) (n : ℕ) :
    ‖qMuCoeff ξ n‖ ≤ (qRepCount K n : ℝ) := by
  unfold qMuCoeff qRepCount
  calc ‖∑ J ∈ idealLayer K n, (idealMu J : ℂ) * ξ J‖
      ≤ ∑ J ∈ idealLayer K n, ‖(idealMu J : ℂ) * ξ J‖ := norm_sum_le _ _
    _ ≤ ∑ _J ∈ idealLayer K n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun J _ => ?_
        rw [norm_mul, Complex.norm_intCast]
        apply (mul_le_of_le_one_right (abs_nonneg _) (hξ J)).trans
        exact_mod_cast idealMu_abs_le_one J
    _ = ((idealLayer K n).card : ℝ) := by simp

lemma norm_qPrimeCoeff_le (hξ : ∀ J, ‖ξ J‖ ≤ 1) (n : ℕ) :
    ‖qPrimeCoeff ξ n‖ ≤ (deg K : ℝ) * Real.log (n : ℝ) := by
  unfold qPrimeCoeff
  calc ‖∑ J ∈ idealLayer K n, (vm J : ℂ) * ξ J‖
      ≤ ∑ J ∈ idealLayer K n, ‖(vm J : ℂ) * ξ J‖ := norm_sum_le _ _
    _ ≤ ∑ J ∈ idealLayer K n, vm J := by
        refine Finset.sum_le_sum fun J _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vm_nonneg J)]
        exact mul_le_of_le_one_right (vm_nonneg J) (hξ J)
    _ ≤ _ := sum_idealLayer_vm_le K n

lemma norm_qLogCoeff_le (hξ : ∀ J, ‖ξ J‖ ≤ 1) (n : ℕ) :
    ‖qLogCoeff ξ n‖ ≤ (deg K : ℝ) := by
  unfold qLogCoeff
  split_ifs with h
  · rw [norm_zero]; exact Nat.cast_nonneg _
  · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog, div_le_iff₀ hlog]
    exact norm_qPrimeCoeff_le hξ n

private lemma summable_of_norm_le_qRepCount {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ (qRepCount K n : ℝ)) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable f s := by
  refine (LSeriesSummable_qRepCount K hs).norm.of_norm_bounded fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hf n) (norm_nonneg _)

lemma LSeriesSummable_qDirCoeff (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (qDirCoeff ξ) s :=
  summable_of_norm_le_qRepCount (norm_qDirCoeff_le hξ) hs

lemma LSeriesSummable_qMuCoeff (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (qMuCoeff ξ) s :=
  summable_of_norm_le_qRepCount (norm_qMuCoeff_le hξ) hs

lemma LSeriesSummable_qLogCoeff (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (qLogCoeff ξ) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => norm_qLogCoeff_le hξ n) hs

lemma abscissaOfAbsConv_qDirCoeff_le_one (hξ : ∀ J, ‖ξ J‖ ≤ 1) :
    LSeries.abscissaOfAbsConv (qDirCoeff ξ) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun _ hs =>
    LSeriesSummable_qDirCoeff hξ hs)

lemma abscissaOfAbsConv_qLogCoeff_le_one (hξ : ∀ J, ‖ξ J‖ ≤ 1) :
    LSeries.abscissaOfAbsConv (qLogCoeff ξ) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun _ hs =>
    LSeriesSummable_qLogCoeff hξ hs)

lemma logMul_qLogCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) :
    LSeries.logMul (qLogCoeff ξ) = qPrimeCoeff ξ := by
  funext n
  by_cases hn : n ≤ 1
  · interval_cases n <;> simp [LSeries.logMul, qLogCoeff_zero, qLogCoeff_one,
      qPrimeCoeff_zero, qPrimeCoeff_one]
  simp only [LSeries.logMul, qLogCoeff, ite_eq_right hn]
  have hlogne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
  field_simp [hlogne]

lemma LSeriesSummable_qPrimeCoeff (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (qPrimeCoeff ξ) s := by
  rw [← logMul_qLogCoeff]
  exact LSeriesSummable_logMul_of_lt_re (f := qLogCoeff ξ)
    (lt_of_le_of_lt (abscissaOfAbsConv_qLogCoeff_le_one hξ) (by exact_mod_cast hs))

/-- Convolution on ideal layers with a common multiplicative twist. -/
lemma qTwisted_conv_qDirCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (f : Ideal (𝓞 K) → ℂ) (n : ℕ) :
    LSeries.convolution (fun k => ∑ J ∈ idealLayer K k, f J * ξ J) (qDirCoeff ξ) n =
      ∑ J ∈ idealLayer K n, (∑ D ∈ idealDivisors J, f D) * ξ J := by
  unfold qDirCoeff
  rw [idealLayer_conv]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun D hD => ?_
  rw [mul_assoc, ← map_mul, mul_idealDiv ((mem_idealDivisors (mem_idealLayer.mp hJ).1).mp hD)]

lemma qMuCoeff_conv_qDirCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) :
    LSeries.convolution (qMuCoeff ξ) (qDirCoeff ξ) = LSeries.delta := by
  funext n
  unfold qMuCoeff
  rw [qTwisted_conv_qDirCoeff]
  by_cases hn : n = 1
  · subst n
    rw [idealLayer_one, Finset.sum_singleton, idealDivisors_one, Finset.sum_singleton,
      idealMu_one, Int.cast_one, map_one, one_mul]
    rfl
  simp only [LSeries.delta, ite_eq_right hn]
  refine Finset.sum_eq_zero fun J hJ => ?_
  obtain ⟨h0, hnorm⟩ := mem_idealLayer.mp hJ
  have hJ1 : J ≠ 1 := by
    intro h
    rw [h, map_one] at hnorm
    exact hn hnorm.symm
  rw [← Int.cast_sum, sum_idealDivisors_idealMu h0, ite_eq_right hJ1, Int.cast_zero, zero_mul]

lemma qPrimeCoeff_conv_qDirCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) :
    LSeries.convolution (qPrimeCoeff ξ) (qDirCoeff ξ) = LSeries.logMul (qDirCoeff ξ) := by
  funext n
  unfold qPrimeCoeff
  rw [qTwisted_conv_qDirCoeff]
  simp only [LSeries.logMul, qDirCoeff]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n), Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  obtain ⟨h0, hnorm⟩ := mem_idealLayer.mp hJ
  rw [← Complex.ofReal_sum, sum_idealDivisors_vm h0, hnorm]

lemma LSeries_qDirCoeff_ne_zero (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeries (qDirCoeff ξ) s ≠ 0 := by
  have hmul : LSeries (qMuCoeff ξ) s * LSeries (qDirCoeff ξ) s = 1 := by
    rw [← LSeries_convolution' (LSeriesSummable_qMuCoeff hξ hs) (LSeriesSummable_qDirCoeff hξ hs),
      qMuCoeff_conv_qDirCoeff ξ, LSeries_delta]
    rfl
  exact right_ne_zero_of_mul (hmul.symm ▸ one_ne_zero)

lemma LSeries_qPrimeCoeff_eq_neg_logDeriv (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (qPrimeCoeff ξ) s = -deriv (LSeries (qDirCoeff ξ)) s / LSeries (qDirCoeff ξ) s := by
  have hne := LSeries_qDirCoeff_ne_zero hξ hs
  have habs : LSeries.abscissaOfAbsConv (qDirCoeff ξ) < (s.re : EReal) :=
    lt_of_le_of_lt (abscissaOfAbsConv_qDirCoeff_le_one hξ) (by exact_mod_cast hs)
  have hderiv := LSeries_deriv habs
  have hconv := LSeries_convolution' (LSeriesSummable_qPrimeCoeff hξ hs)
    (LSeriesSummable_qDirCoeff hξ hs)
  rw [qPrimeCoeff_conv_qDirCoeff ξ] at hconv
  rw [eq_div_iff hne, hderiv, neg_neg, ← hconv]

/-- Exponential identity `L(s, ξ) = exp(LSeries (qLogCoeff ξ) s)` for `Re(s) > 1`. -/
theorem LSeries_qDirCoeff_eq_exp_qLogCoeff (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (qDirCoeff ξ) s = Complex.exp (LSeries (qLogCoeff ξ) s) := by
  let H : ℂ → ℂ := fun z => LSeries (qDirCoeff ξ) z * Complex.exp (-LSeries (qLogCoeff ξ) z)
  have hderiv_zero : ∀ z ∈ {w : ℂ | 1 < w.re}, deriv H z = 0 := by
    intro z hz
    have habs1 : LSeries.abscissaOfAbsConv (qDirCoeff ξ) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_qDirCoeff_le_one hξ) (by exact_mod_cast hz)
    have habs2 : LSeries.abscissaOfAbsConv (qLogCoeff ξ) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_qLogCoeff_le_one hξ) (by exact_mod_cast hz)
    have hd1 := LSeries_hasDerivAt habs1
    have hd2 := (LSeries_hasDerivAt habs2).neg.cexp
    have hdH := hd1.mul hd2
    have hderivH : deriv H z =
        -LSeries (LSeries.logMul (qDirCoeff ξ)) z * Complex.exp (-LSeries (qLogCoeff ξ) z) +
          LSeries (qDirCoeff ξ) z *
            (Complex.exp (-LSeries (qLogCoeff ξ) z) * - -LSeries (LSeries.logMul (qLogCoeff ξ)) z) :=
      hdH.deriv
    rw [hderivH]
    have hconv : LSeries (LSeries.logMul (qDirCoeff ξ)) z =
        LSeries (qPrimeCoeff ξ) z * LSeries (qDirCoeff ξ) z := by
      rw [← qPrimeCoeff_conv_qDirCoeff ξ]
      exact LSeries_convolution' (LSeriesSummable_qPrimeCoeff hξ hz)
        (LSeriesSummable_qDirCoeff hξ hz)
    rw [logMul_qLogCoeff, hconv]
    ring
  have hopen_set : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv_set : Convex ℝ {w : ℂ | 1 < w.re} := convex_halfSpace_re_gt 1
  have hdiff : DifferentiableOn ℂ H {w : ℂ | 1 < w.re} := by
    intro z hz
    have habs1 : LSeries.abscissaOfAbsConv (qDirCoeff ξ) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_qDirCoeff_le_one hξ) (by exact_mod_cast hz)
    have habs2 : LSeries.abscissaOfAbsConv (qLogCoeff ξ) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_qLogCoeff_le_one hξ) (by exact_mod_cast hz)
    exact ((LSeries_hasDerivAt habs1).differentiableAt.mul
      (LSeries_hasDerivAt habs2).differentiableAt.neg.cexp).differentiableWithinAt
  have hconst : ∀ z ∈ {w : ℂ | 1 < w.re}, H z = H 2 := fun z hz =>
    hopen_set.is_const_of_deriv_eq_zero hconv_set.isPreconnected hdiff hderiv_zero hz (by norm_num)
  have htend : Tendsto (fun x : ℝ => H (x : ℂ)) atTop (𝓝 1) := by
    have h1 := LSeries.tendsto_atTop (f := qDirCoeff ξ)
      (lt_of_le_of_lt (abscissaOfAbsConv_qDirCoeff_le_one hξ) (EReal.coe_lt_top 1))
    have h2 := LSeries.tendsto_atTop (f := qLogCoeff ξ)
      (lt_of_le_of_lt (abscissaOfAbsConv_qLogCoeff_le_one hξ) (EReal.coe_lt_top 1))
    rw [qDirCoeff_one] at h1
    rw [qLogCoeff_one] at h2
    have h3 : Tendsto (fun x : ℝ => Complex.exp (-LSeries (qLogCoeff ξ) (x : ℂ))) atTop
        (𝓝 (Complex.exp (-0))) := (Complex.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp h2
    simpa only [neg_zero, Complex.exp_zero, mul_one] using h1.mul h3
  have hev_const : ∀ᶠ x : ℝ in atTop, H (x : ℂ) = H 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact hconst (x : ℂ) (by simpa using hx)
  have hH2 : H 2 = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev_const.mono fun _ h => h.symm)) htend
  have hHs : H s = 1 := (hconst s hs).trans hH2
  dsimp [H] at hHs
  calc LSeries (qDirCoeff ξ) s
      = (LSeries (qDirCoeff ξ) s * Complex.exp (-LSeries (qLogCoeff ξ) s)) *
          Complex.exp (LSeries (qLogCoeff ξ) s) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (LSeries (qLogCoeff ξ) s) := by rw [hHs, one_mul]

private lemma three_four_one_pointwise {a b z : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hsq : a ≠ 0 → b = a ^ 2) (hz : ‖z‖ = 1) :
    0 ≤ 3 + 4 * (a * z).re + (b * z ^ 2).re := by
  by_cases ha0 : a = 0
  · have hn : ‖b * z ^ 2‖ ≤ 1 := by simpa only [norm_mul, norm_pow, hz, one_pow, mul_one] using hb
    have hr : -(b * z ^ 2).re ≤ ‖b * z ^ 2‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    rw [ha0, zero_mul, Complex.zero_re]
    linarith only [hn, hr]
  rw [hsq ha0, ← mul_pow]
  set u : ℂ := a * z
  have hu : ‖u‖ ≤ 1 := by dsimp [u]; rw [norm_mul, hz, mul_one]; exact ha
  have hle : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
    have hn2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    nlinarith only [hu, norm_nonneg u, hn2]
  have hu2 : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  rw [hu2]
  nlinarith only [hle, sq_nonneg (u.re + 1)]

set_option maxHeartbeats 400000 in
/-- The principal term uses all ideals. At an ideal on which the middle character
vanishes, the last character can be arbitrary within the closed unit disk. -/
theorem qLSeries_three_four_one (hξ : ∀ J, ‖ξ J‖ ≤ 1) (hξ₂ : ∀ J, ‖ξ₂ J‖ ≤ 1)
    (hsq : ∀ J, ξ J ≠ 0 → ξ₂ J = ξ J ^ 2) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖LSeries (fun n => (qRepCount K n : ℂ)) (σ : ℂ)‖ ^ 3 *
      ‖LSeries (qDirCoeff ξ) ((σ : ℂ) + I * t)‖ ^ 4 *
      ‖LSeries (qDirCoeff ξ₂) ((σ : ℂ) + 2 * I * t)‖ := by
  rw [← qDirCoeff_idealOne K]
  have hξ₀ := norm_idealOne_le_one (K := K)
  rw [LSeries_qDirCoeff_eq_exp_qLogCoeff hξ₀ (by simpa using hσ),
    LSeries_qDirCoeff_eq_exp_qLogCoeff hξ (by simp; linarith only [hσ]),
    LSeries_qDirCoeff_eq_exp_qLogCoeff hξ₂ (by simp; linarith only [hσ])]
  simp only [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.2
  have hs1 := LSeriesSummable_qLogCoeff hξ₀ (s := (σ : ℂ)) (by simpa using hσ)
  have hs2 := LSeriesSummable_qLogCoeff hξ (s := (σ : ℂ) + I * t) (by simp; linarith only [hσ])
  have hs3 := LSeriesSummable_qLogCoeff hξ₂ (s := (σ : ℂ) + 2 * I * t)
    (by simp; linarith only [hσ])
  have hre1 : (LSeries (qLogCoeff (idealOne K)) (σ : ℂ)).re =
      ∑' n : ℕ, (LSeries.term (qLogCoeff (idealOne K)) (σ : ℂ) n).re :=
    Complex.re_tsum hs1
  have hre2 : (LSeries (qLogCoeff ξ) ((σ : ℂ) + I * t)).re =
      ∑' n : ℕ, (LSeries.term (qLogCoeff ξ) ((σ : ℂ) + I * t) n).re :=
    Complex.re_tsum hs2
  have hre3 : (LSeries (qLogCoeff ξ₂) ((σ : ℂ) + 2 * I * t)).re =
      ∑' n : ℕ, (LSeries.term (qLogCoeff ξ₂) ((σ : ℂ) + 2 * I * t) n).re :=
    Complex.re_tsum hs3
  have hr1 : Summable (fun n => (LSeries.term (qLogCoeff (idealOne K)) (σ : ℂ) n).re) :=
    Complex.reCLM.summable hs1
  have hr2 : Summable (fun n => (LSeries.term (qLogCoeff ξ) ((σ : ℂ) + I * t) n).re) :=
    Complex.reCLM.summable hs2
  have hr3 : Summable (fun n => (LSeries.term (qLogCoeff ξ₂) ((σ : ℂ) + 2 * I * t) n).re) :=
    Complex.reCLM.summable hs3
  rw [hre1, hre2, hre3]
  simp only [Nat.cast_ofNat]
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hr1.mul_left 3).tsum_add (hr2.mul_left 4),
    ← ((hr1.mul_left 3).add (hr2.mul_left 4)).tsum_add hr3]
  refine tsum_nonneg fun n => ?_
  by_cases hn1 : n ≤ 1
  · interval_cases n <;> simp [LSeries.term, qLogCoeff]
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  simp only [LSeries.term_of_ne_zero hn0, qLogCoeff, ite_eq_right hn1, qPrimeCoeff]
  have hcpow1 : (n : ℂ) ^ ((σ : ℂ)) = ((n : ℝ) ^ σ : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnpos.le]
  have hcpow2 : ((n : ℂ) ^ ((σ : ℂ) + I * t))⁻¹ =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * t)) := by
    rw [← Complex.cpow_neg, show -((σ : ℂ) + I * t) = ((-σ : ℝ) : ℂ) + (-(I * t)) by push_cast; ring,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn0), ← Complex.ofReal_natCast,
      Complex.ofReal_cpow hnpos.le]
  have hcpow3 : ((n : ℂ) ^ ((σ : ℂ) + 2 * I * t))⁻¹ =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(I * t))) ^ 2 := by
    rw [← Complex.cpow_neg,
      show -((σ : ℂ) + 2 * I * t) = ((-σ : ℝ) : ℂ) + (-(I * t) + -(I * t)) by push_cast; ring,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn0),
      Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn0),
      ← Complex.ofReal_natCast, Complex.ofReal_cpow hnpos.le, sq]
  have hphase_norm : ‖(n : ℂ) ^ (-(I * t))‖ = 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
    simp
  have hrew1 : ((∑ z ∈ idealLayer K n, (vm z : ℂ) * idealOne K z) /
      (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ (σ : ℂ)).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ idealLayer K n, vm z * (idealOne K z).re := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hcpow1, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
      mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_neg hnpos.le,
      mul_comm _ ((((Real.log (n : ℝ))⁻¹ * _) : ℝ) : ℂ),
      Complex.re_ofReal_mul, Complex.re_sum]
    have h1 : (Real.log (n : ℝ))⁻¹ * (n : ℝ) ^ (-σ) = (n : ℝ) ^ (-σ) / Real.log (n : ℝ) := by ring
    rw [h1]; congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  have hrew2 : ((∑ z ∈ idealLayer K n, (vm z : ℂ) * ξ z) /
      (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((σ : ℂ) + I * t)).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ idealLayer K n, vm z * (ξ z * (n : ℂ) ^ (-(I * t))).re := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hcpow2, ← Complex.ofReal_inv]
    have hmov : (∑ z ∈ idealLayer K n, (vm z : ℂ) * ξ z) *
          (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * t))) =
        ((((n : ℝ) ^ (-σ) / Real.log (n : ℝ) : ℝ) : ℂ)) *
          ∑ z ∈ idealLayer K n, (vm z : ℂ) * (ξ z * (n : ℂ) ^ (-(I * t))) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by push_cast; ring
    rw [hmov, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  have hrew3 : ((∑ z ∈ idealLayer K n, (vm z : ℂ) * ξ₂ z) /
      (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((σ : ℂ) + 2 * I * t)).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ idealLayer K n, vm z * (ξ₂ z * ((n : ℂ) ^ (-(I * t))) ^ 2).re := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hcpow3, ← Complex.ofReal_inv]
    have hmov : (∑ z ∈ idealLayer K n, (vm z : ℂ) * ξ₂ z) *
          (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(I * t))) ^ 2) =
        ((((n : ℝ) ^ (-σ) / Real.log (n : ℝ) : ℝ) : ℂ)) *
          ∑ z ∈ idealLayer K n, (vm z : ℂ) * (ξ₂ z * ((n : ℂ) ^ (-(I * t))) ^ 2) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      push_cast; ring
    rw [hmov, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  rw [hrew1, hrew2, hrew3]
  have hcomb : (3 : ℝ) * (((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ idealLayer K n, vm z * (idealOne K z).re) +
      (4 : ℝ) * (((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ idealLayer K n, vm z * (ξ z * (n : ℂ) ^ (-(I * t))).re) +
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ idealLayer K n, vm z * (ξ₂ z * ((n : ℂ) ^ (-(I * t))) ^ 2).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ idealLayer K n, vm z *
          (3 * (idealOne K z).re +
           4 * (ξ z * (n : ℂ) ^ (-(I * t))).re +
           (ξ₂ z * ((n : ℂ) ^ (-(I * t))) ^ 2).re) := by
    rw [← mul_assoc 3, ← mul_assoc 4, mul_comm 3 ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)),
      mul_comm 4 ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)), mul_assoc, mul_assoc,
      ← mul_add, ← mul_add]
    refine congrArg (fun x => ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) * x) ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hcomb]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z hz => mul_nonneg (vm_nonneg z) ?_)
  rw [idealOne_apply (mem_idealLayer.mp hz).1, Complex.one_re, mul_one]
  exact three_four_one_pointwise (hξ z) (hξ₂ z) (hsq z) hphase_norm

end CMGold
end
end
