import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart3
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart2
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.RealArch

/-
Adapted from Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.RealShape
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/

/-! Smooth unit partition `shapeR`, sign-twisted kernel `shapeKernelR`, and analytic continuation
`analytic_ideal_character_real` for any `[Field K] [NumberField K] [IsTotallyReal K]`. -/

open NumberField Filter Topology CMGold
open scoped ContDiff Classical

noncomputable section

namespace Shanks7

variable {K : Type} [Field K] [NumberField K] [IsTotallyReal K]

private def shapeOpeningR (K : Type) [Field K] [NumberField K] : ℝ :=
  2 * (Fintype.card (InfinitePlace K) : ℝ) * (Classical.choose (balance_arch K)) ^ 2

private lemma shapeOpeningR_ge_one (K : Type) [Field K] [NumberField K] :
    1 ≤ shapeOpeningR K := by
  have hc : 1 ≤ (Fintype.card (InfinitePlace K) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (InfinitePlace K) from Fintype.card_pos)
  have hC := (Classical.choose_spec (balance_arch K)).1
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hc)
    (one_le_pow₀ hC)

private def shapeDenR (x : Arch K) : ℝ :=
  ∑' u : (𝓞 K)ˣ, shapeBump (shapeOpeningR K) (emb (u : 𝓞 K) * x)

/-- Smooth unit partition of unity for totally real fields. -/
def shapeR (x : Arch K) : ℝ := shapeBump (shapeOpeningR K) x / shapeDenR x

omit [IsTotallyReal K] in
lemma shapeR_nonneg (x : Arch K) : 0 ≤ shapeR x :=
  div_nonneg (shapeBump_nonneg _ _) (tsum_nonneg (fun _ => shapeBump_nonneg _ _))

lemma shapeR_zero (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    shapeR (0 : Arch K) = 0 := by
  rw [shapeR, shapeBump_zero, zero_div]

omit [IsTotallyReal K] in
lemma shapeR_of_zero {x : Arch K} {v : InfinitePlace K} (hv : x v = 0) : shapeR x = 0 := by
  rw [shapeR, shapeBump_of_zero _ hv, zero_div]

omit [IsTotallyReal K] in
lemma shapeR_smul {r : ℝ} (hr : 0 < r) (x : Arch K) : shapeR (r • x) = shapeR x := by
  unfold shapeR shapeDenR
  simp only [mul_smul_comm, shapeBump_smul _ hr]

lemma shapeR_support (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : Arch K, shapeR x ≠ 0 → ∀ v, ‖x‖ ≤ C * ‖x v‖ := by
  refine ⟨shapeOpeningR K, shapeOpeningR_ge_one K, fun x hx =>
    shapeBump_support (shapeOpeningR_ge_one K) ?_⟩
  intro h
  exact hx (by rw [shapeR, h, zero_div])

omit [IsTotallyReal K] in
lemma shapeR_eventually_zero {x : Arch K} (hx : x ≠ 0)
    {v : InfinitePlace K} (hv : x v = 0) :
    shapeR =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [shapeBump_eventually_zero (shapeOpeningR K) hx hv] with y hy
  rw [shapeR, hy, zero_div]

omit [IsTotallyReal K] in
private lemma regular_ne_zeroR {x : Arch K} (hx : ∀ v, x v ≠ 0) : x ≠ 0 := by
  intro h; exact hx (Classical.arbitrary _) (by rw [h]; rfl)

omit [IsTotallyReal K] in
private lemma regular_unit_mulR {x : Arch K} (hx : ∀ v, x v ≠ 0)
    (u : (𝓞 K)ˣ) (v : InfinitePlace K) : (emb (u : 𝓞 K) * x) v ≠ 0 :=
  mul_ne_zero (emb_ne_zero u.ne_zero v) (hx v)

omit [IsTotallyReal K] in
private lemma shapeDenR_unit_mul (u : (𝓞 K)ˣ) (x : Arch K) :
    shapeDenR (emb (u : 𝓞 K) * x) = shapeDenR x := by
  have h := (Equiv.mulRight u).tsum_eq
    (fun w : (𝓞 K)ˣ => shapeBump (shapeOpeningR K) (emb (w : 𝓞 K) * x))
  simpa only [Equiv.coe_mulRight, Units.val_mul, emb_mul, mul_assoc, shapeDenR] using h

private lemma unit_small_place_real (u : (𝓞 K)ˣ) :
    ∃ v : InfinitePlace K, ‖emb (u : 𝓞 K) v‖ ≤ 1 := by
  have hnorm : nrm (u : 𝓞 K) = 1 := by
    rw [← absNorm_spanI, spanI, Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.absNorm_top]
  by_contra! h
  have hlt : (∏ _v : InfinitePlace K, (1 : ℝ)) < ∏ v, ‖emb (u : 𝓞 K) v‖ :=
    Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => zero_lt_one) (fun v _ => h v) Finset.univ_nonempty
  simp only [Finset.prod_const_one, prod_norm_emb_real, hnorm, Nat.cast_one, lt_self_iff_false] at hlt

private lemma shapeR_local_finite {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    ∃ S : Finset (𝓞 K)ˣ, ∀ᶠ y in 𝓝 x, ∀ u : (𝓞 K)ˣ, u ∉ S →
      shapeBump (shapeOpeningR K) (emb (u : 𝓞 K) * y) = 0 := by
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
  let M := shapeOpeningR K * (‖x‖ + 1) / m
  refine ⟨(finite_bounded_units K M).toFinset, ?_⟩
  filter_upwards [hlo, hhi] with y hy hy'
  intro u hu
  by_contra hn
  obtain ⟨w, hw⟩ := unit_small_place_real u
  apply hu
  rw [Set.Finite.mem_toFinset]
  intro i
  apply (le_div_iff₀ hm).mpr
  calc ‖emb (u : 𝓞 K) i‖ * m
      ≤ ‖emb (u : 𝓞 K) i‖ * ‖y i‖ := mul_le_mul_of_nonneg_left (hy i).le (norm_nonneg _)
    _ = ‖(emb (u : 𝓞 K) * y) i‖ := (norm_mul _ _).symm
    _ ≤ ‖emb (u : 𝓞 K) * y‖ := norm_le_pi_norm _ _
    _ ≤ shapeOpeningR K * ‖(emb (u : 𝓞 K) * y) w‖ :=
      shapeBump_support (shapeOpeningR_ge_one K) hn w
    _ ≤ shapeOpeningR K * (‖x‖ + 1) := by
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (shapeOpeningR_ge_one K))
      rw [Pi.mul_apply, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans ((norm_le_pi_norm y w).trans hy'.le)

private lemma shapeR_bump_summable {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    Summable (fun u : (𝓞 K)ˣ => shapeBump (shapeOpeningR K) (emb (u : 𝓞 K) * x)) := by
  obtain ⟨_, h⟩ := shapeR_local_finite hx
  exact summable_of_ne_finset_zero h.self_of_nhds

private lemma shapeDenR_ge_one {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    1 ≤ shapeDenR x := by
  obtain ⟨u, hbal⟩ := (Classical.choose_spec (balance_arch K)).2 x hx
  have h := (shapeR_bump_summable hx).le_tsum u (fun _ _ => shapeBump_nonneg _ _)
  have heq : shapeBump (shapeOpeningR K) (emb (u : 𝓞 K) * x) = 1 :=
    shapeBump_eq_one (regular_ne_zeroR (regular_unit_mulR hx u)) hbal
  rw [heq] at h
  exact h

lemma shapeR_le_one (x : Arch K) : shapeR x ≤ 1 := by
  by_cases h : ∀ v, x v ≠ 0
  · have hd := shapeDenR_ge_one h
    have hb : shapeBump (shapeOpeningR K) x ≤ 1 := Finset.prod_le_one₀
      (fun _ _ => Real.smoothTransition.nonneg _) (fun _ _ => Real.smoothTransition.le_one _)
    exact (div_le_one (zero_lt_one.trans_le hd)).mpr (hb.trans hd)
  push Not at h
  obtain ⟨v, hv⟩ := h
  rw [shapeR_of_zero hv]
  exact zero_le_one

lemma shapeR_hasSum_arch {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    HasSum (fun ε : (𝓞 K)ˣ => shapeR (emb (ε : 𝓞 K) * x)) 1 := by
  have h : HasSum (fun u : (𝓞 K)ˣ => shapeBump (shapeOpeningR K) (emb (u : 𝓞 K) * x))
      (shapeDenR x) := (shapeR_bump_summable hx).hasSum
  simp only [shapeR, shapeDenR_unit_mul]
  simpa only [div_self (zero_lt_one.trans_le (shapeDenR_ge_one hx)).ne'] using h.div_const (shapeDenR x)

lemma shapeR_hasSum {z : 𝓞 K} (hz : z ≠ 0) :
    HasSum (fun ε : (𝓞 K)ˣ => shapeR (emb (ε : 𝓞 K) * emb z)) 1 :=
  shapeR_hasSum_arch (emb_ne_zero hz)

lemma shapeR_finite_arch (x : Arch K) :
    Set.Finite (Function.support (fun ε : (𝓞 K)ˣ => shapeR (emb (ε : 𝓞 K) * x))) := by
  by_cases hx : ∀ v, x v ≠ 0
  · obtain ⟨S, hS⟩ := shapeR_local_finite hx
    refine S.finite_toSet.subset fun u hu => ?_
    by_contra h
    change shapeR (emb (u : 𝓞 K) * x) ≠ 0 at hu
    exact hu (by rw [shapeR, hS.self_of_nhds u h, zero_div])
  push Not at hx
  obtain ⟨v, hv⟩ := hx
  refine Set.finite_empty.subset fun u hu => False.elim (hu ?_)
  exact shapeR_of_zero (v := v) (by rw [Pi.mul_apply, hv, mul_zero])

lemma shapeR_finite (z : 𝓞 K) :
    Set.Finite (Function.support (fun ε : (𝓞 K)ˣ => shapeR (emb (ε : 𝓞 K) * emb z))) :=
  shapeR_finite_arch (emb z)

private lemma contDiffAt_shapeDenR {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    ContDiffAt ℝ ∞ shapeDenR x := by
  obtain ⟨S, hS⟩ := shapeR_local_finite hx
  have heq : shapeDenR =ᶠ[𝓝 x] fun y =>
      ∑ u ∈ S, shapeBump (shapeOpeningR K) (emb (u : 𝓞 K) * y) := by
    filter_upwards [hS] with y hy
    exact tsum_eq_sum hy
  refine ContDiffAt.congr_of_eventuallyEq (ContDiffAt.sum fun u _ => ?_) heq
  exact (contDiffAt_shapeBump (shapeOpeningR K)
    (regular_ne_zeroR (regular_unit_mulR hx u))).comp x (contDiffAt_const.mul contDiffAt_id)

lemma contDiffAt_shapeR {x : Arch K} (hx : x ≠ 0) : ContDiffAt ℝ ∞ shapeR x := by
  by_cases h : ∀ v, x v ≠ 0
  · exact (contDiffAt_shapeBump (shapeOpeningR K) hx).div (contDiffAt_shapeDenR h)
      (zero_lt_one.trans_le (shapeDenR_ge_one h)).ne'
  push Not at h
  obtain ⟨_, hv⟩ := h
  exact contDiffAt_const.congr_of_eventuallyEq (shapeR_eventually_zero hx hv)

omit [IsTotallyReal K] in
private lemma unit_directions_distR {x y : Arch K} (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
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

theorem shapeR_lipschitz (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : Arch K, 0 < ‖x‖ →
      |shapeR x - shapeR y| ≤ C * ‖x - y‖ / ‖x‖ := by
  have hl : LocallyLipschitzOn (Metric.sphere (0 : Arch K) 1) shapeR := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
    obtain ⟨C, t, ht, hC⟩ := ((contDiffAt_shapeR hx0).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  obtain ⟨L, hL⟩ := hl.exists_lipschitzOnWith_of_compact (isCompact_sphere _ _)
  refine ⟨max 1 (2 * (L : ℝ)), le_max_left _ _, fun x y hx => ?_⟩
  by_cases hy : y = 0
  · rw [hy, shapeR_zero K, sub_zero, sub_zero, abs_of_nonneg (shapeR_nonneg _), mul_div_cancel_right₀ _ hx.ne']
    exact (shapeR_le_one x).trans (le_max_left _ _)
  have hy' := norm_pos_iff.mpr hy
  have hunit (z : Arch K) (hz : 0 < ‖z‖) : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : Arch K) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul_of_nonneg (inv_pos.mpr hz).le,
      inv_mul_cancel₀ hz.ne']
  have h := hL.dist_le_mul _ (hunit x hx) _ (hunit y hy')
  rw [Real.dist_eq, shapeR_smul (inv_pos.mpr hx), shapeR_smul (inv_pos.mpr hy'), dist_eq_norm_sub] at h
  rw [le_div_iff₀ hx]
  calc |shapeR x - shapeR y| * ‖x‖
      ≤ (L : ℝ) * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ * ‖x‖ := mul_le_mul_of_nonneg_right h hx.le
    _ = (L : ℝ) * (‖x‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖) := by ring
    _ ≤ (L : ℝ) * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left (unit_directions_distR hx hy') L.2
    _ = 2 * (L : ℝ) * ‖x - y‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- Squared norm product `∏ v, ‖x v‖ ^ 2`, equal to `(nrm z)^2` on `emb z`. -/
def shapeProductR (x : Arch K) : ℝ := ∏ v, ‖x v‖ ^ 2

omit [IsTotallyReal K] in
lemma shapeProductR_pos {x : Arch K} (hx : ∀ v, x v ≠ 0) : 0 < shapeProductR x :=
  Finset.prod_pos fun v _ => sq_pos_of_pos (norm_pos_iff.mpr (hx v))

lemma contDiff_shapeProductR (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    ContDiff ℝ ∞ (shapeProductR (K := K)) := by
  unfold shapeProductR
  exact contDiff_prod fun v _ => (contDiff_apply ℝ (fun _ : InfinitePlace K => ℂ) v).norm_sq ℝ

lemma shapeProductR_smul (r : ℝ) (x : Arch K) :
    shapeProductR (r • x) = r ^ (2 * deg K) * shapeProductR x := by
  simp only [shapeProductR, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, card_inf_eq_deg]

/-- Sign-twisted smooth kernel for analytic continuation of quadratic Hecke L-functions. -/
def shapeKernelR (e : InfinitePlace K → Bool) (s : ℂ) (x : Arch K) : ℂ :=
  ((Real.smoothTransition (2 * shapeEnergy x - 1) * shapeR x : ℝ) : ℂ) *
    sgnChar e x *
    Complex.exp (((Real.log (shapeProductR x)) : ℂ) * (-s / 2))

lemma shapeKernelR_zero (e : InfinitePlace K → Bool) (s : ℂ) :
    shapeKernelR e s (0 : Arch K) = 0 := by
  rw [shapeKernelR, shapeR_zero, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul]

omit [IsTotallyReal K] in
lemma differentiable_shapeKernelR (e : InfinitePlace K → Bool) (x : Arch K) :
    Differentiable ℂ (fun s => shapeKernelR e s x) := by
  unfold shapeKernelR
  exact (differentiable_const _).mul
    ((differentiable_const _).mul (differentiable_neg.div_const 2)).cexp

omit [IsTotallyReal K] in
private lemma shapeR_cutoff_one {x : Arch K} (hx : 1 ≤ ‖x‖) :
    Real.smoothTransition (2 * shapeEnergy x - 1) = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith only [pi_norm_sq_le_shapeEnergy x, one_le_pow₀ hx (n := 2)]

omit [IsTotallyReal K] in
lemma shapeKernelR_eq_of_one_le (e : InfinitePlace K → Bool) {x : Arch K} (hx : 1 ≤ ‖x‖) (s : ℂ) :
    shapeKernelR e s x =
      (shapeR x : ℂ) * sgnChar e x * Complex.exp (((Real.log (shapeProductR x)) : ℂ) * (-s / 2)) := by
  rw [shapeKernelR, shapeR_cutoff_one hx, one_mul]

private lemma shapeR_emb_one_le {z : 𝓞 K} (hz : z ≠ 0) : 1 ≤ ‖emb z‖ := by
  have hn : 1 ≤ (nrm z : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt nrm_eq_zero.mp hz)
  by_contra! h
  have hlt : (∏ v, ‖emb z v‖) < ∏ _v : InfinitePlace K, (1 : ℝ) :=
    Finset.prod_lt_prod_of_nonempty₀
      (fun i _ => norm_pos_iff.mpr (emb_ne_zero hz i))
      (fun i _ => (norm_le_pi_norm (emb z) i).trans_lt h) Finset.univ_nonempty
  rw [prod_norm_emb_real, Finset.prod_const_one] at hlt
  exact hn.not_gt hlt

lemma shapeKernelR_emb (e : InfinitePlace K → Bool) (s : ℂ) {z : 𝓞 K} (hz : z ≠ 0) :
    shapeKernelR e s (emb z) = (shapeR (emb z) : ℂ) * sgnChar e (emb z) * (nrm z : ℂ) ^ (-s) := by
  have hn : (nrm z : ℂ) ≠ 0 := by exact_mod_cast mt nrm_eq_zero.mp hz
  have hsp : shapeProductR (emb z) = (nrm z : ℝ) ^ 2 := by
    rw [shapeProductR, Finset.prod_pow, prod_norm_emb_real]
  have hex : (((2 : ℝ) * Real.log (nrm z : ℝ) : ℝ) : ℂ) * (-s / 2) =
      Complex.log (nrm z : ℂ) * (-s) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_log (by positivity),
      Complex.ofReal_natCast]
    ring
  rw [shapeKernelR_eq_of_one_le e (shapeR_emb_one_le hz), hsp, Real.log_pow, Nat.cast_ofNat,
    hex, Complex.cpow_def_of_ne_zero hn]

lemma shapeKernelR_scale (e : InfinitePlace K → Bool) (s : ℂ) (r : ℝ) (hr : 1 ≤ r)
    (x : Arch K) (hx : 1 < ‖x‖) :
    shapeKernelR e s (r • x) = (((r ^ deg K : ℝ) : ℂ) ^ (-s)) * shapeKernelR e s x := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hh : 1 ≤ ‖r • x‖ := by
    rw [norm_smul_of_nonneg hr0.le]
    exact one_le_mul_of_one_le_of_one_le hr hx.le
  rw [shapeKernelR_eq_of_one_le e hh, shapeKernelR_eq_of_one_le e hx.le, shapeR_smul hr0]
  by_cases h : ∀ v, x v ≠ 0
  · have hr' := pow_pos hr0 (deg K)
    have hr2 : r ^ (2 * deg K) = (r ^ deg K) ^ 2 := by rw [mul_comm, pow_mul]
    rw [sgnChar_scale e h hr0, shapeProductR_smul, hr2,
      Real.log_mul (sq_pos_of_pos hr').ne' (shapeProductR_pos h).ne',
      Real.log_pow, Nat.cast_ofNat, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_log hr'.le, add_mul, Complex.exp_add,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr'.ne')]
    have hex : (2 : ℂ) * Complex.log (r ^ deg K : ℝ) * (-s / 2) =
        Complex.log (r ^ deg K : ℝ) * (-s) := by ring
    rw [hex]
    ring
  push Not at h
  obtain ⟨_, hv⟩ := h
  simp [shapeR_of_zero hv]

omit [IsTotallyReal K] in
private lemma contDiffAt_sgnChar (e : InfinitePlace K → Bool) {x : Arch K}
    (hx : ∀ v, x v ≠ 0) : ContDiffAt ℝ ∞ (sgnChar e) x := by
  have heq : sgnChar e =ᶠ[𝓝 x] fun y =>
      ∏ v : InfinitePlace K, if e v then y v * (((Real.sqrt (‖y v‖ ^ 2))⁻¹ : ℝ) : ℂ) else 1 := by
    have hopen : ∀ᶠ y in 𝓝 x, ∀ v, y v ≠ 0 := by
      apply eventually_all.mpr
      intro v
      exact (continuous_apply v).continuousAt.eventually (isOpen_ne.mem_nhds (hx v))
    filter_upwards [hopen] with y hy
    simp only [sgnChar]
    refine Finset.prod_congr rfl fun v _ => ?_
    split_ifs
    · rw [Real.sqrt_sq (norm_nonneg (y v)), Complex.ofReal_inv, ← div_eq_mul_inv]
      have hne : ((‖y v‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hy v))
      exact (eq_div_iff hne).mpr (by rw [mul_comm]; exact dirE_unitPhase (y v))
    · rfl
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hprod : ∀ s : Finset (InfinitePlace K),
      ContDiffAt ℝ ∞ (fun y : Arch K =>
        ∏ v ∈ s, if e v then y v * (((Real.sqrt (‖y v‖ ^ 2))⁻¹ : ℝ) : ℂ) else 1) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiffAt_const
    | insert v s hv ih =>
      simp_rw [Finset.prod_insert hv]
      refine ContDiffAt.mul ?_ ih
      split_ifs
      · have hcoord : ContDiffAt ℝ ∞ (fun y : Arch K => y v) x :=
          (contDiff_apply ℝ (fun _ : InfinitePlace K => ℂ) v).contDiffAt
        have hnsq : ContDiffAt ℝ ∞ (fun y : Arch K => ‖y v‖ ^ 2) x :=
          hcoord.norm_sq ℝ
        have hpos : 0 < ‖x v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hx v))
        have hsqrt : ContDiffAt ℝ ∞ (fun y : Arch K => Real.sqrt (‖y v‖ ^ 2)) x :=
          (Real.contDiffAt_sqrt hpos.ne').comp x hnsq
        have hinv : ContDiffAt ℝ ∞ (fun y : Arch K => (Real.sqrt (‖y v‖ ^ 2))⁻¹) x :=
          hsqrt.inv (Real.sqrt_pos.mpr hpos).ne'
        have hden : ContDiffAt ℝ ∞ (fun y : Arch K => (((Real.sqrt (‖y v‖ ^ 2))⁻¹ : ℝ) : ℂ)) x :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp x hinv
        exact hcoord.mul hden
      · exact contDiffAt_const
  exact hprod Finset.univ

theorem contDiff_uncurry_shapeKernelR (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    (e : InfinitePlace K → Bool) :
    ContDiff ℝ ∞ (Function.uncurry (shapeKernelR (K := K) e)) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨s, x⟩
  by_cases hx : x = 0
  · subst x
    have hc : ContinuousAt (fun p : ℂ × Arch K => shapeEnergy p.2) (s, 0) :=
      ((contDiff_shapeEnergy K).continuous.comp continuous_snd).continuousAt
    have hlt : shapeEnergy (0 : Arch K) < 1 / 2 := by rw [shapeEnergy_zero]; norm_num
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (gt_mem_nhds hlt)] with p hp
    have hzero : Real.smoothTransition (2 * shapeEnergy p.2 - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith only [hp])
    rw [Function.uncurry_apply_pair, shapeKernelR, hzero, zero_mul, Complex.ofReal_zero,
      zero_mul, zero_mul]
  by_cases h : ∀ v, x v ≠ 0
  · have hc : ContDiffAt ℝ ∞ (fun p : ℂ × Arch K =>
        Real.smoothTransition (2 * shapeEnergy p.2 - 1) * shapeR p.2) (s, x) := by
      have he : ContDiffAt ℝ ∞ (fun p : ℂ × Arch K => 2 * shapeEnergy p.2 - 1) (s, x) :=
        (contDiffAt_const.mul ((contDiff_shapeEnergy K).contDiffAt.comp _ contDiffAt_snd)).sub
          contDiffAt_const
      exact (Real.smoothTransition.contDiffAt.comp _ he).mul
        ((contDiffAt_shapeR hx).comp (f := fun p : ℂ × Arch K => p.2) (s, x) contDiffAt_snd)
    have hsgn : ContDiffAt ℝ ∞ (fun p : ℂ × Arch K => sgnChar e p.2) (s, x) :=
      (contDiffAt_sgnChar e h).comp (f := fun p : ℂ × Arch K => p.2) (s, x) contDiffAt_snd
    have hl : ContDiffAt ℝ ∞ (fun p : ℂ × Arch K => Real.log (shapeProductR p.2)) (s, x) :=
      ((contDiff_shapeProductR K).contDiffAt.comp _ contDiffAt_snd).log (shapeProductR_pos h).ne'
    have hneg : ContDiffAt ℝ ∞ (fun p : ℂ × Arch K => -p.1 / 2) (s, x) :=
      contDiffAt_fst.neg.div_const 2
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ hc).mul hsgn).mul
      (((Complex.ofRealCLM.contDiff.contDiffAt.comp _ hl).mul hneg).cexp)
  push Not at h
  obtain ⟨_, hv⟩ := h
  have heq : (fun p : ℂ × Arch K => shapeR p.2) =ᶠ[𝓝 (s, x)] fun _ => 0 :=
    (shapeR_eventually_zero hx hv).comp_tendsto continuous_snd.continuousAt
  refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [heq] with p hp
  rw [Function.uncurry_apply_pair, shapeKernelR, hp, mul_zero, Complex.ofReal_zero,
    zero_mul, zero_mul]

lemma contDiff_shapeKernelR (e : InfinitePlace K → Bool) (s : ℂ) :
    ContDiff ℝ ∞ (shapeKernelR (K := K) e s) :=
  (contDiff_uncurry_shapeKernelR K e).comp (f := fun x : Arch K => (s, x))
    (contDiff_const.prodMk contDiff_id)

lemma shapeKernelR_deriv_bound (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    (e : InfinitePlace K → Bool) (k : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 0 < s.re → ‖s‖ ≤ R → ∀ x : Arch K,
      ‖iteratedFDeriv ℝ k (shapeKernelR e s) x‖ ≤ C * (1 + ‖x‖) ^ (-((deg K : ℝ) * s.re + k)) :=
  homogeneous_deriv_bound (contDiff_uncurry_shapeKernelR K e) (deg K) k (shapeKernelR_scale e) R

lemma shapeKernelR_deriv_compact (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    (e : InfinitePlace K → Bool) (S : Set ℂ) (hS : IsCompact S) (hpos : ∀ s ∈ S, 0 < s.re) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ s ∈ S, ∀ x : Arch K,
      ‖iteratedFDeriv ℝ (deg K) (shapeKernelR e s) x‖ ≤ C * (1 + ‖x‖) ^ (-(deg K : ℝ) - σ) :=
  compact_deriv_bound (deg_pos K) (shapeKernelR_deriv_bound K e (deg K)) S hS hpos

private lemma summable_shapeKernelR (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    (e : InfinitePlace K → Bool) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun z : 𝓞 K => shapeKernelR e s (emb z)) := by
  obtain ⟨C, _, hb⟩ := shapeKernelR_deriv_bound K e 0 ‖s‖
  have hd : 0 < (deg K : ℝ) := by exact_mod_cast deg_pos K
  have hr : -((deg K : ℝ) * s.re) < -(deg K : ℝ) := by nlinarith
  refine Summable.of_norm_bounded ((summable_one_add_norm_emb_rpow K hr).mul_left C) fun z => ?_
  simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] using
    hb s (zero_lt_one.trans hs) le_rfl (emb z)

section PID

variable [IsPrincipalIdealRing (𝓞 K)]

private def unitOrbitEquivR {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    (𝓞 K)ˣ ≃ {z : 𝓞 K // spanI z = I} :=
  Equiv.ofBijective (fun u => ⟨gen I * (u : 𝓞 K),
    spanI_eq_iff_exists_unit.mpr ⟨u, rfl⟩⟩) (by
      constructor
      · intro u v h
        exact Units.ext (mul_left_cancel₀ (gen_ne_zero hI) (congrArg Subtype.val h))
      · intro z
        obtain ⟨u, hu⟩ := spanI_eq_iff_exists_unit.mp z.property
        exact ⟨u, Subtype.ext hu.symm⟩)

omit [IsTotallyReal K] [IsPrincipalIdealRing (𝓞 K)] in
private lemma tsum_ideal_normR (ξ : Ideal (𝓞 K) →*₀ ℂ) (s : ℂ) (n : ℕ) :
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
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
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

/-- Analytic continuation to `Re s > 0` for any sign-twisted ideal character `ξ(spanI z) = χ(z) * sgnChar e (emb z)`
with nontrivial finite part `χ ≠ 1`. -/
theorem analytic_ideal_character_real {d : 𝓞 K} (hd : d ≠ 0) {χ : QChar d} (hχ : χ ≠ 1)
    (e : InfinitePlace K → Bool) {ξ : Ideal (𝓞 K) →*₀ ℂ}
    (hχξ : ∀ z : 𝓞 K, z ≠ 0 → ξ (spanI z) = qCharEval χ z * sgnChar e (emb z)) :
    ∃ Lext : ℂ → ℂ, DifferentiableOn ℂ Lext {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → Lext s = LSeries (qDirCoeff ξ) s := by
  obtain ⟨Lext, hdiff, he⟩ := analytic_lattice_sum hd hχ (shapeKernelR e)
    (differentiable_shapeKernelR e) (contDiff_shapeKernelR e) (shapeKernelR_deriv_compact K e)
    (summable_shapeKernelR K e)
  refine ⟨Lext, hdiff, fun s hs => (he s hs).trans ?_⟩
  have hsum := summable_shapeKernelR K e s hs
  have hf : Summable (fun z : 𝓞 K => qCharEval χ z * shapeKernelR e s (emb z)) := by
    refine Summable.of_norm_bounded hsum.norm fun z => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_qCharEval_le_one hd χ z)
  have h₁ := hf.hasSum.tsum_fiberwise spanI
  have hgen : ∀ I : Ideal (𝓞 K),
      (∑' z : {z : 𝓞 K // spanI z = I}, qCharEval χ z.val * shapeKernelR e s (emb z.val)) =
      ξ I * (Ideal.absNorm I : ℂ) ^ (-s) := by
    intro I
    by_cases hI : I = 0
    · subst I
      rw [map_zero, zero_mul]
      refine (tsum_congr (g := fun _ => (0 : ℂ)) fun z => ?_).trans tsum_zero
      rw [spanI_eq_zero.mp z.property, emb_zero, shapeKernelR_zero, mul_zero]
    rw [← (unitOrbitEquivR hI).tsum_eq]
    have hterm (u : (𝓞 K)ˣ) : qCharEval χ (gen I * (u : 𝓞 K)) *
        shapeKernelR e s (emb (gen I * (u : 𝓞 K))) =
        ξ I * ((shapeR (emb (u : 𝓞 K) * emb (gen I)) : ℂ) * (Ideal.absNorm I : ℂ) ^ (-s)) := by
      have hz := mul_ne_zero (gen_ne_zero hI) u.ne_zero
      have hspan : spanI (gen I * (u : 𝓞 K)) = I := spanI_eq_iff_exists_unit.mpr ⟨u, rfl⟩
      rw [shapeKernelR_emb e s hz, ← absNorm_spanI, hspan, emb_mul, mul_comm (emb (gen I))]
      have hξval : qCharEval χ (gen I * (u : 𝓞 K)) * sgnChar e (emb (u : 𝓞 K) * emb (gen I)) = ξ I := by
        rw [mul_comm (emb (u : 𝓞 K)), ← emb_mul, ← hχξ _ hz, hspan]
      rw [← hξval]
      ring
    change ∑' u : (𝓞 K)ˣ, qCharEval χ (gen I * (u : 𝓞 K)) *
      shapeKernelR e s (emb (gen I * (u : 𝓞 K))) = _
    simp_rw [hterm]
    rw [tsum_mul_left, tsum_mul_right, ← Complex.ofReal_tsum, (shapeR_hasSum (gen_ne_zero hI)).tsum_eq,
      Complex.ofReal_one, one_mul]
  change HasSum (fun I : Ideal (𝓞 K) => ∑' z : {z : 𝓞 K // spanI z = I},
    qCharEval χ z.val * shapeKernelR e s (emb z.val)) _ at h₁
  simp_rw [hgen] at h₁
  have h₂ := h₁.tsum_fiberwise Ideal.absNorm
  change HasSum (fun n : ℕ => ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
    ξ I.val * (Ideal.absNorm I.val : ℂ) ^ (-s)) _ at h₂
  simp_rw [tsum_ideal_normR ξ s] at h₂
  exact h₂.tsum_eq.symm

end PID
end Shanks7
end
