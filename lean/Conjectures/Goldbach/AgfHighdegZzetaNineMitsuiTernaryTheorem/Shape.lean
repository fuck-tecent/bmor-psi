import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.ShapeBump
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Units

open NumberField Filter Topology
open scoped ContDiff Classical

noncomputable section
namespace CMGoldNine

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

end CMGoldNine
end
