import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Shape
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.LatticePlan
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.WeightRegular

/- 根据 gfhdhytghd 的 Shape.lean（提交 6e2fb3b1，Apache-2.0）改写。
   单位的乘积公式使用各无穷位的实际重数，适用于任意数域。 -/

open NumberField Filter Topology
open CMGold hiding shape_le_one shape_hasSum_arch shape_hasSum shape_finite_arch shape_finite
  contDiffAt_shape shape_lipschitz
open scoped ContDiff Classical

noncomputable section
namespace MaynardMixedShape

variable {K : Type} [Field K] [NumberField K]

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

private theorem shape_eq (x : Arch K) : shape x = shapeBump (shapeOpening K) x / shapeDen x := rfl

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

private theorem unit_small_place (u : (𝓞 K)ˣ) :
    ∃ v, ‖emb (u : 𝓞 K) v‖ ≤ 1 := by
  have hnorm : nrm (u : 𝓞 K) = 1 := by
    rw [← absNorm_spanI, spanI, Ideal.span_singleton_eq_top.mpr u.isUnit, Ideal.absNorm_top]
  by_contra! h
  have hlt : (∏ _v : InfinitePlace K, (1 : ℝ)) < ∏ v, ‖emb (u : 𝓞 K) v‖ ^ v.mult :=
    Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => zero_lt_one)
      (fun v _ => one_lt_pow₀ (h v) InfinitePlace.mult_ne_zero) Finset.univ_nonempty
  simp only [Finset.prod_const_one, prod_norm_emb, hnorm, Nat.cast_one, lt_self_iff_false] at hlt

/-- 在各分量均非零的点附近，只有有限个单位平移与支集相交。 -/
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
  simp only [shape_eq, shapeDen_unit_mul]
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
    exact hu (by rw [shape_eq, hS.self_of_nhds u h, zero_div])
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

/-- 按第一个向量的长度归一化后，角向截断函数具有统一的 Lipschitz 界。 -/
theorem shape_lipschitz (K : Type) [Field K] [NumberField K] :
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

end MaynardMixedShape
end

/- 据 gfhdhytghd 的 WeightRegular、WeightSupport 和 LatticeShift（提交 6e2fb3b1，Apache-2.0）改写。
   各无限位按实、复重数计入范数乘积，单位轨道上的权函数估计适用于任意数域。 -/
open NumberField Finset
open scoped Classical

namespace MaynardMixedGrid

open CMGold

variable {K : Type} [Field K] [NumberField K] {ψ : Arch K → ℂ} {L : ℝ}

theorem norm_smWeight_le_one (hψ : GoodMode ψ L) (N : ℕ) (x : 𝓞 K) :
    ‖smWeight ψ N x‖ ≤ 1 :=
  (norm_smWeight_le_shape hψ N x).trans (MaynardMixedShape.shape_le_one _)

private theorem weight_mul_diff {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a * b - c * d‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a * d) _).trans ?_
  rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, add_comm]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hd)
    (mul_le_of_le_one_left (norm_nonneg _) ha)

private theorem smWeight_regular_diff (hψ : GoodMode ψ L) {N : ℕ} (hN : 1 ≤ N)
    {x y : 𝓞 K} {r : ℝ} (hr : 0 < r) (hx : ∀ v, r ≤ ‖emb x v‖) (hy : ∀ v, r ≤ ‖emb y v‖) :
    ‖smWeight ψ N x - smWeight ψ N y‖ ≤
      |shape (emb x) - shape (emb y)| + ((deg K : ℝ) + L) * ‖emb (x-y)‖ / r := by
  have hn {z : 𝓞 K} (hz : ∀ v, r ≤ ‖emb z v‖) : z ≠ 0 := by
    rintro rfl
    have h := hr.trans_le (hz (Classical.arbitrary _))
    simp at h
  have ht : |tri N (nrm x) - tri N (nrm y)| ≤ (deg K : ℝ) * ‖emb (x-y)‖ / r :=
    (abs_tri_sub_le_log hN (mt nrm_eq_zero.mp (hn hx)) (mt nrm_eq_zero.mp (hn hy))).trans
      (log_nrm_sub_of_norm_emb hr hx hy)
  have hm := hψ.lip (emb x) (emb y) r hr hx hy
  rw [← emb_sub] at hm
  have htx : ‖(tri N (nrm x) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg (tri_nonneg _ _)]
    exact tri_le_one _ _
  have hs (z : 𝓞 K) : ‖(shape (emb z) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg (shape_nonneg _)]
    exact MaynardMixedShape.shape_le_one _
  have hxw : ‖(tri N (nrm x) : ℂ) * (shape (emb x) : ℂ)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) htx).trans (hs x)
  unfold smWeight
  refine (weight_mul_diff hxw (hψ.norm _ (emb_ne_zero (hn hy))).le).trans ?_
  refine (add_le_add (weight_mul_diff htx (hs y)) hm).trans ?_
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  rw [add_mul, add_div]
  linarith only [ht]

theorem smWeight_lipschitz (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      ∀ N : ℕ, 1 ≤ N → ∀ x y : 𝓞 K, x ≠ 0 →
        ‖smWeight ψ N x - smWeight ψ N y‖ ≤ C * L * ‖emb (x-y)‖ / ‖emb x‖ := by
  obtain ⟨A, hA, hshape⟩ := MaynardMixedShape.shape_lipschitz K
  obtain ⟨B, hB, hsupp⟩ := shape_support K
  let C := A + 4 * B * ((deg K : ℝ) + 1)
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hA0 := zero_le_one.trans hA
  have hd : 0 ≤ (deg K : ℝ) := Nat.cast_nonneg _
  have hBD := mul_nonneg hB0.le hd
  have hAC : A ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, hA.trans hAC, fun {ψ L} hψ N hN x y hx => ?_⟩
  have hCL : C ≤ C * L := le_mul_of_one_le_right (hA0.trans hAC) hψ.one_le
  have hX : 0 < ‖emb x‖ := (norm_pos_iff.mpr (emb_ne_zero hx (Classical.arbitrary _))).trans_le
    (norm_le_pi_norm _ _)
  have hshape' := hshape (emb x) (emb y) hX
  rw [← emb_sub] at hshape'
  by_cases hs : shape (emb x) = 0
  · rw [hs, zero_sub, abs_neg, abs_of_nonneg (shape_nonneg _)] at hshape'
    have hz : smWeight ψ N x = 0 := by
      rw [smWeight, hs, Complex.ofReal_zero, mul_zero, zero_mul]
    rw [hz, zero_sub, norm_neg]
    exact (norm_smWeight_le_shape hψ N y).trans (hshape'.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hAC.trans hCL) (norm_nonneg _)) hX.le))
  let r := ‖emb x‖ / (2 * B)
  have hr : 0 < r := by dsimp [r]; positivity
  by_cases hsmall : ‖emb (x-y)‖ ≤ r
  · have hx2 (v : InfinitePlace K) : 2 * r ≤ ‖emb x v‖ := by
      calc 2 * r = ‖emb x‖ / B := by dsimp [r]; field_simp
        _ ≤ ‖emb x v‖ := (div_le_iff₀ hB0).mpr (by rw [mul_comm]; exact hsupp _ hs v)
    have hxl (v : InfinitePlace K) : r ≤ ‖emb x v‖ := by linarith only [hx2 v, hr]
    have hyl (v : InfinitePlace K) : r ≤ ‖emb y v‖ := by
      have hv : ‖emb x v‖ - ‖emb y v‖ ≤ ‖emb (x-y)‖ := by
        rw [emb_sub]
        exact (norm_sub_norm_le _ _).trans (norm_le_pi_norm (emb x - emb y) v)
      linarith only [hv, hx2 v, hsmall]
    have hcoeff : A + ((deg K : ℝ) + L) * (2 * B) ≤ C * L := by
      have h1 := mul_le_mul_of_nonneg_left hψ.one_le hA0
      have h2 := mul_le_mul_of_nonneg_left hψ.one_le hBD
      have h3 := mul_le_mul_of_nonneg_left hψ.one_le hB0.le
      dsimp only [C]
      linarith only [h1, h2, h3, hBD, hB0]
    refine (smWeight_regular_diff hψ hN hr hxl hyl).trans ((add_le_add hshape' le_rfl).trans ?_)
    calc A * ‖emb (x-y)‖ / ‖emb x‖ + ((deg K : ℝ) + L) * ‖emb (x-y)‖ / r
        = (A + ((deg K : ℝ) + L) * (2 * B)) * ‖emb (x-y)‖ / ‖emb x‖ := by
          dsimp [r]; rw [div_div_eq_mul_div]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)) hX.le
  · have hbig : ‖emb x‖ ≤ ‖emb (x-y)‖ * (2 * B) :=
      (div_le_iff₀ (by positivity : 0 < 2 * B)).mp (le_of_not_ge hsmall)
    have hcoeff : 4 * B ≤ C * L := by
      refine le_trans ?_ hCL
      dsimp only [C]; linarith only [hBD, hA0]
    have htwo : ‖smWeight ψ N x - smWeight ψ N y‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      linarith only [norm_smWeight_le_one hψ N x, norm_smWeight_le_one hψ N y]
    refine htwo.trans ((le_div_iff₀ hX).mpr ?_)
    exact (show 2 * ‖emb x‖ ≤ 4 * B * ‖emb (x-y)‖ by linarith only [hbig]).trans
      (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))

theorem smWeight_support (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a t y : 𝓞 K} {r H : ℝ}, 0 < r → 1 ≤ H →
      (∀ v, r ≤ ‖emb a v‖ ∧ ‖emb a v‖ ≤ H*r) → ht t ≤ H*r →
      ∀ {ψ : Arch K → ℂ} {N : ℕ}, 1 ≤ N →
      smWeight ψ (nrm a * N) (a*y + t) ≠ 0 →
      ht y ≤ C * H * (N:ℝ)^(1/(deg K:ℝ)) := by
  obtain ⟨D,hD,hs⟩ := shape_support K
  have hg := one_le_geoConst K
  have hg0 := geoConst_pos K
  have hD0 := zero_lt_one.trans_le hD
  refine ⟨geoConst K ^ 2 * (geoConst K * D + 1),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hg) (le_add_of_nonneg_left (by positivity)), ?_⟩
  intro a t y r H hr hH ha ht0 ψ N hN hw
  let R := (N:ℝ)^(1/(deg K:ℝ))
  have hR : 1 ≤ R := Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
  have hRpow : R ^ deg K = (N:ℝ) := by
    unfold R
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (deg_pos K).ne']
  have hH0 := zero_lt_one.trans_le hH
  have han : 0 < nrm a := Nat.cast_pos.mp
    ((pow_pos hr (deg K)).trans_le (nrm_lower_of_le_emb hr.le (fun v => (ha v).1)))
  let x := a*y + t
  have hx : shape (emb x) ≠ 0 := by
    intro h
    exact hw (by rw [smWeight, show a*y+t = x from rfl, h]; simp)
  have hn : nrm x ≤ nrm a * N := by
    by_contra! h
    exact hw (by rw [smWeight, show a*y+t = x from rfl, tri_of_lt (Nat.mul_pos han hN) h]; simp)
  have he : ‖emb x‖ ≤ D * (H*r*R) := by
    rw [mul_comm D, ← div_le_iff₀ hD0]
    apply le_of_pow_le_pow_left₀ (deg_pos K).ne' (by positivity)
    calc
      _ ≤ (nrm x:ℝ) := nrm_lower_of_le_emb (by positivity) fun v =>
        (div_le_iff₀ hD0).mpr (by rw [mul_comm]; exact hs _ hx v)
      _ ≤ (nrm a:ℝ) * N := by exact_mod_cast hn
      _ ≤ (H*r)^deg K * N := mul_le_mul_of_nonneg_right
        (nrm_upper_of_emb_le (by positivity) (fun v => (ha v).2)) (Nat.cast_nonneg _)
      _ = _ := by rw [mul_pow (H*r), hRpow]
  have hxy : ht (a*y) ≤ ht x + ht t := by
    simpa only [x,add_sub_cancel_right] using ht_sub_le x t
  apply le_of_mul_le_mul_left _ hr
  calc
    _ ≤ geoConst K^2 * ht (a*y) := ht_mul_inverse hr.le (fun v => (ha v).1)
    _ ≤ geoConst K^2 * (ht x + ht t) := mul_le_mul_of_nonneg_left hxy (sq_nonneg _)
    _ ≤ geoConst K^2 * (geoConst K * (D * (H*r*R)) + H*r*R) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg _)
      · exact (ht_le_norm_emb x).trans (mul_le_mul_of_nonneg_left he hg0.le)
      · exact ht0.trans (le_mul_of_one_le_right (by positivity) hR)
    _ = _ := by unfold R; ring

private lemma count_cube (K : Type) [Field K] [NumberField K] {R : ℝ} (hR : 1 ≤ R) :
    ((cube K ⌈R⌉₊).card : ℝ) ≤ (5 * R) ^ deg K := by
  rw [card_cube]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.ceil_lt_add_one (show 0 ≤ R by linarith)])
    (deg K)

private lemma shift_large (K : Type) [Field K] [NumberField K] :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
      ∀ {a t y : 𝓞 K} {r H S : ℝ}, 0 < r → 1 ≤ H → 1 ≤ S →
        (∀ v, r ≤ ‖emb a v‖) → ht t ≤ H*r → S ≤ ht y →
      ∀ M : ℕ, 1 ≤ M →
        ‖smWeight ψ M (a*y+t) - smWeight ψ M (a*y)‖ ≤ A * L * H / S := by
  obtain ⟨B,hB,hb⟩ := smWeight_lipschitz K
  have hg := one_le_geoConst K
  have hg0 := geoConst_pos K
  refine ⟨B * geoConst K ^ 4, one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hg), ?_⟩
  intro ψ L hψ a t y r H S hr hH hS ha ht0 hy M hM
  have hB0 := zero_lt_one.trans_le hB
  have hL0 := zero_lt_one.trans_le hψ.one_le
  have hH0 := zero_lt_one.trans_le hH
  have hS0 := zero_lt_one.trans_le hS
  have hlow : r*S ≤ (geoConst K)^3 * ‖emb (a*y)‖ := by
    calc
      r*S ≤ r*ht y := mul_le_mul_of_nonneg_left hy hr.le
      _ ≤ _ := ht_mul_inverse hr.le ha
      _ ≤ (geoConst K)^2 * (geoConst K * ‖emb (a*y)‖) :=
        mul_le_mul_of_nonneg_left (ht_le_norm_emb _) (sq_nonneg _)
      _ = _ := by ring
  have hpos : 0 < ‖emb (a*y)‖ := pos_of_mul_pos_right
    ((mul_pos hr hS0).trans_le hlow) (by positivity)
  have hxy : a*y ≠ 0 := by intro he; rw [he, emb_zero, norm_zero] at hpos; exact lt_irrefl _ hpos
  rw [norm_sub_rev]
  refine (hb hψ M hM (a*y) (a*y+t) hxy).trans ?_
  rw [show a*y - (a*y+t) = -t by ring, div_le_div_iff₀ hpos hS0]
  have hu : ‖emb (-t)‖ ≤ geoConst K * (H*r) := by
    refine (norm_emb_le _).trans ?_
    rw [ht_neg]
    exact mul_le_mul_of_nonneg_left ht0 hg0.le
  calc
    _ ≤ B * L * (geoConst K * (H*r)) * S := by gcongr
    _ = B * L * geoConst K * H * (r*S) := by ring
    _ ≤ B * L * geoConst K * H * ((geoConst K)^3 * ‖emb (a*y)‖) := by gcongr
    _ = _ := by ring

private lemma grid_sum_bound (K : Type) [Field K] [NumberField K]
    (f : 𝓞 K → ℝ) {S B C H : ℝ} (hS : 1 ≤ S) (hB : 0 ≤ B) (hC : 1 ≤ C) (hH : 1 ≤ H)
    (hSupp : ∀ y, f y ≠ 0 → ht y ≤ C * H * S^2)
    (hTiny : ∀ y, f y ≤ 2)
    (hBig : ∀ y, S ≤ ht y → f y ≤ B) :
    (∑ᶠ y, f y) ≤ 2 * (5*S) ^ deg K + (5 * (C*H*S^2)) ^ deg K * B := by
  let R := C*H*S^2
  let s := cube K ⌈S⌉₊
  let t := cube K ⌈R⌉₊
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC hH) (one_le_pow₀ hS)
  have hs : Function.support f ⊆ (t : Set (𝓞 K)) := by
    intro y hy
    exact mem_cube.mpr ((hSupp y hy).trans (Nat.le_ceil R))
  rw [finsum_eq_sum_of_support_subset _ hs]
  have hh (y : 𝓞 K) : f y ≤ (if y ∈ s then (2:ℝ) else 0) + B := by
    split_ifs with hy
    · exact (hTiny y).trans (le_add_of_nonneg_right hB)
    · rw [zero_add]
      exact hBig y (le_of_not_ge (fun hl => hy (mem_cube.mpr (hl.trans (Nat.le_ceil S)))))
  refine (sum_le_sum (fun y _ => hh y)).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  apply add_le_add
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (count_cube K hS)) (by norm_num)
    exact Nat.cast_le.mpr (card_le_card (fun _ h => (mem_filter.mp h).2))
  · exact mul_le_mul_of_nonneg_right (count_cube K hR) hB

private lemma grid_arith {n : ℕ} (hn : 1 ≤ n)
    {S A C L H : ℝ} (hS : 1 ≤ S) (hL : 1 ≤ L) (hH : 1 ≤ H) :
    2 * (5*S) ^ n + (5 * (C*H*S^2)) ^ n * (A*L*H/S) ≤
    (2 * 5^n + (5*C)^n * A) * L * H^(n+1) * (S^(2*n) / S) := by
  have hs := zero_lt_one.trans_le hS
  have hh : 1 ≤ L * H^(n+1) :=
    one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hH)
  have hi : S ^ n * S ≤ S ^ (2*n) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hS (by omega)
  rw [add_mul, add_mul, add_mul]
  apply add_le_add
  · calc
      _ = (2 * 5^n) * S^n := by rw [mul_pow]; ring
      _ ≤ (2 * 5^n) * (S^(2*n) / S) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hs).mpr hi) (by positivity)
      _ ≤ (2 * 5^n) * (S^(2*n) / S) * (L * H^(n+1)) :=
        le_mul_of_one_le_right (by positivity) hh
      _ = _ := by ring
  · exact le_of_eq (by simp only [mul_pow, pow_mul, pow_succ]; ring)

theorem grid_bound_explicit (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, ∃ k : ℕ, 1 ≤ C ∧ 1 ≤ k ∧ GridBound K (1 / ((2 * deg K : ℕ) : ℝ)) C k := by
  obtain ⟨A,hA,hlarge⟩ := shift_large K
  obtain ⟨C,hC,hsupp⟩ := smWeight_support K
  have hn := deg_pos K
  have hn' : 0 < (deg K : ℝ) := Nat.cast_pos.mpr hn
  let δ : ℝ := 1 / ((2 * deg K : ℕ) : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hA0 := zero_lt_one.trans_le hA
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨2 * 5 ^ deg K + (5*C)^deg K * A, deg K + 1, ?_, by omega, ?_⟩
  · exact (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 2)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5))).trans (le_add_of_nonneg_right (by positivity))
  intro ψ L hψ a t r H hr hH ha ht0 N hN
  have hL0 := zero_lt_one.trans_le hψ.one_le
  have hH0 := zero_lt_one.trans_le hH
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 := zero_lt_one.trans_le hN'
  have han : 0 < nrm a := Nat.cast_pos.mp
    ((pow_pos hr (deg K)).trans_le (nrm_lower_of_le_emb hr.le (fun v => (ha v).1)))
  let S := (N:ℝ)^δ
  have hS : 1 ≤ S := Real.one_le_rpow hN' hδ.le
  have hS0 := zero_lt_one.trans_le hS
  have hs2 : S^2 = (N:ℝ)^(1/(deg K:ℝ)) := by
    unfold S δ
    rw [← Real.rpow_mul_natCast hN0.le]
    congr 1
    push_cast
    field_simp
  have hsN : S^(2*deg K) = (N:ℝ) := by
    rw [pow_mul, hs2, one_div, Real.rpow_inv_natCast_pow hN0.le hn.ne']
  let f := fun y : 𝓞 K => ‖smWeight ψ (nrm a*N) (a*y+t) - smWeight ψ (nrm a*N) (a*y)‖
  have hsupp' (y : 𝓞 K) (hy : f y ≠ 0) : ht y ≤ C * H * S^2 := by
    rw [hs2]
    by_cases h : smWeight ψ (nrm a*N) (a*y+t) = 0
    · apply hsupp (t := 0) (ψ := ψ) hr hH ha (by rw [ht_zero]; positivity) hN
      rw [add_zero]
      exact fun h' => hy (by simp [f,h,h'])
    exact hsupp hr hH ha ht0 hN h
  have htiny (y : 𝓞 K) : f y ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    linarith only [norm_smWeight_le_one hψ (nrm a*N) (a*y+t),
      norm_smWeight_le_one hψ (nrm a*N) (a*y)]
  have hbig (y : 𝓞 K) (hy : S ≤ ht y) : f y ≤ A*L*H/S :=
    hlarge hψ hr hH hS (fun v => (ha v).1) ht0 hy _ (Nat.mul_pos han hN)
  refine (grid_sum_bound K f hS (by positivity : 0 ≤ A*L*H/S) hC hH hsupp' htiny hbig).trans ?_
  have har := grid_arith (A := A) (C := C) hn hS hψ.one_le hH
  rw [hsN] at har
  rw [Real.rpow_sub hN0, Real.rpow_one]
  exact har

theorem grid_bound_with_k (K : Type) [Field K] [NumberField K] :
    ∃ δ C : ℝ, ∃ k : ℕ, 0 < δ ∧ δ ≤ 1/2 ∧ 1 ≤ C ∧ 1 ≤ k ∧ GridBound K δ C k := by
  obtain ⟨C,k,hC,hk,hg⟩ := grid_bound_explicit K
  have hn := deg_pos K
  refine ⟨_,C,k,?_,?_,hC,hk,hg⟩
  · positivity
  · exact one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 2 ≤ 2 * deg K by omega))

theorem grid_bound (K : Type) [Field K] [NumberField K] :
    ∃ δ C : ℝ, ∃ k : ℕ, 0 < δ ∧ δ ≤ 1/2 ∧ 1 ≤ C ∧ GridBound K δ C k := by
  obtain ⟨δ,C,k,hδ,hδ',hC,_,hg⟩ := grid_bound_with_k K
  exact ⟨δ,C,k,hδ,hδ',hC,hg⟩

end MaynardMixedGrid
