import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open Filter
open scoped BigOperators Topology

namespace Goldbach.IsolatedLoggap


theorem sum_relative_anchor_error {ι : Type*} (S : Finset ι) (W L : ι → ℝ)
    {e : ℝ} (h : ∀ H ∈ S, |W H - L H| ≤ e * L H) :
    |(∑ H ∈ S, W H) - (∑ H ∈ S, L H)| ≤ e * (∑ H ∈ S, L H) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)



theorem normalized_anchor_degree {ι : Type*} (Q : Finset ι) (w T : ι → ℝ)
    {Y e d C : ℝ} (hY : 0 < Y) (he : 0 ≤ e) (he' : e ≤ 1 / 2)
    (hw : ∀ q ∈ Q, 0 ≤ w q) (hT : ∀ q ∈ Q, |T q - Y| ≤ e * Y)
    (hraw : |(∑ q ∈ Q, w q / Y) - C| ≤ d) :
    |(∑ q ∈ Q, w q / T q) - C| ≤ 2 * (d + e * C) := by
  let D := ∑ q ∈ Q, w q / T q
  let R := ∑ q ∈ Q, w q / Y
  have hmass (q : ι) (hq : q ∈ Q) :
      Y * (1 - e) ≤ T q ∧ T q ≤ Y * (1 + e) := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hT q hq)
    constructor <;> nlinarith only [hl, hu]
  have hTpos (q : ι) (hq : q ∈ Q) : 0 < T q :=
    (mul_pos hY (by linarith)).trans_le (hmass q hq).1
  have hl : (1 - e) * D ≤ R := by
    dsimp only [D, R]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => (le_div_iff₀ hY).mpr ?_
    calc
      (1 - e) * (w q / T q) * Y = (w q / T q) * (Y * (1 - e)) := by ring
      _ ≤ (w q / T q) * T q :=
        mul_le_mul_of_nonneg_left (hmass q hq).1 (div_nonneg (hw q hq) (hTpos q hq).le)
      _ = w q := div_mul_cancel₀ _ (hTpos q hq).ne'
  have hu : R ≤ (1 + e) * D := by
    dsimp only [D, R]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => (div_le_iff₀ hY).mpr ?_
    calc
      w q = (w q / T q) * T q := (div_mul_cancel₀ _ (hTpos q hq).ne').symm
      _ ≤ (w q / T q) * (Y * (1 + e)) :=
        mul_le_mul_of_nonneg_left (hmass q hq).2 (div_nonneg (hw q hq) (hTpos q hq).le)
      _ = (1 + e) * (w q / T q) * Y := by ring
  have hRD : |R - D| ≤ e * D := abs_le.mpr ⟨by linarith [hl], by linarith [hu]⟩
  have hd : 0 ≤ d := (abs_nonneg _).trans hraw
  have hDC : |D - C| ≤ d + e * D := by
    calc
      |D - C| = |(D - R) + (R - C)| := by ring_nf
      _ ≤ |D - R| + |R - C| := abs_add_le _ _
      _ ≤ d + e * D := by rw [abs_sub_comm D R]; linarith
  have hD : D ≤ C + |D - C| := by linarith [le_abs_self (D - C)]
  have hDC0 := abs_nonneg (D - C)
  have hprod := mul_le_mul_of_nonneg_left hD he
  have hhalf := mul_le_mul_of_nonneg_right he' hDC0
  linarith



theorem eventually_covering_tolerance {δ ε k A : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hk : 0 < k) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ≤ y →
      A / (Real.log x) ^ (δ * (1 + ε)) ≤ k / (Real.log x) ^ δ ∧
      1 / ((Real.log y) ^ δ * Real.log (Real.log y)) ≤ k / (Real.log x) ^ δ := by
  have hpow := (tendsto_rpow_atTop (mul_pos hδ hε)).comp Real.tendsto_log_atTop
  have hloglog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (0 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop 0,
    hpow.eventually_ge_atTop (A / k), hloglog.eventually_ge_atTop (1 / k)] with x hx hlogx hp hll
  intro y hxy
  have hlogxy : Real.log x ≤ Real.log y := Real.log_le_log hx hxy
  have hlogy : 0 < Real.log y := hlogx.trans_le hlogxy
  have hloglogxy : Real.log (Real.log x) ≤ Real.log (Real.log y) :=
    Real.log_le_log hlogx hlogxy
  have hxpow : 0 < (Real.log x) ^ δ := Real.rpow_pos_of_pos hlogx _
  have hxp : 0 < (Real.log x) ^ (δ * ε) := Real.rpow_pos_of_pos hlogx _
  have hlly : 0 < Real.log (Real.log y) :=
    (div_pos zero_lt_one hk).trans_le (hll.trans hloglogxy)
  have hpowxy : (Real.log x) ^ δ ≤ (Real.log y) ^ δ :=
    Real.rpow_le_rpow hlogx.le hlogxy hδ.le
  constructor
  · change A / k ≤ (Real.log x) ^ (δ * ε) at hp
    have hA := (div_le_iff₀ hk).mp hp
    rw [show δ * (1 + ε) = δ + δ * ε by ring, Real.rpow_add hlogx]
    apply (div_le_div_iff₀ (mul_pos hxpow hxp) hxpow).mpr
    calc
      A * (Real.log x) ^ δ ≤ ((Real.log x) ^ (δ * ε) * k) * (Real.log x) ^ δ :=
        mul_le_mul_of_nonneg_right hA hxpow.le
      _ = k * ((Real.log x) ^ δ * (Real.log x) ^ (δ * ε)) := by ring
  · have hky : 1 ≤ Real.log (Real.log y) * k :=
      (div_le_iff₀ hk).mp (hll.trans hloglogxy)
    have hypow := Real.rpow_pos_of_pos hlogy δ
    apply (div_le_div_iff₀ (mul_pos hypow hlly) hxpow).mpr
    calc
      1 * (Real.log x) ^ δ ≤ 1 * (Real.log y) ^ δ := by simpa using hpowxy
      _ ≤ (Real.log (Real.log y) * k) * (Real.log y) ^ δ :=
        mul_le_mul_of_nonneg_right hky hypow.le
      _ = k * ((Real.log y) ^ δ * Real.log (Real.log y)) := by ring



theorem eventually_normalized_anchor_degree_tolerance {ι : Type*} {δ ε k A : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hk : 0 < k) :
    ∀ᶠ x : ℝ in atTop, ∀ (y : ℝ), x ≤ y →
      ∀ (Q : Finset ι) (w T : ι → ℝ) (Y e C : ℝ), 0 < Y → 0 ≤ e → C ≤ 100 →
      e ≤ A / (Real.log x) ^ (δ * (1 + ε)) →
      (∀ q ∈ Q, 0 ≤ w q) → (∀ q ∈ Q, |T q - Y| ≤ e * Y) →
      |(∑ q ∈ Q, w q / Y) - C| ≤ 2 * e * C →
      |(∑ q ∈ Q, w q / T q) - C| ≤ k / (Real.log x) ^ δ ∧
      1 / ((Real.log y) ^ δ * Real.log (Real.log y)) ≤ k / (Real.log x) ^ δ := by
  have hr : 0 < δ * (1 + ε) := mul_pos hδ (by linarith)
  have hpow := (tendsto_rpow_atTop hr).comp Real.tendsto_log_atTop
  filter_upwards [eventually_covering_tolerance (A := 600 * A) hδ hε hk,
    hpow.eventually_ge_atTop (2 * A), Real.tendsto_log_atTop.eventually_gt_atTop 0] with
    x hx hsize hlog
  intro y hxy Q w T Y e C hY he hC heRate hw hT hraw
  have hpowpos : 0 < (Real.log x) ^ (δ * (1 + ε)) := Real.rpow_pos_of_pos hlog _
  change 2 * A ≤ (Real.log x) ^ (δ * (1 + ε)) at hsize
  have heHalf : e ≤ 1 / 2 := heRate.trans ((div_le_iff₀ hpowpos).mpr (by linarith))
  refine ⟨?_,(hx y hxy).2⟩
  calc
    |(∑ q ∈ Q, w q / T q) - C| ≤ 2 * (2 * e * C + e * C) :=
      normalized_anchor_degree Q w T hY he heHalf hw hT hraw
    _ ≤ 600 * e := by nlinarith only [mul_le_mul_of_nonneg_left hC he]
    _ ≤ 600 * A / (Real.log x) ^ (δ * (1 + ε)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left heRate (by norm_num)
    _ ≤ k / (Real.log x) ^ δ := (hx y hxy).1

theorem relative_tolerance_of_scale_lower_bound {x H δ ε : ℝ}
    (hx : 0 < Real.log x) (hH : (Real.log x)^δ ≤ H) (hε : 0 ≤ 1+ε) :
    1/H^(1+ε) ≤ 1/(Real.log x)^(δ*(1+ε)) := by
  have hbase := Real.rpow_pos_of_pos hx δ
  rw [Real.rpow_mul hx.le]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hbase _)
    (Real.rpow_le_rpow hbase.le hH hε)



theorem sum_geometric_scale_budget (S : Finset ℕ) {H ξ u : ℝ}
    (hH : 0 < H) (hξ : 1 < ξ) (hu : 0 < u) :
    (∑ j ∈ S, 1/(H*ξ^j)^u) ≤ (1/H^u)/(1-1/ξ^u) := by
  let r := 1/ξ^u
  have hξ₀ : 0 < ξ := by linarith
  have hr₁ : r < 1 := by
    exact (div_lt_one (Real.rpow_pos_of_pos hξ₀ _)).mpr (Real.one_lt_rpow hξ hu)
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hpoint (j : ℕ) : 1/(H*ξ^j)^u = (1/H^u)*r^j := by
    rw [Real.mul_rpow hH.le (by positivity : 0 ≤ ξ^j)]
    have hpow : (ξ^j)^u = (ξ^u)^j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hξ₀.le, mul_comm (j:ℝ),
        Real.rpow_mul hξ₀.le, Real.rpow_natCast]
    rw [hpow, show r^j = 1/(ξ^u)^j by simp [r], one_div_mul_one_div]
  simp_rw [hpoint]
  rw [← Finset.mul_sum]
  let n := S.sup id + 1
  have hS : S ⊆ Finset.range n := fun j hj =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  have hgeom : (∑ j ∈ Finset.range n, r^j) ≤ 1/(1-r) := by
    rw [le_div_iff₀ (sub_pos.mpr hr₁), geom_sum_mul_neg]
    have hnonneg : 0 ≤ r^n := pow_nonneg hr₀ _
    linarith
  calc
    _ ≤ (1/H^u)*(1/(1-r)) := mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg hS (fun j _ _ => pow_nonneg hr₀ j)).trans hgeom)
      (by positivity)
    _ = _ := by ring

end Goldbach.IsolatedLoggap
