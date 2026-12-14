import Conjectures.Tfc.Tf049

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

noncomputable section
namespace TF054

/-! ### Part 1: Elementary power secant, log, and radial envelope helpers -/

private def powSec (e r₁ r₂ : ℝ) : ℝ :=
  if r₁ = r₂ then e * r₁ ^ (e - 1) else (r₁ ^ e - r₂ ^ e) / (r₁ - r₂)

private lemma powSec_mul_sub (e r₁ r₂ : ℝ) :
    powSec e r₁ r₂ * (r₁ - r₂) = r₁ ^ e - r₂ ^ e := by
  by_cases h : r₁ = r₂
  · subst h; simp
  · unfold powSec
    rw [ite_eq_right_iff.mpr fun hc => (h hc).elim, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

private lemma powSec_exists_mvt {e r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂) :
    ∃ ξ : ℝ, min r₁ r₂ ≤ ξ ∧ ξ ≤ max r₁ r₂ ∧ powSec e r₁ r₂ = e * ξ ^ (e - 1) := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have hc : ContinuousOn (fun x : ℝ => x ^ e) (Icc r₁ r₂) := fun x hx =>
      (Real.hasDerivAt_rpow_const (p := e) (Or.inl (h1.trans_le hx.1).ne')).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ Ioo r₁ r₂, HasDerivAt (fun z : ℝ => z ^ e) (e * x ^ (e - 1)) x :=
      fun x hx => Real.hasDerivAt_rpow_const (p := e) (Or.inl (h1.trans hx.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z ^ e)
      (fun x => e * x ^ (e - 1)) hlt hc hd
    refine ⟨ξ, (min_eq_left hlt.le).symm ▸ hξ.1.le, (max_eq_right hlt.le).symm ▸ hξ.2.le, ?_⟩
    unfold powSec
    rw [ite_eq_right_iff.mpr fun hc => (hlt.ne hc).elim]
    have heq : (r₁ ^ e - r₂ ^ e) / (r₁ - r₂) = (r₂ ^ e - r₁ ^ e) / (r₂ - r₁) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [heq, hslope]
  · exact ⟨r₁, by simp, by simp, by simp [powSec]⟩
  · have hc : ContinuousOn (fun x : ℝ => x ^ e) (Icc r₂ r₁) := fun x hx =>
      (Real.hasDerivAt_rpow_const (p := e) (Or.inl (h2.trans_le hx.1).ne')).continuousAt.continuousWithinAt
    have hd : ∀ x ∈ Ioo r₂ r₁, HasDerivAt (fun z : ℝ => z ^ e) (e * x ^ (e - 1)) x :=
      fun x hx => Real.hasDerivAt_rpow_const (p := e) (Or.inl (h2.trans hx.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z ^ e)
      (fun x => e * x ^ (e - 1)) hgt hc hd
    refine ⟨ξ, (min_eq_right hgt.le).symm ▸ hξ.1.le, (max_eq_left hgt.le).symm ▸ hξ.2.le, ?_⟩
    unfold powSec
    rw [ite_eq_right_iff.mpr fun hc => (hgt.ne' hc).elim, hslope]

private lemma powSec_lower_max_of_le_one {e r₁ r₂ : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (h1 : 0 < r₁) (h2 : 0 < r₂) :
    e * (max r₁ r₂) ^ (e - 1) ≤ powSec e r₁ r₂ := by
  obtain ⟨ξ, hmin, hmax, heq⟩ := powSec_exists_mvt (e := e) h1 h2
  have hξ : 0 < ξ := (lt_min h1 h2).trans_le hmin
  rw [heq]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hξ hmax (sub_nonpos.mpr he1)) he0.le

private lemma powSec_lower_min_of_gt_one {e r₁ r₂ : ℝ} (he1 : 1 < e)
    (h1 : 0 < r₁) (h2 : 0 < r₂) :
    e * (min r₁ r₂) ^ (e - 1) ≤ powSec e r₁ r₂ := by
  obtain ⟨ξ, hmin, _, heq⟩ := powSec_exists_mvt (e := e) h1 h2
  have hmp : 0 < min r₁ r₂ := lt_min h1 h2
  rw [heq]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hmp.le hmin (sub_pos.mpr he1).le) (by linarith)

private lemma powSec_upper_max_of_gt_one {e r₁ r₂ : ℝ} (he1 : 1 < e)
    (h1 : 0 < r₁) (h2 : 0 < r₂) :
    powSec e r₁ r₂ ≤ e * (max r₁ r₂) ^ (e - 1) := by
  obtain ⟨ξ, hmin, hmax, heq⟩ := powSec_exists_mvt (e := e) h1 h2
  have hξ : 0 < ξ := (lt_min h1 h2).trans_le hmin
  rw [heq]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hξ.le hmax (sub_pos.mpr he1).le) (by linarith)

private lemma powSec_ge_max_rpow {e r₁ r₂ : ℝ} (he1 : 1 < e)
    (h1 : 0 < r₁) (h2 : 0 < r₂) :
    (max r₁ r₂) ^ (e - 1) ≤ powSec e r₁ r₂ := by
  have he0 : 0 < e - 1 := sub_pos.mpr he1
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · unfold powSec
    rw [ite_eq_right_iff.mpr fun hc => (hlt.ne hc).elim, max_eq_right hlt.le]
    have heq : (r₁ ^ e - r₂ ^ e) / (r₁ - r₂) = (r₂ ^ e - r₁ ^ e) / (r₂ - r₁) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [heq, le_div_iff₀ (sub_pos.mpr hlt)]
    have h2e : r₂ ^ e = r₂ ^ (e - 1) * r₂ := by
      rw [← Real.rpow_add_one h2.ne', sub_add_cancel]
    have h1e : r₁ ^ e = r₁ ^ (e - 1) * r₁ := by
      rw [← Real.rpow_add_one h1.ne', sub_add_cancel]
    have hpow : r₁ ^ (e - 1) ≤ r₂ ^ (e - 1) := Real.rpow_le_rpow h1.le hlt.le he0.le
    have hmul : r₁ ^ (e - 1) * r₁ ≤ r₂ ^ (e - 1) * r₁ := mul_le_mul_of_nonneg_right hpow h1.le
    rw [h2e, h1e]
    linarith only [hmul]
  · unfold powSec
    rw [ite_eq_left_iff.mpr fun hc => (hc rfl).elim, max_self]
    have hnn : 0 ≤ r₁ ^ (e - 1) := Real.rpow_nonneg h1.le _
    nlinarith only [he1, hnn]
  · unfold powSec
    rw [ite_eq_right_iff.mpr fun hc => (hgt.ne' hc).elim, max_eq_left hgt.le, le_div_iff₀ (sub_pos.mpr hgt)]
    have h1e : r₁ ^ e = r₁ ^ (e - 1) * r₁ := by
      rw [← Real.rpow_add_one h1.ne', sub_add_cancel]
    have h2e : r₂ ^ e = r₂ ^ (e - 1) * r₂ := by
      rw [← Real.rpow_add_one h2.ne', sub_add_cancel]
    have hpow : r₂ ^ (e - 1) ≤ r₁ ^ (e - 1) := Real.rpow_le_rpow h2.le hgt.le he0.le
    have hmul : r₂ ^ (e - 1) * r₂ ≤ r₁ ^ (e - 1) * r₂ := mul_le_mul_of_nonneg_right hpow h2.le
    rw [h1e, h2e]
    linarith only [hmul]

private lemma log_le_rpow_sub_one_div {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    Real.log s ≤ (s ^ δ - 1) / δ := by
  rw [le_div_iff₀ hδ]
  have hexp : δ * Real.log s + 1 ≤ Real.exp (δ * Real.log s) :=
    Real.add_one_le_exp (δ * Real.log s)
  have hrp : Real.exp (δ * Real.log s) = s ^ δ := by
    rw [Real.rpow_def_of_pos hs, mul_comm]
  rw [hrp] at hexp
  linarith only [hexp]

private lemma neg_log_le_rpow_neg {s β η : ℝ} (hs : 0 < s) (hβ : 0 < β) (hη : 0 < η) :
    -Real.log s ≤ (η / β) * s ^ (-β) - Real.log η / β := by
  have hsp : 0 < s ^ (-β) := Real.rpow_pos_of_pos hs (-β)
  have hlog_le : Real.log (η * s ^ (-β)) ≤ η * s ^ (-β) - 1 :=
    Real.log_le_sub_one_of_pos (mul_pos hη hsp)
  have hlog_eq : Real.log (η * s ^ (-β)) = Real.log η - β * Real.log s := by
    rw [Real.log_mul hη.ne' hsp.ne', Real.log_rpow hs (-β)]
    ring
  rw [hlog_eq] at hlog_le
  have h1 : β * (-Real.log s) ≤ η * s ^ (-β) - Real.log η := by linarith only [hlog_le]
  have h2 := div_le_div_of_nonneg_right h1 hβ.le
  rw [mul_div_cancel_left₀ _ hβ.ne'] at h2
  calc
    -Real.log s ≤ (η * s ^ (-β) - Real.log η) / β := h2
    _ = (η / β) * s ^ (-β) - Real.log η / β := by ring

private lemma cnSec_div_ge_log {n r₁ r₂ : ℝ} (hn2 : 2 < n) (h1 : 0 < r₁) (h2 : 0 < r₂) :
    Real.log (max r₁ r₂) ≤ (powSec (n - 1) r₁ r₂ - 1) / (n - 2) := by
  have hδ : 0 < n - 2 := sub_pos.mpr hn2
  have hge : (max r₁ r₂) ^ (n - 2) ≤ powSec (n - 1) r₁ r₂ := by
    simpa [show n - 1 - 1 = n - 2 by ring] using
      powSec_ge_max_rpow (e := n - 1) (by linarith) h1 h2
  have hmax_pos : 0 < max r₁ r₂ := lt_max_of_lt_left h1
  have hlog := log_le_rpow_sub_one_div hmax_pos hδ
  exact hlog.trans (div_le_div_of_nonneg_right (sub_le_sub_right hge 1) hδ.le)

private lemma cnSec_div_ge_min_add_log {n r₁ r₂ : ℝ} (hn2 : 2 < n) (h1 : 0 < r₁) (h2 : 0 < r₂) :
    (min r₁ r₂) ^ (n - 2) + Real.log (min r₁ r₂) ≤ (powSec (n - 1) r₁ r₂ - 1) / (n - 2) := by
  have hδ : 0 < n - 2 := sub_pos.mpr hn2
  have hge : (n - 1) * (min r₁ r₂) ^ (n - 2) ≤ powSec (n - 1) r₁ r₂ := by
    simpa [show n - 1 - 1 = n - 2 by ring] using
      powSec_lower_min_of_gt_one (e := n - 1) (by linarith) h1 h2
  have hlog := log_le_rpow_sub_one_div (lt_min h1 h2) hδ
  have hsplit : ((n - 1) * (min r₁ r₂) ^ (n - 2) - 1) / (n - 2) =
      (min r₁ r₂) ^ (n - 2) + ((min r₁ r₂) ^ (n - 2) - 1) / (n - 2) := by
    field_simp [hδ.ne']
    ring
  calc
    (min r₁ r₂) ^ (n - 2) + Real.log (min r₁ r₂)
      ≤ (min r₁ r₂) ^ (n - 2) + ((min r₁ r₂) ^ (n - 2) - 1) / (n - 2) :=
        by exact add_le_add le_rfl hlog
    _ = ((n - 1) * (min r₁ r₂) ^ (n - 2) - 1) / (n - 2) := hsplit.symm
    _ ≤ (powSec (n - 1) r₁ r₂ - 1) / (n - 2) :=
        div_le_div_of_nonneg_right (sub_le_sub_right hge 1) hδ.le

private lemma radial_m_envelope {N : ℕ} {v : TF049.X N → ℝ} {m : ℝ} (hm : 0 < m)
    (hv_pos : ∀ x, 0 < v x) (hv_mono : ∀ x y : TF049.X N, ‖x‖ ≤ ‖y‖ → v y ≤ v x)
    (hunit : (∫ x : TF049.X N, (v x) ^ m) = 1) {x : TF049.X N} (hx : 0 < ‖x‖) :
    v x ≤ TF046P.envelope N m * ‖x‖ ^ (-((N : ℝ) / m)) := by
  let B := volume.real (Metric.closedBall (0 : TF049.X N) 1)
  have hb : 0 < B := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hi : Integrable (fun y : TF049.X N => (v y) ^ m) volume :=
    integrable_of_integral_eq_one hunit
  have hmom : (v x) ^ m * ‖x‖ ^ N ≤ 1 / B := by
    rw [le_div_iff₀ hb, mul_assoc, mul_comm ((v x) ^ m)]
    have hball : ‖x‖ ^ N * B = volume.real (Metric.closedBall (0 : TF049.X N) ‖x‖) := by
      rw [Measure.addHaar_real_closedBall' _ _ (norm_nonneg x), finrank_euclideanSpace_fin]
    rw [hball]
    calc
      volume.real (Metric.closedBall (0 : TF049.X N) ‖x‖) * (v x) ^ m
        = ∫ _y in Metric.closedBall (0 : TF049.X N) ‖x‖, (v x) ^ m := by
            rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in Metric.closedBall (0 : TF049.X N) ‖x‖, (v y) ^ m := by
            apply setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
              hi.integrableOn measurableSet_closedBall
            intro y hy
            exact Real.rpow_le_rpow (hv_pos x).le (hv_mono y x (mem_closedBall_zero_iff.mp hy)) hm.le
      _ ≤ ∫ y : TF049.X N, (v y) ^ m :=
            setIntegral_le_integral hi (.of_forall fun y => (Real.rpow_pos_of_pos (hv_pos y) _).le)
      _ = 1 := hunit
  have hpx := hv_pos x
  have ht := Real.rpow_le_rpow (by positivity) hmom (show 0 ≤ 1 / m by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hpx.le,
    mul_one_div_cancel hm.ne', Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
    mul_one_div] at ht
  rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact ht

/-! ### Part 2: Weight `wFn`, radial cutoff `cutRamp`, and Lipschitz bounds -/

private def wFn (N : ℕ) (γ : ℝ) (x : TF049.X N) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-(γ / 2))

private lemma wFn_pos {N : ℕ} {γ : ℝ} (x : TF049.X N) : 0 < wFn N γ x :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma wFn_le_one {N : ℕ} {γ : ℝ} (hγ : 0 < γ) (x : TF049.X N) : wFn N γ x ≤ 1 := by
  unfold wFn
  calc
    (1 + ‖x‖ ^ 2) ^ (-(γ / 2)) ≤ (1 : ℝ) ^ (-(γ / 2)) :=
      Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [sq_nonneg ‖x‖]) (by linarith)
    _ = 1 := Real.one_rpow _

private lemma wFn_cont {N : ℕ} {γ : ℝ} : Continuous (wFn N γ) := by
  unfold wFn
  exact (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x =>
    Or.inl (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)

private lemma wFn_lipschitz {N : ℕ} {γ : ℝ} (hγ : 0 < γ) (x y : TF049.X N) :
    |wFn N γ x - wFn N γ y| ≤ γ * ‖x - y‖ := by
  let φ : ℝ → ℝ := fun r => (1 + r ^ 2) ^ (-(γ / 2))
  let dφ : ℝ → ℝ := fun r => -γ * r * (1 + r ^ 2) ^ (-(γ / 2) - 1)
  have hd : ∀ r : ℝ, HasDerivAt φ (dφ r) r := by
    intro r
    have hbase : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by
      have h1 := (hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_pow 2 r)
      convert h1 using 1
      norm_num
    have hpow := Real.hasDerivAt_rpow_const (x := 1 + r ^ 2) (p := -(γ / 2))
      (Or.inl (by positivity : 1 + r ^ 2 ≠ 0))
    have hcomp := hpow.comp r hbase
    have hd_eq : -(γ / 2) * (1 + r ^ 2) ^ (-(γ / 2) - 1) * (2 * r) = dφ r := by
      dsimp only [dφ]
      ring
    rw [hd_eq] at hcomp
    exact hcomp
  have hd_bd : ∀ r : ℝ, 0 ≤ r → |dφ r| ≤ γ := by
    intro r hr
    have hpos : 0 < 1 + r ^ 2 := by positivity
    have hsplit : (1 + r ^ 2) ^ (-(γ / 2) - 1) =
        (1 + r ^ 2) ^ (-(γ / 2)) * (1 + r ^ 2)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_neg_one]
    have hp1 : (1 + r ^ 2) ^ (-(γ / 2)) ≤ 1 := by
      calc
        (1 + r ^ 2) ^ (-(γ / 2)) ≤ (1 : ℝ) ^ (-(γ / 2)) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [sq_nonneg r]) (by linarith)
        _ = 1 := Real.one_rpow _
    have hr1 : r * (1 + r ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hpos]
      nlinarith [sq_nonneg (r - 1)]
    dsimp only [dφ]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hγ, abs_of_nonneg hr,
      abs_of_pos (Real.rpow_pos_of_pos hpos _), hsplit]
    have hprod : r * ((1 + r ^ 2) ^ (-(γ / 2)) * (1 + r ^ 2)⁻¹) ≤ 1 := by
      calc
        r * ((1 + r ^ 2) ^ (-(γ / 2)) * (1 + r ^ 2)⁻¹)
          = (r * (1 + r ^ 2)⁻¹) * (1 + r ^ 2) ^ (-(γ / 2)) := by ring
        _ ≤ 1 * 1 := mul_le_mul hr1 hp1 (Real.rpow_nonneg hpos.le _) zero_le_one
        _ = 1 := one_mul 1
    calc
      γ * r * ((1 + r ^ 2) ^ (-(γ / 2)) * (1 + r ^ 2)⁻¹)
        = γ * (r * ((1 + r ^ 2) ^ (-(γ / 2)) * (1 + r ^ 2)⁻¹)) := by ring
      _ ≤ γ * 1 := mul_le_mul_of_nonneg_left hprod hγ.le
      _ = γ := mul_one γ
  have h1d : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |φ a - φ b| ≤ γ * |a - b| := by
    intro a b ha hb
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hc : ContinuousOn φ (Icc a b) := fun t _ => (hd t).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ dφ hlt hc (fun t _ => hd t)
      have hdiff : φ b - φ a = dφ ξ * (b - a) := by
        rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
      rw [abs_sub_comm, hdiff, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (hd_bd ξ (ha.trans hξ.1.le)) (abs_nonneg _)
    · simp
    · have hc : ContinuousOn φ (Icc b a) := fun t _ => (hd t).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ dφ hgt hc (fun t _ => hd t)
      have hdiff : φ a - φ b = dφ ξ * (a - b) := by
        rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hgt).ne']
      rw [hdiff, abs_mul]
      exact mul_le_mul_of_nonneg_right (hd_bd ξ (hb.trans hξ.1.le)) (abs_nonneg _)
  calc
    |wFn N γ x - wFn N γ y| = |φ ‖x‖ - φ ‖y‖| := rfl
    _ ≤ γ * |‖x‖ - ‖y‖| := h1d ‖x‖ ‖y‖ (norm_nonneg x) (norm_nonneg y)
    _ ≤ γ * ‖x - y‖ := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) hγ.le

private def cutRamp (N : ℕ) (ε : ℝ) (x : TF049.X N) : ℝ :=
  min 1 (max 0 ((|‖x‖ - TF046Ann.R N| - ε / 2) / (ε / 2)))

private lemma cutRamp_01 {N : ℕ} {ε : ℝ} (x : TF049.X N) :
    0 ≤ cutRamp N ε x ∧ cutRamp N ε x ≤ 1 := by
  unfold cutRamp
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma cutRamp_zero {N : ℕ} {ε : ℝ} (hε : 0 < ε) {x : TF049.X N}
    (hx : |‖x‖ - TF046Ann.R N| ≤ ε / 2) :
    cutRamp N ε x = 0 := by
  unfold cutRamp
  have hle : (|‖x‖ - TF046Ann.R N| - ε / 2) / (ε / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (half_pos hε).le
  rw [max_eq_left hle, min_eq_right zero_le_one]

private lemma cutRamp_one {N : ℕ} {ε : ℝ} (hε : 0 < ε) {x : TF049.X N}
    (hx : ε ≤ |‖x‖ - TF046Ann.R N|) :
    cutRamp N ε x = 1 := by
  unfold cutRamp
  have hge : 1 ≤ (|‖x‖ - TF046Ann.R N| - ε / 2) / (ε / 2) := by
    rw [one_le_div (half_pos hε)]
    linarith
  rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]

private lemma cutRamp_cont {N : ℕ} {ε : ℝ} : Continuous (cutRamp N ε) := by
  unfold cutRamp
  fun_prop

private lemma abs_clamp_sub_clamp_le (a b : ℝ) :
    |min (1 : ℝ) (max 0 a) - min (1 : ℝ) (max 0 b)| ≤ |a - b| := by
  have hmax : ∀ x y : ℝ, |max (0 : ℝ) x - max (0 : ℝ) y| ≤ |x - y| := by
    intro x y
    rw [abs_le]
    have hxy : max (0 : ℝ) x - max (0 : ℝ) y ≤ |x - y| := by
      have h1 : max (0 : ℝ) x ≤ max (0 : ℝ) y + |x - y| :=
        max_le (by linarith [le_max_left (0 : ℝ) y, abs_nonneg (x - y)])
          (by linarith [le_max_right (0 : ℝ) y, le_abs_self (x - y)])
      linarith only [h1]
    have hyx : max (0 : ℝ) y - max (0 : ℝ) x ≤ |x - y| := by
      have h1 : max (0 : ℝ) y ≤ max (0 : ℝ) x + |x - y| :=
        max_le (by linarith [le_max_left (0 : ℝ) x, abs_nonneg (x - y)])
          (by linarith [le_max_right (0 : ℝ) x, neg_le_abs (x - y)])
      linarith only [h1]
    exact ⟨by linarith only [hyx], hxy⟩
  have hmin : ∀ u v : ℝ, |min (1 : ℝ) u - min (1 : ℝ) v| ≤ |u - v| := by
    intro u v
    rw [abs_le]
    have huv : min (1 : ℝ) u - min (1 : ℝ) v ≤ |u - v| := by
      have h1 : min (1 : ℝ) u - |u - v| ≤ min (1 : ℝ) v :=
        le_min (by linarith [min_le_left (1 : ℝ) u, abs_nonneg (u - v)])
          (by linarith [min_le_right (1 : ℝ) u, le_abs_self (u - v)])
      linarith only [h1]
    have hvu : min (1 : ℝ) v - min (1 : ℝ) u ≤ |u - v| := by
      have h1 : min (1 : ℝ) v - |u - v| ≤ min (1 : ℝ) u :=
        le_min (by linarith [min_le_left (1 : ℝ) v, abs_nonneg (u - v)])
          (by linarith [min_le_right (1 : ℝ) v, neg_le_abs (u - v)])
      linarith only [h1]
    exact ⟨by linarith only [hvu], huv⟩
  exact (hmin _ _).trans (hmax _ _)

private lemma cutRamp_lipschitz {N : ℕ} {ε : ℝ} (hε : 0 < ε) (x y : TF049.X N) :
    |cutRamp N ε x - cutRamp N ε y| ≤ (2 / ε) * ‖x - y‖ := by
  unfold cutRamp
  have h1 := abs_clamp_sub_clamp_le
    ((|‖x‖ - TF046Ann.R N| - ε / 2) / (ε / 2))
    ((|‖y‖ - TF046Ann.R N| - ε / 2) / (ε / 2))
  have hdiff : (|‖x‖ - TF046Ann.R N| - ε / 2) / (ε / 2) -
      (|‖y‖ - TF046Ann.R N| - ε / 2) / (ε / 2) =
      (2 / ε) * (|‖x‖ - TF046Ann.R N| - |‖y‖ - TF046Ann.R N|) := by
    field_simp [hε.ne']
    ring
  rw [hdiff, abs_mul, abs_of_pos (div_pos two_pos hε)] at h1
  have h2 : |(|‖x‖ - TF046Ann.R N| - |‖y‖ - TF046Ann.R N|)| ≤ |‖x‖ - ‖y‖| := by
    simpa [sub_sub_sub_cancel_right] using
      abs_abs_sub_abs_le_abs_sub (‖x‖ - TF046Ann.R N) (‖y‖ - TF046Ann.R N)
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (abs_norm_sub_norm_le x y))
    (div_pos two_pos hε).le)

private def chiCut (N : ℕ) (γ ε : ℝ) (x : TF049.X N) : ℝ :=
  wFn N γ x * cutRamp N ε x

private lemma chiCut_props {N : ℕ} {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    Continuous (chiCut N γ ε) ∧
    (∀ x, 0 ≤ chiCut N γ ε x) ∧
    (∀ x, chiCut N γ ε x ≤ 1 * wFn N γ x) ∧
    (∀ x y, |chiCut N γ ε x - chiCut N γ ε y| ≤ (γ + 2 / ε) * ‖x - y‖) := by
  refine ⟨wFn_cont.mul cutRamp_cont, ?_, ?_, ?_⟩
  · intro x
    exact mul_nonneg (wFn_pos x).le (cutRamp_01 x).1
  · intro x
    unfold chiCut
    rw [one_mul]
    exact mul_le_of_le_one_right (wFn_pos x).le (cutRamp_01 x).2
  · intro x y
    unfold chiCut
    have hsplit : wFn N γ x * cutRamp N ε x - wFn N γ y * cutRamp N ε y =
        (wFn N γ x - wFn N γ y) * cutRamp N ε x +
        wFn N γ y * (cutRamp N ε x - cutRamp N ε y) := by ring
    rw [hsplit]
    have htri := abs_add_le ((wFn N γ x - wFn N γ y) * cutRamp N ε x)
      (wFn N γ y * (cutRamp N ε x - cutRamp N ε y))
    rw [abs_mul, abs_mul, abs_of_nonneg (cutRamp_01 x).1, abs_of_pos (wFn_pos y)] at htri
    have hA : |wFn N γ x - wFn N γ y| * cutRamp N ε x ≤ γ * ‖x - y‖ := by
      calc
        |wFn N γ x - wFn N γ y| * cutRamp N ε x
          ≤ |wFn N γ x - wFn N γ y| * 1 :=
            mul_le_mul_of_nonneg_left (cutRamp_01 x).2 (abs_nonneg _)
        _ = |wFn N γ x - wFn N γ y| := mul_one _
        _ ≤ γ * ‖x - y‖ := wFn_lipschitz hγ x y
    have hB : wFn N γ y * |cutRamp N ε x - cutRamp N ε y| ≤ (2 / ε) * ‖x - y‖ := by
      calc
        wFn N γ y * |cutRamp N ε x - cutRamp N ε y|
          ≤ 1 * |cutRamp N ε x - cutRamp N ε y| :=
            mul_le_mul_of_nonneg_right (wFn_le_one hγ y) (abs_nonneg _)
        _ = |cutRamp N ε x - cutRamp N ε y| := one_mul _
        _ ≤ (2 / ε) * ‖x - y‖ := cutRamp_lipschitz hε x y
    linarith only [htri, hA, hB]

/-! ### Part 3: Pointwise sign inequality and Tonelli test lemma -/

private lemma actual_K_rho_integrable {N : ℕ} {α p q : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q)
    (hα : 0 < α) (hαb : α < TF049.bound N p)
    {u : TF049.X N → ℝ} (hu : TF049.actual N α p q u) (x : TF049.X N) :
    Integrable (fun y : TF049.X N => TF049.K N α (x - y) * TF046Ann.ρ p q u y) volume := by
  by_contra hnot
  have h0 : TF049.pot N α p q u x = 0 := integral_undef hnot
  have heu := TF049.actual_pot_euler hN hp hp2 hq hα hαb hu x
  rw [h0] at heu
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hαβ : α < (N : ℝ) * (p - 1) := hαb.trans_le TF049.bound_le_beta
  obtain ⟨ht_pos, ht_le_θ, hθ_le_1⟩ := TF046.theta_range hNpos hp hq hα hαβ
  have hθ_pos : 0 < TF046Ann.θ N p q α := lt_of_lt_of_le ht_pos ht_le_θ
  have hθ_le : TF046Ann.θ N p q α ≤ 1 := hθ_le_1
  have hC_pos : 0 < TF049.Cval N α p q u := TF049.actual_Cval_pos hN hp hp2 hq hα hαb hu
  have hρ_pos : 0 < TF046Ann.ρ p q u x := TF049.actual_rho_pos hN hp hp2 hq hu x
  have h1 : 0 < TF046Ann.θ N p q α * (TF046Ann.ρ p q u x) ^ (2 / p - 1) :=
    mul_pos hθ_pos (Real.rpow_pos_of_pos hρ_pos _)
  have h2 : 0 ≤ (1 - TF046Ann.θ N p q α) * (TF046Ann.ρ p q u x) ^ (q / p - 1) :=
    mul_nonneg (sub_nonneg.mpr hθ_le) (Real.rpow_nonneg hρ_pos.le _)
  have hpos : 0 < TF049.Cval N α p q u *
      (TF046Ann.θ N p q α * (TF046Ann.ρ p q u x) ^ (2 / p - 1) +
        (1 - TF046Ann.θ N p q α) * (TF046Ann.ρ p q u x) ^ (q / p - 1)) :=
    mul_pos hC_pos (by linarith)
  exact hpos.ne heu

private def Qval (C θ δ m n r₁ r₂ : ℝ) : ℝ :=
  (C * θ / δ) * powSec (m - 1) r₁ r₂ +
  (C * (1 - θ) - 1) / δ +
  C * (1 - θ) * ((powSec (n - 1) r₁ r₂ - 1) / δ)

private lemma pointwise_sign_ineq {N : ℕ} {α p q : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q)
    (hα : 0 < α) (hαb : α < TF049.bound N p)
    {u₁ u₂ : TF049.X N → ℝ} (hu₁ : TF049.actual N α p q u₁) (hu₂ : TF049.actual N α p q u₂)
    (x : TF049.X N) :
    let m := 2 / p
    let n := q / p
    let δ := n - 2
    let C := TF049.Cval N α p q u₁
    let θ := TF046Ann.θ N p q α
    let ρ₁ := TF046Ann.ρ p q u₁
    let ρ₂ := TF046Ann.ρ p q u₂
    let v := fun y => ρ₁ y - ρ₂ y
    Integrable (fun y : TF049.X N => TF049.K N α (x - y) * |v y|) volume ∧
    δ * Qval C θ δ m n (ρ₁ x) (ρ₂ x) * |v x| ≤
      (∫ y : TF049.X N, TF049.K N α (x - y) * |v y|) - |v x| := by
  intro m n δ C θ ρ₁ ρ₂ v
  have hp0 : 0 < p := by linarith
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hm1 : 1 < m := (lt_div_iff₀ hp0).mpr (by linarith)
  have hm2 : m < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hn2 : 2 < n := (lt_div_iff₀ hp0).mpr hq
  have hδ : 0 < δ := sub_pos.mpr hn2
  have hαN : α < (N : ℝ) := hαb.trans_le TF049.bound_le_N
  have hαβ : α < (N : ℝ) * (p - 1) := hαb.trans_le TF049.bound_le_beta
  have hρ₁_pos : ∀ y, 0 < ρ₁ y := TF049.actual_rho_pos hN hp hp2 hq hu₁
  have hρ₂_pos : ∀ y, 0 < ρ₂ y := TF049.actual_rho_pos hN hp hp2 hq hu₂
  have hK₁_int : Integrable (fun y : TF049.X N => TF049.K N α (x - y) * ρ₁ y) volume :=
    actual_K_rho_integrable hN hp hp2 hq hα hαb hu₁ x
  have hK₂_int : Integrable (fun y : TF049.X N => TF049.K N α (x - y) * ρ₂ y) volume :=
    actual_K_rho_integrable hN hp hp2 hq hα hαb hu₂ x
  have hv_cont : Continuous v :=
    (TF049.actual_rho_cont hN hp hp2 hq hu₁).sub (TF049.actual_rho_cont hN hp hp2 hq hu₂)
  have hKv_abs_int : Integrable (fun y : TF049.X N => TF049.K N α (x - y) * |v y|) volume := by
    refine (hK₁_int.add hK₂_int).mono'
      (((TF046S.riesz_meas N α).comp (measurable_const.sub measurable_id)).mul
        hv_cont.abs.measurable).aestronglyMeasurable (.of_forall fun y => ?_)
    have hk := TF046S.riesz_pos hα hαN (x - y)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (abs_nonneg _))]
    have hab : |v y| ≤ ρ₁ y + ρ₂ y := by
      have := abs_sub (ρ₁ y) (ρ₂ y)
      rwa [abs_of_pos (hρ₁_pos y), abs_of_pos (hρ₂_pos y)] at this
    calc
      TF049.K N α (x - y) * |v y| ≤ TF049.K N α (x - y) * (ρ₁ y + ρ₂ y) :=
        mul_le_mul_of_nonneg_left hab hk
      _ = TF049.K N α (x - y) * ρ₁ y + TF049.K N α (x - y) * ρ₂ y := by ring
  refine ⟨hKv_abs_int, ?_⟩
  have hCeq : TF049.Cval N α p q u₁ = TF049.Cval N α p q u₂ :=
    TF049.actual_Cval_eq hN hp hp2 hq hα hαb hu₁ hu₂
  have hC_pos : 0 < C := TF049.actual_Cval_pos hN hp hp2 hq hα hαb hu₁
  obtain ⟨ht_pos, ht_le_θ, hθ_le_1⟩ := TF046.theta_range hNpos hp hq hα hαβ
  have hθ_pos : 0 < θ := lt_of_lt_of_le ht_pos ht_le_θ
  have hθ_le : θ ≤ 1 := hθ_le_1
  have hcoeff_eq : 1 + δ * Qval C θ δ m n (ρ₁ x) (ρ₂ x) =
      C * θ * powSec (m - 1) (ρ₁ x) (ρ₂ x) + C * (1 - θ) * powSec (n - 1) (ρ₁ x) (ρ₂ x) := by
    unfold Qval
    field_simp [hδ.ne']
    ring
  have hcoeff_pos : 0 < 1 + δ * Qval C θ δ m n (ρ₁ x) (ρ₂ x) := by
    rw [hcoeff_eq]
    have ha_pos : 0 < powSec (m - 1) (ρ₁ x) (ρ₂ x) := by
      have hlo := powSec_lower_max_of_le_one (e := m - 1) (sub_pos.mpr hm1) (by linarith)
        (hρ₁_pos x) (hρ₂_pos x)
      have hmp : 0 < max (ρ₁ x) (ρ₂ x) := lt_max_of_lt_left (hρ₁_pos x)
      exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hm1) (Real.rpow_pos_of_pos hmp _)) hlo
    have hcn_nn : 0 ≤ powSec (n - 1) (ρ₁ x) (ρ₂ x) := by
      have hlo := powSec_ge_max_rpow (e := n - 1) (by linarith) (hρ₁_pos x) (hρ₂_pos x)
      exact (Real.rpow_nonneg (le_max_of_le_left (hρ₁_pos x).le) _).trans hlo
    have h1 : 0 < C * θ * powSec (m - 1) (ρ₁ x) (ρ₂ x) := mul_pos (mul_pos hC_pos hθ_pos) ha_pos
    have h2 : 0 ≤ C * (1 - θ) * powSec (n - 1) (ρ₁ x) (ρ₂ x) :=
      mul_nonneg (mul_nonneg hC_pos.le (sub_nonneg.mpr hθ_le)) hcn_nn
    linarith only [h1, h2]
  have heuler_sub : (1 + δ * Qval C θ δ m n (ρ₁ x) (ρ₂ x)) * v x =
      ∫ y : TF049.X N, TF049.K N α (x - y) * v y := by
    have hint_sub : (∫ y : TF049.X N, TF049.K N α (x - y) * v y) =
        TF049.pot N α p q u₁ x - TF049.pot N α p q u₂ x := by
      unfold TF049.pot v
      rw [← integral_sub hK₁_int hK₂_int]
      congr 1; funext y; ring
    rw [hint_sub, TF049.actual_pot_euler hN hp hp2 hq hα hαb hu₁ x,
      TF049.actual_pot_euler hN hp hp2 hq hα hαb hu₂ x, ← hCeq, hcoeff_eq]
    have hma := powSec_mul_sub (m - 1) (ρ₁ x) (ρ₂ x)
    have hna := powSec_mul_sub (n - 1) (ρ₁ x) (ρ₂ x)
    calc
      (C * θ * powSec (m - 1) (ρ₁ x) (ρ₂ x) +
          C * (1 - θ) * powSec (n - 1) (ρ₁ x) (ρ₂ x)) * v x
        = C * θ * (powSec (m - 1) (ρ₁ x) (ρ₂ x) * (ρ₁ x - ρ₂ x)) +
          C * (1 - θ) * (powSec (n - 1) (ρ₁ x) (ρ₂ x) * (ρ₁ x - ρ₂ x)) := by
            dsimp only [v]; ring
      _ = C * θ * ((ρ₁ x) ^ (m - 1) - (ρ₂ x) ^ (m - 1)) +
          C * (1 - θ) * ((ρ₁ x) ^ (n - 1) - (ρ₂ x) ^ (n - 1)) := by rw [hma, hna]
      _ = C * (θ * (ρ₁ x) ^ (2 / p - 1) + (1 - θ) * (ρ₁ x) ^ (q / p - 1)) -
          C * (θ * (ρ₂ x) ^ (2 / p - 1) + (1 - θ) * (ρ₂ x) ^ (q / p - 1)) := by
            dsimp only [m, n]; ring
  have habs_le : |(1 + δ * Qval C θ δ m n (ρ₁ x) (ρ₂ x)) * v x| ≤
      ∫ y : TF049.X N, TF049.K N α (x - y) * |v y| := by
    rw [heuler_sub]
    have h1 := norm_integral_le_integral_norm (μ := volume)
      (f := fun y : TF049.X N => TF049.K N α (x - y) * v y)
    refine h1.trans (le_of_eq ?_)
    congr 1; funext y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TF046S.riesz_pos hα hαN (x - y))]
  rw [abs_mul, abs_of_pos hcoeff_pos] at habs_le
  linarith only [habs_le]

private lemma lintegral_test_bound {N : ℕ} {α₀ A_χ C_L : ℝ}
    (hα₀ : 0 < α₀) (hαN : α₀ < (N : ℝ)) (_hA_χ : 0 < A_χ) (hC_L : 0 < C_L)
    {χ f : TF049.X N → ℝ}
    (hχ_cont : Continuous χ) (hχ_nn : ∀ x, 0 ≤ χ x) (hχ_le : ∀ x, χ x ≤ A_χ)
    (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hKf_int : ∀ x : TF049.X N, Integrable (fun y : TF049.X N => TF049.K N α₀ (x - y) * f y) volume)
    (hKχ : ∀ x : TF049.X N,
      Integrable (fun y : TF049.X N => TF049.K N α₀ (x - y) * χ y) volume ∧
      |(∫ y : TF049.X N, TF049.K N α₀ (x - y) * χ y) - χ x| ≤ C_L * α₀) :
    let Tf : TF049.X N → ℝ := fun x => ∫ y : TF049.X N, TF049.K N α₀ (x - y) * f y
    Integrable (fun x => χ x * (Tf x - f x)) volume ∧
    (∫ x, χ x * (Tf x - f x)) ≤ C_L * α₀ * ∫ x, f x := by
  intro Tf
  have hTf_nn : ∀ x, 0 ≤ Tf x := fun x =>
    integral_nonneg fun y => mul_nonneg (TF046S.riesz_pos hα₀ hαN (x - y)) (hf_nn y)
  have hKm : Measurable (fun p : TF049.X N × TF049.X N => TF049.K N α₀ (p.1 - p.2)) :=
    (TF046S.riesz_meas N α₀).comp (measurable_fst.sub measurable_snd)
  have hTf_ofReal : ∀ x, ENNReal.ofReal (Tf x) =
      ∫⁻ y : TF049.X N, ENNReal.ofReal (TF049.K N α₀ (x - y) * f y) := fun x =>
    ofReal_integral_eq_lintegral_ofReal (hKf_int x)
      (.of_forall fun y => mul_nonneg (TF046S.riesz_pos hα₀ hαN (x - y)) (hf_nn y))
  have hTf_meas : Measurable Tf := by
    have hprod : Measurable (fun p : TF049.X N × TF049.X N =>
        ENNReal.ofReal (TF049.K N α₀ (p.1 - p.2) * f p.2)) :=
      (hKm.mul (hf_cont.measurable.comp measurable_snd)).ennreal_ofReal
    have hlin_m : Measurable (fun x => ENNReal.ofReal (Tf x)) := by
      have hm : Measurable (fun x : TF049.X N =>
          ∫⁻ y : TF049.X N, ENNReal.ofReal (TF049.K N α₀ (x - y) * f y)) :=
        hprod.lintegral_prod_right'
      simpa only [← hTf_ofReal] using hm
    have htoReal : Tf = fun x => (ENNReal.ofReal (Tf x)).toReal := by
      funext x; exact (ENNReal.toReal_ofReal (hTf_nn x)).symm
    rw [htoReal]
    exact ENNReal.measurable_toReal.comp hlin_m
  have hχf_int : Integrable (fun x => χ x * f x) volume :=
    (hf_int.const_mul A_χ).mono' (hχ_cont.mul hf_cont).aestronglyMeasurable
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hχ_nn x) (hf_nn x))]
        exact mul_le_mul_of_nonneg_right (hχ_le x) (hf_nn x))
  have hbound_int : Integrable (fun y => f y * (χ y + C_L * α₀)) volume :=
    (hf_int.const_mul (A_χ + C_L * α₀)).mono'
      (hf_cont.mul (hχ_cont.add continuous_const)).aestronglyMeasurable
      (.of_forall fun y => by
        have hnn : 0 ≤ χ y + C_L * α₀ := by linarith [hχ_nn y, mul_pos hC_L hα₀]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf_nn y) hnn)]
        have hle : χ y + C_L * α₀ ≤ A_χ + C_L * α₀ := by linarith [hχ_le y]
        calc
          f y * (χ y + C_L * α₀) ≤ f y * (A_χ + C_L * α₀) :=
            mul_le_mul_of_nonneg_left hle (hf_nn y)
          _ = (A_χ + C_L * α₀) * f y := by ring)
  have hFmeas : Measurable (fun p : TF049.X N × TF049.X N =>
      ENNReal.ofReal (χ p.1 * TF049.K N α₀ (p.1 - p.2) * f p.2)) :=
    (((hχ_cont.measurable.comp measurable_fst).mul hKm).mul
      (hf_cont.measurable.comp measurable_snd)).ennreal_ofReal
  have hlin_le : (∫⁻ x, ENNReal.ofReal (χ x * Tf x)) ≤
      ENNReal.ofReal (∫ y, f y * (χ y + C_L * α₀)) := by
    have hlhs : (∫⁻ x, ENNReal.ofReal (χ x * Tf x)) =
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (χ x * TF049.K N α₀ (x - y) * f y) := by
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_mul (hχ_nn x), hTf_ofReal x]
      have hm1 : Measurable (fun y : TF049.X N => ENNReal.ofReal (TF049.K N α₀ (x - y) * f y)) :=
        (((TF046S.riesz_meas N α₀).comp (measurable_const.sub measurable_id)).mul
          hf_cont.measurable).ennreal_ofReal
      rw [← lintegral_const_mul _ hm1]
      refine lintegral_congr fun y => ?_
      rw [← ENNReal.ofReal_mul (hχ_nn x)]
      congr 1; ring
    rw [hlhs, lintegral_lintegral_swap hFmeas.aemeasurable]
    calc
      (∫⁻ y, ∫⁻ x, ENNReal.ofReal (χ x * TF049.K N α₀ (x - y) * f y))
        = ∫⁻ y, ENNReal.ofReal (f y) *
            ∫⁻ x, ENNReal.ofReal (TF049.K N α₀ (y - x) * χ x) := by
            refine lintegral_congr fun y => ?_
            have hm2 : Measurable (fun x : TF049.X N =>
                ENNReal.ofReal (TF049.K N α₀ (y - x) * χ x)) :=
              (((TF046S.riesz_meas N α₀).comp (measurable_const.sub measurable_id)).mul
                hχ_cont.measurable).ennreal_ofReal
            rw [← lintegral_const_mul _ hm2]
            refine lintegral_congr fun x => ?_
            have hsym : TF049.K N α₀ (x - y) = TF049.K N α₀ (y - x) := TF046S.riesz_sym α₀ x y
            rw [← ENNReal.ofReal_mul (hf_nn y), hsym]
            congr 1; ring
      _ = ∫⁻ y, ENNReal.ofReal (f y) *
            ENNReal.ofReal (∫ x, TF049.K N α₀ (y - x) * χ x) := by
            refine lintegral_congr fun y => ?_
            rw [ofReal_integral_eq_lintegral_ofReal (hKχ y).1
              (.of_forall fun x => mul_nonneg (TF046S.riesz_pos hα₀ hαN (y - x)) (hχ_nn x))]
      _ ≤ ∫⁻ y, ENNReal.ofReal (f y) * ENNReal.ofReal (χ y + C_L * α₀) := by
            refine lintegral_mono fun y => mul_le_mul_of_nonneg_left ?_ zero_le
            apply ENNReal.ofReal_le_ofReal
            have hbd := (abs_le.mp (hKχ y).2).2
            linarith only [hbd]
      _ = ∫⁻ y, ENNReal.ofReal (f y * (χ y + C_L * α₀)) := by
            refine lintegral_congr fun y => (ENNReal.ofReal_mul (hf_nn y)).symm
      _ = ENNReal.ofReal (∫ y, f y * (χ y + C_L * α₀)) :=
            (ofReal_integral_eq_lintegral_ofReal hbound_int
              (.of_forall fun y => mul_nonneg (hf_nn y) (by linarith [hχ_nn y, mul_pos hC_L hα₀]))).symm
  have hχTf_int : Integrable (fun x => χ x * Tf x) volume := by
    refine ⟨(hχ_cont.measurable.mul hTf_meas).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have hnorm : (∫⁻ x, ‖χ x * Tf x‖ₑ) = ∫⁻ x, ENNReal.ofReal (χ x * Tf x) := by
      congr 1; funext x
      exact Real.eNorm_eq_ofReal (mul_nonneg (hχ_nn x) (hTf_nn x))
    rw [hnorm]
    exact lt_of_le_of_lt hlin_le ENNReal.ofReal_lt_top
  have hreal_le : (∫ x, χ x * Tf x) ≤ ∫ y, f y * (χ y + C_L * α₀) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hχTf_int
      (.of_forall fun x => mul_nonneg (hχ_nn x) (hTf_nn x))] at hlin_le
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun y =>
      mul_nonneg (hf_nn y) (by linarith [hχ_nn y, mul_pos hC_L hα₀]))).mp hlin_le
  have hsplit_fun : (fun x => χ x * (Tf x - f x)) = (fun x => χ x * Tf x - χ x * f x) := by
    funext x; ring
  have hdiff_int : Integrable (fun x => χ x * (Tf x - f x)) volume := by
    rw [hsplit_fun]
    exact hχTf_int.sub hχf_int
  refine ⟨hdiff_int, ?_⟩
  rw [hsplit_fun, integral_sub hχTf_int hχf_int]
  have hrhs_eq : (∫ y, f y * (χ y + C_L * α₀)) =
      (∫ y, χ y * f y) + C_L * α₀ * ∫ y, f y := by
    have hfeq : (fun y => f y * (χ y + C_L * α₀)) =
        (fun y => χ y * f y + C_L * α₀ * f y) := by funext y; ring
    rw [hfeq, integral_add hχf_int (hf_int.const_mul (C_L * α₀)), integral_const_mul]
  linarith only [hreal_le, hrhs_eq]

/-! ### Part 4: Sequence parameter asymptotics and lower bounds on `Q` -/

private lemma seq_param_limits {N : ℕ} {p : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    {α q : ℕ → ℝ} {u₁ : ℕ → TF049.X N → ℝ}
    (_hα_pos : ∀ k, 0 < α k)
    (hα_tend : Tendsto α atTop (𝓝 0))
    (hδ_pos : ∀ k, 0 < q k / p - 2)
    (hδ_tend : Tendsto (fun k => q k / p - 2) atTop (𝓝 0))
    (ht_tend : Tendsto (fun k => (q k / p - 2) / α k) atTop atTop)
    (hC_rate : ∃ K_C : ℝ, 0 < K_C ∧ ∀ᶠ k in atTop,
      |TF049.Cval N (α k) p (q k) (u₁ k) - 1| ≤ K_C * α k) :
    let m := 2 / p
    let β := 2 - m
    let A := m / (2 * β)
    let C := fun k => TF049.Cval N (α k) p (q k) (u₁ k)
    let θ := fun k => TF046Ann.θ N p (q k) (α k)
    let δ := fun k => q k / p - 2
    Tendsto C atTop (𝓝 1) ∧
    Tendsto (fun k => C k * θ k / δ k) atTop (𝓝 A) ∧
    Tendsto (fun k => (C k * (1 - θ k) - 1) / δ k) atTop (𝓝 (-A)) ∧
    Tendsto (fun k => C k * (1 - θ k)) atTop (𝓝 1) := by
  intro m β A C θ δ
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith
  have h2p2 : 0 < 2 * p - 2 := by linarith
  have hA_eq : A = 1 / (2 * p - 2) := by
    unfold A β m
    field_simp [hp0.ne', h2p2.ne']
  obtain ⟨K_C, hKC_pos, hKC_ev⟩ := hC_rate
  have hC_tend : Tendsto C atTop (𝓝 1) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' (a := fun k => K_C * α k) ?_ ?_
    · filter_upwards [hKC_ev] with k hk
      simpa only [Real.norm_eq_abs] using hk
    · simpa only [mul_zero] using hα_tend.const_mul K_C
  have ht_inv : Tendsto (fun k => ((q k / p - 2) / α k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ht_tend
  have hC_div_tend : Tendsto (fun k => (C k - 1) / δ k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k => K_C * ((q k / p - 2) / α k)⁻¹) ?_ ?_
    · filter_upwards [hKC_ev] with k hk
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hδ_pos k)]
      have hrew : K_C * ((q k / p - 2) / α k)⁻¹ = K_C * α k / δ k := by
        dsimp only [δ]
        rw [inv_div]
        ring
      rw [hrew]
      exact div_le_div_of_nonneg_right hk (hδ_pos k).le
    · simpa only [mul_zero] using ht_inv.const_mul K_C
  have hq_tend : Tendsto q atTop (𝓝 (2 * p)) := by
    have h1 : Tendsto (fun k => p * ((q k / p - 2) + 2)) atTop (𝓝 (p * (0 + 2))) :=
      (hδ_tend.add tendsto_const_nhds).const_mul p
    have heq : (fun k => p * ((q k / p - 2) + 2)) = q := by
      funext k; field_simp [hp0.ne']; ring
    rw [heq] at h1
    simpa [mul_comm] using h1
  have hθ_div_tend : Tendsto (fun k => θ k / δ k) atTop (𝓝 A) := by
    have hnum : Tendsto (fun k => 1 + (q k / ((N : ℝ) * p)) * ((q k / p - 2) / α k)⁻¹)
        atTop (𝓝 (1 + (2 * p / ((N : ℝ) * p)) * 0)) :=
      tendsto_const_nhds.add ((hq_tend.div_const ((N : ℝ) * p)).mul ht_inv)
    have hden : Tendsto (fun k => q k - 2) atTop (𝓝 (2 * p - 2)) :=
      hq_tend.sub tendsto_const_nhds
    have hquot := hnum.div hden h2p2.ne'
    have hlim : (1 + (2 * p / ((N : ℝ) * p)) * 0) / (2 * p - 2) = A := by
      rw [hA_eq]; ring
    rw [hlim] at hquot
    refine hquot.congr fun k => ?_
    have hqk : 2 * p < q k := (lt_div_iff₀ hp0).mp (by linarith [hδ_pos k])
    have hq2 : q k - 2 ≠ 0 := by linarith
    have hq2p : q k - p * 2 ≠ 0 := by linarith
    dsimp only [Pi.div_apply, θ, δ, TF046Ann.θ]
    field_simp [hNpos.ne', hp0.ne', hq2, hq2p, (hδ_pos k).ne']
    ring
  have hCθ_div_tend : Tendsto (fun k => C k * θ k / δ k) atTop (𝓝 A) := by
    have h1 : Tendsto (fun k => C k * (θ k / δ k)) atTop (𝓝 (1 * A)) :=
      hC_tend.mul hθ_div_tend
    rw [one_mul] at h1
    exact h1.congr fun k => (mul_div_assoc (C k) (θ k) (δ k)).symm
  have hθ_tend : Tendsto θ atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => (θ k / δ k) * δ k) atTop (𝓝 (A * 0)) :=
      hθ_div_tend.mul hδ_tend
    rw [mul_zero] at h1
    exact h1.congr fun k => div_mul_cancel₀ (θ k) (hδ_pos k).ne'
  have hCb_tend : Tendsto (fun k => C k * (1 - θ k)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k => C k * (1 - θ k)) atTop (𝓝 (1 * (1 - 0))) :=
      hC_tend.mul (tendsto_const_nhds.sub hθ_tend)
    simpa only [sub_zero, mul_one] using h1
  have hCb_div_tend : Tendsto (fun k => (C k * (1 - θ k) - 1) / δ k) atTop (𝓝 (-A)) := by
    have h1 : Tendsto (fun k => (C k - 1) / δ k - C k * θ k / δ k) atTop (𝓝 (0 - A)) :=
      hC_div_tend.sub hCθ_div_tend
    rw [zero_sub] at h1
    exact h1.congr fun k => by ring
  exact ⟨hC_tend, hCθ_div_tend, hCb_div_tend, hCb_tend⟩

private lemma global_Q_lower {N : ℕ} {p : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    {α q : ℕ → ℝ} {u₁ u₂ : ℕ → TF049.X N → ℝ}
    (hα_pos : ∀ k, 0 < α k)
    (hα_tend : Tendsto α atTop (𝓝 0))
    (hδ_pos : ∀ k, 0 < q k / p - 2)
    (hδ_tend : Tendsto (fun k => q k / p - 2) atTop (𝓝 0))
    (ht_tend : Tendsto (fun k => (q k / p - 2) / α k) atTop atTop)
    (hu₁ : ∀ k, TF049.actual N (α k) p (q k) (u₁ k))
    (hu₂ : ∀ k, TF049.actual N (α k) p (q k) (u₂ k))
    (hC_rate : ∃ K_C : ℝ, 0 < K_C ∧ ∀ᶠ k in atTop,
      |TF049.Cval N (α k) p (q k) (u₁ k) - 1| ≤ K_C * α k) :
    let m := 2 / p
    let β := 2 - m
    ∃ c_Q K_Q : ℝ, 0 < c_Q ∧ 0 < K_Q ∧
      ∀ᶠ k in atTop, ∀ x : TF049.X N,
        let s := max (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x)
        c_Q * s ^ (-β) - K_Q ≤
          Qval (TF049.Cval N (α k) p (q k) (u₁ k)) (TF046Ann.θ N p (q k) (α k))
            (q k / p - 2) m (q k / p) (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x) := by
  intro m β
  have hp0 : 0 < p := by linarith
  have hm1 : 1 < m := (lt_div_iff₀ hp0).mpr (by linarith)
  have hm2 : m < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hβ : 0 < β := sub_pos.mpr hm2
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm1
  let A : ℝ := m / (2 * β)
  have hA : 0 < A := by unfold A; positivity
  let c_Q : ℝ := A * (m - 1) / 4
  have hc_Q : 0 < c_Q := by unfold c_Q; positivity
  let η₀ : ℝ := c_Q * β / 2
  have hη₀ : 0 < η₀ := by unfold η₀; positivity
  let K_Q : ℝ := max (2 * A) (2 * A - 2 * Real.log η₀ / β) + 1
  have hK_Q : 0 < K_Q := by
    unfold K_Q
    linarith [le_max_left (2 * A) (2 * A - 2 * Real.log η₀ / β)]
  obtain ⟨_, hCθ_t, hCb_div_t, hCb_t⟩ :=
    seq_param_limits hN hp hp2 hα_pos hα_tend hδ_pos hδ_tend ht_tend hC_rate
  have h1 : ∀ᶠ k in atTop, A / 2 < TF049.Cval N (α k) p (q k) (u₁ k) *
      TF046Ann.θ N p (q k) (α k) / (q k / p - 2) :=
    hCθ_t.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ k in atTop, -(2 * A) < (TF049.Cval N (α k) p (q k) (u₁ k) *
      (1 - TF046Ann.θ N p (q k) (α k)) - 1) / (q k / p - 2) :=
    hCb_div_t.eventually (lt_mem_nhds (by linarith))
  have h3 : ∀ᶠ k in atTop, 1 / 2 < TF049.Cval N (α k) p (q k) (u₁ k) *
      (1 - TF046Ann.θ N p (q k) (α k)) :=
    hCb_t.eventually (lt_mem_nhds (by norm_num))
  have h4 : ∀ᶠ k in atTop, TF049.Cval N (α k) p (q k) (u₁ k) *
      (1 - TF046Ann.θ N p (q k) (α k)) < 2 :=
    hCb_t.eventually (gt_mem_nhds (by norm_num))
  refine ⟨c_Q, K_Q, hc_Q, hK_Q, ?_⟩
  filter_upwards [h1, h2, h3, h4] with k hk1 hk2 hk3 hk4 x
  have hqk : 2 * p < q k := (lt_div_iff₀ hp0).mp (by linarith [hδ_pos k])
  have hn2 : 2 < q k / p := by linarith [hδ_pos k]
  have hr₁ : 0 < TF046Ann.ρ p (q k) (u₁ k) x := TF049.actual_rho_pos hN hp hp2 hqk (hu₁ k) x
  have hr₂ : 0 < TF046Ann.ρ p (q k) (u₂ k) x := TF049.actual_rho_pos hN hp hp2 hqk (hu₂ k) x
  let s := max (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x)
  have hs : 0 < s := lt_max_of_lt_left hr₁
  have ha_ge : (m - 1) * s ^ (-β) ≤
      powSec (m - 1) (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x) := by
    simpa only [show m - 1 - 1 = -β by unfold β; ring] using
      powSec_lower_max_of_le_one (e := m - 1) hm1_pos (by linarith) hr₁ hr₂
  have hterm1 : 2 * c_Q * s ^ (-β) ≤
      (TF049.Cval N (α k) p (q k) (u₁ k) * TF046Ann.θ N p (q k) (α k) / (q k / p - 2)) *
        powSec (m - 1) (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x) := by
    have hmul : (A / 2) * ((m - 1) * s ^ (-β)) ≤
        (TF049.Cval N (α k) p (q k) (u₁ k) * TF046Ann.θ N p (q k) (α k) / (q k / p - 2)) *
          powSec (m - 1) (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x) :=
      mul_le_mul hk1.le ha_ge (mul_nonneg hm1_pos.le (Real.rpow_nonneg hs.le _)) (by linarith)
    have heq : (A / 2) * ((m - 1) * s ^ (-β)) = 2 * c_Q * s ^ (-β) := by unfold c_Q; ring
    linarith only [hmul, heq]
  have hcn_ge := cnSec_div_ge_log hn2 hr₁ hr₂
  have hCb_pos : 0 < TF049.Cval N (α k) p (q k) (u₁ k) * (1 - TF046Ann.θ N p (q k) (α k)) :=
    by linarith
  have hterm3 : TF049.Cval N (α k) p (q k) (u₁ k) * (1 - TF046Ann.θ N p (q k) (α k)) *
      Real.log s ≤
      TF049.Cval N (α k) p (q k) (u₁ k) * (1 - TF046Ann.θ N p (q k) (α k)) *
        ((powSec (q k / p - 1) (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x) - 1) /
          (q k / p - 2)) :=
    mul_le_mul_of_nonneg_left hcn_ge hCb_pos.le
  unfold Qval
  rcases le_or_gt 1 s with hs1 | hs1
  · have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs1
    have h3_nn : 0 ≤ TF049.Cval N (α k) p (q k) (u₁ k) *
        (1 - TF046Ann.θ N p (q k) (α k)) * Real.log s := mul_nonneg hCb_pos.le hlog_nn
    have hK_ge : 2 * A ≤ K_Q := by
      unfold K_Q
      linarith [le_max_left (2 * A) (2 * A - 2 * Real.log η₀ / β)]
    have hsp_nn : 0 ≤ c_Q * s ^ (-β) := mul_nonneg hc_Q.le (Real.rpow_nonneg hs.le _)
    linarith only [hterm1, hk2, hterm3, h3_nn, hK_ge, hsp_nn]
  · have hlog_neg : Real.log s ≤ 0 := Real.log_nonpos hs.le hs1.le
    have hlog_bd := neg_log_le_rpow_neg hs hβ hη₀
    have hη_eq : η₀ / β = c_Q / 2 := by unfold η₀; field_simp [hβ.ne']
    rw [hη_eq] at hlog_bd
    have hmul2 : 2 * Real.log s ≤
        TF049.Cval N (α k) p (q k) (u₁ k) * (1 - TF046Ann.θ N p (q k) (α k)) * Real.log s := by
      nlinarith only [hk4, hlog_neg]
    have h2log : -(2 * Real.log s) ≤ c_Q * s ^ (-β) - 2 * Real.log η₀ / β := by
      have hm2 := mul_le_mul_of_nonneg_left hlog_bd zero_le_two
      have hrew1 : 2 * (c_Q / 2 * s ^ (-β) - Real.log η₀ / β) =
          c_Q * s ^ (-β) - 2 * Real.log η₀ / β := by ring
      linarith only [hm2, hrew1]
    have hrew2 : 2 * c_Q * s ^ (-β) = c_Q * s ^ (-β) + c_Q * s ^ (-β) := by ring
    have hK_ge : 2 * A - 2 * Real.log η₀ / β ≤ K_Q := by
      unfold K_Q
      linarith [le_max_right (2 * A) (2 * A - 2 * Real.log η₀ / β)]
    change c_Q * s ^ (-β) - K_Q ≤ _
    linarith only [hterm1, hrew2, hk2, hterm3, hmul2, h2log, hK_ge]

private lemma off_collar_Q_exterior {N : ℕ} {p c_Q K_Q : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hc_Q : 0 < c_Q) (hK_Q : 0 < K_Q)
    {α q : ℕ → ℝ} {u₁ u₂ : ℕ → TF049.X N → ℝ}
    (hδ_pos : ∀ k, 0 < q k / p - 2)
    (hu₁ : ∀ k, TF049.actual N (α k) p (q k) (u₁ k))
    (hu₂ : ∀ k, TF049.actual N (α k) p (q k) (u₂ k))
    (hQ_glob : ∀ᶠ k in atTop, ∀ x : TF049.X N,
      let s := max (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x)
      c_Q * s ^ (-(2 - 2 / p)) - K_Q ≤
        Qval (TF049.Cval N (α k) p (q k) (u₁ k)) (TF046Ann.θ N p (q k) (α k))
          (q k / p - 2) (2 / p) (q k / p)
          (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x))
    (hann₁ : ∀ ε : ℝ, 0 < ε → ε < TF046Ann.R N / 4 → ∀ η : ℝ, 0 < η →
      ∀ᶠ k in atTop,
        (∀ x : TF049.X N, ‖x‖ ≤ TF046Ann.R N - ε → |TF046Ann.ρ p (q k) (u₁ k) x - 1| < η) ∧
        (∀ x : TF049.X N, TF046Ann.R N + ε ≤ ‖x‖ → |TF046Ann.ρ p (q k) (u₁ k) x| < η))
    (hann₂ : ∀ ε : ℝ, 0 < ε → ε < TF046Ann.R N / 4 → ∀ η : ℝ, 0 < η →
      ∀ᶠ k in atTop,
        (∀ x : TF049.X N, ‖x‖ ≤ TF046Ann.R N - ε → |TF046Ann.ρ p (q k) (u₂ k) x - 1| < η) ∧
        (∀ x : TF049.X N, TF046Ann.R N + ε ≤ ‖x‖ → |TF046Ann.ρ p (q k) (u₂ k) x| < η)) :
    let m := 2 / p
    let γ := (N : ℝ) * (p - 1)
    ∃ c_ext : ℝ, 0 < c_ext ∧
      ∀ ε : ℝ, 0 < ε → ε < TF046Ann.R N / 4 →
        ∀ᶠ k in atTop, ∀ x : TF049.X N, TF046Ann.R N + ε / 2 ≤ ‖x‖ →
          c_ext / wFn N γ x ≤
            Qval (TF049.Cval N (α k) p (q k) (u₁ k)) (TF046Ann.θ N p (q k) (α k))
              (q k / p - 2) m (q k / p)
              (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x) := by
  intro m γ
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith
  have hm2 : m < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hm_pos : 0 < m := by unfold m; positivity
  let β : ℝ := 2 - m
  have hβ : 0 < β := sub_pos.mpr hm2
  have hγ : 0 < γ := mul_pos hNpos (sub_pos.mpr hp)
  have hR : 0 < TF046Ann.R N := TF049.R_pos N
  let E_env : ℝ := TF046P.envelope N m
  have hE_env : 0 < E_env := by
    unfold E_env TF046P.envelope
    have hb : 0 < volume.real (Metric.closedBall (0 : TF049.X N) 1) :=
      ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ zero_lt_one).ne'
        measure_closedBall_lt_top.ne
    positivity
  let B_R : ℝ := 1 / (TF046Ann.R N) ^ 2 + 1
  have hB_R : 0 < B_R := by unfold B_R; positivity
  let c_ext : ℝ := (c_Q / 2) * E_env ^ (-β) * B_R ^ (-(γ / 2))
  have hc_ext : 0 < c_ext := by unfold c_ext; positivity
  let s_small : ℝ := (c_Q / (2 * K_Q)) ^ (1 / β)
  have hs_small : 0 < s_small := by unfold s_small; positivity
  refine ⟨c_ext, hc_ext, fun ε hε hεR => ?_⟩
  have hε2_pos : 0 < ε / 2 := half_pos hε
  have hε2_lt : ε / 2 < TF046Ann.R N / 4 := by linarith
  have h_ex1 := hann₁ (ε / 2) hε2_pos hε2_lt s_small hs_small
  have h_ex2 := hann₂ (ε / 2) hε2_pos hε2_lt s_small hs_small
  filter_upwards [hQ_glob, h_ex1, h_ex2] with k hkQ hkex1 hkex2 x hx_ge
  have hqk : 2 * p < q k := (lt_div_iff₀ hp0).mp (by linarith [hδ_pos k])
  have hr₁ : 0 < TF046Ann.ρ p (q k) (u₁ k) x := TF049.actual_rho_pos hN hp hp2 hqk (hu₁ k) x
  have hr₂ : 0 < TF046Ann.ρ p (q k) (u₂ k) x := TF049.actual_rho_pos hN hp hp2 hqk (hu₂ k) x
  have hx_R : TF046Ann.R N ≤ ‖x‖ := by linarith
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR hx_R
  have h1s : TF046Ann.ρ p (q k) (u₁ k) x < s_small := by
    have := hkex1.2 x hx_ge
    rwa [abs_of_pos hr₁] at this
  have h2s : TF046Ann.ρ p (q k) (u₂ k) x < s_small := by
    have := hkex2.2 x hx_ge
    rwa [abs_of_pos hr₂] at this
  let s := max (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x)
  have hs_pos : 0 < s := lt_max_of_lt_left hr₁
  have hs_le : s ≤ s_small := (max_lt h1s h2s).le
  have hpow_ge : 2 * K_Q / c_Q ≤ s ^ (-β) := by
    have h1 : s_small ^ (-β) ≤ s ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos hs_pos hs_le (neg_nonpos.mpr hβ.le)
    have h2 : s_small ^ (-β) = 2 * K_Q / c_Q := by
      unfold s_small
      rw [← Real.rpow_mul (by positivity), mul_neg, one_div_mul_cancel hβ.ne',
        Real.rpow_neg_one, inv_div]
    linarith only [h1, h2]
  have hQ_half : (c_Q / 2) * s ^ (-β) ≤
      Qval (TF049.Cval N (α k) p (q k) (u₁ k)) (TF046Ann.θ N p (q k) (α k))
        (q k / p - 2) m (q k / p)
        (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x) := by
    have hK_le : K_Q ≤ (c_Q / 2) * s ^ (-β) := by
      have hmul := mul_le_mul_of_nonneg_left hpow_ge (half_pos hc_Q).le
      have hsimp : (c_Q / 2) * (2 * K_Q / c_Q) = K_Q := by field_simp [hc_Q.ne']
      linarith only [hmul, hsimp]
    have hkx : c_Q * s ^ (-β) - K_Q ≤ _ := hkQ x
    linarith only [hkx, hK_le]
  have h1_env := radial_m_envelope hm_pos
    (TF049.actual_rho_pos hN hp hp2 hqk (hu₁ k))
    (fun y z hyz => TF049.actual_rho_mono hN hp hp2 hqk (hu₁ k) hyz)
    (TF049.actual_scale_length_pos hN hp hp2 hqk (hu₁ k)).2.2.1 hx_pos
  have h2_env := radial_m_envelope hm_pos
    (TF049.actual_rho_pos hN hp hp2 hqk (hu₂ k))
    (fun y z hyz => TF049.actual_rho_mono hN hp hp2 hqk (hu₂ k) hyz)
    (TF049.actual_scale_length_pos hN hp hp2 hqk (hu₂ k)).2.2.1 hx_pos
  have hs_env : s ≤ E_env * ‖x‖ ^ (-((N : ℝ) / m)) := max_le h1_env h2_env
  have hexp_eq : (-((N : ℝ) / m)) * (-β) = γ := by
    unfold β γ m
    field_simp [hp0.ne']
  have hs_pow_ge : E_env ^ (-β) * ‖x‖ ^ γ ≤ s ^ (-β) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hs_pos hs_env (neg_nonpos.mpr hβ.le)
    rw [Real.mul_rpow hE_env.le (Real.rpow_nonneg hx_pos.le _),
      ← Real.rpow_mul hx_pos.le, hexp_eq] at h1
    exact h1
  have hnorm_comp : B_R ^ (-(γ / 2)) / wFn N γ x ≤ ‖x‖ ^ γ := by
    have hsq : 1 + ‖x‖ ^ 2 ≤ B_R * ‖x‖ ^ 2 := by
      unfold B_R
      have hR2 : (TF046Ann.R N) ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
      have h1le : 1 ≤ 1 / (TF046Ann.R N) ^ 2 * ‖x‖ ^ 2 := by
        rw [one_div_mul_eq_div, one_le_div (sq_pos_of_pos hR)]
        exact hR2
      linarith only [h1le]
    have hrp := Real.rpow_le_rpow (by positivity) hsq (half_pos hγ).le
    rw [Real.mul_rpow hB_R.le (sq_nonneg ‖x‖)] at hrp
    have h2g : (‖x‖ ^ 2) ^ (γ / 2) = ‖x‖ ^ γ := by
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx_pos.le]
      congr 1; norm_num; ring
    rw [h2g] at hrp
    unfold wFn
    rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_neg]
    have hinv : B_R ^ (-(γ / 2)) * B_R ^ (γ / 2) = 1 := by
      rw [← Real.rpow_add hB_R, neg_add_cancel, Real.rpow_zero]
    have hmul := mul_le_mul_of_nonneg_left hrp (Real.rpow_nonneg hB_R.le (-(γ / 2)))
    rw [← mul_assoc, hinv, one_mul] at hmul
    exact hmul
  have hcext_le : c_ext / wFn N γ x ≤ (c_Q / 2) * s ^ (-β) := by
    have h1 : c_ext / wFn N γ x =
        (c_Q / 2) * E_env ^ (-β) * (B_R ^ (-(γ / 2)) / wFn N γ x) := by
      unfold c_ext; ring
    rw [h1]
    calc
      (c_Q / 2) * E_env ^ (-β) * (B_R ^ (-(γ / 2)) / wFn N γ x)
        ≤ (c_Q / 2) * E_env ^ (-β) * ‖x‖ ^ γ :=
          mul_le_mul_of_nonneg_left hnorm_comp (by positivity)
      _ = (c_Q / 2) * (E_env ^ (-β) * ‖x‖ ^ γ) := by ring
      _ ≤ (c_Q / 2) * s ^ (-β) := mul_le_mul_of_nonneg_left hs_pow_ge (half_pos hc_Q).le
  exact hcext_le.trans hQ_half

private lemma off_collar_Q_interior {N : ℕ} {p : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    {α q : ℕ → ℝ} {u₁ u₂ : ℕ → TF049.X N → ℝ}
    (hα_pos : ∀ k, 0 < α k)
    (hα_tend : Tendsto α atTop (𝓝 0))
    (hδ_pos : ∀ k, 0 < q k / p - 2)
    (hδ_tend : Tendsto (fun k => q k / p - 2) atTop (𝓝 0))
    (ht_tend : Tendsto (fun k => (q k / p - 2) / α k) atTop atTop)
    (hu₁ : ∀ k, TF049.actual N (α k) p (q k) (u₁ k))
    (hu₂ : ∀ k, TF049.actual N (α k) p (q k) (u₂ k))
    (hC_rate : ∃ K_C : ℝ, 0 < K_C ∧ ∀ᶠ k in atTop,
      |TF049.Cval N (α k) p (q k) (u₁ k) - 1| ≤ K_C * α k)
    (hann₁ : ∀ ε : ℝ, 0 < ε → ε < TF046Ann.R N / 4 → ∀ η : ℝ, 0 < η →
      ∀ᶠ k in atTop,
        (∀ x : TF049.X N, ‖x‖ ≤ TF046Ann.R N - ε → |TF046Ann.ρ p (q k) (u₁ k) x - 1| < η) ∧
        (∀ x : TF049.X N, TF046Ann.R N + ε ≤ ‖x‖ → |TF046Ann.ρ p (q k) (u₁ k) x| < η))
    (hann₂ : ∀ ε : ℝ, 0 < ε → ε < TF046Ann.R N / 4 → ∀ η : ℝ, 0 < η →
      ∀ᶠ k in atTop,
        (∀ x : TF049.X N, ‖x‖ ≤ TF046Ann.R N - ε → |TF046Ann.ρ p (q k) (u₂ k) x - 1| < η) ∧
        (∀ x : TF049.X N, TF046Ann.R N + ε ≤ ‖x‖ → |TF046Ann.ρ p (q k) (u₂ k) x| < η)) :
    let m := 2 / p
    let γ := (N : ℝ) * (p - 1)
    ∃ c_in : ℝ, 0 < c_in ∧
      ∀ ε : ℝ, 0 < ε → ε < TF046Ann.R N / 4 →
        ∀ᶠ k in atTop, ∀ x : TF049.X N, ‖x‖ ≤ TF046Ann.R N - ε / 2 →
          c_in / wFn N γ x ≤
            Qval (TF049.Cval N (α k) p (q k) (u₁ k)) (TF046Ann.θ N p (q k) (α k))
              (q k / p - 2) m (q k / p)
              (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x) := by
  intro m γ
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith
  have hm1 : 1 < m := (lt_div_iff₀ hp0).mpr (by linarith)
  have hm2 : m < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm1
  let β : ℝ := 2 - m
  have hβ : 0 < β := sub_pos.mpr hm2
  have hγ : 0 < γ := mul_pos hNpos (sub_pos.mpr hp)
  let A : ℝ := m / (2 * β)
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨_, hCθ_t, hCb_div_t, hCb_t⟩ :=
    seq_param_limits hN hp hp2 hα_pos hα_tend hδ_pos hδ_tend ht_tend hC_rate
  let c_in : ℝ := (β / 4) * (1 + (TF046Ann.R N) ^ 2) ^ (-(γ / 2))
  have hc_in : 0 < c_in := by unfold c_in; positivity
  let F : ℝ × ℝ × ℝ × ℝ → ℝ := fun z =>
    z.1 * (m - 1) * (1 + z.2.2.2) ^ (-β) + z.2.1 +
    z.2.2.1 * ((1 - z.2.2.2) + Real.log (1 - z.2.2.2))
  have hF0 : F (A, -A, 1, 0) = β / 2 := by
    dsimp only [F]
    rw [add_zero, sub_zero, Real.one_rpow, Real.log_one, add_zero, mul_one, mul_one]
    unfold A β
    field_simp [hβ.ne']
    ring
  have hF_cont : ContinuousAt F (A, -A, 1, 0) := by
    unfold F
    have h1 : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => z.1) (A, -A, 1, 0) := continuousAt_fst
    have h2 : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => z.2.1) (A, -A, 1, 0) :=
      continuousAt_fst.comp continuousAt_snd
    have h3 : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.1) (A, -A, 1, 0) :=
      continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd)
    have h4 : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2) (A, -A, 1, 0) :=
      continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd)
    have hpow : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => (1 + z.2.2.2) ^ (-β)) (A, -A, 1, 0) :=
      (continuousAt_const.add h4).rpow_const (Or.inl (by norm_num))
    have hlog : ContinuousAt (fun z : ℝ × ℝ × ℝ × ℝ => Real.log (1 - z.2.2.2)) (A, -A, 1, 0) :=
      (continuousAt_const.sub h4).log (by norm_num)
    exact (((h1.mul continuousAt_const).mul hpow).add h2).add
      (h3.mul ((continuousAt_const.sub h4).add hlog))
  obtain ⟨τ₀, hτ₀_pos, hτ₀_bd⟩ := Metric.continuousAt_iff.mp hF_cont (β / 4) (by positivity)
  let τ : ℝ := min τ₀ (min (1 / 2) (min A 1))
  have hτ_pos : 0 < τ := lt_min hτ₀_pos (lt_min (by norm_num) (lt_min hA zero_lt_one))
  have hτ_le_τ0 : τ ≤ τ₀ := min_le_left _ _
  have hτ_le_half : τ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ_le_A : τ ≤ A := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ_le_1 : τ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c_in, hc_in, fun ε hε hεR => ?_⟩
  have hε2_pos : 0 < ε / 2 := half_pos hε
  have hε2_lt : ε / 2 < TF046Ann.R N / 4 := by linarith
  have h_a_ev : ∀ᶠ k in atTop,
      |TF049.Cval N (α k) p (q k) (u₁ k) * TF046Ann.θ N p (q k) (α k) / (q k / p - 2) - A| < τ := by
    filter_upwards [Metric.tendsto_nhds.mp hCθ_t τ hτ_pos] with k hk
    rwa [Real.dist_eq] at hk
  have h_d_ev : ∀ᶠ k in atTop,
      |(TF049.Cval N (α k) p (q k) (u₁ k) * (1 - TF046Ann.θ N p (q k) (α k)) - 1) /
        (q k / p - 2) - (-A)| < τ := by
    filter_upwards [Metric.tendsto_nhds.mp hCb_div_t τ hτ_pos] with k hk
    rwa [Real.dist_eq] at hk
  have h_e_ev : ∀ᶠ k in atTop,
      |TF049.Cval N (α k) p (q k) (u₁ k) * (1 - TF046Ann.θ N p (q k) (α k)) - 1| < τ := by
    filter_upwards [Metric.tendsto_nhds.mp hCb_t τ hτ_pos] with k hk
    rwa [Real.dist_eq] at hk
  have h_δ1_ev : ∀ᶠ k in atTop, q k / p - 2 ≤ 1 := by
    filter_upwards [hδ_tend.eventually (gt_mem_nhds zero_lt_one)] with k hk
    exact hk.le
  have h_in1 := hann₁ (ε / 2) hε2_pos hε2_lt (τ / 2) (half_pos hτ_pos)
  have h_in2 := hann₂ (ε / 2) hε2_pos hε2_lt (τ / 2) (half_pos hτ_pos)
  filter_upwards [h_a_ev, h_d_ev, h_e_ev, h_δ1_ev, h_in1, h_in2] with
    k hka hkd hke hkδ1 hkin1 hkin2 x hx_le
  have hqk : 2 * p < q k := (lt_div_iff₀ hp0).mp (by linarith [hδ_pos k])
  have hn2 : 2 < q k / p := by linarith [hδ_pos k]
  have hr₁ : 0 < TF046Ann.ρ p (q k) (u₁ k) x := TF049.actual_rho_pos hN hp hp2 hqk (hu₁ k) x
  have hr₂ : 0 < TF046Ann.ρ p (q k) (u₂ k) x := TF049.actual_rho_pos hN hp hp2 hqk (hu₂ k) x
  have hx_R : ‖x‖ ≤ TF046Ann.R N := by linarith
  have h1n := abs_lt.mp (hkin1.1 x hx_le)
  have h2n := abs_lt.mp (hkin2.1 x hx_le)
  let a_k := TF049.Cval N (α k) p (q k) (u₁ k) * TF046Ann.θ N p (q k) (α k) / (q k / p - 2)
  let d_k := (TF049.Cval N (α k) p (q k) (u₁ k) * (1 - TF046Ann.θ N p (q k) (α k)) - 1) /
    (q k / p - 2)
  let e_k := TF049.Cval N (α k) p (q k) (u₁ k) * (1 - TF046Ann.θ N p (q k) (α k))
  have ha_k_pos : 0 < a_k := by
    have := (abs_lt.mp hka).1
    linarith
  have he_k_pos : 0 < e_k := by
    have := (abs_lt.mp hke).1
    linarith
  have hmax_le : max (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x) ≤ 1 + τ / 2 :=
    max_le (by linarith) (by linarith)
  have hmin_ge : 1 - τ / 2 ≤ min (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x) :=
    le_min (by linarith) (by linarith)
  have h1mτ : 0 < 1 - τ / 2 := by linarith
  have ha_ge : (m - 1) * (1 + τ / 2) ^ (-β) ≤
      powSec (m - 1) (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x) := by
    have h1 : (m - 1) * (max (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x)) ^ (-β) ≤
        powSec (m - 1) (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x) := by
      simpa only [show m - 1 - 1 = -β by unfold β; ring] using
        powSec_lower_max_of_le_one (e := m - 1) hm1_pos (by linarith) hr₁ hr₂
    have h2 : (1 + τ / 2) ^ (-β) ≤
        (max (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x)) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (lt_max_of_lt_left hr₁) hmax_le (neg_nonpos.mpr hβ.le)
    exact (mul_le_mul_of_nonneg_left h2 hm1_pos.le).trans h1
  have hcn_ge : (1 - τ / 2) + Real.log (1 - τ / 2) ≤
      (powSec (q k / p - 1) (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x) - 1) /
        (q k / p - 2) := by
    have h1 := cnSec_div_ge_min_add_log hn2 hr₁ hr₂
    have hpow : 1 - τ / 2 ≤ (min (TF046Ann.ρ p (q k) (u₁ k) x)
        (TF046Ann.ρ p (q k) (u₂ k) x)) ^ (q k / p - 2) := by
      calc
        1 - τ / 2 = (1 - τ / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 - τ / 2) ^ (q k / p - 2) :=
            Real.rpow_le_rpow_of_exponent_ge h1mτ (by linarith) hkδ1
        _ ≤ (min (TF046Ann.ρ p (q k) (u₁ k) x)
            (TF046Ann.ρ p (q k) (u₂ k) x)) ^ (q k / p - 2) :=
            Real.rpow_le_rpow h1mτ.le hmin_ge (hδ_pos k).le
    have hlog : Real.log (1 - τ / 2) ≤
        Real.log (min (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x)) :=
      Real.log_le_log h1mτ hmin_ge
    linarith only [h1, hpow, hlog]
  have hQ_ge_F : F (a_k, d_k, e_k, τ / 2) ≤
      Qval (TF049.Cval N (α k) p (q k) (u₁ k)) (TF046Ann.θ N p (q k) (α k))
        (q k / p - 2) m (q k / p)
        (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x) := by
    dsimp only [F, Qval]
    have h1 := mul_le_mul_of_nonneg_left ha_ge ha_k_pos.le
    have h2 := mul_le_mul_of_nonneg_left hcn_ge he_k_pos.le
    have ha_assoc : a_k * (m - 1) * (1 + τ / 2) ^ (-β) =
        a_k * ((m - 1) * (1 + τ / 2) ^ (-β)) := by ring
    linarith only [h1, h2, ha_assoc]
  have hF_gt : β / 4 < F (a_k, d_k, e_k, τ / 2) := by
    have hdist : dist (a_k, d_k, e_k, τ / 2) (A, -A, 1, 0) < τ₀ := by
      simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
      refine ⟨hka.trans_le hτ_le_τ0, hkd.trans_le hτ_le_τ0, hke.trans_le hτ_le_τ0, ?_⟩
      rw [abs_of_pos (half_pos hτ_pos)]
      linarith
    have hbd := hτ₀_bd hdist
    rw [hF0, Real.dist_eq] at hbd
    linarith only [(abs_lt.mp hbd).1]
  have hcin_le : c_in / wFn N γ x ≤ β / 4 := by
    have hw_ge : (1 + (TF046Ann.R N) ^ 2) ^ (-(γ / 2)) ≤ wFn N γ x := by
      unfold wFn
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (by nlinarith [norm_nonneg x]) (by linarith)
    unfold c_in
    rw [div_le_iff₀ (wFn_pos x)]
    exact mul_le_mul_of_nonneg_left hw_ge (by positivity)
  exact hcin_le.trans (hF_gt.le.trans hQ_ge_F)

private lemma off_collar_Q_lower {N : ℕ} {p : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    {α q : ℕ → ℝ} {u₁ u₂ : ℕ → TF049.X N → ℝ}
    (hα_pos : ∀ k, 0 < α k)
    (hα_tend : Tendsto α atTop (𝓝 0))
    (hδ_pos : ∀ k, 0 < q k / p - 2)
    (hδ_tend : Tendsto (fun k => q k / p - 2) atTop (𝓝 0))
    (ht_tend : Tendsto (fun k => (q k / p - 2) / α k) atTop atTop)
    (hu₁ : ∀ k, TF049.actual N (α k) p (q k) (u₁ k))
    (hu₂ : ∀ k, TF049.actual N (α k) p (q k) (u₂ k))
    (hC_rate : ∃ K_C : ℝ, 0 < K_C ∧ ∀ᶠ k in atTop,
      |TF049.Cval N (α k) p (q k) (u₁ k) - 1| ≤ K_C * α k)
    (hann₁ : ∀ ε : ℝ, 0 < ε → ε < TF046Ann.R N / 4 → ∀ η : ℝ, 0 < η →
      ∀ᶠ k in atTop,
        (∀ x : TF049.X N, ‖x‖ ≤ TF046Ann.R N - ε → |TF046Ann.ρ p (q k) (u₁ k) x - 1| < η) ∧
        (∀ x : TF049.X N, TF046Ann.R N + ε ≤ ‖x‖ → |TF046Ann.ρ p (q k) (u₁ k) x| < η))
    (hann₂ : ∀ ε : ℝ, 0 < ε → ε < TF046Ann.R N / 4 → ∀ η : ℝ, 0 < η →
      ∀ᶠ k in atTop,
        (∀ x : TF049.X N, ‖x‖ ≤ TF046Ann.R N - ε → |TF046Ann.ρ p (q k) (u₂ k) x - 1| < η) ∧
        (∀ x : TF049.X N, TF046Ann.R N + ε ≤ ‖x‖ → |TF046Ann.ρ p (q k) (u₂ k) x| < η)) :
    let m := 2 / p
    let γ := (N : ℝ) * (p - 1)
    ∃ c_star : ℝ, 0 < c_star ∧
      ∀ ε : ℝ, 0 < ε → ε < TF046Ann.R N / 4 →
        ∀ᶠ k in atTop, ∀ x : TF049.X N, ε / 2 ≤ |‖x‖ - TF046Ann.R N| →
          c_star / wFn N γ x ≤
            Qval (TF049.Cval N (α k) p (q k) (u₁ k)) (TF046Ann.θ N p (q k) (α k))
              (q k / p - 2) m (q k / p)
              (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x) := by
  intro m γ
  obtain ⟨c_Q, K_Q, hc_Q, hK_Q, hQ_glob⟩ :=
    global_Q_lower hN hp hp2 hα_pos hα_tend hδ_pos hδ_tend ht_tend hu₁ hu₂ hC_rate
  obtain ⟨c_ext, hc_ext, hQ_ext⟩ :=
    off_collar_Q_exterior hN hp hp2 hc_Q hK_Q hδ_pos hu₁ hu₂ hQ_glob hann₁ hann₂
  obtain ⟨c_in, hc_in, hQ_in⟩ :=
    off_collar_Q_interior hN hp hp2 hα_pos hα_tend hδ_pos hδ_tend ht_tend hu₁ hu₂ hC_rate hann₁ hann₂
  refine ⟨min c_in c_ext, lt_min hc_in hc_ext, fun ε hε hεR => ?_⟩
  filter_upwards [hQ_in ε hε hεR, hQ_ext ε hε hεR] with k hkin hkex x hx_away
  rcases le_abs.mp hx_away with hx_far | hx_near
  · exact (div_le_div_of_nonneg_right (min_le_right _ _) (wFn_pos x).le).trans
      (hkex x (by linarith))
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) (wFn_pos x).le).trans
      (hkin x (by linarith))

/-! ### Part 5: Exterior mass, weighted low-amplitude bound, and main theorem -/

private lemma exterior_mass_small {N : ℕ} {p : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    {α q : ℕ → ℝ} {u₁ u₂ : ℕ → TF049.X N → ℝ}
    (hα_pos : ∀ k, 0 < α k)
    (hα_bd : ∀ k, α k < TF049.bound N p)
    (hα_tend : Tendsto α atTop (𝓝 0))
    (hδ_pos : ∀ k, 0 < q k / p - 2)
    (ht_tend : Tendsto (fun k => (q k / p - 2) / α k) atTop atTop)
    (hu₁ : ∀ k, TF049.actual N (α k) p (q k) (u₁ k))
    (hu₂ : ∀ k, TF049.actual N (α k) p (q k) (u₂ k))
    (htest : ∀ (χ : TF049.X N → ℝ) (A L : ℝ), 0 < A → 0 ≤ L →
      Continuous χ → (∀ x, 0 ≤ χ x) →
      (∀ x, χ x ≤ A * (1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) * (p - 1)) / 2))) →
      (∀ x y, |χ x - χ y| ≤ L * ‖x - y‖) →
      ∃ C_L : ℝ, 0 < C_L ∧
        ∀ α₀ : ℝ, 0 < α₀ → α₀ ≤ min (((N : ℝ) * (p - 1)) / 2) (TF049.bound N p / 2) →
          ∀ x : TF049.X N,
            Integrable (fun y : TF049.X N => TF049.K N α₀ (x - y) * χ y) volume ∧
            |(∫ y : TF049.X N, TF049.K N α₀ (x - y) * χ y) - χ x| ≤ C_L * α₀)
    {c_star ε e₀ : ℝ} (hc_star : 0 < c_star) (hε : 0 < ε) (he₀ : 0 < e₀)
    (hQ_off : ∀ᶠ k in atTop, ∀ x : TF049.X N, ε / 2 ≤ |‖x‖ - TF046Ann.R N| →
      c_star / wFn N ((N : ℝ) * (p - 1)) x ≤
        Qval (TF049.Cval N (α k) p (q k) (u₁ k)) (TF046Ann.θ N p (q k) (α k))
          (q k / p - 2) (2 / p) (q k / p)
          (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x)) :
    ∀ᶠ k in atTop,
      let v := fun x => TF046Ann.ρ p (q k) (u₁ k) x - TF046Ann.ρ p (q k) (u₂ k) x
      (∫ x in (TF049.collar N ε)ᶜ, |v x|) ≤ e₀ * ∫ x, |v x| := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith
  let γ : ℝ := (N : ℝ) * (p - 1)
  have hγ : 0 < γ := mul_pos hNpos (sub_pos.mpr hp)
  let χ : TF049.X N → ℝ := chiCut N γ ε
  obtain ⟨hχ_cont, hχ_nn, hχ_w, hχ_lip⟩ := chiCut_props (N := N) hγ hε
  obtain ⟨C_L, hC_L, hχ_test⟩ := htest χ 1 (γ + 2 / ε) zero_lt_one (by positivity)
    hχ_cont hχ_nn hχ_w hχ_lip
  have hα_lim : 0 < min (γ / 2) (TF049.bound N p / 2) :=
    lt_min (half_pos hγ) (half_pos (TF049.bound_pos hN hp))
  have hα_ev : ∀ᶠ k in atTop, α k ≤ min (γ / 2) (TF049.bound N p / 2) := by
    filter_upwards [hα_tend.eventually (gt_mem_nhds hα_lim)] with k hk
    exact hk.le
  have ht_ev : ∀ᶠ k in atTop, C_L / (c_star * e₀) ≤ (q k / p - 2) / α k :=
    ht_tend.eventually (Ici_mem_atTop _)
  have hcollar_meas : MeasurableSet (TF049.collar N ε) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  filter_upwards [hQ_off, hα_ev, ht_ev] with k hkQ hkα hkt
  have hqk : 2 * p < q k := (lt_div_iff₀ hp0).mp (by linarith [hδ_pos k])
  have hαN : α k < (N : ℝ) := (hα_bd k).trans_le TF049.bound_le_N
  let ρ₁ := TF046Ann.ρ p (q k) (u₁ k)
  let ρ₂ := TF046Ann.ρ p (q k) (u₂ k)
  let v : TF049.X N → ℝ := fun x => ρ₁ x - ρ₂ x
  let f : TF049.X N → ℝ := fun x => |v x|
  let Tf : TF049.X N → ℝ := fun x => ∫ y : TF049.X N, TF049.K N (α k) (x - y) * f y
  have hv_cont : Continuous v :=
    (TF049.actual_rho_cont hN hp hp2 hqk (hu₁ k)).sub
      (TF049.actual_rho_cont hN hp hp2 hqk (hu₂ k))
  have hf_int : Integrable f volume :=
    ((TF049.actual_rho_integrable hN hp hp2 hqk (hα_pos k) (hα_bd k) (hu₁ k)).sub
      (TF049.actual_rho_integrable hN hp hp2 hqk (hα_pos k) (hα_bd k) (hu₂ k))).abs
  have hsign := fun x => pointwise_sign_ineq hN hp hp2 hqk (hα_pos k) (hα_bd k) (hu₁ k) (hu₂ k) x
  have hχ_le1 : ∀ x, χ x ≤ 1 := fun x =>
    (hχ_w x).trans (by rw [one_mul]; exact wFn_le_one hγ x)
  obtain ⟨hrhs_int, hrhs_bd⟩ := lintegral_test_bound (hα_pos k) hαN zero_lt_one hC_L
    hχ_cont hχ_nn hχ_le1 hv_cont.abs (fun _ => abs_nonneg _) hf_int
    (fun x => (hsign x).1) (hχ_test (α k) (hα_pos k) hkα)
  have hlhs_int : Integrable (fun x =>
      (q k / p - 2) * c_star * (TF049.collar N ε)ᶜ.indicator f x) volume :=
    (hf_int.indicator hcollar_meas.compl).const_mul ((q k / p - 2) * c_star)
  have hpt : ∀ x, (q k / p - 2) * c_star * (TF049.collar N ε)ᶜ.indicator f x ≤
      χ x * (Tf x - f x) := by
    intro x
    have hsx : (q k / p - 2) *
        Qval (TF049.Cval N (α k) p (q k) (u₁ k)) (TF046Ann.θ N p (q k) (α k))
          (q k / p - 2) (2 / p) (q k / p) (ρ₁ x) (ρ₂ x) * f x ≤ Tf x - f x := (hsign x).2
    have hmul : χ x * ((q k / p - 2) *
        Qval (TF049.Cval N (α k) p (q k) (u₁ k)) (TF046Ann.θ N p (q k) (α k))
          (q k / p - 2) (2 / p) (q k / p) (ρ₁ x) (ρ₂ x) * f x) ≤ χ x * (Tf x - f x) :=
      mul_le_mul_of_nonneg_left hsx (hχ_nn x)
    refine le_trans ?_ hmul
    by_cases hmem : x ∈ (TF049.collar N ε)ᶜ
    · rw [Set.indicator_of_mem hmem]
      have haway : ε ≤ |‖x‖ - TF046Ann.R N| := by
        unfold TF049.collar at hmem
        simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hmem
        rcases hmem with hlo | hhi
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hχ_eq : χ x = wFn N γ x := by
        dsimp only [χ, chiCut]
        rw [cutRamp_one hε haway, mul_one]
      have hQx := hkQ x (by linarith)
      have hc_le : c_star ≤ χ x * Qval (TF049.Cval N (α k) p (q k) (u₁ k))
          (TF046Ann.θ N p (q k) (α k)) (q k / p - 2) (2 / p) (q k / p) (ρ₁ x) (ρ₂ x) := by
        rw [hχ_eq]
        have hm := mul_le_mul_of_nonneg_left hQx (wFn_pos (N := N) (γ := γ) x).le
        rwa [mul_div_cancel₀ _ (wFn_pos (N := N) (γ := γ) x).ne'] at hm
      have hmul2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc_le (hδ_pos k).le) (abs_nonneg (v x))
      have hrew : (q k / p - 2) * (χ x * Qval (TF049.Cval N (α k) p (q k) (u₁ k))
          (TF046Ann.θ N p (q k) (α k)) (q k / p - 2) (2 / p) (q k / p) (ρ₁ x) (ρ₂ x)) * f x =
          χ x * ((q k / p - 2) * Qval (TF049.Cval N (α k) p (q k) (u₁ k))
            (TF046Ann.θ N p (q k) (α k)) (q k / p - 2) (2 / p) (q k / p) (ρ₁ x) (ρ₂ x) * f x) := by
        ring
      linarith only [hmul2, hrew]
    · rw [Set.indicator_of_notMem hmem, mul_zero]
      by_cases hfar : ε / 2 ≤ |‖x‖ - TF046Ann.R N|
      · have hQx : 0 ≤ Qval (TF049.Cval N (α k) p (q k) (u₁ k))
            (TF046Ann.θ N p (q k) (α k)) (q k / p - 2) (2 / p) (q k / p) (ρ₁ x) (ρ₂ x) :=
          le_trans (div_nonneg hc_star.le (wFn_pos x).le) (hkQ x hfar)
        exact mul_nonneg (hχ_nn x) (mul_nonneg (mul_nonneg (hδ_pos k).le hQx) (abs_nonneg _))
      · have hχ0 : χ x = 0 := by
          dsimp only [χ, chiCut]
          rw [cutRamp_zero hε (le_of_not_ge hfar), mul_zero]
        rw [hχ0, zero_mul]
  have hint_le : (q k / p - 2) * c_star * (∫ x in (TF049.collar N ε)ᶜ, f x) ≤
      C_L * α k * ∫ x, f x := by
    have h1 := integral_mono hlhs_int hrhs_int hpt
    rw [integral_const_mul, integral_indicator hcollar_meas.compl] at h1
    exact h1.trans hrhs_bd
  have hM_nn : 0 ≤ ∫ x, f x := integral_nonneg fun _ => abs_nonneg _
  have hcoeff : C_L * α k ≤ (q k / p - 2) * c_star * e₀ := by
    have h2 : C_L / (c_star * e₀) * α k ≤ q k / p - 2 := by
      rwa [le_div_iff₀ (hα_pos k)] at hkt
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_pos hc_star he₀).le
    have hsimp : C_L / (c_star * e₀) * α k * (c_star * e₀) = C_L * α k := by
      field_simp [(mul_pos hc_star he₀).ne']
    linarith only [h3, hsimp]
  have hstep : (q k / p - 2) * c_star * (∫ x in (TF049.collar N ε)ᶜ, f x) ≤
      (q k / p - 2) * c_star * (e₀ * ∫ x, f x) := by
    calc
      (q k / p - 2) * c_star * (∫ x in (TF049.collar N ε)ᶜ, f x)
        ≤ C_L * α k * ∫ x, f x := hint_le
      _ ≤ ((q k / p - 2) * c_star * e₀) * ∫ x, f x := mul_le_mul_of_nonneg_right hcoeff hM_nn
      _ = (q k / p - 2) * c_star * (e₀ * ∫ x, f x) := by ring
  exact le_of_mul_le_mul_left hstep (mul_pos (hδ_pos k) hc_star)

private lemma weighted_low_amp_bound {N : ℕ} {p : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    {α q : ℕ → ℝ} {u₁ u₂ : ℕ → TF049.X N → ℝ}
    (hα_pos : ∀ k, 0 < α k)
    (hα_bd : ∀ k, α k < TF049.bound N p)
    (hα_tend : Tendsto α atTop (𝓝 0))
    (hδ_pos : ∀ k, 0 < q k / p - 2)
    (ht_tend : Tendsto (fun k => (q k / p - 2) / α k) atTop atTop)
    (hu₁ : ∀ k, TF049.actual N (α k) p (q k) (u₁ k))
    (hu₂ : ∀ k, TF049.actual N (α k) p (q k) (u₂ k))
    (htest : ∀ (χ : TF049.X N → ℝ) (A L : ℝ), 0 < A → 0 ≤ L →
      Continuous χ → (∀ x, 0 ≤ χ x) →
      (∀ x, χ x ≤ A * (1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) * (p - 1)) / 2))) →
      (∀ x y, |χ x - χ y| ≤ L * ‖x - y‖) →
      ∃ C_L : ℝ, 0 < C_L ∧
        ∀ α₀ : ℝ, 0 < α₀ → α₀ ≤ min (((N : ℝ) * (p - 1)) / 2) (TF049.bound N p / 2) →
          ∀ x : TF049.X N,
            Integrable (fun y : TF049.X N => TF049.K N α₀ (x - y) * χ y) volume ∧
            |(∫ y : TF049.X N, TF049.K N α₀ (x - y) * χ y) - χ x| ≤ C_L * α₀)
    {c_Q K_Q : ℝ} (hc_Q : 0 < c_Q) (hK_Q : 0 < K_Q)
    (hQ_glob : ∀ᶠ k in atTop, ∀ x : TF049.X N,
      let s := max (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x)
      c_Q * s ^ (-(2 - 2 / p)) - K_Q ≤
        Qval (TF049.Cval N (α k) p (q k) (u₁ k)) (TF046Ann.θ N p (q k) (α k))
          (q k / p - 2) (2 / p) (q k / p)
          (TF046Ann.ρ p (q k) (u₁ k) x) (TF046Ann.ρ p (q k) (u₂ k) x)) :
    let β := 2 - 2 / p
    let γ := (N : ℝ) * (p - 1)
    ∃ K_43 : ℝ, 0 < K_43 ∧
      ∀ᶠ k in atTop,
        let ρ₁ := TF046Ann.ρ p (q k) (u₁ k)
        let ρ₂ := TF046Ann.ρ p (q k) (u₂ k)
        let v := fun x => ρ₁ x - ρ₂ x
        Integrable (fun x => wFn N γ x * (max (ρ₁ x) (ρ₂ x)) ^ (-β) * |v x|) volume ∧
        (∫ x, wFn N γ x * (max (ρ₁ x) (ρ₂ x)) ^ (-β) * |v x|) ≤ K_43 * ∫ x, |v x| := by
  intro β γ
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith
  have hγ : 0 < γ := mul_pos hNpos (sub_pos.mpr hp)
  obtain ⟨C_w, hC_w, hw_test⟩ := htest (wFn N γ) 1 γ zero_lt_one hγ.le
    wFn_cont (fun x => (wFn_pos x).le) (fun x => by rw [one_mul]; rfl) (wFn_lipschitz hγ)
  let K_43 : ℝ := (C_w + K_Q) / c_Q
  have hK_43 : 0 < K_43 := by unfold K_43; positivity
  have hα_lim : 0 < min (γ / 2) (TF049.bound N p / 2) :=
    lt_min (half_pos hγ) (half_pos (TF049.bound_pos hN hp))
  have hα_ev : ∀ᶠ k in atTop, α k ≤ min (γ / 2) (TF049.bound N p / 2) := by
    filter_upwards [hα_tend.eventually (gt_mem_nhds hα_lim)] with k hk
    exact hk.le
  have ht_ev : ∀ᶠ k in atTop, (1 : ℝ) ≤ (q k / p - 2) / α k :=
    ht_tend.eventually (Ici_mem_atTop 1)
  refine ⟨K_43, hK_43, ?_⟩
  filter_upwards [hQ_glob, hα_ev, ht_ev] with k hkQ hkα hkt
  have hqk : 2 * p < q k := (lt_div_iff₀ hp0).mp (by linarith [hδ_pos k])
  have hαN : α k < (N : ℝ) := (hα_bd k).trans_le TF049.bound_le_N
  let ρ₁ := TF046Ann.ρ p (q k) (u₁ k)
  let ρ₂ := TF046Ann.ρ p (q k) (u₂ k)
  let v : TF049.X N → ℝ := fun x => ρ₁ x - ρ₂ x
  let f : TF049.X N → ℝ := fun x => |v x|
  let Tf : TF049.X N → ℝ := fun x => ∫ y : TF049.X N, TF049.K N (α k) (x - y) * f y
  have hρ₁_cont : Continuous ρ₁ := TF049.actual_rho_cont hN hp hp2 hqk (hu₁ k)
  have hρ₂_cont : Continuous ρ₂ := TF049.actual_rho_cont hN hp hp2 hqk (hu₂ k)
  have hρ₁_pos : ∀ x, 0 < ρ₁ x := TF049.actual_rho_pos hN hp hp2 hqk (hu₁ k)
  have hv_cont : Continuous v := hρ₁_cont.sub hρ₂_cont
  have hf_int : Integrable f volume :=
    ((TF049.actual_rho_integrable hN hp hp2 hqk (hα_pos k) (hα_bd k) (hu₁ k)).sub
      (TF049.actual_rho_integrable hN hp hp2 hqk (hα_pos k) (hα_bd k) (hu₂ k))).abs
  have hsign := fun x => pointwise_sign_ineq hN hp hp2 hqk (hα_pos k) (hα_bd k) (hu₁ k) (hu₂ k) x
  obtain ⟨hdiff_int, hdiff_bd⟩ := lintegral_test_bound (hα_pos k) hαN zero_lt_one hC_w
    wFn_cont (fun x => (wFn_pos x).le) (wFn_le_one hγ)
    hv_cont.abs (fun _ => abs_nonneg _) hf_int
    (fun x => (hsign x).1) (hw_test (α k) (hα_pos k) hkα)
  have hwf_int : Integrable (fun x => wFn N γ x * f x) volume :=
    hf_int.mono' (wFn_cont.mul hv_cont.abs).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wFn_pos x).le (abs_nonneg _))]
      exact mul_le_of_le_one_left (abs_nonneg _) (wFn_le_one hγ x))
  let G : TF049.X N → ℝ := fun x => wFn N γ x * (max (ρ₁ x) (ρ₂ x)) ^ (-β) * f x
  have hG_cont : Continuous G := by
    have hmax_cont : Continuous (fun x => max (ρ₁ x) (ρ₂ x)) := hρ₁_cont.max hρ₂_cont
    have hpow_cont : Continuous (fun x => (max (ρ₁ x) (ρ₂ x)) ^ (-β)) :=
      hmax_cont.rpow_const fun x => Or.inl (lt_max_of_lt_left (hρ₁_pos x)).ne'
    exact (wFn_cont.mul hpow_cont).mul hv_cont.abs
  have hG_nn : ∀ x, 0 ≤ G x := fun x =>
    mul_nonneg (mul_nonneg (wFn_pos x).le (Real.rpow_nonneg (le_max_of_le_left (hρ₁_pos x).le) _))
      (abs_nonneg _)
  let RHS : TF049.X N → ℝ := fun x =>
    wFn N γ x * (Tf x - f x) + (q k / p - 2) * K_Q * (wFn N γ x * f x)
  have hRHS_int : Integrable RHS volume :=
    hdiff_int.add (hwf_int.const_mul ((q k / p - 2) * K_Q))
  have hpt : ∀ x, (q k / p - 2) * c_Q * G x ≤ RHS x := by
    intro x
    have hQx := hkQ x
    have hsx := (hsign x).2
    have h1 : (q k / p - 2) * c_Q * (max (ρ₁ x) (ρ₂ x)) ^ (-β) * f x ≤
        (q k / p - 2) * Qval (TF049.Cval N (α k) p (q k) (u₁ k))
          (TF046Ann.θ N p (q k) (α k)) (q k / p - 2) (2 / p) (q k / p) (ρ₁ x) (ρ₂ x) * f x +
        (q k / p - 2) * K_Q * f x := by
      have hQ1 : c_Q * (max (ρ₁ x) (ρ₂ x)) ^ (-β) ≤
          Qval (TF049.Cval N (α k) p (q k) (u₁ k))
            (TF046Ann.θ N p (q k) (α k)) (q k / p - 2) (2 / p) (q k / p) (ρ₁ x) (ρ₂ x) + K_Q := by
        linarith only [hQx]
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ1 (hδ_pos k).le)
        (abs_nonneg (v x))
      linarith only [hm]
    have h2 : (q k / p - 2) * c_Q * (max (ρ₁ x) (ρ₂ x)) ^ (-β) * f x ≤
        (Tf x - f x) + (q k / p - 2) * K_Q * f x := by
      linarith only [h1, hsx]
    have h3 := mul_le_mul_of_nonneg_left h2 (wFn_pos (N := N) (γ := γ) x).le
    dsimp only [G, RHS]
    linarith only [h3]
  have hscG_int : Integrable (fun x => (q k / p - 2) * c_Q * G x) volume :=
    hRHS_int.mono' (hG_cont.const_mul _).aestronglyMeasurable (.of_forall fun x => by
      have hnn : 0 ≤ (q k / p - 2) * c_Q * G x :=
        mul_nonneg (mul_pos (hδ_pos k) hc_Q).le (hG_nn x)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hpt x)
  have hG_int : Integrable G volume := by
    have hinv := hscG_int.const_mul (((q k / p - 2) * c_Q)⁻¹)
    refine hinv.congr (.of_forall fun x => ?_)
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ (mul_pos (hδ_pos k) hc_Q).ne', one_mul]
  refine ⟨hG_int, ?_⟩
  have hint_le := integral_mono hscG_int hRHS_int hpt
  rw [integral_const_mul] at hint_le
  have hRHS_eq : (∫ x, RHS x) =
      (∫ x, wFn N γ x * (Tf x - f x)) + (q k / p - 2) * K_Q * ∫ x, wFn N γ x * f x := by
    dsimp only [RHS]
    rw [integral_add hdiff_int (hwf_int.const_mul _), integral_const_mul]
  have hwf_le : (∫ x, wFn N γ x * f x) ≤ ∫ x, f x :=
    integral_mono hwf_int hf_int fun x => mul_le_of_le_one_left (abs_nonneg _) (wFn_le_one hγ x)
  have hα_le_δ : α k ≤ q k / p - 2 := by
    have := (le_div_iff₀ (hα_pos k)).mp hkt
    linarith only [this]
  have hM_nn : 0 ≤ ∫ x, f x := integral_nonneg fun _ => abs_nonneg _
  have htot : (q k / p - 2) * c_Q * ∫ x, G x ≤ (q k / p - 2) * (C_w + K_Q) * ∫ x, f x := by
    have h1 : (q k / p - 2) * K_Q * ∫ x, wFn N γ x * f x ≤ (q k / p - 2) * K_Q * ∫ x, f x :=
      mul_le_mul_of_nonneg_left hwf_le (mul_pos (hδ_pos k) hK_Q).le
    have h2 : C_w * α k * ∫ x, f x ≤ (q k / p - 2) * C_w * ∫ x, f x := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_le_δ hC_w.le) hM_nn
      linarith only [hm]
    linarith only [hint_le, hRHS_eq, hdiff_bd, h1, h2]
  have hrew : (q k / p - 2) * (C_w + K_Q) * ∫ x, f x =
      (q k / p - 2) * c_Q * (K_43 * ∫ x, f x) := by
    unfold K_43
    field_simp [hc_Q.ne']
  rw [hrew] at htot
  exact le_of_mul_le_mul_left htot (mul_pos (hδ_pos k) hc_Q)

private lemma global_sign_masses_of_low_amp {N : ℕ} {α p q η : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2) (hq : 2 * p < q)
    (hα : 0 < α) (hαb : α < TF049.bound N p) (hη : 0 < η)
    {u₁ u₂ : TF049.X N → ℝ} (hu₁ : TF049.actual N α p q u₁) (hu₂ : TF049.actual N α p q u₂)
    (h1_le2 : TF046Ann.ρ p q u₁ 0 ≤ 2) (h2_le2 : TF046Ann.ρ p q u₂ 0 ≤ 2)
    (hlow : (∫ x in {x : TF049.X N | max (TF046Ann.ρ p q u₁ x) (TF046Ann.ρ p q u₂ x) ≤ η},
      |TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x|) ≤
      (1 / 2) * ∫ x, |TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x|) :
    let m := 2 / p
    let B_m := m * (2 : ℝ) ^ (m - 1)
    let v := fun x => TF046Ann.ρ p q u₁ x - TF046Ann.ρ p q u₂ x
    (η ^ (m - 1) / (4 * B_m)) * (∫ x, |v x|) ≤ (∫ x, max (v x) 0) ∧
    (η ^ (m - 1) / (4 * B_m)) * (∫ x, |v x|) ≤ (∫ x, max (-v x) 0) := by
  intro m B_m v
  have hp0 : 0 < p := by linarith
  have hm1 : 1 < m := (lt_div_iff₀ hp0).mpr (by linarith)
  have hB_m : 0 < B_m := by unfold B_m; positivity
  let a := TF046Ann.ρ p q u₁
  let b := TF046Ann.ρ p q u₂
  let vp := fun x => max (v x) 0
  let vm := fun x => max (-v x) 0
  let M := ∫ x, |v x|
  have ha_pos : ∀ x, 0 < a x := TF049.actual_rho_pos hN hp hp2 hq hu₁
  have hb_pos : ∀ x, 0 < b x := TF049.actual_rho_pos hN hp hp2 hq hu₂
  have ha_cont : Continuous a := TF049.actual_rho_cont hN hp hp2 hq hu₁
  have hb_cont : Continuous b := TF049.actual_rho_cont hN hp hp2 hq hu₂
  have ha_le2 : ∀ x, a x ≤ 2 := fun x =>
    (TF049.actual_rho_mono hN hp hp2 hq hu₁ (by simp : ‖(0 : TF049.X N)‖ ≤ ‖x‖)).trans h1_le2
  have hb_le2 : ∀ x, b x ≤ 2 := fun x =>
    (TF049.actual_rho_mono hN hp hp2 hq hu₂ (by simp : ‖(0 : TF049.X N)‖ ≤ ‖x‖)).trans h2_le2
  have hv_int : Integrable v volume :=
    (TF049.actual_rho_integrable hN hp hp2 hq hα hαb hu₁).sub
      (TF049.actual_rho_integrable hN hp hp2 hq hα hαb hu₂)
  have hv_abs_int : Integrable (fun x => |v x|) volume := hv_int.abs
  have hvp_int : Integrable vp volume := hv_int.pos_part
  have hvm_int : Integrable vm volume := hv_int.neg.pos_part
  let Am : TF049.X N → ℝ := fun x => powSec m (a x) (b x)
  have hAm_meas : Measurable Am := by
    unfold Am powSec
    refine Measurable.ite (measurableSet_eq_fun ha_cont.measurable hb_cont.measurable) ?_ ?_
    · exact measurable_const.mul (ha_cont.measurable.pow_const (m - 1))
    · exact ((ha_cont.measurable.pow_const m).sub (hb_cont.measurable.pow_const m)).div
        (ha_cont.measurable.sub hb_cont.measurable)
  have hAm_ge : ∀ x, (max (a x) (b x)) ^ (m - 1) ≤ Am x :=
    fun x => powSec_ge_max_rpow hm1 (ha_pos x) (hb_pos x)
  have hAm_le : ∀ x, Am x ≤ B_m := fun x => by
    have h1 := powSec_upper_max_of_gt_one hm1 (ha_pos x) (hb_pos x)
    have hmax : max (a x) (b x) ≤ 2 := max_le (ha_le2 x) (hb_le2 x)
    have h2 : (max (a x) (b x)) ^ (m - 1) ≤ (2 : ℝ) ^ (m - 1) :=
      Real.rpow_le_rpow (le_max_of_le_left (ha_pos x).le) hmax (sub_pos.mpr hm1).le
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  have hAm_nn : ∀ x, 0 ≤ Am x := fun x =>
    (Real.rpow_nonneg (le_max_of_le_left (ha_pos x).le) _).trans (hAm_ge x)
  have hAm_abs_int : Integrable (fun x => Am x * |v x|) volume :=
    (hv_abs_int.const_mul B_m).mono' (hAm_meas.aestronglyMeasurable.mul hv_abs_int.aestronglyMeasurable)
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hAm_nn x) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hAm_le x) (abs_nonneg _))
  have hAm_vp_int : Integrable (fun x => Am x * vp x) volume :=
    (hvp_int.const_mul B_m).mono' (hAm_meas.aestronglyMeasurable.mul hvp_int.aestronglyMeasurable)
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hAm_nn x) (le_max_right _ _))]
        exact mul_le_mul_of_nonneg_right (hAm_le x) (le_max_right _ _))
  have hAm_vm_int : Integrable (fun x => Am x * vm x) volume :=
    (hvm_int.const_mul B_m).mono' (hAm_meas.aestronglyMeasurable.mul hvm_int.aestronglyMeasurable)
      (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hAm_nn x) (le_max_right _ _))]
        exact mul_le_mul_of_nonneg_right (hAm_le x) (le_max_right _ _))
  let S_low : Set (TF049.X N) := {x : TF049.X N | max (a x) (b x) ≤ η}
  have hSlow_meas : MeasurableSet S_low :=
    measurableSet_le (ha_cont.max hb_cont).measurable measurable_const
  have hAm_abs_ge : (η ^ (m - 1) / 2) * M ≤ ∫ x, Am x * |v x| := by
    have hsplit : (∫ x in S_low, |v x|) + (∫ x in S_lowᶜ, |v x|) = M :=
      integral_add_compl hSlow_meas hv_abs_int
    have hcompl : (1 / 2) * M ≤ ∫ x in S_lowᶜ, |v x| := by linarith only [hsplit, hlow]
    calc
      (η ^ (m - 1) / 2) * M = η ^ (m - 1) * ((1 / 2) * M) := by ring
      _ ≤ η ^ (m - 1) * ∫ x in S_lowᶜ, |v x| :=
          mul_le_mul_of_nonneg_left hcompl (Real.rpow_nonneg hη.le _)
      _ = ∫ x in S_lowᶜ, η ^ (m - 1) * |v x| := (integral_const_mul _ _).symm
      _ ≤ ∫ x in S_lowᶜ, Am x * |v x| := by
          refine setIntegral_mono_on (hv_abs_int.integrableOn.const_mul _) hAm_abs_int.integrableOn
            hSlow_meas.compl fun x hx => ?_
          have hgt : η < max (a x) (b x) := lt_of_not_ge hx
          have hpow : η ^ (m - 1) ≤ (max (a x) (b x)) ^ (m - 1) :=
            Real.rpow_le_rpow hη.le hgt.le (sub_pos.mpr hm1).le
          exact mul_le_mul_of_nonneg_right (hpow.trans (hAm_ge x)) (abs_nonneg _)
      _ ≤ ∫ x, Am x * |v x| :=
          setIntegral_le_integral hAm_abs_int (.of_forall fun x => mul_nonneg (hAm_nn x) (abs_nonneg _))
  have hAm_bal : (∫ x, Am x * vp x) = ∫ x, Am x * vm x := by
    have h1 := (TF049.actual_scale_length_pos hN hp hp2 hq hu₁).2.2.1
    have h2 := (TF049.actual_scale_length_pos hN hp hp2 hq hu₂).2.2.1
    have hi1 : Integrable (fun x => (a x) ^ m) volume := integrable_of_integral_eq_one h1
    have hi2 : Integrable (fun x => (b x) ^ m) volume := integrable_of_integral_eq_one h2
    have hzero : (∫ x, ((a x) ^ m - (b x) ^ m)) = 0 := by
      rw [integral_sub hi1 hi2, h1, h2, sub_self]
    have hpt : (fun x => (a x) ^ m - (b x) ^ m) = (fun x => Am x * vp x - Am x * vm x) := by
      funext x
      have h1' := powSec_mul_sub m (a x) (b x)
      have hv_split : v x = vp x - vm x := by
        unfold vp vm
        rcases le_total (v x) 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
      change (a x) ^ m - (b x) ^ m = Am x * vp x - Am x * vm x
      rw [← h1']
      change Am x * v x = _
      rw [hv_split]; ring
    rw [hpt, integral_sub hAm_vp_int hAm_vm_int] at hzero
    linarith only [hzero]
  have hAm_sum : (∫ x, Am x * vp x) + (∫ x, Am x * vm x) = ∫ x, Am x * |v x| := by
    rw [← integral_add hAm_vp_int hAm_vm_int]
    congr 1; funext x
    have habs : |v x| = vp x + vm x := by
      unfold vp vm
      rcases le_total (v x) 0 with h | h
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    rw [habs]; ring
  constructor
  · have h1 : (η ^ (m - 1) / 4) * M ≤ ∫ x, Am x * vp x := by
      linarith only [hAm_abs_ge, hAm_bal, hAm_sum]
    have h2 : (∫ x, Am x * vp x) ≤ B_m * ∫ x, vp x := by
      rw [← integral_const_mul]
      exact integral_mono hAm_vp_int (hvp_int.const_mul B_m) fun x =>
        mul_le_mul_of_nonneg_right (hAm_le x) (le_max_right _ _)
    have h3 : (η ^ (m - 1) / 4) * M ≤ B_m * ∫ x, vp x := h1.trans h2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [h3]
  · have h1 : (η ^ (m - 1) / 4) * M ≤ ∫ x, Am x * vm x := by
      linarith only [hAm_abs_ge, hAm_bal, hAm_sum]
    have h2 : (∫ x, Am x * vm x) ≤ B_m * ∫ x, vm x := by
      rw [← integral_const_mul]
      exact integral_mono hAm_vm_int (hvm_int.const_mul B_m) fun x =>
        mul_le_mul_of_nonneg_right (hAm_le x) (le_max_right _ _)
    have h3 : (η ^ (m - 1) / 4) * M ≤ B_m * ∫ x, vm x := h1.trans h2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [h3]

theorem weighted_sign_collar_masses {N : ℕ} {p : ℝ}
    (hN : 2 ≤ N) (hp : 1 < p) (hp2 : p < 2)
    {α q : ℕ → ℝ} {u₁ u₂ : ℕ → TF049.X N → ℝ}
    (hα_pos : ∀ k, 0 < α k)
    (hα_bd : ∀ k, α k < TF049.bound N p)
    (hα_tend : Tendsto α atTop (𝓝 0))
    (hδ_pos : ∀ k, 0 < q k / p - 2)
    (hδ_tend : Tendsto (fun k => q k / p - 2) atTop (𝓝 0))
    (ht_tend : Tendsto (fun k => (q k / p - 2) / α k) atTop atTop)
    (hu₁ : ∀ k, TF049.actual N (α k) p (q k) (u₁ k))
    (hu₂ : ∀ k, TF049.actual N (α k) p (q k) (u₂ k))
    (hC_rate : ∃ K_C : ℝ, 0 < K_C ∧ ∀ᶠ k in atTop,
      |TF049.Cval N (α k) p (q k) (u₁ k) - 1| ≤ K_C * α k)
    (hH₁ : Tendsto (fun k => TF046Ann.ρ p (q k) (u₁ k) 0) atTop (𝓝 1))
    (hH₂ : Tendsto (fun k => TF046Ann.ρ p (q k) (u₂ k) 0) atTop (𝓝 1))
    (hann₁ : ∀ ε : ℝ, 0 < ε → ε < TF046Ann.R N / 4 → ∀ η : ℝ, 0 < η →
      ∀ᶠ k in atTop,
        (∀ x : TF049.X N, ‖x‖ ≤ TF046Ann.R N - ε → |TF046Ann.ρ p (q k) (u₁ k) x - 1| < η) ∧
        (∀ x : TF049.X N, TF046Ann.R N + ε ≤ ‖x‖ → |TF046Ann.ρ p (q k) (u₁ k) x| < η))
    (hann₂ : ∀ ε : ℝ, 0 < ε → ε < TF046Ann.R N / 4 → ∀ η : ℝ, 0 < η →
      ∀ᶠ k in atTop,
        (∀ x : TF049.X N, ‖x‖ ≤ TF046Ann.R N - ε → |TF046Ann.ρ p (q k) (u₂ k) x - 1| < η) ∧
        (∀ x : TF049.X N, TF046Ann.R N + ε ≤ ‖x‖ → |TF046Ann.ρ p (q k) (u₂ k) x| < η))
    (htest : ∀ (χ : TF049.X N → ℝ) (A L : ℝ), 0 < A → 0 ≤ L →
      Continuous χ → (∀ x, 0 ≤ χ x) →
      (∀ x, χ x ≤ A * (1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) * (p - 1)) / 2))) →
      (∀ x y, |χ x - χ y| ≤ L * ‖x - y‖) →
      ∃ C_L : ℝ, 0 < C_L ∧
        ∀ α₀ : ℝ, 0 < α₀ → α₀ ≤ min (((N : ℝ) * (p - 1)) / 2) (TF049.bound N p / 2) →
          ∀ x : TF049.X N,
            Integrable (fun y : TF049.X N => TF049.K N α₀ (x - y) * χ y) volume ∧
            |(∫ y : TF049.X N, TF049.K N α₀ (x - y) * χ y) - χ x| ≤ C_L * α₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ ε : ℝ, 0 < ε → ε < TF046Ann.R N / 4 →
        ∀ᶠ k in atTop,
          let v := fun x => TF046Ann.ρ p (q k) (u₁ k) x - TF046Ann.ρ p (q k) (u₂ k) x
          let vp := fun x => max (v x) 0
          let vm := fun x => max (-v x) 0
          let M := ∫ x, |v x|
          c₀ * M ≤ (∫ x in TF049.collar N ε, vp x) ∧
          c₀ * M ≤ (∫ x in TF049.collar N ε, vm x) := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp0 : 0 < p := by linarith
  let m : ℝ := 2 / p
  let β : ℝ := 2 - m
  let γ : ℝ := (N : ℝ) * (p - 1)
  have hm1 : 1 < m := (lt_div_iff₀ hp0).mpr (by linarith)
  have hm2 : m < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hβ : 0 < β := sub_pos.mpr hm2
  have hγ : 0 < γ := mul_pos hNpos (sub_pos.mpr hp)
  have hR : 0 < TF046Ann.R N := TF049.R_pos N
  obtain ⟨c_Q, K_Q, hc_Q, hK_Q, hQ_glob⟩ :=
    global_Q_lower hN hp hp2 hα_pos hα_tend hδ_pos hδ_tend ht_tend hu₁ hu₂ hC_rate
  obtain ⟨c_star, hc_star, hQ_off⟩ :=
    off_collar_Q_lower hN hp hp2 hα_pos hα_tend hδ_pos hδ_tend ht_tend hu₁ hu₂ hC_rate hann₁ hann₂
  obtain ⟨K_43, hK_43, hlow_wt⟩ :=
    weighted_low_amp_bound hN hp hp2 hα_pos hα_bd hα_tend hδ_pos ht_tend hu₁ hu₂ htest
      hc_Q hK_Q hQ_glob
  -- Wide collar W = collar N (R / 8)
  let ε_W : ℝ := TF046Ann.R N / 8
  have hε_W_pos : 0 < ε_W := by unfold ε_W; positivity
  have hε_W_lt : ε_W < TF046Ann.R N / 4 := by unfold ε_W; linarith
  let W : Set (TF049.X N) := TF049.collar N ε_W
  have hW_meas : MeasurableSet W :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  let w_min : ℝ := (1 + (9 * TF046Ann.R N / 8) ^ 2) ^ (-(γ / 2))
  have hw_min : 0 < w_min := Real.rpow_pos_of_pos (by positivity) _
  let η : ℝ := (w_min / (4 * K_43)) ^ (1 / β)
  have hη : 0 < η := by unfold η; positivity
  have hη_pow : η ^ β = w_min / (4 * K_43) := by
    unfold η
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
  let B_m : ℝ := m * (2 : ℝ) ^ (m - 1)
  have hB_m : 0 < B_m := by unfold B_m; positivity
  let c_global : ℝ := η ^ (m - 1) / (4 * B_m)
  have hc_global : 0 < c_global := by unfold c_global; positivity
  let c₀ : ℝ := c_global / 2
  have hc₀ : 0 < c₀ := half_pos hc_global
  have hW_ext := exterior_mass_small hN hp hp2 hα_pos hα_bd hα_tend hδ_pos ht_tend
    hu₁ hu₂ htest hc_star hε_W_pos (by norm_num : (0 : ℝ) < 1 / 4) (hQ_off ε_W hε_W_pos hε_W_lt)
  have hH1_le2 : ∀ᶠ k in atTop, TF046Ann.ρ p (q k) (u₁ k) 0 ≤ 2 := by
    filter_upwards [hH₁.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with k hk
    exact hk.le
  have hH2_le2 : ∀ᶠ k in atTop, TF046Ann.ρ p (q k) (u₂ k) 0 ≤ 2 := by
    filter_upwards [hH₂.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with k hk
    exact hk.le
  -- Eventual global sign mass lower bounds (independent of ε)
  have hglobal_ev : ∀ᶠ k in atTop,
      let v := fun x => TF046Ann.ρ p (q k) (u₁ k) x - TF046Ann.ρ p (q k) (u₂ k) x
      c_global * (∫ x, |v x|) ≤ (∫ x, max (v x) 0) ∧
      c_global * (∫ x, |v x|) ≤ (∫ x, max (-v x) 0) := by
    filter_upwards [hlow_wt, hW_ext, hH1_le2, hH2_le2] with k hk_wt hk_W hk1 hk2
    have hqk : 2 * p < q k := (lt_div_iff₀ hp0).mp (by linarith [hδ_pos k])
    let ρ₁ := TF046Ann.ρ p (q k) (u₁ k)
    let ρ₂ := TF046Ann.ρ p (q k) (u₂ k)
    let v : TF049.X N → ℝ := fun x => ρ₁ x - ρ₂ x
    let M : ℝ := ∫ x, |v x|
    have hv_abs_int : Integrable (fun x => |v x|) volume :=
      ((TF049.actual_rho_integrable hN hp hp2 hqk (hα_pos k) (hα_bd k) (hu₁ k)).sub
        (TF049.actual_rho_integrable hN hp hp2 hqk (hα_pos k) (hα_bd k) (hu₂ k))).abs
    have hρ₁_pos : ∀ x, 0 < ρ₁ x := TF049.actual_rho_pos hN hp hp2 hqk (hu₁ k)
    have hρ₁_cont : Continuous ρ₁ := TF049.actual_rho_cont hN hp hp2 hqk (hu₁ k)
    have hρ₂_cont : Continuous ρ₂ := TF049.actual_rho_cont hN hp hp2 hqk (hu₂ k)
    let S_low : Set (TF049.X N) := {x : TF049.X N | max (ρ₁ x) (ρ₂ x) ≤ η}
    have hSlow_meas : MeasurableSet S_low :=
      measurableSet_le (hρ₁_cont.max hρ₂_cont).measurable measurable_const
    have hW_low : (∫ x in W ∩ S_low, |v x|) ≤ (1 / 4) * M := by
      have hG_int := hk_wt.1
      have hG_bd := hk_wt.2
      have hpt : ∀ x ∈ W ∩ S_low,
          |v x| ≤ (η ^ β / w_min) * (wFn N γ x * (max (ρ₁ x) (ρ₂ x)) ^ (-β) * |v x|) := by
        intro x hx
        have hxW : ‖x‖ ≤ 9 * TF046Ann.R N / 8 := by
          have := hx.1.2
          dsimp only [ε_W] at this
          linarith
        have hw_ge : w_min ≤ wFn N γ x := by
          unfold w_min wFn
          exact Real.rpow_le_rpow_of_nonpos (by positivity)
            (by nlinarith [norm_nonneg x]) (by linarith)
        have hs_pos : 0 < max (ρ₁ x) (ρ₂ x) := lt_max_of_lt_left (hρ₁_pos x)
        have hsp_ge : η ^ (-β) ≤ (max (ρ₁ x) (ρ₂ x)) ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos hs_pos hx.2 (neg_nonpos.mpr hβ.le)
        have hprod : w_min * η ^ (-β) ≤ wFn N γ x * (max (ρ₁ x) (ρ₂ x)) ^ (-β) :=
          mul_le_mul hw_ge hsp_ge (Real.rpow_nonneg hη.le _) (wFn_pos x).le
        have hmul := mul_le_mul_of_nonneg_left hprod (div_pos (Real.rpow_pos_of_pos hη β) hw_min).le
        have h1 : (η ^ β / w_min) * (w_min * η ^ (-β)) = 1 := by
          rw [show (η ^ β / w_min) * (w_min * η ^ (-β)) =
            (w_min / w_min) * (η ^ β * η ^ (-β)) by ring,
            div_self hw_min.ne', ← Real.rpow_add hη, add_neg_cancel, Real.rpow_zero, one_mul]
        rw [h1] at hmul
        calc
          |v x| = 1 * |v x| := (one_mul _).symm
          _ ≤ ((η ^ β / w_min) * (wFn N γ x * (max (ρ₁ x) (ρ₂ x)) ^ (-β))) * |v x| :=
              mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
          _ = (η ^ β / w_min) * (wFn N γ x * (max (ρ₁ x) (ρ₂ x)) ^ (-β) * |v x|) := by ring
      calc
        (∫ x in W ∩ S_low, |v x|)
          ≤ ∫ x in W ∩ S_low, (η ^ β / w_min) * (wFn N γ x * (max (ρ₁ x) (ρ₂ x)) ^ (-β) * |v x|) :=
            setIntegral_mono_on hv_abs_int.integrableOn (hG_int.const_mul _).integrableOn
              (hW_meas.inter hSlow_meas) hpt
        _ = (η ^ β / w_min) * ∫ x in W ∩ S_low, wFn N γ x * (max (ρ₁ x) (ρ₂ x)) ^ (-β) * |v x| :=
            integral_const_mul _ _
        _ ≤ (η ^ β / w_min) * ∫ x, wFn N γ x * (max (ρ₁ x) (ρ₂ x)) ^ (-β) * |v x| :=
            mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hG_int (.of_forall fun x =>
                mul_nonneg (mul_nonneg (wFn_pos x).le
                  (Real.rpow_nonneg (le_max_of_le_left (hρ₁_pos x).le) _)) (abs_nonneg _)))
              (by positivity)
        _ ≤ (η ^ β / w_min) * (K_43 * M) :=
            mul_le_mul_of_nonneg_left hG_bd (by positivity)
        _ = (1 / 4) * M := by
            rw [hη_pow]
            field_simp [hw_min.ne', hK_43.ne']
    have hlow_half : (∫ x in S_low, |v x|) ≤ (1 / 2) * M := by
      have hunion : S_low = (W ∩ S_low) ∪ (Wᶜ ∩ S_low) := by
        rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
      have hdisj : Disjoint (W ∩ S_low) (Wᶜ ∩ S_low) :=
        disjoint_compl_right.mono inter_subset_left inter_subset_left
      have hsplit : (∫ x in S_low, |v x|) =
          (∫ x in W ∩ S_low, |v x|) + ∫ x in Wᶜ ∩ S_low, |v x| := by
        conv_lhs => rw [hunion]
        exact setIntegral_union hdisj (hW_meas.compl.inter hSlow_meas)
          hv_abs_int.integrableOn hv_abs_int.integrableOn
      have hWc_le : (∫ x in Wᶜ ∩ S_low, |v x|) ≤ ∫ x in Wᶜ, |v x| := by
        have hWcu : Wᶜ = (Wᶜ ∩ S_low) ∪ (Wᶜ ∩ S_lowᶜ) := by
          rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
        have hWc_disj : Disjoint (Wᶜ ∩ S_low) (Wᶜ ∩ S_lowᶜ) :=
          disjoint_compl_right.mono inter_subset_right inter_subset_right
        have hWc_split : (∫ x in Wᶜ, |v x|) =
            (∫ x in Wᶜ ∩ S_low, |v x|) + ∫ x in Wᶜ ∩ S_lowᶜ, |v x| := by
          conv_lhs => rw [hWcu]
          exact setIntegral_union hWc_disj (hW_meas.compl.inter hSlow_meas.compl)
            hv_abs_int.integrableOn hv_abs_int.integrableOn
        have hnn : 0 ≤ ∫ x in Wᶜ ∩ S_lowᶜ, |v x| :=
          setIntegral_nonneg (hW_meas.compl.inter hSlow_meas.compl) fun _ _ => abs_nonneg _
        linarith only [hWc_split, hnn]
      linarith only [hsplit, hW_low, hWc_le, hk_W]
    exact global_sign_masses_of_low_amp hN hp hp2 hqk (hα_pos k) (hα_bd k) hη
      (hu₁ k) (hu₂ k) hk1 hk2 hlow_half
  -- Finish for any thin collar ε ∈ (0, R / 4)
  refine ⟨c₀, hc₀, fun ε hε hεR => ?_⟩
  have hcollar_meas : MeasurableSet (TF049.collar N ε) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hext_ε := exterior_mass_small hN hp hp2 hα_pos hα_bd hα_tend hδ_pos ht_tend
    hu₁ hu₂ htest hc_star hε hc₀ (hQ_off ε hε hεR)
  filter_upwards [hglobal_ev, hext_ε] with k hk_glob hk_ext
  have hqk : 2 * p < q k := (lt_div_iff₀ hp0).mp (by linarith [hδ_pos k])
  let v := fun x => TF046Ann.ρ p (q k) (u₁ k) x - TF046Ann.ρ p (q k) (u₂ k) x
  let vp := fun x => max (v x) 0
  let vm := fun x => max (-v x) 0
  have hv_int : Integrable v volume :=
    (TF049.actual_rho_integrable hN hp hp2 hqk (hα_pos k) (hα_bd k) (hu₁ k)).sub
      (TF049.actual_rho_integrable hN hp hp2 hqk (hα_pos k) (hα_bd k) (hu₂ k))
  have hv_abs_int : Integrable (fun x => |v x|) volume := hv_int.abs
  have hvp_int : Integrable vp volume := hv_int.pos_part
  have hvm_int : Integrable vm volume := hv_int.neg.pos_part
  constructor
  · have hsp : (∫ x in TF049.collar N ε, vp x) + (∫ x in (TF049.collar N ε)ᶜ, vp x) =
        ∫ x, vp x := integral_add_compl hcollar_meas hvp_int
    have hle : (∫ x in (TF049.collar N ε)ᶜ, vp x) ≤ ∫ x in (TF049.collar N ε)ᶜ, |v x| :=
      setIntegral_mono_on hvp_int.integrableOn hv_abs_int.integrableOn hcollar_meas.compl
        fun x _ => max_le (le_abs_self _) (abs_nonneg _)
    change c₀ * (∫ x, |v x|) ≤ ∫ x in TF049.collar N ε, vp x
    unfold c₀ at *
    linarith only [hsp, hle, hk_ext, hk_glob.1]
  · have hsp : (∫ x in TF049.collar N ε, vm x) + (∫ x in (TF049.collar N ε)ᶜ, vm x) =
        ∫ x, vm x := integral_add_compl hcollar_meas hvm_int
    have hle : (∫ x in (TF049.collar N ε)ᶜ, vm x) ≤ ∫ x in (TF049.collar N ε)ᶜ, |v x| :=
      setIntegral_mono_on hvm_int.integrableOn hv_abs_int.integrableOn hcollar_meas.compl
        fun x _ => max_le (neg_le_abs _) (abs_nonneg _)
    change c₀ * (∫ x, |v x|) ≤ ∫ x in TF049.collar N ε, vm x
    unfold c₀ at *
    linarith only [hsp, hle, hk_ext, hk_glob.2]

end TF054
end
