import Conjectures.Tfc.Tf074.Base
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/
open TF075Prior TF075Prior.TfcTf000 TF075Prior.Scout072 MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Near75
variable {a p q : ℕ → ℝ} {v : ℕ → X → ℝ} {m : X → ℝ}

/- The moment argument follows team109, Tf024.PeakFloor, here with a fixed bound. -/
lemma ratio_peak {r s t : ℝ} (ha : 0.99 ≤ r ∧ r ≤ 1.01) (hp : 1.49 ≤ s ∧ s ≤ 1.51)
    (hq : 10 ≤ t) :
    ((1:ℝ)/2)^(t-2) < (3*(s-1)-r)/(3+r-6*s/t) := by
  have h1 : 6*s/t < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have h2 : 0 < 6*s/t := div_pos (by linarith) (by linarith)
  have h3 : 0 < 3+r-6*s/t := by linarith
  apply lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    (show (8:ℝ) ≤ t-2 by linarith))
  rw [lt_div_iff₀ h3]
  norm_num
  linarith

lemma Profiles.pos_peak (h : Profiles a p q v) (n : ℕ) : 1/2 < v n 0 := by
  by_contra! hlow
  have hq : 2 < q n := by linarith [h.qb n]
  have hp : 1 < p n := by linarith [(h.pb n).1]
  have hq0 : 0 < q n := by linarith
  have sol := (h.gr n).isSolution
  have hi := sol.1.2.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
  have hA := sol.1.massL2_pos sol.2.2.1
  have hm : ∀ᵐ x ∂lebesgue 3, |v n x| ≤ 1/2 := by
    filter_upwards [h.peak n] with x hx
    rw [abs_of_pos (h.pos n x)]
    exact hx.trans hlow
  have hb := HardCap.peak_dominates_moment (u := v n) hq hm
    (by simpa only [Real.norm_eq_abs] using sol.1.1.integrable_norm_pow (by norm_num : (2:ℕ)≠0))
    (by simpa [Real.norm_eq_abs,ENNReal.toReal_ofReal hq0.le] using hi)
  change localLq (q n) (v n) ≤ ((1:ℝ)/2)^(q n-2)*massL2 (v n) at hb
  have he := HardCap.ground_moment_ratio (h.gr n) hp (show 1 < q n by linarith)
  norm_num [cfg75] at he
  rw [he] at hb
  exact (ratio_peak (h.ab n) (h.pb n) (h.qb n)).not_ge (le_of_mul_le_mul_right hb hA)

lemma jac_under {r s : ℝ} {w W : X → ℝ} (hc : under m (coef r s w)) (hw : Continuous W)
    (hb : ∀ x, |W x| ≤ 1) : under m (fun y => coef r s w y * W y) := by
  refine ⟨hc.1.mul hw.aestronglyMeasurable, ?_⟩
  filter_upwards [hc.2] with y hy
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hb y)).trans hy

end Near75
