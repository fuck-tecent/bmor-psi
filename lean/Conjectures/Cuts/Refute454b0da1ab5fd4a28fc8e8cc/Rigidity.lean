import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigProject
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigWeight
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigScale
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigSpike
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigNormal

namespace TFI.Rig

variable {q : ℕ} [Fact q.Prime] {a : ZMod q} {t r μ H : ℝ} {g C : ZMod q → ℝ}

theorem Normal.nrm_bound (h : Normal a t r g) (hq : 10^12 ≤ q) (h8 : q % 8 = 3)
    (hb : 1000 * (q:ℝ) * r ≤ 1) : nrm g ^ 2 ≤ 121 * (q:ℝ) * r ^ 2 := by
  have hy : (10:ℝ)^6 ≤ Real.sqrt q := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity), ← pow_mul]
    exact_mod_cast hq
  refine scale_bound hy (Real.sq_sqrt (by positivity)) (nrm_nonneg g) h.pos hb
    h.coarse h.norm_R (h.spike_bound h8) ?_
  intro ht hv
  by_cases ha : a = 0
  · exact Or.inl (h.miss0 ha)
  right
  refine (h.weight h8 ha).trans ?_
  have hg := mul_le_mul_of_nonneg_left h.miss (show 0 ≤ 2 * (q:ℝ) + 8 by positivity)
  have hp := mul_le_mul_of_nonneg_left (h.projection hq h8 ha ht hv)
    (show 0 ≤ 2 * |t| by positivity)
  linarith only [hg,hp]

theorem Data.large (h : Data a μ H C) (hq : 10^12 ≤ q) (h8 : q % 8 = 3)
    (hb : 1000 * (q:ℝ) * H ≤ μ ^ 2) :
    (∑ z, G a μ C z ^ 2) ≤ 121 * (q:ℝ) * (H / μ) ^ 2 := by
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one h.one
  have hm : 0 < μ := by
    have hp : 0 < μ^2 := lt_of_lt_of_le (by positivity) hb
    exact lt_of_le_of_ne h.mu (by intro h0; rw [← h0] at hp; norm_num at hp)
  have hr : 1000 * (q:ℝ) * (H/μ^2) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
    exact hb
  have he := (h.normalize h8 hm).nrm_bound hq h8 hr
  simp only [nrm_sq, div_pow, ← Finset.sum_div] at he
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < μ^2)).mp
  refine he.trans_eq ?_
  field_simp

theorem Data.small (h : Data a μ H C) (hq : 10^12 ≤ q) (h8 : q % 8 = 3) :
    (∑ z, G a μ C z ^ 2) ≤ 10000 * (q:ℝ) * H := by
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one h.one
  have hh := mul_le_mul_of_nonneg_right hq' hH.le
  by_cases hb : 1000 * (q:ℝ) * H ≤ μ ^ 2
  · refine (h.large hq h8 hb).trans ?_
    have hm : 0 < μ^2 := lt_of_lt_of_le (by positivity) hb
    have hs : (H/μ)^2 ≤ H := by
      rw [div_pow, div_le_iff₀ hm, pow_two H]
      exact mul_le_mul_of_nonneg_left (by linarith only [hh, hH, hb]) hH.le
    exact mul_le_mul (by linarith : 121 * (q:ℝ) ≤ 10000 * q) hs (sq_nonneg _)
      (by positivity)
  · refine (h.rough h8).trans ?_
    linarith only [hb, hh, hH]

end TFI.Rig
