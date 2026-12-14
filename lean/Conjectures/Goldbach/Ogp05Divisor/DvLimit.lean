import Conjectures.Goldbach.Ogp05Divisor.DvWeight
import Conjectures.Goldbach.Ogp05Divisor.DvSBounds
import Conjectures.Goldbach.Ogp05Divisor.DvPMask

open Finset Real Filter GaussianChen GaussDisk Dv05Aux
open scoped Classical
noncomputable section
namespace Dv05

lemma count_pos {X : ℕ} (hx : 10000 ≤ X) : 0 < ((As05.S X).card:ℝ) :=
  lt_of_lt_of_le (by exact_mod_cast (show (0:ℕ) < X by omega)) (As05.S_lower hx)

lemma weighted_zero (X k : ℕ) :
    weighted X k 0 = (↑((∑ w ∈ As05.S X, mask k (As05.Z w)) /
      ((As05.S X).card:ℝ)) : ℂ) := by
  simp [weighted,osc,phase]

lemma rho_close :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k → ∀ᶠ X : ℕ in atTop,
      |density X - rho k| ≤ C / k := by
  obtain ⟨C,hC,h⟩ := mask_cost
  refine ⟨C + 1080, by positivity, ?_⟩
  intro k hk
  filter_upwards [approx_weight,eventually_ge_atTop 10000,p_v_lim.eventually
    (eventually_ge_atTop (k:ℝ))] with X hw hx hv
  have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hs := count_pos hx
  have h₀ := hw k (by omega) (by linarith) 0 (by norm_num)
  rw [weighted_zero,show predictor X k 0 = 1 by simp [predictor,phase],mul_one,
    ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs] at h₀
  rw [add_div]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ (h₀.trans
    (div_le_div_of_nonneg_left (by norm_num) hk' hv)))
  rw [density, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  refine (abs_sum_le_sum_abs ..).trans ((h X k hx hk).trans_eq ?_)
  ring

/-- A cluster point of the odd-part matching frequencies is within C/k
of the periodic average at every cutoff k. -/
theorem constant_exists :
    ∃ c C : ℝ, 0 < c ∧ c < 1 ∧ 0 < C ∧ ∀ k : ℕ, 2 ≤ k → |rho k - c| ≤ C/k := by
  obtain ⟨ε,hε,he⟩ := bounds
  obtain ⟨C,hc,h⟩ := rho_close
  obtain ⟨c,hc',φ,hφ,hlim⟩ := (isCompact_Icc (a:=ε) (b:=1-ε)).tendsto_subseq'
    (x:=density) he.frequently
  refine ⟨c,C,hε.trans_le hc'.1,lt_of_le_of_lt hc'.2 (by linarith),hc,?_⟩
  intro k hk
  rw [abs_sub_comm]
  exact le_of_tendsto (hlim.sub_const (rho k)).abs (hφ.tendsto_atTop.eventually (h k hk))

end Dv05
