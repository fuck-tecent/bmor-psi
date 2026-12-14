import Conjectures.Goldbach.Ogp05Divisor.AdALift
import Conjectures.Goldbach.Anon05Sign.AsSMedium
import Conjectures.Goldbach.Anon05Sign.AsHigh

open Finset Real Filter GaussianChen GaussDisk As05
open scoped Classical ComplexConjugate
noncomputable section
namespace Dv05Aux
namespace Repel

lemma lifted_freq {X Y : ℝ} (m : ℤ) (t : ℝ) (hm : (|m|:ℝ) ≤ X) (ht : |t| ≤ X)
    (hx : 3*10^12 ≤ X) (hl : 1 ≤ log X) (he : 2 ≤ log X ^ (0.003995:ℝ))
    (hy : exp (log X ^ (1-0.001:ℝ)) ≤ Y) {k : ℕ} (hk : (k:ℝ) ≤ 10^12) :
    ‖freq (k*m) (k*t)‖ ≤ exp ((log Y)^(1.005:ℝ)) := by
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < log X := by linarith
  have hl' := log_le_log (exp_pos _) hy
  rw [log_exp] at hl'
  have h₁ : 2 * log X ≤ (log Y)^(1.005:ℝ) := by
    refine (mul_le_mul_of_nonneg_right he hl0.le).trans ?_
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hl' (by norm_num : (0:ℝ) ≤ 1.005))
    rw [← Real.rpow_mul hl0.le,show (1-0.001:ℝ)*1.005 = 0.003995+1 by norm_num,
      Real.rpow_add hl0,Real.rpow_one]
  refine le_trans ?_ (exp_le_exp.mpr h₁)
  rw [two_mul, exp_add, exp_log hx0]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_intCast, Complex.norm_I, mul_one,abs_mul,Int.cast_mul,Int.cast_natCast,
    abs_mul, Nat.abs_cast, Complex.norm_ofNat]
  have hm' : (k:ℝ)*(|m|:ℝ) ≤ 10^12 * X := mul_le_mul hk hm (abs_nonneg _) (by positivity)
  have ht' : (k:ℝ)*|t| ≤ 10^12 * X := mul_le_mul hk ht (abs_nonneg _) (by positivity)
  linarith only [hm',ht',mul_le_mul_of_nonneg_right hx hx0.le]

lemma skip_small {q : G} {χ : Fn} {m : ℤ} {t X Y : ℝ}
    (h : Twist q χ m) (hq : N q ≤ log X) (hm : (|m|:ℝ) ≤ X) (ht : |t| ≤ X)
    (ht' : ¬ (m = 0 ∧ |t| ≤ log X ^ 10))
    (hx : 3*10^12 ≤ X) (hl : 1 ≤ log X) (he : 2 ≤ log X ^ (0.003995:ℝ))
    (hy : exp (log X ^ (1-0.001:ℝ)) ≤ Y) (hy' : Y ≤ X)
    (hM : AsMiddleAt Y) (hH : AsHighAt Y) {k : ℕ} (hk : 0 < k) (hk' : (k:ℝ) ≤ 10^12) :
    ‖∑ z ∈ (disk Y).erase 0, wave (fun z => χ z ^ k) (k*m) (k*t) z‖ <
      Y / log X ^ 2 := by
  obtain ⟨ha,_,hc,hd⟩ := range_comp (by linarith : 6 ≤ X) hl he hy hy'
  refine lt_of_lt_of_le ?_ hd
  rcases le_total ‖freq (k*m) (k*t)‖ (Y^(1/4:ℝ)) with hm'|hm'
  · refine hM q _ _ _ (lift_twist h hk) (hq.trans ha) hm' ?_
    by_cases h0 : m = 0
    · right
      have hg : log X^10 < |t| := lt_of_not_ge (fun hle => ht' ⟨h0,hle⟩)
      rw [abs_mul,Nat.abs_cast]
      exact (hc.trans hg.le).trans (le_mul_of_one_le_left (abs_nonneg t)
        (by exact_mod_cast (show 1 ≤ k by omega)))
    · exact Or.inl (mul_ne_zero (by exact_mod_cast hk.ne') h0)
  · exact hH q _ _ _ (lift_twist h hk) (hq.trans ha) hm' (lifted_freq m t hm ht hx hl he hy hk')

theorem big :
    ∀ᶠ X : ℝ in atTop, ∀ (q : G) (χ : Fn) (m : ℤ) (t u : ℝ),
      Twist q χ m → N q ≤ log X → (|m|:ℝ) ≤ X → |t| ≤ X →
      ¬ (m = 0 ∧ |t| ≤ log X ^ 10) →
      (1/10^50) * log (log X) ≤ B2.twistLoss X (F u) 0 χ m t := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (As05.medium.and As05.high)
  have hh := asLarge (by norm_num : (0:ℝ) < 0.001) (by norm_num)
  have ht := tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1-0.001)).comp tendsto_log_atTop)
  have he := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.003995)).comp tendsto_log_atTop
  filter_upwards [p_mass,hh,ht.eventually (eventually_ge_atTop T),
    he.eventually (eventually_ge_atTop 2),eventually_ge_atTop (3*10^12:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hs hh' hT' he' hx hl
  intro q χ m t u h hq hm ht' hu
  obtain ⟨k,hk,hk',hz⟩ := near u
  by_contra! hbad
  have hc := lift_cost (by linarith : 0 ≤ X) hs h hk hk' hz hbad.le (log_nonneg hl)
  have hw := lift_twist h hk
  obtain ⟨Y,hy,hy',hY⟩ := hh' _ (wave_bound hw (k*t)) (wave_mul hw (k*t))
    (fun _ hu => wave_units hw (k*t) hu) hc
  obtain ⟨hM,hH⟩ := hT Y (le_trans hT' hy)
  exact hY.not_gt (skip_small h hq hm ht' hu hx hl he' hy hy' hM hH hk hk')

end Repel
end Dv05Aux
