import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APBiasProduct
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitSumPairs
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeanSum

/-! Sum the projection error uniformly in both short variables. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Filter
namespace Bias


open TDAP.Complete.Frame
variable {x M N Q c b n m q w : ℕ} {a : ℤ} {S r : ℝ}

theorem long_over_mod (p : Pad x M N Q c b a) : Q * L x^50000 ≤ (M:ℝ) := by
  have h : 1 ≤ (x:ℝ) := by exact_mod_cast (by have := p.box.hx;omega : 1 ≤ x)
  have hp := zero_lt_one.trans_le h
  have hl := p.lone
  have hpN : 0 < (N:ℝ) := by exact_mod_cast p.box.hn
  apply le_of_mul_le_mul_right _ hpN
  refine le_trans ?_ p.box.lo
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul p.near.2 p.box.nhi
    (by positivity) (by positivity)) (by positivity)).trans ?_
  rw [le_div_iff₀ (by positivity),Real.sqrt_eq_rpow,l_pow,l_pow,l_pow,
    ← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp]
  refine le_trans (Real.rpow_le_rpow_of_exponent_le h ?_) (Real.rpow_one _).le
  norm_num

theorem band_le (Q q : ℕ) (S r : ℝ) : ‖band Q S r q‖ ≤ 1 := cut_norm _ _ _

theorem band_pair (Q q w : ℕ) (S r : ℝ) :
    ‖band Q S r q * band Q S r w‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (band_le ..)).trans (band_le ..)

private theorem scalar {U R Y : ℝ} (hU : 100 ≤ U) (hR : 0 < R)
    (h : R * U^50000 ≤ Y) : (2*R)*(2*R)*(U^20010/R) ≤ Y / U^10000 := by
  have hu : 1 ≤ U := by linarith
  have hu' := zero_lt_one.trans_le hu
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h
  calc
    _ = R * (4 * U^30010) := by field_simp; ring
    _ ≤ R * (U * U^30010) := by gcongr; linarith
    _ ≤ _ := by
      rw [← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by decide)) hR.le

def cumul (M Q c b n m z : ℕ) (a : ℤ) (S r : ℝ) : ℂ :=
  ∑ u ∈ Frame.units Q c b n m a,
    band Q S r u.1 * band Q S r u.2 * corr M z a n m u.1 u.2

theorem cumul_le : ∀ᶠ x : ℕ in atTop, ∀ {M N Q c b n m : ℕ} {a : ℤ} {S r : ℝ},
    Pad x M N Q c b a → ‖cumul M Q c b n m (Z x) a S r‖ ≤
    ‖total M Q c b n m a S r‖ + M / L x^10000 := by
  filter_upwards [diff_bound] with x h
  intro M N Q c b n m a S r p
  have hQ := (p.near.bounds p.box.hx).1
  have hh : (0:ℝ) < Q := by exact_mod_cast hQ
  have hl : 0 ≤ L x := zero_le_one.trans p.lone
  rw [add_comm]
  refine (norm_le_norm_sub_add _ (total M Q c b n m a S r)).trans
    (add_le_add_left ?_ _)
  rw [cumul,total,← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  refine le_trans (sum_le_card_nsmul _ _ (L x^20010/(Q:ℝ)) ?_) ?_
  · intro u hu
    obtain ⟨hu,hn,hm,-⟩ := mem_filter.mp hu
    obtain ⟨hq,hw⟩ := mem_product.mp hu
    rw [weighted,← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (band_pair ..)).trans
      (h p.box.hx p.box.hm p.near hq hw hn hm)
  rw [nsmul_eq_mul]
  refine le_trans ?_ (scalar p.large hh (long_over_mod p))
  have hj : (Icc Q (2*Q)).card ≤ 2*Q := by rw [Nat.card_Icc];omega
  have hi := card_le_card (show Frame.units Q c b n m a ⊆
    Icc Q (2*Q) ×ˢ Icc Q (2*Q) from filter_subset _ _)
  rw [card_product] at hi
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi.trans (Nat.mul_le_mul hj hj))
    (by positivity)

private theorem cost_sum {U H Y R : ℝ} (hU : 100 ≤ U)
    (hY : 0 ≤ Y) (hH : 0 ≤ H) (hR : 0 ≤ R) (hr : R ≤ H) :
    Y * H^2 / U^9990 + R * (R * (Y / U^10000)) ≤ Y * H^2 / U^9989 := by
  have hu : 1 ≤ U := by linarith
  have hu' := zero_lt_one.trans_le hu
  have hb : 0 ≤ Y * H^2 / U^9990 := by positivity
  have hc : R * (R * (Y / U^10000)) ≤ Y * H^2 / U^9990 := by
    calc
      _ ≤ H * (H * (Y / U^10000)) := by gcongr
      _ = Y * H^2 / U^10000 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hu (by decide))
  calc
    _ ≤ U * (Y * H^2 / U^9990) :=
      (show _ ≤ 2 * (Y * H^2 / U^9990) by linarith).trans
        (mul_le_mul_of_nonneg_right (by linarith) hb)
    _ = _ := by field_simp

theorem cumul_sum : ∀ᶠ x : ℕ in atTop, ∀ {M N Q c b : ℕ} {a : ℤ},
    Pad x M N Q c b a → ∀ {A : Finset ℕ}, (∀ n ∈ A, Short N c a n) →
    ∀ {S r : ℝ}, 1 ≤ S → S ≤ P x → r ≤ 2 →
    (∑ n ∈ A, ∑ m ∈ A, ‖cumul M Q c b n m (Z x) a S r‖) ≤
    M * (N:ℝ)^2 / L x^9989 := by
  filter_upwards [cumul_le,total_sum] with x h ht
  intro M N Q c b a p A hA S r hs hS hr
  have ha : A ⊆ Icc 1 N := fun n hn => mem_Icc.mpr
    ⟨le_trans (by decide) (p.nlarge (hA n hn)),(hA n hn).hi⟩
  refine le_trans (sum_le_sum fun n _ => sum_le_sum fun m _ => h p) ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact (add_le_add_left (ht p hA hs hS hr) _).trans
    (cost_sum p.large (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (MeanSum.card_bound ha))

end Bias

end TDAP.Complete
end
