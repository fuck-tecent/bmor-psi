import Conjectures.Goldbach.RefinedChenCount17693.DuetCoverCount
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenCoverLoss
import Conjectures.Goldbach.RefinedChenCount17693.WangBaseDensity

/-!
# Switched ordered pairs for the finer exponent target

SPDX-License-Identifier: Apache-2.0
The normalizations H and sing are those of Goldbach-Proofs,
PortWangSieveS1BaseCountLowerPremise/Prefixes.lean (Apache-2.0).
-/
noncomputable section
namespace DuetMass
open Finset Filter
open ChenMass.Bins (Good height R box_loss good_eventually level_tendsto)
open scoped Classical
namespace Bins
variable {k N : ℕ} (h : Good k N) (he : Even N)

private theorem sum_hits (hu : ∀ B : DuetBox.Box k N,
    (B.hits.card : ℝ) ≤ B.rate * WangSieve.sing N * (B.pool.card:ℝ) / Real.log N +
      height k / (R k)^20) :
    ∑ i : Cell k N, ((box h he i).hits.card:ℝ) ≤
      (∑ i : Cell k N, (box h he i).rate * ((box h he i).pool.card:ℝ)) *
        (WangSieve.sing N / Real.log N) +
      (Fintype.card (Cell k N):ℝ) * (height k / (R k)^20) := by
  have hl : (Fintype.card (Cell k N):ℝ) * (height k / (R k)^20) =
      ∑ _i : Cell k N, height k / (R k)^20 := by rw [sum_const,card_univ,nsmul_eq_mul]
  rw [hl,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => (hu (box h he i)).trans_eq ?_
  ring

private theorem mass_arithmetic {p b : ℝ} (hlog : 0 < Real.log (N:ℝ))
    (hp : ((pool N).card:ℝ) ≤ p * (N:ℝ) / Real.log N)
    (hb : ((belt N).card:ℝ) ≤ b * (N:ℝ) / Real.log N) :
    709/100 * ((pool N).card:ℝ) + 4/10 * ((belt N).card:ℝ) ≤
      (709/100 * p + 4/10 * b) * (N:ℝ) / Real.log N := by
  have hp' := (le_div_iff₀ hlog).mp hp
  have hb' := (le_div_iff₀ hlog).mp hb
  apply (le_div_iff₀ hlog).mpr
  linarith only [hp',hb']

include h he in
theorem switched_at {p b c : ℝ} (hu : ∀ B : DuetBox.Box k N,
    (B.hits.card : ℝ) ≤ B.rate * WangSieve.sing N * (B.pool.card:ℝ) / Real.log N +
      height k / (R k)^20)
    (hp : ((pool N).card:ℝ) ≤ p * (N:ℝ) / Real.log N)
    (hb : ((belt N).card:ℝ) ≤ b * (N:ℝ) / Real.log N)
    (hc : 709/100 * p + 4/10 * b + 4/50000 ≤ c) :
    ((switched N).card:ℝ) ≤ c * WangSieve.H N := by
  have hs : 0 ≤ WangSieve.sing N := (by norm_num : (0:ℝ) ≤ 1/2).trans (WangSieve.sing_half N)
  have hm := mul_le_mul_of_nonneg_right
    ((weighted_pool h he).trans (mass_arithmetic h.logpos hp hb)) (div_nonneg hs h.logpos.le)
  have hr := (switched_count h he).trans
    (add_le_add ((sum_hits h he hu).trans (add_le_add hm (box_loss h (cell_card k N))))
      (edge_loss h))
  have hhalf := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (WangSieve.sing_half N) h.npos.le)
    (sq_nonneg (Real.log (N:ℝ)))
  have hH : 0 ≤ WangSieve.H N :=
    div_nonneg (mul_nonneg hs h.npos.le) (sq_nonneg _)
  refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hc hH))
  unfold WangSieve.H
  rw [sq] at hhalf ⊢
  simp only [div_eq_mul_inv,mul_inv_rev] at hhalf ⊢
  linarith only [hhalf]

end Bins

/-- The main term and both error budgets add up to 4.04953. -/
theorem switched_bound_of_upper
    (hu : DuetBox.Upper WangSieve.sing)
    (hpool : ∀ᶠ N : ℕ in atTop,
      ((pool N).card:ℝ) ≤ (565/1000)*(N:ℝ)/Real.log N)
    (hbelt : ∀ᶠ N : ℕ in atTop,
      ((belt N).card:ℝ) ≤ (109/1000)*(N:ℝ)/Real.log N) :
    ∀ᶠ N : ℕ in atTop, Even N → ((switched N).card:ℝ) ≤
      (4050/1000:ℝ) * WangSieve.H N := by
  filter_upwards [good_eventually,level_tendsto.eventually hu,
    hpool,hbelt] with N h hbox hp hb he
  exact Bins.switched_at h he (hbox N) hp hb (by norm_num)

end DuetMass
end
