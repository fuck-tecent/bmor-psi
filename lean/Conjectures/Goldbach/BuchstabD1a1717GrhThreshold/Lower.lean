import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Early
import Conjectures.Goldbach.PortWangSieveS7ThirdBandSingleMarkUpper
import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds

open Filter Finset Conjectures.Goldbach
namespace Wedge717

theorem score_eq (N : ℕ) :
    (∑ p ∈ inputs N, score N (N-p)) / WangSieve.H N =
    8 * weigh N (fun _ _ => 1) - 5 * weigh N (fun n m => (U n m).card) -
    4 * weigh N (fun n m => (C n m).card) - 3 * weigh N (fun n m => (D n m).card) +
    2 * weigh N (fun n m => ((A n m).powersetCard 2).card) +
    2 * weigh N (fun n m => ((B n m).powersetCard 2).card) +
    2 * weigh N (fun n m => ((B n m) ×ˢ (A n m)).card) +
    weigh N (fun n m => ((C n m) ×ˢ (A n m)).card) := by
  simp only [weigh,← sum_filter,inputs,score,poly,card_powersetCard,card_product,Nat.cast_mul,
    u_eq,Nat.cast_add,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum]
  rw [show (∑ _ ∈ (range N).filter (live N), (8:ℝ)) =
      8 * ∑ _ ∈ (range N).filter (live N), (1:ℝ) by simp [sum_const,mul_comm]]
  ring

set_option maxHeartbeats 1400000 in
theorem lower_score : ∀ᶠ N : ℕ in atTop, Even N →
    34.133 ≤ (∑ p ∈ inputs N, score N (N-p)) / WangSieve.H N := by
  have he : (0:ℝ) < 0.0000001 := by norm_num
  obtain ⟨i,hi⟩ := PortWangSieveS1BaseCountLowerPremise _ he

  obtain ⟨k,hk⟩ := PortWangSieveS7ThirdBandSingleMarkUpper _ he
  obtain ⟨l,hl⟩ := PortWangSieveSbbSameBandPairLowerPremise _ he
  obtain ⟨aa,ab,ac⟩ := PortWangSieveS8S10PairMarkLowerBounds
  obtain ⟨r,hr⟩ := aa _ he
  obtain ⟨s,hs⟩ := ab _ he
  obtain ⟨t,ht⟩ := ac _ he
  filter_upwards [eventually_ge_atTop i,early_est,eventually_ge_atTop k,
    eventually_ge_atTop l,eventually_ge_atTop r,eventually_ge_atTop s,eventually_ge_atTop t,
    last_est] with N h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ hev
  rw [score_eq]
  have hi' : 12.47579 ≤ weigh N (fun _ _ => 1) := le_trans (by norm_num) (hi N h₁ hev)
  have hj' : weigh N (fun n m => (U n m).card) ≤ 9.7146 := h₂ hev
  have hk' : weigh N (fun n m => (C n m).card) ≤ 2.208 := le_trans (hk N h₃ hev) (by norm_num)
  have hl' : 0.22806 ≤ weigh N (fun n m => ((B n m).powersetCard 2).card) :=
    le_trans (by norm_num) (hl N h₄ hev)
  have hr' : 1.76209 ≤ weigh N (fun n m => ((A n m).powersetCard 2).card) :=
    le_trans (by norm_num) (hr N h₅ hev)
  have hs' : 1.38860 ≤ weigh N (fun n m => ((B n m) ×ˢ (A n m)).card) :=
    le_trans (by norm_num) (hs N h₆ hev)
  have ht' : 0.71244 ≤ weigh N (fun n m => ((C n m) ×ˢ (A n m)).card) :=
    le_trans (by norm_num) (ht N h₇ hev)
  linarith only [hi',hj',hk',hl',hr',hs',ht',h₈ hev]

end Wedge717
