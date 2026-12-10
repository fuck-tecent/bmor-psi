import Conjectures.Goldbach.KcTargetThm113Powers.RawBudget
import Conjectures.Goldbach.KcTargetThm113Powers.AppendixCRawOff

/- Seven-band factors and finite-sum lemmas adapted from Apache-2.0 KcTargetThm113Powers, commit 9d7c816543267e73ed4fd1811d920c8b506267dd. -/
namespace GoldbachAppendixC
open Classical Finset Filter KcThm26 ChowlaRMC ChowlaRUON
open GoldbachAppendixC.Pure
noncomputable section
local instance (P : KcThm26.CM.MomentParams) (q : P.primes) : Fact q.val.Prime := P.primeFact q

theorem seven_raw_bound : SevenRawBound := by
  obtain ⟨C,hC,hpure⟩ := seven_pure_contraction
  refine ⟨3+2*4^7*C,by positivity,?_⟩
  filter_upwards [hpure,seven_raw_rows_budget,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with L hg hrows hL hlog
  intro P D
  let m := P.k*(2*P.R)
  obtain ⟨_,_,hη⟩ := isBump_bump0
  obtain ⟨_,_,_,he,hψ⟩ := isCutoff_cutoff0
  have hη' : ∀ t, 0≤P.η t ∧ P.η t≤1 := D.window ▸ hη
  have hψ' : ∀ t, 0≤P.ψ t ∧ P.ψ t≤1 := D.cutoff ▸ hψ
  have he' : ∀ t, P.ψ (-t)=P.ψ t := D.cutoff ▸ he
  have hbound := hg P m D.hFour D.yCap D.scales.dOne (lt_of_lt_of_le zero_lt_one D.scales.sRange.1)
    D.marks D.markRange D.separation D.yLower D.firstLower D.memory D.jHigh D.jLow hη' hψ' he' D.primeMass
  have h40 : 40 ≤ P.firstScale := by linarith only [D.firstLower,hlog]
  have hnon : P.Jp.Nonempty := D.markRange ▸ ⟨0,by decide⟩
  have hb := raw_off_bound P m (sharpSource P) (fun _ _ h => h) D.hFour D.scales hnon hη' hψ' he' D.yCap h40
    D.primeMass (fun z hz => (hbound z hz).1)
  obtain ⟨hA,hM,hU⟩ := hrows P D
  apply P.weighted_bound_mono _ hb
  refine seven_raw_schur_absorb hL hA ?_ hU ?_
  · simpa only [mixedRowBound,mixedSaving,neg_div] using hM
  · rw [D.markRange,card_range]; exact le_of_eq (by ring)

/-- The sharpened seven-factor moment bound for the frozen parameters. -/
theorem seven_moment : GoldbachPowers113.sevenMoment :=
  sevenMoment_of_kernel (seven_kernel_of_raw seven_raw_bound)

end
end GoldbachAppendixC
