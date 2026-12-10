import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P092

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Step.
Source SHA256 8acd07f98be5a505a96d0df00231fbe432cca9aef2bc3b1f92536e5c4a76196a; Git blob 1c4d931e0209ccacbf2de838ac77bc9bee162321.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! H-C1, MinContrShift, part 4: the single-step contraction and the moment bound, forked from
`KcThm26.CM.moment_step` (KcTargetThm26BilinearV2/Minor/Contr/Step.lean, itself forked from
`ChowlaRMC.single_step_holds` and `ChowlaRMC.frozen_of_single_step`).  All numerical inputs,
including the unlinked operator bound, are explicit hypotheses here. -/

namespace KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM Classical

theorem absorb_direct {R C B : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h : R * C ≤ (B / 6) ^ 2) : 2 * (Real.sqrt R * Real.sqrt C) ≤ B / 3 := by
  rw [← Real.sqrt_mul hR]
  have h1 := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (by positivity)] at h1
  linarith

local instance (P : SMP) (q : P.primes) : Fact q.val.Prime := P.primeFact q

set_option maxHeartbeats 1800000 in
theorem moment_stepS (P : SMP) {E : ℝ} (hH : 4 ≤ P.H)
    (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j)
    (hηb : ∀ u, 0 ≤ P.η u ∧ P.η u ≤ 1) (hψe : ∀ u, P.ψ (-u) = P.ψ u)
    (hψb : ∀ u, 0 ≤ P.ψ u ∧ P.ψ u ≤ 1) (hh : ∀ a, ‖P.hw a‖ ≤ 1) (hψ0 : ∀ u, 5 ≤ |u| → P.ψ u = 0)
    (hL : 6 ≤ P.Lv) (hP : 1 ≤ P.level) (hYH : 4 * P.Y ≤ P.H) (h40 : 40 ≤ P.firstScale)
    (hun : ∀ d, IsProdCard P.lam P.H P.Jp (P.Jn) d → P.D ≤ d → d < 2 * P.D →
      ∀ v : Point, Int.gcd v.1 v.2 = 1 →
        OpBound (wgS P.wbox P.Y d P.r v ×ˢ Ad P.lam P.H P.Jp P.Y d)
          (ukH P.lam P.H P.Jp P.Y d P.η P.ψ P.level P.hw) (P.Lv ^ (-E) / 3))
    (hrawRC : ((180 : ℝ) ^ P.k * P.rawSaving (P.k * (2 * P.R))) *
        ((180 : ℝ) ^ P.k * (33 + P.rawSaving (P.k * (2 * P.R)))) ≤ (P.Lv ^ (-E) / 6) ^ 2)
    (hmajRC : (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
        (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k * P.majorSaving) *
        (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
        (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k) ≤ (P.Lv ^ (-E) / 6) ^ 2) :
    ‖P.moment (2 * P.R)‖ ≤ P.Lv ^ (-((2 * P.R : ℕ) : ℝ) * E) := by
  let m := P.k * (2 * P.R)
  have hJ := sc.card
  have hV : 0 < VV P.lam P.H P.Jp :=
    Finset.prod_pos (fun j hj => lt_of_lt_of_le (by norm_num) (hv j hj))
  have hl0 : 0 ≤ P.level := by linarith
  let Q := 16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hl0 3)) (by positivity)
  have hRs : 0 ≤ P.rawSaving m := by unfold SMP.rawSaving; positivity
  have hMs : 0 ≤ P.majorSaving := by unfold SMP.majorSaving; positivity
  have hLpos : 0 < P.Lv := by linarith
  have hdiag := P.global_unlinked_bound m hH sc.dOne hJ hV
    (div_nonneg (Real.rpow_nonneg hLpos.le _) (by norm_num)) hun
  have hr := P.off_schur (rawH_symm P.hw hψe P.Y) m hH
    (R := (180 : ℝ) ^ P.k * P.rawSaving m) (C := (180 : ℝ) ^ P.k * (33 + P.rawSaving m))
    (by positivity) (by positivity)
    (fun x => P.raw_rows m x hH sc hηb hψb hYH h40 hv Finset.Nonempty _ hRs
      (fun h => (Finset.not_nonempty_empty h).elim) le_rfl hh) (fun x => by
      have hall := P.raw_rows m x hH sc hηb hψb hYH h40 hv
        (fun _ => True) (33 + P.rawSaving m) (by positivity) (fun _ => by linarith) (by linarith) hh
      refine le_trans ?_ hall
      apply Finset.sum_le_sum
      intro y _
      split
      · exact le_rfl
      · rename_i hf
        exact (hf trivial).elim)
  have hmj := P.off_schur (majH_symm P.hw hψe P.level P.Y) m hH (R := Q * P.majorSaving) (C := Q)
    (mul_nonneg hQ hMs) hQ
    (fun x => P.major_rows m x hH sc hηb hψb hYH hP hv Finset.Nonempty _ hMs
      (Or.inr ⟨fun _ h => h, le_rfl⟩) hh hψ0) (fun x => by
      have hall := P.major_rows m x hH sc hηb hψb hYH hP hv
        (fun _ => True) 1 zero_le_one (Or.inl le_rfl) hh hψ0
      rw [mul_one] at hall
      refine le_trans ?_ hall
      apply Finset.sum_le_sum
      intro y _
      split
      · exact le_rfl
      · rename_i hf
        exact (hf trivial).elim)
  have hB0 : 0 ≤ P.Lv ^ (-E) := Real.rpow_nonneg hLpos.le _
  have hr' := P.weighted_bound_mono _ hr (absorb_direct (by positivity) (by positivity) hB0 hrawRC)
  have hm' := P.weighted_bound_mono _ hmj (absorb_direct (mul_nonneg hQ hMs) hQ hB0 hmajRC)
  have hstep : weightedBound P.weight (P.matrix m) (P.Lv ^ (-E)) :=
    P.weighted_bound_mono _ (P.full_from_three m hdiag hr' hm') (by linarith)
  exact P.moment_bound_of_contraction hH hJ hV E (2 * P.R) (by linarith) hstep

end

end KcThm26.CM.KSC

end SourcePart001

