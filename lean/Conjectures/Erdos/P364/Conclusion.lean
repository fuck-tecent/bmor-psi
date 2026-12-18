import Conjectures.Erdos.P364.BaseState
import Conjectures.Erdos.P364.Exchange
import Conjectures.Erdos.P364.Graph
import Conjectures.Erdos.P364.Neutral
import Conjectures.Erdos.P364.Selection
import Conjectures.Erdos.P364.Taper
import Conjectures.Erdos.P364.Total

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- QCalibrate.lean -/
section
section
namespace OAI.NumberTheory.Beal.QCalibration

theorem calibrate {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Cone.Costs] [Bose] [Profiles] [JetAPI K]
    (s : QInput K) (P : WindowPrice.PriceSystem K)
    (c : Tree.Pay K) : Tree.TunedCalibration s P.C c := by
  have : Degree.SegreTheory := Degree.segreTheory
  exact Tree.calibrate s P.C c
    (Width.of_saturated P (fun Z h => Segre.saturated P Z h))
    (Calibration.sweepUpper K P) (movesAPI s) (polar s P) (taper P s)

end OAI.NumberTheory.Beal.QCalibration

end
end

/- QWarm.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QSpectralBound
open scoped Classical
open SpectralBound (Afford)

open QCalibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : QInput K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}
variable {z : Scene s} {m : ℕ} {H : ℝ}

private theorem slot_request (hr : Ready z S m H)
    {L : ScaledModel v S.κ} {W : World L.series}
    {x : W.Val (fun _ => S.P.Assign)}
    {r : ℝ} (hr0 : 0 < r)
    (hx : W.Sees (((S.neutralTest z.U).scale r).read L) x)
    (j : A × Fin q) (τ : s.B.H) :
    ∃ slot : W.Val (fun _ => 𝓞 K),
      L.Feeds W S.P.angle.cut ⟨τ.val,S.band⟩ (r*(S.d j.1 + z.U)) slot ∧
      W.HasTapMod S.P.angle.cut (r*(S.d j.1 + z.U)) 0
        (fun n w => slot n w - ∑ i, s.L (s.slot τ) i * (S.signals z.t).y j (x n w) i) := by
  simp only [State.neutralTest, State.marks, State.lockTest, map_add, Test.read_add,
    World.sees_sup] at hx
  obtain ⟨⟨-,hn⟩,hc,-⟩ := hx
  refine ⟨_, Eval.feeds_scaled hn j ?_ τ, ?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hr.top _) hr0.le
  simp only [map_sum, State.scale_ask, Test.read_sum, World.sees_finset_sup,
    State.sees_ask, Finset.mem_univ, forall_true_left] at hc
  exact ((hc.2 j).2 (s.slot τ)).2

private theorem supply (hr : Ready z S m H) (v : FinPlace K) :
    QNeutralSubstitution.Supply s (S.signals z.t) (S.neutralTest z.U) S.κ_pos (z.U - z.t) v := by
  intro a ha _ L W x hx j τ
  rw [show (S.signals z.t).t j + (z.U - z.t) = S.d j.1 + z.U by
    simp only [State.signals]; ring]
  rw [map_add, Test.read_add, World.sees_sup] at hx
  obtain ⟨slot, hs, ht⟩ := slot_request hr ha hx.1 j τ
  rw [← sub_sub_cancel slot (fun i w => ∑ k,
    s.L (s.slot τ) k * (S.signals z.t).y j (x i w) k)]
  exact hs.sub (.exact ht)

variable [IsGalois ℚ K] [JetAPI K] [Profiles]

private theorem record [Nonempty A] (P : PriceSystem K)
    (hz : Prepared z) (hr : Ready z S m H)
    (rule : QNeutralSubstitution.Rule P s) :
    Record z S m H P.C (fun v => P.W v S.κ) where
  neutral F hd := by
    simp only [State.cost, ← sub_div, ← mul_div_assoc, ← Finset.sum_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hr.denom_pos.le
    have hl : (S.signals z.t).Large s :=
      ⟨fun j => z.width_lt.le.trans (le_add_of_nonneg_left (hr.basal j.1)),
       fun j v => (z.flag_lt v).le.trans (le_add_of_nonneg_left (hr.basal j.1))⟩
    simpa only [State.neutralTest_add, sub_zero, State.fee_neutralTest, State.flagTest]
      using rule _ _ hl (S.neutralTest_pure z.U) S.κ_pos (sub_pos.mpr z.t_lt)
        (.of_forall (supply hr)) z.small F
        (fun v hv => by_contra fun h => hv (z.covers.flag v h).1) hd
  archive v := div_le_div_of_nonneg_right (P.dom v S.κ_pos S.archive_pure) hr.denom_pos.le
  archivePlus v := by
    rw [State.cost, State.cost, ← sub_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hr.denom_pos.le
    simpa only [Finset.sum_singleton, State.fee_archivePlus] using
      P.pf_pure S.κ_pos {v} (S.archivePlus_pure m H)
  recession v T ht l h0 hl := by
    have htop := hr.top_pos
    have hs : l / S.top ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h0 htop.le, (div_le_one htop).mpr hl⟩
    simp only [State.cost, ← mul_div_assoc, ← add_div, add_comm S.marks]
    exact div_le_div_of_nonneg_right
      (P.recession_add v S.κ_pos hs ht.pure S.marks) hr.denom_pos.le
  near v hv := by
    unfold State.cost
    refine TestPrice.transferLE (P.W_transfer v S.κ_pos) (fun oracle => oracle.cost (shallow S z.low) / S.denom) (fun oracle => capAt S z.low - 4 * z.loss v) (TestPrice.Aff.div_const (id (TestPrice.Aff.cost (shallow S z.low))) S.denom) (TestPrice.Aff.const (capAt S z.low - 4 * z.loss v)) ?_
    exact fun L => near_lab L hz hv hr
  far v hv := by
    unfold State.cost
    refine TestPrice.transferLE (P.W_transfer v S.κ_pos) (fun oracle => oracle.cost (shallow S (Echo.depth s.band v.resPrime)) / S.denom) (fun oracle => capAt S (Echo.depth s.band v.resPrime) - S.rebate v.resPrime) (TestPrice.Aff.div_const (id (TestPrice.Aff.cost (shallow S (Echo.depth s.band v.resPrime)))) S.denom) (TestPrice.Aff.const (capAt S (Echo.depth s.band v.resPrime) - S.rebate v.resPrime)) ?_
    exact fun L => far_lab L hv hr
  exchange v hv := by
    unfold State.cost
    refine TestPrice.transferLE (P.W_transfer v S.κ_pos) (fun oracle => oracle.cost (S.flagTest z.U z.t v) / S.denom + oracle.cost (S.archivePlus m H) / S.denom - S.resCost Act.idle m H + z.gain v) (fun oracle => oracle.cost (S.mixTest z.U z.t v) / S.denom + oracle.cost S.archive / S.denom) (TestPrice.Aff.add (id (TestPrice.Aff.sub (id (TestPrice.Aff.add (id (TestPrice.Aff.div_const (id (TestPrice.Aff.cost (S.flagTest z.U z.t v))) S.denom)) (id (TestPrice.Aff.div_const (id (TestPrice.Aff.cost (S.archivePlus m H))) S.denom)))) (id (TestPrice.Aff.const (S.resCost Act.idle m H))))) (id (TestPrice.Aff.const (z.gain v)))) (TestPrice.Aff.add (id (TestPrice.Aff.div_const (id (TestPrice.Aff.cost (S.mixTest z.U z.t v))) S.denom)) (id (TestPrice.Aff.div_const (id (TestPrice.Aff.cost S.archive)) S.denom))) ?_
    exact fun L => exchange_lab L hz hv hr

theorem source (P : PriceSystem K) (s : QInput K) (rule : QNeutralSubstitution.Rule P s) :
    Source s P.C := by
  obtain ⟨z,hz⟩ := exists_prepared s
  exact ⟨z, fun S m H hr => ⟨_, record P hz hr rule⟩⟩

end OAI.NumberTheory.Beal.QSpectralBound

end
end

 
section
namespace OAI.NumberTheory.Beal.QSpectralBound

def Neutral : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [NumberField.IsTotallyComplex K]
    [Profiles] [JetAPI K] (P : WindowPrice.PriceSystem K) (s : QInput K),
    QNeutralSubstitution.Rule P s

theorem of_neutral (rule : Neutral) : QuadraticInequality := by
  intro K _ _ _ _ s
  have := Cone.costs
  have := bose
  have := univBose
  have := profiles
  have := Degree.penaltyTheory
  obtain ⟨P⟩ := WindowPrice.from_inputs Gauss.existence WindowPrice.sensorFormula K
  have := Jets.jets K
  have h := QSpectralBound.source P s (rule P s)
  exact QSpectralBound.bound PrimeEstimate.result h (QCalibration.calibrate s P (QCalibration.pay s))

end OAI.NumberTheory.Beal.QSpectralBound

end
end

/- QInequality.lean -/
section
namespace OAI.NumberTheory.Beal

theorem quadratic_inequality : QuadraticInequality := by
  apply QSpectralBound.of_neutral
  intro K _ _ _ _ _ _ P s
  exact QNeutralSubstitution.rule PrimeEstimate.result P s


end OAI.NumberTheory.Beal
end

/- StepOne.lean -/
section
namespace BealWork.Cover
open NumberField Real BealWork.Triples BealWork.Weighted
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators Matrix
noncomputable section

variable {s i z : Ω} {n : ℕ}

theorem unit_test_inequality (a : Axis s i) (h : Point i n z)
    (l : FinPlace (pointField s i z) → ℕ) (hl : Placement s i z n l) (m : ℕ)
    (ht : thetaMin 8 ≤ -0.962) : UnitRowBound s i z n l m := by
  have := point_galois a h
  have := point_totally_complex s h
  have hb := quadratic_inequality (qData a h l hl m)
  unfold QInput.Bound at hb
  have hw : (qData a h l hl m).band.width = R := qBand_width
  have he : (qData a h l hl m).band.len = log 8 := qBand_len
  simp only [qData_j,qData_S,qData_psi,qData_delta,hw,he] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ R_pos.le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (qBand_theta.trans ht) (by norm_num))

theorem unit_sequence : UnitSpectralSequence := by
  intro s i z n a h hd _ hm ht
  obtain ⟨l,hl⟩ := placement_exists a h hd hm
  exact ⟨l,fun m => unit_test_inequality a h l hl m ht⟩

theorem step_one_frame : FrameEstimate :=
  from_inequality (unit_frame_of_sequence unit_sequence)

theorem step_one_estimate : StepOneEstimate := estimate_of_frame step_one_frame
theorem step_one_height : HeightOne := height_of_frame step_one_frame


end
end BealWork.Cover
end
