import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.Part030
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.PrimeBoxes

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/Part032.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
section
namespace Zsqrt3Chen.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMobius GoldenDirectSieve UniqueFactorizationMonoid Filter
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
private theorem sift_zero (ξ : GZ) (β : GZ) : siftCondition ξ 0 β := by
  intro p hp _
  obtain ⟨hP,hN⟩ := (mem_lemma2SmallPrimes (le_refl (0:ℝ))).mp (Finset.mem_filter.mp hp).1
  linarith [normI_ge_one hP.ne_zero]

set_option maxHeartbeats 900000 in
theorem switchedSet_zero_eq {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) :
    switchedSet ht hn ξ hr hs 0=strictBox ht hn hr hs := by
  unfold switchedSet
  exact Finset.filter_true_of_mem (fun β _=> sift_zero ξ β)

set_option maxHeartbeats 900000 in
theorem switchedQuotientBox_zero_eq {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (a : GZ) :
    switchedQuotientBox ht hn ξ hr hs 0 a=quotientBox ht hn hr hs a := by
  unfold switchedQuotientBox
  exact Finset.filter_true_of_mem (fun η _=> sift_zero ξ (a*η))

set_option maxHeartbeats 900000 in
noncomputable def paperSwitchM {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) : ℝ :=
  ∑ β∈strictBox ht hn hr hs,paperA₀ ξ (σ r ξ*σ s ξ) β

set_option maxHeartbeats 900000 in
theorem paperSwitchM_nonneg {r s : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ) :
    0≤ paperSwitchM ht hn ξ hr hs :=
  Finset.sum_nonneg (fun β _ => Finset.sum_nonneg (fun _m hm => rowWeight_nonneg hx hm β))

set_option maxHeartbeats 900000 in
theorem paperSwitchM_quotient_rows {r s : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr1 : 3<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    ∃ a : Pair→GZ,
      (∀ m∈paperPairs ξ x, prin (a m)=pairIdeal m ∧ 0<σ r (a m) ∧ 0 < |σ s (a m)| ∧
        σ r ξ/σ r (a m)*(σ s ξ/|σ s (a m)|)=x/normI (pairIdeal m) ∧
        σ r ξ/σ r (a m)+σ s ξ/|σ s (a m)|≤5*Real.sqrt (x/normI (pairIdeal m))) ∧
      paperSwitchM ht hn ξ hr hs =
        ∑ m∈paperPairs ξ x, ∑ η∈quotientBox ht hn hr hs (a m),
          lambdaI (prin η)/Real.log (x/normI (pairIdeal m)) := by
  obtain ⟨a,ha,h⟩ := switched_sum_reindex_quotient_balanced ht hn hr1 ξ hr hs 0 hx
  refine ⟨a,ha,?_⟩
  simpa only [paperSwitchM,switchedSet_zero_eq,switchedQuotientBox_zero_eq] using h

set_option maxHeartbeats 900000 in
theorem paperPair_quotient_area_lower {ξ : GZ} {x : ℝ} (hx : 1< x) {m : Pair}
    (hm : m∈paperPairs ξ x) : x^(1/3:ℝ)< x/normI (pairIdeal m) := by
  have hN := zero_lt_one.trans_le (normI_ge_one (pair_norm_lt hx hm).1)
  have hx0 := zero_lt_one.trans hx
  have h₁ := zero_lt_one.trans_le (normI_ge_one ((mem_paperPairs hx).mp hm).1.ne_zero)
  have h₂ := zero_lt_one.trans_le (normI_ge_one ((mem_paperPairs hx).mp hm).2.1.ne_zero)
  have hg := paperPairs_log_gap hx hm
  have he : Real.log (x/normI (pairIdeal m)) =
      (1-pairLogCoordinate x m.1-pairLogCoordinate x m.2)*Real.log x := by
    rw [Real.log_div hx0.ne' hN.ne',normI_mul,Real.log_mul h₁.ne' h₂.ne']
    unfold pairLogCoordinate
    field_simp [(Real.log_pos hx).ne']
    ring
  apply lt_of_not_ge
  intro h
  have hh := Real.log_le_log (div_pos hx0 hN) h
  rw [Real.log_rpow hx0,he] at hh
  have ht := mul_lt_mul_of_pos_right hg (Real.log_pos hx)
  linarith

set_option maxHeartbeats 900000 in
noncomputable def lambdaStrictBox (o : Bool) {r s W H : ℝ} (ht : r+s=6) (hn : r*s= -2)
    (hW : 0< W) (hH : 0< H) : ℝ :=
  ∑ η∈signedStrictBox o ht hn hW hH,lambdaI (prin η)

set_option maxHeartbeats 900000 in
theorem paperSwitchM_le_pair_sum {r s C Y : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr1 : 3<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    (hY : Y≤(σ r ξ*σ s ξ)^(1/3:ℝ))
    (hb : ∀ {W H : ℝ} {o : Bool} (hW : 0< W) (hH : 0< H), Y≤ W*H →
      W+H≤5*Real.sqrt (W*H) → lambdaStrictBox o ht hn hW hH≤ C*(W*H)) :
    let x := σ r ξ*σ s ξ
    paperSwitchM ht hn ξ hr hs ≤ C*x*paperPairNormSum ξ x := by
  let x := σ r ξ*σ s ξ
  obtain ⟨a,ha,hM⟩ := paperSwitchM_quotient_rows ht hn hr1 ξ hr hs hx
  change _≤ C*x*paperPairNormSum ξ x
  rw [hM,paperPairNormSum,Finset.mul_sum]
  refine Finset.sum_le_sum (fun m hm=>?_ )
  obtain ⟨hI,hAr,hAs,hArea,hBal⟩ := ha m hm
  have hX := hY.trans (paperPair_quotient_area_lower hx hm).le
  have hL := pair_log_pos hx hm
  have hN : normI (pairIdeal m)=normI m.1*normI m.2 := normI_mul _ _
  have hh := hb (o:=orient false (σ s (a m))) (div_pos hr hAr) (div_pos hs hAs) (hArea ▸ hX) (hArea ▸ hBal)
  rw [hArea] at hh
  rw [quotientBox,dite_eq_left hAr,dite_eq_left hAs,←Finset.sum_div]
  change lambdaStrictBox (orient false (σ s (a m))) ht hn (div_pos hr hAr) (div_pos hs hAs)/Real.log (x/normI (pairIdeal m))≤_
  refine (div_le_div_of_nonneg_right hh hL.le).trans_eq ?_
  rw [←hN]
  ring

theorem lambda_box_eventually_upper {r s ε : ℝ} (ht : r+s=6) (hn : r*s= -2) (hr : 3<r)
    (hε : 0<ε) :
    ∃ X : ℝ, 1≤ X ∧ ∀ {W H : ℝ} {o : Bool} (hW : 0< W) (hH : 0< H), X≤ W*H →
      lambdaStrictBox o ht hn hW hH≤(1/Real.log ((1+3*r)^2)+ε)*(W*H) := by
  obtain ⟨X,hX,h⟩ := HinzScalarPrimeInputs.signed_lambda_upper
    (fun _ he he' => ZS3Mitsui.qLFunction_quadratic_siegel he he') ht hn hr hε
  refine ⟨X,hX,?_⟩
  intro W H o hW hH hx
  refine h o hW hH hx (signedStrictBox o ht hn hW hH) ?_
  intro n hn'
  obtain ⟨h1,h2,h3,h4⟩ := (mem_signedStrictBox o ht hn hW hH).mp hn'
  exact ⟨h1,h2.le,h3,h4.le⟩

end Zsqrt3Chen.HinzSwitch

end
