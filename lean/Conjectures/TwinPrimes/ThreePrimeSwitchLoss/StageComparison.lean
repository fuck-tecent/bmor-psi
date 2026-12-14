import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.TotalPayment
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.FourthMinorant

section PartPriceStageFlat

open MeasureTheory Set TripleSwitch
open scoped ENNReal Classical

namespace Tri.Price
open LayerBox Angle
open LayerPolicy (rectThird)

noncomputable section

def nodeCost (n : ℕ) (i : PrimeTriple) (k p u d : ℝ) (j : ℕ) : ℝ≥0∞ :=
  if stageLo j ≤ u then
    ∫⁻ v in Icc (0:ℝ) 1, stageAtom n j ⟨k,p,u,v⟩ d i
  else 0

theorem weight_inactive {u : ℝ} (hu : u ∈ Icc (1/14:ℝ) (1/3))
    {j : ℕ} (hj : j < 4) (h : ¬stageLo j ≤ u) : uWeight j u = 0 := by
  have hp : 0 < 1-u := by linarith [hu.2]
  have hh (hm : u ≤ 1/5) : fourthJHigh u = 0 := by
    have he : u/(1-u) ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith)
    rw [fourthJHigh,max_eq_left (sub_nonpos.mpr he),mul_zero,zero_div]
  have hl (hm : u ≤ 1/6) : fourthJLow u = 0 := by
    have he : u/(1-u) ≤ 1/5 := (div_le_iff₀ hp).mpr (by linarith)
    rw [fourthJLow,max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans he))]
    simp
  interval_cases j
  · change ¬ 1/6 ≤ u at h
    rw [uWeight,hh (by linarith),hl (by linarith),add_zero]
  · change ¬ 1/5 ≤ u at h
    exact hh (by linarith)
  · change ¬ 1/6 ≤ u at h
    exact hl (by linarith)
  · exact False.elim (h hu.1)

theorem nodeCost_of_weight {n j : ℕ} {i : PrimeTriple} {k p u d q : ℝ}
    (hu : u ∈ Icc (1/14:ℝ) (1/3)) (hj : j < 4)
    (h : ENNReal.ofReal (stripKernel p d / (5/8-k-p)^2 * uWeight j u * q) ≤
      ∫⁻ v in Icc (0:ℝ) 1, stageAtom n j ⟨k,p,u,v⟩ d i) :
    ENNReal.ofReal (stripKernel p d / (5/8-k-p)^2 * uWeight j u * q) ≤
      nodeCost n i k p u d j := by
  unfold nodeCost
  split
  · exact h
  rename_i h₀
  simp [weight_inactive hu hj h₀]

theorem nodeCost_flat {n j : ℕ} {i : PrimeTriple} {k p u d : ℝ}
    (hj : j = 0 ∨ j = 3)
    (hu : u ∈ Icc (1/14:ℝ) (1/3)) (hd : 0 ≤ d)
    (hzy : u*(5/8-k-p) ≤ p/2-d) (hx : p/2+d ≤ 5/24)
    (ha : nodeExponent n i.1 ∈ sourceBand)
    (hb : nodeExponent n i.2.1 ∈ sourceBand)
    (hc : nodeExponent n i.2.2 ∈ sourceBand)
    (hf : rectThird (p/2+d) (p/2-d) (u*(5/8-k-p))
      (nodeExponent n i.1) (nodeExponent n i.2.1) (nodeExponent n i.2.2) <
      stageLevel j ⟨k,p,u,0⟩) :
    ENNReal.ofReal (stripKernel p d / (5/8-k-p)^2 * uWeight j u) ≤
      nodeCost n i k p u d j := by
  by_cases hs : stageLo j ≤ u
  · have hlate : stageLate j = false := by rcases hj with rfl|rfl <;> rfl
    have hdens : ∀ v, vDensity j v = 1 := by rcases hj with rfl|rfl <;> exact fun _ => rfl
    have he (v : ℝ) : stageAtom n j ⟨k,p,u,v⟩ d i =
        ENNReal.ofReal (stripKernel p d / (5/8-k-p)^2 * uWeight j u) := by
      have hh : stageLevel j ⟨k,p,u,0⟩ = stageLevel j ⟨k,p,u,v⟩ := by
        unfold stageLevel
        split <;> rfl
      have ht : eventFlag n j ⟨k,p,u,v⟩ d i = 1 :=
        ite_eq_left ⟨hd,hx,hzy,ha,hb,hc,hf.trans_eq hh,by simp [hlate]⟩
      rw [stageAtom,ht,mul_one,stageFactor,hdens,mul_one]
      simp only [level]
      congr 1
      ring
    simp only [nodeCost,hs,ite_true,he,setLIntegral_const,Real.volume_Icc,
      sub_zero,ENNReal.ofReal_one,mul_one]
    exact le_rfl
  rw [weight_inactive hu (by omega : j < 4) hs,mul_zero,ENNReal.ofReal_zero]
  exact zero_le

theorem row_sum_le {F : ℕ → ℝ≥0∞} {x s t u v : ℝ}
    (h : x ≤ s+t+u+v)
    (h₀ : ENNReal.ofReal s ≤ F 0) (h₁ : ENNReal.ofReal t ≤ F 1)
    (h₂ : ENNReal.ofReal u ≤ F 2) (h₃ : ENNReal.ofReal v ≤ F 3) :
    ENNReal.ofReal x ≤ ∑ j ∈ Finset.range 4, F j := by
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add]
  exact (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans
    (add_le_add (ENNReal.ofReal_add_le.trans
      (add_le_add (ENNReal.ofReal_add_le.trans (add_le_add h₀ h₁)) h₂)) h₃))

theorem SourceBound.to_stage (h : SourceBound) (n : ℕ) (hn : 2 ≤ n) :
    ENNReal.ofReal (LayerPolicy.continuousChargeSum n) ≤
      ENNReal.ofReal (gridMass n (fun _ => 1)) * smallTail (1/1000) +
        (∑ j ∈ Finset.range 4, stageTotal n j) + ENNReal.ofReal (4000000 * uniformError n) := by
  rw [add_assoc]
  exact (continuous_raw_grid n).trans
    ((h.total n (by omega)).trans (add_le_add le_rfl (fullTotal_sum_bound n)))

end
end Tri.Price

end PartPriceStageFlat

section PartPriceSourceBound

open MeasureTheory Set TripleSwitch
open scoped ENNReal Classical

namespace Tri.Price

open LayerPolicy Angle
noncomputable section

/-- The only case of the four-stage comparison involving nonzero costs.
Both the input and the level are already restricted to their interior. -/
def CoreBound : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ i ∈ allTriangleIndices n, ∀ X ∈ priceDomain,
    ∀ u ∈ Icc (1/1000:ℝ) (1/3), ∀ d ∈ Icc (0:ℝ) (5/24),
    1/1000 ≤ u*(5/8-X.1-X.2) → u*(5/8-X.1-X.2) ≤ X.2/2-d → X.2/2+d ≤ 5/24 →
    4/7 < 5/8-X.1 →
    rectThird (X.2/2+d) (X.2/2-d) (u*(5/8-X.1-X.2))
      (nodeExponent n i.1) (nodeExponent n i.2.1) (nodeExponent n i.2.2) < 5/8-X.1 →
    1/14 ≤ u → nodeExponent n i.1 ∈ sourceBand → nodeExponent n i.2.1 ∈ sourceBand →
    nodeExponent n i.2.2 ∈ sourceBand →
    sourceAtom n i X u d ≤ ∑ j ∈ Finset.range 4, if stageLo j ≤ u then
      ∫⁻ v in Icc (0:ℝ) 1, stageAtom n j ⟨X.1,X.2,u,v⟩ d i
    else 0

private theorem third_identity {p L u d : ℝ} (hL : 0 < L-p)
    (hu : u ∈ Icc (1/1000:ℝ) (1/3)) :
    (L-p)*(thirdLevelKernel p (u*(L-p)) L / ((p/2+d)*(p/2-d))) =
    stripKernel p d/(L-p)^2*marginalU u := by
  have hu' : 0 < u := by linarith only [hu.1]
  have hs : p+3*(u*(L-p)) ≤ L := by
    linarith only [mul_le_mul_of_nonneg_right hu.2 hL.le]
  rw [thirdLevelKernel,ite_eq_left hs,stripKernel,marginalU,marginalZ,
    show (L-p)/(u*(L-p))=1/u by field_simp,
    show (p/2)^2-d^2 = (p/2+d)*(p/2-d) by ring]
  have hh : (L-p)*(marginalSlope (1/u-1)/(u*(L-p))^3) =
      1/(L-p)^2*(marginalSlope (1/u-1)/u^3) := by
    field_simp
  rw [← mul_div_assoc,hh]
  ring

theorem third_paid {k p u d a b c : ℝ} (hk : k ∈ Icc (0:ℝ) (3/56))
    (hp : p ∈ Icc (0:ℝ) (5/12)) (hu : u ∈ Icc (1/1000:ℝ) (1/3))
    (hd : d ∈ Icc (0:ℝ) (5/24))
    (hz : 1/1000 ≤ u*(5/8-k-p)) (hzy : u*(5/8-k-p) ≤ p/2-d) (hx : p/2+d ≤ 5/24)
    (hl : 4/7 < 5/8-k)
    (hf : rectThird (p/2+d) (p/2-d) (u*(5/8-k-p)) a b c < 5/8-k) :
    continuousRaw a b c k p d u =
      stripKernel p d/(5/8-k-p)^2*marginalU u -
      (5/8-k-p)*(∫ w in Icc (1/1000:ℝ) (5/24),
        continuousFourthDensity a b c (5/8-k) (p/2+d) (p/2-d) (u*(5/8-k-p)) w) ∧
    0 ≤ (5/8-k-p)*(∫ w in Icc (1/1000:ℝ) (5/24),
      continuousFourthDensity a b c (5/8-k) (p/2+d) (p/2-d) (u*(5/8-k-p)) w) := by
  have hyx : p/2-d ≤ p/2+d := by linarith only [hd.1]
  have hD : 5/8-k ≤ 5/8 := by linarith only [hk.1]
  have hΔ : 0 < 5/8-k-p := by linarith only [hl,hp.2]
  have hr : ¬ LayerRect (5/8-k) (p/2+d) (p/2-d) (u*(5/8-k-p)) a b c :=
    fun hh => hf.not_ge ((rectThird_level_iff hl hD).mpr hh)
  constructor
  · simp only [continuousRaw,continuousThirdDensity,ite_eq_left (show
      1/1000 ≤ u*(5/8-k-p) ∧ u*(5/8-k-p) ≤ p/2-d ∧ p/2+d ≤ 5/24 from ⟨hz,hzy,hx⟩),
      ite_eq_left (And.intro hzy (And.intro hyx hr))]
    rw [mul_sub,show p/2+d+(p/2-d) = p by ring,third_identity hΔ hu]
  · refine mul_nonneg hΔ.le (setIntegral_nonneg measurableSet_Icc fun w hw => ?_)
    exact (continuousFourthDensity_bounds (by norm_num : (0:ℝ) < 1/1000)
      ((hz.trans hzy).trans hyx) (hz.trans hzy) hz hw.1).1

end
end Tri.Price

end PartPriceSourceBound

section PartPriceStageComplement

namespace Tri.Price

open MeasureTheory Set Angle LayerBox TripleSwitch
open LayerPolicy (rectThird rectFourth rectFourth_level_iff)
open scoped ENNReal Classical

noncomputable section

def rebate (j : ℕ) (k p u d a b c : ℝ) : ℝ :=
  let L := 5/8-k
  let z := u*(L-p)
  ∫ v in Icc (0:ℝ) 1, vDensity j v *
    passFourth L (p/2+d) (p/2-d) z a b c (stageW j ⟨k,p,u,v⟩)

private theorem density_unit (j : ℕ) :
    (∫ v in Icc (0:ℝ) 1, vDensity j v) = 1 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  by_cases hj : j=2
  · simp only [vDensity,hj,ite_true]
    change (∫ v in (0:ℝ)..1, 2*v) = 1
    rw [intervalIntegral.integral_const_mul,integral_id]
    norm_num
  simp [vDensity,hj]

private theorem density_complement (j : ℕ) (M : ℝ → ℝ)
    (hm : Measurable M) (h : ∀ v, M v ∈ Icc (0:ℝ) 1) :
    1-(∫ v in Icc (0:ℝ) 1, vDensity j v*M v) =
      ∫ v in Icc (0:ℝ) 1, vDensity j v*(1-M v) := by
  have hc : Continuous (vDensity j) := by
    unfold vDensity
    by_cases hj : j=2 <;> simp [hj] <;> fun_prop
  have hi : IntegrableOn (vDensity j) (Icc (0:ℝ) 1) := hc.integrableOn_Icc
  have hi' : IntegrableOn (fun v => vDensity j v*M v) (Icc (0:ℝ) 1) := by
    refine Integrable.mono hi (hc.measurable.mul hm).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun v => ?_)
    simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (h v).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (h v).2
  simp_rw [mul_sub,mul_one]
  rw [integral_sub hi hi',density_unit]

variable {n j : ℕ} {i : PrimeTriple} {k p u d : ℝ}

private theorem late_flag (hj : j=1 ∨ j=2) (hk : k ∈ Icc (0:ℝ) (3/56))
    (hd : 0 ≤ d) (hzy : u*(5/8-k-p) ≤ p/2-d) (hx : p/2+d ≤ 5/24)
    (hf : rectThird (p/2+d) (p/2-d) (u*(5/8-k-p))
        (nodeExponent n i.1) (nodeExponent n i.2.1) (nodeExponent n i.2.2) < 5/8-k)
    (ha : nodeExponent n i.1 ∈ sourceBand) (hb : nodeExponent n i.2.1 ∈ sourceBand)
    (hc : nodeExponent n i.2.2 ∈ sourceBand) (v : ℝ) :
    eventFlag n j ⟨k,p,u,v⟩ d i =
      1-passFourth (5/8-k) (p/2+d) (p/2-d) (u*(5/8-k-p))
        (nodeExponent n i.1) (nodeExponent n i.2.1) (nodeExponent n i.2.2)
        (stageW j ⟨k,p,u,v⟩) := by
  have hlate : stageLate j = true := by rcases hj with rfl|rfl <;> rfl
  have hj' : j ≠ 0 := by omega
  have hL : 5/8-k ≤ 5/8 := by linarith [hk.1]
  simp only [eventFlag,stageEvent,stageLevel,hj',ite_false,level,third,
    hlate,true_implies,hd,hx,hzy,ha,hb,hc,hf,true_and,passFourth]
  simp only [← rectFourth_level_iff hf hL,← not_lt]
  split <;> simp_all

/-- Each paid fourth component is the exact complement of its own
acceptance test, with the same normalized affine parameter. -/
theorem stage_complement (hj : j=1 ∨ j=2) (hk : k ∈ Icc (0:ℝ) (3/56))
    (hd : 0 ≤ d) (hzy : u*(5/8-k-p) ≤ p/2-d) (hx : p/2+d ≤ 5/24)
    (hf : rectThird (p/2+d) (p/2-d) (u*(5/8-k-p))
        (nodeExponent n i.1) (nodeExponent n i.2.1) (nodeExponent n i.2.2) < 5/8-k)
    (ha : nodeExponent n i.1 ∈ sourceBand) (hb : nodeExponent n i.2.1 ∈ sourceBand)
    (hc : nodeExponent n i.2.2 ∈ sourceBand) :
    ENNReal.ofReal (stripKernel p d / (5/8-k-p)^2 * uWeight j u *
      (1-rebate j k p u d (nodeExponent n i.1) (nodeExponent n i.2.1) (nodeExponent n i.2.2))) ≤
      ∫⁻ v in Icc (0:ℝ) 1, stageAtom n j ⟨k,p,u,v⟩ d i := by
  let M := passFourth (5/8-k) (p/2+d) (p/2-d) (u*(5/8-k-p))
    (nodeExponent n i.1) (nodeExponent n i.2.1) (nodeExponent n i.2.2)
  let W := fun v => stageW j ⟨k,p,u,v⟩
  have hm : Measurable M := passFourth_measurable _ _ _ _ _ _ _
  have hw : Measurable W := by
    unfold W
    simp only [stageW,level,third,edge]
    split_ifs <;> fun_prop
  have hdens := density_complement j (fun v => M (W v))
    (hm.comp hw) (fun v => passFourth_bounds _ _ _ _ _ _ _ _)
  change ENNReal.ofReal (_ * (1-(∫ v in Icc (0:ℝ) 1, vDensity j v * M (W v)))) ≤ _
  rw [hdens,← integral_const_mul]
  refine (positive_integral_le _ _).trans (le_of_eq ?_)
  apply lintegral_congr
  intro v
  rw [stageAtom,late_flag hj hk hd hzy hx hf ha hb hc]
  unfold stageFactor level
  dsimp only [M,W]
  congr 1
  ring

end
end Tri.Price

end PartPriceStageComplement

section PartPriceStageCore

open MeasureTheory Set TripleSwitch
open scoped ENNReal Classical

namespace Tri.Price
open LayerBox Angle
open LayerPolicy (rectThird continuousRaw)

noncomputable section

private theorem safety_balance (P u V : ℝ) (hv : 0 ≤ V) :
    P*marginalU u - V ≤ P*uWeight 0 u + 0 + 0 + P*uWeight 3 u := by
  simp only [uWeight]
  linarith only [hv]

private theorem discount_balance (P u V A B : ℝ)
    (hv : P*(fourthJHigh u*A + fourthJLow u*B) ≤ V) :
    P*marginalU u - V ≤ 0 + P*uWeight 1 u*(1-A) + P*uWeight 2 u*(1-B) +
      P*uWeight 3 u := by
  simp only [uWeight]
  linarith only [hv]

private theorem rebate_one (k p u d a b c : ℝ) :
    rebate 1 k p u d a b c =
      ∫ v in Icc (0:ℝ) 1, passFourth (5/8-k) (p/2+d) (p/2-d) (u*(5/8-k-p))
        a b c (stageW 1 ⟨k,p,u,v⟩) := by
  simp [rebate,vDensity]

theorem stageCore : CoreBound := by
  intro n _ i _ X hX u hu d hd hz hzy hx hl hf h14 ha hb hc
  obtain ⟨k,p⟩ := X
  dsimp only at *
  let a := nodeExponent n i.1
  let b := nodeExponent n i.2.1
  let c := nodeExponent n i.2.2
  let C := rectThird (p/2+d) (p/2-d) (u*(5/8-k-p)) a b c
  have hk : k ∈ Icc (0:ℝ) (3/56) := hX.1
  have hp : p ∈ Icc (0:ℝ) (5/12) := hX.2
  have hu' : u ∈ Icc (1/14:ℝ) (1/3) := ⟨h14,hu.2⟩
  obtain ⟨he,hnn⟩ := third_paid hk hp hu hd hz hzy hx hl hf
  have h₃ := nodeCost_flat (n:=n) (i:=i) (k:=k) (p:=p) (u:=u) (d:=d)
    (j:=3) (Or.inr rfl) hu' hd.1 hzy hx ha hb hc hf
  change ENNReal.ofReal (continuousRaw a b c k p d u) ≤
    ∑ j ∈ Finset.range 4, nodeCost n i k p u d j
  rw [he]
  rcases lt_or_ge C (p+3*(u*(5/8-k-p))) with hs|hs
  · have h₀ := nodeCost_flat (n:=n) (i:=i) (k:=k) (p:=p) (u:=u) (d:=d)
      (j:=0) (Or.inl rfl) hu' hd.1 hzy hx ha hb hc hs
    exact row_sum_le (safety_balance _ _ _ hnn) h₀ (by simp) (by simp) h₃
  have h₁ := nodeCost_of_weight hu' (by decide : 1 < 4)
    (stage_complement (n:=n) (i:=i) (j:=1) (Or.inl rfl) hk hd.1 hzy hx hf ha hb hc)
  have h₂ := nodeCost_of_weight hu' (by decide : 2 < 4)
    (stage_complement (n:=n) (i:=i) (j:=2) (Or.inr rfl) hk hd.1 hzy hx hf ha hb hc)
  have hv := fourth_paid hk hp hu hd hz hzy hx hl hs hf
  have hdiscount := discount_balance (stripKernel p d / (5/8-k-p)^2) u
    ((5/8-k-p)*(∫ w in Icc (1/1000:ℝ) (5/24), LayerPolicy.continuousFourthDensity
      a b c (5/8-k) (p/2+d) (p/2-d) (u*(5/8-k-p)) w)) (rebate 1 k p u d a b c)
    (rebate 2 k p u d a b c)
    (by rw [rebate_one]; exact hv)
  exact row_sum_le hdiscount (by simp) h₁ h₂ h₃

end
end Tri.Price

end PartPriceStageCore

section PartPriceSourceCore

open MeasureTheory Set TripleSwitch
open scoped ENNReal Classical

namespace Tri.Price
open LayerPolicy Angle

noncomputable section

theorem sourceBands {n : ℕ} (hn : 0 < n) {i : PrimeTriple} (hi : i ∈ allTriangleIndices n) :
    nodeExponent n i.1 ∈ sourceBand ∧ nodeExponent n i.2.1 ∈ sourceBand ∧
    nodeExponent n i.2.2 ∈ sourceBand ∧
      nodeExponent n i.1 + nodeExponent n i.2.1 + nodeExponent n i.2.2 = 1 := by
  obtain ⟨hs,h₁,h₂,h₃⟩ := mem_allTriangleIndices.mp hi
  have h : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hlo (j : ℕ) (hj : 2*n ≤ 7*j) : 2/7 ≤ nodeExponent n j := by
    rw [nodeExponent,div_le_div_iff₀ (by norm_num) h,mul_comm (j:ℝ)]
    exact_mod_cast hj
  have he : nodeExponent n i.1 + nodeExponent n i.2.1 + nodeExponent n i.2.2 = 1 := by
    rw [nodeExponent,nodeExponent,nodeExponent,← add_div,← add_div,div_eq_iff h.ne',one_mul]
    exact_mod_cast hs
  have ha := hlo _ h₁
  have hb := hlo _ h₂
  have hc := hlo _ h₃
  exact ⟨⟨ha,by linarith⟩,⟨hb,by linarith⟩,⟨hc,by linarith⟩,he⟩

variable {n : ℕ} {i : PrimeTriple} {X : ℝ × ℝ} {a b c u d k p : ℝ}

private theorem raw_active (h : continuousRaw a b c k p d u ≠ 0) :
    1/1000 ≤ u*(5/8-k-p) ∧ u*(5/8-k-p) ≤ p/2-d ∧ p/2+d ≤ 5/24 ∧
    ¬LayerRect (5/8-k) (p/2+d) (p/2-d) (u*(5/8-k-p)) a b c := by
  simp only [continuousRaw] at h
  split at h
  · rename_i hg
    refine ⟨hg.1,hg.2.1,hg.2.2,?_⟩
    intro hr
    exact h (by simp [continuousThirdDensity,continuousFourthDensity,hr])
  · exact (h rfl).elim

private theorem source_active (hn : 0 < n) (hi : i ∈ allTriangleIndices n) (hX : X ∈ priceDomain)
    (hd : d ∈ Icc (0:ℝ) (5/24)) (h : sourceAtom n i X u d ≠ 0) :
    1/1000 ≤ u*(5/8-X.1-X.2) ∧ u*(5/8-X.1-X.2) ≤ X.2/2-d ∧ X.2/2+d ≤ 5/24 ∧
    4/7 < 5/8-X.1 ∧
    rectThird (X.2/2+d) (X.2/2-d) (u*(5/8-X.1-X.2))
      (nodeExponent n i.1) (nodeExponent n i.2.1) (nodeExponent n i.2.2) < 5/8-X.1 := by
  have hraw : continuousRaw (nodeExponent n i.1) (nodeExponent n i.2.1)
      (nodeExponent n i.2.2) X.1 X.2 d u ≠ 0 := by
    intro he
    exact h (by rw [sourceAtom,he,ENNReal.ofReal_zero])
  obtain ⟨hz,hzy,hx,hr⟩ := raw_active hraw
  have hL : 4/7 < 5/8-X.1 := by
    obtain ⟨ha,hb,hc,hs⟩ := sourceBands hn hi
    have hb' := LayerRect.base (z:=u*(5/8-X.1-X.2)) hx
      (by linarith only [hd.1] : X.2/2-d ≤ X.2/2+d) ha.1 hb.1 hc.1 hs
    exact lt_of_not_ge fun hle => hr (hb'.lower hle)
  exact ⟨hz,hzy,hx,hL,lt_of_not_ge fun hge =>
    hr ((rectThird_level_iff hL (by linarith only [hX.1.1])).mp hge)⟩

private theorem source_le_tail (hn : 0 < n) (hi : i ∈ allTriangleIndices n)
    (hX : X ∈ priceDomain) (hu : u ∈ Icc (1/1000:ℝ) (1/3)) (hd : d ∈ Icc (0:ℝ) (5/24))
    (h : sourceAtom n i X u d ≠ 0) : sourceAtom n i X u d ≤ tailDensity X.1 X.2 u d := by
  obtain ⟨hz,hzy,hx,hL,hf⟩ := source_active hn hi hX hd h
  obtain ⟨he,hded⟩ := third_paid hX.1 hX.2 hu hd hz hzy hx hL hf
  rw [sourceAtom,tailDensity,ite_eq_left (And.intro hx hzy),he]
  exact ENNReal.ofReal_le_ofReal ((sub_le_self _ hded).trans_eq (by ring))

theorem source_of_core (h : CoreBound) : SourceBound := by
  intro n hn i hi X hX u hu d hd
  by_cases ha : sourceAtom n i X u d = 0
  · exact ha.le.trans zero_le
  obtain ⟨hz,hzy,hx,hL,hf⟩ := source_active hn hi hX hd ha
  obtain ⟨h₁,h₂,h₃,_⟩ := sourceBands hn hi
  rcases le_total u (1/14) with ht|ht
  · rw [ite_eq_left ht]
    exact (source_le_tail hn hi hX hu hd ha).trans (le_add_of_nonneg_right zero_le)
  exact (h n hn i hi X hX u hu d hd hz hzy hx hL hf ht h₁ h₂ h₃).trans
    (le_add_of_nonneg_left zero_le)

end
end Tri.Price

end PartPriceSourceCore

section PartPriceContinuous

open scoped ENNReal

namespace Tri.Price

/-- The positive part of each angular sample is bounded before the finite
angular quadrature. The final error tends to zero with the angular mesh. -/
theorem continuous_le_stage (n : ℕ) (hn : 2 ≤ n) :
    ENNReal.ofReal (LayerPolicy.continuousChargeSum n) ≤
      ENNReal.ofReal (gridMass n (fun _ => 1)) * smallTail (1/1000) +
        (∑ j ∈ Finset.range 4, stageTotal n j) + ENNReal.ofReal (4000000 * uniformError n) :=
  (source_of_core stageCore).to_stage n hn

end Tri.Price

end PartPriceContinuous
