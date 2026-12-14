import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ResidualColors
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Parity
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.RowIntegral
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Strata
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ResidualEstimate
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.EnergyStrata

section

noncomputable section

open Set Finset MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace HardFloor

theorem rankMass_param {k : ℕ} {r : ℝ → ℝ} (hr : Measurable r)
    {F : ℝ → (Fin (k+1) → ℝ) → ℝ≥0∞} (hf : Measurable (Function.uncurry F)) :
    Measurable (fun a ↦ rankMass (r a) (F a)) := by
  let U := {p : ℝ × (Fin k → ℝ) | p.2 ∈ simplex k (r p.1)}
  have hu : MeasurableSet U := by
    have he : U = (⋂ i : Fin k, {p : ℝ × (Fin k → ℝ) | 0 < p.2 i}) ∩
        {p : ℝ × (Fin k → ℝ) | ∑ i, p.2 i < r p.1} := by ext p; simp [U,simplex]
    rw [he]
    refine (MeasurableSet.iInter (fun i ↦ measurableSet_lt (measurable_const (a := (0:ℝ))) ((measurable_pi_apply i).comp measurable_snd))).inter ?_
    exact measurableSet_lt (Finset.measurable_sum _ (fun i _ ↦ (measurable_pi_apply i).comp measurable_snd)) (hr.comp measurable_fst)
  let v := fun p : ℝ × (Fin k → ℝ) ↦ coord (r p.1) p.2
  have hv : Measurable v := (coord_joint_measurable k).comp ((hr.comp measurable_fst).prodMk measurable_snd)
  let G := U.indicator (fun p : ℝ × (Fin k → ℝ) ↦ divided (F p.1) (v p))
  have hG : Measurable G := by
    apply Measurable.indicator _ hu
    exact (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_const.mul
      (Finset.measurable_prod _ (fun i _ ↦ (measurable_pi_apply i).comp hv))))).mul (hf.comp (measurable_fst.prodMk hv))
  have he (a : ℝ) : rankMass (r a) (F a) = ∫⁻ u, G (a,u) := by
    rw [rankMass,slice,← lintegral_indicator (simplex_measurable _ _)]
    rfl
  simpa only [he] using hG.lintegral_prod_right'

theorem residual_joint (n : ℕ) (L U : ℝ) : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.2 ∈ residualSite L U p.1} := by
  let x := fun (i : Fin n) (p : ℝ × (Fin n → ℝ)) ↦ p.2 i
  have hx (i : Fin n) : Measurable (x i) := (measurable_pi_apply i).comp measurable_snd
  have hZ : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ ∑ i, if x i p ≤ U-p.1 then x i p else 0) := by
    apply Finset.measurable_sum
    intro i _
    exact Measurable.ite (measurableSet_le (hx i) (measurable_const.sub measurable_fst)) (hx i) measurable_const
  have hs : {p : ℝ × (Fin n → ℝ) | p.2 ∈ residualSite L U p.1} =
      (⋂ i : Fin n, {p : ℝ × (Fin n → ℝ) | x i p < p.1}) ∩
        {p | (∑ i, if x i p ≤ U-p.1 then x i p else 0) < L-p.1} := by ext p; simp [residualSite,x]
  rw [hs]
  exact (MeasurableSet.iInter (fun i ↦ measurableSet_lt (hx i) measurable_fst)).inter
    (measurableSet_lt hZ (measurable_const.sub measurable_fst))

theorem residual_rank_measurable (k : ℕ) (c L U R : ℝ) (b : ℝ≥0∞) : Measurable (fun a ↦
    rankMass (k := k) (R-a) ((residualSite L U a).indicator (partWeight c b))) := by
  apply rankMass_param (measurable_const.sub measurable_id)
  have h := ((partWeight_measurable (k+1) c b).comp (measurable_snd (α := ℝ))).indicator (residual_joint (k+1) L U)
  convert h using 1
  funext p
  by_cases hp : p.2 ∈ residualSite L U p.1 <;> simp [Function.uncurry,hp]

def highMark (k m : ℕ) (c R U : ℝ) (b : ℝ≥0∞) :=
  if Odd (k+1+m) then rankMass (k := k) R (fun v ↦ ∑ i, (highSite U i).indicator (partWeight c b) v) else 0

def shortMark (k m : ℕ) (c R L U : ℝ) (b : ℝ≥0∞) :=
  if Odd (k+1+m) then rankMass (k := k) R (fun v ↦ ∑ i, (shortSite L U i).indicator (partWeight c b) v) else 0

theorem event_weighted {k m : ℕ} (c R L U b : ℝ) (hb : 0 ≤ b) (h : Odd (k+1+m)) :
    eventTerm k m c R L U b = rankMass (k := k) R
      ({v | hasCentralSubset v L U}.indicator (partWeight c (ENNReal.ofReal b))) := by
  rw [eventTerm,eventField,ite_eq_left h]
  congr 1
  funext v
  rw [ENNReal.ofReal_pow hb]
  by_cases hc : hasCentralSubset v L U
  · rw [Set.indicator_of_mem (show v ∈ {x | hasCentralSubset x L U} from hc),partWeight_eq_above]
    by_cases ha : v ∈ above c <;> simp [hc,ha]
  · simp [hc]

theorem event_marked_rank (k m : ℕ) {c R L U b : ℝ} (hb : 0 ≤ b) (hR : R = L+U) (hLU : L ≤ U) :
    eventTerm k m c R L U b + (highMark k m c R U (ENNReal.ofReal b)+shortMark k m c R L U (ENNReal.ofReal b)) ≤
      if Odd (k+1+m) then listTerm k (floorWeight c (ENNReal.ofReal b)) R else 0 := by
  by_cases h : Odd (k+1+m)
  · rw [highMark,shortMark,ite_eq_left h,ite_eq_left h,ite_eq_left h,event_weighted _ _ _ _ _ hb h]
    exact both_exclusion _ hR hLU
  · simp only [highMark,shortMark,eventTerm,eventField,ite_eq_right h,rankMass_zero,add_zero,le_refl]

theorem marked_budget (m : ℕ) {c R L U b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hr : 0 < R)
    (hR : R = L+U) (hLU : L ≤ U) :
    eventSum m c R L U b + ((∑' k, highMark (k+1) m c R U (ENNReal.ofReal b)) +
      ∑' k, shortMark (k+1) m c R L U (ENNReal.ofReal b)) ≤ ENNReal.ofReal (parityPoint m c b R) := by
  rw [← parity_list m hc hb hr]
  let H := fun k ↦ highMark k m c R U (ENNReal.ofReal b)
  let S := fun k ↦ shortMark k m c R L U (ENNReal.ofReal b)
  have hH : (∑' k, H (k+1)) ≤ ∑' k, H k := tsum_comp_le_tsum_of_injective Nat.succ_injective H
  have hS : (∑' k, S (k+1)) ≤ ∑' k, S k := tsum_comp_le_tsum_of_injective Nat.succ_injective S
  apply (add_le_add_right (add_le_add hH hS) _).trans
  rw [eventSum,← tsum_add,← tsum_add]
  exact tsum_le_tsum (fun k ↦ event_marked_rank k m hb hR hLU)

theorem marked_tsum (m : ℕ) (W : Set ℝ) (b : ℝ≥0∞) (F : ℕ → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (F i)) :
    (∑' k, if Odd (k+1+(m+1)) then ∫⁻ a in W, ENNReal.ofReal a⁻¹*(b*F k a) else 0) =
      ∫⁻ a in W, ENNReal.ofReal a⁻¹*(b*(∑' k, if Odd (k+1+(m+1)) then F k a else 0)) := by
  let f := fun k a ↦ if Odd (k+1+(m+1)) then F k a else 0
  have hfm (k : ℕ) : Measurable (f k) := by
    by_cases h : Odd (k+1+(m+1))
    · simpa only [f,ite_eq_left h] using hf k
    · simp only [f,ite_eq_right h]; exact measurable_const
  have he (k : ℕ) : (if Odd (k+1+(m+1)) then ∫⁻ a in W, ENNReal.ofReal a⁻¹*(b*F k a) else 0) =
      ∫⁻ a in W, ENNReal.ofReal a⁻¹*(b*f k a) := by
    by_cases h : Odd (k+1+(m+1)) <;> simp [f,h]
  simp_rw [he]
  have hm (k : ℕ) : Measurable (fun a : ℝ ↦ ENNReal.ofReal a⁻¹*(b*f k a)) :=
    (ENNReal.measurable_ofReal.comp measurable_inv).mul (measurable_const.mul (hfm k))
  rw [← lintegral_tsum (fun k ↦ (hm k).aemeasurable)]
  exact lintegral_congr (fun a ↦ by rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left])

theorem high_budget_integral (m : ℕ) {c R U b : ℝ} (hc : 0 < c) (hU : 0 ≤ U) (hcU : c ≤ U) (hb : 0 ≤ b) :
    (∑' k, highMark (k+1) m c R U (ENNReal.ofReal b)) =
      ∫⁻ a in Ioo U R, ENNReal.ofReal a⁻¹*(ENNReal.ofReal b*ENNReal.ofReal (parityPoint (m+1) c b (R-a))) := by
  simp only [highMark,show ∀ k : ℕ, k+1+1+m = k+1+(m+1) by omega,high_integral hU hcU ENNReal.ofReal_ne_top]
  rw [marked_tsum m _ _ (fun k a ↦ listTerm k (floorWeight c (ENNReal.ofReal b)) (R-a))
    (fun k ↦ (listTerm_measurable k (floorWeight_measurable _ _)).comp (measurable_const.sub measurable_id))]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro a ha
  dsimp only
  rw [parity_list _ hc hb (sub_pos.mpr ha.2)]

theorem short_budget_integral (m : ℕ) {c R L U b : ℝ} (hU : 0 ≤ U) (hL : L ≤ R) (hc : c ≤ U/2) :
    (∑' k, shortMark (k+1) m c R L U (ENNReal.ofReal b)) =
      ∫⁻ a in Ioo (U/2) L, ENNReal.ofReal a⁻¹*(ENNReal.ofReal b*shortResidual (m+1) c R L U (ENNReal.ofReal b) a) := by
  simp only [shortMark,show ∀ k : ℕ, k+1+1+m = k+1+(m+1) by omega,short_integral hU hL hc ENNReal.ofReal_ne_top]
  exact marked_tsum m _ _ _ (fun k ↦ residual_rank_measurable k c L U R (ENNReal.ofReal b))

end HardFloor
end AquilaSpline

end
end

section

noncomputable section

open Set Finset MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace HardFloor

theorem simplex_dilate {k : ℕ} {r t : ℝ} (hr : 0 < r) (u : Fin k → ℝ) :
    r • u ∈ simplex k (r*t) ↔ u ∈ simplex k t := by
  simp [simplex,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hr]

theorem coord_dilate {k : ℕ} (r t : ℝ) (u : Fin k → ℝ) :
    coord (r*t) (r • u) = r • coord t u := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [coord,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_sub]
  · simp [coord,Pi.smul_apply,smul_eq_mul]

theorem slice_dilate {k : ℕ} {r : ℝ} (hr : 0 < r) (t : ℝ)
    {F : (Fin (k+1) → ℝ) → ℝ≥0∞} (hf : Measurable F) :
    slice (r*t) F = ENNReal.ofReal (r^k) * slice t (fun x ↦ F (r • x)) := by
  let A := (simplex k (r*t)).indicator (fun u ↦ F (coord (r*t) u))
  have hA : Measurable A := (hf.comp (coord_measurable _)).indicator (simplex_measurable _ _)
  have h := lintegral_map (μ := (volume : Measure (Fin k → ℝ))) hA (measurable_const_smul r)
  rw [Measure.map_addHaar_smul _ hr.ne', Module.finrank_fintype_fun_eq_card,Fintype.card_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hr _)), lintegral_smul_measure] at h
  have h1 : (∫⁻ u, A u) = slice (r*t) F := by rw [show (∫⁻ u, A u) = _ from lintegral_indicator (simplex_measurable _ _) _]; rfl
  have h2 : (∫⁻ u : Fin k → ℝ, A (r • u)) = slice t (fun x ↦ F (r • x)) := by
    rw [slice,← lintegral_indicator (simplex_measurable _ _)]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ simplex k t
    · rw [Set.indicator_of_mem hu, ← coord_dilate, show A (r • u) = _ from Set.indicator_of_mem ((simplex_dilate hr u).mpr hu) _]
    · rw [Set.indicator_of_notMem hu, show A (r • u) = 0 from Set.indicator_of_notMem (fun q ↦ hu ((simplex_dilate hr u).mp q)) _]
  change ENNReal.ofReal (r^k)⁻¹ * (∫⁻ u, A u) = ∫⁻ u : Fin k → ℝ, A (r • u) at h
  rw [h1,h2] at h
  rw [← h,← mul_assoc,← ENNReal.ofReal_mul (pow_pos hr _).le,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),ENNReal.ofReal_one,one_mul]

theorem rankMass_dilate {k : ℕ} {r : ℝ} (hr : 0 < r) (t : ℝ)
    {F : (Fin (k+1) → ℝ) → ℝ≥0∞} (hf : Measurable F) :
    rankMass (r*t) F = ENNReal.ofReal r⁻¹ * rankMass t (fun x ↦ F (r • x)) := by
  rw [rankMass,slice_dilate hr _ (divided_measurable hf)]
  have he : (fun x ↦ divided F (r • x)) =
      fun x ↦ ENNReal.ofReal (r^(k+1))⁻¹ * divided (fun x ↦ F (r • x)) x := by
    funext x
    simp only [divided,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,←mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr (pow_pos hr _)).le]
    congr 2
    simp only [one_div,mul_inv_rev]
    ring
  rw [he,slice_const_mul _ _ ENNReal.ofReal_ne_top,← mul_assoc,← ENNReal.ofReal_mul (pow_pos hr _).le]
  have hr' : r^k*(r^(k+1))⁻¹ = r⁻¹ := by rw [pow_succ]; field_simp
  rw [hr']
  rfl

theorem hasCentralSubset_dilate {n : ℕ} {r : ℝ} (hr : 0 < r) (L U : ℝ) (x : Fin n → ℝ) :
    hasCentralSubset (r • x) L U ↔ hasCentralSubset x (L/r) (U/r) := by
  unfold hasCentralSubset
  apply exists_congr
  intro J
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,Set.mem_Icc,div_le_iff₀ hr,le_div_iff₀ hr]
  rw [mul_comm r]

theorem eventTerm_dilate (k m : ℕ) {r : ℝ} (hr : 0 < r) (t c L U s : ℝ) :
    eventTerm k m c (r*t) L U s = ENNReal.ofReal r⁻¹ * eventTerm k m (c/r) t (L/r) (U/r) s := by
  rw [eventTerm,rankMass_dilate hr _ (eventField_measurable _ _ _ _ _ _)]
  congr 1
  unfold eventTerm
  congr 1
  funext x
  unfold eventField
  split
  · have hv : r • x ∈ above c ∩ {w | hasCentralSubset w L U} ↔
        x ∈ above (c/r) ∩ {w | hasCentralSubset w (L/r) (U/r)} := by
      simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,hasCentralSubset_dilate hr]
      apply and_congr_left'
      change (∀ j, c ≤ r*x j) ↔ (∀ j, c/r ≤ x j)
      simp only [div_le_iff₀ hr,mul_comm r]
    by_cases h : x ∈ above (c/r) ∩ {w | hasCentralSubset w (L/r) (U/r)}
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem (hv.mpr h)]
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (fun q ↦ h (hv.mp q))]
  · rfl

theorem eventSum_dilate (m : ℕ) {r : ℝ} (hr : 0 < r) (t c L U s : ℝ) :
    eventSum m c (r*t) L U s = ENNReal.ofReal r⁻¹ * eventSum m (c/r) t (L/r) (U/r) s := by
  simp only [eventSum,eventTerm_dilate _ _ hr,ENNReal.tsum_mul_left]

end HardFloor
end AquilaSpline

end
end

section

noncomputable section

open Set Finset MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace HardFloor

theorem first_reflected :
    (∫ a in (1-rootHi^3)..(1-rootLo^3), dust (1-a)/a) = ∫ z in rootLo^3..rootHi^3, dust z/(1-z) := by
  have h := intervalIntegral.integral_comp_sub_left (a := 1-rootHi^3) (b := 1-rootLo^3) (fun z : ℝ ↦ dust z/(1-z)) 1
  simpa only [sub_sub_cancel] using h

theorem first_rejection (m : ℕ) {c : ℝ} (hc : 0 < c) (he : c ≤ 1/998) :
    ENNReal.ofReal ((normalScale c/2)*(56142781/100000000)) ≤
      ∫⁻ a in Ioo vetoUpper 1, ENNReal.ofReal a⁻¹ * (ENNReal.ofReal (4/3)*ENNReal.ofReal (parityPoint m c (4/3) (1-a))) := by
  let B := 1-rootHi^3
  let T := 1-rootLo^3
  let S := normalScale c/2
  have hscale := normalScale_floor hc he
  have hs : 0 ≤ S := by dsimp [S]; linarith
  have hu : vetoUpper ≤ B := by norm_num [B,rootHi,vetoUpper]
  have hBT : B ≤ T := by norm_num [B,T,rootHi,rootLo]
  have hT : T < 1 := by norm_num [T,rootLo]
  have hb : 0 < B := by norm_num [B,rootHi]
  have hap {a : ℝ} (ha : a ∈ Icc B T) : 0 < a ∧ rootLo^3 ≤ 1-a := ⟨hb.trans_le ha.1,by have h := ha.2; change a ≤ 1-rootLo^3 at h; linarith⟩
  let f := fun a ↦ S*(4/3)*(dust (1-a)/a)
  have hcont : ContinuousOn f (Icc B T) := by
    intro a ha
    have hp := hap ha
    have hz := (by norm_num [rootLo] : (0:ℝ) < rootLo^3).trans_le hp.2
    exact (continuousAt_const.mul (((dust_continuous hz.ne').comp (continuousAt_const.sub continuousAt_id)).div continuousAt_id hp.1.ne')).continuousWithinAt
  have hnn (a : ℝ) (ha : a ∈ Icc B T) : 0 ≤ f a :=
    mul_nonneg (mul_nonneg hs (by norm_num)) (div_nonneg (dust_nonnegative_above (hap ha).2) (hap ha).1.le)
  have hlow : S*(56142781/100000000) ≤ ∫ a in B..T, f a := by
    dsimp only [f,B,T]
    rw [intervalIntegral.integral_const_mul,first_reflected,mul_assoc]
    exact mul_le_mul_of_nonneg_left first_exclusion_integral hs
  apply (ENNReal.ofReal_le_ofReal hlow).trans
  rw [ofReal_interval_positive hBT hcont hnn]
  have hsub : Ioo B T ⊆ Ioo vetoUpper 1 := fun _ ha ↦ ⟨hu.trans_lt ha.1,ha.2.trans hT⟩
  apply (setLIntegral_mono' measurableSet_Ioo (g := fun a : ℝ ↦ ENNReal.ofReal a⁻¹ *
    (ENNReal.ofReal (4/3)*ENNReal.ofReal (parityPoint m c (4/3) (1-a)))) (fun a ha ↦ ?_)).trans
    (lintegral_mono_set hsub)
  have hh := hap (Ioo_subset_Icc_self ha)
  have hp := parity_dust_lower m hc he ((by norm_num [rootLo] : (3/998:ℝ) ≤ rootLo^3).trans hh.2)
  have hk : S*dust (1-a) ≤ parityPoint m c (4/3) (1-a) := by dsimp [S]; linarith
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4/3),← ENNReal.ofReal_mul (inv_nonneg.mpr hh.1.le)]
  apply ENNReal.ofReal_le_ofReal
  calc
    f a = (a⁻¹*(4/3))*(S*dust (1-a)) := by dsimp [f]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (mul_nonneg (inv_nonneg.mpr hh.1.le) (by norm_num))
    _ = _ := by ring

theorem eventUnit (m : ℕ) {c : ℝ} (hc : 0 < c) (he : c ≤ 1/998) :
    eventSum m c 1 vetoLower vetoUpper (4/3) ≤ ENNReal.ofReal ((normalScale c/2)*(359/1000)) := by
  let S := normalScale c/2
  let E := eventSum m c 1 vetoLower vetoUpper (4/3)
  have hscale := normalScale_floor hc he
  have hs : 0 ≤ S := by dsimp [S]; linarith
  have hb := marked_budget m (c := c) (R := 1) (b := (4/3:ℝ)) (L := vetoLower) (U := vetoUpper)
    hc (by norm_num) (by norm_num) (by norm_num [vetoLower,vetoUpper]) (by norm_num [vetoLower,vetoUpper])
  rw [high_budget_integral m hc (by norm_num [vetoUpper]) (he.trans (by norm_num [vetoUpper])) (by norm_num),
    short_budget_integral m (by norm_num [vetoUpper]) (by norm_num [vetoLower,vetoUpper]) (he.trans (by norm_num [vetoUpper]))] at hb
  have hbelow := (add_le_add_right (add_le_add (first_rejection (m+1) hc he) (marked_rejection (m+1) hc he)) E).trans hb
  have hup := parity_unit_upper m hc he
  have hrat : (100357129663/100269727662:ℝ) ≤ 359/1000+56142781/100000000+8059206/100000000 := by norm_num
  have hcap := mul_le_mul_of_nonneg_left hrat hs
  have hsum : parityPoint m c (4/3) 1 ≤ S*(359/1000)+(S*(56142781/100000000)+S*(8059206/100000000)) := by
    dsimp [S] at hcap ⊢
    linarith
  have hfin := hbelow.trans (ENNReal.ofReal_le_ofReal hsum)
  rw [ENNReal.ofReal_add (mul_nonneg hs (by norm_num)) (add_nonneg (mul_nonneg hs (by norm_num)) (mul_nonneg hs (by norm_num))),
    ← ENNReal.ofReal_add (mul_nonneg hs (by norm_num)) (mul_nonneg hs (by norm_num))] at hfin
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hfin

theorem eventWindow_mono (m : ℕ) (c R b : ℝ) {L U l u : ℝ} (hL : L ≤ l) (hU : u ≤ U) :
    eventSum m c R l u b ≤ eventSum m c R L U b := by
  apply tsum_le_tsum
  intro k
  apply rankMass_mono
  intro v
  by_cases h : Odd (k+1+m)
  · simp only [eventField,ite_eq_left h]
    by_cases hv : v ∈ above c ∩ {p | hasCentralSubset p l u}
    · obtain ⟨hc,J,hJ⟩ := hv
      have hl : v ∈ above c ∩ {p | hasCentralSubset p L U} := ⟨hc,J,hL.trans hJ.1,hJ.2.trans hU⟩
      rw [Set.indicator_of_mem hl,Set.indicator_of_mem (show v ∈ above c ∩ {p | hasCentralSubset p l u} from ⟨hc,J,hJ⟩)]
    · rw [Set.indicator_of_notMem hv]
      exact zero_le
  · simp only [eventField,ite_eq_right h,le_refl]

theorem normalScale_dilate {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    R⁻¹*((normalScale (c/R)/2)*(359/1000)) = Fit.eventBound c R := by
  have hp : (c/R)^(-(4/3):ℝ) = c^(-(4/3):ℝ)*R^(4/3:ℝ) := by
    rw [Real.div_rpow hc.le hR.le,Real.rpow_neg hR.le,div_inv_eq_mul]
  rw [Fit.eventBound,normalScale,hp,principal,Real.rpow_sub_one hR.ne']
  ring

theorem fit_event_estimate : Fit.eventEstimate := by
  intro m c R hc hcut hR0 hR1
  have hr : 0 < R := by linarith
  have hc' := div_pos hc hr
  have he : c/R ≤ 1/998 := (div_le_iff₀ hr).mpr (by linarith)
  have hw := (Fit.width_range hR0 hR1).2.2.2
  have hw' : Fit.width R ≤ (421/100000)*R := by linarith
  have hl : vetoLower ≤ (R/2-Fit.width R)/R := by apply (le_div_iff₀ hr).mpr; dsimp [vetoLower,vetoUpper]; linarith
  have hu : (R/2+Fit.width R)/R ≤ vetoUpper := by apply (div_le_iff₀ hr).mpr; dsimp [vetoUpper]; linarith
  have H := (eventWindow_mono m (c/R) 1 (4/3) hl hu).trans (eventUnit m hc' he)
  have dh := eventSum_dilate m hr 1 c (R/2-Fit.width R) (R/2+Fit.width R) (4/3)
  rw [mul_one] at dh
  rw [dh,← normalScale_dilate hc hr,ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
  exact mul_le_mul_right H _

end HardFloor
end AquilaSpline

end
end
