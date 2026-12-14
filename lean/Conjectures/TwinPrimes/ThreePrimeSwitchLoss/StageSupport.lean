import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.StageDefinition
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.LayerEvents
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.AxisMoments
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.PriceCover
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.SieveMarginal
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.WindowFailures
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.FrameGeometry

section PartPriceStageDensity

open MeasureTheory Set Finset TripleSwitch
open scoped ENNReal Classical

namespace Tri.Price
open LayerBox Angle

noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {k p u v d : Ω → ℝ}

theorem measurableMarginal : Measurable marginalU := by
  have hF := LayerPolicy.change_measurable_F
  have hf := LayerPolicy.change_measurable_f
  unfold marginalU marginalZ marginalSlope
  fun_prop

theorem measurableUWeight (j : ℕ) : Measurable (uWeight j) := by
  have hh : Measurable fourthJHigh := by unfold fourthJHigh; fun_prop
  have hl : Measurable fourthJLow := by unfold fourthJLow; fun_prop
  match j with
  | 0 => exact hh.add hl
  | 1 => exact hh
  | 2 => exact hl
  | 3 => exact (measurableMarginal.sub hh).sub hl
  | _+4 => exact measurable_const

theorem measurableVDensity (j : ℕ) : Measurable (vDensity j) := by
  unfold vDensity
  split <;> fun_prop

theorem measurable_stageDensity (n j : ℕ)
    (hk : Measurable k) (hp : Measurable p) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun i => stageDensity n j ⟨k i,p i,u i,v i⟩) := by
  have hL : Measurable (fun i => (5/8-k i-p i)^2) := by fun_prop
  exact (((((measurableUWeight j).comp hu).mul ((measurableVDensity j).comp hv)).div hL).mul
    (measurable_paid n j hk hp hu hv)).ennreal_ofReal

theorem measurable_tailDensity
    (hk : Measurable k) (hp : Measurable p) (hu : Measurable u) (hd : Measurable d) :
    Measurable (fun i => tailDensity (k i) (p i) (u i) (d i)) := by
  have h := measurableMarginal
  unfold tailDensity stripKernel
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  rw [ofPred_and]
  apply MeasurableSet.inter
  · apply measurableSet_le <;> fun_prop
  · apply measurableSet_le <;> fun_prop

theorem eventFlag_mass_nonneg (n j : ℕ) (r : Point) (d : ℝ) :
    0 ≤ gridMass n (eventFlag n j r d) := by
  refine div_nonneg (sum_nonneg fun i _ => mul_nonneg ?_
    (div_nonneg (cost_nonneg n i) (sq_nonneg _))) (by norm_num)
  unfold eventFlag
  split <;> norm_num

theorem eventFlag_support {n j : ℕ} {r : Point} {d : ℝ}
    (h : gridMass n (eventFlag n j r d) ≠ 0) :
    0 ≤ d ∧ r.p/2+d ≤ 5/24 ∧ third r ≤ r.p/2-d := by
  by_contra he
  have hzero : eventFlag n j r d = fun _ => (0:ℝ) := by
    funext i
    exact ite_eq_right (fun e => he ⟨e.1,e.2.1,e.2.2.1⟩)
  simp [hzero,gridMass] at h

theorem stripKernel_mul (p d : ℝ) :
    stripKernel p d = 1/((p/2+d)*(p/2-d)) := by
  unfold stripKernel
  congr 1
  ring

theorem stripKernel_bound {p d h : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (hy : h ≤ p/2-d) :
    0 ≤ stripKernel p d ∧ stripKernel p d ≤ 1/h^2 := by
  have hm : h^2 ≤ (p/2+d)*(p/2-d) :=
    (sq h).le.trans (mul_le_mul (by linarith) hy hh.le (by linarith))
  rw [stripKernel_mul]
  exact ⟨one_div_nonneg.mpr ((sq_nonneg _).trans hm),
    one_div_le_one_div_of_le (by positivity) hm⟩

end
end Tri.Price

end PartPriceStageDensity

section PartPriceUIntervals

open MeasureTheory Set Finset
open scoped ENNReal

namespace Tri.Price

def stageLowerDenominator (j : ℕ) : ℕ :=
  if j = 1 then 5 else if j = 3 then 14 else 6

def stageRows (j : ℕ) : List Row := uRows.filter (fun r => Nat.beq r.stage j)

private def rowChain (a d : ℕ) : List Row → Bool
  | [] => Nat.beq (3*a) d
  | r::rs =>
      Nat.ble 1 r.den && (Nat.ble (r.lo+1) r.hi &&
      (Nat.beq (r.lo*d) (a*r.den) && rowChain r.hi r.den rs))

private theorem uRows_chain {j : ℕ} (hj : j < 4) :
    rowChain 1 (stageLowerDenominator j) (stageRows j) = true := by
  interval_cases j <;> decide

theorem uRows_geometry {r : Row} (hr : r ∈ uRows) : r.stage < 4 ∧ r.lo ≤ r.hi ∧ r.hi < r.den := by
  let test : Row → Bool := fun r => Nat.ble (r.stage+1) 4 &&
    (Nat.ble r.lo r.hi && Nat.ble (r.hi+1) r.den)
  have hc : uRows.all test = true := by decide
  have h := List.all_eq_true.mp hc r hr
  simpa only [test,Bool.and_eq_true,Nat.ble_eq,Nat.succ_le_iff] using h

private theorem rowChain_integral {a d : ℕ} {L : List Row} (hd : 0 < d)
    (h : rowChain a d L = true) (g : ℝ → ℝ≥0∞) :
    (a:ℝ)/d ≤ 1/3 ∧
      (∫⁻ u in Set.Ioc ((a:ℝ)/d) (1/3), g u) =
        (L.map fun r => ∫⁻ u in Set.Ioc (uRowLo r:ℝ) (uRowHi r:ℝ), g u).sum := by
  induction L generalizing a d with
  | nil =>
    have hNat : 3*a = d := Nat.beq_eq.mp h
    have hh : 3*(a:ℝ) = (d:ℝ) := by exact_mod_cast hNat
    have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
    have he : (a:ℝ)/d = 1/3 := (div_eq_iff hd'.ne').mpr (by linarith)
    simp [he]
  | cons r rs ih =>
    simp only [rowChain,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
    obtain ⟨hden,hab,he,hrest⟩ := h
    have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
    have hd₁ : 0 < (r.den:ℝ) := Nat.cast_pos.mpr hden
    obtain ⟨hHi,hSum⟩ := ih hden hrest
    have hL : (uRowLo r:ℝ) = (a:ℝ)/d := by
      simp only [uRowLo,Rat.cast_div,Rat.cast_natCast]
      apply (div_eq_div_iff hd₁.ne' hd'.ne').mpr
      exact_mod_cast he
    have hR : (uRowHi r:ℝ) = (r.hi:ℝ)/r.den := by
      simp only [uRowHi,Rat.cast_div,Rat.cast_natCast]
    have hLR : (a:ℝ)/d ≤ (r.hi:ℝ)/r.den := by
      rw [← hL,← hR]
      simp only [uRowLo,uRowHi,Rat.cast_div,Rat.cast_natCast]
      have hh : r.lo ≤ r.hi := by omega
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) hd₁.le
    have hdisj : Disjoint (Set.Ioc ((a:ℝ)/d) ((r.hi:ℝ)/r.den))
        (Set.Ioc ((r.hi:ℝ)/r.den) (1/3)) := by
      apply Set.disjoint_left.mpr
      exact fun x hx hx' => (not_lt_of_ge hx.2) hx'.1
    refine ⟨hLR.trans hHi,?_⟩
    rw [← Set.Ioc_union_Ioc_eq_Ioc hLR hHi,lintegral_union measurableSet_Ioc hdisj,hSum]
    simp only [List.map_cons,List.sum_cons,hL,hR]

theorem stageRows_lintegral {j : ℕ} (hj : j < 4) (g : ℝ → ℝ≥0∞) :
    (∫⁻ u in Set.Icc (1/(stageLowerDenominator j:ℝ)) (1/3), g u) =
      ((stageRows j).map fun r => ∫⁻ u in Set.Icc (uRowLo r:ℝ) (uRowHi r:ℝ), g u).sum := by
  have hd : 0 < stageLowerDenominator j := by
    unfold stageLowerDenominator
    split
    · decide
    · split <;> decide
  simpa only [Nat.cast_one,Measure.restrict_congr_set Ioc_ae_eq_Icc] using
    (rowChain_integral hd (uRows_chain hj) g).2

theorem uRows_sum_stages (F : Row → ℝ≥0∞) :
    (∑ j ∈ range 4, ((stageRows j).map F).sum) = (uRows.map F).sum := by
  have h (L : List Row) (hL : ∀ r ∈ L, r.stage < 4) :
      (∑ j ∈ range 4, ((L.filter fun r => Nat.beq r.stage j).map F).sum) = (L.map F).sum := by
    induction L with
    | nil => simp
    | cons r rs ih =>
      have hr := hL r List.mem_cons_self
      have hTail := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
      calc
        _ = ∑ j ∈ range 4, ((if r.stage=j then F r else 0) +
            ((rs.filter fun r => Nat.beq r.stage j).map F).sum) := by
          refine sum_congr rfl fun j _ => ?_
          by_cases he : r.stage = j <;> simp [Nat.beq_eq,he]
        _ = _ := by
          rw [sum_add_distrib,hTail]
          simp [hr]
  exact h uRows (fun r hr => (uRows_geometry hr).1)

end Tri.Price

end PartPriceUIntervals

section PartPriceStageInvoice

open MeasureTheory Set Finset
open scoped ENNReal

namespace Tri.Price

noncomputable section

def rowDensity (n : ℕ) (r : Row) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Icc (uRowLo r:ℝ) (uRowHi r:ℝ),
    ∫⁻ v in Icc (0:ℝ) 1, stageDensity n r.stage ⟨x.1,x.2,u,v⟩

theorem stageLo_eq {j : ℕ} (hj : j < 4) : stageLo j = 1/(stageLowerDenominator j:ℝ) := by
  interval_cases j <;> norm_num [stageLo,stageLowerDenominator]

private theorem stageRows_stage {j : ℕ} {r : Row} (hr : r ∈ stageRows j) : r.stage = j :=
  Nat.beq_eq.mp (List.mem_filter.mp hr).2

private def stageRowIntegral (n j : ℕ) (x : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Icc (stageLo j) (1/3),
    ∫⁻ v in Icc (0:ℝ) 1, stageDensity n j ⟨x.1,x.2,u,v⟩

private theorem stageDensity_measurable_prod (n j : ℕ) :
    Measurable (fun x : ((ℝ × ℝ) × ℝ) × ℝ => stageDensity n j ⟨x.1.1.1,x.1.1.2,x.1.2,x.2⟩) :=
  measurable_stageDensity n j
    (measurable_fst.comp (measurable_fst.comp measurable_fst))
    (measurable_snd.comp (measurable_fst.comp measurable_fst))
    (measurable_snd.comp measurable_fst) measurable_snd

theorem rowDensity_measurable (n : ℕ) (r : Row) :
    Measurable (rowDensity n r) :=
  (stageDensity_measurable_prod n r.stage).lintegral_prod_right'.lintegral_prod_right'

private theorem stageRowIntegral_measurable (n j : ℕ) :
    Measurable (stageRowIntegral n j) :=
  (stageDensity_measurable_prod n j).lintegral_prod_right'.lintegral_prod_right'

private theorem stageRowIntegral_eq {n j : ℕ} (hj : j < 4) (x : ℝ × ℝ) :
    stageRowIntegral n j x = ((stageRows j).map (fun r => rowDensity n r x)).sum := by
  unfold stageRowIntegral
  rw [stageLo_eq hj, stageRows_lintegral hj]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [rowDensity,stageRows_stage hr]

private theorem lintegral_sum_range {F : ℕ → ℝ × ℝ → ℝ≥0∞} (k : ℕ)
    (h : ∀ j < k, AEMeasurable (F j) (volume.restrict priceDomain)) :
    (∫⁻ x in priceDomain, ∑ j ∈ range k, F j x) =
      ∑ j ∈ range k, ∫⁻ x in priceDomain, F j x := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [sum_range_succ]
    rw [lintegral_add_right' (fun x => ∑ j ∈ range k, F j x) (h k (Nat.lt_succ_self _)),
      ih (fun j hj => h j (by omega))]

theorem stageTotal_sum (n : ℕ) :
    (∑ j ∈ range 4, stageTotal n j) = ∫⁻ x in priceDomain, (uRows.map (fun r => rowDensity n r x)).sum := by
  change (∑ j ∈ range 4, ∫⁻ x in priceDomain, stageRowIntegral n j x) = _
  rw [← lintegral_sum_range 4 (fun j _ => (stageRowIntegral_measurable n j).aemeasurable)]
  apply lintegral_congr
  intro x
  calc
    (∑ j ∈ range 4, stageRowIntegral n j x) =
        ∑ j ∈ range 4, ((stageRows j).map (fun r => rowDensity n r x)).sum := by
          exact sum_congr rfl fun j hj => stageRowIntegral_eq (mem_range.mp hj) x
    _ = _ := uRows_sum_stages (fun r => rowDensity n r x)

theorem stageTotal_invoice {cost : ℕ} (hInv : Invoice uRows cost) (ht : cost < whole)
    (n : ℕ)
    (hActive : ∀ r ∈ uRows, ∀ᵐ x ∂(volume.restrict priceDomain), rowDensity n r x ≠ 0 → ActivePair r x)
    (hSlabs : ∀ r ∈ uRows, ∀ m : Mesh, 0 < m.count → 0 < m.density →
      totalCost r m < whole → SlabBounds r m (rowDensity n r)) :
    (whole:ℝ≥0∞)*(∑ j ∈ range 4, stageTotal n j) ≤ (cost:ℝ≥0∞) := by
  rw [stageTotal_sum n]
  exact hInv.integral_bound ht (rowDensity n) (fun _ hr => (uRows_geometry hr).2)
    (fun r _ => (rowDensity_measurable n r).aemeasurable) hActive hSlabs

end

end Tri.Price

end PartPriceStageInvoice

section PartPriceActiveSupport

namespace Tri.Price

open MeasureTheory Filter Set LayerPolicy LayerBox
open scoped ENNReal

noncomputable section

private theorem scale_positive : 0 < (scale:ℝ) := by norm_num [scale]

private theorem scaled_budget (k : ℝ) : (pBudget:ℝ)-k*scale = (5/8-k)*(scale:ℝ) := by
  norm_num [pBudget,scale]
  ring

private theorem scaled_alpha (L : ℝ) : pAlphaReal ((5/8-L)*(scale:ℝ)) = (2*L-1)*scale := by
  unfold pAlphaReal
  ring

private theorem scaled_beta (L : ℝ) : pBetaReal ((5/8-L)*(scale:ℝ)) = (2*(1-L)/3)*scale := by
  unfold pBetaReal
  ring

private theorem scaled_middle (L q : ℝ) :
    (pAlphaReal ((5/8-L)*(scale:ℝ)) ≤ q*scale ∧ q*scale ≤ pBetaReal ((5/8-L)*(scale:ℝ))) ↔
      Tri.LayerR L q := by
  simp only [scaled_alpha,scaled_beta,mul_le_mul_iff_left₀ scale_positive,Tri.LayerR]

structure RowChecks (r : Row) : Prop where
  den_pos : 0 < r.den
  den_le : r.den ≤ 2000
  lo_lt_hi : r.lo < r.hi
  ratio_le : r.ratio ≤ 1000
  center_le : r.center ≤ 65536
  stage2_cut : r.stage = 2 → 5*r.hi ≤ r.den ∨ r.den ≤ 5*r.lo

theorem uRows_checks {r : Row} (hr : r ∈ uRows) : RowChecks r := by
  let test (r : Row) : Bool := Nat.ble 1 r.den && (Nat.ble r.den 2000 &&
    (Nat.ble (r.lo+1) r.hi && (Nat.ble r.ratio 1000 && (Nat.ble r.center 65536 &&
      (!(r.stage == 2) || (Nat.ble (5*r.hi) r.den || Nat.ble r.den (5*r.lo)))))))
  have hCheck : uRows.all test = true := by decide
  have hh := List.all_eq_true.mp hCheck r hr
  simp only [test,Bool.and_eq_true,Nat.ble_eq] at hh
  obtain ⟨hDen,hLimit,hOrder,hRatio,hCenter,hCut⟩ := hh
  refine ⟨by omega,hLimit,by omega,hRatio,hCenter,?_⟩
  intro hStage
  simpa [hStage] using hCut

theorem uRows_stage2_cut {r : Row} (hr : r ∈ uRows) :
    r.stage = 2 → 5*r.hi ≤ r.den ∨ r.den ≤ 5*r.lo := (uRows_checks hr).stage2_cut

theorem uRows_ratio_bounds {r : Row} (hr : r ∈ uRows) :
    1/14 ≤ (r.lo:ℝ)/r.den ∧ (r.hi:ℝ)/r.den ≤ 1/3 := by
  let test := fun r : Row => Nat.ble r.den (14*r.lo) && Nat.ble (3*r.hi) r.den
  have hCheck : uRows.all test = true := by decide
  have h := List.all_eq_true.mp hCheck r hr
  simp only [test,Bool.and_eq_true,Nat.ble_eq] at h
  have hd : (0:ℝ) < r.den := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (uRows_geometry hr).2.2)
  have h₁ : (r.den:ℝ) ≤ 14*r.lo := by exact_mod_cast h.1
  have h₂ : (3:ℝ)*r.hi ≤ r.den := by exact_mod_cast h.2
  exact ⟨(le_div_iff₀ hd).mpr (by linarith),(div_le_iff₀ hd).mpr (by linarith)⟩

private theorem rowInterval_eq (r : Row) :
    Icc (uRowLo r : ℝ) (uRowHi r : ℝ) = Icc ((r.lo:ℝ)/r.den) ((r.hi:ℝ)/r.den) := by
  simp only [uRowLo,uRowHi,Rat.cast_div,Rat.cast_natCast]

private theorem stage_success_forbidden {j : ℕ} {r : Point} {d a b c M : ℝ}
    (hM : stageLevel j r ≤ M) (hTop : M ≤ 5/8) (h : stageEvent j r d a b c) :
    ¬ Tri.LayerX M (r.p/2+d) (r.p/2-d) (third r) := by
  obtain ⟨_,_,_,_,_,_,hC,_⟩ := h
  have hC' := hC.trans_le hM
  have hLo := (rectThird_spec _ _ _ _ _ _).1.1.trans_lt hC'
  intro hX
  exact hC'.not_ge ((rectThird_level_iff hLo hTop).mpr (Or.inl hX))

theorem activePair_of_stageEvent {r : Row} (hr : r ∈ uRows) {x : ℝ × ℝ} (hx : x ∈ priceDomain)
    {u v d a b c : ℝ} (hu : u ∈ Icc ((r.lo:ℝ)/r.den) ((r.hi:ℝ)/r.den))
    (h : stageEvent r.stage ⟨x.1,x.2,u,v⟩ d a b c) : ActivePair r x := by
  let s : Point := ⟨x.1,x.2,u,v⟩
  let L := level s
  let X := x.2/2+d
  let Y := x.2/2-d
  let z := third s
  have hxy : X+Y = x.2 := by dsimp [X,Y]; ring
  have hL : L = 5/8-x.1 := rfl
  have hZ : z = u*(L-x.2) := rfl
  have hαK : x.1*scale = (5/8-L)*(scale:ℝ) := by rw [hL]; ring
  have hyGeom : x.1 ∈ Icc (0:ℝ) (3/56) ∧ x.2 ∈ Icc (0:ℝ) (5/12) := hx
  have hδ : 0 < L-x.2 := by rw [hL]; linarith [hyGeom.1.2,hyGeom.2.2]
  have hL₁ : L ≤ 5/8 := by rw [hL]; linarith [hyGeom.1.1]
  have hu₀ : 0 < u := (by norm_num : (0:ℝ) < 1/14).trans_le ((uRows_ratio_bounds hr).1.trans hu.1)
  have hu₁ : u ≤ 1/3 := hu.2.trans (uRows_ratio_bounds hr).2
  have hM : stageLevel r.stage s ≤ L := by
    unfold stageLevel
    split
    · change x.2+3*z ≤ L
      have hmul := mul_le_mul_of_nonneg_right hu₁ hδ.le
      rw [hZ]
      linarith
    · exact le_rfl
  have hXfail : ¬ Tri.LayerX L X Y z := stage_success_forbidden hM hL₁ h
  obtain ⟨hd,hX,hY,_,_,_,_,_⟩ := h
  change X ≤ 5/24 at hX
  change z ≤ Y at hY
  have hz₀ : 0 < z := hZ ▸ mul_pos hu₀ hδ
  have hα : X < 2*L-1 := by
    by_contra! hn
    exact hXfail (Or.inl ⟨hn,by linarith only [hX,hL₁]⟩)
  have hp₀ : 0 < x.2 := by dsimp [Y] at hY; linarith only [hz₀,hY,hd]
  have hP : x.2 ≤ 2*(2*L-1) := by dsimp [X] at hα; linarith
  have hGuard : 2*u*L ≤ x.2*(1+2*u) := by
    have hZB : 2*z ≤ x.2 := by dsimp [Y] at hY; linarith
    rw [hZ] at hZB
    nlinarith only [hZB]
  have hzp : u*((pBudget:ℝ)-x.1*scale-x.2*scale) = z*scale := by
    rw [scaled_budget,hZ,hL]
    ring
  refine ⟨u,hu.1,hu.2,mul_pos hp₀ scale_positive,?_,?_,?_,?_⟩
  · rw [hαK,scaled_alpha,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hP scale_positive.le
  · rw [scaled_budget,← hL]
    apply (div_le_iff₀ (by linarith only [hu₀] : 0 < 1+2*u)).mpr
    calc
      2*u*(L*scale) = (2*u*L)*scale := by ring
      _ ≤ (x.2*(1+2*u))*scale := mul_le_mul_of_nonneg_right hGuard scale_positive.le
      _ = x.2*scale*(1+2*u) := by ring
  · rw [hαK,scaled_middle]
    intro hR
    exact hXfail (Or.inr (Or.inl (hxy.symm ▸ hR)))
  · rw [hzp,hαK,← add_mul,scaled_middle]
    intro hR
    exact hXfail (Or.inr (Or.inr (Or.inr (Or.inr (hxy.symm ▸ hR)))))

theorem not_clearedPair_of_stageEvent {x : ℝ × ℝ} {u v d a b c : ℝ}
    (h : stageEvent 0 ⟨x.1,x.2,u,v⟩ d a b c) : ¬ ClearedPair x u := by
  let s : Point := ⟨x.1,x.2,u,v⟩
  let M := safety s
  let z := third s
  let X := x.2/2+d
  let Y := x.2/2-d
  have hxy : X+Y = x.2 := by dsimp [X,Y]; ring
  have hM : stageLevel 0 s = M := by simp [stageLevel,M]
  have hz : u*((pBudget:ℝ)-x.1*scale-x.2*scale) = z*scale := by
    rw [scaled_budget]
    unfold z LayerBox.third LayerBox.level
    change u*((5/8-x.1)*scale-x.2*scale) = u*(5/8-x.1-x.2)*scale
    ring
  have h3z : 3*u*((pBudget:ℝ)-x.1*scale-x.2*scale) = 3*(z*scale) := by
    rw [mul_assoc,hz]
  have hk : (pBudget:ℝ)-x.2*scale-3*u*((pBudget:ℝ)-x.1*scale-x.2*scale) = (5/8-M)*scale := by
    rw [scaled_budget x.2,h3z]
    unfold M safety
    change (5/8-x.2)*scale-3*(z*scale) = (5/8-(x.2+3*z))*scale
    ring
  have hLo : 4/7 < M := by
    obtain ⟨_,_,_,_,_,_,hC,_⟩ := h
    exact (rectThird_spec _ _ _ _ _ _).1.1.trans_lt (hC.trans_le hM.le)
  intro hCleared
  unfold ClearedPair at hCleared
  dsimp only at hCleared
  rw [hk,hz,← add_mul,scaled_middle,scaled_middle] at hCleared
  rcases hCleared with hLow|hP|hPZ
  · have hSub := (mul_le_mul_iff_left₀ scale_positive).mp (show (3/56:ℝ)*scale ≤ (5/8-M)*scale by
      convert hLow using 1 <;> ring)
    linarith
  · have hTop : M ≤ 5/8 := by have hbound := hP.1.trans hP.2; linarith
    exact stage_success_forbidden hM.le hTop h (Or.inr (Or.inl (hxy.symm ▸ hP)))
  · have hTop : M ≤ 5/8 := by have hbound := hPZ.1.trans hPZ.2; linarith
    exact stage_success_forbidden hM.le hTop h (Or.inr (Or.inr (Or.inr (Or.inr (hxy.symm ▸ hPZ)))))

theorem rowDensity_active (n : ℕ) {r : Row} (hr : r ∈ uRows) :
    ∀ᵐ x ∂(volume.restrict priceDomain), rowDensity n r x ≠ 0 → ActivePair r x := by
  filter_upwards [ae_restrict_mem priceDomain_measurable] with x hx
  intro h
  by_contra hNo
  apply h
  unfold rowDensity
  rw [rowInterval_eq]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hzero (v : ℝ) : stageDensity n r.stage ⟨x.1,x.2,u,v⟩ = 0 := by
    by_contra hpos
    obtain ⟨d,a,b,c,he⟩ := stageDensity_nonzero hpos
    exact hNo (activePair_of_stageEvent hr hx hu he)
  simp [hzero]

theorem rowDensity_cleared_zero (n : ℕ) {r : Row} (hStage : r.stage = 0) {x : ℝ × ℝ}
    (h : ∀ u ∈ Icc ((r.lo:ℝ)/r.den) ((r.hi:ℝ)/r.den), ClearedPair x u) : rowDensity n r x = 0 := by
  unfold rowDensity
  rw [rowInterval_eq,hStage]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hzero (v : ℝ) : stageDensity n 0 ⟨x.1,x.2,u,v⟩ = 0 := by
    by_contra hpos
    obtain ⟨d,a,b,c,he⟩ := stageDensity_nonzero hpos
    exact not_clearedPair_of_stageEvent he (h u hu)
  simp [hzero]

theorem rowDensity_skipUnsafe_ae_zero (n : ℕ) {r : Row} (hr : r ∈ uRows) {kl kh pl ph : ℕ}
    (hSkip : skipUnsafe r kl kh pl ph = true) :
    ∀ᵐ x ∂(volume.restrict (priceCell kl kh pl ph)), rowDensity n r x = 0 :=
  skipUnsafe_ae_zero (uRows_checks hr).lo_lt_hi.le (uRows_geometry hr).2.2 hSkip
    (Eventually.of_forall (fun _ hStage h => rowDensity_cleared_zero n hStage h))

end
end Tri.Price

end PartPriceActiveSupport

section PartPriceSmallTail

open MeasureTheory Set Filter
open scoped ENNReal

namespace Tri.Price

noncomputable section

private theorem small_marginal :
    (∫⁻ u in Icc (1/1000:ℝ) (1/14), ENNReal.ofReal (marginalU u)) ≤
    ENNReal.ofReal (28/6227020800) := by
  have hc : ContinuousOn marginalU (Icc (1/1000:ℝ) (1/14)) :=
    marginalZ_continuousOn.mono fun u hu => ⟨lt_of_lt_of_le (by norm_num) hu.1,
      le_trans hu.2 (by norm_num)⟩
  have hi : IntegrableOn marginalU (Icc (1/1000:ℝ) (1/14)) volume := hc.integrableOn_Icc
  have hp : 0 ≤ᵐ[volume.restrict (Icc (1/1000:ℝ) (1/14))] marginalU := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact marginalZ_nonneg (lt_of_lt_of_le (by norm_num) hu.1) (by linarith [hu.2])
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1/1000:ℝ) ≤ 1/14),
    marginal_u_mass (by norm_num) (by norm_num) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have h := marginal_tail_mass (n:=13) (b:=999) (by norm_num) (by norm_num)
  rw [marginal_integral (by norm_num) (by norm_num)] at h
  norm_num [Nat.factorial] at h ⊢
  exact h

private theorem small_d_kernel {k p u d : ℝ} (hd : 0 ≤ d)
    (hl : 13/84 ≤ 5/8-k-p) (hu : u ∈ Icc (1/1000:ℝ) (1/14))
    (h : u*(5/8-k-p) ≤ p/2-d) :
    d ≤ p/2 ∧ marginalU u / (5/8-k-p)^2 * stripKernel p d ≤
      273000*marginalU u/(p/2) := by
  have hy : 1/6500 ≤ p/2-d :=
    le_trans (by norm_num : (1:ℝ)/6500 ≤ 1/1000*(13/84))
      ((mul_le_mul hu.1 hl (by norm_num) (by linarith [hu.1])).trans h)
  have hp : 0 < p/2 := by linarith
  have hy' : 0 < p/2-d := by linarith
  have hx : 0 < p/2+d := by linarith
  have hm : 0 ≤ marginalU u :=
    marginalZ_nonneg (lt_of_lt_of_le (by norm_num) hu.1) (by linarith [hu.2])
  refine ⟨by linarith,?_⟩
  have hΔ : 0 < 5/8-k-p := by linarith
  have hd₁ : marginalU u/(5/8-k-p)^2 ≤ 42*marginalU u := by
    rw [div_le_iff₀ (by positivity)]
    have hq : 1 ≤ 42 * (5/8-k-p)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hq hm]
  have hst : stripKernel p d ≤ 6500/(p/2) := by
    unfold stripKernel
    rw [show (p/2)^2-d^2 = (p/2+d)*(p/2-d) by ring,
      div_le_div_iff₀ (by positivity) hp]
    nlinarith [mul_le_mul_of_nonneg_left hy hx.le]
  calc
    _ ≤ 42*marginalU u * (6500/(p/2)) :=
      (mul_le_mul_of_nonneg_left hst (by positivity : 0 ≤ marginalU u/(5/8-k-p)^2)).trans
        (mul_le_mul_of_nonneg_right hd₁ (by positivity))
    _ = _ := by ring

private theorem small_d_cost {k p u : ℝ} (hp : 0 ≤ p)
    (hl : 13/84 ≤ 5/8-k-p) (hu : u ∈ Icc (1/1000:ℝ) (1/14)) :
    (∫⁻ d in Icc (0:ℝ) (5/24), tailDensity k p u d) ≤
      ENNReal.ofReal 273000 * ENNReal.ofReal (marginalU u) := by
  let c := ENNReal.ofReal (273000*marginalU u/(p/2))
  let s := Icc (0:ℝ) (p/2)
  have hs : MeasurableSet s := measurableSet_Icc
  calc
    _ ≤ ∫⁻ d in Icc (0:ℝ) (5/24), s.indicator (fun _ => c) d := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with d hd
      unfold tailDensity
      split
      · rename_i h
        obtain ⟨hsd,hbd⟩ := small_d_kernel hd.1 hl hu h.2
        rw [Set.indicator_of_mem (show d∈s from ⟨hd.1,hsd⟩)]
        exact ENNReal.ofReal_le_ofReal hbd
      · exact zero_le
    _ ≤ ∫⁻ d, s.indicator (fun _ => c) d := setLIntegral_le_lintegral _ _
    _ ≤ _ := by
      rw [lintegral_indicator hs,setLIntegral_const]
      unfold s c
      rw [Real.volume_Icc,sub_zero,← ENNReal.ofReal_mul' (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rcases hp.eq_or_lt with he|hg
      · subst p
        have hm : 0 ≤ marginalU u :=
          marginalZ_nonneg (lt_of_lt_of_le (by norm_num) hu.1) (by linarith [hu.2])
        simpa using (show 0 ≤ 273000*marginalU u by positivity)
      · exact (div_mul_cancel₀ _ (by positivity : p/2 ≠ 0)).le

theorem smallTail_le : smallTail (1/1000) ≤ ENNReal.ofReal (30/1000000) := by
  unfold smallTail
  let cost := ENNReal.ofReal 273000 * ENNReal.ofReal (28/6227020800)
  calc
    _ ≤ ∫⁻ _ in priceDomain, cost := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with x hx
      have hl : 13/84 ≤ 5/8-x.1-x.2 := by linarith [hx.1.2,hx.2.2]
      calc
        _ ≤ ∫⁻ u in Icc (1/1000:ℝ) (1/14),
          ENNReal.ofReal 273000 * ENNReal.ofReal (marginalU u) := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
            exact small_d_cost hx.2.1 hl hu
        _ ≤ cost := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_of_nonneg_left small_marginal zero_le
    _ ≤ _ := by
      rw [setLIntegral_const]
      change cost * (volume.prod volume) (Icc (0:ℝ) (3/56) ×ˢ Icc (0:ℝ) (5/12)) ≤ _
      unfold cost
      rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero, sub_zero,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)

end

end Tri.Price

end PartPriceSmallTail

section PartAnglePadTotal

namespace Tri.Price

open Finset Filter Angle TripleSwitch
open scoped Topology

noncomputable section

private def start (n : ℕ) := (2*n+6)/7

private theorem gridMass_exact {n : ℕ} (hn : 0 < n) :
    gridMass n (fun _ => 1) =
      (tailNumer n (start n,start n,start n):ℝ)/(8*(n:ℝ)^4) := by
  have ht : allTriangleIndices n =
      (tri n).filter (fun p => above p (start n,start n,start n)) := by
    ext p
    rw [allTriangleIndices,mem_filter,mem_filter]
    unfold above start
    dsimp only
    refine and_congr_right fun _ => ?_
    omega
  have hp := tail_formula hn (start n,start n,start n)
  rw [← sum_filter] at hp
  simp only [gridMass,trianglePolyMass,one_mul,← sum_div,ht]
  have hnr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  field_simp
  linarith only [hp]

private theorem start_limit :
    Tendsto (fun n : ℕ => (start n:ℝ)/n) atTop (𝓝 (2/7)) := by
  have hz : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => 2/7 + (1:ℝ)/n) atTop (𝓝 (2/7)) := by
    simpa only [add_zero] using hz.const_add (2/7)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hl : (2:ℝ)*n ≤ 7*start n := by
      exact_mod_cast (show 2*n ≤ 7*start n by unfold start; omega)
    exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hu' : (7:ℝ)*start n ≤ 2*n+6 := by
    exact_mod_cast (show 7*start n ≤ 2*n+6 by unfold start; omega)
  have hn' := Nat.cast_pos (α := ℝ) |>.mpr hn
  field_simp
  linarith

/-- Exact limiting mass of the polynomial angular envelope, with the
permutation factor already included. -/
theorem gridMass_tendsto :
    Tendsto (fun n : ℕ => gridMass n (fun _ => 1)) atTop (𝓝 (897/19208)) := by
  have h := tail_tendsto (N := id) (p := fun n => (start n,start n,start n))
    tendsto_id start_limit start_limit start_limit
  have he : angleMass (2/7) (2/7) (2/7) = 897/19208 := by
    norm_num [angleMass,moment,max_def]
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (gridMass_exact hn).symm

theorem gridMass_eventually_le :
    ∀ᶠ n : ℕ in atTop, gridMass n (fun _ => 1) ≤ 1/8 :=
  gridMass_tendsto.eventually (ge_mem_nhds (by norm_num))

end
end Tri.Price

end PartAnglePadTotal

section PartPriceColumn

open MeasureTheory Set Finset Filter
open scoped ENNReal

namespace Tri.Price

theorem parts_bounds (m : Mesh) (r : Row) (kl pl : ℕ) :
    0 < m.parts r kl pl ∧ m.parts r kl pl ≤ 64 := by
  unfold Mesh.parts
  split <;> omega

theorem domain_valid {r : Row} {kl kh pl ph j n : ℕ}
    (hd : domain r kl kh pl ph = true) (hj : j < n) (hn : n ≤ 64) :
    Valid ⟨r,kl,kh,pl,ph,j,n⟩ ∧ kh+ph < budget := by
  simp only [domain,Bool.and_eq_true,Nat.ble_eq,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,
    Nat.pred_eq_sub_one] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hden,hmax⟩,hu⟩,hhi⟩,hk⟩,hk₁⟩,hp⟩,hkp⟩,hc⟩ := hd
  have hb : 0 < budget := by decide
  have hkp' : kh+ph < budget := by omega
  refine ⟨⟨hden,hmax,hn,hj,hu,hhi,hk,hk₁,hp,by dsimp; omega,?_⟩,hkp'⟩
  change r.stage = 0 → _
  intro h
  simpa only [h,beq_self_eq_true,Bool.not_true,Bool.false_or,Nat.ble_eq,
    Nat.add_eq,Nat.mul_eq,Nat.sub_eq] using hc

theorem checkedColumn_eq (r : Row) (kl kh pl ph n v : ℕ) :
    checkedColumn r kl kh pl ph n v =
    ∑ j ∈ range v, checkedCell ⟨r,kl,kh,pl,ph,j,n⟩ := by
  induction v with
  | zero => simp [checkedColumn]
  | succ v ih =>
    rw [checkedColumn,ih,sum_range_succ]
    exact Nat.add_comm _ _

theorem slab_domain {r : Row} {m : Mesh} {kl kh pl ph : ℕ}
    (hs : skipUnsafe r kl kh pl ph = false) (h : slab r m kl kh pl ph < whole) :
    domain r kl kh pl ph = true ∧
      slab r m kl kh pl ph =
        ∑ j ∈ range (m.parts r kl pl), checkedCell ⟨r,kl,kh,pl,ph,j,m.parts r kl pl⟩ := by
  simp only [slab,hs,Bool.and_false,Bool.false_eq_true,ite_false] at h ⊢
  split at h
  · rename_i hd
    exact ⟨hd,by rw [ite_eq_left hd,checkedColumn_eq]⟩
  · exact False.elim (lt_irrefl _ h)

noncomputable section

/-- Inclusive subintervals are enough because only an upper bound is needed. -/
private theorem vPartition (g : ℝ → ℝ≥0∞) {w : ℕ} (hw : 0 < w) :
    (∫⁻ t in Icc (0:ℝ) 1, g t) ≤ ∑ j ∈ range w,
      ∫⁻ t in Icc ((j:ℝ)/w) (((j:ℝ)+1)/w), g t := by
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have aux (i : ℕ) : (∫⁻ t in Icc (0:ℝ) ((i:ℝ)/w), g t) ≤ ∑ j ∈ range i,
      ∫⁻ t in Icc ((j:ℝ)/w) (((j:ℝ)+1)/w), g t := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₁ : (0:ℝ) ≤ (i:ℝ)/w := by positivity
      have h₂ : (i:ℝ)/w ≤ ((i:ℝ)+1)/w :=
        div_le_div_of_nonneg_right (by linarith) hw'.le
      rw [Nat.cast_succ,← Icc_union_Icc_eq_Icc h₁ h₂,sum_range_succ]
      exact (lintegral_union_le _ _ _).trans (add_le_add ih le_rfl)
  simpa only [div_self hw'.ne'] using aux w

def Box.priceIntegral (b : Box) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x in priceCell b.k₀ b.k₁ b.p₀ b.p₁,
    ∫⁻ u in Icc (uRowLo b.row:ℝ) (uRowHi b.row:ℝ),
      ∫⁻ v in Icc b.lo.v b.hi.v, stageDensity n b.row.stage ⟨x.1,x.2,u,v⟩

private theorem cutIntegral {w : ℕ} (hw : 0 < w)
    (K : Set (ℝ × ℝ)) (U : Set ℝ)
    (G : ((ℝ × ℝ) × ℝ) × ℝ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ x in K, ∫⁻ u in U, ∫⁻ v in Icc (0:ℝ) 1, G ((x,u),v)) ≤
      ∑ j ∈ range w, ∫⁻ x in K, ∫⁻ u in U, ∫⁻ v in Icc ((j:ℝ)/w) (((j:ℝ)+1)/w), G ((x,u),v) := by
  let f (j : ℕ) (x : ℝ × ℝ) (u : ℝ) : ℝ≥0∞ :=
    ∫⁻ v in Icc ((j:ℝ)/w) (((j:ℝ)+1)/w), G ((x,u),v)
  let F (j : ℕ) (x : ℝ × ℝ) : ℝ≥0∞ := ∫⁻ u in U, f j x u
  have hm (j : ℕ) : Measurable (fun p : (ℝ × ℝ) × ℝ => f j p.1 p.2) :=
    hG.lintegral_prod_right' (ν:=volume.restrict (Icc ((j:ℝ)/w) (((j:ℝ)+1)/w)))
  have hF (j : ℕ) : Measurable (F j) := (hm j).lintegral_prod_right' (ν:=volume.restrict U)
  rw [← lintegral_finsetSum (μ:=volume.restrict K) (f:=F) (range w) (fun j _ => hF j)]
  apply lintegral_mono
  intro x
  have hmx (j : ℕ) : Measurable (f j x) :=
    (hm j).comp (measurable_const.prodMk measurable_id)
  dsimp only [F]
  rw [← lintegral_finsetSum (μ:=volume.restrict U) (f:=fun j => f j x) (range w) (fun j _ => hmx j)]
  apply lintegral_mono
  intro u
  exact vPartition (fun v => G ((x,u),v)) hw

private theorem column_integral_le {r : Row} {w : ℕ} (hw : 0<w) (n kl kh pl ph : ℕ) :
    (∫⁻ x in priceCell kl kh pl ph, rowDensity n r x) ≤
      ∑ j ∈ range w, Box.priceIntegral ⟨r,kl,kh,pl,ph,j,w⟩ n := by
  exact cutIntegral hw (priceCell kl kh pl ph) (Icc (uRowLo r:ℝ) (uRowHi r:ℝ))
    (fun p => stageDensity n r.stage ⟨p.1.1.1,p.1.1.2,p.1.2,p.2⟩)
    (measurable_stageDensity n r.stage
      (measurable_fst.comp (measurable_fst.comp measurable_fst))
      (measurable_snd.comp (measurable_fst.comp measurable_fst))
      (measurable_snd.comp measurable_fst) measurable_snd)

def CellBounds (n : ℕ) (r : Row) : Prop :=
  ∀ b : Box, b.row = r → Valid b → b.k₀ < b.k₁ → b.p₀ < b.p₁ →
    b.k₁+b.p₁ < budget → checkedCell b < whole →
      (whole:ℝ≥0∞)*b.priceIntegral n ≤ (checkedCell b:ℝ≥0∞)

theorem column_bound {n kl kh pl ph : ℕ} {m : Mesh} {r : Row} (hc : CellBounds n r)
    (hskip : skipUnsafe r kl kh pl ph = false) (hs : slab r m kl kh pl ph < whole) :
    (whole:ℝ≥0∞)*(∫⁻ x in priceCell kl kh pl ph, rowDensity n r x) ≤ (slab r m kl kh pl ph:ℝ≥0∞) := by
  obtain ⟨hd,he⟩ := slab_domain hskip hs
  obtain ⟨hw,hmax⟩ := parts_bounds m r kl pl
  obtain ⟨hv,_⟩ := domain_valid hd hw hmax
  rcases hv.ordK.eq_or_lt with h|hk
  · change kl = kh at h
    have hz : volume (priceCell kl kh pl ph) = 0 := by
      rw [h,priceCell,Set.Icc_self,Measure.volume_eq_prod,Measure.prod_prod,measure_singleton]
      simp
    rw [Measure.restrict_eq_zero.mpr hz]
    simp
  rcases hv.ordP.eq_or_lt with h|hp
  · change pl = ph at h
    have hz : volume (priceCell kl kh pl ph) = 0 := by
      rw [h,priceCell,Set.Icc_self,Measure.volume_eq_prod,Measure.prod_prod,measure_singleton]
      simp
    rw [Measure.restrict_eq_zero.mpr hz]
    simp
  have ha := column_integral_le (r:=r) hw n kl kh pl ph
  apply (mul_le_mul_of_nonneg_left ha zero_le).trans
  rw [he,Nat.cast_sum,Finset.mul_sum]
  apply sum_le_sum
  intro j hj
  obtain ⟨hv',hkp⟩ := domain_valid hd (mem_range.mp hj) hmax
  apply hc _ rfl hv' hk hp hkp
  rw [he] at hs
  exact lt_of_le_of_lt (single_le_sum (f:=fun i => checkedCell ⟨r,kl,kh,pl,ph,i,m.parts r kl pl⟩)
    (fun _ _ => Nat.zero_le _) hj) hs

end
end Tri.Price

end PartPriceColumn

section PartPriceColumnsPaid

namespace Tri.Price
open MeasureTheory

theorem CellBounds.slabs {n : ℕ} {r : Row} (hc : CellBounds n r) (hr : r ∈ uRows)
    (m : Mesh) (hpr : totalCost r m < whole) : SlabBounds r m (rowDensity n r) := by
  apply SlabBounds.of_active
  · intro i hi ab hab j hj kl kh w pl ph hskip
    exact column_bound hc hskip (slab_lt_whole r m hi hab hj hpr)
  · intro i hi ab hab j hj kl kh w pl ph hskip
    exact rowDensity_skipUnsafe_ae_zero n hr hskip

end Tri.Price

end PartPriceColumnsPaid
