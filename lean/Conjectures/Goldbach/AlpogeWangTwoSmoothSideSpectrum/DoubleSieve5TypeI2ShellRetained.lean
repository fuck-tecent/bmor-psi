import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellTaperedDiscard
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellTaperedSplit
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSAssigned

/- DoubleSieve5TypeI2ShellRetained -/
section SourceDoubleSieve5TypeI2ShellRetained

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5TypeI2ShellRetained to compiler version 4.36.0 in namespace WangDS. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset MeasureTheory Function DS5Plan
open scoped Classical

noncomputable section

/-- Pointwise splitting on any one of the assigned reduced charts. -/
theorem tapered_box_on_chart {X : ℕ} {b : TwoSmoothBox} {E : BoxEndpoints} {δ r : ℝ}
    (hx : 0 < x X) (hδ : 0 < δ) (hleft : 0 < b.left) (hright : 0 < b.right)
    (he : E.Matches b) (hhi : E.productHi ≤ 2 * x X) (i : wideCentres X) (α : ℝ) :
    let q := i.val.1
    let a := i.val.2.1
    let β := α - centre i.val
    taperedBox X b E δ α =
      taperedPrincipalMean X b E δ q β + taperedLower X b E δ r q a β +
        taperedDiscarded X b E δ r q a β + taperedTop X b E δ r q a β := by
  dsimp only
  obtain ⟨hq, _, ha, hcop, _⟩ := wideCentre_bounds i
  let q := i.val.1
  let a := i.val.2.1
  let β := α - centre i.val
  let : NeZero q := ⟨by change 1 ≤ q at hq; omega⟩
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime a hcop
  have hu : (u : ZMod q).val = a := ZMod.val_cast_of_lt ha
  have hNum (T : ∀ (d : ℕ) [NeZero d], (ZMod d)ˣ → ℝ → ℂ) : onNumerator T q a β = T q u β := by
    simpa only [hu] using onNumerator_unit T u β
  have hchart : taperedBox X b E δ α = chart (taperedBox X b E δ) β u := by
    unfold chart
    rw [hu]
    have heq : α = (a : ℝ) / q + β + i.val.2.2 := by
      dsimp [β, centre, a, q]
      ring
    exact (congrArg (taperedBox X b E δ) heq).trans
      (taperedBox_add_int X b E δ ((a : ℝ) / q + β) i.val.2.2)
  have hmean : chart (taperedBox X b E δ) β u =
      taperedPrincipalMean X b E δ q β + project (chart (taperedBox X b E δ) β) u := by
    rw [taperedPrincipalMean_eq, project]
    ring
  change taperedBox X b E δ α =
    taperedPrincipalMean X b E δ q β + taperedLower X b E δ r q a β +
      taperedDiscarded X b E δ r q a β + taperedTop X b E δ r q a β
  rw [hchart, hmean]
  unfold taperedLower taperedDiscarded taperedTop
  rw [hNum (taperedLowerUnit X b E δ r), hNum (taperedDiscardedUnit X b E δ r),
    hNum (taperedTopUnit X b E δ r)]
  by_cases hh : x X ^ (1 / 2 - r) < (q : ℝ)
  · have hh' : ¬ (q : ℝ) ≤ x X ^ (1 / 2 - r) := not_le.mpr hh
    simp only [taperedLowerUnit, taperedDiscardedUnit, taperedTopUnit, ite_eq_left hh, ite_eq_right hh', add_zero]
    rw [taperedBox_proj_split hx hδ hleft hright he hhi u, add_assoc]
  · simp only [taperedLowerUnit, taperedDiscardedUnit, taperedTopUnit, ite_eq_right hh,
      ite_eq_left (le_of_not_gt hh), add_zero]

private theorem norm_add_four_sq_le (a b c d : ℂ) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  rw [add_assoc (a + b)]
  have h₁ := norm_add_sq_le (a + b) (c + d)
  have h₂ := norm_add_sq_le a b
  have h₃ := norm_add_sq_le c d
  linarith only [h₁, h₂, h₃]

def chartSquare {X : ℕ} (U : wideCentres X → Set ℝ) (f : wideCentres X → ℝ → ℂ) : ℝ :=
  ∑ i : wideCentres X, ∫ α in U i, ‖f i α‖ ^ (2 : ℕ)

theorem integrate_chart_split {X : ℕ} {S : Set ℝ} {U : wideCentres X → Set ℝ}
    {f : ℝ → ℂ} {p l d t : wideCentres X → ℝ → ℂ}
    (hU : ∀ i, MeasurableSet (U i)) (hdis : Pairwise (Disjoint on U)) (hUnion : (⋃ i, U i) = S)
    (hSub : ∀ i, U i ⊆ Set.Icc (0 : ℝ) 1)
    (hf : Continuous f) (hp : ∀ i, Continuous (p i)) (hl : ∀ i, Continuous (l i))
    (hd : ∀ i, Continuous (d i)) (ht : ∀ i, Continuous (t i))
    (he : ∀ i α, α ∈ U i → f α = p i α + l i α + d i α + t i α) :
    (∫ α in S, ‖f α‖ ^ 2) ≤
      4 * (chartSquare U p + chartSquare U l + chartSquare U d + chartSquare U t) := by
  have hi (g : ℝ → ℂ) (h : Continuous g) (i : wideCentres X) :
      IntegrableOn (fun α => ‖g α‖ ^ (2 : ℕ)) (U i) := (h.norm.pow _).integrableOn_Icc.mono_set (hSub i)
  have hj (i : wideCentres X) :
      (∫ α in U i, ‖f α‖ ^ (2 : ℕ)) ≤
        4 * ((∫ α in U i, ‖p i α‖ ^ (2 : ℕ)) + (∫ α in U i, ‖l i α‖ ^ (2 : ℕ)) +
          (∫ α in U i, ‖d i α‖ ^ (2 : ℕ)) + (∫ α in U i, ‖t i α‖ ^ (2 : ℕ))) := by
    have h₁ := hi _ (hp i) i
    have h₂ := hi _ (hl i) i
    have h₃ := hi _ (hd i) i
    have h₄ := hi _ (ht i) i
    let g (α : ℝ) := ‖p i α‖ ^ (2 : ℕ) + ‖l i α‖ ^ (2 : ℕ) + ‖d i α‖ ^ (2 : ℕ) + ‖t i α‖ ^ (2 : ℕ)
    have hg : IntegrableOn g (U i) := ((h₁.add h₂).add h₃).add h₄
    calc
      _ ≤ ∫ α in U i, 4 * g α := by
        refine setIntegral_mono_on (hi _ hf i) (hg.const_mul _) (hU i) ?_
        intro α hα
        rw [he i α hα]
        exact norm_add_four_sq_le _ _ _ _
      _ = _ := by
        rw [integral_const_mul]
        congr 1
        have h₁₂₃ : (∫ α in U i, ‖p i α‖ ^ (2 : ℕ) + ‖l i α‖ ^ (2 : ℕ) + ‖d i α‖ ^ (2 : ℕ)) =
            (∫ α in U i, ‖p i α‖ ^ (2 : ℕ)) + (∫ α in U i, ‖l i α‖ ^ (2 : ℕ)) +
              (∫ α in U i, ‖d i α‖ ^ (2 : ℕ)) :=
          (integral_add (h₁.add h₂) h₃).trans
            (congrArg (fun y => y + ∫ α in U i, ‖d i α‖ ^ (2 : ℕ)) (integral_add h₁ h₂))
        exact (integral_add ((h₁.add h₂).add h₃) h₄).trans
          (congrArg (fun y => y + ∫ α in U i, ‖t i α‖ ^ (2 : ℕ)) h₁₂₃)
  rw [← hUnion, integral_iUnion_fintype hU hdis (fun i => hi _ hf i)]
  refine (Finset.sum_le_sum fun i _ => hj i).trans_eq ?_
  unfold chartSquare
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib]

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellRetained

/- DSEnergy -/
section SourceDSEnergy

/- Adapted from the four-term chart decomposition in Droll et al.,
   goldbach-frontier, DoubleSieve5TypeI2ShellRetained.lean
   b9a1090c996159da138958e0939535a836e49d63 (Apache-2.0).
   Here the height sum W and top energy T are arbitrary, so this argument
   applies to the enlarged Wang windows and the variable density η. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset MeasureTheory Function DS5Plan
open scoped Classical
noncomputable section

/-- Integrate over any assigned family of cells and isolate the top power
    budget. The implicit constant is uniform in the measurable subset S,
    the matching box, the chart partition, and the two budgets W and T. -/
theorem energy_bound (H : DirichletLZerosOnLine) : UniformEnergyBound := by
  intro K r ε family hK hr hr' hε hf
  obtain ⟨Ce, hCe, Xe, _, he⟩ := smoothing_error_parseval hr hr' hK hε hf
  obtain ⟨Cp, hCp, Xp, _, hp⟩ := tapered_principal_energy H hK hε hf
  obtain ⟨Cd, hCd, Xd, _, hd⟩ := tapered_discard_energy (r := r) H hK hε hf
  refine ⟨2 * Ce + 8 * Cp + 16 * Cd, by positivity, max 4 (max Xe (max Xp Xd)), by omega, ?_⟩
  intro X hX b E U S R W T hb hBox hSide hE hhi hU hdis hUnion hI hc hW hheight htop
  have hx₁ : 1 ≤ x X := (SieveRangePieces.one_lt_x (show 3 ≤ X by omega)).le
  have hx : 0 < x X := zero_lt_one.trans_le hx₁
  let δ := x X ^ (-10 * r)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hx _
  have hS : MeasurableSet S := hUnion ▸ MeasurableSet.iUnion hU
  have hSub (i : wideCentres X) : U i ⊆ Set.Icc (0 : ℝ) 1 := by
    have hi : U i ⊆ S := hUnion ▸ Set.subset_iUnion U i
    exact (hi.trans hI).trans Set.Ico_subset_Icc_self
  let p (i : wideCentres X) (α : ℝ) := taperedPrincipalMean X b E δ i.val.1 (α - centre i.val)
  let l (i : wideCentres X) (α : ℝ) := taperedLower X b E δ r i.val.1 i.val.2.1 (α - centre i.val)
  let d (i : wideCentres X) (α : ℝ) := taperedDiscarded X b E δ r i.val.1 i.val.2.1 (α - centre i.val)
  let t (i : wideCentres X) (α : ℝ) := taperedTop X b E δ r i.val.1 i.val.2.1 (α - centre i.val)
  let G := W + Real.sqrt (x X) * b.short
  let J := x X ^ (1 - r)
  have hG : 0 ≤ G := add_nonneg hW (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hBox.1))
  have hJ : 0 ≤ J := Real.rpow_nonneg hx.le _
  have hL : x X ^ (1 - 10 * r) ≤ J :=
    Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
  have hp' : chartSquare U p ≤ Cp * x X ^ ε * G :=
    hp X (by omega) b E δ R W U hW hδ.le hb hBox hU hc hSub hheight
  have ⟨hl, hd'⟩ := hd X (by omega) b E δ R U hb hBox hδ.le hc
  have hl' : chartSquare U l ≤ Cd * x X ^ ε * J := hl
  have hd'' : chartSquare U d ≤ Cd * x X ^ ε * J := hd'
  have ht' : chartSquare U t ≤ T := htop
  have hD : Continuous (taperedBox X b E δ) := continuous_cutWeightedBox X b _ _
  have h := integrate_chart_split (p := p) (l := l) (d := d) (t := t) hU hdis hUnion hSub hD
    (fun i => (continuous_taperedPrincipalMean X b E δ i.val.1).comp (continuous_id.sub continuous_const))
    (fun i => (continuous_taperedLower X b E δ r i.val.1 i.val.2.1).comp (continuous_id.sub continuous_const))
    (fun i => (continuous_taperedDiscarded X b E δ r i.val.1 i.val.2.1).comp (continuous_id.sub continuous_const))
    (fun i => (continuous_taperedTop X b E δ r i.val.1 i.val.2.1).comp (continuous_id.sub continuous_const))
    (fun i α _ => tapered_box_on_chart hx hδ (zero_lt_one.trans_le hBox.2.1)
      (zero_lt_one.trans_le hBox.2.2.1) hE hhi i α)
  have hsTap := h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add hp' hl') hd'') ht') (by norm_num))
  have hsErr := he X (by omega) b E hb hBox hSide hE
  exact (compare_smoothing hS hI (continuous_boxSum X b) hD hsErr hsTap).trans
    (combine_shell_bounds hCe.le hCp.le hCd.le (Real.rpow_nonneg hx.le _) hG hL hJ)

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDSEnergy
