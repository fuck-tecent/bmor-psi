import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BSDefinitions
open Finset Filter Real MeasureTheory
open scoped Classical Topology
noncomputable section
namespace Marker
open PrimeSimplex Debit
variable {k : ℕ} {b : ℝ} {A : Finset (Fin (k+1))}
variable {w : Fin k → ℝ}

lemma strict_floor (h : w ∈ interior (region (face A ν b))) :
    ∀ i, ν < lift w i := by
  have ht : Tendsto (fun z : ℝ => z • w) (𝓝 1) (𝓝 w) := by
    simpa using! (continuousAt_id.smul continuousAt_const :
      ContinuousAt (fun z : ℝ => z • w) 1).tendsto
  have hm := ht (mem_interior_iff_mem_nhds.mp h)
  obtain ⟨a,c,hac,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm
  have hl : ((a+1)/2) • w ∈ region (face A ν b) :=
    hi ⟨by linarith [hac.1],by linarith [hac.1,hac.2]⟩
  have hu : ((c+1)/2) • w ∈ region (face A ν b) :=
    hi ⟨by linarith [hac.1,hac.2],by linarith [hac.2]⟩
  have hh := interior_subset h
  intro i
  have hh' : ν ≤ lift w i := hh.1 i
  rcases hh'.eq_or_lt with he|he
  · exfalso
    induction i using Fin.lastCases with
    | cast j =>
      have hv := hl.1 j.castSucc
      rw [lift_cast,Pi.smul_apply,smul_eq_mul,←lift_cast w j,←he] at hv
      nlinarith [ν_pos,hac.1]
    | last =>
      have hv := hu.1 (Fin.last k)
      simp only [lift_last,Pi.smul_apply,smul_eq_mul,←mul_sum] at hv he
      have hν : ν < 1 := by norm_num [ν]
      nlinarith [hac.2]
  exact he

lemma move (hh : w ∉ frontier (region (face A ν b))) {r s : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 ν)) (hs : Tendsto s atTop (𝓝 b))
    (hr' : ∀ n, ν ≤ r n) (hs' : ∀ n, b ≤ s n) :
    ∀ᶠ n : ℕ in atTop, w ∈ region (face A (r n) (s n)) ↔ w ∈ region (face A ν b) := by
  by_cases h : w ∈ region (face A ν b)
  · have hI : w ∈ interior (region (face A ν b)) :=
      by_contra fun hn => hh ⟨subset_closure h,hn⟩
    have ht : ∀ᶠ n in atTop, ∀ i, r n < lift w i :=
      eventually_all.mpr (fun i => hr.eventually (gt_mem_nhds (strict_floor hI i)))
    have hu := (face_iff.mp h).2.2
    filter_upwards [ht] with n hn
    exact iff_of_true (face_iff.mpr ⟨fun i => (hn i).le,lift_sum _,hu.trans (hs' n)⟩) h
  by_cases he : b < ∑ i ∈ A, lift w i
  · filter_upwards [hs.eventually (gt_mem_nhds he)] with n hn
    exact iff_of_false (fun hf => (not_le.mpr hn) (face_iff.mp hf).2.2) h
  exact Eventually.of_forall fun n => iff_of_false (fun hf => h (face_iff.mpr
    ⟨fun i => (hr' n).trans (hf.1 i),lift_sum _,le_of_not_gt he⟩)) h

lemma mass_tendsto (A : Finset (Fin (k+1))) {r s : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 ν)) (hs : Tendsto s atTop (𝓝 b))
    (hr' : ∀ n, ν ≤ r n) (hs' : ∀ n, b ≤ s n) :
    Tendsto (fun n => mass (face A (r n) (s n))) atTop (𝓝 (mass (face A ν b))) := by
  let C := (ν^(k+1))⁻¹
  let B := (cube k).indicator (fun _ => C)
  have hm : Integrable B volume := (integrableOn_const cube_finite).integrable_indicator meas_cube
  have he : ∀ᵐ w ∂volume, w ∉ frontier (region (face A ν b)) := by
    rw [ae_iff]
    simpa [face] using (convex_region (δ:=ν) (A:=coeff A) (c:=fun _ => b)).addHaar_frontier volume
  have hc : ∀ᵐ w ∂volume, Tendsto (fun n => target (face A (r n) (s n)) w)
      atTop (𝓝 (target (face A ν b) w)) := by
    filter_upwards [he] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [move hw hr hs hr' hs'] with n hn
    simp only [target,Set.indicator,hn]
  have hb : ∀ᶠ n in atTop, ∀ᵐ w ∂volume, ‖target (face A (r n) (s n)) w‖ ≤ B w := by
    refine Eventually.of_forall fun n => Eventually.of_forall fun w => ?_
    by_cases h : w ∈ region (face A (r n) (s n))
    · have h' : w ∈ region (face A ν (s n)) :=
        ⟨fun i => (hr' n).trans (h.1 i),h.2⟩
      have hcube := region_cube ν_pos h'
      obtain ⟨h₁,h₂⟩ := density_bounds ν_pos h'
      rw [target,Set.indicator_of_mem h,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans h₁)]
      exact h₂.trans_eq (Set.indicator_of_mem hcube (fun _ => C)).symm
    rw [target,Set.indicator_of_notMem h,norm_zero]
    exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (pow_nonneg ν_pos.le _)) _
  have hf : Measurable (fun w : Fin k → ℝ => (∏ i, lift w i)⁻¹) :=
    (continuous_finsetProd _ (fun i _ => lift_cont i)).measurable.inv
  have ht := tendsto_integral_filter_of_dominated_convergence B (Eventually.of_forall fun n =>
    (hf.indicator (region_closed (δ:=r n) (A:=coeff A) (c:=fun _ => s n)).measurableSet).aestronglyMeasurable)
    hb hm hc
  have hu := ht.div_const ((k+1).factorial:ℝ)
  simp only [target,face,integral_indicator region_closed.measurableSet] at hu
  exact hu

end Marker
end
