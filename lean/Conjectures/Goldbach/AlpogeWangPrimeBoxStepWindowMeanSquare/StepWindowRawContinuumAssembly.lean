import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowDyadicAssembly
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowBoxCDF
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowPrimeCellEnergy

open Set Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace StepWindowRawContinuumAssembly

open StepWindowDyadicAssembly StepWindowBoxCDF StepWindowPrimeCellEnergy

set_option maxHeartbeats 1500000 in
def productMeasureIntegrand {k : ℕ} (p : Fin k → ℝ) : ℂ :=
  ∏ i, (Real.log (p i) : ℂ)⁻¹

set_option maxHeartbeats 1500000 in
private theorem cellBox_diff {k : ℕ} (z : ℝ) (l u : Fin k → ℝ)
    (x y : ℝ) (c : Fin k → ℕ) :
    cellBox z l u y c \ cellBox z l u x c =
      (Set.univ.pi fun i => Ico (cellLower z l c i) (cellUpper z u c i)) ∩
        ((fun p : Fin k → ℝ => ∏ i,p i) ⁻¹' Ioc x y) := by
  ext p
  change ((∀ i, p i ∈ Set.Ico _ _) ∧ (∏ i, p i) ≤ y) ∧
      ¬ ((∀ i, p i ∈ Set.Ico _ _) ∧ (∏ i, p i) ≤ x) ↔ _
  simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_preimage,Set.mem_Ioc, not_le]
  constructor
  · rintro ⟨⟨hbox,hy⟩,hx⟩
    exact ⟨hbox,lt_of_not_ge (fun hn => hx ⟨hbox,hn⟩),hy⟩
  · rintro ⟨hbox,hx,hy⟩
    exact ⟨⟨hbox,hy⟩,fun h => hx.not_ge h.2⟩

set_option maxHeartbeats 1500000 in
private theorem log_preimage {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.exp ⁻¹' Ioc x y = Ioc (Real.log x) (Real.log y) := by
  ext t
  simp only [Set.mem_preimage, Set.mem_Ioc, ← Real.log_lt_iff_lt_exp hx, Real.le_log_iff_exp_le hy]

set_option maxHeartbeats 1500000 in
private theorem compact_dom_integrable {k : ℕ} (z : ℝ) (l u : Fin k → ℝ) (y : ℝ) (hz : 2 ≤ z) :
    IntegrableOn productMeasureIntegrand (rawBox z l u y) := by
  let M := fun i : Fin k => max z (u i)
  let K := Icc (fun _ : Fin k => z) M
  have hsub : rawBox z l u y ⊆ K := by
    intro p hp
    exact ⟨fun i => (hp.1 i).1,fun i => (hp.1 i).2.2.le.trans (le_max_right _ _)⟩
  have hcont : ContinuousOn productMeasureIntegrand K := by
    unfold productMeasureIntegrand
    apply continuousOn_finsetProd
    intro i _
    have hlog : ContinuousOn (fun p : Fin k → ℝ => Real.log (p i)) K :=
      Real.continuousOn_log.comp (continuous_apply i).continuousOn (fun p hp =>
        ((by norm_num : (0 : ℝ)<2).trans_le (hz.trans (hp.1 i))).ne')
    refine (Complex.continuous_ofReal.comp_continuousOn hlog).inv₀ ?_
    intro p hp
    exact Complex.ofReal_ne_zero.mpr ((Real.log_pos one_lt_two).trans_le
      (Real.log_le_log (by norm_num) (hz.trans (hp.1 i)))).ne'
  exact (hcont.integrableOn_compact isCompact_Icc).mono_set hsub

set_option maxHeartbeats 1500000 in
theorem raw_interval_sum (k : ℕ) (z X : ℝ) (l u : Fin (k+1) → ℝ)
    (x y : ℝ) (hz : 2 ≤ z) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ X) :
    ((∫ p in rawBox z l u y, productMeasureIntegrand p) -
      ∫ p in rawBox z l u x, productMeasureIntegrand p) =
      ∑ c ∈ cells z X l u, ∫ s in Ioc (Real.log x) (Real.log y),
        StepWindowSumPushforward.productDensity k
          (fun i => StepWindowLogRectangles.coordinateFactor (Ico (cellLower z l c i) (cellUpper z u c i))) s := by
  classical
  have hzy : 1 ≤ z := (by norm_num : (1:ℝ)≤2).trans hz
  have hyX := partition_integrals z X l u y hzy hy productMeasureIntegrand
    (compact_dom_integrable z l u y hz)
  have hxX := partition_integrals z X l u x hzy (hxy.trans hy) productMeasureIntegrand
    (compact_dom_integrable z l u x hz)
  rw [hyX,hxX,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hM : 2 ≤ 2*X := by linarith [(cell_params z X l u c hzy hc).1 (Fin.last k)]
  let J (i : Fin (k+1)) := Ico (cellLower z l c i) (cellUpper z u c i)
  have hJ (i : Fin (k+1)) : MeasurableSet (J i) := measurableSet_Ico
  have hs (i : Fin (k+1)) : J i ⊆ Icc 2 (2*X) := by
    obtain ⟨h1,h2,h3,_,h5⟩ := (cell_params z X l u c hzy hc).1 i
    exact fun p hp => ⟨hz.trans (h1.trans (h3.trans hp.1)),
      hp.2.le.trans (h5.trans (by linarith))⟩
  have hCellY : IntegrableOn productMeasureIntegrand (cellBox z l u y c) := by
    apply (compact_dom_integrable z l u y hz).mono_set
    rw [partition z X l u y hzy hy]
    exact fun p hp => Set.mem_iUnion₂.mpr ⟨c,hc,hp⟩
  have hsub : cellBox z l u x c ⊆ cellBox z l u y c := fun p hp => ⟨hp.1,hp.2.trans hxy⟩
  have hμ := integral_inter_add_sdiff (cellBox_measurable z l u x c) hCellY
  rw [Set.inter_eq_right.mpr hsub] at hμ
  have he : (∫ p in cellBox z l u y c, productMeasureIntegrand p) -
      (∫ p in cellBox z l u x c, productMeasureIntegrand p) =
        ∫ p in cellBox z l u y c \ cellBox z l u x c, productMeasureIntegrand p := by
    rw [← hμ]
    abel
  rw [he, cellBox_diff]
  have hh := rect_interval k J (2*X) hJ hM hs x y
  rw [log_preimage hx (hx.trans_le hxy)] at hh
  exact hh.symm

end StepWindowRawContinuumAssembly
end
