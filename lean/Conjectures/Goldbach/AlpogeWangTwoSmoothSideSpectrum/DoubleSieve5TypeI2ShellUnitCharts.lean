import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellMasks
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellMoments

/- DoubleSieve5TypeI2ShellUnitCharts -/
section SourceDoubleSieve5TypeI2ShellUnitCharts

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5TypeI2ShellUnitCharts to compiler version 4.36.0 in namespace WangDS. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset Set MeasureTheory Function DS5Plan
open scoped Classical

noncomputable section

def reducedNumerators (q : ℕ) : Finset ℕ :=
  (range q).filter fun a => a.Coprime q

theorem sum_reducedNumerators {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (∑ a ∈ reducedNumerators q, f a) = ∑ a : (ZMod q)ˣ, f (a : ZMod q).val := by
  let F (n : ℕ) : (ZMod q)ˣ := if hn : n.Coprime q then ZMod.unitOfCoprime n hn else 1
  refine Finset.sum_nbij' F (fun u => (u : ZMod q).val) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => Finset.mem_univ _
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
  · intro n hn
    obtain ⟨h, hc⟩ := Finset.mem_filter.mp hn
    dsimp only [F]
    rw [dite_eq_left hc, ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt (Finset.mem_range.mp h)]
  · intro u _
    apply Units.ext
    dsimp only [F]
    rw [dite_eq_left (ZMod.val_coe_unit_coprime u), ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  · intro n hn
    obtain ⟨h, hc⟩ := Finset.mem_filter.mp hn
    dsimp only [F]
    rw [dite_eq_left hc, ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt (Finset.mem_range.mp h)]

theorem sum_wideCentres_eq_units (X : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ i : wideCentres X, f i.val.1 i.val.2.1) =
       3 * ∑ q ∈ Icc 1 (Q X), ∑ a ∈ reducedNumerators q, f q a := by
  rw [show (Finset.univ : Finset (wideCentres X)) = (wideCentres X).attach by ext i; simp,
    Finset.sum_attach (wideCentres X) (fun i => f i.1 i.2.1)]
  rw [wideCentres, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.sum_product]
  have hcard : (Finset.Icc (-1 : ℤ) 1).card = 3 := by decide
  simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← Finset.mul_sum, ← Finset.sum_filter]
  congr 1
  have he : ((range (Q X)).filter fun a => a < q ∧ a.Coprime q) = reducedNumerators q := by
    ext a
    simp only [reducedNumerators, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.1.trans_le (Finset.mem_Icc.mp hq).2, h⟩⟩
  rw [he]

def wideOffset (X q : ℕ) : Set ℝ := Set.Icc (-deltaQ X q) (deltaQ X q)

/-- The chart restriction is bounded by the sum on every unit numerator
before applying any spectrum-dependent estimate. -/
theorem assigned_unit_moment_le {X : ℕ} {R : ℝ} {U : wideCentres X → Set ℝ}
    {f : ℕ → ℕ → ℝ → ℝ} (hc : ∀ i, U i ⊆ wideCell X R i.val)
    (hf : ∀ q a, Continuous (f q a)) (hpos : ∀ q a β, 0 ≤ f q a β) :
    (∑ i : wideCentres X, ∫ α in U i, f i.val.1 i.val.2.1 (α - centre i.val)) ≤
      3 * ∑ q ∈ Icc 1 (Q X), ∫ β in wideOffset X q, ∑ a ∈ reducedNumerators q, f q a β := by
  calc
    _ ≤ ∑ i : wideCentres X, ∫ β in wideOffset X i.val.1, f i.val.1 i.val.2.1 β := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [setIntegral_offset i.val (U i)]
      have hs : offsetSet i.val (U i) ⊆ wideOffset X i.val.1 := by
        intro β hβ
        have hw := (hc i hβ).1
        change |β + centre i.val - centre i.val| ≤ deltaQ X i.val.1 at hw
        rw [add_sub_cancel_right] at hw
        exact abs_le.mp hw
      exact setIntegral_mono_set (hf _ _).integrableOn_Icc
        (ae_of_all _ (hpos _ _)) hs.eventuallySubset
    _ = _ := by
      rw [sum_wideCentres_eq_units X (fun q a => ∫ β in wideOffset X q, f q a β)]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold wideOffset
      rw [integral_finsetSum (reducedNumerators q) (fun a _ => (hf q a).integrableOn_Icc)]

/-- Combine Cauchy–Schwarz on each chart with the sum over the disjoint
assigned charts, so the measure factor is the measure of the original spectrum. -/
theorem assigned_fourth_to_square {X : ℕ} {S : Set ℝ} {U : wideCentres X → Set ℝ}
    {T : wideCentres X → ℝ → ℂ}
    (hS : S ⊆ Set.Icc (0 : ℝ) 1) (hU : ∀ i, MeasurableSet (U i))
    (hd : Pairwise (Disjoint on U)) (hUnion : (⋃ i, U i) = S)
    (hT : ∀ i, Continuous (T i)) :
    (∑ i : wideCentres X, ∫ α in U i, ‖T i α‖ ^ 2) ≤
      Real.sqrt (volume S).toReal *
        Real.sqrt (∑ i : wideCentres X, ∫ α in U i, ‖T i α‖ ^ 4) := by
  have hs (i : wideCentres X) : U i ⊆ Set.Icc (0 : ℝ) 1 := by
    intro α hα
    apply hS
    rw [← hUnion]
    exact Set.mem_iUnion.mpr ⟨i, hα⟩
  let m (i : wideCentres X) := (volume (U i)).toReal
  let M (i : wideCentres X) := ∫ α in U i, ‖T i α‖ ^ (4 : ℕ)
  have hM (i : wideCentres X) : 0 ≤ M i := integral_nonneg fun _ => by positivity
  have hsum : (∑ i : wideCentres X, m i) = (volume S).toReal := by
    have hi (i : wideCentres X) : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (U i) :=
      continuous_const.integrableOn_Icc.mono_set (hs i)
    have h := integral_iUnion_fintype hU hd hi
    simpa only [hUnion, setIntegral_const, Measure.real, smul_eq_mul, mul_one, m] using h.symm
  calc
    _ ≤ ∑ i : wideCentres X, Real.sqrt (m i) * Real.sqrt (M i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hfin : volume (U i) < ⊤ :=
        (measure_mono (hs i)).trans_lt (by simp [Real.volume_Icc])
      let : IsFiniteMeasure (volume.restrict (U i)) := isFiniteMeasure_restrict.mpr hfin.ne
      exact integral_sq_le_measure_fourth
        (((hT i).norm.pow 4).integrableOn_Icc.mono_set (hs i)) (hT i).aestronglyMeasurable
    _ ≤ _ := by
      have H := Real.sum_sqrt_mul_sqrt_le Finset.univ
        (fun i : wideCentres X => ENNReal.toReal_nonneg (a := volume (U i))) hM
      rw [hsum] at H
      exact H

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellUnitCharts

/- DoubleSieve5TypeI2ShellChartFunctions -/
section SourceDoubleSieve5TypeI2ShellChartFunctions

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5TypeI2ShellChartFunctions to compiler version 4.36.0 in namespace WangDS. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset MeasureTheory Function DS5Plan
open scoped Classical

noncomputable section

/-- Extend a function on unit numerators to a function of the natural
numerator, with zero on the omitted inputs. -/
def onNumerator (T : ∀ (q : ℕ) [NeZero q], (ZMod q)ˣ → ℝ → ℂ) (q a : ℕ) (β : ℝ) : ℂ :=
  if hq : q ≠ 0 then
    if ha : a.Coprime q then @T q ⟨hq⟩ (ZMod.unitOfCoprime a ha) β else 0
  else 0

theorem onNumerator_unit (T : ∀ (q : ℕ) [NeZero q], (ZMod q)ˣ → ℝ → ℂ)
    {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (β : ℝ) :
    onNumerator T q (a : ZMod q).val β = T q a β := by
  unfold onNumerator
  rw [dite_eq_left (NeZero.ne q), dite_eq_left (ZMod.val_coe_unit_coprime a)]
  have h : ZMod.unitOfCoprime (a : ZMod q).val (ZMod.val_coe_unit_coprime a) = a := by
    apply Units.ext
    rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  rw [h]

theorem continuous_onNumerator (T : ∀ (q : ℕ) [NeZero q], (ZMod q)ˣ → ℝ → ℂ)
    (hT : ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ), Continuous (T q a)) (q a : ℕ) :
    Continuous (onNumerator T q a) := by
  by_cases hq : q ≠ 0
  · by_cases ha : a.Coprime q
    · have h : onNumerator T q a = @T q ⟨hq⟩ (ZMod.unitOfCoprime a ha) := by
        funext β
        rw [onNumerator, dite_eq_left hq, dite_eq_left ha]
      rw [h]
      exact @hT q ⟨hq⟩ _
    · have h : onNumerator T q a = fun _ => 0 := by
        funext β
        rw [onNumerator, dite_eq_left hq, dite_eq_right ha]
      rw [h]
      exact continuous_const
  · have h : onNumerator T q a = fun _ => 0 := by funext β; rw [onNumerator, dite_eq_right hq]
    rw [h]
    exact continuous_const

theorem sum_onNumerator (T : ∀ (q : ℕ) [NeZero q], (ZMod q)ˣ → ℝ → ℂ)
    (q : ℕ) [NeZero q] (β : ℝ) (F : ℂ → ℝ) :
    (∑ a ∈ reducedNumerators q, F (onNumerator T q a β)) = ∑ a : (ZMod q)ˣ, F (T q a β) := by
  rw [sum_reducedNumerators (fun a => F (onNumerator T q a β))]
  simp_rw [onNumerator_unit]

theorem continuous_project_chart {q : ℕ} [NeZero q] {T : ℝ → ℂ}
    (hT : Continuous T) (a : (ZMod q)ˣ) : Continuous (fun β => project (chart T β) a) := by
  have hc (w : (ZMod q)ˣ) : Continuous (fun β => chart T β w) :=
    hT.comp (continuous_const.add continuous_id)
  unfold project
  exact (hc a).sub ((continuous_finsetSum _ fun w _ => hc w).div_const _)

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellChartFunctions
