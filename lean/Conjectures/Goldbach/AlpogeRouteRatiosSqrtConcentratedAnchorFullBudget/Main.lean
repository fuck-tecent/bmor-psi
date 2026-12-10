import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget.Right
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAnchorFullBudget.Contour

/- Adapts single_pair_inversion_on_five_fourths and single_pair_contour_shift
from AlpogeRouteRatiosSqrtPrimitiveMellinInversion (commit 0e43c602,
blob 32553bac), keeping its kernel fixed while translating the two L arguments. -/
namespace ConcAnchorShift
open Complex Real Set Filter MeasureTheory Metric ArithmeticFunction
open ConcentratedKernel
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope (integrable_exp_neg_mul_abs)
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv
open scoped BigOperators Topology Classical
noncomputable section
private lemma integrable_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1800000 in
lemma main_proof :
    GRH → ∀ (N q : ℕ) [NeZero q], 2 ≤ N → 3 ≤ q → ∀ η : ℝ, 0 < η → η ≤ 1 / 16 → ∀ α β : ℝ, 0 ≤ α → α ≤ 5/2 → 0 ≤ β → β ≤ 5/2 →
      let line := fun (η y : ℝ) => ((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * Complex.I
      let pairs := fun (q : ℕ) [NeZero q] (s t : ℂ) =>
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          χ (-1 : ZMod q) * (deriv χ.LFunction (s+(α:ℂ)) / χ.LFunction (s+(α:ℂ))) *
            (deriv (star χ).LFunction (t+(β:ℂ)) / (star χ).LFunction (t+(β:ℂ)))
      let coeff := fun (q : ℕ) [NeZero q] (p : ℕ × ℕ) =>
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          χ (-1 : ZMod q) * χ (p.1 : ZMod q) * (star χ) (p.2 : ZMod q)
      let f := fun p : ℝ × ℝ =>
        let s := line η p.1
        let t := line η p.2
        (N : ℂ) ^ (s + t) * Wfn s t * pairs q s t
      let g := fun p : ℕ × ℕ => (shiftWeight N p α β : ℂ) * coeff q p
      MeasureTheory.Integrable f ∧ Summable g ∧
        (∫ p : ℝ × ℝ, f p) / ((2 * Real.pi) ^ 2 : ℝ) = ∑' p : ℕ × ℕ, g p := by
  intro hGRH N q _ hN hq η hη0 hη1 α β hα _ hβ _
  dsimp only
  let P : Finset (DirichletCharacter ℂ q) :=
    Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
  let fTerm : DirichletCharacter ℂ q → ℝ × ℝ → ℂ := fun χ p =>
    χ (-1 : ZMod q) *
      charPairKernel N q χ (star χ) α β
        (((1 / 2 + η : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)
        (((1 / 2 + η : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)
  let gTerm : DirichletCharacter ℂ q → ℕ × ℕ → ℂ := fun χ p =>
    χ (-1 : ZMod q) * ((shiftWeight N p α β : ℂ) * χ (p.1 : ZMod q) * (star χ) (p.2 : ZMod q))
  have hf_eq :
      (fun p : ℝ × ℝ =>
        (N : ℂ) ^ ((((1 / 2 + η : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I) +
            (((1 / 2 + η : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)) *
          Wfn (((1 / 2 + η : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)
            (((1 / 2 + η : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) *
          ∑ χ ∈ P,
            χ (-1 : ZMod q) *
              (deriv χ.LFunction ((((1 / 2 + η : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)+(α:ℂ)) /
                χ.LFunction ((((1 / 2 + η : ℝ) : ℂ) + (p.1 : ℂ) * Complex.I)+(α:ℂ))) *
              (deriv (star χ).LFunction ((((1 / 2 + η : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)+(β:ℂ)) /
                (star χ).LFunction ((((1 / 2 + η : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I)+(β:ℂ)))) =
      fun p : ℝ × ℝ => ∑ χ ∈ P, fTerm χ p := by
    funext p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    dsimp only [fTerm, charPairKernel]
    ring
  have hg_eq :
      (fun p : ℕ × ℕ =>
        (shiftWeight N p α β : ℂ) *
          ∑ χ ∈ P, χ (-1 : ZMod q) * χ (p.1 : ZMod q) * (star χ) (p.2 : ZMod q)) =
      fun p : ℕ × ℕ => ∑ χ ∈ P, gTerm χ p := by
    funext p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    dsimp only [gTerm]
    ring
  have hper : ∀ χ ∈ P,
      Integrable (fTerm χ) ∧ Summable (gTerm χ) ∧
        (∫ p : ℝ × ℝ, fTerm χ p) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) = ∑' p : ℕ × ℕ, gTerm χ p := by
    intro χ hχP
    have hprim : χ.IsPrimitive := (Finset.mem_filter.mp hχP).2
    have hχne : χ ≠ 1 := primitive_ne_one hq hprim
    have hsne : star χ ≠ 1 := star_primitive_ne_one hq hprim
    have hshift := single_pair_contour_shift hGRH hN hq hχne hsne hη0 hη1 α β hα hβ
    have hinv := single_pair_inversion_on_five_fourths hN χ (star χ) α β hα hβ
    refine ⟨hshift.1.const_mul _, hinv.1.mul_left _, ?_⟩
    dsimp only [fTerm, gTerm]
    rw [integral_const_mul, mul_div_assoc, hshift.2, hinv.2, tsum_mul_left]
  rw [hf_eq, hg_eq]
  have hf_int : Integrable (fun p : ℝ × ℝ => ∑ χ ∈ P, fTerm χ p) :=
    integrable_sum_finset P fun χ hχ => (hper χ hχ).1
  have hg_summ : Summable (fun p : ℕ × ℕ => ∑ χ ∈ P, gTerm χ p) :=
    summable_sum fun χ hχ => (hper χ hχ).2.1
  refine ⟨hf_int, hg_summ, ?_⟩
  rw [integral_sum_finset P (fun χ hχ => (hper χ hχ).1), Finset.sum_div,
    Summable.tsum_finsetSum (fun χ hχ => (hper χ hχ).2.1)]
  exact Finset.sum_congr rfl fun χ hχ => (hper χ hχ).2.2

end
end ConcAnchorShift
