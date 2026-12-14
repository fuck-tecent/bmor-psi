import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowPrimeCellEnergy
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowAdditiveTransfer

open MeasureTheory Set Finset
open scoped BigOperators Interval
noncomputable section
namespace StepWindowPrimeAdditiveEnergy
open scoped Classical

open StepWindowPrimeCellEnergy

def cumulative (N : ℕ) (z : Fin N → ℝ) (a : Fin N → ℂ) (ρ : ℝ → ℂ) (u : ℝ) : ℂ :=
  (∑ i ∈ Finset.univ.filter (fun i => z i ≤ u), a i) - ∫ y in Iic u, ρ y

def localwin (N : ℕ) (z : Fin N → ℝ) (a : Fin N → ℂ) (ρ : ℝ → ℂ) (u b : ℝ) : ℂ :=
  (∑ i ∈ Finset.univ.filter (fun i => z i ∈ Ioc u (u+b)), a i) - ∫ y in Ioc u (u+b), ρ y

theorem cumulative_shift (N : ℕ) (z : Fin N → ℝ) (a : Fin N → ℂ) (ρ : ℝ → ℂ)
    (hρ : Integrable ρ) (u b : ℝ) (hb : 0 ≤ b) :
    cumulative N z a ρ (u+b) - cumulative N z a ρ u = localwin N z a ρ u b := by
  have hc :
      (∫ y in Iic (u+b), ρ y) - (∫ y in Iic u, ρ y) = ∫ y in Ioc u (u+b), ρ y := by
    rw [intervalIntegral.integral_Iic_sub_Iic hρ.integrableOn hρ.integrableOn,
      intervalIntegral.integral_of_le (le_add_of_nonneg_right hb)]
  have hs :
      (∑ i ∈ Finset.univ.filter (fun i => z i ≤ u+b), a i) -
      (∑ i ∈ Finset.univ.filter (fun i => z i ≤ u), a i) =
      ∑ i ∈ Finset.univ.filter (fun i => z i ∈ Ioc u (u+b)), a i := by
    simp_rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : z i ≤ u
    · have h2 : z i ≤ u+b := h1.trans (le_add_of_nonneg_right hb)
      simp [h1,h2,Set.mem_Ioc,not_lt_of_ge h1]
    · have hlt : u < z i := lt_of_not_ge h1
      by_cases h2 : z i ≤ u+b <;> simp [h1,h2,Set.mem_Ioc,hlt]
  unfold cumulative localwin
  rw [← hs, ← hc]
  abel

theorem cumulative_measurable (N : ℕ) (z : Fin N → ℝ) (a : Fin N → ℂ) (ρ : ℝ → ℂ)
    (hρ : Integrable ρ) : Measurable (cumulative N z a ρ) := by
  have hdisc : Measurable (fun u : ℝ => ∑ i ∈ Finset.univ.filter (fun i => z i ≤ u), a i) := by
    simp_rw [Finset.sum_filter]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.indicator measurableSet_Ici
  obtain ⟨g, gm, ge⟩ := hρ.aestronglyMeasurable
  let G (p : ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (g ∘ Prod.snd) p
  have hG : Measurable G := (gm.measurable.comp measurable_snd).indicator (measurableSet_le measurable_snd measurable_fst)
  have hEq (u : ℝ) : (∫ y in Iic u, ρ y) = ∫ y : ℝ, G (u,y) := by
    rw [setIntegral_congr_ae measurableSet_Iic (ge.mono fun _ he _ => he), ← integral_indicator measurableSet_Iic]
    rfl
  unfold cumulative
  simp_rw [hEq]
  exact hdisc.sub hG.stronglyMeasurable.integral_prod_right'.measurable

theorem cumulative_bounded (N : ℕ) (z : Fin N → ℝ) (a : Fin N → ℂ) (ρ : ℝ → ℂ)
    (hρ : Integrable ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u, ‖cumulative N z a ρ u‖ ≤ K := by
  let K := (∑ i, ‖a i‖) + ∫ y : ℝ, ‖ρ y‖
  refine ⟨K, add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _), fun u => ?_⟩
  unfold cumulative
  apply (norm_sub_le _ _).trans
  refine add_le_add ((norm_sum_le _ _).trans ?_) ?_
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)
  · exact (norm_integral_le_integral_norm _).trans
      (setIntegral_le_integral hρ.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _))

theorem grh_linear_energy (hGRH : StepWindowPrimeBlock.GRH) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (k d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (X Z R h : ℝ)
        (Y a b : Fin (k+1) → ℝ), 2 ≤ X → 2 ≤ Z → (d : ℝ) ≤ X →
        0 < R → 0 < h → h ≤ R →
        (∀ i, Z ≤ Y i ∧ Y i ≤ 2*X ∧ Y i ≤ a i ∧ a i ≤ b i ∧ b i ≤ 2*Y i) →
        (∏ i, Y i) ≤ X →
        let f := cumulative (num a b) (node a b) (coeff d χ a b) (rho k d χ a b)
        let P := (C*(1+Real.log (2*X))^3)^(k+1)
        let D := if χ = 1 then (2 : ℝ)^(k+1)-1 else 0
        let G := 12/Real.log (2 : ℝ)
        let Q := 3^(k+1)+G^(k+1)
        (∫ x in Icc R (2*R), ‖f (Real.log (x+h))-f (Real.log x)‖^2) ≤
          30*R*(2*(P*Real.sqrt X)^2*(2*h/R) +
          4*(D*P*X/Real.sqrt Z)^2*(2*h/R)^2 + 2*(Q*X)^2/X^3) := by
  obtain ⟨C,hC,hcell⟩ := grh_log_energy hGRH
  refine ⟨C,hC,?_⟩
  intro k d _ χ X Z R h Y a b hX hZ hd hR hh hhR hY hProd f P D G Q
  let ρ := rho k d χ a b
  have hai (i : Fin (k+1)) : 2 ≤ a i ∧ b i ≤ 4*X := by
    obtain ⟨hzi,hyx,hyai,_,hbi⟩ := hY i
    exact ⟨hZ.trans (hzi.trans hyai),by linarith⟩
  have hρ : Integrable ρ := rho_int k d χ a b (4*X) (by linarith) hai
  have hme : Measurable f := cumulative_measurable _ _ _ _ hρ
  obtain ⟨K,hK,hbdd⟩ := cumulative_bounded (num a b) (node a b) (coeff d χ a b) ρ hρ
  have hT : 0 ≤ 2*(Q*X)^2/X^3 := by positivity
  refine StepWindowAdditiveTransfer.log_to_additive f R h K
    (2*(P*Real.sqrt X)^2) (4*(D*P*X/Real.sqrt Z)^2) (2*(Q*X)^2/X^3)
    hme hR hh hhR hK (by positivity) (by positivity) hT hbdd ?_
  intro B hB
  have hb := hcell k d χ X Z B Y a b hX hZ hd hB.1 hY hProd
  have he (u : ℝ) : f (u+B)-f u = localwin (num a b) (node a b) (coeff d χ a b) ρ u B :=
    cumulative_shift _ _ _ _ hρ u B hB.1
  simp_rw [he]
  exact hb

end StepWindowPrimeAdditiveEnergy
end
