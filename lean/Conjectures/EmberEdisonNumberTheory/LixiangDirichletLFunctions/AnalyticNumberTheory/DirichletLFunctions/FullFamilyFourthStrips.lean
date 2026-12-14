import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.PrimitiveFamilyFourthStrips
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletLFunctions.AnalyticNumberTheory.DirichletLFunctions.ConductorMomentStrips

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.DirichletLFunctions.FullFamilyFourthStrips (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

open Real Complex Set Finset MeasureTheory
open scoped Classical Interval
namespace LixiangAnalyticNumberTheory.DirichletLFunctions

theorem full_character_fourth_narrow_window :
    ∃ C : ℝ,0<C ∧ ∀{q : ℕ} [NeZero q] {σ T : ℝ},2≤T → |σ-1/2|≤1/(200*Real.log (q*T)) →
      ((∑χ : DirichletCharacter ℂ q,∫t in -(2*T)..2*T,‖inducingLFunction χ ((σ:ℂ)+t*I)‖^4)≤C*q*T*(Real.log (q*T))^4) ∧
      ((∑χ : DirichletCharacter ℂ q,∫t in -(2*T)..2*T,‖χ.LFunction ((σ:ℂ)+t*I)‖^4)≤C*q*T*(Real.log (q*T))^4) := by
  obtain ⟨D,hD,H⟩ := primitive_family_fourth_narrow_window
  exact full_character_fourth_narrow_of_primitive hD (by norm_num : (0:ℝ)≤2) (fun hT hσ => H hT hσ)

theorem full_character_fourth_narrow_symmetric :
    ∃ C : ℝ,0<C ∧ ∀{q : ℕ} [NeZero q] {σ T : ℝ},2≤T → |σ-1/2|≤1/(200*Real.log (q*T)) →
      ((∑χ : DirichletCharacter ℂ q,∫t in -T..T,‖inducingLFunction χ ((σ:ℂ)+t*I)‖^4)≤C*q*T*(Real.log (q*T))^4) ∧
      ((∑χ : DirichletCharacter ℂ q,∫t in -T..T,‖χ.LFunction ((σ:ℂ)+t*I)‖^4)≤C*q*T*(Real.log (q*T))^4) := by
  obtain ⟨D,hD,H⟩ := primitive_family_fourth_narrow_symmetric
  simpa only [one_mul] using full_character_fourth_narrow_of_primitive hD zero_le_one
    (fun hT hσ => by simpa only [one_mul] using H hT hσ)

theorem primitive_conductors_fourth_narrow_strip :
    ∃ C : ℝ,0<C ∧ ∀{Q : ℕ} {σ T : ℝ},1≤Q → 2≤T → |σ-1/2|≤1/(200*Real.log (Q*T)) →
      (∑p∈PrimeDistribution.primitiveCharacterFamily Q,∫t in -T..T,‖familyLFunction p ((σ:ℂ)+t*I)‖^4)≤
        C*(Q:ℝ)^2*T*(Real.log (Q*T))^4 := by
  obtain ⟨D,hD,H⟩ := primitive_family_fourth_narrow_symmetric
  exact ⟨D,hD,fun hQ hT hσ => primitive_conductors_fourth_narrow_of_fixed hD (fun hT hσ => H hT hσ) hQ hT hσ⟩

end LixiangAnalyticNumberTheory.DirichletLFunctions
