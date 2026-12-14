import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part032Budget
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part046NFLaws
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part004Basic

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.ABC.HeightBounds
section

/-! # Local absolute values and the absolute logarithmic height -/

section

namespace OAI.NumberTheory.ABC

open NumberField Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

variable {K ι : Type*} [Field K] [NumberField K]

private lemma abvMax_pair (v : Place K) (x : Fin 2 → K) :
    v.abvMax x = max (v.abv (x 0)) (v.abv (x 1)) := by
  -- as in Mathlib.NumberTheory.Height.Basic (max_eq_iSup, M. Stoll)
  apply eq_of_forall_ge_iff
  simp [Place.abvMax, ciSup_le_iff, Fin.forall_fin_two]

lemma hasMean_projectiveHeight {x : ι → K} (hx : (Set.range x).Finite) :
    HasMean (fun v : Place K => log (v.abvMax x)) (projectiveHeight x) := by
  rw [projectiveHeight_eq hx, Place.logHeight_eq _ hx]
  exact ⟨Place.hasFiniteSupport_log_abvMax hx, rfl⟩

lemma projectiveHeight_pair (a b : K) :
    projectiveHeight ![a, b] = height (a / b) := by
  rw [projectiveHeight_eq (Set.finite_range _), height_eq, Height.logHeight₁_div_eq_logHeight]

lemma hasMean_height_div (a b : K) :
    HasMean (fun v : Place K => log (max (v.abv a) (v.abv b))) (height (a / b)) := by
  have h := hasMean_projectiveHeight (Set.finite_range ![a, b])
  simp only [abvMax_pair, projectiveHeight_pair] at h
  exact h

lemma abv_le_height (v : Place K) (x : K) :
    v.abv x ≤ exp (Module.finrank ℚ K * height x) := by
  have hf := Set.finite_range (fun _ : Unit => x)
  have hpos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  rw [height, affineHeight_eq hf, mul_div_cancel₀ _ hpos.ne']
  exact Place.abv_le_exp_logHeight v hf ()

end OAI.NumberTheory.ABC

end
end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.LocalLoss
section

/-!
# Local terms for the linear forms estimate

With the absolute value convention extending the usual absolute values
of ℚ (so local contributions need local-degree weights).
-/

section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Gauge
open Fintype (card)

variable {K α γ : Type} [Field K] [NumberField K]

/-- Local term λ. Nonnegative for a finite tuple with nonzero entries. -/
def lam (a : γ → K) (v : Place K) (i : γ) : ℝ :=
  Real.log (v.abvMax a) - Real.log (v.abv (a i))

section
variable [Finite γ]

lemma hasMean_lam (a : γ → K) (i : γ) :
    HasMean (fun v => lam a v i) (projectiveHeight a) := by
  simpa only [sub_zero, lam, abv_place] using
    (OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range a)).sub (hasMean_log (a i))

lemma lam_nonneg {a : γ → K} (ha : ∀ i, a i ≠ 0) (v : Place K) (i : γ) :
    0 ≤ lam a v i :=
  sub_nonneg.mpr <| Real.log_le_log (v.abv.pos (ha i)) (v.le_abvMax (Set.finite_range a) i)

open Filter in
lemma light_lam (a : γ → K) (sel : Place K → γ) :
    Light (fun v => lam a v (sel v)) :=
  light_iff_eventually.mpr <|
    (eventually_all.mpr fun i => (hasMean_lam a i).light.eventually).mono fun v h => h (sel v)

lemma light_sum_lam [Fintype α] (a : γ → K) (sel : Place K → α → γ) :
    Light (fun v => ∑ i, lam a v (sel v i)) :=
  light_sum (f := fun i v => lam a v (sel v i)) fun i _ =>
    light_lam a (fun v => sel v i)

end

lemma hasMean_sum_lam [Fintype γ] (a : γ → K) :
    HasMean (fun v => ∑ i, lam a v i) (card γ * projectiveHeight a) := by
  simpa using hasMean_sum (s := Finset.univ) (fun i _ => hasMean_lam a i)

lemma mean_sum_lam_le [Fintype γ] [Fintype α] {a : γ → K} (ha : ∀ i, a i ≠ 0)
    (sel : Place K → α → γ) :
    mean (fun v => ∑ i, lam a v (sel v i)) ≤
      card α * card γ * projectiveHeight a := by
  rw [mul_assoc]
  apply (light_sum_lam a sel).hasMean.le ((hasMean_sum_lam a).const_mul _)
  intro v
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun _ _ => Finset.single_le_sum
    (f := lam a v) (fun i _ => lam_nonneg ha v i) (Finset.mem_univ _)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms

end
end
end
