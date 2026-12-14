import Conjectures.Erdos.ProgressionsPort.G0124
import Conjectures.Erdos.ProgressionsPort.G0136
import Conjectures.Erdos.ProgressionsPort.G0137

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Lattices.AllocatedOriginalSampleResidueMixtureForecast
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem forecastInactive_kernel_disintegration
    {Ω Z R : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype R] [DecidableEq R]
    (p : FiniteProbabilityWeights Ω) (residue : Ω → R)
    (kernel : Ω → PMF Z) (z : Z) (coefficient : R → ℂ) :
    p.complexMean (fun x => coefficient (residue x) * ((kernel x z).toReal : ℂ)) =
      ∑ r : {r : R // 0 < p.mass (Finset.univ.filter (fun x => residue x = r))},
        (p.mass (Finset.univ.filter (fun x => residue x = r.val)) : ℂ) * coefficient r.val *
          ((((p.condition (Finset.univ.filter (fun x => residue x = r.val)) r.property).toPMF.bind
            kernel) z).toReal : ℂ) := by
  calc
    _ = p.complexMean (fun x => ((kernel x z).toReal : ℂ) * coefficient (residue x)) := by
      congr 1
      funext x
      exact mul_comm _ _
    _ = ∑ r, (p.fiberMean residue r (fun x => (kernel x z).toReal) : ℂ) * coefficient r :=
      p.complexMean_fiber_factor residue (fun x => (kernel x z).toReal) coefficient
    _ = _ := by
      apply Finset.sum_congr_set
        {r : R | 0 < p.mass (Finset.univ.filter (fun x => residue x = r))}
      · intro r hr
        rw [forecastInactive_fiber_kernel p residue r hr kernel z, Complex.ofReal_mul]
        ring
      · intro r hr
        have hzero : p.mass (Finset.univ.filter (fun x => residue x = r)) = 0 :=
          le_antisymm (le_of_not_gt hr) (p.mass_nonneg _)
        have hf : p.fiberMean residue r (fun x => (kernel x z).toReal) = 0 := by
          simpa only [FiniteProbabilityWeights.fiberMean, Finset.mem_filter,
            Finset.mem_univ, true_and] using p.mean_mask_zero
            (Finset.univ.filter (fun x => residue x = r)) hzero
            (fun x => (kernel x z).toReal)
        rw [hf, Complex.ofReal_zero, zero_mul]

theorem forecastInactive_indicator_disintegration
    {Ω Z R : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype R] [DecidableEq R]
    [DecidableEq Z] (p : FiniteProbabilityWeights Ω) (residue : Ω → R)
    (F : Ω → Z) (z : Z) (coefficient : R → ℂ) :
    p.complexMean (fun y => coefficient (residue y) * (if F y = z then 1 else 0)) =
      ∑ r : {r : R // 0 < p.mass (Finset.univ.filter (fun y => residue y = r))},
        (p.mass (Finset.univ.filter (fun y => residue y = r.val)) : ℂ) * coefficient r.val *
          ((((p.condition (Finset.univ.filter (fun y => residue y = r.val)) r.property).toPMF.map
            F) z).toReal : ℂ) := by
  have hp (y : Ω) : ((PMF.pure (F y) z).toReal : ℂ) = if F y = z then 1 else 0 := by
    by_cases hy : F y = z
    · simp [PMF.pure_apply, hy]
    · simp [PMF.pure_apply, hy, Ne.symm hy]
  simpa only [PMF.bind_pure_comp, Function.comp_apply, hp] using
    forecastInactive_kernel_disintegration p residue (PMF.pure ∘ F) z coefficient

theorem forecastInactive_positiveResidue_mass_sum
    {Ω R : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype R] [DecidableEq R]
    (p : FiniteProbabilityWeights Ω) (residue : Ω → R) :
    (∑ r : {r : R // 0 < p.mass (Finset.univ.filter (fun x => residue x = r))},
      p.mass (Finset.univ.filter (fun x => residue x = r.val))) = 1 := by
  have hsum : (∑ r : R, p.mass (Finset.univ.filter (fun x => residue x = r))) =
      ∑ r : {r : R // 0 < p.mass (Finset.univ.filter (fun x => residue x = r))},
        p.mass (Finset.univ.filter (fun x => residue x = r.val)) := by
    apply Finset.sum_congr_set
      {r : R | 0 < p.mass (Finset.univ.filter (fun x => residue x = r))}
    · intro r hr
      rfl
    · intro r hr
      exact le_antisymm (le_of_not_gt hr) (p.mass_nonneg _)
  rw [← hsum]
  simpa only [FiniteProbabilityWeights.fiberLaw_weight_eq_mass] using
    (p.fiberLaw residue).total

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {A : Type*} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (rows : A → Finset (Finset α)) (x : G → IntegerScalarCubeBox α S.value)

noncomputable def forecastInactivePhysicalJointKernel
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U b S)) :
    PMF (∀ a, rows a → ℤ) :=
  dependentProductPMF (fun a => integerMatrixImagePMF (boundedCoefficientJetMatrix
    (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
    (allocatedPhysicalCubeDirections B U b S x y) ((selected a).1.val + 1)
    (fun t : rows a => (t : Finset α)))
    (allocatedLayerIntegerPMFs B U b hR hσ S (selected a).1 (selected a).2))

theorem forecastInactive_physical_fiber_kernel
    (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (z : ∀ a, rows a → ℤ) :
    (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).fiberMean
        (principalResidueLabel q) r
        (fun y => (forecastInactivePhysicalJointKernel B U b hR hσ S selected rows x y z).toReal) =
      (principalTupleWeights (α := α) B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)) *
        (allocatedSupportedPhysicalJointPMF B U b hR hσ S q r hcell selected rows x z).toReal := by
  exact forecastInactive_fiber_kernel _ (principalResidueLabel q) r hcell
    (forecastInactivePhysicalJointKernel B U b hR hσ S selected rows x) z

theorem forecastInactive_physical_kernel_disintegration
    (q : ℕ) [NeZero q]
    (coefficient : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q) → ℂ)
    (z : ∀ a, rows a → ℤ) :
    let p := principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    p.complexMean (fun y => coefficient (principalResidueLabel q y) *
      ((forecastInactivePhysicalJointKernel B U b hR hσ S selected rows x y z).toReal : ℂ)) =
      ∑ r : {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q //
          0 < p.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))},
        (p.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r.val)) : ℂ) *
          coefficient r.val *
          ((allocatedSupportedPhysicalJointPMF B U b hR hσ S q r.val r.property
            selected rows x z).toReal : ℂ) := by
  exact forecastInactive_kernel_disintegration _ (principalResidueLabel q)
    (forecastInactivePhysicalJointKernel B U b hR hσ S selected rows x) z coefficient

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

variable {X R : Type*} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]

omit [Fintype R] in
theorem condition_complexMean_fiber_apply (p : FiniteProbabilityWeights X) (residue : X → R)
    (r : R) (hr : 0 < p.mass (Finset.univ.filter (fun x => residue x = r)))
    (test : R → X → ℂ) :
    (p.condition _ hr).complexMean (fun x => test (residue x) x) =
      (p.condition _ hr).complexMean (test r) := by
  apply (p.condition _ hr).complexMean_congr_support
  intro x hx
  have hxr : residue x = r :=
    (Finset.mem_filter.mp (condition_weight_support p _ hr x hx).1).2
  rw [hxr]

theorem complexMean_positiveResidue_disintegration
    (p : FiniteProbabilityWeights X) (residue : X → R) (test : R → X → ℂ) :
    p.complexMean (fun x => test (residue x) x) =
      ∑ r : {r : R // 0 < p.mass (Finset.univ.filter (fun x => residue x = r))},
        (p.mass (Finset.univ.filter (fun x => residue x = r.val)) : ℂ) *
          (p.condition (Finset.univ.filter (fun x => residue x = r.val)) r.property).complexMean
            (test r.val) := by
  calc
    _ = ∑ r, p.fiberComplexMean residue r (fun x => test (residue x) x) := by
      simpa only [Finset.mem_univ, ite_true] using
        (p.sum_fiberComplexMean_on residue Finset.univ (fun x => test (residue x) x)).symm
    _ = _ := by
      apply Finset.sum_congr_set
        {r : R | 0 < p.mass (Finset.univ.filter (fun x => residue x = r))}
      · intro r hr
        rw [p.fiberComplexMean_eq_condition residue r _ hr,
          p.condition_complexMean_fiber_apply residue r hr test]
      · intro r hr
        apply p.fiberComplexMean_zero
        rw [p.fiberLaw_weight_eq_mass]
        exact le_antisymm (le_of_not_gt hr) (p.mass_nonneg _)

theorem complexMean_positiveResidue_weighted_disintegration
    (p : FiniteProbabilityWeights X) (residue : X → R)
    (coefficient : R → ℂ) (test : R → X → ℂ) :
    p.complexMean (fun x => coefficient (residue x) * test (residue x) x) =
      ∑ r : {r : R // 0 < p.mass (Finset.univ.filter (fun x => residue x = r))},
        (p.mass (Finset.univ.filter (fun x => residue x = r.val)) : ℂ) * coefficient r.val *
          (p.condition (Finset.univ.filter (fun x => residue x = r.val)) r.property).complexMean
            (test r.val) := by
  rw [p.complexMean_positiveResidue_disintegration residue
    (fun r x => coefficient r * test r x)]
  apply Finset.sum_congr rfl
  intro r _
  rw [complexMean_mul_left, mul_assoc]

theorem complexMean_positiveResidue_weighted_error
    (p : FiniteProbabilityWeights X) (residue : X → R)
    (coefficient : R → ℂ) (test : R → X → ℂ)
    (target : {r : R // 0 < p.mass (Finset.univ.filter (fun x => residue x = r))} → ℂ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcoefficient : ∀ r : {r : R // 0 < p.mass (Finset.univ.filter (fun x => residue x = r))},
      ‖coefficient r.val‖ ≤ 1)
    (herror : ∀ r : {r : R // 0 < p.mass (Finset.univ.filter (fun x => residue x = r))},
      ‖(p.condition (Finset.univ.filter (fun x => residue x = r.val)) r.property).complexMean
        (test r.val) - target r‖ ≤ ε) :
    ‖p.complexMean (fun x => coefficient (residue x) * test (residue x) x) -
      ∑ r : {r : R // 0 < p.mass (Finset.univ.filter (fun x => residue x = r))},
        (p.mass (Finset.univ.filter (fun x => residue x = r.val)) : ℂ) * coefficient r.val *
          target r‖ ≤ ε := by
  rw [p.complexMean_positiveResidue_weighted_disintegration residue,
    ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ r : {r : R // 0 < p.mass (Finset.univ.filter (fun x => residue x = r))},
        p.mass (Finset.univ.filter (fun x => residue x = r.val)) * ε := by
      apply Finset.sum_le_sum
      intro r _
      rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (p.mass_nonneg _), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (p.mass_nonneg _)
      exact (mul_le_mul_of_nonneg_left (herror r) (norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right (hcoefficient r) hε).trans_eq (one_mul ε))
    _ = ε := by
      rw [← Finset.sum_mul, forecastInactive_positiveResidue_mass_sum p residue, one_mul]

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "degree" => layerSamplerDegree I n
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "hSides" => allocatedPrincipalSides_pos B U basis S
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Short" => {a : LayerSamplerAxis I n // short a}
local notation "activeB" => (fun a : Active => B (Subtype.val a))
local notation "activeDegree" => (fun a : Active => degree (Subtype.val a))
local notation "ActiveInput" => PrincipalTupleIndex activeB activeDegree
local notation "FullInput" => PrincipalTupleIndex B degree
local notation "ShortTuple" => PrincipalAxisTuples (α := Empty) short sides
local notation "ActiveTuple" => PrincipalAxisTuples (α := Empty) (fun a => ¬short a) sides
local notation "law" => principalTupleWeights (α := Empty) B degree sides hSides

noncomputable def allocatedUnconditionalShortPrincipalLaw :
    FiniteProbabilityWeights ShortTuple :=
  principalTupleWeights (fun a : Short => B a.val) (fun a => degree a.val)
    (principalAxisLength short sides) (fun j => hSides ⟨j.1.val, j.2⟩)

noncomputable def allocatedUnconditionalActivePrincipalLaw :
    FiniteProbabilityWeights ActiveTuple :=
  principalTupleWeights activeB activeDegree (principalAxisLength (fun a => ¬short a) sides)
    (fun j => hSides ⟨j.1.val, j.2⟩)

noncomputable def allocatedPrincipalResidueJoin (q : ℕ) (u : ShortTuple)
    (r : ActiveInput → ZMod q) : FullInput → Option Empty → ZMod q :=
  principalAxisResidueJoin short u q (fun j _ => r j)

theorem allocatedPrincipalResidueJoin_label_join (q : ℕ) (u : ShortTuple) (v : ActiveTuple) :
    principalResidueLabel q (principalAxisJoin short u v) =
      allocatedPrincipalResidueJoin B U basis S q u (fun j => ((v j none : ℤ) : ZMod q)) := by
  rw [principalResidueLabel_join]
  unfold allocatedPrincipalResidueJoin
  congr 1
  funext j c
  cases c with
  | none => rfl
  | some e => exact e.elim

theorem allocatedPrincipalResidue_short_marginal
    (q : ℕ) (r : FullInput → Option Empty → ZMod q)
    (hr : 0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (f : ShortTuple → ℂ) :
    ((law).condition (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hr).complexMean
        (fun y => f (principalAxisRestrict short y)) =
      (allocatedShortPrincipalResidueLaw B U basis S q r hr).complexMean f := by
  rw [allocatedPrincipalResidue_partition B U basis S q r hr]
  simp only [principalAxisRestrict_join_left, FiniteProbabilityWeights.complexMean_const]

theorem allocatedPrincipalResidue_mixture_reconstruct
    (q : ℕ) [NeZero q] (f : (FullInput → Option Empty → ZMod q) → ShortTuple → ℂ) :
    (∑ r : {r : FullInput → Option Empty → ZMod q //
        0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))},
      ((law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r.val)) : ℂ) *
        (allocatedShortPrincipalResidueLaw B U basis S q r.val r.property).complexMean (f r.val)) =
      (law).complexMean (fun y => f (principalResidueLabel q y) (principalAxisRestrict short y)) := by
  rw [(law).complexMean_positiveResidue_disintegration (principalResidueLabel q)
    (fun r y => f r (principalAxisRestrict short y))]
  apply Finset.sum_congr rfl
  intro r _
  rw [allocatedPrincipalResidue_short_marginal B U basis S q r.val r.property]

theorem allocatedPrincipalResidue_mixture_partition
    (q : ℕ) [NeZero q] (f : (FullInput → Option Empty → ZMod q) → ShortTuple → ℂ) :
    (∑ r : {r : FullInput → Option Empty → ZMod q //
        0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))},
      ((law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r.val)) : ℂ) *
        (allocatedShortPrincipalResidueLaw B U basis S q r.val r.property).complexMean (f r.val)) =
      (allocatedUnconditionalShortPrincipalLaw B U basis S).complexMean (fun u =>
        (allocatedUnconditionalActivePrincipalLaw B U basis S).complexMean (fun v =>
          f (allocatedPrincipalResidueJoin B U basis S q u
            (fun j => ((v j none : ℤ) : ZMod q))) u)) := by
  rw [allocatedPrincipalResidue_mixture_reconstruct B U basis S q f,
    principalTupleWeights_partition short sides hSides]
  simp only [principalAxisRestrict_join_left,
    allocatedPrincipalResidueJoin_label_join B U basis S]
  rfl

theorem allocatedPrincipalResidue_mixture_active_residue
    (q : ℕ) [NeZero q] (f : (FullInput → Option Empty → ZMod q) → ShortTuple → ℂ) :
    (∑ r : {r : FullInput → Option Empty → ZMod q //
        0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))},
      ((law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r.val)) : ℂ) *
        (allocatedShortPrincipalResidueLaw B U basis S q r.val r.property).complexMean (f r.val)) =
      (allocatedUnconditionalShortPrincipalLaw B U basis S).complexMean (fun u =>
        ((allocatedUnconditionalActivePrincipalLaw B U basis S).fiberLaw
          (fun v j => ((v j none : ℤ) : ZMod q))).complexMean
            (fun r => f (allocatedPrincipalResidueJoin B U basis S q u r) u)) := by
  simp only [FiniteProbabilityWeights.fiberLaw_complexMean]
  exact allocatedPrincipalResidue_mixture_partition B U basis S q f

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "hSides" => allocatedPrincipalSides_pos B U basis S
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "AI" => PrincipalTupleIndex (fun a : Active => B (Subtype.val a)) (fun a : Active => degree (Subtype.val a))
local notation "FullInput" => PrincipalTupleIndex B degree
local notation "ShortTuple" => PrincipalAxisTuples (α := Empty) short sides
local notation "law" => principalTupleWeights (α := Empty) B degree sides hSides

theorem allocatedPrincipalResidue_mixture_active_uniform
    (q : ℕ) [NeZero q]
    (f : (FullInput → Option Empty → ZMod q) → ShortTuple → ℂ)
    (hf : ∀ r u, ‖f r u‖ ≤ 1) :
    ‖(∑ r : {r : FullInput → Option Empty → ZMod q //
        0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))},
      ((law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r.val)) : ℂ) *
        (allocatedShortPrincipalResidueLaw B U basis S q r.val r.property).complexMean (f r.val)) -
      (allocatedUnconditionalShortPrincipalLaw B U basis S).complexMean (fun u =>
        (FiniteProbabilityWeights.uniform (AI → ZMod q)).complexMean (fun r =>
          f (allocatedPrincipalResidueJoin B U basis S q u r) u))‖ ≤
      4 * Fintype.card AI * ((q : ℝ) / S.value) := by
  rw [allocatedPrincipalResidue_mixture_partition B U basis S q f]
  apply ((allocatedUnconditionalShortPrincipalLaw B U basis S).norm_complexMean_sub_le
    _ _ (fun _ => 4 * Fintype.card AI * ((q : ℝ) / S.value)) ?_).trans_eq
      ((allocatedUnconditionalShortPrincipalLaw B U basis S).mean_const _)
  intro u _
  have h := allocatedActive_affine_residue_comparison B U basis S q (fun _ => 0)
    (fun _ => 1) (fun r => allocatedPrincipalResidueJoin B U basis S q u r)
    (fun r => f r u) (fun r => hf r u)
  simpa only [zero_add, one_mul, Int.cast_zero, Int.cast_one,
    allocatedUnconditionalActivePrincipalLaw] using h

variable {X Zsp : Type*} [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Domain" => (((Σ _ : X, Unit ⊕ Empty) → ℝ) × ((Σ _a : Active, Unit) → ℝ))

theorem allocatedOriginalSampleForecastSource_active_uniform
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
    (lower width : ∀ a : Active, B a.val × Fin (degree a.val) → ℝ)
    (sample : Sample) (q : ℕ) [NeZero q]
    (φ : (FullInput → Option Empty → ZMod q) → ShortTuple → Domain → ℂ)
    (hφ : ∀ r u y, ‖φ r u y‖ ≤ 1) :
    let μ := allocatedOriginalSampleForecastSource (X := X) (W := W) (L := L)
      B U basis S s root D lower width sample
    ‖(∑ r : {r : FullInput → Option Empty → ZMod q //
        0 < (law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))},
      ((law).mass (Finset.univ.filter (fun y => principalResidueLabel q y = r.val)) : ℂ) *
        (allocatedShortPrincipalResidueLaw B U basis S q r.val r.property).complexMean
          (fun u => ∫ y, φ r.val u y ∂μ)) -
      (allocatedUnconditionalShortPrincipalLaw B U basis S).complexMean (fun u =>
        (FiniteProbabilityWeights.uniform (AI → ZMod q)).complexMean (fun r =>
          ∫ y, φ (allocatedPrincipalResidueJoin B U basis S q u r) u y ∂μ))‖ ≤
      4 * Fintype.card AI * ((q : ℝ) / S.value) := by
  intro μ
  let : IsProbabilityMeasure μ := allocatedOriginalSampleForecastSource_probability
    B U basis S lower width s root D hp hW hL sample
  have hb (r : FullInput → Option Empty → ZMod q) (u : ShortTuple) :
      ‖∫ y, φ r u y ∂μ‖ ≤ 1 := by
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const
      (μ := μ) (Filter.Eventually.of_forall (fun y => hφ r u y))
  exact allocatedPrincipalResidue_mixture_active_uniform B U basis S q
    (fun r u => ∫ y, φ r u y ∂μ) hb

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "degree" => layerSamplerDegree I n
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "hSides" => allocatedPrincipalSides_pos B U basis S
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "activeB" => (fun a : Active => B (Subtype.val a))
local notation "activeDegree" => (fun a : Active => degree (Subtype.val a))
local notation "ActiveInput" => PrincipalTupleIndex activeB activeDegree
local notation "activeLength" => principalAxisLength (fun a => ¬short a) sides
local notation "activePos" => (fun j : ActiveInput => hSides (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))
local notation "ShortTuple" => PrincipalAxisTuples (α := Empty) short sides

private theorem scalarIntegerMean_congr
    (L₁ L₂ : ℕ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (he : L₁ = L₂) (f : ℤ → ℂ) :
    (integerScalarCubeWeights Empty L₁ hL₁).complexMean (fun z => f (z none : ℤ)) =
      (integerScalarCubeWeights Empty L₂ hL₂).complexMean (fun z => f (z none : ℤ)) := by
  subst L₂
  rfl

theorem allocatedUnconditionalActivePrincipalLaw_integer_mean
    (f : (ActiveInput → ℤ) → ℂ) :
    (allocatedUnconditionalActivePrincipalLaw B U basis S).complexMean
        (fun y => f (fun j => (y j none : ℤ))) =
      (FiniteProbabilityWeights.pi
        (fun _ : ActiveInput => integerScalarCubeWeights Empty S.value S.positive)).complexMean
          (fun y => f (fun j => (y j none : ℤ))) := by
  exact FiniteProbabilityWeights.complexMean_pi_transport_fintype
    (fun j => integerScalarCubeWeights Empty (activeLength j) (activePos j))
    (fun _ : ActiveInput => integerScalarCubeWeights Empty S.value S.positive)
    (fun _ z => (z none : ℤ)) (fun _ z => (z none : ℤ))
    (fun j g => scalarIntegerMean_congr (activeLength j) S.value (activePos j)
      S.positive (allocatedActivePrincipalResidue_length B U basis S j) g) f

theorem allocatedPrincipal_integer_partition
    (f : ShortTuple → (ActiveInput → ℤ) → ℂ) :
    (principalTupleWeights (α := Empty) B degree sides hSides).complexMean
        (fun y => f (principalAxisRestrict short y)
          (fun j => ((principalAxisRestrict (fun a => ¬short a) y) j none : ℤ))) =
      (allocatedUnconditionalShortPrincipalLaw B U basis S).complexMean (fun u =>
        (FiniteProbabilityWeights.pi
          (fun _ : ActiveInput => integerScalarCubeWeights Empty S.value S.positive)).complexMean
            (fun v => f u (fun j => (v j none : ℤ)))) := by
  rw [principalTupleWeights_partition short sides hSides]
  simp only [principalAxisRestrict_join_left, principalAxisRestrict_join_right]
  change (allocatedUnconditionalShortPrincipalLaw B U basis S).complexMean
    (fun u => (allocatedUnconditionalActivePrincipalLaw B U basis S).complexMean
      (fun v => f u (fun j => (v j none : ℤ)))) = _
  congr 1
  funext u
  exact allocatedUnconditionalActivePrincipalLaw_integer_mean B U basis S (f u)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [DecidableEq G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (layerSamplerDegree I n (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Spatial" => ((Σ _ : X, Unit ⊕ Empty) → ℝ)
local notation "Domain" => (Spatial × (Output → ℝ))
local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "ShortTuple" => PrincipalAxisTuples (α := Empty) short sides

variable (lower width : ∀ a : {a : LayerSamplerAxis I n //
  ¬allocatedShortAxis (I := I) U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

theorem allocatedJointLongForecast_residue_decoupling
    (s : Empty ↪ G) (sample : Sample)
    (q : ℕ) [NeZero q] (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (φ : (G → ZMod q) → (Input → ZMod q) → ShortTuple → Domain → ℂ) {K : ℝ≥0}
    (hφ : ∀ rG rA u, LipschitzWith K (φ rG rA u))
    (hbound : ∀ rG rA u y, ‖φ rG rA u y‖ ≤ 1) :
    let kernel := FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)
    let shortLaw := allocatedUnconditionalShortPrincipalLaw B U basis S
    let activeResidues := FiniteProbabilityWeights.uniform (Input → ZMod q)
    let kernelResidues := FiniteProbabilityWeights.uniform (G → ZMod q)
    ‖kernel.complexMean (fun x => shortLaw.complexMean (fun u => activeResidues.complexMean (fun rA =>
        ∫ y, φ (fun g => ((x g none : ℤ) : ZMod q)) rA u y
          ∂allocatedOriginalSampleForecastSource (X := X) (W := budget) (L := (S.value : ℝ))
            B U basis S s (fun g => (x g none : ℤ)) (scalarCubeDifferenceMatrix x)
            lower width sample))) -
      shortLaw.complexMean (fun u => activeResidues.complexMean (fun rA =>
        kernelResidues.complexMean (fun rG => kernel.complexMean (fun x =>
          ∫ y, φ rG rA u y
            ∂allocatedOriginalSampleForecastSource (X := X) (W := budget) (L := (S.value : ℝ))
              B U basis S s (fun g => (x g none : ℤ)) (scalarCubeDifferenceMatrix x)
              lower width sample))))‖ ≤
      2 * ((1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + K)) *
        (Fintype.card G * ((q : ℝ) / S.value))) := by
  classical
  intro kernel shortLaw activeResidues kernelResidues
  let E : ℝ := 2 * ((1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + K)) *
    (Fintype.card G * ((q : ℝ) / S.value)))
  let value := fun (x : G → IntegerScalarCubeBox Empty S.value) rG rA (u : ShortTuple) =>
    ∫ y, φ rG rA u y
      ∂allocatedOriginalSampleForecastSource (X := X) (W := budget) (L := (S.value : ℝ))
        B U basis S s (fun g => (x g none : ℤ)) (scalarCubeDifferenceMatrix x)
        lower width sample
  have hpoint (u : ShortTuple) (rA : Input → ZMod q) :
      ‖kernel.complexMean (fun x => value x (fun g => ((x g none : ℤ) : ZMod q)) rA u) -
        kernelResidues.complexMean (fun rG => kernel.complexMean (fun x => value x rG rA u))‖ ≤ E := by
    simpa only [kernelResidues, FiniteProbabilityWeights.uniform_complexMean] using
      allocatedKernel_forecastSource_residue_decoupling B U basis S lower width s sample
        q hsize hsmall (fun rG => φ rG rA u) (fun rG => hφ rG rA u) (fun rG => hbound rG rA u)
  have hcomm :
      kernel.complexMean (fun x => shortLaw.complexMean (fun u => activeResidues.complexMean
        (fun rA => value x (fun g => ((x g none : ℤ) : ZMod q)) rA u))) =
        shortLaw.complexMean (fun u => activeResidues.complexMean (fun rA => kernel.complexMean
          (fun x => value x (fun g => ((x g none : ℤ) : ZMod q)) rA u))) := by
    rw [FiniteProbabilityWeights.complexMean_commute kernel shortLaw]
    congr 1
    funext u
    exact FiniteProbabilityWeights.complexMean_commute kernel activeResidues _
  rw [hcomm]
  apply (shortLaw.norm_complexMean_sub_le _ _ (fun _ => E) ?_).trans_eq (shortLaw.mean_const E)
  intro u _
  exact (activeResidues.norm_complexMean_sub_le _ _ (fun _ => E)
    (fun rA _ => hpoint u rA)).trans_eq (activeResidues.mean_const E)

theorem allocatedJointLongForecast_weighted_residue_decoupling
    (s : Empty ↪ G) (sample : Sample)
    (q : ℕ) [NeZero q] (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (coefficient : (G → ZMod q) → (Input → ZMod q) → ShortTuple → ℂ)
    (hcoefficient : ∀ rG rA u, ‖coefficient rG rA u‖ ≤ 1)
    (φ : (G → ZMod q) → (Input → ZMod q) → ShortTuple → Domain → ℂ) {K : ℝ≥0}
    (hφ : ∀ rG rA u, LipschitzWith K (φ rG rA u))
    (hbound : ∀ rG rA u y, ‖φ rG rA u y‖ ≤ 1) :
    let kernel := FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)
    let shortLaw := allocatedUnconditionalShortPrincipalLaw B U basis S
    let activeResidues := FiniteProbabilityWeights.uniform (Input → ZMod q)
    let kernelResidues := FiniteProbabilityWeights.uniform (G → ZMod q)
    ‖kernel.complexMean (fun x => shortLaw.complexMean (fun u => activeResidues.complexMean (fun rA =>
        coefficient (fun g => ((x g none : ℤ) : ZMod q)) rA u *
        ∫ y, φ (fun g => ((x g none : ℤ) : ZMod q)) rA u y
          ∂allocatedOriginalSampleForecastSource (X := X) (W := budget) (L := (S.value : ℝ))
            B U basis S s (fun g => (x g none : ℤ)) (scalarCubeDifferenceMatrix x)
            lower width sample))) -
      shortLaw.complexMean (fun u => activeResidues.complexMean (fun rA =>
        kernelResidues.complexMean (fun rG => kernel.complexMean (fun x =>
          coefficient rG rA u * ∫ y, φ rG rA u y
            ∂allocatedOriginalSampleForecastSource (X := X) (W := budget) (L := (S.value : ℝ))
              B U basis S s (fun g => (x g none : ℤ)) (scalarCubeDifferenceMatrix x)
              lower width sample))))‖ ≤
      2 * ((1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + K)) *
        (Fintype.card G * ((q : ℝ) / S.value))) := by
  have hmul (rG : G → ZMod q) (rA : Input → ZMod q) (u : ShortTuple) :
      LipschitzWith K (fun y => coefficient rG rA u * φ rG rA u y) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [dist_eq_norm, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hcoefficient rG rA u)).trans
      (by simpa only [dist_eq_norm] using (hφ rG rA u).dist_le_mul y z)
  have hb (rG : G → ZMod q) (rA : Input → ZMod q) (u : ShortTuple) (y : Domain) :
      ‖coefficient rG rA u * φ rG rA u y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hcoefficient rG rA u)).trans
      (hbound rG rA u y)
  simpa only [integral_const_mul] using
    allocatedJointLongForecast_residue_decoupling B U basis S lower width s sample q hsize hsmall
      (fun rG rA u y => coefficient rG rA u * φ rG rA u y) hmul hb

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "activeB" => (fun a : Active => B (Subtype.val a))
local notation "activeDegree" => (fun a : Active => degree (Subtype.val a))
local notation "Input" => PrincipalTupleIndex activeB activeDegree
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

local notation "sides" => allocatedPrincipalSides B U basis S
local notation "hSides" => allocatedPrincipalSides_pos B U basis S
local notation "ShortTuple" => PrincipalAxisTuples (α := Empty) short sides
local notation "FullInput" => PrincipalTupleIndex B degree
local notation "Original" => PrincipalIntegerTuples B degree Empty sides
local notation "Domain" => (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ))

theorem allocatedOriginalSample_residue_mixture_forecast_comparison
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hS : 2 ≤ S.value)
    (q : ℕ) [NeZero q] (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (coefficient : (FullInput → Option Empty → ZMod q) → ℂ)
    (hcoefficient : ∀ r, ‖coefficient r‖ ≤ 1)
    (φ : (FullInput → Option Empty → ZMod q) → ShortTuple → Domain → ℂ)
    {Kφ : ℝ≥0} (hφ : ∀ r u, LipschitzWith Kφ (φ r u))
    (hφone : ∀ r u y, ‖φ r u y‖ ≤ 1) :
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleLiftLip B U basis S
    let law := principalTupleWeights (α := Empty) B degree sides hSides
    let Pos := {r : FullInput → Option Empty → ZMod q //
      0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))}
    ‖(∫ z, law.complexMean (fun v => coefficient (principalResidueLabel q v) *
          φ (principalResidueLabel q v) (principalAxisRestrict short v)
          (z, allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1)
            sample (fun j => (((principalAxisRestrict (fun a => ¬short a) v) j none : ℤ) : ℝ) / S.value)))
          ∂canonicalZeroSpatialLaw (X := X) s root D W L) -
      ∑ r : Pos, (law.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r.val)) : ℂ) *
        coefficient r.val * (allocatedShortPrincipalResidueLaw B U basis S q r.val r.property).complexMean
          (fun u => ∫ y, φ r.val u y ∂realDensityMeasure volume (allocatedOriginalSampleForecastDensity (X := X)
            B U basis S s root D hp hW hL hB lower width sample))‖ ≤
      2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) := by
  classical
  intro lower width K law Pos
  let μ := canonicalZeroSpatialLaw (X := X) s root D W L
  let := canonicalZeroSpatialLaw_probability (X := X) s root D hp hW hL
  let F := allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1) sample
  let value := fun (z : (Σ _ : X, Unit ⊕ Empty) → ℝ) (r : FullInput → Option Empty → ZMod q)
    (v : Original) => φ r (principalAxisRestrict short v)
      (z, F (fun j => (((principalAxisRestrict (fun a => ¬short a) v) j none : ℤ) : ℝ) / S.value))
  have hint (r : FullInput → Option Empty → ZMod q) (v : Original) :
      Integrable (fun z => value z r v) μ := by
    have hm : Measurable (fun z => value z r v) :=
      (hφ r (principalAxisRestrict short v)).continuous.measurable.comp
        (measurable_id.prodMk measurable_const)
    exact ⟨hm.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall (fun z => hφone r _ _))⟩
  have hmean := law.integral_complexMean μ
    (fun z v => coefficient (principalResidueLabel q v) * value z (principalResidueLabel q v) v)
    (fun v => (hint (principalResidueLabel q v) v).const_mul _)
  simp only [integral_const_mul] at hmean
  rw [hmean]
  have hnonneg : 0 ≤ 2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
      ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) := by
    have hC := (scalarCubeGridBoundaryConstant_pos Empty).le
    positivity
  apply law.complexMean_positiveResidue_weighted_error (principalResidueLabel q)
    coefficient (fun r v => ∫ z, value z r v ∂μ) _ hnonneg (fun r => hcoefficient r.val)
  intro r
  rw [← (law.condition (Finset.univ.filter (fun y => principalResidueLabel q y = r.val))
    r.property).integral_complexMean μ (fun z v => value z r.val v) (hint r.val)]
  exact allocatedOriginalSample_conditional_forecast_comparison
    B U basis hR hσ S s root D hp hW hL hB hroot sample hs hS q (NeZero.pos q)
    r.val r.property hsize hsmall (φ r.val) (hφ r.val) (hφone r.val)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ContainedProgressionForecastDisintegration
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
variable (L H step : PrincipalTupleIndex B h → ℕ) (c : PrincipalTupleIndex B h → ℤ)
variable (hL : ∀ j, 0 < L j) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (L j : ℤ))

def progressionPrincipalResidue (q : ℕ)
    (r : PrincipalTupleIndex B h → Option α → ZMod q) :
    PrincipalTupleIndex B h → Option α → ZMod q :=
  fun j a => (if a = none then (c j : ZMod q) else 0) + (step j : ZMod q) * r j a

include hH hsubset in
 theorem containedProgressionTupleMap_residue_of_weight_ne_zero
    (q : ℕ) (y : PrincipalIntegerTuples B h α H)
    (hy : (principalTupleWeights B h H hH).weight y ≠ 0) :
    principalResidueLabel q (containedProgressionTupleMap B h L H step c hL hsubset y) =
      progressionPrincipalResidue B h step c q (principalResidueLabel q y) := by
  have hpos := lt_of_le_of_ne ((principalTupleWeights B h H hH).nonneg y) hy.symm
  funext j a
  have hj := FiniteProbabilityWeights.pi_weight_pos_component
    (fun j => integerScalarCubeWeights α (H j) (hH j)) y hpos j
  have hcube := (mem_integerScalarCubeSet (H j) (y j)).mp
    ((FiniteProbabilityWeights.condition_weight_pos_iff _ _ _ (y j)).mp hj).1
  change ((containedProgressionCubeMap α (L j) (H j) (step j) (c j) (hL j)
    (hsubset j) (y j) a : ℤ) : ZMod q) = _
  rw [containedProgressionCubeMap_value _ _ _ _ _ _ _ _ hcube]
  simp only [progressionPrincipalResidue, principalResidueLabel, Int.cast_add,
    Int.cast_mul, Int.cast_natCast, apply_ite, Int.cast_zero]

theorem containedProgressionForecast_indicator_disintegration
    {Z : Type*} [DecidableEq Z] (q : ℕ) [NeZero q]
    (F : PrincipalIntegerTuples B h α L → Z) (z : Z)
    (coefficient : (PrincipalTupleIndex B h → Option α → ZMod q) → ℂ) :
    let p := principalTupleWeights (α := α) B h H hH
    let map := containedProgressionTupleMap B h L H step c hL hsubset
    (p.fiberLaw map).complexMean (fun y => coefficient (principalResidueLabel q y) *
      (if F y = z then 1 else 0)) =
      ∑ r : {r : PrincipalTupleIndex B h → Option α → ZMod q //
          0 < p.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))},
        (p.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r.val)) : ℂ) *
          coefficient (progressionPrincipalResidue B h step c q r.val) *
          (((containedSupportedProgressionLaw B h L H step c hL hH hsubset q r.val r.property).toPMF.map
            F z).toReal : ℂ) := by
  intro p map
  rw [p.fiberLaw_complexMean]
  have hcongr : p.complexMean (fun y => coefficient (principalResidueLabel q (map y)) *
      (if F (map y) = z then 1 else 0)) =
      p.complexMean (fun y => coefficient (progressionPrincipalResidue B h step c q
        (principalResidueLabel q y)) * (if F (map y) = z then 1 else 0)) := by
    unfold FiniteProbabilityWeights.complexMean
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : p.weight y = 0
    · simp only [hy, Complex.ofReal_zero, zero_mul]
    · dsimp only [map]
      rw [containedProgressionTupleMap_residue_of_weight_ne_zero B h L H step c hL hH hsubset q y hy]
  have hd := forecastInactive_indicator_disintegration p (principalResidueLabel q)
    (fun y => F (map y)) z (fun r => coefficient (progressionPrincipalResidue B h step c q r))
  refine hcongr.trans (hd.trans ?_)
  apply Finset.sum_congr rfl
  intro r _
  have hm :
      (containedSupportedProgressionLaw B h L H step c hL hH hsubset q r.val r.property).toPMF.map F =
      (p.condition (Finset.univ.filter (fun y => principalResidueLabel q y = r.val)) r.property).toPMF.map
        (fun y => F (map y)) := by
    rw [containedSupportedProgressionLaw, FiniteProbabilityWeights.toPMF_fiberLaw, PMF.map_comp]
    rfl
  rw [hm]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastInactiveFixedProduct
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (j : Fin m) (i : Fin (n j)) (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hsize : ∀ (a : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)),
  (Fintype.card α + 1) * q ≤ allocatedPrincipalSides B U b S ⟨⟨j, Sum.inr i⟩, a, v⟩)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

local notation "height" => basisAxisScale (b j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "cost" => (2 : ℝ) ^ (degree + 1)
local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "constantRadius" => 2 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) + 1)
local notation "source" => allocatedLocalResidueSources B U b S j i q hq r hsize
local notation "torus" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 2
local notation "radius" => blockJetScaleBound (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1
local notation "constantLaw" => allocatedLayerIntegerPMFs B U b hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

variable (rows : Finset (Finset α)) (P ε : ℝ)

local notation "bias" => uniformBlockRetainedBias (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows) ε
local notation "sizeBound" => uniformSpectrumSizeConstant (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows) /
  ε ^ max (majorArcSpectrumExponent (Fin.val j) (Finset.card rows)) (majorArcLengthExponent (Fin.val j) * (degree * Finset.card rows))
local notation "cap" => uniformSpectrumAbsoluteCap (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows)
local notation "periodBound" => uniformCharacterDenominatorBound (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows) bias
local notation "frequencyBound" => 2 * majorArcCoverConstant (Fin.val j) (Finset.card rows) P ((torus : ℝ) * cost) /
  bias ^ majorArcCoverExponent (Fin.val j) (Finset.card rows)
local notation "freq" => Real.toNNReal frequencyBound
local notation "supportRadius" => (Finset.card rows : ℝ) * (radius + constantRadius)

include hq hsize in
theorem exists_forecastInactive_fixed_site_expansion
    [Nonempty (B ⟨j, Sum.inr i⟩)]
    (hgamma : gamma ≤ 1) (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (c : ℤ)
    (hc : (constantLaw) c ≠ 0)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    {δ Q : ℝ} (hδ : 0 < δ) (hQ : 0 ≤ Q)
    (hHQ : supportRadius + 1 / 4 ≤ Real.exp Q) (hδQ : (δ / (cap + 1))⁻¹ ≤ Real.exp Q)
    (hLQ : ((CircleFourier.characterLipConstant * (rows.card * freq) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q) :
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds
        (sizeBound * Real.exp (Fintype.card (Finset α) * (4 * Q + 8)))
        periodBound
        (cap * Real.exp (Fintype.card (Finset α) * (4 * Q + 8) + Q))
        (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4) (supportRadius + 1 / 4) ∧
      ∀ (y : Finset α → ℤ),
        (∀ t ∉ rows, booleanCoefficient y t = 0) →
        ‖(((scale : ℝ) ^ rows.card *
          (allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i rows
            (fun t => booleanCoefficient (fun _ : Finset α => c) t)
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval scale y‖ ≤ ε + δ := by
  let : NeZero scale := ⟨(allocatedPrincipalGridScale_pos_of_radius B U b hR j i).ne'⟩
  obtain ⟨F, hcard, hcap, hchar, hpoint⟩ := exists_forecastInactive_fixed_spectrum
    B U b S j i q hq r hsize hR hσ hgamma hsmall hlarge hcell A hA P ε hP hε hε1 rows hrows hB
  have hmodes : ∀ k : rows → Fin (torus * scale), ∃ (d : ℕ) (a : rows → ℤ) (ω : rows → ℝ),
      0 < d ∧ (k ∈ F → (d : ℝ) ≤ periodBound ∧ (∀ t, |ω t| ≤ frequencyBound) ∧
        ∀ t, ((k t).val : ℝ) / (torus * scale) = (a t : ℝ) / d + ω t / scale) := by
    intro k
    by_cases hk : k ∈ F
    · obtain ⟨d, hd, hdb, a, ω, hω, he⟩ := hchar k hk
      exact ⟨d, a, ω, hd, fun _ => ⟨hdb, hω, he⟩⟩
    · exact ⟨1, fun _ => 0, fun _ => 0, zero_lt_one, fun h => False.elim (hk h)⟩
  choose D a ω hD hmodes using hmodes
  let : ∀ k, NeZero (D k) := fun k => ⟨(hD k).ne'⟩
  have hscale : ((scale : ℝ) / (torus * scale)) ^ rows.card ≤ 1 :=
    grid_scale_factor_le_one _ _ _ (blockTorusFactor_pos _ _ _ _) (allocatedPrincipalGridScale_pos_of_radius B U b hR j i)
  have hsupport : 0 ≤ supportRadius := mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (blockJetScaleBound_nonneg _ _ _ zero_le_one) (by positivity))
  obtain ⟨N, _, hNcard, β, f, hβ, hf, hLf, he⟩ := exists_weightedCube_plateau_site_approximation source
    (PMF.pure c) (allocatedPrincipalGridScale_pos_of_radius B U b hR j i) radius rows F D a ω
    (fun k hk => by simpa only [Nat.cast_mul] using (hmodes k hk).2.2)
    (fun c t => booleanCoefficient (fun _ : Finset α => c) t)
    (by simpa only [Nat.cast_mul] using hscale) hcap freq
    (fun k hk t => ((hmodes k hk).2.1 t).trans (Real.le_coe_toNNReal _))
    (show 0 < supportRadius + 1 / 4 by linarith only [hsupport]) hδ hQ hHQ hδQ hLQ
  let e : ScalarSiteExpansion.{uα,uα} (Finset α) :=
    { Term := PlateauSiteIndex α F N
      period := fun k => D k.1
      coefficient := β
      factor := fun k u v z => scalarSupportPlateau supportRadius z * f k u v z }
  refine ⟨e, ⟨?_, ?_, ?_, hβ, ?_, ?_, ?_⟩, ?_⟩
  · exact hNcard.trans (mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _))
  · exact fun k => hD k.1
  · exact fun k => (hmodes k.1 k.1.property).1
  · intro k u v z
    change ‖scalarSupportPlateau supportRadius z * f k u v z‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul (scalarSupportPlateau_norm _ _) (hf k u v z)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · intro k u v
    exact scalarSupportPlateau_mul_lipschitz supportRadius (f k u v) (hLf k u v) (hf k u v)
  · intro k u v z hz
    change scalarSupportPlateau supportRadius z * f k u v z = 0
    rw [scalarSupportPlateau_zero hz, zero_mul]
  · intro y hy
    let target : ℂ := (((scale : ℝ) ^ rows.card *
      (allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i rows
            (fun t => booleanCoefficient (fun _ : Finset α => c) t)
        (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ)
    let x₀ : G → IntegerScalarCubeBox α S.value := fun _ _ =>
      ⟨0, Finset.mem_Ico.mpr ⟨by omega, by exact_mod_cast S.positive⟩⟩
    have hkeep : target ≠ 0 → ∀ u, scalarSupportPlateau supportRadius ((y u : ℝ) / scale) = 1 := by
      intro htarget u
      have hmass : allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i rows
            (fun t => booleanCoefficient (fun _ : Finset α => c) t)
          (fun t => booleanCoefficient y t) ≠ 0 := by
        intro hz
        apply htarget
        simp only [target, hz, ENNReal.toReal_zero, mul_zero, Complex.ofReal_zero]
      have hmixed : allocatedSupportedPhysicalGridPMF B U b hR hσ S q r hcell j i rows x₀
          (fun t => booleanCoefficient y t) ≠ 0 := by
        unfold allocatedSupportedPhysicalGridPMF
        rw [allocatedSupportedResidueJetPMF_constant_mixture B U b hR hσ S q r hcell j i hgrid rows x₀]
        exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨c, hc, hmass⟩
      exact scalarSupportPlateau_one hsupport
        (allocatedInactiveNaturalSites_bound B U b S j i q hq r hsize hR hσ
          hgamma hsmall hlarge hcell hgrid rows hrows x₀ y hy hmixed u)
    apply finite_site_cutoff_error target β
      (fun k u => f k u (y u : ZMod (D k.1)) ((y u : ℝ) / scale))
      (fun u => scalarSupportPlateau supportRadius ((y u : ℝ) / scale))
      (show 0 ≤ ε + δ by positivity) (fun u => scalarSupportPlateau_norm _ _) hkeep
    intro hcut
    have hsite := he y (fun u => (scalarSupportPlateau_support _ _ (hcut u)).le)
    have hp := hpoint (fun t => booleanCoefficient (fun _ : Finset α => c) t)
      (fun t => booleanCoefficient y t)
    simp only [PMF.toMeasure_pure, MeasureTheory.integral_dirac] at hsite
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hp hsite)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (j : Fin m) (i : Fin (n j)) (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

local notation "height" => basisAxisScale (b j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "cost" => (2 : ℝ) ^ (degree + 1)
local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i
local notation "constantRadius" => 2 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) + 1)
local notation "torus" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 2
local notation "radius" => blockJetScaleBound (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1
local notation "constantLaw" => allocatedLayerIntegerPMFs B U b hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

variable (rows : Finset (Finset α)) (P ε : ℝ)

local notation "bias" => uniformBlockRetainedBias (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows) ε
local notation "sizeBound" => uniformSpectrumSizeConstant (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows) /
  ε ^ max (majorArcSpectrumExponent (Fin.val j) (Finset.card rows)) (majorArcLengthExponent (Fin.val j) * (degree * Finset.card rows))
local notation "cap" => uniformSpectrumAbsoluteCap (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows)
local notation "periodBound" => uniformCharacterDenominatorBound (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows) bias
local notation "frequencyBound" => 2 * majorArcCoverConstant (Fin.val j) (Finset.card rows) P ((torus : ℝ) * cost) /
  bias ^ majorArcCoverExponent (Fin.val j) (Finset.card rows)
local notation "freq" => Real.toNNReal frequencyBound
local notation "supportRadius" => (Finset.card rows : ℝ) * (radius + constantRadius)

local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "smallHeight" => (4 * (2 * ((Fintype.card α + 1) * q)) ^ degree : ℕ)
local notation "Slots" => BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree
local notation "shortRadius" => (Finset.card rows : ℝ) * ((Fintype.card Slots : ℝ) *
  ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ degree) *
    (8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) + 1)))
local notation "commonRadius" => max supportRadius shortRadius + 1 / 4

include hq in
theorem exists_forecastInactive_fixed_site_all_cases
    [Nonempty (B ⟨j, Sum.inr i⟩)]
    (hsize : (Fintype.card α + 1) * q ≤ S.value) (hgamma : gamma ≤ 1)
    (hsmall : height ≤ S.value ^ degree)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (c : ℤ) (hc : (constantLaw) c ≠ 0)
    (hσ1 : σ j ≤ 1) (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    {δ Q : ℝ} (hδ : 0 < δ) (hQ : 0 ≤ Q)
    (hHQ : commonRadius ≤ Real.exp Q) (hδQ : (δ / (cap + 1))⁻¹ ≤ Real.exp Q)
    (hLQ : ((CircleFourier.characterLipConstant * (rows.card * freq) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q)
    (hshortCap : (smallHeight : ℝ) ^ rows.card ≤ Real.exp Q)
    (hshortLip : ((rows.card * (2 * (smallHeight : ℝ≥0) ^ 2) * (smallHeight : ℝ≥0) ^ rows.card) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q)
    (hshortError : δ⁻¹ ≤ Real.exp Q) :
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds
        (max (sizeBound * Real.exp (Fintype.card (Finset α) * (4 * Q + 8)))
          (Real.exp (Fintype.card (Finset α) * (4 * Q + 8))))
        (max periodBound 1)
        (max (cap * Real.exp (Fintype.card (Finset α) * (4 * Q + 8) + Q))
          (Real.exp (Fintype.card (Finset α) * (4 * Q + 8) + Q)))
        (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4) commonRadius ∧
      ∀ (y : Finset α → ℤ),
        (∀ t ∉ rows, booleanCoefficient y t = 0) →
        ‖(((scale : ℝ) ^ rows.card *
          (allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i rows
            (fun t => booleanCoefficient (fun _ : Finset α => c) t)
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval scale y‖ ≤ ε + δ := by
  rcases allocatedGridSide_natural_normalizable_or_bounded B U b hR S q j i hq hsize hgamma with hl | hs
  · obtain ⟨e, he, herr⟩ := exists_forecastInactive_fixed_site_expansion B U b S j i q hq r hl.2
      hR hσ rows P ε hgamma hsmall hl.1 hcell hgrid c hc A hA hP hε hε1 hrows hB hδ hQ
      ((add_le_add (le_max_left supportRadius shortRadius) (le_refl (1 / 4 : ℝ))).trans hHQ) hδQ hLQ
    exact ⟨e, he.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) le_rfl
      (add_le_add (le_max_left _ _) (le_refl (1 / 4 : ℝ))), herr⟩
  · obtain ⟨e, he, herr⟩ := exists_forecastInactive_fixed_bounded_site_expansion B U b hR hσ S q r hcell j i
      hσ1 hgrid c hc rows hs hδ hQ
      ((add_le_add (le_max_right supportRadius shortRadius) (le_refl (1 / 4 : ℝ))).trans hHQ)
      hshortCap hshortLip hshortError
    refine ⟨e, he.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) le_rfl
      (add_le_add (le_max_right _ _) (le_refl (1 / 4 : ℝ))), ?_⟩
    intro y hy
    exact (herr y hy).trans (le_add_of_nonneg_left hε.le)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

universe uα

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (rowSets : Fin m → Finset (Finset α))
variable (j : Fin m) (i : Fin (n j)) (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)

local notation "degree" => Fin.val j + 1
local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

include hq in
theorem exists_forecastInactive_fixed_budgeted_site
    [Nonempty (B ⟨j, Sum.inr i⟩)] {D P p v ε E : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B α (fun a => (rowSets a : Type _)) D)
    (hα : Fintype.card α ≤ m + 1) (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hPp : P ≤ Real.exp p) (hqv : (q : ℝ) ≤ Real.exp v)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hE : 0 ≤ E) (hεE : ε⁻¹ ≤ Real.exp E)
    (hsize : (Fintype.card α + 1) * q ≤ S.value) (hgamma : gamma ≤ 1)
    (hsmall : basisAxisScale (b j) i ≤ S.value ^ degree)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (c : ℤ) (hc : allocatedLayerIntegerPMFs B U b hR hσ S j i
      (principalCoefficientChoice (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ none) c ≠ 0)
    (hσ1 : σ j ≤ 1) (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hprimitive : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hrows : ∀ t ∈ rowSets j, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val (rowSets j).card (degree * (rowSets j).card) ≤
      Fintype.card (B ⟨j, Sum.inr i⟩)) :
    let O := allocatedInactiveSiteOutputLog m D p v E
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds (Real.exp O) (Real.exp O) (Real.exp O) ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D)) ∧
      ∀ (y : Finset α → ℤ),
        (∀ t ∉ rowSets j, booleanCoefficient y t = 0) →
        ‖(((scale : ℝ) ^ (rowSets j).card *
          (allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i (rowSets j)
            (fun t => booleanCoefficient (fun _ : Finset α => c) t)
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval scale y‖ ≤ 2 * ε := by
  have hQ := (allocatedInactiveSiteBudgetLog_bounds m hD.nonneg hp hv hE).1
  obtain ⟨hHQ, hεQ, hLQ, hshortCap, hshortLip, herror⟩ :=
    allocatedInactiveSite_construction_bounds B rowSets hD hα hP hp hv hPp hε hε1 hE hεE q hqv ⟨j, i⟩
  obtain ⟨e, he, herr⟩ := exists_forecastInactive_fixed_site_all_cases
    B U b S j i q hq r hR hσ (rowSets j) P ε hsize hgamma hsmall hcell hgrid c hc hσ1 A hA
    hprimitive hε hε1 hrows hB hε hQ hHQ hεQ hLQ hshortCap hshortLip herror
  obtain ⟨hT, hperiod, hC, hL⟩ := allocatedInactiveSite_output_bounds B rowSets hD hα hP hp hv hPp
    hε hε1 hE hεE ⟨j, i⟩
  refine ⟨e, he.mono hT hperiod hC ?_ (allocatedInactiveSiteRadius_exp_bound B rowSets hD ⟨j, i⟩), ?_⟩
  · exact_mod_cast hL
  · intro y hy
    simpa only [two_mul] using herr y hy

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type} [Fintype α] [DecidableEq α]
variable (j : Fin m) (i : Fin (n j)) (q : ℕ) (hq : 0 < q)
variable (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

local notation "height" => basisAxisScale (b j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "cost" => (2 : ℝ) ^ (degree + 1)
local notation "scale" => allocatedPrincipalGridScale (G := G) B U b (R := R) j i
local notation "torus" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 2
local notation "radius" => blockJetScaleBound (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1
variable (rows : Finset (Finset α)) (P ε : ℝ)

local notation "cap" => uniformSpectrumAbsoluteCap (Fin.val j) (Finset.card rows) (degree * Finset.card rows) P
  ((torus : ℝ) * cost) (((torus : ℝ) * cost) ^ Finset.card rows)
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
local notation "smallHeight" => (4 * (2 * ((Fintype.card α + 1) * q)) ^ degree : ℕ)
include hq in
theorem forecastInactiveFixed_normalized_norm_le
    [Nonempty (B ⟨j, Sum.inr i⟩)]
    (hsize : (Fintype.card α + 1) * q ≤ S.value) (hgamma : gamma ≤ 1)
    (hsmall : height ≤ S.value ^ degree)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (shift z : rows → ℤ) :
    ‖(((scale : ℝ) ^ rows.card *
      (allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i rows shift z).toReal : ℝ) : ℂ)‖ ≤
      max (cap + 1) ((smallHeight : ℝ) ^ rows.card) := by
  let : NeZero scale := ⟨(allocatedPrincipalGridScale_pos_of_radius B U b hR j i).ne'⟩
  rcases allocatedGridSide_natural_normalizable_or_bounded B U b hR S q j i hq hsize hgamma with hl | hs
  · obtain ⟨F, _, hcap, _, he⟩ := exists_forecastInactive_fixed_spectrum B U b S j i q hq r hl.2
      hR hσ hgamma hsmall hl.1 hcell A hA P 1 hP zero_lt_one le_rfl rows hrows hB
    let source := allocatedLocalResidueSources B U b S j i q hq r hl.2
    have hscale : ((scale : ℝ) / ((torus * scale : ℕ) : ℝ)) ^ rows.card ≤ 1 := by
      rw [Nat.cast_mul]
      exact grid_scale_factor_le_one _ _ _ (blockTorusFactor_pos _ _ _ _)
        (allocatedPrincipalGridScale_pos_of_radius B U b hR j i)
    have hb := weightedCubePlateauApproximation_norm_le (K := scale) source radius rows shift z F hscale hcap
    have ht := norm_sub_le_norm_sub_add_norm_sub
      ((((scale : ℝ) ^ rows.card *
        (allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i rows shift z).toReal : ℝ) : ℂ))
      (weightedCubePlateauApproximation source scale radius rows shift z F) 0
    simp only [sub_zero] at ht
    exact ((ht.trans (add_le_add (he shift z) hb)).trans_eq (add_comm 1 cap)).trans (le_max_left _ _)
  · have hp : (allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i rows shift z).toReal ≤ 1 := by
      exact (ENNReal.toReal_mono (by simp) (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) ENNReal.toReal_nonneg)]
    exact ((mul_le_of_le_one_right (pow_nonneg (Nat.cast_nonneg _) _) hp).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs) _)).trans (le_max_right _ _)

variable (rowSets : Fin m → Finset (Finset α))

include hq in
theorem forecastInactiveFixed_norm_exp_bound
    [Nonempty (B ⟨j, Sum.inr i⟩)] {D P p v : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B α (fun a => (rowSets a : Type _)) D)
    (hα : Fintype.card α ≤ m + 1) (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hPp : P ≤ Real.exp p) (hqv : (q : ℝ) ≤ Real.exp v)
    (hsize : (Fintype.card α + 1) * q ≤ S.value) (hgamma : gamma ≤ 1)
    (hsmall : basisAxisScale (b j) i ≤ S.value ^ degree)
    (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hprimitive : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hrows : ∀ t ∈ rowSets j, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val (rowSets j).card (degree * (rowSets j).card) ≤
      Fintype.card (B ⟨j, Sum.inr i⟩))
    (shift z : rowSets j → ℤ) :
    ‖(((scale : ℝ) ^ (rowSets j).card *
      (allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i (rowSets j) shift z).toReal : ℝ) : ℂ)‖ ≤
      Real.exp (allocatedInactivePointCapLog m D p v) := by
  have hb := forecastInactiveFixed_normalized_norm_le B U b S j i q hq r hR hσ
    (rowSets j) P hsize hgamma hsmall hcell A hA hprimitive hrows hB shift z
  have hs := allocatedInactiveSpectrum_exp_bounds B rowSets hD hα hP hp hPp
    (by norm_num : (0 : ℝ) < 1) (le_refl (1 : ℝ)) (le_refl (0 : ℝ))
    (by norm_num : (1 : ℝ)⁻¹ ≤ Real.exp 0) ⟨j, i⟩
  have hrow : ((rowSets j).card : ℝ) ≤ D := by simpa only [Fintype.card_coe] using hD.rows j
  have hshort := inactiveNaturalShortResources_exp_bounds (Fintype.card α) (j.val + 1) q
    (rowSets j).card hD.nonneg hv hD.cube (hD.layer_degree B j) hrow hqv
  have hC := allocatedInactiveSpectrumLog_nonneg m hD.nonneg hp (le_refl (0 : ℝ))
  have hN := (inactiveShortLogs_nonneg hD.nonneg hv).2.1
  apply hb.trans
  apply max_le
  · exact hs.1.trans (Real.exp_le_exp.mpr (by unfold allocatedInactivePointCapLog; linarith only [hN]))
  · exact hshort.1.trans (Real.exp_le_exp.mpr (by unfold allocatedInactivePointCapLog; linarith only [hC]))

theorem forecastInactive_fixed_zero_axis_norm_le
    (j : Fin m) (i : Fin (n j)) (q : ℕ) (hq : 0 < q)
    [Nonempty (B ⟨j, Sum.inr i⟩)]
    (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q)
    {D P p v : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hPp : P ≤ Real.exp p) (hqv : (q : ℝ) ≤ Real.exp v)
    (hsize : q ≤ S.value) (hR1 : R j ≤ 1)
    (hsmall : basisAxisScale (b j) i ≤ S.value ^ (j.val + 1))
    (hcell : 0 < (principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hprimitive : scalarCubePrimitiveEnvelope Empty A 1 0 q ≤ P)
    (hB : uniformSpectrumBlockCount j.val 1 (j.val + 1) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (c z : ℤ) :
    ‖(((allocatedPrincipalGridScale (G := G) B U b (R := R) j i : ℝ) *
      (allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i Finset.univ (fun _ => c)
        (fun _ => z)).toReal : ℝ) : ℂ)‖ ≤
      Real.exp (allocatedInactivePointCapLog m D p v) := by
  have hγ : principalProfileSize (R j)
      (layerIntegerPrincipalSlots (G := G) B j i).card ≤ 1 := by
    unfold principalProfileSize
    apply (div_le_one (by positivity)).mpr
    have hslots : (0 : ℝ) ≤ (layerIntegerPrincipalSlots (G := G) B j i).card := Nat.cast_nonneg _
    linarith only [hR1, hslots]
  have hrows (t : Finset Empty) (_ : t ∈ (Finset.univ : Finset (Finset Empty))) :
      t.card ≤ j.val + 1 := by
    have ht : t = ∅ := Subsingleton.elim _ _
    simp only [ht, Finset.card_empty]
    omega
  have hB' : uniformSpectrumBlockCount j.val
      (Finset.univ : Finset (Finset Empty)).card
      ((j.val + 1) * (Finset.univ : Finset (Finset Empty)).card) ≤
      Fintype.card (B ⟨j, Sum.inr i⟩) := by simpa using hB
  have hz := forecastInactiveFixed_norm_exp_bound
    B U b S j i q hq r hR hσ (fun _ => (Finset.univ : Finset (Finset Empty))) hD (by simp) hP hp hv hPp hqv
    (by simpa using hsize) hγ hsmall hcell A hA hprimitive hrows hB' (fun _ => c) (fun _ => z)
  simpa only [Finset.card_univ, Fintype.card_finset, Fintype.card_empty, pow_zero,
    pow_one] using hz

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

theorem exists_forecastInactive_fixed_zero_axis_site
    (j : Fin m) (i : Fin (n j)) (q : ℕ) (hq : 0 < q)
    [Nonempty (B ⟨j, Sum.inr i⟩)]
    (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q)
    {D P p v ε E : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hPp : P ≤ Real.exp p) (hqv : (q : ℝ) ≤ Real.exp v)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hE : 0 ≤ E) (hεE : ε⁻¹ ≤ Real.exp E)
    (hsize : q ≤ S.value) (hR1 : R j ≤ 1)
    (hsmall : basisAxisScale (b j) i ≤ S.value ^ (j.val + 1))
    (hcell : 0 < (principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : allocatedGridAxis (I := I) U b S.value ⟨j, Sum.inr i⟩)
    (c : ℤ) (hc : allocatedLayerIntegerPMFs B U b hR hσ S j i
      (principalCoefficientChoice (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ none) c ≠ 0)
    (hσ1 : σ j ≤ 1) (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hprimitive : scalarCubePrimitiveEnvelope Empty A 1 0 q ≤ P)
    (hB : uniformSpectrumBlockCount j.val 1 (j.val + 1) ≤ Fintype.card (B ⟨j, Sum.inr i⟩)) :
    let scale := allocatedPrincipalGridScale (G := G) B U b (R := R) j i
    let O := allocatedInactiveSiteOutputLog m D p v E
    ∃ e : ScalarSiteExpansion.{0,0} (Finset Empty),
      e.Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D)) ∧
      ∀ (z : ℤ),
        ‖(((scale : ℝ) *
          (allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell j i Finset.univ
            (fun _ => c)
            (fun _ => z)).toReal : ℝ) : ℂ) - e.integerEval scale (fun _ => z)‖ ≤ 2 * ε := by
  dsimp only
  have hγ : principalProfileSize (R j)
      (layerIntegerPrincipalSlots (G := G) B j i).card ≤ 1 := by
    unfold principalProfileSize
    apply (div_le_one (by positivity)).mpr
    have hslots : (0 : ℝ) ≤ (layerIntegerPrincipalSlots (G := G) B j i).card := Nat.cast_nonneg _
    linarith only [hR1, hslots]
  have hrows (t : Finset Empty) (_ : t ∈ (Finset.univ : Finset (Finset Empty))) :
      t.card ≤ j.val + 1 := by
    have ht : t = ∅ := Subsingleton.elim _ _
    simp only [ht, Finset.card_empty]
    omega
  have hB' : uniformSpectrumBlockCount j.val
      (Finset.univ : Finset (Finset Empty)).card
      ((j.val + 1) * (Finset.univ : Finset (Finset Empty)).card) ≤
      Fintype.card (B ⟨j, Sum.inr i⟩) := by simpa using hB
  obtain ⟨e, he, herr⟩ := exists_forecastInactive_fixed_budgeted_site
    B U b S hR hσ (fun _ => (Finset.univ : Finset (Finset Empty)))
    j i q hq r hD (by simp) hP hp hv hPp hqv hε hε1 hE hεE
    (by simpa using hsize) hγ hsmall hcell hgrid c hc hσ1 A hA hprimitive hrows hB'
  refine ⟨e, he, ?_⟩
  intro z
  have hconst (t : Finset Empty) : booleanCoefficient (fun _ : Finset Empty => z) t = z := by
    simp only [booleanCoefficient_const, (Subsingleton.elim t ∅ : t = ∅), ↓reduceIte]
  have hz := herr (fun _ => z) (by
    intro t ht
    exact (ht (Finset.mem_univ t)).elim)
  have hcconst (t : Finset Empty) : booleanCoefficient (fun _ : Finset Empty => c) t = c := by
    simp only [booleanCoefficient_const, (Subsingleton.elim t ∅ : t = ∅), ↓reduceIte]
  simpa only [hconst, hcconst, Finset.card_univ, Fintype.card_finset, Fintype.card_empty, pow_zero,
    pow_one] using hz

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

theorem exists_forecastInactive_fixed_product_site
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    [∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]
    (q : ℕ) (hq : 0 < q)
    (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q)
    {D P p v δ E : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hPp : P ≤ Real.exp p) (hqv : (q : ℝ) ≤ Real.exp v)
    (hδ : 0 < δ) (hE : 0 ≤ E)
    (hδE : δ⁻¹ ≤ Real.exp E)
    (hsize : q ≤ S.value) (hR1 : ∀ a, R (selected a).1 ≤ 1)
    (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hcell : 0 < (principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (hgrid : ∀ a, allocatedGridAxis (I := I) U b S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (c : A → ℤ)
    (hc : ∀ a, allocatedLayerIntegerPMFs B U b hR hσ S (selected a).1 (selected a).2
      (principalCoefficientChoice (G := G) (layerSamplerDegree I n)
        ⟨(selected a).1, Sum.inr (selected a).2⟩ none) (c a) ≠ 0)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 q ≤ P)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) :
    let scale := fun a => allocatedPrincipalGridScale (G := G) B U b (R := R)
      (selected a).1 (selected a).2
    let O := allocatedInactiveJointSiteLog m D p v E
    ∃ e : A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ a, (e a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      ∀ (z : A → ℤ),
        ‖(((∏ a, (scale a : ℝ)) *
          (dependentProductPMF (fun a => allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell
            (selected a).1 (selected a).2 (Finset.univ : Finset (Finset Empty)) (fun _ => c a))
            (fun a _ => z a)).toReal : ℝ) : ℂ) -
          siteFamilyEval e (fun _ => z) (fun _ a => (z a : ℝ) / scale a)‖ ≤ δ := by
  dsimp only
  let cap := Real.exp (allocatedInactivePointCapLog m D p v)
  let ε := uniformProductAccuracy (Fintype.card A) cap δ / 2
  obtain ⟨hτ, hτ1, _⟩ := uniformProductAccuracy_spec (Fintype.card A)
    (Real.exp_nonneg (allocatedInactivePointCapLog m D p v)) hδ
  have hε : 0 < ε := half_pos hτ
  have hε1 : ε ≤ 1 := by dsimp only [ε, cap]; linarith
  have hcount : (Fintype.card A : ℝ) ≤ D :=
    (Nat.cast_le.mpr (Fintype.card_le_of_injective selected hselected)).trans
      (allocatedIntegerAxes_card_le B (fun _ => (Finset.univ : Finset (Finset Empty))) hD)
  have hcapLog := allocatedInactivePointCapLog_nonneg m hD.nonneg hp hv
  have hτinv := uniformProductAccuracy_inverse_exp_bound (Fintype.card A)
    (Real.exp_nonneg _) hδ hD.nonneg hcapLog hE hcount (le_refl cap) hδE
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hεinv : ε⁻¹ ≤ Real.exp (allocatedInactiveJointAccuracyLog m D p v E) := by
    dsimp only [ε]
    rw [inv_div, div_eq_mul_inv]
    have hb := (mul_le_mul htwo hτinv (inv_nonneg.mpr hτ.le) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm
    exact hb.trans_eq (by unfold allocatedInactiveJointAccuracyLog; congr 1; ring)
  have hprecision := (allocatedInactiveJointLogs_nonneg m hD.nonneg hp hv hE).1
  have heach (a : A) := exists_forecastInactive_fixed_zero_axis_site B U b S hR hσ
    (selected a).1 (selected a).2 q hq r hD hP hp hv hPp hqv hε hε1 hprecision
    hεinv hsize (hR1 a) (hsmall a) hcell (hgrid a) (c a) (hc a) (hσ1 a) L hL hprimitive (hB a)
  choose e he herr using heach
  refine ⟨e, he, ?_⟩
  intro z
  let scale := fun a => allocatedPrincipalGridScale (G := G) B U b (R := R)
    (selected a).1 (selected a).2
  let g (a : A) : ℂ := (((scale a : ℝ) *
    (allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell
      (selected a).1 (selected a).2 (Finset.univ : Finset (Finset Empty)) (fun _ => c a) (fun _ => z a)).toReal : ℝ) : ℂ)
  have hg (a : A) : ‖g a‖ ≤ cap := forecastInactive_fixed_zero_axis_norm_le
    B U b S hR hσ (selected a).1 (selected a).2 q hq r hD hP hp hv hPp hqv
    hsize (hR1 a) (hsmall a) hcell L hL hprimitive (hB a) (c a) (z a)
  have herr' (a : A) :
      ‖g a - (e a).eval (fun _ => z a) (fun _ => (z a : ℝ) / scale a)‖ ≤
      uniformProductAccuracy (Fintype.card A) cap δ := by
    simpa only [ScalarSiteExpansion.integerEval, ε, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      using herr a (z a)
  have hp' := siteFamily_approximation e (fun _ => z)
    (fun _ a => (z a : ℝ) / scale a) g (Fintype.card A) le_rfl
    (Real.exp_nonneg _) hδ hg herr'
  have hj : (((∏ a, (scale a : ℝ)) *
      (dependentProductPMF (fun a => allocatedSupportedResidueJetPMF B U b hR hσ S q r hcell
        (selected a).1 (selected a).2 (Finset.univ : Finset (Finset Empty)) (fun _ => c a))
        (fun a _ => z a)).toReal : ℝ) : ℂ) = ∏ a, g a := by
    rw [dependentProductPMF_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib,
      Complex.ofReal_prod]
  rw [hj]
  exact hp'

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ForecastInactiveAffineIntervalFixedResidueSite
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

attribute [local instance] ScalarSiteExpansion.termFinite

noncomputable def forecastInactiveFixedOutput
    (selected : A → Σ j : Fin m, Fin (n j))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (x : G → IntegerScalarCubeBox Empty S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U b S)) :
    A → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ := fun a =>
  boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y)
    (allocatedPhysicalCubeDirections B U b S x y) ((selected a).1.val + 1)
    (fun t : (Finset.univ : Finset (Finset Empty)) => (t : Finset Empty)) *ᵥ c a

theorem exists_forecastInactive_fixed_residue_site
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    [∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]
    (q : ℕ) [NeZero q]
    (coefficient : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q) → ℂ)
    (hcoefficient : ∀ r, ‖coefficient r‖ ≤ 1)
    {D P p v δ E : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hPp : P ≤ Real.exp p) (hqv : (q : ℝ) ≤ Real.exp v)
    (hδ : 0 < δ) (hE : 0 ≤ E)
    (hδE : δ⁻¹ ≤ Real.exp E)
    (hsize : q ≤ S.value) (hR1 : ∀ a, R (selected a).1 ≤ 1)
    (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hgrid : ∀ a, allocatedGridAxis (I := I) U b S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S
      (selected a).1 (selected a).2 d).support)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 q ≤ P)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let Pos := {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q //
      0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))}
    let scale := fun a => allocatedPrincipalGridScale (G := G) B U b (R := R)
      (selected a).1 (selected a).2
    let O := allocatedInactiveJointSiteLog m D p v E
    ∃ e : Pos → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ r a, (e r a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      (∑ t : Σ r, ∀ a, (e r a).Term, ‖forecastSiteMixtureCoefficient e
        (fun r => (law.mass (Finset.univ.filter
          (fun y => principalResidueLabel q y = r.val)) : ℂ) * coefficient r.val) t‖)
        ≤ Real.exp (Fintype.card A * O) ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ),
        ‖((∏ a, (scale a : ℝ)) : ℂ) *
          law.complexMean (fun y => coefficient (principalResidueLabel q y) *
            (if forecastInactiveFixedOutput B U b S selected c x y = (fun a _ => z a)
              then (1 : ℂ) else 0)) -
          (∑ r : Pos, (law.mass (Finset.univ.filter
            (fun y => principalResidueLabel q y = r.val)) : ℂ) * coefficient r.val *
            siteFamilyEval (e r) (fun _ => z) (fun _ a => (z a : ℝ) / scale a))‖ ≤ δ := by
  intro law Pos scale O
  let c₀ (a : A) := c a (constantCoefficientSlot _ _)
  have hc₀ (a : A) : allocatedLayerIntegerPMFs B U b hR hσ S (selected a).1 (selected a).2
      (principalCoefficientChoice (G := G) (layerSamplerDegree I n)
        ⟨(selected a).1, Sum.inr (selected a).2⟩ none) (c₀ a) ≠ 0 := by
    exact hc a _
  have heach (r : Pos) := exists_forecastInactive_fixed_product_site B U b S hR hσ
    selected hselected q (NeZero.pos q) r.val hD hP hp hv hPp hqv hδ hE hδE
    hsize hR1 hsmall r.property hgrid c₀ hc₀ hσ1 L hL hprimitive hB
  choose e he herr using heach
  have hmass : (∑ r : Pos, law.mass (Finset.univ.filter
      (fun y => principalResidueLabel q y = r.val))) ≤ 1 :=
    (forecastInactive_positiveResidue_mass_sum law (principalResidueLabel q)).le
  let w (r : Pos) := law.mass (Finset.univ.filter
    (fun y => principalResidueLabel q y = r.val))
  have hw (r : Pos) : 0 ≤ w r := law.mass_nonneg _
  refine ⟨e, he, ?_, ?_⟩
  · have hm := forecastSiteMixture_weighted_mass e he
      (fun _ => Real.exp_nonneg O) w (fun r => coefficient r.val) hw hmass
      (fun r => hcoefficient r.val)
    simpa only [Finset.prod_const, Finset.card_univ, Real.exp_nat_mul] using hm
  · intro x z
    let μ (r : Pos) : ℂ := (((∏ a, (scale a : ℝ)) *
      (dependentProductPMF (fun a => allocatedSupportedResidueJetPMF B U b hR hσ S q r.val r.property
        (selected a).1 (selected a).2 (Finset.univ : Finset (Finset Empty)) (fun _ => c₀ a))
        (fun a _ => z a)).toReal : ℝ) : ℂ)
    have herr' := forecastSiteMixture_weighted_error e w (fun r => coefficient r.val) μ
      hw hmass (fun r => hcoefficient r.val) (fun _ => z)
      (fun _ a => (z a : ℝ) / scale a) hδ.le (fun r => herr r z)
    have hdis := forecastInactive_indicator_disintegration law (principalResidueLabel q)
      (forecastInactiveFixedOutput B U b S selected c x) (fun a _ => z a) coefficient
    have hconst (c : ℤ) (t : Finset Empty) : booleanCoefficient (fun _ : Finset Empty => c) t = c := by
      simp only [booleanCoefficient_const, (Subsingleton.elim t ∅ : t = ∅), ↓reduceIte]
    have hjoint (r : Pos) :
        (law.condition (Finset.univ.filter (fun y => principalResidueLabel q y = r.val))
          r.property).toPMF.map (forecastInactiveFixedOutput B U b S selected c x) =
        dependentProductPMF (fun a => allocatedSupportedResidueJetPMF B U b hR hσ S q r.val r.property
          (selected a).1 (selected a).2 (Finset.univ : Finset (Finset Empty)) (fun _ => c₀ a)) := by
      have h := forecastInactiveFixedPath_joint_law B U b hR hσ S q r.val r.property
        selected hselected hsmall c hc x (fun _ => (Finset.univ : Finset (Finset Empty)))
      unfold forecastInactiveFixedOutput
      simpa only [hconst, law, c₀] using h
    simp_rw [hjoint] at hdis
    rw [hdis, Finset.mul_sum]
    have heq : (∑ r : Pos, ((∏ a, (scale a : ℝ)) : ℂ) *
        ((w r : ℂ) * coefficient r.val *
          ((dependentProductPMF (fun a => allocatedSupportedResidueJetPMF B U b hR hσ S q r.val r.property
            (selected a).1 (selected a).2 (Finset.univ : Finset (Finset Empty)) (fun _ => c₀ a))
            (fun a _ => z a)).toReal : ℂ))) =
        ∑ r : Pos, (w r : ℂ) * coefficient r.val * μ r := by
      apply Finset.sum_congr rfl
      intro r _
      dsimp only [μ]
      push_cast
      ring
    rw [heq]
    exact herr'

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

attribute [local instance] ScalarSiteExpansion.termFinite

theorem forecastInactive_sliced_fixed_residue_identity
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    (q : ℕ) [NeZero q]
    (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
    (lower : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ)
    (hH : ∀ t, 0 < H t)
    (hsubset : ∀ t, integerProgressionSupport (lower t) (step t : ℤ) (H t) ⊆
      Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S t : ℤ))
    (coefficient : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q) → ℂ)
    (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S
      (selected a).1 (selected a).2 d).support)
    (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ) :
    let p := principalTupleWeights (α := Empty) B (layerSamplerDegree I n) H hH
    let map := containedProgressionTupleMap B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) H step lower (allocatedPrincipalSides_pos B U b S) hsubset
    (p.fiberLaw map).complexMean (fun y => coefficient (principalResidueLabel q y) *
      (if forecastInactiveFixedOutput B U b S selected c x y = (fun a _ => z a) then 1 else 0)) =
      ∑ r : {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q //
          0 < p.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))},
        (p.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r.val)) : ℂ) *
          coefficient (progressionPrincipalResidue B (layerSamplerDegree I n) step lower q r.val) *
          ((dependentProductPMF (fun a => allocatedSupportedSlicedResidueJetPMF B U b hR hσ S q r.val
            H step lower hH hsubset r.property (selected a).1 (selected a).2
            (Finset.univ : Finset (Finset Empty)) (fun _ => c a (constantCoefficientSlot _ _)))
            (fun a _ => z a)).toReal : ℂ) := by
  intro p map
  rw [containedProgressionForecast_indicator_disintegration]
  apply Finset.sum_congr rfl
  intro r _
  have hj := forecastInactiveSlicedFixedPath_joint_law B U b hR hσ S q r.val
    H step lower hH hsubset r.property selected hselected hsmall c hc x
    (fun _ => (Finset.univ : Finset (Finset Empty)))
  have hconst (v : ℤ) (t : Finset Empty) : booleanCoefficient (fun _ : Finset Empty => v) t = v := by
    simp only [booleanCoefficient_const, (Subsingleton.elim t ∅ : t = ∅), ↓reduceIte]
  simp only [hconst] at hj
  rw [show (containedSupportedProgressionLaw B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) H step lower (allocatedPrincipalSides_pos B U b S)
      hH hsubset q r.val r.property).toPMF.map (forecastInactiveFixedOutput B U b S selected c x) = _
    from hj]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

attribute [local instance] ScalarSiteExpansion.termFinite

theorem forecastInactive_affineInterval_fixed_residue_identity
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    (q : ℕ) [NeZero q]
    (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
    (lower : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ)
    (hH : ∀ t, 0 < H t)
    (hinside : ∀ j (t : Fin (H j)),
      0 ≤ lower j + (step j : ℤ) * t.val ∧
        lower j + (step j : ℤ) * t.val < allocatedPrincipalSides B U b S j)
    (hsubset : ∀ t, integerProgressionSupport (lower t) (step t : ℤ) (H t) ⊆
      Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S t : ℤ))
    (coefficient : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q) → ℂ)
    (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S
      (selected a).1 (selected a).2 d).support)
    (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ) :
    let p := principalTupleWeights (α := Empty) B (layerSamplerDegree I n) H hH
    (principalAffineIntervalLaw B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) H step lower hinside hH).complexMean (fun y => coefficient (principalResidueLabel q y) *
      (if forecastInactiveFixedOutput B U b S selected c x y = (fun a _ => z a) then 1 else 0)) =
      ∑ r : {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q //
          0 < p.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))},
        (p.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r.val)) : ℂ) *
          coefficient (progressionPrincipalResidue B (layerSamplerDegree I n) step lower q r.val) *
          ((dependentProductPMF (fun a => allocatedSupportedSlicedResidueJetPMF B U b hR hσ S q r.val
            H step lower hH hsubset r.property (selected a).1 (selected a).2
            (Finset.univ : Finset (Finset Empty)) (fun _ => c a (constantCoefficientSlot _ _)))
            (fun a _ => z a)).toReal : ℂ) := by
  intro p
  rw [principalAffineIntervalLaw_eq_contained B (layerSamplerDegree I n) H hH
    (allocatedPrincipalSides B U b S) step lower (allocatedPrincipalSides_pos B U b S) hinside hsubset]
  exact forecastInactive_sliced_fixed_residue_identity B U b S hR hσ selected hselected
    q H step lower hH hsubset coefficient hsmall c hc x z

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (q : ℕ) [NeZero q]
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable {A : Type*} [Fintype A]
attribute [local instance] ScalarSiteExpansion.termFinite

theorem exists_forecastInactive_sliced_fixed_residue_site
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    (coefficient : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q) → ℂ)
    (hcoefficient : ∀ r, ‖coefficient r‖ ≤ 1)
    (δ P : ℝ) (Hchild : ℕ) (hδ : 0 < δ)
    (hreg : ∀ a, (∃ b0 v0,
      allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b0,v0⟩ < Hchild) ∨
      ((∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ ≤
        (H ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ : ℝ)) ∧
       (∀ b v, 0 < step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩)))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (coefficients : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hcoefficients : ∀ a d, coefficients a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hP : 1 ≤ P) (hsP : scalarCubePrimitiveEnvelope Empty L 1 0 q ≤ P)
    (hstride : ∀ a b v, ((step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (Cactual δout Q Nt Vt Ct Ht : ℝ) (Lt : ℝ≥0)
    (hCactual : 0 ≤ Cactual) (hCtNonneg : 0 ≤ Ct) (hδout : 0 < δout) (hQ : 0 ≤ Q) :
    let degree := fun a => (selected a).1.val + 1
    let height := fun a => basisAxisScale (basis (selected a).1) (selected a).2
    let denom := fun a => inactiveDenominator (principalProfileSize (R (selected a).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (selected a).1 (selected a).2)))
    let torus := fun a => blockTorusFactor (Fintype.card Empty) (degree a)
      (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) 1
    let V := fun a => (torus a : ℝ) * ((denom a : ℝ) * 2 ^ degree a) / δ ^ degree a
    let cap := fun a => uniformSpectrumAbsoluteCap (selected a).1.val 1 (degree a) P (V a) (V a)
    let cutoff := fun a => max (allocatedSlicedGridHeightCutoff (G := G) B (R := R)
      (selected a).1 (selected a).2 (Nat.ceil ((q : ℝ) / δ)))
      (denom a * 2 ^ degree a * Hchild ^ degree a + 2 * denom a)
    let R0 := fun a => (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (degree a)) : ℝ) *
      R (selected a).1
    let ε := uniformProductAccuracy (Fintype.card A) Cactual δout / 2
    let ζ := fun a => uniformBlockRetainedBias (selected a).1.val 1 (degree a) P (V a) (V a) ε
    let freq := fun a => Real.toNNReal (uniformScaledRetainedFrequencyBound (selected a).1.val 1 P (V a) (ζ a))
    (∀ a, max (cutoff a : ℝ) (cap a) ≤ Cactual) →
    (∀ a, R0 a + 1 / 4 ≤ Real.exp Q) →
    (∀ a, (ε / (cap a + 1))⁻¹ ≤ Real.exp Q) →
    (∀ a, (CircleFourier.characterLipConstant * freq a + 4 : ℝ≥0) ≤ Real.exp Q) →
    (∀ a, (cutoff a : ℝ) ≤ Real.exp Q) →
    (∀ a, (2 * (cutoff a : ℝ≥0) ^ 2 * (cutoff a : ℝ≥0) : ℝ≥0) ≤ Real.exp Q) →
    ε⁻¹ ≤ Real.exp Q →
    (∀ a, max ((uniformSpectrumSizeConstant (selected a).1.val 1 (degree a) P (V a) (V a) /
      ε ^ max (majorArcSpectrumExponent (selected a).1.val 1)
        (majorArcLengthExponent (selected a).1.val * degree a)) * Real.exp (4 * Q + 8))
      (Real.exp (4 * Q + 8)) ≤ Nt) →
    (∀ a, max (uniformScaledRetainedDenominatorBound (selected a).1.val 1 (degree a) P
      (V a) (V a) (ζ a)) 1 ≤ Vt) →
    (∀ a, max (cap a * Real.exp (4 * Q + 8 + Q)) (Real.exp (4 * Q + 8 + Q)) ≤ Ct) →
    (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4 : ℝ≥0) ≤ Lt →
    (∀ a, R0 a + 1 / 4 ≤ Ht) →
    let p := principalTupleWeights (α := Empty) B (layerSamplerDegree I n) H hH
    let Pos := {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q //
      0 < p.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))}
    let map := containedProgressionTupleMap B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hsubset
    let w := fun r : Pos => (p.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r.val)) : ℂ) *
      coefficient (progressionPrincipalResidue B (layerSamplerDegree I n) step c q r.val)
    ∃ e : Pos → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ r a, (e r a).Bounds Nt Vt Ct Lt Ht) ∧
      (∑ t : Σ r : Pos, ∀ a, (e r a).Term, ‖forecastSiteMixtureCoefficient e w t‖) ≤ Ct ^ Fintype.card A ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ),
        ‖((∏ a, (height a : ℝ)) : ℂ) *
          (p.fiberLaw map).complexMean (fun y => coefficient (principalResidueLabel q y) *
            (if forecastInactiveFixedOutput B U basis S selected coefficients x y = (fun a _ => z a)
              then 1 else 0)) -
          (∑ r : Pos, w r * siteFamilyEval (e r) (fun _ => z)
            (fun _ a => (z a : ℝ) / height a))‖ ≤ δout := by
  intro degree height denom torus V cap cutoff R0 ε ζ freq
    hactual hRQ hεQ hLQ hKQ hKLQ hεinvQ hNt hVt hCt hLt hHt p Pos map w
  let c0 (a : A) := coefficients a (constantCoefficientSlot _ _)
  have hc0 (a : A) : allocatedLayerIntegerPMFs B U basis hR hσ S (selected a).1 (selected a).2
      (principalCoefficientChoice (G := G) (layerSamplerDegree I n)
        ⟨(selected a).1, Sum.inr (selected a).2⟩ none) (c0 a) ≠ 0 := hcoefficients a _
  have heach (r : Pos) := exists_forecastInactive_sliced_fixed_product_site
    B U basis hR hσ S q (NeZero.pos q) r.val H step c hH hsubset r.property selected
    δ P Hchild hδ hreg hsmall hgrid c0 hc0 hσ1 L hL hP hsP hstride hB
    Cactual δout Q Nt Vt Ct Ht Lt hCactual hδout hQ
    hactual hRQ hεQ hLQ hKQ hKLQ hεinvQ hNt hVt hCt hLt hHt
  choose e he herr using heach
  let mass (r : Pos) := p.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r.val))
  let co (r : Pos) := coefficient (progressionPrincipalResidue B (layerSamplerDegree I n) step c q r.val)
  have hmass : (∑ r : Pos, mass r) ≤ 1 :=
    (forecastInactive_positiveResidue_mass_sum p (principalResidueLabel q)).le
  have hm (r : Pos) : 0 ≤ mass r := p.mass_nonneg _
  refine ⟨e, he, ?_, ?_⟩
  · have hbound := forecastSiteMixture_weighted_mass e he (fun _ => hCtNonneg) mass co hm hmass
      (fun r => hcoefficient _)
    simpa only [Finset.prod_const, Finset.card_univ] using hbound
  · intro x z
    let μ (r : Pos) : ℂ := (((∏ a, (height a : ℝ)) *
      (dependentProductPMF (fun a => allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r.val
        H step c hH hsubset r.property (selected a).1 (selected a).2
        (Finset.univ : Finset (Finset Empty)) (fun _ => c0 a)) (fun a _ => z a)).toReal : ℝ) : ℂ)
    have herr' := forecastSiteMixture_weighted_error e mass co μ hm hmass
      (fun r => hcoefficient _) (fun _ => z) (fun _ a => (z a : ℝ) / height a)
      hδout.le (fun r => herr r z)
    rw [forecastInactive_sliced_fixed_residue_identity B U basis S hR hσ selected hselected q
      H step c hH hsubset coefficient hsmall coefficients hcoefficients x z, Finset.mul_sum]
    have heq : (∑ r : Pos, ((∏ a, (height a : ℝ)) : ℂ) *
        ((mass r : ℂ) * co r *
          ((dependentProductPMF (fun a => allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r.val
            H step c hH hsubset r.property (selected a).1 (selected a).2
            (Finset.univ : Finset (Finset Empty)) (fun _ => c0 a)) (fun a _ => z a)).toReal : ℂ))) =
        ∑ r : Pos, (mass r : ℂ) * co r * μ r := by
      apply Finset.sum_congr rfl
      intro r _
      dsimp only [μ]
      push_cast
      ring
    rw [heq]
    exact herr'

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (q : ℕ) [NeZero q]
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hinside : ∀ j (t : Fin (H j)),
  0 ≤ c j + (step j : ℤ) * t.val ∧
    c j + (step j : ℤ) * t.val < allocatedPrincipalSides B U basis S j)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable {A : Type*} [Fintype A]
attribute [local instance] ScalarSiteExpansion.termFinite

theorem exists_forecastInactive_affineInterval_fixed_residue_site
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    (coefficient : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q) → ℂ)
    (hcoefficient : ∀ r, ‖coefficient r‖ ≤ 1)
    (δ P : ℝ) (Hchild : ℕ) (hδ : 0 < δ)
    (hreg : ∀ a, (∃ b0 v0,
      allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b0,v0⟩ < Hchild) ∨
      ((∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ ≤
        (H ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ : ℝ)) ∧
       (∀ b v, 0 < step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩)))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (coefficients : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hcoefficients : ∀ a d, coefficients a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hP : 1 ≤ P) (hsP : scalarCubePrimitiveEnvelope Empty L 1 0 q ≤ P)
    (hstride : ∀ a b v, ((step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (Cactual δout Q Nt Vt Ct Ht : ℝ) (Lt : ℝ≥0)
    (hCactual : 0 ≤ Cactual) (hCtNonneg : 0 ≤ Ct) (hδout : 0 < δout) (hQ : 0 ≤ Q) :
    let degree := fun a => (selected a).1.val + 1
    let height := fun a => basisAxisScale (basis (selected a).1) (selected a).2
    let denom := fun a => inactiveDenominator (principalProfileSize (R (selected a).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (selected a).1 (selected a).2)))
    let torus := fun a => blockTorusFactor (Fintype.card Empty) (degree a)
      (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) 1
    let V := fun a => (torus a : ℝ) * ((denom a : ℝ) * 2 ^ degree a) / δ ^ degree a
    let cap := fun a => uniformSpectrumAbsoluteCap (selected a).1.val 1 (degree a) P (V a) (V a)
    let cutoff := fun a => max (allocatedSlicedGridHeightCutoff (G := G) B (R := R)
      (selected a).1 (selected a).2 (Nat.ceil ((q : ℝ) / δ)))
      (denom a * 2 ^ degree a * Hchild ^ degree a + 2 * denom a)
    let R0 := fun a => (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (degree a)) : ℝ) *
      R (selected a).1
    let ε := uniformProductAccuracy (Fintype.card A) Cactual δout / 2
    let ζ := fun a => uniformBlockRetainedBias (selected a).1.val 1 (degree a) P (V a) (V a) ε
    let freq := fun a => Real.toNNReal (uniformScaledRetainedFrequencyBound (selected a).1.val 1 P (V a) (ζ a))
    (∀ a, max (cutoff a : ℝ) (cap a) ≤ Cactual) →
    (∀ a, R0 a + 1 / 4 ≤ Real.exp Q) →
    (∀ a, (ε / (cap a + 1))⁻¹ ≤ Real.exp Q) →
    (∀ a, (CircleFourier.characterLipConstant * freq a + 4 : ℝ≥0) ≤ Real.exp Q) →
    (∀ a, (cutoff a : ℝ) ≤ Real.exp Q) →
    (∀ a, (2 * (cutoff a : ℝ≥0) ^ 2 * (cutoff a : ℝ≥0) : ℝ≥0) ≤ Real.exp Q) →
    ε⁻¹ ≤ Real.exp Q →
    (∀ a, max ((uniformSpectrumSizeConstant (selected a).1.val 1 (degree a) P (V a) (V a) /
      ε ^ max (majorArcSpectrumExponent (selected a).1.val 1)
        (majorArcLengthExponent (selected a).1.val * degree a)) * Real.exp (4 * Q + 8))
      (Real.exp (4 * Q + 8)) ≤ Nt) →
    (∀ a, max (uniformScaledRetainedDenominatorBound (selected a).1.val 1 (degree a) P
      (V a) (V a) (ζ a)) 1 ≤ Vt) →
    (∀ a, max (cap a * Real.exp (4 * Q + 8 + Q)) (Real.exp (4 * Q + 8 + Q)) ≤ Ct) →
    (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4 : ℝ≥0) ≤ Lt →
    (∀ a, R0 a + 1 / 4 ≤ Ht) →
    let p := principalTupleWeights (α := Empty) B (layerSamplerDegree I n) H hH
    let Pos := {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q //
      0 < p.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))}
    let w := fun r : Pos => (p.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r.val)) : ℂ) *
      coefficient (progressionPrincipalResidue B (layerSamplerDegree I n) step c q r.val)
    ∃ e : Pos → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ r a, (e r a).Bounds Nt Vt Ct Lt Ht) ∧
      (∑ t : Σ r : Pos, ∀ a, (e r a).Term, ‖forecastSiteMixtureCoefficient e w t‖) ≤ Ct ^ Fintype.card A ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ),
        ‖((∏ a, (height a : ℝ)) : ℂ) *
          (principalAffineIntervalLaw B (layerSamplerDegree I n)
            (allocatedPrincipalSides B U basis S) H step c hinside hH).complexMean (fun y => coefficient (principalResidueLabel q y) *
            (if forecastInactiveFixedOutput B U basis S selected coefficients x y = (fun a _ => z a)
              then 1 else 0)) -
          (∑ r : Pos, w r * siteFamilyEval (e r) (fun _ => z)
            (fun _ a => (z a : ℝ) / height a))‖ ≤ δout := by
  intro degree height denom torus V cap cutoff R0 ε ζ freq
    hactual hRQ hεQ hLQ hKQ hKLQ hεinvQ hNt hVt hCt hLt hHt p Pos w
  have hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
      Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ) :=
    fun t => integerProgressionSupport_subset_of_fin _ _ _ _ (hinside t)
  rw [principalAffineIntervalLaw_eq_contained B (layerSamplerDegree I n) H hH
    (allocatedPrincipalSides B U basis S) step c (allocatedPrincipalSides_pos B U basis S) hinside hsubset]
  exact exists_forecastInactive_sliced_fixed_residue_site B U basis hR hσ S q H step c hH hsubset
    selected hselected coefficient hcoefficient δ P Hchild hδ hreg hsmall hgrid coefficients hcoefficients
    hσ1 L hL hP hsP hstride hB Cactual δout Q Nt Vt Ct Ht Lt hCactual hCtNonneg hδout hQ
    hactual hRQ hεQ hLQ hKQ hKLQ hεinvQ hNt hVt hCt hLt hHt

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastInactiveFixedPhysical
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical NNReal

universe u v w

variable {A : Type u} {S : Type v} [Fintype A] [Fintype S]
variable (e : A → ScalarSiteExpansion.{v,w} S)

noncomputable def forecastSiteFamilyRescale (r : A → ℝ) :
    A → ScalarSiteExpansion.{v,w} S :=
  fun a => (e a).rescale (r a : ℂ) (r a)

theorem forecastSiteFamilyRescale_eval
    (M N : A → ℕ) (hN : ∀ a, 0 < N a) (y : S → A → ℤ) :
    siteFamilyEval (forecastSiteFamilyRescale e (fun a => (N a : ℝ) / M a)) y
        (fun s a => (y s a : ℝ) / N a) =
      ((∏ a, (N a : ℝ) / M a : ℝ) : ℂ) *
        siteFamilyEval e y (fun s a => (y s a : ℝ) / M a) := by
  rw [siteFamilyEval_eq, siteFamilyEval_eq, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  exact (e a).rescale_integerEval (Complex.ofReal ((N a : ℝ) / M a)) (M a) (N a) (hN a)
    (fun s => y s a)

omit [Fintype A] in

theorem forecastSiteFamilyRescale_bounds
    {O W H : ℝ} (hW : 0 ≤ W) (hH : 0 ≤ H) (r : A → ℝ)
    (hr1 : ∀ a, 1 ≤ r a) (hrW : ∀ a, r a ≤ Real.exp W)
    (he : ∀ a, (e a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
      ⟨Real.exp O, Real.exp_nonneg _⟩ H) :
    ∀ a, (forecastSiteFamilyRescale e r a).Bounds
      (Real.exp (O + W)) (Real.exp (O + W)) (Real.exp (O + W))
      ⟨Real.exp (O + W), Real.exp_nonneg _⟩ H := by
  intro a
  have hr : 0 < r a := zero_lt_one.trans_le (hr1 a)
  have hnorm : ‖(r a : ℂ)‖ = r a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hnnnorm : (‖r a‖₊ : ℝ) = r a := by
    rw [coe_nnnorm, Real.norm_eq_abs, abs_of_pos hr]
  have hO : Real.exp O ≤ Real.exp (O + W) :=
    Real.exp_le_exp.mpr (le_add_of_nonneg_right hW)
  have hC : ‖(r a : ℂ)‖ * Real.exp O ≤ Real.exp (O + W) := by
    rw [hnorm, Real.exp_add]
    exact (mul_le_mul_of_nonneg_right (hrW a) (Real.exp_nonneg O)).trans_eq (mul_comm _ _)
  have hsupport : H / r a ≤ H := by
    apply (div_le_iff₀ hr).mpr
    exact le_mul_of_one_le_right hH (hr1 a)
  refine ((e a).rescale_bounds (he a) (r a : ℂ) hr).mono hO hO hC ?_ hsupport
  change Real.exp O * (‖r a‖₊ : ℝ) ≤ Real.exp (O + W)
  rw [hnnnorm, Real.exp_add]
  exact mul_le_mul_of_nonneg_left (hrW a) (Real.exp_nonneg O)

theorem forecastSiteFamilyRescale_ratio_bound
    (r : A → ℝ) {W : ℝ} (hr0 : ∀ a, 0 ≤ r a) (hrW : ∀ a, r a ≤ Real.exp W) :
    (∏ a, r a) ≤ Real.exp ((Fintype.card A : ℝ) * W) := by
  calc
    _ ≤ ∏ _a : A, Real.exp W :=
      Finset.prod_le_prod₀ (fun a _ => hr0 a) (fun a _ => hrW a)
    _ = (Real.exp W) ^ Fintype.card A := by simp
    _ = _ := (Real.exp_nat_mul W (Fintype.card A)).symm

theorem forecastSiteFamilyRescale_error
    (M N : A → ℕ) (hN : ∀ a, 0 < N a) (y : S → A → ℤ)
    (z : ℂ) (ε : ℝ)
    (he : ‖z - siteFamilyEval e y (fun s a => (y s a : ℝ) / M a)‖ ≤ ε) :
    ‖((∏ a, (N a : ℝ) / M a : ℝ) : ℂ) * z -
      siteFamilyEval (forecastSiteFamilyRescale e (fun a => (N a : ℝ) / M a)) y
        (fun s a => (y s a : ℝ) / N a)‖ ≤ (∏ a, (N a : ℝ) / M a) * ε := by
  rw [forecastSiteFamilyRescale_eval e M N hN y, ← mul_sub, norm_mul]
  have hr : 0 ≤ ∏ a, (N a : ℝ) / M a := Finset.prod_nonneg (fun _ _ => by positivity)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left he hr

theorem forecastSiteFamilyRescale_density_error
    (M N : A → ℕ) (hM : ∀ a, 0 < M a) (hN : ∀ a, 0 < N a)
    (y : S → A → ℤ) (z : ℂ) (ε : ℝ)
    (he : ‖((∏ a, (M a : ℝ) : ℝ) : ℂ) * z -
      siteFamilyEval e y (fun s a => (y s a : ℝ) / M a)‖ ≤ ε) :
    ‖((∏ a, (N a : ℝ) : ℝ) : ℂ) * z -
      siteFamilyEval (forecastSiteFamilyRescale e (fun a => (N a : ℝ) / M a)) y
        (fun s a => (y s a : ℝ) / N a)‖ ≤ (∏ a, (N a : ℝ) / M a) * ε := by
  have hratio : (∏ a, (N a : ℝ) / M a) * (∏ a, (M a : ℝ)) = ∏ a, (N a : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a _
    exact div_mul_cancel₀ _ (Nat.cast_pos.mpr (hM a)).ne'
  have htarget : ((∏ a, (N a : ℝ) / M a : ℝ) : ℂ) *
      (((∏ a, (M a : ℝ) : ℝ) : ℂ) * z) = ((∏ a, (N a : ℝ) : ℝ) : ℂ) * z := by
    rw [← mul_assoc, ← Complex.ofReal_mul, hratio]
  simpa only [htarget] using forecastSiteFamilyRescale_error e M N hN y
    (((∏ a, (M a : ℝ) : ℝ) : ℂ) * z) ε he

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G : Type*} {I : Fin m → Type*} {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R : Fin m → ℝ} (j : Fin m) (i : Fin (n j))

local notation "height" => basisAxisScale (basis j) i
local notation "scale" => allocatedPrincipalGridScale (G := G) B U basis (R := R) j i
local notation "slots" => Finset.card (layerIntegerPrincipalSlots (G := G) B j i)
local notation "gamma" => principalProfileSize (R j) slots
local notation "ratio" => allocatedPrincipalChartRatio (G := G) B U basis (R := R) j i

theorem forecastInactiveScaleRatio_bounds (hR : 0 < R j) (hR1 : R j ≤ 1) :
    ratio ∈ Set.Icc 1 gamma⁻¹ := by
  have hheight : (0 : ℝ) < height := Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i)
  have hgamma : 0 < gamma := principalProfileSize_pos hR _
  have hgamma1 : gamma ≤ 1 := by
    unfold principalProfileSize
    apply (div_le_one (by positivity)).mpr
    have hs : (0 : ℝ) ≤ slots := Nat.cast_nonneg _
    linarith
  have hscale : (0 : ℝ) < scale := by
    apply Nat.cast_pos.mpr
    exact Nat.ceil_pos.mpr (mul_pos hgamma hheight)
  have hupper : scale ≤ height := by
    apply Nat.ceil_le.mpr
    exact mul_le_of_le_one_left hheight.le hgamma1
  have hlower : gamma * (height : ℝ) ≤ scale := Nat.le_ceil _
  constructor
  · change 1 ≤ (height : ℝ) / scale
    exact (one_le_div hscale).mpr (Nat.cast_le.mpr hupper)
  · change (height : ℝ) / scale ≤ gamma⁻¹
    rw [inv_eq_one_div]
    exact (div_le_div_iff₀ hscale hgamma).mpr (by simpa only [one_mul, mul_comm] using hlower)

theorem forecastInactiveProfile_inverse_exp {P : ℝ}
    (hR : 0 < R j) (hRinv : (R j)⁻¹ ≤ Real.exp P) (hslots : (slots : ℝ) ≤ P) :
    gamma⁻¹ ≤ Real.exp (4 * (P + 8)) := by
  have hP : 0 ≤ P := (Nat.cast_nonneg slots).trans hslots
  exact (allocatedProfile_inverse_exp_bounds slots hP hR (show (0 : ℝ) < 1 by norm_num)
    hRinv (by simpa only [inv_one] using Real.one_le_exp hP) hslots).2.1

theorem forecastInactiveScaleRatio_exp_bounds {P : ℝ}
    (hR : 0 < R j) (hR1 : R j ≤ 1)
    (hRinv : (R j)⁻¹ ≤ Real.exp P) (hslots : (slots : ℝ) ≤ P) :
    ratio ∈ Set.Icc 1 (Real.exp (4 * (P + 8))) := by
  obtain ⟨hl, hu⟩ := forecastInactiveScaleRatio_bounds B U basis j i hR hR1
  exact ⟨hl, hu.trans (forecastInactiveProfile_inverse_exp B j i hR hRinv hslots)⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} {I : Fin m → Type*} {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

theorem forecastIndependentScaleBudget
    {R : Fin m → ℝ} {pRadius Pearly Pblocks : ℝ}
    (hRadiusEarly : pRadius ≤ Pearly) (hEarly : 0 ≤ Pearly) (hBlocks : 0 ≤ Pblocks)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius)
    (hblock : ∀ a : LayerSamplerAxis I n, (Fintype.card (B a) : ℝ) ≤ Pblocks) :
    0 ≤ Pearly + Pblocks ∧
      (∀ j, (R j)⁻¹ ≤ Real.exp (Pearly + Pblocks)) ∧
      (∀ j i, ((layerIntegerPrincipalSlots (G := G) B j i).card : ℝ) ≤ Pearly + Pblocks) := by
  refine ⟨add_nonneg hEarly hBlocks, ?_, ?_⟩
  · intro j
    exact (hRinv j).trans (Real.exp_le_exp.mpr (by linarith))
  · intro j i
    rw [layerIntegerPrincipalSlots_card]
    exact (hblock ⟨j, Sum.inr i⟩).trans (by linarith)

theorem forecastIndependentScaleBudget_of_total [∀ j, Fintype (I j)]
    {R : Fin m → ℝ} {pRadius Pearly Pblocks : ℝ}
    (hRadiusEarly : pRadius ≤ Pearly) (hEarly : 0 ≤ Pearly) (hBlocks : 0 ≤ Pblocks)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius)
    (hblock : (∑ a : LayerSamplerAxis I n, (Fintype.card (B a) : ℝ)) ≤ Pblocks) :
    0 ≤ Pearly + Pblocks ∧
      (∀ j, (R j)⁻¹ ≤ Real.exp (Pearly + Pblocks)) ∧
      (∀ j i, ((layerIntegerPrincipalSlots (G := G) B j i).card : ℝ) ≤ Pearly + Pblocks) := by
  apply forecastIndependentScaleBudget (G := G) B hRadiusEarly hEarly hBlocks hRinv
  intro a
  exact (Finset.single_le_sum (f := fun x : LayerSamplerAxis I n => (Fintype.card (B x) : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ a)).trans hblock

theorem forecastIndependentScaleRatio_exp_bound
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R : Fin m → ℝ} {pRadius Pearly Pblocks : ℝ}
    (hR : ∀ j, 0 < R j) (hRone : ∀ j, R j ≤ 1)
    (hRadiusEarly : pRadius ≤ Pearly) (hEarly : 0 ≤ Pearly) (hBlocks : 0 ≤ Pblocks)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius)
    (hblock : ∀ a : LayerSamplerAxis I n, (Fintype.card (B a) : ℝ) ≤ Pblocks)
    (j : Fin m) (i : Fin (n j)) :
    allocatedPrincipalChartRatio (G := G) B U basis (R := R) j i ∈
      Set.Icc 1 (Real.exp (4 * (Pearly + Pblocks + 8))) := by
  have h := forecastIndependentScaleBudget (G := G) B hRadiusEarly hEarly hBlocks hRinv hblock
  exact forecastInactiveScaleRatio_exp_bounds B U basis j i (hR j) (hRone j) (h.2.1 j) (h.2.2 j i)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

theorem forecastInactive_fixed_grid_mass_exp_bound
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    [∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]
    {D P p Pscale : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hPp : P ≤ Real.exp p)
    (hR1 : ∀ a, R (selected a).1 ≤ 1)
    (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S
      (selected a).1 (selected a).2 d).support)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ P)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)
    (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)
    (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ)) *
      law.fiberMean (forecastInactiveFixedOutput B U b S selected c x)
        (fun a _ => z a) (fun _ => 1) ≤
      Real.exp (Fintype.card A * (allocatedInactivePointCapLog m D p 0 + 4 * (Pscale + 8))) := by
  intro law
  let r₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod 1 := 0
  let cell : Finset (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
      (allocatedPrincipalSides B U b S)) := Finset.univ.filter (fun y => principalResidueLabel 1 y = r₀)
  have hcellEq : cell = Finset.univ := by
    ext y
    simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (Subsingleton.elim _ _)
  have hcellMass : law.mass cell = 1 := by
    rw [hcellEq]
    exact law.total
  have hcell : 0 < law.mass cell := by rw [hcellMass]; exact zero_lt_one
  let c₀ (a : A) := c a (constantCoefficientSlot _ _)
  let scale (a : A) := allocatedPrincipalGridScale (G := G) B U b (R := R)
    (selected a).1 (selected a).2
  let height (a : A) := basisAxisScale (b (selected a).1) (selected a).2
  let μ (a : A) := allocatedSupportedResidueJetPMF B U b hR hσ S 1 r₀ hcell
    (selected a).1 (selected a).2 (Finset.univ : Finset (Finset Empty)) (fun _ => c₀ a)
  let F := forecastInactiveFixedOutput B U b S selected c x
  have hjoint : (law.condition cell hcell).toPMF.map F = dependentProductPMF μ := by
    have h := forecastInactiveFixedPath_joint_law B U b hR hσ S 1 r₀ hcell
      selected hselected hsmall c hc x (fun _ => (Finset.univ : Finset (Finset Empty)))
    have hconst (c : ℤ) (t : Finset Empty) : booleanCoefficient (fun _ : Finset Empty => c) t = c := by
      simp only [booleanCoefficient_const, (Subsingleton.elim t ∅ : t = ∅), ↓reduceIte]
    unfold F forecastInactiveFixedOutput
    simpa only [hconst, law, cell, c₀, μ] using h
  have hmass : law.fiberMean F (fun a _ => z a) (fun _ => 1) =
      (dependentProductPMF μ (fun a _ => z a)).toReal := by
    rw [← hjoint, FiniteProbabilityWeights.toPMF_map_toReal,
      FiniteProbabilityWeights.condition_mean, hcellMass, hcellEq]
    simp only [Finset.mem_univ, ite_true, div_one]
    rfl
  let C := allocatedInactivePointCapLog m D p 0
  let W := 4 * (Pscale + 8)
  have hscale (a : A) : 0 < scale a :=
    allocatedPrincipalGridScale_pos_of_radius B U b hR (selected a).1 (selected a).2
  have hnormalized (a : A) : (scale a : ℝ) * (μ a (fun _ => z a)).toReal ≤ Real.exp C := by
    have h := forecastInactive_fixed_zero_axis_norm_le B U b S hR hσ
      (selected a).1 (selected a).2 1 zero_lt_one r₀ hD hP hp (le_refl 0) hPp
      (by simp) S.positive (hR1 a) (hsmall a) hcell L hL hprimitive (hB a) (c₀ a) (z a)
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)] using h
  have hphysical (a : A) : (height a : ℝ) * (μ a (fun _ => z a)).toReal ≤
      Real.exp (C + W) := by
    have hr := forecastInactiveScaleRatio_exp_bounds B U b (selected a).1 (selected a).2
      (hR _) (hR1 a) (hRinv a) (hslots a)
    have hratio : (height a : ℝ) / scale a ≤ Real.exp W := hr.2
    calc
      (height a : ℝ) * (μ a (fun _ => z a)).toReal =
          ((height a : ℝ) / scale a) * ((scale a : ℝ) * (μ a (fun _ => z a)).toReal) := by
        rw [← mul_assoc, div_mul_cancel₀ _ (Nat.cast_pos.mpr (hscale a)).ne']
      _ ≤ Real.exp W * Real.exp C := mul_le_mul hratio (hnormalized a)
        (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) (Real.exp_nonneg _)
      _ = Real.exp (C + W) := by rw [← Real.exp_add, add_comm W C]
  change (∏ a, (height a : ℝ)) * law.fiberMean F (fun a _ => z a) (fun _ => 1) ≤ _
  rw [hmass, dependentProductPMF_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  calc
    (∏ a, (height a : ℝ) * (μ a (fun _ => z a)).toReal) ≤ ∏ _a : A, Real.exp (C + W) :=
      Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
        (fun a _ => hphysical a)
    _ = Real.exp (Fintype.card A * (C + W)) := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]

theorem forecastInactive_fixed_grid_fiber_exp_bound
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    [∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]
    {D P p Pscale : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hPp : P ≤ Real.exp p)
    (hR1 : ∀ a, R (selected a).1 ≤ 1)
    (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S
      (selected a).1 (selected a).2 d).support)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ P)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)
    (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)
    (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ)) *
      law.fiberMean (forecastInactiveFixedOutput B U b S selected c x)
        z (fun _ => 1) ≤
      Real.exp (Fintype.card A * (allocatedInactivePointCapLog m D p 0 + 4 * (Pscale + 8))) := by
  let t₀ : ((Finset.univ : Finset (Finset Empty)) : Type) := ⟨∅, Finset.mem_univ _⟩
  have hz : (fun a _ => z a t₀) = z := by
    funext a t
    exact congrArg (z a) (Subsingleton.elim _ _)
  have h := forecastInactive_fixed_grid_mass_exp_bound B U b S hR hσ selected hselected
    hD hP hp hPp hR1 hsmall c hc L hL hprimitive hB hRinv hslots x (fun a => z a t₀)
  simpa only [hz] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

attribute [local instance] ScalarSiteExpansion.termFinite

theorem exists_forecastInactive_fixed_physical_site
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    [∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]
    (q : ℕ) [NeZero q]
    (coefficient : (PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q) → ℂ)
    (hcoefficient : ∀ r, ‖coefficient r‖ ≤ 1)
    {D P p v δ E : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hPp : P ≤ Real.exp p) (hqv : (q : ℝ) ≤ Real.exp v)
    (hδ : 0 < δ) (hE : 0 ≤ E)
    (hδE : δ⁻¹ ≤ Real.exp E)
    (hsize : q ≤ S.value) (hR1 : ∀ a, R (selected a).1 ≤ 1)
    (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hgrid : ∀ a, allocatedGridAxis (I := I) U b S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S
      (selected a).1 (selected a).2 d).support)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 q ≤ P)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    {Pscale : ℝ} (hPscale : 0 ≤ Pscale)
    (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)
    (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let Pos := {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod q //
      0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r))}
    let scale := fun a => basisAxisScale (b (selected a).1) (selected a).2
    let W := 4 * (Pscale + 8)
    let O := allocatedInactiveJointSiteLog m D p v (E + D * W) + W
    ∃ e : Pos → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ r a, (e r a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      (∑ t : Σ r, ∀ a, (e r a).Term, ‖forecastSiteMixtureCoefficient e
        (fun r => (law.mass (Finset.univ.filter
          (fun y => principalResidueLabel q y = r.val)) : ℂ) * coefficient r.val) t‖)
        ≤ Real.exp (Fintype.card A * O) ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ),
        ‖((∏ a, (scale a : ℝ)) : ℂ) *
          law.complexMean (fun y => coefficient (principalResidueLabel q y) *
            (if forecastInactiveFixedOutput B U b S selected c x y = (fun a _ => z a)
              then (1 : ℂ) else 0)) -
          (∑ r : Pos, (law.mass (Finset.univ.filter
            (fun y => principalResidueLabel q y = r.val)) : ℂ) * coefficient r.val *
            siteFamilyEval (e r) (fun _ => z) (fun _ a => (z a : ℝ) / scale a))‖ ≤ δ := by
  intro law Pos height W O
  let scale := fun a => allocatedPrincipalGridScale (G := G) B U b (R := R)
    (selected a).1 (selected a).2
  let rate := fun a => (height a : ℝ) / scale a
  let rho := ∏ a, rate a
  let En := E + D * W
  let δn := δ * Real.exp (-(D * W))
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hEn : 0 ≤ En := add_nonneg hE (mul_nonneg hD.nonneg hW)
  have hδn : 0 < δn := mul_pos hδ (Real.exp_pos _)
  have hexpinv : (Real.exp (-(D * W)))⁻¹ = Real.exp (D * W) := by
    rw [← Real.exp_neg, neg_neg]
  have hδnE : δn⁻¹ ≤ Real.exp En := by
    calc
      δn⁻¹ = δ⁻¹ * Real.exp (D * W) := by
        dsimp only [δn]
        rw [mul_inv, hexpinv]
      _ ≤ Real.exp E * Real.exp (D * W) :=
        mul_le_mul_of_nonneg_right hδE (Real.exp_nonneg _)
      _ = Real.exp En := (Real.exp_add E (D * W)).symm
  have hcount : (Fintype.card A : ℝ) ≤ D :=
    (Nat.cast_le.mpr (Fintype.card_le_of_injective selected hselected)).trans
      (allocatedIntegerAxes_card_le B (fun _ => (Finset.univ : Finset (Finset Empty))) hD)
  have hscale (a : A) : 0 < scale a :=
    allocatedPrincipalGridScale_pos_of_radius B U b hR (selected a).1 (selected a).2
  have hheight (a : A) : 0 < height a := basisAxisScale_pos _ _
  have hrate (a : A) : rate a ∈ Set.Icc 1 (Real.exp W) :=
    forecastInactiveScaleRatio_exp_bounds B U b (selected a).1 (selected a).2
      (hR _) (hR1 a) (hRinv a) (hslots a)
  have hrho : 0 ≤ rho := Finset.prod_nonneg (fun a _ => zero_le_one.trans (hrate a).1)
  have hrhoBound : rho ≤ Real.exp (D * W) :=
    (forecastSiteFamilyRescale_ratio_bound rate (fun a => zero_le_one.trans (hrate a).1)
      (fun a => (hrate a).2)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcount hW))
  obtain ⟨e, he, _, herr⟩ := exists_forecastInactive_fixed_residue_site B U b S hR hσ
    selected hselected q coefficient hcoefficient hD hP hp hv hPp hqv
    hδn hEn hδnE hsize hR1 hsmall hgrid c hc hσ1 L hL hprimitive hB
  let f := fun r : Pos => forecastSiteFamilyRescale (e r) rate
  have hf : ∀ r a, (f r a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
      ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D)) := by
    intro r
    exact forecastSiteFamilyRescale_bounds (e r) hW (Real.exp_nonneg _) rate
      (fun a => (hrate a).1) (fun a => (hrate a).2) (he r)
  let w (r : Pos) := law.mass (Finset.univ.filter (fun y => principalResidueLabel q y = r.val))
  have hw (r : Pos) : 0 ≤ w r := law.mass_nonneg _
  have hmass : (∑ r : Pos, w r) ≤ 1 :=
    (forecastInactive_positiveResidue_mass_sum law (principalResidueLabel q)).le
  refine ⟨f, hf, ?_, ?_⟩
  · have hm := forecastSiteMixture_weighted_mass f hf (fun _ => Real.exp_nonneg O)
      w (fun r => coefficient r.val) hw hmass (fun r => hcoefficient r.val)
    simpa only [Finset.prod_const, Finset.card_univ, Real.exp_nat_mul] using hm
  · intro x z
    have hsum : (∑ r : Pos, (w r : ℂ) * coefficient r.val *
        siteFamilyEval (f r) (fun _ => z) (fun _ a => (z a : ℝ) / height a)) =
        (rho : ℂ) * (∑ r : Pos, (w r : ℂ) * coefficient r.val *
          siteFamilyEval (e r) (fun _ => z) (fun _ a => (z a : ℝ) / scale a)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      have heval := forecastSiteFamilyRescale_eval (e r) scale height hheight (fun _ => z)
      change siteFamilyEval (f r) (fun _ => z) (fun _ a => (z a : ℝ) / height a) =
        (rho : ℂ) * siteFamilyEval (e r) (fun _ => z) (fun _ a => (z a : ℝ) / scale a) at heval
      rw [heval]
      ring
    have hvolume : rho * (∏ a, (scale a : ℝ)) = ∏ a, (height a : ℝ) := by
      dsimp only [rho]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro a _
      exact div_mul_cancel₀ _ (Nat.cast_pos.mpr (hscale a)).ne'
    have htarget : ((∏ a, (height a : ℝ)) : ℂ) =
        (rho : ℂ) * ((∏ a, (scale a : ℝ)) : ℂ) := by
      exact_mod_cast hvolume.symm
    change ‖((∏ a, (height a : ℝ)) : ℂ) * _ -
      (∑ r : Pos, (w r : ℂ) * coefficient r.val *
        siteFamilyEval (f r) (fun _ => z) (fun _ a => (z a : ℝ) / height a))‖ ≤ δ
    rw [hsum, htarget, mul_assoc, ← mul_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrho]
    calc
      _ ≤ rho * δn := mul_le_mul_of_nonneg_left (herr x z) hrho
      _ ≤ Real.exp (D * W) * δn := mul_le_mul_of_nonneg_right hrhoBound hδn.le
      _ = δ := by
        dsimp only [δn]
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastInactiveSlicedFixedGridCap
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable {A : Type*} [Fintype A]

theorem forecastInactive_sliced_fixed_grid_mass_le
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    (δ P : ℝ) (Hchild : ℕ) (hδ : 0 < δ)
    (hreg : ∀ a, (∃ b0 v0,
      allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b0,v0⟩ < Hchild) ∨
      ((∀ b v, δ * allocatedPrincipalSides B U basis S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ ≤
        (H ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ : ℝ)) ∧
       (∀ b v, 0 < step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩)))
    (hsmall : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (coefficients : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hcoefficients : ∀ a d, coefficients a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S
      (selected a).1 (selected a).2 d).support)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hP : 1 ≤ P) (hsP : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ P)
    (hstride : ∀ a b v, (step ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b,v⟩ : ℝ) ≤ P)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (Cactual : ℝ) (_hCactual : 0 ≤ Cactual) :
    let degree := fun a => (selected a).1.val + 1
    let height := fun a => basisAxisScale (basis (selected a).1) (selected a).2
    let denom := fun a => inactiveDenominator (principalProfileSize (R (selected a).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (selected a).1 (selected a).2)))
    let torus := fun a => blockTorusFactor (Fintype.card Empty) (degree a)
      (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) 1
    let V := fun a => (torus a : ℝ) * ((denom a : ℝ) * 2 ^ degree a) / δ ^ degree a
    let cap := fun a => uniformSpectrumAbsoluteCap (selected a).1.val 1 (degree a) P (V a) (V a)
    let cutoff := fun a => max (allocatedSlicedGridHeightCutoff (G := G) B (R := R)
      (selected a).1 (selected a).2 (Nat.ceil ((1 : ℝ) / δ)))
      (denom a * 2 ^ degree a * Hchild ^ degree a + 2 * denom a)
    (∀ a, max (cutoff a : ℝ) (cap a) ≤ Cactual) →
    ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ),
    let p := principalTupleWeights (α := Empty) B (layerSamplerDegree I n) H hH
    let map := containedProgressionTupleMap B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hsubset
    let law := p.fiberLaw map
    (∏ a, (height a : ℝ)) * law.fiberMean
      (forecastInactiveFixedOutput B U basis S selected coefficients x)
      (fun a _ => z a) (fun _ => 1) ≤ Cactual ^ Fintype.card A := by
  intro degree height denom torus V cap cutoff hactual x z p map law
  let r₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod 1 := 0
  let cell : Finset (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty H) :=
    Finset.univ.filter (fun y => principalResidueLabel 1 y = r₀)
  have hcellEq : cell = Finset.univ := by
    ext y
    simp only [cell, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (Subsingleton.elim _ _)
  have hcellMass : p.mass cell = 1 := by
    rw [hcellEq]
    exact p.total
  have hcell : 0 < p.mass cell := by rw [hcellMass]; exact zero_lt_one
  let c₀ (a : A) := coefficients a (constantCoefficientSlot _ _)
  let μ (a : A) := allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S 1 r₀ H step c hH
    hsubset hcell (selected a).1 (selected a).2 (Finset.univ : Finset (Finset Empty)) (fun _ => c₀ a)
  let F := forecastInactiveFixedOutput B U basis S selected coefficients x
  have hjoint : ((p.condition cell hcell).fiberLaw map).toPMF.map F = dependentProductPMF μ := by
    have hj := forecastInactiveSlicedFixedPath_joint_law B U basis hR hσ S 1 r₀ H step c hH hsubset hcell
      selected hselected hsmall coefficients hcoefficients x (fun _ => (Finset.univ : Finset (Finset Empty)))
    have hconst (v : ℤ) (t : Finset Empty) : booleanCoefficient (fun _ : Finset Empty => v) t = v := by
      simp only [booleanCoefficient_const, (Subsingleton.elim t ∅ : t = ∅), ↓reduceIte]
    unfold F forecastInactiveFixedOutput
    simpa only [hconst, containedSupportedProgressionLaw, p, map, cell, c₀, μ] using hj
  have hmass : law.fiberMean F (fun a _ => z a) (fun _ => 1) =
      (dependentProductPMF μ (fun a _ => z a)).toReal := by
    rw [← hjoint, FiniteProbabilityWeights.toPMF_map_toReal,
      FiniteProbabilityWeights.fiberLaw_mean, FiniteProbabilityWeights.condition_mean,
      hcellMass, hcellEq]
    simp only [Finset.mem_univ, ite_true, div_one]
    simp only [FiniteProbabilityWeights.fiberMean, law, FiniteProbabilityWeights.fiberLaw_mean]
    congr 1
    funext y
    split_ifs <;> rfl
  have haxis (a : A) : (height a : ℝ) * (μ a (fun _ => z a)).toReal ≤ Cactual := by
    have ha := forecastInactive_sliced_fixed_zero_axis_norm_le_small_or_dense
      B U basis hR hσ S 1 zero_lt_one r₀ H step c hH hsubset hcell (selected a).1 (selected a).2
      δ P Hchild hδ (hreg a) (hsmall a) (hgrid a) L hL hP hsP
      (by simpa only [mul_one] using hstride a) (hB a) (c₀ a) (z a)
    have hab : (height a : ℝ) * (μ a (fun _ => z a)).toReal ≤ max (cutoff a : ℝ) (cap a) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg), Nat.cast_one] using ha
    exact hab.trans (hactual a)
  change (∏ a, (height a : ℝ)) * law.fiberMean F (fun a _ => z a) (fun _ => 1) ≤ _
  rw [hmass, dependentProductPMF_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ _a : A, Cactual :=
      Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
        (fun a _ => haxis a)
    _ = Cactual ^ Fintype.card A := by rw [Finset.prod_const, Finset.card_univ]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.ForecastInactiveCharacterSite
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {A J K H : Type*} [Fintype A] [DecidableEq A]
  [Fintype J] [DecidableEq J]

noncomputable def forecastInactiveCharacterCoefficient
    (poly : J → MvPolynomial (A ⊕ (K × H)) ℤ) (N : ℕ) [NeZero N]
    (p : FiniteProbabilityWeights (A → ZMod N)) (χ : AddChar (J → ZMod N) ℂ)
    (r : K → H → ZMod (orderOf χ)) : ℂ :=
  finiteImageCharacteristic p
    (fun t j => (integerLongPolynomialOutput poly
      (fun k => ((r k.1 k.2).val : ℤ)) N t j : ZMod N)) χ

theorem forecastInactiveCharacterCoefficient_norm_le
    (poly : J → MvPolynomial (A ⊕ (K × H)) ℤ) (N : ℕ) [NeZero N]
    (p : FiniteProbabilityWeights (A → ZMod N)) (χ : AddChar (J → ZMod N) ℂ)
    (r : K → H → ZMod (orderOf χ)) :
    ‖forecastInactiveCharacterCoefficient poly N p χ r‖ ≤ 1 :=
  finiteImageCharacteristic_norm_le_one p _ χ

theorem forecastInactiveCharacterCoefficient_eq
    (poly : J → MvPolynomial (A ⊕ (K × H)) ℤ) (N : ℕ) [NeZero N]
    (p : FiniteProbabilityWeights (A → ZMod N)) (χ : AddChar (J → ZMod N) ℂ)
    (v : K → H → ℤ) :
    finiteImageCharacteristic p
      (fun t j => (integerLongPolynomialOutput poly (fun k => v k.1 k.2) N t j : ZMod N)) χ =
      forecastInactiveCharacterCoefficient poly N p χ
        (fun k h => (v k h : ZMod (orderOf χ))) :=
  integerLongPolynomial_characteristic_residue_representative poly N p χ
    (fun k => v k.1 k.2)

theorem forecastInactiveCharacterCoefficient_mean_indicator
    {Ω Z : Type*} [Fintype Ω]
    (μ : FiniteProbabilityWeights Ω) (v : Ω → K → H → ℤ)
    (F : Ω → Z) (z : Z)
    (poly : J → MvPolynomial (A ⊕ (K × H)) ℤ) (N : ℕ) [NeZero N]
    (p : FiniteProbabilityWeights (A → ZMod N)) (χ : AddChar (J → ZMod N) ℂ) :
    μ.complexMean (fun y =>
      finiteImageCharacteristic p
        (fun t j => (integerLongPolynomialOutput poly (fun k => v y k.1 k.2) N t j : ZMod N)) χ *
          (if F y = z then (1 : ℂ) else 0)) =
    μ.complexMean (fun y =>
      forecastInactiveCharacterCoefficient poly N p χ
        (fun k h => (v y k h : ZMod (orderOf χ))) *
          (if F y = z then (1 : ℂ) else 0)) := by
  congr 1
  funext y
  rw [forecastInactiveCharacterCoefficient_eq]

section Principal

variable {D α : Type*} {B : D → Type*} {h : D → ℕ}
  {L : PrincipalTupleIndex B h → ℕ}

theorem forecastInactive_principal_characteristic_residue
    (poly : J → MvPolynomial (A ⊕ (PrincipalTupleIndex B h × Option α)) ℤ)
    (N : ℕ) [NeZero N] (p : FiniteProbabilityWeights (A → ZMod N))
    (χ : AddChar (J → ZMod N) ℂ) (y : PrincipalIntegerTuples B h α L) :
    finiteImageCharacteristic p
      (fun t j => (integerLongPolynomialOutput poly
        (fun k => (y k.1 k.2 : ℤ)) N t j : ZMod N)) χ =
      forecastInactiveCharacterCoefficient poly N p χ (principalResidueLabel (orderOf χ) y) :=
  forecastInactiveCharacterCoefficient_eq poly N p χ (fun k h => (y k h : ℤ))

variable [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]

theorem forecastInactive_principal_characteristic_mean_indicator
    (hL : ∀ k, 0 < L k) {Z : Type*}
    (F : PrincipalIntegerTuples B h α L → Z) (z : Z)
    (poly : J → MvPolynomial (A ⊕ (PrincipalTupleIndex B h × Option α)) ℤ)
    (N : ℕ) [NeZero N] (p : FiniteProbabilityWeights (A → ZMod N))
    (χ : AddChar (J → ZMod N) ℂ) :
    (principalTupleWeights B h L hL).complexMean (fun y =>
      finiteImageCharacteristic p
        (fun t j => (integerLongPolynomialOutput poly
          (fun k => (y k.1 k.2 : ℤ)) N t j : ZMod N)) χ *
            (if F y = z then (1 : ℂ) else 0)) =
    (principalTupleWeights B h L hL).complexMean (fun y =>
      forecastInactiveCharacterCoefficient poly N p χ (principalResidueLabel (orderOf χ) y) *
        (if F y = z then (1 : ℂ) else 0)) :=
  forecastInactiveCharacterCoefficient_mean_indicator
    (principalTupleWeights B h L hL) (fun y k h => (y k h : ℤ)) F z poly N p χ

end Principal

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {A J D α : Type*} [Fintype A] [DecidableEq A]
  [Fintype J] [DecidableEq J]
  [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
variable (h : D → ℕ)

theorem forecastInactive_principal_law_characteristic_mean_indicator
    (L : PrincipalTupleIndex B h → ℕ)
    (μ : FiniteProbabilityWeights (PrincipalIntegerTuples B h α L))
    {Z : Type*} (F : PrincipalIntegerTuples B h α L → Z) (z : Z)
    (poly : J → MvPolynomial (A ⊕ (PrincipalTupleIndex B h × Option α)) ℤ)
    (N : ℕ) [NeZero N] (p : FiniteProbabilityWeights (A → ZMod N))
    (χ : AddChar (J → ZMod N) ℂ) :
    μ.complexMean (fun y =>
      finiteImageCharacteristic p
        (fun t j => (integerLongPolynomialOutput poly
          (fun k => (y k.1 k.2 : ℤ)) N t j : ZMod N)) χ *
            (if F y = z then (1 : ℂ) else 0)) =
    μ.complexMean (fun y =>
      forecastInactiveCharacterCoefficient poly N p χ (principalResidueLabel (orderOf χ) y) *
        (if F y = z then (1 : ℂ) else 0)) :=
  forecastInactiveCharacterCoefficient_mean_indicator μ (fun y k a => (y k a : ℤ)) F z poly N p χ

theorem forecastInactive_sliced_characteristic_mean_indicator
    (L H step : PrincipalTupleIndex B h → ℕ)
    (lower : PrincipalTupleIndex B h → ℤ)
    (hL : ∀ j, 0 < L j) (hH : ∀ j, 0 < H j)
    (hsubset : ∀ j, integerProgressionSupport (lower j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (L j : ℤ))
    {Z : Type*} (F : PrincipalIntegerTuples B h α L → Z) (z : Z)
    (poly : J → MvPolynomial (A ⊕ (PrincipalTupleIndex B h × Option α)) ℤ)
    (N : ℕ) [NeZero N] (p : FiniteProbabilityWeights (A → ZMod N))
    (χ : AddChar (J → ZMod N) ℂ) :
    let child := principalTupleWeights (α := α) B h H hH
    let map := containedProgressionTupleMap B h L H step lower hL hsubset
    (child.fiberLaw map).complexMean (fun y =>
      finiteImageCharacteristic p
        (fun t j => (integerLongPolynomialOutput poly
          (fun k => (y k.1 k.2 : ℤ)) N t j : ZMod N)) χ *
            (if F y = z then (1 : ℂ) else 0)) =
    child.complexMean (fun y =>
      forecastInactiveCharacterCoefficient poly N p χ
        (progressionPrincipalResidue B h step lower (orderOf χ)
          (principalResidueLabel (orderOf χ) y)) *
        (if F (map y) = z then (1 : ℂ) else 0)) := by
  intro child map
  rw [forecastInactive_principal_law_characteristic_mean_indicator,
    child.fiberLaw_complexMean]
  unfold FiniteProbabilityWeights.complexMean
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : child.weight y = 0
  · simp only [hy, Complex.ofReal_zero, zero_mul]
  · dsimp only [map]
    rw [containedProgressionTupleMap_residue_of_weight_ne_zero B h L H step lower hL hH hsubset
      (orderOf χ) y hy]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X] [Fintype Zsp] [DecidableEq Zsp]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "activeB" => (fun a : Active => B (Subtype.val a))
local notation "activeDegree" => (fun a : Active => degree (Subtype.val a))
local notation "Input" => PrincipalTupleIndex activeB activeDegree
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

local notation "sides" => allocatedPrincipalSides B U basis S
local notation "hSides" => allocatedPrincipalSides_pos B U basis S
local notation "ShortTuple" => PrincipalAxisTuples (α := Empty) short sides
local notation "FullInput" => PrincipalTupleIndex B degree
local notation "Original" => PrincipalIntegerTuples B degree Empty sides
local notation "Domain" => (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ))

local instance {Out : Type*} [Fintype Out] [DecidableEq Out]
    (N : ℕ) [NeZero N] (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

theorem allocatedOriginalSample_character_forecast_comparison
    (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hS : 2 ≤ S.value)
    {V Out : Type*} [Fintype V] [DecidableEq V] [Fintype Out] [DecidableEq Out]
    (poly : Out → MvPolynomial (V ⊕ (FullInput × Option Empty)) ℤ)
    (N : ℕ) [NeZero N] (pRat : FiniteProbabilityWeights (V → ZMod N))
    (χ : AddChar (Out → ZMod N) ℂ)
    (hsize : orderOf χ ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((orderOf χ : ℝ) / S.value) < 1)
    (φ : (FullInput → Option Empty → ZMod (orderOf χ)) → ShortTuple → Domain → ℂ)
    {Kφ : ℝ≥0} (hφ : ∀ r u, LipschitzWith Kφ (φ r u))
    (hφone : ∀ r u y, ‖φ r u y‖ ≤ 1) :
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let K := Kφ * allocatedOriginalSampleLiftLip B U basis S
    let law := principalTupleWeights (α := Empty) B degree sides hSides
    let Pos := {r : FullInput → Option Empty → ZMod (orderOf χ) //
      0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ) y = r))}
    ‖(∫ z, law.complexMean (fun v => finiteImageCharacteristic pRat
          (fun t o => (integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N t o : ZMod N)) χ *
          φ (principalResidueLabel (orderOf χ) v) (principalAxisRestrict short v)
          (z, allocatedOriginalSampleLiftMap B U basis S (fun _ _ => 0) (fun _ _ => 1)
            sample (fun j => (((principalAxisRestrict (fun a => ¬short a) v) j none : ℤ) : ℝ) / S.value)))
          ∂canonicalZeroSpatialLaw (X := X) s root D W L) -
      ∑ r : Pos, (law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ r.val * (allocatedShortPrincipalResidueLaw B U basis S (orderOf χ) r.val r.property).complexMean
          (fun u => ∫ y, φ r.val u y ∂realDensityMeasure volume (allocatedOriginalSampleForecastDensity (X := X)
            B U basis S s root D hp hW hL hB lower width sample))‖ ≤
      2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
        ∑ _j : Input, ((orderOf χ) : ℝ) / S.value + K * (1 / S.value)) := by
  classical
  simpa only [forecastInactive_principal_characteristic_residue] using
    allocatedOriginalSample_residue_mixture_forecast_comparison
      B U basis hR hσ S s root D hp hW hL hB hroot sample hs hS (orderOf χ) hsize hsmall
      (forecastInactiveCharacterCoefficient poly N pRat χ)
      (forecastInactiveCharacterCoefficient_norm_le poly N pRat χ) φ hφ hφone

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

attribute [local instance] ScalarSiteExpansion.termFinite
variable {V Out : Type*} [Fintype V] [DecidableEq V] [Fintype Out] [DecidableEq Out]

local instance (N : ℕ) [NeZero N] (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

theorem exists_forecastInactive_character_physical_site
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    [∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]
    (poly : Out → MvPolynomial (V ⊕ (PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty)) ℤ)
    (N : ℕ) [NeZero N] (pRat : FiniteProbabilityWeights (V → ZMod N))
    (χ : AddChar (Out → ZMod N) ℂ)
    {D P p v δ E : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)
    (hP : 1 ≤ P) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hPp : P ≤ Real.exp p) (hqv : ((orderOf χ) : ℝ) ≤ Real.exp v)
    (hδ : 0 < δ) (hE : 0 ≤ E)
    (hδE : δ⁻¹ ≤ Real.exp E)
    (hsize : (orderOf χ) ≤ S.value) (hR1 : ∀ a, R (selected a).1 ≤ 1)
    (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (hgrid : ∀ a, allocatedGridAxis (I := I) U b S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S
      (selected a).1 (selected a).2 d).support)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 (orderOf χ) ≤ P)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    {Pscale : ℝ} (hPscale : 0 ≤ Pscale)
    (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)
    (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let Pos := {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ) //
      0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ) y = r))}
    let scale := fun a => basisAxisScale (b (selected a).1) (selected a).2
    let W := 4 * (Pscale + 8)
    let O := allocatedInactiveJointSiteLog m D p v (E + D * W) + W
    ∃ e : Pos → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ r a, (e r a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      (∑ t : Σ r, ∀ a, (e r a).Term, ‖forecastSiteMixtureCoefficient e
        (fun r => (law.mass (Finset.univ.filter
          (fun y => principalResidueLabel (orderOf χ) y = r.val)) : ℂ) * (forecastInactiveCharacterCoefficient poly N pRat χ) r.val) t‖)
        ≤ Real.exp (Fintype.card A * O) ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ),
        ‖((∏ a, (scale a : ℝ)) : ℂ) *
          law.complexMean (fun y => finiteImageCharacteristic pRat
            (fun t j => (integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j : ZMod N)) χ *
            (if forecastInactiveFixedOutput B U b S selected c x y = (fun a _ => z a)
              then (1 : ℂ) else 0)) -
          (∑ r : Pos, (law.mass (Finset.univ.filter
            (fun y => principalResidueLabel (orderOf χ) y = r.val)) : ℂ) * (forecastInactiveCharacterCoefficient poly N pRat χ) r.val *
            siteFamilyEval (e r) (fun _ => z) (fun _ a => (z a : ℝ) / scale a))‖ ≤ δ := by
  intro law Pos scale W O
  obtain ⟨e, he, hmass, herr⟩ := exists_forecastInactive_fixed_physical_site B U b S hR hσ
    selected hselected (orderOf χ) (forecastInactiveCharacterCoefficient poly N pRat χ)
    (forecastInactiveCharacterCoefficient_norm_le poly N pRat χ) hD hP hp hv hPp hqv
    hδ hE hδE hsize hR1 hsmall hgrid c hc hσ1 L hL hprimitive hB hPscale hRinv hslots
  refine ⟨e, he, hmass, ?_⟩
  intro x z
  simp_rw [forecastInactive_principal_characteristic_residue poly N pRat χ]
  exact herr x z

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MajorPhaseDetectedDecomposition
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem majorPhase_residue_lowTagged_rank {m : ℕ} {X : Type*}
    (J : Fin m → Type*) [∀ j, Fintype (J j)] (d : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (N lengths : X → ℕ) (hN : ∀ i, 0 < (N i : ℝ))
    (hlengths : ∀ i, 0 < lengths i) (q : ℕ) (hq : 0 < q) (start : X → ℤ)
    (p E D B Rrank : ℝ) (hp : 0 ≤ p) (hE : 0 ≤ E)
    (hqbound : (q : ℝ) ≤ Real.exp p)
    (hcomparison : ∀ i, (N i : ℝ) ≤ Real.exp E * q * lengths i)
    (hrow : D ≤ B) (hden : (m : ℝ) * p + D ≤ B)
    (hslow : (m : ℝ) * E + D ≤ B) (hRrank : Real.exp B ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j)) :
    ∀ h : Fin d, HasLayerSamplingRank (h.val + 1)
      (fun i => (lengths i : ℝ)) (Real.exp D) (lowTaggedRetained J d U h)
      (lowTaggedTopPolynomial J d (fun j => residueAffine q start (poly j))) := by
  have hsliced (j : Fin m) : HasLayerSamplingRank (j.val + 1)
      (fun i => (lengths i : ℝ)) (Real.exp D) (U j)
      (residueAffine q start (poly j)) := by
    apply (hrank j).residueAffine (hpoly j) hN
      (fun i => Nat.cast_pos.mpr (hlengths i)) q hq start (Real.exp E) hcomparison
    · exact (Real.exp_le_exp.mpr hrow).trans hRrank
    · exact (pow_mul_exp_le_exp_of_le_budget (Nat.cast_nonneg q) hqbound hp
        (Nat.succ_le_of_lt j.isLt) hden).trans hRrank
    · exact (pow_mul_exp_le_exp_of_le_budget (Real.exp_nonneg E) le_rfl hE
        (Nat.succ_le_of_lt j.isLt) hslow).trans hRrank
  exact lowTaggedTopPolynomial_hasLayerSamplingRank J d _ U _ _ hsliced

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

variable {m : ℕ} {X L : Type} [LieRing L] [LieAlgebra ℚ L] {t e : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (J : Fin m → Type) [∀ j, Fintype (J j)] (d : ℕ)
  (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
  (Ψ : PatchKernel (Fintype.card (LowTaggedIndex J d)))
  (c : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ)
  (F : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) ℝ)
  (β : (X → ℤ) → Fin (Fintype.card (LowTaggedIndex J d)) → ℤ)
  {D : RationalFilteredNilmanifold L t e} (R : D.Niltest (fun _ : X => 1))
  (start : X → ℤ) (q M : ℕ) (hM : 0 < M) (a : (Σ j, J j) → ℤ)
  (hhigh : ∀ j, d < j.val + 1 → ∀ i, a ⟨j, i⟩ = 0)

include hM hhigh in

theorem majorPhase_affine_integrand (v : X → ℤ) :
    let u := fun i => start i + (q : ℤ) * v i
    let A := fun i => residueAffinePolynomial q start
      (lowTaggedPolynomial J d poly i - MvPolynomial.C (c i))
    let y := fun i => MvPolynomial.eval (fun x => (v x : ℝ)) (A i) - (β u i : ℝ)
    (Real.fourierChar (MvPolynomial.eval
      (fun i => (start i : ℝ) + (q : ℝ) * v i)
      (normalizedTwistFrequencyPolynomial M a poly)) : ℂ) *
      majorPhaseSample J d poly Ψ c F β R.eval u =
    rationalLiftCharacterTwist M (lowTaggedFrequency J d a) c y
        (fun i => (β u i : ZMod M)) * (Ψ.value y : ℂ) *
      (Real.fourierChar (MvPolynomial.eval
        (Sum.elim (fun i => (v i : ℝ)) (fun i => (β u i : ℝ)))
        (jointResidueAffinePolynomial q start F)) : ℂ) *
      (R.scalarAffinePullback (q : ℚ) (fun i => (start i : ℚ))).eval v := by
  have htrunc : truncateTaggedFrequency d a = a := by
    funext i
    rcases i with ⟨j, i⟩
    by_cases hj : j.val + 1 ≤ d
    · simp only [truncateTaggedFrequency, hj, ite_true]
    · simp only [truncateTaggedFrequency, hj, ite_false,
        hhigh j (Nat.lt_of_not_ge hj) i]
  let u : X → ℤ := fun i => start i + (q : ℤ) * v i
  have hfreq := normalizedTwistFrequencyPolynomial_low_rationalLiftCharacterTwist_affine
    J M d hM a poly start q v c (β u)
  rw [htrunc] at hfreq
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hfreq
  have hR : (R.scalarAffinePullback (q : ℚ) (fun i => (start i : ℚ))).eval v = R.eval u := by
    simpa only [Int.cast_natCast, add_comm] using
      R.scalarAffinePullback_eval_integer (q : ℤ) start v
  have hjoint : MvPolynomial.eval
      (Sum.elim (fun i => (v i : ℝ)) (fun i => (β u i : ℝ)))
      (jointResidueAffinePolynomial q start F) =
      MvPolynomial.eval (fun j => ((Sum.elim u (β u) j : ℤ) : ℝ)) F := by
    rw [jointResidueAffinePolynomial_eval]
    apply congrArg (fun x => MvPolynomial.eval x F)
    funext j
    cases j <;> simp only [Sum.elim_inl, Sum.elim_inr, u,
      Int.cast_add, Int.cast_mul, Int.cast_natCast]
  dsimp only
  simp only [residueAffinePolynomial_eval_real, map_sub, eval_C]
  rw [hfreq, hR, hjoint]
  simp only [majorPhaseSample, u, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module RationalFilteredNilmanifold PolynomialTranslationLie
open scoped TensorProduct NNReal BigOperators

theorem exists_majorPhase_residue_detection (d : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {m : ℕ} {X L : Type} [Fintype X] [DecidableEq X]
      [LieRing L] [LieAlgebra ℚ L] {t e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (J : Fin m → Type) [∀ j, Fintype (J j)]
      [Fintype (WeightedBasisIndex (lowTaggedWeight J d) d)]
      (D : RationalFilteredNilmanifold L t e) (_htd : t < d)
      (R : D.Niltest (fun _ : X => 1))
      (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (_hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
      (W : ∀ j, Submodule ℝ (J j → ℝ))
      (_hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ W j)
      (Ψ : PatchKernel (Fintype.card (LowTaggedIndex J d)))
      (c : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ)
      (F : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) ℝ)
      (_hF : F ∈ weightedSupportLE (Sum.elim (fun _ : X => 1) (lowTaggedWeight J d)) d)
      (β : (X → ℤ) → Fin (Fintype.card (LowTaggedIndex J d)) → ℤ)
      (start : X → ℤ) (q : ℕ) (_hq : 0 < q) (M : ℕ) (_hM : 0 < M)
      (a : (Σ j, J j) → ℤ)
      (_hhigh : ∀ j, d < j.val + 1 → ∀ i, a ⟨j, i⟩ = 0)
      (lengths : X → ℕ) (_hlengths : ∀ i, 0 < lengths i)
      (p : ℝ), 0 ≤ p → R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      ((Fintype.card X + Fintype.card (Σ j, J j) : ℕ) : ℝ) ≤ p →
      (M : ℝ) ≤ Real.exp p → (Ψ.lip : ℝ) ≤ Real.exp p →
      (∀ i, |(a i : ℝ)| ≤ Real.exp p) →
      (∀ i, Real.exp ((p+C)^C) ≤ (lengths i : ℝ)) →
      (∀ v ∈ integerBox lengths, ∀ i,
        |MvPolynomial.eval (fun x => (start x : ℝ) + (q : ℝ) * v x)
          (lowTaggedPolynomial J d poly i) - c i -
          (β (fun x => start x + (q : ℤ) * v x) i : ℝ)| ≤ 1/2) →
      Real.exp (-p) ≤ ‖𝔼 v ∈ integerBox lengths,
        (Real.fourierChar (MvPolynomial.eval
          (fun i => (start i : ℝ) + (q : ℝ) * v i)
          (normalizedTwistFrequencyPolynomial M a poly)) : ℂ) *
          majorPhaseSample J d poly Ψ c F β R.eval
            (fun i => start i + (q : ℤ) * v i)‖ →
      (∀ h : Fin d, HasLayerSamplingRank (h.val + 1) (fun i => (lengths i : ℝ))
        (Real.exp ((p+C)^C)) (lowTaggedRetained J d W h)
        (lowTaggedTopPolynomial J d (fun j => residueAffine q start (poly j)))) →
      ∃ (fast : LieSubalgebra ℚ (weightedSubalgebra (lowTaggedWeight J d) d))
        (g : Fin (finrank ℚ (PairAlgebra (weightedSubalgebra (lowTaggedWeight J d) d) L)) →
          weightedSubalgebra (lowTaggedWeight J d) d)
        (Slow : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) ℝ)
        (RatPart : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) ℚ)
        (qOut : ℕ),
        (finrank ℚ (PairAlgebra (weightedSubalgebra (lowTaggedWeight J d) d) L) : ℝ) ≤ (p+C)^C ∧
        Submodule.span ℚ (Set.range g) = fast.toSubmodule ∧
        BasisGradedSubmodule (weightedBasis (lowTaggedWeight J d) d (lowTaggedWeight_pos J d))
          (weightedBasisGrade (lowTaggedWeight J d) d) fast.toSubmodule ∧
        (∀ j i, rationalLogHeight
          ((weightedBasis (lowTaggedWeight J d) d (lowTaggedWeight_pos J d)).repr (g j) i) ≤ (p+C)^C) ∧
        BasisGradedSubmodule (Pi.basisFun ℝ _) (lowTaggedWeight J d)
          ((fast.toSubmodule.baseChange ℝ).map
            (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra (lowTaggedWeight J d) d).subtype))) ∧
        (∀ h, lowTaggedRetained J d W h ≤ (fast.toSubmodule.baseChange ℝ).map
          (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra (lowTaggedWeight J d) d).subtype))) ∧
        realPolynomialMass Slow ≤ Real.exp ((p+C)^C) ∧
        (∀ α, |Slow.coeff α| ≤ Real.exp ((p+C)^C)) ∧
        0 < qOut ∧ (qOut : ℝ) ≤ Real.exp ((p+C)^C) ∧
        (fun α => RatPart.coeff α) ∈ denominatorGrid qOut ∧
        (∀ α, (RatPart.coeff α).den ≤ qOut) ∧
        Slow ∈ weightedSupportLE (Sum.elim (fun _ : X => 1) (lowTaggedWeight J d)) d ∧
        RatPart ∈ weightedSupportLE (Sum.elim (fun _ : X => 1) (lowTaggedWeight J d)) d ∧
        ∀ (u : X → ℝ) (z : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ),
          z ∈ (fast.toSubmodule.baseChange ℝ).map
            (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra (lowTaggedWeight J d) d).subtype)) →
          MvPolynomial.eval (Sum.elim u z)
            (weightedHomogeneousComponent (Sum.elim (fun _ : X => 1) (lowTaggedWeight J d)) d
              (jointResidueAffinePolynomial q start F)) =
            MvPolynomial.eval (Sum.elim (fun i => u i / (lengths i : ℝ))
              (fun j => z j - MvPolynomial.eval u
                (majorTranslationTopCoordinates (lowTaggedWeight J d)
                  (fun i => residueAffinePolynomial q start
                    (lowTaggedPolynomial J d poly i - MvPolynomial.C (c i))) j))) Slow +
              MvPolynomial.eval₂ (algebraMap ℚ ℝ) (Sum.elim u z) RatPart := by
  obtain ⟨aC, _, hprimitive⟩ := exists_majorRationalLift_detection_budget d
  obtain ⟨bC, _, hdetect⟩ :=
    exists_reduced_majorPolynomial_degree_twisted_correlation_decomposition d hd
  obtain ⟨C, hC, hbudget⟩ := exists_majorPhaseLowFourierExtraction_budget aC bC
  refine ⟨C, hC, ?_⟩
  intro m X L _ _ _ _ t e _ _ _ _ J _ _ D htd R poly hpoly W hcoeff Ψ c F hF β
    start q hq M hM a hhigh lengths hlengths p hp hR hcap hdim hMexp hΨ ha hlarge hβ hcorr hrank
  let w := lowTaggedWeight J d
  let hw := lowTaggedWeight_pos J d
  let hwd := lowTaggedWeight_le J d
  let := moduleTopology ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d) :=
    realification_moduleTopology_t2 (weightedBasis w d hw)
  let A := fun i => residueAffinePolynomial q start
    (lowTaggedPolynomial J d poly i - MvPolynomial.C (c i))
  let F' := jointResidueAffinePolynomial q start F
  let R' := R.scalarAffinePullback (q : ℚ) (fun i => (start i : ℚ))
  let β' := fun (v : X → ℤ) i => β (fun x => start x + (q : ℤ) * v x) i
  let T := rationalLiftCharacterTwist M (lowTaggedFrequency J d a) c
  let K := rationalLiftCharacterTwistLip M (lowTaggedFrequency J d a)
  let p' : ℝ := (p+aC)^aC+p+1
  have hpow : 0 ≤ (p+aC)^aC := by positivity
  have hpp' : p ≤ p' := by dsimp only [p']; linarith
  have hp' : 0 ≤ p' := hp.trans hpp'
  have hprimitive' : (p+aC)^aC ≤ p' := by dsimp only [p']; linarith
  have hfinal : (p'+bC)^bC ≤ (p+C)^C := (hbudget p hp).2.1
  have hdim' : ((Fintype.card X + Fintype.card (LowTaggedIndex J d) : ℕ) : ℝ) ≤ p := by
    apply le_trans _ hdim
    exact_mod_cast Nat.add_le_add_left (lowTaggedIndex_card_le J d) _
  obtain ⟨hgeometry, hlog⟩ := hprimitive (U := X) w hw hwd M hM Ψ
    (lowTaggedFrequency J d a) p hp hdim' hMexp hΨ (lowTaggedFrequency_bound J d a _ ha)
  have hA : ∀ i, (A i).totalDegree ≤ w i := fun i =>
    residueAffinePolynomial_totalDegree_le q start _ _
      ((MvPolynomial.totalDegree_sub_C_le _ _).trans (lowTaggedPolynomial_degree J d poly hpoly i))
  have hF' : F' ∈ weightedSupportLE (Sum.elim (fun _ : X => 1) w) d :=
    jointResidueAffinePolynomial_degree w q start hF
  have hzero : translatedIntegerBox (0 : X → ℤ) lengths = integerBox lengths := by
    ext v
    simp only [mem_translatedIntegerBox, mem_integerBox, Pi.zero_apply, zero_add]
  have hβ' : ∀ v ∈ translatedIntegerBox (0 : X → ℤ) lengths, ∀ i,
      |MvPolynomial.eval (fun x => (v x : ℝ)) (A i) - (β' v i : ℝ)| ≤ 1/2 := by
    rw [hzero]
    intro v hv i
    simpa only [A, β', residueAffinePolynomial_eval_real, map_sub, eval_C] using hβ v hv i
  have hcorr' : Real.exp (-p') ≤ ‖𝔼 v ∈ translatedIntegerBox (0 : X → ℤ) lengths,
      T (fun i => MvPolynomial.eval (fun x => (v x : ℝ)) (A i) - (β' v i : ℝ))
          (fun i => (β' v i : ZMod M)) *
        (Ψ.value (fun i => MvPolynomial.eval (fun x => (v x : ℝ)) (A i) - (β' v i : ℝ)) : ℂ) *
        (Real.fourierChar (MvPolynomial.eval (fun j => ((Sum.elim v (β' v) j : ℤ) : ℝ)) F') : ℂ) *
        R'.eval v‖ := by
    rw [hzero]
    apply (Real.exp_le_exp.mpr (neg_le_neg hpp')).trans
    convert hcorr using 1
    congr 1
    apply Finset.expect_congr rfl
    intro v _
    have hcast : (fun j => ((Sum.elim v (β' v) j : ℤ) : ℝ)) =
        Sum.elim (fun i => (v i : ℝ)) (fun i => (β' v i : ℝ)) := by
      funext j
      cases j <;> rfl
    rw [hcast]
    simpa only [T, A, β', F', R', Function.comp_def] using
      (majorPhase_affine_integrand J d poly Ψ c F β R start q M hM a hhigh v).symm
  have htop : ofCoordinates (R := ℝ) (Pi.basisFun ℝ _)
      (fun i => weightedHomogeneousComponent (fun _ : X => 1) (w i) (A i)) =
      lowTaggedTopPolynomial J d (fun j => residueAffine q start (poly j)) := by
    exact lowTaggedTopPolynomial_centered_residueAffine J d poly q start c
  have hTpos (i : X) : 0 < (lengths i : ℝ) := by exact_mod_cast hlengths i
  have hrank' (h : Fin d) : HasLayerSamplingRank (h.val+1) (fun i => (lengths i : ℝ))
      (Real.exp ((p'+bC)^bC)) (lowTaggedRetained J d W h)
      (ofCoordinates (R := ℝ) (Pi.basisFun ℝ _)
        (fun i => weightedHomogeneousComponent (fun _ : X => 1) (w i) (A i))) := by
    rw [htop]
    exact (hrank h).mono (Real.exp_le_exp.mpr hfinal) hTpos
  have hcoeff' α : coefficients (ofCoordinates (R := ℝ) (Pi.basisFun ℝ _)
      (fun i => weightedHomogeneousComponent (fun _ : X => 1) (w i) (A i))) α ∈
      ⨆ h, lowTaggedRetained J d W h := by
    rw [htop]
    exact lowTaggedTopPolynomial_residueAffine_coeff_mem_iSup J d poly W hcoeff q start α
  have hX : (Fintype.card X : ℝ) ≤ p' := by
    apply le_trans _ (hdim'.trans hpp')
    exact_mod_cast Nat.le_add_right (Fintype.card X) (Fintype.card (LowTaggedIndex J d))
  obtain ⟨fast, g, Slow, RatPart, qOut, hdimOut, hg, hgraded, hheight, hbasegraded,
      hret, hmass, hslow, hqOut, hqbound, hgrid, hden, hSlowW, hRatW, hidentity⟩ :=
    hdetect w hw hwd M hM D htd Ψ F' hF' A hA K T
      (fun x r => (rationalLiftCharacterTwist_norm M (lowTaggedFrequency J d a) c x r).le)
      (rationalLiftCharacterTwist_lipschitz M (lowTaggedFrequency J d a) c)
      R' p' hp' (GeometryComplexityLE.mono _ hgeometry hprimitive') (hlog.trans hprimitive')
      (hR.mono hpp') hcap 0 lengths hlengths hX
      (fun i => (Real.exp_le_exp.mpr hfinal).trans (hlarge i)) β' hβ' hcorr'
      (lowTaggedRetained J d W) hrank' hcoeff'
  exact ⟨fast, g, Slow, RatPart, qOut, hdimOut.trans hfinal, hg, hgraded,
    (fun j i => (hheight j i).trans hfinal), hbasegraded, hret,
    hmass.trans (Real.exp_le_exp.mpr hfinal),
    (fun α => (hslow α).trans (Real.exp_le_exp.mpr hfinal)), hqOut,
    hqbound.trans (Real.exp_le_exp.mpr hfinal), hgrid, hden, hSlowW, hRatW, hidentity⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial Module RationalFilteredNilmanifold PolynomialTranslationLie
open scoped TensorProduct NNReal BigOperators

theorem exists_majorPhase_detected_decomposition (m d : ℕ) (hd : 0 < d) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X L : Type} [Fintype X] [DecidableEq X]
      [LieRing L] [LieAlgebra ℚ L] {t e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (J : Fin m → Type) [∀ j, Fintype (J j)]
      {periodCap coverCap : ℝ} {Lip : ℝ≥0}
      (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
      (D : RationalFilteredNilmanifold L t e) (_htd : t < d)
      (R : D.Niltest (fun _ : X => 1))
      (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (_hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (_hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ U j)
      (Ψ : PatchKernel (Fintype.card (LowTaggedIndex J d)))
      (c : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ)
      (F : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) ℝ)
      (_hF : F ∈ weightedSupportLE
        (Sum.elim (fun _ : X => 1) (lowTaggedWeight J d)) d)
      (β : (X → ℤ) → Fin (Fintype.card (LowTaggedIndex J d)) → ℤ)
      (_hβ : ∀ u ∈ integerBox N, ∀ i,
        |MvPolynomial.eval (fun x => (u x : ℝ)) (lowTaggedPolynomial J d poly i) -
          c i - (β u i : ℝ)| ≤ 1 / 2)
      (p Rrank : ℝ), 0 ≤ p → R.ComplexityLE p → (R.normBound : ℝ) ≤ 1 →
      ((Fintype.card X + Fintype.card (Σ j, J j) : ℕ) : ℝ) ≤ p →
      (W.modulus : ℝ) ≤ Real.exp p → (W.cover : ℝ) ≤ Real.exp p →
      (Lip : ℝ) ≤ Real.exp p → (Ψ.lip : ℝ) ≤ Real.exp p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (N i : ℝ)) →
      Real.exp ((p + C) ^ C) ≤ Rrank →
      (∀ j, HasLayerSamplingRank (j.val + 1)
        (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
      Real.exp (-p) ≤ ‖𝔼 u ∈ integerBox N,
        W.eval N poly u * majorPhaseSample J d poly Ψ c F β R.eval u‖ →
      MajorPhaseDetectedConclusion (L := L) J d U poly c F N ((p + C) ^ C) := by
  obtain ⟨aC, _, hextract⟩ := exists_majorPhase_low_localized_correlating_frequency m d
  obtain ⟨bC, _, hdetect⟩ := exists_majorPhase_residue_detection d hd
  obtain ⟨C, hC, hbudget⟩ := exists_majorPhaseDetectedDecomposition_budget aC bC 1 m d
  refine ⟨C, hC, ?_⟩
  intro X L _ _ _ _ t e _ _ _ _ J _ periodCap coverCap Lip W D htd R N poly hpoly U hcoeff
    Ψ c F hF β hβ p Rrank hp hR hcap hdim hmod hcover hLip hΨ hN hRrank hrank hcorr
  let E : ℝ := (p+aC)^aC
  let Q : ℝ := E+p+1
  let G : ℝ := (Q+bC)^bC
  let B : ℝ := (p+C)^C
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hpQ : p ≤ Q := by dsimp [Q]; linarith
  have hEQ : E ≤ Q := by dsimp [Q]; linarith
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hb : E ≤ B ∧ E+(G+Q+1) ≤ B ∧ (m : ℝ)*p+(G+Q+1) ≤ B ∧
    (m : ℝ)*E+(G+Q+1) ≤ B ∧ (d : ℝ)*E+(G+Q+1) ≤ B ∧
    (d : ℝ)*p+(G+Q+1) ≤ B ∧ G+Q+1 ≤ B := by
      simpa only [E, Q, G, B, Nat.cast_one, pow_one] using hbudget p hp
  obtain ⟨hEB, hEGB, hmp, hmE, hdE, hdp, hGB⟩ := hb
  have hGle : G ≤ B := by linarith
  have hEGle : E+G ≤ B := by linarith
  have hNpos (i : X) : 0 < (N i : ℝ) := (Real.exp_pos B).trans_le (hN i)
  obtain ⟨start, lengths, a, hlengths, hlengthLower, hcomparison, hinside,
      ha, hselected, hhigh, _⟩ :=
    hextract J W D htd.le R hd N poly hpoly U hcoeff Ψ c F hF β hβ p Rrank hp hR hcap
      hdim hmod hcover hLip hΨ
      (fun i => (Real.exp_le_exp.mpr hEB).trans (hN i))
      ((Real.exp_le_exp.mpr hEB).trans hRrank) (fun j _ => hrank j) hcorr
  have hlong (i : X) : Real.exp G ≤ (lengths i : ℝ) := by
    calc
      Real.exp G = Real.exp (E+G) * Real.exp (-E) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp B * Real.exp (-E) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hEGle) (Real.exp_nonneg _)
      _ ≤ (N i : ℝ) * Real.exp (-E) :=
        mul_le_mul_of_nonneg_right (hN i) (Real.exp_nonneg _)
      _ ≤ _ := hlengthLower i
  let startInt := fun i => (start i : ℤ)
  have hsliceRank := majorPhase_residue_lowTagged_rank J d poly hpoly U N lengths
    hNpos hlengths W.modulus W.modulus_pos startInt p E G B Rrank hp hE hmod hcomparison
    hGle (by linarith) (by linarith) hRrank hrank
  have hβslice : ∀ v ∈ integerBox lengths, ∀ i,
      |MvPolynomial.eval (fun x => (startInt x : ℝ) + (W.modulus : ℝ) * v x)
        (lowTaggedPolynomial J d poly i) - c i -
        (β (fun x => startInt x + (W.modulus : ℤ) * v x) i : ℝ)| ≤ 1/2 := by
    intro v hv i
    simpa only [startInt, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
      hβ _ (hinside v hv) i
  have hselectedQ : Real.exp (-Q) ≤ ‖𝔼 v ∈ integerBox lengths,
      (Real.fourierChar (MvPolynomial.eval
        (fun i => (startInt i : ℝ) + (W.modulus : ℝ) * v i)
        (normalizedTwistFrequencyPolynomial W.cover a poly)) : ℂ) *
      majorPhaseSample J d poly Ψ c F β R.eval
        (fun i => startInt i + (W.modulus : ℤ) * v i)‖ := by
    simpa only [startInt, Int.cast_natCast] using
      (Real.exp_le_exp.mpr (neg_le_neg hEQ)).trans hselected
  let w := lowTaggedWeight J d
  let := weightedBasisIndex_finite w d (lowTaggedWeight_pos J d)
  let : Fintype (WeightedBasisIndex w d) := Fintype.ofFinite _
  obtain ⟨fast, g, Slow, RatPart, qOut, hcount, hgspan, hgraded, hgheight, hKgraded,
      hretained, hmass, _, hqOut, hqBound, hgrid, _, hSlow, hRat, hidentity⟩ :=
    hdetect J D htd R poly hpoly U hcoeff Ψ c F hF β startInt W.modulus W.modulus_pos
      W.cover W.cover_pos a hhigh lengths hlengths Q hQ (hR.mono hpQ) hcap
      (hdim.trans hpQ) (hcover.trans (Real.exp_le_exp.mpr hpQ))
      (hΨ.trans (Real.exp_le_exp.mpr hpQ))
      (fun i => (ha i).trans (Real.exp_le_exp.mpr hEQ)) hlong hβslice hselectedQ hsliceRank
  let K := (fast.toSubmodule.baseChange ℝ).map
    (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype))
  let A := fun i => lowTaggedPolynomial J d poly i - MvPolynomial.C (c i)
  have hA : ∀ i, (A i).totalDegree ≤ w i := fun i =>
    (MvPolynomial.totalDegree_sub_C_le _ _).trans (lowTaggedPolynomial_degree J d poly hpoly i)
  obtain ⟨Slow', RatPart', _, _, hidentity', hmass', hSlow', hRat', _, _, hgrid'⟩ :=
    algebraic_major_weighted_affine_top_pullback_decomposition K w (lowTaggedWeight_pos J d)
      d F hF A hA Slow RatPart W.modulus W.modulus_pos startInt
      (fun i => (N i : ℝ)) (fun i => (lengths i : ℝ)) hNpos
      (fun i => Nat.cast_pos.mpr (hlengths i)) hidentity
      (Real.exp E) (Real.exp G) (Real.one_le_exp hE) hcomparison d qOut hSlow hRat hmass hgrid
  have hmassFinal : realPolynomialMass Slow' ≤ Real.exp B :=
    hmass'.trans (pow_mul_exp_le_exp_of_le_budget (Real.exp_nonneg E) le_rfl hE
      le_rfl (by linarith : (d : ℝ)*E+G ≤ B))
  have hdenFinal : ((W.modulus^d*qOut : ℕ) : ℝ) ≤ Real.exp B :=
    nat_pow_mul_le_exp_of_le_budget hmod hqBound (by linarith : (d : ℝ)*p+G ≤ B)
  have hdenPos : 0 < W.modulus^d*qOut := Nat.mul_pos (pow_pos W.modulus_pos _) hqOut
  refine ⟨fast, g, Slow', RatPart', W.modulus^d*qOut,
    hcount.trans hGle, hgspan, hgraded, (fun j i => (hgheight j i).trans hGle),
    hKgraded, hretained, hmassFinal, ?_, hdenPos, hdenFinal, hgrid', ?_,
    hSlow', hRat', hidentity'⟩
  · exact fun α => (realPolynomialMass_coeff_le Slow' α).trans hmassFinal
  · exact fun α => den_le_of_mem_denominatorGrid hdenPos hgrid' α

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RestrictedGradeMajorMatching
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial PolynomialTranslationLie RationalFilteredNilmanifold
open scoped TensorProduct

def RestrictedMajorGradeCorrectionConclusion
    {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (wt : σ → ℕ) (fast : Submodule ℚ F.AssociatedGraded)
    (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
    (k : ℕ) (Z left right : F.RealPolynomialSymbolGroup wt)
    (K : Set (σ → ℝ))
    (slow rat : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast))) : Prop :=
  ∃ Astep Dstep : F.RealPolynomialSymbolGroup wt,
    Astep.coord = F.homogeneousQuotientSymbolLift b ω hF wt k (lift.baseChange ℝ)
      (weightedHomogeneousPart wt k slow) ∧
    Dstep.coord = F.homogeneousQuotientSymbolLift b ω hF wt k (lift.baseChange ℝ)
      (weightedHomogeneousPart wt k rat) ∧
    Astep.coord ∈ (F.polynomialSymbolFiltration wt).realification.layer k ∧
    Dstep.coord ∈ (F.polynomialSymbolFiltration wt).realification.layer k ∧
    (left * Astep) * ((left * Astep)⁻¹ * Z * (Dstep * right)⁻¹) * (Dstep * right) = Z ∧
    (∀ t, ∀ j < k,
      F.realSymbolGradeEvaluation b ω hF wt j t
        ((left * Astep)⁻¹ * Z * (Dstep * right)⁻¹).coord =
      F.realSymbolGradeEvaluation b ω hF wt j t (left⁻¹ * Z * right⁻¹).coord) ∧
    ∀ t ∈ K, ∀ j ≤ k,
      F.realSymbolGradeEvaluation b ω hF wt j t
        ((left * Astep)⁻¹ * Z * (Dstep * right)⁻¹).coord ∈ fast.baseChange ℝ

variable {m : ℕ} {X M : Type} [LieRing M] [LieAlgebra ℚ M]
variable {ι L η : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}
variable (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
variable (J : Fin m → Type) [∀ j, Fintype (J j)] (k : ℕ)
variable (fast : Submodule ℚ F.AssociatedGraded)
variable (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
variable (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)

local notation "base" => Fin (Fintype.card (LowTaggedIndex J k))
local notation "w" => lowTaggedWeight J k
local notation "wt" => Sum.elim (fun _ : X => 1) w
local notation "quotientReal" => ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)

variable (Z left right : F.RealPolynomialSymbolGroup
  (Sum.elim (fun _ : X => 1) (lowTaggedWeight J k)))
variable (K₀ : Set (X ⊕ Fin (Fintype.card (LowTaggedIndex J k)) → ℝ))
variable (Utag : ∀ j, Submodule ℝ (J j → ℝ))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ) (N : X → ℕ) (budget : ℝ)

local notation "chart" => normalizedRealPolynomialChart (fun i => (N i : ℝ))
  (majorTranslationTopCoordinates w
    (fun i => lowTaggedPolynomial J k poly i - MvPolynomial.C (c i)))

def RestrictedDetectedMajorGradeConclusion : Prop :=
  ∃ (detectedfast : η → LieSubalgebra ℚ (weightedSubalgebra w k))
    (gen : η → Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w k) M)) → weightedSubalgebra w k)
    (slow rat : VectorPolynomial (X ⊕ base) ℚ quotientReal) (q : ℕ),
    (∀ i, (finrank ℚ (PairAlgebra (weightedSubalgebra w k) M) : ℝ) ≤ budget ∧
      Submodule.span ℚ (Set.range (gen i)) = (detectedfast i).toSubmodule ∧
      BasisGradedSubmodule (weightedBasis w k (lowTaggedWeight_pos J k))
        (weightedBasisGrade w k) (detectedfast i).toSubmodule ∧
      ∀ j a, rationalLogHeight
        ((weightedBasis w k (lowTaggedWeight_pos J k)).repr (gen i j) a) ≤ budget) ∧
    (∀ i, BasisGradedSubmodule (Pi.basisFun ℝ base) w
      (majorPhaseDetectedRealBase J k (detectedfast i))) ∧
    (∀ i h, lowTaggedRetained J k Utag h ≤ majorPhaseDetectedRealBase J k (detectedfast i)) ∧
    (∀ i α, |basis.coord i (coefficients slow α)| ≤ Real.exp budget) ∧
    0 < q ∧ (q : ℝ) ≤ Real.exp ((Fintype.card η : ℝ) * budget) ∧
    (∀ i, realPolynomialCoefficientGrid q (coordinate (basis.coord i).toAddMonoidHom rat)) ∧
    RestrictedMajorGradeCorrectionConclusion (σ := X ⊕ base) F b ω hF wt fast lift k Z left right
      (gradedBaseIntersection K₀ (fun i => majorPhaseDetectedRealBase J k (detectedfast i)))
      (realChartSubstitute chart slow) rat

theorem restrictedDetectedMajorGradeConclusion_of_vector_detection
    (hfast : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω fast)
    (hsection : ∀ y, fast.mkQ (lift y) = y)
    (hK₀ : ∀ t ∈ K₀, ∀ r : ℚ,
      (fun i => (r : ℝ) ^ wt i * t i) ∈ K₀)
    (hlower : ∀ t ∈ K₀, ∀ j < k,
      F.realSymbolGradeEvaluation (σ := X ⊕ base) b ω hF wt j t
        (left⁻¹ * Z * right⁻¹).coord ∈ fast.baseChange ℝ)
    (hdetected : MajorPhaseVectorDetectedConclusion (L := M) J k Utag poly c N budget basis
      (F.realSymbolGradeQuotientPolynomial (σ := X ⊕ base) b ω hF wt fast k (left⁻¹ * Z * right⁻¹).coord)) :
    RestrictedDetectedMajorGradeConclusion (M := M)
      F b ω hF J k fast basis lift Z left right K₀ Utag poly c N budget := by
  obtain ⟨detectedfast, gen, slow, rat, q, hgen, hgrade, hretain, _, hcoeff,
    hq, hqB, hgrid, _, _, hvalue⟩ := hdetected
  let K := fun i => majorPhaseDetectedRealBase J k (detectedfast i)
  have hquot : ∀ t ∈ gradedBaseIntersection K₀ K,
      fast.mkQ.baseChange ℝ
        (F.realSymbolGradeEvaluation (σ := X ⊕ base) b ω hF wt k t (left⁻¹ * Z * right⁻¹).coord) =
        eval₂ t (realChartSubstitute chart slow) + eval₂ t rat := by
    intro t ht
    have h := hvalue (fun i => t (Sum.inl i)) (fun i => t (Sum.inr i)) ht.2
    have hsplit : Sum.elim (fun i => t (Sum.inl i)) (fun i => t (Sum.inr i)) = t := by
      funext i
      cases i <;> rfl
    rw [hsplit, F.realSymbolGradeQuotientPolynomial_eval] at h
    with_reducible exact h
  have hstep := F.restricted_symbol_major_grade_step (σ := X ⊕ base) b ω hF wt fast hfast lift hsection
    k Z left right K₀ (gradedBaseIntersection K₀ K) (gradedBaseIntersection_subset K₀ K)
    (gradedBaseIntersection_rat_dilation w K₀ K hgrade hK₀)
    (realChartSubstitute chart slow) rat hlower hquot
  unfold RestrictedDetectedMajorGradeConclusion
  refine ⟨detectedfast, gen, slow, rat, q, hgen, hgrade, hretain,
    hcoeff, hq, hqB, hgrid, ?_⟩
  unfold RestrictedMajorGradeCorrectionConclusion
  with_reducible exact hstep

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct NNReal BigOperators

theorem exists_restricted_grade_scalar_major_detections (m k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X L M ι η : Type} [Fintype X] [DecidableEq X]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s t e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (J : Fin m → Type) [∀ j, Fintype (J j)]
      (fast : Submodule ℚ F.AssociatedGraded)
      (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
      (residual : F.RealPolynomialSymbol (Sum.elim (fun _ : X => 1) (lowTaggedWeight J k)))
      {periodCap coverCap : ℝ} {Lip : ℝ≥0}
      (W : η → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
      (D : RationalFilteredNilmanifold M t e) (_htk : t < k)
      (R : η → D.Niltest (fun _ : X => 1))
      (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (_hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (_hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ U j)
      (Ψ : PatchKernel (Fintype.card (LowTaggedIndex J k)))
      (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ)
      (β : (X → ℤ) → Fin (Fintype.card (LowTaggedIndex J k)) → ℤ)
      (_hβ : ∀ u ∈ integerBox N, ∀ i,
        |MvPolynomial.eval (fun x => (u x : ℝ)) (lowTaggedPolynomial J k poly i) -
          c i - (β u i : ℝ)| ≤ 1 / 2)
      (p Rrank : ℝ), 0 ≤ p → (∀ j, (R j).ComplexityLE p) →
      (∀ j, ((R j).normBound : ℝ) ≤ 1) →
      ((Fintype.card X + Fintype.card (Σ j, J j) : ℕ) : ℝ) ≤ p →
      (∀ j, ((W j).modulus : ℝ) ≤ Real.exp p) →
      (∀ j, ((W j).cover : ℝ) ≤ Real.exp p) →
      (Lip : ℝ) ≤ Real.exp p → (Ψ.lip : ℝ) ≤ Real.exp p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (N i : ℝ)) →
      Real.exp ((p + C) ^ C) ≤ Rrank →
      (∀ j, HasLayerSamplingRank (j.val + 1)
        (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
      (∀ j, Real.exp (-p) ≤ ‖𝔼 u ∈ integerBox N,
        (W j).eval N poly u * majorPhaseSample J k poly Ψ c
          (coordinate (basis.coord j).toAddMonoidHom
            (F.realSymbolGradeQuotientPolynomial b ω hF
              (Sum.elim (fun _ : X => 1) (lowTaggedWeight J k)) fast k residual)) β (R j).eval u‖) →
      ∀ j, MajorPhaseDetectedConclusion (L := M) J k U poly c
        (coordinate (basis.coord j).toAddMonoidHom
          (F.realSymbolGradeQuotientPolynomial b ω hF
            (Sum.elim (fun _ : X => 1) (lowTaggedWeight J k)) fast k residual))
        N ((p + C) ^ C) := by
  obtain ⟨C, hC, hdetect⟩ := exists_majorPhase_detected_decomposition m k hk
  refine ⟨C, hC, ?_⟩
  intro X L M ι η _ _ _ _ _ _ s t e _ _ _ _ F b ω hF J _ fast basis residual
    periodCap coverCap Lip W D htk R N poly hpoly U hcoeff Ψ c β hβ p Rrank hp hR
    hRcap hdim hmod hcover hLip hΨ hN hRrank hrank hcorr j
  exact hdetect J (W j) D htk (R j) N poly hpoly U hcoeff Ψ c
    (coordinate (basis.coord j).toAddMonoidHom
      (F.realSymbolGradeQuotientPolynomial b ω hF
        (Sum.elim (fun _ : X => 1) (lowTaggedWeight J k)) fast k residual))
    (F.realSymbolGradeQuotientPolynomial_coordinate_weightedSupportLE b ω hF
      (Sum.elim (fun _ : X => 1) (lowTaggedWeight J k)) fast basis k residual j)
    β hβ p Rrank hp (hR j) (hRcap j) hdim (hmod j) (hcover j) hLip hΨ hN hRrank hrank (hcorr j)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct NNReal BigOperators

theorem exists_restricted_grade_vector_major_detection (m k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X L M ι η : Type} [Fintype X] [DecidableEq X] [Fintype η]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s t e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (J : Fin m → Type) [∀ j, Fintype (J j)]
      (fast : Submodule ℚ F.AssociatedGraded)
      (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
      (residual : F.RealPolynomialSymbol (Sum.elim (fun _ : X => 1) (lowTaggedWeight J k)))
      {periodCap coverCap : ℝ} {Lip : ℝ≥0}
      (W : η → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
      (D : RationalFilteredNilmanifold M t e) (_htk : t < k)
      (R : η → D.Niltest (fun _ : X => 1))
      (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (_hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (_hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ U j)
      (Ψ : PatchKernel (Fintype.card (LowTaggedIndex J k)))
      (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ)
      (β : (X → ℤ) → Fin (Fintype.card (LowTaggedIndex J k)) → ℤ)
      (_hβ : ∀ u ∈ integerBox N, ∀ i,
        |MvPolynomial.eval (fun x => (u x : ℝ)) (lowTaggedPolynomial J k poly i) -
          c i - (β u i : ℝ)| ≤ 1 / 2)
      (p Rrank : ℝ), 0 ≤ p → (∀ j, (R j).ComplexityLE p) →
      (∀ j, ((R j).normBound : ℝ) ≤ 1) →
      ((Fintype.card X + Fintype.card (Σ j, J j) : ℕ) : ℝ) ≤ p →
      (∀ j, ((W j).modulus : ℝ) ≤ Real.exp p) →
      (∀ j, ((W j).cover : ℝ) ≤ Real.exp p) →
      (Lip : ℝ) ≤ Real.exp p → (Ψ.lip : ℝ) ≤ Real.exp p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (N i : ℝ)) →
      Real.exp ((p + C) ^ C) ≤ Rrank →
      (∀ j, HasLayerSamplingRank (j.val + 1)
        (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
      (∀ j, Real.exp (-p) ≤ ‖𝔼 u ∈ integerBox N,
        (W j).eval N poly u * majorPhaseSample J k poly Ψ c
          (coordinate (basis.coord j).toAddMonoidHom
            (F.realSymbolGradeQuotientPolynomial b ω hF
              (Sum.elim (fun _ : X => 1) (lowTaggedWeight J k)) fast k residual)) β (R j).eval u‖) →
      MajorPhaseVectorDetectedConclusion (L := M) J k U poly c N ((p + C) ^ C) basis
        (F.realSymbolGradeQuotientPolynomial b ω hF
          (Sum.elim (fun _ : X => 1) (lowTaggedWeight J k)) fast k residual) := by
  obtain ⟨C, hC, hdetect⟩ := exists_restricted_grade_scalar_major_detections m k hk
  refine ⟨C, hC, ?_⟩
  intro X L M ι η _ _ _ _ _ _ _ s t e _ _ _ _ F b ω hF J _ fast basis residual
    periodCap coverCap Lip W D htk R N poly hpoly U hcoeff Ψ c β hβ p Rrank hp hR
    hRcap hdim hmod hcover hLip hΨ hN hRrank hrank hcorr
  have hscalar := hdetect F b ω hF J fast basis residual W D htk R N poly hpoly U hcoeff
    Ψ c β hβ p Rrank hp hR hRcap hdim hmod hcover hLip hΨ hN hRrank hrank hcorr
  exact majorPhaseVectorDetectedConclusion_of_coordinates J k U poly c N ((p + C) ^ C) basis
    (F.realSymbolGradeQuotientPolynomial b ω hF
      (Sum.elim (fun _ : X => 1) (lowTaggedWeight J k)) fast k residual)
    (F.realSymbolGradeQuotientPolynomial_homogeneous b ω hF
      (Sum.elim (fun _ : X => 1) (lowTaggedWeight J k)) fast k residual) hscalar

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct NNReal BigOperators

theorem exists_restricted_grade_major_matching (m k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X L M ι η : Type} [Fintype X] [DecidableEq X] [Fintype η]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s t e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (J : Fin m → Type) [∀ j, Fintype (J j)]
      (fast : Submodule ℚ F.AssociatedGraded)
      (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
      (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
      (_hfast : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω fast)
      (_hsection : ∀ y, fast.mkQ (lift y) = y)
      (Z left right : F.RealPolynomialSymbolGroup (Sum.elim (fun _ : X => 1) (lowTaggedWeight J k)))
      (K₀ : Set (X ⊕ Fin (Fintype.card (LowTaggedIndex J k)) → ℝ))
      (_hK₀ : ∀ t ∈ K₀, ∀ r : ℚ,
        (fun i => (r : ℝ) ^ Sum.elim (fun _ : X => 1) (lowTaggedWeight J k) i * t i) ∈ K₀)
      (_hlower : ∀ t ∈ K₀, ∀ j < k,
        F.realSymbolGradeEvaluation b ω hF (Sum.elim (fun _ : X => 1) (lowTaggedWeight J k)) j t
          (left⁻¹ * Z * right⁻¹).coord ∈ fast.baseChange ℝ)
      {periodCap coverCap : ℝ} {Lip : ℝ≥0}
      (W : η → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
      (D : RationalFilteredNilmanifold M t e) (_htk : t < k)
      (R : η → D.Niltest (fun _ : X => 1))
      (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (_hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (_hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ U j)
      (Ψ : PatchKernel (Fintype.card (LowTaggedIndex J k)))
      (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ)
      (β : (X → ℤ) → Fin (Fintype.card (LowTaggedIndex J k)) → ℤ)
      (_hβ : ∀ u ∈ integerBox N, ∀ i,
        |MvPolynomial.eval (fun x => (u x : ℝ)) (lowTaggedPolynomial J k poly i) -
          c i - (β u i : ℝ)| ≤ 1 / 2)
      (p Rrank : ℝ), 0 ≤ p → (∀ j, (R j).ComplexityLE p) →
      (∀ j, ((R j).normBound : ℝ) ≤ 1) →
      ((Fintype.card X + Fintype.card (Σ j, J j) : ℕ) : ℝ) ≤ p →
      (∀ j, ((W j).modulus : ℝ) ≤ Real.exp p) →
      (∀ j, ((W j).cover : ℝ) ≤ Real.exp p) →
      (Lip : ℝ) ≤ Real.exp p → (Ψ.lip : ℝ) ≤ Real.exp p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (N i : ℝ)) →
      Real.exp ((p + C) ^ C) ≤ Rrank →
      (∀ j, HasLayerSamplingRank (j.val + 1)
        (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
      (∀ j, Real.exp (-p) ≤ ‖𝔼 u ∈ integerBox N,
        (W j).eval N poly u * majorPhaseSample J k poly Ψ c
          (coordinate (basis.coord j).toAddMonoidHom
            (F.realSymbolGradeQuotientPolynomial b ω hF
              (Sum.elim (fun _ : X => 1) (lowTaggedWeight J k)) fast k (left⁻¹ * Z * right⁻¹).coord)) β (R j).eval u‖) →
      RestrictedDetectedMajorGradeConclusion (M := M) F b ω hF J k fast basis lift
        Z left right K₀ U poly c N ((p + C) ^ C) := by
  obtain ⟨C, hC, hdetect⟩ := exists_restricted_grade_vector_major_detection m k hk
  refine ⟨C, hC, ?_⟩
  intro X L M ι η _ _ _ _ _ _ _ s t e _ _ _ _ F b ω hF J _ fast basis lift hfast hsection
    Z left right K₀ hK₀ hlower periodCap coverCap Lip W D htk R N poly hpoly U hcoeff
    Ψ c β hβ p Rrank hp hR hRcap hdim hmod hcover hLip hΨ hN hRrank hrank hcorr
  have hdetected := hdetect F b ω hF J fast basis (left⁻¹ * Z * right⁻¹).coord
    W D htk R N poly hpoly U hcoeff Ψ c β hβ p Rrank hp hR hRcap hdim hmod hcover
    hLip hΨ hN hRrank hrank hcorr
  exact restrictedDetectedMajorGradeConclusion_of_vector_detection F b ω hF J k fast basis lift
    Z left right K₀ U poly c N ((p + C) ^ C) hfast hsection hK₀ hlower hdetected

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RationalTaggedConstraintHistory
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} (J : Fin m → Type*) [∀ j, Fintype (J j)]

theorem lowTaggedIndex_injective (d : ℕ) :
    Function.Injective (lowTaggedIndex J d) := by
  intro i k h
  apply (Fintype.equivFin (LowTaggedIndex J d)).symm.injective
  apply Subtype.ext
  exact h

theorem lowTaggedIndex_mem_range_iff (d : ℕ) (i : Σ j, J j) :
    i ∈ Set.range (lowTaggedIndex J d) ↔ i.1.val + 1 ≤ d := by
  constructor
  · rintro ⟨k, rfl⟩
    exact lowTaggedIndex_property J d k
  · intro hi
    refine ⟨lowTaggedSlot J d i.1 hi i.2, ?_⟩
    exact lowTaggedIndex_slot J d i.1 hi i.2

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} (J : Fin m → Type*) [∀ j, Fintype (J j)] {X : Type*}

abbrev fullTaggedVariableWeight : X ⊕ (Σ j, J j) → ℕ :=
  Sum.elim (fun _ => 1) (fun i => i.1.val + 1)

noncomputable abbrev lowTaggedVariableWeight (d : ℕ) :
    X ⊕ Fin (Fintype.card (LowTaggedIndex J d)) → ℕ :=
  Sum.elim (fun _ => 1) (lowTaggedWeight J d)

noncomputable def lowTaggedVariableEmbedding (d : ℕ) :
    (X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) ↪ (X ⊕ (Σ j, J j)) :=
  (Function.Embedding.refl X).sumMap ⟨lowTaggedIndex J d, lowTaggedIndex_injective J d⟩

@[simp] theorem lowTaggedVariableEmbedding_inl (d : ℕ) (x : X) :
    lowTaggedVariableEmbedding (X := X) J d (Sum.inl x) = Sum.inl x := rfl

@[simp] theorem lowTaggedVariableEmbedding_inr (d : ℕ)
    (i : Fin (Fintype.card (LowTaggedIndex J d))) :
    lowTaggedVariableEmbedding (X := X) J d (Sum.inr i) =
      Sum.inr (lowTaggedIndex J d i) := rfl

theorem lowTaggedVariableEmbedding_injective (d : ℕ) :
    Function.Injective (lowTaggedVariableEmbedding (X := X) J d) :=
  (lowTaggedVariableEmbedding J d).injective

@[simp] theorem lowTaggedVariableEmbedding_weight (d : ℕ)
    (v : X ⊕ Fin (Fintype.card (LowTaggedIndex J d))) :
    fullTaggedVariableWeight J (lowTaggedVariableEmbedding J d v) =
      lowTaggedVariableWeight J d v := by
  cases v <;> rfl

omit [∀ j, Fintype (J j)] in
theorem fullTaggedVariableWeight_pos (v : X ⊕ (Σ j, J j)) :
    0 < fullTaggedVariableWeight J v := by
  cases v with
  | inl x => exact Nat.zero_lt_one
  | inr i => exact Nat.succ_pos _

@[simp] theorem lowTaggedVariableEmbedding_slot (d : ℕ) (j : Fin m)
    (hj : j.val + 1 ≤ d) (k : J j) :
    lowTaggedVariableEmbedding (X := X) J d (Sum.inr (lowTaggedSlot J d j hj k)) =
      Sum.inr ⟨j, k⟩ := by
  simp only [lowTaggedVariableEmbedding_inr, lowTaggedIndex_slot]

theorem lowTaggedVariableEmbedding_inr_mem_range_iff (d : ℕ) (i : Σ j, J j) :
    (Sum.inr i : X ⊕ (Σ j, J j)) ∈ Set.range (lowTaggedVariableEmbedding J d) ↔
      i.1.val + 1 ≤ d := by
  constructor
  · rintro ⟨v, hv⟩
    cases v with
    | inl x => simp only [lowTaggedVariableEmbedding_inl, Sum.inl_ne_inr] at hv
    | inr n =>
      have hn : lowTaggedIndex J d n = i := Sum.inr.inj hv
      rw [← hn]
      exact lowTaggedIndex_property J d n
  · intro hi
    exact ⟨Sum.inr (lowTaggedSlot J d i.1 hi i.2), lowTaggedVariableEmbedding_slot J d i.1 hi i.2⟩

theorem lowTaggedVariableEmbedding_high_not_mem_range (d : ℕ) (j : Fin m)
    (hj : d < j.val + 1) (k : J j) :
    (Sum.inr ⟨j, k⟩ : X ⊕ (Σ j, J j)) ∉ Set.range (lowTaggedVariableEmbedding J d) := by
  rw [lowTaggedVariableEmbedding_inr_mem_range_iff]
  exact not_le_of_gt hj

theorem lowTaggedVariableEmbedding_mem_range_of_weight_le (d : ℕ)
    (v : X ⊕ (Σ j, J j)) (hv : fullTaggedVariableWeight J v ≤ d) :
    v ∈ Set.range (lowTaggedVariableEmbedding J d) := by
  cases v with
  | inl x => exact ⟨Sum.inl x, rfl⟩
  | inr i => exact (lowTaggedVariableEmbedding_inr_mem_range_iff J d i).mpr hv

theorem lowTaggedVariableEmbedding_comp_sum_elim {A : Type*} (d : ℕ)
    (u : X → A) (z : (Σ j, J j) → A) :
    (Sum.elim u z) ∘ lowTaggedVariableEmbedding J d =
      Sum.elim u (z ∘ lowTaggedIndex J d) := by
  funext v
  cases v <;> rfl

theorem lowTaggedVariableEmbedding_eval_coordinates (d : ℕ)
    (u : X → ℝ) (z : ∀ j, J j → ℝ) :
    (Sum.elim u (fun i : Σ j, J j => z i.1 i.2)) ∘ lowTaggedVariableEmbedding J d =
      Sum.elim u (lowTaggedCoordinates J d z) := by
  funext v
  cases v <;> rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open _root_.MvPolynomial _root_.OAI.MvPolynomial

variable {m : ℕ} (J : Fin m → Type*) [∀ j, Fintype (J j)]
    {X R : Type*} [CommRing R]

noncomputable def lowTaggedRestrictionVariables (k : ℕ) :
    X ⊕ (Σ j, J j) → MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) R := by
  classical
  exact Sum.elim (fun x => MvPolynomial.X (Sum.inl x))
    (fun a => if h : a.1.val + 1 ≤ k then
      MvPolynomial.X (Sum.inr (lowTaggedSlot J k a.1 h a.2)) else 0)

noncomputable def lowTaggedRestrict (k : ℕ) :
    MvPolynomial (X ⊕ (Σ j, J j)) R →ₐ[R]
      MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) R :=
  aeval (lowTaggedRestrictionVariables (X := X) (R := R) J k)

 theorem lowTaggedRestrictionVariables_isWeightedHomogeneous (k : ℕ)
    (i : X ⊕ (Σ j, J j)) :
    (lowTaggedRestrictionVariables (R := R) J k i).IsWeightedHomogeneous
      (lowTaggedVariableWeight J k) (fullTaggedVariableWeight J i) := by
  classical
  cases i with
  | inl x => exact isWeightedHomogeneous_X (R := R) (lowTaggedVariableWeight J k) (Sum.inl x)
  | inr a =>
    by_cases h : a.1.val + 1 ≤ k
    · simp only [lowTaggedRestrictionVariables, Sum.elim_inr, dite_eq_left h]
      have he : lowTaggedVariableWeight (X := X) J k (Sum.inr (lowTaggedSlot J k a.1 h a.2)) =
          a.1.val + 1 := by
        simp only [lowTaggedVariableWeight, Sum.elim_inr, lowTaggedWeight, lowTaggedIndex_slot]
      exact he ▸ isWeightedHomogeneous_X (R := R) (lowTaggedVariableWeight J k)
        (Sum.inr (lowTaggedSlot J k a.1 h a.2))
    · simp only [lowTaggedRestrictionVariables, Sum.elim_inr, dite_eq_right h]
      exact isWeightedHomogeneous_zero R _ _

 theorem lowTaggedRestrict_isWeightedHomogeneous (k : ℕ)
    {P : MvPolynomial (X ⊕ (Σ j, J j)) R} {n : ℕ}
    (hP : P.IsWeightedHomogeneous (fullTaggedVariableWeight J) n) :
    (lowTaggedRestrict J k P).IsWeightedHomogeneous (lowTaggedVariableWeight J k) n :=
  aeval_isWeightedHomogeneous _ _ _ (lowTaggedRestrictionVariables_isWeightedHomogeneous J k) hP

 theorem lowTaggedRestrict_weightedSupportLE (k : ℕ)
    {P : MvPolynomial (X ⊕ (Σ j, J j)) R} {n : ℕ}
    (hP : P ∈ weightedSupportLE (fullTaggedVariableWeight J) n) :
    lowTaggedRestrict J k P ∈ weightedSupportLE (lowTaggedVariableWeight J k) n := by
  apply weightedSupportLE_aeval _ _ _ _ hP
  intro i α hα
  exact (lowTaggedRestrictionVariables_isWeightedHomogeneous (R := R) J k i
    (mem_support_iff.mp hα)).le

 theorem lowTaggedRestrict_weightedHomogeneousComponent (k n : ℕ)
    (P : MvPolynomial (X ⊕ (Σ j, J j)) R) :
    lowTaggedRestrict J k (weightedHomogeneousComponent (fullTaggedVariableWeight J) n P) =
      weightedHomogeneousComponent (lowTaggedVariableWeight J k) n (lowTaggedRestrict J k P) :=
  aeval_weightedHomogeneousComponent _ _ _ (lowTaggedRestrictionVariables_isWeightedHomogeneous J k) n P

 theorem rename_lowTaggedRestrictionVariables_of_weight_le (k : ℕ)
    (i : X ⊕ (Σ j, J j)) (hi : fullTaggedVariableWeight J i ≤ k) :
    rename (lowTaggedVariableEmbedding J k) (lowTaggedRestrictionVariables (R := R) J k i) = MvPolynomial.X i := by
  classical
  cases i with
  | inl x => simp only [lowTaggedRestrictionVariables, Sum.elim_inl, rename_X,
      lowTaggedVariableEmbedding_inl]
  | inr a =>
    have ha : a.1.val + 1 ≤ k := hi
    simp only [lowTaggedRestrictionVariables, Sum.elim_inr, dite_eq_left ha, rename_X,
      lowTaggedVariableEmbedding_slot]

theorem rename_lowTaggedRestrict (k : ℕ) (P : MvPolynomial (X ⊕ (Σ j, J j)) R)
    (hP : P ∈ weightedSupportLE (fullTaggedVariableWeight J) k) :
    rename (lowTaggedVariableEmbedding J k) (lowTaggedRestrict J k P) = P := by
  classical
  have hcomp : (rename (R := R) (lowTaggedVariableEmbedding (X := X) J k)).comp
      (lowTaggedRestrict J k) =
      aeval (fun i => rename (lowTaggedVariableEmbedding J k)
        (lowTaggedRestrictionVariables (R := R) J k i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, lowTaggedRestrict, aeval_X]
  change ((rename (lowTaggedVariableEmbedding J k)).comp (lowTaggedRestrict J k)) P = P
  rw [hcomp]
  calc
    _ = aeval (MvPolynomial.X : (X ⊕ (Σ j, J j)) → MvPolynomial (X ⊕ (Σ j, J j)) R) P :=
      aeval_eq_of_weightedSupportLE hP _ _
        (rename_lowTaggedRestrictionVariables_of_weight_le J k)
    _ = P := by simp

 theorem lowTaggedRestrict_eval (k : ℕ) (P : MvPolynomial (X ⊕ (Σ j, J j)) R)
    (hP : P ∈ weightedSupportLE (fullTaggedVariableWeight J) k)
    (u : X → R) (z : (Σ j, J j) → R) :
    MvPolynomial.eval (Sum.elim u z) P =
      MvPolynomial.eval (Sum.elim u (z ∘ lowTaggedIndex J k)) (lowTaggedRestrict J k P) := by
  conv_lhs => rw [← rename_lowTaggedRestrict J k P hP]
  rw [eval_rename, lowTaggedVariableEmbedding_comp_sum_elim]

 theorem lowTaggedRestrict_eval_coordinates (k : ℕ)
    (P : MvPolynomial (X ⊕ (Σ j, J j)) ℝ)
    (hP : P ∈ weightedSupportLE (fullTaggedVariableWeight J) k)
    (u : X → ℝ) (z : ∀ j, J j → ℝ) :
    MvPolynomial.eval (Sum.elim u (fun a : Σ j, J j => z a.1 a.2)) P =
      MvPolynomial.eval (Sum.elim u (lowTaggedCoordinates J k z)) (lowTaggedRestrict J k P) :=
  lowTaggedRestrict_eval J k P hP u (fun a => z a.1 a.2)

 theorem lowTaggedRestrict_eval₂ {S : Type*} [CommRing S] (φ : R →+* S)
    (k : ℕ) (P : MvPolynomial (X ⊕ (Σ j, J j)) R)
    (hP : P ∈ weightedSupportLE (fullTaggedVariableWeight J) k)
    (u : X → S) (z : (Σ j, J j) → S) :
    MvPolynomial.eval₂ φ (Sum.elim u z) P =
      MvPolynomial.eval₂ φ (Sum.elim u (z ∘ lowTaggedIndex J k)) (lowTaggedRestrict J k P) := by
  conv_lhs => rw [← rename_lowTaggedRestrict J k P hP]
  rw [MvPolynomial.eval₂_rename, lowTaggedVariableEmbedding_comp_sum_elim]

 theorem lowTaggedRestrict_eval₂_coordinates (φ : R →+* ℝ) (k : ℕ)
    (P : MvPolynomial (X ⊕ (Σ j, J j)) R)
    (hP : P ∈ weightedSupportLE (fullTaggedVariableWeight J) k)
    (u : X → ℝ) (z : ∀ j, J j → ℝ) :
    MvPolynomial.eval₂ φ (Sum.elim u (fun a : Σ j, J j => z a.1 a.2)) P =
      MvPolynomial.eval₂ φ (Sum.elim u (lowTaggedCoordinates J k z)) (lowTaggedRestrict J k P) :=
  lowTaggedRestrict_eval₂ J φ k P hP u (fun a => z a.1 a.2)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial

variable {m : ℕ} (J : Fin m → Type*) [∀ j, Fintype (J j)]
    {X R : Type*} [CommRing R]

theorem lowTaggedRestrict_eq_killCompl (k : ℕ) :
    lowTaggedRestrict (X := X) (R := R) J k =
      killCompl (lowTaggedVariableEmbedding (X := X) J k).injective := by
  classical
  apply MvPolynomial.algHom_ext
  intro i
  cases i with
  | inl x =>
    simp only [lowTaggedRestrict, aeval_X, lowTaggedRestrictionVariables, Sum.elim_inl]
    simpa only [rename_X, lowTaggedVariableEmbedding_inl] using
      (killCompl_rename_app (lowTaggedVariableEmbedding (X := X) J k).injective
        (MvPolynomial.X (Sum.inl x) : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) R)).symm
  | inr a =>
    by_cases ha : a.1.val + 1 ≤ k
    · simp only [lowTaggedRestrict, aeval_X, lowTaggedRestrictionVariables,
        Sum.elim_inr, dite_eq_left ha]
      simpa only [rename_X, lowTaggedVariableEmbedding_slot] using
        (killCompl_rename_app (lowTaggedVariableEmbedding (X := X) J k).injective
          (MvPolynomial.X (Sum.inr (lowTaggedSlot J k a.1 ha a.2)) :
            MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) R)).symm
    · have hn : (Sum.inr a : X ⊕ (Σ j, J j)) ∉
          Set.range (lowTaggedVariableEmbedding J k) := by
        rwa [lowTaggedVariableEmbedding_inr_mem_range_iff]
      simp only [lowTaggedRestrict, aeval_X, lowTaggedRestrictionVariables,
        Sum.elim_inr, dite_eq_right ha, killCompl, aeval_X, dite_eq_right hn]

@[simp] theorem lowTaggedRestrict_rename (k : ℕ)
    (Q : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) R) :
    lowTaggedRestrict J k (rename (lowTaggedVariableEmbedding J k) Q) = Q := by
  rw [lowTaggedRestrict_eq_killCompl, killCompl_rename_app]

theorem lowTaggedRestrict_coeff (k : ℕ)
    (P : MvPolynomial (X ⊕ (Σ j, J j)) R)
    (α : (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) →₀ ℕ) :
    (lowTaggedRestrict J k P).coeff α =
      P.coeff (α.embDomain (lowTaggedVariableEmbedding J k)) := by
  rw [lowTaggedRestrict_eq_killCompl, coeff_killCompl, Finsupp.embDomain_eq_mapDomain]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct BigOperators

variable {m : ℕ} (J : Fin m → Type*) [∀ j, Fintype (J j)]
    {X R S V : Type*} [CommRing R] [CommRing S]
    [AddCommGroup V] [Module R V]

noncomputable def lowTaggedVectorRestrict (k : ℕ) :
    VectorPolynomial (X ⊕ (Σ j, J j)) R V →ₗ[R]
      VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) R V :=
  (lowTaggedRestrict (X := X) (R := R) J k).toLinearMap.rTensor V

noncomputable def lowTaggedVectorExtend (k : ℕ) :
    VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) R V →ₗ[R]
      VectorPolynomial (X ⊕ (Σ j, J j)) R V :=
  (MvPolynomial.rename (R := R) (lowTaggedVariableEmbedding (X := X) J k)).toLinearMap.rTensor V

@[simp] theorem lowTaggedVectorRestrict_tmul (k : ℕ)
    (P : MvPolynomial (X ⊕ (Σ j, J j)) R) (v : V) :
    lowTaggedVectorRestrict J k (P ⊗ₜ[R] v) = lowTaggedRestrict J k P ⊗ₜ[R] v := rfl

@[simp] theorem lowTaggedVectorExtend_tmul (k : ℕ)
    (P : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) R) (v : V) :
    lowTaggedVectorExtend J k (P ⊗ₜ[R] v) =
      MvPolynomial.rename (lowTaggedVariableEmbedding J k) P ⊗ₜ[R] v := rfl

theorem lowTaggedVectorExtend_restrict (k : ℕ)
    (P : VectorPolynomial (X ⊕ (Σ j, J j)) R V)
    (hP : DegreeLE (fullTaggedVariableWeight J) k P) :
    lowTaggedVectorExtend J k (lowTaggedVectorRestrict J k P) = P := by
  classical
  rw [← sum_monomial_coefficients P]
  simp only [Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro α hα
  have hαk : Finsupp.weight (fullTaggedVariableWeight J) α ≤ k :=
    (degreeLE_iff _ _ P).mp hP α hα
  rw [monomial, lowTaggedVectorRestrict_tmul, lowTaggedVectorExtend_tmul]
  rw [rename_lowTaggedRestrict J k]
  exact weightedSupportLE_mono hαk
    (weightedSupportLE_monomial (fullTaggedVariableWeight J) α (1 : R))

theorem lowTaggedVectorRestrict_weightedHomogeneousPart (k n : ℕ)
    (P : VectorPolynomial (X ⊕ (Σ j, J j)) R V) :
    lowTaggedVectorRestrict J k (weightedHomogeneousPart (fullTaggedVariableWeight J) n P) =
      weightedHomogeneousPart (lowTaggedVariableWeight J k) n (lowTaggedVectorRestrict J k P) := by
  induction P using TensorProduct.inductionOn with
  | tmul P v =>
    rw [weightedHomogeneousPart_tmul, lowTaggedVectorRestrict_tmul,
      lowTaggedVectorRestrict_tmul, weightedHomogeneousPart_tmul,
      lowTaggedRestrict_weightedHomogeneousComponent]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

theorem lowTaggedVectorExtend_weightedHomogeneousPart (k n : ℕ)
    (P : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) R V) :
    lowTaggedVectorExtend J k (weightedHomogeneousPart (lowTaggedVariableWeight J k) n P) =
      weightedHomogeneousPart (fullTaggedVariableWeight J) n (lowTaggedVectorExtend J k P) := by
  have hX (i : X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) :
      (MvPolynomial.X (lowTaggedVariableEmbedding J k i) :
        MvPolynomial (X ⊕ (Σ j, J j)) R).IsWeightedHomogeneous
        (fullTaggedVariableWeight J) (lowTaggedVariableWeight J k i) := by
    rw [← lowTaggedVariableEmbedding_weight J k i]
    exact MvPolynomial.isWeightedHomogeneous_X (R := R)
      (fullTaggedVariableWeight J) (lowTaggedVariableEmbedding J k i)
  induction P using TensorProduct.inductionOn with
  | tmul P v =>
    rw [weightedHomogeneousPart_tmul, lowTaggedVectorExtend_tmul,
      lowTaggedVectorExtend_tmul, weightedHomogeneousPart_tmul]
    simp only [MvPolynomial.rename_eq_aeval]
    exact congrArg (fun Q => Q ⊗ₜ[R] v)
      (aeval_weightedHomogeneousComponent (lowTaggedVariableWeight J k)
        (fullTaggedVariableWeight J) (MvPolynomial.X ∘ lowTaggedVariableEmbedding J k)
        hX n P)
  | add P Q hP hQ => simp only [map_add, hP, hQ]

theorem lowTaggedVectorRestrict_homogeneous (k : ℕ)
    (P : VectorPolynomial (X ⊕ (Σ j, J j)) R V)
    (hP : ∀ α, Finsupp.weight (fullTaggedVariableWeight J) α ≠ k → coefficients P α = 0)
    (α : (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) →₀ ℕ)
    (hα : Finsupp.weight (lowTaggedVariableWeight J k) α ≠ k) :
    coefficients (lowTaggedVectorRestrict J k P) α = 0 := by
  have h := lowTaggedVectorRestrict_weightedHomogeneousPart J k k P
  rw [weightedHomogeneousPart_eq_self hP] at h
  rw [h]
  exact weightedHomogeneousPart_homogeneous _ _ _ _ hα

section Evaluation

variable [Algebra R S] [Module S V] [IsScalarTower R S V]

theorem lowTaggedVectorExtend_eval₂ (k : ℕ)
    (P : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) R V)
    (x : X ⊕ (Σ j, J j) → S) :
    eval₂ x (lowTaggedVectorExtend J k P) =
      eval₂ (x ∘ lowTaggedVariableEmbedding J k) P := by
  induction P using TensorProduct.inductionOn with
  | tmul P v =>
    rw [lowTaggedVectorExtend_tmul, eval₂_tmul, eval₂_tmul, MvPolynomial.aeval_rename]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

theorem lowTaggedVectorRestrict_eval₂ (k : ℕ)
    (P : VectorPolynomial (X ⊕ (Σ j, J j)) R V)
    (hP : DegreeLE (fullTaggedVariableWeight J) k P)
    (x : X ⊕ (Σ j, J j) → S) :
    eval₂ x P = eval₂ (x ∘ lowTaggedVariableEmbedding J k) (lowTaggedVectorRestrict J k P) := by
  rw [← lowTaggedVectorExtend_eval₂, lowTaggedVectorExtend_restrict J k P hP]

end Evaluation

theorem lowTaggedVectorRestrict_eval_real [Algebra R ℝ] [Module ℝ V] [IsScalarTower R ℝ V]
    (k : ℕ) (P : VectorPolynomial (X ⊕ (Σ j, J j)) R V)
    (hP : DegreeLE (fullTaggedVariableWeight J) k P)
    (u : X → ℝ) (z : ∀ j, J j → ℝ) :
    eval₂ (Sum.elim u (fun a : Σ j, J j => z a.1 a.2)) P =
      eval₂ (Sum.elim u (lowTaggedCoordinates J k z)) (lowTaggedVectorRestrict J k P) := by
  rw [lowTaggedVectorRestrict_eval₂ J k P hP, lowTaggedVariableEmbedding_eval_coordinates]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem realSymbolGradeQuotientPolynomial_degreeLE
    (w : σ → ℕ) (fast : Submodule ℚ F.AssociatedGraded) (k : ℕ)
    (residual : F.RealPolynomialSymbol w) :
    DegreeLE w k (F.realSymbolGradeQuotientPolynomial b ω hF w fast k residual) := by
  rw [degreeLE_iff]
  intro α hα
  by_contra hle
  exact Finsupp.mem_support_iff.mp hα
    (F.realSymbolGradeQuotientPolynomial_homogeneous b ω hF w fast k residual α
      (ne_of_gt (Nat.lt_of_not_ge hle)))

variable {m : ℕ} {X : Type*} (J : Fin m → Type*) [∀ j, Fintype (J j)]
    (fast : Submodule ℚ F.AssociatedGraded) (k : ℕ)
    (residual : F.RealPolynomialSymbol (fullTaggedVariableWeight (X := X) J))

theorem fullRestrictedGradeQuotient_homogeneous
    (α : (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) →₀ ℕ)
    (hα : Finsupp.weight (lowTaggedVariableWeight J k) α ≠ k) :
    coefficients (lowTaggedVectorRestrict J k
      (F.realSymbolGradeQuotientPolynomial b ω hF
        (fullTaggedVariableWeight J) fast k residual)) α = 0 :=
  lowTaggedVectorRestrict_homogeneous J k _
    (F.realSymbolGradeQuotientPolynomial_homogeneous b ω hF
      (fullTaggedVariableWeight J) fast k residual) α hα

theorem fullRestrictedGradeQuotient_coordinate_homogeneous
    (η : (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)) →ₗ[ℝ] ℝ) :
    (coordinate η.toAddMonoidHom (lowTaggedVectorRestrict J k
      (F.realSymbolGradeQuotientPolynomial b ω hF
        (fullTaggedVariableWeight J) fast k residual))).IsWeightedHomogeneous
      (lowTaggedVariableWeight J k) k := by
  intro α hα
  by_contra hweight
  apply hα
  rw [coeff_coordinate,
    F.fullRestrictedGradeQuotient_homogeneous b ω hF J fast k residual α hweight, map_zero]

theorem fullRestrictedGradeQuotient_coordinate_supportLE
    (η : (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)) →ₗ[ℝ] ℝ) :
    coordinate η.toAddMonoidHom (lowTaggedVectorRestrict J k
      (F.realSymbolGradeQuotientPolynomial b ω hF
        (fullTaggedVariableWeight J) fast k residual)) ∈
      weightedSupportLE (lowTaggedVariableWeight J k) k := by
  intro α hα
  exact (F.fullRestrictedGradeQuotient_coordinate_homogeneous b ω hF J fast k residual η
    (MvPolynomial.mem_support_iff.mp hα)).le

theorem fullRestrictedGradeQuotient_eval (u : X → ℝ) (z : ∀ j, J j → ℝ) :
    eval₂ (Sum.elim u (fun a : Σ j, J j => z a.1 a.2))
      (F.realSymbolGradeQuotientPolynomial b ω hF
        (fullTaggedVariableWeight J) fast k residual) =
    eval₂ (Sum.elim u (lowTaggedCoordinates J k z))
      (lowTaggedVectorRestrict J k
        (F.realSymbolGradeQuotientPolynomial b ω hF
          (fullTaggedVariableWeight J) fast k residual)) :=
  lowTaggedVectorRestrict_eval_real J k _
    (F.realSymbolGradeQuotientPolynomial_degreeLE b ω hF
      (fullTaggedVariableWeight J) fast k residual) u z

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct BigOperators

variable {m : ℕ} (J : Fin m → Type*) [∀ j, Fintype (J j)]
    {X R S V : Type*} [CommRing R] [CommRing S]
    [AddCommGroup V] [Module R V]

theorem lowTaggedVectorRestrict_coeff (k : ℕ)
    (P : VectorPolynomial (X ⊕ (Σ j, J j)) R V)
    (α : (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) →₀ ℕ) :
    coefficients (lowTaggedVectorRestrict J k P) α =
      coefficients P (α.embDomain (lowTaggedVariableEmbedding J k)) := by
  induction P using TensorProduct.inductionOn with
  | tmul P v =>
    rw [lowTaggedVectorRestrict_tmul, coefficients_tmul, lowTaggedRestrict_coeff,
      coefficients_tmul]
  | add P Q hP hQ => simp only [map_add, Finsupp.add_apply, hP, hQ]

theorem coordinate_lowTaggedVectorRestrict (k : ℕ) (f : V →+ S)
    (P : VectorPolynomial (X ⊕ (Σ j, J j)) R V) :
    coordinate f (lowTaggedVectorRestrict J k P) = lowTaggedRestrict J k (coordinate f P) := by
  ext α
  rw [coeff_coordinate, lowTaggedVectorRestrict_coeff, lowTaggedRestrict_coeff, coeff_coordinate]

@[simp] theorem lowTaggedVectorExtend_monomial (k : ℕ)
    (α : (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) →₀ ℕ) (v : V) :
    lowTaggedVectorExtend J k (monomial (R := R) α v) =
      monomial (α.mapDomain (lowTaggedVariableEmbedding J k)) v := by
  rw [monomial, lowTaggedVectorExtend_tmul, MvPolynomial.rename_monomial]
  rfl

theorem coordinate_lowTaggedVectorExtend (k : ℕ) (f : V →+ S)
    (P : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) R V) :
    coordinate f (lowTaggedVectorExtend J k P) =
      MvPolynomial.rename (lowTaggedVariableEmbedding J k) (coordinate f P) := by
  classical
  rw [← sum_monomial_coefficients P]
  simp only [Finsupp.sum, map_sum, coordinate_sum, lowTaggedVectorExtend_monomial,
    coordinate_monomial, MvPolynomial.rename_monomial]

@[simp] theorem lowTaggedVectorRestrict_extend (k : ℕ)
    (P : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) R V) :
    lowTaggedVectorRestrict J k (lowTaggedVectorExtend J k P) = P := by
  induction P using TensorProduct.inductionOn with
  | tmul P v =>
    rw [lowTaggedVectorExtend_tmul, lowTaggedVectorRestrict_tmul, lowTaggedRestrict_rename]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

theorem lowTaggedVectorExtend_injective (k : ℕ) :
    Function.Injective (lowTaggedVectorExtend (X := X) (R := R) (V := V) J k) := by
  intro P Q h
  have he := congrArg (lowTaggedVectorRestrict J k) h
  simpa only [lowTaggedVectorRestrict_extend] using he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

theorem abs_coeff_rename_le {σ τ : Type*} (e : σ ↪ τ)
    (P : MvPolynomial σ ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ α, |P.coeff α| ≤ C) (β : τ →₀ ℕ) :
    |(MvPolynomial.rename e P).coeff β| ≤ C := by
  by_cases hz : (MvPolynomial.rename e P).coeff β = 0
  · simpa only [hz, abs_zero] using hC
  · obtain ⟨α, hα, _⟩ := MvPolynomial.coeff_rename_ne_zero e P β hz
    rw [← hα, MvPolynomial.coeff_rename_mapDomain e e.injective]
    exact hP α

namespace VectorPolynomial

variable {m : ℕ} (J : Fin m → Type*) [∀ j, Fintype (J j)]
  {X R V η : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem lowTaggedVectorExtend_coordinate_coefficient_bound (k : ℕ)
    (f : η → V →+ ℝ)
    (P : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) R V)
    (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ j α, |f j (coefficients P α)| ≤ C) :
    ∀ α j, |f j (coefficients (lowTaggedVectorExtend J k P) α)| ≤ C := by
  intro α j
  rw [← coeff_coordinate, coordinate_lowTaggedVectorExtend]
  exact abs_coeff_rename_le (lowTaggedVariableEmbedding J k) (coordinate (f j) P)
    C hC (fun β => by simpa only [coeff_coordinate] using hP j β) α

theorem lowTaggedVectorExtend_coordinate_grid (k : ℕ)
    (f : η → V →+ ℝ)
    (P : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) R V)
    (q : ℕ) (hP : ∀ j, realPolynomialCoefficientGrid q (coordinate (f j) P)) :
    ∀ j, realPolynomialCoefficientGrid q (coordinate (f j) (lowTaggedVectorExtend J k P)) := by
  intro j
  rw [coordinate_lowTaggedVectorExtend]
  exact realPolynomialCoefficientGrid_rename (lowTaggedVariableEmbedding J k) (hP j)

theorem lowTaggedVectorExtend_coefficients_grid (k : ℕ)
    (f : η → V →+ ℝ)
    (P : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) R V)
    (q : ℕ) (hP : ∀ j, realPolynomialCoefficientGrid q (coordinate (f j) P)) :
    ∀ α, (fun j => f j (coefficients (lowTaggedVectorExtend J k P) α)) ∈
      realDenominatorGrid q := by
  intro α
  have hj : ∀ j, ∃ z : ℤ, (z : ℝ) =
      (q : ℝ) * f j (coefficients (lowTaggedVectorExtend J k P) α) := by
    intro j
    obtain ⟨z, hz⟩ := lowTaggedVectorExtend_coordinate_grid J k f P q hP j
    exact ⟨z α, by simpa only [coeff_coordinate, Pi.smul_apply, smul_eq_mul] using congrFun hz α⟩
  choose z hz using hj
  exact ⟨z, funext hz⟩

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {X κ : Type*} (J : Fin m → Type*) [∀ j, Fintype (J j)]

def fullTaggedGradedBaseIntersection (k : ℕ)
    (K₀ : Set (X ⊕ (Σ j, J j) → ℝ))
    (K : κ → Submodule ℝ (Fin (Fintype.card (LowTaggedIndex J k)) → ℝ)) :
    Set (X ⊕ (Σ j, J j) → ℝ) :=
  {t | t ∈ K₀ ∧ ∀ i, (fun b => t (lowTaggedVariableEmbedding J k (Sum.inr b))) ∈ K i}

theorem fullTaggedGradedBaseIntersection_subset (k : ℕ)
    (K₀ : Set (X ⊕ (Σ j, J j) → ℝ))
    (K : κ → Submodule ℝ (Fin (Fintype.card (LowTaggedIndex J k)) → ℝ)) :
    fullTaggedGradedBaseIntersection J k K₀ K ⊆ K₀ := fun _ ht => ht.1

theorem fullTaggedGradedBaseIntersection_rat_dilation (k : ℕ)
    (K₀ : Set (X ⊕ (Σ j, J j) → ℝ))
    (K : κ → Submodule ℝ (Fin (Fintype.card (LowTaggedIndex J k)) → ℝ))
    (hK : ∀ i, BasisGradedSubmodule (Pi.basisFun ℝ _) (lowTaggedWeight J k) (K i))
    (hK₀ : ∀ t ∈ K₀, ∀ r : ℚ,
      (fun i => (r : ℝ) ^ fullTaggedVariableWeight J i * t i) ∈ K₀)
    (t : X ⊕ (Σ j, J j) → ℝ) (ht : t ∈ fullTaggedGradedBaseIntersection J k K₀ K)
    (r : ℚ) :
    (fun i => (r : ℝ) ^ fullTaggedVariableWeight J i * t i) ∈
      fullTaggedGradedBaseIntersection J k K₀ K := by
  refine ⟨hK₀ t ht.1 r, ?_⟩
  intro i
  change (fun b => (r : ℝ) ^ fullTaggedVariableWeight J
    (lowTaggedVariableEmbedding J k (Sum.inr b)) *
      t (lowTaggedVariableEmbedding J k (Sum.inr b))) ∈ K i
  simpa only [lowTaggedVariableEmbedding_weight, lowTaggedVariableWeight, Sum.elim_inr] using
    (hK i).coordinate_dilation_mem (lowTaggedWeight J k) (K i) (r : ℝ)
      (fun b => t (lowTaggedVariableEmbedding J k (Sum.inr b))) (ht.2 i)

end Erdos3.VectorPolynomial

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial PolynomialTranslationLie RationalFilteredNilmanifold
open scoped TensorProduct

variable {m : ℕ} {X M : Type} [LieRing M] [LieAlgebra ℚ M]
variable {ι L η : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype η] {s : ℕ}
variable (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
variable (J : Fin m → Type) [∀ j, Fintype (J j)] (k : ℕ)
variable (fast : Submodule ℚ F.AssociatedGraded)
variable (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
variable (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)

local notation "base" => Fin (Fintype.card (LowTaggedIndex J k))
local notation "w" => lowTaggedWeight J k
local notation "wt" => fullTaggedVariableWeight (X := X) J
local notation "quotientReal" => ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)

variable (Z left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
variable (K₀ : Set (X ⊕ (Σ j, J j) → ℝ))
variable (Utag : ∀ j, Submodule ℝ (J j → ℝ))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ) (N : X → ℕ) (budget : ℝ)

local notation "chart" => normalizedRealPolynomialChart (fun i => (N i : ℝ))
  (majorTranslationTopCoordinates w
    (fun i => lowTaggedPolynomial J k poly i - MvPolynomial.C (c i)))

def FullTaggedDetectedMajorGradeConclusion : Prop :=
  ∃ (detectedfast : η → LieSubalgebra ℚ (weightedSubalgebra w k))
    (gen : η → Fin (finrank ℚ (PairAlgebra (weightedSubalgebra w k) M)) → weightedSubalgebra w k)
    (slow rat : VectorPolynomial (X ⊕ base) ℚ quotientReal) (q : ℕ),
    (∀ i, (finrank ℚ (PairAlgebra (weightedSubalgebra w k) M) : ℝ) ≤ budget ∧
      Submodule.span ℚ (Set.range (gen i)) = (detectedfast i).toSubmodule ∧
      BasisGradedSubmodule (weightedBasis w k (lowTaggedWeight_pos J k))
        (weightedBasisGrade w k) (detectedfast i).toSubmodule ∧
      ∀ j a, rationalLogHeight
        ((weightedBasis w k (lowTaggedWeight_pos J k)).repr (gen i j) a) ≤ budget) ∧
    (∀ i, BasisGradedSubmodule (Pi.basisFun ℝ base) w
      (majorPhaseDetectedRealBase J k (detectedfast i))) ∧
    (∀ i h, lowTaggedRetained J k Utag h ≤ majorPhaseDetectedRealBase J k (detectedfast i)) ∧
    (∀ i α, |basis.coord i (coefficients slow α)| ≤ Real.exp budget) ∧
    0 < q ∧ (q : ℝ) ≤ Real.exp ((Fintype.card η : ℝ) * budget) ∧
    (∀ i, realPolynomialCoefficientGrid q (coordinate (basis.coord i).toAddMonoidHom rat)) ∧
    RestrictedMajorGradeCorrectionConclusion (σ := X ⊕ (Σ j, J j)) F b ω hF wt fast lift k Z left right
      (fullTaggedGradedBaseIntersection J k K₀ (fun i => majorPhaseDetectedRealBase J k (detectedfast i)))
      (lowTaggedVectorExtend J k (realChartSubstitute chart slow)) (lowTaggedVectorExtend J k rat)

theorem fullTaggedDetectedMajorGradeConclusion_of_vector_detection
    (hfast : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω fast)
    (hsection : ∀ y, fast.mkQ (lift y) = y)
    (hK₀ : ∀ t ∈ K₀, ∀ r : ℚ,
      (fun i => (r : ℝ) ^ wt i * t i) ∈ K₀)
    (hlower : ∀ t ∈ K₀, ∀ j < k,
      F.realSymbolGradeEvaluation (σ := X ⊕ (Σ j, J j)) b ω hF wt j t
        (left⁻¹ * Z * right⁻¹).coord ∈ fast.baseChange ℝ)
    (hdetected : MajorPhaseVectorDetectedConclusion (L := M) J k Utag poly c N budget basis
      (lowTaggedVectorRestrict J k
        (F.realSymbolGradeQuotientPolynomial (σ := X ⊕ (Σ j, J j)) b ω hF wt fast k (left⁻¹ * Z * right⁻¹).coord))) :
    FullTaggedDetectedMajorGradeConclusion (M := M)
      F b ω hF J k fast basis lift Z left right K₀ Utag poly c N budget := by
  obtain ⟨detectedfast, gen, slow, rat, q, hgen, hgrade, hretain, _, hcoeff,
    hq, hqB, hgrid, _, _, hvalue⟩ := hdetected
  let K := fun i => majorPhaseDetectedRealBase J k (detectedfast i)
  let P := F.realSymbolGradeQuotientPolynomial b ω hF wt fast k (left⁻¹ * Z * right⁻¹).coord
  have hP : DegreeLE wt k P := by
    rw [degreeLE_iff]
    intro α hα
    by_contra hle
    have hz := F.realSymbolGradeQuotientPolynomial_homogeneous b ω hF wt fast k
      (left⁻¹ * Z * right⁻¹).coord α (ne_of_gt (Nat.lt_of_not_ge hle))
    exact Finsupp.mem_support_iff.mp hα hz
  have hquot : ∀ t ∈ fullTaggedGradedBaseIntersection J k K₀ K,
      fast.mkQ.baseChange ℝ
        (F.realSymbolGradeEvaluation b ω hF wt k t (left⁻¹ * Z * right⁻¹).coord) =
        eval₂ t (lowTaggedVectorExtend J k (realChartSubstitute chart slow)) +
          eval₂ t (lowTaggedVectorExtend J k rat) := by
    intro t ht
    have h := hvalue (fun i => t (Sum.inl i))
      (fun b => t (lowTaggedVariableEmbedding J k (Sum.inr b))) ht.2
    have hsplit : Sum.elim (fun i => t (Sum.inl i))
        (fun b => t (lowTaggedVariableEmbedding J k (Sum.inr b))) =
        t ∘ lowTaggedVariableEmbedding J k := by
      funext i
      cases i <;> rfl
    rw [hsplit] at h
    rw [← F.realSymbolGradeQuotientPolynomial_eval,
      lowTaggedVectorRestrict_eval₂ J k _ hP, lowTaggedVectorExtend_eval₂,
      lowTaggedVectorExtend_eval₂]
    with_reducible exact h
  have hstep := F.restricted_symbol_major_grade_step b ω hF wt fast hfast lift hsection
    k Z left right K₀ (fullTaggedGradedBaseIntersection J k K₀ K)
    (fullTaggedGradedBaseIntersection_subset J k K₀ K)
    (fullTaggedGradedBaseIntersection_rat_dilation J k K₀ K hgrade hK₀)
    (lowTaggedVectorExtend J k (realChartSubstitute chart slow))
    (lowTaggedVectorExtend J k rat) hlower hquot
  unfold FullTaggedDetectedMajorGradeConclusion
  refine ⟨detectedfast, gen, slow, rat, q, hgen, hgrade, hretain,
    hcoeff, hq, hqB, hgrid, ?_⟩
  unfold RestrictedMajorGradeCorrectionConclusion
  with_reducible exact hstep

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.VectorPolynomial

open Module RationalFilteredNilmanifold PolynomialTranslationLie

variable {m : ℕ} (J : Fin m → Type) [∀ j, Fintype (J j)] (k : ℕ)

noncomputable def majorPhaseRationalTagConstraint {η : Type*} {count : ℕ}
    (gen : η → Fin count → weightedSubalgebra (lowTaggedWeight J k) k)
    (a : η × {j : Fin m // j.val + 1 ≤ k}) : RationalTagConstraint J where
  tag := a.2.val
  count := count
  generators := majorPhaseTaggedGenerators J k (gen a.1) a.2.val a.2.property

noncomputable def majorPhaseRationalTagConstraints {η : Type*} [Fintype η] {count : ℕ}
    (gen : η → Fin count → weightedSubalgebra (lowTaggedWeight J k) k) :
    List (RationalTagConstraint J) := by
  classical
  exact (Finset.univ : Finset (η × {j : Fin m // j.val + 1 ≤ k})).toList.map
    (majorPhaseRationalTagConstraint J k gen)

theorem majorPhaseRationalTagConstraints_length {η : Type*} [Fintype η] {count : ℕ}
    (gen : η → Fin count → weightedSubalgebra (lowTaggedWeight J k) k) :
    (majorPhaseRationalTagConstraints J k gen).length ≤ Fintype.card η * m := by
  classical
  have htag : Fintype.card {j : Fin m // j.val + 1 ≤ k} ≤ m := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun j : Fin m => j.val + 1 ≤ k)
  simpa only [majorPhaseRationalTagConstraints, List.length_map, Finset.length_toList,
    Finset.card_univ, Fintype.card_prod] using Nat.mul_le_mul_left (Fintype.card η) htag

theorem majorPhaseRationalTagConstraints_budget {η : Type*} [Fintype η] {count : ℕ}
    (gen : η → Fin count → weightedSubalgebra (lowTaggedWeight J k) k) (B : ℝ)
    (hcount : ∀ _a : η, (count : ℝ) ≤ B)
    (hheight : ∀ a i j, rationalLogHeight
      ((weightedBasis (lowTaggedWeight J k) k (lowTaggedWeight_pos J k)).repr (gen a i) j) ≤ B) :
    ∀ c ∈ majorPhaseRationalTagConstraints J k gen, c.BudgetLE B := by
  classical
  intro c hc
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
  refine ⟨hcount a.1, ?_⟩
  exact majorPhaseTaggedGenerators_logHeight J k (gen a.1) (hheight a.1) a.2.val a.2.property

theorem majorPhaseRationalTagConstraints_set_eq
    {X η : Type*} [Fintype η] {count : ℕ}
    (detectedfast : η → LieSubalgebra ℚ (weightedSubalgebra (lowTaggedWeight J k) k))
    (gen : η → Fin count → weightedSubalgebra (lowTaggedWeight J k) k)
    (hspan : ∀ a, Submodule.span ℚ (Set.range (gen a)) = (detectedfast a).toSubmodule)
    (hgraded : ∀ a, BasisGradedSubmodule
      (weightedBasis (lowTaggedWeight J k) k (lowTaggedWeight_pos J k))
      (weightedBasisGrade (lowTaggedWeight J k) k) (detectedfast a).toSubmodule)
    (K₀ : Set (X ⊕ (Σ j, J j) → ℝ)) :
    fullTaggedGradedBaseIntersection J k K₀
      (fun a => majorPhaseDetectedRealBase J k (detectedfast a)) =
      K₀ ∩ {t | ∀ c ∈ majorPhaseRationalTagConstraints J k gen, c.member t} := by
  classical
  ext t
  change (t ∈ K₀ ∧ ∀ a,
      lowTaggedCoordinates J k (fun j i => t (Sum.inr ⟨j, i⟩)) ∈
        majorPhaseDetectedRealBase J k (detectedfast a)) ↔
    t ∈ K₀ ∧ ∀ c ∈ majorPhaseRationalTagConstraints J k gen, c.member t
  constructor
  · rintro ⟨ht, hmem⟩
    refine ⟨ht, ?_⟩
    intro c hc
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    exact (majorPhaseTaggedGenerators_mem_iff J k (detectedfast a.1) (gen a.1)
      (hspan a.1) (hgraded a.1) (fun j i => t (Sum.inr ⟨j, i⟩))).mp
      (hmem a.1) a.2.val a.2.property
  · rintro ⟨ht, hmem⟩
    refine ⟨ht, ?_⟩
    intro a
    apply (majorPhaseTaggedGenerators_mem_iff J k (detectedfast a) (gen a)
      (hspan a) (hgraded a) (fun j i => t (Sum.inr ⟨j, i⟩))).mpr
    intro j hj
    apply hmem (majorPhaseRationalTagConstraint J k gen (a, ⟨j, hj⟩))
    exact List.mem_map.mpr ⟨(a, ⟨j, hj⟩), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩

theorem majorPhase_rationalTaggedConstraintCertificate
    {X η : Type*} [Fintype η] {count : ℕ}
    (detectedfast : η → LieSubalgebra ℚ (weightedSubalgebra (lowTaggedWeight J k) k))
    (gen : η → Fin count → weightedSubalgebra (lowTaggedWeight J k) k)
    (K₀ : Set (X ⊕ (Σ j, J j) → ℝ)) (B : ℝ)
    (hgen : ∀ a, (count : ℝ) ≤ B ∧
      Submodule.span ℚ (Set.range (gen a)) = (detectedfast a).toSubmodule ∧
      BasisGradedSubmodule (weightedBasis (lowTaggedWeight J k) k (lowTaggedWeight_pos J k))
        (weightedBasisGrade (lowTaggedWeight J k) k) (detectedfast a).toSubmodule ∧
      ∀ i j, rationalLogHeight
        ((weightedBasis (lowTaggedWeight J k) k (lowTaggedWeight_pos J k)).repr (gen a i) j) ≤ B) :
    RationalTaggedConstraintCertificate J K₀
      (fullTaggedGradedBaseIntersection J k K₀
        (fun a => majorPhaseDetectedRealBase J k (detectedfast a))) B (Fintype.card η * m) := by
  refine ⟨majorPhaseRationalTagConstraints J k gen,
    majorPhaseRationalTagConstraints_length J k gen,
    majorPhaseRationalTagConstraints_budget J k gen B (fun a => (hgen a).1)
      (fun a => (hgen a).2.2.2), ?_⟩
  exact majorPhaseRationalTagConstraints_set_eq J k detectedfast gen
    (fun a => (hgen a).2.1) (fun a => (hgen a).2.2.1) K₀

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FullTaggedChartCoefficientRange
noncomputable section
namespace OAI

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators

variable {U B I : Type*} [Fintype I]

noncomputable def polynomialTagLinearEmbedding (E : B → I → ℝ) :
    U ⊕ B → MvPolynomial (U ⊕ I) ℝ :=
  Sum.elim (fun u => X (Sum.inl u))
    (fun b => ∑ i, C (E b i) * X (Sum.inr i))

@[simp] theorem polynomialTagLinearEmbedding_inl (E : B → I → ℝ) (u : U) :
    polynomialTagLinearEmbedding E (Sum.inl u) = X (Sum.inl u) := rfl

@[simp] theorem polynomialTagLinearEmbedding_inr (E : B → I → ℝ) (b : B) :
    polynomialTagLinearEmbedding (U := U) E (Sum.inr b) =
      ∑ i, C (E b i) * X (Sum.inr i) := rfl

theorem polynomialTagLinearEmbedding_rename (E : B → I → ℝ)
    (p : MvPolynomial U ℝ) :
    aeval (R := ℝ) (polynomialTagLinearEmbedding E)
      (rename (Sum.inl : U → U ⊕ B) p) = rename (Sum.inl : U → U ⊕ I) p := by
  rw [aeval_rename, rename_eq_aeval]
  rfl

theorem normalizedRealPolynomialChart_linear_restriction_coordinate
    (H : U → ℝ) (A : B → MvPolynomial U ℝ) (A' : I → MvPolynomial U ℝ)
    (E : B → I → ℝ) (hA : ∀ b, A b = ∑ i, C (E b i) * A' i)
    (j : U ⊕ B) :
    aeval (R := ℝ) (polynomialTagLinearEmbedding E)
        (normalizedRealPolynomialChart H A j) =
      aeval (R := ℝ) (normalizedRealPolynomialChart H A')
        (polynomialTagLinearEmbedding E j) := by
  classical
  cases j with
  | inl u => simp
  | inr b =>
    simp only [normalizedRealPolynomialChart_inr, map_sub, aeval_X,
      polynomialTagLinearEmbedding_inr, polynomialTagLinearEmbedding_rename,
      map_sum, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    rw [hA b]
    simp only [map_sum, map_mul, rename_C]
    simp only [mul_sub, Finset.sum_sub_distrib]

theorem normalizedRealPolynomialChart_linear_restriction
    (H : U → ℝ) (A : B → MvPolynomial U ℝ) (A' : I → MvPolynomial U ℝ)
    (E : B → I → ℝ) (hA : ∀ b, A b = ∑ i, C (E b i) * A' i)
    (p : MvPolynomial (U ⊕ B) ℝ) :
    aeval (R := ℝ) (polynomialTagLinearEmbedding E)
        (aeval (R := ℝ) (normalizedRealPolynomialChart H A) p) =
      aeval (R := ℝ) (normalizedRealPolynomialChart H A')
        (aeval (R := ℝ) (polynomialTagLinearEmbedding E) p) := by
  have h : (aeval (R := ℝ) (polynomialTagLinearEmbedding E)).comp
      (aeval (R := ℝ) (normalizedRealPolynomialChart H A)) =
      (aeval (R := ℝ) (normalizedRealPolynomialChart H A')).comp
        (aeval (R := ℝ) (polynomialTagLinearEmbedding E)) := by
    ext j : 1
    simpa only [AlgHom.comp_apply, aeval_X] using
      normalizedRealPolynomialChart_linear_restriction_coordinate H A A' E hA j
  exact AlgHom.congr_fun h p

theorem polynomialTagLinearEmbedding_eval (E : B → I → ℝ)
    (u : U → ℝ) (v : I → ℝ) (p : MvPolynomial (U ⊕ B) ℝ) :
    eval (Sum.elim u v) (aeval (R := ℝ) (polynomialTagLinearEmbedding E) p) =
      eval (Sum.elim u (fun b => ∑ i, E b i * v i)) p := by
  change aeval (R := ℝ) (Sum.elim u v)
    (aeval (R := ℝ) (polynomialTagLinearEmbedding E) p) =
      aeval (R := ℝ) (Sum.elim u (fun b => ∑ i, E b i * v i)) p
  rw [comp_aeval_apply]
  congr 1
  ext j : 1
  cases j <;> simp [polynomialTagLinearEmbedding]

theorem normalizedChart_decomposition_linear_restriction
    (H : U → ℝ) (A : B → MvPolynomial U ℝ) (A' : I → MvPolynomial U ℝ)
    (E : B → I → ℝ) (hA : ∀ b, A b = ∑ i, C (E b i) * A' i)
    (p slow rat : MvPolynomial (U ⊕ B) ℝ)
    (h : p = aeval (R := ℝ) (normalizedRealPolynomialChart H A) slow + rat) :
    aeval (R := ℝ) (polynomialTagLinearEmbedding E) p =
      aeval (R := ℝ) (normalizedRealPolynomialChart H A')
        (aeval (R := ℝ) (polynomialTagLinearEmbedding E) slow) +
      aeval (R := ℝ) (polynomialTagLinearEmbedding E) rat := by
  rw [h, map_add, normalizedRealPolynomialChart_linear_restriction H A A' E hA]

end Erdos3

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped BigOperators

variable {B I U : Type*} [Fintype B] [Fintype I]
    (K : Submodule ℝ (B → ℝ)) (e : Basis I ℝ K)
    (A : B → MvPolynomial U ℝ)
    (hA : ∀ α, (fun b => (A b).coeff α) ∈ K)

include hA

private theorem normalizedChart_coefficients_mem (α : U →₀ ℕ) :
    coefficients (ofCoordinates (R := ℝ) (Pi.basisFun ℝ B) A) α ∈ K := by
  have heq : coefficients (ofCoordinates (R := ℝ) (Pi.basisFun ℝ B) A) α =
      fun b => (A b).coeff α := by
    funext b
    exact coefficients_ofCoordinates_basisFun A α b
  rw [heq]
  exact hA α

noncomputable def normalizedChartSubspaceCoordinates : I → MvPolynomial U ℝ :=
  fun i => coordinate (e.coord i).toAddMonoidHom
    (restrictCoefficients K (ofCoordinates (R := ℝ) (Pi.basisFun ℝ B) A)
      (normalizedChart_coefficients_mem K A hA))

omit [Fintype I] in
theorem normalizedChartSubspaceCoordinates_coeff (α : U →₀ ℕ) (i : I) :
    (normalizedChartSubspaceCoordinates K e A hA i).coeff α =
      e.repr ⟨fun b => (A b).coeff α, hA α⟩ i := by
  unfold normalizedChartSubspaceCoordinates
  rw [coeff_coordinate]
  change e.repr (coefficients
    (restrictCoefficients K (ofCoordinates (R := ℝ) (Pi.basisFun ℝ B) A)
      (normalizedChart_coefficients_mem K A hA)) α) i = _
  congr 1
  apply congrArg e.repr
  apply Subtype.ext
  rw [coefficients_restrictCoefficients]
  funext b
  exact coefficients_ofCoordinates_basisFun A α b

theorem normalizedChartSubspaceCoordinates_reconstruct (b : B) :
    A b = ∑ i, (e i : B → ℝ) b • normalizedChartSubspaceCoordinates K e A hA i := by
  classical
  ext α
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    normalizedChartSubspaceCoordinates_coeff, smul_eq_mul]
  have heq := congrArg (fun z : K => (z : B → ℝ) b)
    (e.sum_repr ⟨fun c => (A c).coeff α, hA α⟩)
  simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm] using heq.symm

theorem normalizedChartSubspaceCoordinates_eval_mem (x : U → ℝ) :
    (fun b => MvPolynomial.eval x (A b)) ∈ K := by
  let P := ofCoordinates (R := ℝ) (Pi.basisFun ℝ B) A
  let Q := restrictCoefficients K P (normalizedChart_coefficients_mem K A hA)
  have heval : (eval (V := K) x Q : B → ℝ) = eval x P :=
    eval_restrictCoefficients K P (normalizedChart_coefficients_mem K A hA) x
  have hcoord : eval x P = fun b => MvPolynomial.eval x (A b) := by
    have h := eval₂_ofCoordinates (R := ℝ) (Pi.basisFun ℝ B) A x
    have he : eval₂ x P = eval x P := by
      simpa using (eval₂_algebraMap (S := ℝ) x P)
    rw [he] at h
    simpa only [Pi.basisFun_equivFun, LinearEquiv.refl_symm, LinearEquiv.refl_apply]
      using h
  rw [← hcoord, ← heval]
  exact (eval (V := K) x Q).property

theorem exists_normalizedChartSubspaceCoordinates :
    ∃ A' : I → MvPolynomial U ℝ,
      (∀ b, A b = ∑ i, (e i : B → ℝ) b • A' i) ∧
      ∀ x : U → ℝ, (fun b => MvPolynomial.eval x (A b)) ∈ K :=
  ⟨normalizedChartSubspaceCoordinates K e A hA,
    normalizedChartSubspaceCoordinates_reconstruct K e A hA,
    normalizedChartSubspaceCoordinates_eval_mem K A hA⟩

end Erdos3

end

section

namespace Erdos3
open Module _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators

variable {U B I : Type*} [Fintype B] [Fintype I]

noncomputable def polynomialSubspaceRestriction (K : Submodule ℝ (B → ℝ))
    (e : Basis I ℝ K) : MvPolynomial (U ⊕ B) ℝ →ₐ[ℝ] MvPolynomial (U ⊕ I) ℝ :=
  aeval (R := ℝ) (polynomialTagLinearEmbedding (fun b i => (e i : B → ℝ) b))

omit [Fintype B] in
theorem polynomialSubspaceRestriction_eval (K : Submodule ℝ (B → ℝ))
    (e : Basis I ℝ K) (p : MvPolynomial (U ⊕ B) ℝ) (u : U → ℝ) (v : I → ℝ) :
    eval (Sum.elim u v) (polynomialSubspaceRestriction K e p) =
      eval (Sum.elim u (fun b => ∑ i, (e i : B → ℝ) b * v i)) p :=
  polynomialTagLinearEmbedding_eval _ u v p

omit [Fintype B] in
theorem polynomialSubspaceRestriction_eq_of_eval (K : Submodule ℝ (B → ℝ))
    (e : Basis I ℝ K) (p q : MvPolynomial (U ⊕ B) ℝ)
    (h : ∀ (u : U → ℝ) (b : B → ℝ), b ∈ K →
      eval (Sum.elim u b) p = eval (Sum.elim u b) q) :
    polynomialSubspaceRestriction K e p = polynomialSubspaceRestriction K e q := by
  classical
  apply MvPolynomial.funext
  intro x
  let u : U → ℝ := fun a => x (Sum.inl a)
  let v : I → ℝ := fun a => x (Sum.inr a)
  have hx : x = Sum.elim u v := by funext a; cases a <;> rfl
  rw [hx, polynomialSubspaceRestriction_eval, polynomialSubspaceRestriction_eval]
  apply h
  have he : (fun b => ∑ i, (e i : B → ℝ) b * v i) =
      ((∑ i, v i • e i : K) : B → ℝ) := by
    ext b
    simp [mul_comm]
  rw [he]
  exact (∑ i, v i • e i : K).property

omit [Fintype B] in
theorem polynomialSubspaceRestriction_eval_basis (K : Submodule ℝ (B → ℝ))
    (e : Basis I ℝ K) (p : MvPolynomial (U ⊕ B) ℝ) (u : U → ℝ) (b : K) :
    eval (Sum.elim u (fun i => e.repr b i)) (polynomialSubspaceRestriction K e p) =
      eval (Sum.elim u (b : B → ℝ)) p := by
  rw [polynomialSubspaceRestriction_eval]
  have he : (fun c => ∑ i, (e i : B → ℝ) c * e.repr b i) = (b : B → ℝ) := by
    funext c
    have h := congrArg (fun z : K => (z : B → ℝ) c) (e.sum_repr b)
    simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul, mul_comm] using h
  rw [he]

omit [Fintype B] in
theorem polynomialSubspaceRestriction_eval_eq (K : Submodule ℝ (B → ℝ))
    (e : Basis I ℝ K) (p q : MvPolynomial (U ⊕ B) ℝ)
    (h : polynomialSubspaceRestriction K e p = polynomialSubspaceRestriction K e q)
    (u : U → ℝ) (b : B → ℝ) (hb : b ∈ K) :
    eval (Sum.elim u b) p = eval (Sum.elim u b) q := by
  rw [← polynomialSubspaceRestriction_eval_basis K e p u ⟨b, hb⟩, h,
    polynomialSubspaceRestriction_eval_basis]

theorem normalizedChartSubspaceCoordinates_reconstruct_C
    (K : Submodule ℝ (B → ℝ)) (e : Basis I ℝ K)
    (A : B → MvPolynomial U ℝ)
    (hA : ∀ α, (fun b => (A b).coeff α) ∈ K) (b : B) :
    A b = ∑ i, C ((e i : B → ℝ) b) * normalizedChartSubspaceCoordinates K e A hA i := by
  simpa only [MvPolynomial.smul_eq_C_mul] using
    normalizedChartSubspaceCoordinates_reconstruct K e A hA b

theorem polynomialSubspaceRestriction_normalizedChart
    (K : Submodule ℝ (B → ℝ)) (e : Basis I ℝ K)
    (H : U → ℝ) (A : B → MvPolynomial U ℝ)
    (hA : ∀ α, (fun b => (A b).coeff α) ∈ K)
    (p : MvPolynomial (U ⊕ B) ℝ) :
    polynomialSubspaceRestriction K e
        (aeval (R := ℝ) (normalizedRealPolynomialChart H A) p) =
      aeval (R := ℝ) (normalizedRealPolynomialChart H
        (normalizedChartSubspaceCoordinates K e A hA))
        (polynomialSubspaceRestriction K e p) :=
  normalizedRealPolynomialChart_linear_restriction H A _ _
    (normalizedChartSubspaceCoordinates_reconstruct_C K e A hA) p

theorem polynomialSubspaceRestriction_normalizedChart_eval_eq
    (K : Submodule ℝ (B → ℝ)) (e : Basis I ℝ K)
    (H : U → ℝ) (A : B → MvPolynomial U ℝ)
    (hA : ∀ α, (fun b => (A b).coeff α) ∈ K)
    (p q : MvPolynomial (U ⊕ B) ℝ)
    (h : polynomialSubspaceRestriction K e p = polynomialSubspaceRestriction K e q)
    (u : U → ℝ) (b : B → ℝ) (hb : b ∈ K) :
    eval (Sum.elim u b) (aeval (R := ℝ) (normalizedRealPolynomialChart H A) p) =
      eval (Sum.elim u b) (aeval (R := ℝ) (normalizedRealPolynomialChart H A) q) := by
  apply polynomialSubspaceRestriction_eval_eq K e _ _ _ u b hb
  rw [polynomialSubspaceRestriction_normalizedChart K e H A hA,
    polynomialSubspaceRestriction_normalizedChart K e H A hA, h]

theorem normalizedChart_subspace_decomposition
    (K : Submodule ℝ (B → ℝ)) (e : Basis I ℝ K)
    (H : U → ℝ) (A : B → MvPolynomial U ℝ)
    (hA : ∀ α, (fun b => (A b).coeff α) ∈ K)
    (p slow rat : MvPolynomial (U ⊕ B) ℝ)
    (h : ∀ (u : U → ℝ) (b : B → ℝ), b ∈ K →
      eval (Sum.elim u b) p =
        eval (Sum.elim (fun i => u i / H i)
          (fun i => b i - eval u (A i))) slow + eval (Sum.elim u b) rat) :
    polynomialSubspaceRestriction K e p =
      aeval (R := ℝ) (normalizedRealPolynomialChart H
        (normalizedChartSubspaceCoordinates K e A hA))
        (polynomialSubspaceRestriction K e slow) +
      polynomialSubspaceRestriction K e rat := by
  have he : polynomialSubspaceRestriction K e p =
      polynomialSubspaceRestriction K e
        (aeval (R := ℝ) (normalizedRealPolynomialChart H A) slow + rat) := by
    apply polynomialSubspaceRestriction_eq_of_eval
    intro u b hb
    rw [map_add]
    exact (h u b hb).trans (by
      congr 1
      exact (eval_normalizedRealPolynomialChart_substitution H A u b slow).symm)
  rw [he, map_add, polynomialSubspaceRestriction_normalizedChart]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial

variable {m : ℕ} {X : Type*} (J : Fin m → Type*) [∀ j, Fintype (J j)]

noncomputable def fullTaggedMajorTopCoordinates
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (a : Σ j, J j) : MvPolynomial X ℝ :=
  homogeneousComponent (a.1.val + 1)
    (coordinate (LinearMap.proj a.2 : (J a.1 → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom (poly a.1))

theorem majorTranslationTopCoordinates_lowTagged_eq (k : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ)
    (i : Fin (Fintype.card (LowTaggedIndex J k))) :
    majorTranslationTopCoordinates (lowTaggedWeight J k)
        (fun i => lowTaggedPolynomial J k poly i - C (c i)) i =
      fullTaggedMajorTopCoordinates J poly (lowTaggedIndex J k i) := by
  have hc : homogeneousComponent (lowTaggedWeight J k i)
      (C (c i) : MvPolynomial X ℝ) = 0 := by
    apply homogeneousComponent_eq_zero
    simpa using lowTaggedWeight_pos J k i
  change homogeneousComponent (lowTaggedWeight J k i)
      (lowTaggedPolynomial J k poly i - C (c i)) =
    homogeneousComponent (lowTaggedWeight J k i) (lowTaggedPolynomial J k poly i)
  rw [map_sub, hc, sub_zero]

theorem lowTaggedMajorChart_rename (k : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ) (H : X → ℝ)
    (i : X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) :
    rename (lowTaggedVariableEmbedding J k)
      (normalizedRealPolynomialChart H
        (majorTranslationTopCoordinates (lowTaggedWeight J k)
          (fun i => lowTaggedPolynomial J k poly i - C (c i))) i) =
      normalizedRealPolynomialChart H (fullTaggedMajorTopCoordinates J poly)
        (lowTaggedVariableEmbedding J k i) := by
  cases i with
  | inl i => simp only [normalizedRealPolynomialChart_inl, lowTaggedVariableEmbedding_inl,
      map_mul, rename_C, rename_X]
  | inr i =>
    simp only [normalizedRealPolynomialChart_inr, lowTaggedVariableEmbedding_inr,
      map_sub, rename_X, rename_rename, majorTranslationTopCoordinates_lowTagged_eq]
    rfl

omit [∀ j, Fintype (J j)] in

theorem fullTaggedMajorChart_homogeneous
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (H : X → ℝ)
    (i : X ⊕ (Σ j, J j)) :
    (normalizedRealPolynomialChart H (fullTaggedMajorTopCoordinates J poly) i).IsWeightedHomogeneous
      (fullTaggedVariableWeight J) (fullTaggedVariableWeight J i) := by
  cases i with
  | inl x =>
    exact (isWeightedHomogeneous_X (R := ℝ) (fullTaggedVariableWeight J) (Sum.inl x)).C_mul _
  | inr a =>
    apply (isWeightedHomogeneous_X (R := ℝ) (fullTaggedVariableWeight J) (Sum.inr a)).sub
    apply majorParameterRename_homogeneous (fun _ : X => 1)
      (fun a : Σ j, J j => a.1.val + 1)
    exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module ℝ V] [IsScalarTower ℚ ℝ V]

theorem lowTaggedVectorExtend_majorChart (k : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ) (H : X → ℝ)
    (slow : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) ℚ V) :
    lowTaggedVectorExtend J k
        (realChartSubstitute (normalizedRealPolynomialChart H
          (majorTranslationTopCoordinates (lowTaggedWeight J k)
            (fun i => lowTaggedPolynomial J k poly i - C (c i)))) slow) =
      realChartSubstitute (normalizedRealPolynomialChart H (fullTaggedMajorTopCoordinates J poly))
        (lowTaggedVectorExtend J k slow) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval₂_zero (K := ℝ)
  intro x
  rw [map_sub, lowTaggedVectorExtend_eval₂, eval₂_realChartSubstitute,
    eval₂_realChartSubstitute, lowTaggedVectorExtend_eval₂]
  apply sub_eq_zero.mpr
  apply congrArg (fun t => eval₂ t slow)
  funext i
  change MvPolynomial.eval (x ∘ lowTaggedVariableEmbedding J k) _ =
    MvPolynomial.eval x _
  rw [← MvPolynomial.eval_rename, lowTaggedMajorChart_rename]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module _root_.MvPolynomial _root_.OAI.MvPolynomial

variable {m : ℕ} {X : Type*} (J : Fin m → Type*) [∀ j, Fintype (J j)]

omit [∀ j, Fintype (J j)] in
theorem fullTaggedMajorTopCoordinates_coefficients_mem_of_all
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j ex, coefficients (poly j) ex ∈ U j) :
    ∀ ex j, (fun i => (fullTaggedMajorTopCoordinates J poly ⟨j, i⟩).coeff ex) ∈ U j := by
  intro ex j
  classical
  simp only [fullTaggedMajorTopCoordinates, coeff_homogeneousComponent]
  split_ifs with h
  · simpa only [coeff_coordinate, LinearMap.toAddMonoidHom_coe, LinearMap.proj_apply] using hm j ex
  · exact (U j).zero_mem

theorem RationalTaggedConstraintCertificate.exists_actual_normalized_chart_coordinates
    {K : Set ((X ⊕ (Σ j, J j)) → ℝ)} {p : ℝ} {blocks : ℕ}
    (hcert : RationalTaggedConstraintCertificate J Set.univ K p blocks)
    (hp : 0 ≤ p) (hdim : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hblocks : (blocks : ℝ) ≤ p)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (hret : ∀ point, (∀ j, (fun i => point (Sum.inr ⟨j, i⟩)) ∈ U j) → point ∈ K)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j ex, coefficients (poly j) ex ∈ U j) :
    ∃ (n : Fin m → ℕ) (Ktag : Submodule ℝ ((Σ j, J j) → ℝ))
      (b : Basis (Σ j, Fin (n j)) ℝ Ktag)
      (matrix : (Σ j, Fin (n j)) → (Σ j, J j) → ℚ)
      (A' : (Σ j, Fin (n j)) → MvPolynomial X ℝ),
      (∀ j, n j ≤ Fintype.card (J j)) ∧
      (∀ a x, (b a : (Σ j, J j) → ℝ) x = (matrix a x : ℝ)) ∧
      (∀ a x, x.1 ≠ a.1 → matrix a x = 0) ∧
      (∀ a x, rationalLogHeight (matrix a x) ≤ ((p + 2) ^ 2 + 2) ^ 63) ∧
      K = {point | (fun x => point (Sum.inr x)) ∈ Ktag} ∧
      (∀ ex, (fun x => (fullTaggedMajorTopCoordinates J poly x).coeff ex) ∈ Ktag) ∧
      ∀ (H : X → ℝ) (P : MvPolynomial (X ⊕ (Σ j, J j)) ℝ),
        polynomialSubspaceRestriction Ktag b
          (aeval (R := ℝ) (normalizedRealPolynomialChart H (fullTaggedMajorTopCoordinates J poly)) P) =
        aeval (R := ℝ) (normalizedRealPolynomialChart H A')
          (polynomialSubspaceRestriction Ktag b P) := by
  obtain ⟨n, Ktag, b, matrix, hn, hb, hzero, hheight, hK, _⟩ :=
    hcert.exists_bounded_chart_tag_basis hp hdim hblocks
  have hA : ∀ ex, (fun x => (fullTaggedMajorTopCoordinates J poly x).coeff ex) ∈ Ktag :=
    retained_tag_polynomial_coefficients_mem K Ktag hK U hret
      (fullTaggedMajorTopCoordinates J poly) (fullTaggedMajorTopCoordinates_coefficients_mem_of_all J U poly hm)
  refine ⟨n, Ktag, b, matrix,
    normalizedChartSubspaceCoordinates Ktag b (fullTaggedMajorTopCoordinates J poly) hA,
    hn, hb, hzero, hheight, hK, hA, ?_⟩
  intro H P
  exact polynomialSubspaceRestriction_normalizedChart Ktag b H
    (fullTaggedMajorTopCoordinates J poly) hA P

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem fullTaggedMajorTopCoordinates_coefficients_mem_tag
    {m : ℕ} {X : Type*} (J : Fin m → Type*)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ U j)
    (α : X →₀ ℕ) (j : Fin m) :
    (fun i => (fullTaggedMajorTopCoordinates J poly ⟨j, i⟩).coeff α) ∈ U j := by
  classical
  by_cases hα : α.degree = j.val + 1
  · have hne : α ≠ 0 := by
      intro hz
      simp [hz] at hα
    have heq : (fun i => (fullTaggedMajorTopCoordinates J poly ⟨j, i⟩).coeff α) =
        coefficients (poly j) α := by
      funext i
      rw [fullTaggedMajorTopCoordinates, MvPolynomial.coeff_homogeneousComponent,
        ite_eq_left hα, coeff_coordinate]
      rfl
    rw [heq]
    exact hcoeff j α hne
  · have heq : (fun i => (fullTaggedMajorTopCoordinates J poly ⟨j, i⟩).coeff α) = 0 := by
      funext i
      rw [fullTaggedMajorTopCoordinates, MvPolynomial.coeff_homogeneousComponent, ite_eq_right hα]
      rfl
    rw [heq]
    exact (U j).zero_mem

theorem fullTaggedMajorTopCoordinates_coefficients_mem
    {m : ℕ} {X : Type*} (J : Fin m → Type*)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ U j)
    (K : Submodule ℝ ((Σ j, J j) → ℝ))
    (hU : ∀ x, (∀ j, (fun i => x ⟨j, i⟩) ∈ U j) → x ∈ K)
    (α : X →₀ ℕ) :
    (fun a => (fullTaggedMajorTopCoordinates J poly a).coeff α) ∈ K := by
  apply hU
  exact fun j => fullTaggedMajorTopCoordinates_coefficients_mem_tag J poly U hcoeff α j

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FullRestrictedGradeMajorMatching
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module RationalFilteredNilmanifold
open scoped TensorProduct NNReal BigOperators

theorem exists_homogeneous_vector_major_detection (m k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X M : Type} {η V : Type*} [Fintype X] [DecidableEq X] [Fintype η]
      [AddCommGroup V] [Module ℚ V] [Module ℝ V] [IsScalarTower ℚ ℝ V]
      [LieRing M] [LieAlgebra ℚ M] {t e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (J : Fin m → Type) [∀ j, Fintype (J j)] (basis : Basis η ℝ V)
      (pvec : VectorPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) ℚ V)
      (_hhom : ∀ α, Finsupp.weight (Sum.elim (fun _ : X => 1) (lowTaggedWeight J k)) α ≠ k →
        coefficients pvec α = 0)
      {periodCap coverCap : ℝ} {Lip : ℝ≥0}
      (W : η → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
      (D : RationalFilteredNilmanifold M t e) (_htk : t < k)
      (R : η → D.Niltest (fun _ : X => 1))
      (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (_hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (_hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ U j)
      (Ψ : PatchKernel (Fintype.card (LowTaggedIndex J k)))
      (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ)
      (β : (X → ℤ) → Fin (Fintype.card (LowTaggedIndex J k)) → ℤ)
      (_hβ : ∀ u ∈ integerBox N, ∀ i,
        |MvPolynomial.eval (fun x => (u x : ℝ)) (lowTaggedPolynomial J k poly i) -
          c i - (β u i : ℝ)| ≤ 1 / 2)
      (p Rrank : ℝ), 0 ≤ p → (∀ j, (R j).ComplexityLE p) →
      (∀ j, ((R j).normBound : ℝ) ≤ 1) →
      ((Fintype.card X + Fintype.card (Σ j, J j) : ℕ) : ℝ) ≤ p →
      (∀ j, ((W j).modulus : ℝ) ≤ Real.exp p) →
      (∀ j, ((W j).cover : ℝ) ≤ Real.exp p) →
      (Lip : ℝ) ≤ Real.exp p → (Ψ.lip : ℝ) ≤ Real.exp p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (N i : ℝ)) →
      Real.exp ((p + C) ^ C) ≤ Rrank →
      (∀ j, HasLayerSamplingRank (j.val + 1)
        (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
      (∀ j, Real.exp (-p) ≤ ‖𝔼 u ∈ integerBox N,
        (W j).eval N poly u * majorPhaseSample J k poly Ψ c
          (coordinate (basis.coord j).toAddMonoidHom pvec) β (R j).eval u‖) →
      MajorPhaseVectorDetectedConclusion (L := M) J k U poly c N ((p + C) ^ C) basis pvec := by
  obtain ⟨C, hC, hdetect⟩ := exists_majorPhase_detected_decomposition m k hk
  refine ⟨C, hC, ?_⟩
  intro X M η V _ _ _ _ _ _ _ _ _ t e _ _ _ _ J _ basis pvec hhom
    periodCap coverCap Lip W D htk R N poly hpoly U hcoeff Ψ c β hβ p Rrank hp hR
    hRcap hdim hmod hcover hLip hΨ hN hRrank hrank hcorr
  have hsupport (j : η) : coordinate (basis.coord j).toAddMonoidHom pvec ∈
      weightedSupportLE (Sum.elim (fun _ : X => 1) (lowTaggedWeight J k)) k := by
    have hh : (coordinate (basis.coord j).toAddMonoidHom pvec).IsWeightedHomogeneous
        (Sum.elim (fun _ : X => 1) (lowTaggedWeight J k)) k := by
      intro α hα
      by_contra hweight
      apply hα
      rw [coeff_coordinate, hhom α hweight, map_zero]
    intro α hα
    exact (hh (MvPolynomial.mem_support_iff.mp hα)).le
  have hscalar (j : η) : MajorPhaseDetectedConclusion (L := M) J k U poly c
      (coordinate (basis.coord j).toAddMonoidHom pvec) N ((p + C) ^ C) :=
    hdetect J (W j) D htk (R j) N poly hpoly U hcoeff Ψ c
      (coordinate (basis.coord j).toAddMonoidHom pvec) (hsupport j)
      β hβ p Rrank hp (hR j) (hRcap j) hdim (hmod j) (hcover j) hLip hΨ hN hRrank hrank (hcorr j)
  exact majorPhaseVectorDetectedConclusion_of_coordinates J k U poly c N ((p + C) ^ C)
    basis pvec hhom hscalar

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct NNReal BigOperators

theorem exists_full_restricted_grade_vector_major_detection (m k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X L M ι η : Type} [Fintype X] [DecidableEq X] [Fintype η]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s t e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (J : Fin m → Type) [∀ j, Fintype (J j)]
      (fast : Submodule ℚ F.AssociatedGraded)
      (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
      (residual : F.RealPolynomialSymbol (fullTaggedVariableWeight (X := X) J))
      {periodCap coverCap : ℝ} {Lip : ℝ≥0}
      (W : η → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
      (D : RationalFilteredNilmanifold M t e) (_htk : t < k)
      (R : η → D.Niltest (fun _ : X => 1))
      (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (_hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (_hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ U j)
      (Ψ : PatchKernel (Fintype.card (LowTaggedIndex J k)))
      (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ)
      (β : (X → ℤ) → Fin (Fintype.card (LowTaggedIndex J k)) → ℤ)
      (_hβ : ∀ u ∈ integerBox N, ∀ i,
        |MvPolynomial.eval (fun x => (u x : ℝ)) (lowTaggedPolynomial J k poly i) -
          c i - (β u i : ℝ)| ≤ 1 / 2)
      (p Rrank : ℝ), 0 ≤ p → (∀ j, (R j).ComplexityLE p) →
      (∀ j, ((R j).normBound : ℝ) ≤ 1) →
      ((Fintype.card X + Fintype.card (Σ j, J j) : ℕ) : ℝ) ≤ p →
      (∀ j, ((W j).modulus : ℝ) ≤ Real.exp p) →
      (∀ j, ((W j).cover : ℝ) ≤ Real.exp p) →
      (Lip : ℝ) ≤ Real.exp p → (Ψ.lip : ℝ) ≤ Real.exp p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (N i : ℝ)) →
      Real.exp ((p + C) ^ C) ≤ Rrank →
      (∀ j, HasLayerSamplingRank (j.val + 1)
        (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
      (∀ j, Real.exp (-p) ≤ ‖𝔼 u ∈ integerBox N,
        (W j).eval N poly u * majorPhaseSample J k poly Ψ c
          (coordinate (basis.coord j).toAddMonoidHom
            (lowTaggedVectorRestrict J k (F.realSymbolGradeQuotientPolynomial b ω hF
              (fullTaggedVariableWeight J) fast k residual))) β (R j).eval u‖) →
      MajorPhaseVectorDetectedConclusion (L := M) J k U poly c N ((p + C) ^ C) basis
        (lowTaggedVectorRestrict J k (F.realSymbolGradeQuotientPolynomial b ω hF
          (fullTaggedVariableWeight J) fast k residual)) ∧
      ∀ (u : X → ℝ) (z : ∀ j, J j → ℝ),
        eval₂ (Sum.elim u (fun a : Σ j, J j => z a.1 a.2))
          (F.realSymbolGradeQuotientPolynomial b ω hF (fullTaggedVariableWeight J) fast k residual) =
        eval₂ (Sum.elim u (lowTaggedCoordinates J k z))
          (lowTaggedVectorRestrict J k (F.realSymbolGradeQuotientPolynomial b ω hF
            (fullTaggedVariableWeight J) fast k residual)) := by
  obtain ⟨C, hC, hdetect⟩ := exists_homogeneous_vector_major_detection m k hk
  refine ⟨C, hC, ?_⟩
  intro X L M ι η _ _ _ _ _ _ _ s t e _ _ _ _ F b ω hF J _ fast basis residual
    periodCap coverCap Lip W D htk R N poly hpoly U hcoeff Ψ c β hβ p Rrank hp hR
    hRcap hdim hmod hcover hLip hΨ hN hRrank hrank hcorr
  constructor
  · apply hdetect J basis
      (lowTaggedVectorRestrict J k (F.realSymbolGradeQuotientPolynomial b ω hF
        (fullTaggedVariableWeight J) fast k residual))
      _ W D htk R N poly hpoly U hcoeff Ψ c β hβ p Rrank hp hR hRcap hdim
      hmod hcover hLip hΨ hN hRrank hrank hcorr
    exact lowTaggedVectorRestrict_homogeneous J k _
      (F.realSymbolGradeQuotientPolynomial_homogeneous b ω hF (fullTaggedVariableWeight J) fast k residual)
  · intro u z
    apply lowTaggedVectorRestrict_eval_real J k _ _ u z
    intro α hα
    exact F.realSymbolGradeQuotientPolynomial_homogeneous b ω hF (fullTaggedVariableWeight J)
      fast k residual α (ne_of_gt hα)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial RationalFilteredNilmanifold
open scoped TensorProduct NNReal BigOperators

theorem exists_full_restricted_grade_major_matching (m k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X L M ι η : Type} [Fintype X] [DecidableEq X] [Fintype η]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s t e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (J : Fin m → Type) [∀ j, Fintype (J j)]
      (fast : Submodule ℚ F.AssociatedGraded)
      (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
      (lift : (F.AssociatedGraded ⧸ fast) →ₗ[ℚ] F.AssociatedGraded)
      (_hfast : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω fast)
      (_hsection : ∀ y, fast.mkQ (lift y) = y)
      (Z left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight J))
      (K₀ : Set (X ⊕ (Σ j, J j) → ℝ))
      (_hK₀ : ∀ t ∈ K₀, ∀ r : ℚ,
        (fun i => (r : ℝ) ^ fullTaggedVariableWeight J i * t i) ∈ K₀)
      (_hlower : ∀ t ∈ K₀, ∀ j < k,
        F.realSymbolGradeEvaluation b ω hF (fullTaggedVariableWeight J) j t
          (left⁻¹ * Z * right⁻¹).coord ∈ fast.baseChange ℝ)
      {periodCap coverCap : ℝ} {Lip : ℝ≥0}
      (W : η → NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
      (D : RationalFilteredNilmanifold M t e) (_htk : t < k)
      (R : η → D.Niltest (fun _ : X => 1))
      (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (_hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (_hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ U j)
      (Ψ : PatchKernel (Fintype.card (LowTaggedIndex J k)))
      (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ)
      (β : (X → ℤ) → Fin (Fintype.card (LowTaggedIndex J k)) → ℤ)
      (_hβ : ∀ u ∈ integerBox N, ∀ i,
        |MvPolynomial.eval (fun x => (u x : ℝ)) (lowTaggedPolynomial J k poly i) -
          c i - (β u i : ℝ)| ≤ 1 / 2)
      (p Rrank : ℝ), 0 ≤ p → (∀ j, (R j).ComplexityLE p) →
      (∀ j, ((R j).normBound : ℝ) ≤ 1) →
      ((Fintype.card X + Fintype.card (Σ j, J j) : ℕ) : ℝ) ≤ p →
      (∀ j, ((W j).modulus : ℝ) ≤ Real.exp p) →
      (∀ j, ((W j).cover : ℝ) ≤ Real.exp p) →
      (Lip : ℝ) ≤ Real.exp p → (Ψ.lip : ℝ) ≤ Real.exp p →
      (∀ i, Real.exp ((p + C) ^ C) ≤ (N i : ℝ)) →
      Real.exp ((p + C) ^ C) ≤ Rrank →
      (∀ j, HasLayerSamplingRank (j.val + 1)
        (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
      (∀ j, Real.exp (-p) ≤ ‖𝔼 u ∈ integerBox N,
        (W j).eval N poly u * majorPhaseSample J k poly Ψ c
          (coordinate (basis.coord j).toAddMonoidHom
            (lowTaggedVectorRestrict J k (F.realSymbolGradeQuotientPolynomial b ω hF
              (fullTaggedVariableWeight J) fast k (left⁻¹ * Z * right⁻¹).coord))) β (R j).eval u‖) →
      FullTaggedDetectedMajorGradeConclusion (M := M) F b ω hF J k fast basis lift
        Z left right K₀ U poly c N ((p + C) ^ C) := by
  obtain ⟨C, hC, hdetect⟩ := exists_full_restricted_grade_vector_major_detection m k hk
  refine ⟨C, hC, ?_⟩
  intro X L M ι η _ _ _ _ _ _ _ s t e _ _ _ _ F b ω hF J _ fast basis lift hfast hsection
    Z left right K₀ hK₀ hlower periodCap coverCap Lip W D htk R N poly hpoly U hcoeff
    Ψ c β hβ p Rrank hp hR hRcap hdim hmod hcover hLip hΨ hN hRrank hrank hcorr
  have hdetected := hdetect F b ω hF J fast basis (left⁻¹ * Z * right⁻¹).coord
    W D htk R N poly hpoly U hcoeff Ψ c β hβ p Rrank hp hR hRcap hdim hmod hcover
    hLip hΨ hN hRrank hrank hcorr
  exact fullTaggedDetectedMajorGradeConclusion_of_vector_detection F b ω hF J k fast basis lift
    Z left right K₀ U poly c N ((p + C) ^ C) hfast hsection hK₀ hlower hdetected.1

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.BufferedSampledCurrentGradePhase
noncomputable section
namespace OAI

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial
section ScalarTop
variable {σ τ R : Type*} [CommRing R]

theorem sampledTopPhase_remainder (w : σ → ℕ) (v : τ → ℕ)
    (β : σ → MvPolynomial τ R)
    (hβ : ∀ i, β i ∈ weightedSupportLE v (w i))
    {P : MvPolynomial σ R} {k : ℕ}
    (hP : P.IsWeightedHomogeneous w k) :
    aeval β P - aeval (fun i => weightedHomogeneousComponent v (w i) (β i)) P ∈
      weightedSupportLT v k := by
  apply weightedComparison_difference w v
    (aeval β) (aeval (fun i => weightedHomogeneousComponent v (w i) (β i)))
  · intro i
    simpa only [aeval_X] using hβ i
  · intro i
    simpa only [aeval_X] using weightedTopPart_preserves_degree v v (w i) (hβ i)
  · intro i
    simpa only [aeval_X] using weightedTopPart_remainder_lt v (hβ i)
  · exact fun _ ha => (hP (mem_support_iff.mp ha)).le

theorem sampledTopPhase_homogeneousComponent (w : σ → ℕ)
    (β : σ → MvPolynomial τ R)
    (hβ : ∀ i, β i ∈ weightedSupportLE (fun _ : τ => 1) (w i))
    {P : MvPolynomial σ R} {k : ℕ}
    (hP : P.IsWeightedHomogeneous w k) :
    homogeneousComponent k (aeval β P) =
      aeval (fun i => homogeneousComponent (w i) (β i)) P := by
  apply weightedHomogeneousComponent_eq_of_sub_lower (fun _ : τ => 1)
  · exact sampledTopPhase_remainder w (fun _ : τ => 1) β hβ hP
  · exact aeval_isWeightedHomogeneous w (fun _ : τ => 1) _
      (fun i => weightedHomogeneousComponent_isWeightedHomogeneous _ _) hP

theorem sampledTopPhase_remainder_totalDegree (w : σ → ℕ)
    (β : σ → MvPolynomial τ R)
    (hβ : ∀ i, β i ∈ weightedSupportLE (fun _ : τ => 1) (w i))
    {P : MvPolynomial σ R} {n : ℕ}
    (hP : P.IsWeightedHomogeneous w (n + 1)) :
    (aeval β P - aeval (fun i => homogeneousComponent (w i) (β i)) P).totalDegree ≤ n := by
  apply (mem_weightedSupportLE_one_iff _ _).mp
  exact weightedSupportLT_succ_le
    (sampledTopPhase_remainder w (fun _ : τ => 1) β hβ hP)
theorem sampledTopPhase_coordinate_homogeneous (k : ℕ) (P : MvPolynomial τ R) :
    (homogeneousComponent k P).IsWeightedHomogeneous (fun _ : τ => 1) k :=
  weightedHomogeneousComponent_isWeightedHomogeneous _ _

end ScalarTop

theorem sampledCurrentGrade_sampledCurrentGrade_realifyFunctional_basis_coord {V η : Type*} [AddCommGroup V] [Module ℚ V]
    (e : Module.Basis η ℚ V) (j : η) :
    realifyFunctional (e.coord j) = (e.baseChange ℝ).coord j := by
  classical
  apply (e.baseChange ℝ).ext
  intro i
  rw [Module.Basis.baseChange_apply, realifyFunctional_tmul, one_mul]
  simp

namespace NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem quotientFunctional_kills_fast (U : Submodule ℚ F.AssociatedGraded)
    (ℓ : (F.AssociatedGraded ⧸ U) →ₗ[ℚ] ℚ) (x : F.AssociatedGraded) (hx : x ∈ U) :
    (ℓ.comp U.mkQ) x = 0 := by
  have hz : U.mkQ x = 0 := by
    change x ∈ LinearMap.ker U.mkQ
    rwa [Submodule.ker_mkQ]
  simp only [LinearMap.comp_apply, hz, map_zero]

theorem scalarSymbolPolynomial_component_quotient (w : σ → ℕ)
    (U : Submodule ℚ F.AssociatedGraded) (ℓ : (F.AssociatedGraded ⧸ U) →ₗ[ℚ] ℚ)
    (k : ℕ) (g : F.RealPolynomialSymbolGroup w) :
    weightedHomogeneousComponent w k (F.scalarSymbolPolynomial b ω hF w (ℓ.comp U.mkQ) g) =
      coordinate (realifyFunctional ℓ).toAddMonoidHom
        (F.realSymbolGradeQuotientPolynomial b ω hF w U k g.coord) := by
  rw [scalarSymbolPolynomial, realSymbolGradeQuotientPolynomial,
    F.realGradedSymbolPolynomial_gradeProjection_eq_weightedHomogeneousPart,
    ← coordinate_weightedHomogeneousPart]
  ext α
  simp only [coeff_coordinate, coefficients_map, LinearMap.toAddMonoidHom_coe,
    LinearMap.restrictScalars_apply]
  exact realifyFunctional_comp ℓ U.mkQ _

theorem realSymbolGradeQuotientPolynomial_homogeneousPullback
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (U : Submodule ℚ F.AssociatedGraded) (k : ℕ) (x : F.RealPolynomialSymbol w) :
    F.realSymbolGradeQuotientPolynomial b ω hF v U k
        (F.realSymbolHomogeneousPullback b ω hF w v β x) =
      realChartSubstitute β (F.realSymbolGradeQuotientPolynomial b ω hF w U k x) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval₂_zero (K := ℝ)
  intro u
  rw [map_sub, eval₂_realChartSubstitute, F.realSymbolGradeQuotientPolynomial_eval,
    F.realSymbolGradeQuotientPolynomial_eval,
    F.realSymbolGradeEvaluation_homogeneousPullback b ω hF w v β hβ, sub_self]

theorem scalarSymbolPolynomial_component_homogeneousPullback
    (w : σ → ℕ) (v : τ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous v (w i))
    (U : Submodule ℚ F.AssociatedGraded) (ℓ : (F.AssociatedGraded ⧸ U) →ₗ[ℚ] ℚ)
    (k : ℕ) (Z left right : F.RealPolynomialSymbolGroup w) :
    let pull := F.realSymbolHomogeneousPullbackHom b ω hF w v β hβ
    weightedHomogeneousComponent v k
        (F.scalarSymbolPolynomial b ω hF v (ℓ.comp U.mkQ)
          ((pull left)⁻¹ * pull Z * (pull right)⁻¹)) =
      aeval β (coordinate (realifyFunctional ℓ).toAddMonoidHom
        (F.realSymbolGradeQuotientPolynomial b ω hF w U k (left⁻¹ * Z * right⁻¹).coord)) := by
  dsimp only
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul,
    F.scalarSymbolPolynomial_component_quotient,
    F.realSymbolHomogeneousPullbackHom_coord,
    F.realSymbolGradeQuotientPolynomial_homogeneousPullback b ω hF w v β hβ]
  apply MvPolynomial.funext
  intro u
  rw [← coordinate_eval₂, eval₂_realChartSubstitute, coordinate_eval₂]
  exact (MvPolynomial.comp_aeval_apply β (MvPolynomial.aeval u) _).symm

theorem scalarSymbolPolynomial_homogeneousComponent_homogeneousPullback
    (w : σ → ℕ) (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous (fun _ : τ => 1) (w i))
    (U : Submodule ℚ F.AssociatedGraded) (ℓ : (F.AssociatedGraded ⧸ U) →ₗ[ℚ] ℚ)
    (k : ℕ) (Z left right : F.RealPolynomialSymbolGroup w) :
    let pull := F.realSymbolHomogeneousPullbackHom b ω hF w (fun _ : τ => 1) β hβ
    homogeneousComponent k
        (F.scalarSymbolPolynomial b ω hF (fun _ : τ => 1) (ℓ.comp U.mkQ)
          ((pull left)⁻¹ * pull Z * (pull right)⁻¹)) =
      aeval β (coordinate (realifyFunctional ℓ).toAddMonoidHom
        (F.realSymbolGradeQuotientPolynomial b ω hF w U k (left⁻¹ * Z * right⁻¹).coord)) :=
  F.scalarSymbolPolynomial_component_homogeneousPullback b ω hF w (fun _ : τ => 1)
    β hβ U ℓ k Z left right

theorem realSymbolGradeQuotientPolynomial_functional_homogeneous (w : σ → ℕ)
    (U : Submodule ℚ F.AssociatedGraded)
    (ℓ : (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U)) →ₗ[ℝ] ℝ)
    (k : ℕ) (x : F.RealPolynomialSymbol w) :
    (coordinate ℓ.toAddMonoidHom
      (F.realSymbolGradeQuotientPolynomial b ω hF w U k x)).IsWeightedHomogeneous w k := by
  intro α hα
  by_contra hweight
  apply hα
  rw [coeff_coordinate,
    F.realSymbolGradeQuotientPolynomial_homogeneous b ω hF w U k x α hweight, map_zero]

theorem exists_sampledCurrentGrade_lower_phase (w : σ → ℕ)
    (β : σ → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE (fun _ : τ => 1) (w i))
    (U : Submodule ℚ F.AssociatedGraded) (ℓ : (F.AssociatedGraded ⧸ U) →ₗ[ℚ] ℚ)
    (n : ℕ) (Z left right : F.RealPolynomialSymbolGroup w) :
    let topβ := fun i => homogeneousComponent (w i) (β i)
    let pull := F.realSymbolHomogeneousPullbackHom b ω hF w (fun _ : τ => 1) topβ
      (fun i => sampledTopPhase_coordinate_homogeneous (w i) (β i))
    ∃ lower : MvPolynomial τ ℝ, lower.totalDegree ≤ n ∧
      aeval β (coordinate (realifyFunctional ℓ).toAddMonoidHom
        (F.realSymbolGradeQuotientPolynomial b ω hF w U (n + 1) (left⁻¹ * Z * right⁻¹).coord)) =
      homogeneousComponent (n + 1)
        (F.scalarSymbolPolynomial b ω hF (fun _ : τ => 1) (ℓ.comp U.mkQ)
          ((pull left)⁻¹ * pull Z * (pull right)⁻¹)) + lower := by
  dsimp only
  let P := coordinate (realifyFunctional ℓ).toAddMonoidHom
    (F.realSymbolGradeQuotientPolynomial b ω hF w U (n + 1) (left⁻¹ * Z * right⁻¹).coord)
  have hP : P.IsWeightedHomogeneous w (n + 1) :=
    F.realSymbolGradeQuotientPolynomial_functional_homogeneous b ω hF w U
      (realifyFunctional ℓ) (n + 1) _
  refine ⟨aeval β P - aeval (fun i => homogeneousComponent (w i) (β i)) P,
    sampledTopPhase_remainder_totalDegree w β hβ hP, ?_⟩
  rw [F.scalarSymbolPolynomial_homogeneousComponent_homogeneousPullback]
  change aeval β P = aeval (fun i => homogeneousComponent (w i) (β i)) P +
    (aeval β P - aeval (fun i => homogeneousComponent (w i) (β i)) P)
  abel

theorem sampledCurrentGrade_phase_lowTagged_eval {m : ℕ} {X : Type}
    (J : Fin m → Type) [∀ j, Fintype (J j)] (k : ℕ)
    (β : X ⊕ (Σ j, J j) → MvPolynomial τ ℝ)
    (hβ : ∀ i, (β i).IsWeightedHomogeneous (fun _ : τ => 1) (fullTaggedVariableWeight J i))
    (U : Submodule ℚ F.AssociatedGraded) (ℓ : (F.AssociatedGraded ⧸ U) →ₗ[ℚ] ℚ)
    (Z left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    (u : τ → ℝ) :
    let pull := F.realSymbolHomogeneousPullbackHom b ω hF (fullTaggedVariableWeight J)
      (fun _ : τ => 1) β hβ
    MvPolynomial.eval u (homogeneousComponent k
      (F.scalarSymbolPolynomial b ω hF (fun _ : τ => 1) (ℓ.comp U.mkQ)
        ((pull left)⁻¹ * pull Z * (pull right)⁻¹))) =
    MvPolynomial.eval (fun i => MvPolynomial.eval u (β (lowTaggedVariableEmbedding J k i)))
      (coordinate (realifyFunctional ℓ).toAddMonoidHom
        (lowTaggedVectorRestrict J k (F.realSymbolGradeQuotientPolynomial b ω hF
          (fullTaggedVariableWeight J) U k (left⁻¹ * Z * right⁻¹).coord))) := by
  dsimp only
  rw [F.scalarSymbolPolynomial_homogeneousComponent_homogeneousPullback]
  let P := F.realSymbolGradeQuotientPolynomial b ω hF
    (fullTaggedVariableWeight J) U k (left⁻¹ * Z * right⁻¹).coord
  have hP : DegreeLE (fullTaggedVariableWeight J) k P := by
    intro α hα
    exact F.realSymbolGradeQuotientPolynomial_homogeneous b ω hF
      (fullTaggedVariableWeight J) U k _ α (Nat.ne_of_gt hα)
  have he := congrArg (realifyFunctional ℓ)
    (lowTaggedVectorRestrict_eval₂ J k P hP (fun i => MvPolynomial.eval u (β i)))
  rw [coordinate_eval₂, coordinate_eval₂] at he
  calc
    _ = MvPolynomial.eval (fun i => MvPolynomial.eval u (β i))
        (coordinate (realifyFunctional ℓ).toAddMonoidHom P) :=
      MvPolynomial.comp_aeval_apply β (MvPolynomial.aeval u) _
    _ = _ := he

theorem realSymbolGradeQuotientPolynomial_lowTagged_aeval {m : ℕ} {X : Type}
    (J : Fin m → Type) [∀ j, Fintype (J j)] (k : ℕ)
    (β : X ⊕ (Σ j, J j) → MvPolynomial τ ℝ)
    (U : Submodule ℚ F.AssociatedGraded)
    (ℓ : (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ U)) →ₗ[ℝ] ℝ)
    (x : F.RealPolynomialSymbol (fullTaggedVariableWeight (X := X) J)) :
    aeval β (coordinate ℓ.toAddMonoidHom
      (F.realSymbolGradeQuotientPolynomial b ω hF (fullTaggedVariableWeight J) U k x)) =
    aeval (β ∘ lowTaggedVariableEmbedding J k) (coordinate ℓ.toAddMonoidHom
      (lowTaggedVectorRestrict J k
        (F.realSymbolGradeQuotientPolynomial b ω hF (fullTaggedVariableWeight J) U k x))) := by
  let P := F.realSymbolGradeQuotientPolynomial b ω hF (fullTaggedVariableWeight J) U k x
  have hP : DegreeLE (fullTaggedVariableWeight J) k P := by
    intro α hα
    exact F.realSymbolGradeQuotientPolynomial_homogeneous b ω hF
      (fullTaggedVariableWeight J) U k x α (Nat.ne_of_gt hα)
  have hc := congrArg (coordinate ℓ.toAddMonoidHom) (lowTaggedVectorExtend_restrict J k P hP)
  rw [coordinate_lowTaggedVectorExtend] at hc
  change aeval β (coordinate ℓ.toAddMonoidHom P) = _
  rw [← hc, MvPolynomial.aeval_rename]

theorem exists_sampledCurrentGrade_lowTagged_lower_phase {m : ℕ} {X η : Type}
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    (β : X ⊕ (Σ j, J j) → MvPolynomial τ ℝ)
    (hβ : ∀ i, β i ∈ weightedSupportLE (fun _ : τ => 1) (fullTaggedVariableWeight J i))
    (U : Submodule ℚ F.AssociatedGraded)
    (eQ : Basis η ℚ (F.AssociatedGraded ⧸ U)) (j : η)
    (n : ℕ) (Z left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)) :
    let topβ := fun i => homogeneousComponent (fullTaggedVariableWeight J i) (β i)
    let pull := F.realSymbolHomogeneousPullbackHom b ω hF (fullTaggedVariableWeight J)
      (fun _ : τ => 1) topβ
      (fun i => sampledTopPhase_coordinate_homogeneous (fullTaggedVariableWeight J i) (β i))
    ∃ lower : MvPolynomial τ ℝ, lower.totalDegree ≤ n ∧
      aeval (β ∘ lowTaggedVariableEmbedding J (n + 1))
        (coordinate ((eQ.baseChange ℝ).coord j).toAddMonoidHom
          (lowTaggedVectorRestrict J (n + 1) (F.realSymbolGradeQuotientPolynomial b ω hF
            (fullTaggedVariableWeight J) U (n + 1) (left⁻¹ * Z * right⁻¹).coord))) =
      homogeneousComponent (n + 1)
        (F.scalarSymbolPolynomial b ω hF (fun _ : τ => 1) ((eQ.coord j).comp U.mkQ)
          ((pull left)⁻¹ * pull Z * (pull right)⁻¹)) + lower := by
  obtain ⟨lower, hdegree, hphase⟩ := F.exists_sampledCurrentGrade_lower_phase b ω hF
    (fullTaggedVariableWeight J) β hβ U (eQ.coord j) n Z left right
  refine ⟨lower, hdegree, ?_⟩
  rw [sampledCurrentGrade_sampledCurrentGrade_realifyFunctional_basis_coord,
    F.realSymbolGradeQuotientPolynomial_lowTagged_aeval b ω hF J (n + 1)] at hphase
  with_reducible exact hphase

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def majorPhasePlateauKernel (d : ℕ) : PatchKernel d where
  value x := linearCutoff (1 / 8) (1 / 8) ‖x‖
  nonneg x := (linearCutoff_range _ _ _).1
  le_one x := (linearCutoff_range _ _ _).2
  support x hx i := by
    have hnorm : ‖x‖ < (1 / 4 : ℝ) := by
      by_contra h
      apply hx
      apply linearCutoff_eq_zero
      norm_num at h ⊢
      exact h
    have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
    exact hi.trans hnorm.le
  lip := 8
  lipschitz := by
    have h := (linearCutoff_lipschitz (1 / 8) (1 / 8) (by norm_num)).comp
      (lipschitzWith_one_norm : LipschitzWith 1 (fun x : Fin d → ℝ => ‖x‖))
    simpa only [Function.comp_def, one_div, inv_inv, mul_one] using h

@[simp] theorem majorPhasePlateauKernel_lip (d : ℕ) :
    (majorPhasePlateauKernel d).lip = 8 := rfl

theorem majorPhasePlateauKernel_one {d : ℕ} (x : Fin d → ℝ)
    (hx : ∀ i, |x i| ≤ 1 / 8) : (majorPhasePlateauKernel d).value x = 1 := by
  apply linearCutoff_eq_one _ _ (by norm_num)
  exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (by
    simpa only [Real.norm_eq_abs] using hx)

namespace VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial

variable {m : ℕ} {X : Type} (J : Fin m → Type) [∀ j, Fintype (J j)] (k : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ)

noncomputable def majorPhaseNearestLift (u : X → ℤ) :
    Fin (Fintype.card (LowTaggedIndex J k)) → ℤ :=
  nearestIntegerLift (fun i => MvPolynomial.eval (fun x => (u x : ℝ))
    (lowTaggedPolynomial J k poly i) - c i)

theorem majorPhaseNearestLift_close (u : X → ℤ)
    (i : Fin (Fintype.card (LowTaggedIndex J k))) :
    |MvPolynomial.eval (fun x => (u x : ℝ)) (lowTaggedPolynomial J k poly i) - c i -
      (majorPhaseNearestLift J k poly c u i : ℝ)| ≤ 1 / 2 :=
  by
    unfold majorPhaseNearestLift
    exact nearestIntegerLift_close
      (fun j => MvPolynomial.eval (fun x => (u x : ℝ)) (lowTaggedPolynomial J k poly j) - c j) i

noncomputable def majorPhasePlateauSignal
    (P : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) ℝ) (u : X → ℤ) : ℂ :=
  majorPhaseSample J k poly (majorPhasePlateauKernel _) c P
    (majorPhaseNearestLift J k poly c) (fun _ => 1) u

theorem majorPhasePlateauSignal_norm_le_one
    (P : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) ℝ) (u : X → ℤ) :
    ‖majorPhasePlateauSignal J k poly c P u‖ ≤ 1 := by
  unfold majorPhasePlateauSignal majorPhaseSample
  rw [mul_one, norm_mul]
  simp only [Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg ((majorPhasePlateauKernel _).nonneg _)]
  exact (majorPhasePlateauKernel _).le_one _

theorem majorPhaseNearestLift_eq_of_close
    (u : X → ℤ) (b : Fin (Fintype.card (LowTaggedIndex J k)) → ℤ)
    (hb : ∀ i, |MvPolynomial.eval (fun x => (u x : ℝ))
      (lowTaggedPolynomial J k poly i) - c i - (b i : ℝ)| ≤ 1 / 8) :
    majorPhaseNearestLift J k poly c u = b := by
  apply Eq.symm
  apply (majorPhasePlateauKernel _).buffered_lift_unique
    (fun i => MvPolynomial.eval (fun x => (u x : ℝ)) (lowTaggedPolynomial J k poly i) - c i)
    (majorPhaseNearestLift J k poly c u) b
    (majorPhaseNearestLift_close J k poly c u)
  rw [majorPhasePlateauKernel_one _ hb]
  norm_num

theorem majorPhasePlateauSignal_eq_phase
    (P : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) ℝ)
    (u : X → ℤ) (b : Fin (Fintype.card (LowTaggedIndex J k)) → ℤ)
    (hb : ∀ i, |MvPolynomial.eval (fun x => (u x : ℝ))
      (lowTaggedPolynomial J k poly i) - c i - (b i : ℝ)| ≤ 1 / 8) :
    majorPhasePlateauSignal J k poly c P u =
      (Real.fourierChar (MvPolynomial.eval (fun i => ((Sum.elim u b i : ℤ) : ℝ)) P) : ℂ) := by
  unfold majorPhasePlateauSignal majorPhaseSample
  rw [majorPhaseNearestLift_eq_of_close J k poly c u b hb]
  rw [majorPhasePlateauKernel_one _ hb]
  simp only [Complex.ofReal_one, one_mul, mul_one]

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial

noncomputable def integerSampledRealChart {σ τ : Type*}
    (β : σ → MvPolynomial τ ℤ) : σ → MvPolynomial τ ℝ :=
  fun i => MvPolynomial.map (Int.castRingHom ℝ) (β i)

theorem integerSampledRealChart_eval {σ τ : Type*}
    (β : σ → MvPolynomial τ ℤ) (u : τ → ℤ) (i : σ) :
    MvPolynomial.eval (fun x => (u x : ℝ)) (integerSampledRealChart β i) =
      (MvPolynomial.eval u (β i) : ℝ) :=
  (MvPolynomial.map_eval (Int.castRingHom ℝ) u (β i)).symm

noncomputable def integerSampledSpatial {m : ℕ} {X τ : Type*} {J : Fin m → Type*}
    (β : X ⊕ (Σ j, J j) → MvPolynomial τ ℤ) (u : τ → ℤ) : X → ℤ :=
  fun x => MvPolynomial.eval u (β (Sum.inl x))

noncomputable def integerSampledLowTags {m : ℕ} {X τ : Type*}
    (J : Fin m → Type*) [∀ j, Fintype (J j)] (k : ℕ)
    (β : X ⊕ (Σ j, J j) → MvPolynomial τ ℤ) (u : τ → ℤ) :
    Fin (Fintype.card (LowTaggedIndex J k)) → ℤ :=
  fun i => MvPolynomial.eval u (β (Sum.inr (lowTaggedIndex J k i)))

theorem majorPhasePlateauSignal_integerChart_eq {m : ℕ} {X : Type} {τ : Type*}
    (J : Fin m → Type) [∀ j, Fintype (J j)] (k : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ)
    (β : X ⊕ (Σ j, J j) → MvPolynomial τ ℤ)
    (P : MvPolynomial (X ⊕ Fin (Fintype.card (LowTaggedIndex J k))) ℝ)
    (u : τ → ℤ)
    (hb : ∀ i, |MvPolynomial.eval (fun x => (integerSampledSpatial β u x : ℝ))
      (lowTaggedPolynomial J k poly i) - c i - (integerSampledLowTags J k β u i : ℝ)| ≤ 1 / 8) :
    majorPhasePlateauSignal J k poly c P (integerSampledSpatial β u) =
      (Real.fourierChar (MvPolynomial.eval (fun x => (u x : ℝ))
        (aeval (integerSampledRealChart β ∘ lowTaggedVariableEmbedding J k) P)) : ℂ) := by
  rw [majorPhasePlateauSignal_eq_phase J k poly c P
    (integerSampledSpatial β u) (integerSampledLowTags J k β u) hb]
  have he : MvPolynomial.eval (fun x => (u x : ℝ))
      (aeval (integerSampledRealChart β ∘ lowTaggedVariableEmbedding J k) P) =
      MvPolynomial.eval
        (fun i => ((Sum.elim (integerSampledSpatial β u) (integerSampledLowTags J k β u) i : ℤ) : ℝ)) P := by
    calc
      _ = MvPolynomial.eval (fun i => MvPolynomial.eval (fun x => (u x : ℝ))
          (integerSampledRealChart β (lowTaggedVariableEmbedding J k i))) P :=
        MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval (fun x => (u x : ℝ))) P
      _ = _ := by
        apply congrArg (fun z => MvPolynomial.eval z P)
        funext i
        rw [integerSampledRealChart_eval]
        cases i <;> rfl
  rw [he]

end Erdos3.VectorPolynomial

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct

theorem exists_bufferedSampledCurrentGrade_phase
    {m : ℕ} {X η : Type} {τ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (J : Fin m → Type) [∀ j, Fintype (J j)]
    (β : X ⊕ (Σ j, J j) → MvPolynomial τ ℤ)
    (hβ : ∀ i, integerSampledRealChart β i ∈
      weightedSupportLE (fun _ : τ => 1) (fullTaggedVariableWeight J i))
    (U : Submodule ℚ F.AssociatedGraded)
    (eQ : Basis η ℚ (F.AssociatedGraded ⧸ U)) (j : η)
    (n : ℕ) (Z left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (c : Fin (Fintype.card (LowTaggedIndex J (n + 1))) → ℝ) :
    let topβ := fun i => homogeneousComponent (fullTaggedVariableWeight J i) (integerSampledRealChart β i)
    let pull := F.realSymbolHomogeneousPullbackHom b ω hF (fullTaggedVariableWeight J)
      (fun _ : τ => 1) topβ
      (fun i => sampledTopPhase_coordinate_homogeneous (fullTaggedVariableWeight J i) (integerSampledRealChart β i))
    ∃ lower : MvPolynomial τ ℝ, lower.totalDegree ≤ n ∧
      ∀ u : τ → ℤ,
      (∀ i, |MvPolynomial.eval (fun x => (integerSampledSpatial β u x : ℝ))
        (lowTaggedPolynomial J (n + 1) poly i) - c i -
        (integerSampledLowTags J (n + 1) β u i : ℝ)| ≤ 1 / 8) →
      majorPhasePlateauSignal J (n + 1) poly c
        (coordinate ((eQ.baseChange ℝ).coord j).toAddMonoidHom
          (lowTaggedVectorRestrict J (n + 1) (F.realSymbolGradeQuotientPolynomial b ω hF
            (fullTaggedVariableWeight J) U (n + 1) (left⁻¹ * Z * right⁻¹).coord)))
        (integerSampledSpatial β u) =
      (Real.fourierChar (MvPolynomial.eval (fun x => (u x : ℝ))
        (homogeneousComponent (n + 1)
          (F.scalarSymbolPolynomial b ω hF (fun _ : τ => 1) ((eQ.coord j).comp U.mkQ)
            ((pull left)⁻¹ * pull Z * (pull right)⁻¹)) + lower)) : ℂ) := by
  obtain ⟨lower, hdegree, hphase⟩ := F.exists_sampledCurrentGrade_lowTagged_lower_phase
    b ω hF J (integerSampledRealChart β) hβ U eQ j n Z left right
  refine ⟨lower, hdegree, ?_⟩
  intro u hb
  rw [majorPhasePlateauSignal_integerChart_eq J (n + 1) poly c β _ u hb, hphase]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

