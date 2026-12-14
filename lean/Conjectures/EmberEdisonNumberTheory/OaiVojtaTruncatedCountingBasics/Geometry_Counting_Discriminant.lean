import Conjectures.EmberEdisonNumberTheory.OaiVojtaGeometricOpenPoints.Statements
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.DedekindDomain.SInteger
import Conjectures.EmberEdisonNumberTheory.OaiVojtaTruncatedCountingBasics.Geo_Point_Local
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part001Infinity

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory Limits AlgebraicGeometry NumberField
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

 
def logDiscr (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}}

abbrev countingBase (S : Finset (FinPlace K)) := Set.integer (S : Set (FinPlace K)) K

 

structure ReductionModel (π : X ⟶ Sp K) where
  S : Finset (FinPlace K)
  Y : Scheme.{0}
  model : Y ⟶ Sp (countingBase S)
  proper : IsProper model
  j : X ⟶ Y
  pb : IsPullback j π model (Sp.map (countingBase S).val.toRingHom)


instance reductionModelProper {π : X ⟶ Sp K} (M : ReductionModel π) :
    IsProper M.model := M.proper


namespace ReductionModel

variable {π : X ⟶ Sp K}

 
def boundary (M : ReductionModel π) (D : Set X) : Set M.Y :=
  closure (M.j '' D)

variable {F : Type} [Field F] [NumberField F]

 



def contact (M : ReductionModel π) (D : Set X) (x : X.pt F) (w : FinPlace F) : Prop :=
  w.comap (π.pt x).toRingHom ∉ M.S ∧
  ∃ y : M.Y.pt (w.valuation F).valuationSubring,
    y.map (w.valuation F).valuationSubring.subtype = M.j.pt x ∧
    y.support ∈ M.boundary D

 

def count (M : ReductionModel π) (D : Set X) (x : X.pt F) : ℝ :=
  (∑ᶠ w : FinPlace F, if M.contact D x w then Real.log w.asIdeal.absNorm else 0) /
  Module.finrank ℚ F

end ReductionModel
end OAI.NumberTheory.Vojta.Geometry

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory Limits AlgebraicGeometry NumberField
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable {F : Type} [Field F] [NumberField F]

 
lemma logDiscr_nonneg : 0 ≤ logDiscr F := by
  unfold logDiscr
  apply div_nonneg _ (by positivity)
  refine Real.log_nonneg ?_
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

namespace ReductionModel

variable (M : ReductionModel π) (x : X.pt F)

 

lemma contact_mono {D E : Set X} (hDE : D ⊆ E) {w : FinPlace F} (h : M.contact D x w) :
    M.contact E x w := by
  obtain ⟨hw, y, hy, hb⟩ := h
  exact ⟨hw, y, hy, closure_mono (Set.image_mono hDE) hb⟩

 
lemma countTerm_nonneg (D : Set X) (w : FinPlace F) :
    0 ≤ if M.contact D x w then Real.log w.asIdeal.absNorm else 0 := by
  refine ite_nonneg ?_ le_rfl
  refine Real.log_nonneg ?_
  rw [w.absNorm_eq]
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
    (pow_ne_zero w.f w.resPrime.property.ne_zero))

 
lemma countTerm_mono {D E : Set X} (hDE : D ⊆ E) (w : FinPlace F) :
    (if M.contact D x w then Real.log w.asIdeal.absNorm else 0) ≤
      if M.contact E x w then Real.log w.asIdeal.absNorm else 0 := by
  by_cases hD : M.contact D x w
  · have hE : M.contact E x w := M.contact_mono x hDE hD
    simpa only [hD, hE, ite_true] using
      (le_refl (Real.log w.asIdeal.absNorm))
  · simp only [hD, ite_false]
    exact M.countTerm_nonneg x E w

 
lemma count_nonneg (D : Set X) : 0 ≤ M.count D x := by
  unfold count
  exact div_nonneg (finsum_nonneg fun w => M.countTerm_nonneg x D w) (by positivity)

 
lemma count_empty : M.count ∅ x = 0 := by
  simp [count, contact, boundary]

 

lemma count_mono {D E : Set X} (hDE : D ⊆ E)
    (hD : (Function.support fun w : FinPlace F =>
        if M.contact D x w then Real.log w.asIdeal.absNorm else 0).Finite)
    (hE : (Function.support fun w : FinPlace F =>
        if M.contact E x w then Real.log w.asIdeal.absNorm else 0).Finite) :
    M.count D x ≤ M.count E x := by
  unfold count
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact finsum_le_finsum hD hE (M.countTerm_mono x hDE)

end ReductionModel
end OAI.NumberTheory.Vojta.Geometry


noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open OAI.NumberTheory.Transcendence.Arith (FinPlace)

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
  [Algebra K F] {X : Scheme.{0}} {π : X ⟶ sp K}

def countingGeometryModel (M : CountingModel π) : Geometry.ReductionModel π :=
  ⟨M.S₀, M.Y, M.model, M.proper, M.j, M.genericFibre⟩

private theorem counting_hit_iff (M : CountingModel π) (D : Set X)
    (x : Pt π F) (w : FinPlace F) :
    Hit M D x w ↔ (countingGeometryModel M).contact D (⟨x.val⟩ : X.pt F) w := by
  have hπ : π.pt (⟨x.val⟩ : X.pt F) = Sp.pt (algebraMap K F) :=
    Scheme.pt.ext x.property
  unfold Hit Geometry.ReductionModel.contact
  rw [hπ, Sp.toRingHom_pt]
  refine and_congr ?_ ?_
  · exact ⟨fun hg h => hg _ h rfl, fun h v hv e =>
      h ((IsDedekindDomain.HeightOneSpectrum.ext e :
        w.comap (algebraMap K F) = v).symm ▸ hv)⟩
  · exact ⟨fun ⟨y, e, h⟩ => ⟨⟨y⟩, Scheme.pt.ext e, h⟩,
      fun ⟨y, e, h⟩ => ⟨y.hom, congrArg Scheme.pt.hom e, h⟩⟩

theorem count_eq_geometry (M : CountingModel π) (D : Set X) (x : Pt π F) :
    count M D x = (countingGeometryModel M).count D (⟨x.val⟩ : X.pt F) := by
  classical
  unfold count Geometry.ReductionModel.count
  congr 1
  exact finsum_congr fun w => if_congr (counting_hit_iff M D x w) rfl rfl

end OAI.NumberTheory.Vojta.Comparison
