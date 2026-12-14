import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part035Feasibility
import Mathlib.NumberTheory.Padics.Complex

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Defs
section

/-!
# Nonarchimedean thermal prices for tensor layouts

A field carries a chosen real-valued nonarchimedean absolute value. The
vector sup norm gives the matrix maximum-entry norm and the operator
bound for matrix contraction. The price is multiplicative under tensor
products and satisfies summation and exact direct sum laws. CompatibleRadixScale
normalizes the direct sum without a temperature correction.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open scoped Classical Matrix

class UltrametricAbsoluteValue (F : Type) [Field F] where
  ν : AbsoluteValue F ℝ
  ultrametric : IsNonarchimedean ν

/-- Compatibility witness in case of a normed field with the given
absolute value. -/
class UltrametricAbsoluteValue.IsNorm (F : Type) [NormedField F] [UltrametricAbsoluteValue F] : Prop where
  eq (x : F) : UltrametricAbsoluteValue.ν x = ‖x‖

open UltrametricAbsoluteValue

section
variable {F : Type} [Field F] [UltrametricAbsoluteValue F] {X Y : Type}

/-- Sup-norm -/
def vectorSupNorm [Fintype X] (x : X → F) : ℝ :=
  letI : NormedField F := ν.toNormedField
  ‖x‖

/-- Matrix max-entry norm -/
def matrixMaxNorm [Fintype X] [Fintype Y] (M : Matrix X Y F) : ℝ := vectorSupNorm (vec M)

/-- Operator norm bound -/
def EntrywiseNormBound (M : Matrix X Y F) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ i j, ν (M i j) ≤ b

end

/-- Like Profile.Block, arbitrary coefficients. -/
def RespectsBlockDecomposition {I X F : Type} [Zero F] (s : Finset Plane) (L : Layout Plane X)
    (t : I → X → F) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → t i x ≠ 0 → t j y ≠ 0 → i = j

/-- A finite collection of wire supplies. Accounted in bits:
each supplied term costs ≤ p, and for combining them charge
(collection log size × layout width). -/
def TensorSupplyBound {X F : Type} [Finite X] [Field F] (L : Layout Plane X) (x : X → F)
    (a : ℝ) : Prop :=
  ∃ (s : Finset Plane), s.Nonempty ∧ L.supp ⊆ s ∧
    ∃ (p : ℝ) (I : Type) (_ : Fintype I) (z : I → X → F) (W : I → Wires Plane),
      p + width s * bits I ≤ a ∧ x = ∑ i, z i ∧
      ∀ i, (W i).cost ≤ p ∧ (W i).layout.Res ((W i).tensor F) L (z i)

structure NonarchimedeanPrice (F : Type) [Field F] [UltrametricAbsoluteValue F] (t : ℝ) where
  tpos : 0 < t
  ρ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (x : X → F) : ℝ
  nonneg {X} [Finite X] [Nonempty X] (L : Layout Plane X) (x) : 0 ≤ ρ L x
  prod {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    (L : ∀ i, Layout Plane (X i)) (x) :
    ρ (Layout.pi L) (tpi x) = ∏ i, ρ (L i) (x i)
  batch {X Y} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    {LX : Layout Plane X} {LY : Layout Plane Y} {M : Matrix X Y F} {a : ℝ}
    (h : TensorSupplyBound (LX.prod LY) (vec M) a) (y) :
    ρ LX (M *ᵥ y) ≤ 2 ^ a * matrixMaxNorm M ^ t * ρ LY y
  sum {X} [Finite X] [Nonempty X] {s : Finset Plane} {L : Layout Plane X}
    {I : Type} [Fintype I] (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {u : ℝ} (hu : 0 < u) (hu' : width s ≤ u) (x : I → X → F) :
    ρ L (∑ i, x i) ^ u⁻¹ ≤ ∑ i, ρ L (x i) ^ u⁻¹
  direct {X} [Finite X] [Nonempty X] {s : Finset Plane} {L : Layout Plane X}
    {I : Type} [Fintype I] {x : I → X → F} (hx : RespectsBlockDecomposition s L x)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (hw : 0 < width s) :
    ρ L (∑ i, x i) ^ (width s)⁻¹ = ∑ i, ρ L (x i) ^ (width s)⁻¹

variable {t : ℝ} {F : Type} [Field F] [UltrametricAbsoluteValue F]

/-- Address a price coordinate. -/
structure PriceCoordinate (F : Type) where
  X : Type
  [fin : Finite X]
  [ne : Nonempty X]
  layout : Layout Plane X
  val : X → F

instance fieldbpd20p0 : OAI.projectionType (@PriceCoordinate.fin) := @PriceCoordinate.fin
instance fieldbpd20p1 : OAI.projectionType (@PriceCoordinate.ne) := @PriceCoordinate.ne

def NonarchimedeanPrice.eval (P : NonarchimedeanPrice F t) (c : PriceCoordinate F) : ℝ := P.ρ c.layout c.val

instance : TopologicalSpace (NonarchimedeanPrice F t) :=
  TopologicalSpace.induced NonarchimedeanPrice.eval inferInstance

/-- Log nat, default 0 -/
def NonarchimedeanPrice.log (P : NonarchimedeanPrice F t) {X : Type} [Finite X] [Nonempty X]
    (L : Layout Plane X) (x : X → F) := Real.log (P.ρ L x)

/-- Thermal upper bounds relative to a profile `v`, an embedding `σ`,
and a subfield `K`. Only the values of σ on K matter. -/
structure LocalProfileBound (P : NonarchimedeanPrice F t) (v : Profile) (σ : ℂ → F)
    (K : Subfield ℂ) : Prop where
  upper {X} [Fintype X] [Nonempty X] (L : Layout Plane X)
    {x : X → ℂ} (hx : ∀ i, x i ∈ K) :
    P.ρ L (σ ∘ x) ≤ v.ρ L x * vectorSupNorm (σ ∘ x) ^ t

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.PadicInstance
section

/-!
# The nonarchimedean absolute value on p-adic complex numbers

The norm of the completed algebraic closure of ℚₚ defines the absolute
value used in its local price estimates.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

variable (p : ℕ) [Fact p.Prime]

instance : UltrametricAbsoluteValue ℂ_[p] where
  ν := NormedField.toAbsoluteValue _
  ultrametric := IsUltrametricDist.isNonarchimedean_norm

instance : UltrametricAbsoluteValue.IsNorm ℂ_[p] where
  eq _ := rfl

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.ScalarExtension
section

/-!
# Extending p-adic local weights to the complex field

Equip ℂ with a nonarchimedean absolute value attaining every
positive real value. The chosen embedding of the p-adic complex
numbers preserves the norm and the extended thermal prices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

/-- Nonarchimedean absolute value on ℂ attaining all positive values -/
class HasFullValueGroup extends UltrametricAbsoluteValue ℂ where
  surj (t : ℝ) : ∃ z : ℂ, ν z = Real.exp t

open Tensor UltrametricAbsoluteValue

structure LocalPriceExtension (p : ℕ) [Fact p.Prime] [UltrametricAbsoluteValue ℂ] where
  ι : ℂ_[p] →+* ℂ
  norm (z) : ν (ι z) = ‖z‖
  up {t : ℝ} (P : NonarchimedeanPrice ℂ_[p] t) : NonarchimedeanPrice ℂ t
  eq {t} (P : NonarchimedeanPrice ℂ_[p] t)
    {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
    (x : X → ℂ_[p]) :
    (up P).ρ L (ι ∘ x) = P.ρ L x
  congr {t} (P Q : NonarchimedeanPrice ℂ_[p] t)
    {X : Type} [Finite X] [Nonempty X] (L M : Layout Plane X)
    (h : P.ρ L = Q.ρ M) :
    (up P).ρ L = (up Q).ρ M

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

def NonarchimedeanPriceExtension : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ _ : HasFullValueGroup, Nonempty (LocalPriceExtension p)

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.JointExistence
section

/-!
# Joint Archimedean and p-adic profile bounds

At a chosen prime p, the Archimedean and p-adic thermal prices satisfy
bounds from the same cold profile after restriction along the
specified embeddings of the algebraic numbers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.Places.Coupling OAI.NumberTheory.Transcendence.Schanuel.Places

abbrev AdmissiblePadicPrice {p : ℕ} [Fact p.Prime] (P : NonarchimedeanPrice ℂ_[p] 1) (v : Profile)
    (σ : ℂ ≃ₐ[ℚ] ℂ_[p]) :=
  LocalProfileBound P v σ alpha

structure PadicProfilePrices (p : ℕ) [Fact p.Prime] (v : Profile) : Prop extends TightConic v where
  prices (σ : ℂ ≃ₐ[ℚ] ℂ_[p]) : ∃ P, AdmissiblePadicPrice P v σ
  weak {X : Type} [Fintype X] [Nonempty X] {L L' : Layout Plane X}
    {r : ℝ} (h : Move 1 L L' r) {x : X → ℂ} (hx : x ≠ 0)
    (integral : ∀ i, IsIntegral ℤ (x i)) :
    ∃ (σ : ℂ ≃ₐ[ℚ] ℂ_[p]) (P : NonarchimedeanPrice ℂ_[p] 1) (τ : Arch), AdmissiblePadicPrice P v σ ∧
      due v L L' x r ≤ P.log L (σ ∘ x) + Real.log (eu (τ ∘ x))

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.Places.Coupling

def JointArchimedeanPadicPrices : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ v : Profile, Seed v ∧ PadicProfilePrices p v

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.FinitePlace
section

/-! # The finite place of the chosen nonarchimedean norm -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
open OAI.NumberTheory.Transcendence.Schanuel

/-- The finite place induced by the chosen nonarchimedean absolute value on `ℂ`. -/
def valuationPlace [HasFullValueGroup] : Places.FinitePlace where
  abv := UltrametricAbsoluteValue.ν
  nonarch := UltrametricAbsoluteValue.ultrametric
  nontriv := by
    obtain ⟨z,hz⟩ := HasFullValueGroup.surj 1
    exact ⟨z, hz.symm ▸ Real.one_lt_exp_iff.mpr zero_lt_one⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

end
end
