import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Transcendence_Arith_Local_Place
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Transcendence_Arith_Place_Residue
import Conjectures.EmberEdisonNumberTheory.OaiVojtaTruncatedCountingBasics.Geo_Point_Local
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geo_Proj_LineScheme

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}}

abbrev PlaceBound := Option Nat.Primes →₀ ℝ

structure IsCenter {ι : Type} (u : Ultrafilter ι) {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (x : ∀ i, X.pt (F i)) (v : ∀ i, Place (F i)) (c : X) : Prop where
  support : Tendsto (fun i => (x i).support) u (𝓝 c)
  upper {s : X.Raw} (hs : X.RegAt c s) :
    ∃ C : PlaceBound, ∀ᶠ i in u, (v i).abv ((x i).eval s) ≤ Real.exp (C (v i).base)
  unit_iff {s : X.Raw} (hs : X.RegAt c s) :
    IsUnit (s c) ↔
      ∃ C : PlaceBound, ∀ᶠ i in u, Real.exp (-(C (v i).base)) ≤ (v i).abv ((x i).eval s)

structure HeightMetric (L : X.Line) where
  price {F : Type} [Field F] [NumberField F] : X.pt F → Place F → ℝ
  frame {ι : Type} {u : Ultrafilter ι} {F : ι → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] {x : ∀ i, X.pt (F i)} {v : ∀ i, Place (F i)}
    {c : X} (h : IsCenter u x v c) {s : X.Raw} (hs : L.RegAt c s) (hs' : IsUnit (s c)) :
    ∃ C : PlaceBound, ∀ᶠ i in u,
      |price (x i) (v i) - Real.log ((v i).abv ((x i).eval s))| ≤ C (v i).base

def HeightMetric.height {L : X.Line} (m : HeightMetric L)
    {F : Type} [Field F] [NumberField F] (x : X.pt F) : ℝ :=
  ∑ᶠ v : Place F, v.weight * m.price x v

def IsWeil (L : X.Line) (h : X → ℝ) : Prop :=
  ∃ (m : HeightMetric L) (C : ℝ), ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
    |h x.support - m.height x| ≤ C

end OAI.NumberTheory.Vojta.Geometry
