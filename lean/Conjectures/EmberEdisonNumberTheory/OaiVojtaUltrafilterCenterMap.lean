import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Transcendence_Arith_Local_Place
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Transcendence_Arith_Place_Residue
import Conjectures.EmberEdisonNumberTheory.OaiVojtaTruncatedCountingBasics.Geo_Point_Local
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geo_Proj_LineScheme
import Conjectures.EmberEdisonNumberTheory.OaiVojtaUltrafilterCenterMap.Height_WeilProperties

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Geometry/Height/WeilProperties.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaUltrafilterCenterMap : (∀ {X Y : AlgebraicGeometry.Scheme.{0}} (f : Quiver.Hom X Y)
  {ι : Type} (u : Ultrafilter ι) (F : ι → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (x : ∀ i, X.pt (F i)) (v : ∀ i, OAI.NumberTheory.Transcendence.Arith.Place (F i)) (c : X),
  let Center (Z : AlgebraicGeometry.Scheme.{0}) (y : ∀ i, Z.pt (F i)) (d : Z) : Prop :=
    Filter.Tendsto (fun i => (y i).support) (u : Filter ι) (nhds d) ∧
    (∀ {s : Z.Raw}, Z.RegAt d s →
      ∃ C : Option Nat.Primes →₀ ℝ, ∀ᶠ i in (u : Filter ι),
        (v i).abv ((y i).eval s) ≤ Real.exp (C (v i).base)) ∧
    (∀ {s : Z.Raw}, Z.RegAt d s →
      (IsUnit (s d) ↔ ∃ C : Option Nat.Primes →₀ ℝ, ∀ᶠ i in (u : Filter ι),
        Real.exp (-(C (v i).base)) ≤ (v i).abv ((y i).eval s)))
  Center X x c → Center Y (fun i => f.pt (x i)) (f c)) := by
  intro X Y f ι u F _ _ x v c Center hc
  have hx : OAI.NumberTheory.Vojta.Geometry.IsCenter u x v c :=
    ⟨hc.1, hc.2.1, hc.2.2⟩
  have hy := OAI.NumberTheory.Vojta.Geometry.IsCenter.map hx f
  exact ⟨hy.support, hy.upper, hy.unit_iff⟩
