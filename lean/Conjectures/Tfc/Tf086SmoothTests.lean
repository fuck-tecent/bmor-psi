import Conjectures.Tfc.Tf086Part02SmoothTests
import Conjectures.Tfc.Tf086SmoothTests.Calibration
import Conjectures.Tfc.Tf086SmoothTests.Gap
import Conjectures.Tfc.Tf086SmoothTests.Potential
import Conjectures.Tfc.Tf086SmoothTests.Rep
/-
SPDX-License-Identifier: Apache-2.0
TF086 contribution by mili-ux. This revision uses a local copy of the
seven public helper modules by kamyururi (KamyuRuri), with adjusted
module paths and a separate namespace. See the Upstream sources.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/

/- The weak testing result is supplied by Tf086Part02SmoothTests.
The spectral and trial profile results come from the public development
by KamyuRuri, through the Newton and Bubble modules of Part03.
We prove the physical energy identity by a positive radial remainder,
a cylindrical integral and calibration on the trial profile. -/
open MeasureTheory Filter
open Tf086LocalProof Tf086LocalProof.TF086compact Tf086LocalProof.DotSpherical
open Tf086Main

theorem Conjectures.Tfc.Tf086SmoothTests : (by
    classical
    exact
    let X := EuclideanSpace ℝ (Fin 3);
    let σ := 4*Real.pi;
    let κ := deriv (fun a : ℝ => Real.Gamma ((3-a)/2) /
      ((2:ℝ)^a * Real.Gamma (3/2) * Real.Gamma (1+a/2))) 0;
    let near := fun (f g : X → ℝ) (z : X × X) =>
      if ‖z.1-z.2‖ < 1 then
        ((f z.1 - f z.2)*(g z.1 - g z.2))/‖z.1-z.2‖^3 else 0;
    let far := fun (f g : X → ℝ) (z : X × X) =>
      if 1 ≤ ‖z.1-z.2‖ then f z.1*g z.2/‖z.1-z.2‖^3 else 0;
    let μ := (MeasureTheory.volume : MeasureTheory.Measure X).prod MeasureTheory.volume;
    let space := fun f : X → ℝ => MeasureTheory.MemLp f 2 MeasureTheory.volume ∧ MeasureTheory.Integrable (near f f) μ ∧
      MeasureTheory.Integrable (fun x => (f x)^2*(1+Real.log (2+‖x‖))) MeasureTheory.volume;
    let J := fun f g : X → ℝ => κ * (∫ x : X, f x*g x) -
      (∫ z, near f g z ∂μ)/(2*σ)+(∫ z, far f g z ∂μ)/σ;
    let B := fun f : X → ℝ => ∫ x : X, (f x)^2;
    let E := fun f : X → ℝ => ∫ x : X, (f x)^2*Real.log (f x);
    let M := fun f : X → ℝ => ∫ x : X, (f x)^2*(Real.log (f x))^2;
    let adm := fun f : X → ℝ => space f ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ f x) ∧
      B f = 1 ∧ E f = 0 ∧ MeasureTheory.Integrable (fun x => (f x)^2*(Real.log (f x))^2) MeasureTheory.volume;
    let radial := fun f : X → ℝ => ∃ g : ℝ → ℝ, ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x‖;
    ∃ β : ℝ, 0 < β ∧ ∀ τ : ℝ, 0 < τ → τ < β →
      let F := fun f : X → ℝ => J f f - τ*M f/2;
      ∀ f : X → ℝ, adm f → (∀ j, adm j → F j ≤ F f) →
        (∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x‖) →
      let q := fun x => F f - (2/3)*(Real.log (f x)+1) +
        (τ/2)*((Real.log (f x))^2 + 3*Real.log (f x)+1);
      ∀ h : X → ℝ, space h → radial h →
        (∀ φ : X → ℝ, radial φ → (∀ k : ℕ, ContDiff ℝ k φ) → HasCompactSupport φ →
          (0 : X) ∉ tsupport φ → J h φ = ∫ x : X, q x*h x*φ x) →
        (∫ x : X, f x*h x) = 0 → (∫ x : X, f x*(2*Real.log (f x)+1)*h x) = 0 →
        h =ᵐ[MeasureTheory.volume] (fun _ => 0)) := by
  intro X σ κ near far μ space J B E M adm radial
  obtain ⟨b,hb,hweak⟩ := Conjectures.Tfc.Tf086Part02SmoothTests
  obtain ⟨c,hc,hgap⟩ := no_counter
  refine ⟨min b c,lt_min hb hc,?_⟩
  intro τ ht htt F f hf hmax hfr q h hh hrad hw h0 h1
  by_contra hn
  obtain ⟨hq,hself⟩ := hweak τ ht (lt_of_lt_of_le htt (min_le_left _ _)) f hf hmax hfr h hh hrad hw
  obtain ⟨fr,hdec,hfp⟩ := hfr
  obtain ⟨hr,hm,hrep⟩ := measurable_rep h hh.1.aestronglyMeasurable.aemeasurable hrad
  obtain ⟨hmem,hzero,ha,hb'⟩ := transport h hr fr hh hm hrep
  obtain ⟨he,hcal⟩ := calibration h hr hh hm hrep
  obtain ⟨hV,hvi,hpot⟩ := potential (physicalValue τ f) τ f h fr hr hh hfp hdec hrep hm hq
  have hs : TF086transfer.J physicalKappa h =
      (∫ x, charge (physicalValue τ f) τ (f x) * h x ^ 2) := hself
  have ha' : (∫ t, ampl fr t * ampl hr t) = 0 := by
    rw [ha,← h0]
    apply integral_congr_ae
    filter_upwards [hfp] with x hx
    rw [hx]
  have hb'' : (∫ t, ampl fr t * (2 * logs fr t + 1) * ampl hr t) = 0 := by
    rw [hb',← h1]
    apply integral_congr_ae
    filter_upwards [hfp] with x hx
    rw [hx]
  have hsum : (∫ z, TF086compact.E (ampl hr) z ∂ν) +
      (∫ t, pot mellinConst (physicalValue τ f) τ (logs fr) t * ampl hr t ^ 2) = 0 := by
    rw [hpot]
    linarith only [hcal,hs]
  obtain ⟨k,hk⟩ := normalized_null hmem he hV hvi hsum ha' hb'' (fun hz => hn (hzero hz))
  apply hgap τ ht (lt_of_lt_of_le htt (min_le_right _ _))
  exact ⟨f,fr,k,hf,hmax,hfp,hdec.mono Set.Ioi_subset_Ici_self,hk⟩
