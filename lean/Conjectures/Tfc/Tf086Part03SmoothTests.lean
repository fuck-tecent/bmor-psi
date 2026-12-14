import Conjectures.Tfc.Tf086Part03SmoothTests.Newton

namespace Tf086Part03Proof

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
namespace DotSpherical
open TF082
open TF086transfer (μ near far Espace)

/-- Transfer the sharp Newton row bound from Borel representatives to the
a.e. class of physical trials. -/
theorem newton_unit_gap {f : X → ℝ}
    (hf : MemLp f 2 volume) (hn : ∀ᵐ x ∂volume, 0 ≤ f x)
    (hA : (∫ x, (f x)^2) = 1) :
    (∫ z : X×X, ScoutNewtonPure.T z.1 z.2*f z.1*f z.2 ∂((volume : Measure X).prod volume))
      ≤ 2/3-(Real.pi/16)*(∫ x, (f x-unitBubble x)^2) := by
  let g := fun x => max (hf.aemeasurable.mk f x) 0
  have hg : Measurable g := hf.aemeasurable.measurable_mk.sup measurable_const
  have hg0 (x : X) : 0 ≤ g x := le_max_right _ _
  have he : f =ᵐ[volume] g := by
    filter_upwards [hf.aemeasurable.ae_eq_mk,hn] with x hx hx'
    unfold g
    rw [← hx,max_eq_left hx']
  have hA' : (∫ x, g x^2) = 1 := by
    refine Eq.trans (integral_congr_ae ?_) hA
    filter_upwards [he] with x hx using by rw [hx]
  have he' : (∫ x, (f x-unitBubble x)^2) = ∫ x, (g x-unitBubble x)^2 := by
    apply integral_congr_ae
    filter_upwards [he] with x hx using by rw [hx]
  have hpair : (∫ z : X × X, ScoutNewtonPure.T z.1 z.2*f z.1*f z.2 ∂μ) =
      ∫ z : X × X, ScoutNewtonPure.T z.1 z.2*g z.1*g z.2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae he] with z hx hy using by rw [hx,hy]
  rw [he',hpair]
  exact (newton_unit_gap_measurable (hf.ae_eq he) hg hg0 hA').2

theorem newton_gap_verified : NewtonGap := by
  intro f R hf hR
  have hp := ScoutNewtonPure.dilation_mem hR hf.mem
  have hn := ScoutNewtonPure.dilation_nonneg hR hf.2.1
  have hA := (ScoutNewtonPure.dilation_norm_sq hR f).trans hf.2.2.2.2.1
  have h := newton_unit_gap hp hn hA
  rw [ScoutNewtonPure.trace_scale hR]
  exact le_sub_comm.mp h
end DotSpherical
end
end

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
open DotSpherical TF082
open TF086transfer (μ near far Espace)

theorem main : (by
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
    let _radial := fun f : X → ℝ => ∃ g : ℝ → ℝ, ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x‖;
    ∃ β : ℝ, 0 < β ∧ ∀ τ : ℝ, 0 < τ → τ < β →
      let F := fun f : X → ℝ => J f f - τ*M f/2;
      ∀ f : X → ℝ, adm f → (∀ j, adm j → F j ≤ F f) →
        (∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x‖) →
      let _q := fun x => F f - (2/3)*(Real.log (f x)+1) +
        (τ/2)*((Real.log (f x))^2 + 3*Real.log (f x)+1);

      ∀ fr : ℝ → ℝ, (∀ᵐ x ∂MeasureTheory.volume, f x = fr ‖x‖) →
        (AntitoneOn fr (Set.Ioi 0)) →
        let nu := (3/2 : ℝ);
        let cM := 2*Real.log 2+2*(deriv Real.Gamma (3/4))/Real.Gamma (3/4);
        let af := fun t : ℝ => Real.sqrt σ * Real.exp (nu*t) * fr (Real.exp t);
        let lf := fun t : ℝ => Real.log (fr (Real.exp t));
        let pot := fun t : ℝ => cM-2*t + 2*(F f-(2/3)*(lf t+1)+(τ/2)*((lf t)^2+3*lf t+1));
        let kin := fun (a b : ℝ → ℝ) (z : ℝ × ℝ) =>
          let s := |z.1-z.2|;
          Real.exp (-nu*s)/(1-Real.exp (-2*s))*(a z.1-a z.2)*(b z.1-b z.2);
        let ν := (MeasureTheory.volume : MeasureTheory.Measure ℝ).prod MeasureTheory.volume;
        ∀ h : ℝ → ℝ, MeasureTheory.MemLp h 2 MeasureTheory.volume → MeasureTheory.Integrable (kin h h) ν →
          (∀ φ : ℝ → ℝ, (∀ k : ℕ, ContDiff ℝ k φ) → HasCompactSupport φ →
            (∫ z, kin h φ z ∂ν)+(∫ t : ℝ, pot t*h t*φ t)=0) →
          MeasureTheory.Integrable (fun t => |pot t| * (h t)^2) MeasureTheory.volume ∧
          ((∫ z, kin h h z ∂ν)+(∫ t : ℝ, pot t*(h t)^2)=0) ∧
          ((∫ t : ℝ, af t*h t)=0 → (∫ t : ℝ, af t*(2*lf t+1)*h t)=0 →
            h =ᵐ[MeasureTheory.volume] (fun _ => 0))) := by
  intro X σ κ near far μ space J B E M adm radial
  obtain ⟨β,hβ,hsmall⟩ := no_small_counter_of_gap newton_gap_verified
  refine ⟨β,hβ,?_⟩
  intro τ ht ht' F f hf hmax _ q fr hr hm nu cM af lf pot kin ν h hh hi hw
  have hk (φ : ℝ → ℝ) : TF086c.near h φ = kin h φ := by
    funext z
    rw [TF086c.near_eq]
    rfl
  have hh' : TF086c.Espace h := ⟨hh, by rw [hk]; exact hi⟩
  obtain ⟨hq,s,C,_,hs',hd,hsign⟩ :=
    TF086c.sign_pot (A := F f) (c := cM) ht hf.1.1 hf.2.1 hf.2.2.1 hr hm
  have hw' : TF086c.weak pot h := by
    intro φ tφ
    rw [hk]
    exact hw φ tφ.1 tφ.2
  obtain ⟨hv,he⟩ := TF086c.self_test hh' hq.aestronglyMeasurable hw' hs' hd hsign
  rw [hk] at he
  refine ⟨hv,he,?_⟩
  intro h0 h1
  by_contra hne
  obtain ⟨k,hk'⟩ := normalized_null (h := h) (a := af) (ℓ := lf) (V := pot)
    hh hi hq hv he h0 h1 hne
  exact hsmall τ ht ht' ⟨f,fr,k,hf,hmax,hr,hm,hk'⟩

end Tf086Part03Proof

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal

theorem Conjectures.Tfc.Tf086Part03SmoothTests : (by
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

      ∀ fr : ℝ → ℝ, (∀ᵐ x ∂MeasureTheory.volume, f x = fr ‖x‖) →
        (AntitoneOn fr (Set.Ioi 0)) →
        let nu := (3/2 : ℝ);
        let cM := 2*Real.log 2+2*(deriv Real.Gamma (3/4))/Real.Gamma (3/4);
        let af := fun t : ℝ => Real.sqrt σ * Real.exp (nu*t) * fr (Real.exp t);
        let lf := fun t : ℝ => Real.log (fr (Real.exp t));
        let pot := fun t : ℝ => cM-2*t + 2*(F f-(2/3)*(lf t+1)+(τ/2)*((lf t)^2+3*lf t+1));
        let kin := fun (a b : ℝ → ℝ) (z : ℝ × ℝ) =>
          let s := |z.1-z.2|;
          Real.exp (-nu*s)/(1-Real.exp (-2*s))*(a z.1-a z.2)*(b z.1-b z.2);
        let ν := (MeasureTheory.volume : MeasureTheory.Measure ℝ).prod MeasureTheory.volume;
        ∀ h : ℝ → ℝ, MeasureTheory.MemLp h 2 MeasureTheory.volume → MeasureTheory.Integrable (kin h h) ν →
          (∀ φ : ℝ → ℝ, (∀ k : ℕ, ContDiff ℝ k φ) → HasCompactSupport φ →
            (∫ z, kin h φ z ∂ν)+(∫ t : ℝ, pot t*h t*φ t)=0) →
          MeasureTheory.Integrable (fun t => |pot t| * (h t)^2) MeasureTheory.volume ∧
          ((∫ z, kin h h z ∂ν)+(∫ t : ℝ, pot t*(h t)^2)=0) ∧
          ((∫ t : ℝ, af t*h t)=0 → (∫ t : ℝ, af t*(2*lf t+1)*h t)=0 →
            h =ᵐ[MeasureTheory.volume] (fun _ => 0))) := by
  exact Tf086Part03Proof.main
