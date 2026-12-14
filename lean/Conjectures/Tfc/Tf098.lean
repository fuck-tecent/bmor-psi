import Mathlib
import Conjectures.Tfc.Tf098.Core

theorem Conjectures.Tfc.Tf098 : (by
    classical
    exact
    let X := EuclideanSpace ℝ (Fin 3);
    let σ := 4*Real.pi;
    let ψ := fun x : ℝ => deriv Real.Gamma x / Real.Gamma x;
    let κ := -(ψ (3/2)+ψ 1)/2-Real.log 2;
    let W := fun x : X => 1+Real.log (2+‖x‖);
    let H := fun (f : X → ℝ) => ∫⁻ z : X, if 0<‖z‖ ∧ ‖z‖<1 then
      ENNReal.ofReal (‖z‖^(-(3:ℝ))*(∫ x : X, (f (x+z)-f x)^2)) else 0;
    let area := fun (f : X → ℝ) => ∫ x : X, (f x)^2;
    let Ent := fun (f : X → ℝ) => ∫ x : X, (f x)^2*Real.log (f x);
    let M := fun (f : X → ℝ) => ∫ x : X, (f x*Real.log (f x))^2;
    let J := fun (f : X → ℝ) => κ*area f-(H f).toReal/(2*σ) +
      (∫ z : X, if 1 < ‖z‖ then ‖z‖^(-(3:ℝ))*(∫ x : X, f x*f (x+z)) else 0)/σ;
    let A := fun (f : X → ℝ) => AEMeasurable f MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ f x) ∧
      H f≠⊤ ∧ MeasureTheory.Integrable (fun x => W x*(f x)^2) MeasureTheory.volume ∧ area f=1 ∧ Ent f=0 ∧
      MeasureTheory.Integrable (fun x => (f x*Real.log (f x))^2) MeasureTheory.volume;
    let F := fun (s : ℝ) (f : X → ℝ) => J f-s*M f/2;
    let S := fun (s : ℝ) => sSup {a : ℝ | ∃ f, A f ∧ a=F s f};
    let centered := fun (u : X → ℝ) => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x=f ‖x‖);
    let G := fun (s : ℝ) (f : X → ℝ) => A f ∧ centered f ∧ (∀ g, A g → F s g ≤ F s f);
    let R := ((MeasureTheory.volume (Metric.ball (0 : X) 1)).toReal)^(-(1:ℝ)/3);
    let B := fun x : X => if ‖x‖<R then (1:ℝ) else 0;
    let K := fun x : X => κ+Real.log (R^2-‖x‖^2)/2;
    let Q := fun x : X => B x*(K x-J B);
    let c := area Q;
    let vol := fun (E : Set X) => (MeasureTheory.volume E).toReal;
    let tend := fun (v : ℕ → ℝ) (a : ℝ) => Filter.Tendsto v Filter.atTop (nhds a);
    let strong := fun (s : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
      Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x-b x) (ENNReal.ofReal s) MeasureTheory.volume) Filter.atTop (nhds 0);
    let a := Real.exp (-3/4); let b := Real.exp (-1/2);
    let level := fun (f : X → ℝ) => {x | 1/2 < f x};
    let band := fun (f : X → ℝ) => {x | a ≤ f x ∧ f x ≤ b};
    let radius := fun (E : Set X) => (vol E/(MeasureTheory.volume (Metric.ball (0 : X) 1)).toReal)^((1:ℝ)/3);
    let width := fun (f : X → ℝ) => radius {x | a ≤ f x} - radius {x | b < f x};
    ∃ C s₀ : ℝ, 0 < C ∧ 0 < s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∀ f g, G s f → G s g →
      width f ≤ C*Real.exp (-s/8) ∧ vol (band f) ≤ C*Real.exp (-s/8) ∧
      vol ((level f \ level g) ∪ (level g \ level f)) ≤ C*area (fun x => f x-g x)+C*Real.exp (-s/8)) := by
  exact Tf098.main_result
