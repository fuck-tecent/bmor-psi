import Mathlib
import Conjectures.Tfc.Tf096.Core

theorem Conjectures.Tfc.Tf096 : (by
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
    let μ := MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal (W x));
    let conclusions := fun (s : ℕ → ℝ) (f : ℕ → X → ℝ) (h : X → ℝ) =>
      let level := fun j => {x : X | 1/2 < f j x};
      let ind := fun (j : ℕ) (x : X) => if x ∈ level j then (1:ℝ) else 0;
      let shell := fun (j : ℕ) (x : X) => s j*(ind j x-B x);
      let raw := fun (j : ℕ) (x : X) => s j*(f j x-B x);
      tend (fun j => (s j)^2*(vol (level j)-1)) (2*area h) ∧
      strong 2 (fun j x => s j*(f j x-ind j x)) h ∧ tend (fun j => area (shell j)) (2*area h) ∧
      (∀ g : X → ℝ, MeasureTheory.MemLp g 2 MeasureTheory.volume → tend (fun j => ∫ x : X, shell j x*g x) 0 ∧
        tend (fun j => ∫ x : X, raw j x*g x) (∫ x : X, h x*g x)) ∧
      tend (fun j => area (fun x => raw j x-h x)) (2*area h);
    (∀ (s : ℕ → ℝ) (f : ℕ → X → ℝ) (h : X → ℝ), Filter.Tendsto s Filter.atTop Filter.atTop →
      (∀ j, 0 < s j ∧ A (f j) ∧ centered (f j)) → MeasureTheory.MemLp h 2 MeasureTheory.volume →
      (∀ᵐ x ∂MeasureTheory.volume, R ≤ ‖x‖ → h x=0) → (∫ x : X, B x*h x)=0 →
      (∃ C : ℝ, ∀ᶠ j in Filter.atTop, (MeasureTheory.eLpNorm (fun x => f j x-B x) 2 μ).toReal ≤ C/s j ∧
        M (f j) ≤ C/(s j)^2 ∧ |vol {x : X | 1/2 < f j x}-1| ≤ C/(s j)^2) →
      strong 2 (fun j x => s j*f j x*Real.log (f j x)) h → conclusions s f h) ∧
    0 < c ∧ ∀ (s : ℕ → ℝ) (f : ℕ → X → ℝ), Filter.Tendsto s Filter.atTop Filter.atTop →
      (∀ j, 0 < s j ∧ G (s j) (f j)) → conclusions s f (fun x => 2*Q x)) := by
  exact ⟨Tf096.tf096_general, Tf093.c_pos, Tf096.tf096_maximizers⟩
