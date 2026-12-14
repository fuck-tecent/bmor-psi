import Conjectures.Tfc.Tf082SmoothTests.Estimates

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal

-- Retain both unused let-bindings (c, vol) from the original statement verbatim.
set_option maxHeartbeats 800000 in
theorem Conjectures.Tfc.Tf082SmoothTests : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ground;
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

    let density := fun (p : ℝ) (u : X → ℝ) (y : X) (x : X) =>
      let f := fun z : X => |u (y+z)|^p;
      let g := fun z : X => f z/Real.sqrt (area f);
      let L := Real.exp (-2*Ent g/3); L^((3:ℝ)/2)*g (L • x);
    let interact := fun (α : ℝ) (f : X → ℝ) =>
      let c := Real.Gamma ((3-α)/2)/(Real.pi^((3:ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2));
      ∫ x : X, (∫ y : X, (if x=y then 0 else c*‖x-y‖^(α-3))*f y)*f x;
    let ea := fun (e t : ℝ) => t/(1+t)+2*e/(3*(1+t))+t*e^2/(3*(1+t));
    let eb := fun (e t : ℝ) => 1/(1+t)-2*e/(3*(1+t))+e^2/(3*(1+t));
    let quotient := fun (e t : ℝ) (f : X → ℝ) =>
      interact (e^2) f / ((∫ x : X, |f x|^(2-e))^(ea e t)*(∫ x : X, |f x|^(2+t*e))^(eb e t));
    let tuple := fun (e t : ℝ) (u : X → ℝ) => let p := 2/(2-e); target 3 (e^2) p (p*(2+t*e)) u;
    (∀ t : ℝ, 0 < t → (∃ f, G t f) ∧
      (∀ f, A f → (∀ g, A g → F t g ≤ F t f) → ∀ b : ℝ, 0 < b → ¬(∀ᵐ x ∂MeasureTheory.volume, b < ‖x‖ → f x=0)) ∧
      (∀ f, G t f → (∀ b : ℝ, 0 < b → ∃ d : ℝ, 0 < d ∧ ∀ᵐ x ∂MeasureTheory.volume, ‖x‖ ≤ b → d ≤ f x) ∧
        ∀ h : X → ℝ, (∀ k : ℕ, ContDiff ℝ k h) → HasCompactSupport h →
          (J (fun x => f x+h x)-J (fun x => f x-h x))/4 =
          ∫ x : X, f x*h x*(S t-(2/3)*Real.log (f x)+t/2*((Real.log (f x))^2+Real.log (f x))))) ∧
    ∀ (a b t : ℝ) (e s : ℕ → ℝ) (u : ℕ → X → ℝ) (y : ℕ → X),
      0 < a → a ≤ b → tend e 0 → tend s t →
      (∀ j, 0 < e j ∧ e j < 1 ∧ a ≤ s j ∧ s j ≤ b ∧ tuple (e j) (s j) (u j) ∧ centered (fun x => u j (y j+x))) →
      let f := fun j => density (2/(2-e j)) (u j) (y j);
      tend (fun j => Real.log (quotient (e j) (s j) (f j))/(e j)^2) (S t) ∧
      (∀ sub : ℕ → ℕ, StrictMono sub → ∃ (k : ℕ → ℕ) (g : X → ℝ), StrictMono k ∧ G t g ∧
        strong 2 (fun j => f (sub (k j))) g ∧ (∀ᵐ x ∂MeasureTheory.volume, tend (fun j => f (sub (k j)) x) (g x)))) := by
  intro target X σ ψ κ W H area Ent M J A F S centered G R B K Q c vol tend strong
    density interact ea eb quotient tuple
  constructor
  · exact TF082.variational_branch
  · intro a b t e s u y ha _ he hs hd
    have hd' : TF082Q.data a b e s u y := hd
    exact TF082.Seq.finish (t := t) ha he hs hd' (TF082.Seq.upper_sub (t := t) ha he hs hd')
