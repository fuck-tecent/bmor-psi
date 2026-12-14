import Conjectures.Tfc.Tf084.EndpointTests
import Conjectures.Tfc.Tf084.FixedTrialExpansion
import Conjectures.Tfc.Tf084.UniformVariance
import Conjectures.Tfc.Tf084.CompactCapture

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal

private theorem tf084_conjunct4 :
    ∀ (a b : ℝ) (e s : ℕ → ℝ) (u : ℕ → TF084.X → ℝ) (y : ℕ → TF084.X), 0 < a → a ≤ b →
      TF084.tend e 0 →
      (∀ j, 0 < e j ∧ e j < 1 ∧ a ≤ s j ∧ s j ≤ b ∧ TF084.tuple (e j) (s j) (u j) ∧
        TF084.centered (fun x => u j (y j + x))) →
      ∃ (k : ℕ → ℕ) (g : TF084.X → ℝ), StrictMono k ∧
        TF084.strong 2 (fun j => TF084.density (2 / (2 - e (k j))) (u (k j)) (y (k j))) g := by
  intro a b e s u y ha hab he hdata
  obtain ⟨C, e₀, _, he₀, _, hbound⟩ := TF084.conjunct3 a b ha hab
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (he.eventually (gt_mem_nhds he₀))
  let seq : ℕ → TF084.X → ℝ := fun n =>
    TF084.density (2 / (2 - e (n + N₀))) (u (n + N₀)) (y (n + N₀))
  have hbasic (n : ℕ) :=
    TF084.density_basic (hdata (n + N₀)).1 (hdata (n + N₀)).2.1
      (lt_of_lt_of_le ha (hdata (n + N₀)).2.2.1)
      (hdata (n + N₀)).2.2.2.2.1 (hdata (n + N₀)).2.2.2.2.2
  have hM (n : ℕ) : TF084.M (seq n) ≤ C :=
    (hbound (e (n + N₀)) (s (n + N₀)) (hdata (n + N₀)).1
      (hN₀ (n + N₀) (Nat.le_add_left N₀ n))
      (hdata (n + N₀)).2.2.1 (hdata (n + N₀)).2.2.2.1
      (u (n + N₀)) (y (n + N₀))
      (hdata (n + N₀)).2.2.2.2.1 (hdata (n + N₀)).2.2.2.2.2).2.2.2.1
  obtain ⟨k₀, g, hk₀, hstr⟩ := TF084.strong_l2_extract
    (fun n => (hbasic n).1)
    (fun n => (hbasic n).2.1)
    (fun n => (hbasic n).2.2.1)
    (fun n => (hbasic n).2.2.2.2.1)
    hM
    (fun n => (hbasic n).2.2.2.2.2)
  exact ⟨fun j => k₀ j + N₀, g, fun i j hij => Nat.add_lt_add_right (hk₀ hij) N₀, hstr⟩

theorem Conjectures.Tfc.Tf084 : (by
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
    let Y := EuclideanSpace ℝ (Fin 4);
    let ω := 4*(MeasureTheory.volume (Metric.ball (0 : Y) 1)).toReal;
    let b₀ := fun x : X => ω^(-(1:ℝ)/2)*(2/(1+‖x‖^2))^((3:ℝ)/2);
    let d := Real.exp (-2*Ent b₀/3);
    let bEnt := fun x : X => d^((3:ℝ)/2)*b₀ (d • x);
    let CH := fun α : ℝ => Real.Gamma ((3-α)/2)/((2:ℝ)^α*Real.pi^(α/2)*Real.Gamma ((3+α)/2)) *
      (Real.Gamma 3/Real.Gamma (3/2))^(α/3);
    let ft := fun (f : X → ℝ) (ξ : X) => let g := fun x : X => ((f x : ℝ) : ℂ);
      if h : MeasureTheory.MemLp g 2 MeasureTheory.volume then ((2*Real.pi)^(-(3:ℝ)/2) : ℝ) •
        ((MeasureTheory.Lp.fourierTransformₗᵢ X ℂ (h.toLp g)) ((2*Real.pi)⁻¹ • ξ)) else 0;
    (∀ t : ℝ, 0 < t → A B ∧ A bEnt ∧ F t B < S t ∧ F t bEnt < S t) ∧
    (∀ (t : ℝ) (f : X → ℝ), 0 < t → A f →
      (∃ δ : ℝ, 0 < δ ∧ δ < 3 ∧ MeasureTheory.Integrable (fun x => |f x|^(2-δ)+|f x|^(2+δ)) MeasureTheory.volume ∧
        MeasureTheory.Integrable (fun ξ => (if ‖ξ‖<1 then ‖ξ‖^(-δ) else 1)*(1+(Real.log ‖ξ‖)^2)*‖ft f ξ‖^2) MeasureTheory.volume) →
      ∃ C e₀ : ℝ, 0 < C ∧ 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < e₀ →
        |Real.log (quotient e t f)/e^2-F t f| ≤ C*e) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → ∃ C e₀ : ℝ, 0 < C ∧ 0 < e₀ ∧ e₀ ≤ 1 ∧
      ∀ e t : ℝ, 0 < e → e < e₀ → a ≤ t → t ≤ b →
      ∀ (u : X → ℝ) (y : X), tuple e t u → centered (fun x => u (y+x)) →
      let f := density (2/(2-e)) u y; let Δ := Real.log (CH (e^2))-Real.log (interact (e^2) B);
      let cτ := (1+t)*t^(2/(1+t))/2;
      let φ := fun s : ℝ => Real.log (∫ x : X, (f x)^2*Real.exp (s*Real.log (f x)));
      area f=1 ∧ Ent f=0 ∧ eb e t*(t*φ (-e)+φ (t*e)) ≤ Δ ∧ M f ≤ C ∧
      M f ≤ Real.exp (C*e^2)*Δ/(e^2*eb e t*cτ)) ∧
    (∀ (a b : ℝ) (e s : ℕ → ℝ) (u : ℕ → X → ℝ) (y : ℕ → X), 0 < a → a ≤ b →
      tend e 0 → (∀ j, 0 < e j ∧ e j < 1 ∧ a ≤ s j ∧ s j ≤ b ∧ tuple (e j) (s j) (u j) ∧ centered (fun x => u j (y j+x))) →
      ∃ (k : ℕ → ℕ) (g : X → ℝ), StrictMono k ∧
        strong 2 (fun j => density (2/(2-e (k j))) (u (k j)) (y (k j))) g)) := by
  exact ⟨TF084.conjunct1, TF084.conjunct2, TF084.conjunct3, tf084_conjunct4⟩
