import Conjectures.Tfc.Tf044.Finish

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

theorem Conjectures.Tfc.Tf044 : (by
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
    ∀ N : ℕ, 1 ≤ N → let X := EuclideanSpace ℝ (Fin N);
    let σ := (N : ℝ)*(MeasureTheory.volume (Metric.ball (0 : X) 1)).toReal;
    let ψ := fun x : ℝ => deriv Real.Gamma x / Real.Gamma x;
    let κ := -(ψ ((N : ℝ)/2)+ψ 1)/2-Real.log 2;
    let M := fun (m : ℝ) (f : X → ℝ) => AEMeasurable f MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ f x) ∧
      (∫ x : X, |f x|^m)=1 ∧ (∫ x : X, |f x|^2)=1;
    let H := fun (f : X → ℝ) => ∫⁻ z : X, if 0<‖z‖ ∧ ‖z‖<1 then
      ENNReal.ofReal (‖z‖^(-(N : ℝ))*(∫ x : X, |f (x-z)-f x|^2)) else 0;
    let J := fun (f : X → ℝ) => κ*(∫ x : X, |f x|^2) - (H f).toReal/(2*σ) +
      (∫ z : X, if 1 < ‖z‖ then ‖z‖^(-(N : ℝ))*(∫ x : X, f x*f (x-z)) else 0)/σ;
    let centered := fun (u : X → ℝ) => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x=f ‖x‖);
    let maxer := fun (m : ℝ) (f : X → ℝ) => M m f ∧ centered f ∧ H f ≠ ⊤ ∧
      (∀ g, M m g → H g ≠ ⊤ → J g ≤ J f);
    let tend := fun (v : ℕ → ℝ) (a : ℝ) => Filter.Tendsto v Filter.atTop (nhds a);
    let strong := fun (s : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
      Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x-b x) (ENNReal.ofReal s) MeasureTheory.volume) Filter.atTop (nhds 0);
    let select := fun (m : ℝ) (f : X → ℝ) =>
      let p := 2/m;
      let bound := min (N : ℝ) ((N : ℝ)*(p-1));
      (∀ α : ℝ, 0 < α → α < bound → (∃ u, target N α p (2*p) u) ∧
        (∀ u, target N α p (2*p) u → ∃ z : X, centered (fun x => u (z+x)))) ∧
      ∀ (α : ℕ → ℝ) (u : ℕ → X → ℝ) (y : ℕ → X), tend α 0 →
      (∀ j, 0 < α j ∧ α j < bound ∧ target N (α j) p (2*p) (u j) ∧ centered (fun x => u j (y j+x))) →
      let A := fun j => ∫ x : X, |u j x|^2;
      let B := fun j => ∫ x : X, |u j x|^(2*p);
      let c := fun j => (A j / B j)^(1/(2-m));
      let d := fun j => (1/((c j)^2*B j))^(1/(N : ℝ));
      let ρ := fun (j : ℕ) (x : X) => c j*|u j (y j+(d j)⁻¹ • x)|^p;
      let w := fun (j : ℕ) (x : X) => (ρ j x)^(1/p);
      strong m ρ f ∧ strong 2 ρ f ∧ strong 2 w (fun x => |f x|^(1/p)) ∧ strong (2*p) w (fun x => |f x|^(1/p));
    let single := fun m => ∃ f, maxer m f ∧ (∀ g, maxer m g → g =ᵐ[MeasureTheory.volume] f) ∧ select m f;
    let count := fun (m : ℝ) (n : ℕ) => ∃ v : Fin n → X → ℝ, ∀ f, maxer m f → ∃ i, f =ᵐ[MeasureTheory.volume] v i;
    let unique' := fun m => ∃ f, maxer m f ∧ (∀ g, maxer m g → f =ᵐ[MeasureTheory.volume] g);
    let ν := (N : ℝ)/2;
    let mult := fun (ξ : ℝ) => ∑' n : ℕ, (4/(ν+2*(n:ℝ))) * ξ^2 / (ξ^2+(ν+2*(n:ℝ))^2);
    let ft := fun (f : ℝ → ℝ) (ξ : ℝ) => let g := fun x : ℝ => ((f x : ℝ) : ℂ);
      if h : MeasureTheory.MemLp g 2 MeasureTheory.volume then ((2*Real.pi)^(-(1:ℝ)/2) : ℝ) •
        ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ (h.toLp g)) (ξ/(2*Real.pi))) else 0;
    ∀ m : ℝ, 1 < m → m < 2 →
    (∃ f, maxer m f ∧ select m f) ∧
    (∃ (e : ℝ) (n : ℕ), 0 < e ∧ ∀ t : ℝ, |t-m|<e → 1 < t → t < 2 → count t n) ∧
    (unique' m → ∃ e : ℝ, 0 < e ∧ ∀ t : ℝ, |t-m|<e → 1 < t → t < 2 → unique' t) ∧
    ∀ (f : X → ℝ) (g : ℝ → ℝ), maxer m f → AntitoneOn g (Set.Ici 0) → (∀ᵐ x ∂MeasureTheory.volume, f x=g ‖x‖) →
    let lam := m/((N : ℝ)*(2-m)); let μ := J f-lam;
    let V := fun t : ℝ => 2*Real.log 2+2*ψ ((N : ℝ)/4)-2*t +
        2*lam*(m-1)*(g (Real.exp t))^(m-2)+2*μ;
    let kinetic := fun (v : ℝ → ℝ) (ξ : ℝ) => mult ξ*‖ft v ξ‖^2;
    ∃ C : ℝ, (∀ᵐ t : ℝ ∂MeasureTheory.volume, 1 ≤ V t+C) ∧
    let dom := fun (v : ℝ → ℝ) => MeasureTheory.MemLp v 2 MeasureTheory.volume ∧ MeasureTheory.Integrable (kinetic v) MeasureTheory.volume ∧
      MeasureTheory.Integrable (fun t => (V t+C)*(v t)^2) MeasureTheory.volume;
    let form := fun (v : ℝ → ℝ) => (∫ ξ : ℝ, kinetic v ξ)+(∫ t : ℝ, V t*(v t)^2);
    let shifted := fun (v : ℝ → ℝ) => form v+C*(∫ t : ℝ, (v t)^2);
    (∀ v, dom v → (∫ t : ℝ, (v t)^2) ≤ shifted v) ∧
    (∀ v : ℕ → ℝ → ℝ, (∀ j, dom (v j)) →
      (∀ e : ℝ, 0 < e → ∃ n, ∀ i j : ℕ, n ≤ i → n ≤ j → shifted (fun t => v i t-v j t)<e) →
      ∃ h, dom h ∧ tend (fun j => shifted (fun t => v j t-h t)) 0) ∧
    (∀ v : ℕ → ℝ → ℝ, (∀ j, dom (v j)) → (∃ b : ℝ, ∀ j, shifted (v j) ≤ b) →
      ∃ (sub : ℕ → ℕ) (g' : ℝ → ℝ), StrictMono sub ∧ MeasureTheory.MemLp g' 2 MeasureTheory.volume ∧
        Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun t => v (sub j) t-g' t) 2 MeasureTheory.volume) Filter.atTop (nhds 0)) ∧
    (∀ h, dom h → (∀ v, dom v → form (fun t => h t+v t)=form (fun t => h t-v t)) → h =ᵐ[MeasureTheory.volume] (fun _ => 0))) := by
  exact TF44.bridge (fun hn hm hu hf hg he => TF44.finish hn hm hu hf hg he)
