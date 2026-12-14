import Conjectures.Tfc.Tf093SmoothTests.Potential

theorem Conjectures.Tfc.Tf093SmoothTests : (by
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
    let H₀ := fun x : X => if R ≤ ‖x‖ ∧ ‖x‖ < (2:ℝ)^((1:ℝ)/3)*R then (1:ℝ) else 0;
    let C := (J (fun x => B x+H₀ x)-J B-J H₀)/2;
    let restore := fun (g : X → ℝ) (x : X) => let b := area g;
      let d := Real.exp ((-2/3)*(Ent g/b-Real.log b/2)); d^((3:ℝ)/2)*g (d • x)/Real.sqrt b;
    0 < C ∧ 0 < c ∧
    (∀ h : X → ℝ, (∀ k : ℕ, ContDiff ℝ k h) → HasCompactSupport h → tsupport h ⊆ {x : X | 0 < ‖x‖ ∧ ‖x‖ < R} →
      (∫ x : X, h x)=0 → 0 < area h →
      let L := (J (fun x => B x+h x)-J B-J h)/2;
      0 < L →
      let trial := fun (s : ℝ) => restore (fun x => B x+(2*L/(area h*s))*h x+(2*C/(s*(Real.log s)^2))*H₀ x);
      (∀ᶠ s in Filter.atTop, A (trial s)) ∧
      Filter.Tendsto (fun s => s*(Real.log s)^2 * (F s (trial s)-J B-2*L^2/(area h*s))-2*C^2)
        Filter.atTop (nhds 0)) ∧
    ∀ e : ℝ, 0 < e → ∀ᶠ s in Filter.atTop, 2*c-e < s*(S s-J B)) := by
  intro X σ ψ κ W H area Ent M J A F S centered G R B K Q c vol tend strong H₀ C restore
  have hH : H = Tf093.H := by
    funext f
    show (∫⁻ z : Tf093.X, if 0 < ‖z‖ ∧ ‖z‖ < 1 then
      ENNReal.ofReal (‖z‖ ^ (-(3 : ℝ)) * (∫ x : Tf093.X, (f (x + z) - f x) ^ 2)) else 0) = Tf093.H f
    unfold Tf093.H
    congr 1
  have harea : area = Tf093.area := rfl
  have hrestore : restore = Tf093.restore := rfl
  have hJ : J = Tf093.J := by
    funext f
    show κ * area f - (H f).toReal / (2 * σ) +
      (∫ z : Tf093.X, if 1 < ‖z‖ then
        ‖z‖ ^ (-(3 : ℝ)) * (∫ x : Tf093.X, f x * f (x + z)) else 0) / σ = Tf093.J f
    unfold Tf093.J
    rw [hH]
    congr 1
  have hA : A = Tf093.A := by
    funext f
    change (AEMeasurable f MeasureTheory.volume ∧
      (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ f x) ∧ H f ≠ ⊤ ∧
      MeasureTheory.Integrable (fun x => Tf093.W x * (f x) ^ 2) MeasureTheory.volume ∧
      Tf093.area f = 1 ∧ Tf093.Ent f = 0 ∧
      MeasureTheory.Integrable (fun x => (f x * Real.log (f x)) ^ 2) MeasureTheory.volume) =
      Tf093.A f
    unfold Tf093.A
    rw [hH]
  have hF : F = Tf093.F := by
    funext s f
    change J f - s * Tf093.M f / 2 = Tf093.F s f
    unfold Tf093.F
    rw [hJ]
  have hS : S = Tf093.S := by
    funext s
    change sSup {a : ℝ | ∃ f, A f ∧ a = F s f} = Tf093.S s
    unfold Tf093.S
    rw [hA, hF]
  have hB : B = Tf093.B := by
    funext x
    change (if ‖x‖ < Tf093.R then (1 : ℝ) else 0) = Tf093.B x
    unfold Tf093.B
    split_ifs <;> rfl
  have hQ : Q = Tf093.Q := by
    funext x
    change B x * (Tf093.K x - J B) = Tf093.Q x
    unfold Tf093.Q
    rw [hB, hJ]
  have hc : c = Tf093.c := by
    change Tf093.area Q = Tf093.c
    unfold Tf093.c
    rw [hQ]
  have hH₀ : H₀ = Tf093.H₀ := by
    funext x
    change (if Tf093.R ≤ ‖x‖ ∧ ‖x‖ < (2 : ℝ) ^ ((1 : ℝ) / 3) * Tf093.R then (1 : ℝ) else 0) =
      Tf093.H₀ x
    unfold Tf093.H₀
    split_ifs <;> rfl
  have hC : C = Tf093.C := by
    change (J (fun x => B x + H₀ x) - J B - J H₀) / 2 = Tf093.C
    unfold Tf093.C
    rw [hJ, hB, hH₀]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hC]; exact Tf093.C_pos
  · rw [hc]; exact Tf093.c_pos
  · intro h hh_cd hh_cs hh_supp hh_mean hh_area L hL
    have hL' : L = Tf093.BJ Tf093.B h := by
      change (J (fun x => B x + h x) - J B - J h) / 2 = Tf093.BJ Tf093.B h
      unfold Tf093.BJ
      rw [hJ, hB]
    have hL_pos : 0 < Tf093.BJ Tf093.B h := hL' ▸ hL
    have hres := Tf093.trial_asymptotics hh_cd hh_cs hh_supp hh_mean hh_area hL_pos
    simpa only [hA, hF, hJ, hB, hH₀, hC, hL', harea, hrestore] using hres
  · intro e he
    simpa only [hc, hS, hJ, hB] using Tf093.sharp_lower_bound he
