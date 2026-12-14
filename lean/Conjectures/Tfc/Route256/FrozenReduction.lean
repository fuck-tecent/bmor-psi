import Conjectures.Tfc.Route256.CenterReduction
import Conjectures.Tfc.Route256.FrozenGeometry
open TfcRoute251 GroundTilt Route256Part02Helpers

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
theorem GroundTilt.frozen_of_ground (hex : ∃ u, groundFun u) (can : canCenter) : (by
    classical
    exact
    let N : ℕ := 3; let α : ℝ := 1; let p : ℝ := 3/2; let q : ℝ := 4;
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
    let rad := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x-a‖;
    let dec := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x-a‖;
    let I := Set.Icc (-1 : ℝ) 1;
    let Field := ContinuousMap I ℝ;
    let μ := ((MeasureTheory.volume : MeasureTheory.Measure ℝ).comap (Subtype.val : I → ℝ)).withDensity
      (fun t => ENNReal.ofReal ((2/Real.pi)*Real.sqrt (1-(t.val)^2)));
    let v := fun t : I => (1+t.val)/2;
    let U := fun (l : ℕ) (t : I) => (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval t.val;
    let cf := fun (W : I → ℝ) (l : ℕ) => ∫ t, W t*U l t ∂μ;
    let w := Function.invFun (fun s : ℝ => s+s^5);
    let src := fun (t : I) (s : ℝ) =>
      let z := v t*s;
      let b := if v t = 1 then 3 else min 3 ((12/25)*v t/(1-v t));
      let c := max (-b) (min b z);
      let y := w c;
      if v t = 0 then 0 else 5/(v t)^2*(y^3+3*y^2/(1+5*y^4)*(z-c));
    let ns := fun (W : Field) t => src t (W t);
    let graph := fun (k : ℕ) (c : Fin k → ℝ) (W : Field) =>
      (∀ i : Fin k, cf W i = c i) ∧ (∀ j : ℕ, k ≤ j → ((j:ℝ)+1)*cf W j = cf (ns W) j);
    let field := fun (k : ℕ) (c : Fin k → ℝ) => Classical.epsilon (graph k c);
    let residual := fun (k : ℕ) (c : Fin k → ℝ) (i : Fin k) =>
      cf (ns (field k c)) i/((i:ℝ)+1)-c i;
    let vf := fun x : X => (1+‖x‖^2/100)⁻¹;
    let tp := fun x : X => (⟨max (-1) (min 1 (2*vf x-1)), by
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩ : I);
    let embed := fun (u : X → ℝ) (W : Field) =>
      ∀ᵐ x ∂MeasureTheory.volume, potential u x = vf x * W (tp x);
    let cap : ℝ := 277719101830822407068413473217364339758390514616179200088 / (2:ℝ)^192;
    let YY := fun (c : Fin 5 → ℝ) (t : I) =>
      Function.invFun (fun s : ℝ => s+(v t)^4*s^5) (field 5 c t);
    let A := fun c => 250*Real.pi^2*∫ t, v t*(YY c t)^4 ∂μ;
    let B := fun c => 250*Real.pi^2*∫ t, (v t)^5*(YY c t)^8 ∂μ;
    let legal := fun c : Fin 5 → ℝ =>
      c ≠ 0 ∧ residual 5 c = 0 ∧ (∀ t : I, 0 ≤ field 5 c t ∧ v t*field 5 c t ≤ 3 ∧
        (1-v t)*field 5 c t ≤ 12/25) ∧ B c = 2*A c/7;
    let K0 : Set (Fin 5 → ℝ) := {c | legal c ∧ A c ≤ 250*Real.pi^2*cap};
    let g := sInf (E '' {u : X → ℝ | admissible u});
    let a0 := sInf (A '' K0);
    let M : Set (Fin 5 → ℝ) := {c | c ∈ K0 ∧ A c = a0};
    let f := fun (i : Fin 5) (s : ℝ) => sInf ((fun c => A c+s*c i) '' K0);
    let lo := fun i : Fin 5 => sInf ((fun c : Fin 5 → ℝ => c i) '' M);
    let hi := fun i : Fin 5 => sSup ((fun c : Fin 5 → ℝ => c i) '' M);
    K0.Nonempty ∧ IsCompact K0 ∧ a0 = 7*g ∧ M.Nonempty ∧ IsCompact M ∧
    (∀ u : X → ℝ, ground u → dec 0 u → ∃ c ∈ M, embed u (field 5 c)) ∧
    (∀ c ∈ M, ∃ u : X → ℝ, ground u ∧ dec 0 u ∧ embed u (field 5 c)) ∧
    (∀ i : Fin 5, HasDerivWithinAt (f i) (lo i) (Set.Ici 0) 0 ∧
      HasDerivWithinAt (f i) (hi i) (Set.Iic 0) 0 ∧
      0 ≤ hi i-lo i ∧ (∀ s : ℝ, 0 < s → hi i-lo i ≤ (2*a0-f i s-f i (-s))/s)) ∧
    ((∀ i : Fin 5, hi i = lo i) ↔
      (∀ u j : X → ℝ, ground u → ground j → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = j (x-a))) ∧
    (∀ c : Fin 5 → ℝ, legal c → 41/100 ≤ c 0 →
      A c - 250*Real.pi^2*cap > Real.pi^2/72)) := by
  classical
  obtain ⟨u,hu⟩ := hex
  obtain ⟨j,hj,hd,_⟩ := can u hu
  obtain ⟨hn,hm⟩ := min_action_of_centered hj hd
  obtain ⟨hk,hgeo,hgap⟩ := frozen_geometry
  obtain ⟨hmn,hmc,hder⟩ := hgeo hn
  refine ⟨hn,hk,hm.csInf_eq,hmn,hmc,?_,?_,hder,?_,hgap⟩
  · intro w hw hdw
    obtain ⟨c,hc,hh,he⟩ := centered_to_argmin (u := w) hw hdw
    exact ⟨c,⟨hc,hh⟩,he⟩
  · exact fun c hc => argmin_centered can hj hd hc
  · exact ⟨fun hw a b ha hb => width_implies_unique can hw ha hb,
      fun hh => translate_unique_implies_width hj hd hh⟩
