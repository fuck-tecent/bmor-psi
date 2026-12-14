import Conjectures.Tfc.Tf057Part05.Regularity

open MeasureTheory Filter Topology Set Metric TfcTf000 Control057
open scoped ENNReal

set_option maxHeartbeats 800000 in
theorem Conjectures.Tfc.Tf057Part05 : (by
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
    ∀ (N : ℕ) (α : ℝ), 1 ≤ N → 0 < α → α < (N : ℝ) →
    let X := EuclideanSpace ℝ (Fin N); let I := Set.Icc (0:ℝ) 1;
    let atI := fun t : ℝ => (⟨max 0 (min t 1), by constructor <;> simp⟩ : I);
    let Y := C(I, ℝ) × ℝ; let P := ℝ × ℝ;
    let D : Set P := {v | 0<v.1 ∧ v.1<1 ∧ 2/(1+α/(N : ℝ)) < v.2};
    let p := fun (v : P) => 2/v.1; let q := fun (v : P) => 2*v.2/v.1;
    let ρ := fun (v : P) => (v.2*(1-v.1)/(v.1*(v.2-1)))^(1/(v.2-v.1));
    let b := fun (v : P) => (ρ v)^(v.1-1)+(ρ v)^(v.2-1);
    let rad := fun (v : P) (s : Y) => (s.2*b v/ρ v)^(1/α);
    let phys := fun (v : P) (s : Y) (x : X) =>
      if ‖x‖ < rad v s then (ρ v*s.1 (atI (‖x‖/rad v s)))^(1/p v) else 0;
    let actual := fun (v : P) (s : Y) => v ∈ D ∧ 0<s.2 ∧ (∀ r : I, 1 ≤ s.1 r) ∧
      s.1 (atI 1)=1 ∧ Antitone s.1 ∧ target N α (p v) (q v) (phys v s);
    let c := Real.Gamma (((N : ℝ)-α)/2)/(Real.pi^((N : ℝ)/2)*(2:ℝ)^α*Real.Gamma (α/2));
    let k := fun x : X => if x=0 then 0 else c*‖x‖^(α-(N : ℝ));
    let en := fun (v : P) (f : X → ℝ) => (∫ x : X, (f x)^2)/2+(∫ x : X, |f x|^(q v))/(q v) -
      (∫ x : X, (∫ y : X, k (x-y)*|f y|^(p v))*|f x|^(p v))/(2*p v);
    let energy := fun (v : P) => sInf {r : ℝ | ∃ s, actual v s ∧ en v (phys v s)=r};
    (∀ v ∈ D, (∃ s, actual v s) ∧ (∀ u, target N α (p v) (q v) u →
      ∃ (z : X) (s : Y), actual v s ∧ (∀ᵐ x ∂MeasureTheory.volume, u (x+z)=phys v s x))) ∧
    ContinuousOn energy D ∧
    (∀ K : Set P, K.Nonempty → IsCompact K → K ⊆ D →
      IsCompact {w : P × Y | w.1 ∈ K ∧ actual w.1 w.2} ∧
      (∃ a C : ℝ, 0<a ∧ a<C ∧ ∀ v ∈ K, ∀ s, actual v s →
        a ≤ s.2 ∧ s.2 ≤ C ∧ a ≤ rad v s ∧ rad v s ≤ C ∧ a ≤ ρ v ∧ ρ v ≤ C ∧ a ≤ b v ∧ b v ≤ C ∧
        (∀ r : I, 1 ≤ s.1 r ∧ s.1 r ≤ C)) ∧
      (∀ e : ℝ, 0<e → ∃ d : ℝ, 0<d ∧ ∀ v ∈ K, ∀ s, actual v s → ∀ x y : I,
        dist x y < d → |s.1 x-s.1 y| < e) ∧
      ∀ (v : ℕ → P) (s : ℕ → Y) (v₀ : P), Filter.Tendsto v Filter.atTop (nhds v₀) →
        (∀ j, v j ∈ K ∧ actual (v j) (s j)) →
        ∃ (sub : ℕ → ℕ) (s₀ : Y), StrictMono sub ∧ actual v₀ s₀ ∧
          Filter.Tendsto (fun j => s (sub j)) Filter.atTop (nhds s₀) ∧
          Filter.Tendsto (fun j => rad (v (sub j)) (s (sub j))) Filter.atTop (nhds (rad v₀ s₀)) ∧
          TendstoUniformly (fun j (r : I) => (ρ (v (sub j))*(s (sub j)).1 r)^(1/p (v (sub j))))
            (fun (r : I) => (ρ v₀*s₀.1 r)^(1/p v₀)) Filter.atTop ∧
          let diff := fun j x => |phys (v (sub j)) (s (sub j)) x-phys v₀ s₀ x|;
          (∀ a : ℝ, 0<a → Filter.Tendsto (fun j => ∫ x : X, (diff j x)^a) Filter.atTop (nhds 0)) ∧
          Filter.Tendsto (fun j => ∫ x : X, (diff j x)^(q (v (sub j)))) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun j => en (v (sub j)) (phys (v (sub j)) (s (sub j)))) Filter.atTop (nhds (en v₀ (phys v₀ s₀)))) ∧
    ∀ axis : X, ‖axis‖=1 →
    let T := fun (h : C(I,ℝ)) (r : I) => ∫ y in Metric.ball (0:X) 1, k ((r:ℝ) • axis-y)*h (atI ‖y‖);
    let a := fun (v : P) => v.1*(v.2-1)/(v.2-v.1);
    let F := fun (v : P) (w : ℝ) => a v*w^(v.1-1)+(1-a v)*w^(v.2-1);
    let stat := fun (v : P) (s : Y) => 0<s.2 ∧ (∀ r : I, 0<s.1 r ∧ F v (s.1 r)=s.2*T s.1 r) ∧ s.1 (atI 1)=1;
    let eqB := fun (v : P) (s d out : Y) => (∀ r : I,
      out.1 r=deriv (F v) (s.1 r)*d.1 r-s.2*T d.1 r-d.2*T s.1 r) ∧ out.2=d.1 (atI 1);
    let iso := fun (v : P) (s : Y) => ∃ L : Y ≃L[ℝ] Y, ∀ d, eqB v s d (L d);
    let branch := fun (v : P) (s : Y) (U : Set P) (f : P → Y) =>
      IsOpen U ∧ v ∈ U ∧ U ⊆ D ∧ ContDiffOn ℝ 1 f U ∧ f v=s ∧
      ∃ V : Set Y, IsOpen V ∧ s ∈ V ∧ ∀ w ∈ U, f w ∈ V ∧ ∀ h ∈ V, stat w h ↔ h=f w;
    let good : Set P := {v | v ∈ D ∧ ∃ s, actual v s ∧ iso v s ∧ ∀ h, actual v h → h=s};
    (∀ v ∈ D, ∀ s, actual v s → iso v s → ∃ U f, branch v s U f) ∧
    (∀ v ∈ D, (∀ s, actual v s → iso v s) →
      ∃ (k : ℕ) (ss : Fin k → Y) (f : Fin k → P → Y) (U : Set P),
        (∀ i, actual v (ss i) ∧ branch v (ss i) U (f i)) ∧
        (∀ w ∈ U, ∀ h, actual w h → ∃ i, h=f i w) ∧ IsOpen U ∧ v ∈ U) ∧
    IsOpen good ∧
    ∀ (γ : ℝ → P) (t : ℝ), 0<t → ContinuousOn γ (Set.Icc 0 t) → γ t ∈ D →
      (∀ r ∈ Set.Ico 0 t, γ r ∈ good) → γ t ∉ good →
      (∃ s d : Y, actual (γ t) s ∧ ¬iso (γ t) s ∧ d≠0 ∧ eqB (γ t) s d 0) ∨
      (∃ s h : Y, actual (γ t) s ∧ actual (γ t) h ∧ s≠h ∧
        en (γ t) (phys (γ t) s)=en (γ t) (phys (γ t) h))) := by
  intro goal N α hN ha haN X I idx Y P D p q ρ b R phys actual c k en energy
  have h : Range N α := ⟨hN,ha,haN⟩
  refine ⟨fun v hv => ⟨h.exists_actual hv,h.represent hv⟩,h.cont_min,?_,?_⟩
  · intro K hn hk hd
    refine ⟨h.compact hk hd,h.bounds hn hk hd,h.equicontinuous hk hd,?_⟩
    intro V S v hV ha'
    have hv : v ∈ Control057.D N α :=
      hd (hk.isClosed.mem_of_tendsto hV (Eventually.of_forall fun i => (ha' i).1))
    obtain ⟨φ,s,hφ,hs,hS⟩ := actual_extract h hv hV (fun i => (ha' i).2)
    have hV' := hV.comp hφ.tendsto_atTop
    have hh (i : ℕ) : Control057.actual N α (V (φ i)) (S (φ i)) := (ha' (φ i)).2
    refine ⟨φ,s,hφ,hs,hS,rad_limit (h.valid hv) hV' hs.shape hS,
      uniform_amp h hs hV' hS hh,?_⟩
    intro diff
    refine ⟨?_,?_,en_limit h hs hV' hS hh⟩
    · intro a hp
      exact diff_limit h hs hV' hS hh hp (fun _ => hp) tendsto_const_nhds
    · exact diff_limit h hs hV' hS hh (h.valid hv).q_pos
        (fun i => (h.valid (hh i).1).q_pos) ((h.valid hv).q_cont.tendsto.comp hV')
  · intro e he
    obtain ⟨T,hT,hc⟩ := h.kernel he
    have heq : (fun (g : C(I,ℝ)) (r : I) =>
        ∫ y in Metric.ball (0:X) 1, k ((r:ℝ) • e-y)*g (idx ‖y‖)) =
        (fun (g : E) r => T g r) := funext fun g => funext fun r => (hT g r).symm
    rw [heq]
    intro L a F stat eqB iso branch good
    refine ⟨fun _ _ _ hs => Control057.actual.branch hs h he hT,
      fun _ hd => finite_branches h hd he hT,open_good h he hT,?_⟩
    intro γ t _ _ hd _ hg
    exact endpoint h hd hc hg
