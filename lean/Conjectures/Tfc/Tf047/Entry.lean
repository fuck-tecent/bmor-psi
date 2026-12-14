import Conjectures.Tfc.Tf047.Level
import Conjectures.Tfc.Tf047.RootsBase

open TfcTf000 TfcTf000.AlphaZero MeasureTheory Set Filter Topology
namespace TF47

def Endgame : Prop :=
  ∀ {N : ℕ} {s : Family N (4/3) 4} {C : ℕ → ℝ} (a : State s C)
    (_hq : ∀ i,s.q i=4) (F : ℕ → ℝ → ℝ) (R : ℕ → ℝ)
    (_hf : ∀ i (x : Space N), F i ‖x‖ = a.ρ i x)
    (_hr : ∀ᶠ i in atTop, 0 < R i ∧ ∀ r : ℝ, 0 ≤ r → (F i r=1/4 ↔ r=R i))
    (_tr : Tendsto R atTop (𝓝 (unitRadius N))) (K : Set ℝ) (_hc : IsCompact K) (_hK : K ⊆ Ioi 0),
    (∀ᶠ j in atTop, ∀ t ∈ K, 0 < R j-Real.exp (-t/s.α j)) ∧
    TendstoUniformlyOn (fun j t => F j (R j-Real.exp (-t/s.α j))) pin atTop K ∧
    TendstoUniformlyOn (fun j t => F j (R j+Real.exp (-t/s.α j))) pout atTop K

private theorem pohoz (p : Parameters) (v : Profile p.N) :
    pohozaev p v = (p.N : ℝ)*localEnergy p v - ((p.N : ℝ)+p.alpha)*interaction p v/(2*p.p) := by
  unfold pohozaev localEnergy
  ring

set_option maxHeartbeats 1000000 in
theorem entry (h : Endgame) : (by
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
    ∀ N : ℕ, 2 ≤ N → let X := EuclideanSpace ℝ (Fin N);
    let tend := fun (v : ℕ → ℝ) (a : ℝ) => Filter.Tendsto v Filter.atTop (nhds a);
    let _strong := fun (s : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
      Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x-b x) (ENNReal.ofReal s) MeasureTheory.volume) Filter.atTop (nhds 0);
    let ω := (MeasureTheory.volume (Metric.ball (0 : X) 1)).toReal;
    let R₀ := ω^(-1/(N : ℝ));
    let pin := fun t : ℝ => if t ≤ Real.log (4/3) then ((1+Real.sqrt (4*Real.exp (-t)-3))/2)^2 else 1/4;
    let pout := fun t : ℝ => if t ≤ Real.log (4/3) then ((1-Real.sqrt (4*Real.exp (-t)-3))/2)^2 else 1/4;
    ∀ (α : ℕ → ℝ) (u : ℕ → X → ℝ), tend α 0 →
      (∀ j, 0 < α j ∧ α j < min 2 ((N : ℝ)/3) ∧ target N (α j) (4/3) 4 (u j)) →
    ∃ (z : ℕ → X) (f : ℕ → ℝ → ℝ) (R : ℕ → ℝ),
    (∀ j, AntitoneOn (f j) (Set.Ici 0) ∧ ContinuousOn (f j) (Set.Ici 0) ∧
      ∀ᵐ x ∂MeasureTheory.volume, u j (x+z j)=f j ‖x‖) ∧
    let A := fun j => ∫ x : X, |u j x|^2;
    let B := fun j => ∫ x : X, |u j x|^4;
    let c := fun j => (A j/B j)^((1:ℝ)/2);
    let ℓ := fun j => ((c j)^2*A j)^(1/(N : ℝ));
    let ρ := fun (j : ℕ) (r : ℝ) => (c j*f j (ℓ j*r))^((4:ℝ)/3);
    (∀ᶠ j in Filter.atTop, 0 < R j ∧ ∀ r : ℝ, 0 ≤ r → (ρ j r=1/4 ↔ r=R j)) ∧ tend R R₀ ∧
    ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi 0 →
    (∀ᶠ j in Filter.atTop, ∀ t ∈ K, 0 < R j-Real.exp (-t/α j)) ∧
    TendstoUniformlyOn (fun j t => ρ j (R j-Real.exp (-t/α j))) pin Filter.atTop K ∧
    TendstoUniformlyOn (fun j t => ρ j (R j+Real.exp (-t/α j))) pout Filter.atTop K) := by
  intro target N hN X tend _strong ω R₀ pin pout α u ht hd
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm (i : ℕ) : Parameters.IsAdmissible ⟨N,α i,4/3,4⟩ := by
    have ha := (hd i).1
    have hb := (lt_min_iff.mp (hd i).2.1).2
    refine ⟨by change 1 ≤ N; omega,ha,?_,?_,?_⟩
    · change α i < (N:ℝ)
      linarith
    · change ((N:ℝ)+α i)/N < 4/3
      rw [div_lt_iff₀ hN']
      linarith
    · change 2*(N:ℝ)*(4/3)/((N:ℝ)+α i) < 4
      rw [div_lt_iff₀ (add_pos hN' ha)]
      linarith
  let s : Family N (4/3) 4 :=
    ⟨hN,by norm_num,by norm_num,by norm_num,α,fun _ => 4,fun i => (hd i).1,
      fun _ => le_rfl,hm,ht⟩
  have hu (i : ℕ) : IsGroundState (s.par i) (u i) := by
    obtain ⟨⟨h2,h4,hz,hp⟩,hn,he,hmin⟩ := (hd i).2.2
    refine ⟨hm i,⟨⟨h2,h4⟩,hn,hz,he⟩,⟨⟨h2,h4⟩,hz,?_⟩,?_⟩
    · exact (pohoz (s.par i) (u i)).trans hp
    · rintro w ⟨⟨w2,w4⟩,wz,wp⟩
      rw [pohoz] at wp
      exact hmin w ⟨w2,w4,wz,wp⟩
  obtain ⟨C,a,z,f,R,hf,hr,hR,hlim⟩ := level s (fun _ => rfl) u hu
  refine ⟨z,f,R,hf,?_⟩
  intro A B c ℓ ρ
  refine ⟨hR,?_,h a (fun _ => rfl) (rho u f) R hr hR hlim⟩
  have hh : unitRadius N = R₀ := by
    change (1/unitVolume N)^((N:ℝ)⁻¹) = unitVolume N^(-(1:ℝ)/(N:ℝ))
    rw [one_div,Real.inv_rpow (unitVolume_pos N).le,neg_div,one_div,Real.rpow_neg (unitVolume_pos N).le]
  rw [← hh]
  exact hlim

end TF47
