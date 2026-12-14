import Conjectures.Tfc.Tf022Part01.GroundBalance
open TfcTf000 MeasureTheory
namespace HardCap
noncomputable def frozenGround := fun (N : ℕ) (α p q : ℝ) =>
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
      ground
set_option maxHeartbeats 800000 in
theorem from_frozen {N : ℕ} {α p q : ℝ} (hn : 2≤N) (ha : 0<α) (han : α < min 2 (N:ℝ))
    (hp : 1+α/N<p) (hq : 2*N*p/((N:ℝ)+α)<q) {g : Profile N} (h : frozenGround N α p q g) :
    IsGroundState ⟨N,α,p,q⟩ g := by
  let a : Parameters := ⟨N,α,p,q⟩
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have har : a.IsAdmissible := ⟨by dsimp [a]; omega,ha,lt_of_lt_of_le han (min_le_right _ _),
    by change ((N:ℝ)+α)/N<p; simpa [add_div,hn0.ne'] using hp,hq⟩
  obtain ⟨⟨h2,hq',hnz,hP⟩,hnn,he,hmin⟩ := h
  refine ⟨har,⟨⟨h2,hq'⟩,hnn,hnz,he⟩,⟨⟨h2,hq'⟩,hnz,?_⟩,?_⟩
  · rw [pohozaev_eq_localEnergy]; exact hP
  · intro w hw
    apply hmin w
    exact ⟨hw.1.1,hw.1.2,hw.2.1,(pohozaev_eq_localEnergy a w).symm.trans hw.2.2⟩
end HardCap
