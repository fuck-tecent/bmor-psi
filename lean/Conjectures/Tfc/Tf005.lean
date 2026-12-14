import Mathlib
import Conjectures.Tfc.Tf005.P2MassOriginalUniqueness

open MeasureTheory Filter
open scoped ENNReal Topology
open TfcTf000 TfcTf000.RadialBoundary

-- The original TFC reference establishes this mathematical scope on version 4.32.1.
-- This target transports the exact statement to the published 4.36.0 modules.

set_option maxHeartbeats 2000000 in
theorem Conjectures.Tfc.Tf005 : (by
    classical
    exact
    ∀ (N : ℕ) (α p q : ℝ),
    let X := EuclideanSpace ℝ (Fin N);
    let n : ℝ := N;
    let adm := 1 ≤ N ∧ 0 < α ∧ α < n ∧ (n+α)/n < p ∧ 2*n*p/(n+α) < q;
    let k := fun z : X => if z=0 then 0 else Real.Gamma ((n-α)/2) /
      (Real.pi^(n/2)*(2 : ℝ)^α*Real.Gamma (α/2)) * ‖z‖^(α-n);
    let V := fun (u : X → ℝ) (x : X) => ∫ y : X, k (x-y)*|u y|^p;
    let A := fun u : X → ℝ => ∫ x : X, |u x|^(2 : ℕ);
    let B := fun u : X → ℝ => ∫ x : X, |u x|^q;
    let D := fun u : X → ℝ => ∫ x : X, V u x*|u x|^p;
    let E := fun u => A u/2 + B u/q - D u/(2*p);
    let P := fun u => n*A u/2 + n*B u/q - (n+α)*D u/(2*p);
    let space := fun u : X → ℝ => MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume;
    let nz := fun u : X → ℝ => ¬ u =ᵐ[MeasureTheory.volume] 0;
    let sol := fun u : X → ℝ => space u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧ nz u ∧
      (∀ᵐ x ∂MeasureTheory.volume, u x+(u x)^(q-1)=V u x*(u x)^(p-1));
    let feasible := fun u : X → ℝ => space u ∧ nz u ∧ P u=0;
    let ground := fun u : X → ℝ => adm ∧ sol u ∧ feasible u ∧ ∀ w, feasible w → E u ≤ E w;
    let equiv := fun u v : X → ℝ => ∃ a : X, u =ᵐ[MeasureTheory.volume] (fun x => v (x-a));
    let unique := ∀ u v : X → ℝ, ground u → ground v → equiv u v;
    let rad := fun u : X → ℝ => ∃ f : NNReal → ℝ, Antitone f ∧ u =ᵐ[MeasureTheory.volume] (fun x => f ‖x‖₊);
    let cen := ∀ u v : X → ℝ, ground u → ground v → rad u → rad v → u =ᵐ[MeasureTheory.volume] v;
    p=2 → 4≤q → unique ∧ cen) := by
  intro N α p q X n adm k V A B D E P space nz sol feasible ground equiv unique rad cen hp2 hq
  let params : TfcTf000.Parameters := ⟨N, α, p, q⟩
  have hA (j : X → ℝ) : TfcTf000.massL2 j = A j := by
    unfold TfcTf000.massL2 TfcTf000.lebesgue
    rfl
  have hP (j : X → ℝ) : TfcTf000.pohozaev params j = P j := by
    unfold TfcTf000.pohozaev
    rw [hA]
    rfl
  have hE (j : X → ℝ) : TfcTf000.energy params j = E j := by
    unfold TfcTf000.energy TfcTf000.localEnergy
    rw [hA]
    rfl
  have hfeasible (j : X → ℝ) : TfcTf000.IsPohozaevCompetitor params j ↔ feasible j := by
    unfold TfcTf000.IsPohozaevCompetitor
    rw [hP]
    rfl
  have hground (j : X → ℝ) : TfcTf000.IsGroundState params j ↔ ground j := by
    change (adm ∧ sol j ∧ TfcTf000.IsPohozaevCompetitor params j ∧
      ∀ w : X → ℝ, TfcTf000.IsPohozaevCompetitor params w →
        TfcTf000.energy params j ≤ TfcTf000.energy params w) ↔ _
    simp only [ground, hfeasible, hE]
  have hequiv (u v : X → ℝ) : equiv u v ↔ TfcTf000.TranslationEquivalent u v := by
    rfl
  have hrad (u : X → ℝ) : rad u ↔ TfcTf000.RadialNonincreasingAtOrigin u := by
    rfl
  have huniq : unique := by
    intro u v hu hv
    have hu' : TfcTf000.IsGroundState params u := (hground u).mpr hu
    have hv' : TfcTf000.IsGroundState params v := (hground v).mpr hv
    have hp2' : params.p = 2 := hp2
    have hq' : 4 ≤ params.q := hq
    have ht := TfcTf000.P2Mass.original_p2_groundStateUniqueness
      (params := params) hp2' hq' u v hu' hv'
    exact (hequiv u v).mpr ht
  have hcen : cen := by
    intro u v hu hv hru hrv
    have hu' : TfcTf000.IsGroundState params u := (hground u).mpr hu
    have hv' : TfcTf000.IsGroundState params v := (hground v).mpr hv
    have hru' : TfcTf000.RadialNonincreasingAtOrigin u := (hrad u).mpr hru
    have hrv' : TfcTf000.RadialNonincreasingAtOrigin v := (hrad v).mpr hrv
    have hp2' : params.p = 2 := hp2
    have hq' : 4 ≤ params.q := hq
    exact TfcTf000.P2Mass.original_radial_p2_groundStateUniqueness
      (params := params) hp2' hq' u v hu' hv' hru' hrv'
  exact ⟨huniq, hcen⟩
