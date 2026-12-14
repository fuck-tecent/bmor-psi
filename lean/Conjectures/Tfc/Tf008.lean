import Mathlib
import Conjectures.Tfc.Tf008.Pack48

open MeasureTheory Filter
open scoped ENNReal Topology
open TfcTf000 TfcTf000.RadialBoundary

-- The original TFC reference establishes this mathematical scope on version 4.32.1.
-- This target transports the exact statement to the published 4.36.0 modules.

theorem Conjectures.Tfc.Tf008 : (by
    classical
    exact
    ∀ (N:ℕ) (p q:ℝ), 3≤N → 1+2/(N:ℝ)<p → p<2 → 2*(N:ℝ)*p/((N:ℝ)+2)<q → ∃ ε > (0:ℝ), ∀ α : ℝ, |α-2|<ε →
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
    adm ∧ unique ∧ cen) := by
  intro N p q hN hpLower hpUpper hq
  obtain ⟨epsilon, hepsilon, hnear⟩ :=
    TfcTf000.NearNewtonUniqueness.near_newton_groundStateUniqueness
      hN hpLower hpUpper hq
  refine ⟨epsilon, hepsilon, ?_⟩
  intro alpha halpha
  intro X n adm k V A B D E P space nz sol feasible ground equiv unique rad cen
  let params : TfcTf000.Parameters := ⟨N, alpha, p, q⟩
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
  obtain ⟨hparams, huniqState, hcenState⟩ := hnear alpha halpha
  refine ⟨?_, ?_, ?_⟩
  · exact hparams
  · intro u v hu hv
    exact (hequiv u v).mpr (huniqState u v ((hground u).mpr hu) ((hground v).mpr hv))
  · intro u v hu hv hru hrv
    exact hcenState u v ((hground u).mpr hu) ((hground v).mpr hv)
      ((hrad u).mpr hru) ((hrad v).mpr hrv)
