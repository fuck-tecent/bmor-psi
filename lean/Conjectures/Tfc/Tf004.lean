import Mathlib
import Conjectures.Tfc.Tf004.AllGroundLargeQ

open MeasureTheory
open scoped ENNReal

theorem Conjectures.Tfc.Tf004 : (by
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
    2<p → 2*p*(p-1)/(p-2)≤q → unique) := by
  intro N α p q X n adm k V A B D E P space nz sol feasible ground equiv unique hp hq u v hu hv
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
  exact TfcTf000.AllGround.largeQ_ground_translationEquivalent params hp hq
    ((hground u).mpr hu) ((hground v).mpr hv)
