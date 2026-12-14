import Mathlib
import Conjectures.Tfc.Tf001.OriginalGroundJump

open MeasureTheory
open scoped ENNReal

theorem Conjectures.Tfc.Tf001 : (by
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
    let weak := fun u : X → ℝ => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ioi 0) ∧
      (∀ r : ℝ, 0 < r → 0 ≤ f r) ∧ u =ᵐ[MeasureTheory.volume] (fun x => f ‖x‖);
    let b := fun s : ℝ => s^(2-p)+s^(q-p);
    let star : ℝ := ((p-2)/(q-p))^(1/(q-2));
    let jump : ℝ := (q*(p-2)/(2*(q-p)))^(1/(q-2));
    let trace := fun (S : ℝ → Set X) (f : X → ℝ) (a : ℝ) =>
      ∀ eta > (0:ℝ), ∃ delta > (0:ℝ), ∀ eps, 0 < eps → eps < delta →
        ∀ᵐ x ∂MeasureTheory.volume, x ∈ S eps → |f x-a| ≤ eta;
    let edge := fun (v : X → ℝ) (R L : ℝ) =>
      let ins := fun eps : ℝ => Metric.ball (0:X) R \ Metric.ball 0 (R-eps);
      let out := fun eps : ℝ => Metric.ball (0:X) (R+eps) \ Metric.ball 0 R;
      0 < R ∧ 0 < L ∧ (∀ᵐ x ∂MeasureTheory.volume, x ∉ Metric.ball (0:X) R → v x=0) ∧
      trace ins v L ∧ trace ins (V v) (b L) ∧ trace out (V v) (b L) ∧
      (∀ x:X, ‖x‖=R → V v x=b L) ∧ L^(q-2)=q*(p-2)/(2*(q-p)) ∧
      L=jump ∧ L=(q/2)^(1/(q-2))*star ∧ star<L ∧ 0 < deriv b L;
    (∀ u : X → ℝ, weak u → ground u → 2<p → ∃ R L, edge u R L) ∧
    (∀ u : X → ℝ, ground u → 2<p → ∃ v, ground v ∧ equiv u v ∧ ∃ R L, edge v R L)) := by
  intro N α p q X n adm k V A B D E P space nz sol feasible ground equiv weak b star jump trace edge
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
  have hEdge (u : X → ℝ) (R L : ℝ)
      (h : TfcTf000.RadialBoundary.OriginalJumpBoundary params u R L) : edge u R L := by
    rcases h with ⟨hR, hL, hzero, hinner, hpotInner, hpotOuter, hsphere,
      hbalance, hjump, hstar, hlt, hderiv⟩
    exact ⟨hR, hL, hzero, hinner, hpotInner, hpotOuter, hsphere,
      hbalance, hjump, hstar, hlt, hderiv⟩
  constructor
  · intro u hweak hu hp
    rcases hweak with ⟨f, hf, hnn, hae⟩
    let w : TfcTf000.RadialBoundary.WeakRadialWitness u := ⟨f, hf, hnn, hae⟩
    obtain ⟨R, L, h⟩ := TfcTf000.RadialBoundary.WeakRadialWitness.original_jump_boundary
      (params := params) (u := u) w ((hground u).mpr hu) hp
    exact ⟨R, L, hEdge u R L h⟩
  · intro u hu hp
    obtain ⟨v, hv, heq, R, L, h⟩ :=
      TfcTf000.OriginalSymmetry.original_ground_has_translated_jump_boundary
        (params := params) (u := u) ((hground u).mpr hu) hp
    exact ⟨v, (hground v).mp hv, heq, R, L, hEdge v R L h⟩
