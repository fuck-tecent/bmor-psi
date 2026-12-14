import Mathlib
import Conjectures.Tfc.Tf002.NewtonUniqueness

open MeasureTheory
open scoped ENNReal

-- The mathematical proof is the original TFC project's full Newton-sector result,
-- released in the Goldbach Proofs Apache-2.0 reference archive at commit
-- 243c7a8980cd5688cb28803d8a461ec88d290945. This submission ports it
-- to toolchain 4.36.0 and transports both uniqueness conclusions to the task.
theorem Conjectures.Tfc.Tf002 : (by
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
    3≤N → α=2 → unique ∧ cen) := by
  intro N α p q X n adm k V A B D E P space nz sol feasible ground equiv unique rad cen hN ha
  let params : TfcTf000.Parameters := ⟨N,α,p,q⟩
  have H : TfcTf000.GroundStateUniqueness params :=
    TfcTf000.NewtonUniqueness.groundStateUniqueness hN ha
  have R : TfcTf000.RadialGroundStateUniqueness params :=
    TfcTf000.NewtonUniqueness.radialGroundStateUniqueness hN ha
  exact ⟨H,R⟩
