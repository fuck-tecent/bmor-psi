import Conjectures.Tfc.Tf009.P2NearNewtonUniqueness

theorem Conjectures.Tfc.Tf009 : (by
    classical
    exact
    ∀ (N:ℕ) (q:ℝ), 3≤N → 4*(N:ℝ)/((N:ℝ)+2)<q → q<4 → ∃ ε > (0:ℝ), ∀ α : ℝ, |α-2|<ε → let p : ℝ := 2;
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
  classical
  intro N q hN hLower hUpper
  exact TfcTf000.P2NearNewtonUniqueness.near_newton_groundStateUniqueness hN hLower hUpper
