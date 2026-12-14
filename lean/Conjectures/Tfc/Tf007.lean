import Conjectures.Tfc.Tf007.NewtonKernelIntegral

theorem Conjectures.Tfc.Tf007 : (by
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
    let jump : ℝ := (q*(p-2)/(2*(q-p)))^(1/(q-2));
    let density := fun (l t : ℝ) => (Function.invFunOn b (Set.Ici l) t)^p;
    let reaction := fun t : ℝ => if p<2 then density 0 t else if p=2
      then ((max (t-1) 0)^(q-2)⁻¹)^(2:ℕ) else density jump t;
    let decay := fun (Z : ℝ → ℝ) =>
      let z := fun r => Z |r|;
      let m := n-2;
      ContDiff ℝ 2 (fun x:X => Z ‖x‖) ∧ deriv z 0=0 ∧
        ∃ C:ℝ, 0≤C ∧ ∀ r≥0, (1+r)^m*|Z r| ≤ C ∧
          (1+r)^(m+1)*|deriv z r| ≤ C ∧ (1+r)^(m+2)*|deriv (deriv z) r| ≤ C;
    let zero := fun Z : ℝ → ℝ =>
      (∀ r≥0, Z r=0) ∧ (fun x:X => Z ‖x‖)=(fun _ => 0);
    ∀ u : X → ℝ, ground u → 3≤N → α=2 → weak u → p<2 →
    (∀ (theta : Metric.sphere (0:X) 1) (Z : ℝ → ℝ), decay Z →
      (∀ r > (0:ℝ), let z := fun s => Z |s|;
        deriv (deriv z) r + (n-1)*deriv z r/r +
        deriv reaction (V u (r • theta.val))*z r=0) → zero Z) ∧
    (∀ (sigma : ℝ) (Z : ℝ → ℝ), 0<sigma → sigma<n-2 →
      n < sigma+(n-2)*(p/(2-p)-1) → ContinuousOn Z (Set.Ici 0) →
      (∃ C:ℝ, 0≤C ∧ ∀ r≥0, (1+r)^sigma*|Z r| ≤ C) →
      (∀ x:X, Z ‖x‖ = ∫ y:X, (if x-y=0 then 0 else
        Real.Gamma ((n-2)/2)/(Real.pi^(n/2)*(2:ℝ)^(2:ℝ)*Real.Gamma ((2:ℝ)/2))*
        ‖x-y‖^((2:ℝ)-n)) * (deriv reaction (V u y)*Z ‖y‖)) → zero Z)) := by
  classical
  intro N α p q X n adm k V A B D E P space nz sol feasible ground equiv weak b jump density reaction decay zero
  intro u hu hN hα hw hp
  let params : TfcTf000.Parameters := ⟨N, α, p, q⟩
  have hg : TfcTf000.IsGroundState params u := hu
  obtain ⟨f, hf, hnonneg, heq⟩ := hw
  let w : TfcTf000.RadialBoundary.WeakRadialWitness u := ⟨f, hf, hnonneg, heq⟩
  constructor
  · intro theta Z hZ hODE
    have hspace : TfcTf000.NewtonKernelSpaces.OriginalRadialVariation N (n-2) Z :=
      ⟨hZ.1, hZ.2.1, hZ.2.2⟩
    have hz := TfcTf000.NewtonKernelDifferential.ground_original_radial_jacobi_kernel_trivial
      (params := params) hg hN hα w hp theta hspace hODE
    exact ⟨hz, funext (fun x => hz ‖x‖ (norm_nonneg x))⟩
  · intro sigma Z hs hm hgamma hc hbound hInt
    have hspace : TfcTf000.NewtonKernelSpaces.WeightedContinuousVariation sigma Z := ⟨hc, hbound⟩
    have hz := TfcTf000.NewtonKernelIntegral.ground_integral_kernel_trivial
      (params := params) hg hN hα w hp hs hm hgamma hspace hInt
    exact ⟨hz, funext (fun x => hz ‖x‖ (norm_nonneg x))⟩
