import Mathlib
import Conjectures.Tfc.Tf003.AllGroundNearN
import Conjectures.Tfc.Tf003.EndpointRadiusLimits
import Conjectures.Tfc.Tf003.EndpointProfileCapture

open MeasureTheory Filter
open scoped ENNReal Topology
open TfcTf000 TfcTf000.Endpoint TfcTf000.RadialBoundary

-- The original TFC reference establishes this mathematical scope on version 4.32.1.
-- This target transports the exact statement to the published 4.36.0 modules.
theorem Conjectures.Tfc.Tf003 : (by
    classical
    exact
    ∀ (N:ℕ) (p q:ℝ), 1≤N → 2<p → p<q →
    let X := EuclideanSpace ℝ (Fin N);
    let n:ℝ := N;
    let G : ℝ → ℝ → ℝ → (X→ℝ) → Prop := fun α p q =>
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
      ground;
    let wit := fun (u:X→ℝ) (f:ℝ→ℝ) => AntitoneOn f (Set.Ioi 0) ∧
      (∀ r:ℝ,0<r → 0≤f r) ∧ u =ᵐ[MeasureTheory.volume] (fun x => f ‖x‖);
    let rad := fun f:ℝ→ℝ => sSup {r:ℝ | 0<r ∧ 0<f r};
    let L := (q*(p-2)/(2*(q-p)))^(1/(q-2));
    let volB := (MeasureTheory.volume:MeasureTheory.Measure X).real (Metric.ball 0 1);
    let ball := (Metric.ball (0:X) 1).indicator (fun _ => (1:ℝ));
    let prof := fun (u:X→ℝ) (f:ℝ→ℝ) (x:X) => u (rad f • x)/L;
    let riesz := fun α:ℝ => Real.Gamma ((n-α)/2)/(Real.pi^(n/2)*(2:ℝ)^α*Real.Gamma (α/2));
    (∃ d > (0:ℝ), ∀ δ:ℝ, 0<δ → δ≤d → ∀ u v:X→ℝ,
      G (n-δ) p q u → G (n-δ) p q v → ∃ a:X, u =ᵐ[MeasureTheory.volume] (fun x => v (x-a))) ∧
    ∀ (ι:Type*) (l:Filter ι) (δ:ι→ℝ) (u:ι→X→ℝ) (f:ι→ℝ→ℝ),
      (∀ i, wit (u i) (f i)) → Filter.Tendsto δ l (nhds 0) →
      (∀ᶠ i in l, 0<δ i) → (∀ᶠ i in l, G (n-δ i) p q (u i)) →
      (Filter.Tendsto (fun i => riesz (n-δ i)*(rad (f i))^(n-δ i)) l
        (nhds ((L^(2-p)+L^(q-p))/(L^p*volB)))) ∧
      Filter.Tendsto (fun i => rad (f i)) l (nhds 0) ∧
      Filter.Tendsto (fun i => MeasureTheory.lpNorm (fun x => prof (u i) (f i) x-ball x) ⊤ MeasureTheory.volume) l (nhds 0) ∧
      ((∀ᶠ i in l, 0<δ i ∧ δ i≤n*(q-p)/(2*q)) →
        Filter.Tendsto (fun i => MeasureTheory.lpNorm (fun x => prof (u i) (f i) x-ball x) 2 MeasureTheory.volume) l (nhds 0) ∧
        Filter.Tendsto (fun i => MeasureTheory.lpNorm (fun x => prof (u i) (f i) x-ball x) (ENNReal.ofReal q) MeasureTheory.volume) l (nhds 0))) := by
  intro N p q hN hp hpq X n G wit rad L volB ball prof riesz
  have ground (δ : ℝ) (u : X → ℝ) :
      G (n-δ) p q u ↔ IsGroundState (nearNParameters N p q δ) u := by rfl
  constructor
  · obtain ⟨d,hd,h⟩ := AllGround.nearN_groundStateUniqueness hN hp hpq
    refine ⟨d,hd,?_⟩
    intro δ hδ hδd u v hu hv
    exact h δ hδ hδd u v ((ground δ u).mp hu) ((ground δ v).mp hv)
  · intro ι l δ u f hf hδ hpos hG
    let w : ∀ i, WeakRadialWitness (u i) := fun i =>
      ⟨f i, (hf i).1, (hf i).2.1, (hf i).2.2⟩
    have hu := hG.mono fun i h => (ground (δ i) (u i)).mp h
    refine ⟨?_,?_,?_,?_⟩
    · exact all_radial_ground_riesz_radius_power_tendsto hN hp hpq δ u w hδ hpos hu
    · exact all_radial_ground_supportRadius_tendsto_zero hN hp hpq δ u w hδ hpos hu
    · exact all_radial_ground_profile_top_tendsto_zero hN hp hpq δ u w hδ hpos hu
    · intro hr
      exact all_radial_ground_profile_lpNorm_tendsto_zero hN hp hpq δ u w hδ hr hu
