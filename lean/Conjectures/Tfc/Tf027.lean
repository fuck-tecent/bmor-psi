import Mathlib
import Conjectures.Tfc.Tf027.AlphaZeroStrongNorm
import Conjectures.Tfc.Tf027.AlphaZeroCriticalSeparation

open MeasureTheory Filter
open scoped ENNReal Topology
open TfcTf000 TfcTf000.AlphaZero TfcTf000.RadialBoundary

-- The original TFC reference establishes this mathematical scope on version 4.32.1.
-- This target transports the exact statement to the published 4.36.0 modules.

theorem Conjectures.Tfc.Tf027 : (by
    classical
    exact
    ∀ (N:ℕ) (p:ℝ), 1≤N → 1<p →
    let X := EuclideanSpace ℝ (Fin N);
    let G : ℝ → ℝ → (X → ℝ) → Prop := fun α q =>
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
    let weak := fun u : X → ℝ => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ioi 0) ∧
      (∀ r : ℝ, 0 < r → 0 ≤ f r) ∧ u =ᵐ[MeasureTheory.volume] (fun x => f ‖x‖);

    let normed := fun (q : ℝ) (u : X → ℝ) (x : X) =>
      let A : ℝ := ∫ y : X, |u y|^(2:ℕ);
      let B : ℝ := ∫ y : X, |u y|^q;
      let c := (A/B)^(q-2)⁻¹;
      let r := (c^(2:ℕ)*A)^((N:ℝ)⁻¹);
      c * u ((r⁻¹)⁻¹ • x);
    let unitVol : ℝ := (MeasureTheory.volume : MeasureTheory.Measure X).real (Metric.ball (0:X) 1);
    let ball : X → ℝ := (Metric.ball (0:X) ((1/unitVol)^((N:ℝ)⁻¹))).indicator (fun _ => 1);
    (∀ (ι : Type*) (l : Filter ι) (q : ℝ), 2*p<q →
      ∀ (α : ι → ℝ) (u : ι → X → ℝ), Filter.Tendsto α l (nhds 0) →
      (∀ i, G (α i) q (u i)) → ∃ v : ι → X → ℝ,
      (∀ i, G (α i) q (v i) ∧ (∃ a : X, u i =ᵐ[MeasureTheory.volume] (fun x => v i (x-a))) ∧ weak (v i)) ∧
      Filter.Tendsto (fun i => MeasureTheory.eLpNorm (normed q (v i)-ball) 2 MeasureTheory.volume) l (nhds 0) ∧
      Filter.Tendsto (fun i => MeasureTheory.eLpNorm (normed q (v i)-ball) (ENNReal.ofReal q) MeasureTheory.volume) l (nhds 0)) ∧
    (∃ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ (α:ℝ) (u:X→ℝ), 0<α → α<δ → G α (2*p) u →
      ENNReal.ofReal ε ≤ MeasureTheory.eLpNorm ((fun x => |normed (2*p) u x|^p) - ball) 2 MeasureTheory.volume)) := by
  intro N p hN hp X G weak normed unitVol ball
  have ground (α q : ℝ) (u : X → ℝ) :
      G α q u ↔ IsGroundState (zeroParameters N p q α) u := by
    rfl
  have wit (u : X → ℝ) : weak u ↔ Nonempty (WeakRadialWitness u) := by
    constructor
    · rintro ⟨f, hanti, hnn, hae⟩
      exact ⟨⟨f, hanti, hnn, hae⟩⟩
    · rintro ⟨w⟩
      exact ⟨w.radial, w.antitone, w.nonnegative, w.ae_eq⟩
  have hnorm (α q : ℝ) (u : X → ℝ) :
      normed q u = (fun x => normalizedProfile (zeroParameters N p q α) u x) := by
    rfl
  have hball : ball = ballTrial N := by
    rfl
  constructor
  · intro ι l q hq α u hα hG
    have hG' : ∀ i, IsGroundState (zeroParameters N p q (α i)) (u i) :=
      fun i => (ground (α i) q (u i)).mp (hG i)
    obtain ⟨v, hv, h2, hq2⟩ :=
      every_original_ground_family_strict_strong_limit hN hp hq hα hG'
    refine ⟨v, ?_, ?_, ?_⟩
    · intro i
      exact ⟨(ground (α i) q (v i)).mpr (hv i).1, (hv i).2.1, (wit (v i)).mpr (hv i).2.2⟩
    · rw [hball]
      refine h2.congr' ?_
      filter_upwards with i
      rw [hnorm (α i) q (v i)]
      rfl
    · rw [hball]
      refine hq2.congr' ?_
      filter_upwards with i
      rw [hnorm (α i) q (v i)]
      rfl
  · obtain ⟨ε, hε, δ, hδ, hsep⟩ :=
      every_original_critical_ground_uniform_density_separation hN hp
    refine ⟨ε, hε, δ, hδ, ?_⟩
    intro α u hpos hsmall hG
    rw [hball]
    have hgoal : ((fun x : X => |normed (2 * p) u x| ^ p) - ballTrial N) =
        (absPow (N := N) p (normalizedProfile (zeroParameters N p (2 * p) α) u) - ballTrial N) := by
      funext x
      simp only [Pi.sub_apply, hnorm α (2 * p) u, absPow]
    rw [hgoal]
    exact hsep α u hpos hsmall ((ground α (2 * p) u).mp hG)
