import Conjectures.Tfc.Tf030.Existence


open MeasureTheory Metric Set Function Filter Topology Real
open scoped ENNReal
open Tf030Proof Tf030Proof.Height030

theorem Conjectures.Tfc.Tf030 : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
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
      (∃ u : X → ℝ, ground u) ∧ (∀ u v : X → ℝ, ground u → ground v → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a));
    ∀ q a₀ a₁ : ℝ, 4 < q → 0 < a₀ → a₀ ≤ a₁ → a₁ < 1/2 → ∃ b : ℝ, 0 < b ∧ ∀ a e : ℝ, a₀ ≤ a → a ≤ a₁ → 0 < e → e < b → let α := 2-e; let p := 2-a*e; 0 < α ∧ α < 2 ∧ 1+α/2 < p ∧ 4*p/(2+α) < q ∧ target 2 α p q) := by
  have hpre : PrefixResult := @prefix_bounds
  have hstrict : StrictCostResult := @strict_cost
  have hact : ActResult := @energy_concave
  intro target q a₀ a₁ hq h₀ h₁ h₂
  have hs : Sector q a₀ a₁ := ⟨hq,h₀,h₁,h₂⟩
  obtain ⟨b,hb,h⟩ := sector_unique hpre hstrict hact hs
  refine ⟨b,hb,?_⟩
  intro a e ha ha' he he'
  obtain ⟨hcut,hu⟩ := h a e ha ha' he he'
  obtain ⟨_,_,hα,hα',hp,hq'⟩ := hs.zone ha ha' he hcut
  refine ⟨hα,hα',hp,hq',?_⟩
  have hw := Height036.Strict.global_step (N:=2) (α:=2-2*(e/2)) (p:=2-a*e) (q:=q)
    (@Direct057.ground_exists) (hs.admissible ha ha' he hcut) hu
  rw [show (2:ℝ)-2*(e/2)=2-e by ring] at hw
  exact hw
