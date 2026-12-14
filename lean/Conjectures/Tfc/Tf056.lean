import Mathlib
import Conjectures.Tfc.Tf037

-- Uses the sector theorem of ZhiliZeng6648 at public commit 2cb90c4b3f10db03b8c3a2040f82e9f973fe7960.

theorem Conjectures.Tfc.Tf056 : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) (B : ℕ) =>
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
      ∃ f : Fin B → X → ℝ, ∀ u : X → ℝ, ground u → ∃ (i : Fin B) (z : X), ∀ᵐ x ∂MeasureTheory.volume, u x = f i (x-z);
    ∀ (N : ℕ) (p a b : ℝ), 2 ≤ N → 1 < p → p < 2 → 0 < a → a ≤ b → ∃ (c : ℝ) (B : ℕ), 0 < c ∧ c < min (N : ℝ) ((N : ℝ)*(p-1)) ∧ 0 < B ∧ ∀ α t : ℝ, 0 < α → α < c → a ≤ t → t ≤ b → target N α p (p*(2+α*t)) B) := by
  intro target N p a b hN hp1 hp2 ha _
  have hN₁ : 1 ≤ N := by omega
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let M : ℝ := min 2 (min (N : ℝ) ((N : ℝ) * (p - 1)))
  have hM : 0 < M := lt_min (by norm_num) (lt_min hNpos (by positivity))
  have hcBound : M / 2 < min (N : ℝ) ((N : ℝ) * (p - 1)) :=
    (half_lt_self hM).trans_le (min_le_right _ _)
  refine ⟨M / 2, 1, half_pos hM, hcBound, by norm_num, ?_⟩
  intro α t hα hαhalf ht _
  have hαM : α < M := hαhalf.trans (half_lt_self hM)
  have hα₂ : α < 2 := (lt_min_iff.mp hαM).1
  have hαN : α < (N : ℝ) := (lt_min_iff.mp (lt_min_iff.mp hαM).2).1
  have hαp : α < (N : ℝ) * (p - 1) := (lt_min_iff.mp (lt_min_iff.mp hαM).2).2
  have hpadm : ((N : ℝ) + α) / (N : ℝ) < p :=
    (div_lt_iff₀ hNpos).mpr (by nlinarith only [hαp])
  have hp : 0 < p := by linarith
  have htpos : 0 < t := ha.trans_le ht
  have hqlo : 2 * p ≤ p * (2 + α * t) := by
    nlinarith only [mul_nonneg hp.le (mul_nonneg hα.le htpos.le)]
  have hqadm : 2 * (N : ℝ) * p / ((N : ℝ) + α) < 2 * p := by
    apply (div_lt_iff₀ (add_pos hNpos hα)).mpr
    nlinarith only [mul_pos hp hα]
  obtain ⟨⟨u, hu⟩, uniq⟩ :=
    N37Spec.sector ⟨hN₁, hα, hαN, hpadm, hqadm.trans_le hqlo⟩
      (lt_min hα₂ hαN) hp2
  refine ⟨fun _ => u, ?_⟩
  intro v hv
  obtain ⟨z, hz⟩ := uniq v u hv hu
  exact ⟨0, z, hz⟩
