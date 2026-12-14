import Conjectures.Tfc.Tf026.SecantContradiction
import Conjectures.Tfc.Tf014

open TfcTf000

theorem Conjectures.Tfc.Tf026 : (by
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
      ∀ u v : X → ℝ, ground u → ground v → ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a);
    ∀ (N : ℕ) (p : ℝ), 3 ≤ N → 1+2/(N : ℝ) < p → p < 2 → ∃ d : ℝ, 0 < d ∧ d < 2 ∧ ∀ α q : ℝ, 2-d < α → α ≤ 2 → (2 * (N : ℝ) * p / ((N : ℝ) + α)) < q → target N α p q) := by
  intro target N p hN hp_lo hp_hi
  obtain ⟨d, hd_pos, hd_lt2, hsector⟩ := TF026.sector_large_q_uniqueness hN hp_lo hp_hi
  refine ⟨min d 1, lt_min hd_pos zero_lt_one, (min_le_right d 1).trans_lt one_lt_two, ?_⟩
  intro α q hα_lo hα_hi hq_lo
  have hN1 : 1 ≤ N := by omega
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hα_pos : 0 < α := by
    have : min d 1 ≤ 1 := min_le_right d 1
    linarith
  have hα_ltN : α < (N : ℝ) := hα_hi.trans_lt hN2
  have hp_α : 1 + α / (N : ℝ) < p := by
    have hdiv : α / (N : ℝ) ≤ 2 / (N : ℝ) := div_le_div_of_nonneg_right hα_hi hNr.le
    linarith
  have hadm : Parameters.IsAdmissible ⟨N, α, p, q⟩ := by
    refine ⟨hN1, hα_pos, hα_ltN, ?_, hq_lo⟩
    change ((N : ℝ) + α) / (N : ℝ) < p
    rw [add_div, div_self hNr.ne']
    exact hp_α
  rcases hα_hi.eq_or_lt with rfl | hα_lt2
  · intro u v hu hv
    exact TF026.newton_ground_translationEquivalent (params := ⟨N, 2, p, q⟩)
      (Slide015.raw_to_ground hadm hu) (Slide015.raw_to_ground hadm hv) hN rfl hp_hi
  · by_cases hq_le : q ≤ 2 * p
    · exact Conjectures.Tfc.Tf014 N α p q hN1 hα_pos (lt_min hα_lt2 hα_ltN) hp_α hp_hi hq_lo hq_le
    · intro u v hu hv
      have hα_d : 2 - d < α := by
        have : min d 1 ≤ d := min_le_left d 1
        linarith
      exact hsector α q hα_d hα_lt2 (lt_of_not_ge hq_le) u v
        (Slide015.raw_to_ground hadm hu) (Slide015.raw_to_ground hadm hv)
