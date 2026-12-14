import Mathlib
import Conjectures.Tfc.Tf019Part02.SlopeComparison

-- TF19Comparison.unique applies in every dimension. Use its full range of exponents.
set_option maxHeartbeats 1800000 in
theorem Conjectures.Tfc.Tf019Part02 : (by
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
    ∀ (N : ℕ) (α p : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) → 2 < p → ∃ d : ℝ, 0 < d ∧ d < 2*p-(2 * (N : ℝ) * p / ((N : ℝ) + α)) ∧ ∀ q : ℝ, 2*p-d < q → q ≤ 2*p → target N α p q) := by
  classical
  intro target N α p hN hα hband hp
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have ha : α < (N : ℝ) := lt_of_lt_of_le hband (min_le_right _ _)
  have hsum : 0 < (N : ℝ) + α := add_pos hn hα
  have hp0 : 0 < p := by linarith
  let d : ℝ := p * α / (N : ℝ)
  have hd : 0 < d := div_pos (mul_pos hp0 hα) hn
  have hgap : d < 2*p - 2*(N : ℝ)*p/((N : ℝ)+α) := by
    have hstrict : 0 < α * ((N : ℝ) - α) :=
      mul_pos hα (sub_pos.mpr ha)
    unfold d
    field_simp
    linarith only [hstrict]
  refine ⟨d, hd, hgap, ?_⟩
  intro q hq _hq'
  have hpressure : p*(2-α/(N : ℝ)) ≤ q := by
    rw [show p*(2-α/(N : ℝ)) = 2*p-d by unfold d; ring]
    exact hq.le
  let par : TfcTf000.Parameters := ⟨N, α, p, q⟩
  have hpar : par.IsAdmissible := by
    refine ⟨hN, hα, ha, ?_, ?_⟩
    · change ((N : ℝ)+α)/(N : ℝ) < p
      exact lt_trans ((div_lt_iff₀ hn).mpr (show (N : ℝ)+α < 2*N by linarith)) hp
    · change 2*(N : ℝ)*p/((N : ℝ)+α) < q
      linarith only [hgap, hq]
  unfold target
  intro X K potential D C E P admissible ground u v hu hv
  -- Convert the two minimizers to the library's variational formulation.
  have hP (w : X → ℝ) : TfcTf000.pohozaev par w = P w := by
    rw [TfcTf000.pohozaev_eq_localEnergy]
    rfl
  have hc (w : X → ℝ) : TfcTf000.IsPohozaevCompetitor par w ↔ admissible w := by
    unfold TfcTf000.IsPohozaevCompetitor
    rw [hP]
    exact ⟨fun ⟨⟨a,b⟩,c,e⟩ => ⟨a,b,c,e⟩, fun ⟨a,b,c,e⟩ => ⟨⟨a,b⟩,c,e⟩⟩
  have hg (w : X → ℝ) (hw : ground w) : TfcTf000.IsGroundState par w := by
    have hwc := (hc w).mpr hw.1
    exact ⟨hpar, ⟨hwc.1, hw.2.1, hwc.2.1, hw.2.2.1⟩, hwc,
      fun j hj => hw.2.2.2 j ((hc j).mp hj)⟩
  exact TF19Comparison.unique (hg u hu) (hg v hv) hp hpressure
