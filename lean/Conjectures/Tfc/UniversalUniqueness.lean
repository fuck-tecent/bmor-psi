import Conjectures.Tfc.UniversalUniqueness.NightSector
import Conjectures.Tfc.UniversalUniqueness.NightSmall
import Conjectures.Tfc.UniversalUniqueness.NightNorth
import Conjectures.Tfc.UniversalUniqueness.NightHigh
import Conjectures.Tfc.UniversalUniqueness.NightNewton5
import Conjectures.Tfc.UniversalUniqueness.NightFrac6

-- Combine the radial and sliding arguments, with translations in the original variables.
theorem Conjectures.Tfc.UniversalUniqueness : (by
    classical
    exact
    ∀ (N : ℕ) (α p q : ℝ),
      0 < N → 0 < α → α < (N : ℝ) → 1 + α / (N : ℝ) < p →
      2 * (N : ℝ) * p / ((N : ℝ) + α) < q →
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
    ∀ u v : X → ℝ, ground u → ground v →
      ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a)) := by
  classical
  intro N α p q hN hα hαN hlow hl X K potential D C E P admissible ground u v hu hv
  let a : TfcTf000.Parameters := ⟨N, α, p, q⟩
  have hlow' : ((N : ℝ) + α) / (N : ℝ) < p := by
    rw [add_div, div_self (hα.trans hαN).ne']
    exact hlow
  have ha : a.IsAdmissible := ⟨hN, hα, hαN, hlow', hl⟩
  have gu : TfcTf000.IsGroundState a u := Slide015.raw_to_ground ha hu
  have gv : TfcTf000.IsGroundState a v := Slide015.raw_to_ground ha hv
  have dim (h : 2 ≤ α) : 3 ≤ N := by
    have t : (2:ℝ) < (N:ℝ) := h.trans_lt hαN
    have : 2 < N := by exact_mod_cast t
    omega
  rcases lt_trichotomy α 2 with h|h|h
  · rcases lt_trichotomy p 2 with hp|hp|hp
    · exact N37Spec.full (N:=N) (a:=α) (p:=p) (q:=q) ha (lt_min h hαN) hp u v hu hv
    · rcases lt_or_ge q 4 with hq|hq
      · have lo : 4 * (N:ℝ) / ((N:ℝ)+α) < q := by
          rw [hp,show 2*(N:ℝ)*2=4*(N:ℝ) by ring] at hl
          exact hl
        exact TfcTf000.P2Fractional.original_fractional_p2_groundStateUniqueness
          (params:=a) ⟨hN,hα,h,hαN,hp,lo,hq⟩ u v gu gv
      exact TfcTf000.P2Mass.original_p2_groundStateUniqueness (params:=a) hp hq u v gu gv
    · rcases le_total q (2*p) with hq|hq
      · exact Conjectures.Tfc.NightSector N α p q hN hα hαN hlow hl h hp hq u v hu hv
      exact TF19.translated gu gv hp hq
  · exact TfcTf000.NewtonUniqueness.groundStateUniqueness (params:=a) (dim h.ge) h u v gu gv
  · rcases lt_or_ge p 2 with hp|hp
    · exact Conjectures.Tfc.Tf015 N α p q (dim h.le) h hαN hlow hp hl u v hu hv
    exact NorthSlide016.highOrder N α p q (dim h.le) h hαN hp hl u v hu hv
