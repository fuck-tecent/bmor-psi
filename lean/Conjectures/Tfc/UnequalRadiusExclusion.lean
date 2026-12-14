import Mathlib
import Conjectures.Tfc.UnequalRadiusExclusion.SlopeComparison

open MeasureTheory

-- At these parameters the pressure bound holds with equality.
-- The volume of the positivity set is invariant under the translation.
set_option maxHeartbeats 2000000 in
theorem Conjectures.Tfc.UnequalRadiusExclusion : (by
    classical
    exact
    let N : ℕ := 3;
    let α : ℝ := 1;
    let p : ℝ := 6;
    let q : ℝ := 10;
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
    let occupies : (X → ℝ) → X → ℝ → Prop := fun u c R =>
      0 < R ∧ (∀ᵐ x ∂MeasureTheory.volume, (0 < u x) ↔ ‖x-c‖ < R);
    ∀ (u v : X → ℝ) (c d : X) (R S : ℝ),
      ground u → ground v → occupies u c R → occupies v d S → R = S) := by
  classical
  intro N α p q X K potential D C E P admissible ground occupies u v c d R S hu hv huc hvd
  let par : TfcTf000.Parameters := ⟨N, α, p, q⟩
  have hpar : par.IsAdmissible := by
    norm_num [TfcTf000.Parameters.IsAdmissible, par, N, α, p, q]
  have hp : 2 < par.p := by norm_num [par, p]
  have hpressure : par.p * (2 - par.alpha / (par.N : ℝ)) ≤ par.q := by
    norm_num [par, N, α, p, q]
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
  obtain ⟨a, he⟩ := TFRadius21.unique (hg u hu) (hg v hv) hp hpressure
  have heq : ∀ᵐ x ∂volume, u x = v (x-a) := he
  have shift (b : X) : MeasurePreserving (fun x : X => x - b) volume volume :=
    measurePreserving_sub_right volume b
  have hright : ∀ᵐ x ∂volume, 0 < v (x-a) ↔ ‖(x-a)-d‖ < S :=
    (shift a).quasiMeasurePreserving.ae hvd.2
  have hsets : (fun x : X => x-c) ⁻¹' Metric.ball (0 : X) R =ᵐ[volume]
      (fun x : X => (x-a)-d) ⁻¹' Metric.ball (0 : X) S := by
    filter_upwards [huc.2, hright, heq] with x hx hy hxy
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [← hx, ← hy, hxy]
  have hvol : volume (Metric.ball (0 : X) R) = volume (Metric.ball (0 : X) S) := by
    have hcomp : MeasurePreserving (fun x : X => (x-a)-d) volume volume :=
      (shift d).comp (shift a)
    exact ((shift c).measure_preimage measurableSet_ball.nullMeasurableSet).symm.trans
      ((measure_congr hsets).trans (hcomp.measure_preimage measurableSet_ball.nullMeasurableSet))
  have hreal : (TfcTf000.lebesgue N).real (Metric.ball (0 : X) R) =
      (TfcTf000.lebesgue N).real (Metric.ball (0 : X) S) := congrArg ENNReal.toReal hvol
  rw [TfcTf000.P2Mass.ball_real_mass (N := N) huc.1,
      TfcTf000.P2Mass.ball_real_mass (N := N) hvd.1] at hreal
  have hpow := mul_right_cancel₀ (TfcTf000.P2Mass.unitBallMass_pos N).ne' hreal
  have hN : N ≠ 0 := by norm_num [N]
  exact (pow_left_inj₀ huc.1.le hvd.1.le hN).mp hpow
