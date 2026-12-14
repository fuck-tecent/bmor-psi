import Conjectures.Tfc.Tf076
import Conjectures.Tfc.Tf000.OriginalRearrangement
import Conjectures.Tfc.Tf004.SolutionRegularity

namespace Q4GroundComp

open MeasureTheory Set TfcRoute251 TfcTf000
open scoped ENNReal

private lemma ground_bridge (u : X3 → ℝ) :
    IsGroundState Tf076GroundEmbed.params u ↔ groundFun u := by
  constructor
  · rintro ⟨_, hs, hc, hm⟩
    exact ⟨(Tf076GroundEmbed.admissible_iff _).mp hc, hs.2.1, hs.2.2.2,
      fun w hw => hm _ ((Tf076GroundEmbed.admissible_iff _).mpr hw)⟩
  · intro h
    exact ⟨Tf076GroundEmbed.params_ok, ⟨⟨h.1.1, h.1.2.1⟩, h.2.1, h.1.2.2.1, h.2.2.1⟩,
      (Tf076GroundEmbed.admissible_iff _).mpr h.1,
      fun w hw => h.2.2.2 w ((Tf076GroundEmbed.admissible_iff _).mp hw)⟩

private lemma bounded_center {u : X3 → ℝ} (hu : MemLp u ∞ volume)
    {f : ℝ → ℝ} (hf : AntitoneOn f (Ioi 0)) (he : ∀ x : X3, x ≠ 0 → u x = f ‖x‖) :
    decFun 0 u := by
  have ht : eLpNorm u ∞ volume < ∞ := hu
  rw [eLpNorm_exponent_top hu.aestronglyMeasurable] at ht
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp ht
  let g (r : ℝ) := if r ≤ 0 then (C : ℝ) else min (C : ℝ) (f r)
  refine ⟨g, ?_, ?_⟩
  · intro a ha b hb hab
    by_cases haz : a ≤ 0
    · by_cases hbz : b ≤ 0 <;> simp [g, haz, hbz]
    · have hbz : ¬ b ≤ 0 := by linarith
      simpa [g, haz, hbz] using min_le_min_left (C : ℝ) (hf (lt_of_not_ge haz) (lt_of_not_ge hbz) hab)
  · filter_upwards [hC, volume.ae_ne (0 : X3)] with x hx hxn
    have hpos := norm_pos_iff.mpr hxn
    have hle : u x ≤ C := (le_abs_self _).trans (show |u x| ≤ C from hx)
    simp [g, sub_zero, not_le_of_gt hpos, ← he x hxn, min_eq_right hle]

private lemma can_center (u : X3 → ℝ) (hu : groundFun u) :
    ∃ v : X3 → ℝ, groundFun v ∧ decFun 0 v ∧ ∃ a : X3, ∀ᵐ x ∂volume, u x = v (x - a) := by
  have horg := (ground_bridge u).2 hu
  obtain ⟨hw, hrep, a, ha⟩ := OriginalRearrangement.original_ground_rearrangement horg
  obtain ⟨f, hf, _, hpoint⟩ := hrep.target_radial
  exact ⟨_, (ground_bridge _).1 hw,
    bounded_center (hw.isSolution.memLp_top Tf076GroundEmbed.params_ok) hf hpoint, a, ha⟩

private lemma centered_eq_star {u : X3 → ℝ} (hu : groundFun u) (hd : decFun 0 u) :
    u =ᵐ[volume] fun x => Tf076GroundEmbed.amplitude Route255Cert.cStar x ^ 2 := by
  obtain ⟨c, hlegal, hem, hA⟩ := Tf076GroundEmbed.ground_legal hu hd
  have hE : TfcRoute251.EFun u = Tf076GroundEmbed.minimumEnergy :=
    Tf076GroundEmbed.ground_eq_minimum hu
  have hA_le : Route256Part02Helpers.AFun c ≤ 250 * Real.pi ^ 2 * (41827 / 1000000) := by
    rw [hA, hE]; exact Tf076RefBoost.minimumEnergy_le_41827
  have hc : c ∈ Tf076GroundEmbed.candSet := Tf076GroundEmbed.mem_candSet_of_legal hlegal hA_le
  have hc_eq : c = Route255Cert.cStar := Tf076.minSet_eq_cStar c hc
  subst hc_eq
  exact Tf076GroundEmbed.ground_eq_reconstruction hu Route255Cert.cStar hem

private lemma ae_shift {p : X3 → Prop} (a : X3) (hp : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ x ∂volume, p (x - a) := by
  simpa [sub_eq_add_neg] using
    (measurePreserving_add_right (volume : Measure X3) (-a)).quasiMeasurePreserving.ae hp

end Q4GroundComp

theorem Conjectures.Tfc.Q4GroundComparison : (by
    classical
    exact
    let N : ℕ := 3;
    let α : ℝ := 1;
    let p : ℝ := 3/2;
    let q : ℝ := 4;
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
  intro N α p q X K potential D C E P admissible ground u v hu hv
  obtain ⟨w, hw, hdw, a, ha⟩ := Q4GroundComp.can_center u hu
  obtain ⟨z, hz, hdz, b, hb⟩ := Q4GroundComp.can_center v hv
  have hwz : w =ᵐ[MeasureTheory.volume] z :=
    (Q4GroundComp.centered_eq_star hw hdw).trans (Q4GroundComp.centered_eq_star hz hdz).symm
  refine ⟨a - b, ?_⟩
  filter_upwards [ha, Q4GroundComp.ae_shift a hwz, Q4GroundComp.ae_shift (a - b) hb] with x hx ex bx
  rw [hx, ex, bx]
  congr 1
  abel
