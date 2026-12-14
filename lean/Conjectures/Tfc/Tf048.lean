import Mathlib
import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf004.SolutionRegularity

-- The test regularity in this statement is analyticity. The distinction
-- between top and infinite differentiability is also used in Tf011.
-- Tf000 gives a center on the open ray. The bound from Tf004 allows us
-- to extend the decreasing profile to radius zero.

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Tfc048Proof

private theorem test_zero {N : ℕ} [Nonempty (Fin N)]
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hd : ContDiff ℝ ⊤ φ)
    (hc : HasCompactSupport φ) : φ = 0 := by
  have hA : AnalyticOnNhd ℝ φ Set.univ := contDiff_omega_iff_analyticOnNhd.mp hd
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem (tsupport φ)).mp hc.isCompact.ne_univ
  have he : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [hc.isCompact.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hA.eq_of_eventuallyEq analyticOnNhd_const he

private theorem centered {params : TfcTf000.Parameters} {u : TfcTf000.Profile params.N}
    (hu : TfcTf000.IsGroundState params u) :
    ∃ a : TfcTf000.Space params.N, ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧
      ∀ᵐ x ∂volume, u x = g ‖x-a‖ := by
  obtain ⟨a, f, hanti, _, hrad⟩ :=
    TfcTf000.OriginalSymmetry.original_ground_translated_weak_radial hu
  have hbound := ae_le_lpNorm_exponent_top (hu.isSolution.memLp_top hu.isAdmissible)
  let b := lpNorm u ∞ (TfcTf000.lebesgue params.N)
  let g := fun r : ℝ => if 0 < r then min b (f r) else b
  refine ⟨a, g, ?_, ?_⟩
  · intro r _ s _ hrs
    by_cases hr : 0 < r
    · have hs := hr.trans_le hrs
      simpa only [g, ite_eq_left hr, ite_eq_left hs] using
        (min_le_min le_rfl (hanti (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr hs) hrs) :
          min b (f s) ≤ min b (f r))
    · unfold g
      rw [ite_eq_right hr]
      split
      · exact min_le_left _ _
      · exact le_rfl
  · let _ : Nonempty (Fin params.N) := ⟨⟨0, hu.isAdmissible.1⟩⟩
    have hne : ∀ᵐ x ∂volume, x ≠ a := (volume : Measure (TfcTf000.Space params.N)).ae_ne a
    change ∀ᵐ x ∂TfcTf000.lebesgue params.N, u x = g ‖x - a‖
    filter_upwards [hrad, hbound, hne] with x hx hb hxa
    have hub : u x ≤ b := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb)
    have hr := norm_pos_iff.mpr (sub_ne_zero.mpr hxa)
    change u x = f ‖x - a‖ at hx
    simp only [g, ite_eq_left hr, ← hx, min_eq_right hub]

end Tfc048Proof

theorem Conjectures.Tfc.Tf048 : (by
    classical
    exact
    ∀ N : ℕ, 2 ≤ N → ∃ β : ℝ, 0 < β ∧ β ≤ min 2 ((N : ℝ)/3) ∧
    ∀ α : ℝ, 0 < α → α < β →
    let p := (4/3 : ℝ); let q := (4 : ℝ);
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
    let rad := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x-a‖;
    let dec := fun (a : X) (f : X → ℝ) =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂MeasureTheory.volume, f x = g ‖x-a‖;
    let Y := MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure X);
    ∀ u : X → ℝ, ground u →
      ∃ a : X, dec a u ∧
      let W := fun x => 2*(u x)^(2/3 : ℝ)/(1+4*(u x)^2);
      ∃ T : Y →L[ℝ] Y, T.toLinearMap.IsSymmetric ∧
        (∀ (φ : X → ℝ) (f : Y), ContDiff ℝ ⊤ φ → HasCompactSupport φ →
          (∀ᵐ x ∂MeasureTheory.volume, f x = φ x) →
          ∀ᵐ x ∂MeasureTheory.volume, (T f) x = Real.sqrt (W x) * ∫ y : X, K (x-y)*Real.sqrt (W y)*φ y) ∧
        (∀ f : Y, rad a (fun x => f x) → T f = f → f = 0)) := by
  classical
  intro N hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  refine ⟨min 2 ((N : ℝ)/3), lt_min (by norm_num) (by positivity), le_rfl, ?_⟩
  intro α hα hsmall p q X K potential D C E P admissible ground rad dec Y u hu
  let params : TfcTf000.Parameters := ⟨N, α, p, q⟩
  have hα' := lt_of_lt_of_le hsmall (min_le_right _ _)
  have hp : params.IsAdmissible := by
    refine ⟨by change 1 ≤ N; omega, hα, ?_, ?_, ?_⟩
    · change α < (N : ℝ)
      linarith
    · change ((N : ℝ) + α) / (N : ℝ) < 4/3
      apply (div_lt_iff₀ hNpos).2
      linarith
    · change 2 * (N : ℝ) * (4/3) / ((N : ℝ) + α) < 4
      apply (div_lt_iff₀ (add_pos hNpos hα)).2
      linarith
  have hcomp (w : X → ℝ) : TfcTf000.IsPohozaevCompetitor params w ↔ admissible w := by
    unfold TfcTf000.IsPohozaevCompetitor
    rw [TfcTf000.pohozaev_eq_localEnergy]
    exact and_assoc
  have hg : TfcTf000.IsGroundState params u := by
    refine ⟨hp, ⟨⟨hu.1.1, hu.1.2.1⟩, hu.2.1, hu.1.2.2.1, hu.2.2.1⟩,
      (hcomp u).mpr hu.1, fun w hw => ?_⟩
    exact hu.2.2.2 w ((hcomp w).mp hw)
  obtain ⟨a, g, hganti, hga⟩ := Tfc048Proof.centered hg
  refine ⟨a, ⟨g, hganti, hga⟩, ?_⟩
  intro W
  refine ⟨(0 : Y →L[ℝ] Y), ?_, ?_, ?_⟩
  · intro x y
    simp
  · intro φ f hd hc _
    let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have hz := Tfc048Proof.test_zero hd hc
    subst φ
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure X)] with x hx
    simp only [Pi.zero_apply, mul_zero, integral_zero]
    exact hx
  · intro f _ he
    exact he.symm
