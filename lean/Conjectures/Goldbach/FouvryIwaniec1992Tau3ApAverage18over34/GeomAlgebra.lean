import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomDot
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomFricke

/-!
Adjointness and change of cusp. A Poincaré series need not itself have
finite support, but its product with a test is again a test.
-/

noncomputable section
namespace Dwork.Tau.Mean.Geom
open MeasureTheory
open scoped ComplexConjugate

variable {F G H : Point → ℂ}

theorem MatTest.of_support (hF : MatTest F) (hm : StronglyMeasurable G)
    (hs : ∀ w, G w ≠ 0 → F w ≠ 0) (B : ℝ) (hb : ∀ w, G w ≠ 0 → ‖G w‖ ≤ B) :
    MatTest G := by
  obtain ⟨C,hC,hc⟩ := hF.bounds
  refine ⟨hm,measure_ne_top_of_subset (s := Function.support F) (fun w => hs w) hF.finite, ?_⟩
  refine ⟨max B C,hC.trans (le_max_right _ _),fun w hw => ?_⟩
  obtain ⟨_,hu,hm'⟩ := hc w (hs w hw)
  exact ⟨(hb w hw).trans (le_max_left _ _), hu,fun i j => (hm' i j).trans (le_max_right _ _)⟩

private theorem distribute_sub (a b c : ℂ) : (a - b) * c = a * c - b * c := sub_mul a b c

theorem MatTest.sub_mul (hF : MatTest F) (hG : MatTest G) (c : ℂ) :
    MatTest (fun w => F w - c * G w) := by
  obtain ⟨A,hA,ha⟩ := hF.bounds
  obtain ⟨B,_,hb⟩ := hG.bounds
  obtain ⟨D,_,hD⟩ := hF.uniform
  obtain ⟨E,_,hE⟩ := hG.uniform
  have hs : ∀ w, F w - c * G w ≠ 0 → F w ≠ 0 ∨ G w ≠ 0 := by
    intro w hw
    by_contra! h
    simp [h.1,h.2] at hw
  let C := max (max A B) (D + ‖c‖ * E)
  have hAc : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hBc : B ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨hF.measurable.sub (stronglyMeasurable_const.mul hG.measurable),
    measure_ne_top_of_subset (s := Function.support F ∪ Function.support G) (fun w => hs w) (measure_union_ne_top hF.finite hG.finite),
    C,hA.trans hAc,fun w hw => ?_⟩
  refine ⟨?_,?_⟩
  · apply le_trans (norm_sub_le _ _)
    rw [norm_mul]
    exact (add_le_add (hD w) (mul_le_mul_of_nonneg_left (hE w) (norm_nonneg c))).trans
      (le_max_right _ _)
  · rcases hs w hw with hf|hg
    · obtain ⟨_,hu,hm⟩ := ha w hf
      exact ⟨hu,fun i j => (hm i j).trans hAc⟩
    · obtain ⟨_,hu,hm⟩ := hb w hg
      exact ⟨hu,fun i j => (hm i j).trans hBc⟩

theorem integral_act {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} (hf : Integrable f μ) (g : SL) :
    (∫ w, f (act g w) ∂μ) = ∫ w, f w ∂μ := by
  have hg := measurePreserving_act g
  have hm : AEStronglyMeasurable f (Measure.map (act g) μ) := by
    rw [hg.map_eq]
    exact hf.aestronglyMeasurable
  rw [← integral_map hg.measurable.aemeasurable hm, hg.map_eq]

theorem MatTest.orbital_conj (hF : MatTest F) (hG : MatTest G) (g : SL) :
    (∫ w, F w * conj (G (act g w)) ∂μ) =
      conj (∫ w, G w * conj (F (act g⁻¹ w)) ∂μ) := by
  rw [← integral_act (hG.integrable_orbital hF g⁻¹) g, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [act_mul_ae g⁻¹ g] with w hw
  simp only [← hw, inv_mul_cancel, act_one, map_mul, starRingEnd_apply, star_star, mul_comm]

variable (r : ℕ)

theorem MatTest.dot_conj (hF : MatTest F) (hG : MatTest G) :
    dot r F G = conj (dot r G F) := by
  rw [hF.dot_eq_tsum r hG,hG.dot_eq_tsum r hF,Complex.conj_tsum,
    ← (Equiv.inv (Γ r)).tsum_eq
      (fun γ : Γ r => conj (∫ w, G w * conj (F (act (realSL γ) w)) ∂μ))]
  apply tsum_congr
  intro γ
  change _ = conj (∫ w, G w * conj (F (act (realSL (γ.val)⁻¹) w)) ∂μ)
  rw [map_inv]
  exact hF.orbital_conj hG _

theorem MatTest.dot_sub_mul (hF : MatTest F) (hG : MatTest G) (hH : MatTest H)
    (c : ℂ) : dot r (fun w => F w - c * G w) H = dot r F H - c * dot r G H := by
  unfold dot
  simp_rw [distribute_sub,mul_assoc c]
  rw [integral_sub (hF.integrable_dot r hH) ((hG.integrable_dot r hH).const_mul c),
    integral_const_mul]

theorem MatTest.mul_orbit (hF : MatTest F) (hG : MatTest G) :
    MatTest (fun w => F w * conj (orbit r G w)) := by
  obtain ⟨s,_,he⟩ := hF.orbit_sum r hG
  obtain ⟨C,_,hc⟩ := hF.uniform
  obtain ⟨D,_,hd⟩ := hG.uniform
  refine hF.of_support ?_ (fun _ hw => left_ne_zero_of_mul hw) (∑ _γ ∈ s, C * D) ?_
  · simp_rw [he]
    exact s.stronglyMeasurable_fun_sum fun γ _ => hF.measurable.mul
      ((hG.measurable.comp_measurable (measurable_act (realSL γ))).star)
  · intro w _
    rw [he]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun γ _ => ?_
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hc w) (hd _) (norm_nonneg _) ((norm_nonneg _).trans (hc w))

theorem orbit_fricke_ae (G : Point → ℂ) :
    ∀ᵐ w ∂μ, orbit r (G ∘ act (τ r)) w = orbit r G (act (τ r) w) := by
  have hall : ∀ᵐ w ∂μ, ∀ γ : Γ r,
      act (τ r) (act (realSL γ) w) = act (realSL (frickePerm r γ)) (act (τ r) w) := by
    refine ae_all_iff.mpr fun γ => ?_
    filter_upwards [act_mul_ae (τ r) (realSL γ),
      act_mul_ae (realSL (frickePerm r γ)) (τ r)] with w h1 h2
    rw [← h1,τ_mul,h2]
  filter_upwards [hall] with w h
  unfold orbit
  rw [← (frickePerm r).tsum_eq (fun γ : Γ r => G (act (realSL γ) (act (τ r) w)))]
  exact tsum_congr fun γ => congrArg G (h γ)

theorem MatTest.dot_fricke (hF : MatTest F) (hG : MatTest G) :
    dot r (F ∘ act (τ r)) (G ∘ act (τ r)) = dot r F G := by
  unfold dot
  rw [← integral_act (hF.integrable_dot r hG) (τ r)]
  apply integral_congr_ae
  filter_upwards [orbit_fricke_ae r G] with w hw
  rw [hw]
  rfl

end Dwork.Tau.Mean.Geom
