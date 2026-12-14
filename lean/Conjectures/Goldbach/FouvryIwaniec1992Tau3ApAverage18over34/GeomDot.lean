import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomFinite

/-!
Ordinary and Fricke-translated unfolding, with integrability term by
term and finite support for the series of orbital integrals.
-/

noncomputable section
namespace Dwork.Tau.Mean.Geom
open MeasureTheory
open scoped ComplexConjugate

variable (r : ℕ) {F G : Point → ℂ}

private theorem finite_orbital_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℂ → E) (hA : A 0 = 0) (hF : MatTest F) (hG : MatTest G) :
    (Function.support (fun γ : Γ r => ∫ w, A (F w * conj (G (act (realSL γ) w))) ∂μ)).Finite := by
  obtain ⟨s,h,_⟩ := hF.orbit_sum r hG
  refine s.finite_toSet.subset fun γ hg => by_contra ?_
  intro hs
  apply hg
  simp_rw [h γ hs, hA]
  exact integral_zero _ _

private theorem summable_of_support_finite {α : Type} {h : α → ℝ}
    (hh : (Function.support h).Finite) : Summable h :=
  summable_of_ne_finset_zero (s := hh.toFinset) fun _ hγ =>
    by_contra fun hn => hγ (hh.mem_toFinset.mpr hn)

theorem integrable_dot (hF : ChartTest F) (hG : ChartTest G) :
    Integrable (fun w => F w * conj (orbit r G w)) μ :=
  hF.mat.integrable_dot r hG.mat

theorem dot_eq_tsum (hF : ChartTest F) (hG : ChartTest G) :
    dot r F G = ∑' γ : Γ r, ∫ w, F w * conj (G (act (realSL γ) w)) ∂μ :=
  hF.mat.dot_eq_tsum r hG.mat

theorem dot_integral_finite (hF : ChartTest F) (hG : ChartTest G) :
    (Function.support (fun γ : Γ r => ∫ w, F w * conj (G (act (realSL γ) w)) ∂μ)).Finite :=
  finite_orbital_aux r id rfl hF.mat hG.mat

theorem integrable_orbital (hF : ChartTest F) (hG : ChartTest G) (γ : Γ r) :
    Integrable (fun w => F w * conj (G (act (realSL γ) w))) μ :=
  hF.mat.integrable_orbital hG.mat _

theorem summable_norm_orbital (hF : ChartTest F) (hG : ChartTest G) :
    Summable (fun γ : Γ r => ∫ w, ‖F w * conj (G (act (realSL γ) w))‖ ∂μ) :=
  summable_of_support_finite (finite_orbital_aux r norm (norm_zero) hF.mat hG.mat)

private theorem fricke_integral_aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℂ → E) (F G : Point → ℂ) (γ : Γ r) :
    (∫ w, A (F w * conj (G (act (τ r * realSL γ) w))) ∂μ) =
    ∫ w, A (F w * conj ((G ∘ act (τ r)) (act (realSL γ) w))) ∂μ := by
  apply integral_congr_ae
  filter_upwards [act_mul_ae (τ r) (realSL γ)] with w hw
  rw [hw]
  rfl

theorem fricke_dot_eq_tsum (hF : ChartTest F) (hG : ChartTest G) :
    dot r F (G ∘ act (τ r)) = ∑' γ : Γ r, ∫ w, F w * conj (G (act (τ r * realSL γ) w)) ∂μ := by
  rw [hF.mat.dot_eq_tsum r (hG.mat.translate (τ r))]
  exact tsum_congr fun γ => (fricke_integral_aux r id F G γ).symm

theorem fricke_dot_integral_finite (hF : ChartTest F) (hG : ChartTest G) :
    (Function.support (fun γ : Γ r => ∫ w, F w * conj (G (act (τ r * realSL γ) w)) ∂μ)).Finite := by
  have he := funext (fricke_integral_aux r id F G)
  change (Function.support (fun γ : Γ r =>
    ∫ w, id (F w * conj (G (act (τ r * realSL γ) w))) ∂μ)).Finite
  rw [he]
  exact finite_orbital_aux r id rfl hF.mat (hG.mat.translate _)

theorem fricke_integrable_orbital (hF : ChartTest F) (hG : ChartTest G) (γ : Γ r) :
    Integrable (fun w => F w * conj (G (act (τ r * realSL γ) w))) μ :=
  hF.mat.integrable_orbital hG.mat _

theorem fricke_summable_norm_orbital (hF : ChartTest F) (hG : ChartTest G) :
    Summable (fun γ : Γ r => ∫ w, ‖F w * conj (G (act (τ r * realSL γ) w))‖ ∂μ) := by
  rw [funext (fricke_integral_aux r norm F G)]
  exact summable_of_support_finite
    (finite_orbital_aux r norm norm_zero hF.mat (hG.mat.translate _))

end Dwork.Tau.Mean.Geom
