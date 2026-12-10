import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

open MeasureTheory Set
namespace MellinAntidiagonal
noncomputable section

def D (H : ℝ) := Icc (-H) H
def P (u : ℝ) := (1+|u|)^4
def K (k u : ℝ) := Real.exp (-k*|u|)
def B (k : ℝ) (p : ℝ × ℝ) := P p.1*K k (p.1+p.2)
def W (k : ℝ) (p : ℝ × ℝ) := (1+|p.1|)^2*(1+|p.2|)^2*K k (p.1+p.2)

private theorem inner (H k x : ℝ) (hk : 0<k) :
    (∫ y in D H, K k (x+y)) ≤ 2/k := by
  have hmass : (∫ y : ℝ, K k (x+y)) = 2/k := by
    rw [integral_add_left_eq_self (K k) x]
    change (∫ y : ℝ, (fun z : ℝ => Real.exp (-k*z)) |y|) = _
    rw [integral_comp_abs (f:=fun z : ℝ => Real.exp (-k*z)),integral_exp_mul_Ioi (by linarith : -k<0) 0]
    simp
    ring
  have hi : Integrable (fun y : ℝ => K k (x+y)) := by
    by_contra hn
    rw [integral_undef hn] at hmass
    have : 0 < 2/k := by positivity
    linarith
  rw [← hmass]
  exact setIntegral_le_integral hi (.of_forall fun y => Real.exp_nonneg _)

set_option maxHeartbeats 650000 in
private theorem moment (H : ℝ) (hH : 0 ≤ H) :
    (∫ x in D H, P x) = 2/5*((1+H)^5-1) := by
  have hc : Continuous P := by unfold P; fun_prop
  have hp : (∫ x in (0:ℝ)..H, P x) = ((1+H)^5-1)/5 := by
    calc
      _ = ∫ x in (0:ℝ)..H, (1+x)^4 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hH] at hx
        simp only [P,abs_of_nonneg hx.1]
      _ = ∫ y in (1+(0:ℝ))..(1+H), y^4 := intervalIntegral.integral_comp_add_left (a:=0) (b:=H) (fun y : ℝ => y^4) 1
      _ = _ := by rw [integral_pow]; norm_num
  have hsym : (∫ x in -H..0, P x) = ∫ x in (0:ℝ)..H, P x := by
    simpa only [P,abs_neg,neg_zero] using
      (intervalIntegral.integral_comp_neg (a:=0) (b:=H) P).symm
  change (∫ x in Icc (-H) H, P x) = _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -H ≤ H),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-H) 0)
      (hc.intervalIntegrable 0 H),hsym,hp]
  ring

private theorem B_bound (H k : ℝ) (hH : 0 ≤ H) (hk : 0<k) :
    (∫ p in D H ×ˢ D H, B k p) ≤ 4/(5*k)*((1+H)^5-1) := by
  have hc : Continuous (B k) := by unfold B P K; fun_prop
  have hb : IntegrableOn (B k) (D H ×ˢ D H) := hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod] at hb ⊢
  rw [setIntegral_prod _ hb]
  calc
    _ ≤ ∫ x in D H, P x*(2/k) := by
      apply integral_mono_of_nonneg
      · exact .of_forall fun x => integral_nonneg fun y => mul_nonneg (by unfold P; positivity) (Real.exp_nonneg _)
      · exact (show Continuous (fun x => P x*(2/k)) by unfold P; fun_prop).continuousOn.integrableOn_compact isCompact_Icc
      · apply Filter.Eventually.of_forall
        intro x
        change (∫ y in D H, P x*K k (x+y)) ≤ _
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (inner H k x hk) (by unfold P; positivity)
    _ = _ := by rw [integral_mul_const,moment H hH]; ring

theorem box (H k : ℝ) (hH : 0 ≤ H) (hk : 0<k) :
    IntegrableOn (W k) (D H ×ˢ D H) ∧
      (∫ p in D H ×ˢ D H, W k p) ≤ 4/(5*k)*((1+H)^5-1) := by
  have hw : Continuous (W k) := by unfold W K; fun_prop
  have hb : Continuous (B k) := by unfold B P K; fun_prop
  have hh := isCompact_Icc (a := -H) (b := H)
  have iw : IntegrableOn (W k) (D H ×ˢ D H) := hw.continuousOn.integrableOn_compact (hh.prod hh)
  have ib : IntegrableOn (B k) (D H ×ˢ D H) := hb.continuousOn.integrableOn_compact (hh.prod hh)
  have isw : IntegrableOn (fun p : ℝ×ℝ => B k p.swap) (D H ×ˢ D H) := (hb.comp continuous_swap).continuousOn.integrableOn_compact (hh.prod hh)
  refine ⟨iw,?_⟩
  have hs : (∫ p in D H ×ˢ D H, B k p.swap) = ∫ p in D H ×ˢ D H, B k p := by
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod_swap _ _ _
  have h2 : (∫ p in D H ×ˢ D H, 2*W k p) ≤ ∫ p in D H ×ˢ D H, B k p+B k p.swap := by
    apply integral_mono (iw.const_mul 2) (ib.add isw)
    intro p
    dsimp [B,P,W,Function.comp_apply]
    rw [add_comm p.2 p.1]
    have h := mul_nonneg (sq_nonneg ((1+|p.1|)^2-(1+|p.2|)^2)) (Real.exp_nonneg (-k*|p.1+p.2|))
    change 2*((1+|p.1|)^2*(1+|p.2|)^2*Real.exp (-k*|p.1+p.2|)) ≤ _
    unfold K
    nlinarith only [h]
  rw [integral_const_mul,integral_add ib isw,hs] at h2
  linarith only [h2,B_bound H k hH hk]

end
end MellinAntidiagonal

theorem Conjectures.Goldbach.AlpogeRouteRatiosMellinBoxAntidiagonalIntegral : (∀ H k : ℝ, 0 ≤ H → 0 < k →
      let Box : Set (ℝ × ℝ) := {p | |p.1| ≤ H ∧ |p.2| ≤ H}
      let f : ℝ × ℝ → ℝ := fun p => (1+|p.1|)^2*(1+|p.2|)^2*Real.exp (-k*|p.1+p.2|)
      MeasureTheory.IntegrableOn f Box ∧
        (∫ p in Box, f p) ≤ 4/(5*k)*((1+H)^5-1)) := by
  intro H k hH hk
  have hbox : {p : ℝ×ℝ | |p.1| ≤ H ∧ |p.2| ≤ H} =
      MellinAntidiagonal.D H ×ˢ MellinAntidiagonal.D H := by
    ext p
    exact and_congr abs_le abs_le
  dsimp only
  rw [hbox]
  exact MellinAntidiagonal.box H k hH hk
