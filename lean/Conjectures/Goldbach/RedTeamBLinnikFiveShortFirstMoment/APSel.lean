import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APShift
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APSelLift

/- Adapted from the Goldbach project authors' BlueLinnikSubpowerTripleVariance
   (ShiftSel, Apache-2.0). Apply the separated estimate on a fixed progression. -/
noncomputable section
open Filter Finset Real MeasureTheory GBLin.ShiftDisp GBLin.ShiftSel
open scoped SchwartzMap ContDiff
namespace Five.AP

private theorem powers {M D K X R : ℝ}
    (hm : 0 ≤ M) (hd : 1 ≤ D) (hk : 0 < K) (hx : 1 ≤ X) (hr : 0 ≤ R)
    (hrx : R ≤ X^(0.2857:ℝ)) :
    M * (D * R^(0.00000025:ℝ))^4 * (K * X^(0.999997:ℝ)) ≤
      ((M+1)*D^4*K)*X^(0.999998:ℝ) := by
  have hxp : 0 < X := by linarith
  have hr' := hrx.trans (Real.rpow_le_self_of_one_le hx (by norm_num))
  have hp : R^(0.00000025:ℝ) ≤ X^(0.00000025:ℝ) :=
    Real.rpow_le_rpow hr hr' (by norm_num)
  have hpow : (X^(0.00000025:ℝ))^4 * X^(0.999997:ℝ) = X^(0.999998:ℝ) := by
    rw [← Real.rpow_mul_natCast hxp.le, ← Real.rpow_add hxp]
    norm_num
  calc
    _ ≤ (M+1) * (D * X^(0.00000025:ℝ))^4 * (K * X^(0.999997:ℝ)) := by
      gcongr
      linarith
    _ = ((M+1)*D^4*K)*((X^(0.00000025:ℝ))^4 * X^(0.999997:ℝ)) := by ring
    _ = _ := by rw [hpow]

theorem shifted (M s : ℕ) (hM : 1 ≤ M) (u : ℝ → ℝ) (hs : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (hz : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (hu : ∀ x : ℝ, |u x| ≤ 1)
    (w : 𝓢(ℝ,ℂ)) (hw : ∀ x : ℝ, w x ≠ 0 → |x| ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {R T : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      s.Coprime M → IsUnit ((s:ZMod M) + h) →
      2 ≤ R → (R:ℝ)^2 * M ≤ (X:ℝ)^(0.5714:ℝ) →
      1 ≤ T → (∀ d ∈ Icc 1 (R^2), d*M ∣ T) → 1 ≤ G u R 2 →
      ‖(∑' n : ℤ, if (n:ZMod M) = s then
         w ((n:ℝ)/X) * (F u R n:ℂ) * F u R (n+h) else 0) -
       (X:ℂ) * (∫ t:ℝ, w t) * ((∑ j ∈ range T,
        if (j:ZMod M) = s then F u R j * F u R ((j:ℤ)+h) else 0 : ℝ) / T : ℝ)‖ ≤
        C * (X:ℝ)^(0.999998:ℝ) := by
  obtain ⟨ψ,hψ,hp,hi⟩ := pieceC u hs hc
  have hint : Integrable ψ := (integrable_norm_iff hψ.aestronglyMeasurable).mp
    (by simpa using hp 0)
  obtain ⟨D,hD,hd⟩ := coefficient_cost 0.00000025 (by norm_num)
  obtain ⟨K,hK,hk⟩ := shifted_unit M s hM w hw
  have hd' := zero_lt_one.trans_le hD
  have hm : 0 ≤ ∫ t, ‖ψ t‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨((∫ t, ‖ψ t‖)+1)*D^4*K,by positivity,?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with X hb hX
  intro h R T hh hhx hsM hunit hR hRx hT hmul hg
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hL : ((R^2:ℕ):ℝ)*M ≤ (X:ℝ)^(0.5714:ℝ) := by
    rw [Nat.cast_pow]
    exact hRx
  have hrx : (R:ℝ) ≤ (X:ℝ)^(0.2857:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity),
      show (0.2857:ℝ) * ((2:ℕ):ℝ) = 0.5714 by norm_num]
    exact (le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast hM : (1:ℝ) ≤ M)).trans hRx
  obtain ⟨hα,hl,hr,hf⟩ := hd u R hR hu
  rw [Five.AP.normalized_identity, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans hg),
    ← Five.AP.raw_identity hM u hz w hw hX hR hT hmul h hsM hunit]
  have hc' := transfer hR hz hint hi (by positivity) (by positivity) hα hl hr hf
    (hb hh hhx hL hrx)
  exact (div_le_self (norm_nonneg _) (one_le_pow₀ hg)).trans
    (hc'.trans (powers hm hD hK hx (by positivity) hrx))

end Five.AP
