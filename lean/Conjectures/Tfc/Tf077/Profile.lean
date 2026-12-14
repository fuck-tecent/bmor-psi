import Conjectures.Tfc.Tf077.ProfileNear

namespace Tf77

open MeasureTheory TfcRoute251 Route255Cert

noncomputable section

/-- A centered state with normalized potential close to the certified
quartic potential lies on the logarithmic amplitude chart. -/
theorem lifted {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {q : ℝ}, |q - 4| < δ →
      ∀ {u : X3 → ℝ}, Nearby.State q u → Q4C.Center u → Nearby.Close u δ →
        ∃ z : Field, ‖z - zStar‖ < r ∧
          (∀ᵐ x ∂volume, u x = (vfFun x * Real.exp (z (tpFun x))) ^ 2) ∧
          ∃ S : Field, (∀ t, S t = 5 * vI t * Real.exp (3 * z t)) ∧
            (∀ t, KzonalCLM S t =
              Real.exp (z t) + vI t ^ (2 * q - 4) * Real.exp ((2 * q - 3) * z t)) := by
  obtain ⟨δ, hδ, hd, hnear⟩ := profile_log_near hr
  refine ⟨δ, hδ, fun {q} hq {u} hu hcenter hclose => ?_⟩
  have hq₃ : 3 ≤ q := by linarith only [(abs_lt.mp hq).1, hd]
  let f : X3 → ℝ := Nearby.profile q u
  have hf : Nearby.ScalarLaw q u f := Nearby.law hu hcenter
  let S : Field := ⟨Nearby.charge f, Nearby.charge_cont hf hclose hd⟩
  let W : Field := KzonalCLM S
  have hw (x : X3) : W (tpFun x) = potentialFun u x / vfFun x := by
    dsimp only [W]
    rw [Nearby.transport hf S (fun _ => rfl), mul_div_cancel_left₀ _ (Nearby.vf_pos x).ne']
  have hV (x : X3) : 0 ≤ potentialFun u x := by
    rw [← hf.2.2.2.1 x]
    exact add_nonneg (Real.rpow_nonneg (hf.2.2.1 x).le _) (Real.rpow_nonneg (hf.2.2.1 x).le _)
  have hW₀ : ∀ t : I, 0 ≤ W t := by
    apply profile_closed (A := {t : I | 0 ≤ W t}) (isClosed_le continuous_const W.continuous)
    intro x
    change 0 ≤ W (tpFun x)
    rw [hw x]
    exact div_nonneg (hV x) (Nearby.vf_pos x).le
  have hWδ : ∀ t : I, |W t - WStarField t| ≤ δ := by
    apply profile_closed (A := {t : I | |W t - WStarField t| ≤ δ})
      (isClosed_le (continuous_abs.comp (W.continuous.sub WStarField.continuous)) continuous_const)
    intro x
    change |W (tpFun x) - WStarField (tpFun x)| ≤ δ
    rw [hw x]
    exact (hclose x).le
  obtain ⟨Y, hY₀, hY⟩ := profile_val_inverse hq₃ W hW₀
  obtain ⟨z, hz, hExp⟩ := hnear hq Y W hY₀ hY hWδ
  have hAmp (t : I) (ht : 0 < vI t) : Y t = Nearby.amp f t := by
    have hs := (hw (Nearby.pole t)).trans (Nearby.law_val hf (Nearby.pole t)).symm
    rw [Nearby.pole_tp ht] at hs
    exact Nearby.val_id t hq₃ (hY₀ t) (Nearby.amp_pos hf.2.2.1 ht).le ((hY t).trans hs)
  have hCube (t : I) : Real.exp (3 * z t) = (Y t) ^ 3 := by
    rw [← hExp t, ← Real.exp_nat_mul]
    norm_num
  refine ⟨z, hz, ?_, S, ?_, ?_⟩
  · filter_upwards [hf.1] with x hx
    have hv : 0 < vI (tpFun x) := by
      change 0 < Route255Helpers.vFun (tpFun x)
      rw [Nearby.vt x]
      exact Nearby.vf_pos x
    rw [hx, hExp, hAmp _ hv, Nearby.amp_at hf]
    rw [mul_div_cancel₀ _ (Nearby.vf_pos x).ne', ← Real.rpow_natCast, ← Real.rpow_mul (hf.2.2.1 x).le]
    norm_num
  · intro t
    change Nearby.charge f t = 5 * vI t * Real.exp (3 * z t)
    rw [hCube]
    rcases (vI_nonneg t).eq_or_lt with he | he
    · rw [Nearby.charge_zero f he.symm, ← he, mul_zero, zero_mul]
    · rw [hAmp t he]
      rfl
  · intro t
    change W t = _
    rw [← hY t, ← hExp t]
    change Real.exp (z t) + vI t ^ (2 * q - 4) * (Real.exp (z t)) ^ (2 * q - 3) = _
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm (z t) (2 * q - 3)]

end

end Tf77
