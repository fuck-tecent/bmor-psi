import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APMeanTransfer
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APPeriod

/-!
The complete-period mean transfers uniformly to every reduced residue
class in the specified range. The coefficient bound of
BlueLinnikSubpowerTripleVariance.SievePair suffices here with exponent one.
-/

noncomputable section
namespace Five.AP
open Finset Filter GBLin.Fiber GBLin.ShiftSel
open scoped ContDiff BigOperators

private theorem cost_bound {M R T : ℕ} {ε C : ℝ} (hM : 0 < M) (hT : 0 < T)
    (he : 0 < ε) (hhi : (R:ℝ) ≤ ((M*T:ℕ):ℝ)^(0.2857:ℝ))
    (h : C*(M:ℝ)/(ε/2) ≤ ((M*T:ℕ):ℝ)^(0.1429:ℝ)) :
    C*(R:ℝ)^3/T ≤ ε/2 := by
  let X := ((M*T:ℕ):ℝ)
  have hx : 0 < X := by unfold X; positivity
  have hC : C*(M:ℝ) ≤ X^(0.1429:ℝ)*(ε/2) := (div_le_iff₀ (by positivity)).mp h
  have hpow : (R:ℝ)^3 ≤ X^(0.8571:ℝ) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg R) hhi 3).trans_eq ?_
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num [X]
  have hmul : X^(0.1429:ℝ)*X^(0.8571:ℝ) = X := by
    rw [← Real.rpow_add hx]
    norm_num
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ) by positivity)
  calc
    _ = C*(M:ℝ)*(R:ℝ)^3 := by ring
    _ ≤ (X^(0.1429:ℝ)*(ε/2))*X^(0.8571:ℝ) :=
      mul_le_mul hC hpow (by positivity) (by positivity)
    _ = (X^(0.1429:ℝ)*X^(0.8571:ℝ))*(ε/2) := by ring
    _ = _ := by rw [hmul]; unfold X; push_cast; ring

theorem site_mean {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (h01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (h0 : ∀ x : ℝ, 1 ≤ x → u x = 0)
    (h1 : ∀ x : ℝ, 0 ≤ x → x ≤ (0.28568:ℝ)/0.2857 → u x = 1)
    {M : ℕ} (hM : Squarefree M) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ [NeZero T] (R s : ℕ), 0 < s → s < M → s.Coprime M →
      ((M*T:ℕ):ℝ)^(0.28:ℝ) ≤ R → (R:ℝ) ≤ ((M*T:ℕ):ℝ)^(0.2857:ℝ) →
      1 ≤ G u R 2 → 1-ε ≤ 𝔼 t : ZMod T, normW M * F u R ((s:ℤ)+M*t.val) := by
  obtain ⟨C,_,hcoeff⟩ := coefficient_cost 1 one_pos
  have hM0 := Nat.pos_of_ne_zero hM.ne_zero
  have ht : Tendsto (fun T : ℕ => ((M*T:ℕ):ℝ)) atTop atTop := by
    simpa only [Nat.cast_mul] using (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
      (show (0:ℝ) < M by positivity)
  have hl : ∀ᶠ R : ℕ in atTop, 1 - ε/2 < folded u M R 1 :=
    (folded_one hu hc h01 h0 h1 hM).eventually (lt_mem_nhds (by linarith))
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.1 (hl.and (eventually_ge_atTop 2))
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.28)).comp ht).eventually
      (eventually_ge_atTop (R₀:ℝ)),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.1429)).comp ht).eventually
      (eventually_ge_atTop (C*(M:ℝ)/(ε/2)))] with T hT₁ hT₂
  intro _ R s _ hs' hs hlo hhi hG
  have hR₀' : (R₀:ℝ) ≤ R := le_trans hT₁ hlo
  obtain ⟨hper,hR⟩ := hR₀ R (by exact_mod_cast hR₀')
  have hab := (hcoeff u R hR (fun x => by
    rw [abs_of_nonneg (h01 x).1]
    exact (h01 x).2)).1
  simp only [Real.rpow_one] at hab
  have hp (q : ℕ) (hq : q ∈ Icc 1 (R^2)) : q ∣ (R^2).factorial :=
    Nat.dvd_factorial (mem_Icc.mp hq).1 (mem_Icc.mp hq).2
  have hd := site_error (T:=T) hR h0 hG hs hs' (Nat.factorial_pos _) hp hab
  have herr := cost_bound hM0 (NeZero.pos T) he hhi hT₂
  have hdv (q : ℕ) (hq : q ∈ Icc 1 (R^2)) : q*M ∣ M*(R^2).factorial := by
    rw [Nat.mul_comm q M]
    exact Nat.mul_dvd_mul_left M (hp q hq)
  rw [period_mean hM h0 hR hG (Nat.mul_pos hM0 (Nat.factorial_pos _)) hdv hs] at hd
  linarith only [(abs_le.mp hd).1, herr, hper]

end Five.AP
