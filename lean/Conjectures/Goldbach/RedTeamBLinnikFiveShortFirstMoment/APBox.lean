import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APLines
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APBoxTrunc

/-! Adapted from BlueLinnikSubpowerTripleVariance.ShiftedForms
(ShiftSumBox), retaining the fixed progression in both frequencies. -/

noncomputable section
open Filter Finset Dwork.Tau Dwork.Tau.Mean GBLin.ShiftSum
open scoped SchwartzMap FourierTransform
namespace Five.AP

private theorem lines_large :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {Q V U g : ℕ} {a : ℤ},
      1 ≤ Q → 1 ≤ V → 1 ≤ U → 1 ≤ g → U ≤ V →
      (Q:ℝ)*g ≤ 2*(X:ℝ)^(0.5714:ℝ) →
      (V:ℝ) ≤ 2*(X:ℝ)^(0.2857:ℝ) →
      (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5714:ℝ) →
      a ≠ 0 → (a.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) →
      LinesBound a Q V (truncation X g Q V U) U
        (C * (X:ℝ)^(-(0.000015:ℝ)) * Q * V * U) := by
  obtain ⟨C,hC,hc⟩ := GBLin.SplitGeo.energy_bound
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  filter_upwards [hc, eventually_ge_atTop 1] with X h hX
  intro Q V U g a hQ hV hU hg hUV hq hv hu ha ha'
  let H := truncation X g Q V U
  have hx : (0:ℝ) < X := by positivity
  refine lines_of_energy (by positivity) ?_
  intro f hf
  by_cases hh : 1 ≤ H
  · have hsize : (H:ℝ)*X ≤ 2*(X:ℝ)^(0.000001:ℝ)*Q*U*V*g := by
      calc
        _ ≤ (X:ℝ)^(0.000001:ℝ)*Q*V*U*g := truncation_le hX
        _ ≤ 2*((X:ℝ)^(0.000001:ℝ)*Q*V*U*g) :=
          le_mul_of_one_le_left (by positivity) (by norm_num)
        _ = _ := by ring
    rw [mul_pow, Real.sq_sqrt hC.le, sq ((X:ℝ)^(-(0.000015:ℝ))), ← Real.rpow_add hx,
      show -(0.000015:ℝ) + -0.000015 = -0.00003 by norm_num]
    exact h hQ hV hh hU hg hUV hq hv hu hsize ha ha' f hf
  · have hz : truncation X g Q V U = 0 := Nat.eq_zero_of_not_pos hh
    simp only [hz, energy, show Icc 1 0 = (∅:Finset ℕ) from by simp, sum_empty,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    positivity

private theorem quotient_shift {X g : ℕ} {h : ℤ}
    (hg : 1 ≤ g) (hh : h ≠ 0) (hv : (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ))
    (hgh : (g:ℤ) ∣ h) :
    h/g ≠ 0 ∧ ((h/g).natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) := by
  have he := Int.mul_ediv_cancel' hgh
  have he' : h.natAbs = g * (h/g).natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs he.symm
  refine ⟨fun hz => hh (by rw [← he, hz, mul_zero]), ?_⟩
  refine le_trans ?_ hv
  exact_mod_cast (show (h/g).natAbs ≤ h.natAbs by rw [he']; exact Nat.le_mul_of_pos_left _ hg)

private theorem combine_real {X C D K M : ℝ} (hX : 1 ≤ X) (hD : 1 ≤ D) :
    8*D + M*(264*C*X^(0.000001:ℝ)*(K*X^(-(0.000015:ℝ)))*X) +
      M*(264*C*X^(0.000001:ℝ)*(K*X^(-(0.000015:ℝ)))*X) ≤
      (8*D + 528*M*C*K)*X^(0.999986:ℝ) := by
  have hp : 0 < X := by linarith
  have he : X^(0.000001:ℝ)*X^(-(0.000015:ℝ))*X = X^(0.999986:ℝ) := by
    rw [← Real.rpow_add hp, ← Real.rpow_add_one hp.ne',
      show (0.000001:ℝ) + -0.000015 + 1 = 0.999986 by norm_num]
  have hh : 8*D ≤ 8*D*X^(0.999986:ℝ) := le_mul_of_one_le_right
    (by linarith) (Real.one_le_rpow hX (by norm_num))
  calc
    _ = 8*D + (528*M*C*K)*(X^(0.000001:ℝ)*X^(-(0.000015:ℝ))*X) := by ring
    _ ≤ _ := by rw [he, add_mul]; exact add_le_add_left hh _

private theorem triangle {x y z : ℂ} :
    ‖x‖ ≤ ‖x-y-z‖ + ‖y‖ + ‖z‖ := by
  calc
    _ = ‖(x-y-z)+y+z‖ := by congr 1; abel
    _ ≤ ‖(x-y-z)+y‖ + ‖z‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_left (norm_add_le _ _) _

private theorem ordered_box (M s : ℕ) (hM : 1 ≤ M) (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {g Q V U : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) → (g:ℤ) ∣ h →
      1 ≤ g → 1 ≤ Q → 1 ≤ V → 1 ≤ U → U ≤ V →
      (Q:ℝ)*g*M ≤ 2*(X:ℝ)^(0.5714:ℝ) →
      (V:ℝ) ≤ 2*(X:ℝ)^(0.2857:ℝ) →
      (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5714:ℝ) →
      Blocked (err M s w X h) g Q V U (C * (X:ℝ)^(0.999986:ℝ)) := by
  obtain ⟨C,hC,hamp⟩ := amp_bound w
  obtain ⟨D,hD,herr⟩ := block_compare M s hM w
  obtain ⟨K,hK,hk⟩ := lines_large
  have hc : 0 < C := by linarith
  have hd : 0 < D := by linarith
  refine ⟨8*D + 528*(M:ℝ)*C*K, by positivity, ?_⟩
  filter_upwards [hk,eventually_ge_atTop 1] with X hlin hX
  intro h g Q V U hh hhs hgh hg hQ hV hU hUV hq hv hu α β γ hα hβ hγ
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hs : |(h:ℝ)/X| ≤ 1 := by
    rw [abs_div,Nat.abs_cast,div_le_one (by positivity)]
    have he : |(h:ℝ)| = (h.natAbs:ℝ) := by
      rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs]
    exact he.le.trans (hhs.trans (Real.rpow_le_self_of_one_le hx (by norm_num)))
  obtain ⟨ha,han⟩ := quotient_shift hg hh hhs hgh
  have hmq : 1 ≤ M*Q := Nat.mul_pos hM hQ
  have hq' : ((M*Q:ℕ):ℝ)*g ≤ 2*(X:ℝ)^(0.5714:ℝ) := by
    rw [Nat.cast_mul]
    convert hq using 1
    ring
  have ep := hlin hmq hV hU hg hUV hq' hv hu ha han
  have em := hlin hmq hV hU hg hUV hq' hv hu (neg_ne_zero.mpr ha)
    (by simpa only [Int.natAbs_neg] using han)
  have ht : 1 ≤ (X:ℝ)^(0.000001:ℝ) := Real.one_le_rpow hx (by norm_num)
  have hH := truncation_le (Q := M*Q) (V := V) (U := U) (g := g) hX
  obtain ⟨hf,hl⟩ := hamp _ hs
  have hpos := Five.AP.shell_tone_linear M s hM hg hQ hV hU ht hH (by positivity) ep
    α β γ hα hβ hγ hC _ hf hl
  have hneg := Five.AP.shell_tone_linear M (-(s:ℤ)) hM hg hQ hV hU ht hH (by positivity) em
    α β γ hα hβ hγ hC (fun t => amp w ((h:ℝ)/X) (-t)) (fun _ => hf _)
    (fun s t => by simpa only [neg_sub_neg, abs_sub_comm t s] using hl (-s) (-t))
  have hc' := herr hX hg hQ hV hU hgh (volume_bound hX hq' hu hg) α β γ hα hβ hγ
  exact (triangle.trans (add_le_add (add_le_add hc' hpos) hneg)).trans (combine_real hx hD)

private theorem swap_box {F : ℕ → ℕ → ℂ} {g Q V U : ℕ} {Y : ℝ}
    (h : Blocked F g Q U V Y) : Blocked F g Q V U Y := by
  intro α β γ hα hβ hγ
  refine le_trans (le_of_eq ?_) (h α γ β hα hγ hβ)
  congr 1
  unfold block
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  rw [mul_comm d b]
  ring

theorem boxed (M s : ℕ) (hM : 1 ≤ M) (w : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ {h : ℤ} {g Q V U : ℕ},
      h ≠ 0 → (h.natAbs:ℝ) ≤ (X:ℝ)^(0.281:ℝ) → (g:ℤ) ∣ h →
      1 ≤ g → 1 ≤ Q → 1 ≤ V → 1 ≤ U →
      (Q:ℝ)*g*M ≤ 2*(X:ℝ)^(0.5714:ℝ) →
      (V:ℝ) ≤ 2*(X:ℝ)^(0.2857:ℝ) →
      (U:ℝ) ≤ 2*(X:ℝ)^(0.2857:ℝ) →
      (U:ℝ)*V*g ≤ 4*(X:ℝ)^(0.5714:ℝ) →
      Blocked (err M s w X h) g Q V U (C * (X:ℝ)^(0.999986:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := ordered_box M s hM w
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with X hi
  intro h g Q V U hh hhs hgh hg hQ hV hU hq hv hu huv
  rcases le_total U V with h|h
  · exact hi hh hhs hgh hg hQ hV hU h hq hv huv
  · exact swap_box (hi hh hhs hgh hg hQ hU hV h hq hu (by rw [mul_comm (V:ℝ)]; exact huv))

end Five.AP
