import Conjectures.Tfc.Tf080.MellinShell
import Conjectures.Tfc.Tf080.Kernel

open MeasureTheory Real TfcTf000
open Tf086LocalProof.TF086compact (ampl)
open TF082 (X)
noncomputable section
namespace TF080

def liftM (α : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ := exp (α*t/2) * ampl F t

private lemma factor80 (α t u : ℝ) (ha : α < 1) (F G : ℝ → ℝ) (htu : t ≠ u) :
    K α (t-u) * liftM α F t * liftM α G u =
    4*Real.pi*exp t^3 * shellM α (exp t) (fun s => rieszConstant 3 α * F (exp t) * G s) u := by
  let b := (t+u)/2
  let d := t-u
  have em : |exp t-exp u|^(α-1) = exp (b*(α-1)) * |exp (d/2)-exp (-d/2)|^(α-1) := by
    rw [show exp t - exp u = exp b * (exp (d/2)-exp (-d/2)) by
      rw [mul_sub,← exp_add,← exp_add,show b+d/2=t by unfold b d; ring,
        show b+ -d/2=u by unfold b d; ring], abs_mul,abs_of_pos (exp_pos _),
        Real.mul_rpow (exp_pos _).le (abs_nonneg _), Real.exp_mul]
  have ep : (exp t+exp u)^(α-1) = exp (b*(α-1)) * (exp (d/2)+exp (-d/2))^(α-1) := by
    rw [show exp t + exp u = exp b * (exp (d/2)+exp (-d/2)) by
      rw [mul_add,← exp_add,← exp_add,show b+d/2=t by unfold b d; ring,
        show b+ -d/2=u by unfold b d; ring], Real.mul_rpow (exp_pos _).le (by positivity), Real.exp_mul]
  have hh : exp (α*t/2) * exp (3/2*t) * exp (α*u/2) * exp (3/2*u) =
      exp t^2 * exp u^2 * exp (b*(α-1)) := by
    simp only [sq,← Real.exp_add]
    congr 1
    unfold b
    ring
  have hs := Real.sq_sqrt (show 0 ≤ 4*Real.pi by positivity)
  rw [K, ite_eq_right (sub_ne_zero.mpr htu), liftM, liftM, ampl, ampl, shellM, em, ep, ← mul_sub]
  let a := |exp (d/2)-exp (-d/2)|^(α-1) - (exp (d/2)+exp (-d/2))^(α-1)
  calc
    _ = (2*Real.pi*rieszConstant 3 α/(1-α) * a * F (exp t) * G (exp u)) *
        Real.sqrt (4*Real.pi)^2 * (exp (α*t/2)*exp (3/2*t)*exp (α*u/2)*exp (3/2*u)) := by
      unfold a d
      ring
    _ = _ := by
      rw [hh,hs]
      unfold a
      have := sub_pos.mpr ha
      field_simp

theorem mellin {α : ℝ} (_ha : 0 < α) (hb : α < 1)
    (f g : X → ℝ) (F G : ℝ → ℝ) (hf : ∀ᵐ x, f x = F ‖x‖)
    (hg : ∀ᵐ x, g x = G ‖x‖) (hm : Measurable F) (hn : Measurable G)
    (hi : Integrable (fun z : X × X => rieszKernel 3 α (z.1-z.2) * f z.1 * g z.2)
      (volume.prod volume)) :
    Integrable (fun z : ℝ × ℝ => K α (z.1-z.2) * liftM α F z.1 * liftM α G z.2)
      (volume.prod volume) ∧
    (∫ z : X × X, rieszKernel 3 α (z.1-z.2) * f z.1 * g z.2 ∂volume.prod volume) =
      ∫ z : ℝ × ℝ, K α (z.1-z.2) * liftM α F z.1 * liftM α G z.2 ∂volume.prod volume := by
  let P := fun r s => rieszConstant 3 α * F r * G s
  let W := fun z : ℝ × ℝ => K α (z.1-z.2) * liftM α F z.1 * liftM α G z.2
  have hW : Measurable W := by
    unfold W liftM ampl
    have hk := K_meas α
    fun_prop
  have heq : (fun z : X × X => rieszKernel 3 α (z.1-z.2) * f z.1 * g z.2)
      =ᵐ[volume.prod volume] (fun z => P ‖z.1‖ ‖z.2‖ * ‖z.1-z.2‖^(α-3)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf,
      Measure.quasiMeasurePreserving_snd.ae hg] with z hz hz'
    rw [hz,hz',rieszKernel,rieszKernelWithOrigin]
    norm_num only [Nat.cast_ofNat]
    split_ifs with h
    · rw [h,norm_zero,Real.zero_rpow (show α-3 ≠ 0 by linarith)]
      ring
    · unfold P
      ring
  have hP (r : ℝ) : Measurable (P r) := measurable_const.mul hn
  have hi' := hi.congr heq
  obtain ⟨hrows,_,hv⟩ := rows80 hb P hP hi' W (fun t u => factor80 α t u hb F G)
  have hiabs : Integrable (fun z : X × X => |P ‖z.1‖ ‖z.2‖| * ‖z.1-z.2‖^(α-3))
      (volume.prod volume) := by
    refine hi'.abs.congr (.of_forall fun z => ?_)
    dsimp only
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hr (t u : ℝ) (hne : t ≠ u) : ‖W (t,u)‖ = 4*Real.pi * exp t ^ 3 *
      shellM α (exp t) (fun s => |P (exp t) s|) u := by
    have ht : 0 < |exp t - exp u| := abs_pos.mpr (sub_ne_zero.mpr (exp_injective.ne hne))
    have hh := sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ht
      (show |exp t-exp u| ≤ exp t+exp u by rw [abs_le]; constructor <;> linarith [exp_pos t, exp_pos u])
      (show α-1 ≤ 0 by linarith))
    change ‖K α (t-u) * liftM α F t * liftM α G u‖ = _
    rw [factor80 α t u hb F G hne,Real.norm_eq_abs]
    unfold shellM P
    rw [abs_mul,abs_of_pos (by positivity : 0 < 4*Real.pi * exp t ^ 3),
      abs_mul,abs_of_nonneg (div_nonneg hh (mul_nonneg (exp_pos _).le (sub_nonneg.mpr hb.le))),
      abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi * exp u ^ 2)]
  have hnorm := (rows80 hb (fun r s => |P r s|) (fun r => (hP r).abs) hiabs
    (fun z => ‖W z‖) hr).2.1
  have hint : Integrable W (volume.prod volume) :=
    (integrable_prod_iff hW.aestronglyMeasurable).mpr ⟨hrows,hnorm⟩
  refine ⟨hint, ?_⟩
  rw [integral_congr_ae heq,hv,integral_prod W hint]
end TF080
