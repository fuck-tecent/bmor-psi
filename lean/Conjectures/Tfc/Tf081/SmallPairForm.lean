import Conjectures.Tfc.Tf086SmoothTests.Calibration
import Conjectures.Tfc.Tf086SmoothTests.LogWeight
import Conjectures.Tfc.Tf081.SmallSecant

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Tf086SmoothTests.Potential by mili-ux and Tf086SmoothTests
   (upstream helpers by kamyururi). We transfer a two-profile secant form
   and use an inequality in place of the linearized equality. -/
open MeasureTheory Tf086LocalProof TF086transfer TF086compact DotSpherical
namespace TF085

theorem pair_form {A τ : ℝ} {f g : X → ℝ} {fr gr : ℝ → ℝ}
    (hf : Espace f) (hg : Espace g)
    (hfR : ∀ᵐ x, f x = fr ‖x‖) (hgR : ∀ᵐ x, g x = gr ‖x‖)
    (hfA : AntitoneOn fr (Set.Ici 0)) (hgA : AntitoneOn gr (Set.Ici 0))
    (hfp : ∀ r, 0 < r → 0 < fr r) (hgp : ∀ r, 0 < r → 0 < gr r)
    (hi : Integrable (fun x => sec A τ (f x) (g x) * (f x - g x)^2) volume)
    (hle : (∫ x, sec A τ (f x) (g x) * (f x - g x)^2) ≤
      TF082.J physicalKappa (fun x => f x - g x)) :
    let H := fun t => ampl fr t - ampl gr t
    let V := secPot mellinConst A τ (logs fr) (logs gr)
    MemLp H 2 volume ∧ ((H =ᵐ[volume] fun _ => 0) → f =ᵐ[volume] g) ∧
      Integrable (E H) ν ∧ Integrable (fun t => V t * (H t)^2) volume ∧
      (∫ z, E H z ∂ν) + (∫ t, V t * (H t)^2) ≤ 0 := by
  intro H V
  let h := fun x => f x - g x
  have hh : Espace h := by
    have eq : h = step f g (-1) := by
      funext x
      simp only [step,h,neg_one_mul,sub_eq_add_neg]
    rw [eq]
    exact step_space hf hg _
  let hr := fun r => fr (max r 0) - gr (max r 0)
  have hm : Measurable hr := by
    have hf' : Antitone (fun r => fr (max r 0)) := fun _ _ hle =>
      hfA (Set.mem_Ici.mpr (le_max_right _ _)) (Set.mem_Ici.mpr (le_max_right _ _))
        (max_le_max_right _ hle)
    have hg' : Antitone (fun r => gr (max r 0)) := fun _ _ hle =>
      hgA (Set.mem_Ici.mpr (le_max_right _ _)) (Set.mem_Ici.mpr (le_max_right _ _))
        (max_le_max_right _ hle)
    exact hf'.measurable.sub hg'.measurable
  have hrep : ∀ᵐ x, h x = hr ‖x‖ := by
    filter_upwards [hfR,hgR] with x hx hy
    simp only [h,hr,max_eq_left (norm_nonneg x),hx,hy]
  have heq : ampl hr = H := by
    funext t
    simp only [H,ampl,hr,max_eq_left (Real.exp_pos t).le,mul_sub]
  obtain ⟨hmem,hzero,_⟩ := Tf086Main.transport h hr fr hh hm hrep
  obtain ⟨he,hcal⟩ := Tf086Main.calibration h hr hh hm hrep
  rw [heq] at hmem hzero he hcal
  refine ⟨hmem,fun hz => ?_,he,?_⟩
  · filter_upwards [hzero hz] with x hx using sub_eq_zero.mp hx
  have hs := hh.1.integrable_sq
  have hlog : Integrable (fun x => Real.log ‖x‖ * h x ^ 2) volume := by
    have hl : Measurable (fun x : X => Real.log ‖x‖) := by fun_prop
    refine (Tf086Main.logWeight hh).mono' (hl.aestronglyMeasurable.mul hs.aestronglyMeasurable) ?_
    exact .of_forall fun x => by
      simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (h x)),le_refl]
  let W := fun r => mellinConst - 2*Real.log r + 2*sec A τ (fr r) (gr r)
  have ht (t : ℝ) : W (Real.exp t) = V t := by
    simp only [W,Real.log_exp,V,secPot,logs,Real.exp_log (hfp _ (Real.exp_pos t)),
      Real.exp_log (hgp _ (Real.exp_pos t))]
  have hw : (fun x : X => W ‖x‖ * h x ^ 2) =ᵐ[volume] (fun x =>
      mellinConst * h x ^ 2 - 2 * (Real.log ‖x‖ * h x ^ 2) +
        2 * (sec A τ (f x) (g x) * (f x - g x)^2)) := by
    filter_upwards [hfR,hgR] with x hx hy
    unfold W h
    rw [hx,hy]
    ring
  have ha : Integrable (fun x : X => mellinConst * h x ^ 2 - 2 * (Real.log ‖x‖ * h x ^ 2))
      volume := (hs.const_mul mellinConst).sub (hlog.const_mul 2)
  have hb := hi.const_mul 2
  obtain ⟨hW,hint⟩ := Tf086Main.weighted h hr W hrep
  simp_rw [ht,heq] at hW hint
  refine ⟨hint ((ha.add hb).congr hw.symm),?_⟩
  rw [hW,integral_congr_ae hw,integral_add ha hb,
    integral_sub (hs.const_mul mellinConst) (hlog.const_mul 2),
    integral_const_mul,integral_const_mul,integral_const_mul]
  rw [TF086transfer.J_eq hh] at hcal
  change (∫ x, sec A τ (f x) (g x) * (f x - g x)^2) ≤ TF082.J physicalKappa h at hle
  linarith only [hcal,hle]

end TF085
