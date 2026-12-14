import Conjectures.Tfc.Tf081.CompactBase
import Conjectures.Tfc.Tf081.Mellin
import Conjectures.Tfc.Tf081.KernelReduce
import Conjectures.Tfc.Tf081.Pot

open MeasureTheory Real
open Tf086LocalProof.TF086compact (ν)
noncomputable section
/- Mellin transport as in Tf080, now for the index k * e^2. -/
namespace TF081


set_option maxHeartbeats 800000 in
lemma kinetic_identity {α : ℝ} (ha : 0 < α) (hb : α ≤ 1/2) {H : ℝ → ℝ}
    (hm : Measurable H) (hi : Integrable (fun s => H s^2) volume)
    (hc : Integrable (fun z : ℝ × ℝ => K α (z.1-z.2) * H z.1 * H z.2) ν) :
    Integrable (Ek α H) ν ∧
      (∫ z, Ek α H z ∂ν) =
      (2*(∫ s, K α s)*(∫ s, H s^2) - 2*(∫ z, K α (z.1-z.2)*H z.1*H z.2 ∂ν))/α := by
  let L := fun z : ℝ × ℝ => K α (z.1-z.2) * H z.1^2
  let C := fun z : ℝ × ℝ => K α (z.1-z.2) * H z.1 * H z.2
  have hk := K_int ha hb
  have hr (s : ℝ) : (∫ u, L (s,u)) = (∫ u, K α u) * H s^2 := by
    dsimp only [L]
    rw [integral_mul_const,integral_sub_left_eq_self]
  have hl : Integrable L ν := by
    have hk' := K_meas α
    have ml : Measurable L := by unfold L; fun_prop
    apply (integrable_prod_iff ml.aestronglyMeasurable).mpr
    refine ⟨.of_forall fun s => (hk.comp_sub_left s).mul_const (H s^2), ?_⟩
    refine (hi.const_mul (∫ u, K α u)).congr (.of_forall fun s => ?_)
    dsimp only
    rw [← hr]
    exact integral_congr_ae (.of_forall fun u =>
      (Real.norm_of_nonneg (mul_nonneg (K_nonneg ha (by linarith) _) (sq_nonneg _))).symm)
  have hv : (∫ z, L z ∂ν) = (∫ u, K α u) * (∫ s, H s^2) := by
    rw [integral_prod L hl,← integral_const_mul]
    exact integral_congr_ae (.of_forall hr)
  have he : Ek α H = fun z => (L z + L z.swap - 2 * C z) / α := by
    funext z; cases z
    rename_i s u
    simp only [Ek,L,C,Prod.swap_prod_mk]
    rw [← K_even α (u-s), neg_sub]
    ring
  have hs : Integrable (fun z => L z.swap) ν := hl.swap
  have hadd : Integrable (fun z => L z + L z.swap) ν := hl.add hs
  have hmul : Integrable (fun z => 2 * C z) ν := hc.const_mul 2
  rw [he]
  refine ⟨((hl.add hs).sub (hc.const_mul 2)).div_const _,?_⟩
  rw [integral_div, integral_sub hadd hmul, integral_add hl hs,
    integral_prod_swap, hv, integral_const_mul]
  unfold C
  ring

lemma unit_energy {a : ℝ} {H V : ℝ → ℝ} (hm : Measurable H)
    (hi : MemLp H 2 volume) (hn : ¬H =ᵐ[volume] (fun _ => 0))
    (hk : Integrable (Ek a H) ν) (hv : Integrable (fun s => V s * H s ^ 2) volume)
    (h : (∫ z, Ek a H z ∂ν) + (∫ s, V s * H s^2) = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      let U := fun s => H s / δ
      Measurable U ∧ MemLp U 2 volume ∧ (∫ s, U s^2) = 1 ∧ Integrable (Ek a U) ν ∧
      Integrable (fun s => V s * U s^2) volume ∧
      (∫ z, Ek a U z ∂ν) + (∫ s, V s * U s^2) = 0 := by
  have hp : 0 < ∫ s, H s^2 := by
    refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) ?_
    intro hh
    apply hn
    have hz := (integral_eq_zero_iff_of_nonneg (fun s => sq_nonneg (H s)) hi.integrable_sq).mp hh.symm
    filter_upwards [hz] with s hs
    exact sq_eq_zero_iff.mp hs
  let δ := Real.sqrt (∫ s, H s^2)
  have hd : 0 < δ := Real.sqrt_pos.mpr hp
  refine ⟨δ,hd,?_⟩
  intro U
  have hu : Measurable U := hm.div_const _
  have hs : (fun s => U s^2) = fun s => H s^2 / δ^2 := by funext s; exact div_pow _ _ _
  have hv' : (fun s => V s * U s^2) = fun s => V s * H s^2 / δ^2 := by
    funext s
    rw [show U s=H s/δ from rfl,div_pow,mul_div_assoc]
  have hk' : Ek a U = fun z => Ek a H z / δ^2 := by
    funext z
    unfold Ek U
    ring
  refine ⟨hu,(memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr ?_,?_,?_,?_,?_⟩
  · rw [hs]
    exact hi.integrable_sq.div_const _
  · rw [hs,integral_div,show δ^2 = _ from Real.sq_sqrt hp.le,div_self hp.ne']
  · rw [hk']
    exact hk.div_const _
  · rw [hv']
    exact hv.div_const _
  · rw [hk',hv',integral_div,integral_div,← add_div,h,zero_div]
end TF081
