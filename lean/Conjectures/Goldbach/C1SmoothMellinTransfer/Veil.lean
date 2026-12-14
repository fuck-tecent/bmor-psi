import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Cut

open Finset Filter Topology MeasureTheory Real
open scoped Classical
noncomputable section
namespace SmoothCOne


structure Fit (H : ℝ) : Prop where
  mass : massC (ft (liftC ψ)) ≤ H
  cube : ∀ t : ℝ, |t|^3*‖ft (liftC ψ) t‖ ≤ H

lemma fit_atTop : ∀ᶠ H in atTop, Fit H := by
  obtain ⟨C,_,hC⟩ := ft_cubic ψ_smooth ψ_compact
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop (massC (ft (liftC ψ)))]
    with H h1 h2
  exact ⟨h2,fun t => (hC t).trans h1⟩

variable {L H : ℝ}

lemma ft_veil (hL : 0 < L) (t : ℝ) :
    ft (liftC (veil L)) t = (L:ℂ)*ft (liftC ψ) (L*t) := by
  rw [ft,ft,← Complex.real_smul]
  have h := Measure.integral_comp_mul_left (fun x => liftC ψ x * ph (x*(L*t))) L⁻¹
  rw [inv_inv,abs_of_pos hL] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [liftC,veil,div_eq_mul_inv,mul_comm x L⁻¹,
    show L⁻¹*x*(L*t) = x*t by field_simp]

lemma veil_fint (hL : 0 < L) : Integrable (ft (liftC (veil L))) := by
  rw [show ft (liftC (veil L)) = fun t => (L:ℂ)*ft (liftC ψ) (L*t) from
    funext (ft_veil hL)]
  exact (ψ_fint.comp_mul_left' hL.ne').const_mul _

lemma Fit.mass_veil (h : Fit H) (hL : 0 < L) : massC (ft (liftC (veil L))) ≤ H := by
  unfold massC
  simp_rw [ft_veil hL,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun t => ‖ft (liftC ψ) t‖) L,
    abs_of_pos (inv_pos.mpr hL),smul_eq_mul,mul_inv_cancel_left₀ hL.ne']
  exact h.mass

lemma Fit.cube_veil (h : Fit H) (hL : 1 ≤ L) (t : ℝ) :
    |t|^3*‖ft (liftC (veil L)) t‖ ≤ H := by
  have hp : 0 < L := by linarith
  rw [ft_veil hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  refine LE.le.trans ?_ (h.cube (L*t))
  rw [abs_mul,abs_of_pos hp,mul_pow,← mul_assoc,mul_comm (|t|^3)]
  gcongr
  exact le_self_pow₀ hL (by decide)

end SmoothCOne
