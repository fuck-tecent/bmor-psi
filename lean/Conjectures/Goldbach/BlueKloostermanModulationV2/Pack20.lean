import Mathlib.Analysis.Calculus.MeanValue
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack01
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack10
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack13
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack17
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack19

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 20 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/BesselConnection/Wronskian.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open Set Filter
open scoped Topology

def wronskian (f fp g gp : ℝ → ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * (f x * gp x - fp x * g x)

theorem hasDerivAt_wronskian {ν : ℂ} {x : ℝ} (hx : 0 < x)
    {f fp g gp : ℝ → ℂ} {fpp gpp : ℂ}
    (hf : HasDerivAt f (fp x) x) (hfp : HasDerivAt fp fpp x)
    (hg : HasDerivAt g (gp x) x) (hgp : HasDerivAt gp gpp x)
    (hfODE : (x : ℂ) ^ 2 * fpp + (x : ℂ) * fp x -
      ((x : ℂ) ^ 2 + ν ^ 2) * f x = 0)
    (hgODE : (x : ℂ) ^ 2 * gpp + (x : ℂ) * gp x -
      ((x : ℂ) ^ 2 + ν ^ 2) * g x = 0) :
    HasDerivAt (wronskian f fp g gp) 0 x := by
  have hd := ((hasDerivAt_id x).ofReal_comp).mul ((hf.mul hgp).sub (hfp.mul hg))
  convert! hd using 1
  simp only [Complex.ofReal_one, id_eq, one_mul, Pi.mul_apply, Pi.sub_apply]
  symm
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  apply (mul_eq_zero.mp ?_).resolve_left hx0
  linear_combination f x * hgODE - g x * hfODE

theorem wronskian_constant {ν : ℂ} {b : ℝ} {f fp fpp g gp gpp : ℝ → ℂ}
    (hf : ∀ x ∈ Ioo 0 b, HasDerivAt f (fp x) x)
    (hfp : ∀ x ∈ Ioo 0 b, HasDerivAt fp (fpp x) x)
    (hg : ∀ x ∈ Ioo 0 b, HasDerivAt g (gp x) x)
    (hgp : ∀ x ∈ Ioo 0 b, HasDerivAt gp (gpp x) x)
    (hfODE : ∀ x ∈ Ioo 0 b, (x : ℂ) ^ 2 * fpp x + (x : ℂ) * fp x -
      ((x : ℂ) ^ 2 + ν ^ 2) * f x = 0)
    (hgODE : ∀ x ∈ Ioo 0 b, (x : ℂ) ^ 2 * gpp x + (x : ℂ) * gp x -
      ((x : ℂ) ^ 2 + ν ^ 2) * g x = 0) :
    ∃ W : ℂ, ∀ x ∈ Ioo 0 b, wronskian f fp g gp x = W := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 b) :=
    hasDerivAt_wronskian (ν := ν) hx.1 (hf x hx) (hfp x hx) (hg x hx) (hgp x hx)
      (hfODE x hx) (hgODE x hx)
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) b).isPreconnected
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).deriv)

theorem wronskian_eq_of_limit {ν : ℂ} {b : ℝ} (hb : 0 < b)
    {f fp fpp g gp gpp : ℝ → ℂ} {W : ℂ}
    (hf : ∀ x ∈ Ioo 0 b, HasDerivAt f (fp x) x)
    (hfp : ∀ x ∈ Ioo 0 b, HasDerivAt fp (fpp x) x)
    (hg : ∀ x ∈ Ioo 0 b, HasDerivAt g (gp x) x)
    (hgp : ∀ x ∈ Ioo 0 b, HasDerivAt gp (gpp x) x)
    (hfODE : ∀ x ∈ Ioo 0 b, (x : ℂ) ^ 2 * fpp x + (x : ℂ) * fp x -
      ((x : ℂ) ^ 2 + ν ^ 2) * f x = 0)
    (hgODE : ∀ x ∈ Ioo 0 b, (x : ℂ) ^ 2 * gpp x + (x : ℂ) * gp x -
      ((x : ℂ) ^ 2 + ν ^ 2) * g x = 0)
    (hlim : Tendsto (wronskian f fp g gp) (𝓝[>] 0) (𝓝 W)) :
    ∀ x ∈ Ioo 0 b, wronskian f fp g gp x = W := by
  obtain ⟨C, hC⟩ := wronskian_constant hf hfp hg hgp hfODE hgODE
  have he : wronskian f fp g gp =ᶠ[𝓝[>] 0] fun _ => C := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds]
      with x hx hxb
    exact hC x ⟨hx, hxb⟩
  have hCW : C = W := tendsto_nhds_unique (tendsto_const_nhds.congr' he.symm) hlim
  simpa only [hCW] using hC

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselConnection/ConnectionAlgebra.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open BesselTransform BesselSeries

lemma wronskian_elimination (f fp g gp h hp : ℝ → ℂ) (x : ℝ) :
    wronskian g gp h hp x * f x =
      wronskian f fp h hp x * g x - wronskian f fp g gp x * h x := by
  unfold wronskian
  ring

theorem K_eq_connection_of_wronskians {ν : ℂ} {x : ℝ} {ip im : ℝ → ℂ}
    (hSin : Complex.sin ((Real.pi : ℂ) * ν) ≠ 0)
    (hp : wronskian (K ν) (firstDerivative ν) (fun x => I ν x) ip x = 1)
    (hm : wronskian (K ν) (firstDerivative ν) (fun x => I (-ν) x) im x = 1)
    (hdet : wronskian (fun x => I (-ν) x) im (fun x => I ν x) ip x =
      2 * Complex.sin ((Real.pi : ℂ) * ν) / (Real.pi : ℂ)) :
    K ν x = (Real.pi : ℂ) / (2 * Complex.sin ((Real.pi : ℂ) * ν)) * (I (-ν) x - I ν x) := by
  have h := wronskian_elimination (K ν) (firstDerivative ν)
    (fun x => I (-ν) x) im (fun x => I ν x) ip x
  rw [hp, hm, hdet, one_mul, one_mul] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  field_simp at h
  linear_combination h

lemma gamma_wronskian_coefficient (ν : ℂ) :
    2 * ν / (Complex.Gamma (1 - ν) * Complex.Gamma (ν + 1)) =
      2 * Complex.sin ((Real.pi : ℂ) * ν) / (Real.pi : ℂ) := by
  by_cases hν : ν = 0
  · simp [hν]
  rw [Complex.Gamma_add_one ν hν]
  calc
    _ = (ν * 2) / (ν * (Complex.Gamma ν * Complex.Gamma (1 - ν))) := by
      congr 1 <;> ring
    _ = 2 / (Complex.Gamma ν * Complex.Gamma (1 - ν)) := mul_div_mul_left _ _ hν
    _ = _ := by rw [Complex.Gamma_mul_Gamma_one_sub, div_div_eq_mul_div]

lemma sin_pi_imag_ne_zero {t : ℝ} (ht : t ≠ 0) :
    Complex.sin ((Real.pi : ℂ) * ((t : ℂ) * Complex.I)) ≠ 0 := by
  rw [← mul_assoc, Complex.sin_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_sinh]
  apply mul_ne_zero _ Complex.I_ne_zero
  exact Complex.ofReal_ne_zero.mpr (mt Real.sinh_eq_zero.mp (mul_ne_zero Real.pi_ne_zero ht))

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselConnection/IDerivativeLimit.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open Filter Set BesselSeries
open scoped Topology

theorem tendsto_cpow_neg_mul_IFirst {ν : ℂ} (hν : -(1 / 2 : ℝ) ≤ ν.re) :
    Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ (-ν) * (x : ℂ) * IFirst ν x)
      (𝓝[>] 0) (𝓝 (ν / Complex.Gamma (ν + 1))) := by
  have hsq : Tendsto (fun x : ℝ => (x : ℂ) ^ 2 / 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => (x : ℂ) ^ 2 / 2) := by fun_prop
    have ht : Tendsto (fun x : ℝ => (x : ℂ) ^ 2 / 2) (𝓝 0) (𝓝 0) := by
      simpa using hc.continuousAt.tendsto (x := (0 : ℝ))
    exact ht.mono_left nhdsWithin_le_nhds
  have h := ((tendsto_cpow_neg_mul_I ν).const_mul ν).add
    (hsq.mul (tendsto_cpow_neg_mul_I (ν + 1)))
  simp only [← div_eq_mul_inv, zero_div, add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxp : 0 < x := hx
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxp.ne'
  have ha : ((x / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hp : ((x / 2 : ℝ) : ℂ) ^ ν ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl ha)
  rw [IFirst_order_shift hν hx0]
  rw [show -(ν + 1) = -ν - 1 by ring, Complex.cpow_sub _ _ ha, Complex.cpow_one]
  simp only [Complex.cpow_neg]
  push_cast
  field_simp

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselConnection/Recurrence.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

open BesselTransform

def recurrenceBoundary (ν : ℂ) (x v : ℝ) : ℂ :=
  (Real.exp (-x * Real.cosh v) : ℂ) * Complex.sinh (ν * (v : ℂ))

def recurrenceIntegrand (ν : ℂ) (x v : ℝ) : ℂ :=
  ν * kIntegrand ν x v - (x : ℂ) * firstIntegrand ν x v - (x : ℂ) * kIntegrand (ν + 1) x v

lemma hasDerivAt_recurrenceBoundary (ν : ℂ) (x v : ℝ) :
    HasDerivAt (recurrenceBoundary ν x) (recurrenceIntegrand ν x v) v := by
  have hE := (((Real.hasDerivAt_cosh v).const_mul (-x)).exp).ofReal_comp
  have hV := (hasDerivAt_id v).ofReal_comp.const_mul ν
  have hS := (Complex.hasDerivAt_sinh (ν * (v : ℂ))).comp v hV
  have hplus : Complex.cosh ((ν + 1) * (v : ℂ)) =
      Complex.cosh (ν * (v : ℂ)) * (Real.cosh v : ℂ) +
        Complex.sinh (ν * (v : ℂ)) * (Real.sinh v : ℂ) := by
    rw [add_mul, one_mul, Complex.cosh_add, Complex.ofReal_cosh, Complex.ofReal_sinh]
  convert! hE.mul hS using 1
  simp only [recurrenceIntegrand, firstIntegrand, kIntegrand, Function.comp_apply,
    id_eq, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, hplus]
  ring

lemma norm_recurrenceBoundary_le (ν : ℂ) (x v : ℝ) :
    ‖recurrenceBoundary ν x v‖ ≤ SpectralKernel.integrand |ν.re| x v := by
  rw [recurrenceBoundary, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have h := norm_sinh_le_real_cosh (ν * (v : ℂ))
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
  simpa only [SpectralKernel.integrand, cosh_abs_order] using
    mul_le_mul_of_nonneg_left h (Real.exp_pos (-x * Real.cosh v)).le

lemma tendsto_recurrenceBoundary_atTop (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Tendsto (recurrenceBoundary ν x) atTop (𝓝 0) :=
  squeeze_zero_norm (norm_recurrenceBoundary_le ν x) (tendsto_real_integrand_atTop |ν.re| hx)

theorem K_derivative_recurrence (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) * firstDerivative ν x = ν * K ν x - (x : ℂ) * K (ν + 1) x := by
  have h0 := integrable_kIntegrand ν hx
  have h1 := integrable_firstIntegrand ν hx
  have hp := integrable_kIntegrand (ν + 1) hx
  have hi : IntegrableOn (recurrenceIntegrand ν x) (Ici 0) :=
    ((h0.const_mul ν).sub (h1.const_mul (x : ℂ))).sub (hp.const_mul (x : ℂ))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun v _ => hasDerivAt_recurrenceBoundary ν x v)
    (hi.mono_set Ioi_subset_Ici_self) (tendsto_recurrenceBoundary_atTop ν hx)
  simp only [recurrenceBoundary, Complex.ofReal_zero, mul_zero, Complex.sinh_zero,
    sub_zero] at h
  rw [← integral_Ici_eq_integral_Ioi] at h
  change (∫ v in Ici (0 : ℝ), ν * kIntegrand ν x v -
    (x : ℂ) * firstIntegrand ν x v - (x : ℂ) * kIntegrand (ν + 1) x v) = 0 at h
  have hSub : Integrable (fun v => ν * kIntegrand ν x v - (x : ℂ) * firstIntegrand ν x v)
      (volume.restrict (Ici 0)) := by
    convert! (h0.const_mul ν).sub (h1.const_mul (x : ℂ)) using 1
  rw [integral_sub hSub (hp.const_mul (x : ℂ)),
    integral_sub (h0.const_mul ν) (h1.const_mul (x : ℂ)), integral_const_mul,
    integral_const_mul, integral_const_mul] at h
  change ν * K ν x - (x : ℂ) * firstDerivative ν x - (x : ℂ) * K (ν + 1) x = 0 at h
  linear_combination -h

theorem tendsto_cpow_mul_firstDerivative {ν : ℂ} (hν : 0 < ν.re) :
    Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ ν * (x : ℂ) * firstDerivative ν x)
      (𝓝[>] 0) (𝓝 (-ν * Complex.Gamma ν / 2)) := by
  have hp : 0 < (ν + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hz : ν ≠ 0 := by intro h; simp [h] at hν
  have h := ((tendsto_cpow_mul_K hν).const_mul ν).sub
    ((tendsto_cpow_mul_K hp).const_mul 2)
  have hlim : ν * (Complex.Gamma ν / 2) - 2 * (Complex.Gamma (ν + 1) / 2) =
      -ν * Complex.Gamma ν / 2 := by rw [Complex.Gamma_add_one ν hz]; ring
  rw [hlim] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxp : 0 < x := hx
  have ha : ((x / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.cpow_add _ _ ha, Complex.cpow_one]
  push_cast
  have hr := K_derivative_recurrence ν hx
  linear_combination -((x : ℂ) / 2) ^ ν * hr

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselConnection/WronskianLimit.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open Set Filter
open scoped Topology

open BesselTransform BesselSeries

theorem tendsto_wronskian_of_frobenius {ν : ℂ} {f fp g gp : ℝ → ℂ} {F Fp G Gp : ℂ}
    (hf : Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ ν * f x) (𝓝[>] 0) (𝓝 F))
    (hfp : Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ ν * (x : ℂ) * fp x)
      (𝓝[>] 0) (𝓝 Fp))
    (hg : Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ (-ν) * g x) (𝓝[>] 0) (𝓝 G))
    (hgp : Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ (-ν) * (x : ℂ) * gp x)
      (𝓝[>] 0) (𝓝 Gp)) :
    Tendsto (wronskian f fp g gp) (𝓝[>] 0) (𝓝 (F * Gp - Fp * G)) := by
  apply ((hf.mul hgp).sub (hfp.mul hg)).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxp : 0 < x := hx
  have ha : ((x / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hp : ((x / 2 : ℝ) : ℂ) ^ ν ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl ha)
  rw [Complex.cpow_neg]
  unfold wronskian
  field_simp

theorem tendsto_wronskian_K_I {ν : ℂ} (hν : 0 < ν.re) {ip : ℝ → ℂ}
    (hip : Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ (-ν) * (x : ℂ) * ip x)
      (𝓝[>] 0) (𝓝 (ν / Complex.Gamma (ν + 1)))) :
    Tendsto (wronskian (K ν) (firstDerivative ν) (fun x => I ν x) ip)
      (𝓝[>] 0) (𝓝 1) := by
  have h := tendsto_wronskian_of_frobenius (tendsto_cpow_mul_K hν)
    (tendsto_cpow_mul_firstDerivative hν) (tendsto_cpow_neg_mul_I ν) hip
  have hn : ν ≠ 0 := by intro h; simp [h] at hν
  have hGamma : Complex.Gamma ν ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hν
  have he : Complex.Gamma ν / 2 * (ν / Complex.Gamma (ν + 1)) -
      (-ν * Complex.Gamma ν / 2) * (Complex.Gamma (ν + 1))⁻¹ = 1 := by
    rw [Complex.Gamma_add_one ν hn]
    field_simp
    norm_num
  rwa [he] at h

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselConnection/IWronskian.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open Filter Set BesselSeries
open scoped Topology

theorem tendsto_wronskian_I_neg_I {ν : ℂ} (hν : ν ∈ orderStrip) :
    Tendsto (wronskian (fun x => I (-ν) x) (fun x => IFirst (-ν) x)
      (fun x => I ν x) (fun x => IFirst ν x)) (𝓝[>] 0)
      (𝓝 (2 * Complex.sin ((Real.pi : ℂ) * ν) / (Real.pi : ℂ))) := by
  have hnp : -(1 / 2 : ℝ) ≤ ν.re := hν.1.le
  have hnm : -(1 / 2 : ℝ) ≤ (-ν).re := by simp only [Complex.neg_re]; linarith [hν.2]
  have hm : Tendsto (fun x : ℝ => ((x / 2 : ℝ) : ℂ) ^ ν * (x : ℂ) * IFirst (-ν) x)
      (𝓝[>] 0) (𝓝 (-ν / Complex.Gamma (1 - ν))) := by
    simpa only [neg_neg, neg_add_eq_sub] using tendsto_cpow_neg_mul_IFirst hnm
  have h := tendsto_wronskian_of_frobenius (tendsto_cpow_mul_I_neg ν) hm
    (tendsto_cpow_neg_mul_I ν) (tendsto_cpow_neg_mul_IFirst hnp)
  have he : (Complex.Gamma (1 - ν))⁻¹ * (ν / Complex.Gamma (ν + 1)) -
      (-ν / Complex.Gamma (1 - ν)) * (Complex.Gamma (ν + 1))⁻¹ =
      2 * ν / (Complex.Gamma (1 - ν) * Complex.Gamma (ν + 1)) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rwa [he, gamma_wronskian_coefficient] at h

theorem wronskian_I_neg_I {ν : ℂ} (hν : ν ∈ orderStrip) {x : ℝ}
    (hx : 0 < x) (hx' : x < 1 / 4) :
    wronskian (fun x => I (-ν) x) (fun x => IFirst (-ν) x)
      (fun x => I ν x) (fun x => IFirst ν x) x =
      2 * Complex.sin ((Real.pi : ℂ) * ν) / (Real.pi : ℂ) := by
  have hnp : -(1 / 2 : ℝ) ≤ ν.re := hν.1.le
  have hnm : -(1 / 2 : ℝ) ≤ (-ν).re := by simp only [Complex.neg_re]; linarith [hν.2]
  apply wronskian_eq_of_limit (ν := ν) (b := (1 / 4 : ℝ)) (by norm_num)
    (fpp := fun x => ISecond (-ν) x) (gpp := fun x => ISecond ν x)
    (fun y hy => hasDerivAt_I hnm hy.1 hy.2)
    (fun y hy => hasDerivAt_IFirst hnm hy.1 hy.2)
    (fun y hy => hasDerivAt_I hnp hy.1 hy.2)
    (fun y hy => hasDerivAt_IFirst hnp hy.1 hy.2)
    (fun y hy => ?_) (fun y hy => ?_) (tendsto_wronskian_I_neg_I hν) x ⟨hx, hx'⟩
  · have h := I_bessel_equation hnm (Complex.ofReal_ne_zero.mpr (ne_of_gt hy.1))
      (small_argument_norm hy.1 hy.2)
    simpa only [neg_sq] using h
  · exact I_bessel_equation hnp (Complex.ofReal_ne_zero.mpr (ne_of_gt hy.1))
      (small_argument_norm hy.1 hy.2)

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselConnection/KWronskian.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselConnection

noncomputable section

open Filter Set BesselTransform BesselSeries
open scoped Topology

lemma wronskian_K_I_pos {ν : ℂ} (hν : 0 < ν.re) {x : ℝ}
    (hx : 0 < x) (hx' : x < 1 / 4) :
    wronskian (K ν) (firstDerivative ν) (fun x => I ν x) (fun x => IFirst ν x) x = 1 := by
  have hν' : -(1 / 2 : ℝ) ≤ ν.re := by linarith
  apply wronskian_eq_of_limit (ν := ν) (b := (1 / 4 : ℝ)) (by norm_num)
    (fpp := secondDerivative ν) (gpp := fun x => ISecond ν x)
    (fun y hy => hasDerivAt_K ν hy.1)
    (fun y hy => hasDerivAt_firstDerivative ν hy.1)
    (fun y hy => hasDerivAt_I hν' hy.1 hy.2)
    (fun y hy => hasDerivAt_IFirst hν' hy.1 hy.2)
    (fun y hy => K_bessel_equation ν hy.1) (fun y hy => ?_)
    (tendsto_wronskian_K_I hν (tendsto_cpow_neg_mul_IFirst hν')) x ⟨hx, hx'⟩
  exact I_bessel_equation hν' (Complex.ofReal_ne_zero.mpr (ne_of_gt hy.1))
    (small_argument_norm hy.1 hy.2)

lemma analyticOnNhd_wronskian_K_I {x : ℝ} (hx : 0 < x) (hx' : x < 1 / 4) :
    AnalyticOnNhd ℂ (fun ν =>
      wronskian (K ν) (firstDerivative ν) (fun x => I ν x) (fun x => IFirst ν x) x)
      orderStrip := by
  intro ν hν
  have hx1 : x < 1 := by linarith
  have hK := analyticOnNhd_K_order hx ν (mem_univ ν)
  have hKp := analyticOnNhd_firstDerivative_order hx ν (mem_univ ν)
  have hI := analyticOnNhd_I_order hx hx1 ν (orderStrip_subset_orderDomain hν)
  have hIp := analyticOnNhd_IFirst_order hx hx1 ν (orderStrip_subset_orderDomain hν)
  exact analyticAt_const.mul ((hK.mul hIp).sub (hKp.mul hI))

theorem wronskian_K_I {ν : ℂ} (hν : ν ∈ orderStrip) {x : ℝ}
    (hx : 0 < x) (hx' : x < 1 / 4) :
    wronskian (K ν) (firstDerivative ν) (fun x => I ν x) (fun x => IFirst ν x) x = 1 :=
  eq_one_on_orderStrip (analyticOnNhd_wronskian_K_I hx hx')
    (fun _ _ hpos => wronskian_K_I_pos hpos hx hx') ν hν

end
end Erdos287.BesselConnection
end

-- Source: Erdos287/BesselTransform/KFrequencyBase.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder MeasureTheory Set

def kShiftAngle (y : ℝ) : ℝ := Real.pi / 2 - 1 / y

lemma kShiftAngle_bounds {y : ℝ} (hy : 2 ≤ y) :
    0 ≤ kShiftAngle y ∧ kShiftAngle y < Real.pi / 2 := by
  have hyp : 0 < y := by linarith
  have hi : 1 / y ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hy
  dsimp [kShiftAngle]
  constructor <;> linarith [Real.pi_gt_three, one_div_pos.mpr hyp]

lemma kShiftAngle_cos_lower {y : ℝ} (hy : 2 ≤ y) :
    1 / (2 * y) ≤ Real.cos (kShiftAngle y) := by
  have hyp : 0 < y := by linarith
  have hi : 1 / y ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hy
  rw [kShiftAngle, Real.cos_pi_div_two_sub]
  have hs := Real.mul_le_sin (show 0 ≤ 1 / y by positivity)
    (show 1 / y ≤ Real.pi / 2 by linarith [Real.pi_gt_three])
  have hπ : (1 / 2 : ℝ) ≤ 2 / Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by nlinarith [Real.pi_lt_four])
  have hm := mul_le_mul_of_nonneg_right hπ (show 0 ≤ 1 / y by positivity)
  have he : (1 / 2 : ℝ) * (1 / y) = 1 / (2 * y) := by ring
  rw [he] at hm
  exact hm.trans hs

lemma kShiftAngle_prefactor {y : ℝ} (hy : 2 ≤ y) :
    Real.cosh (Real.pi * y / 2) * Real.exp (-y * kShiftAngle y) ≤ Real.exp 1 := by
  have hyp : 0 < y := by linarith
  calc
    _ ≤ Real.exp (Real.pi * y / 2) * Real.exp (-y * kShiftAngle y) :=
      mul_le_mul_of_nonneg_right
        (SpectralKernel.cosh_le_exp_of_nonneg (by positivity)) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      unfold kShiftAngle
      field_simp
      ring

lemma realK_nonneg (r x : ℝ) : 0 ≤ SpectralKernel.K r x :=
  integral_nonneg (fun v ↦ SpectralKernel.integrand_nonneg r x v)

theorem cosh_mul_norm_K_imag_upper {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (hy : 2 ≤ y) :
    Real.cosh (Real.pi * y / 2) * ‖K ((y : ℂ) * Complex.I) x‖ ≤
      Real.exp 1 * (Real.log (2 / x) + Real.log (2 * y) + 2) := by
  have hyp : 0 < y := by linarith
  have hδ := kShiftAngle_bounds hy
  have hc : 0 < Real.cos (kShiftAngle y) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ.2⟩
  have ha : 0 < x * Real.cos (kShiftAngle y) := mul_pos hx hc
  have hasmall : x * Real.cos (kShiftAngle y) ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_left (Real.cos_le_one _) hx.le).trans (by simpa using hx')
  have harg : x / (2 * y) ≤ x * Real.cos (kShiftAngle y) := by
    have hm := mul_le_mul_of_nonneg_left (kShiftAngle_cos_lower hy) hx.le
    simpa only [mul_one_div] using hm
  have hrecip : 2 / (x * Real.cos (kShiftAngle y)) ≤ (2 / x) * (2 * y) := by
    calc
      _ ≤ 2 / (x / (2 * y)) := div_le_div_of_nonneg_left (by norm_num) (by positivity) harg
      _ = _ := by field_simp
  have hlog := Real.log_le_log (show 0 < 2 / (x * Real.cos (kShiftAngle y)) by positivity) hrecip
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  have hK := norm_K_imag_le_shift hx hyp.le hδ.1 hδ.2
  have hK₀ := realK_small_upper ha hasmall (r := 0) (by norm_num) (by norm_num)
  simp only [Real.rpow_zero, mul_one] at hK₀
  calc
    _ ≤ (Real.cosh (Real.pi * y / 2) * Real.exp (-y * kShiftAngle y)) *
        SpectralKernel.K 0 (x * Real.cos (kShiftAngle y)) := by
      have h := mul_le_mul_of_nonneg_left hK (Real.cosh_pos (Real.pi * y / 2)).le
      nlinarith
    _ ≤ Real.exp 1 * SpectralKernel.K 0 (x * Real.cos (kShiftAngle y)) :=
      mul_le_mul_of_nonneg_right (kShiftAngle_prefactor hy) (realK_nonneg _ _)
    _ ≤ Real.exp 1 * (Real.log (2 / (x * Real.cos (kShiftAngle y))) + 2) :=
      mul_le_mul_of_nonneg_left hK₀ (Real.exp_pos _).le
    _ ≤ _ := by gcongr

lemma K_neg_order (ν : ℂ) (x : ℝ) : K (-ν) x = K ν x := by
  simp [K, kIntegrand, neg_mul, Complex.cosh_neg]

lemma K_imag_abs_order (y x : ℝ) :
    K (((|y| : ℝ) : ℂ) * Complex.I) x = K ((y : ℂ) * Complex.I) x := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
  · rw [abs_of_nonpos hy, Complex.ofReal_neg, neg_mul, K_neg_order]

lemma norm_cosh_real_frequency (t : ℝ) :
    ‖Complex.cosh ((Real.pi : ℂ) * (t : ℂ))‖ = Real.cosh (Real.pi * |t|) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos _), ← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos]

theorem norm_oppositeSignKernel_largeFrequency_base {x t : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1 / 100) (ht : 1 ≤ |t|) :
    ‖oppositeSignKernel t x‖ ≤
      2 * Real.exp 1 * (Real.log (2 / x) + Real.log (4 * |t|) + 2) := by
  have hK := cosh_mul_norm_K_imag_upper hx hx' (y := 2 * |t|) (by linarith)
  have he : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hKa : K (2 * Complex.I * (t : ℂ)) x = K (((2 * |t| : ℝ) : ℂ) * Complex.I) x := by
    rw [he, ← K_imag_abs_order]
    congr 3
    simp [abs_mul]
  rw [oppositeSignKernel, norm_mul, norm_mul, norm_cosh_real_frequency, hKa]
  have hc : Real.cosh (Real.pi * (2 * |t|) / 2) = Real.cosh (Real.pi * |t|) := by congr 1; ring
  rw [hc, show 2 * (2 * |t|) = 4 * |t| by ring] at hK
  calc
    _ ≤ 2 * (Real.cosh (Real.pi * |t|) * ‖K (((2 * |t| : ℝ) : ℂ) * Complex.I) x‖) := by
      have h := mul_le_mul_of_nonneg_right norm_four_div_pi
        (show 0 ≤ Real.cosh (Real.pi * |t|) * ‖K (((2 * |t| : ℝ) : ℂ) * Complex.I) x‖ by positivity)
      nlinarith
    _ ≤ _ := by nlinarith

theorem norm_oppositeSignKernel_largeFrequency_support_base {x Y t : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1 / 100) (hY : 1 ≤ Y)
    (hlo : Real.exp (-10) ≤ Y * x) (ht : 1 ≤ |t|) :
    ‖oppositeSignKernel t x‖ ≤
      32 * Real.exp 1 * (1 + Real.log (2 * Y)) * |t| ^ 2 := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hL := log_argument_support_upper hx (by linarith) hlo
  have hL' : Real.log (2 / x) + 2 ≤ 12 * (1 + Real.log (2 * Y)) := by linarith
  have hsq : 1 ≤ |t| ^ 2 := by nlinarith
  have hlogt := Real.log_le_sub_one_of_pos (show 0 < 4 * |t| by linarith)
  have hlogt' : Real.log (4 * |t|) ≤ 4 * |t| ^ 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 12 * (1 + Real.log (2 * Y)) by positivity)
  have hsum : Real.log (2 / x) + Real.log (4 * |t|) + 2 ≤
      16 * (1 + Real.log (2 * Y)) * |t| ^ 2 := by
    have hpos := mul_nonneg hlog (sq_nonneg |t|)
    nlinarith
  calc
    _ ≤ 2 * Real.exp 1 * (Real.log (2 / x) + Real.log (4 * |t|) + 2) :=
      norm_oppositeSignKernel_largeFrequency_base hx hx' ht
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * Real.exp 1 by positivity)]

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/KOperatorBudget.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology BigOperators ContDiff

lemma kMode_eq_power (f : ℝ → ℂ) (k j : ℕ) (u : ℝ) :
    kMode f k j u = ((Real.exp u : ℂ) ^ 2) ^ k * iteratedDeriv j f u := by
  rw [kMode, Complex.exp_nat_mul, ← Complex.ofReal_exp, pow_mul]

def kCubicCoeff (V : ℝ) (j : Fin 7) : ℝ :=
  match (j : ℕ) with
  | 0 => V ^ 3 - 20 * V ^ 2 + 16 * V
  | 1 => 32 * V - 12 * V ^ 2
  | 2 => 28 * V - 3 * V ^ 2
  | 3 => 12 * V
  | 4 => 3 * V
  | 5 => 0
  | _ => -1

lemma abs_kCubicCoeff_le {V : ℝ} (hV : 0 ≤ V) (hV' : V ≤ 1) (j : Fin 7) :
    |kCubicCoeff V j| ≤ 100 := by
  have h₂ : V ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hV hV' 2
  have h₃ : V ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ hV hV' 3
  have h₃p : 0 ≤ V ^ 3 := pow_nonneg hV _
  fin_cases j <;> simp only [kCubicCoeff] <;> apply abs_le.mpr <;> constructor <;>
    nlinarith [sq_nonneg V]

lemma kTestOperator_cube_coefficients {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (u : ℝ) :
    kTestOperator (kTestOperator (kTestOperator f)) u =
      ∑ j : Fin 7, (kCubicCoeff (Real.exp u ^ 2) j : ℂ) * iteratedDeriv (j : ℕ) f u := by
  rw [kTestOperator_cube hf]
  simp only [kMode_eq_power]
  norm_num [Fin.sum_univ_succ, kCubicCoeff]
  ring

lemma norm_kTestOperator_cube_le {Y : ℝ} (g : LogTest Y) (u : ℝ) :
    ‖kTestOperator (kTestOperator (kTestOperator g.profile)) u‖ ≤
      100 * ∑ j : Fin 7, ‖iteratedDeriv (j : ℕ) g.profile u‖ := by
  rw [kTestOperator_cube_coefficients g.smooth]
  calc
    _ ≤ ∑ j : Fin 7, ‖(kCubicCoeff (Real.exp u ^ 2) j : ℂ) * iteratedDeriv (j : ℕ) g.profile u‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j : Fin 7, 100 * ‖iteratedDeriv (j : ℕ) g.profile u‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      by_cases hu : iteratedDeriv (j : ℕ) g.profile u = 0
      · simp [hu]
      · have hts := g.tsupport_iteratedDeriv_subset (j : ℕ) (subset_tsupport _ hu)
        have hs := g.small_on_tsupport hts
        have hsq := BesselSeries.small_argument_sq (Real.exp_pos u).le hs
        have hV : Real.exp u ^ 2 ≤ 1 := by linarith
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_kCubicCoeff_le (sq_nonneg _) hV j) (norm_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

theorem integral_norm_kTestOperator_cube_le {Y : ℝ} (g : LogTest Y) :
    (∫ u : ℝ, ‖kTestOperator (kTestOperator (kTestOperator g.profile)) u‖) ≤
      100 * derivativeBudget g := by
  have hsmooth := kTestOperator_smooth (kTestOperator_smooth (kTestOperator_smooth g.smooth))
  have hcompact := kTestOperator_compact (kTestOperator_compact (kTestOperator_compact g.compact))
  have hi : Integrable (kTestOperator (kTestOperator (kTestOperator g.profile))) volume :=
    hsmooth.continuous.integrable_of_hasCompactSupport hcompact
  have hsum : Integrable (fun u : ℝ ↦ 100 * ∑ j : Fin 7, ‖iteratedDeriv (j : ℕ) g.profile u‖) :=
    (integrable_finsetSum Finset.univ (fun (j : Fin 7) _ ↦ (g.iteratedDeriv_integrable (j : ℕ)).norm)).const_mul 100
  calc
    _ ≤ ∫ u : ℝ, 100 * ∑ j : Fin 7, ‖iteratedDeriv (j : ℕ) g.profile u‖ :=
      integral_mono hi.norm hsum (norm_kTestOperator_cube_le g)
    _ = 100 * ∑ j : Fin 7, ∫ u : ℝ, ‖iteratedDeriv (j : ℕ) g.profile u‖ := by
      rw [integral_const_mul, integral_finsetSum _ (fun (j : Fin 7) _ ↦ (g.iteratedDeriv_integrable (j : ℕ)).norm)]
    _ = _ := by congr 1

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/KSmallFrequency.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open BesselOrder

lemma norm_oppositeSignKernel_smallFrequency_le {x t : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 100)
    (ht : |t| ≤ 1) :
    ‖oppositeSignKernel t x‖ ≤ 2 * Real.exp 4 * (Real.log (2 / x) + 2) := by
  have hν : (2 * Complex.I * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
  have hK := norm_K_small_upper hx hx' (ν := 2 * Complex.I * (t : ℂ)) (by rw [hν]; norm_num)
  simp only [hν, abs_zero, Real.rpow_zero, mul_one] at hK
  have hc : ‖Complex.cosh ((Real.pi : ℂ) * (t : ℂ))‖ ≤ Real.exp 4 := by
    have h := norm_cosh_le_real_cosh ((Real.pi : ℂ) * (t : ℂ))
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
    calc
      _ ≤ Real.cosh (Real.pi * t) := h
      _ = Real.cosh |Real.pi * t| := (Real.cosh_abs _).symm
      _ ≤ Real.exp |Real.pi * t| := SpectralKernel.cosh_le_exp_of_nonneg (abs_nonneg _)
      _ ≤ _ := Real.exp_le_exp.mpr (by rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_lt_four, abs_nonneg t])
  rw [oppositeSignKernel, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul norm_four_div_pi hc (norm_nonneg _) (by norm_num)) hK
    (norm_nonneg _) (by positivity)

lemma k_smallFrequency_numeric_constant : (384 : ℝ) * Real.exp 4 ≤ Real.exp 200 := by
  have he : (384 : ℝ) ≤ Real.exp 196 := by
    have h := Real.add_one_le_exp (98 : ℝ)
    rw [show (196 : ℝ) = 98 + 98 by norm_num, Real.exp_add]
    nlinarith
  calc
    _ ≤ Real.exp 196 * Real.exp 4 := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; norm_num

lemma norm_oppositeSignKernel_smallFrequency_support_le {x Y t : ℝ}
    (hx : 0 < x) (hx' : x ≤ 1 / 100) (hY : 1 ≤ Y)
    (hlo : Real.exp (-10) ≤ Y * x) (ht : |t| ≤ 1) :
    ‖oppositeSignKernel t x‖ ≤ Real.exp 200 * (1 + Real.log (2 * Y)) / (1 + |t|) ^ 4 := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hL := log_argument_support_upper hx (by linarith) hlo
  have hL' : Real.log (2 / x) + 2 ≤ 12 * (1 + Real.log (2 * Y)) := by linarith
  have hK := norm_oppositeSignKernel_smallFrequency_le hx hx' ht
  have hK' : ‖oppositeSignKernel t x‖ ≤ 24 * Real.exp 4 * (1 + Real.log (2 * Y)) := by
    have hm := mul_le_mul_of_nonneg_left hL' (show 0 ≤ 2 * Real.exp 4 by positivity)
    nlinarith
  have hden : (1 + |t|) ^ 4 ≤ (16 : ℝ) := by
    convert pow_le_pow_left₀ (show 0 ≤ 1 + |t| by positivity) (show 1 + |t| ≤ 2 by linarith) 4 using 1 <;> norm_num
  apply (le_div_iff₀ (by positivity : 0 < (1 + |t|) ^ 4)).mpr
  have hm := mul_le_mul hK' hden (by positivity) (show 0 ≤ 24 * Real.exp 4 * (1 + Real.log (2 * Y)) by positivity)
  have hc := mul_le_mul_of_nonneg_right k_smallFrequency_numeric_constant (show 0 ≤ 1 + Real.log (2 * Y) by positivity)
  nlinarith

theorem oppositeSignTransform_smallFrequency_upper {Y t : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (ht : |t| ≤ 1) :
    ‖oppositeSignTransform g.physical t‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g / (1 + |t|) ^ 4 := by
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have h := oppositeSignTransform_norm_le g t
    (C := Real.exp 200 * (1 + Real.log (2 * Y)) / (1 + |t|) ^ 4) (by positivity) (fun u hu ↦ ?_)
  · convert h using 1 <;> ring
  · have hw := g.window u hu
    exact norm_oppositeSignKernel_smallFrequency_support_le (Real.exp_pos u) hw.2.2 hY hw.1 ht

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/KLargeFrequency.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set
open scoped Topology

lemma LogTest.window_on_tsupport {Y : ℝ} (g : LogTest Y) {u : ℝ} (hu : u ∈ tsupport g.profile) :
    Real.exp (-10) ≤ Y * Real.exp u ∧ Y * Real.exp u ≤ Real.exp 10 ∧ Real.exp u ≤ 1 / 100 := by
  have h₁ : IsClosed {u : ℝ | Real.exp (-10) ≤ Y * Real.exp u} :=
    isClosed_le continuous_const (continuous_const.mul Real.continuous_exp)
  have h₂ : IsClosed {u : ℝ | Y * Real.exp u ≤ Real.exp 10} :=
    isClosed_le (continuous_const.mul Real.continuous_exp) continuous_const
  exact ⟨closure_minimal (fun s hs ↦ (g.window s hs).1) h₁ hu,
    closure_minimal (fun s hs ↦ (g.window s hs).2.1) h₂ hu, g.small_on_tsupport hu⟩

lemma oppositeSignTransform_eq_kTestIntegral {Y : ℝ} (g : LogTest Y) (t : ℝ) :
    oppositeSignTransform g.physical t =
      (4 / Real.pi : ℂ) * Complex.cosh ((Real.pi : ℂ) * (t : ℂ)) * kTestIntegral (2 * t) g.profile := by
  have hν : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [oppositeSignTransform_eq_logIntegral]
  simp_rw [oppositeSignKernel, hν, K_imag_eq_kCosine, mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  unfold kTestIntegral kLog
  ring

lemma oppositeSignTransform_six_parts {Y t : ℝ} (g : LogTest Y) (ht : t ≠ 0) :
    oppositeSignTransform g.physical t = (((2 * t : ℝ) : ℂ)⁻¹ ^ 6) *
      ∫ u : ℝ, oppositeSignKernel t (Real.exp u) *
        kTestOperator (kTestOperator (kTestOperator g.profile)) u := by
  have hy : 2 * t ≠ 0 := mul_ne_zero (by norm_num) ht
  have hp := kTestIntegral_three_parts g.smooth g.compact hy
  rw [oppositeSignTransform_eq_kTestIntegral, hp]
  have hν : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  simp_rw [oppositeSignKernel, hν, K_imag_eq_kCosine, mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  unfold kTestIntegral kLog
  ring

lemma six_derivative_frequency_loss {a : ℝ} (ha : 1 ≤ a) :
    (2 * a)⁻¹ ^ 6 * a ^ 2 ≤ (1 / 4 : ℝ) * (1 + a)⁻¹ ^ 4 := by
  have hap : 0 < a := by linarith
  have hi : (2 * a)⁻¹ ^ 4 ≤ (1 + a)⁻¹ ^ 4 := by
    apply pow_le_pow_left₀ (by positivity) _ 4
    simpa only [one_div] using one_div_le_one_div_of_le
      (show 0 < 1 + a by positivity) (show 1 + a ≤ 2 * a by linarith)
  calc
    _ = (1 / 4 : ℝ) * (2 * a)⁻¹ ^ 4 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (by norm_num)

lemma k_largeFrequency_numeric_constant : (800 : ℝ) * Real.exp 1 ≤ Real.exp 200 := by
  have he : (800 : ℝ) ≤ Real.exp 198 := by
    have h := Real.add_one_le_exp (99 : ℝ)
    rw [show (198 : ℝ) = 99 + 99 by norm_num, Real.exp_add]
    nlinarith
  calc
    _ ≤ Real.exp 198 * Real.exp 1 := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = Real.exp 199 := by rw [← Real.exp_add]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)

theorem oppositeSignTransform_largeFrequency_upper {Y t : ℝ} (g : LogTest Y) (hY : 1 ≤ Y)
    (ht : 1 ≤ |t|) :
    ‖oppositeSignTransform g.physical t‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g / (1 + |t|) ^ 4 := by
  let F := kTestOperator (kTestOperator (kTestOperator g.profile))
  let C : ℝ := 32 * Real.exp 1 * (1 + Real.log (2 * Y)) * |t| ^ 2
  have hlog : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hB : 0 ≤ 1 + Real.log (2 * Y) := by linarith
  have hD : 0 ≤ derivativeBudget g := derivativeBudget_nonneg g
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsmooth := kTestOperator_smooth (kTestOperator_smooth (kTestOperator_smooth g.smooth))
  have hcompact := kTestOperator_compact (kTestOperator_compact (kTestOperator_compact g.compact))
  have hiF : Integrable F volume := hsmooth.continuous.integrable_of_hasCompactSupport hcompact
  have hsupport : tsupport F ⊆ tsupport g.profile :=
    (tsupport_kTestOperator_subset (kTestOperator (kTestOperator g.profile))).trans
      ((tsupport_kTestOperator_subset (kTestOperator g.profile)).trans (tsupport_kTestOperator_subset g.profile))
  have hint : ‖∫ u : ℝ, oppositeSignKernel t (Real.exp u) * F u‖ ≤ C * (100 * derivativeBudget g) := by
    calc
      _ ≤ ∫ u : ℝ, C * ‖F u‖ := by
        apply norm_integral_le_of_norm_le (hiF.norm.const_mul C)
        apply Filter.Eventually.of_forall
        intro u
        by_cases hu : F u = 0
        · simp [hu]
        · have hw := g.window_on_tsupport (hsupport (subset_tsupport F hu))
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (norm_oppositeSignKernel_largeFrequency_support_base (Real.exp_pos u) hw.2.2 hY hw.1 ht)
            (norm_nonneg _)
      _ = C * ∫ u : ℝ, ‖F u‖ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (integral_norm_kTestOperator_cube_le g) hC
  have ht0 : t ≠ 0 := by intro he; norm_num [he] at ht
  rw [oppositeSignTransform_six_parts g ht0, norm_mul, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_mul]
  norm_num only [abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  calc
    _ ≤ (2 * |t|)⁻¹ ^ 6 * (C * (100 * derivativeBudget g)) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    _ = ((2 * |t|)⁻¹ ^ 6 * |t| ^ 2) *
        (3200 * Real.exp 1 * (1 + Real.log (2 * Y)) * derivativeBudget g) := by dsimp [C]; ring
    _ ≤ ((1 / 4 : ℝ) * (1 + |t|)⁻¹ ^ 4) *
        (3200 * Real.exp 1 * (1 + Real.log (2 * Y)) * derivativeBudget g) :=
      mul_le_mul_of_nonneg_right (six_derivative_frequency_loss ht) (by positivity)
    _ = (800 * Real.exp 1) * (1 + Real.log (2 * Y)) * derivativeBudget g * (1 + |t|)⁻¹ ^ 4 := by ring
    _ ≤ _ := by
      rw [div_eq_mul_inv, ← inv_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hD
      exact mul_le_mul_of_nonneg_right k_largeFrequency_numeric_constant hB

theorem oppositeSignTransform_real_upper {Y t : ℝ} (g : LogTest Y) (hY : 1 ≤ Y) :
    ‖oppositeSignTransform g.physical t‖ ≤
      Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g / (1 + |t|) ^ 4 := by
  rcases le_total |t| 1 with ht | ht
  · exact oppositeSignTransform_smallFrequency_upper g hY ht
  · exact oppositeSignTransform_largeFrequency_upper g hY ht

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/KGlobalArgument.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set


set_option maxHeartbeats 600000 in
lemma realK_zero_gaussian_upper {x : ℝ} (hx : 0 < x) :
    SpectralKernel.K 0 x ≤ 4 / Real.sqrt x := by
  have hi : SpectralKernel.K 0 x ≤
      ∫ v in Ici (0 : ℝ), Real.exp (-(x / 8) * v ^ 2) := by
    apply integral_mono_ae (SpectralKernel.integrable_integrand 0 hx)
      (integrable_exp_neg_mul_sq (by positivity : 0 < x / 8)).integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
    simpa only [mul_zero, zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      zero_div, Real.exp_zero, one_mul] using
      SpectralKernel.integrand_le_gaussian (0 : ℝ) hx (show 0 ≤ v from hv)
  rw [integral_Ici_eq_integral_Ioi, integral_gaussian_Ioi] at hi
  have hπ : Real.sqrt (8 * Real.pi) ≤ 8 := by
    have hh := Real.sqrt_le_sqrt (show 8 * Real.pi ≤ (64 : ℝ) by linarith [Real.pi_lt_four])
    norm_num at hh ⊢
    exact hh
  apply hi.trans
  calc
    Real.sqrt (Real.pi / (x / 8)) / 2 = (Real.sqrt (8 * Real.pi) / 2) / Real.sqrt x := by
      rw [show Real.pi / (x / 8) = (8 * Real.pi) / x by ring, Real.sqrt_div (by positivity)]
      ring
    _ ≤ 4 / Real.sqrt x := div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg x)

set_option maxHeartbeats 600000 in
lemma norm_K_imag_global_argument {x y : ℝ} (hx : 0 < x) :
    ‖K ((y : ℂ) * Complex.I) x‖ ≤ 4 / Real.sqrt x := by
  have hK := norm_K_le_realK ((y : ℂ) * Complex.I) hx
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero] at hK
  exact hK.trans (realK_zero_gaussian_upper hx)

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/KGlobalFrequency.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section

open MeasureTheory Set


set_option maxHeartbeats 900000 in
lemma cosh_mul_norm_K_imag_global_large {x y : ℝ} (hx : 0 < x) (hy : 2 ≤ y) :
    Real.cosh (Real.pi * y / 2) * ‖K ((y : ℂ) * Complex.I) x‖ ≤
      8 * Real.exp 1 * Real.sqrt (1 + y) / Real.sqrt x := by
  have hy0 : 0 < y := by linarith
  have hδ := kShiftAngle_bounds hy
  have hc : 0 < Real.cos (kShiftAngle y) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδ.2⟩
  have ha : 0 < x * Real.cos (kShiftAngle y) := mul_pos hx hc
  have hb : 0 < x / (2 * y) := by positivity
  have harg : x / (2 * y) ≤ x * Real.cos (kShiftAngle y) := by
    have hh := mul_le_mul_of_nonneg_left (kShiftAngle_cos_lower hy) hx.le
    simpa only [mul_one_div] using hh
  have hK0 : SpectralKernel.K 0 (x * Real.cos (kShiftAngle y)) ≤
      4 * Real.sqrt (2 * y) / Real.sqrt x := by
    calc
      _ ≤ 4 / Real.sqrt (x * Real.cos (kShiftAngle y)) := realK_zero_gaussian_upper ha
      _ ≤ 4 / Real.sqrt (x / (2 * y)) :=
        div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hb) (Real.sqrt_le_sqrt harg)
      _ = _ := by
        rw [Real.sqrt_div hx.le]
        field_simp
  have hs : Real.sqrt (2 * y) ≤ 2 * Real.sqrt (1 + y) := by
    have hh := Real.sqrt_le_sqrt (show 2 * y ≤ 4 * (1 + y) by linarith)
    simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), (show Real.sqrt (4 : ℝ) = 2 by norm_num)] using hh
  have hK := norm_K_imag_le_shift hx hy0.le hδ.1 hδ.2
  calc
    _ ≤ (Real.cosh (Real.pi * y / 2) * Real.exp (-y * kShiftAngle y)) *
        SpectralKernel.K 0 (x * Real.cos (kShiftAngle y)) := by
      have hh := mul_le_mul_of_nonneg_left hK (Real.cosh_pos (Real.pi * y / 2)).le
      nlinarith
    _ ≤ Real.exp 1 * (4 * Real.sqrt (2 * y) / Real.sqrt x) :=
      mul_le_mul (kShiftAngle_prefactor hy) hK0 (realK_nonneg _ _) (Real.exp_pos _).le
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * Real.exp 1 / Real.sqrt x by positivity)
      convert hh using 1 <;> ring

set_option maxHeartbeats 900000 in
theorem cosh_mul_norm_K_imag_global_argument {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    Real.cosh (Real.pi * y / 2) * ‖K ((y : ℂ) * Complex.I) x‖ ≤
      8 * Real.exp Real.pi * Real.sqrt (1 + y) / Real.sqrt x := by
  by_cases hy2 : 2 ≤ y
  · apply (cosh_mul_norm_K_imag_global_large hx hy2).trans
    gcongr
    linarith [Real.pi_gt_three]
  · have hy2' : y < 2 := lt_of_not_ge hy2
    have hc : Real.cosh (Real.pi * y / 2) ≤ Real.exp Real.pi := by
      apply (SpectralKernel.cosh_le_exp_of_nonneg (by positivity)).trans
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos]
    have hs : (1 : ℝ) ≤ Real.sqrt (1 + y) := Real.one_le_sqrt.mpr (by linarith)
    calc
      _ ≤ Real.exp Real.pi * (4 / Real.sqrt x) :=
        mul_le_mul hc (norm_K_imag_global_argument hx) (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ 8 * Real.exp Real.pi / Real.sqrt x by positivity)
        calc
          Real.exp Real.pi * (4 / Real.sqrt x) = 4 * Real.exp Real.pi / Real.sqrt x := by ring
          _ ≤ 8 * Real.exp Real.pi / Real.sqrt x := by gcongr <;> norm_num
          _ ≤ _ := by convert hh using 1 <;> ring

set_option maxHeartbeats 900000 in
theorem cosh_mul_norm_K_two_imag_global_argument {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Real.cosh (Real.pi * t) * ‖K (2 * Complex.I * (t : ℂ)) x‖ ≤
      16 * Real.exp Real.pi * Real.sqrt (1 + |t|) / Real.sqrt x := by
  have hh := cosh_mul_norm_K_imag_global_argument hx (y := 2 * |t|) (by positivity)
  have he : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hKa : K (2 * Complex.I * (t : ℂ)) x = K (((2 * |t| : ℝ) : ℂ) * Complex.I) x := by
    rw [he, ← K_imag_abs_order]
    congr 3
    simp [abs_mul]
  have hc : Real.cosh (Real.pi * (2 * |t|) / 2) = Real.cosh (Real.pi * t) := by
    rw [show Real.pi * (2 * |t|) / 2 = |Real.pi * t| by rw [abs_mul, abs_of_pos Real.pi_pos]; ring,
      Real.cosh_abs]
  rw [hc, ← hKa] at hh
  have hs : Real.sqrt (1 + 2 * |t|) ≤ 2 * Real.sqrt (1 + |t|) := by
    have hs' := Real.sqrt_le_sqrt (show 1 + 2 * |t| ≤ 4 * (1 + |t|) by linarith [abs_nonneg t])
    simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), (show Real.sqrt (4 : ℝ) = 2 by norm_num)] using hs'
  apply hh.trans
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 8 * Real.exp Real.pi / Real.sqrt x by positivity)
  convert hm using 1 <;> ring

end
end Erdos287.BesselTransform
end

-- Source: Erdos287/BesselTransform/KGlobalKernel.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.BesselTransform

noncomputable section


lemma norm_oppositeSignKernel_global_argument {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ‖oppositeSignKernel (t : ℂ) x‖ ≤
      32 * Real.exp Real.pi * Real.sqrt (1 + |t|) / Real.sqrt x := by
  have hc : Real.cosh (Real.pi * |t|) = Real.cosh (Real.pi * t) := by
    rw [show Real.pi * |t| = |Real.pi * t| by rw [abs_mul, abs_of_pos Real.pi_pos], Real.cosh_abs]
  rw [oppositeSignKernel, norm_mul, norm_mul, norm_cosh_real_frequency, hc]
  calc
    _ ≤ 2 * (Real.cosh (Real.pi * t) * ‖K (2 * Complex.I * (t : ℂ)) x‖) := by
      have hh := mul_le_mul_of_nonneg_right norm_four_div_pi
        (show 0 ≤ Real.cosh (Real.pi * t) * ‖K (2 * Complex.I * (t : ℂ)) x‖ by positivity)
      nlinarith
    _ ≤ 2 * (16 * Real.exp Real.pi * Real.sqrt (1 + |t|) / Real.sqrt x) :=
      mul_le_mul_of_nonneg_left (cosh_mul_norm_K_two_imag_global_argument hx t) (by norm_num)
    _ = _ := by ring

end
end Erdos287.BesselTransform
end

