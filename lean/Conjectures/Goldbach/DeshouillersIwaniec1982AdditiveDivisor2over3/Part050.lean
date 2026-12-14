import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part049
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part002
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part008

section
namespace DiAdditiveResearch.Arithmetic
open Real Filter Set HeathBrown1979
noncomputable section

/-- One differentiation order and one lower cutoff for all stationary boxes
of a fixed shifted divisor correlation at the sharp smoothing width. -/
theorem stationary_sieve_domain {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1/6) (h : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ᶠ M : ℝ in atTop, ∀ (g i j : ℕ) (k l : ℤ) (Δ H K x : ℝ),
      g ∈ h.divisors → (i,j) ∈ radialGrid (weilDivisorLimit M h g) →
      M^(2/3:ℝ) ≤ Δ → M/2 ≤ x → 1/2 ≤ H → 1/2 ≤ K →
      H ≤ |(k:ℝ)| → |(k:ℝ)| ≤ 2*H → K ≤ |(l:ℝ)| → |(l:ℝ)| ≤ 2*K →
      retainedMode M Δ (M^ν) g (i,j) k l →
      let τ := 2*Real.pi*Real.sqrt (((h/g:ℕ):ℝ)*H*K)/(2:ℝ)^i
      let v := Real.sqrt (x/(h:ℝ))
      0 < τ ∧ 8*τ ≤ 1/100 ∧ 1 ≤ |v*τ| ∧ Real.sqrt (2/τ) ≤ |v*τ|^(N-1) := by
  obtain ⟨N,hN,Habs⟩ := DiAdditiveResearch.Signed.uniform_absorption_order (show 0 < ν/2 by linarith)
  refine ⟨N,hN,?_⟩
  filter_upwards [eventually_ge_atTop (max (42:ℝ) h),
    (tendsto_rpow_atTop (show 0 < 1/6-ν by linarith)).eventually_ge_atTop (102400*Real.pi*Real.sqrt h),
    (tendsto_rpow_atTop (show 0 < ν/2 by linarith)).eventually_ge_atTop 4] with M hbase hlarge hpow
  intro g i j k l Δ H K x hg hs hΔ hx hH hK hk hk' hl hl' hret
  have hm42 := (le_max_left ..).trans hbase
  have hhm := (le_max_right ..).trans hbase
  have hm1 : 1 ≤ M := by linarith
  have hm := zero_lt_one.trans_le hm1
  have hg0 := Nat.pos_of_mem_divisors hg
  have hh0 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2
  have hgd : g*(h/g)=h := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)
  have hd0 : 0 < h/g := Nat.div_pos (Nat.le_of_dvd hh0 (Nat.dvd_of_mem_divisors hg)) hg0
  have hgd' : (g:ℝ)*((h/g:ℕ):ℝ) = h := by exact_mod_cast hgd
  let A := (2:ℝ)^i
  let τ := 2*Real.pi*Real.sqrt (((h/g:ℕ):ℝ)*H*K)/A
  let v := Real.sqrt (x/(h:ℝ))
  have hA : 0 < A := by dsimp [A];positivity
  have H0 : 0 < H := by linarith
  have K0 : 0 < K := by linarith
  have hp := retained_spectral_parameters hm.le (Real.rpow_nonneg hm.le _) ((Real.rpow_pos_of_pos hm _).trans_le hΔ)
    (Nat.cast_pos.mpr hd0) hg0 hx H0 K0 hk hk' hl hl' hret
  dsimp only at hp;rw [hgd'] at hp
  change 0 < τ ∧ τ*Δ ≤ 128*Real.pi*Real.sqrt ((h:ℝ)*M)*M^ν ∧ M^ν ≤ 4*|v*τ| at hp
  rw [Real.sqrt_mul (Nat.cast_nonneg h),Real.sqrt_eq_rpow M] at hp
  have expid : M^(2/3:ℝ) = (M^(1/6-ν))*(M^(1/2:ℝ)*M^ν) := by
    rw [←Real.rpow_add hm,←Real.rpow_add hm];congr 1;ring
  have small : 8*τ ≤ 1/100 := by
    have e1 := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ M^(1/2:ℝ)*M^ν by positivity)
    have e2 := (mul_le_mul_of_nonneg_left hΔ hp.1.le).trans hp.2.1
    rw [expid] at e2
    have pos : 0 < M^(1/2:ℝ)*M^ν := by positivity
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hm (2/3:ℝ))).mp
    rw [expid]
    nlinarith only [e1,e2]
  have zlarge : M^(ν/2) ≤ |v*τ| := by
    have id : M^ν = M^(ν/2)*M^(ν/2) := by rw [←Real.rpow_add hm];congr 1;ring
    have he := mul_le_mul_of_nonneg_right hpow (show 0 ≤ M^(ν/2) by positivity)
    linarith [show 4*M^(ν/2) ≤ M^ν by rw [id];exact he,hp.2.2]
  have hs' := (box_scale_size (Finset.mem_product.mp hs).1).2
  have hNsmall := (divisor_range_cost hm1 hhm hg0).1
  let L := weilDivisorLimit M h g
  have hL : (L:ℝ) ≤ 20*M := by
    have hb : L ≤ L^2 := by cases L <;> simp [pow_two]
    exact (by exact_mod_cast hb : (L:ℝ) ≤ (L:ℝ)^2).trans hNsmall
  push_cast at hs'
  have hA' : A ≤ 42*M := by change A ≤ 2*((L:ℝ)+1) at hs';linarith
  have h1 : (1:ℝ) ≤ ((h/g:ℕ):ℝ) := by exact_mod_cast hd0
  have hhk : 1/4 ≤ H*K := by nlinarith only [mul_le_mul hH hK (by norm_num : (0:ℝ)≤1/2) H0.le]
  have hr : 1/2 ≤ Real.sqrt (((h/g:ℕ):ℝ)*H*K) := Real.le_sqrt_of_sq_le (by
    nlinarith only [hhk,mul_le_mul_of_nonneg_right h1 (show 0 ≤ H*K by positivity)])
  have hu : 2 ≤ 2*Real.pi*Real.sqrt (((h/g:ℕ):ℝ)*H*K) := by
    nlinarith only [Real.pi_gt_three,mul_le_mul_of_nonneg_left hr Real.pi_pos.le]
  have big : 2 ≤ τ*M^2 := by
    dsimp only [τ];rw [div_mul_eq_mul_div,le_div_iff₀ hA]
    nlinarith only [hA',mul_le_mul_of_nonneg_right hm42 hm.le,mul_le_mul_of_nonneg_right hu (sq_nonneg M)]
  exact ⟨hp.1,small,Habs hm1 hp.1 big zlarge⟩
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Stationary
open Set Real Complex MeasureTheory HeathBrown1979
noncomputable section

set_option maxHeartbeats 700000 in
/-- Exact stationary profile for the second Poisson integral after the first
integration by parts. In particular this uses Lebesgue measure dr on the
arithmetic interval; the factor t in the profile accounts for dr/r. -/
theorem completed_stationary_integral {R : ℝ} (hR : 0 < R) (u b : ℝ) (hpos : 0 < u/b)
    (w : ℝ → ℂ) (hw : Continuous w) :
    let r₀ := Real.sqrt (u/b)/R
    let v := 2*Real.pi*b*R*r₀
    (∫ r in R/2..4*R, w r * eC (u/r+b*r)) =
      (R:ℂ) * Complex.exp (((2*v:ℝ):ℂ)*I) * quadraticProfile (fun t => (t:ℂ)*w (R*t)) r₀ v := by
  let r₀ := Real.sqrt (u/b)/R
  let v := 2*Real.pi*b*R*r₀
  have hr : 0 < r₀ := div_pos (Real.sqrt_pos.mpr hpos) hR
  have hb : b ≠ 0 := by intro e; simp [e] at hpos
  have hsq : r₀^2 = (u/b)/R^2 := by dsimp [r₀]; rw [div_pow,Real.sq_sqrt hpos.le]
  have hA : v*r₀ = 2*Real.pi*u/R := by
    calc _ = 2*Real.pi*b*R*r₀^2 := by dsimp [v]; ring
         _ = _ := by rw [hsq]; field_simp [hb,hR.ne'] <;> ring
  have hB : v/r₀ = 2*Real.pi*b*R := by dsimp [v]; field_simp [hr.ne']
  let F (r : ℝ) := w r*eC (u/r+b*r)
  have hscale := intervalIntegral.smul_integral_comp_mul_left (f:=F) (a:=(1/2:ℝ)) (b:=4) R
  simp only [Complex.real_smul,show R*(1/2) = R/2 by ring,show R*4=4*R by ring] at hscale
  have hx := stationary_interval hr (lo:=1/2) (hi:=4) (by norm_num) (by norm_num) v
    (fun t => (t:ℂ)*w (R*t)) (Complex.continuous_ofReal.mul (hw.comp (continuous_const.mul continuous_id)))
  rw [hA,hB] at hx
  change (∫ r in R/2..4*R,F r) = (R:ℂ)*Complex.exp (((2*v:ℝ):ℂ)*I)*quadraticProfile _ r₀ v
  rw [← hscale,mul_assoc]
  apply congrArg (fun z : ℂ => (R:ℂ)*z)
  refine Eq.trans ?_ hx
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  dsimp only [F,eC]
  rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr ht0)]
  congr 2
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end DiAdditiveResearch.Stationary
end

section
namespace DiAdditiveResearch.Stationary
open Set Real Complex
noncomputable section
/-- The stationary radius does not depend on the modulus. The complete
critical phase of the second Poisson integral has the original sign. -/
theorem physical_coordinates {h k x g a R σ : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hx : 0 < x) (hg : 0 < g) (ha : 0 < a) (hR : 0 < R) (hs : σ ≠ 0) :
    let u := σ*h*x/(g*a)
    let b := σ*k/a
    let r₀ := Real.sqrt (u/b)/R
    0 < u/b ∧ r₀ = Real.sqrt (h*x/(g*k))/R ∧
      2*(2*Real.pi*b*R*r₀) = σ*(4*Real.pi*Real.sqrt (h*k*x/g)/a) := by
  dsimp only
  have he : σ*h*x/(g*a)/(σ*k/a) = h*x/(g*k) := by field_simp <;> ring
  rw [he]
  refine ⟨by positivity,rfl,?_⟩
  have hs' : k*Real.sqrt (h*x/(g*k)) = Real.sqrt (h*k*x/g) := by
    calc _ = Real.sqrt (k^2) * Real.sqrt (h*x/(g*k)) := by rw [Real.sqrt_sq hk.le]
         _ = _ := by rw [← Real.sqrt_mul (sq_nonneg k)]
                     congr 1
                     field_simp
                     <;> ring
  have h1 : 2*(2*Real.pi*(σ*k/a)*R*(Real.sqrt (h*x/(g*k))/R)) =
      (σ*4*Real.pi/a)*(k*Real.sqrt (h*x/(g*k))) := by field_simp <;> ring
  rw [h1,hs']
  ring
end
end DiAdditiveResearch.Stationary
end
