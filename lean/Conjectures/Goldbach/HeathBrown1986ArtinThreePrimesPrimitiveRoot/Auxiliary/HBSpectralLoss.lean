import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part055

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/HBSpectralLoss.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Absorbing the costs of the unshifted spectral estimate

We use the scale lemmas and exponent bookkeeping from logtrusoul's
Dyadic2kLitHighModulusGhClosure, Parts 019, 020 and 055. The physical length
here is one, so that the ratio controlling the Bessel scale is bounded.
-/

noncomputable section
namespace HBFixedSieve.Spectral
open Filter
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal

variable {H k ρ σ C : ℕ} [hh : R6Large H] {U V : ℝ}

private theorem scale_upper (hu : 0 < U) (hv : 0 < V)
    (h : (H:ℝ)*U*V / ((σ:ℝ)^2*(C:ℝ)^2*ρ) ≤ (H:ℝ)^(20/1000000:ℝ)) :
    xScale ρ σ 0 C U V ≤ 4*Real.pi := by
  have hm : U*V / ((σ:ℝ)^2*(C:ℝ)^2*ρ) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (r6_pos (H := H))
    rw [←mul_div_assoc,←mul_assoc,mul_one]
    exact h.trans ((r6_mono (by norm_num : (20/1000000:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hp : (xScale ρ σ 0 C U V)^2 ≤ (4*Real.pi)^2 := by
    rw [r6_box_x_sq 0 ρ σ C hu hv, pow_zero, Nat.cast_one, one_mul]
    exact mul_le_of_le_one_right (sq_nonneg _) hm
  exact le_of_sq_le_sq hp (by positivity)

private theorem scale_inverse (hσ : σ ≤ H) (hρ : ρ ≤ H) (hC : C ≤ H^3)
    (hu : 1 ≤ U) (hv : 1/2 ≤ V) :
    (xScale ρ σ 0 C U V)⁻¹ ≤ (H:ℝ)^5 := by
  have hρ' : (ρ:ℝ) ≤ H := by exact_mod_cast hρ
  have hσ' : (σ:ℝ) ≤ H := by exact_mod_cast hσ
  have hC' : (C:ℝ) ≤ (H:ℝ)^3 := by exact_mod_cast hC
  have hs : Real.sqrt ρ ≤ H :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hρ'.trans (le_self_pow₀ hh.large.le (by decide))⟩
  have hm : 1 ≤ 4 * Real.pi * Real.sqrt (U*V) := by
    have ht : 1/2 ≤ U*V := hv.trans (le_mul_of_one_le_left (by linarith) hu)
    have hrt : 1/2 ≤ Real.sqrt (U*V) := Real.le_sqrt_of_sq_le (by linarith)
    exact (by norm_num : (1:ℝ) ≤ 2 * (1/2)).trans
      (mul_le_mul (by linarith [Real.pi_gt_three]) hrt (by norm_num) (by positivity))
  rw [xScale,pow_zero,one_mul,inv_div]
  calc
    _ ≤ (σ:ℝ)*Real.sqrt ρ*C := div_le_self (by positivity) hm
    _ ≤ (H:ℝ)*H*H^3 := by gcongr
    _ = (H:ℝ)^5 := by ring

theorem scale_loss (hl : R6Slow H k 0) (hσ : σ ≤ H) (hρ : ρ ≤ H) (hC : C ≤ H^3)
    (hu : 1 ≤ U) (hv : 1/2 ≤ V)
    (hx : 0 < xScale ρ σ 0 C U V)
    (h : (H:ℝ)*U*V / ((σ:ℝ)^2*(C:ℝ)^2*ρ) ≤ (H:ℝ)^(20/1000000:ℝ)) :
    let X := xScale ρ σ 0 C U V
    R6Up H ((1+|Real.log X|)*(1+X)^4) (8*r6ι) := by
  intro X
  have hs : X ≤ 4*Real.pi := scale_upper (by linarith) (by linarith) h
  have hi : X⁻¹ ≤ (H:ℝ)^5 := scale_inverse hσ hρ hC hu hv
  have hm : X ≤ H := by
    have h₁ := r6_cst (H := H) hx.le (by linarith [Real.pi_lt_four])
    exact (h₁.raise (by unfold r6ι; norm_num : r6ι ≤ 1)).le.trans_eq (Real.rpow_one _)
  have hj := Real.log_le_log hx hm
  have hr := Real.log_le_log (inv_pos.mpr hx) hi
  rw [Real.log_inv, Real.log_pow] at hr
  have hlog : |Real.log X| ≤ 5*Real.log H := by
    push_cast at hr
    exact abs_le.mpr ⟨by linarith, by linarith [Real.log_nonneg hh.large.le]⟩
  have h₅ := r6_cst (H := H) (by norm_num : (0:ℝ) ≤ 5) (by norm_num)
  have hg := (h₅.times hl.log).of_le (abs_nonneg _) hlog
  have hh' := (r6_unit H).plus hg (by linarith [r6_ιpos]) le_rfl
  have hs' : R6Up H (1+X) r6ι := r6_cst (by linarith) (by linarith [Real.pi_lt_four])
  exact (hh'.times (hs'.power 4)).raise (by unfold r6ι; norm_num)

set_option maxHeartbeats 500000 in
theorem absorb {E P F Z e D Q : ℝ}
    (hl : R6Slow H k 0) (ht : R17RowReady H)
    (hE : R6Up H E (8*r6ι)) (hD : R6Up H D r6ι) (hQ : R6Up H Q r6ι)
    (hP : 0 < P) (hZ : 0 ≤ Z) (he : 0 ≤ e)
    (he' : e ≤ 4 * (H:ℝ)^(4/1000000:ℝ))
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hu' : U ≤ (H:ℝ)^(20/1000000:ℝ) * P) (hv' : V ≤ (H:ℝ)^(20/1000000:ℝ) * P) :
    let L := (H:ℝ)^(20/1000000:ℝ)
    let R := ((1+(k:ℝ)) * (r3Tau (H^128):ℝ))^6
    Q * E * Z *
      (Real.sqrt (D * L * R * e^6 * U * (1+U/P)) *
       Real.sqrt (D * L * (1+V/P) * F)) ≤
      (H:ℝ)^(1/2000:ℝ) * Real.sqrt U * Z * Real.sqrt F := by
  intro L R
  have hl' := r6_exact H (20/1000000:ℝ)
  have hx {x : ℝ} (h₁ : 0 ≤ x) (h₂ : x ≤ L * P) :
      R6Up H (1+x/P) (20/1000000+r6ι) :=
    (r6_unit H).plus (hl'.of_le (by positivity) ((div_le_iff₀ hP).mpr h₂)) (by norm_num) le_rfl
  have hc := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have hc' := (hc.times (r6_exact H (4/1000000))).of_le he he'
  have hk := hl.index.of_le (by positivity : (0:ℝ) ≤ 1+k) (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have hR := (hk.times (r17_tau_small ht)).power 6
  have hleft := ((((hD.times hl').times hR).times (hc'.power 6)).times (hx hu hu'))
  have hright := (hD.times hl').times (hx hv hv')
  have hprod : Q * E * (Real.sqrt (D * L * R * e^6 * (1+U/P)) *
      Real.sqrt (D * L * (1+V/P))) ≤ (H:ℝ)^(1/2000:ℝ) :=
    (((hQ.times hE).times (hleft.root.times hright.root)).raise (by unfold r6ι; norm_num)).le
  rw [mul_right_comm _ U (1+U/P), Real.sqrt_mul hleft.nn, Real.sqrt_mul hright.nn]
  refine (le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg U)) hZ) (Real.sqrt_nonneg F))
  unfold L R
  ring

end HBFixedSieve.Spectral
