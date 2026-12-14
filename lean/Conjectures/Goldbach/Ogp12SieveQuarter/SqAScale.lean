import Conjectures.Goldbach.Ogp12SieveQuarter.SqABound

/-!
SPDX-License-Identifier: Apache-2.0

Adapted from the fixed-prime estimate in Ogp12SieveShift.SsPFixed.
The factor 8 in the new ray modulus is covered by the margin in the sieve level.
-/

namespace Conjectures.Goldbach.Ogp12SieveQuarter_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset Filter GaussianChen Ogp12ErdosTotal_aux SComp
open scoped Classical
noncomputable section

theorem sqFixed_of_count (h : SsVolume) (hray : SqARay) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, q.Prime → ssW X ≤ (q:ℝ) → (q:ℝ) < ssY X →
      ∀ I : Finset ℕ, (∀ p ∈ I, p.Prime ∧
        (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.30:ℝ)<u ∧ p=u^2+v^2) ∧
        (X:ℝ)^(0.9999:ℝ)<p ∧ p≤X ∧ p % 8 = 5 ∧ (q:ℤ) ∣ (p:ℤ)-1 ∧
        ∀ r:ℕ, r.Prime → r ≠ 2 → (r:ℝ)<ssZ X → ¬ (r:ℤ) ∣ (p:ℤ)-1) →
      (I.card:ℝ) ≤ (ssScale 1 X / 2) * (ssG 1 q * (1.00030 / (1/2-2/56-Real.log q/Real.log X))) +
      (X:ℝ)^(0.999995:ℝ)/q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hprod_up
  filter_upwards [eventually_ge_atTop 2,ssLog.eventually (eventually_ge_atTop 1),
    ssRawBound h,ssBase_pos h,theta_up,cut_width (by decide : (1 : ℤ) ≠ 0),QComp.sift_q hray 0.000001 (by norm_num),
    (ssPower (show (0:ℝ)<0.1 by norm_num)).eventually (eventually_ge_atTop ((N:ℝ)+8)),
    (ssPower (show (0:ℝ)<0.102 by norm_num)).eventually (eventually_gt_atTop (2:ℝ))]
    with X hx hl hraw hbase htheta hwidth hsel hn hw
  intro q hq hqL hqR I hi
  have hx1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx' : (0:ℝ) < X := by linarith
  have hlog := Real.log_pos hx1
  have hq2 : q ≠ 2 := by
    have hq' : (2:ℝ) < q := lt_of_lt_of_le hw hqL
    exact (show 2 < q by exact_mod_cast hq').ne'
  have hqX : (q:ℝ) ≤ (X:ℝ)^(0.30:ℝ) :=
    hqR.le.trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (0.289:ℝ) ≤ 0.30))
  have hqz : ssZ X ≤ q :=
    (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (1/56:ℝ) ≤ 0.102)).trans hqL
  let t := Real.log q/Real.log X
  have ht : t ∈ Set.Icc (0.102:ℝ) 0.289 := t_range hx1 hq hqL hqR
  obtain ⟨htL,htR,hgap⟩ := width_bounds ht
  let U := ⌊(X:ℝ)^(width t)⌋₊
  have hu : (U:ℝ) ≤ (X:ℝ)^(width t) := Nat.floor_le (by positivity)
  have hu' : (X:ℝ)^(width t) < (U:ℝ)+1 := Nat.lt_floor_add_one _
  have hux := hu.trans (Real.rpow_le_rpow_of_exponent_le hx1.le htR)
  have hnu : (N:ℝ) + 8 ≤ (U:ℝ) := by
    have e : (N:ℝ)+8 ≤ (X:ℝ)^(width t) :=
      hn.trans (Real.rpow_le_rpow_of_exponent_le hx1.le htL)
    exact_mod_cast (Nat.le_floor (show ((N+8:ℕ):ℝ) ≤ (X:ℝ)^(width t) by simpa using e))
  have hnu' : N+8 ≤ U := by exact_mod_cast hnu
  have hu2 : 2 ≤ U := by omega
  have hp := hN U (by omega)
  have he := size_width hx1 hq (t:=t) rfl hu
  have hqU : 8*q*U^2 ≤ X := by
    have h8 : (8:ℝ) ≤ (X:ℝ)^(0.1:ℝ) := by linarith only [hn,Nat.cast_nonneg (α:=ℝ) N]
    have h₁ : 8*(q:ℝ)*U^2 ≤ (X:ℝ) := by
      rw [mul_assoc]
      refine (mul_le_mul h8 he (by positivity) (by positivity)).trans ?_
      rw [← Real.rpow_add hx']
      simpa using Real.rpow_le_rpow_of_exponent_le hx1.le
        (by norm_num : (0.1:ℝ) + 0.49999 ≤ 1)
    exact_mod_cast h₁
  obtain ⟨hzu,hcut,hcut'⟩ := hwidth t ht U hu'
  have hA : ∀ r ∈ (U.primesLE.erase q).erase 2, r.Prime ∧ r ≠ 2 ∧ (r:ℝ) ≤ (X:ℝ)^(0.30:ℝ) := by
    intro r hr
    have hr' := (mem_erase.mp (mem_erase.mp hr).2).2
    exact ⟨Nat.prime_of_mem_primesLE hr',(mem_erase.mp hr).1,
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hr')).trans hux⟩
  have hmain := main_compare (X:=X) hq hqz hzu hcut
  have hscale := scale_compare hlog (ssV_pos 1 (ssZ X)).le (ssG_mem 1 hq).1
    (show 0 < psi 1 * (Real.pi / 4) by have := psi_one.1; positivity)
    hbase.le (gTheta_nonneg X) (show 0 < gap t by linarith) hcut htheta
    (by linarith only [hraw]) hcut' (ssHprod U) hp
  apply le_of_mul_le_mul_left _ (show 0 < 4*0.9999*Real.log X by positivity)
  rw [mul_add]
  refine le_trans (sq_lift hx hq hqX hA hi) ?_
  apply le_trans (hsel q hq hq2 U hu2 hux hqU (ssZ X) hcut)
  refine add_le_add ?_ (error_width hx1 hq hl he)
  apply (div_le_div_of_nonneg_right (hmain.trans hscale) (by norm_num : (0:ℝ) ≤ 2)).trans
  dsimp only [ssScale,gap,t]
  exact le_of_eq (by ring)

end
end Conjectures.Goldbach.Ogp12SieveQuarter_aux
