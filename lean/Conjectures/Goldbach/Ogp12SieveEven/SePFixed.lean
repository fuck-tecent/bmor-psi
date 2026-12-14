import Conjectures.Goldbach.Ogp12SieveShift.SsPFixed
import Conjectures.Goldbach.Ogp12SieveEven.SeSMert

/-!
SPDX-License-Identifier: Apache-2.0

Uniform version of the fixed-prime estimate in Ogp12SieveShift.SsPFixed
and the cutoff argument in Ogp12SieveShift.SsPBound. The modulus q is
coprime to X, and the sum of the local logarithmic weights is bounded
uniformly in the residue c. Based on the switched penalty in (1.16) of
OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, paper/main.tex,
commit c2efbcab55bc9a58e7d257318d7dfa0e8a12113e.
-/

namespace Conjectures.Goldbach.Ogp12SieveEven_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset Filter GaussianChen Conjectures.Goldbach.Ogp12ErdosTotal_aux SComp
open scoped Classical
noncomputable section

lemma seCutWidth :
    ∀ᶠ X : ℕ in atTop, ∀ c : ℤ, ∀ t ∈ Set.Icc (0.102:ℝ) 0.289, ∀ U : ℕ,
      (X:ℝ)^(width t) < (U:ℝ)+1 →
      ssZ X ≤ (U:ℝ)+1 ∧ 0 < cut c (ssZ X) U ∧
        gap t * Real.log X ≤ 2*1.00007*cut c (ssZ X) U := by
  obtain ⟨C,_,hb⟩ := seG_log_bound
  filter_upwards [eventually_ge_atTop 2,ssLog.eventually
    (eventually_ge_atTop (2000000*(C+ssDenomError)))] with X hx hl
  intro c t ht U hu
  obtain ⟨ht',_,hg⟩ := width_bounds ht
  have hx1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx' : (0:ℝ) < X := by linarith
  have hxL := Real.log_pos hx1
  have hzu : ssZ X ≤ (U:ℝ)+1 :=
    (Real.rpow_le_rpow_of_exponent_le hx1.le (show 1/56 ≤ width t by linarith)).trans hu.le
  have hs := hb c (ssZ X) (Real.one_le_rpow hx1.le (by norm_num : (0:ℝ) ≤ 1/56))
    (ssPr (ssZ X)) (fun p hp => ⟨(mem_ssPr.mp hp).1,(mem_ssPr.mp hp).2.le⟩)
  unfold ssZ at hs
  rw [Real.log_rpow hx'] at hs
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hx' _) hu.le
  rw [Real.log_rpow hx'] at hlog
  have hg' := mul_le_mul_of_nonneg_right hg hxL.le
  refine ⟨hzu,?_⟩
  unfold cut
  rw [gate_sum c hzu]
  unfold ssZ
  unfold width at hlog
  unfold gap at hg' ⊢
  constructor <;> linarith only [hl,hs,hlog,hg',hxL]

theorem seFixed (h : SsVolume) (hray : SsRay) :
    ∀ᶠ X : ℕ in atTop, Even X → ∀ q : ℕ, q.Prime → ¬ q ∣ X → ssW X ≤ (q:ℝ) → (q:ℝ) < ssY X →
      ∀ I : Finset ℕ, (∀ p ∈ I, p.Prime ∧
        (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.30:ℝ)<u ∧ p=u^2+v^2) ∧
        (X:ℝ)^(0.9999:ℝ)<p ∧ p≤X ∧ (q:ℤ) ∣ (p:ℤ)-X ∧
        ∀ r:ℕ, r.Prime → (r:ℝ)<ssZ X → ¬ (r:ℤ) ∣ (p:ℤ)-X) →
      (I.card:ℝ) ≤ ssScale X X * (ssG X q * (1.00030 / (1/2-2/56-Real.log q/Real.log X))) +
      (X:ℝ)^(0.999995:ℝ)/q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hprod_up
  filter_upwards [eventually_ge_atTop 2,ssLog.eventually (eventually_ge_atTop 1),
    ssRawBound h,ssBase_pos h,theta_up,seCutWidth,sift_q hray 0.000001 (by norm_num),
    (ssPower (show (0:ℝ)<0.1 by norm_num)).eventually (eventually_ge_atTop ((N:ℝ)+1))]
    with X hx hl hraw hbase htheta hwidth hsel hn
  intro heven q hq hnq hqL hqR I hi
  let c : ℤ := X
  have hc' : Even c := (Int.even_natCast _).mpr heven
  have hx1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx' : (0:ℝ) < X := by linarith
  have hlog := Real.log_pos hx1
  have hqc : ¬ (q:ℤ) ∣ c := fun hd => hnq (Int.natCast_dvd_natCast.mp hd)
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
  have hnu : (N:ℝ) + 1 ≤ (U:ℝ) := by
    have e : (N:ℝ)+1 ≤ (X:ℝ)^(width t) :=
      hn.trans (Real.rpow_le_rpow_of_exponent_le hx1.le htL)
    exact_mod_cast (Nat.le_floor (show ((N+1:ℕ):ℝ) ≤ (X:ℝ)^(width t) by simpa using e))
  have hnu' : N+1 ≤ U := by exact_mod_cast hnu
  have hu1 : 1 ≤ U := by omega
  have hp := hN U (by omega)
  have he := size_width hx1 hq (t:=t) rfl hu
  have hqU : q*U^2 ≤ X := by
    have h₁ : (q:ℝ)*U^2 ≤ (X:ℝ) := he.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (0.49999:ℝ) ≤ 1))
    exact_mod_cast h₁
  obtain ⟨hzu,hcut,hcut'⟩ := hwidth c t ht U hu'
  have hA : ∀ r ∈ U.primesLE.erase q, r.Prime ∧ (r:ℝ) ≤ (X:ℝ)^(0.30:ℝ) := by
    intro r hr
    have hr' := (mem_erase.mp hr).2
    exact ⟨Nat.prime_of_mem_primesLE hr',
      (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hr')).trans hux⟩
  have hmain := main_compare (X:=X) hq hqz hzu hcut
  have hscale := scale_compare hlog (ssV_pos c (ssZ X)).le (ssG_mem c hq).1
    (show 0 < psi 1 * (Real.pi / 4) by have := psi_one.1; positivity)
    hbase.le (gTheta_nonneg X) (show 0 < gap t by linarith) hcut htheta
    (by linarith only [hraw]) hcut' (ssHprod U) hp
  apply le_of_mul_le_mul_left _ (show 0 < 4*0.9999*Real.log X by positivity)
  rw [mul_add]
  refine le_trans (ss_lift hx hq hqX hA hi) ?_
  apply le_trans (hsel q hq U hu1 hux hqU c hc' hqc (ssZ X) hcut)
  exact add_le_add (hmain.trans hscale) (error_width hx1 hq hl he)

end
end Conjectures.Goldbach.Ogp12SieveEven_aux
