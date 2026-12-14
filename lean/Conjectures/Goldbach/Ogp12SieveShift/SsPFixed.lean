import Conjectures.Goldbach.Ogp12SieveShift.SsPBound
import Conjectures.Goldbach.Ogp12SieveShift.SsALift
import Conjectures.Goldbach.Ogp12SieveShift.SsAErrors

/-!
SPDX-License-Identifier: Apache-2.0

The fixed-prime estimate for the switched penalty in equation (1.16) of
OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, paper/main.tex,
commit c2efbcab55bc9a58e7d257318d7dfa0e8a12113e.
The finite comparison argument for the denominator is in SsPBase and SsPShift.
-/

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset Filter GaussianChen Ogp12ErdosTotal_aux SComp
open scoped Classical
noncomputable section

namespace SComp

lemma sift_q (hray : SsRay) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, q.Prime → ∀ U : ℕ, 1 ≤ U → (U:ℝ) ≤ (X:ℝ)^(0.30:ℝ) →
      q*U^2 ≤ X → ∀ c : ℤ, Even c → ¬ (q:ℤ) ∣ c → ∀ z : ℝ, 0 < cut c z U →
      ssSelbergSift (ssPrimeB X q c) (fun w => Real.log (gnorm w : ℝ)) (ssBad z c)
        (U.primesLE.erase q) ≤
      mainQ X q U c z + (X:ℝ)^(1/2+2*ε)*U^2 := by
  filter_upwards [ssCountRay hray ε he,ss_errors ε he] with X hr herr
  intro q hq U hu hu' hqU c hc hqc z hcut
  let A := U.primesLE.erase q
  have hs : ∀ p ∈ U.primesLE, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primesLE hp
  have ha : A ⊆ U.primesLE := erase_subset _ _
  have hA : ∀ p ∈ A, Nat.Prime p := fun p hp => hs p (ha hp)
  have hg : ∀ p ∈ U.primesLE, ssGate z c p ∈ Set.Icc (0:ℝ) 1 :=
    fun p hp => ⟨(ssGate_mem z c (hs p hp)).1,(ssGate_mem z c (hs p hp)).2.le⟩
  have hn : ∀ w ∈ ssPrimeB X q c, 0 ≤ Real.log (gnorm w : ℝ) := by
    intro w hw
    have ht := gnorm_prime_ge_two (mem_gPrimeBall.mp (mem_filter.mp hw).1).1
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ gnorm w))
  apply le_trans _ (add_le_add_right (herr A hA U hu') (mainQ X q U c z))
  apply ssSelbergShift hs (fun p hp hp' => Nat.mem_primesLE.mpr ⟨hp',hp⟩) hu (ssRisk z c)
    A ha (fun p hp => ssRisk_mem z c (hA p hp)) (ssGate z c) hg
    (fun _ _ => le_rfl) hcut (ssPrimeB X q c) _ hn (ssBad z c)
    (massQ X q c) (massQ_nonneg hq)
  intro m hm
  have hqm : ¬ q ∣ m := by
    intro h
    have hf := Nat.mem_primeFactors.mpr ⟨hq,h,(sqD hA hm).ne_zero⟩
    exact (notMem_erase q U.primesLE) (facD hA hm hf)
  exact hr q m hq (sqD hA hm) hqm
    ((Nat.mul_le_mul_left q (mem_filter.mp hm).2).trans hqU) z c hc hqc

end SComp

theorem ssFixed (h : SsVolume) (hray : SsRay) {c : ℤ} (hc : c ≠ 0) (hc' : Even c) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, q.Prime → ssW X ≤ (q:ℝ) → (q:ℝ) < ssY X →
      ∀ I : Finset ℕ, (∀ p ∈ I, p.Prime ∧
        (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.30:ℝ)<u ∧ p=u^2+v^2) ∧
        (X:ℝ)^(0.9999:ℝ)<p ∧ p≤X ∧ (q:ℤ) ∣ (p:ℤ)-c ∧
        ∀ r:ℕ, r.Prime → (r:ℝ)<ssZ X → ¬ (r:ℤ) ∣ (p:ℤ)-c) →
      (I.card:ℝ) ≤ ssScale c X * (ssG c q * (1.00030 / (1/2-2/56-Real.log q/Real.log X))) +
      (X:ℝ)^(0.999995:ℝ)/q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hprod_up
  filter_upwards [eventually_ge_atTop 2,ssLog.eventually (eventually_ge_atTop 1),
    ssRawBound h,ssBase_pos h,theta_up,cut_width hc,sift_q hray 0.000001 (by norm_num),
    (ssPower (show (0:ℝ)<0.1 by norm_num)).eventually (eventually_ge_atTop ((N:ℝ)+1)),
    (ssPower (show (0:ℝ)<0.102 by norm_num)).eventually (eventually_gt_atTop (c.natAbs:ℝ))]
    with X hx hl hraw hbase htheta hwidth hsel hn hw
  intro q hq hqL hqR I hi
  have hx1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hx' : (0:ℝ) < X := by linarith
  have hlog := Real.log_pos hx1
  have hqc : ¬ (q:ℤ) ∣ c := by
    intro hd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (Int.natCast_dvd.mp hd)
    exact ((lt_of_lt_of_le hw hqL).not_ge) (by exact_mod_cast hle)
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
  obtain ⟨hzu,hcut,hcut'⟩ := hwidth t ht U hu'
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
end Conjectures.Goldbach.Ogp12SieveShift_aux
