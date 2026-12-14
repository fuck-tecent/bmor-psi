import Conjectures.Goldbach.Anon12Factor.AfACost
import Conjectures.Goldbach.Anon12Factor.AfAWidth
import Conjectures.Goldbach.Anon12Factor.AfALift
import Conjectures.Goldbach.Ogp12SieveShift.SsPFixed

/-!
Gaussian switched estimate for Corollary 3 of
OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, paper/main.tex.
The denominator and Gaussian sieve are those of Ogp12SieveShift.SsPFixed.
Taking the norm threshold zero keeps only the sieve on the real coordinate.
-/
namespace Conjectures.Goldbach.Anon12Factor_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset Filter GaussianChen Ogp12ErdosTotal_aux
open scoped Classical
noncomputable section

theorem afFixed (h : SsVolume) (hray : SsRay) (a : ℕ) (ha : 0 < a) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/10 ∧ ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, q.Prime →
      (X:ℝ)^(0.1:ℝ) ≤ q → (q:ℝ) < (X:ℝ)^(0.4:ℝ) →
      ∀ I : Finset ℕ, (∀ p ∈ I, p.Prime ∧
        (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.4:ℝ)<u ∧ p=u^2+v^2) ∧
        (X:ℝ)^(1-δ)<p ∧ p≤X ∧ q ∣ p+a) →
      (I.card:ℝ) ≤ ssBase X * (ssG (-(a:ℤ)) q * ((1+ε)/(1/2-ssT X q))) +
        (X:ℝ)^(1-δ)/q := by
  obtain ⟨δ,hd,hd',hfit⟩ := ACost.choose he
  refine ⟨δ,hd,by linarith,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ACost.hprod_upper hd)
  filter_upwards [eventually_ge_atTop 2,ssLog.eventually (eventually_ge_atTop 1),
    ACost.base_lower h hd,ssBase_pos h,ACost.theta_upper hd,ACost.cut_width hd hd',
    SComp.sift_q hray δ hd,
    (ssPower (show (0:ℝ)<0.04 by norm_num)).eventually (eventually_ge_atTop ((N:ℝ)+1)),
    (ssPower (show (0:ℝ)<0.1 by norm_num)).eventually (eventually_gt_atTop ((a:ℝ)+2))]
    with X hx hl hraw hbase htheta hwidth hsel hn hw
  intro q hq hqL hqR I hi
  have hx1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlog := Real.log_pos hx1
  have hqa : (a:ℝ)+2 < q := hw.trans_le hqL
  have hq2 : 2 < q := by exact_mod_cast (show (2:ℝ) < q by linarith)
  have haq : a < q := Nat.cast_lt.mp (show (a:ℝ) < q by linarith)
  obtain ⟨c,hc,hqc,hcg,hdiv⟩ := afResidue hq hq2 ha haq
  let t := ssT X q
  have ht : t ∈ Set.Icc (0.1:ℝ) 0.4 := ACost.limits hx1 hq hqL hqR
  obtain ⟨htL,htR,hgap⟩ := ACost.bounds hd hd' ht
  let U := ⌊(X:ℝ)^(ACost.width δ t)⌋₊
  have hu : (U:ℝ) ≤ (X:ℝ)^(ACost.width δ t) := Nat.floor_le (by positivity)
  have hu' : (X:ℝ)^(ACost.width δ t) < (U:ℝ)+1 := Nat.lt_floor_add_one _
  have hux := hu.trans (Real.rpow_le_rpow_of_exponent_le hx1.le htR)
  have hnu : N+1 ≤ U := by
    have e : (N:ℝ)+1 ≤ (X:ℝ)^(ACost.width δ t) :=
      hn.trans (Real.rpow_le_rpow_of_exponent_le hx1.le htL)
    exact Nat.le_floor (show ((N+1:ℕ):ℝ) ≤ (X:ℝ)^(ACost.width δ t) by simpa using e)
  have hu1 : 1 ≤ U := by omega
  have hp := hN U (by omega)
  have hs := ACost.size_width hx1 hq (δ:=δ) hu
  have hqU : q*U^2 ≤ X := by
    have h₁ : (q:ℝ)*U^2 ≤ (X:ℝ) := hs.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : 1/2-4*δ ≤ 1))
    exact_mod_cast h₁
  obtain ⟨hcut,hcut'⟩ := hwidth t ht U hu' c
  have hA : ∀ r ∈ U.primesLE.erase q, r.Prime ∧ (r:ℝ) ≤ (X:ℝ)^(0.4:ℝ) := by
    intro r hr
    have hr' := (mem_erase.mp hr).2
    exact ⟨Nat.prime_of_mem_primesLE hr',
      ((Nat.cast_le.mpr (Nat.le_of_mem_primesLE hr')).trans hux).trans
        (Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num))⟩
  have hmain := SComp.main_compare (X:=X) hq (by positivity : (0:ℝ) ≤ q)
    (by positivity : (0:ℝ) ≤ (U:ℝ)+1) hcut
  rw [show ssV c 0 = 1 by simp [ssV,ssPr],mul_one,hcg] at hmain
  have hscale := ACost.compare hd hd' he hfit hlog (ssG_mem (-(a:ℤ)) hq).1
    (show 0 < psi 1 * (Real.pi / 4) by have := psi_one.1; positivity)
    hbase.le (gTheta_nonneg X) (show 0 < 1/2-t by linarith) hcut htheta hraw hcut' hp
  have hδ : 0 < 1-δ := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 4*(1-δ)*Real.log X by positivity)
  rw [mul_add]
  refine le_trans (afLift (c:=c) (I:=I) hδ hx hq hqR.le hA ?_) ?_
  · intro p hp
    obtain ⟨hp1,hp2,hp3,hp4,hp5⟩ := hi p hp
    exact ⟨hp1,hp2,hp3,hp4,hdiv p hp5⟩
  apply le_trans (hsel q hq U hu1 hux hqU c hc hqc 0 hcut)
  exact add_le_add (hmain.trans hscale) (ACost.error_width hd hd' hx1 hq hl hs)

end
end Conjectures.Goldbach.Anon12Factor_aux
