import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse.Core
import Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse.Upstream.AlpogeRouteRatiosArithmeticProductOnPoleDisk
import Conjectures.Goldbach.AlpogeRouteRatiosRegularizedModelExplicitCoarse.Upstream.AlpogeRouteRatiosRegularizedZetaInverseEnvelope

open Complex Finset Set MeasureTheory

/- Prime-factor bounds and integral comparison adapt AlpogeRouteRatiosArithmeticProductOnPoleDisk.lean,
commit 8749fdea4, and ZetaZeroCountExplicit.lean, BacklundZetaBoundary.zeta_norm_le_real_axis,
as available in Goldbach-Proofs at e2cca9593. -/
namespace RatioB

theorem finiteEuler_norm_le (q : ℕ) (hq : 0 < q) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ)^(-z))‖ ≤ (q : ℝ) := by
  rw [norm_prod]
  calc
    _ ≤ ∏ p ∈ q.primeFactors, (p : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hpos : 0 < (p : ℝ) := by linarith
      have h := norm_sub_le (1 : ℂ) ((p : ℂ)^(-z))
      rw [norm_one, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re] at h
      have : (p : ℝ)^(-z.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      exact h.trans (by linarith)
    _ ≤ _ := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)

private theorem factor_inv {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 3/4 ≤ z.re) :
    ‖(1 - (p : ℂ)^(-z))⁻¹‖ ≤ 5/2 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < (p : ℝ) := by linarith
  have hu : ‖(p : ℂ)^(-z)‖ ≤ 3/5 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
    calc
      _ ≤ (2:ℝ)^(-z.re) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
      _ ≤ (2:ℝ)^(-(3/4:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ _ := by
        rw [show -(3/4:ℝ) = (-3)*(4:ℝ)⁻¹ by norm_num, Real.rpow_mul (by norm_num)]
        apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by norm_num) (by norm_num)).2
        norm_num
  have h := norm_sub_norm_le (1 : ℂ) ((p : ℂ)^(-z))
  rw [norm_one] at h
  rw [norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

theorem finiteEuler_inv_norm_le (q : ℕ) (hq : 0 < q) {z : ℂ} (hz : 3/4 ≤ z.re) :
    ‖(∏ p ∈ q.primeFactors, (1 - (p : ℂ)^(-z)))⁻¹‖ ≤ 2*(q : ℝ) := by
  let f := fun p : ℕ => ‖(1-(p : ℂ)^(-z))⁻¹‖
  have htail (S : Finset ℕ) (hs : ∀ p ∈ S, p ∈ q.primeFactors) (h2 : 2 ∉ S) :
      (∏ p ∈ S, f p) ≤ ∏ p ∈ S, (p : ℝ) := by
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors (hs p hp)
    have hne : p ≠ 2 := fun h => h2 (h ▸ hp)
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hprime.two_le; omega)
    exact (factor_inv hprime hz).trans (by linarith)
  have hrad : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ q := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  rw [← Finset.prod_inv_distrib, norm_prod]
  change (∏ p ∈ q.primeFactors, f p) ≤ _
  by_cases h2 : 2 ∈ q.primeFactors
  · rw [← q.primeFactors.mul_prod_erase f h2]
    rw [← q.primeFactors.mul_prod_erase (fun p : ℕ => (p : ℝ)) h2] at hrad
    have hsmall : f 2 ≤ 4 := (factor_inv Nat.prime_two hz).trans (by norm_num)
    have he := htail (q.primeFactors.erase 2) (fun _ hp => Finset.mem_of_mem_erase hp)
      (Finset.notMem_erase 2 _)
    have hmul := mul_le_mul hsmall he (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by norm_num : (0:ℝ) ≤ 4)
    push_cast at hrad
    linarith
  · exact (htail _ (fun _ hp => hp) h2).trans (by linarith)

theorem norm_zeta_bound {z : ℂ} (hz : 1 < z.re) :
    ‖riemannZeta z‖ ≤ 1 + 1 / (z.re-1) := by
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-z.re)) (Ici (1 : ℝ)) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (by linarith [show 1 ≤ a from ha]) hab (by linarith)
  have htail := AntitoneOn.tsum_comp_add_le_integral 1 hanti
    (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re < -1) zero_lt_one)
    (fun t ht => Real.rpow_nonneg (by linarith [show 1<t from ht]) _)
  rw [Nat.cast_one,integral_Ioi_rpow_of_lt (by linarith : -z.re < -1) zero_lt_one,Real.one_rpow] at htail
  have hsum := Complex.summable_one_div_nat_cpow.mpr hz
  rw [zeta_eq_tsum_one_div_nat_cpow hz]
  calc
    _ ≤ ∑' n : ℕ, ‖1/(n : ℂ)^z‖ := norm_tsum_le_tsum_norm hsum.norm
    _ = ∑' n : ℕ, (n : ℝ)^(-z.re) := by
      apply tsum_congr
      intro n
      rw [one_div, ← Complex.cpow_neg,
        Complex.norm_natCast_cpow_of_re_ne_zero _ (by simp; linarith), Complex.neg_re]
    _ ≤ _ := by
      have hr := Real.summable_nat_rpow.mpr (by linarith : -z.re < -1)
      rw [← hr.sum_add_tsum_nat_add 2]
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_zero,Nat.cast_one,Real.zero_rpow
        (by linarith : -z.re ≠ 0),Real.one_rpow,zero_add]
      rw [show -z.re+1 = -(z.re-1) by ring, neg_div_neg_eq] at htail
      exact add_le_add le_rfl htail

open RegularizedModelCoarseSource.GouReciprocalKernel RegularizedModelCoarseSource.GouMainAnalytic

theorem bound (rh : RiemannHypothesis) (q : ℕ) (hq : 3 ≤ q) {η T : ℝ} {a b s t : ℂ}
    (hη : 0 < η) (hη1 : η ≤ 1/16) (hT : 0 ≤ T)
    (ha : 1/4 ≤ a.re) (ha1 : a.re ≤ 3/4) (hb : 1/4 ≤ b.re) (hb1 : b.re ≤ 3/4)
    (hs : s.re = 1/2 + η) (ht : t.re = 1/2 + η)
    (hai : |a.im| ≤ T + 1/8) (hbi : |b.im| ≤ T + 1/8)
    (hsi : |s.im| ≤ T) (hti : |t.im| ≤ T) :
    ‖B q a b s t‖ ≤ 144*120^28*Real.exp 50*(1+1/(2*η))*(q : ℝ)^3*(4+4*T)^28 := by
  have hq0 : 0 < q := by omega
  have hst : (s+t).re = 1 + 2*η := by rw [Complex.add_re, hs, ht]; ring
  have hz : ‖Z q (s+t)‖ ≤ (1+1/(2*η))*(q : ℝ) := by
    have h := norm_zeta_bound (z := s+t) (by rw [hst]; linarith)
    rw [hst, show (1 + 2*η) - 1 = 2*η by ring] at h
    rw [Z,norm_mul]
    exact mul_le_mul h (finiteEuler_norm_le q hq0 (by rw [hst]; linarith)) (norm_nonneg _)
      (by positivity)
  have invbound (y : ℂ) (hy : 3/4 ≤ y.re) (hy' : y.re ≤ 2) (hyi : 2 + |y.im| ≤ 4+4*T) :
      ‖invZetaQ q y‖ ≤ (6 * 120^14*(4+4*T)^14)*(2*q) := by
    have hi : ‖invZeta y‖ ≤ (6:ℝ)*120^14*(2+|y.im|)^14 :=
      RegularizedModelCoarseSource.AlpogeRouteRatiosRegularizedZetaInverseEnvelope rh y hy hy'
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 2 + |y.im|) hyi 14
    rw [invZetaQ,div_eq_mul_inv,norm_mul]
    exact mul_le_mul (hi.trans (mul_le_mul_of_nonneg_left hp (by positivity)))
      (finiteEuler_inv_norm_le q hq0 hy) (norm_nonneg _) (by positivity)
  have hi1 := invbound (a+t) (by rw [Complex.add_re, ht]; linarith)
    (by rw [Complex.add_re, ht]; linarith)
    (by rw [Complex.add_im]; linarith [abs_add_le a.im t.im])
  have hi2 := invbound (b+s) (by rw [Complex.add_re, hs]; linarith)
    (by rw [Complex.add_re, hs]; linarith)
    (by rw [Complex.add_im]; linarith [abs_add_le b.im s.im])
  have hA : ‖RegularizedModelCoarseSource.GouEulerStrip.A q a b s t‖ ≤ Real.exp 50 :=
    (RegularizedModelCoarseSource.AlpogeRouteRatiosArithmeticProductOnPoleDisk q a b s t ha hb
      (by linarith) (by linarith)).2
  unfold B
  simp only [norm_mul]
  calc
    _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul hz hi1 (norm_nonneg _) (by positivity)) hi2
      (norm_nonneg _) (by positivity)) hA (norm_nonneg _) (by positivity)
    _ = _ := by ring

end RatioB
