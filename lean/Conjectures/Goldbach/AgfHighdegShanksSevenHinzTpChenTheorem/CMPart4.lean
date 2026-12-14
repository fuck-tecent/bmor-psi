import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart2
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart3

/-
Bundled number-field lattice, character, and Hecke L-function helpers
from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary in
https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
Modules included: SiegelLandau, FiniteChars, HeckeAbel, HeckeAnalytic, LatticeDefs, LatticePlan, Geometry, LogGeometry.
-/

section
-- Bundled module SiegelLandau
/- Adapted from zc635, QGold5Siegel1, Apache-2.0.
Taylor positivity gives a uniform upper bound at one half. On square
ideals the logarithmic coefficients dominate those of the zeta function
at one, which is incompatible with its pole. -/

open NumberField Filter Topology Finset
open scoped Classical
noncomputable section
namespace CMGold

open scoped ComplexOrder in
private lemma landau_series_half_bound {b : ℕ → ℂ} (hb_nn : ∀ n : ℕ, 0 ≤ b n)
    (hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F {s : ℂ | 0 < s.re})
    (hF_exp : F =ᶠ[𝓝 (2 : ℂ)] fun s => Complex.exp (LSeries b s)) :
    ∃ M : ℝ, ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M := by
  have hG_an : AnalyticAt ℂ (LSeries b) 2 := LSeries_analyticOnNhd b 2 (by simpa using hb_absc)
  have hG_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (LSeries b) 2 :=
    fun n => LSeries.iteratedDeriv_alternating hb_nn hb_absc n
  have hexp_ge := signedTaylorCoeff_exp_ge hG_an hG_nn
  have hF_coeff_ge : ∀ m : ℕ,
      OAI.LargePrimeGaps.signedTaylorCoeff (LSeries b) m ≤
        OAI.LargePrimeGaps.signedTaylorCoeff F m := by
    intro m
    have heq : OAI.LargePrimeGaps.signedTaylorCoeff F m =
        OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (LSeries b s)) m := by
      unfold OAI.LargePrimeGaps.signedTaylorCoeff
      rw [hF_exp.iteratedDeriv_eq]
    rw [heq]
    exact hexp_ge.2.2 m
  have hF_coeff_nn : ∀ m : ℕ, 0 ≤ OAI.LargePrimeGaps.signedTaylorCoeff F m := fun m =>
    (OAI.LargePrimeGaps.signedTaylorCoeff_LSeries_nonneg hb_nn hb_absc m).trans (hF_coeff_ge m)
  have hball_sub : Metric.ball (2 : ℂ) 2 ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    have hdist : ‖s - 2‖ < 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev] at h
    simp only [Complex.re_ofNat] at h
    show 0 < s.re
    linarith only [h, hdist]
  have hhasSum := OAI.LargePrimeGaps.signedTaylorCoeff_hasSum
    (hF_diff.mono hball_sub) (z := (3 / 2 : ℝ)) (by norm_num)
  have hval_bound : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, OAI.LargePrimeGaps.signedTaylorCoeff F m * (3 / 2 : ℝ) ^ m ≤
        (F ((2 - 3 / 2 : ℝ) : ℂ)).re := fun M =>
    (hhasSum.summable.sum_le_tsum _ fun m _ =>
      mul_nonneg (hF_coeff_nn m) (by positivity)).trans_eq hhasSum.tsum_eq
  have hS_bound : ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (F ((2 - 3 / 2 : ℝ) : ℂ)).re := by
    intro S hS0
    have hstep : ∀ M : ℕ,
        ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
          (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)) ≤
          (F ((2 - 3 / 2 : ℝ) : ℂ)).re := by
      intro M
      have hswap : ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
            (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)) =
          ∑ m ∈ Finset.range M,
            (∑ n ∈ S, (b n).re * (Real.log (n : ℝ)) ^ m / ((m.factorial : ℝ) * (n : ℝ) ^ 2)) *
              (3 / 2 : ℝ) ^ m := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n hn => ?_
        have hn_pos : (0 : ℝ) < n := by
          have : n ≠ 0 := fun h => hS0 (h ▸ hn)
          exact_mod_cast Nat.pos_of_ne_zero this
        rw [mul_pow, show (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le, Real.rpow_natCast]]
        ring
      rw [hswap]
      refine (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right
        ((finite_sum_le_signedTaylorCoeff_LSeries hb_nn hb_absc m S hS0).trans (hF_coeff_ge m))
        (by positivity)).trans (hval_bound M)
    have htend : Tendsto (fun M : ℕ => ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
          (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)))
        atTop (𝓝 (∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
      refine tendsto_sum_finset S fun n hn => ?_
      have hn_pos : (0 : ℝ) < n := by
        have : n ≠ 0 := fun h => hS0 (h ▸ hn)
        exact_mod_cast Nat.pos_of_ne_zero this
      have hexp_n : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M,
            ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ))
          atTop (𝓝 (Real.exp ((3 / 2 : ℝ) * Real.log (n : ℝ)))) := by
        have hhs := NormedSpace.expSeries_div_hasSum_exp ((3 / 2 : ℝ) * Real.log (n : ℝ))
        rw [Real.exp_eq_exp_ℝ]
        exact hhs.tendsto_sum_nat
      have hmul := hexp_n.const_mul ((b n).re * (n : ℝ) ^ (-2 : ℝ))
      convert hmul using 2
      rw [mul_comm (3 / 2 : ℝ), ← Real.rpow_def_of_pos hn_pos, mul_assoc, ← Real.rpow_add hn_pos]
      congr 2; ring
    exact le_of_tendsto htend (Eventually.of_forall hstep)
  exact ⟨_,hS_bound⟩

variable {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}

private lemma vm_square_ge (I : Ideal (𝓞 K)) : vm I ≤ vm (I ^ 2) := by
  by_cases h : IsPrimePow I
  · obtain ⟨P,k,hp,hk,rfl⟩ := h
    rw [← pow_mul, vm_prime_pow hp hk, vm_prime_pow hp (Nat.mul_pos hk (by decide))]
  · rw [vm, dite_eq_right h]
    exact vm_nonneg _

private lemma qLogCoeff_idealOne_eq {n : ℕ} (hn : 1 < n) :
    qLogCoeff (idealOne K) n =
      (((∑ I ∈ idealLayer K n, vm I) / Real.log (n : ℝ) : ℝ) : ℂ) := by
  rw [qLogCoeff, ite_eq_right hn.not_ge, qPrimeCoeff, Complex.ofReal_div, Complex.ofReal_sum]
  congr 1
  exact Finset.sum_congr rfl fun I hI => by rw [idealOne_apply (mem_idealLayer.mp hI).1, mul_one]

private lemma qLogCoeff_pair_eq (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1)
    {n : ℕ} (hn : 1 < n) :
    (qLogCoeff (idealOne K) + qLogCoeff ξ) n =
      (((∑ I ∈ idealLayer K n, vm I * (1 + (ξ I).re)) / Real.log (n : ℝ) : ℝ) : ℂ) := by
  rw [Pi.add_apply, qLogCoeff, qLogCoeff, ite_eq_right hn.not_ge, ite_eq_right hn.not_ge,
    ← add_div, qPrimeCoeff, qPrimeCoeff, ← Finset.sum_add_distrib,
    Complex.ofReal_div, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun I hI => ?_
  rw [idealOne_apply (mem_idealLayer.mp hI).1, ← mul_add, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_one]
  rcases hval I with h | h | h <;> simp [h]

private lemma vm_pair_nonneg (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1)
    (I : Ideal (𝓞 K)) : 0 ≤ vm I * (1 + (ξ I).re) := by
  refine mul_nonneg (vm_nonneg _) ?_
  rcases hval I with h | h | h <;> simp [h]

open scoped ComplexOrder in
private lemma qLogCoeff_pair_nonneg (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1)
    (n : ℕ) : 0 ≤ (qLogCoeff (idealOne K) + qLogCoeff ξ) n := by
  by_cases hn : 1 < n
  · rw [qLogCoeff_pair_eq hval hn, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨div_nonneg (sum_nonneg fun I _ => vm_pair_nonneg hval I)
      (Real.log_nonneg (by exact_mod_cast hn.le)), rfl⟩
  · simp [qLogCoeff, le_of_not_gt hn]

variable [IsPrincipalIdealRing (𝓞 K)]

private lemma vm_layer_square_le (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1) (n : ℕ) :
    ∑ I ∈ idealLayer K n, vm I ≤
      ∑ J ∈ idealLayer K (n ^ 2), vm J * (1 + (ξ J).re) := by
  have hsub : (idealLayer K n).image (fun I => I ^ 2) ⊆ idealLayer K (n ^ 2) := by
    intro J hJ
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hJ
    obtain ⟨hi,hn⟩ := mem_idealLayer.mp hI
    exact mem_idealLayer.mpr ⟨pow_ne_zero _ hi, by rw [map_pow,hn]⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun I _ _ => vm_pair_nonneg hval I))
  rw [Finset.sum_image (ideal_square_injective K).injOn]
  refine Finset.sum_le_sum fun I _ => (vm_square_ge I).trans ?_
  refine le_mul_of_one_le_right (vm_nonneg _) ?_
  rw [map_pow]
  rcases hval I with h | h | h <;> simp [h]

private lemma qLogCoeff_square_le (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1) (n : ℕ) :
    ‖qLogCoeff (idealOne K) n‖ ≤
      2 * ((qLogCoeff (idealOne K) + qLogCoeff ξ) (n ^ 2)).re := by
  by_cases hn : 1 < n
  · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    rw [qLogCoeff_idealOne_eq hn,
      Complex.norm_of_nonneg (div_nonneg (sum_nonneg fun I _ => vm_nonneg I) hlog.le),
      qLogCoeff_pair_eq hval (one_lt_pow₀ hn (by decide)), Complex.ofReal_re,
      Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    refine (div_le_div_of_nonneg_right (vm_layer_square_le hval n) hlog.le).trans_eq ?_
    field_simp
  · have h := (Complex.nonneg_iff.mp (qLogCoeff_pair_nonneg hval (n ^ 2))).1
    rw [qLogCoeff, ite_eq_left (le_of_not_gt hn), norm_zero]
    exact mul_nonneg (by norm_num) h

private lemma term_square_le (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1)
    {s : ℂ} (hs : 1 < s.re) {n : ℕ} (hn : n ≠ 0) :
    ‖LSeries.term (qLogCoeff (idealOne K)) s n‖ ≤
      2 * (((qLogCoeff (idealOne K) + qLogCoeff ξ) (n ^ 2)).re *
        ((n ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ s.re := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn' hs.le
  rw [LSeries.norm_term_eq, ite_eq_right hn, Nat.cast_pow, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg _), ← mul_assoc, ← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (zero_lt_one.trans_le hn') hpow).trans
    (div_le_div_of_nonneg_right (qLogCoeff_square_le hval n) (Nat.cast_nonneg _))

private lemma zeta_log_bound (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1)
    {M : ℝ} (hM : ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, ((qLogCoeff (idealOne K) + qLogCoeff ξ) n).re *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M)
    {s : ℂ} (hs : 1 < s.re) : ‖LSeries (qLogCoeff (idealOne K)) s‖ ≤ 2 * M := by
  have hsum := (LSeriesSummable_qLogCoeff (norm_idealOne_le_one (K := K)) hs).norm
  refine (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_of_sum_le fun S => ?_)
  have hzero : ‖LSeries.term (qLogCoeff (idealOne K)) s 0‖ = 0 := by
    rw [LSeries.term_zero,norm_zero]
  rw [← Finset.sum_erase S hzero]
  have hS : 0 ∉ (S.erase 0).image (fun n => n ^ 2) := by
    intro h
    obtain ⟨n,hn,hne⟩ := Finset.mem_image.mp h
    exact pow_ne_zero 2 (Finset.mem_erase.mp hn).1 hne
  have h := hM _ hS
  rw [Finset.sum_image (Nat.pow_left_injective (by decide : 2 ≠ 0)).injOn] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun _ hn => term_square_le hval hs (Finset.mem_erase.mp hn).1

/-- If an ideal character takes only quadratic values, holomorphy of the
product of its series and the zeta series would bound the latter at one. -/
lemma landau_ideal_bound (hξ : ∀ I, ‖ξ I‖ ≤ 1)
    (hval : ∀ I, ξ I = 0 ∨ ξ I = 1 ∨ ξ I = -1)
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F {s : ℂ | 0 < s.re})
    (hF : ∀ s : ℂ, 1 < s.re → F s =
      LSeries (qDirCoeff (idealOne K)) s * LSeries (qDirCoeff ξ) s) :
    ∃ M : ℝ, ∀ s : ℂ, 1 < s.re → ‖LSeries (qDirCoeff (idealOne K)) s‖ ≤ M := by
  let b := qLogCoeff (idealOne K) + qLogCoeff ξ
  have h1 := norm_idealOne_le_one (K := K)
  have hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ) := by
    have hle : LSeries.abscissaOfAbsConv b ≤ 1 := by
      refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun s hs => ?_
      exact (LSeriesSummable_qLogCoeff h1 (s := s) hs).add
        (LSeriesSummable_qLogCoeff hξ (s := s) hs)
    exact lt_of_le_of_lt hle (by exact_mod_cast (by norm_num : (1 : ℝ) < 2))
  have hF_exp : F =ᶠ[𝓝 (2 : ℂ)] fun s => Complex.exp (LSeries b s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)] with s hs
    rw [hF s hs, LSeries_qDirCoeff_eq_exp_qLogCoeff h1 hs,
      LSeries_qDirCoeff_eq_exp_qLogCoeff hξ hs, ← Complex.exp_add]
    congr 1
    exact (LSeries_add (LSeriesSummable_qLogCoeff h1 hs)
      (LSeriesSummable_qLogCoeff hξ hs)).symm
  obtain ⟨M,hM⟩ := landau_series_half_bound (qLogCoeff_pair_nonneg hval) hb_absc hF_diff hF_exp
  refine ⟨Real.exp (2 * M), fun s hs => ?_⟩
  rw [LSeries_qDirCoeff_eq_exp_qLogCoeff h1 hs, Complex.norm_exp, Real.exp_le_exp]
  exact (Complex.re_le_norm _).trans (zeta_log_bound hval hM hs)

end CMGold
end
end

section
-- Bundled module FiniteChars
/- Adapted from zc635, QGold5Characters and QGold5Siegel2 (Apache-2.0).
Generalized to rings of integers. The unit lifting argument only needs
a finite source ring. -/
open NumberField
open scoped BigOperators Classical
open Complex Real Finset
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

/-- A positive power of an element of a finite ring is idempotent. -/
private lemma qIdempotentPower {R : Type} [CommRing R] [Finite R] (x : R) :
    ∃ n : ℕ, 0 < n ∧ x ^ n * x ^ n = x ^ n := by
  obtain ⟨a,b,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => x ^ (2 ^ i))
  obtain ⟨i,j,hij,hij'⟩ : ∃ i j : ℕ, i < j ∧ x ^ (2 ^ i) = x ^ (2 ^ j) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a,b,h,heq⟩
    · exact ⟨b,a,h,heq.symm⟩
  have h2 : (2 : ℕ) ^ i * 2 ≤ 2 ^ j := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by norm_num) hij
  let n := (2 : ℕ) ^ j - 2 ^ i
  have hn : (2 : ℕ) ^ i ≤ n := by dsimp [n]; omega
  have hpos : (0 : ℕ) < 2 ^ i := by positivity
  refine ⟨n, hpos.trans_le hn, ?_⟩
  have hfix : x ^ (2 ^ i) * x ^ n = x ^ (2 ^ i) := by
    rw [← pow_add, show (2 : ℕ) ^ i + n = 2 ^ j by dsimp [n]; omega, ← hij']
  obtain ⟨t,ht⟩ := pow_dvd_pow x hn
  calc
    _ = (x ^ (2 ^ i) * x ^ n) * t := by rw [ht]; ring
    _ = _ := by rw [hfix, ← ht]

/-- A surjective homomorphism from a finite commutative ring induces a
surjection on units. On the complement of the idempotent, lift by one. -/
lemma qUnitsMap_surjective_of_finite {R S : Type} [CommRing R] [CommRing S] [Finite R]
    (f : R →+* S) (hf : Function.Surjective f) :
    Function.Surjective (Units.map (f : R →* S)) := by
  intro u
  obtain ⟨x,hx⟩ := hf (u : S)
  obtain ⟨n,hn,hpow⟩ := qIdempotentPower x
  let e := x ^ n
  have he : e * e = e := hpow
  have he1 : f e = 1 := by
    have hu : IsUnit (f e) := by rw [show e = x ^ n from rfl, map_pow, hx]; exact u.isUnit.pow n
    apply hu.mul_right_inj.mp
    rw [mul_one, ← map_mul, he]
  obtain ⟨t,ht⟩ : x ∣ e := dvd_pow_self x hn.ne'
  have hunit : IsUnit (1 - e + e * x) := by
    refine isUnit_iff_exists_inv.mpr ⟨1 - e + e * t, ?_⟩
    linear_combination (e + 2 - x - t) * he - e ^ 2 * ht
  refine ⟨hunit.unit, Units.ext ?_⟩
  change f (1 - e + e * x) = (u : S)
  rw [map_add, map_sub, map_one, map_mul, he1, hx, sub_self, zero_add, one_mul]

lemma qModUnitsMap_surjective {d1 d2 : 𝓞 K} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) :
    Function.Surjective (Units.map (qModMap h : QMod d2 →* QMod d1)) := by
  have : Finite (QMod d2) := finite_qMod hd2
  exact qUnitsMap_surjective_of_finite (qModMap h) (qModMap_surjective h)

lemma qChangeLevel_injective {d1 d2 : 𝓞 K} (hd2 : d2 ≠ 0) (h : d1 ∣ d2) :
    Function.Injective (qChangeLevel h) := by
  intro χ1 χ2 heq
  ext v
  obtain ⟨u, hu⟩ := qModUnitsMap_surjective hd2 h v
  have h1 := congrArg (fun (η : QChar d2) => η (u : QMod d2)) heq
  rw [qChangeLevel_apply_of_isUnit h χ1 u.isUnit, qChangeLevel_apply_of_isUnit h χ2 u.isUnit] at h1
  have hv : qModMap h (u : QMod d2) = (v : QMod d1) := congrArg Units.val hu
  rwa [hv] at h1

/-- `χ mod d` factors through `e` if `e ∣ d` and `χ = qChangeLevel h ψ` for some `ψ mod e`. -/
def qFactorsThrough {d : 𝓞 K} (χ : QChar d) (e : 𝓞 K) : Prop :=
  ∃ h : e ∣ d, ∃ ψ : QChar e, χ = qChangeLevel h ψ

/-- Primitivity excludes all proper divisors up to multiplication by a unit. -/
def qIsPrimitive {d : 𝓞 K} (χ : QChar d) : Prop :=
  d ≠ 0 ∧ ∀ e, qFactorsThrough χ e → Associated e d

lemma qFactorsThrough_iff_ker {d e : 𝓞 K} (hd : d ≠ 0) (h : e ∣ d) (χ : QChar d) :
    qFactorsThrough χ e ↔
      ∀ u : (QMod d)ˣ, Units.map (qModMap h : QMod d →* QMod e) u = 1 → χ (u : QMod d) = 1 := by
  constructor
  · rintro ⟨h', ψ, rfl⟩ u hu
    rw [qChangeLevel_apply_of_isUnit h' ψ u.isUnit]
    have hmap : qModMap h' (u : QMod d) = 1 := by
      have := congrArg Units.val hu
      simpa using this
    rw [hmap, map_one]
  · intro hker
    have hsurj := qModUnitsMap_surjective hd h
    let f : (QMod d)ˣ →* (QMod e)ˣ := Units.map (qModMap h : QMod d →* QMod e)
    have hwell : ∀ u1 u2 : (QMod d)ˣ, f u1 = f u2 → χ.toUnitHom u1 = χ.toUnitHom u2 := by
      intro u1 u2 heq
      have hker' : f (u1 * u2⁻¹) = 1 := by rw [map_mul, map_inv, heq, mul_inv_cancel]
      have hval : χ ((u1 * u2⁻¹ : (QMod d)ˣ) : QMod d) = 1 := hker _ hker'
      have hu : χ.toUnitHom (u1 * u2⁻¹) = 1 := by
        apply Units.ext
        rw [MulChar.coe_toUnitHom, hval, Units.val_one]
      rw [map_mul, map_inv, mul_inv_eq_one] at hu
      exact hu
    let φ : (QMod e)ˣ →* ℂˣ :=
      { toFun := fun v => χ.toUnitHom (Classical.choose (hsurj v))
        map_one' := by
          have h1 : f (Classical.choose (hsurj 1)) = f 1 := by
            rw [Classical.choose_spec (hsurj 1), map_one]
          rw [hwell _ _ h1, map_one]
        map_mul' := fun v1 v2 => by
          have hmul : f (Classical.choose (hsurj (v1 * v2))) =
              f (Classical.choose (hsurj v1) * Classical.choose (hsurj v2)) := by
            rw [Classical.choose_spec (hsurj (v1 * v2)), map_mul,
              Classical.choose_spec (hsurj v1), Classical.choose_spec (hsurj v2)]
          rw [hwell _ _ hmul, map_mul] }
    refine ⟨h, MulChar.ofUnitHom φ, ?_⟩
    ext u
    rw [qChangeLevel_apply_of_isUnit h (MulChar.ofUnitHom φ) u.isUnit]
    have hu_eq : ((f u : (QMod e)ˣ) : QMod e) = qModMap h (u : QMod d) := rfl
    rw [← hu_eq, ← MulChar.coe_toUnitHom (MulChar.ofUnitHom φ) (f u)]
    have hφ : MulChar.toUnitHom (MulChar.ofUnitHom φ) = φ :=
      MulChar.equivToUnitHom.apply_symm_apply φ
    rw [hφ]
    change χ (u : QMod d) = ((χ.toUnitHom (Classical.choose (hsurj (f u))) : ℂˣ) : ℂ)
    rw [MulChar.coe_toUnitHom]
    have h1 : f (Classical.choose (hsurj (f u))) = f u := Classical.choose_spec (hsurj (f u))
    have h2 := congrArg Units.val (hwell _ _ h1)
    exact (by simpa [MulChar.coe_toUnitHom] using h2.symm)

/-- The absolute norm does not increase on divisors of a nonzero element. -/
lemma nrm_le_of_dvd {d e : 𝓞 K} (hd : d ≠ 0) (h : e ∣ d) : nrm e ≤ nrm d := by
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hd)) ?_
  obtain ⟨c, hc⟩ := h
  rw [hc, nrm_mul]
  exact dvd_mul_right _ _

private lemma qAssociated_of_dvd_of_nrm_ge {d e : 𝓞 K} (hd : d ≠ 0)
    (h : e ∣ d) (hle : nrm d ≤ nrm e) : Associated e d := by
  have heq := hle.antisymm (nrm_le_of_dvd hd h)
  have hdpos : 0 < nrm d := Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hd)
  obtain ⟨c, hc⟩ := h
  have hn : nrm c = 1 := by
    have hm := congrArg nrm hc
    rw [nrm_mul, ← heq] at hm
    exact Nat.eq_of_mul_eq_mul_left hdpos (hm.symm.trans (mul_one _).symm)
  have hu : IsUnit c := by
    rw [← absNorm_spanI, Ideal.absNorm_eq_one_iff, spanI, Ideal.span_singleton_eq_top] at hn
    exact hn
  exact ⟨hu.unit, hc.symm⟩

section
variable [IsPrincipalIdealRing (𝓞 K)]

/-- A fixed generator for each nonzero principal ideal, to keep bounded moduli finite. -/
def qStandard (d : 𝓞 K) : Prop :=
  d ≠ 0 ∧ Submodule.IsPrincipal.generator (spanI d) = d

lemma qStandard_finite (K : Type) [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)] (N : ℕ) :
    {d : 𝓞 K | qStandard d ∧ nrm d ≤ N}.Finite := by
  refine ((idealBall K N).finite_toSet.image (fun I : Ideal (𝓞 K) =>
    Submodule.IsPrincipal.generator I)).subset ?_
  rintro d ⟨⟨hd, heq⟩, hN⟩
  exact ⟨spanI d, mem_idealBall.mpr
    ⟨mt spanI_eq_zero.mp hd, (absNorm_spanI d).trans_le hN⟩, heq⟩

omit [NumberField K] in
lemma qStandard.eq_of_associated {d e : 𝓞 K} (hd : qStandard d) (he : qStandard e)
    (h : Associated d e) : d = e := by
  have hs : spanI d = spanI e := Ideal.span_singleton_eq_span_singleton.mpr h
  exact hd.2.symm.trans ((congrArg (fun I : Ideal (𝓞 K) =>
    Submodule.IsPrincipal.generator I) hs).trans he.2)

private lemma qConductor_exists {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    ∃ c : 𝓞 K, qStandard c ∧ qFactorsThrough χ c ∧
      ∀ e : 𝓞 K, qFactorsThrough χ e → nrm c ≤ nrm e := by
  have hself : qFactorsThrough χ d := ⟨dvd_refl d, χ, (qChangeLevel_self χ).symm⟩
  obtain ⟨b, hb⟩ := exists_minimalFor_of_wellFoundedLT (qFactorsThrough χ) nrm ⟨d, hself⟩
  let c := Submodule.IsPrincipal.generator (spanI b)
  have hcb : spanI c = spanI b := Ideal.span_singleton_generator (spanI b)
  have hass : Associated c b := Ideal.span_singleton_eq_span_singleton.mp hcb
  have hdiv : c ∣ b := hass.dvd
  have hnorm : nrm c = nrm b := by rw [← absNorm_spanI, hcb, absNorm_spanI]
  obtain ⟨hbd, ψ, hψ⟩ := hb.prop
  have hcd := hdiv.trans hbd
  have hc0 : c ≠ 0 := fun hc => hd (zero_dvd_iff.mp (hc ▸ hcd))
  have hgen : Submodule.IsPrincipal.generator (spanI c) = c := by rw [hcb]
  refine ⟨c, ⟨hc0, hgen⟩, ⟨hcd, qChangeLevel hass.symm.dvd ψ, ?_⟩,
    fun _ he => hnorm.trans_le (hb.le he)⟩
  rw [qChangeLevel_trans, ← hψ]

/-- Canonical generator of a minimal norm modulus inducing the character. -/
def qConductor {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) : 𝓞 K :=
  (qConductor_exists hd χ).choose

lemma qConductor_standard {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    qStandard (qConductor hd χ) :=
  (qConductor_exists hd χ).choose_spec.1

lemma qConductor_ne_zero {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    qConductor hd χ ≠ 0 :=
  (qConductor_standard hd χ).1

lemma qConductor_factorsThrough {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    qFactorsThrough χ (qConductor hd χ) :=
  (qConductor_exists hd χ).choose_spec.2.1

lemma qConductor_dvd {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    qConductor hd χ ∣ d :=
  (qConductor_factorsThrough hd χ).choose

lemma qConductor_nrm_min {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) {e : 𝓞 K}
    (hfac : qFactorsThrough χ e) : nrm (qConductor hd χ) ≤ nrm e :=
  (qConductor_exists hd χ).choose_spec.2.2 e hfac

lemma qConductor_nrm_le {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    nrm (qConductor hd χ) ≤ nrm d :=
  nrm_le_of_dvd hd (qConductor_dvd hd χ)

/-- Primitive character inducing the given finite character. -/
def qPrimitiveChar {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) : QChar (qConductor hd χ) :=
  (qConductor_factorsThrough hd χ).2.choose

lemma eq_qChangeLevel_qPrimitiveChar {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    χ = qChangeLevel (qConductor_dvd hd χ) (qPrimitiveChar hd χ) :=
  (qConductor_factorsThrough hd χ).2.choose_spec

lemma qPrimitiveChar_isPrimitive {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) :
    qIsPrimitive (qPrimitiveChar hd χ) := by
  refine ⟨qConductor_ne_zero hd χ, fun e hfac => ?_⟩
  obtain ⟨hef, ψ, hψ⟩ := hfac
  have hfd := qConductor_dvd hd χ
  have hfac_d : qFactorsThrough χ e := by
    refine ⟨hef.trans hfd, ψ, ?_⟩
    conv_lhs => rw [eq_qChangeLevel_qPrimitiveChar hd χ, hψ, qChangeLevel_trans]
  exact qAssociated_of_dvd_of_nrm_ge (qConductor_ne_zero hd χ) hef
    (qConductor_nrm_min hd χ hfac_d)

lemma qPrimitiveChar_eval_of_isCoprime {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d)
    {a : 𝓞 K} (ha : IsCoprime a d) :
    qCharEval χ a = qCharEval (qPrimitiveChar hd χ) a := by
  conv_lhs => rw [eq_qChangeLevel_qPrimitiveChar hd χ]
  exact qChangeLevel_eval_of_isCoprime (qConductor_dvd hd χ) (qPrimitiveChar hd χ) ha

lemma qPrimitiveChar_ne_one {d : 𝓞 K} (hd : d ≠ 0) {χ : QChar d} (hχ : χ ≠ 1) :
    qPrimitiveChar hd χ ≠ 1 := by
  intro h1
  apply hχ
  rw [eq_qChangeLevel_qPrimitiveChar hd χ, h1, qChangeLevel_one]

/-- A primitive finite character with an inverse character at a second
modulus must have modulus dividing that second modulus. -/
private lemma qPrimitive_dvd_of_product_eq_one {a b : 𝓞 K}
    {ψa : QChar a} {ψb : QChar b} (hprima : qIsPrimitive ψa)
    (htriv : ∀ z : 𝓞 K, IsCoprime z (a * b) → qCharEval ψa z * qCharEval ψb z = 1) :
    a ∣ b := by
  let e := IsBezout.gcd a b
  have hea : e ∣ a := IsBezout.gcd_dvd_left a b
  have heb : e ∣ b := IsBezout.gcd_dvd_right a b
  suffices hfac : qFactorsThrough ψa e from (hprima.2 e hfac).symm.dvd.trans heb
  rw [qFactorsThrough_iff_ker hprima.1 hea]
  intro u hu
  obtain ⟨x, hx⟩ := qModMk_surjective a (u : QMod a)
  have hmk_e : qModMk e x = 1 := by
    have h1 : qModMap hea (u : QMod a) = 1 := by
      have := congrArg Units.val hu
      simpa using this
    rw [← hx, qModMap_mk] at h1
    exact h1
  have hdiv : e ∣ x - 1 := qModMk_eq_iff.mp (by rw [hmk_e, map_one])
  obtain ⟨t, ht⟩ := hdiv
  obtain ⟨v,w,hv⟩ : ∃ v w, v * a + w * b = e := IsBezout.gcd_eq_sum a b
  let z := 1 + t * (w * b)
  have hza : a ∣ z - x := by
    refine ⟨-t * v, ?_⟩
    dsimp [z]
    rw [← hv] at ht
    linear_combination -ht
  have hzb : b ∣ z - 1 := ⟨t * w, by dsimp [z]; ring⟩
  have hza' : qModMk a z = (u : QMod a) := (qModMk_eq_iff.mpr hza).trans hx
  have hzb' : qModMk b z = 1 := (qModMk_eq_iff.mpr hzb).trans (map_one _)
  have hca : IsCoprime z a := isUnit_qModMk_iff.mp (hza'.symm ▸ u.isUnit)
  have hcb : IsCoprime z b := by
    rw [← isUnit_qModMk_iff, hzb']
    exact isUnit_one
  have h1 := htriv z (hca.mul_right hcb)
  rwa [qCharEval, qCharEval, hza', hzb', map_one, mul_one] at h1

/-- Primitive characters at nonassociated moduli have nontrivial product. -/
lemma qProdChar_ne_one {d1 d2 : 𝓞 K} {χ1 : QChar d1} {χ2 : QChar d2}
    (hprim1 : qIsPrimitive χ1) (hprim2 : qIsPrimitive χ2)
    (hne : ¬ Associated d1 d2) :
    qChangeLevel (dvd_mul_right d1 d2) χ1 * qChangeLevel (dvd_mul_left d2 d1) χ2 ≠ 1 := by
  intro hprod
  have htriv : ∀ z : 𝓞 K, IsCoprime z (d1 * d2) →
      qCharEval χ1 z * qCharEval χ2 z = 1 := by
    intro z hz
    have h := congrArg (fun χ : QChar (d1 * d2) => qCharEval χ z) hprod
    have hmul (χ ψ : QChar (d1 * d2)) :
        qCharEval (χ * ψ) z = qCharEval χ z * qCharEval ψ z :=
      MulChar.mul_apply _ _ _
    rwa [hmul, qChangeLevel_eval_of_isCoprime _ _ hz, qChangeLevel_eval_of_isCoprime _ _ hz,
      qCharEval_one_apply, ite_eq_left hz] at h
  apply hne
  refine associated_of_dvd_dvd (qPrimitive_dvd_of_product_eq_one hprim1 htriv)
    (qPrimitive_dvd_of_product_eq_one (ψb := χ1) hprim2 ?_)
  intro z hz
  rw [mul_comm]
  exact htriv z (mul_comm d2 d1 ▸ hz)

end

end CMGold
end
end

section
-- Bundled module HeckeAbel
/- Adapted from zc635, QGold5HeckeL2 (Apache-2.0).
Abel summation and the Mellin integral for a power saving in the ideal sums. -/
open NumberField MeasureTheory Finset Complex Filter Topology Set
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}
variable {δ D : ℝ}

lemma qDirSum_eq_sum_qDirCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) :
    qDirSum ξ N = ∑ n ∈ Finset.Icc 1 N, qDirCoeff ξ n :=
  sum_idealBall_eq_sum_norm N ξ

lemma norm_qDirSum_floor_le (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D) (hb : DirBound ξ δ D)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖qDirSum ξ ⌊t⌋₊‖ ≤ D * t ^ (1 - δ) := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  by_cases hn : ⌊t⌋₊ = 0
  · have hzero : qDirSum ξ 0 = 0 := by
      rw [qDirSum_eq_sum_qDirCoeff]
      simp
    rw [hn, hzero, norm_zero]
    exact mul_nonneg hD0 (Real.rpow_nonneg ht _)
  exact (hb _ (Nat.one_le_iff_ne_zero.mpr hn)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le ht)
      (by linarith only [hδ'])) hD0)

lemma measurable_qDirSum_floor (ξ : Ideal (𝓞 K) →*₀ ℂ) :
    Measurable (fun t : ℝ => qDirSum ξ ⌊t⌋₊) :=
  (measurable_of_countable (fun N : ℕ => qDirSum ξ N)).comp Nat.measurable_floor

lemma qTail_integrable (_hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D)
    (hb : DirBound ξ δ D) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 - δ < s.re) :
    IntegrableOn (fun t : ℝ => qDirSum ξ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))) (Set.Ioi u) := by
  have hp : (1 - δ) - s.re - 1 < -1 := by linarith only [hs]
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu).const_mul D
  have hm_pow : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi u)) :=
    (integrableOn_Ioi_cpow_of_lt (by simp only [neg_re, add_re, one_re]; linarith only [hs, hδ']) hu).aestronglyMeasurable
  refine hi.mono' ((measurable_qDirSum_floor ξ).aestronglyMeasurable.restrict.mul hm_pow) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := hu.trans ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
  simp only [neg_re, add_re, one_re]
  calc ‖qDirSum ξ ⌊t⌋₊‖ * t ^ (-(s.re + 1))
      ≤ (D * t ^ (1 - δ)) * t ^ (-(s.re + 1)) :=
        mul_le_mul_of_nonneg_right (norm_qDirSum_floor_le hδ' hD hb htpos.le)
          (Real.rpow_nonneg htpos.le _)
    _ = D * t ^ ((1 - δ) - s.re - 1) := by
        rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring

lemma qTail_norm_le (_hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D)
    (hb : DirBound ξ δ D) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 - δ < s.re) :
    ‖qTail ξ u s‖ ≤
      D *
        u ^ ((1 - δ) - s.re) / (s.re - (1 - δ)) := by
  have hp : (1 - δ) - s.re - 1 < -1 := by linarith only [hs]
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu).const_mul D
  calc ‖qTail ξ u s‖
      ≤ ∫ t in Set.Ioi u, D * t ^ ((1 - δ) - s.re - 1) := by
        apply norm_integral_le_of_norm_le hi
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htpos : 0 < t := hu.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
        simp only [neg_re, add_re, one_re]
        calc ‖qDirSum ξ ⌊t⌋₊‖ * t ^ (-(s.re + 1))
            ≤ (D * t ^ (1 - δ)) * t ^ (-(s.re + 1)) :=
              mul_le_mul_of_nonneg_right (norm_qDirSum_floor_le hδ' hD hb htpos.le)
                (Real.rpow_nonneg htpos.le _)
          _ = D * t ^ ((1 - δ) - s.re - 1) := by
              rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring
    _ = D * (-u ^ ((1 - δ) - s.re - 1 + 1) / ((1 - δ) - s.re - 1 + 1)) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hu]
    _ = D * u ^ ((1 - δ) - s.re) / (s.re - (1 - δ)) := by
        have h1 : (1 - δ) - s.re - 1 + 1 = (1 - δ) - s.re := by ring
        rw [h1]
        have hne1 : (1 - δ) - s.re ≠ 0 := by linarith only [hs]
        have hne2 : s.re - (1 - δ) ≠ 0 := by linarith only [hs]
        have hneg : -u ^ ((1 - δ) - s.re) / ((1 - δ) - s.re) =
            u ^ ((1 - δ) - s.re) / (s.re - (1 - δ)) := by
          rw [div_eq_div_iff hne1 hne2]; ring
        rw [hneg]; ring

lemma qTail_eq_mellin (ξ : Ideal (𝓞 K) →*₀ ℂ) {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    qTail ξ u s = mellin ((Set.Ioi u).indicator (fun t : ℝ => qDirSum ξ ⌊t⌋₊)) (-s) := by
  rw [mellin]
  simp_rw [← Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have he : Set.Ioi u ∩ Set.Ioi 0 = Set.Ioi u := Set.inter_eq_left.2 fun t ht => hu.trans_lt ht
  rw [he]
  unfold qTail
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2; ring

lemma qTail_differentiableAt (_hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D)
    (hb : DirBound ξ δ D) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 - δ < s.re) :
    DifferentiableAt ℂ (qTail ξ u) s := by
  let B : ℝ → ℂ := (Set.Ioi u).indicator (fun t => qDirSum ξ ⌊t⌋₊)
  have hm : Measurable B := (measurable_qDirSum_floor ξ).indicator measurableSet_Ioi
  have hBbound : ∀ t : ℝ, 0 ≤ t → ‖B t‖ ≤ D * t ^ (1 - δ) := by
    intro t ht
    by_cases htu : t ∈ Set.Ioi u
    · simp only [B, Set.indicator_of_mem htu]
      exact norm_qDirSum_floor_le hδ' hD hb ht
    · simp only [B, Set.indicator_of_notMem htu, norm_zero]
      exact mul_nonneg (zero_le_one.trans hD) (Real.rpow_nonneg ht _)
  have hloc : LocallyIntegrableOn B (Set.Ioi 0) := by
    intro x hx
    have hmem : Set.Ioo (0 : ℝ) (x + 1) ∈ 𝓝[Set.Ioi 0] x :=
      nhdsWithin_le_nhds (Ioo_mem_nhds hx (by linarith only))
    refine ⟨Set.Ioo (0 : ℝ) (x + 1), hmem, ?_⟩
    have hconst : IntegrableOn (fun _ : ℝ => D * (x + 1) ^ (1 - δ))
        (Set.Ioo (0 : ℝ) (x + 1)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hconst.mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 ≤ t := ht.1.le
    calc ‖B t‖ ≤ D * t ^ (1 - δ) := hBbound t ht0
      _ ≤ D * (x + 1) ^ (1 - δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 ht.2.le (by linarith only [hδ']))
            (zero_le_one.trans hD)
  have htop : B =O[atTop] (fun t : ℝ => t ^ (-(-(1 - δ)))) := by
    refine Asymptotics.isBigO_iff.2 ⟨D, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [neg_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht _)]
    exact hBbound t ht
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    refine Asymptotics.isBigO_iff.2 ⟨0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B, not_lt.2 ht.le]
  have hd_mel := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simp only [neg_re]; linarith only [hs] : (-s).re < -(1 - δ))
    hbot (by simp only [neg_re]; linarith only : -s.re - 1 < (-s).re)
  have heq : qTail ξ u = fun z => mellin B (-z) := funext (qTail_eq_mellin ξ hu.le)
  rw [heq]
  exact hd_mel.comp s differentiableAt_id.neg

lemma qLFunction_differentiableAt (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D)
    (hb : DirBound ξ δ D) {s : ℂ} (hs : 1 - δ < s.re) :
    DifferentiableAt ℂ (qLFunction ξ) s :=
  differentiableAt_id.mul (qTail_differentiableAt hδ hδ' hD hb zero_lt_one hs)

lemma qLFunction_analyticAt (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D)
    (hb : DirBound ξ δ D) {s : ℂ} (hs : 1 - δ < s.re) :
    AnalyticAt ℂ (qLFunction ξ) s := by
  have hopen : IsOpen {z : ℂ | (1 - δ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (qLFunction ξ) {z : ℂ | (1 - δ) < z.re} :=
    fun z hz => (qLFunction_differentiableAt hδ hδ' hD hb hz).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hs)

lemma qLFunction_cutoff (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D)
    (hb : DirBound ξ δ D) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 - δ < s.re) :
    qLFunction ξ s = (∑ n ∈ Finset.Icc 1 N, qDirCoeff ξ n * (n : ℂ) ^ (-s)) -
      qDirSum ξ N * (N : ℂ) ^ (-s) + s * qTail ξ N s := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hi := qTail_integrable hδ hδ' hD hb zero_lt_one hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have h0 : qDirCoeff ξ 0 = 0 := by
    unfold qDirCoeff
    refine Finset.sum_eq_zero fun I hI => ?_
    obtain ⟨hne, heq⟩ := mem_idealLayer.mp hI
    exact (hne (Ideal.absNorm_eq_zero_iff.mp heq)).elim
  have hab := OAI.LargePrimeGaps.weighted_sum_abel h0 hN (by linarith only [hs, hδ'])
  have hint : (∫ t in (1 : ℝ)..(N : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, qDirCoeff ξ n) * (t : ℂ) ^ (-(s + 1))) =
      qTail ξ 1 s - qTail ξ N s := by
    have hcongr : (∫ t in (1 : ℝ)..(N : ℝ),
        (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, qDirCoeff ξ n) * (t : ℂ) ^ (-(s + 1))) =
        ∫ t in (1 : ℝ)..(N : ℝ), qDirSum ξ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)) :=
      intervalIntegral.integral_congr fun t _ => by rw [qDirSum_eq_sum_qDirCoeff]
    rw [hcongr, ← htail]
    rfl
  rw [hint, ← qDirSum_eq_sum_qDirCoeff] at hab
  unfold qLFunction
  linear_combination -hab

end CMGold
end
end

section
-- Bundled module HeckeAnalytic
/- Adapted from zc635, QGold5HeckeL2 (Apache-2.0).
The truncation is chosen from the power saving and its constant. -/
open NumberField Finset Complex Filter Topology Set MeasureTheory
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}

lemma qLFunction_eq_LSeries (hξ : ∀ J, ‖ξ J‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    qLFunction ξ s = LSeries (qDirCoeff ξ) s := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖qDirCoeff ξ k‖) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    have hcard : (fun n : ℕ => ((idealBall K n).card : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
      refine Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
        (a := dedekindZeta_residue K) ?_
      simpa using tendsto_card_idealBall_div K
    refine Asymptotics.IsBigO.trans (Asymptotics.isBigO_of_le _ fun n => ?_) hcard
    simp only [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      card_idealBall_eq_sum_qRepCount, Nat.cast_sum]
    exact (Finset.sum_le_sum fun k _ => norm_qDirCoeff_le hξ k).trans (le_abs_self _)
  rw [LSeries_eq_mul_integral' (qDirCoeff ξ) zero_le_one hs hO]
  unfold qLFunction qTail
  refine congrArg (fun x => s * x) ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [qDirSum_eq_sum_qDirCoeff]

private lemma summable_qRepCount_weight (K : Type) [Field K] [NumberField K]
    {η : ℝ} (hη : 0 < η) :
    Summable (fun n : ℕ => (qRepCount K n : ℝ) * (n : ℝ) ^ (-1 - η)) := by
  have hL := (LSeriesSummable_qRepCount K (s := ((1 + η : ℝ) : ℂ))
    (by simp; linarith only [hη])).norm
  refine hL.congr fun n => ?_
  by_cases hn : n = 0
  · subst n; simp [qRepCount, idealLayer_zero]
  simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos, Complex.ofReal_re,
    div_eq_mul_inv, ← Real.rpow_neg hnpos.le]
  congr 2; ring

private lemma finite_sum_norm_le (hξ : ∀ J, ‖ξ J‖ ≤ 1) {η : ℝ} (hη : 0 < η)
    {s : ℂ} (hs : 1 - η ≤ s.re) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, qDirCoeff ξ n * (n : ℂ) ^ (-s)‖ ≤
      (∑' n : ℕ, (qRepCount K n : ℝ) * (n : ℝ) ^ (-1 - η)) * (N : ℝ) ^ (2 * η) := by
  have hsumm := summable_qRepCount_weight K hη
  calc ‖∑ n ∈ Finset.Icc 1 N, qDirCoeff ξ n * (n : ℂ) ^ (-s)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖qDirCoeff ξ n * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ((qRepCount K n : ℝ) * (n : ℝ) ^ (-1 - η)) * (N : ℝ) ^ (2 * η) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re]
        calc ‖qDirCoeff ξ n‖ * (n : ℝ) ^ (-s.re)
            ≤ (qRepCount K n : ℝ) * (n : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right (norm_qDirCoeff_le hξ n) (Real.rpow_nonneg hn0.le _)
          _ ≤ (qRepCount K n : ℝ) * (n : ℝ) ^ (-1 + η) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hs])) (Nat.cast_nonneg _)
          _ = ((qRepCount K n : ℝ) * (n : ℝ) ^ (-1 - η)) * (n : ℝ) ^ (2 * η) := by
              rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; ring
          _ ≤ ((qRepCount K n : ℝ) * (n : ℝ) ^ (-1 - η)) * (N : ℝ) ^ (2 * η) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity))
                (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hn0.le _))
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (hsumm.sum_le_tsum _ fun n _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- A saving of size δ gives an arbitrarily small growth exponent on a narrower strip. -/
theorem qLFunction_norm_small_power (K : Type) [Field K] [NumberField K]
    {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ (ξ : Ideal (𝓞 K) →*₀ ℂ) {D : ℝ},
      (∀ J, ‖ξ J‖ ≤ 1) → 1 ≤ D → DirBound ξ δ D → ∀ s : ℂ, 1 - η ≤ s.re →
        ‖qLFunction ξ s‖ ≤ C * (D * (‖s‖ + 2)) ^ ε := by
  let η := δ * ε / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηδ : η ≤ δ / 2 := by
    dsimp [η]; exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hδ.le hε') (by norm_num)
  let S := ∑' n : ℕ, (qRepCount K n : ℝ) * (n : ℝ) ^ (-1 - η)
  have hS : 0 ≤ S := tsum_nonneg fun n =>
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let C₀ := S + 1 + 2 / δ
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀ * 2 ^ (2 * η), η, by positivity, hη, ?_⟩
  intro ξ D hξ hD hb s hs
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  let A := D * (‖s‖ + 2)
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le hD (by linarith only [norm_nonneg s])
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  let B := A ^ (1 / δ)
  have hB1 : 1 ≤ B := Real.one_le_rpow hA1 (by positivity)
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  let N : ℕ := ⌈B⌉₊
  have hBN : B ≤ (N : ℝ) := Nat.le_ceil B
  have hNR : (1 : ℝ) ≤ N := hB1.trans hBN
  have hN1 : 1 ≤ N := by exact_mod_cast hNR
  have hNP : (0 : ℝ) < N := zero_lt_one.trans_le hNR
  have hN2 : (N : ℝ) ≤ 2 * B := by
    have hlt : (N : ℝ) < B + 1 := Nat.ceil_lt_add_one hB0.le
    linarith only [hlt, hB1]
  have hAN : A ≤ (N : ℝ) ^ δ := by
    calc A = B ^ δ := by
          dsimp [B]; rw [← Real.rpow_mul hA0.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ δ := Real.rpow_le_rpow hB0.le hBN hδ.le
  have hsδ : 1 - δ < s.re := by linarith only [hηδ, hs, hδ]
  have hgap : 1 / (s.re - (1 - δ)) ≤ 2 / δ := by
    rw [div_le_div_iff₀ (sub_pos.mpr hsδ) hδ]
    linarith only [hs, hηδ]
  have hbase : A * (N : ℝ) ^ ((1 - δ) - s.re) ≤ (N : ℝ) ^ (2 * η) := by
    calc A * (N : ℝ) ^ ((1 - δ) - s.re)
        ≤ (N : ℝ) ^ δ * (N : ℝ) ^ ((1 - δ) - s.re) :=
          mul_le_mul_of_nonneg_right hAN (by positivity)
      _ ≤ (N : ℝ) ^ (2 * η) := by
          rw [← Real.rpow_add hNP]
          exact Real.rpow_le_rpow_of_exponent_le hNR (by linarith only [hs, hη])
  have hterm1 : ‖∑ n ∈ Finset.Icc 1 N, qDirCoeff ξ n * (n : ℂ) ^ (-s)‖ ≤
      S * (N : ℝ) ^ (2 * η) := finite_sum_norm_le hξ hη hs N
  have hterm2 : ‖qDirSum ξ N * (N : ℂ) ^ (-s)‖ ≤ (N : ℝ) ^ (2 * η) := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNP, Complex.neg_re]
    have hDA : D ≤ A := le_mul_of_one_le_right hDpos.le (by linarith only [norm_nonneg s])
    calc ‖qDirSum ξ N‖ * (N : ℝ) ^ (-s.re)
        ≤ (D * (N : ℝ) ^ (1 - δ)) * (N : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hb N hN1) (by positivity)
      _ = D * (N : ℝ) ^ ((1 - δ) - s.re) := by
          rw [mul_assoc, ← Real.rpow_add hNP, sub_eq_add_neg (1 - δ)]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hDA (by positivity)).trans hbase
  have hterm3 : ‖s * qTail ξ N s‖ ≤ (2 / δ) * (N : ℝ) ^ (2 * η) := by
    rw [norm_mul]
    have hDA : ‖s‖ * D ≤ A := by
      dsimp [A]; rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith only) hDpos.le
    calc ‖s‖ * ‖qTail ξ N s‖
        ≤ ‖s‖ * (D * (N : ℝ) ^ ((1 - δ) - s.re) / (s.re - (1 - δ))) :=
          mul_le_mul_of_nonneg_left (qTail_norm_le hδ hδ' hD hb hNP hsδ) (norm_nonneg s)
      _ = 1 / (s.re - (1 - δ)) * (‖s‖ * D * (N : ℝ) ^ ((1 - δ) - s.re)) := by ring
      _ ≤ _ := mul_le_mul hgap
        ((mul_le_mul_of_nonneg_right hDA (by positivity)).trans hbase)
        (by positivity) (by positivity)
  rw [qLFunction_cutoff hδ hδ' hD hb hN1 hsδ]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  calc _ ≤ (S * (N : ℝ) ^ (2 * η) + (N : ℝ) ^ (2 * η)) + (2 / δ) * (N : ℝ) ^ (2 * η) :=
        by exact add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = C₀ * (N : ℝ) ^ (2 * η) := by dsimp [C₀]; ring
    _ ≤ C₀ * (2 * B) ^ (2 * η) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hNP.le hN2 (by positivity)) hC₀.le
    _ = C₀ * 2 ^ (2 * η) * A ^ ε := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hB0.le, ← mul_assoc]
        dsimp [B]
        rw [← Real.rpow_mul hA0.le, show (1 / δ) * (2 * η) = ε by
          dsimp [η]; field_simp]

/-- The same small power controls the first derivative after shrinking the strip. -/
theorem deriv_qLFunction_norm_small_power (K : Type) [Field K] [NumberField K]
    {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ (ξ : Ideal (𝓞 K) →*₀ ℂ) {D : ℝ},
      (∀ J, ‖ξ J‖ ≤ 1) → 1 ≤ D → DirBound ξ δ D → ∀ s : ℂ, 1 - η ≤ s.re →
        ‖qLFunction ξ s‖ ≤ C * (D * (‖s‖ + 2)) ^ ε ∧
        ‖deriv (qLFunction ξ) s‖ ≤ C * (D * (‖s‖ + 2)) ^ ε := by
  obtain ⟨C, η, hC, hη, hbnd⟩ := qLFunction_norm_small_power K hδ hδ' hε hε'
  let r := min (η / 2) (δ / 4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrη : r ≤ η / 2 := min_le_left _ _
  have hrδ : r ≤ δ / 4 := min_le_right _ _
  refine ⟨C + C * 2 ^ ε / r, r, by positivity, hr, ?_⟩
  intro ξ D hξ hD hb s hs
  have hD0 := zero_lt_one.trans_le hD
  have hre : ∀ z : ℂ, dist z s ≤ r → 1 - η ≤ z.re ∧ 1 - δ < z.re := by
    intro z hz
    have hd := Complex.re_le_norm (s - z)
    rw [Complex.sub_re, ← dist_eq_norm, dist_comm] at hd
    constructor <;> linarith only [hd, hz, hs, hrδ, hrη, hδ]
  constructor
  · refine (hbnd ξ hξ hD hb s (by linarith only [hs, hrη, hη])).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hdiff : DiffContOnCl ℂ (qLFunction ξ) (Metric.ball s r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro z hz
    exact (qLFunction_differentiableAt hδ hδ' hD hb
      (hre z (Metric.mem_closedBall.mp hz)).2).differentiableWithinAt
  have hcircle : ∀ z ∈ Metric.sphere s r,
      ‖qLFunction ξ z‖ ≤ C * 2 ^ ε * (D * (‖s‖ + 2)) ^ ε := by
    intro z hz
    have hdist := Metric.mem_sphere.mp hz
    have hnorm : ‖z‖ + 2 ≤ 2 * (‖s‖ + 2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z - s) s
      linarith only [this, hdist, hrδ, hδ', norm_nonneg s]
    have hmul : D * (‖z‖ + 2) ≤ 2 * (D * (‖s‖ + 2)) := by
      rw [mul_left_comm 2]
      exact mul_le_mul_of_nonneg_left hnorm hD0.le
    calc ‖qLFunction ξ z‖
        ≤ C * (D * (‖z‖ + 2)) ^ ε := hbnd ξ hξ hD hb z (hre z hdist.le).1
      _ ≤ C * (2 * (D * (‖s‖ + 2))) ^ ε :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmul hε.le) hC.le
      _ = C * 2 ^ ε * (D * (‖s‖ + 2)) ^ ε := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity), mul_assoc]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff hcircle).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity)

end CMGold
end
end

section
-- Bundled module LatticeDefs
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

def tri (N n : ℕ) : ℝ := max 0 (1 - (n : ℝ) / N)

def smCount (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) : ℂ :=
  ∑ I ∈ idealBall K N, (tri N (Ideal.absNorm I) : ℂ) * ξ I

def smRatio (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) : ℂ := smCount ξ N / (N : ℂ)

def SmError (ξ : Ideal (𝓞 K) →*₀ ℂ) (δ D : ℝ) (b : ℂ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ‖smCount ξ N - (N : ℂ) * b‖ ≤ D * (N : ℝ) ^ (1-δ)

def DilationBound (ξ : Ideal (𝓞 K) →*₀ ℂ) (δ D : ℝ) : Prop :=
  ∀ N k : ℕ, 1 ≤ N → 1 ≤ k →
    ‖smCount ξ (k ^ deg K * N) - (k : ℂ) ^ deg K * smCount ξ N‖ ≤
      (k : ℝ) ^ deg K * D * (N : ℝ) ^ (1-δ)

structure GoodMode (ψ : Arch K → ℂ) (L : ℝ) : Prop where
  one_le : 1 ≤ L
  norm : ∀ x : Arch K, (∀ v, x v ≠ 0) → ‖ψ x‖ = 1
  mul : ∀ {x y : Arch K}, (∀ v, x v ≠ 0) → (∀ v, y v ≠ 0) → ψ (x*y) = ψ x * ψ y
  scale : ∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ r : ℝ, 0 < r → ψ (r • x) = ψ x
  lip : ∀ (x y : Arch K) (r : ℝ), 0 < r → (∀ v, r ≤ ‖x v‖) → (∀ v, r ≤ ‖y v‖) →
    ‖ψ x - ψ y‖ ≤ L * ‖x-y‖ / r

def smWeight (ψ : Arch K → ℂ) (N : ℕ) (x : 𝓞 K) : ℂ :=
  (tri N (nrm x) : ℂ) * (shape (emb x) : ℂ) * ψ (emb x)

lemma tri_nonneg (N n : ℕ) : 0 ≤ tri N n := le_max_left _ _

lemma tri_le_one (N n : ℕ) : tri N n ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

lemma tri_of_le {N n : ℕ} (hn : n ≤ N) : tri N n = 1 - (n : ℝ) / N := by
  rcases eq_or_ne N 0 with rfl|hN
  · simp [tri]
  exact max_eq_right (sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < N)).mpr
    (by exact_mod_cast hn)))

lemma tri_of_lt {N n : ℕ} (hN : 0 < N) (hn : N < n) : tri N n = 0 :=
  max_eq_left (sub_nonpos.mpr ((one_le_div (by positivity : (0:ℝ) < N)).mpr
    (by exact_mod_cast hn.le)))

end CMGold
end
end

section
-- Bundled module LatticePlan
open NumberField
noncomputable section
namespace CMGold

def GridBound (K : Type) [Field K] [NumberField K] (δ C : ℝ) (k : ℕ) : Prop :=
  ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
  ∀ {a t : 𝓞 K} {r H : ℝ}, 0 < r → 1 ≤ H →
    (∀ v, r ≤ ‖emb a v‖ ∧ ‖emb a v‖ ≤ H*r) → ht t ≤ H*r →
  ∀ N : ℕ, 1 ≤ N →
    (∑ᶠ y : 𝓞 K, ‖smWeight ψ (nrm a * N) (a*y+t) - smWeight ψ (nrm a * N) (a*y)‖) ≤
      C * L * H ^ k * (N:ℝ)^(1-δ)

def TrivialMode {K : Type} [Field K] [NumberField K] (ψ : Arch K → ℂ) : Prop :=
  ∀ x : Arch K, (∀ v, x v ≠ 0) → ψ x = 1

def SmoothLatticeBound (K : Type) [Field K] [NumberField K] (δ C : ℝ) (k : ℕ) : Prop :=
  SmError (idealOne K) δ C ((dedekindZeta_residue K : ℂ) / 2) ∧
  ∀ {d : 𝓞 K}, d ≠ 0 → ∀ {χ : QChar d} {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
    χ ≠ 1 ∨ ¬ TrivialMode ψ → ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) →
    (∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x * ψ (emb x)) →
      SmError ξ δ (C * L * (nrm d : ℝ) ^ k) 0

def LatticeBound (K : Type) [Field K] [NumberField K] (δ C : ℝ) (k : ℕ) : Prop :=
  (∀ N : ℕ, 1 ≤ N → |((idealBall K N).card:ℝ) - (N:ℝ) * dedekindZeta_residue K| ≤
    C * (N:ℝ)^(1-δ)) ∧
  ∀ {d : 𝓞 K}, d ≠ 0 → ∀ {χ : QChar d} {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
    χ ≠ 1 ∨ ¬ TrivialMode ψ → ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) →
    (∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x * ψ (emb x)) →
      DirBound ξ δ (C * L * (nrm d : ℝ) ^ k)

end CMGold
end
end

section
-- Bundled module Geometry
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]


/- A single constant controls both directions of change of coordinates
as well as multiplication in the integral basis. -/
private def coordBound (K : Type) [Field K] [NumberField K] : ℝ :=
  1 + ‖(mixedCoord K).toContinuousLinearMap‖ + ‖(mixedCoord K).symm.toContinuousLinearMap‖

def geoConst (K : Type) [Field K] [NumberField K] : ℝ := coordBound K ^ 3

private lemma one_le_coordBound (K : Type) [Field K] [NumberField K] : 1 ≤ coordBound K := by
  unfold coordBound
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))

private lemma coordBound_le_geoConst (K : Type) [Field K] [NumberField K] :
    coordBound K ≤ geoConst K := by
  simpa only [pow_one,geoConst] using pow_le_pow_right₀ (one_le_coordBound K) (by decide : 1 ≤ 3)

lemma one_le_geoConst (K : Type) [Field K] [NumberField K] : 1 ≤ geoConst K :=
  (one_le_coordBound K).trans (coordBound_le_geoConst K)

lemma geoConst_pos (K : Type) [Field K] [NumberField K] : 0 < geoConst K :=
  lt_of_lt_of_le zero_lt_one (one_le_geoConst K)

private lemma ht_bound_aux (x : 𝓞 K) : ht x ≤ coordBound K * ‖emb x‖ := by
  have h := (mixedCoord K).toContinuousLinearMap.le_opNorm (mixedEmbedding K (x:K))
  change ‖mixedCoord K (mixedEmbedding K (x:K))‖ ≤ _ at h
  rw [mixedCoord_apply,norm_mixedEmbedding_eq] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold coordBound
  exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (norm_nonneg _))

private lemma emb_bound_aux (x : 𝓞 K) : ‖emb x‖ ≤ coordBound K * ht x := by
  have h := (mixedCoord K).symm.toContinuousLinearMap.le_opNorm
    (mixedCoord K (mixedEmbedding K (x:K)))
  change ‖(mixedCoord K).symm (mixedCoord K (mixedEmbedding K (x:K)))‖ ≤ _ at h
  rw [ContinuousLinearEquiv.symm_apply_apply,norm_mixedEmbedding_eq,mixedCoord_apply] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (ht_nonneg _)
  unfold coordBound
  exact le_add_of_nonneg_left (by positivity)

lemma ht_le_norm_emb (x : 𝓞 K) : ht x ≤ geoConst K * ‖emb x‖ :=
  (ht_bound_aux x).trans (mul_le_mul_of_nonneg_right (coordBound_le_geoConst K) (norm_nonneg _))

lemma norm_emb_le (x : 𝓞 K) : ‖emb x‖ ≤ geoConst K * ht x :=
  (emb_bound_aux x).trans (mul_le_mul_of_nonneg_right (coordBound_le_geoConst K) (ht_nonneg _))

lemma norm_emb_apply_le (x : 𝓞 K) (v : InfinitePlace K) : ‖emb x v‖ ≤ geoConst K * ht x :=
  (norm_le_pi_norm (emb x) v).trans (norm_emb_le x)

lemma ht_mul_le (x y : 𝓞 K) : ht (x*y) ≤ geoConst K * ht x * ht y := by
  have hb : 0 ≤ coordBound K := zero_le_one.trans (one_le_coordBound K)
  calc
    _ ≤ coordBound K * ‖emb (x*y)‖ := ht_bound_aux _
    _ ≤ coordBound K * (‖emb x‖ * ‖emb y‖) := by
      rw [emb_mul]
      exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) hb
    _ ≤ coordBound K * ((coordBound K * ht x) * (coordBound K * ht y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (emb_bound_aux x) (emb_bound_aux y) (norm_nonneg _)
        (mul_nonneg hb (ht_nonneg _))) hb
    _ = _ := by unfold geoConst; ring

lemma nrm_le_ht (x : 𝓞 K) : (nrm x : ℝ) ≤ (geoConst K * ht x)^deg K :=
  nrm_upper_of_emb_le (mul_nonneg (geoConst_pos K).le (ht_nonneg x)) (norm_emb_apply_le x)

lemma nrm_le_norm_emb (x : 𝓞 K) : (nrm x : ℝ) ≤ ‖emb x‖^deg K :=
  nrm_upper_of_emb_le (norm_nonneg _) (norm_le_pi_norm (emb x))

lemma norm_emb_box_bounds {x : 𝓞 K} {c : ℤ} {X : ℕ} (hx : x ∈ box K c X)
    (v : InfinitePlace K) :
    (|(c:ℝ)| - geoConst K) * X ≤ ‖emb x v‖ ∧ ‖emb x v‖ ≤ (|(c:ℝ)| + geoConst K) * X := by
  have h := (norm_emb_apply_le (x - center K c X) v).trans
    (mul_le_mul_of_nonneg_left (mem_box.mp hx) (geoConst_pos K).le)
  rw [emb_sub,Pi.sub_apply] at h
  have h' := (abs_norm_sub_norm_le _ _).trans h
  rw [norm_emb_center,abs_le] at h'
  constructor <;> linarith

lemma nrm_box_bounds {x : 𝓞 K} {c : ℤ} {X : ℕ} (hc : geoConst K + 1 ≤ |(c:ℝ)|)
    (hx : x ∈ box K c X) :
    (X:ℝ)^deg K ≤ (nrm x : ℝ) ∧ (nrm x : ℝ) ≤ ((|(c:ℝ)| + geoConst K) * X)^deg K := by
  refine ⟨nrm_lower_of_le_emb (Nat.cast_nonneg X) ?_,
    nrm_upper_of_emb_le (mul_nonneg (add_nonneg (abs_nonneg _) (geoConst_pos K).le)
      (Nat.cast_nonneg _)) (fun v => (norm_emb_box_bounds hx v).2)⟩
  intro v
  exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith : 1 ≤ |(c:ℝ)| - geoConst K)).trans
    (norm_emb_box_bounds hx v).1

lemma ne_zero_of_mem_box {x : 𝓞 K} {c : ℤ} {X : ℕ} (hc : geoConst K + 1 ≤ |(c:ℝ)|)
    (hX : 0 < X) (hx : x ∈ box K c X) : x ≠ 0 := by
  have h : (0:ℝ) < nrm x := lt_of_lt_of_le (by positivity) (nrm_box_bounds hc hx).1
  exact nrm_eq_zero.not.mp (Nat.cast_pos.mp h).ne'

lemma ht_mul_inverse {x y : 𝓞 K} {r : ℝ} (hr : 0 ≤ r) (hx : ∀ v, r ≤ ‖emb x v‖) :
    r * ht y ≤ (geoConst K)^2 * ht (x*y) := by
  have he : r * ‖emb y‖ ≤ ‖emb (x*y)‖ := by
    rw [←abs_of_nonneg hr,←Real.norm_eq_abs,←norm_smul,emb_mul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro v
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    refine le_trans ?_ (norm_le_pi_norm (emb x * emb y) v)
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right (hx v) (norm_nonneg _)
  calc
    _ ≤ r * (geoConst K * ‖emb y‖) := mul_le_mul_of_nonneg_left (ht_le_norm_emb y) hr
    _ = geoConst K * (r * ‖emb y‖) := mul_left_comm _ _ _
    _ ≤ geoConst K * (geoConst K * ht (x*y)) :=
      mul_le_mul_of_nonneg_left (he.trans (norm_emb_le _)) (geoConst_pos K).le
    _ = _ := by ring

end CMGold
end
end

section
-- Bundled module LogGeometry
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]


private lemma log_sub_le_scaled {a b r : ℝ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    Real.log a - Real.log b ≤ |a - b| / r := by
  have ha' := hr.trans_le ha
  have hb' := hr.trans_le hb
  calc
    _ = Real.log (a / b) := (Real.log_div ha'.ne' hb'.ne').symm
    _ ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha' hb')
    _ = (a-b) / b := by rw [sub_div,div_self hb'.ne']
    _ ≤ |a-b| / b := div_le_div_of_nonneg_right (le_abs_self _) hb'.le
    _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) hr hb

private lemma log_abs_sub_le_scaled {a b r : ℝ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / r := by
  apply abs_sub_le_iff.mpr
  exact ⟨log_sub_le_scaled hr ha hb, by rw [abs_sub_comm]; exact log_sub_le_scaled hr hb ha⟩

lemma log_nrm_eq_sum {x : 𝓞 K} (hx : x ≠ 0) :
    Real.log (nrm x) = ∑ v, (v.mult : ℝ) * Real.log ‖emb x v‖ := by
  rw [←prod_norm_emb,Real.log_prod (fun v _ =>
    pow_ne_zero _ (norm_ne_zero_iff.mpr (emb_ne_zero hx v)))]
  simp only [Real.log_pow]

lemma log_nrm_sub_of_norm_emb {x y : 𝓞 K} {r : ℝ} (hr : 0 < r)
    (hx : ∀ v, r ≤ ‖emb x v‖) (hy : ∀ v, r ≤ ‖emb y v‖) :
    |Real.log (nrm x) - Real.log (nrm y)| ≤ (deg K : ℝ) * ‖emb (x-y)‖ / r := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hn {z : 𝓞 K} (hz : ∀ v, r ≤ ‖emb z v‖) : z ≠ 0 := by
    rintro rfl
    have := hr.trans_le (hz v₀)
    simp at this
  rw [log_nrm_eq_sum (hn hx),log_nrm_eq_sum (hn hy),←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * (‖emb (x-y)‖ / r) := by
      apply Finset.sum_le_sum
      intro v _
      rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg v.mult : (0:ℝ) ≤ v.mult)]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (log_abs_sub_le_scaled hr (hx v) (hy v)).trans
      apply div_le_div_of_nonneg_right _ hr.le
      apply (abs_norm_sub_norm_le _ _).trans
      rw [emb_sub]
      exact norm_le_pi_norm (emb x - emb y) v
    _ = _ := by
      rw [←Finset.sum_mul,←Nat.cast_sum,InfinitePlace.sum_mult_eq,deg_eq,mul_div_assoc]

lemma log_nrm_box_sub {x y : 𝓞 K} {c : ℤ} {X : ℕ}
    (hc : geoConst K + 1 ≤ |(c:ℝ)|) (hX : 0 < X)
    (hx : x ∈ box K c X) (hy : y ∈ box K c X) :
    |Real.log (nrm x) - Real.log (nrm y)| ≤ (deg K : ℝ) * geoConst K * ht (x-y) / X := by
  have hlow {z : 𝓞 K} (hz : z ∈ box K c X) (v : InfinitePlace K) : (X : ℝ) ≤ ‖emb z v‖ :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith : 1 ≤ |(c:ℝ)| - geoConst K)).trans
      (norm_emb_box_bounds hz v).1
  apply (log_nrm_sub_of_norm_emb (Nat.cast_pos.mpr hX) (hlow hx) (hlow hy)).trans
  rw [mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_emb_le _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end CMGold
end
end
