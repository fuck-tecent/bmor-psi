import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.Cstar
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SieveCharacter

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/SelbergDenom.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

open Dyadic2k.P3star.ForBaseTwo

/-!
# The Selberg denominator with the primes dividing 30 removed

The odd denominator and its unconditional asymptotic are due to logtrusoul,
`Dyadic2kLitP3starUpperSieveGrh.Proof1` (Apache-2.0, 8332c4292).
Restoring the factors 3 and 5 changes the cutoff by at most a factor of 15.
-/

noncomputable section
namespace HBFixedSieve.Selberg
open Filter Dyadic2k.P3star

private def terms (m R : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R).filter (fun d => Squarefree d ∧ d.Coprime m)

private def weight (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, 1 / ((p : ℝ) - 2)

def denom (m R : ℕ) : ℝ := ∑ d ∈ terms m R, weight d

private lemma weight_nonneg (d : ℕ) : 0 ≤ weight d := by
  refine Finset.prod_nonneg fun p hp => ?_
  have h : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  exact div_nonneg zero_le_one (sub_nonneg.mpr h)

lemma denom_pos (m : ℕ) {R : ℕ} (hR : 1 ≤ R) : 0 < denom m R := by
  have h1 : 1 ∈ terms m R := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR⟩, squarefree_one, Nat.coprime_one_left _⟩
  exact lt_of_lt_of_le (by simp [weight] : 0 < weight 1)
    (Finset.single_le_sum (f := weight) (fun n _ => weight_nonneg n) h1)

private lemma odd_denom (R : ℕ) : denom 2 R = selbergDenominator R := by
  rw [selbergDenominator_eq_filter]
  unfold denom terms weight
  have h : ∀ d : ℕ, d.Coprime 2 ↔ ¬ 2 ∣ d := fun _ => by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
  simp only [h]

private lemma sum_mono {S T : Finset ℕ} (h : S ⊆ T) :
    ∑ d ∈ S, weight d ≤ ∑ d ∈ T, weight d :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun d _ _ => weight_nonneg d)

/-- Partition squarefree moduli according to whether they contain `p`.
Putting the factor back increases the cutoff by at most `p`. -/
private lemma denom_step (m R : ℕ) {p : ℕ} (hp : p.Prime) (hpm : p.Coprime m) :
    denom m R ≤ (1 + 1 / ((p : ℝ) - 2)) * denom (p * m) R ∧
    (1 + 1 / ((p : ℝ) - 2)) * denom (p * m) R ≤ denom m (p * R) := by
  let S := terms (p * m) R
  let U := S ∪ S.image (fun d => p * d)
  have hdisj : Disjoint S (S.image (fun d => p * d)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hn'
    have hc := (Nat.coprime_mul_iff_right.mp (Finset.mem_filter.mp hn).2.2).1
    exact hp.coprime_iff_not_dvd.mp hc.symm (dvd_mul_right _ _)
  have hsum : ∑ d ∈ U, weight d = (1 + 1 / ((p : ℝ) - 2)) * denom (p * m) R := by
    have hinj : Set.InjOn (fun d => p * d) (↑S : Set ℕ) :=
      fun _ _ _ _ h => Nat.mul_left_cancel hp.pos h
    rw [Finset.sum_union hdisj, Finset.sum_image hinj, add_mul, one_mul]
    change _ = (∑ d ∈ S, weight d) + _ * (∑ d ∈ S, weight d)
    rw [Finset.mul_sum]
    apply congrArg (_ + ·)
    refine Finset.sum_congr rfl fun d hd => ?_
    have hc := (Nat.coprime_mul_iff_right.mp (Finset.mem_filter.mp hd).2.2).1.symm
    rw [weight, hc.primeFactors_mul, Finset.prod_union hc.disjoint_primeFactors,
      hp.primeFactors, Finset.prod_singleton]
    rfl
  rw [← hsum]
  constructor
  · apply sum_mono
    intro d hd
    obtain ⟨hI, hsq, hcop⟩ := Finset.mem_filter.mp hd
    apply Finset.mem_union.mpr
    by_cases hpd : p ∣ d
    · obtain ⟨n, rfl⟩ := hpd
      obtain ⟨hpn, _, hn⟩ := Nat.squarefree_mul_iff.mp hsq
      have hm := (Nat.coprime_mul_iff_left.mp hcop).2
      have hnR := (Nat.le_mul_of_pos_left n hp.pos).trans (Finset.mem_Icc.mp hI).2
      exact Or.inr (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn.ne_zero, hnR⟩, hn,
          hpn.symm.mul_right hm⟩, rfl⟩)
    · exact Or.inl (Finset.mem_filter.mpr
        ⟨hI, hsq, (hp.coprime_iff_not_dvd.mpr hpd).symm.mul_right hcop⟩)
  · apply sum_mono
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨hI, hsq, hcop⟩ := Finset.mem_filter.mp hd
      obtain ⟨h1, hR⟩ := Finset.mem_Icc.mp hI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨h1, hR.trans (Nat.le_mul_of_pos_left _ hp.pos)⟩,
        hsq, (Nat.coprime_mul_iff_right.mp hcop).2⟩
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hI, hsq, hcop⟩ := Finset.mem_filter.mp hn
      obtain ⟨h1, hR⟩ := Finset.mem_Icc.mp hI
      obtain ⟨hnp, hnm⟩ := Nat.coprime_mul_iff_right.mp hcop
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hp.pos h1, Nat.mul_le_mul_left p hR⟩,
        Nat.squarefree_mul_iff.mpr ⟨hnp.symm, hp.squarefree, hsq⟩, hpm.mul_left hnm⟩

lemma denom_compare (R : ℕ) :
    selbergDenominator R ≤ (8 / 3 : ℝ) * denom 30 R ∧
    (8 / 3 : ℝ) * denom 30 R ≤ selbergDenominator (15 * R) := by
  have h₁ := denom_step 2 R (p := 3) (by decide) (by decide)
  have h₂ := denom_step 6 R (p := 5) (by decide) (by decide)
  have h₃ := denom_step 2 (5 * R) (p := 3) (by decide) (by decide)
  rw [← odd_denom, ← odd_denom, show 15 * R = 3 * (5 * R) by ring]
  norm_num at h₁ h₂ h₃
  constructor <;> linarith

private lemma log_ratio {X Y : ℕ → ℝ} {c : ℝ}
    (hx : Tendsto X atTop atTop) (hy : Tendsto Y atTop atTop)
    (hr : Tendsto (fun n => X n / Y n) atTop (nhds c)) (hc : c ≠ 0) :
    Tendsto (fun n => Real.log (X n) / Real.log (Y n)) atTop (nhds 1) := by
  have h := ((hr.log hc).div_atTop (Real.tendsto_log_atTop.comp hy)).add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0, hy.eventually_gt_atTop 1] with n hn hn'
  change Real.log (X n / Y n) / Real.log (Y n) + 1 = _
  rw [Real.log_div hn.ne' (zero_lt_one.trans hn').ne', sub_div,
    div_self (Real.log_pos hn').ne', sub_add_cancel]

private lemma denom_scaled_limit :
    Tendsto (fun R : ℕ => (8 / 3 : ℝ) * denom 30 R / Real.log R) atTop
      (nhds (1 / (2 * twinConstant))) := by
  have ht : Tendsto (fun R : ℕ => 15 * R) atTop atTop :=
    tendsto_atTop_mono (fun R => Nat.le_mul_of_pos_left R (by decide : 0 < 15)) tendsto_id
  have hr : Tendsto (fun R : ℕ => ((15 * R : ℕ) : ℝ) / R) atTop (nhds 15) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by positivity)]
  have h' := log_ratio (tendsto_natCast_atTop_atTop.comp ht) tendsto_natCast_atTop_atTop
    hr (by norm_num)
  have hu := (selbergDenominator_tendsto.comp ht).mul h'
  rw [mul_one] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' selbergDenominator_tendsto hu
  · filter_upwards [eventually_gt_atTop 1] with R hR
    exact div_le_div_of_nonneg_right (denom_compare R).1
      (Real.log_nonneg (by exact_mod_cast hR.le))
  · filter_upwards [eventually_gt_atTop 1, ht.eventually_gt_atTop 1] with R hR hR'
    change _ ≤ selbergDenominator (15 * R) / Real.log ((15 * R : ℕ) : ℝ) *
      (Real.log ((15 * R : ℕ) : ℝ) / Real.log R)
    rw [div_mul_div_cancel₀ (Real.log_pos (by exact_mod_cast hR' : (1 : ℝ) < (15 * R : ℕ))).ne']
    exact div_le_div_of_nonneg_right (denom_compare R).2
      (Real.log_nonneg (by exact_mod_cast hR.le))

/-- Removing the factors at 2, 3, and 5 gives the exact progression constant. -/
theorem denom_limit :
    Tendsto (fun R : ℕ => Real.log R / denom 30 R) atTop (nhds (30 / 8 * Cstar)) := by
  have ht := twinConstant_pos
  have h := (denom_scaled_limit.inv₀ (by positivity)).const_mul (8 / 3 : ℝ)
  rw [show (8 / 3 : ℝ) * (1 / (2 * twinConstant))⁻¹ = 30 / 8 * Cstar by
    rw [Cstar, inv_div, div_one]; ring] at h
  refine h.congr' ?_
  filter_upwards with R
  rw [inv_div]
  ring

/-- The radius for level `H^0.499`. -/
def radius (H : ℕ) : ℕ := ⌊(H : ℝ) ^ ((499 : ℝ) / 2000)⌋₊

lemma radius_tendsto : Tendsto radius atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 499 / 2000)).comp tendsto_natCast_atTop_atTop)

theorem radius_denom_limit :
    Tendsto (fun H : ℕ => Real.log H / denom 30 (radius H)) atTop
      (nhds (2 / (499 / 1000) * (30 / 8) * Cstar)) := by
  let θ : ℝ := 499 / 2000
  have hθ : 0 < θ := by unfold θ; norm_num
  have ht : Tendsto (fun H : ℕ => (H : ℝ) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun H : ℕ => (radius H : ℝ) / (H : ℝ) ^ θ) atTop (nhds 1) :=
    tendsto_nat_floor_div_atTop.comp ht
  have hl := log_ratio (tendsto_natCast_atTop_atTop.comp radius_tendsto) ht hr one_ne_zero
  have h := ((denom_limit.comp radius_tendsto).div hl one_ne_zero).div_const θ
  rw [show 30 / 8 * Cstar / 1 / θ = 2 / (499 / 1000) * (30 / 8) * Cstar by
    unfold θ; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, radius_tendsto.eventually_gt_atTop 1] with H hH hR
  change Real.log (radius H) / denom 30 (radius H) /
      (Real.log (radius H) / Real.log ((H : ℝ) ^ θ)) / θ = _
  have hrpos : 0 < Real.log (radius H) := Real.log_pos (by exact_mod_cast hR)
  have hd := denom_pos 30 hR.le
  rw [Real.log_rpow (by positivity)]
  field_simp

lemma radius_sq (H : ℕ) :
    (radius H : ℝ)^2 ≤ (H : ℝ)^((499 : ℝ) / 1000) := by
  calc
    _ ≤ ((H : ℝ)^((499 : ℝ) / 2000)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
    _ = _ := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg H)]
      norm_num

lemma radius_lt {H : ℕ} (hH : 1 < H) :
    (radius H : ℝ) < (H : ℝ)^((1 : ℝ) / 4) :=
  (Nat.floor_le (by positivity : 0 ≤ (H : ℝ)^((499 : ℝ) / 2000))).trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hH) (by norm_num))

/-- Product of primes from 7 through the radius. -/
def primeProd (R : ℕ) : ℕ := primorial R / 30

lemma primeProd_mul {R : ℕ} (hR : 5 ≤ R) : 30 * primeProd R = primorial R := by
  apply Nat.mul_div_cancel'
  rw [show (30 : ℕ) = primorial 5 by decide]
  exact primorial_dvd_primorial hR

lemma primeProd_squarefree {R : ℕ} (hR : 5 ≤ R) : Squarefree (primeProd R) :=
  (squarefree_primorial R).squarefree_of_dvd (by
    rw [← primeProd_mul hR]
    exact dvd_mul_left _ _)

lemma primeProd_coprime {R : ℕ} (hR : 5 ≤ R) : (primeProd R).Coprime 30 :=
  (Nat.coprime_of_squarefree_mul (show Squarefree (30 * primeProd R) by
    rw [primeProd_mul hR]; exact squarefree_primorial R)).symm

lemma primeProd_odd {R : ℕ} (hR : 5 ≤ R) : ¬ 2 ∣ primeProd R :=
  Nat.prime_two.coprime_iff_not_dvd.mp
    ((primeProd_coprime hR).symm.coprime_dvd_left (by decide : 2 ∣ 30))

lemma primeProd_le {R p : ℕ} (hR : 5 ≤ R) (hp : p.Prime) (hd : p ∣ primeProd R) : p ≤ R :=
  hp.dvd_primorial_iff.mp (hd.trans (by rw [← primeProd_mul hR]; exact dvd_mul_left _ _))

/-- Identify the normalizing sum in the finite optimal sieve with the
denominator whose asymptotic was computed above. -/
lemma primeProd_normalizer {R : ℕ} (hR : 5 ≤ R) :
    OAI.Problem337.SelbergOptimal.normalizer
      (shiftedPrimeSieve ∅ (primeProd R) (primeProd_squarefree hR) (primeProd_odd hR)) R =
      denom 30 R := by
  rw [shiftedPrimeSieve_normalizer]
  unfold denom weight terms
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hm, hdR⟩
    have hd := Nat.dvd_of_mem_divisors hm
    exact ⟨⟨Nat.pos_of_mem_divisors hm, hdR⟩, (primeProd_squarefree hR).squarefree_of_dvd hd,
      (primeProd_coprime hR).coprime_dvd_left hd⟩
  · rintro ⟨⟨_, hdR⟩, hs, hcop⟩
    have hd := hs.dvd_primorial.trans (primorial_dvd_primorial hdR)
    rw [← primeProd_mul hR] at hd
    exact ⟨Nat.mem_divisors.mpr
      ⟨hcop.dvd_of_dvd_mul_left hd, (primeProd_squarefree hR).ne_zero⟩, hdR⟩

end HBFixedSieve.Selberg
