import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ErrorBudget
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.RetainedMass
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.EnergyStrata

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline
namespace FiniteWideG

def widthG (R : ℝ) : ℝ := 15 * Fit.eps + (1 - R) / 2

def tightLocalError (c : ℝ) : ℝ :=
  1 / 5000 + 20 * c + (41 / 10) * c ^ (3 / 4 : ℝ) + 34 * (c ^ (3 / 4 : ℝ)) ^ 2

def tightSpectralSize (s : ℝ) (F : ℝ → ℝ) : ℝ :=
  Real.sqrt (fullSq (spectralValue s F) + tightLocalError (Fit.eps * s) * fullSq F)

def tightWeightBound (s : ℝ) (F : ℝ → ℝ) : ℝ :=
  Fit.spectrumConstant * s ^ (-(17 / 12) : ℝ) * tightSpectralSize s F

def tightNodeOp (s : ℝ) : ℝ :=
  Real.sqrt (4 + tightLocalError (Fit.eps * s))

theorem widthG_range {R : ℝ} (h : 499 / 500 ≤ R) (h' : R ≤ 1) :
    499 / 1000 ≤ R / 2 ∧ R / 2 ≤ 1 / 2 ∧ 0 ≤ widthG R ∧ widthG R ≤ 1 / 250 ∧ widthG R ≤ Fit.width R := by
  unfold widthG Fit.width Fit.eps
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem tightLocalError_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ tightLocalError c := by
  unfold tightLocalError
  have hv : 0 ≤ c ^ (3 / 4 : ℝ) := Real.rpow_nonneg hc _
  positivity

theorem tightSpectralSize_nonneg (s : ℝ) (F : ℝ → ℝ) : 0 ≤ tightSpectralSize s F :=
  Real.sqrt_nonneg _

theorem tightWeightBound_nonneg {s : ℝ} (hs : 0 < s) (F : ℝ → ℝ) : 0 ≤ tightWeightBound s F :=
  mul_nonneg (mul_nonneg Fit.spectrumConstant_pos.le (Real.rpow_nonneg hs.le _))
    (tightSpectralSize_nonneg _ _)

theorem tight_spectrum_physical {s : ℝ} (hs : 0 < s) (F : ℝ → ℝ) :
    fullSq (spectralValue (Fit.eps * s) (Fit.physical F)) +
      tightLocalError (Fit.eps * s) * fullSq (Fit.physical F) =
      Fit.eps ^ 3 * (tightSpectralSize s F) ^ 2 := by
  rw [Fit.physical_spectral, Fit.physical_square, Fit.physical_square, tightSpectralSize, Real.sq_sqrt]
  · change _ = Fit.eps ^ 3 * (fullSq (spectralValue s F) + tightLocalError (Fit.eps * s) * fullSq F)
    ring
  · exact add_nonneg (fullSq_nonneg _)
      (mul_nonneg (tightLocalError_nonneg (mul_nonneg Fit.eps_pos.le hs.le)) (fullSq_nonneg _))

theorem tight_op_bound {s : ℝ} (hs : 0 < s) (hs' : s ≤ 5) :
    tightNodeOp s ≤ 2012 / 1000 := by
  have hc0 : 0 ≤ Fit.eps * s := mul_nonneg Fit.eps_pos.le hs.le
  have hc1 : Fit.eps * s ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_left hs' Fit.eps_pos.le
    norm_num [Fit.eps] at this ⊢
    linarith
  have hv : (Fit.eps * s) ^ (3 / 4 : ℝ) ≤ 5624 / 1000000 :=
    three_quarters_le hc0 (by norm_num) ((pow_le_pow_left₀ hc0 hc1 3).trans (by norm_num))
  have hv0 : 0 ≤ (Fit.eps * s) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hc0 _
  have hvsq := (sq_le_sq₀ hv0 (by norm_num : (0 : ℝ) ≤ 5624 / 1000000)).mpr hv
  unfold tightNodeOp tightLocalError
  apply (Real.sqrt_le_iff).mpr
  constructor
  · norm_num
  · nlinarith only [hc1, hv, hvsq]

theorem cumulative_nine_le : cumulative (-(3 / 4)) 9 ≤ 9512 / 100000 := by
  let S : Finset ℕ := Finset.Ico 64 576
  let subRect : ℝ → ℝ := fun z ↦ ∑ j ∈ S, KernelCert.cellDensity j z
  have hsub : S ⊆ KernelCert.fineSet := Finset.Ico_subset_Ico_right (by decide)
  have hint : Integrable subRect := integrable_finsetSum S (fun j _ ↦ KernelCert.cell_integrable j)
  have hle : ∀ z, subRect z ≤ (Iic (9 : ℝ)).indicator unitQ z := by
    intro z
    by_cases hx : ∃ j ∈ S, z ∈ KernelCert.cell j
    · obtain ⟨j, hj, hz⟩ := hx
      have hj1 : j < 576 := (Finset.mem_Ico.mp hj).2
      have hz9 : z ∈ Iic (9 : ℝ) := by
        have hhi : KernelCert.fineHi j ≤ 9 := by
          unfold KernelCert.fineHi gridPt
          have : (j : ℝ) + 1 ≤ 576 := by exact_mod_cast hj1
          push_cast
          linarith
        exact hz.2.trans hhi
      rw [Set.indicator_of_mem hz9]
      change (∑ k ∈ S, KernelCert.cellDensity k z) ≤ unitQ z
      rw [Finset.sum_eq_single_of_mem j hj]
      · simpa only [KernelCert.cellDensity, indicator_of_mem hz] using
          KernelCert.mass_le_unitQ (hsub hj) hz
      · intro k _ hk
        exact indicator_of_notMem (fun h ↦ hk (KernelCert.cell_unique h hz)) _
    · change (∑ j ∈ S, KernelCert.cellDensity j z) ≤ _
      rw [Finset.sum_eq_zero (fun j hj ↦ show KernelCert.cellDensity j z = 0 from
        indicator_of_notMem (fun h ↦ hx ⟨j, hj, h⟩) _)]
      exact indicator_nonneg (fun _ _ ↦ unitQ_nonneg _) _
  have hiu : Integrable ((Iic (9 : ℝ)).indicator unitQ) :=
    KernelCert.unitQ_mass.1.indicator measurableSet_Iic
  have hmono : (∫ z, subRect z) ≤ ∫ z, (Iic (9 : ℝ)).indicator unitQ z :=
    integral_mono hint hiu hle
  have hsub_val : (∫ z, subRect z) = (3886441987 : ℝ) / 4294967296 := by
    change (∫ z, ∑ j ∈ S, KernelCert.cellDensity j z) = _
    rw [integral_finsetSum S (fun j _ ↦ KernelCert.cell_integrable j)]
    simp_rw [KernelCert.cell_integral, KernelCert.fineMass]
    rw [← Finset.sum_div, ← Nat.cast_sum, KernelCert.massRange64_576]
    norm_num
  have hsplit : (∫ z in Iic (9 : ℝ), unitQ z) + (∫ z in Ioi (9 : ℝ), unitQ z) = 1 := by
    have hcomp : (Iic (9 : ℝ))ᶜ = Ioi (9 : ℝ) := Set.compl_Iic
    rw [← hcomp, integral_add_compl measurableSet_Iic KernelCert.unitQ_mass.1, KernelCert.unitQ_mass.2]
  have htail : (∫ z in Ioi (9 : ℝ), unitQ z) = cumulative (-(3 / 4)) 9 := by
    have ht := qDensity_tail (c := 1) (a := 3 / 4) (r := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa only [unitQ, div_one] using ht
  rw [integral_indicator measurableSet_Iic, hsub_val] at hmono
  linarith only [hmono, hsplit, htail]

theorem cumulative_tight_power {x : ℝ} (hx : 9 ≤ x) :
    cumulative (-(3 / 4)) x ≤ (1 / 2) * x ^ (-(3 / 4) : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hanti := negative_power_anti (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
    (by norm_num : (1 : ℝ) ≤ 9) hx
  have h9p : (9 : ℝ) ^ (3 / 4 : ℝ) ≤ 52 / 10 :=
    three_quarters_le (by norm_num) (by norm_num) (by norm_num)
  have hg9 := cumulative_nine_le
  have hg90 : 0 ≤ cumulative (-(3 / 4)) 9 := negative_cumulative_nonneg (by norm_num) (by norm_num) _
  have hprod : (9 : ℝ) ^ (3 / 4 : ℝ) * cumulative (-(3 / 4)) 9 ≤ 1 / 2 := by
    have := mul_le_mul h9p hg9 hg90 (by norm_num)
    linarith only [this]
  have hle : x ^ (3 / 4 : ℝ) * cumulative (-(3 / 4)) x ≤ 1 / 2 := hanti.trans hprod
  have hxp : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ hxp).mpr (by linarith only [hle])

theorem cumulative_64_le : cumulative (-(3 / 4)) 64 ≤ 221 / 10000 := by
  have h := cumulative_tight_power (by norm_num : (9 : ℝ) ≤ 64)
  have h64 : (64 : ℝ) ^ (-(3 / 4) : ℝ) ≤ 442 / 10000 := by
    rw [Real.rpow_neg_eq_inv_rpow]
    exact three_quarters_le (by norm_num) (by norm_num) (by norm_num)
  linarith only [h, h64]

theorem tight_shape_growth {z m : ℝ} (hz : 499 / 1000 ≤ z) (hm : 0 ≤ m) (ht : m ≤ 1 / 10) :
    z / (z - m) ≤ (1 + (6 / 5) * m) ^ 2 := by
  have hr : 0 < z - m := by linarith
  apply (div_le_iff₀ hr).mpr
  have hc : 0 ≤ (12 / 5 * z - 1) + (36 / 25 * z - 12 / 5) * m - (36 / 25) * m ^ 2 := by
    nlinarith only [hz, hm, ht, mul_nonneg (sub_nonneg.mpr hz) hm,
      mul_nonneg hm (sub_nonneg.mpr ht)]
  nlinarith only [mul_nonneg hm hc]

theorem tight_square_shape_growth {z m w : ℝ} (hz : 499 / 1000 ≤ z) (hm : 0 ≤ m)
    (ht : m ≤ 1 / 10) (hw : 0 ≤ w) (hw' : w ≤ 1 / 250) :
    (z ^ 2 / ((z - m) ^ 2 - w ^ 2)) ^ (1 / 4 : ℝ) ≤ (1 + (6 / 5) * m) * (25001 / 25000) := by
  have hr : 0 < z - m := by linarith
  have hw1 : 99 * w ≤ z - m := by linarith
  have hrs : 0 < (z - m) ^ 2 - w ^ 2 := by
    nlinarith [mul_pos (show 0 < z - m - w by linarith) (show 0 < z - m + w by linarith)]
  have hratio : (z - m) ^ 2 / ((z - m) ^ 2 - w ^ 2) ≤ (25001 / 25000 : ℝ) ^ 4 := by
    apply (div_le_iff₀ hrs).mpr
    have := (sq_le_sq₀ (mul_nonneg (by norm_num) hw) hr.le).mpr hw1
    nlinarith only [this, sq_nonneg (z - m)]
  have hg := tight_shape_growth hz hm ht
  have hsq := (sq_le_sq₀ (div_nonneg (by linarith) hr.le) (sq_nonneg (1 + 6 / 5 * m))).mpr hg
  apply quarter_power_le (div_nonneg (sq_nonneg _) hrs.le) (by positivity)
  calc
    _ = (z / (z - m)) ^ 2 * ((z - m) ^ 2 / ((z - m) ^ 2 - w ^ 2)) := by field_simp [hr.ne']
    _ ≤ ((1 + 6 / 5 * m) ^ 2) ^ 2 * ((25001 / 25000 : ℝ) ^ 4) :=
      mul_le_mul hsq hratio (div_nonneg (sq_nonneg _) hrs.le) (sq_nonneg _)
    _ = _ := by ring

theorem tight_positive_exp_growth {c z m w : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 1000)
    (hz : 499 / 1000 ≤ z) (ht : m ≤ 1 / 10) (hw : w ≤ 1 / 250) :
    Real.exp (2 * (3 / 4) * c / (z - m - w - c)) ≤ 1 + 4 * c := by
  have hden : (197 / 500 : ℝ) ≤ z - m - w - c := by linarith
  have hpos : 0 < z - m - w - c := by linarith
  let x := 2 * (3 / 4) * c / (z - m - w - c)
  have hx0 : 0 ≤ x := div_nonneg (by positivity) hpos.le
  have hx1 : x ≤ (39 / 10) * c := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith only [hc, mul_le_mul_of_nonneg_left hden hc]
  have hx2 : x < 1 := by linarith
  apply (Real.exp_bound_div_one_sub_of_interval hx0 hx2).trans
  apply (div_le_iff₀ (sub_pos.mpr hx2)).mpr
  have hcx : c * x ≤ (39 / 10) * (1 / 1000) * c := by
    nlinarith only [mul_le_mul_of_nonneg_left hx1 hc, mul_le_mul_of_nonneg_left hc' hc]
  nlinarith only [hx1, hcx, hc]

theorem tight_near_upper_linear {c z m w : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 1000)
    (hz : 499 / 1000 ≤ z) (hm : 0 ≤ m) (ht : m ≤ 1 / 10) (hw : 0 ≤ w) (hw' : w ≤ 1 / 250) :
    (z ^ 2 / ((z - m) ^ 2 - w ^ 2)) ^ (1 - (3 / 4 : ℝ)) *
      Real.exp (2 * rate (3 / 4) * c / (z - m - w - c)) - 1 ≤
      1 / 25000 + (9 / 2) * c + (121 / 100) * m := by
  have h1 := tight_square_shape_growth hz hm ht hw hw'
  have h2 := tight_positive_exp_growth hc hc' hz ht hw'
  have he : rate (3 / 4) = 3 / 4 := by norm_num [rate]
  rw [he, show 1 - (3 / 4 : ℝ) = 1 / 4 by norm_num]
  have h := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
  nlinarith only [h, hm, mul_le_mul_of_nonneg_left ht hc, hc]

theorem tight_near_lower_linear {c L : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 1000) (hL : 197 / 500 ≤ L) :
    1 - ((1 - c / L) ^ (3 / 4 : ℝ)) ^ 2 ≤ (9 / 2) * c := by
  have hL0 : 0 < L := by linarith
  let t := c / L
  have ht0 : 0 ≤ t := div_nonneg hc hL0.le
  have htq : t ≤ (500 / 197) * c := by
    apply (div_le_iff₀ hL0).mpr
    nlinarith only [hc, mul_le_mul_of_nonneg_left hL hc]
  have ht1 : t ≤ 1 / 2 := by linarith
  have h1mt : 0 ≤ 1 - t := by linarith
  have hlin : 0 ≤ 1 - (3 / 2) * t := by linarith
  have hpoly : (1 - (3 / 2) * t) ^ 2 ≤ (1 - t) ^ 3 := by
    nlinarith only [sq_nonneg t, ht0, ht1]
  have hpow : ((1 - t) ^ (3 / 4 : ℝ)) ^ 2 = (1 - t) ^ (3 / 2 : ℝ) := by
    rw [pos_square_power h1mt]
    norm_num
  have hsq : ((1 - t) ^ (3 / 2 : ℝ)) ^ 2 = (1 - t) ^ 3 := by
    rw [pos_square_power h1mt]
    norm_num
  have hge : 1 - (3 / 2) * t ≤ (1 - t) ^ (3 / 2 : ℝ) := by
    have hnn : 0 ≤ (1 - t) ^ (3 / 2 : ℝ) := Real.rpow_nonneg h1mt _
    nlinarith only [hpoly, hsq, hlin, hnn]
  rw [hpow]
  linarith only [hge, htq, hc]

theorem tight_q_first_moment_far {c x : ℝ} (hc : 0 < c) (hx : 10 * c ≤ x) :
    x * qDensity c (3 / 4) x ≤ (3 / 8) * c ^ (3 / 4 : ℝ) * (x - c) ^ (-(3 / 4) : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hxc : 0 < x - c := by linarith
  have hz9 : 9 ≤ (x - c) / c := (le_div_iff₀ hc).mpr (by linarith)
  rw [qDensity_eq (by linarith : c ≤ x), show x / c - 1 = (x - c) / c by field_simp]
  have h := cumulative_tight_power hz9
  have he : ((x - c) / c) ^ (-(3 / 4) : ℝ) = c ^ (3 / 4 : ℝ) * (x - c) ^ (-(3 / 4) : ℝ) := by
    rw [Real.div_rpow hxc.le hc.le, Real.rpow_neg hc.le, div_inv_eq_mul]
    ring
  rw [he] at h
  field_simp [hx0.ne']
  nlinarith only [h]

theorem tight_q_first_moment_near {c x : ℝ} (hc : 0 < c) (hx : c ≤ x) :
    x * qDensity c (3 / 4) x ≤ 3 / 4 := by
  have hx0 : 0 < x := hc.trans_le hx
  rw [qDensity_eq hx]
  have hg : cumulative (-(3 / 4)) (x / c - 1) ≤ 1 := by
    have ha := negative_cumulative_anti (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
    by_cases h1 : x / c - 1 ≤ 1
    · rw [cumulative_initial _ h1]
    · have := ha (show (1 : ℝ) ≤ x / c - 1 by linarith)
      rwa [cumulative_initial _ le_rfl] at this
  field_simp [hx0.ne']
  rw [show (x - c) / c = x / c - 1 by field_simp [hc.ne']]
  nlinarith only [hg]

theorem tight_q_first_moment {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 1000) :
    (∫ x in Icc (0 : ℝ) (1 / 10), x * qDensity c (3 / 4) x) ≤
      (3 / 2) * (1 / 10 : ℝ) ^ (1 / 4 : ℝ) * c ^ (3 / 4 : ℝ) + (7 / 20) * c := by
  have hi (u v : ℝ) : IntervalIntegrable (fun x ↦ x * qDensity c (3 / 4) x) volume u v :=
    ((qDensity_mass hc (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)).1.intervalIntegrable).continuousOn_mul
      continuousOn_id
  have hzero : (∫ x in (0 : ℝ)..c, x * qDensity c (3 / 4) x) = 0 := by
    calc
      _ = ∫ _ : ℝ in (0 : ℝ)..c, (0 : ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le hc.le (fun x hx ↦ by
          simp [qDensity, hardDensity, not_le_of_gt hx.2])
      _ = _ := by simp
  have hpow (a b : ℝ) (ha : c ≤ a) (hb : a ≤ b) :
      IntervalIntegrable (fun x ↦ (x - c) ^ (-(3 / 4) : ℝ)) volume a b := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := a - c) (b := b - c)
      (r := -(3 / 4 : ℝ)) (by norm_num)
    simpa only [sub_add_cancel] using h.comp_sub_right c
  have hpow_eval (a b : ℝ) (ha : c ≤ a) (hb : a ≤ b) :
      (∫ x in a..b, (x - c) ^ (-(3 / 4) : ℝ)) = 4 * ((b - c) ^ (1 / 4 : ℝ) - (a - c) ^ (1 / 4 : ℝ)) := by
    rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ (-(3 / 4) : ℝ)),
      integral_rpow (Or.inl (by norm_num))]
    norm_num
    ring
  have h1 : (∫ x in c..(2 * c), x * qDensity c (3 / 4) x) ≤ (3 / 4) * c := by
    calc
      _ ≤ ∫ _ in c..(2 * c), (3 / 4 : ℝ) :=
        intervalIntegral.integral_mono_on (by linarith) (hi c (2 * c)) intervalIntegrable_const
          (fun x hx ↦ tight_q_first_moment_near hc hx.1)
      _ = (3 / 4) * c := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have h2 : (∫ x in (2 * c)..(10 * c), x * qDensity c (3 / 4) x) ≤
      3 * c ^ (3 / 4 : ℝ) * ((9 * c) ^ (1 / 4 : ℝ) - c ^ (1 / 4 : ℝ)) := by
    calc
      _ ≤ ∫ x in (2 * c)..(10 * c), (3 / 4) * c ^ (3 / 4 : ℝ) * (x - c) ^ (-(3 / 4) : ℝ) :=
        intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (hi (2 * c) (10 * c))
          ((hpow (2 * c) (10 * c) (by linarith) (by linarith)).const_mul _)
          (fun x hx ↦ q_first_moment_pt hc (by linarith [hx.1]))
      _ = 3 * c ^ (3 / 4 : ℝ) * ((9 * c) ^ (1 / 4 : ℝ) - c ^ (1 / 4 : ℝ)) := by
        rw [intervalIntegral.integral_const_mul, hpow_eval (2 * c) (10 * c) (by linarith) (by linarith),
          show 10 * c - c = 9 * c by ring, show 2 * c - c = c by ring]
        ring
  have h3 : (∫ x in (10 * c)..(1 / 10 : ℝ), x * qDensity c (3 / 4) x) ≤
      (3 / 2) * c ^ (3 / 4 : ℝ) * ((1 / 10 : ℝ) ^ (1 / 4 : ℝ) - (9 * c) ^ (1 / 4 : ℝ)) := by
    calc
      _ ≤ ∫ x in (10 * c)..(1 / 10 : ℝ), (3 / 8) * c ^ (3 / 4 : ℝ) * (x - c) ^ (-(3 / 4) : ℝ) :=
        intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (hi (10 * c) (1 / 10))
          ((hpow (10 * c) (1 / 10) (by linarith) (by linarith)).const_mul _)
          (fun x hx ↦ tight_q_first_moment_far hc hx.1.le)
      _ = (3 / 2) * c ^ (3 / 4 : ℝ) * ((1 / 10 - c) ^ (1 / 4 : ℝ) - (9 * c) ^ (1 / 4 : ℝ)) := by
        rw [intervalIntegral.integral_const_mul, hpow_eval (10 * c) (1 / 10) (by linarith) (by linarith),
          show 10 * c - c = 9 * c by ring]
        ring
      _ ≤ _ := by
        have hm := Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ 1 / 10 - c)
          (by linarith : 1 / 10 - c ≤ 1 / 10) (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have hcp : 0 ≤ (3 / 2 : ℝ) * c ^ (3 / 4 : ℝ) := by positivity
        nlinarith only [mul_le_mul_of_nonneg_left hm hcp]
  have hsplit : (∫ x in Icc (0 : ℝ) (1 / 10), x * qDensity c (3 / 4) x) =
      (∫ x in c..(2 * c), x * qDensity c (3 / 4) x) +
      (∫ x in (2 * c)..(10 * c), x * qDensity c (3 / 4) x) +
      (∫ x in (10 * c)..(1 / 10 : ℝ), x * qDensity c (3 / 4) x) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 10),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 c) (hi c (1 / 10)), hzero, zero_add,
      ← intervalIntegral.integral_add_adjacent_intervals (hi c (2 * c)) (hi (2 * c) (1 / 10)),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (2 * c) (10 * c)) (hi (10 * c) (1 / 10))]
    ring
  have hcc : c ^ (3 / 4 : ℝ) * c ^ (1 / 4 : ℝ) = c := by
    rw [← Real.rpow_add hc]; norm_num
  have h9c : c ^ (3 / 4 : ℝ) * (9 * c) ^ (1 / 4 : ℝ) = (9 : ℝ) ^ (1 / 4 : ℝ) * c := by
    rw [Real.mul_rpow (by norm_num) hc.le, ← mul_assoc, mul_comm (c ^ (3 / 4 : ℝ)), mul_assoc, hcc]
  have h9q : (9 : ℝ) ^ (1 / 4 : ℝ) ≤ 1733 / 1000 :=
    quarter_power_le (by norm_num) (by norm_num) (by norm_num)
  rw [hsplit]
  have hsum := add_le_add (add_le_add h1 h2) h3
  have hsimp : (3 / 4) * c + 3 * c ^ (3 / 4 : ℝ) * ((9 * c) ^ (1 / 4 : ℝ) - c ^ (1 / 4 : ℝ)) +
      (3 / 2) * c ^ (3 / 4 : ℝ) * ((1 / 10 : ℝ) ^ (1 / 4 : ℝ) - (9 * c) ^ (1 / 4 : ℝ)) =
      (3 / 2) * (1 / 10 : ℝ) ^ (1 / 4 : ℝ) * c ^ (3 / 4 : ℝ) +
      ((3 / 2) * (9 : ℝ) ^ (1 / 4 : ℝ) - 9 / 4) * c := by
    calc
      _ = (3 / 2) * (1 / 10 : ℝ) ^ (1 / 4 : ℝ) * c ^ (3 / 4 : ℝ) +
          (3 / 2) * (c ^ (3 / 4 : ℝ) * (9 * c) ^ (1 / 4 : ℝ)) -
          3 * (c ^ (3 / 4 : ℝ) * c ^ (1 / 4 : ℝ)) + (3 / 4) * c := by ring
      _ = _ := by rw [h9c, hcc]; ring
  rw [hsimp] at hsum
  nlinarith only [hsum, mul_le_mul_of_nonneg_right h9q hc.le, hc]

theorem tight_nearCost_bound {c A B : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 1000) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    nearCost c (3 / 4) (1 / 10) A B ≤
      4 * A + B * (6 * (1 / 10 : ℝ) ^ (1 / 4 : ℝ) * c ^ (3 / 4 : ℝ) + (7 / 5) * c) := by
  let μ := absLaw c (3 / 4)
  let ν := μ.prod μ
  let : IsFiniteMeasure μ := absLaw_finite hc (by norm_num) (by norm_num)
  let H := fun p : ℝ × ℝ ↦ max p.1 p.2
  let N := nearBox (1 / 10)
  have hi : Integrable H (ν.restrict N) := by
    apply (integrable_const (1 / 10 : ℝ)).mono' (measurable_fst.max measurable_snd).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := ν) (nearBox_meas (1 / 10))] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hp.1.1.trans (le_max_left p.1 p.2))]
    exact max_le hp.1.2 hp.2.2
  have hv : (∫ p in N, H p ∂ν) ≤ 6 * (1 / 10 : ℝ) ^ (1 / 4 : ℝ) * c ^ (3 / 4 : ℝ) + (7 / 5) * c := by
    have hmc := max_cut_bound hc (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have hfm := tight_q_first_moment hc hc'
    have htot : (∫ p : ℝ × ℝ, (if max p.1 p.2 ≤ 1 / 10 then max p.1 p.2 else 0) ∂ν) ≤
        6 * (1 / 10 : ℝ) ^ (1 / 4 : ℝ) * c ^ (3 / 4 : ℝ) + (7 / 5) * c := by
      linarith only [hmc, hfm]
    apply le_trans _ htot
    rw [← integral_indicator (nearBox_meas (1 / 10))]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [absLaw_product_nonneg hc (by norm_num : 0 < (3 / 4 : ℝ)) (by norm_num)] with p hp
    change N.indicator H p = if max p.1 p.2 ≤ 1 / 10 then max p.1 p.2 else 0
    by_cases h : max p.1 p.2 ≤ 1 / 10
    · rw [Set.indicator_of_mem (show p ∈ N from ⟨⟨hp.1, (le_max_left _ _).trans h⟩,
        ⟨hp.2, (le_max_right _ _).trans h⟩⟩), if_pos h]
    · rw [Set.indicator_of_notMem (show p ∉ N from fun hh ↦ h (max_le hh.1.2 hh.2.2)), if_neg h]
  have hm : ν.real univ = 4 := by
    change ((μ.prod μ) univ).toReal = _
    rw [← Set.univ_prod_univ, Measure.prod_prod]
    change ((absLaw c (3 / 4)) univ * (absLaw c (3 / 4)) univ).toReal = _
    rw [absLaw_univ hc (by norm_num) (by norm_num)]
    norm_num
  have hm' := measureReal_mono (μ := ν) (subset_univ N)
  change (∫ p in N, A + B * H p ∂ν) ≤ _
  rw [integral_add (integrable_const _) (hi.const_mul B), integral_const_mul, setIntegral_const, smul_eq_mul]
  exact add_le_add (by rw [← hm]; exact mul_le_mul_of_nonneg_right hm' hA) (mul_le_mul_of_nonneg_left hv hB)

theorem tight_far_q_bound {c x w : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 1000) (hw : w ≤ 1 / 250)
    (hx : 1 / 10 - 2 * w ≤ x) : qDensity c (3 / 4) x ≤ 25 * c ^ (3 / 4 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h10 : 10 * c ≤ x := by linarith
  have hxc : (91 / 1000 : ℝ) ≤ x - c := by linarith
  have hp := tight_q_first_moment_far hc h10
  have hpow : (x - c) ^ (-(3 / 4) : ℝ) ≤ 605 / 100 := by
    apply (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 91 / 1000) hxc
      (by norm_num : -(3 / 4 : ℝ) ≤ 0)).trans
    rw [Real.rpow_neg_eq_inv_rpow]
    norm_num
    exact three_quarters_le (by norm_num) (by norm_num) (by norm_num)
  have hcv : 0 ≤ c ^ (3 / 4 : ℝ) := Real.rpow_nonneg hc.le _
  have hb := hp.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8) hcv))
  apply le_of_mul_le_mul_left (a := x) _ hx0
  nlinarith only [hb, mul_le_mul_of_nonneg_right (show (23 / 250 : ℝ) ≤ x by linarith) hcv, hcv]

theorem tight_far_cumulative_bound {c w : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 1000) (hw : w ≤ 1 / 250) :
    cumulative (-(3 / 4)) ((1 / 10 - 2 * w) / c) ^ 2 ≤ 9 * (c ^ (3 / 4 : ℝ)) ^ 2 := by
  let d := 1 / 10 - 2 * w
  have hd : (23 / 250 : ℝ) ≤ d := by dsimp [d]; linarith
  have hdpos : 0 < d := by linarith
  have h9 : 9 ≤ d / c := (le_div_iff₀ hc).mpr (by linarith)
  have h := cumulative_tight_power h9
  rw [Real.div_rpow hdpos.le hc.le, Real.rpow_neg hc.le, div_inv_eq_mul] at h
  have hdinv : d ^ (-(3 / 4) : ℝ) ≤ 6 := by
    apply (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 23 / 250) hd
      (by norm_num : -(3 / 4 : ℝ) ≤ 0)).trans
    rw [Real.rpow_neg_eq_inv_rpow]
    norm_num
    exact three_quarters_le (by norm_num) (by norm_num) (by norm_num)
  have hcv : 0 ≤ c ^ (3 / 4 : ℝ) := Real.rpow_nonneg hc.le _
  have hu : cumulative (-(3 / 4)) (d / c) ≤ 3 * c ^ (3 / 4 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hdinv hcv
    nlinarith only [h, hmul]
  have hsq := (sq_le_sq₀ (negative_cumulative_nonneg (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num) _)
    (by positivity)).mpr hu
  change cumulative (-(3 / 4)) (d / c) ^ 2 ≤ _
  nlinarith only [hsq, sq_nonneg (c ^ (3 / 4 : ℝ))]

theorem tight_remainder_budget {c z w : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 1000) (hz : 0 < z)
    (hz' : z ≤ 1 / 2) (hw : 0 ≤ w) (hw' : w ≤ 1 / 250) :
    remainder (3 / 4) c z w (1 / 10) (1 / 25000 + (9 / 2) * c) (121 / 100) (25 * c ^ (3 / 4 : ℝ)) ≤
      coreConstant (3 / 4) c z * tightLocalError c := by
  let K := coreConstant (3 / 4) c z
  let v := c ^ (3 / 4 : ℝ)
  let A := 1 / 25000 + (9 / 2) * c
  have hK : 0 ≤ K := (coreConstant_pos (by norm_num) hc hz).le
  have hv : 0 ≤ v := Real.rpow_nonneg hc.le _
  have h1 := tight_nearCost_bound hc hc' (show 0 ≤ A by dsimp [A]; positivity) (by norm_num : (0 : ℝ) ≤ 121 / 100)
  have h2 := tight_far_cumulative_bound hc hc' hw'
  have h3 := far_bracket_bound hc hc' hz hz' hw (hw'.trans (by norm_num))
  have h10 : (1 / 10 : ℝ) ^ (1 / 4 : ℝ) ≤ 5624 / 10000 :=
    quarter_power_le (by norm_num) (by norm_num) (by norm_num)
  have hscal : 4 * A + (121 / 100) * (6 * (1 / 10 : ℝ) ^ (1 / 4 : ℝ) * v + (7 / 5) * c) + 34 * v ^ 2 ≤
      tightLocalError c := by
    dsimp only [A, tightLocalError, v]
    nlinarith only [mul_le_mul_of_nonneg_right h10 hv, hc, hv]
  calc
    _ ≤ K * (4 * A + (121 / 100) * (6 * (1 / 10 : ℝ) ^ (1 / 4 : ℝ) * v + (7 / 5) * c)) +
        K * (9 * v ^ 2) + (25 * v) ^ 2 * (K / 25) := by
      unfold remainder
      apply add_le_add
      · exact add_le_add (mul_le_mul_of_nonneg_left h1 hK) (mul_le_mul_of_nonneg_left h2 hK)
      · exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = K * (4 * A + (121 / 100) * (6 * (1 / 10 : ℝ) ^ (1 / 4 : ℝ) * v + (7 / 5) * c) + 34 * v ^ 2) := by
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hscal hK

theorem tight_colored_le {R c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 1000) (hR : 499 / 500 ≤ R) (hR' : R ≤ 1)
    {f : ℝ → ℝ} (hf : intervalTest f (R / 2 - widthG R) (R / 2 + widthG R)) :
    Fit.coloredTerm R c f ≤ coreConstant (3 / 4) c (R / 2) *
      (fullSq (spectralValue c f) + tightLocalError c * fullSq f) := by
  let z := R / 2
  let w := widthG R
  obtain ⟨hz0, hz1, hw0, hw1, _⟩ := widthG_range hR hR'
  have hz : 0 < z := by dsimp only [z]; linarith
  have hL : 197 / 500 ≤ z - 1 / 10 - w := by dsimp only [z, w]; linarith
  have hE (m : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1 / 10) :
      coreError (3 / 4) c z w (1 / 10) m ≤ 1 / 25000 + (9 / 2) * c + (121 / 100) * m := by
    apply max_le
    · exact (tight_near_lower_linear hc.le hc' hL).trans (by linarith only [hm])
    · exact tight_near_upper_linear hc.le hc' hz0 hm hm' hw0 hw1
  have h := energy_localized (c := c) (T := 1 / 10) hc hz hw0 (by linarith) (by linarith)
    (show 0 ≤ 25 * c ^ (3 / 4 : ℝ) by positivity) (fun x hx ↦ tight_far_q_bound hc hc' hw1 hx.le) hf
    (show (0 : ℝ) ≤ 1 / 25000 + (9 / 2) * c by positivity) (by norm_num) hE
  have ht := tight_remainder_budget hc hc' hz hz1 hw0 hw1
  have he := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (fullSq_nonneg f)))
  rw [show 2 * z = R by dsimp [z]; ring] at he
  change Fit.coloredTerm R c f ≤ _
  apply he.trans_eq
  ring

theorem tight_squareMass_budget {R c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 1000) (hr : 499 / 500 ≤ R) (hR : R ≤ 1)
    {f : ℝ → ℝ} (hf : intervalTest f (R / 2 - widthG R) (R / 2 + widthG R)) :
    squareMass c R (3 / 4) f ≤ ENNReal.ofReal (coreConstant (3 / 4) c (R / 2) *
      (fullSq (spectralValue c f) + tightLocalError c * fullSq f)) := by
  have hrs := widthG_range hr hR
  have hzero := hf.off (x := 0) (fun hh ↦ by linarith [hh.1, hrs.1, hrs.2.2.2.1])
  rw [squareMass_four_colors hc (by norm_num) (by norm_num) R hf.field hf.lp hzero]
  exact ENNReal.ofReal_le_ofReal (tight_colored_le hc hc' hr hR hf)

def tightFloorEstimate : Prop :=
  ∀ (m : ℕ) (R s : ℝ) (F : ℝ → ℝ), 499 / 500 ≤ R → R ≤ 1 → 0 < s → s ≤ 5 →
    intervalTest (Fit.physical F) (R / 2 - widthG R) (R / 2 + widthG R) →
      reflects m R (Fit.physical F) →
        floorTotal (Fit.eps * s) R (Fit.physical F) ≤ ENNReal.ofReal (tightWeightBound s F)

theorem tight_stratum_reduce {m : ℕ} {s R : ℝ} (hs : 0 < s) (hr : 499 / 500 ≤ R) (hR : R ≤ 1)
    {F : ℝ → ℝ} (hf : intervalTest (Fit.physical F) (R / 2 - widthG R) (R / 2 + widthG R))
    (href : reflects m R (Fit.physical F))
    (hgeo : eventSum m (Fit.eps * s) R (R / 2 - Fit.width R) (R / 2 + Fit.width R) (4 / 3) ≤
      ENNReal.ofReal (Fit.eventBound (Fit.eps * s) R))
    (henergy : squareMass (Fit.eps * s) R (3 / 4) (Fit.physical F) ≤
      ENNReal.ofReal (coreConstant (3 / 4) (Fit.eps * s) (R / 2) *
        (fullSq (spectralValue (Fit.eps * s) (Fit.physical F)) +
          tightLocalError (Fit.eps * s) * fullSq (Fit.physical F)))) :
    floorTotal (Fit.eps * s) R (Fit.physical F) ≤ ENNReal.ofReal (tightWeightBound s F) := by
  have hw := (widthG_range hr hR).2.2.2.2
  have hsupp : Function.support (Fit.physical F) ⊆ Icc (R / 2 - Fit.width R) (R / 2 + Fit.width R) :=
    hf.support.trans (Icc_subset_Icc (by linarith) (by linarith))
  have h := floorTotal_cauchy m (c := Fit.eps * s) (s := 4 / 3) (a := 3 / 4) (by norm_num) (by norm_num)
    (by norm_num) hf.field.1 href hsupp
  apply h.trans
  have leRoot {x y : ℝ≥0∞} (hxy : x ≤ y) : root x ≤ root y :=
    ENNReal.rpow_le_rpow hxy (by norm_num)
  apply (mul_le_mul' (leRoot hgeo) (leRoot henergy)).trans
  rw [tight_spectrum_physical hs]
  have pr : 0 < R := by linarith
  have pc := mul_pos Fit.eps_pos hs
  rw [Fit.root_ofReal (Fit.eventBound_nonneg pc pr),
    Fit.root_ofReal (mul_nonneg (coreConstant_pos (by norm_num) pc (half_pos pr)).le
      (mul_nonneg (pow_nonneg Fit.eps_pos.le _) (sq_nonneg _))),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (Fit.scale_constants hr hR hs (tightSpectralSize_nonneg _ _))

theorem tight_floor_from_event (h : Fit.eventEstimate) : tightFloorEstimate := by
  intro m R s F hr hR hs hs' hf href
  have hc := mul_pos Fit.eps_pos hs
  have hc' : Fit.eps * s ≤ 1 / 1000 := by
    have he := mul_le_mul_of_nonneg_left hs' Fit.eps_pos.le
    norm_num [Fit.eps] at he ⊢
    linarith
  exact tight_stratum_reduce hs hr hR hf href (h m _ _ hc hc' hr hR) (tight_squareMass_budget hc hc' hr hR hf)

end FiniteWideG
end AquilaSpline

end
end
