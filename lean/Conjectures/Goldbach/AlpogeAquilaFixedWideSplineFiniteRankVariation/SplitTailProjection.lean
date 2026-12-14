import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.TightLocalError
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.RoughProjection

section

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace AquilaSpline
namespace FiniteWideG

theorem mass_1472_4096 : (∑ j ∈ Finset.Ico 1472 4096, KernelCert.grains j) = 96325808 :=
  KernelCert.massJoin (by decide) (by decide)
    (KernelCert.massJoin (by decide) (by decide)
      KernelCert.massRange1472_1600 KernelCert.massRange1600_2112)
    KernelCert.massRange2112_4096

theorem tick_4096_val : KernelCert.tick 4096 = 80961746 := by decide

theorem cumulative_64_lower : (80961746 : ℝ) / 4294967296 ≤ cumulative (-(3 / 4)) 64 := by
  have hc := KernelCert.certifiedG_le 4096 (le_refl _)
  unfold KernelCert.certifiedG negativeSample gridPt at hc
  rw [tick_4096_val] at hc
  norm_num at hc ⊢
  exact hc

theorem gap_mass_le : 1 - KernelCert.retained - cumulative (-(3 / 4)) 64 ≤ 8 / 1000 := by
  have hr : KernelCert.retained = (4179716478 : ℝ) / 4294967296 := by
    unfold KernelCert.retained KernelCert.fineMass
    rw [← Finset.sum_div, ← Nat.cast_sum, KernelCert.retained_ticks]
    norm_num
  have h64 := cumulative_64_lower
  linarith only [hr, h64]

theorem rectDensity_eq_zero_of_gt {z : ℝ} (hz : 64 < z) : KernelCert.rectDensity z = 0 := by
  unfold KernelCert.rectDensity
  apply Finset.sum_eq_zero
  intro j hj
  have hj1 : j < 4096 := (Finset.mem_Ico.mp hj).2
  have hhi : KernelCert.fineHi j ≤ 64 := by
    unfold KernelCert.fineHi gridPt
    have : (j : ℝ) + 1 ≤ 4096 := by exact_mod_cast hj1
    push_cast
    linarith
  have hnot : z ∉ KernelCert.cell j := fun h ↦ by linarith [h.2, hhi]
  exact Set.indicator_of_notMem hnot _

theorem inner_translateL_zero {F : ℝ → ℝ} (hf : MemLp F 2) {a b u v : ℝ}
    (hsupp : Function.support F ⊆ Icc a b) (hgap : b - a < v - u) :
    ⟪translateL u (hf.toLp F), translateL v (hf.toLp F)⟫ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [translateL_ae hf u, translateL_ae hf v] with x hu hv
  rw [hu, hv]
  by_cases hx : F (x + u) = 0
  · simp [hx]
  · have h1 : x + u ∈ Icc a b := hsupp hx
    have h2 : x + v ∉ Icc a b := fun hm ↦ by linarith [h1.1, h1.2, hm.1, hm.2, hgap]
    have hv0 : F (x + v) = 0 := by
      by_contra hn
      exact h2 (hsupp hn)
    simp [hv0]

theorem chordPath_mid_norm (j : ℕ) (s : ℝ) (f : RealL2) :
    ‖KernelCert.chordPath j s f (KernelCert.mid j)‖ ≤ ‖f‖ := by
  let a := KernelCert.coarseLo j
  let b := KernelCert.coarseHi j
  let m := KernelCert.mid j
  have hlt : a < b := KernelCert.coarse_strict j
  obtain ⟨hl, hh⟩ := KernelCert.fine_in_coarse j
  have hm1 : a ≤ m := by
    have := KernelCert.fine_strict j
    dsimp [a, m, KernelCert.mid]
    linarith
  have hm2 : m ≤ b := by
    have := KernelCert.fine_strict j
    dsimp [b, m, KernelCert.mid]
    linarith
  have hd : 0 < b - a := sub_pos.mpr hlt
  have hu : 0 ≤ (b - m) / (b - a) := div_nonneg (sub_nonneg.mpr hm2) hd.le
  have hv : 0 ≤ (m - a) / (b - a) := div_nonneg (sub_nonneg.mpr hm1) hd.le
  have h1 : (b - m) / (b - a) + (m - a) / (b - a) = 1 := by field_simp [hd.ne']; ring
  unfold KernelCert.chordPath chord KernelCert.path
  change ‖((b - m) / (b - a)) • translateL (s * a) f + ((m - a) / (b - a)) • translateL (s * b) f‖ ≤ ‖f‖
  calc
    _ ≤ ‖((b - m) / (b - a)) • translateL (s * a) f‖ + ‖((m - a) / (b - a)) • translateL (s * b) f‖ :=
      norm_add_le _ _
    _ = ((b - m) / (b - a)) * ‖f‖ + ((m - a) / (b - a)) * ‖f‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv,
        translateL_norm, translateL_norm]
    _ = ‖f‖ := by rw [← add_mul, h1, one_mul]

theorem chordPath_mid_inner_zero {F : ℝ → ℝ} (hf : MemLp F 2) {a b s z : ℝ}
    (hsupp : Function.support F ⊆ Icc a b) (hw : b - a ≤ 40)
    (hs : 1 ≤ s) (hz : 64 < z) {j : ℕ} (hj : j < 1472) :
    ⟪KernelCert.chordPath j s (hf.toLp F) (KernelCert.mid j), translateL (s * z) (hf.toLp F)⟫ = 0 := by
  have hhi : KernelCert.coarseHi j ≤ 23 := by
    unfold KernelCert.coarseHi gridPt
    have hq : j / 4 + 1 ≤ 368 := by omega
    have hqr : ((j / 4 + 1 : ℕ) : ℝ) ≤ 368 := by exact_mod_cast hq
    linarith
  have hlo : KernelCert.coarseLo j ≤ 23 := (KernelCert.coarse_strict j).le.trans hhi
  have hgap1 : b - a < s * z - s * KernelCert.coarseLo j := by nlinarith only [hw, hs, hz, hlo]
  have hgap2 : b - a < s * z - s * KernelCert.coarseHi j := by nlinarith only [hw, hs, hz, hhi]
  unfold KernelCert.chordPath chord KernelCert.path
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_translateL_zero hf hsupp hgap1, inner_translateL_zero hf hsupp hgap2]
  ring

theorem norm_sub_sq_eq (u v : RealL2) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫ + ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v u]
  ring

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 20000 in
theorem split_projection_bound {F : ℝ → ℝ} (hf : MemLp F 2) {a b s E : ℝ}
    (hsupp : Function.support F ⊆ Icc a b) (hw : b - a ≤ 40)
    (hs : 1 ≤ s) (hE : 0 ≤ E)
    (h : ∀ j ∈ KernelCert.fineSet, ∀ z ∈ KernelCert.cell j,
      ‖KernelCert.path s (hf.toLp F) z - KernelCert.chordPath j s (hf.toLp F) z‖ ≤ E) :
    ‖spectralMap s (hf.toLp F)‖ ≤
      Real.sqrt (‖KernelCert.projected s (hf.toLp F)‖ ^ 2 + (15 / 10000) * ‖(hf.toLp F : RealL2)‖ ^ 2) +
        (8 / 1000) * ‖(hf.toLp F : RealL2)‖ + E := by
  let f := hf.toLp F
  let v := ∑ j ∈ KernelCert.fineSet, KernelCert.fineMass j • KernelCert.chordPath j s f (KernelCert.mid j)
  let gap := ∫ z in Iic (64 : ℝ), (unitQ z - KernelCert.rectDensity z) • translateL (s * z) f
  let tail := ∫ z in Ioi (64 : ℝ), unitQ z • translateL (s * z) f
  have hwu : Integrable (fun z ↦ unitQ z • translateL (s * z) f) :=
    KernelCert.weighted_integrable KernelCert.unitQ_mass.1 s f
  have hwr : Integrable (fun z ↦ KernelCert.rectDensity z • translateL (s * z) f) :=
    KernelCert.weighted_integrable KernelCert.rect_integrable s f
  have hwdiff : Integrable (fun z ↦ (unitQ z - KernelCert.rectDensity z) • translateL (s * z) f) := by
    have hsub := hwu.sub hwr
    have hfun : ((fun z ↦ unitQ z • translateL (s * z) f) -
        fun z ↦ KernelCert.rectDensity z • translateL (s * z) f) =
        fun z ↦ (unitQ z - KernelCert.rectDensity z) • translateL (s * z) f := by
      funext z
      simp only [Pi.sub_apply, sub_smul]
    exact hfun ▸ hsub
  have htail_int : IntegrableOn (fun z ↦ unitQ z • translateL (s * z) f) (Ioi (64 : ℝ)) :=
    hwu.integrableOn
  have htail_eq :
      (∫ z in Ioi (64 : ℝ), (unitQ z - KernelCert.rectDensity z) • translateL (s * z) f) = tail := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    simp only [rectDensity_eq_zero_of_gt hz, sub_zero]
  have hres_split : kernelAverage s f - KernelCert.rectAverage s f = gap + tail := by
    rw [KernelCert.kernelAverage_density, KernelCert.rectAverage_integral, ← integral_sub hwu hwr]
    have hsub : (fun z ↦ unitQ z • translateL (s * z) f - KernelCert.rectDensity z • translateL (s * z) f) =
        fun z ↦ (unitQ z - KernelCert.rectDensity z) • translateL (s * z) f := by
      funext z; rw [sub_smul]
    rw [hsub, ← integral_add_compl measurableSet_Iic hwdiff, Set.compl_Iic, htail_eq]
  have htail_q : (∫ z in Ioi (64 : ℝ), unitQ z) = cumulative (-(3 / 4)) 64 := by
    have ht := qDensity_tail (c := 1) (a := 3 / 4) (r := 64)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa only [unitQ, div_one] using ht
  have hgap_norm : ‖gap‖ ≤ (8 / 1000) * ‖f‖ := by
    have h1 : ‖gap‖ ≤ ∫ z in Iic (64 : ℝ), ‖(unitQ z - KernelCert.rectDensity z) • translateL (s * z) f‖ :=
      norm_integral_le_integral_norm _
    have h2 : (∫ z in Iic (64 : ℝ), ‖(unitQ z - KernelCert.rectDensity z) • translateL (s * z) f‖) =
        (∫ z in Iic (64 : ℝ), (unitQ z - KernelCert.rectDensity z)) * ‖f‖ := by
      simp_rw [norm_smul, translateL_norm, Real.norm_of_nonneg (sub_nonneg.mpr (KernelCert.rectDensity_le _))]
      exact integral_mul_const _ _
    have hrect_iic : (∫ z in Iic (64 : ℝ), KernelCert.rectDensity z) = KernelCert.retained := by
      have h0 : (∫ z in Ioi (64 : ℝ), KernelCert.rectDensity z) = 0 := by
        rw [setIntegral_congr_fun measurableSet_Ioi (fun z hz ↦ rectDensity_eq_zero_of_gt hz)]
        simp
      have hs := integral_add_compl (s := Iic (64 : ℝ)) measurableSet_Iic KernelCert.rect_integrable
      rw [Set.compl_Iic, h0, add_zero, KernelCert.rect_integral] at hs
      exact hs
    have hunit_iic : (∫ z in Iic (64 : ℝ), unitQ z) = 1 - cumulative (-(3 / 4)) 64 := by
      have hs := integral_add_compl (s := Iic (64 : ℝ)) measurableSet_Iic KernelCert.unitQ_mass.1
      rw [Set.compl_Iic, htail_q, KernelCert.unitQ_mass.2] at hs
      linarith
    have hdiff_iic : (∫ z in Iic (64 : ℝ), (unitQ z - KernelCert.rectDensity z)) =
        1 - KernelCert.retained - cumulative (-(3 / 4)) 64 := by
      rw [integral_sub KernelCert.unitQ_mass.1.integrableOn KernelCert.rect_integrable.integrableOn,
        hunit_iic, hrect_iic]
      ring
    rw [h2, hdiff_iic] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right gap_mass_le (norm_nonneg f))
  have htail_norm : ‖tail‖ ≤ (221 / 10000) * ‖f‖ := by
    have h1 : ‖tail‖ ≤ ∫ z in Ioi (64 : ℝ), ‖unitQ z • translateL (s * z) f‖ :=
      norm_integral_le_integral_norm _
    have h2 : (∫ z in Ioi (64 : ℝ), ‖unitQ z • translateL (s * z) f‖) =
        cumulative (-(3 / 4)) 64 * ‖f‖ := by
      simp_rw [norm_smul, translateL_norm, Real.norm_of_nonneg (unitQ_nonneg _)]
      rw [integral_mul_const, htail_q]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right cumulative_64_le (norm_nonneg f))
  have hinner_f : ⟪f, tail⟫ = 0 := by
    dsimp only [tail]
    rw [← integral_inner htail_int]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro z hz
    have hgap : b - a < s * z - 0 := by
      have hz' : 64 < z := hz
      nlinarith only [hw, hz', mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ z by linarith)]
    have horth := inner_translateL_zero hf hsupp hgap
    rw [translateL_zero] at horth
    dsimp only [f]
    simp only [real_inner_smul_right, horth, mul_zero]
  have hinner_early : ∀ j ∈ Finset.Ico 64 1472, ⟪KernelCert.chordPath j s f (KernelCert.mid j), tail⟫ = 0 := by
    intro j hj
    have hj1 : j < 1472 := (Finset.mem_Ico.mp hj).2
    dsimp only [tail]
    rw [← integral_inner htail_int]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro z hz
    dsimp only [f]
    simp only [real_inner_smul_right, chordPath_mid_inner_zero hf hsupp hw hs hz hj1, mul_zero]
  have hinner_proj : |⟪KernelCert.projected s f, tail⟫| ≤
      ((96325808 : ℝ) / 4294967296) * ‖f‖ * ‖tail‖ := by
    have hsplit_set : KernelCert.fineSet = Finset.Ico 64 1472 ∪ Finset.Ico 1472 4096 := by
      unfold KernelCert.fineSet
      exact (Finset.Ico_union_Ico_eq_Ico (by decide) (by decide)).symm
    have hdisj : Disjoint (Finset.Ico 64 1472) (Finset.Ico 1472 4096) :=
      Finset.Ico_disjoint_Ico_consecutive 64 1472 4096
    have hexp : ⟪KernelCert.projected s f, tail⟫ =
        -(∑ j ∈ Finset.Ico 1472 4096,
          KernelCert.fineMass j * ⟪KernelCert.chordPath j s f (KernelCert.mid j), tail⟫) := by
      unfold KernelCert.projected
      rw [inner_sub_left, hinner_f, zero_sub, sum_inner]
      simp_rw [real_inner_smul_left]
      rw [hsplit_set, Finset.sum_union hdisj]
      have h0 : (∑ j ∈ Finset.Ico 64 1472,
          KernelCert.fineMass j * ⟪KernelCert.chordPath j s f (KernelCert.mid j), tail⟫) = 0 :=
        Finset.sum_eq_zero (fun j hj ↦ by rw [hinner_early j hj, mul_zero])
      rw [h0, zero_add]
    rw [hexp, abs_neg]
    calc
      _ ≤ ∑ j ∈ Finset.Ico 1472 4096,
            |KernelCert.fineMass j * ⟪KernelCert.chordPath j s f (KernelCert.mid j), tail⟫| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico 1472 4096, KernelCert.fineMass j * (‖f‖ * ‖tail‖) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (KernelCert.fineMass_nonneg j)]
        apply mul_le_mul_of_nonneg_left _ (KernelCert.fineMass_nonneg j)
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (chordPath_mid_norm j s f) (norm_nonneg tail))
      _ = (∑ j ∈ Finset.Ico 1472 4096, KernelCert.fineMass j) * (‖f‖ * ‖tail‖) :=
        (Finset.sum_mul _ _ _).symm
      _ = ((96325808 : ℝ) / 4294967296) * ‖f‖ * ‖tail‖ := by
        unfold KernelCert.fineMass
        rw [← Finset.sum_div, ← Nat.cast_sum, mass_1472_4096]
        push_cast
        ring
  have hmain_sq : ‖KernelCert.projected s f - tail‖ ^ 2 ≤
      ‖KernelCert.projected s f‖ ^ 2 + (15 / 10000) * ‖f‖ ^ 2 := by
    rw [norm_sub_sq_eq]
    have hneg : -⟪KernelCert.projected s f, tail⟫ ≤ ((96325808 : ℝ) / 4294967296) * ‖f‖ * ‖tail‖ :=
      (neg_le_abs _).trans hinner_proj
    have hcross : -2 * ⟪KernelCert.projected s f, tail⟫ ≤
        2 * ((96325808 : ℝ) / 4294967296) * (221 / 10000) * ‖f‖ ^ 2 := by
      have h1 : 2 * (-⟪KernelCert.projected s f, tail⟫) ≤
          2 * (((96325808 : ℝ) / 4294967296) * ‖f‖ * ((221 / 10000) * ‖f‖)) := by
        nlinarith only [hneg, htail_norm, norm_nonneg f]
      linarith only [h1]
    have htsq : ‖tail‖ ^ 2 ≤ ((221 / 10000) * ‖f‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htail_norm
    nlinarith only [hcross, htsq, sq_nonneg ‖f‖]
  have hmain : ‖KernelCert.projected s f - tail‖ ≤
      Real.sqrt (‖KernelCert.projected s f‖ ^ 2 + (15 / 10000) * ‖f‖ ^ 2) :=
    Real.le_sqrt_of_sq_le hmain_sq
  have hb : ‖KernelCert.rectAverage s f - v‖ ≤ KernelCert.retained * E := by
    unfold KernelCert.rectAverage v KernelCert.retained
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum (fun j hj ↦ KernelCert.cell_projection j s f (h j hj)))
  have hretE : KernelCert.retained * E ≤ E := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right KernelCert.retained_le hE
  have heq : spectralMap s f =
      (KernelCert.projected s f - tail) - gap - (KernelCert.rectAverage s f - v) := by
    have h1 : spectralMap s f = KernelCert.projected s f - (kernelAverage s f - KernelCert.rectAverage s f) -
        (KernelCert.rectAverage s f - v) := by
      change f - kernelAverage s f = f - v - (kernelAverage s f - KernelCert.rectAverage s f) -
        (KernelCert.rectAverage s f - v)
      abel
    rw [h1, hres_split]
    abel
  rw [heq]
  have h2 := norm_sub_le (KernelCert.projected s f - tail) gap
  have h3 := norm_sub_le (KernelCert.projected s f - tail - gap) (KernelCert.rectAverage s f - v)
  linarith only [h2, h3, hmain, hgap_norm, hb, hretE]

set_option maxHeartbeats 1200000 in
theorem split_smooth_projection {F : ℝ → ℝ} (hf : MemLp F 2) {a b s : ℝ}
    (hsupp : Function.support F ⊆ Icc a b) (hw : b - a ≤ 40) (hs : 1 ≤ s)
    {f' f'' : RealL2} (h1 : orbitSlope (hf.toLp F) f') (h2 : orbitSlope f' f'') :
    ‖spectralMap s (hf.toLp F)‖ ≤
      Real.sqrt (‖KernelCert.projected s (hf.toLp F)‖ ^ 2 + (15 / 10000) * ‖(hf.toLp F : RealL2)‖ ^ 2) +
        (8 / 1000) * ‖(hf.toLp F : RealL2)‖ + s ^ 2 / (8 * 16 ^ 2) * ‖f''‖ := by
  have hs0 : 0 < s := by linarith
  apply split_projection_bound hf hsupp hw hs (by positivity)
  intro j _ z hz
  obtain ⟨hl, hh⟩ := KernelCert.fine_in_coarse j
  have hz' : z ∈ Icc (KernelCert.coarseLo j) (KernelCert.coarseHi j) := ⟨hl.trans hz.1.le, hz.2.trans hh⟩
  have hC := chord_error (orbit_square_error h1 h2)
    (mul_lt_mul_of_pos_left (KernelCert.coarse_strict j) hs0)
    (show s * z ∈ Icc (s * KernelCert.coarseLo j) (s * KernelCert.coarseHi j) from
      ⟨mul_le_mul_of_nonneg_left hz'.1 hs0.le, mul_le_mul_of_nonneg_left hz'.2 hs0.le⟩)
  rw [KernelCert.chord_scale hs0.ne'] at hC
  apply hC.trans
  have hv := sq_nonneg (2 * z - KernelCert.coarseHi j - KernelCert.coarseLo j)
  have hcw := KernelCert.coarse_width j
  have hm : (z - KernelCert.coarseLo j) * (KernelCert.coarseHi j - z) ≤ 1 / (4 * 16 ^ 2 : ℝ) := by
    rw [show KernelCert.coarseHi j = KernelCert.coarseLo j + 1 / 16 by linarith] at hv ⊢
    nlinarith only [hv]
  calc
    _ = (s ^ 2 * ‖f''‖ / 2) * ((z - KernelCert.coarseLo j) * (KernelCert.coarseHi j - z)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)

theorem rough_projection_general {f : RealL2} {s V : ℝ} (hs : 0 < s) (hV : 0 ≤ V)
    (hex : ∀ x y, ‖translateL x f - translateL y f‖ ≤ V * Real.sqrt |x - y|) :
    ‖spectralMap s f‖ ≤
      ‖KernelCert.projected s f‖ + (1 - KernelCert.retained) * ‖f‖ + V * Real.sqrt (s / 32) := by
  apply KernelCert.projection_bound s f (by positivity)
  intro j _ z hz
  obtain ⟨hl, hh⟩ := KernelCert.fine_in_coarse j
  have hz' : z ∈ Icc (KernelCert.coarseLo j) (KernelCert.coarseHi j) := ⟨hl.trans hz.1.le, hz.2.trans hh⟩
  have h0 : 0 ≤ s * z - s * KernelCert.coarseLo j :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left hz'.1 hs.le)
  have h1 : s * z - s * KernelCert.coarseHi j ≤ 0 :=
    sub_nonpos.mpr (mul_le_mul_of_nonneg_left hz'.2 hs.le)
  have hL := hex (s * z) (s * KernelCert.coarseLo j)
  have hR := hex (s * z) (s * KernelCert.coarseHi j)
  rw [abs_of_nonneg h0] at hL
  rw [abs_of_nonpos h1, neg_sub] at hR
  have hc := KernelCert.chord_holder (fun t ↦ translateL t f)
    (mul_lt_mul_of_pos_left (KernelCert.coarse_strict j) hs)
    ⟨sub_nonneg.mp h0, sub_nonpos.mp h1⟩ hV hL hR
  rw [KernelCert.chord_scale hs.ne', ← mul_sub, KernelCert.coarse_width] at hc
  exact hc.trans_eq (by congr 2; ring)

set_option maxHeartbeats 1200000 in
theorem split_rough_projection {F : ℝ → ℝ} (hf : MemLp F 2) {a b s V : ℝ}
    (hsupp : Function.support F ⊆ Icc a b) (hw : b - a ≤ 40) (hs : 1 ≤ s) (hV : 0 ≤ V)
    (hex : ∀ x y, ‖translateL x (hf.toLp F) - translateL y (hf.toLp F)‖ ≤ V * Real.sqrt |x - y|) :
    ‖spectralMap s (hf.toLp F)‖ ≤
      Real.sqrt (‖KernelCert.projected s (hf.toLp F)‖ ^ 2 + (15 / 10000) * ‖(hf.toLp F : RealL2)‖ ^ 2) +
        (8 / 1000) * ‖(hf.toLp F : RealL2)‖ + V * Real.sqrt (s / 32) := by
  have hs0 : 0 < s := by linarith
  apply split_projection_bound hf hsupp hw hs (by positivity)
  intro j _ z hz
  obtain ⟨hl, hh⟩ := KernelCert.fine_in_coarse j
  have hz' : z ∈ Icc (KernelCert.coarseLo j) (KernelCert.coarseHi j) := ⟨hl.trans hz.1.le, hz.2.trans hh⟩
  have h0 : 0 ≤ s * z - s * KernelCert.coarseLo j :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left hz'.1 hs0.le)
  have h1 : s * z - s * KernelCert.coarseHi j ≤ 0 :=
    sub_nonpos.mpr (mul_le_mul_of_nonneg_left hz'.2 hs0.le)
  have hL := hex (s * z) (s * KernelCert.coarseLo j)
  have hR := hex (s * z) (s * KernelCert.coarseHi j)
  rw [abs_of_nonneg h0] at hL
  rw [abs_of_nonpos h1, neg_sub] at hR
  have hc := KernelCert.chord_holder (fun t ↦ translateL t (hf.toLp F))
    (mul_lt_mul_of_pos_left (KernelCert.coarse_strict j) hs0)
    ⟨sub_nonneg.mp h0, sub_nonpos.mp h1⟩ hV hL hR
  rw [KernelCert.chord_scale hs0.ne', ← mul_sub, KernelCert.coarse_width] at hc
  exact hc.trans_eq (by congr 2; ring)

end FiniteWideG
end AquilaSpline

end
end
