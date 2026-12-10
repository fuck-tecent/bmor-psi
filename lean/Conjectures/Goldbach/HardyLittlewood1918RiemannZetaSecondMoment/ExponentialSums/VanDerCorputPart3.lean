import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.ExponentialSums.VanDerCorputPart2

noncomputable section

open Complex Finset MeasureTheory Set
open scoped BigOperators Topology
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.ExponentialSums

section ProcessBPoissonAndStationaryPhase

def smVD_clamp01 (u : ℝ) : ℝ := max 0 (min 1 u)

lemma smVD_clamp01_of_nonpos {u : ℝ} (hu : u ≤ 0) : smVD_clamp01 u = 0 := by
  simp only [smVD_clamp01, min_eq_right (hu.trans zero_le_one), max_eq_left hu]

lemma smVD_clamp01_of_ge_one {u : ℝ} (hu : 1 ≤ u) : smVD_clamp01 u = 1 := by
  simp only [smVD_clamp01, min_eq_left hu, max_eq_right zero_le_one]

lemma smVD_clamp01_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : smVD_clamp01 u = u := by
  simp only [smVD_clamp01, min_eq_right hu.2, max_eq_right hu.1]

lemma smVD_clamp01_bounds (u : ℝ) : 0 ≤ smVD_clamp01 u ∧ smVD_clamp01 u ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

def smVD_quinticStep (u : ℝ) : ℝ :=
  10 * smVD_clamp01 u ^ 3 - 15 * smVD_clamp01 u ^ 4 + 6 * smVD_clamp01 u ^ 5

def smVD_quinticStepDeriv (u : ℝ) : ℝ :=
  30 * smVD_clamp01 u ^ 2 * (1 - smVD_clamp01 u) ^ 2

def smVD_quinticStepDeriv2 (u : ℝ) : ℝ :=
  60 * smVD_clamp01 u * (1 - smVD_clamp01 u) * (1 - 2 * smVD_clamp01 u)

lemma smVD_continuous_clamp01 : Continuous smVD_clamp01 := by
  unfold smVD_clamp01
  fun_prop

lemma smVD_continuous_quinticStep : Continuous smVD_quinticStep := by
  unfold smVD_quinticStep
  have := smVD_continuous_clamp01
  fun_prop

lemma smVD_continuous_quinticStepDeriv : Continuous smVD_quinticStepDeriv := by
  unfold smVD_quinticStepDeriv
  have := smVD_continuous_clamp01
  fun_prop

lemma smVD_continuous_quinticStepDeriv2 : Continuous smVD_quinticStepDeriv2 := by
  unfold smVD_quinticStepDeriv2
  have := smVD_continuous_clamp01
  fun_prop

lemma smVD_quinticStep_of_nonpos {u : ℝ} (hu : u ≤ 0) : smVD_quinticStep u = 0 := by
  simp [smVD_quinticStep, smVD_clamp01_of_nonpos hu]

lemma smVD_quinticStep_of_ge_one {u : ℝ} (hu : 1 ≤ u) : smVD_quinticStep u = 1 := by
  simp [smVD_quinticStep, smVD_clamp01_of_ge_one hu]; norm_num

lemma smVD_quinticStepDeriv_of_nonpos {u : ℝ} (hu : u ≤ 0) : smVD_quinticStepDeriv u = 0 := by
  simp [smVD_quinticStepDeriv, smVD_clamp01_of_nonpos hu]

lemma smVD_quinticStepDeriv_of_ge_one {u : ℝ} (hu : 1 ≤ u) : smVD_quinticStepDeriv u = 0 := by
  simp [smVD_quinticStepDeriv, smVD_clamp01_of_ge_one hu]

lemma smVD_quinticStep_bounds (u : ℝ) :
    0 ≤ smVD_quinticStep u ∧ smVD_quinticStep u ≤ 1 ∧ 0 ≤ smVD_quinticStepDeriv u ∧
      smVD_quinticStepDeriv u ≤ 2 ∧ |smVD_quinticStepDeriv2 u| ≤ 16 := by
  obtain ⟨h0, h1⟩ := smVD_clamp01_bounds u
  set c := smVD_clamp01 u
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hpos : 0 ≤ c ^ 3 * (6 * (c - 1) ^ 2 + 3 * (1 - c) + 1) := by
      have : 0 ≤ 6 * (c - 1) ^ 2 + 3 * (1 - c) + 1 := by positivity
      exact mul_nonneg (pow_nonneg h0 3) this
    have heq : smVD_quinticStep u = c ^ 3 * (6 * (c - 1) ^ 2 + 3 * (1 - c) + 1) := by
      dsimp only [smVD_quinticStep, c]; ring
    linarith
  · have hnonneg : 0 ≤ (1 - c) ^ 3 * (1 + 3 * c + 6 * c ^ 2) := by
      have : 0 ≤ 1 + 3 * c + 6 * c ^ 2 := by positivity
      exact mul_nonneg (pow_nonneg (by linarith) 3) this
    have heq : 1 - smVD_quinticStep u = (1 - c) ^ 3 * (1 + 3 * c + 6 * c ^ 2) := by
      dsimp only [smVD_quinticStep, c]; ring
    linarith
  · unfold smVD_quinticStepDeriv; positivity
  · have hcc : c * (1 - c) ≤ 1 / 4 := by nlinarith [sq_nonneg (c - 1 / 2)]
    have hnonneg : 0 ≤ c * (1 - c) := mul_nonneg h0 (by linarith)
    have hsq : (c * (1 - c)) ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith
    have heq : smVD_quinticStepDeriv u = 30 * (c * (1 - c)) ^ 2 := by
      dsimp only [smVD_quinticStepDeriv, c]; ring
    linarith
  · have hcc : c * (1 - c) ≤ 1 / 4 := by nlinarith [sq_nonneg (c - 1 / 2)]
    have hnonneg : 0 ≤ c * (1 - c) := mul_nonneg h0 (by linarith)
    have hlin : |1 - 2 * c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show smVD_quinticStepDeriv2 u = 60 * (c * (1 - c)) * (1 - 2 * c) by
      dsimp only [smVD_quinticStepDeriv2, c]; ring, abs_mul, abs_mul]
    have h60 : |(60 : ℝ)| = 60 := by norm_num
    have hcc_abs : |c * (1 - c)| = c * (1 - c) := abs_of_nonneg hnonneg
    rw [h60, hcc_abs]
    calc 60 * (c * (1 - c)) * |1 - 2 * c| ≤ 60 * (1 / 4) * 1 := by gcongr
      _ ≤ 16 := by norm_num

lemma smVD_hasDerivAt_quinticStep (u : ℝ) :
    HasDerivAt smVD_quinticStep (smVD_quinticStepDeriv u) u := by
  let poly : ℝ → ℝ := fun x => 10 * x ^ 3 - 15 * x ^ 4 + 6 * x ^ 5
  have hpoly : ∀ x : ℝ, HasDerivAt poly (30 * x ^ 2 * (1 - x) ^ 2) x := fun x => by
    have h1 := ((hasDerivAt_pow 3 x).const_mul 10).sub ((hasDerivAt_pow 4 x).const_mul 15)
    have h2 := h1.add ((hasDerivAt_pow 5 x).const_mul 6)
    convert h2 using 1
    ring
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · have hev : smVD_quinticStep =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hu0) fun x hx => smVD_quinticStep_of_nonpos hx.le
    rw [smVD_quinticStepDeriv_of_nonpos hu0.le]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt smVD_quinticStep 0 (Set.Iic 0) 0 := by
      have hev : smVD_quinticStep =ᶠ[𝓝[Set.Iic 0] 0] fun _ => (0 : ℝ) :=
        eventually_nhdsWithin_of_forall fun x hx => smVD_quinticStep_of_nonpos hx
      exact (hasDerivWithinAt_const 0 _ 0).congr_of_eventuallyEq hev (smVD_quinticStep_of_nonpos le_rfl)
    have hright : HasDerivWithinAt smVD_quinticStep 0 (Set.Ici 0) 0 := by
      have hIcc : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ici (0 : ℝ)] 0 := Icc_mem_nhdsGE zero_lt_one
      have hev : smVD_quinticStep =ᶠ[𝓝[Set.Ici (0 : ℝ)] 0] poly :=
        Filter.eventually_of_mem hIcc fun x hx => by simp [smVD_quinticStep, poly, smVD_clamp01_mem_Icc hx]
      have hd : HasDerivWithinAt poly 0 (Set.Ici 0) 0 := by
        simpa using (hpoly 0).hasDerivWithinAt
      exact hd.congr_of_eventuallyEq hev (by simp [smVD_quinticStep, poly, smVD_clamp01_of_nonpos le_rfl])
    rw [smVD_quinticStepDeriv_of_nonpos le_rfl, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
    exact hleft.union hright
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have hev : smVD_quinticStep =ᶠ[𝓝 u] poly :=
        Filter.eventually_of_mem (Ioo_mem_nhds hu0 hu1) fun x hx => by
          simp [smVD_quinticStep, poly, smVD_clamp01_mem_Icc (Set.Ioo_subset_Icc_self hx)]
      have heq_d : smVD_quinticStepDeriv u = 30 * u ^ 2 * (1 - u) ^ 2 := by
        simp [smVD_quinticStepDeriv, smVD_clamp01_mem_Icc ⟨hu0.le, hu1.le⟩]
      rw [heq_d]
      exact (hpoly u).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt smVD_quinticStep 0 (Set.Iic 1) 1 := by
        have hIcc : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Iic (1 : ℝ)] 1 := Icc_mem_nhdsLE zero_lt_one
        have hev : smVD_quinticStep =ᶠ[𝓝[Set.Iic (1 : ℝ)] 1] poly :=
          Filter.eventually_of_mem hIcc fun x hx => by simp [smVD_quinticStep, poly, smVD_clamp01_mem_Icc hx]
        have hd : HasDerivWithinAt poly 0 (Set.Iic 1) 1 := by
          simpa using (hpoly 1).hasDerivWithinAt
        exact hd.congr_of_eventuallyEq hev (by simp [smVD_quinticStep, poly, smVD_clamp01_of_ge_one le_rfl])
      have hright : HasDerivWithinAt smVD_quinticStep 0 (Set.Ici 1) 1 := by
        have hev : smVD_quinticStep =ᶠ[𝓝[Set.Ici 1] 1] fun _ => (1 : ℝ) :=
          eventually_nhdsWithin_of_forall fun x hx => smVD_quinticStep_of_ge_one hx
        exact (hasDerivWithinAt_const 1 _ 1).congr_of_eventuallyEq hev (smVD_quinticStep_of_ge_one le_rfl)
      rw [smVD_quinticStepDeriv_of_ge_one le_rfl, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
      exact hleft.union hright
    · have hev : smVD_quinticStep =ᶠ[𝓝 u] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hu1) fun x hx => smVD_quinticStep_of_ge_one hx.le
      rw [smVD_quinticStepDeriv_of_ge_one hu1.le]
      exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev

lemma smVD_hasDerivAt_quinticStepDeriv (u : ℝ) :
    HasDerivAt smVD_quinticStepDeriv (smVD_quinticStepDeriv2 u) u := by
  let poly' : ℝ → ℝ := fun x => 30 * x ^ 2 * (1 - x) ^ 2
  have hpoly' : ∀ x : ℝ, HasDerivAt poly' (60 * x * (1 - x) * (1 - 2 * x)) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => 30 * y ^ 2) (30 * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul 30
    have hb : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x) using 1
      · ext y; rfl
      · norm_num
    have h2 : HasDerivAt (fun y : ℝ => (1 - y) ^ 2) (2 * (1 - x) * (-1)) x :=
      (hb.pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one])
    exact (h1.mul h2).congr_deriv (by ring)
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · have hev : smVD_quinticStepDeriv =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hu0) fun x hx => smVD_quinticStepDeriv_of_nonpos hx.le
    have h0 : smVD_quinticStepDeriv2 u = 0 := by simp [smVD_quinticStepDeriv2, smVD_clamp01_of_nonpos hu0.le]
    rw [h0]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt smVD_quinticStepDeriv 0 (Set.Iic 0) 0 := by
      have hev : smVD_quinticStepDeriv =ᶠ[𝓝[Set.Iic 0] 0] fun _ => (0 : ℝ) :=
        eventually_nhdsWithin_of_forall fun x hx => smVD_quinticStepDeriv_of_nonpos hx
      exact (hasDerivWithinAt_const 0 _ 0).congr_of_eventuallyEq hev (smVD_quinticStepDeriv_of_nonpos le_rfl)
    have hright : HasDerivWithinAt smVD_quinticStepDeriv 0 (Set.Ici 0) 0 := by
      have hIcc : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Ici (0 : ℝ)] 0 := Icc_mem_nhdsGE zero_lt_one
      have hev : smVD_quinticStepDeriv =ᶠ[𝓝[Set.Ici (0 : ℝ)] 0] poly' :=
        Filter.eventually_of_mem hIcc fun x hx => by
          simp [smVD_quinticStepDeriv, poly', smVD_clamp01_mem_Icc hx]
      have hd : HasDerivWithinAt poly' 0 (Set.Ici 0) 0 := by
        simpa using (hpoly' 0).hasDerivWithinAt
      exact hd.congr_of_eventuallyEq hev (by simp [smVD_quinticStepDeriv, poly', smVD_clamp01_of_nonpos le_rfl])
    have h0 : smVD_quinticStepDeriv2 0 = 0 := by simp [smVD_quinticStepDeriv2, smVD_clamp01_of_nonpos le_rfl]
    rw [h0, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
    exact hleft.union hright
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have hev : smVD_quinticStepDeriv =ᶠ[𝓝 u] poly' :=
        Filter.eventually_of_mem (Ioo_mem_nhds hu0 hu1) fun x hx => by
          simp [smVD_quinticStepDeriv, poly', smVD_clamp01_mem_Icc (Set.Ioo_subset_Icc_self hx)]
      have heq_d2 : smVD_quinticStepDeriv2 u = 60 * u * (1 - u) * (1 - 2 * u) := by
        simp [smVD_quinticStepDeriv2, smVD_clamp01_mem_Icc ⟨hu0.le, hu1.le⟩]
      rw [heq_d2]
      exact (hpoly' u).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt smVD_quinticStepDeriv 0 (Set.Iic 1) 1 := by
        have hIcc : Set.Icc (0 : ℝ) 1 ∈ 𝓝[Set.Iic (1 : ℝ)] 1 := Icc_mem_nhdsLE zero_lt_one
        have hev : smVD_quinticStepDeriv =ᶠ[𝓝[Set.Iic (1 : ℝ)] 1] poly' :=
          Filter.eventually_of_mem hIcc fun x hx => by
            simp [smVD_quinticStepDeriv, poly', smVD_clamp01_mem_Icc hx]
        have hd : HasDerivWithinAt poly' 0 (Set.Iic 1) 1 := by
          simpa using (hpoly' 1).hasDerivWithinAt
        exact hd.congr_of_eventuallyEq hev (by simp [smVD_quinticStepDeriv, poly', smVD_clamp01_of_ge_one le_rfl])
      have hright : HasDerivWithinAt smVD_quinticStepDeriv 0 (Set.Ici 1) 1 := by
        have hev : smVD_quinticStepDeriv =ᶠ[𝓝[Set.Ici 1] 1] fun _ => (0 : ℝ) :=
          eventually_nhdsWithin_of_forall fun x hx => smVD_quinticStepDeriv_of_ge_one hx
        exact (hasDerivWithinAt_const 1 _ (0 : ℝ)).congr_of_eventuallyEq hev (smVD_quinticStepDeriv_of_ge_one le_rfl)
      have h0 : smVD_quinticStepDeriv2 1 = 0 := by simp [smVD_quinticStepDeriv2, smVD_clamp01_of_ge_one le_rfl]
      rw [h0, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
      exact hleft.union hright
    · have hev : smVD_quinticStepDeriv =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hu1) fun x hx => smVD_quinticStepDeriv_of_ge_one hx.le
      have h0 : smVD_quinticStepDeriv2 u = 0 := by simp [smVD_quinticStepDeriv2, smVD_clamp01_of_ge_one hu1.le]
      rw [h0]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev

def vdcBump (a b : ℤ) (t : ℝ) : ℝ :=
  smVD_quinticStep (2 * (t - ((a : ℝ) + 1 / 4))) * smVD_quinticStep (2 * (((b : ℝ) + 3 / 4) - t))

def smVD_vdcBumpDeriv (a b : ℤ) (t : ℝ) : ℝ :=
  2 * smVD_quinticStepDeriv (2 * (t - ((a : ℝ) + 1 / 4))) *
      smVD_quinticStep (2 * (((b : ℝ) + 3 / 4) - t)) -
    smVD_quinticStep (2 * (t - ((a : ℝ) + 1 / 4))) *
      (2 * smVD_quinticStepDeriv (2 * (((b : ℝ) + 3 / 4) - t)))

def smVD_vdcBumpDeriv2 (a b : ℤ) (t : ℝ) : ℝ :=
  4 * smVD_quinticStepDeriv2 (2 * (t - ((a : ℝ) + 1 / 4))) *
      smVD_quinticStep (2 * (((b : ℝ) + 3 / 4) - t)) -
    8 * smVD_quinticStepDeriv (2 * (t - ((a : ℝ) + 1 / 4))) *
      smVD_quinticStepDeriv (2 * (((b : ℝ) + 3 / 4) - t)) +
    smVD_quinticStep (2 * (t - ((a : ℝ) + 1 / 4))) *
      (4 * smVD_quinticStepDeriv2 (2 * (((b : ℝ) + 3 / 4) - t)))

theorem continuous_vdcBump (a b : ℤ) : Continuous (vdcBump a b) := by
  unfold vdcBump
  have hc := smVD_continuous_quinticStep
  fun_prop

lemma smVD_continuous_vdcBumpDeriv (a b : ℤ) : Continuous (smVD_vdcBumpDeriv a b) := by
  unfold smVD_vdcBumpDeriv
  have hc0 := smVD_continuous_quinticStep
  have hc1 := smVD_continuous_quinticStepDeriv
  fun_prop

lemma smVD_continuous_vdcBumpDeriv2 (a b : ℤ) : Continuous (smVD_vdcBumpDeriv2 a b) := by
  unfold smVD_vdcBumpDeriv2
  have hc0 := smVD_continuous_quinticStep
  have hc1 := smVD_continuous_quinticStepDeriv
  have hc2 := smVD_continuous_quinticStepDeriv2
  fun_prop

lemma smVD_hasDerivAt_vdcBump (a b : ℤ) (t : ℝ) :
    HasDerivAt (vdcBump a b) (smVD_vdcBumpDeriv a b t) t := by
  have hlinL : HasDerivAt (fun x => 2 * (x - ((a : ℝ) + 1 / 4))) 2 t :=
    (((hasDerivAt_id t).sub_const ((a : ℝ) + 1 / 4)).const_mul 2).congr_deriv (by ring)
  have hlinR : HasDerivAt (fun x => 2 * (((b : ℝ) + 3 / 4) - x)) (-2) t :=
    (((hasDerivAt_const t ((b : ℝ) + 3 / 4)).sub (hasDerivAt_id t)).const_mul 2).congr_deriv (by ring)
  have hL : HasDerivAt (fun x => smVD_quinticStep (2 * (x - ((a : ℝ) + 1 / 4))))
      (smVD_quinticStepDeriv (2 * (t - ((a : ℝ) + 1 / 4))) * 2) t :=
    (smVD_hasDerivAt_quinticStep _).comp t hlinL
  have hR : HasDerivAt (fun x => smVD_quinticStep (2 * (((b : ℝ) + 3 / 4) - x)))
      (smVD_quinticStepDeriv (2 * (((b : ℝ) + 3 / 4) - t)) * (-2)) t :=
    (smVD_hasDerivAt_quinticStep _).comp t hlinR
  exact (hL.mul hR).congr_deriv (by unfold smVD_vdcBumpDeriv; ring)

lemma smVD_hasDerivAt_vdcBumpDeriv (a b : ℤ) (t : ℝ) :
    HasDerivAt (smVD_vdcBumpDeriv a b) (smVD_vdcBumpDeriv2 a b t) t := by
  have hlinL : HasDerivAt (fun x => 2 * (x - ((a : ℝ) + 1 / 4))) 2 t :=
    (((hasDerivAt_id t).sub_const ((a : ℝ) + 1 / 4)).const_mul 2).congr_deriv (by ring)
  have hlinR : HasDerivAt (fun x => 2 * (((b : ℝ) + 3 / 4) - x)) (-2) t :=
    (((hasDerivAt_const t ((b : ℝ) + 3 / 4)).sub (hasDerivAt_id t)).const_mul 2).congr_deriv (by ring)
  have hL : HasDerivAt (fun x => smVD_quinticStep (2 * (x - ((a : ℝ) + 1 / 4))))
      (2 * smVD_quinticStepDeriv (2 * (t - ((a : ℝ) + 1 / 4)))) t :=
    ((smVD_hasDerivAt_quinticStep _).comp t hlinL).congr_deriv (by ring)
  have hR : HasDerivAt (fun x => smVD_quinticStep (2 * (((b : ℝ) + 3 / 4) - x)))
      (-2 * smVD_quinticStepDeriv (2 * (((b : ℝ) + 3 / 4) - t))) t :=
    ((smVD_hasDerivAt_quinticStep _).comp t hlinR).congr_deriv (by ring)
  have hL' : HasDerivAt (fun x => smVD_quinticStepDeriv (2 * (x - ((a : ℝ) + 1 / 4))))
      (2 * smVD_quinticStepDeriv2 (2 * (t - ((a : ℝ) + 1 / 4)))) t :=
    ((smVD_hasDerivAt_quinticStepDeriv _).comp t hlinL).congr_deriv (by ring)
  have hR' : HasDerivAt (fun x => smVD_quinticStepDeriv (2 * (((b : ℝ) + 3 / 4) - x)))
      (-2 * smVD_quinticStepDeriv2 (2 * (((b : ℝ) + 3 / 4) - t))) t :=
    ((smVD_hasDerivAt_quinticStepDeriv _).comp t hlinR).congr_deriv (by ring)
  have h1 := (hL'.const_mul 2).mul hR
  have h2 := hL.mul (hR'.const_mul 2)
  exact (h1.sub h2).congr_deriv (by unfold smVD_vdcBumpDeriv2; ring)

lemma smVD_vdcBump_props {a b : ℤ} (hab : a < b) :
    (∀ t ∉ Set.Icc ((a : ℝ) + 1 / 4) ((b : ℝ) + 3 / 4), vdcBump a b t = 0) ∧
    (∀ t ∈ Set.Icc ((a : ℝ) + 3 / 4) ((b : ℝ) + 1 / 4), vdcBump a b t = 1) ∧
    (∀ t, 0 ≤ vdcBump a b t ∧ vdcBump a b t ≤ 1) ∧
    (∀ t, |smVD_vdcBumpDeriv a b t| ≤ 4) ∧
    (∀ t ∈ Set.Icc ((a : ℝ) + 3 / 4) ((b : ℝ) + 1 / 4),
      smVD_vdcBumpDeriv a b t = 0 ∧ smVD_vdcBumpDeriv2 a b t = 0) ∧
    (vdcBump a b ((a : ℝ) + 1 / 4) = 0 ∧ vdcBump a b ((b : ℝ) + 3 / 4) = 0) ∧
    (smVD_vdcBumpDeriv a b ((a : ℝ) + 1 / 4) = 0 ∧ smVD_vdcBumpDeriv a b ((b : ℝ) + 3 / 4) = 0) ∧
    (∀ t, |smVD_vdcBumpDeriv2 a b t| ≤ 160) := by
  have hab_R : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with hlt | hgt
    · rw [vdcBump, smVD_quinticStep_of_nonpos (by linarith), zero_mul]
    · rw [vdcBump, smVD_quinticStep_of_nonpos (show 2 * (((b : ℝ) + 3 / 4) - t) ≤ 0 by linarith), mul_zero]
  · intro t ht
    rw [vdcBump, smVD_quinticStep_of_ge_one (by linarith [ht.1]),
      smVD_quinticStep_of_ge_one (by linarith [ht.2]), mul_one]
  · intro t
    obtain ⟨ha0, ha1, _, _, _⟩ := smVD_quinticStep_bounds (2 * (t - ((a : ℝ) + 1 / 4)))
    obtain ⟨hb0, hb1, _, _, _⟩ := smVD_quinticStep_bounds (2 * (((b : ℝ) + 3 / 4) - t))
    exact ⟨mul_nonneg ha0 hb0, (mul_le_mul ha1 hb1 hb0 zero_le_one).trans_eq (one_mul 1)⟩
  · intro t
    obtain ⟨ha0, ha1, ha'0, ha'1, _⟩ := smVD_quinticStep_bounds (2 * (t - ((a : ℝ) + 1 / 4)))
    obtain ⟨hb0, hb1, hb'0, hb'1, _⟩ := smVD_quinticStep_bounds (2 * (((b : ℝ) + 3 / 4) - t))
    unfold smVD_vdcBumpDeriv
    have hdisj : smVD_quinticStepDeriv (2 * (t - ((a : ℝ) + 1 / 4))) = 0 ∨
        smVD_quinticStepDeriv (2 * (((b : ℝ) + 3 / 4) - t)) = 0 := by
      by_cases ht_mid : t ≤ (a : ℝ) + 3 / 4
      · right; exact smVD_quinticStepDeriv_of_ge_one (by linarith)
      · left; exact smVD_quinticStepDeriv_of_ge_one (by linarith)
    rcases hdisj with h0 | h0
    · rw [h0]; simp only [mul_zero, zero_mul, zero_sub, abs_neg]
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    · rw [h0]; simp only [mul_zero, sub_zero]
      rw [abs_of_nonneg (by positivity)]
      nlinarith
  · intro t ht
    have ha1 : 1 ≤ 2 * (t - ((a : ℝ) + 1 / 4)) := by linarith [ht.1]
    have hb1 : 1 ≤ 2 * (((b : ℝ) + 3 / 4) - t) := by linarith [ht.2]
    have ha' : smVD_quinticStepDeriv (2 * (t - ((a : ℝ) + 1 / 4))) = 0 := smVD_quinticStepDeriv_of_ge_one ha1
    have hb' : smVD_quinticStepDeriv (2 * (((b : ℝ) + 3 / 4) - t)) = 0 := smVD_quinticStepDeriv_of_ge_one hb1
    have ha'' : smVD_quinticStepDeriv2 (2 * (t - ((a : ℝ) + 1 / 4))) = 0 := by
      unfold smVD_quinticStepDeriv2; rw [smVD_clamp01_of_ge_one ha1]; ring
    have hb'' : smVD_quinticStepDeriv2 (2 * (((b : ℝ) + 3 / 4) - t)) = 0 := by
      unfold smVD_quinticStepDeriv2; rw [smVD_clamp01_of_ge_one hb1]; ring
    refine ⟨?_, ?_⟩
    · unfold smVD_vdcBumpDeriv; rw [ha', hb']; ring
    · unfold smVD_vdcBumpDeriv2; rw [ha', hb', ha'', hb'']; ring
  · constructor
    · unfold vdcBump
      rw [smVD_quinticStep_of_nonpos (show 2 * (((a : ℝ) + 1 / 4) - ((a : ℝ) + 1 / 4)) ≤ 0 by linarith), zero_mul]
    · unfold vdcBump
      rw [smVD_quinticStep_of_nonpos (show 2 * (((b : ℝ) + 3 / 4) - ((b : ℝ) + 3 / 4)) ≤ 0 by linarith), mul_zero]
  · constructor
    · unfold smVD_vdcBumpDeriv
      have h0 : 2 * (((a : ℝ) + 1 / 4) - ((a : ℝ) + 1 / 4)) ≤ 0 := by linarith
      rw [smVD_quinticStep_of_nonpos h0, smVD_quinticStepDeriv_of_nonpos h0]
      ring
    · unfold smVD_vdcBumpDeriv
      have h0 : 2 * (((b : ℝ) + 3 / 4) - ((b : ℝ) + 3 / 4)) ≤ 0 := by linarith
      rw [smVD_quinticStep_of_nonpos h0, smVD_quinticStepDeriv_of_nonpos h0]
      ring
  · intro t
    obtain ⟨ha0, ha1, ha'0, ha'1, ha''⟩ := smVD_quinticStep_bounds (2 * (t - ((a : ℝ) + 1 / 4)))
    obtain ⟨hb0, hb1, hb'0, hb'1, hb''⟩ := smVD_quinticStep_bounds (2 * (((b : ℝ) + 3 / 4) - t))
    unfold smVD_vdcBumpDeriv2
    calc |4 * smVD_quinticStepDeriv2 (2 * (t - ((a : ℝ) + 1 / 4))) *
            smVD_quinticStep (2 * (((b : ℝ) + 3 / 4) - t)) -
          8 * smVD_quinticStepDeriv (2 * (t - ((a : ℝ) + 1 / 4))) *
            smVD_quinticStepDeriv (2 * (((b : ℝ) + 3 / 4) - t)) +
          smVD_quinticStep (2 * (t - ((a : ℝ) + 1 / 4))) *
            (4 * smVD_quinticStepDeriv2 (2 * (((b : ℝ) + 3 / 4) - t)))|
        ≤ |4 * smVD_quinticStepDeriv2 (2 * (t - ((a : ℝ) + 1 / 4))) *
            smVD_quinticStep (2 * (((b : ℝ) + 3 / 4) - t))| +
          |8 * smVD_quinticStepDeriv (2 * (t - ((a : ℝ) + 1 / 4))) *
            smVD_quinticStepDeriv (2 * (((b : ℝ) + 3 / 4) - t))| +
          |smVD_quinticStep (2 * (t - ((a : ℝ) + 1 / 4))) *
            (4 * smVD_quinticStepDeriv2 (2 * (((b : ℝ) + 3 / 4) - t)))| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ 4 * 16 * 1 + 8 * 2 * 2 + 1 * (4 * 16) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
          have hq1 : |smVD_quinticStep (2 * (((b : ℝ) + 3 / 4) - t))| ≤ 1 := by
            rwa [abs_of_nonneg hb0]
          have hq2 : |smVD_quinticStep (2 * (t - ((a : ℝ) + 1 / 4)))| ≤ 1 := by
            rwa [abs_of_nonneg ha0]
          have hq'1 : |smVD_quinticStepDeriv (2 * (t - ((a : ℝ) + 1 / 4)))| ≤ 2 := by
            rwa [abs_of_nonneg ha'0]
          have hq'2 : |smVD_quinticStepDeriv (2 * (((b : ℝ) + 3 / 4) - t))| ≤ 2 := by
            rwa [abs_of_nonneg hb'0]
          have h4 : |(4 : ℝ)| = 4 := by norm_num
          have h8 : |(8 : ℝ)| = 8 := by norm_num
          rw [h4, h8]
          gcongr
      _ = 160 := by norm_num

theorem vdcBump_mem_unitInterval {a b : ℤ} (hab : a < b) (t : ℝ) :
    0 ≤ vdcBump a b t ∧ vdcBump a b t ≤ 1 :=
  (smVD_vdcBump_props hab).2.2.1 t

theorem vdcBump_eq_one {a b : ℤ} (hab : a < b) {t : ℝ}
    (ht : t ∈ Set.Icc ((a:ℝ)+3/4) ((b:ℝ)+1/4)) : vdcBump a b t = 1 :=
  (smVD_vdcBump_props hab).2.1 t ht

lemma smVD_vdcBump_end_bound_left (a b : ℤ) (t : ℝ) :
    |vdcBump a b t| ≤ 128 * (t - ((a : ℝ) + 1 / 4)) ^ 2 := by
  by_cases ht : t ≤ (a : ℝ) + 1 / 4
  · rw [show vdcBump a b t = 0 by rw [vdcBump, smVD_quinticStep_of_nonpos (by linarith), zero_mul], abs_zero]
    positivity
  · have ht_gt : (a : ℝ) + 1 / 4 < t := not_le.mp ht
    set u := 2 * (t - ((a : ℝ) + 1 / 4))
    have hu_pos : 0 < u := by positivity
    obtain ⟨hb0, _, _, _, _⟩ := smVD_quinticStep_bounds (2 * (((b : ℝ) + 3 / 4) - t))
    have hq_le : |smVD_quinticStep u| ≤ 16 * u ^ 2 := by
      by_cases hu1 : 1 ≤ u
      · rw [smVD_quinticStep_of_ge_one hu1, abs_one]
        nlinarith [sq_nonneg u]
      · have hu_le : u ≤ 1 := (not_le.mp hu1).le
        have hc : smVD_clamp01 u = u := smVD_clamp01_mem_Icc ⟨hu_pos.le, hu_le⟩
        have hpos : 0 ≤ smVD_quinticStep u := (smVD_quinticStep_bounds u).1
        rw [abs_of_nonneg hpos]
        dsimp only [smVD_quinticStep]
        rw [hc]
        have hu3 : u ^ 3 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
        have hu4 : 0 ≤ u ^ 4 := by positivity
        have hu5 : u ^ 5 ≤ u ^ 2 := by
          have : u ^ 3 ≤ 1 := by nlinarith [sq_nonneg u]
          nlinarith [sq_nonneg u]
        linarith
    have hb_abs : |smVD_quinticStep (2 * (((b : ℝ) + 3 / 4) - t))| ≤ 1 := by
      rw [abs_of_nonneg hb0]; exact (smVD_quinticStep_bounds _).2.1
    rw [vdcBump, abs_mul]
    calc |smVD_quinticStep u| * |smVD_quinticStep (2 * (((b : ℝ) + 3 / 4) - t))|
        ≤ (16 * u ^ 2) * 1 := mul_le_mul hq_le hb_abs (abs_nonneg _) (by positivity)
      _ = 64 * (t - ((a : ℝ) + 1 / 4)) ^ 2 := by dsimp only [u]; ring
      _ ≤ 128 * (t - ((a : ℝ) + 1 / 4)) ^ 2 := by
          have : 0 ≤ (t - ((a : ℝ) + 1 / 4)) ^ 2 := sq_nonneg _
          linarith

lemma smVD_vdcBump_end_bound_right (a b : ℤ) (t : ℝ) :
    |vdcBump a b t| ≤ 128 * (t - ((b : ℝ) + 3 / 4)) ^ 2 := by
  by_cases ht : (b : ℝ) + 3 / 4 ≤ t
  · rw [show vdcBump a b t = 0 by rw [vdcBump, smVD_quinticStep_of_nonpos (show 2 * (((b : ℝ) + 3 / 4) - t) ≤ 0 by linarith), mul_zero], abs_zero]
    positivity
  · have ht_lt : t < (b : ℝ) + 3 / 4 := not_le.mp ht
    set v := 2 * (((b : ℝ) + 3 / 4) - t)
    have hv_pos : 0 < v := by positivity
    obtain ⟨ha0, _, _, _, _⟩ := smVD_quinticStep_bounds (2 * (t - ((a : ℝ) + 1 / 4)))
    have hq_le : |smVD_quinticStep v| ≤ 16 * v ^ 2 := by
      by_cases hv1 : 1 ≤ v
      · rw [smVD_quinticStep_of_ge_one hv1, abs_one]
        nlinarith [sq_nonneg v]
      · have hv_le : v ≤ 1 := (not_le.mp hv1).le
        have hc : smVD_clamp01 v = v := smVD_clamp01_mem_Icc ⟨hv_pos.le, hv_le⟩
        have hpos : 0 ≤ smVD_quinticStep v := (smVD_quinticStep_bounds v).1
        rw [abs_of_nonneg hpos]
        dsimp only [smVD_quinticStep]
        rw [hc]
        have hv3 : v ^ 3 ≤ v ^ 2 := by nlinarith [sq_nonneg v]
        have hv4 : 0 ≤ v ^ 4 := by positivity
        have hv5 : v ^ 5 ≤ v ^ 2 := by
          have : v ^ 3 ≤ 1 := by nlinarith [sq_nonneg v]
          nlinarith [sq_nonneg v]
        linarith
    have ha_abs : |smVD_quinticStep (2 * (t - ((a : ℝ) + 1 / 4)))| ≤ 1 := by
      rw [abs_of_nonneg ha0]; exact (smVD_quinticStep_bounds _).2.1
    rw [vdcBump, abs_mul]
    calc |smVD_quinticStep (2 * (t - ((a : ℝ) + 1 / 4)))| * |smVD_quinticStep v|
        ≤ 1 * (16 * v ^ 2) := mul_le_mul ha_abs hq_le (abs_nonneg _) zero_le_one
      _ = 64 * (t - ((b : ℝ) + 3 / 4)) ^ 2 := by dsimp only [v]; ring
      _ ≤ 128 * (t - ((b : ℝ) + 3 / 4)) ^ 2 := by
          have : 0 ≤ (t - ((b : ℝ) + 3 / 4)) ^ 2 := sq_nonneg _
          linarith

lemma smVD_vdcBump_int_mem_Ioc {a b : ℤ} (_hab : a < b) :
    Finset.Icc ⌈(a : ℝ) + 1 / 4⌉ ⌊(b : ℝ) + 3 / 4⌋ = Finset.Ioc a b := by
  have hceil : ⌈(a : ℝ) + 1 / 4⌉ = a + 1 := by rw [Int.ceil_eq_iff]; norm_num
  have hfloor : ⌊(b : ℝ) + 3 / 4⌋ = b := by rw [Int.floor_eq_iff]; norm_num
  rw [hceil, hfloor]
  ext n
  simp only [Finset.mem_Icc, Finset.mem_Ioc]
  omega

lemma smVD_vdc_sum_recips_diff_le (R : ℝ) (M K : ℕ) (hK : 1 ≤ K) (hR : 1 ≤ R)
    (α β : ℝ) (hαβ0 : α ≤ β) (hαβ : β - α ≤ (K : ℝ)) :
    ∑ j ∈ Finset.range M, (1 / (R + (j : ℝ)) - 1 / (R + (j : ℝ) + (β - α))) ≤
      1 + Real.log (K : ℝ) := by
  have h1 :
      ∑ j ∈ Finset.range M, (1 / (R + (j : ℝ)) - 1 / (R + (j : ℝ) + (β - α))) ≤
        ∑ j ∈ Finset.range M, (1 / (R + (j : ℝ)) - 1 / (R + (j : ℝ) + (K : ℝ))) := by
    refine Finset.sum_le_sum fun j _ => ?_
    refine sub_le_sub_left ?_ _
    exact div_le_div_of_nonneg_left zero_le_one (by linarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]) (by linarith)
  have h2 :
      ∑ j ∈ Finset.range M, (1 / (R + (j : ℝ)) - 1 / (R + (j : ℝ) + (K : ℝ))) ≤
        ∑ j ∈ Finset.range K, 1 / (R + (j : ℝ)) := by
    let g : ℕ → ℝ := fun n => 1 / (R + (n : ℝ))
    have hsplit :
        ∑ j ∈ Finset.range M, (g j - g (j + K)) =
          ∑ j ∈ Finset.range M, g j - ∑ j ∈ Finset.range M, g (j + K) := by
        rw [Finset.sum_sub_distrib]
    have heq_shift : ∑ j ∈ Finset.range M, g (j + K) = ∑ j ∈ Finset.Ico K (M + K), g j := by
      refine Finset.sum_bij (fun j _ => j + K) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
      · intro _ _ _ _ h; omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        exact ⟨j - K, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have hsub_le : ∑ j ∈ Finset.range M, g j - ∑ j ∈ Finset.Ico K (M + K), g j ≤
        ∑ j ∈ Finset.range K, g j := by
      have hg_nonneg : ∀ n, 0 ≤ g n := fun n => by dsimp only [g]; positivity
      by_cases hMK : M ≤ K
      · have hle : ∑ j ∈ Finset.range M, g j ≤ ∑ j ∈ Finset.range K, g j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMK) (fun _ _ _ => hg_nonneg _)
        have hpos : 0 ≤ ∑ j ∈ Finset.Ico K (M + K), g j :=
          Finset.sum_nonneg fun _ _ => hg_nonneg _
        linarith
      · have hKM : K < M := not_le.mp hMK
        have hA : ∑ j ∈ Finset.range M, g j =
            ∑ j ∈ Finset.range K, g j + ∑ j ∈ Finset.Ico K M, g j := by
          rw [← Finset.sum_range_add_sum_Ico g hKM.le]
        have hB : ∑ j ∈ Finset.Ico K M, g j ≤ ∑ j ∈ Finset.Ico K (M + K), g j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
            (fun _ _ _ => hg_nonneg _)
        linarith
    calc ∑ j ∈ Finset.range M, (1 / (R + (j : ℝ)) - 1 / (R + (j : ℝ) + (K : ℝ)))
        = ∑ j ∈ Finset.range M, (g j - g (j + K)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [g]
          push_cast
          ring_nf
      _ = ∑ j ∈ Finset.range M, g j - ∑ j ∈ Finset.Ico K (M + K), g j := by rw [hsplit, heq_shift]
      _ ≤ ∑ j ∈ Finset.range K, g j := hsub_le
  have h3 : ∑ j ∈ Finset.range K, 1 / (R + (j : ℝ)) ≤ 1 + Real.log (K : ℝ) := by
    calc ∑ j ∈ Finset.range K, 1 / (R + (j : ℝ))
        ≤ ∑ j ∈ Finset.range K, 1 / ((j : ℝ) + 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      _ ≤ 1 + Real.log (K : ℝ) := by
          clear * - hK
          induction K, hK using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            rw [Finset.sum_range_succ]
            have hm_pos : (0 : ℝ) < m := by positivity
            have hinv : 1 / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
              have h := Real.log_le_sub_one_of_pos (div_pos hm_pos (by positivity : 0 < (m : ℝ) + 1))
              rw [Real.log_div hm_pos.ne' (by positivity)] at h
              have heq : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by
                field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
                ring
              linarith
            push_cast
            linarith
  exact h1.trans (h2.trans h3)

lemma smVD_vdc_sum_inv_sq_le (M : ℕ) :
    ∑ j ∈ Finset.range M, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  cases M with
  | zero => simp
  | succ M' =>
    have hbd : ∀ m : ℕ, 1 ≤ m →
        ∑ j ∈ Finset.range m, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp; norm_num
      | succ n hn ihn =>
        rw [Finset.sum_range_succ]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hstep : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
          rw [div_sub_div _ _ hn_pos.ne' hn1_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hn_pos]
        push_cast
        linarith
    exact (hbd (M' + 1) (Nat.succ_pos M')).trans (by
      have : (0 : ℝ) ≤ 1 / ((M' + 1 : ℕ) : ℝ) := by positivity
      linarith)

lemma smVD_vdc_tail_integral_bound {a b : ℤ} (hab : a < b) {f f' f'' : ℝ → ℝ}
    {α β : ℝ} (hαβ : α ≤ β)
    (hf : ∀ t ∈ Set.Icc ((a : ℝ) + 1 / 4) ((b : ℝ) + 3 / 4), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc ((a : ℝ) + 1 / 4) ((b : ℝ) + 3 / 4), HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Set.Icc ((a : ℝ) + 1 / 4) ((b : ℝ) + 3 / 4)))
    (hmono : (∀ t ∈ Set.Icc ((a : ℝ) + 1 / 4) ((b : ℝ) + 3 / 4), 0 ≤ f'' t) ∨
      (∀ t ∈ Set.Icc ((a : ℝ) + 1 / 4) ((b : ℝ) + 3 / 4), f'' t ≤ 0))
    (hbounds : ∀ t ∈ Set.Icc ((a : ℝ) + 1 / 4) ((b : ℝ) + 3 / 4), α ≤ f' t ∧ f' t ≤ β)
    (n : ℤ) (hn : n ≤ ⌊α⌋ - 2 ∨ ⌈β⌉ + 2 ≤ n) :
    ‖∫ t in ((a : ℝ) + 1 / 4)..((b : ℝ) + 3 / 4),
      (vdcBump a b t : ℂ) * smVD_vdcE (f t - (n : ℝ) * t)‖ ≤
      (if ⌈β⌉ + 2 ≤ n then
        5 / ((n : ℝ) - ⌈β⌉) ^ 2 + (1 / ((n : ℝ) - β) - 1 / ((n : ℝ) - α))
      else
        5 / ((⌊α⌋ : ℝ) - n) ^ 2 + (1 / (α - (n : ℝ)) - 1 / (β - (n : ℝ)))) := by
  let A : ℝ := (a : ℝ) + 1 / 4
  let B : ℝ := (b : ℝ) + 3 / 4
  have hab_R : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
  have hAB : A ≤ B := by dsimp only [A, B]; linarith
  let χ := vdcBump a b
  let χ' := smVD_vdcBumpDeriv a b
  let χ'' := smVD_vdcBumpDeriv2 a b
  obtain ⟨_, _, hχ_bd, hχ'_bd, hχ_mid, hχ_end, hχ'_end, _⟩ := smVD_vdcBump_props hab
  let G : ℝ → ℝ := fun t => f t - (n : ℝ) * t
  let G' : ℝ → ℝ := fun t => f' t - (n : ℝ)
  have hG : ∀ t ∈ Set.Icc A B, HasDerivAt G (G' t) t := fun t ht => by
    have hn_d : HasDerivAt (fun x : ℝ => (n : ℝ) * x) (n : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (n : ℝ)
    exact (hf t ht).sub hn_d
  have hG' : ∀ t ∈ Set.Icc A B, HasDerivAt G' (f'' t) t := fun t ht => (hf' t ht).sub_const (n : ℝ)
  have hG'_cont : ContinuousOn G' (Set.Icc A B) := fun t ht =>
    (hG' t ht).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Set.Icc A B) := fun t ht =>
    (hG t ht).continuousAt.continuousWithinAt
  have hG'_ge2 : ∀ t ∈ Set.Icc A B, 2 ≤ |G' t| := fun t ht => by
    obtain ⟨hlo, hhi⟩ := hbounds t ht
    rcases hn with hle | hge
    · have hfl : (⌊α⌋ : ℝ) ≤ α := Int.floor_le α
      have hn2 : (n : ℝ) ≤ (⌊α⌋ : ℝ) - 2 := by exact_mod_cast hle
      have hpos : 2 ≤ G' t := by dsimp only [G']; linarith
      exact hpos.trans (le_abs_self _)
    · have hcl : β ≤ (⌈β⌉ : ℝ) := Int.le_ceil β
      have hn2 : (⌈β⌉ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hge
      have hneg : G' t ≤ -2 := by dsimp only [G']; linarith
      calc (2 : ℝ) ≤ -G' t := by linarith
        _ ≤ |G' t| := neg_le_abs _
  have hG'_real_ne : ∀ t ∈ Set.Icc A B, G' t ≠ 0 := fun t ht h0 => by
    have := hG'_ge2 t ht
    rw [h0, abs_zero] at this
    linarith
  have hG'_ne : ∀ t ∈ Set.Icc A B, (G' t : ℂ) ≠ 0 := fun t ht =>
    Complex.ofReal_ne_zero.mpr (hG'_real_ne t ht)
  let κ : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hκ_ne : κ ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let u₁ : ℝ → ℂ := fun t => (χ t : ℂ) / (κ * (G' t : ℂ))
  let u₁' : ℝ → ℂ := fun t =>
    ((χ' t : ℂ) * (G' t : ℂ) - (χ t : ℂ) * (f'' t : ℂ)) / (κ * (G' t : ℂ) ^ 2)
  let v : ℝ → ℂ := fun t => smVD_vdcE (G t)
  let v' : ℝ → ℂ := fun t => κ * (G' t : ℂ) * v t
  have hu₁ : ∀ t ∈ Set.uIcc A B, HasDerivAt u₁ (u₁' t) t := fun t ht => by
    rw [Set.uIcc_of_le hAB] at ht
    have hnum : HasDerivAt (fun x => (χ x : ℂ)) (χ' t : ℂ) t :=
      (smVD_hasDerivAt_vdcBump a b t).ofReal_comp
    have hden : HasDerivAt (fun x => κ * (G' x : ℂ)) (κ * (f'' t : ℂ)) t :=
      (hG' t ht).ofReal_comp.const_mul κ
    have hden_ne : κ * (G' t : ℂ) ≠ 0 := mul_ne_zero hκ_ne (hG'_ne t ht)
    convert hnum.div hden hden_ne using 1
    dsimp only [u₁']
    field_simp [hκ_ne, hG'_ne t ht]
  have hv : ∀ t ∈ Set.uIcc A B, HasDerivAt v (v' t) t := fun t ht => by
    rw [Set.uIcc_of_le hAB] at ht
    have h1 : HasDerivAt (fun x => κ * (G x : ℂ)) (κ * (G' t : ℂ)) t :=
      (hG t ht).ofReal_comp.const_mul κ
    have hv_eq : v = fun x => Complex.exp (κ * (G x : ℂ)) :=
      funext fun x => congrArg Complex.exp (by dsimp only [κ]; ring)
    rw [hv_eq]
    convert h1.cexp using 1
    dsimp only [v']
    rw [hv_eq]
    dsimp only
    ring
  have hv_cont : ContinuousOn v (Set.Icc A B) :=
    Complex.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hGc)).mul continuousOn_const)
  have hu₁' : IntervalIntegrable u₁' volume A B := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAB]
    refine ContinuousOn.integrableOn_Icc ?_
    have hc1 : ContinuousOn (fun t => (χ t : ℂ)) (Set.Icc A B) :=
      Complex.continuous_ofReal.comp_continuousOn (continuous_vdcBump a b).continuousOn
    have hc2 : ContinuousOn (fun t => (χ' t : ℂ)) (Set.Icc A B) :=
      Complex.continuous_ofReal.comp_continuousOn (smVD_continuous_vdcBumpDeriv a b).continuousOn
    have hG'c : ContinuousOn (fun t => (G' t : ℂ)) (Set.Icc A B) :=
      Complex.continuous_ofReal.comp_continuousOn hG'_cont
    have hf''c : ContinuousOn (fun t => (f'' t : ℂ)) (Set.Icc A B) :=
      Complex.continuous_ofReal.comp_continuousOn hf''_cont
    have hnum : ContinuousOn (fun t => (χ' t : ℂ) * (G' t : ℂ) - (χ t : ℂ) * (f'' t : ℂ)) (Set.Icc A B) :=
      (hc2.mul hG'c).sub (hc1.mul hf''c)
    have hden : ContinuousOn (fun t => κ * (G' t : ℂ) ^ 2) (Set.Icc A B) :=
      continuousOn_const.mul (hG'c.pow 2)
    exact hnum.div hden fun t ht => mul_ne_zero hκ_ne (pow_ne_zero 2 (hG'_ne t ht))
  have hv' : IntervalIntegrable v' volume A B := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAB]
    refine ContinuousOn.integrableOn_Icc ?_
    exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hG'_cont)).mul hv_cont
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu₁ hv hu₁' hv'
  have hu₁A : u₁ A = 0 := by
    dsimp only [u₁, χ, A]; rw [hχ_end.1, Complex.ofReal_zero, zero_div]
  have hu₁B : u₁ B = 0 := by
    dsimp only [u₁, χ, B]; rw [hχ_end.2, Complex.ofReal_zero, zero_div]
  have hlhs1 : ∫ t in A..B, u₁ t * v' t = ∫ t in A..B, (χ t : ℂ) * v t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hAB] at ht
    dsimp only [u₁, v']
    field_simp [hκ_ne, hG'_ne t ht]
  rw [hlhs1, hu₁A, hu₁B, zero_mul, zero_mul, sub_zero, zero_sub] at hibp1
  let u₂ : ℝ → ℂ := fun t => (χ' t : ℂ) / (κ ^ 2 * (G' t : ℂ) ^ 2)
  let u₂' : ℝ → ℂ := fun t =>
    ((χ'' t : ℂ) * (G' t : ℂ) - 2 * (χ' t : ℂ) * (f'' t : ℂ)) / (κ ^ 2 * (G' t : ℂ) ^ 3)
  have hu₂ : ∀ t ∈ Set.uIcc A B, HasDerivAt u₂ (u₂' t) t := fun t ht => by
    rw [Set.uIcc_of_le hAB] at ht
    have hnum : HasDerivAt (fun x => (χ' x : ℂ)) (χ'' t : ℂ) t :=
      (smVD_hasDerivAt_vdcBumpDeriv a b t).ofReal_comp
    have hden : HasDerivAt (fun x => κ ^ 2 * (G' x : ℂ) ^ 2)
        (κ ^ 2 * (2 * (G' t : ℂ) * (f'' t : ℂ))) t := by
      have hp := (hG' t ht).ofReal_comp.pow 2
      convert hp.const_mul (κ ^ 2) using 1
      ring
    have hden_ne : κ ^ 2 * (G' t : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hκ_ne) (pow_ne_zero 2 (hG'_ne t ht))
    convert hnum.div hden hden_ne using 1
    dsimp only [u₂']
    field_simp [hκ_ne, hG'_ne t ht]
  have hu₂' : IntervalIntegrable u₂' volume A B := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAB]
    refine ContinuousOn.integrableOn_Icc ?_
    have hc2 : ContinuousOn (fun t => (χ' t : ℂ)) (Set.Icc A B) :=
      Complex.continuous_ofReal.comp_continuousOn (smVD_continuous_vdcBumpDeriv a b).continuousOn
    have hc3 : ContinuousOn (fun t => (χ'' t : ℂ)) (Set.Icc A B) :=
      Complex.continuous_ofReal.comp_continuousOn (smVD_continuous_vdcBumpDeriv2 a b).continuousOn
    have hG'c : ContinuousOn (fun t => (G' t : ℂ)) (Set.Icc A B) :=
      Complex.continuous_ofReal.comp_continuousOn hG'_cont
    have hf''c : ContinuousOn (fun t => (f'' t : ℂ)) (Set.Icc A B) :=
      Complex.continuous_ofReal.comp_continuousOn hf''_cont
    have hnum : ContinuousOn (fun t => (χ'' t : ℂ) * (G' t : ℂ) - 2 * (χ' t : ℂ) * (f'' t : ℂ))
        (Set.Icc A B) :=
      (hc3.mul hG'c).sub ((continuousOn_const.mul hc2).mul hf''c)
    have hden : ContinuousOn (fun t => κ ^ 2 * (G' t : ℂ) ^ 3) (Set.Icc A B) :=
      continuousOn_const.mul (hG'c.pow 3)
    exact hnum.div hden fun t ht => mul_ne_zero (pow_ne_zero 2 hκ_ne) (pow_ne_zero 3 (hG'_ne t ht))
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu₂ hv hu₂' hv'
  have hu₂A : u₂ A = 0 := by
    dsimp only [u₂, χ', A]; rw [hχ'_end.1, Complex.ofReal_zero, zero_div]
  have hu₂B : u₂ B = 0 := by
    dsimp only [u₂, χ', B]; rw [hχ'_end.2, Complex.ofReal_zero, zero_div]
  have hlhs2 : ∫ t in A..B, u₂ t * v' t =
      ∫ t in A..B, ((χ' t : ℂ) / (κ * (G' t : ℂ))) * v t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hAB] at ht
    dsimp only [u₂, v']
    field_simp [hκ_ne, hG'_ne t ht]
  rw [hlhs2, hu₂A, hu₂B, zero_mul, zero_mul, sub_zero, zero_sub] at hibp2
  let term1 : ℝ → ℂ := fun t => ((χ' t : ℂ) / (κ * (G' t : ℂ))) * v t
  let term2 : ℝ → ℂ := fun t => -(((χ t : ℂ) * (f'' t : ℂ)) / (κ * (G' t : ℂ) ^ 2) * v t)
  have hsplit_u1 : ∀ t ∈ Set.Icc A B, u₁' t * v t = term1 t + term2 t := fun t ht => by
    dsimp only [u₁', term1, term2]
    field_simp [hκ_ne, hG'_ne t ht]
    ring
  have ht1_int : IntervalIntegrable term1 volume A B := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAB]
    refine ContinuousOn.integrableOn_Icc ?_
    have hc2 := (smVD_continuous_vdcBumpDeriv a b).continuousOn (s := Set.Icc A B)
    exact ((Complex.continuous_ofReal.comp_continuousOn hc2).div
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hG'_cont))
      fun t ht => mul_ne_zero hκ_ne (hG'_ne t ht)).mul hv_cont
  have ht2_int : IntervalIntegrable term2 volume A B := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAB]
    refine ContinuousOn.integrableOn_Icc ?_
    have hc1 := (continuous_vdcBump a b).continuousOn (s := Set.Icc A B)
    exact (((Complex.continuous_ofReal.comp_continuousOn hc1).mul
      (Complex.continuous_ofReal.comp_continuousOn hf''_cont)).div
      (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hG'_cont).pow 2))
      fun t ht => mul_ne_zero hκ_ne (pow_ne_zero 2 (hG'_ne t ht))).mul hv_cont |>.neg
  have hmain_eq :
      ∫ t in A..B, (χ t : ℂ) * v t =
        (∫ t in A..B, u₂' t * v t) +
          ∫ t in A..B, ((χ t : ℂ) * (f'' t : ℂ)) / (κ * (G' t : ℂ) ^ 2) * v t := by
    have hcongr : ∫ t in A..B, u₁' t * v t = ∫ t in A..B, (term1 t + term2 t) :=
      intervalIntegral.integral_congr fun t ht => hsplit_u1 t (Set.uIcc_of_le hAB ▸ ht)
    have hsplit_int : ∫ t in A..B, u₁' t * v t =
        (∫ t in A..B, term1 t) + ∫ t in A..B, term2 t := by
      rw [hcongr, intervalIntegral.integral_add ht1_int ht2_int]
    rw [hibp1, hsplit_int, neg_add, hibp2]
    have hneg_t2 : -(∫ t in A..B, term2 t) =
        ∫ t in A..B, ((χ t : ℂ) * (f'' t : ℂ)) / (κ * (G' t : ℂ) ^ 2) * v t := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => by dsimp only [term2]; ring
    rw [hneg_t2]
    ring
  let g1 : ℝ → ℂ := fun t => ((χ'' t : ℂ) / (κ ^ 2 * (G' t : ℂ) ^ 2)) * v t
  let g2 : ℝ → ℂ := fun t => -((2 * (χ' t : ℂ) * (f'' t : ℂ)) / (κ ^ 2 * (G' t : ℂ) ^ 3) * v t)
  have hu₂'_split : ∀ t ∈ Set.Icc A B, u₂' t * v t = g1 t + g2 t := fun t ht => by
    dsimp only [u₂', g1, g2]
    have hgne : (G' t : ℂ) ≠ 0 := hG'_ne t ht
    field_simp [hκ_ne, hgne]
    ring
  have hg1_cont : ContinuousOn g1 (Set.Icc A B) := by
    have hc3 := (smVD_continuous_vdcBumpDeriv2 a b).continuousOn (s := Set.Icc A B)
    exact ((Complex.continuous_ofReal.comp_continuousOn hc3).div
      (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hG'_cont).pow 2))
      fun t ht => mul_ne_zero (pow_ne_zero 2 hκ_ne) (pow_ne_zero 2 (hG'_ne t ht))).mul hv_cont
  have hg2_cont : ContinuousOn g2 (Set.Icc A B) := by
    have hc2 := (smVD_continuous_vdcBumpDeriv a b).continuousOn (s := Set.Icc A B)
    exact (((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hc2)).mul
      (Complex.continuous_ofReal.comp_continuousOn hf''_cont)).div
      (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hG'_cont).pow 3))
      fun t ht => mul_ne_zero (pow_ne_zero 2 hκ_ne) (pow_ne_zero 3 (hG'_ne t ht))).mul hv_cont |>.neg
  have hg1_int : IntervalIntegrable g1 volume A B :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hAB).mpr hg1_cont.integrableOn_Icc
  have hg2_int : IntervalIntegrable g2 volume A B :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hAB).mpr hg2_cont.integrableOn_Icc
  have hu₂'_eq : ∫ t in A..B, u₂' t * v t = (∫ t in A..B, g1 t) + ∫ t in A..B, g2 t := by
    rw [← intervalIntegral.integral_add hg1_int hg2_int]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hAB] at ht
    exact hu₂'_split t ht
  have hκ_norm : ‖κ‖ = 2 * Real.pi := by
    dsimp only [κ]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  have hκ_sq : 36 ≤ ‖κ‖ ^ 2 := by
    have : 6 ≤ ‖κ‖ := by linarith [Real.pi_gt_three, hκ_norm]
    nlinarith
  let mdist : ℝ := if ⌈β⌉ + 2 ≤ n then (n : ℝ) - ⌈β⌉ else (⌊α⌋ : ℝ) - n
  have hmdist_ge2 : 2 ≤ mdist := by
    dsimp only [mdist]
    split_ifs with hge
    · exact_mod_cast (by omega : (2 : ℤ) ≤ n - ⌈β⌉)
    · have hle : n ≤ ⌊α⌋ - 2 := hn.resolve_right hge
      exact_mod_cast (by omega : (2 : ℤ) ≤ ⌊α⌋ - n)
  have hm_le_G' : ∀ t ∈ Set.Icc A B, mdist ≤ |G' t| := fun t ht => by
    obtain ⟨hlo, hhi⟩ := hbounds t ht
    dsimp only [mdist, G']
    split_ifs with hge
    · have hcl : β ≤ (⌈β⌉ : ℝ) := Int.le_ceil β
      have hneg : f' t - n ≤ -((n : ℝ) - ⌈β⌉) := by linarith
      calc (n : ℝ) - ⌈β⌉ ≤ -(f' t - n) := by linarith
        _ ≤ |f' t - n| := neg_le_abs _
    · have hfl : (⌊α⌋ : ℝ) ≤ α := Int.floor_le α
      have hpos : (⌊α⌋ : ℝ) - n ≤ f' t - n := by linarith
      exact hpos.trans (le_abs_self _)
  have hg1_bd : ‖∫ t in A..B, g1 t‖ ≤ 5 / mdist ^ 2 := by
    let bound1 : ℝ → ℝ := fun t => |χ'' t| / (36 * mdist ^ 2)
    have hb1_cont : Continuous bound1 := by
      have hc3 := smVD_continuous_vdcBumpDeriv2 a b
      unfold bound1
      fun_prop
    have hnorm_le : ‖∫ t in A..B, g1 t‖ ≤ ∫ t in A..B, bound1 t := by
      calc ‖∫ t in A..B, g1 t‖ ≤ ∫ t in A..B, ‖g1 t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hAB
        _ ≤ ∫ t in A..B, bound1 t := by
            refine intervalIntegral.integral_mono_on hAB hg1_int.norm
              (hb1_cont.intervalIntegrable A B) fun t ht => ?_
            have hvt : ‖v t‖ = 1 := smVD_norm_vdcE (G t)
            have hg1_norm : ‖g1 t‖ = |χ'' t| / (‖κ‖ ^ 2 * |G' t| ^ 2) := by
              dsimp only [g1]
              rw [norm_mul, hvt, mul_one, norm_div, norm_mul, norm_pow, norm_pow,
                Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
            rw [hg1_norm]
            dsimp only [bound1]
            have hm_sq : mdist ^ 2 ≤ |G' t| ^ 2 :=
              pow_le_pow_left₀ (by linarith) (hm_le_G' t ht) 2
            have hden : 36 * mdist ^ 2 ≤ ‖κ‖ ^ 2 * |G' t| ^ 2 :=
              mul_le_mul hκ_sq hm_sq (by positivity) (by positivity)
            exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (by norm_num) (pow_pos (by linarith [hmdist_ge2]) 2)) hden
    let A₁ : ℝ := (a : ℝ) + 3 / 4
    let B₁ : ℝ := (b : ℝ) + 1 / 4
    have hAA₁ : A ≤ A₁ := by dsimp only [A, A₁]; linarith
    have hA₁B₁ : A₁ ≤ B₁ := by dsimp only [A₁, B₁]; linarith
    have hB₁B : B₁ ≤ B := by dsimp only [B₁, B]; linarith
    have hsplit_int : ∫ t in A..B, bound1 t =
        (∫ t in A..A₁, bound1 t) + (∫ t in A₁..B₁, bound1 t) + ∫ t in B₁..B, bound1 t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hb1_cont.intervalIntegrable A B₁) (hb1_cont.intervalIntegrable B₁ B),
        ← intervalIntegral.integral_add_adjacent_intervals
        (hb1_cont.intervalIntegrable A A₁) (hb1_cont.intervalIntegrable A₁ B₁)]
    have hint_mid : ∫ t in A₁..B₁, bound1 t = 0 := by
      have hz : ∀ t ∈ Set.uIcc A₁ B₁, bound1 t = 0 := fun t ht => by
        rw [Set.uIcc_of_le hA₁B₁] at ht
        dsimp only [bound1]
        rw [show χ'' t = 0 from (hχ_mid t ht).2, abs_zero, zero_div]
      rw [intervalIntegral.integral_congr hz]
      simp
    have hint_L : ∫ t in A..A₁, bound1 t ≤ (1 / 2) * (160 / (36 * mdist ^ 2)) := by
      calc ∫ t in A..A₁, bound1 t
          ≤ ∫ _t in A..A₁, (160 / (36 * mdist ^ 2) : ℝ) := by
            refine intervalIntegral.integral_mono_on hAA₁ (hb1_cont.intervalIntegrable A A₁)
              intervalIntegrable_const fun t _ => ?_
            exact div_le_div_of_nonneg_right ((smVD_vdcBump_props hab).2.2.2.2.2.2.2 t) (by positivity)
        _ = (A₁ - A) * (160 / (36 * mdist ^ 2)) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ = (1 / 2) * (160 / (36 * mdist ^ 2)) := by dsimp only [A, A₁]; ring
    have hint_R : ∫ t in B₁..B, bound1 t ≤ (1 / 2) * (160 / (36 * mdist ^ 2)) := by
      calc ∫ t in B₁..B, bound1 t
          ≤ ∫ _t in B₁..B, (160 / (36 * mdist ^ 2) : ℝ) := by
            refine intervalIntegral.integral_mono_on hB₁B (hb1_cont.intervalIntegrable B₁ B)
              intervalIntegrable_const fun t _ => ?_
            exact div_le_div_of_nonneg_right ((smVD_vdcBump_props hab).2.2.2.2.2.2.2 t) (by positivity)
        _ = (B - B₁) * (160 / (36 * mdist ^ 2)) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ = (1 / 2) * (160 / (36 * mdist ^ 2)) := by dsimp only [B₁, B]; ring
    calc ‖∫ t in A..B, g1 t‖ ≤ ∫ t in A..B, bound1 t := hnorm_le
      _ = (∫ t in A..A₁, bound1 t) + 0 + ∫ t in B₁..B, bound1 t := by rw [hsplit_int, hint_mid]
      _ ≤ (1 / 2) * (160 / (36 * mdist ^ 2)) + 0 + (1 / 2) * (160 / (36 * mdist ^ 2)) := by
          linarith [hint_L, hint_R]
      _ = 160 / (36 * mdist ^ 2) := by ring
      _ ≤ 5 / mdist ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg mdist]
  let recFun : ℝ → ℝ := fun t => |f'' t| / G' t ^ 2
  have hrec_cont : ContinuousOn recFun (Set.Icc A B) := by
    refine ContinuousOn.div hf''_cont.abs (hG'_cont.pow 2) fun t ht => ?_
    exact pow_ne_zero 2 (hG'_real_ne t ht)
  have hrec_int : IntervalIntegrable recFun volume A B :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hAB).mpr hrec_cont.integrableOn_Icc
  have hrec_bd : ∫ t in A..B, recFun t ≤
      (if ⌈β⌉ + 2 ≤ n then 1 / ((n : ℝ) - β) - 1 / ((n : ℝ) - α)
      else 1 / (α - (n : ℝ)) - 1 / (β - (n : ℝ))) := by
    have hftc : ∫ t in A..B, f'' t / G' t ^ 2 = (G' A)⁻¹ - (G' B)⁻¹ := by
      have hderiv : ∀ t ∈ Set.uIcc A B, HasDerivAt (fun x => -(G' x)⁻¹) (f'' t / G' t ^ 2) t := by
        intro t ht
        rw [Set.uIcc_of_le hAB] at ht
        convert ((hG' t ht).inv (hG'_real_ne t ht)).neg using 1; simp [div_eq_mul_inv]
      have hint : IntervalIntegrable (fun t => f'' t / G' t ^ 2) volume A B := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAB]
        exact (hf''_cont.div (hG'_cont.pow 2) fun t ht => pow_ne_zero 2 (hG'_real_ne t ht)).integrableOn_Icc
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      ring
    have habs_int : ∫ t in A..B, recFun t = |(G' A)⁻¹ - (G' B)⁻¹| := by
      rcases hmono with hpos | hneg
      · have hcongr : ∫ t in A..B, recFun t = ∫ t in A..B, f'' t / G' t ^ 2 := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le hAB] at ht
          simp only [recFun, abs_of_nonneg (hpos t ht)]
        rw [hcongr, hftc]
        have hnonneg : 0 ≤ (G' A)⁻¹ - (G' B)⁻¹ := by
          rw [← hftc]
          refine intervalIntegral.integral_nonneg hAB fun t ht => ?_
          exact div_nonneg (hpos t ht) (sq_nonneg _)
        exact (abs_of_nonneg hnonneg).symm
      · have hcongr : ∫ t in A..B, recFun t = -(∫ t in A..B, f'' t / G' t ^ 2) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le hAB] at ht
          simp only [recFun, abs_of_nonpos (hneg t ht), neg_div]
        rw [hcongr, hftc]
        have hnonpos : (G' A)⁻¹ - (G' B)⁻¹ ≤ 0 := by
          rw [← hftc]
          rw [← neg_nonneg, ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_nonneg hAB fun t ht => ?_
          exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (hneg t ht) (sq_nonneg _))
        exact (abs_of_nonpos hnonpos).symm
    rw [habs_int]
    have hA_bd := hbounds A (Set.left_mem_Icc.mpr hAB)
    have hB_bd := hbounds B (Set.right_mem_Icc.mpr hAB)
    split_ifs with hge
    · have hcl : β ≤ (⌈β⌉ : ℝ) := Int.le_ceil β
      have hnβ : 1 ≤ (n : ℝ) - β := by
        have : (⌈β⌉ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hge
        linarith
      have hnα : (n : ℝ) - β ≤ (n : ℝ) - α := by linarith
      have hnegA : -(G' A)⁻¹ = 1 / ((n : ℝ) - f' A) := by
        rw [show G' A = -((n : ℝ) - f' A) by dsimp only [G']; ring, inv_neg, neg_neg, one_div]
      have hnegB : -(G' B)⁻¹ = 1 / ((n : ℝ) - f' B) := by
        rw [show G' B = -((n : ℝ) - f' B) by dsimp only [G']; ring, inv_neg, neg_neg, one_div]
      rw [show |(G' A)⁻¹ - (G' B)⁻¹| = |(-(G' A)⁻¹) - (-(G' B)⁻¹)| by
        rw [← abs_neg]; ring_nf, hnegA, hnegB]
      have hA_int : 1 / ((n : ℝ) - α) ≤ 1 / ((n : ℝ) - f' A) ∧
          1 / ((n : ℝ) - f' A) ≤ 1 / ((n : ℝ) - β) :=
        ⟨div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith),
          div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)⟩
      have hB_int : 1 / ((n : ℝ) - α) ≤ 1 / ((n : ℝ) - f' B) ∧
          1 / ((n : ℝ) - f' B) ≤ 1 / ((n : ℝ) - β) :=
        ⟨div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith),
          div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hle : n ≤ ⌊α⌋ - 2 := hn.resolve_right hge
      have hfl : (⌊α⌋ : ℝ) ≤ α := Int.floor_le α
      have hαn : 1 ≤ α - (n : ℝ) := by
        have : (n : ℝ) ≤ (⌊α⌋ : ℝ) - 2 := by exact_mod_cast hle
        linarith
      have hA_int : 1 / (β - (n : ℝ)) ≤ (G' A)⁻¹ ∧ (G' A)⁻¹ ≤ 1 / (α - (n : ℝ)) := by
        rw [one_div, one_div]
        exact ⟨inv_anti₀ (by linarith) (by dsimp only [G']; linarith),
          inv_anti₀ (by linarith) (by dsimp only [G']; linarith)⟩
      have hB_int : 1 / (β - (n : ℝ)) ≤ (G' B)⁻¹ ∧ (G' B)⁻¹ ≤ 1 / (α - (n : ℝ)) := by
        rw [one_div, one_div]
        exact ⟨inv_anti₀ (by linarith) (by dsimp only [G']; linarith),
          inv_anti₀ (by linarith) (by dsimp only [G']; linarith)⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hg2_bd : ‖∫ t in A..B, g2 t‖ ≤ (1 / 2) * ∫ t in A..B, recFun t := by
    calc ‖∫ t in A..B, g2 t‖ ≤ ∫ t in A..B, ‖g2 t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hAB
      _ ≤ ∫ t in A..B, (1 / 2) * recFun t := by
          refine intervalIntegral.integral_mono_on hAB hg2_int.norm (hrec_int.const_mul (1 / 2))
            fun t ht => ?_
          have hvt : ‖v t‖ = 1 := smVD_norm_vdcE (G t)
          have hg2_norm : ‖g2 t‖ = 2 * |χ' t| * |f'' t| / (‖κ‖ ^ 2 * |G' t| ^ 3) := by
            dsimp only [g2]
            rw [norm_neg, norm_mul, hvt, mul_one, norm_div, norm_mul, norm_mul,
              Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          rw [hg2_norm]
          dsimp only [recFun]
          rw [← sq_abs (G' t)]
          have hχ'4 : |χ' t| ≤ 4 := hχ'_bd t
          have hG2 : 2 ≤ |G' t| := hG'_ge2 t ht
          have hden_ge : 16 * |G' t| ^ 2 ≤ ‖κ‖ ^ 2 * |G' t| ^ 3 := by
            have h1 : 16 ≤ ‖κ‖ ^ 2 * |G' t| := by nlinarith [hκ_sq, hG2]
            calc 16 * |G' t| ^ 2 ≤ (‖κ‖ ^ 2 * |G' t|) * |G' t| ^ 2 :=
                  mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
              _ = ‖κ‖ ^ 2 * |G' t| ^ 3 := by ring
          have hnum_le : 2 * |χ' t| * |f'' t| ≤ 8 * |f'' t| := by
            have : 0 ≤ |f'' t| := abs_nonneg _
            nlinarith
          calc 2 * |χ' t| * |f'' t| / (‖κ‖ ^ 2 * |G' t| ^ 3)
              ≤ 8 * |f'' t| / (‖κ‖ ^ 2 * |G' t| ^ 3) :=
                div_le_div_of_nonneg_right hnum_le (by positivity)
            _ ≤ 8 * |f'' t| / (16 * |G' t| ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
            _ = (1 / 2) * (|f'' t| / |G' t| ^ 2) := by ring
      _ = (1 / 2) * ∫ t in A..B, recFun t := intervalIntegral.integral_const_mul _ _
  have ht2_bd : ‖∫ t in A..B, ((χ t : ℂ) * (f'' t : ℂ)) / (κ * (G' t : ℂ) ^ 2) * v t‖ ≤
      (1 / 2) * ∫ t in A..B, recFun t := by
    let h3 : ℝ → ℂ := fun t => ((χ t : ℂ) * (f'' t : ℂ)) / (κ * (G' t : ℂ) ^ 2) * v t
    have hh3_int : IntervalIntegrable h3 volume A B := by
      have : h3 = fun t => -term2 t := by ext t; dsimp only [h3, term2]; ring
      rw [this]
      exact ht2_int.neg
    calc ‖∫ t in A..B, h3 t‖ ≤ ∫ t in A..B, ‖h3 t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hAB
      _ ≤ ∫ t in A..B, (1 / 2) * recFun t := by
          refine intervalIntegral.integral_mono_on hAB hh3_int.norm (hrec_int.const_mul (1 / 2))
            fun t ht => ?_
          have hvt : ‖v t‖ = 1 := smVD_norm_vdcE (G t)
          have hh3_norm : ‖h3 t‖ = |χ t| * |f'' t| / (‖κ‖ * |G' t| ^ 2) := by
            dsimp only [h3]
            rw [norm_mul, hvt, mul_one, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, norm_mul, norm_pow, Complex.norm_real,
              Real.norm_eq_abs]
          rw [hh3_norm]
          dsimp only [recFun]
          rw [← sq_abs (G' t)]
          have hχ1 : |χ t| ≤ 1 := by
            rw [abs_of_nonneg (hχ_bd t).1]; exact (hχ_bd t).2
          have hκ2 : 2 ≤ ‖κ‖ := by linarith [Real.pi_gt_three, hκ_norm]
          calc |χ t| * |f'' t| / (‖κ‖ * |G' t| ^ 2)
              ≤ 1 * |f'' t| / (‖κ‖ * |G' t| ^ 2) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hχ1 (abs_nonneg _)) (by positivity)
            _ ≤ |f'' t| / (2 * |G' t| ^ 2) := by
                rw [one_mul]
                exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (by norm_num) (pow_pos (by linarith [hmdist_ge2, hm_le_G' t ht]) 2))
                  (mul_le_mul_of_nonneg_right hκ2 (sq_nonneg _))
            _ = (1 / 2) * (|f'' t| / |G' t| ^ 2) := by ring
      _ = (1 / 2) * ∫ t in A..B, recFun t := intervalIntegral.integral_const_mul _ _
  calc ‖∫ t in A..B, (χ t : ℂ) * smVD_vdcE (f t - (n : ℝ) * t)‖
      = ‖(∫ t in A..B, g1 t) + (∫ t in A..B, g2 t) +
          ∫ t in A..B, ((χ t : ℂ) * (f'' t : ℂ)) / (κ * (G' t : ℂ) ^ 2) * v t‖ := by
          rw [hmain_eq, hu₂'_eq]
    _ ≤ ‖(∫ t in A..B, g1 t) + (∫ t in A..B, g2 t)‖ +
          ‖∫ t in A..B, ((χ t : ℂ) * (f'' t : ℂ)) / (κ * (G' t : ℂ) ^ 2) * v t‖ := norm_add_le _ _
    _ ≤ (‖∫ t in A..B, g1 t‖ + ‖∫ t in A..B, g2 t‖) +
          ‖∫ t in A..B, ((χ t : ℂ) * (f'' t : ℂ)) / (κ * (G' t : ℂ) ^ 2) * v t‖ :=
        id <| add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 5 / mdist ^ 2 + ((1 / 2) * ∫ t in A..B, recFun t) + (1 / 2) * ∫ t in A..B, recFun t :=
        id <| add_le_add (add_le_add hg1_bd hg2_bd) ht2_bd
    _ = 5 / mdist ^ 2 + ∫ t in A..B, recFun t := by ring
    _ ≤ (if ⌈β⌉ + 2 ≤ n then
          5 / ((n : ℝ) - ⌈β⌉) ^ 2 + (1 / ((n : ℝ) - β) - 1 / ((n : ℝ) - α))
        else
          5 / ((⌊α⌋ : ℝ) - n) ^ 2 + (1 / (α - (n : ℝ)) - 1 / (β - (n : ℝ)))) := by
        dsimp only [mdist]
        split_ifs with hge <;> [simp only [hge, ↓reduceIte] at hrec_bd; simp only [hge, ↓reduceIte] at hrec_bd] <;> linarith

theorem vanDerCorput_B_poisson_reduction {a b : ℤ} (hab : a < b) {f f' f'' : ℝ → ℝ}
    {α β : ℝ} (hαβ : α ≤ β)
    (hf : ∀ t ∈ Set.Icc ((a : ℝ) + 1 / 4) ((b : ℝ) + 3 / 4), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc ((a : ℝ) + 1 / 4) ((b : ℝ) + 3 / 4), HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Set.Icc ((a : ℝ) + 1 / 4) ((b : ℝ) + 3 / 4)))
    (hmono : (∀ t ∈ Set.Icc ((a : ℝ) + 1 / 4) ((b : ℝ) + 3 / 4), 0 ≤ f'' t) ∨
      (∀ t ∈ Set.Icc ((a : ℝ) + 1 / 4) ((b : ℝ) + 3 / 4), f'' t ≤ 0))
    (hbounds : ∀ t ∈ Set.Icc ((a : ℝ) + 1 / 4) ((b : ℝ) + 3 / 4), α ≤ f' t ∧ f' t ≤ β) :
    ‖∑ n ∈ Finset.Ioc a b, Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I) -
      ∑ n ∈ Finset.Icc (⌊α⌋ - 1) (⌈β⌉ + 1),
        ∫ t in ((a : ℝ) + 1 / 4)..((b : ℝ) + 3 / 4),
          (vdcBump a b t : ℂ) *
            Complex.exp (2 * Real.pi * ((f t - (n : ℝ) * t : ℝ) : ℂ) * Complex.I)‖ ≤
      40 * (1 + Real.log (2 + (β - α))) := by
  let A : ℝ := (a : ℝ) + 1 / 4
  let B : ℝ := (b : ℝ) + 3 / 4
  have hab_R : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
  have hAB : A ≤ B := by dsimp only [A, B]; linarith
  let χ := vdcBump a b
  let χ' := smVD_vdcBumpDeriv a b
  obtain ⟨hsupp, hunit, hχ_bd, hχ'_bd, _, hχ_end, hχ'_end, _⟩ := smVD_vdcBump_props hab
  let F : ℝ → ℂ := fun t => if t ∈ Set.Icc A B then (χ t : ℂ) * smVD_vdcE (f t) else 0
  let F' : ℝ → ℂ := fun t =>
    if t ∈ Set.Icc A B then
      ((χ' t : ℂ) + (χ t : ℂ) * (2 * Real.pi * Complex.I * (f' t : ℂ))) * smVD_vdcE (f t)
    else 0
  have hf'_cont : ContinuousOn f' (Set.Icc A B) := fun t ht =>
    (hf' t ht).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f (Set.Icc A B) := fun t ht =>
    (hf t ht).continuousAt.continuousWithinAt
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (F' x) x := by
    intro x
    by_cases hx_in : x ∈ Set.Ioo A B
    · have hmem : Set.Ioo A B ∈ 𝓝 x := Ioo_mem_nhds hx_in.1 hx_in.2
      have hev : F =ᶠ[𝓝 x] fun t => (χ t : ℂ) * smVD_vdcE (f t) :=
        Filter.eventually_of_mem hmem fun t ht => by
          simp only [F, Set.Ioo_subset_Icc_self ht, ↓reduceIte]
      have hx_Icc : x ∈ Set.Icc A B := Set.Ioo_subset_Icc_self hx_in
      have hχd : HasDerivAt (fun t => (χ t : ℂ)) (χ' x : ℂ) x :=
        (smVD_hasDerivAt_vdcBump a b x).ofReal_comp
      have hed : HasDerivAt (fun t => smVD_vdcE (f t))
          ((2 * Real.pi * Complex.I * (f' x : ℂ)) * smVD_vdcE (f x)) x := by
        have hlin : HasDerivAt (fun t => 2 * Real.pi * (f t : ℂ) * Complex.I)
            (2 * Real.pi * Complex.I * (f' x : ℂ)) x := by
          have := ((hf x hx_Icc).ofReal_comp.const_mul (2 * (Real.pi : ℂ))).mul_const Complex.I
          convert this using 1; ring
        simpa [smVD_vdcE, mul_comm] using hlin.cexp
      have hprod := hχd.mul hed
      have hF'eq : F' x = (χ' x : ℂ) * smVD_vdcE (f x) +
          (χ x : ℂ) * ((2 * Real.pi * Complex.I * (f' x : ℂ)) * smVD_vdcE (f x)) := by
        simp only [F', hx_Icc, ↓reduceIte]; ring
      rw [hF'eq]
      exact hprod.congr_of_eventuallyEq hev
    · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx_in
      rcases hx_in with hle | hge
      · rcases lt_or_eq_of_le hle with hlt | rfl
        · have hF'x : F' x = 0 := by simp only [F', show x ∉ Set.Icc A B from fun hmem => hlt.not_ge hmem.1, ↓reduceIte]
          have hev : F =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht => by
              simp only [F, show t ∉ Set.Icc A B from fun hmem => (hmem.1.trans_lt ht).not_ge le_rfl, ↓reduceIte]
          rw [hF'x]
          exact (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev
        · have hFA : F A = 0 := by
            dsimp only [F, χ, A]; rw [hχ_end.1, Complex.ofReal_zero, zero_mul, ite_self]
          have hF'A : F' A = 0 := by
            dsimp only [F', χ, χ', A]
            rw [hχ_end.1, hχ'_end.1, Complex.ofReal_zero, zero_mul, add_zero, zero_mul, ite_self]
          rw [hF'A, hasDerivAt_iff_tendsto_slope_zero]
          refine squeeze_zero_norm (a := fun t => 128 * |t|) ?_ ?_
          · intro t
            by_cases hteq : t = 0
            · simp [hteq]
            · rw [hFA, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv]
              by_cases ht_mem : A + t ∈ Set.Icc A B
              · have hFt : ‖F (A + t)‖ = |χ (A + t)| := by
                  simp only [F, ht_mem, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                    smVD_norm_vdcE, mul_one]
                rw [hFt]
                have hbd := smVD_vdcBump_end_bound_left a b (A + t)
                have hsubA : (A + t) - ((a : ℝ) + 1 / 4) = t := by dsimp only [A]; ring
                rw [hsubA, ← sq_abs t] at hbd
                calc |t|⁻¹ * |χ (A + t)| ≤ |t|⁻¹ * (128 * |t| ^ 2) :=
                      mul_le_mul_of_nonneg_left hbd (by positivity)
                  _ = 128 * |t| := by
                      have hne : |t| ≠ 0 := abs_ne_zero.mpr hteq
                      field_simp [hne]
              · simp only [F, ht_mem, ↓reduceIte, norm_zero, mul_zero]; positivity
          · have htend : Filter.Tendsto (fun t : ℝ => 128 * |t|) (𝓝 (0 : ℝ)) (𝓝 (128 * |(0 : ℝ)|)) :=
              (continuous_const.mul continuous_abs).tendsto 0
            simp only [abs_zero, mul_zero] at htend
            exact htend.mono_left nhdsWithin_le_nhds
      · rcases lt_or_eq_of_le hge with hgt | rfl
        · have hF'x : F' x = 0 := by simp only [F', show x ∉ Set.Icc A B from fun hmem => hgt.not_ge hmem.2, ↓reduceIte]
          have hev : F =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht => by
              simp only [F, show t ∉ Set.Icc A B from fun hmem => (ht.trans_le hmem.2).not_ge le_rfl, ↓reduceIte]
          rw [hF'x]
          exact (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev
        · have hFB : F B = 0 := by
            dsimp only [F, χ, B]; rw [hχ_end.2, Complex.ofReal_zero, zero_mul, ite_self]
          have hF'B : F' B = 0 := by
            dsimp only [F', χ, χ', B]
            rw [hχ_end.2, hχ'_end.2, Complex.ofReal_zero, zero_mul, add_zero, zero_mul, ite_self]
          rw [hF'B, hasDerivAt_iff_tendsto_slope_zero]
          refine squeeze_zero_norm (a := fun t => 128 * |t|) ?_ ?_
          · intro t
            by_cases hteq : t = 0
            · simp [hteq]
            · rw [hFB, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv]
              by_cases ht_mem : B + t ∈ Set.Icc A B
              · have hFt : ‖F (B + t)‖ = |χ (B + t)| := by
                  simp only [F, ht_mem, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                    smVD_norm_vdcE, mul_one]
                rw [hFt]
                have hbd := smVD_vdcBump_end_bound_right a b (B + t)
                have hsubB : (B + t) - ((b : ℝ) + 3 / 4) = t := by dsimp only [B]; ring
                rw [hsubB, ← sq_abs t] at hbd
                calc |t|⁻¹ * |χ (B + t)| ≤ |t|⁻¹ * (128 * |t| ^ 2) :=
                      mul_le_mul_of_nonneg_left hbd (by positivity)
                  _ = 128 * |t| := by
                      have hne : |t| ≠ 0 := abs_ne_zero.mpr hteq
                      field_simp [hne]
              · simp only [F, ht_mem, ↓reduceIte, norm_zero, mul_zero]; positivity
          · have htend : Filter.Tendsto (fun t : ℝ => 128 * |t|) (𝓝 (0 : ℝ)) (𝓝 (128 * |(0 : ℝ)|)) :=
              (continuous_const.mul continuous_abs).tendsto 0
            simp only [abs_zero, mul_zero] at htend
            exact htend.mono_left nhdsWithin_le_nhds
  have hF'_cont : Continuous F' := by
    rw [continuous_iff_continuousAt]
    intro x
    let Mf' := max |α| |β|
    have hMf'_bd : ∀ t ∈ Set.Icc A B, |f' t| ≤ Mf' := fun t ht => by
      obtain ⟨hlo, hhi⟩ := hbounds t ht
      have hlo' : -Mf' ≤ α := by linarith [neg_le_abs α, le_max_left |α| |β|]
      exact abs_le.mpr ⟨hlo'.trans hlo, hhi.trans ((le_abs_self β).trans (le_max_right |α| |β|))⟩
    by_cases hx_in : x ∈ Set.Ioo A B
    · have hmem : Set.Ioo A B ∈ 𝓝 x := Ioo_mem_nhds hx_in.1 hx_in.2
      have hcon : ContinuousOn F' (Set.Ioo A B) := by
        have hsub : Set.Ioo A B ⊆ Set.Icc A B := Set.Ioo_subset_Icc_self
        have hev_on : ContinuousOn
            (fun t => ((χ' t : ℂ) + (χ t : ℂ) * (2 * Real.pi * Complex.I * (f' t : ℂ))) * smVD_vdcE (f t))
            (Set.Icc A B) := by
          have hc0 := (continuous_vdcBump a b).continuousOn (s := Set.Icc A B)
          have hc1 := (smVD_continuous_vdcBumpDeriv a b).continuousOn (s := Set.Icc A B)
          refine ((Complex.continuous_ofReal.comp_continuousOn hc1).add
            ((Complex.continuous_ofReal.comp_continuousOn hc0).mul
              (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hf'_cont)))).mul
            (Complex.continuous_exp.comp_continuousOn
              ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hf_cont)).mul
                continuousOn_const))
        refine (hev_on.mono hsub).congr fun t ht => ?_
        simp only [F', hsub ht, ↓reduceIte]
      exact hcon.continuousAt hmem
    · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx_in
      rcases hx_in with hle | hge
      · rcases lt_or_eq_of_le hle with hlt | rfl
        · have hev : F' =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht => by
              simp only [F', show t ∉ Set.Icc A B from fun hmem => (hmem.1.trans_lt ht).not_ge le_rfl, ↓reduceIte]
          exact continuousAt_const.congr hev.symm
        · have hF'A : F' A = 0 := by
            dsimp only [F', χ, χ', A]
            rw [hχ_end.1, hχ'_end.1, Complex.ofReal_zero, zero_mul, add_zero, zero_mul, ite_self]
          rw [ContinuousAt, hF'A]
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
            (g := fun t => |χ' t| + |χ t| * (2 * Real.pi * Mf'))
            (fun _ => norm_nonneg _) (fun t => ?_) ?_)
          · by_cases ht : t ∈ Set.Icc A B
            · have h1 : ‖F' t‖ ≤ |χ' t| + |χ t| * (2 * Real.pi * Mf') := by
                simp only [F', ht, ↓reduceIte, norm_mul, smVD_norm_vdcE, mul_one]
                refine (norm_add_le _ _).trans ?_
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, norm_mul, norm_mul,
                  Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
                  Complex.norm_real, Real.norm_eq_abs]
                gcongr
                exact hMf'_bd t ht
              exact h1
            · simp only [F', ht, ↓reduceIte, norm_zero]; positivity
          · have hcont_bd : Continuous fun t => |χ' t| + |χ t| * (2 * Real.pi * Mf') :=
              (continuous_abs.comp (smVD_continuous_vdcBumpDeriv a b)).add
                ((continuous_abs.comp (continuous_vdcBump a b)).mul continuous_const)
            have htend := hcont_bd.tendsto A
            dsimp only [χ, χ', A] at htend
            rw [hχ_end.1, hχ'_end.1, abs_zero, zero_mul, add_zero] at htend
            exact htend
      · rcases lt_or_eq_of_le hge with hgt | rfl
        · have hev : F' =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht => by
              simp only [F', show t ∉ Set.Icc A B from fun hmem => (ht.trans_le hmem.2).not_ge le_rfl, ↓reduceIte]
          exact continuousAt_const.congr hev.symm
        · have hF'B : F' B = 0 := by
            dsimp only [F', χ, χ', B]
            rw [hχ_end.2, hχ'_end.2, Complex.ofReal_zero, zero_mul, add_zero, zero_mul, ite_self]
          rw [ContinuousAt, hF'B]
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
            (g := fun t => |χ' t| + |χ t| * (2 * Real.pi * Mf'))
            (fun _ => norm_nonneg _) (fun t => ?_) ?_)
          · by_cases ht : t ∈ Set.Icc A B
            · have h1 : ‖F' t‖ ≤ |χ' t| + |χ t| * (2 * Real.pi * Mf') := by
                simp only [F', ht, ↓reduceIte, norm_mul, smVD_norm_vdcE, mul_one]
                refine (norm_add_le _ _).trans ?_
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, norm_mul, norm_mul,
                  Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
                  Complex.norm_real, Real.norm_eq_abs]
                gcongr
                exact hMf'_bd t ht
              exact h1
            · simp only [F', ht, ↓reduceIte, norm_zero]; positivity
          · have hcont_bd : Continuous fun t => |χ' t| + |χ t| * (2 * Real.pi * Mf') :=
              (continuous_abs.comp (smVD_continuous_vdcBumpDeriv a b)).add
                ((continuous_abs.comp (continuous_vdcBump a b)).mul continuous_const)
            have htend := hcont_bd.tendsto B
            dsimp only [χ, χ', B] at htend
            rw [hχ_end.2, hχ'_end.2, abs_zero, zero_mul, add_zero] at htend
            exact htend
  have hF_supp : ∀ t ∉ Set.Icc A B, F t = 0 := fun t ht => by simp only [F, ht, ↓reduceIte]
  have hps := poisson_summation_compactSupport_truncated_zero hAB hF_supp hF_deriv hF'_cont
  have hlhs_eq : ∑ n ∈ Finset.Icc ⌈A⌉ ⌊B⌋, F (n : ℝ) = ∑ n ∈ Finset.Ioc a b, smVD_vdcE (f (n : ℝ)) := by
    rw [show Finset.Icc ⌈A⌉ ⌊B⌋ = Finset.Ioc a b from smVD_vdcBump_int_mem_Ioc hab]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_Ioc] at hn
    have hn_R : (a : ℝ) + 1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ (b : ℝ) := ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩
    have hn_Icc : (n : ℝ) ∈ Set.Icc A B := ⟨by dsimp only [A]; linarith, by dsimp only [B]; linarith⟩
    have hn_mid : (n : ℝ) ∈ Set.Icc ((a : ℝ) + 3 / 4) ((b : ℝ) + 1 / 4) :=
      ⟨by linarith, by linarith⟩
    dsimp only [F, χ]
    simp only [hn_Icc, ↓reduceIte, hunit (n : ℝ) hn_mid, Complex.ofReal_one, one_mul]
  let I : ℤ → ℂ := fun n =>
    ∫ t in A..B, (χ t : ℂ) * smVD_vdcE (f t - (n : ℝ) * t)
  have hrhs_eq : ∀ n : ℤ,
      ∫ t in A..B, Complex.exp ((-2 * Real.pi * t * (n : ℝ) : ℝ) * Complex.I) * F t = I n := fun n => by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hAB] at ht
    simp only [F, ht, ↓reduceIte]
    have hexp : Complex.exp ((-2 * Real.pi * t * (n : ℝ) : ℝ) * Complex.I) * smVD_vdcE (f t) =
        smVD_vdcE (f t - (n : ℝ) * t) := by
      simp only [smVD_vdcE, Complex.ofReal_sub, Complex.ofReal_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [← hexp]; ring
  simp_rw [hlhs_eq, hrhs_eq] at hps
  let L : ℤ := ⌊α⌋ - 1
  let R : ℤ := ⌈β⌉ + 1
  let S : Finset ℤ := Finset.Icc L R
  have hfinite_tail : ∀ u : Finset {n : ℤ // n ∉ S},
      ∑ x ∈ u, ‖I x.1‖ ≤ 40 * (1 + Real.log (2 + (β - α))) := by
    intro u
    let uZ : Finset ℤ := u.image Subtype.val
    have hu_eq : ∑ x ∈ u, ‖I x.1‖ = ∑ n ∈ uZ, ‖I n‖ := by
      rw [Finset.sum_image]
      intro x₁ _ x₂ _ h; exact Subtype.ext h
    have huZ_disj : ∀ n ∈ uZ, n ≤ ⌊α⌋ - 2 ∨ ⌈β⌉ + 2 ≤ n := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨x, _, rfl⟩
      have hx : x.1 ∉ S := x.2
      simp only [S, L, R, Finset.mem_Icc, not_and_or, not_le] at hx
      omega
    let M₁ : ℕ := uZ.sup (fun n => Int.toNat (n - (⌈β⌉ + 1)))
    let M₂ : ℕ := uZ.sup (fun n => Int.toNat ((⌊α⌋ - 1) - n))
    let M := max M₁ M₂
    have hsub_uZ : uZ ⊆ Finset.Icc (R + 1) (R + M) ∪ Finset.Icc (L - M) (L - 1) := by
      intro n hn
      rcases huZ_disj n hn with hle | hge
      · refine Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
        · have h1 : Int.toNat ((⌊α⌋ - 1) - n) ≤ M₂ := Finset.le_sup (f := fun m => Int.toNat ((⌊α⌋ - 1) - m)) hn
          have h2 : (M₂ : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr (le_max_right _ _)
          dsimp only [L]; omega
        · dsimp only [L]; omega
      · refine Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
        · dsimp only [R]; omega
        · have h1 : Int.toNat (n - (⌈β⌉ + 1)) ≤ M₁ := Finset.le_sup (f := fun m => Int.toNat (m - (⌈β⌉ + 1))) hn
          have h2 : (M₁ : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr (le_max_left _ _)
          dsimp only [R]; omega
    let K : ℕ := Nat.ceil (β - α) + 1
    have hK : 1 ≤ K := by dsimp only [K]; omega
    have hαβ_K : β - α ≤ (K : ℝ) := by
      have h1 : β - α ≤ (Nat.ceil (β - α) : ℝ) := Nat.le_ceil _
      dsimp only [K]; push_cast; linarith
    have hsum_right : ∑ n ∈ Finset.Icc (R + 1) (R + M), ‖I n‖ ≤
        10 + (1 + Real.log (K : ℝ)) := by
      have hterm : ∑ n ∈ Finset.Icc (R + 1) (R + M), ‖I n‖ ≤
          ∑ j ∈ Finset.range M,
            (5 / (((j : ℝ) + 1) ^ 2) +
              (1 / (((⌈β⌉ : ℝ) + 2 - β) + (j : ℝ)) -
                1 / (((⌈β⌉ : ℝ) + 2 - β) + (j : ℝ) + (β - α)))) := by
        calc ∑ n ∈ Finset.Icc (R + 1) (R + M), ‖I n‖
            ≤ ∑ n ∈ Finset.Icc (R + 1) (R + M),
                (5 / ((n : ℝ) - ⌈β⌉) ^ 2 + (1 / ((n : ℝ) - β) - 1 / ((n : ℝ) - α))) := by
              refine Finset.sum_le_sum fun n hn => ?_
              simp only [Finset.mem_Icc, R] at hn
              have hge : ⌈β⌉ + 2 ≤ n := by omega
              have hbd := smVD_vdc_tail_integral_bound hab hαβ hf hf' hf''_cont hmono hbounds n (Or.inr hge)
              simp only [hge, ↓reduceIte] at hbd; exact hbd
          _ = ∑ j ∈ Finset.range M,
                (5 / (((⌈β⌉ : ℝ) + 2 + (j : ℝ) - ⌈β⌉) ^ 2) +
                  (1 / ((⌈β⌉ : ℝ) + 2 + (j : ℝ) - β) - 1 / ((⌈β⌉ : ℝ) + 2 + (j : ℝ) - α))) := by
              refine Finset.sum_bij (fun n _ => Int.toNat (n - (⌈β⌉ + 2))) ?_ ?_ ?_ ?_
              · intro n hn; simp only [Finset.mem_Icc, R] at hn; simp only [Finset.mem_range]; omega
              · intro n₁ hn₁ n₂ hn₂ heq
                simp only [Finset.mem_Icc, R] at hn₁ hn₂; omega
              · intro j hj
                simp only [Finset.mem_range] at hj
                refine ⟨⌈β⌉ + 2 + (j : ℤ), Finset.mem_Icc.mpr ⟨by dsimp only [R]; omega, by dsimp only [R]; omega⟩, by omega⟩
              · intro n hn
                simp only [Finset.mem_Icc, R] at hn
                have hcast : ((Int.toNat (n - (⌈β⌉ + 2)) : ℕ) : ℝ) = (n : ℝ) - (⌈β⌉ + 2) := by
                  have : (Int.toNat (n - (⌈β⌉ + 2)) : ℤ) = n - (⌈β⌉ + 2) := by omega
                  exact_mod_cast this
                have h5 : 5 / ((n : ℝ) - ⌈β⌉) ^ 2 =
                    5 / ((⌈β⌉ : ℝ) + 2 + ((n : ℝ) - (⌈β⌉ + 2)) - ⌈β⌉) ^ 2 := by
                  congr 1; congr 1; ring
                have h1a : 1 / ((n : ℝ) - β) =
                    1 / ((⌈β⌉ : ℝ) + 2 + ((n : ℝ) - (⌈β⌉ + 2)) - β) := by
                  congr 1; ring
                have h1b : 1 / ((n : ℝ) - α) =
                    1 / ((⌈β⌉ : ℝ) + 2 + ((n : ℝ) - (⌈β⌉ + 2)) - α) := by
                  congr 1; ring
                rw [← hcast] at h5 h1a h1b
                rw [h5, h1a, h1b]
          _ ≤ ∑ j ∈ Finset.range M,
                (5 / (((j : ℝ) + 1) ^ 2) +
                  (1 / (((⌈β⌉ : ℝ) + 2 - β) + (j : ℝ)) -
                    1 / (((⌈β⌉ : ℝ) + 2 - β) + (j : ℝ) + (β - α)))) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hsq : ((j : ℝ) + 1) ^ 2 ≤ ((⌈β⌉ : ℝ) + 2 + (j : ℝ) - ⌈β⌉) ^ 2 := by
                have heq : (⌈β⌉ : ℝ) + 2 + (j : ℝ) - ⌈β⌉ = (j : ℝ) + 2 := by ring
                rw [heq]; nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
              have hrec : 1 / ((⌈β⌉ : ℝ) + 2 + (j : ℝ) - β) - 1 / ((⌈β⌉ : ℝ) + 2 + (j : ℝ) - α) =
                  1 / (((⌈β⌉ : ℝ) + 2 - β) + (j : ℝ)) -
                    1 / (((⌈β⌉ : ℝ) + 2 - β) + (j : ℝ) + (β - α)) := by ring_nf
              rw [hrec]
              exact add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq) le_rfl
      rw [Finset.sum_add_distrib] at hterm
      have hsq_sum : ∑ j ∈ Finset.range M, 5 / ((j : ℝ) + 1) ^ 2 ≤ 10 := by
        have : ∑ j ∈ Finset.range M, 5 / ((j : ℝ) + 1) ^ 2 =
            5 * ∑ j ∈ Finset.range M, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this]
        linarith [smVD_vdc_sum_inv_sq_le M]
      have hR_ge1 : 1 ≤ (⌈β⌉ : ℝ) + 2 - β := by linarith [Int.le_ceil β]
      have hdiff_sum := smVD_vdc_sum_recips_diff_le ((⌈β⌉ : ℝ) + 2 - β) M K hK hR_ge1 α β hαβ hαβ_K
      linarith
    have hsum_left : ∑ n ∈ Finset.Icc (L - M) (L - 1), ‖I n‖ ≤
        10 + (1 + Real.log (K : ℝ)) := by
      have hterm : ∑ n ∈ Finset.Icc (L - M) (L - 1), ‖I n‖ ≤
          ∑ j ∈ Finset.range M,
            (5 / (((j : ℝ) + 1) ^ 2) +
              (1 / ((α - ((⌊α⌋ : ℝ) - 2)) + (j : ℝ)) -
                1 / ((α - ((⌊α⌋ : ℝ) - 2)) + (j : ℝ) + (β - α)))) := by
        calc ∑ n ∈ Finset.Icc (L - M) (L - 1), ‖I n‖
            ≤ ∑ n ∈ Finset.Icc (L - M) (L - 1),
                (5 / ((⌊α⌋ : ℝ) - n) ^ 2 + (1 / (α - (n : ℝ)) - 1 / (β - (n : ℝ)))) := by
              refine Finset.sum_le_sum fun n hn => ?_
              simp only [Finset.mem_Icc, L] at hn
              have hle : n ≤ ⌊α⌋ - 2 := by omega
              have hnot : ¬ ⌈β⌉ + 2 ≤ n := by
                have : ⌊α⌋ ≤ ⌈β⌉ := Int.floor_le_ceil α |>.trans (Int.ceil_mono hαβ)
                omega
              have hbd := smVD_vdc_tail_integral_bound hab hαβ hf hf' hf''_cont hmono hbounds n (Or.inl hle)
              simp only [hnot, ↓reduceIte] at hbd; exact hbd
          _ = ∑ j ∈ Finset.range M,
                (5 / (((⌊α⌋ : ℝ) - ((⌊α⌋ : ℝ) - 2 - (j : ℝ))) ^ 2) +
                  (1 / (α - ((⌊α⌋ : ℝ) - 2 - (j : ℝ))) - 1 / (β - ((⌊α⌋ : ℝ) - 2 - (j : ℝ))))) := by
              refine Finset.sum_bij (fun n _ => Int.toNat ((⌊α⌋ - 2) - n)) ?_ ?_ ?_ ?_
              · intro n hn; simp only [Finset.mem_Icc, L] at hn; simp only [Finset.mem_range]; omega
              · intro n₁ hn₁ n₂ hn₂ heq
                simp only [Finset.mem_Icc, L] at hn₁ hn₂; omega
              · intro j hj
                simp only [Finset.mem_range] at hj
                refine ⟨⌊α⌋ - 2 - (j : ℤ), Finset.mem_Icc.mpr ⟨by dsimp only [L]; omega, by dsimp only [L]; omega⟩, by omega⟩
              · intro n hn
                simp only [Finset.mem_Icc, L] at hn
                have hcast : ((Int.toNat ((⌊α⌋ - 2) - n) : ℕ) : ℝ) = ((⌊α⌋ : ℝ) - 2) - (n : ℝ) := by
                  have : (Int.toNat ((⌊α⌋ - 2) - n) : ℤ) = (⌊α⌋ - 2) - n := by omega
                  exact_mod_cast this
                have h5 : 5 / ((⌊α⌋ : ℝ) - n) ^ 2 =
                    5 / ((⌊α⌋ : ℝ) - ((⌊α⌋ : ℝ) - 2 - ((⌊α⌋ : ℝ) - 2 - n))) ^ 2 := by
                  congr 1; congr 1; ring
                have h1a : 1 / (α - (n : ℝ)) =
                    1 / (α - ((⌊α⌋ : ℝ) - 2 - ((⌊α⌋ : ℝ) - 2 - n))) := by
                  congr 1; ring
                have h1b : 1 / (β - (n : ℝ)) =
                    1 / (β - ((⌊α⌋ : ℝ) - 2 - ((⌊α⌋ : ℝ) - 2 - n))) := by
                  congr 1; ring
                rw [← hcast] at h5 h1a h1b
                rw [h5, h1a, h1b]
          _ ≤ ∑ j ∈ Finset.range M,
                (5 / (((j : ℝ) + 1) ^ 2) +
                  (1 / ((α - ((⌊α⌋ : ℝ) - 2)) + (j : ℝ)) -
                    1 / ((α - ((⌊α⌋ : ℝ) - 2)) + (j : ℝ) + (β - α)))) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hsq : ((j : ℝ) + 1) ^ 2 ≤ ((⌊α⌋ : ℝ) - ((⌊α⌋ : ℝ) - 2 - (j : ℝ))) ^ 2 := by
                have heq : (⌊α⌋ : ℝ) - ((⌊α⌋ : ℝ) - 2 - (j : ℝ)) = (j : ℝ) + 2 := by ring
                rw [heq]; nlinarith [show (0 : ℝ) ≤ (j : ℝ) by positivity]
              have hrec : 1 / (α - ((⌊α⌋ : ℝ) - 2 - (j : ℝ))) - 1 / (β - ((⌊α⌋ : ℝ) - 2 - (j : ℝ))) =
                  1 / ((α - ((⌊α⌋ : ℝ) - 2)) + (j : ℝ)) -
                    1 / ((α - ((⌊α⌋ : ℝ) - 2)) + (j : ℝ) + (β - α)) := by ring_nf
              rw [hrec]
              exact add_le_add (div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq) le_rfl
      rw [Finset.sum_add_distrib] at hterm
      have hsq_sum : ∑ j ∈ Finset.range M, 5 / ((j : ℝ) + 1) ^ 2 ≤ 10 := by
        have : ∑ j ∈ Finset.range M, 5 / ((j : ℝ) + 1) ^ 2 =
            5 * ∑ j ∈ Finset.range M, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this]
        linarith [smVD_vdc_sum_inv_sq_le M]
      have hR_ge1 : 1 ≤ α - ((⌊α⌋ : ℝ) - 2) := by linarith [Int.floor_le α]
      have hdiff_sum := smVD_vdc_sum_recips_diff_le (α - ((⌊α⌋ : ℝ) - 2)) M K hK hR_ge1 α β hαβ hαβ_K
      linarith
    have hlogK_le : Real.log (K : ℝ) ≤ Real.log (2 + (β - α)) := by
      refine Real.log_le_log (by positivity) ?_
      have hceil_lt : (Nat.ceil (β - α) : ℝ) < (β - α) + 1 := Nat.ceil_lt_add_one (by linarith)
      dsimp only [K]
      push_cast
      linarith
    have hlog_nonneg : 0 ≤ Real.log (2 + (β - α)) := Real.log_nonneg (by linarith)
    calc ∑ x ∈ u, ‖I x.1‖ = ∑ n ∈ uZ, ‖I n‖ := hu_eq
      _ ≤ ∑ n ∈ Finset.Icc (R + 1) (R + M) ∪ Finset.Icc (L - M) (L - 1), ‖I n‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_uZ (fun _ _ _ => norm_nonneg _)
      _ ≤ (∑ n ∈ Finset.Icc (R + 1) (R + M), ‖I n‖) +
            ∑ n ∈ Finset.Icc (L - M) (L - 1), ‖I n‖ := by
          have hui := Finset.sum_union_inter (s₁ := Finset.Icc (R + 1) (R + M))
            (s₂ := Finset.Icc (L - M) (L - 1)) (f := fun n => ‖I n‖)
          have hnn : 0 ≤ ∑ n ∈ Finset.Icc (R + 1) (R + M) ∩ Finset.Icc (L - M) (L - 1), ‖I n‖ :=
            Finset.sum_nonneg fun _ _ => norm_nonneg _
          linarith
      _ ≤ 22 + 2 * Real.log (K : ℝ) := by linarith [hsum_right, hsum_left]
      _ ≤ 40 * (1 + Real.log (2 + (β - α))) := by linarith
  have hsumm_compl_norm : Summable (fun x : {n : ℤ // n ∉ S} => ‖I x.1‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfinite_tail
  have htsum_compl_norm : ∑' x : {n : ℤ // n ∉ S}, ‖I x.1‖ ≤ 40 * (1 + Real.log (2 + (β - α))) :=
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hfinite_tail
  have hsumm_compl : Summable (fun x : {n : ℤ // n ∉ S} => I x.1) :=
    hsumm_compl_norm.of_norm
  have hsumm_S : Summable (fun x : {n : ℤ // n ∈ S} => I x.1) :=
    (S.finite_toSet).summable (f := I)
  have hsplit_tsum : ∑' n : ℤ, I n =
      (∑ n ∈ S, I n) + ∑' x : {n : ℤ // n ∉ S}, I x.1 := by
    have h1 := (Summable.tsum_add_tsum_compl (s := (S : Set ℤ)) (f := I) hsumm_S hsumm_compl).symm
    have h2 : ∑' x : {n : ℤ // n ∈ S}, I x.1 = ∑ n ∈ S, I n := Finset.tsum_subtype S I
    rw [← h2]
    exact h1
  have hdiff_eq : ∑ n ∈ Finset.Ioc a b, smVD_vdcE (f (n : ℝ)) - ∑ n ∈ S, I n =
      ∑' x : {n : ℤ // n ∉ S}, I x.1 := by
    rw [hps, hsplit_tsum]
    ring
  change ‖∑ n ∈ Finset.Ioc a b, smVD_vdcE (f (n : ℝ)) - ∑ n ∈ S, I n‖ ≤ _
  rw [hdiff_eq]
  exact (norm_tsum_le_tsum_norm hsumm_compl_norm).trans htsum_compl_norm

theorem vanDerCorput_B_second_deriv_from_poisson {a b : ℤ} (hab : a < b) {f f' f'' : ℝ → ℝ}
    {lam₂ c : ℝ} (hlam_pos : 0 < lam₂) (hlam_le : lam₂ ≤ 1) (hc : 1 ≤ c)
    (hf : ∀ t ∈ Set.Icc ((a : ℝ) + 1 / 4) ((b : ℝ) + 3 / 4), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc ((a : ℝ) + 1 / 4) ((b : ℝ) + 3 / 4), HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Set.Icc ((a : ℝ) + 1 / 4) ((b : ℝ) + 3 / 4)))
    (hbound : (∀ t ∈ Set.Icc ((a : ℝ) + 1 / 4) ((b : ℝ) + 3 / 4), lam₂ ≤ f'' t ∧ f'' t ≤ c * lam₂) ∨
      (∀ t ∈ Set.Icc ((a : ℝ) + 1 / 4) ((b : ℝ) + 3 / 4), -(c * lam₂) ≤ f'' t ∧ f'' t ≤ -lam₂)) :
    ‖∑ n ∈ Finset.Ioc a b, Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I)‖ ≤
      400 * c * (((b : ℝ) - a) * lam₂ ^ (1 / 2 : ℝ) + lam₂ ^ (-1 / 2 : ℝ)) := by
  let A : ℝ := (a : ℝ) + 1 / 4
  let B : ℝ := (b : ℝ) + 3 / 4
  let A₁ : ℝ := (a : ℝ) + 3 / 4
  let B₁ : ℝ := (b : ℝ) + 1 / 4
  have hab_R : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
  have hAA₁ : A ≤ A₁ := by dsimp only [A, A₁]; linarith
  have hA₁B₁ : A₁ ≤ B₁ := by dsimp only [A₁, B₁]; linarith
  have hB₁B : B₁ ≤ B := by dsimp only [B₁, B]; linarith
  have hAB : A ≤ B := hAA₁.trans (hA₁B₁.trans hB₁B)
  have hf'_cont : ContinuousOn f' (Set.Icc A B) := fun t ht =>
    (hf' t ht).continuousAt.continuousWithinAt
  have hmono : (∀ t ∈ Set.Icc A B, 0 ≤ f'' t) ∨ (∀ t ∈ Set.Icc A B, f'' t ≤ 0) := by
    rcases hbound with hp | hn
    · exact Or.inl fun t ht => hlam_pos.le.trans (hp t ht).1
    · exact Or.inr fun t ht => (hn t ht).2.trans (neg_nonpos.mpr hlam_pos.le)
  have habs_f'' : ∀ t ∈ Set.Icc A B, |f'' t| ≤ c * lam₂ := fun t ht => by
    rcases hbound with hp | hn
    · rw [abs_of_nonneg (hlam_pos.le.trans (hp t ht).1)]; exact (hp t ht).2
    · rw [abs_of_nonpos ((hn t ht).2.trans (neg_nonpos.mpr hlam_pos.le))]; linarith [(hn t ht).1]
  have hmvt : ∀ x y : ℝ, A ≤ x → x ≤ y → y ≤ B → |f' y - f' x| ≤ c * lam₂ * (y - x) := by
    intro x y hx hxy hy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope f' f'' hlt
      (hf'_cont.mono (Set.Icc_subset_Icc hx hy))
      (fun t ht => hf' t ⟨hx.trans ht.1.le, ht.2.le.trans hy⟩)
    have hbd : |f'' ξ| ≤ c * lam₂ := habs_f'' ξ ⟨hx.trans hξ.1.le, hξ.2.le.trans hy⟩
    have hmul : |f' y - f' x| = |f'' ξ| * (y - x) := by
      rw [hEq, abs_div, abs_of_pos (sub_pos.mpr hlt), div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hbd (sub_pos.mpr hlt).le
  let α := min (f' A) (f' B)
  let β := max (f' A) (f' B)
  have hαβ : α ≤ β := (min_le_left _ _).trans (le_max_left _ _)
  have hbounds : ∀ t ∈ Set.Icc A B, α ≤ f' t ∧ f' t ≤ β := fun t ht => by
    rcases hmono with hp | hn
    · have h1 : f' A ≤ f' t := by
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · exact le_rfl
        obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope f' f'' hlt
          (hf'_cont.mono (Set.Icc_subset_Icc_right ht.2))
          (fun s hs => hf' s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
        have hnn := (div_nonneg_iff.mp (hEq ▸ hp ξ ⟨hξ.1.le, hξ.2.le.trans ht.2⟩))
        have hsub := mul_nonneg (hp ξ ⟨hξ.1.le, hξ.2.le.trans ht.2⟩) (sub_pos.mpr hlt).le
        rw [hEq, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hsub
        linarith
      have h2 : f' t ≤ f' B := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact le_rfl
        obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope f' f'' hlt
          (hf'_cont.mono (Set.Icc_subset_Icc_left ht.1))
          (fun s hs => hf' s ⟨ht.1.trans hs.1.le, hs.2.le⟩)
        have hsub := mul_nonneg (hp ξ ⟨ht.1.trans hξ.1.le, hξ.2.le⟩) (sub_pos.mpr hlt).le
        rw [hEq, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hsub
        linarith
      exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
    · have h1 : f' t ≤ f' A := by
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · exact le_rfl
        obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope f' f'' hlt
          (hf'_cont.mono (Set.Icc_subset_Icc_right ht.2))
          (fun s hs => hf' s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
        have hsub := mul_nonpos_of_nonpos_of_nonneg (hn ξ ⟨hξ.1.le, hξ.2.le.trans ht.2⟩)
          (sub_pos.mpr hlt).le
        rw [hEq, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hsub
        linarith
      have h2 : f' B ≤ f' t := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact le_rfl
        obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope f' f'' hlt
          (hf'_cont.mono (Set.Icc_subset_Icc_left ht.1))
          (fun s hs => hf' s ⟨ht.1.trans hs.1.le, hs.2.le⟩)
        have hsub := mul_nonpos_of_nonpos_of_nonneg (hn ξ ⟨ht.1.trans hξ.1.le, hξ.2.le⟩)
          (sub_pos.mpr hlt).le
        rw [hEq, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hsub
        linarith
      exact ⟨(min_le_right _ _).trans h2, h1.trans (le_max_left _ _)⟩
  have hβα_le : β - α ≤ c * lam₂ * ((b : ℝ) - a + 1 / 2) := by
    have hdiff : β - α = |f' B - f' A| := by
      dsimp only [α, β]
      rcases le_total (f' A) (f' B) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    rw [hdiff]
    have hAB' := hmvt A B le_rfl hAB le_rfl
    rwa [show B - A = (b : ℝ) - a + 1 / 2 by dsimp only [A, B]; ring] at hAB'
  have hpois := vanDerCorput_B_poisson_reduction hab hαβ hf hf' hf''_cont hmono hbounds
  let χ := vdcBump a b
  obtain ⟨_, hunit, hχ_bd, _, _, _, _, _⟩ := smVD_vdcBump_props hab
  have hinv_sqrt : lam₂ ^ (-1 / 2 : ℝ) = (Real.sqrt lam₂)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hlam_pos.le,
      ← Real.sqrt_eq_rpow]
  have hsqrt_le1 : Real.sqrt lam₂ ≤ 1 := Real.sqrt_le_one.mpr hlam_le
  have h1_le_inv : 1 ≤ lam₂ ^ (-1 / 2 : ℝ) := by
    rw [hinv_sqrt]
    exact one_le_inv_iff₀.mpr ⟨Real.sqrt_pos.mpr hlam_pos, hsqrt_le1⟩
  have hterm_bd : ∀ n : ℤ,
      ‖∫ t in A..B, (χ t : ℂ) * smVD_vdcE (f t - (n : ℝ) * t)‖ ≤ 9 * lam₂ ^ (-1 / 2 : ℝ) := by
    intro n
    let integrand : ℝ → ℂ := fun t => (χ t : ℂ) * smVD_vdcE (f t - (n : ℝ) * t)
    have hf_cont : ContinuousOn f (Set.Icc A B) := fun t ht =>
      (hf t ht).continuousAt.continuousWithinAt
    have hint_cont : ContinuousOn integrand (Set.Icc A B) := by
      have hc0 := (continuous_vdcBump a b).continuousOn (s := Set.Icc A B)
      refine (Complex.continuous_ofReal.comp_continuousOn hc0).mul
        (Complex.continuous_exp.comp_continuousOn ?_)
      have hg : ContinuousOn (fun t => f t - (n : ℝ) * t) (Set.Icc A B) :=
        hf_cont.sub (continuousOn_const.mul continuousOn_id)
      exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hg)).mul
        continuousOn_const
    have hint_AA₁ : IntervalIntegrable integrand volume A A₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hAA₁).mpr
        (hint_cont.mono (Set.Icc_subset_Icc_right (hA₁B₁.trans hB₁B))).integrableOn_Icc
    have hint_A₁B₁ : IntervalIntegrable integrand volume A₁ B₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hA₁B₁).mpr
        (hint_cont.mono (Set.Icc_subset_Icc hAA₁ hB₁B)).integrableOn_Icc
    have hint_B₁B : IntervalIntegrable integrand volume B₁ B :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hB₁B).mpr
        (hint_cont.mono (Set.Icc_subset_Icc_left (hAA₁.trans hA₁B₁))).integrableOn_Icc
    have hsplit_n : ∫ t in A..B, integrand t =
        (∫ t in A..A₁, integrand t) + (∫ t in A₁..B₁, integrand t) + ∫ t in B₁..B, integrand t := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_AA₁.trans hint_A₁B₁) hint_B₁B,
        ← intervalIntegral.integral_add_adjacent_intervals hint_AA₁ hint_A₁B₁]
    have hnorm1 : ∀ t ∈ Set.Icc A B, ‖integrand t‖ ≤ 1 := fun t _ => by
      dsimp only [integrand]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, smVD_norm_vdcE, mul_one,
        abs_of_nonneg (hχ_bd t).1]
      exact (hχ_bd t).2
    have hL_bd : ‖∫ t in A..A₁, integrand t‖ ≤ 1 / 2 := by
      calc ‖∫ t in A..A₁, integrand t‖ ≤ ∫ t in A..A₁, ‖integrand t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hAA₁
        _ ≤ ∫ _t in A..A₁, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hAA₁ hint_AA₁.norm intervalIntegrable_const
              fun t ht => hnorm1 t ⟨ht.1, ht.2.trans (hA₁B₁.trans hB₁B)⟩
        _ = 1 / 2 := by simp [A, A₁]; ring
    have hR_bd : ‖∫ t in B₁..B, integrand t‖ ≤ 1 / 2 := by
      calc ‖∫ t in B₁..B, integrand t‖ ≤ ∫ t in B₁..B, ‖integrand t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hB₁B
        _ ≤ ∫ _t in B₁..B, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hB₁B hint_B₁B.norm intervalIntegrable_const
              fun t ht => hnorm1 t ⟨(hAA₁.trans hA₁B₁).trans ht.1, ht.2⟩
        _ = 1 / 2 := by simp [B₁, B]; ring
    have hMid_bd : ‖∫ t in A₁..B₁, integrand t‖ ≤ 8 * lam₂ ^ (-1 / 2 : ℝ) := by
      have hcongr : ∫ t in A₁..B₁, integrand t =
          ∫ t in A₁..B₁, Complex.exp (((2 * Real.pi * (f t - (n : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hA₁B₁] at ht
        dsimp only [integrand]
        rw [show χ t = 1 from hunit t ht, Complex.ofReal_one, one_mul]
        dsimp only [smVD_vdcE]; congr 1; push_cast; ring
      rw [hcongr]
      let F : ℝ → ℝ := fun t => 2 * Real.pi * (f t - (n : ℝ) * t)
      let F' : ℝ → ℝ := fun t => 2 * Real.pi * (f' t - (n : ℝ))
      let F'' : ℝ → ℝ := fun t => 2 * Real.pi * f'' t
      have hsub_mid : Set.Icc A₁ B₁ ⊆ Set.Icc A B := Set.Icc_subset_Icc hAA₁ hB₁B
      have hF : ∀ t ∈ Set.Icc A₁ B₁, HasDerivAt F (F' t) t := fun t ht => by
        have hn_d : HasDerivAt (fun x : ℝ => (n : ℝ) * x) (n : ℝ) t :=
          ((hasDerivAt_id t).const_mul (n : ℝ)).congr_deriv (mul_one _)
        exact (((hf t (hsub_mid ht)).sub hn_d).const_mul (2 * Real.pi))
      have hF' : ∀ t ∈ Set.Icc A₁ B₁, HasDerivAt F' (F'' t) t := fun t ht =>
        ((hf' t (hsub_mid ht)).sub_const (n : ℝ)).const_mul (2 * Real.pi)
      have hF''_cont : ContinuousOn F'' (Set.Icc A₁ B₁) :=
        continuousOn_const.mul (hf''_cont.mono hsub_mid)
      have hsign : (∀ t ∈ Set.Icc A₁ B₁, 2 * Real.pi * lam₂ ≤ F'' t) ∨
          (∀ t ∈ Set.Icc A₁ B₁, F'' t ≤ -(2 * Real.pi * lam₂)) := by
        rcases hbound with hp | hn
        · exact Or.inl fun t ht => mul_le_mul_of_nonneg_left (hp t (hsub_mid ht)).1 (by positivity)
        · exact Or.inr fun t ht => by
            have := mul_le_mul_of_nonneg_left (hn t (hsub_mid ht)).2 (by positivity : 0 ≤ 2 * Real.pi)
            dsimp only [F'']; linarith
      have habs_lb : ∀ t ∈ Set.Icc A₁ B₁, 2 * Real.pi * lam₂ ≤ |F'' t| := fun t ht => by
        rcases hsign with hp | hn
        · exact (hp t ht).trans (le_abs_self _)
        · exact (by linarith [hn t ht] : 2 * Real.pi * lam₂ ≤ -F'' t).trans (neg_le_abs _)
      have hvdc := vanDerCorput_integral_second_deriv hA₁B₁ (by positivity : 0 < 2 * Real.pi * lam₂)
        hF hF' hF''_cont habs_lb
      have hsq_ge : Real.sqrt lam₂ ≤ Real.sqrt (2 * Real.pi * lam₂) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi, hlam_pos])
      calc ‖∫ t in A₁..B₁, Complex.exp ((F t : ℂ) * Complex.I)‖
          ≤ 8 / Real.sqrt (2 * Real.pi * lam₂) := hvdc
        _ ≤ 8 / Real.sqrt lam₂ :=
            div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hlam_pos) hsq_ge
        _ = 8 * lam₂ ^ (-1 / 2 : ℝ) := by rw [div_eq_mul_inv, hinv_sqrt]
    calc ‖∫ t in A..B, integrand t‖
        = ‖(∫ t in A..A₁, integrand t) + (∫ t in A₁..B₁, integrand t) + ∫ t in B₁..B, integrand t‖ := by
          rw [hsplit_n]
      _ ≤ ‖(∫ t in A..A₁, integrand t) + (∫ t in A₁..B₁, integrand t)‖ +
            ‖∫ t in B₁..B, integrand t‖ := norm_add_le _ _
      _ ≤ (‖∫ t in A..A₁, integrand t‖ + ‖∫ t in A₁..B₁, integrand t‖) +
            ‖∫ t in B₁..B, integrand t‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 1 / 2 + 8 * lam₂ ^ (-1 / 2 : ℝ) + 1 / 2 := by linarith
      _ ≤ 9 * lam₂ ^ (-1 / 2 : ℝ) := by linarith [h1_le_inv]
  let S := Finset.Icc (⌊α⌋ - 1) (⌈β⌉ + 1)
  have hS_card : (S.card : ℝ) ≤ c * lam₂ * ((b : ℝ) - a + 1 / 2) + 5 := by
    have hcardZ : (S.card : ℝ) = ((Int.toNat (⌈β⌉ + 1 + 1 - (⌊α⌋ - 1)) : ℕ) : ℝ) := by
      dsimp only [S]; rw [Int.card_Icc]
    have hle_diff : (S.card : ℝ) ≤ max 0 ((⌈β⌉ : ℝ) - ⌊α⌋ + 3) := by
      rw [hcardZ]
      rcases le_total 0 (⌈β⌉ + 1 + 1 - (⌊α⌋ - 1)) with hpos | hneg
      · have heq : ((Int.toNat (⌈β⌉ + 1 + 1 - (⌊α⌋ - 1)) : ℕ) : ℝ) = (⌈β⌉ : ℝ) - ⌊α⌋ + 3 := by
          have hInt : (Int.toNat (⌈β⌉ + 1 + 1 - (⌊α⌋ - 1)) : ℤ) = ⌈β⌉ + 1 + 1 - (⌊α⌋ - 1) := by omega
          have hR : ((Int.toNat (⌈β⌉ + 1 + 1 - (⌊α⌋ - 1)) : ℕ) : ℝ) =
              ((⌈β⌉ + 1 + 1 - (⌊α⌋ - 1) : ℤ) : ℝ) := by exact_mod_cast hInt
          rw [hR]; push_cast; ring
        rw [heq]; exact le_max_right _ _
      · have h0 : Int.toNat (⌈β⌉ + 1 + 1 - (⌊α⌋ - 1)) = 0 := by omega
        rw [h0]; simp
    have hcl : (⌈β⌉ : ℝ) < β + 1 := Int.ceil_lt_add_one β
    have hfl : α - 1 < (⌊α⌋ : ℝ) := Int.sub_one_lt_floor α
    have hpos_rhs : 0 ≤ β - α + 5 := by linarith
    have hmax_le : max 0 ((⌈β⌉ : ℝ) - ⌊α⌋ + 3) ≤ β - α + 5 :=
      max_le hpos_rhs (by linarith)
    exact hle_diff.trans (hmax_le.trans (by linarith))
  have hmain_sum :
      ‖∑ n ∈ S, ∫ t in A..B, (χ t : ℂ) * smVD_vdcE (f t - (n : ℝ) * t)‖ ≤
        (S.card : ℝ) * (9 * lam₂ ^ (-1 / 2 : ℝ)) := by
    calc ‖∑ n ∈ S, ∫ t in A..B, (χ t : ℂ) * smVD_vdcE (f t - (n : ℝ) * t)‖
        ≤ ∑ n ∈ S, ‖∫ t in A..B, (χ t : ℂ) * smVD_vdcE (f t - (n : ℝ) * t)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ S, (9 * lam₂ ^ (-1 / 2 : ℝ)) := Finset.sum_le_sum fun n _ => hterm_bd n
      _ = (S.card : ℝ) * (9 * lam₂ ^ (-1 / 2 : ℝ)) := by simp
  have hba1 : (1 : ℝ) ≤ (b : ℝ) - a := by linarith
  have hlam_mul_inv : lam₂ * lam₂ ^ (-1 / 2 : ℝ) = lam₂ ^ (1 / 2 : ℝ) := by
    conv_lhs => (lhs; rw [← Real.rpow_one lam₂])
    rw [← Real.rpow_add hlam_pos]
    norm_num
  have hS_term : (S.card : ℝ) * (9 * lam₂ ^ (-1 / 2 : ℝ)) ≤
      60 * c * (((b : ℝ) - a) * lam₂ ^ (1 / 2 : ℝ) + lam₂ ^ (-1 / 2 : ℝ)) := by
    have hlam_half_le1 : lam₂ ^ (1 / 2 : ℝ) ≤ 1 := by
      rw [← Real.sqrt_eq_rpow]; exact hsqrt_le1
    calc (S.card : ℝ) * (9 * lam₂ ^ (-1 / 2 : ℝ))
        ≤ (c * lam₂ * ((b : ℝ) - a + 1 / 2) + 5) * (9 * lam₂ ^ (-1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hS_card (by positivity)
      _ = 9 * c * ((b : ℝ) - a) * (lam₂ * lam₂ ^ (-1 / 2 : ℝ)) +
            (9 / 2) * c * (lam₂ * lam₂ ^ (-1 / 2 : ℝ)) + 45 * lam₂ ^ (-1 / 2 : ℝ) := by ring
      _ = 9 * c * ((b : ℝ) - a) * lam₂ ^ (1 / 2 : ℝ) +
            (9 / 2) * c * lam₂ ^ (1 / 2 : ℝ) + 45 * lam₂ ^ (-1 / 2 : ℝ) := by rw [hlam_mul_inv]
      _ ≤ 9 * c * ((b : ℝ) - a) * lam₂ ^ (1 / 2 : ℝ) +
            (9 / 2) * c * lam₂ ^ (-1 / 2 : ℝ) + 45 * c * lam₂ ^ (-1 / 2 : ℝ) := by
          have h45 : 45 * lam₂ ^ (-1 / 2 : ℝ) ≤ 45 * c * lam₂ ^ (-1 / 2 : ℝ) := by
            nlinarith [show 0 ≤ lam₂ ^ (-1 / 2 : ℝ) by positivity]
          have h92 : (9 / 2) * c * lam₂ ^ (1 / 2 : ℝ) ≤ (9 / 2) * c * lam₂ ^ (-1 / 2 : ℝ) := by
            have : lam₂ ^ (1 / 2 : ℝ) ≤ lam₂ ^ (-1 / 2 : ℝ) := hlam_half_le1.trans h1_le_inv
            have h0 : 0 ≤ (9 / 2 : ℝ) * c := by positivity
            exact mul_le_mul_of_nonneg_left this h0
          linarith
      _ ≤ 60 * c * (((b : ℝ) - a) * lam₂ ^ (1 / 2 : ℝ) + lam₂ ^ (-1 / 2 : ℝ)) := by
          have hc0 : 0 ≤ c := by positivity
          have ht1 : 0 ≤ ((b : ℝ) - a) * lam₂ ^ (1 / 2 : ℝ) := by positivity
          have ht2 : 0 ≤ lam₂ ^ (-1 / 2 : ℝ) := by positivity
          nlinarith
  have hlog_bd : 40 * (1 + Real.log (2 + (β - α))) ≤
      340 * c * (((b : ℝ) - a) * lam₂ ^ (1 / 2 : ℝ) + lam₂ ^ (-1 / 2 : ℝ)) := by
    let u := 2 + (β - α)
    have hu2 : 2 ≤ u := by dsimp only [u]; linarith
    have hu_pos : 0 < u := by linarith
    have hlog_sqrt : Real.log u ≤ 2 * Real.sqrt u := by
      have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)
      have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow hu_pos]; ring
      linarith only [h1, h2]
    have hu_le : u ≤ 2 + c * lam₂ * ((b : ℝ) - a + 1 / 2) := by
      dsimp only [u]; linarith only [hβα_le]
    have hu_le2 : u ≤ 4 + 2 * c * ((b : ℝ) - a) * lam₂ := by
      have hle2 : (b : ℝ) - a + 1 / 2 ≤ 2 * ((b : ℝ) - a) := by linarith only [hba1]
      have hmul := mul_le_mul_of_nonneg_left hle2 (mul_nonneg (by linarith only [hc] : 0 ≤ c) hlam_pos.le)
      have hclam : c * lam₂ * (2 * ((b : ℝ) - a)) = 2 * c * ((b : ℝ) - a) * lam₂ := by ring
      linarith only [hu_le, hmul, hclam]
    have hsqrt_u : Real.sqrt u ≤ 2 + 2 * c * ((b : ℝ) - a) * lam₂ ^ (1 / 2 : ℝ) := by
      have hsq : Real.sqrt u ≤ Real.sqrt (4 + 2 * c * ((b : ℝ) - a) * lam₂) :=
        Real.sqrt_le_sqrt hu_le2
      have hclam_nn : 0 ≤ 2 * c * ((b : ℝ) - a) * lam₂ :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith only [hc] : 0 ≤ c))
          (by linarith only [hba1] : 0 ≤ (b : ℝ) - a)) hlam_pos.le
      have hadd_sqrt : Real.sqrt (4 + 2 * c * ((b : ℝ) - a) * lam₂) ≤
          Real.sqrt 4 + Real.sqrt (2 * c * ((b : ℝ) - a) * lam₂) := by
        rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg 4) (Real.sqrt_nonneg _))]
        refine Real.sqrt_le_sqrt ?_
        have hsq4 : Real.sqrt 4 ^ 2 = 4 := Real.sq_sqrt zero_le_four
        have hsq2 : Real.sqrt (2 * c * ((b : ℝ) - a) * lam₂) ^ 2 = 2 * c * ((b : ℝ) - a) * lam₂ :=
          Real.sq_sqrt hclam_nn
        have hcross : 0 ≤ 2 * Real.sqrt 4 * Real.sqrt (2 * c * ((b : ℝ) - a) * lam₂) :=
          mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg 4)) (Real.sqrt_nonneg _)
        have hexp_sq : (Real.sqrt 4 + Real.sqrt (2 * c * ((b : ℝ) - a) * lam₂)) ^ 2 =
            Real.sqrt 4 ^ 2 + Real.sqrt (2 * c * ((b : ℝ) - a) * lam₂) ^ 2 +
              2 * Real.sqrt 4 * Real.sqrt (2 * c * ((b : ℝ) - a) * lam₂) := by ring
        linarith only [hsq4, hsq2, hcross, hexp_sq]
      have h4eq : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have hca_nn : 0 ≤ 2 * c * ((b : ℝ) - a) :=
        mul_nonneg (mul_nonneg zero_le_two (by linarith only [hc] : 0 ≤ c))
          (by linarith only [hba1] : 0 ≤ (b : ℝ) - a)
      have hterm2_sqrt : Real.sqrt (2 * c * ((b : ℝ) - a) * lam₂) ≤
          2 * c * ((b : ℝ) - a) * lam₂ ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul hca_nn, ← Real.sqrt_eq_rpow]
        have hle_sq : Real.sqrt (2 * c * ((b : ℝ) - a)) ≤ 2 * c * ((b : ℝ) - a) := by
          have h1 : 1 ≤ 2 * c * ((b : ℝ) - a) := by
            have hprod : 1 ≤ c * ((b : ℝ) - a) := one_le_mul_of_one_le_of_one_le hc hba1
            linarith only [hprod]
          have hsq' : Real.sqrt (2 * c * ((b : ℝ) - a)) ^ 2 ≤ (2 * c * ((b : ℝ) - a)) ^ 2 := by
            rw [Real.sq_sqrt hca_nn]
            have hsq_ge : 2 * c * ((b : ℝ) - a) ≤ (2 * c * ((b : ℝ) - a)) ^ 2 := by
              simpa [sq, one_mul] using mul_le_mul_of_nonneg_right h1 hca_nn
            exact hsq_ge
          exact le_of_pow_le_pow_left₀ (by norm_num) hca_nn hsq'
        exact mul_le_mul_of_nonneg_right hle_sq (Real.sqrt_nonneg _)
      linarith only [hsq, hadd_sqrt, h4eq, hterm2_sqrt]
    have hlog_bound : 40 * (1 + Real.log u) ≤
        200 + 160 * c * ((b : ℝ) - a) * lam₂ ^ (1 / 2 : ℝ) := by
      linarith only [hlog_sqrt, hsqrt_u]
    have h200 : 200 ≤ 340 * c * lam₂ ^ (-1 / 2 : ℝ) := by
      have hprod : 1 ≤ c * lam₂ ^ (-1 / 2 : ℝ) := one_le_mul_of_one_le_of_one_le hc h1_le_inv
      linarith only [hprod]
    have hpos1 : 0 ≤ ((b : ℝ) - a) * lam₂ ^ (1 / 2 : ℝ) :=
      mul_nonneg (by linarith only [hba1] : 0 ≤ (b : ℝ) - a) (Real.rpow_nonneg hlam_pos.le _)
    have h160_340 : 160 * c * (((b : ℝ) - a) * lam₂ ^ (1 / 2 : ℝ)) ≤
        340 * c * (((b : ℝ) - a) * lam₂ ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hc] : 160 * c ≤ 340 * c) hpos1
    linarith only [hlog_bound, h200, h160_340]
  have htri : ‖∑ n ∈ Finset.Ioc a b, smVD_vdcE (f (n : ℝ))‖ ≤
      ‖∑ n ∈ Finset.Ioc a b, smVD_vdcE (f (n : ℝ)) -
        ∑ n ∈ S, ∫ t in A..B, (χ t : ℂ) * smVD_vdcE (f t - (n : ℝ) * t)‖ +
      ‖∑ n ∈ S, ∫ t in A..B, (χ t : ℂ) * smVD_vdcE (f t - (n : ℝ) * t)‖ := by
    simpa [sub_add_cancel] using norm_add_le
      (∑ n ∈ Finset.Ioc a b, smVD_vdcE (f (n : ℝ)) -
        ∑ n ∈ S, ∫ t in A..B, (χ t : ℂ) * smVD_vdcE (f t - (n : ℝ) * t))
      (∑ n ∈ S, ∫ t in A..B, (χ t : ℂ) * smVD_vdcE (f t - (n : ℝ) * t))
  calc ‖∑ n ∈ Finset.Ioc a b, Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I)‖
      ≤ 40 * (1 + Real.log (2 + (β - α))) + (S.card : ℝ) * (9 * lam₂ ^ (-1 / 2 : ℝ)) := by
        exact htri.trans (add_le_add hpois hmain_sum)
    _ ≤ 340 * c * (((b : ℝ) - a) * lam₂ ^ (1 / 2 : ℝ) + lam₂ ^ (-1 / 2 : ℝ)) +
          60 * c * (((b : ℝ) - a) * lam₂ ^ (1 / 2 : ℝ) + lam₂ ^ (-1 / 2 : ℝ)) :=
        id <| add_le_add hlog_bd hS_term
    _ = 400 * c * (((b : ℝ) - a) * lam₂ ^ (1 / 2 : ℝ) + lam₂ ^ (-1 / 2 : ℝ)) := by ring

lemma smVD_sum_Ioc_abel_monotone_weight (M₁ M₂ : ℤ) (w : ℤ → ℝ) (z : ℤ → ℂ)
    {W D : ℝ} (hW : 0 ≤ W) (hD : 0 ≤ D)
    (hw_bd : ∀ n ∈ Finset.Ioc M₁ M₂, 0 ≤ w n ∧ w n ≤ W)
    (hw_mono : (∀ n ∈ Finset.Ioc M₁ M₂, n + 1 ∈ Finset.Ioc M₁ M₂ → w n ≤ w (n + 1)) ∨
      (∀ n ∈ Finset.Ioc M₁ M₂, n + 1 ∈ Finset.Ioc M₁ M₂ → w (n + 1) ≤ w n))
    (hz : ∀ N' ∈ Finset.Icc M₁ M₂, ‖∑ n ∈ Finset.Ioc M₁ N', z n‖ ≤ D) :
    ‖∑ n ∈ Finset.Ioc M₁ M₂, (w n : ℂ) * z n‖ ≤ 2 * W * D := by
  by_cases hM : M₂ ≤ M₁
  · have he : Finset.Ioc M₁ M₂ = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [he, Finset.sum_empty, norm_zero]
    positivity
  · have hM_lt : M₁ < M₂ := not_le.mp hM
    let S : ℤ → ℂ := fun N' => ∑ n ∈ Finset.Ioc M₁ N', z n
    have hS0 : S M₁ = 0 := by simp [S]
    have hz_diff : ∀ n : ℤ, M₁ < n → z n = S n - S (n - 1) := fun n hn => by
      have hsplit : Finset.Ioc M₁ n = insert n (Finset.Ioc M₁ (n - 1)) := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : n ∉ Finset.Ioc M₁ (n - 1) := by simp [Finset.mem_Ioc]
      dsimp only [S]
      rw [hsplit, Finset.sum_insert hnot]
      ring
    have hab_id : ∑ n ∈ Finset.Ioc M₁ M₂, (w n : ℂ) * z n =
        (w M₂ : ℂ) * S M₂ + ∑ n ∈ Finset.Ioc M₁ (M₂ - 1), ((w n : ℂ) - (w (n + 1) : ℂ)) * S n := by
      have h1 : ∑ n ∈ Finset.Ioc M₁ M₂, (w n : ℂ) * z n =
          ∑ n ∈ Finset.Ioc M₁ M₂, (w n : ℂ) * (S n - S (n - 1)) :=
        Finset.sum_congr rfl fun n hn => by rw [hz_diff n (Finset.mem_Ioc.mp hn).1]
      rw [h1]
      have hsplit1 : ∑ n ∈ Finset.Ioc M₁ M₂, (w n : ℂ) * (S n - S (n - 1)) =
          (∑ n ∈ Finset.Ioc M₁ M₂, (w n : ℂ) * S n) -
            ∑ n ∈ Finset.Ioc M₁ M₂, (w n : ℂ) * S (n - 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => by ring
      have hshift : ∑ n ∈ Finset.Ioc M₁ M₂, (w n : ℂ) * S (n - 1) =
          ∑ n ∈ Finset.Ioc (M₁ - 1) (M₂ - 1), (w (n + 1) : ℂ) * S n := by
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Ioc] at hn ⊢; omega
        · intro _ _ _ _ h; omega
        · intro n hn; simp only [Finset.mem_Ioc] at hn; exact ⟨n + 1, Finset.mem_Ioc.mpr (by omega), by omega⟩
        · intro n _; simp [sub_add_cancel]
      have hM₂_mem : M₂ ∈ Finset.Ioc M₁ M₂ := Finset.mem_Ioc.mpr ⟨hM_lt, le_rfl⟩
      have hsplit_top : Finset.Ioc M₁ M₂ = insert M₂ (Finset.Ioc M₁ (M₂ - 1)) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hM₂_not : M₂ ∉ Finset.Ioc M₁ (M₂ - 1) := by simp [Finset.mem_Ioc]
      have hsplit_bot : Finset.Ioc (M₁ - 1) (M₂ - 1) = insert M₁ (Finset.Ioc M₁ (M₂ - 1)) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hM₁_not : M₁ ∉ Finset.Ioc M₁ (M₂ - 1) := by simp [Finset.mem_Ioc]
      rw [hsplit1, hshift, hsplit_top, Finset.sum_insert hM₂_not, hsplit_bot, Finset.sum_insert hM₁_not,
        hS0, mul_zero, zero_add, add_sub_assoc, ← Finset.sum_sub_distrib]
      have hcong : ∑ n ∈ Finset.Ioc M₁ (M₂ - 1), ((w n : ℂ) * S n - (w (n + 1) : ℂ) * S n) =
          ∑ n ∈ Finset.Ioc M₁ (M₂ - 1), ((w n : ℂ) - (w (n + 1) : ℂ)) * S n :=
        Finset.sum_congr rfl fun n _ => by ring
      rw [hcong]
    rw [hab_id]
    have hM₂_mem : M₂ ∈ Finset.Ioc M₁ M₂ := Finset.mem_Ioc.mpr ⟨hM_lt, le_rfl⟩
    have hS_bd : ∀ n ∈ Finset.Ioc M₁ M₂, ‖S n‖ ≤ D := fun n hn =>
      hz n (Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hn).1.le, (Finset.mem_Ioc.mp hn).2⟩)
    have hterm_top : ‖(w M₂ : ℂ) * S M₂‖ ≤ W * D := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_bd M₂ hM₂_mem).1]
      exact mul_le_mul (hw_bd M₂ hM₂_mem).2 (hS_bd M₂ hM₂_mem) (norm_nonneg _) hW
    have hdiff_sum : ∑ n ∈ Finset.Ioc M₁ (M₂ - 1), |w n - w (n + 1)| ≤ W := by
      rcases hw_mono with hinc | hdec
      · have hcongr : ∑ n ∈ Finset.Ioc M₁ (M₂ - 1), |w n - w (n + 1)| =
            ∑ n ∈ Finset.Ioc M₁ (M₂ - 1), (w (n + 1) - w n) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          simp only [Finset.mem_Ioc] at hn
          have hn1 : n ∈ Finset.Ioc M₁ M₂ := Finset.mem_Ioc.mpr ⟨hn.1, by omega⟩
          have hn2 : n + 1 ∈ Finset.Ioc M₁ M₂ := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
          rw [abs_of_nonpos (sub_nonpos.mpr (hinc n hn1 hn2))]; ring
        rw [hcongr]
        have htele : ∑ n ∈ Finset.Ioc M₁ (M₂ - 1), (w (n + 1) - w n) = w M₂ - w (M₁ + 1) := by
          let len := Int.toNat (M₂ - (M₁ + 1))
          have hlen : M₁ + 1 + (len : ℤ) = M₂ := by dsimp only [len]; omega
          have hbij : ∑ n ∈ Finset.Ioc M₁ (M₂ - 1), (w (n + 1) - w n) =
              ∑ j ∈ Finset.range len, (w (M₁ + 1 + ((j : ℤ) + 1)) - w (M₁ + 1 + (j : ℤ))) := by
            refine Finset.sum_bij (fun n _ => Int.toNat (n - (M₁ + 1))) ?_ ?_ ?_ ?_
            · intro n hn; simp only [Finset.mem_Ioc] at hn; simp only [Finset.mem_range]; omega
            · intro n₁ hn₁ n₂ hn₂ heq; simp only [Finset.mem_Ioc] at hn₁ hn₂; omega
            · intro j hj; simp only [Finset.mem_range] at hj
              refine ⟨M₁ + 1 + (j : ℤ), Finset.mem_Ioc.mpr (by omega), by omega⟩
            · intro n hn
              simp only [Finset.mem_Ioc] at hn
              have heq1 : M₁ + 1 + (Int.toNat (n - (M₁ + 1)) : ℤ) = n := by omega
              have heq2 : M₁ + 1 + ((Int.toNat (n - (M₁ + 1)) : ℤ) + 1) = n + 1 := by omega
              rw [heq1, heq2]
          rw [hbij, show ∑ j ∈ Finset.range len, (w (M₁ + 1 + ((j : ℤ) + 1)) - w (M₁ + 1 + (j : ℤ))) =
              w (M₁ + 1 + (len : ℤ)) - w (M₁ + 1 + 0) from
              Finset.sum_range_sub (fun j => w (M₁ + 1 + (j : ℤ))) len, hlen, add_zero]
        rw [htele]
        have hM₁_mem : M₁ + 1 ∈ Finset.Ioc M₁ M₂ := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        linarith [(hw_bd M₂ hM₂_mem).2, (hw_bd (M₁ + 1) hM₁_mem).1]
      · have hcongr : ∑ n ∈ Finset.Ioc M₁ (M₂ - 1), |w n - w (n + 1)| =
            ∑ n ∈ Finset.Ioc M₁ (M₂ - 1), (w n - w (n + 1)) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          simp only [Finset.mem_Ioc] at hn
          have hn1 : n ∈ Finset.Ioc M₁ M₂ := Finset.mem_Ioc.mpr ⟨hn.1, by omega⟩
          have hn2 : n + 1 ∈ Finset.Ioc M₁ M₂ := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
          exact abs_of_nonneg (sub_nonneg.mpr (hdec n hn1 hn2))
        rw [hcongr]
        have htele : ∑ n ∈ Finset.Ioc M₁ (M₂ - 1), (w n - w (n + 1)) = w (M₁ + 1) - w M₂ := by
          let len := Int.toNat (M₂ - (M₁ + 1))
          have hlen : M₁ + 1 + (len : ℤ) = M₂ := by dsimp only [len]; omega
          have hbij : ∑ n ∈ Finset.Ioc M₁ (M₂ - 1), (w n - w (n + 1)) =
              ∑ j ∈ Finset.range len, (w (M₁ + 1 + (j : ℤ)) - w (M₁ + 1 + ((j : ℤ) + 1))) := by
            refine Finset.sum_bij (fun n _ => Int.toNat (n - (M₁ + 1))) ?_ ?_ ?_ ?_
            · intro n hn; simp only [Finset.mem_Ioc] at hn; simp only [Finset.mem_range]; omega
            · intro n₁ hn₁ n₂ hn₂ heq; simp only [Finset.mem_Ioc] at hn₁ hn₂; omega
            · intro j hj; simp only [Finset.mem_range] at hj
              refine ⟨M₁ + 1 + (j : ℤ), Finset.mem_Ioc.mpr (by omega), by omega⟩
            · intro n hn
              simp only [Finset.mem_Ioc] at hn
              have heq1 : M₁ + 1 + (Int.toNat (n - (M₁ + 1)) : ℤ) = n := by omega
              have heq2 : M₁ + 1 + ((Int.toNat (n - (M₁ + 1)) : ℤ) + 1) = n + 1 := by omega
              rw [heq1, heq2]
          have hsub_eq :
              ∑ j ∈ Finset.range len, (w (M₁ + 1 + (j : ℤ)) - w (M₁ + 1 + ((j : ℤ) + 1))) =
                ∑ j ∈ Finset.range len, (w (M₁ + 1 + (j : ℤ)) - w (M₁ + 1 + ((j + 1 : ℕ) : ℤ))) :=
            Finset.sum_congr rfl fun j _ => by push_cast; rfl
          rw [hbij, hsub_eq, Finset.sum_range_sub' (fun j => w (M₁ + 1 + (j : ℤ))) len, hlen, Int.ofNat_zero, add_zero]
        rw [htele]
        have hM₁_mem : M₁ + 1 ∈ Finset.Ioc M₁ M₂ := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
        linarith [(hw_bd (M₁ + 1) hM₁_mem).2, (hw_bd M₂ hM₂_mem).1]
    have hsum_tail : ‖∑ n ∈ Finset.Ioc M₁ (M₂ - 1), ((w n : ℂ) - (w (n + 1) : ℂ)) * S n‖ ≤ W * D := by
      calc ‖∑ n ∈ Finset.Ioc M₁ (M₂ - 1), ((w n : ℂ) - (w (n + 1) : ℂ)) * S n‖
          ≤ ∑ n ∈ Finset.Ioc M₁ (M₂ - 1), ‖((w n : ℂ) - (w (n + 1) : ℂ)) * S n‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ioc M₁ (M₂ - 1), |w n - w (n + 1)| * D := by
            refine Finset.sum_le_sum fun n hn => ?_
            simp only [Finset.mem_Ioc] at hn
            have hn_mem : n ∈ Finset.Ioc M₁ M₂ := Finset.mem_Ioc.mpr ⟨hn.1, by omega⟩
            rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hS_bd n hn_mem) (abs_nonneg _)
        _ = (∑ n ∈ Finset.Ioc M₁ (M₂ - 1), |w n - w (n + 1)|) * D := (Finset.sum_mul _ _ _).symm
        _ ≤ W * D := mul_le_mul_of_nonneg_right hdiff_sum hD
    calc ‖(w M₂ : ℂ) * S M₂ + ∑ n ∈ Finset.Ioc M₁ (M₂ - 1), ((w n : ℂ) - (w (n + 1) : ℂ)) * S n‖
        ≤ ‖(w M₂ : ℂ) * S M₂‖ +
            ‖∑ n ∈ Finset.Ioc M₁ (M₂ - 1), ((w n : ℂ) - (w (n + 1) : ℂ)) * S n‖ := norm_add_le _ _
      _ ≤ W * D + W * D := add_le_add hterm_top hsum_tail
      _ = 2 * W * D := by ring

theorem vanDerCorput_B_process_of_stationaryPhase {f : ℝ → ℝ} {a d : ℕ} {M₁ M₂ : ℤ}
    {w g : ℤ → ℝ} {c₀ : ℂ} {lam₁ k l C_w C₁ C_err : ℝ}
    (ha : 1 ≤ a) (hlam : 0 < lam₁) (hCw : 0 ≤ C_w) (hC₁ : 0 ≤ C₁) (_hCerr : 0 ≤ C_err)
    (hc₀ : ‖c₀‖ = 1)
    (hstat : ‖∑ n ∈ Finset.Ioc a (a + d), Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I) -
        c₀ * ∑ ν ∈ Finset.Ioc M₁ M₂,
          (w ν : ℂ) * Complex.exp (2 * Real.pi * (g ν : ℂ) * Complex.I)‖ ≤
      C_err * (lam₁ ^ (l - 1 / 2) * (a : ℝ) ^ (k + 1 / 2) + ((a : ℝ) / lam₁) ^ (1 / 2 : ℝ)))
    (hw_bd : ∀ ν ∈ Finset.Ioc M₁ M₂, 0 ≤ w ν ∧ w ν ≤ C_w * ((a : ℝ) / lam₁) ^ (1 / 2 : ℝ))
    (hw_mono : (∀ ν ∈ Finset.Ioc M₁ M₂, ν + 1 ∈ Finset.Ioc M₁ M₂ → w ν ≤ w (ν + 1)) ∨
      (∀ ν ∈ Finset.Ioc M₁ M₂, ν + 1 ∈ Finset.Ioc M₁ M₂ → w (ν + 1) ≤ w ν))
    (hdual : ∀ N' ∈ Finset.Icc M₁ M₂,
      ‖∑ ν ∈ Finset.Ioc M₁ N', Complex.exp (2 * Real.pi * (g ν : ℂ) * Complex.I)‖ ≤
        C₁ * (a : ℝ) ^ k * lam₁ ^ l) :
    ‖∑ n ∈ Finset.Ioc a (a + d), Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I)‖ ≤
      (2 * C_w * C₁ + C_err) *
        (lam₁ ^ (l - 1 / 2) * (a : ℝ) ^ (k + 1 / 2) + ((a : ℝ) / lam₁) ^ (1 / 2 : ℝ)) := by
  have ha_pos : (0 : ℝ) < a := by positivity
  let W := C_w * ((a : ℝ) / lam₁) ^ (1 / 2 : ℝ)
  let D := C₁ * (a : ℝ) ^ k * lam₁ ^ l
  have hW : 0 ≤ W := by positivity
  have hD : 0 ≤ D := by positivity
  have habel := smVD_sum_Ioc_abel_monotone_weight M₁ M₂ w (fun ν => smVD_vdcE (g ν)) hW hD hw_bd hw_mono hdual
  have hpow_comb : ((a : ℝ) / lam₁) ^ (1 / 2 : ℝ) * ((a : ℝ) ^ k * lam₁ ^ l) =
      lam₁ ^ (l - 1 / 2) * (a : ℝ) ^ (k + 1 / 2) := by
    rw [Real.div_rpow ha_pos.le hlam.le]
    have hinv : (lam₁ ^ (1 / 2 : ℝ))⁻¹ = lam₁ ^ (-1 / 2 : ℝ) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hlam.le]
    calc (a : ℝ) ^ (1 / 2 : ℝ) / lam₁ ^ (1 / 2 : ℝ) * ((a : ℝ) ^ k * lam₁ ^ l)
        = (lam₁ ^ l * lam₁ ^ (-1 / 2 : ℝ)) * ((a : ℝ) ^ k * (a : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, hinv]; ring
      _ = lam₁ ^ (l - 1 / 2) * (a : ℝ) ^ (k + 1 / 2) := by
          rw [← Real.rpow_add hlam, ← Real.rpow_add ha_pos]
          congr 2; ring
  have h2WD : 2 * W * D = 2 * C_w * C₁ * (lam₁ ^ (l - 1 / 2) * (a : ℝ) ^ (k + 1 / 2)) := by
    dsimp only [W, D]
    calc 2 * (C_w * ((a : ℝ) / lam₁) ^ (1 / 2 : ℝ)) * (C₁ * (a : ℝ) ^ k * lam₁ ^ l)
        = 2 * C_w * C₁ * (((a : ℝ) / lam₁) ^ (1 / 2 : ℝ) * ((a : ℝ) ^ k * lam₁ ^ l)) := by ring
      _ = 2 * C_w * C₁ * (lam₁ ^ (l - 1 / 2) * (a : ℝ) ^ (k + 1 / 2)) := by rw [hpow_comb]
  have hmain_norm :
      ‖c₀ * ∑ ν ∈ Finset.Ioc M₁ M₂, (w ν : ℂ) * smVD_vdcE (g ν)‖ ≤
        2 * C_w * C₁ * (lam₁ ^ (l - 1 / 2) * (a : ℝ) ^ (k + 1 / 2)) := by
    rw [norm_mul, hc₀, one_mul]
    exact habel.trans_eq h2WD
  have htri :
      ‖∑ n ∈ Finset.Ioc a (a + d), smVD_vdcE (f (n : ℝ))‖ ≤
        ‖∑ n ∈ Finset.Ioc a (a + d), smVD_vdcE (f (n : ℝ)) -
          c₀ * ∑ ν ∈ Finset.Ioc M₁ M₂, (w ν : ℂ) * smVD_vdcE (g ν)‖ +
        ‖c₀ * ∑ ν ∈ Finset.Ioc M₁ M₂, (w ν : ℂ) * smVD_vdcE (g ν)‖ := by
    simpa [sub_add_cancel] using norm_add_le
      (∑ n ∈ Finset.Ioc a (a + d), smVD_vdcE (f (n : ℝ)) -
        c₀ * ∑ ν ∈ Finset.Ioc M₁ M₂, (w ν : ℂ) * smVD_vdcE (g ν))
      (c₀ * ∑ ν ∈ Finset.Ioc M₁ M₂, (w ν : ℂ) * smVD_vdcE (g ν))
  have hpos_rhs : 0 ≤ ((a : ℝ) / lam₁) ^ (1 / 2 : ℝ) := by positivity
  have hpos_pref : 0 ≤ 2 * C_w * C₁ := by positivity
  calc ‖∑ n ∈ Finset.Ioc a (a + d), Complex.exp (2 * Real.pi * (f (n : ℝ) : ℂ) * Complex.I)‖
      ≤ C_err * (lam₁ ^ (l - 1 / 2) * (a : ℝ) ^ (k + 1 / 2) + ((a : ℝ) / lam₁) ^ (1 / 2 : ℝ)) +
          2 * C_w * C₁ * (lam₁ ^ (l - 1 / 2) * (a : ℝ) ^ (k + 1 / 2)) :=
        htri.trans (add_le_add hstat hmain_norm)
    _ ≤ C_err * (lam₁ ^ (l - 1 / 2) * (a : ℝ) ^ (k + 1 / 2) + ((a : ℝ) / lam₁) ^ (1 / 2 : ℝ)) +
          2 * C_w * C₁ * (lam₁ ^ (l - 1 / 2) * (a : ℝ) ^ (k + 1 / 2) + ((a : ℝ) / lam₁) ^ (1 / 2 : ℝ)) := by
        nlinarith
    _ = (2 * C_w * C₁ + C_err) *
          (lam₁ ^ (l - 1 / 2) * (a : ℝ) ^ (k + 1 / 2) + ((a : ℝ) / lam₁) ^ (1 / 2 : ℝ)) := by ring

end ProcessBPoissonAndStationaryPhase

end AnalyticNumberTheory.ExponentialSums
