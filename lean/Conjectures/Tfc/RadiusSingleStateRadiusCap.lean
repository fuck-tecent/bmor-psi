import Mathlib

open MeasureTheory Set Filter

noncomputable section

namespace Dot031
open MeasureTheory Set Filter
open scoped Topology

def coeffK (n : ℕ) : ℝ := 2 / (3 * (2 * (n:ℝ) + 1))
def coeffT (n : ℕ) : ℝ := (1 / (2 * (n:ℝ) + 1)) / 3
def gaussK (n : ℕ) (t : ℝ) : ℝ := coeffK n * t ^ (2*n+2)

theorem logExpansion {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasSum (fun n : ℕ => coeffK n * t ^ (2*n)) (Real.log ((1+t)/(1-t)) / (3*t)) := by
  have ht0 := ht.1
  have ha : |t| < 1 := by rw [abs_of_pos ht0]; exact ht.2
  rw [Real.log_div (by positivity : 1+t ≠ 0) (sub_pos.mpr ht.2).ne']
  convert (Real.hasSum_log_sub_log_of_abs_lt_one ha).div_const (3*t) using 1
  funext n
  dsimp only [coeffK]
  rw [pow_succ t (2*n)]
  field_simp

theorem logWeightedExpansion {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasSum (fun n : ℕ => gaussK n t) (t^2 * (Real.log ((1+t)/(1-t)) / (3*t))) := by
  convert (logExpansion ht).mul_left (t^2) using 1
  funext n
  dsimp only [gaussK]
  rw [pow_add]; ring

theorem kIntegral (n : ℕ) :
    (∫ t in Ioo (0:ℝ) 1, gaussK n t) = coeffT n - coeffT (n+1) := by
  unfold gaussK coeffT coeffK
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  norm_num
  field_simp
  ring

theorem kSeries :
    HasSum (fun n : ℕ => ∫ t in Ioo (0:ℝ) 1, gaussK n t) (1/3) := by
  have hpos (n : ℕ) : 0 ≤ ∫ t in Ioo (0:ℝ) 1, gaussK n t := by
    apply setIntegral_nonneg measurableSet_Ioo
    intro t ht
    have ht0 := ht.1
    unfold gaussK coeffK
    positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hpos]
  have hsum (N : ℕ) :
      (∑ n ∈ Finset.range N, ∫ t in Ioo (0:ℝ) 1, gaussK n t) = 1/3 - coeffT N := by
    induction N with
    | zero => simp [coeffT]
    | succ N ih => rw [Finset.sum_range_succ, ih, kIntegral]; ring
  simp_rw [hsum]
  have hsub : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have hlim : Tendsto coeffT atTop (𝓝 0) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hsub).div_const 3
    unfold coeffT
    simpa [Function.comp_def] using h
  simpa using (tendsto_const_nhds (x := (1/3:ℝ))).sub hlim

theorem kernel :
    let I := Set.Ioo (0:ℝ) 1
    let g : ℝ → ℝ := fun t => Real.log ((1+t)/(1-t)) / (3*t)
    MonotoneOn g I ∧ IntegrableOn (fun t => t^2 * g t) I ∧ 3 * (∫ t in I, t^2 * g t) = 1 := by
  intro I g
  have hmono : MonotoneOn g I := by
    intro x hx y hy hxy
    have hx0 := hx.1
    apply hasSum_le _ (logExpansion hx) (logExpansion hy)
    intro n
    unfold coeffK
    gcongr
  have hi (n : ℕ) : Integrable (gaussK n) (volume.restrict I) := by
    have hc : Continuous (gaussK n) := by unfold gaussK; fun_prop
    exact (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hnorm : Summable (fun n => ∫ t in I, ‖gaussK n t‖) := by
    apply kSeries.summable.congr
    intro n
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    have ht0 := ht.1
    exact (Real.norm_of_nonneg (show 0 ≤ gaussK n t by unfold gaussK coeffK; positivity)).symm
  have hn : (∫ t in I, t^2 * g t) = 1/3 := by
    rw [← kSeries.tsum_eq, integral_tsum_of_summable_integral_norm hi hnorm]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    exact (logWeightedExpansion ht).tsum_eq.symm
  exact ⟨hmono, Integrable.of_integral_ne_zero (by rw [hn]; norm_num), by rw [hn]; norm_num⟩

end Dot031

namespace Dot012

open MeasureTheory

theorem third {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : ℝ → ℝ}
    (hl : ∀ᵐ t ∂ν, Real.rpow 5 (1 / 4 : ℝ) ≤ X t)
    (hi : ∀ n : ℕ, Integrable (fun t => X t ^ n) ν)
    (h5 : (∫ t, X t ^ 5 ∂ν) = 35 * (∫ t, X t ∂ν)) :
    22 * (∫ t, X t ^ 3 ∂ν) ≤ 225 * (∫ t, X t ∂ν) - 216 := by
  have hL : (149 / 100 : ℝ) ≤ 5 ^ (1 / 4 : ℝ) := by
    by_contra! hlt
    have hh := pow_le_pow_left₀ (by positivity) hlt.le 4
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 5)] at hh
    norm_num at hh
  have h1 : Integrable X ν := by simpa only [pow_one] using hi 1
  have hc : (∫ t, 22 * X t ^ 3 + 216 ∂ν) ≤ (∫ t, X t ^ 5 + 190 * X t ∂ν) := by
    apply integral_mono_ae (((hi 3).const_mul _).add (integrable_const _))
      ((hi 5).add (h1.const_mul _))
    filter_upwards [hl] with t ht
    change 22 * X t ^ 3 + 216 ≤ X t ^ 5 + 190 * X t
    have hx := hL.trans ht
    have hx0 : 0 ≤ X t := le_trans (by norm_num) hx
    have hp : 0 ≤ (X t - 149/100) * (X t - 3)^2 *
        (X t ^ 2 + 749/100 * X t + 1615/100) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg _)) (by positivity)
    linarith only [hp, hx0, sq_nonneg (X t), pow_nonneg hx0 3]
  rw [integral_add ((hi 3).const_mul _) (integrable_const _),
    integral_add (hi 5) (h1.const_mul _), integral_const_mul, integral_const_mul,
    h5, integral_const] at hc
  simp only [probReal_univ, one_smul] at hc
  linarith only [hc]

end Dot012

namespace Dot086

theorem reverseCov {ν : Measure ℝ} [IsProbabilityMeasure ν] {S : Set ℝ} {g f : ℝ → ℝ}
    (hS : ∀ᵐ x ∂ν, x ∈ S) (hg : MonotoneOn g S) (hf : AntitoneOn f S)
    (ig : Integrable g ν) (ifn : Integrable f ν)
    (igf : Integrable (fun x => g x * f x) ν) :
    (∫ x, g x * f x ∂ν) ≤ (∫ x, g x ∂ν) * ∫ x, f x ∂ν := by
  have key (x : ℝ) (hx : x ∈ S) : g x * f x + (∫ y, g y * f y ∂ν) ≤
      g x * (∫ y, f y ∂ν) + (∫ y, g y ∂ν) * f x := by
    have he : (∫ y, g x * f x + g y * f y ∂ν) ≤ (∫ y, g x * f y + g y * f x ∂ν) := by
      apply integral_mono_ae ((integrable_const _).add igf)
        ((ifn.const_mul (g x)).add (ig.mul_const (f x)))
      filter_upwards [hS] with y hy
      simp only [Pi.add_apply]
      rcases le_total x y with h | h
      · nlinarith only [mul_nonneg (sub_nonneg.mpr (hg hx hy h)) (sub_nonneg.mpr (hf hx hy h))]
      · nlinarith only [mul_nonneg (sub_nonneg.mpr (hg hy hx h)) (sub_nonneg.mpr (hf hy hx h))]
    rw [integral_add (integrable_const _) igf, integral_add (ifn.const_mul _) (ig.mul_const _),
      integral_const_mul (g x) f, integral_mul_const (f x) g] at he
    simpa only [integral_const, probReal_univ, one_smul] using he
  have ha : (∫ x, g x * f x + (∫ y, g y * f y ∂ν) ∂ν) ≤
      (∫ x, g x * (∫ y, f y ∂ν) + (∫ y, g y ∂ν) * f x ∂ν) :=
    integral_mono_ae (igf.add (integrable_const _))
      ((ig.mul_const _).add (ifn.const_mul _)) (hS.mono key)
  rw [integral_add igf (integrable_const _), integral_add (ig.mul_const _) (ifn.const_mul _),
    integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul] at ha
  linarith only [ha]

end Dot086

namespace DotRad

theorem cap_conclusion {R μ H : ℝ} (hR : 0 < R) (hRtop : R ≤ 917/1000)
    (hmass : 4 * Real.pi / 3 * R ^ 3 * μ ≤ 132/25)
    (hb : 6 * Real.pi / Real.sqrt 5 ≤ R * H)
    (h3 : 22 * H ≤ 225 * μ - 216) : R < 22/25 := by
  have hπ : 314/100 < Real.pi := by linarith [Real.pi_gt_d2]
  have hs : Real.sqrt 5 ≤ 224/100 := by
    apply (Real.sqrt_le_iff).mpr
    norm_num
  have h84 : (84:ℝ)/10 < 6 * Real.pi / Real.sqrt 5 := by
    apply (lt_div_iff₀ (by positivity : 0 < Real.sqrt 5)).mpr
    linarith
  by_contra! hr
  have hμ : μ ≤ 1851/1000 := by
    by_contra! hm
    have h0 : (4:ℝ) * (314/100) / 3 * (22/25) ^ 3 * (1851/1000) ≤
        4 * Real.pi / 3 * R ^ 3 * μ := by
      have hp := hπ.le
      have hmp := hm.le
      gcongr
    exact (by norm_num : ¬(4:ℝ) * (314/100) / 3 * (22/25) ^ 3 * (1851/1000) ≤ 132/25)
      (h0.trans hmass)
  have hh : H ≤ 912/100 := by linarith
  have hu : R * H ≤ (917:ℝ)/1000 * (912/100) :=
    (mul_le_mul_of_nonneg_left hh hR.le).trans (mul_le_mul_of_nonneg_right hRtop (by norm_num))
  linarith only [hu,h84,hb]

end DotRad

namespace DotCap

noncomputable def ν : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun x => ENNReal.ofReal (3 * x ^ 2))

theorem density (f : ℝ → ℝ) :
    (∫ t, f t ∂ν) = 3 * (∫ t in Ioo (0 : ℝ) 1, t ^ 2 * f t) := by
  unfold ν
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_assoc]

theorem prob : IsProbabilityMeasure ν := by
  rw [isProbabilityMeasure_iff_real]
  have h := density (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one] at h
  rw [h, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  norm_num

theorem support : ∀ᵐ x ∂ν, x ∈ Ioo (0 : ℝ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

theorem profile {X : ℝ → ℝ} {M : ℝ}
    (hB : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ X t ∧ X t ≤ M)
    (n : ℕ) : ∀ᵐ x ∂ν, ‖X x ^ n‖ ≤ M ^ n := by
  filter_upwards [support] with x hx
  obtain ⟨hn, hu⟩ := hB x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hn _)]
  exact pow_le_pow_left₀ hn hu _

theorem boundary {X g : ℝ → ℝ} {M : ℝ}
    (hm : Measurable X) (ha : AntitoneOn X (Ioo (0 : ℝ) 1))
    (hB : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ X t ∧ X t ≤ M)
    (hg : MonotoneOn g (Ioo (0 : ℝ) 1))
    (hg1 : (∫ t, g t ∂ν) = 1)
    (hform : ∀ t, g t = Real.log ((1 + t) / (1 - t)) / (3 * t)) :
    (∫ t in Ioo (0 : ℝ) 1, t * Real.log ((1 + t) / (1 - t)) * X t ^ 3) ≤
      (∫ t, X t ^ 3 ∂ν) := by
  let _ := prob
  have ig : Integrable g ν := by
    by_contra h
    rw [integral_undef h] at hg1
    exact zero_ne_one hg1
  have hf : AntitoneOn (fun x => X x ^ 3) (Ioo (0 : ℝ) 1) :=
    fun _ hx _ hy h => pow_le_pow_left₀ (hB _ hy).1 (ha hx hy h) _
  have hm3 : AEStronglyMeasurable (fun t => X t ^ 3) ν := (hm.pow_const _).aestronglyMeasurable
  have h3 := profile hB 3
  have he := Dot086.reverseCov support hg hf ig (Integrable.of_bound hm3 _ h3) (ig.mul_bdd hm3 h3)
  rw [hg1, one_mul, density (fun x => g x * X x ^ 3), ← integral_const_mul] at he
  refine le_trans (le_of_eq (integral_congr_ae ?_)) he
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 := ht.1.ne'
  rw [hform]
  field_simp

end DotCap

theorem Conjectures.Tfc.RadiusSingleStateRadiusCap : (by
    classical
    exact
      ∀ (R : ℝ) (X : ℝ → ℝ),
        let I := Set.Ioo (0 : ℝ) 1
        let L := Real.rpow 5 (1 / 4 : ℝ)
        let M := (391 / 200 : ℝ) ^ 2
        let μ := 3 * (∫ t in I, t ^ 2 * X t)
        0 < R → R ≤ (917 / 1000 : ℝ) → Measurable X → AntitoneOn X I →
        (∀ t ∈ I, L ≤ X t ∧ X t ≤ M) →
        3 * (∫ t in I, t ^ 2 * X t ^ 5) = 35 * μ →
        (4 * Real.pi / 3) * R ^ 3 * μ ≤ (132 / 25 : ℝ) →
        6 * Real.pi / Real.sqrt 5 ≤
          R * (∫ t in I, t * Real.log ((1 + t) / (1 - t)) * X t ^ 3) →
        R < (22 / 25 : ℝ)) := by
  intro R X I L M μ hR hRtop hm ha hB h5 hmass hb
  let _ := DotCap.prob
  have hL : 0 ≤ L := Real.rpow_nonneg (by norm_num) _
  have hB' : ∀ t ∈ I, 0 ≤ X t ∧ X t ≤ M :=
    fun t ht => ⟨hL.trans (hB t ht).1, (hB t ht).2⟩
  have hi (n : ℕ) : Integrable (fun t => X t ^ n) DotCap.ν :=
    Integrable.of_bound ((hm.pow_const _).aestronglyMeasurable) _ (DotCap.profile hB' n)
  have hμ : (∫ t, X t ∂DotCap.ν) = μ := DotCap.density X
  have h5' : (∫ t, X t ^ 5 ∂DotCap.ν) = 35 * (∫ t, X t ∂DotCap.ν) := by
    rw [hμ, DotCap.density]
    exact h5
  have h3 := Dot012.third (DotCap.support.mono (fun t ht => (hB t ht).1)) hi h5'
  rw [hμ] at h3
  obtain ⟨hmono, _, hmean⟩ := Dot031.kernel
  have hupper := DotCap.boundary hm ha hB' hmono ((DotCap.density _).trans hmean) (fun _ => rfl)
  exact DotRad.cap_conclusion hR hRtop hmass (hb.trans (mul_le_mul_of_nonneg_left hupper hR.le)) h3

end
