import Conjectures.Erdos.P1038.Part002L

section
open scoped ENNReal Real BigOperators
open Set MeasureTheory
namespace Erdos1038
noncomputable section
structure ResidualConfiguration (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  weight_pos : ∀ i, 0 < weight i
  sum_weight : ∑ i, weight i = 1
  location : ι → ℝ
  location_mem : ∀ i, location i ∈ Icc (1 : ℝ) 2
def residualPotential {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k x : ℝ) : ℝ :=
  k * Real.log |x| + ∑ i, C.weight i * Real.log |x - C.location i|
def residualNegativeWithPoles {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) : Set ℝ :=
  {x | x = 0 ∨ (∃ i, x = C.location i) ∨ residualPotential C k x < 0}
theorem residual_log_sum_le_right {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∑ i, C.weight i * Real.log |x - C.location i| ≤ Real.log (2 - x) := by
  calc
    ∑ i, C.weight i * Real.log |x - C.location i| ≤
        ∑ i, C.weight i * Real.log (2 - x) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (C.weight_pos i).le
      have hd := C.location_mem i
      have hd1 := hd.1
      have hd2 := hd.2
      have hx0 := hx.1
      have hx1 := hx.2
      have hdx : 0 < C.location i - x := by linarith
      have habs : |x - C.location i| = C.location i - x := by
        rw [abs_of_neg (by linarith)]
        ring
      rw [habs]
      exact Real.log_le_log hdx (sub_le_sub_right hd2 x)
    _ = Real.log (2 - x) := by rw [← Finset.sum_mul, C.sum_weight, one_mul]
theorem residualPotential_neg_on_Ioo_zero_one {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) {k x : ℝ} (hk : 1 ≤ k)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    residualPotential C k x < 0 := by
  have hlogx : Real.log x < 0 := Real.log_neg hx.1 hx.2
  have hklog : k * Real.log x ≤ Real.log x := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk) hlogx.le]
  have hsum := residual_log_sum_le_right C hx
  have htwo : 0 < 2 - x := by linarith [hx.2]
  have hprodpos : 0 < x * (2 - x) := mul_pos hx.1 htwo
  have hprodlt : x * (2 - x) < 1 := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hx.2)]
  have hlogprod : Real.log (x * (2 - x)) < 0 :=
    Real.log_neg hprodpos hprodlt
  have hadd : Real.log x + Real.log (2 - x) = Real.log (x * (2 - x)) := by
    rw [Real.log_mul hx.1.ne' htwo.ne']
  rw [residualPotential, abs_of_pos hx.1]
  linarith
theorem residual_log_sum_le_left {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) {r : ℝ} (hr : 0 < r) :
    ∑ i, C.weight i * Real.log |(-r) - C.location i| ≤ Real.log (2 + r) := by
  calc
    ∑ i, C.weight i * Real.log |(-r) - C.location i| ≤
        ∑ i, C.weight i * Real.log (2 + r) := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (C.weight_pos i).le
      have hd := C.location_mem i
      have hd1 := hd.1
      have hd2 := hd.2
      have habs : |(-r) - C.location i| = C.location i + r := by
        rw [abs_of_neg (by linarith)]
        ring
      rw [habs]
      have hlocpos : 0 < C.location i + r := by linarith [hd1, hr]
      have htwopos : 0 < 2 + r := by linarith [hr]
      have hle : C.location i + r ≤ 2 + r := by linarith [hd2]
      exact Real.strictMonoOn_log.monotoneOn hlocpos htwopos hle
    _ = Real.log (2 + r) := by rw [← Finset.sum_mul, C.sum_weight, one_mul]
theorem residualPotential_neg_on_left_window {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) {k r : ℝ} (hk : 1 ≤ k)
    (hr : r ∈ Ioo (0 : ℝ) (Real.sqrt 2 - 1)) :
    residualPotential C k (-r) < 0 := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrtSq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrtlt : Real.sqrt 2 < 2 := by nlinarith
  have hr1 : r < 1 := by linarith [hr.2, hsqrtlt]
  have hlogr : Real.log r < 0 := Real.log_neg hr.1 hr1
  have hklog : k * Real.log r ≤ Real.log r := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk) hlogr.le]
  have hsum := residual_log_sum_le_left C hr.1
  have htwo : 0 < 2 + r := by linarith [hr.1]
  have hprodpos : 0 < r * (2 + r) := mul_pos hr.1 htwo
  have hsquare : (r + 1) ^ 2 < (Real.sqrt 2) ^ 2 := by
    have hdiff : 0 < Real.sqrt 2 - (r + 1) := by linarith [hr.2]
    have hsumpos : 0 < Real.sqrt 2 + (r + 1) := by linarith [hsqrt, hr.1]
    nlinarith [mul_pos hdiff hsumpos]
  have hprodlt : r * (2 + r) < 1 := by nlinarith
  have hlogprod : Real.log (r * (2 + r)) < 0 :=
    Real.log_neg hprodpos hprodlt
  have hadd : Real.log r + Real.log (2 + r) = Real.log (r * (2 + r)) := by
    rw [Real.log_mul hr.1.ne' htwo.ne']
  rw [residualPotential, abs_neg, abs_of_pos hr.1]
  linarith
theorem endpointWindow_subset_residualNegativeWithPoles
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k : ℝ} (hk : 1 ≤ k) :
    Ioo (1 - Real.sqrt 2) 1 ⊆ residualNegativeWithPoles C k := by
  intro x hx
  change x = 0 ∨ (∃ i, x = C.location i) ∨ residualPotential C k x < 0
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · right
    right
    have hxlow := hx.1
    have hr : -x ∈ Ioo (0 : ℝ) (Real.sqrt 2 - 1) := by
      constructor <;> linarith
    simpa only [neg_neg] using! residualPotential_neg_on_left_window C hk hr
  · exact Or.inl rfl
  · right
    right
    exact residualPotential_neg_on_Ioo_zero_one C hk ⟨hxpos, hx.2⟩
theorem endpointWindow_volume_le {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) {k : ℝ} (hk : 1 ≤ k) :
    ENNReal.ofReal (Real.sqrt 2) ≤ volume (residualNegativeWithPoles C k) := by
  have hmono : volume (Ioo (1 - Real.sqrt 2) 1) ≤
      volume (residualNegativeWithPoles C k) :=
    measure_mono (endpointWindow_subset_residualNegativeWithPoles C hk)
  rw [Real.volume_Ioo] at hmono
  simpa [show (1 : ℝ) - (1 - Real.sqrt 2) = Real.sqrt 2 by ring] using! hmono
end
end Erdos1038
end
section
open Set
open scoped BigOperators
namespace Erdos1038
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
omit [Fintype ι] in
theorem sum_cumulativeIncrement
    (s : Finset ι) (w : ι → ℝ) (F : ℝ → ℝ) :
    (∑ i ∈ s,
        (F ((∑ j ∈ s with j < i, w j) + w i) -
          F (∑ j ∈ s with j < i, w j))) =
      F (∑ i ∈ s, w i) - F 0 := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
      have has : a ∉ s := by
        intro has
        exact (lt_irrefl a) (ha a has)
      have hinner (i : ι) (hi : i ∈ s) :
          (∑ j ∈ insert a s with j < i, w j) =
            ∑ j ∈ s with j < i, w j := by
        rw [Finset.filter_insert]
        simp only [not_lt_of_ge (ha i hi).le, ↓reduceIte]
      have htop :
          (∑ j ∈ insert a s with j < a, w j) = ∑ j ∈ s, w j := by
        have hfilter :
            Finset.filter (fun j : ι ↦ j < a) (insert a s) = s := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hjaEq | hjs, hja⟩
            · exact False.elim ((ne_of_lt hja) hjaEq)
            · exact hjs
          · intro hjs
            exact ⟨Or.inr hjs, ha j hjs⟩
        rw [hfilter]
      rw [Finset.sum_insert has, Finset.sum_insert has]
      have hold :
          (∑ i ∈ s,
              (F ((∑ j ∈ insert a s with j < i, w j) + w i) -
                F (∑ j ∈ insert a s with j < i, w j))) =
            ∑ i ∈ s,
              (F ((∑ j ∈ s with j < i, w j) + w i) -
                F (∑ j ∈ s with j < i, w j)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hinner i hi]
      rw [hold, ih, htop]
      rw [add_comm (w a) (∑ i ∈ s, w i)]
      ring
def orderedResidualLeftMass (C : ResidualConfiguration ι) (i : ι) : ℝ :=
  ∑ j : ι with j < i, C.weight j
def orderedResidualRightMass (C : ResidualConfiguration ι) (i : ι) : ℝ :=
  ∑ j : ι with j ≤ i, C.weight j
lemma orderedResidualLeftMass_mem_Icc
    (C : ResidualConfiguration ι) (i : ι) :
    orderedResidualLeftMass C i ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun j _ ↦ (C.weight_pos j).le
  · rw [← C.sum_weight]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by simp)
      (fun j _ _ ↦ (C.weight_pos j).le)
lemma orderedResidualRightMass_mem_Icc
    (C : ResidualConfiguration ι) (i : ι) :
    orderedResidualRightMass C i ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun j _ ↦ (C.weight_pos j).le
  · rw [← C.sum_weight]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by simp)
      (fun j _ _ ↦ (C.weight_pos j).le)
lemma orderedResidualRightMass_eq_left_add_weight
    (C : ResidualConfiguration ι) (i : ι) :
    orderedResidualRightMass C i =
      orderedResidualLeftMass C i + C.weight i := by
  have hfilter :
      Finset.filter (fun j : ι ↦ j ≤ i) Finset.univ =
        insert i (Finset.filter (fun j : ι ↦ j < i) Finset.univ) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · intro hji
      exact hji.eq_or_lt.elim Or.inl Or.inr
    · rintro (rfl | hji)
      · exact le_rfl
      · exact hji.le
  unfold orderedResidualRightMass orderedResidualLeftMass
  rw [hfilter, Finset.sum_insert (by simp)]
  ring
lemma orderedResidualLeftMass_lt_rightMass
    (C : ResidualConfiguration ι) (i : ι) :
    orderedResidualLeftMass C i < orderedResidualRightMass C i := by
  rw [orderedResidualRightMass_eq_left_add_weight]
  linarith [C.weight_pos i]
theorem sum_apply_orderedResidualRight_sub_left
    (C : ResidualConfiguration ι) (F : ℝ → ℝ) :
    (∑ i, (F (orderedResidualRightMass C i) -
      F (orderedResidualLeftMass C i))) = F 1 - F 0 := by
  have htel := sum_cumulativeIncrement (Finset.univ : Finset ι) C.weight F
  rw [C.sum_weight] at htel
  calc
    (∑ i, (F (orderedResidualRightMass C i) -
        F (orderedResidualLeftMass C i))) =
        ∑ i,
          (F (orderedResidualLeftMass C i + C.weight i) -
            F (orderedResidualLeftMass C i)) := by
      apply Finset.sum_congr rfl
      intro i _hi
      rw [orderedResidualRightMass_eq_left_add_weight]
    _ = F 1 - F 0 := by
      simpa only [orderedResidualLeftMass] using! htel
theorem sum_apply_orderedResidualRight_sub_left_Icc
    (C : ResidualConfiguration ι) (F : Icc (0 : ℝ) 1 → ℝ) :
    (∑ i,
        (F ⟨orderedResidualRightMass C i,
            orderedResidualRightMass_mem_Icc C i⟩ -
          F ⟨orderedResidualLeftMass C i,
            orderedResidualLeftMass_mem_Icc C i⟩)) =
      F ⟨1, by constructor <;> norm_num⟩ -
        F ⟨0, by constructor <;> norm_num⟩ := by
  let F' : ℝ → ℝ := fun x ↦
    if hx : x ∈ Icc (0 : ℝ) 1 then F ⟨x, hx⟩ else 0
  have htel := sum_apply_orderedResidualRight_sub_left C F'
  simpa only [F', dif_pos (orderedResidualRightMass_mem_Icc C _),
    dif_pos (orderedResidualLeftMass_mem_Icc C _),
    show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num,
    show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num] using! htel
lemma orderedResidualRightMass_le_leftMass_of_lt
    (C : ResidualConfiguration ι) {i j : ι} (hij : i < j) :
    orderedResidualRightMass C i ≤ orderedResidualLeftMass C j := by
  unfold orderedResidualRightMass orderedResidualLeftMass
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.trans_lt hij)
    (fun x _ _ ↦ (C.weight_pos x).le)
def platformResidualBlockLeft
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (i : ι) : ℝ :=
  platformReferenceCut k a hk ha ha2 hthreshold
    ⟨orderedResidualLeftMass C i,
      orderedResidualLeftMass_mem_Icc C i⟩
def platformResidualBlockRight
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (i : ι) : ℝ :=
  platformReferenceCut k a hk ha ha2 hthreshold
    ⟨orderedResidualRightMass C i,
      orderedResidualRightMass_mem_Icc C i⟩
lemma platformResidualBlockLeft_mem_Icc
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (i : ι) :
    platformResidualBlockLeft C k a hk ha ha2 hthreshold i ∈
      Icc (0 : ℝ) Real.pi := by
  exact platformReferenceCut_mem_Icc k a hk ha ha2 hthreshold _
lemma platformResidualBlockRight_mem_Icc
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (i : ι) :
    platformResidualBlockRight C k a hk ha ha2 hthreshold i ∈
      Icc (0 : ℝ) Real.pi := by
  exact platformReferenceCut_mem_Icc k a hk ha ha2 hthreshold _
theorem platformResidualBlockLeft_lt_right
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (i : ι) :
    platformResidualBlockLeft C k a hk ha ha2 hthreshold i <
      platformResidualBlockRight C k a hk ha ha2 hthreshold i := by
  exact platformReferenceCut_strictMono k a hk ha ha2 hthreshold
    (orderedResidualLeftMass_lt_rightMass C i)
theorem platformResidualBlocks_ordered
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) {i j : ι} (hij : i < j) :
    platformResidualBlockRight C k a hk ha ha2 hthreshold i ≤
      platformResidualBlockLeft C k a hk ha ha2 hthreshold j := by
  exact (platformReferenceCut_strictMono k a hk ha ha2 hthreshold).monotone
    (orderedResidualRightMass_le_leftMass_of_lt C hij)
theorem platformReferenceIntervalMass_residualBlock
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (i : ι) :
    platformReferenceIntervalMass k a
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i) =
      C.weight i := by
  rw [platformResidualBlockLeft, platformResidualBlockRight,
    platformReferenceIntervalMass_cut k a hk ha ha2 hthreshold
      (orderedResidualLeftMass_lt_rightMass C i).le]
  change orderedResidualRightMass C i - orderedResidualLeftMass C i =
    C.weight i
  rw [orderedResidualRightMass_eq_left_add_weight]
  ring
end
end Erdos1038
end
section
open Set MeasureTheory
open scoped BigOperators
namespace Erdos1038
noncomputable section
def platformAdjointCumulative
    (a xMinus xPlus sigmaMinus sigmaPlus theta : ℝ) : ℝ :=
  platformAdjointIntervalMass
    a xMinus xPlus sigmaMinus sigmaPlus 0 theta
lemma platformAdjointCumulative_zero
    (a xMinus xPlus sigmaMinus sigmaPlus : ℝ) :
    platformAdjointCumulative
      a xMinus xPlus sigmaMinus sigmaPlus 0 = 0 := by
  simp [platformAdjointCumulative, platformAdjointIntervalMass]
lemma platformAdjointCumulative_sub
    {a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2)
    (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) :
    platformAdjointCumulative
          a xMinus xPlus sigmaMinus sigmaPlus right -
        platformAdjointCumulative
          a xMinus xPlus sigmaMinus sigmaPlus left =
      platformAdjointIntervalMass
        a xMinus xPlus sigmaMinus sigmaPlus left right := by
  let density : ℝ → ℝ := platformAngularAdjointDensity
    a xMinus xPlus sigmaMinus sigmaPlus
  have hwhole : IntervalIntegrable density volume 0 Real.pi :=
    intervalIntegrable_platformAngularAdjointDensity hxMinus hxPlus ha2
  have hleftInt : IntervalIntegrable density volume 0 left := by
    apply hwhole.mono_set
    rw [uIcc_of_le Real.pi_pos.le, uIcc_of_le hleft]
    exact Icc_subset_Icc_right (hle.trans hright)
  have hrightInt : IntervalIntegrable density volume left right := by
    apply hwhole.mono_set
    rw [uIcc_of_le Real.pi_pos.le, uIcc_of_le hle]
    exact Icc_subset_Icc hleft hright
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    hleftInt hrightInt
  have hdiff :
      (∫ theta : ℝ in 0..right, density theta) -
          ∫ theta : ℝ in 0..left, density theta =
        ∫ theta : ℝ in left..right, density theta := by
    linarith
  unfold platformAdjointCumulative platformAdjointIntervalMass
  change
    (1 / Real.pi * ∫ theta : ℝ in 0..right, density theta) -
        1 / Real.pi * ∫ theta : ℝ in 0..left, density theta =
      1 / Real.pi * ∫ theta : ℝ in left..right, density theta
  rw [← mul_sub, hdiff]
lemma platformAdjointCumulative_pi
    {a xMinus xPlus sigmaMinus sigmaPlus : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) (ha2 : a < 2) :
    platformAdjointCumulative
        a xMinus xPlus sigmaMinus sigmaPlus Real.pi =
      platformAdjointMass a xMinus xPlus sigmaMinus sigmaPlus := by
  unfold platformAdjointCumulative platformAdjointIntervalMass
  rw [integral_platformAngularAdjointDensity hxMinus hxPlus ha2]
  field_simp [Real.pi_ne_zero]
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
theorem sum_platformAdjointIntervalMass_residualBlocks
    (C : ResidualConfiguration ι)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (xMinus xPlus sigmaMinus sigmaPlus : ℝ)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a) :
    (∑ i, platformAdjointIntervalMass
        a xMinus xPlus sigmaMinus sigmaPlus
          (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
          (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) =
      platformAdjointMass a xMinus xPlus sigmaMinus sigmaPlus := by
  let G : Icc (0 : ℝ) 1 → ℝ := fun u ↦
    platformAdjointCumulative a xMinus xPlus sigmaMinus sigmaPlus
      (platformReferenceCut k a hk ha ha2 hthreshold u)
  have htel := sum_apply_orderedResidualRight_sub_left_Icc C G
  have hblocks :
      (∑ i, platformAdjointIntervalMass
          a xMinus xPlus sigmaMinus sigmaPlus
            (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
            (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) =
        ∑ i,
          (G ⟨orderedResidualRightMass C i,
              orderedResidualRightMass_mem_Icc C i⟩ -
            G ⟨orderedResidualLeftMass C i,
              orderedResidualLeftMass_mem_Icc C i⟩) := by
    apply Finset.sum_congr rfl
    intro i _hi
    rw [← platformAdjointCumulative_sub hxMinus hxPlus ha2
      (platformResidualBlockLeft_mem_Icc
        C k a hk ha ha2 hthreshold i).1
      (platformResidualBlockLeft_lt_right
        C k a hk ha ha2 hthreshold i).le
      (platformResidualBlockRight_mem_Icc
        C k a hk ha ha2 hthreshold i).2]
    rfl
  rw [hblocks, htel]
  dsimp only [G]
  rw [platformReferenceCut_one, platformReferenceCut_zero,
    platformAdjointCumulative_pi hxMinus hxPlus ha2,
    platformAdjointCumulative_zero, sub_zero]
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
lemma addCircle_dist_coe_coe_eq_abs_sub
    {theta phi : ℝ} (habs : |theta - phi| ≤ Real.pi) :
    dist (theta : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi))) = |theta - phi| := by
  rw [dist_eq_norm]
  change ‖((theta - phi : ℝ) : (AddCircle (2 * Real.pi)))‖ = |theta - phi|
  exact (AddCircle.norm_coe_eq_abs_iff
    (2 * Real.pi) (by positivity)).2 (by
      rw [abs_of_pos Real.two_pi_pos]
      linarith)
lemma sin_half_addCircle_dist_neg_coe_coe
    {theta phi : ℝ} (htheta : theta ∈ Icc (0 : ℝ) Real.pi)
    (hphi : phi ∈ Icc (0 : ℝ) Real.pi) :
    Real.sin
        (dist ((-theta : ℝ) : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi))) / 2) =
      Real.sin ((theta + phi) / 2) := by
  have hsum0 : 0 ≤ theta + phi := by linarith [htheta.1, hphi.1]
  have hsum2pi : theta + phi ≤ 2 * Real.pi := by
    linarith [htheta.2, hphi.2]
  have hnorm := addCircle_norm_coe_eq_min_wrap
    (theta + phi) hsum0 hsum2pi
  have hdist :
      dist ((-theta : ℝ) : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi))) =
        min (theta + phi) (2 * Real.pi - (theta + phi)) := by
    rw [dist_eq_norm]
    rw [← AddCircle.coe_sub]
    rw [show -theta - phi = -(theta + phi) by ring,
      AddCircle.coe_neg]
    rw [norm_neg]
    exact hnorm
  rw [hdist]
  rcases le_total (theta + phi) Real.pi with hle | hge
  · rw [min_eq_left (by linarith)]
  · rw [min_eq_right (by linarith)]
    rw [show (2 * Real.pi - (theta + phi)) / 2 =
        Real.pi - (theta + phi) / 2 by ring,
      Real.sin_pi_sub]
lemma circleLogDeficitAt_coe_coe
    {theta phi : ℝ} (htheta : theta ∈ Icc (0 : ℝ) Real.pi)
    (hphi : phi ∈ Icc (0 : ℝ) Real.pi) :
    circleLogDeficitAt (theta : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi))) =
      -Real.log (Real.sin (|theta - phi| / 2)) := by
  have habs : |theta - phi| ≤ Real.pi := by
    rw [abs_le]
    constructor <;> linarith [htheta.1, htheta.2, hphi.1, hphi.2]
  unfold circleLogDeficitAt
  rw [show dist (phi : (AddCircle (2 * Real.pi))) (theta : (AddCircle (2 * Real.pi))) =
      dist (theta : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi))) by exact dist_comm _ _,
    addCircle_dist_coe_coe_eq_abs_sub habs]
lemma circleLogDeficitAt_neg_coe_coe
    {theta phi : ℝ} (htheta : theta ∈ Icc (0 : ℝ) Real.pi)
    (hphi : phi ∈ Icc (0 : ℝ) Real.pi) :
    circleLogDeficitAt ((-theta : ℝ) : (AddCircle (2 * Real.pi)))
        (phi : (AddCircle (2 * Real.pi))) =
      -Real.log (Real.sin ((theta + phi) / 2)) := by
  unfold circleLogDeficitAt
  rw [show dist (phi : (AddCircle (2 * Real.pi))) ((-theta : ℝ) : (AddCircle (2 * Real.pi))) =
      dist ((-theta : ℝ) : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi))) by
        exact dist_comm _ _,
    sin_half_addCircle_dist_neg_coe_coe htheta hphi]
lemma platformAngularDistance_sub_factor
    (a theta phi : ℝ) :
    platformAngularDistance a theta - platformAngularDistance a phi =
      4 * platformCapacity a *
        Real.sin ((theta + phi) / 2) *
        Real.sin ((theta - phi) / 2) := by
  have hcos : Real.cos phi - Real.cos theta =
      2 * Real.sin ((theta + phi) / 2) *
        Real.sin ((theta - phi) / 2) := by
    rw [Real.cos_sub_cos]
    rw [show (phi + theta) / 2 = (theta + phi) / 2 by ring,
      show (phi - theta) / 2 = -((theta - phi) / 2) by ring,
      Real.sin_neg]
    ring
  calc
    platformAngularDistance a theta - platformAngularDistance a phi =
        platformRadius a * (Real.cos phi - Real.cos theta) := by
      unfold platformAngularDistance
      ring
    _ = 4 * platformCapacity a *
        Real.sin ((theta + phi) / 2) *
        Real.sin ((theta - phi) / 2) := by
      rw [hcos]
      unfold platformRadius platformCapacity
      ring
lemma abs_platformAngularDistance_sub_factor
    {a theta phi : ℝ} (ha2 : a < 2)
    (htheta : theta ∈ Icc (0 : ℝ) Real.pi)
    (hphi : phi ∈ Icc (0 : ℝ) Real.pi) :
    |platformAngularDistance a theta - platformAngularDistance a phi| =
      4 * platformCapacity a *
        Real.sin ((theta + phi) / 2) *
        Real.sin (|theta - phi| / 2) := by
  have hcap : 0 < platformCapacity a := platformCapacity_pos ha2
  have hsum0 : 0 ≤ (theta + phi) / 2 := by linarith [htheta.1, hphi.1]
  have hsumpi : (theta + phi) / 2 ≤ Real.pi := by
    linarith [htheta.2, hphi.2]
  have hsinSum : 0 ≤ Real.sin ((theta + phi) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hsum0 hsumpi
  have hdiff : |(theta - phi) / 2| ≤ Real.pi := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have habs : |theta - phi| ≤ Real.pi := by
      rw [abs_le]
      constructor <;> linarith [htheta.1, htheta.2, hphi.1, hphi.2]
    linarith [habs, Real.pi_pos]
  rw [platformAngularDistance_sub_factor, abs_mul, abs_mul,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hcap,
    abs_of_nonneg hsinSum,
    Real.abs_sin_eq_sin_abs_of_abs_le_pi hdiff,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
theorem log_abs_platformAngularDistance_sub
    {a theta phi : ℝ} (ha2 : a < 2)
    (htheta : theta ∈ Ioo (0 : ℝ) Real.pi)
    (hphi : phi ∈ Ioo (0 : ℝ) Real.pi) (hne : theta ≠ phi) :
    Real.log
        |platformAngularDistance a theta - platformAngularDistance a phi| =
      Real.log (platformCapacity a) + 2 * Real.log 2 +
        Real.log (Real.sin ((theta + phi) / 2)) +
        Real.log (Real.sin (|theta - phi| / 2)) := by
  have hcap : 0 < platformCapacity a := platformCapacity_pos ha2
  have hsum0 : 0 < (theta + phi) / 2 := by linarith [htheta.1, hphi.1]
  have hsumpi : (theta + phi) / 2 < Real.pi := by
    linarith [htheta.2, hphi.2]
  have hsinSum : 0 < Real.sin ((theta + phi) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hsum0 hsumpi
  have habsDiff : 0 < |theta - phi| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have habsDiffPi : |theta - phi| / 2 < Real.pi := by
    have habs : |theta - phi| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [htheta.1, htheta.2, hphi.1, hphi.2,
        Real.pi_pos]
    linarith
  have hsinDiff : 0 < Real.sin (|theta - phi| / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) habsDiffPi
  rw [abs_platformAngularDistance_sub_factor ha2
      ⟨htheta.1.le, htheta.2.le⟩ ⟨hphi.1.le, hphi.2.le⟩,
    Real.log_mul
      (mul_ne_zero
        (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hcap.ne')
        hsinSum.ne')
      hsinDiff.ne',
    Real.log_mul
      (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hcap.ne')
      hsinSum.ne',
    Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hcap.ne',
    show Real.log (4 : ℝ) = 2 * Real.log 2 by
      rw [show (4 : ℝ) = 2 * 2 by norm_num,
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
          (by norm_num : (2 : ℝ) ≠ 0)]
      ring]
  ring
theorem log_abs_platformAngularDistance_sub_eq_circleDeficits
    {a theta phi : ℝ} (ha2 : a < 2)
    (htheta : theta ∈ Ioo (0 : ℝ) Real.pi)
    (hphi : phi ∈ Ioo (0 : ℝ) Real.pi) (hne : theta ≠ phi) :
    Real.log
        |platformAngularDistance a theta - platformAngularDistance a phi| =
      Real.log (platformCapacity a) + 2 * Real.log 2 -
        circleLogDeficitAt (theta : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi))) -
        circleLogDeficitAt ((-theta : ℝ) : (AddCircle (2 * Real.pi)))
          (phi : (AddCircle (2 * Real.pi))) := by
  rw [log_abs_platformAngularDistance_sub ha2 htheta hphi hne,
    circleLogDeficitAt_coe_coe
      ⟨htheta.1.le, htheta.2.le⟩ ⟨hphi.1.le, hphi.2.le⟩,
    circleLogDeficitAt_neg_coe_coe
      ⟨htheta.1.le, htheta.2.le⟩ ⟨hphi.1.le, hphi.2.le⟩]
  ring
end
end Erdos1038
end
section
open Set MeasureTheory
open scoped ENNReal
namespace Erdos1038
noncomputable section
def normalizedCircleLogEnergy
    (H Q R : ℝ) (deficit : ℝ≥0∞) : ℝ :=
  Real.log H + 2 * Real.log 2 - deficit.toReal / (2 * Q * R)
def platformNormalizedCircleLogEnergy
    (k a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ) : ℝ :=
  normalizedCircleLogEnergy
    (platformCapacity a)
    (platformReferenceCircleRadius k a left right)
    (platformAdjointCircleRadius
      a xMinus xPlus sigmaMinus sigmaPlus left right)
    (circleDensityLogDeficit
      (platformReferenceCircleDensity k a left right)
      (platformAdjointCircleDensity
        a xMinus xPlus sigmaMinus sigmaPlus left right))
def platformDeficitBlockEnergy
    (k a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ) : ℝ :=
  platformReferenceIntervalMass k a left right *
      platformAdjointIntervalMass
        a xMinus xPlus sigmaMinus sigmaPlus left right *
    platformNormalizedCircleLogEnergy
      k a xMinus xPlus sigmaMinus sigmaPlus left right
theorem platformCircleDensity_logDeficit_ne_top
    {k a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) :
    circleDensityLogDeficit
        (platformReferenceCircleDensity k a left right)
        (platformAdjointCircleDensity
          a xMinus xPlus sigmaMinus sigmaPlus left right) ≠ ∞ := by
  apply ne_top_of_le_ne_top
    (platformCircleTwoArcEnergy_ne_top
      k a xMinus xPlus sigmaMinus sigmaPlus left right)
  exact platformCircleDensity_logDeficit_le_twoArcEnergy
    hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
    hleft hle hright
theorem centered_normalizedCircleLogEnergy_le_platform
    {k a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hlt : left < right)
    (hright : right ≤ Real.pi) :
    normalizedCircleLogEnergy
        (platformCapacity a)
        (platformReferenceCircleRadius k a left right)
        (platformAdjointCircleRadius
          a xMinus xPlus sigmaMinus sigmaPlus left right)
        (circleLogTwoArcEnergy
          (platformReferenceCircleRadius k a left right)
          (platformAdjointCircleRadius
            a xMinus xPlus sigmaMinus sigmaPlus left right) 0) ≤
      platformNormalizedCircleLogEnergy
        k a xMinus xPlus sigmaMinus sigmaPlus left right := by
  have hk0 : 0 ≤ k := le_trans (by norm_num) hk
  have hQ : 0 < platformReferenceCircleRadius k a left right :=
    platformReferenceCircleRadius_pos hk ha ha2 hthreshold
      hleft hlt hright
  have hR : 0 < platformAdjointCircleRadius
      a xMinus xPlus sigmaMinus sigmaPlus left right :=
    platformAdjointCircleRadius_pos
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hleft hlt hright
  unfold normalizedCircleLogEnergy platformNormalizedCircleLogEnergy
  exact normalized_log_energy_ge_of_deficit_le hQ hR
    (platformCircleDensity_logDeficit_le_twoArcEnergy
      hk0 ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
      hleft hlt.le hright)
    (platformCircleTwoArcEnergy_ne_top
      k a xMinus xPlus sigmaMinus sigmaPlus left right)
theorem platformDeficitBlockEnergy_div_masses
    {k a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hlt : left < right)
    (hright : right ≤ Real.pi) :
    platformDeficitBlockEnergy
          k a xMinus xPlus sigmaMinus sigmaPlus left right /
        (platformReferenceIntervalMass k a left right *
          platformAdjointIntervalMass
            a xMinus xPlus sigmaMinus sigmaPlus left right) =
      platformNormalizedCircleLogEnergy
        k a xMinus xPlus sigmaMinus sigmaPlus left right := by
  have hk0 : 0 ≤ k := le_trans (by norm_num) hk
  have hQ : 0 < platformReferenceCircleRadius k a left right :=
    platformReferenceCircleRadius_pos hk ha ha2 hthreshold
      hleft hlt hright
  have hR : 0 < platformAdjointCircleRadius
      a xMinus xPlus sigmaMinus sigmaPlus left right :=
    platformAdjointCircleRadius_pos
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hleft hlt hright
  have hq : 0 < platformReferenceIntervalMass k a left right := by
    rw [platformReferenceIntervalMass_eq_endpoint_mul_radius hk0 ha ha2.le]
    exact div_pos
      (mul_pos (platformAPi_pos hk0 ha ha2.le) hQ) Real.pi_pos
  have hr : 0 < platformAdjointIntervalMass
      a xMinus xPlus sigmaMinus sigmaPlus left right := by
    rw [platformAdjointIntervalMass_eq_endpoint_mul_radius
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2]
    exact div_pos
      (mul_pos
        (platformBPi_pos hxMinus hxPlus hsigmaMinus hsigmaPlus ha2) hR)
      Real.pi_pos
  unfold platformDeficitBlockEnergy
  field_simp [hq.ne', hr.ne']
theorem centered_normalizedCircleLogEnergy_le_deficitBlockEnergy_div
    {k a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hlt : left < right)
    (hright : right ≤ Real.pi) :
    normalizedCircleLogEnergy
        (platformCapacity a)
        (platformReferenceCircleRadius k a left right)
        (platformAdjointCircleRadius
          a xMinus xPlus sigmaMinus sigmaPlus left right)
        (circleLogTwoArcEnergy
          (platformReferenceCircleRadius k a left right)
          (platformAdjointCircleRadius
            a xMinus xPlus sigmaMinus sigmaPlus left right) 0) ≤
      platformDeficitBlockEnergy
          k a xMinus xPlus sigmaMinus sigmaPlus left right /
        (platformReferenceIntervalMass k a left right *
          platformAdjointIntervalMass
            a xMinus xPlus sigmaMinus sigmaPlus left right) := by
  rw [platformDeficitBlockEnergy_div_masses hk ha ha2 hthreshold
    hxMinus hxPlus hsigmaMinus hsigmaPlus hleft hlt hright]
  exact centered_normalizedCircleLogEnergy_le_platform
    hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
    hleft hlt hright
end
end Erdos1038
end
section
open MeasureTheory
namespace Erdos1038
noncomputable section
lemma integral_cos_mul_centered {m Q : ℝ} (hm : m ≠ 0) :
    (∫ x : ℝ in -Q..Q, Real.cos (m * x)) =
      2 * Real.sin (m * Q) / m := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos hm,
    integral_cos]
  rw [show m * -Q = -(m * Q) by ring, Real.sin_neg]
  simp only [smul_eq_mul, sub_neg_eq_add, div_eq_mul_inv]
  ring
lemma integral_sin_mul_centered {m Q : ℝ} (hm : m ≠ 0) :
    (∫ x : ℝ in -Q..Q, Real.sin (m * x)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left Real.sin hm,
    integral_sin]
  rw [show m * -Q = -(m * Q) by ring, Real.cos_neg]
  simp
lemma integral_cos_positiveFrequency_centered (n : ℕ) {Q : ℝ}
    (hQ : Q ≠ 0) :
    (∫ x : ℝ in -Q..Q,
      Real.cos (((n + 1 : ℕ) : ℝ) * x)) =
      2 * Q * Real.sinc (((n + 1 : ℕ) : ℝ) * Q) := by
  have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [integral_cos_mul_centered hm, Real.sinc_of_ne_zero (mul_ne_zero hm hQ)]
  field_simp [hm]
lemma integral_sin_positiveFrequency_centered (n : ℕ) (Q : ℝ) :
    (∫ x : ℝ in -Q..Q,
      Real.sin (((n + 1 : ℕ) : ℝ) * x)) = 0 := by
  exact integral_sin_mul_centered (by positivity)
lemma integral_cos_frequency_sub_centered
    {m theta R : ℝ} (hm : m ≠ 0) :
    (∫ phi : ℝ in -R..R, Real.cos (m * (theta - phi))) =
      Real.cos (m * theta) * (2 * Real.sin (m * R) / m) := by
  have hcos : IntervalIntegrable (fun phi : ℝ ↦ Real.cos (m * phi))
      volume (-R) R := by
    simpa only [Function.comp_apply, id_eq] using!
      (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).intervalIntegrable (-R) R
  have hsin : IntervalIntegrable (fun phi : ℝ ↦ Real.sin (m * phi))
      volume (-R) R := by
    simpa only [Function.comp_apply, id_eq] using!
      (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).intervalIntegrable (-R) R
  have hpoint : (fun phi : ℝ ↦ Real.cos (m * (theta - phi))) =
      fun phi ↦ Real.cos (m * theta) * Real.cos (m * phi) +
        Real.sin (m * theta) * Real.sin (m * phi) := by
    funext phi
    rw [mul_sub, Real.cos_sub]
  rw [hpoint, intervalIntegral.integral_add
    (hcos.const_mul _) (hsin.const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cos_mul_centered hm, integral_sin_mul_centered hm]
  ring
lemma iteratedIntegral_cos_frequency_sub_centered
    {m Q R : ℝ} (hm : m ≠ 0) :
    (∫ theta : ℝ in -Q..Q,
      ∫ phi : ℝ in -R..R, Real.cos (m * (theta - phi))) =
      (2 * Real.sin (m * Q) / m) *
        (2 * Real.sin (m * R) / m) := by
  simp_rw [integral_cos_frequency_sub_centered hm]
  rw [intervalIntegral.integral_mul_const,
    integral_cos_mul_centered hm]
lemma iteratedIntegral_cos_positiveFrequency_sub_centered
    (n : ℕ) {Q R : ℝ} (hQ : Q ≠ 0) (hR : R ≠ 0) :
    (∫ theta : ℝ in -Q..Q,
      ∫ phi : ℝ in -R..R,
        Real.cos (((n + 1 : ℕ) : ℝ) * (theta - phi))) =
      4 * Q * R *
        (Real.sinc (((n + 1 : ℕ) : ℝ) * Q) *
          Real.sinc (((n + 1 : ℕ) : ℝ) * R)) := by
  have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [iteratedIntegral_cos_frequency_sub_centered hm,
    Real.sinc_of_ne_zero (mul_ne_zero hm hQ),
    Real.sinc_of_ne_zero (mul_ne_zero hm hR)]
  field_simp [hm]
  ring
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
def circleAbelLogKernel (rho u : ℝ) : ℝ :=
  Real.log ‖(1 : ℂ) - (rho : ℂ) * Complex.exp (u * Complex.I)‖
lemma norm_rho_mul_exp_mul_I (rho u : ℝ) :
    ‖(rho : ℂ) * Complex.exp (u * Complex.I)‖ = |rho| := by
  rw [norm_mul, Complex.norm_exp]
  simp
theorem hasSum_circleAbelLogKernel
    {rho : ℝ} (hrho : |rho| < 1) (u : ℝ) :
    HasSum
        (fun n : ℕ ↦
          -(rho ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * u) /
            ((n + 1 : ℕ) : ℝ)))
        (circleAbelLogKernel rho u) := by
  let z : ℂ := (rho : ℂ) * Complex.exp (u * Complex.I)
  have hz : ‖z‖ < 1 := by
    simpa only [z, norm_rho_mul_exp_mul_I] using! hrho
  have hcomplex : HasSum (fun n : ℕ ↦ z ^ n / n) (-Complex.log (1 - z)) :=
    Complex.hasSum_taylorSeries_neg_log hz
  have hreal : HasSum (fun n : ℕ ↦ -((z ^ n / n).re))
      (Real.log ‖1 - z‖) := by
    have hmapped := Complex.reCLM.hasSum hcomplex
    have hneg := hmapped.neg
    simpa only [Complex.reCLM_apply, map_neg, Complex.log_re, neg_neg] using! hneg
  have hshift : HasSum (fun n : ℕ ↦ -((z ^ (n + 1) / (n + 1)).re))
      (Real.log ‖1 - z‖) := by
    simpa using! (hasSum_nat_add_iff' 1).mpr hreal
  convert! hshift using 1 with n
  · funext n
    dsimp only [z]
    rw [mul_pow, ← Complex.exp_nat_mul]
    rw [show ((n + 1 : ℕ) : ℂ) * ((u : ℂ) * Complex.I) =
        ((((n + 1 : ℕ) : ℝ) * u : ℝ) : ℂ) * Complex.I by
      push_cast
      ring]
    rw [show ((rho : ℂ) ^ (n + 1)) =
        ((rho ^ (n + 1) : ℝ) : ℂ) by norm_cast]
    rw [show ((n : ℂ) + 1) = ((((n + 1 : ℕ) : ℝ) : ℂ)) by
      push_cast
      ring]
    rw [Complex.div_ofReal_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
lemma summable_circleAbelLogKernel_series
    {rho : ℝ} (hrho : |rho| < 1) (u : ℝ) :
    Summable
      (fun n : ℕ ↦
        -(rho ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * u) /
          ((n + 1 : ℕ) : ℝ))) :=
  (hasSum_circleAbelLogKernel hrho u).summable
theorem circleAbelLogKernel_eq_tsum
    {rho : ℝ} (hrho : |rho| < 1) (u : ℝ) :
    circleAbelLogKernel rho u =
      ∑' n : ℕ,
        -(rho ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * u) /
          ((n + 1 : ℕ) : ℝ)) :=
  (hasSum_circleAbelLogKernel hrho u).tsum_eq.symm
def circleAbelArcEnergy (rho Q R : ℝ) : ℝ :=
  -∑' n : ℕ, rho ^ (n + 1) * circleSincTerm Q R n
def circleAbelSincSquareGap (rho Q R : ℝ) : ℝ :=
  ∑' n : ℕ, rho ^ (n + 1) * circleSincSquareGapTerm Q R n
lemma summable_rpow_mul_circleSincTerm
    {rho Q R : ℝ} (hrho : |rho| ≤ 1) (hQ : 0 < Q) (hR : 0 < R) :
    Summable (fun n : ℕ ↦ rho ^ (n + 1) * circleSincTerm Q R n) := by
  have hbase := (summable_circleSincTerm hQ hR).norm
  apply Summable.of_norm_bounded hbase
  intro n
  rw [norm_mul, Real.norm_eq_abs, abs_pow]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (abs_nonneg rho) hrho)
lemma summable_rpow_mul_circleSincSquareGapTerm
    {rho Q R : ℝ} (hrho : |rho| ≤ 1) (hQ : 0 < Q) (hR : 0 < R) :
    Summable
      (fun n : ℕ ↦ rho ^ (n + 1) * circleSincSquareGapTerm Q R n) := by
  have hbase := (summable_circleSincSquareGapTerm hQ hR).norm
  apply Summable.of_norm_bounded hbase
  intro n
  rw [norm_mul, Real.norm_eq_abs, abs_pow]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (abs_nonneg rho) hrho)
@[simp] theorem circleAbelArcEnergy_one (Q R : ℝ) :
    circleAbelArcEnergy 1 Q R = circleArcEnergy Q R := by
  simp [circleAbelArcEnergy, circleArcEnergy]
@[simp] theorem circleAbelSincSquareGap_one (Q R : ℝ) :
    circleAbelSincSquareGap 1 Q R = circleSincSquareGap Q R := by
  simp [circleAbelSincSquareGap, circleSincSquareGap]
lemma circleAbelSincSquareGapTerm_eq
    (rho Q R : ℝ) (n : ℕ) :
    rho ^ (n + 1) * circleSincSquareGapTerm Q R n =
      rho ^ (n + 1) * circleSincTerm Q Q n +
        rho ^ (n + 1) * circleSincTerm R R n -
          2 * (rho ^ (n + 1) * circleSincTerm Q R n) := by
  rw [circleSincSquareGapTerm_eq]
  ring
theorem circleAbelArcEnergy_square_completion
    {rho Q R : ℝ} (hrho : |rho| ≤ 1) (hQ : 0 < Q) (hR : 0 < R) :
    2 * circleAbelArcEnergy rho Q R -
        circleAbelArcEnergy rho Q Q - circleAbelArcEnergy rho R R =
      circleAbelSincSquareGap rho Q R := by
  have hQQ := summable_rpow_mul_circleSincTerm hrho hQ hQ
  have hRR := summable_rpow_mul_circleSincTerm hrho hR hR
  have hQR := summable_rpow_mul_circleSincTerm hrho hQ hR
  rw [circleAbelSincSquareGap]
  calc
    2 * circleAbelArcEnergy rho Q R -
          circleAbelArcEnergy rho Q Q - circleAbelArcEnergy rho R R =
        (∑' n, rho ^ (n + 1) * circleSincTerm Q Q n) +
          (∑' n, rho ^ (n + 1) * circleSincTerm R R n) -
            2 * (∑' n, rho ^ (n + 1) * circleSincTerm Q R n) := by
      simp only [circleAbelArcEnergy]
      ring
    _ = ∑' n : ℕ,
        (rho ^ (n + 1) * circleSincTerm Q Q n +
          rho ^ (n + 1) * circleSincTerm R R n -
            2 * (rho ^ (n + 1) * circleSincTerm Q R n)) := by
      rw [(hQQ.add hRR).tsum_sub (hQR.mul_left 2),
        hQQ.tsum_add hRR, tsum_mul_left]
    _ = ∑' n, rho ^ (n + 1) * circleSincSquareGapTerm Q R n := by
      apply tsum_congr
      intro n
      exact (circleAbelSincSquareGapTerm_eq rho Q R n).symm
theorem circleAbelSincSquareGap_nonneg
    {rho Q R : ℝ} (hrho : 0 ≤ rho) :
    0 ≤ circleAbelSincSquareGap rho Q R := by
  unfold circleAbelSincSquareGap circleSincSquareGapTerm
  exact tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg hrho _)
    (div_nonneg (sq_nonneg _) (by positivity))
lemma circleAbelArcEnergy_eq_neg_mul_tsum
    (rho Q R : ℝ) :
    circleAbelArcEnergy rho Q R =
      -(rho * ∑' n : ℕ, circleSincTerm Q R n * rho ^ n) := by
  unfold circleAbelArcEnergy
  rw [show (fun n : ℕ ↦ rho ^ (n + 1) * circleSincTerm Q R n) =
      fun n ↦ rho * (circleSincTerm Q R n * rho ^ n) by
    funext n
    rw [pow_succ]
    ring]
  rw [tsum_mul_left]
theorem tendsto_circleAbelArcEnergy_one
    {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    Filter.Tendsto (fun rho : ℝ ↦ circleAbelArcEnergy rho Q R)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (circleArcEnergy Q R)) := by
  have hseries := summable_circleSincTerm hQ hR
  have hAbel : Filter.Tendsto
      (fun rho : ℝ ↦
        ∑' n : ℕ, circleSincTerm Q R n * rho ^ n)
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (∑' n : ℕ, circleSincTerm Q R n)) :=
    Real.tendsto_tsum_powerSeries_nhdsWithin_lt
      hseries.hasSum.tendsto_sum_nat
  have hrho : Filter.Tendsto (fun rho : ℝ ↦ rho)
      (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have hproduct := (hrho.mul hAbel).neg
  simpa only [circleArcEnergy, one_mul] using! hproduct.congr' (by
    filter_upwards with rho
    rw [circleAbelArcEnergy_eq_neg_mul_tsum])
theorem tendsto_circleAbelSincSquareGap_one
    {Q R : ℝ} (hQ : 0 < Q) (hR : 0 < R) :
    Filter.Tendsto (fun rho : ℝ ↦ circleAbelSincSquareGap rho Q R)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (circleSincSquareGap Q R)) := by
  have hQQ := tendsto_circleAbelArcEnergy_one hQ hQ
  have hRR := tendsto_circleAbelArcEnergy_one hR hR
  have hQR := tendsto_circleAbelArcEnergy_one hQ hR
  have hcombination := ((hQR.const_mul 2).sub hQQ).sub hRR
  rw [← circleArcEnergy_square_completion hQ hR]
  apply hcombination.congr'
  have hnear : Set.Ioi (-1 : ℝ) ∈ nhdsWithin 1 (Set.Iio 1) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hnear] with rho hrho hrhoLower
  have habs : |rho| ≤ 1 := by
    have hrhoLt : rho < 1 := hrho
    rw [abs_le]
    exact ⟨hrhoLower.le, hrhoLt.le⟩
  rw [circleAbelArcEnergy_square_completion habs hQ hR]
end
end Erdos1038
end
section
open MeasureTheory Set
namespace Erdos1038
noncomputable section
private def circleAbelKernelTerm
    (rho theta : ℝ) (n : ℕ) : C(ℝ, ℝ) where
  toFun phi :=
    -(rho ^ (n + 1) *
      Real.cos (((n + 1 : ℕ) : ℝ) * (theta - phi)) /
        ((n + 1 : ℕ) : ℝ))
  continuous_toFun := by fun_prop
private lemma summable_abs_pow_succ {rho : ℝ} (hrho : |rho| < 1) :
    Summable (fun n : ℕ ↦ |rho| ^ (n + 1)) := by
  have hgeom := summable_geometric_of_lt_one (abs_nonneg rho) hrho
  exact (hgeom.mul_left |rho|).congr fun n ↦ by
    rw [pow_succ]
    ring
private lemma circleAbelKernelTerm_norm_restrict_le
    {rho theta left right : ℝ} (n : ℕ) :
    ‖(circleAbelKernelTerm rho theta n).restrict
        (⟨uIcc left right, isCompact_uIcc⟩ :
          TopologicalSpace.Compacts ℝ)‖ ≤
      |rho| ^ (n + 1) := by
  apply (ContinuousMap.norm_le _ (pow_nonneg (abs_nonneg rho) _)).2
  intro phi
  change
    |-(rho ^ (n + 1) *
        Real.cos (((n + 1 : ℕ) : ℝ) * (theta - phi.1)) /
          ((n + 1 : ℕ) : ℝ))| ≤ |rho| ^ (n + 1)
  rw [abs_neg, abs_div, abs_mul, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
  have hcos : |Real.cos
      (((n + 1 : ℕ) : ℝ) * (theta - phi.1))| ≤ 1 :=
    Real.abs_cos_le_one _
  have hfreq : 1 ≤ ((n + 1 : ℕ) : ℝ) := by norm_num
  calc
    |rho| ^ (n + 1) *
          |Real.cos (((n + 1 : ℕ) : ℝ) * (theta - phi.1))| /
        ((n + 1 : ℕ) : ℝ) ≤
        |rho| ^ (n + 1) * 1 / 1 := by
      gcongr
    _ = |rho| ^ (n + 1) := by ring
private lemma summable_circleAbelKernelTerm_restrict_norm
    {rho theta left right : ℝ} (hrho : |rho| < 1) :
    Summable (fun n : ℕ ↦
      ‖(circleAbelKernelTerm rho theta n).restrict
        (⟨uIcc left right, isCompact_uIcc⟩ :
          TopologicalSpace.Compacts ℝ)‖) := by
  apply Summable.of_norm_bounded (summable_abs_pow_succ hrho)
  intro n
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact circleAbelKernelTerm_norm_restrict_le n
theorem integral_circleAbelLogKernel_sub_eq_tsum
    {rho : ℝ} (hrho : |rho| < 1) (theta left right : ℝ) :
    (∫ phi : ℝ in left..right,
      circleAbelLogKernel rho (theta - phi)) =
      ∑' n : ℕ, ∫ phi : ℝ in left..right,
        circleAbelKernelTerm rho theta n phi := by
  calc
    (∫ phi : ℝ in left..right,
        circleAbelLogKernel rho (theta - phi)) =
        ∫ phi : ℝ in left..right,
          ∑' n : ℕ, circleAbelKernelTerm rho theta n phi := by
      apply intervalIntegral.integral_congr
      intro phi _hphi
      exact circleAbelLogKernel_eq_tsum hrho (theta - phi)
    _ = ∑' n : ℕ, ∫ phi : ℝ in left..right,
          circleAbelKernelTerm rho theta n phi := by
      have hswap :=
        intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
          (a := left) (b := right)
          (f := fun n : ℕ ↦ circleAbelKernelTerm rho theta n)
          (summable_circleAbelKernelTerm_restrict_norm
            (theta := theta) (left := left) (right := right) hrho)
      exact hswap.symm
theorem integral_circleAbelKernelTerm_centered
    (rho theta R : ℝ) (n : ℕ) :
    (∫ phi : ℝ in -R..R, circleAbelKernelTerm rho theta n phi) =
      -(rho ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        (Real.cos (((n + 1 : ℕ) : ℝ) * theta) *
          (2 * Real.sin (((n + 1 : ℕ) : ℝ) * R) /
            ((n + 1 : ℕ) : ℝ))) := by
  have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  change (∫ phi : ℝ in -R..R,
    -(rho ^ (n + 1) *
      Real.cos (((n + 1 : ℕ) : ℝ) * (theta - phi)) /
        ((n + 1 : ℕ) : ℝ))) = _
  rw [show (fun phi : ℝ ↦
      -(rho ^ (n + 1) *
        Real.cos (((n + 1 : ℕ) : ℝ) * (theta - phi)) /
          ((n + 1 : ℕ) : ℝ))) =
      fun phi ↦ -(rho ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        Real.cos (((n + 1 : ℕ) : ℝ) * (theta - phi)) by
    funext phi
    ring]
  rw [intervalIntegral.integral_const_mul,
    integral_cos_frequency_sub_centered hm]
private def circleAbelIntegratedKernelTerm
    (rho R : ℝ) (n : ℕ) : C(ℝ, ℝ) where
  toFun theta :=
    -(rho ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
      (Real.cos (((n + 1 : ℕ) : ℝ) * theta) *
        (2 * Real.sin (((n + 1 : ℕ) : ℝ) * R) /
          ((n + 1 : ℕ) : ℝ)))
  continuous_toFun := by fun_prop
private lemma circleAbelIntegratedKernelTerm_norm_restrict_le
    {rho R left right : ℝ} (n : ℕ) :
    ‖(circleAbelIntegratedKernelTerm rho R n).restrict
        (⟨uIcc left right, isCompact_uIcc⟩ :
          TopologicalSpace.Compacts ℝ)‖ ≤
      2 * |rho| ^ (n + 1) := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (by norm_num)
    (pow_nonneg (abs_nonneg rho) _))).2
  intro theta
  change
    |-(rho ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
      (Real.cos (((n + 1 : ℕ) : ℝ) * theta.1) *
        (2 * Real.sin (((n + 1 : ℕ) : ℝ) * R) /
          ((n + 1 : ℕ) : ℝ)))| ≤ 2 * |rho| ^ (n + 1)
  have hfreq : 1 ≤ ((n + 1 : ℕ) : ℝ) := by norm_num
  have hfreq0 : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hcos : |Real.cos (((n + 1 : ℕ) : ℝ) * theta.1)| ≤ 1 :=
    Real.abs_cos_le_one _
  have hsin : |Real.sin (((n + 1 : ℕ) : ℝ) * R)| ≤ 1 :=
    Real.abs_sin_le_one _
  rw [abs_mul, abs_neg, abs_div, abs_pow, abs_mul, abs_div,
    abs_mul, abs_of_pos hfreq0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    |rho| ^ (n + 1) / ((n + 1 : ℕ) : ℝ) *
        (|Real.cos (((n + 1 : ℕ) : ℝ) * theta.1)| *
          (2 * |Real.sin (((n + 1 : ℕ) : ℝ) * R)| /
            ((n + 1 : ℕ) : ℝ))) ≤
      |rho| ^ (n + 1) / 1 * (1 * (2 * 1 / 1)) := by
        gcongr
    _ = 2 * |rho| ^ (n + 1) := by ring
private lemma summable_circleAbelIntegratedKernelTerm_restrict_norm
    {rho R left right : ℝ} (hrho : |rho| < 1) :
    Summable (fun n : ℕ ↦
      ‖(circleAbelIntegratedKernelTerm rho R n).restrict
        (⟨uIcc left right, isCompact_uIcc⟩ :
          TopologicalSpace.Compacts ℝ)‖) := by
  have hmajor : Summable (fun n : ℕ ↦ 2 * |rho| ^ (n + 1)) :=
    (summable_abs_pow_succ hrho).mul_left 2
  apply Summable.of_norm_bounded hmajor
  intro n
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact circleAbelIntegratedKernelTerm_norm_restrict_le n
theorem integral_circleAbelLogKernel_sub_centered_eq_integrated_tsum
    {rho : ℝ} (hrho : |rho| < 1) (theta R : ℝ) :
    (∫ phi : ℝ in -R..R,
      circleAbelLogKernel rho (theta - phi)) =
      ∑' n : ℕ, circleAbelIntegratedKernelTerm rho R n theta := by
  rw [integral_circleAbelLogKernel_sub_eq_tsum hrho theta (-R) R]
  apply tsum_congr
  intro n
  exact integral_circleAbelKernelTerm_centered rho theta R n
theorem iteratedIntegral_circleAbelLogKernel_eq_tsum
    {rho : ℝ} (hrho : |rho| < 1) (Q R : ℝ) :
    (∫ theta : ℝ in -Q..Q,
      ∫ phi : ℝ in -R..R,
        circleAbelLogKernel rho (theta - phi)) =
      ∑' n : ℕ, ∫ theta : ℝ in -Q..Q,
        circleAbelIntegratedKernelTerm rho R n theta := by
  calc
    (∫ theta : ℝ in -Q..Q,
        ∫ phi : ℝ in -R..R,
          circleAbelLogKernel rho (theta - phi)) =
        ∫ theta : ℝ in -Q..Q,
          ∑' n : ℕ, circleAbelIntegratedKernelTerm rho R n theta := by
      apply intervalIntegral.integral_congr
      intro theta _htheta
      exact integral_circleAbelLogKernel_sub_centered_eq_integrated_tsum
        hrho theta R
    _ = ∑' n : ℕ, ∫ theta : ℝ in -Q..Q,
          circleAbelIntegratedKernelTerm rho R n theta := by
      have hswap :=
        intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
          (a := -Q) (b := Q)
          (f := fun n : ℕ ↦ circleAbelIntegratedKernelTerm rho R n)
          (summable_circleAbelIntegratedKernelTerm_restrict_norm
            (R := R) (left := -Q) (right := Q) hrho)
      exact hswap.symm
theorem integral_circleAbelIntegratedKernelTerm_centered
    (rho Q R : ℝ) (n : ℕ) :
    (∫ theta : ℝ in -Q..Q,
      circleAbelIntegratedKernelTerm rho R n theta) =
      -(rho ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        ((2 * Real.sin (((n + 1 : ℕ) : ℝ) * Q) /
            ((n + 1 : ℕ) : ℝ)) *
          (2 * Real.sin (((n + 1 : ℕ) : ℝ) * R) /
            ((n + 1 : ℕ) : ℝ))) := by
  have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  change (∫ theta : ℝ in -Q..Q,
    -(rho ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
      (Real.cos (((n + 1 : ℕ) : ℝ) * theta) *
        (2 * Real.sin (((n + 1 : ℕ) : ℝ) * R) /
          ((n + 1 : ℕ) : ℝ)))) = _
  rw [show (fun theta : ℝ ↦
      -(rho ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        (Real.cos (((n + 1 : ℕ) : ℝ) * theta) *
          (2 * Real.sin (((n + 1 : ℕ) : ℝ) * R) /
            ((n + 1 : ℕ) : ℝ)))) =
      fun theta ↦
        (-(rho ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          (2 * Real.sin (((n + 1 : ℕ) : ℝ) * R) /
            ((n + 1 : ℕ) : ℝ))) *
          Real.cos (((n + 1 : ℕ) : ℝ) * theta) by
    funext theta
    ring]
  rw [intervalIntegral.integral_const_mul,
    integral_cos_mul_centered hm]
  ring
theorem integral_circleAbelIntegratedKernelTerm_eq_arcTerm
    (rho : ℝ) {Q R : ℝ} (hQ : Q ≠ 0) (hR : R ≠ 0) (n : ℕ) :
    (∫ theta : ℝ in -Q..Q,
      circleAbelIntegratedKernelTerm rho R n theta) =
      4 * Q * R * (-(rho ^ (n + 1) * circleSincTerm Q R n)) := by
  have hm : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [integral_circleAbelIntegratedKernelTerm_centered]
  unfold circleSincTerm
  rw [Real.sinc_of_ne_zero (mul_ne_zero hm hQ),
    Real.sinc_of_ne_zero (mul_ne_zero hm hR)]
  field_simp [hm, hQ, hR]
  ring
theorem iteratedIntegral_circleAbelLogKernel_eq_arcEnergy
    {rho : ℝ} (hrho : |rho| < 1) {Q R : ℝ}
    (hQ : Q ≠ 0) (hR : R ≠ 0) :
    (∫ theta : ℝ in -Q..Q,
      ∫ phi : ℝ in -R..R,
        circleAbelLogKernel rho (theta - phi)) =
      4 * Q * R * circleAbelArcEnergy rho Q R := by
  rw [iteratedIntegral_circleAbelLogKernel_eq_tsum hrho Q R]
  simp_rw [integral_circleAbelIntegratedKernelTerm_eq_arcTerm
    rho hQ hR]
  rw [tsum_mul_left, tsum_neg]
  rfl
end
end Erdos1038
end
section
open Metric Set MeasureTheory
namespace Erdos1038
noncomputable section
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
private lemma intervalIntegral_indicator_Icc_of_nested
    {f : ℝ → ℝ} {a c d b : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    (∫ x : ℝ in a..b, (Icc c d).indicator f x) =
      ∫ x : ℝ in c..d, f x := by
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  rw [intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hcd]
  have hμab : (volume : Measure ℝ).restrict (Ioc a b) =
      volume.restrict (Icc a b) :=
    Measure.restrict_congr_set
      (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))
  have hμcd : (volume : Measure ℝ).restrict (Ioc c d) =
      volume.restrict (Icc c d) :=
    Measure.restrict_congr_set
      (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))
  rw [hμab, hμcd]
  rw [integral_indicator measurableSet_Icc]
  rw [Measure.restrict_restrict measurableSet_Icc]
  have hsubset : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  rw [inter_eq_left.mpr hsubset]
private lemma addCircle_dist_coe_zero_eq_abs_CircleCenteredArcIntegral
    {theta : ℝ} (htheta : theta ∈ Icc (-Real.pi) Real.pi) :
    dist (theta : (AddCircle (2 * Real.pi))) 0 = |theta| := by
  rw [dist_eq_norm, sub_zero]
  exact (AddCircle.norm_coe_eq_abs_iff
    (2 * Real.pi) (by positivity)).2 (by
      rw [abs_of_pos Real.two_pi_pos]
      rw [show 2 * Real.pi / 2 = Real.pi by ring, abs_le]
      exact htheta)
private lemma coe_mem_centeredClosedBall_iff
    {Q theta : ℝ} (htheta : theta ∈ Icc (-Real.pi) Real.pi) :
    (theta : (AddCircle (2 * Real.pi))) ∈ closedBall (0 : (AddCircle (2 * Real.pi))) Q ↔
      theta ∈ Icc (-Q) Q := by
  rw [mem_closedBall, addCircle_dist_coe_zero_eq_abs_CircleCenteredArcIntegral htheta, abs_le]
  rfl
theorem integral_centeredClosedBall_eq_interval
    {Q : ℝ} (hQ0 : 0 ≤ Q) (hQpi : Q ≤ Real.pi)
    (F : (AddCircle (2 * Real.pi)) → ℝ) :
    (∫ z in closedBall (0 : (AddCircle (2 * Real.pi))) Q, F z) =
      ∫ theta : ℝ in -Q..Q, F (theta : (AddCircle (2 * Real.pi))) := by
  rw [← integral_indicator measurableSet_closedBall]
  rw [← AddCircle.intervalIntegral_preimage
    (2 * Real.pi) (-Real.pi)
      ((closedBall (0 : (AddCircle (2 * Real.pi))) Q).indicator F)]
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  calc
    (∫ theta : ℝ in -Real.pi..Real.pi,
        (closedBall (0 : (AddCircle (2 * Real.pi))) Q).indicator F
          (theta : (AddCircle (2 * Real.pi)))) =
        ∫ theta : ℝ in -Real.pi..Real.pi,
          (Icc (-Q) Q).indicator
            (fun t : ℝ ↦ F (t : (AddCircle (2 * Real.pi)))) theta := by
      apply intervalIntegral.integral_congr
      intro theta htheta
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at htheta
      have hiff := coe_mem_centeredClosedBall_iff (Q := Q) htheta
      change (closedBall (0 : (AddCircle (2 * Real.pi))) Q).indicator F
          (theta : (AddCircle (2 * Real.pi))) =
        (Icc (-Q) Q).indicator
          (fun t : ℝ ↦ F (t : (AddCircle (2 * Real.pi)))) theta
      by_cases hmem : theta ∈ Icc (-Q) Q
      · rw [indicator_of_mem hmem,
          indicator_of_mem (hiff.mpr hmem)]
      · rw [indicator_of_notMem hmem,
          indicator_of_notMem ((not_congr hiff).mpr hmem)]
    _ = ∫ theta : ℝ in -Q..Q, F (theta : (AddCircle (2 * Real.pi))) := by
      exact intervalIntegral_indicator_Icc_of_nested
        (neg_le_neg hQpi) (by linarith) hQpi
end
end Erdos1038
end
section
open Metric Set MeasureTheory Filter
namespace Erdos1038
noncomputable section
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
def circleAbelLogKernelOn
    (rho : ℝ) (x y : (AddCircle (2 * Real.pi))) : ℝ :=
  Real.log ‖(1 : ℂ) -
    (rho : ℂ) * (AddCircle.toCircle (x - y) : ℂ)‖
lemma circleAbelLogKernelOn_coe_coe
    (rho theta phi : ℝ) :
    circleAbelLogKernelOn rho
        (theta : (AddCircle (2 * Real.pi))) (phi : (AddCircle (2 * Real.pi))) =
      circleAbelLogKernel rho (theta - phi) := by
  unfold circleAbelLogKernelOn circleAbelLogKernel
  rw [← AddCircle.coe_sub, AddCircle.toCircle_apply_mk]
  have htwoPi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [div_self htwoPi, one_mul, Circle.coe_exp]
lemma measurable_circleAbelLogKernelOn (rho : ℝ) :
    Measurable (Function.uncurry (circleAbelLogKernelOn rho)) := by
  unfold circleAbelLogKernelOn
  have hcircle : Continuous (fun p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) ↦
      (AddCircle.toCircle (p.1 - p.2) : ℂ)) :=
    (continuous_subtype_val.comp AddCircle.continuous_toCircle).comp
      (continuous_fst.sub continuous_snd)
  have hinner : Continuous (fun p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) ↦
      (1 : ℂ) - (rho : ℂ) *
        (AddCircle.toCircle (p.1 - p.2) : ℂ)) :=
    continuous_const.sub (continuous_const.mul hcircle)
  exact Real.measurable_log.comp hinner.norm.measurable
theorem continuous_circleAbelLogKernelOn
    {rho : ℝ} (hrho : |rho| < 1) :
    Continuous (Function.uncurry (circleAbelLogKernelOn rho)) := by
  rw [continuous_iff_continuousAt]
  intro p
  let z : Circle := AddCircle.toCircle (p.1 - p.2)
  have harg : (1 : ℂ) - (rho : ℂ) * (z : ℂ) ≠ 0 := by
    intro hzero
    have heq : (1 : ℂ) = (rho : ℂ) * (z : ℂ) :=
      sub_eq_zero.mp hzero
    have hnorm := congrArg norm heq
    rw [norm_one, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_eq_abs] at hnorm
    linarith
  have hnorm : ‖(1 : ℂ) - (rho : ℂ) * (z : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr harg
  have hcircle : Continuous (fun p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) ↦
      (AddCircle.toCircle (p.1 - p.2) : ℂ)) :=
    (continuous_subtype_val.comp AddCircle.continuous_toCircle).comp
      (continuous_fst.sub continuous_snd)
  have hinner : ContinuousAt (fun p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) ↦
      (1 : ℂ) - (rho : ℂ) *
        (AddCircle.toCircle (p.1 - p.2) : ℂ)) p :=
    (continuous_const.sub (continuous_const.mul hcircle)).continuousAt
  unfold circleAbelLogKernelOn Function.uncurry
  have hnormCont : ContinuousAt
      (fun q : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) ↦
        ‖(1 : ℂ) - (rho : ℂ) *
          (AddCircle.toCircle (q.1 - q.2) : ℂ)‖) p :=
    hinner.norm
  exact (Real.continuousAt_log hnorm).comp'
    (f := fun q : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) ↦
      ‖(1 : ℂ) - (rho : ℂ) *
        (AddCircle.toCircle (q.1 - q.2) : ℂ)‖) hnormCont
private lemma angleCircle_has_centered_representative (z : (AddCircle (2 * Real.pi))) :
    ∃ theta : ℝ, theta ∈ Icc (-Real.pi) Real.pi ∧
      (theta : (AddCircle (2 * Real.pi))) = z := by
  have hz : z ∈ ((↑) : ℝ → (AddCircle (2 * Real.pi))) ''
      Icc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact mem_univ z
  rcases hz with ⟨theta, htheta, hcoe⟩
  refine ⟨theta, ?_, hcoe⟩
  simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using! htheta
private lemma norm_toCircle_centered_representative
    {theta : ℝ} (htheta : theta ∈ Icc (-Real.pi) Real.pi) :
    ‖((AddCircle.toCircle (theta : (AddCircle (2 * Real.pi))) : Circle) : ℂ) - 1‖ =
      2 * Real.sin (|theta| / 2) := by
  have htwoPi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have habs : |theta / 2| ≤ Real.pi := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    change -Real.pi ≤ theta ∧ theta ≤ Real.pi at htheta
    have hthetaAbs : |theta| ≤ Real.pi := abs_le.mpr htheta
    linarith [Real.pi_pos]
  rw [AddCircle.toCircle_apply_mk, div_self htwoPi, one_mul,
    Circle.coe_exp]
  rw [show (theta : ℂ) * Complex.I = Complex.I * theta by ring]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.abs_sin_eq_sin_abs_of_abs_le_pi habs, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
private lemma dist_eq_abs_centered_representative
    {x y : (AddCircle (2 * Real.pi))} {theta : ℝ}
    (htheta : theta ∈ Icc (-Real.pi) Real.pi)
    (hcoe : (theta : (AddCircle (2 * Real.pi))) = x - y) :
    dist y x = |theta| := by
  rw [dist_eq_norm]
  have hyx : y - x = -(x - y) := by abel
  rw [hyx, norm_neg, ← hcoe]
  exact (AddCircle.norm_coe_eq_abs_iff
    (2 * Real.pi) (by positivity)).2 (by
      rw [abs_of_pos Real.two_pi_pos]
      change -Real.pi ≤ theta ∧ theta ≤ Real.pi at htheta
      have habs : |theta| ≤ Real.pi := abs_le.mpr htheta
      linarith)
theorem norm_one_sub_toCircle_eq_two_sin_half_dist
    (x y : (AddCircle (2 * Real.pi))) :
    ‖(1 : ℂ) - (AddCircle.toCircle (x - y) : ℂ)‖ =
      2 * Real.sin (dist y x / 2) := by
  obtain ⟨theta, htheta, hcoe⟩ :=
    angleCircle_has_centered_representative (x - y)
  have hdist : dist y x = |theta| :=
    dist_eq_abs_centered_representative htheta hcoe
  rw [hdist, ← hcoe, norm_sub_rev]
  exact norm_toCircle_centered_representative htheta
private lemma norm_one_sub_rho_circle_sq
    (rho : ℝ) (z : Circle) :
    ‖(1 : ℂ) - (rho : ℂ) * (z : ℂ)‖ ^ 2 =
      (1 - rho) ^ 2 + rho * ‖(1 : ℂ) - (z : ℂ)‖ ^ 2 := by
  have hzNorm : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have hzSq : z.1.re ^ 2 + z.1.im ^ 2 = 1 := by
    have hsquare := congrArg (fun t : ℝ ↦ t ^ 2) hzNorm
    change ‖(z : ℂ)‖ ^ 2 = (1 : ℝ) ^ 2 at hsquare
    rw [Complex.sq_norm, Complex.normSq_apply] at hsquare
    norm_num at hsquare ⊢
    simpa only [pow_two] using! hsquare
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_im, Complex.one_im, zero_mul, sub_zero, zero_sub,
    Complex.mul_im]
  nlinarith [sq_nonneg (1 - rho), sq_nonneg rho]
private lemma half_boundary_norm_le_abel_norm
    {rho : ℝ} (hrhoLower : (1 / 2 : ℝ) ≤ rho)
    (z : Circle) :
    ‖(1 : ℂ) - (z : ℂ)‖ / 2 ≤
      ‖(1 : ℂ) - (rho : ℂ) * (z : ℂ)‖ := by
  have hidentity := norm_one_sub_rho_circle_sq rho z
  have hleft : 0 ≤ ‖(1 : ℂ) - (z : ℂ)‖ / 2 := by positivity
  have hright : 0 ≤ ‖(1 : ℂ) - (rho : ℂ) * (z : ℂ)‖ := norm_nonneg _
  have hsquare :
      (‖(1 : ℂ) - (z : ℂ)‖ / 2) ^ 2 ≤
        ‖(1 : ℂ) - (rho : ℂ) * (z : ℂ)‖ ^ 2 := by
    rw [hidentity]
    nlinarith [sq_nonneg (1 - rho),
      sq_nonneg ‖(1 : ℂ) - (z : ℂ)‖]
  nlinarith
private lemma abel_norm_le_two
    {rho : ℝ} (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (z : Circle) :
    ‖(1 : ℂ) - (rho : ℂ) * (z : ℂ)‖ ≤ 2 := by
  calc
    ‖(1 : ℂ) - (rho : ℂ) * (z : ℂ)‖ ≤
        ‖(1 : ℂ)‖ + ‖(rho : ℂ) * (z : ℂ)‖ := norm_sub_le _ _
    _ = 1 + |rho| := by
      rw [norm_one, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
    _ = 1 + rho := by rw [abs_of_nonneg hrho0]
    _ ≤ 2 := by linarith
theorem abs_circleAbelLogKernelOn_le_log_two_add_deficit
    {rho : ℝ} (hrhoLower : (1 / 2 : ℝ) ≤ rho)
    (hrhoUpper : rho ≤ 1) {x y : (AddCircle (2 * Real.pi))} (hxy : x ≠ y) :
    |circleAbelLogKernelOn rho x y| ≤
      Real.log 2 + circleLogDeficitAt x y := by
  have hrho0 : 0 ≤ rho := le_trans (by norm_num) hrhoLower
  have hdist0 : 0 < dist y x := dist_pos.mpr hxy.symm
  have hdistPi : dist y x ≤ Real.pi := addCircle_dist_le_pi x y
  have hsin : 0 < Real.sin (dist y x / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · linarith [Real.pi_pos]
  let z : Circle := AddCircle.toCircle (x - y)
  have hlowerNorm : Real.sin (dist y x / 2) ≤
      ‖(1 : ℂ) - (rho : ℂ) * (z : ℂ)‖ := by
    have hhalf := half_boundary_norm_le_abel_norm hrhoLower z
    rw [show ‖(1 : ℂ) - (z : ℂ)‖ =
        2 * Real.sin (dist y x / 2) by
      exact norm_one_sub_toCircle_eq_two_sin_half_dist x y] at hhalf
    linarith
  have hupperNorm : ‖(1 : ℂ) - (rho : ℂ) * (z : ℂ)‖ ≤ 2 :=
    abel_norm_le_two hrho0 hrhoUpper z
  have hnormPos : 0 < ‖(1 : ℂ) - (rho : ℂ) * (z : ℂ)‖ :=
    lt_of_lt_of_le hsin hlowerNorm
  have hlowerLog : Real.log (Real.sin (dist y x / 2)) ≤
      circleAbelLogKernelOn rho x y := by
    unfold circleAbelLogKernelOn
    exact Real.strictMonoOn_log.monotoneOn hsin hnormPos hlowerNorm
  have hupperLog : circleAbelLogKernelOn rho x y ≤ Real.log 2 := by
    unfold circleAbelLogKernelOn
    exact Real.strictMonoOn_log.monotoneOn hnormPos (by norm_num) hupperNorm
  have hdeficit0 := circleLogDeficitAt_nonneg x y
  have hnegLog : 0 ≤ -Real.log (Real.sin (dist y x / 2)) := by
    simpa only [circleLogDeficitAt] using! hdeficit0
  have hlogTwo0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold circleLogDeficitAt
  rw [abs_le]
  constructor <;> linarith
theorem circleAbelLogKernelOn_one_eq_log_two_sub_deficit
    {x y : (AddCircle (2 * Real.pi))} (hxy : x ≠ y) :
    circleAbelLogKernelOn 1 x y =
      Real.log 2 - circleLogDeficitAt x y := by
  obtain ⟨theta, htheta, hcoe⟩ :=
    angleCircle_has_centered_representative (x - y)
  have htheta0 : theta ≠ 0 := by
    intro hzero
    apply hxy
    have hsub : x - y = 0 := by
      simpa [hzero] using! hcoe.symm
    exact sub_eq_zero.mp hsub
  have habs0 : 0 < |theta| := abs_pos.mpr htheta0
  have habsPi : |theta| ≤ Real.pi := by
    rw [abs_le]
    exact htheta
  have hsin : 0 < Real.sin (|theta| / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · linarith [Real.pi_pos]
  have hnorm :
      ‖(1 : ℂ) -
          (AddCircle.toCircle (x - y) : ℂ)‖ =
        2 * Real.sin (|theta| / 2) := by
    rw [← hcoe]
    rw [norm_sub_rev]
    exact norm_toCircle_centered_representative htheta
  have hdist : dist y x = |theta| :=
    dist_eq_abs_centered_representative htheta hcoe
  unfold circleAbelLogKernelOn circleLogDeficitAt
  rw [Complex.ofReal_one, one_mul]
  change Real.log ‖(1 : ℂ) -
      (AddCircle.toCircle (x - y) : ℂ)‖ =
    Real.log 2 - -Real.log (Real.sin (dist y x / 2))
  rw [hnorm, hdist, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hsin.ne']
  ring
theorem tendsto_circleAbelLogKernelOn_one
    {x y : (AddCircle (2 * Real.pi))} (hxy : x ≠ y) :
    Tendsto (fun rho : ℝ ↦ circleAbelLogKernelOn rho x y)
      (nhdsWithin 1 (Iio 1))
      (nhds (circleAbelLogKernelOn 1 x y)) := by
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hcircle : AddCircle.toCircle (x - y) ≠ 1 := by
    intro h
    apply hsub
    apply AddCircle.injective_toCircle (T := 2 * Real.pi)
      (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    simpa only [AddCircle.toCircle_zero] using! h
  have hcircleComplex :
      (AddCircle.toCircle (x - y) : ℂ) ≠ 1 := by
    intro h
    apply hcircle
    exact Subtype.ext h
  have harg : (1 : ℂ) -
      (1 : ℂ) * (AddCircle.toCircle (x - y) : ℂ) ≠ 0 := by
    simp only [one_mul]
    exact sub_ne_zero.mpr hcircleComplex.symm
  have hnorm : ‖(1 : ℂ) -
      (1 : ℂ) * (AddCircle.toCircle (x - y) : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr harg
  have hcont : ContinuousAt
      (fun rho : ℝ ↦ circleAbelLogKernelOn rho x y) 1 := by
    unfold circleAbelLogKernelOn
    have hinner : ContinuousAt (fun rho : ℝ ↦
        (1 : ℂ) - (rho : ℂ) *
          (AddCircle.toCircle (x - y) : ℂ)) 1 := by
      fun_prop
    have hnormCont : ContinuousAt (fun rho : ℝ ↦
        ‖(1 : ℂ) - (rho : ℂ) *
          (AddCircle.toCircle (x - y) : ℂ)‖) 1 :=
      hinner.norm
    exact (Real.continuousAt_log hnorm).comp'
      (f := fun rho : ℝ ↦
        ‖(1 : ℂ) - (rho : ℂ) *
          (AddCircle.toCircle (x - y) : ℂ)‖) hnormCont
  exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
end
end Erdos1038
end
section
open Metric Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Erdos1038
noncomputable section
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
private lemma ae_angleCircle_prod_ne :
    ∀ᵐ p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) ∂(volume.prod volume),
      p.1 ≠ p.2 := by
  have hmeas : MeasurableSet
      {p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) | p.1 ≠ p.2} := by
    exact (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet
  rw [Measure.ae_prod_iff_ae_ae
    hmeas]
  filter_upwards with x
  have hnull := volume_angleCircle_singleton_zero x
  rw [measure_eq_zero_iff_ae_notMem] at hnull
  filter_upwards [hnull] with y hy
  simpa only [mem_singleton_iff, ne_comm] using! hy
private lemma integrableOn_circleLogDeficitAt_prod_closedBalls
    (Q R : ℝ) :
    IntegrableOn
      (Function.uncurry circleLogDeficitAt)
      (closedBall (0 : (AddCircle (2 * Real.pi))) Q ×ˢ
        closedBall (0 : (AddCircle (2 * Real.pi))) R)
      (volume.prod volume) := by
  let S : Set ((AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi))) :=
    closedBall (0 : (AddCircle (2 * Real.pi))) Q ×ˢ closedBall (0 : (AddCircle (2 * Real.pi))) R
  have hmeas : Measurable (Function.uncurry circleLogDeficitAt) := by
    unfold circleLogDeficitAt
    fun_prop
  have hnonneg : 0 ≤ᵐ[(volume.prod volume).restrict S]
      Function.uncurry circleLogDeficitAt :=
    Filter.Eventually.of_forall fun p ↦ circleLogDeficitAt_nonneg p.1 p.2
  have hfinite :
      (∫⁻ p in S,
        ENNReal.ofReal (Function.uncurry circleLogDeficitAt p)
        ∂(volume.prod volume)) ≠ ∞ := by
    change circleSetLogDeficit
      (closedBall (0 : (AddCircle (2 * Real.pi))) Q)
      (closedBall (0 : (AddCircle (2 * Real.pi))) R) ≠ ∞
    rw [show circleSetLogDeficit
        (closedBall (0 : (AddCircle (2 * Real.pi))) Q)
        (closedBall (0 : (AddCircle (2 * Real.pi))) R) =
          circleLogTwoArcEnergy Q R 0 by
      simpa only [AddCircle.coe_zero] using!
        circleSetLogDeficit_closedBalls_zero Q R 0]
    exact circleLogTwoArcEnergy_ne_top Q R 0
  exact (lintegral_ofReal_ne_top_iff_integrable
    hmeas.aestronglyMeasurable hnonneg).mp hfinite
theorem setIntegral_circleAbelLogKernelOn_eq_arcEnergy
    {rho : ℝ} (hrho : |rho| < 1)
    {Q R : ℝ} (hQ0 : 0 ≤ Q) (hQpi : Q ≤ Real.pi)
    (hR0 : 0 ≤ R) (hRpi : R ≤ Real.pi)
    (hQne : Q ≠ 0) (hRne : R ≠ 0) :
    (∫ p in closedBall (0 : (AddCircle (2 * Real.pi))) Q ×ˢ
          closedBall (0 : (AddCircle (2 * Real.pi))) R,
        circleAbelLogKernelOn rho p.1 p.2
        ∂(volume.prod volume)) =
      4 * Q * R * circleAbelArcEnergy rho Q R := by
  have hcompact : IsCompact
      (closedBall (0 : (AddCircle (2 * Real.pi))) Q ×ˢ
        closedBall (0 : (AddCircle (2 * Real.pi))) R) :=
    isClosed_closedBall.isCompact.prod isClosed_closedBall.isCompact
  have hint : IntegrableOn
      (Function.uncurry (circleAbelLogKernelOn rho))
      (closedBall (0 : (AddCircle (2 * Real.pi))) Q ×ˢ
        closedBall (0 : (AddCircle (2 * Real.pi))) R)
      (volume.prod volume) :=
    (continuous_circleAbelLogKernelOn hrho).continuousOn.integrableOn_compact
      hcompact
  change (∫ p in closedBall (0 : (AddCircle (2 * Real.pi))) Q ×ˢ
        closedBall (0 : (AddCircle (2 * Real.pi))) R,
      Function.uncurry (circleAbelLogKernelOn rho) p
      ∂(volume.prod volume)) = _
  rw [setIntegral_prod _ hint]
  rw [integral_centeredClosedBall_eq_interval hQ0 hQpi]
  calc
    (∫ theta : ℝ in -Q..Q,
        ∫ y in closedBall (0 : (AddCircle (2 * Real.pi))) R,
          circleAbelLogKernelOn rho (theta : (AddCircle (2 * Real.pi))) y) =
        ∫ theta : ℝ in -Q..Q,
          ∫ phi : ℝ in -R..R,
            circleAbelLogKernel rho (theta - phi) := by
      apply intervalIntegral.integral_congr
      intro theta _htheta
      change (∫ y in closedBall (0 : (AddCircle (2 * Real.pi))) R,
          circleAbelLogKernelOn rho (theta : (AddCircle (2 * Real.pi))) y) =
        ∫ phi : ℝ in -R..R,
          circleAbelLogKernel rho (theta - phi)
      rw [integral_centeredClosedBall_eq_interval hR0 hRpi]
      apply intervalIntegral.integral_congr
      intro phi _hphi
      exact circleAbelLogKernelOn_coe_coe rho theta phi
    _ = 4 * Q * R * circleAbelArcEnergy rho Q R :=
      iteratedIntegral_circleAbelLogKernel_eq_arcEnergy hrho hQne hRne
private lemma integrableOn_logTwo_add_circleDeficit
    (Q R : ℝ) :
    IntegrableOn
      (fun p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) ↦
        Real.log 2 + circleLogDeficitAt p.1 p.2)
      (closedBall (0 : (AddCircle (2 * Real.pi))) Q ×ˢ
        closedBall (0 : (AddCircle (2 * Real.pi))) R)
      (volume.prod volume) := by
  exact (integrableOn_const (C := Real.log 2)).add
    (integrableOn_circleLogDeficitAt_prod_closedBalls Q R)
theorem setIntegral_circleAbelLogKernelOn_one_eq_arcEnergy
    {Q R : ℝ} (hQ : 0 < Q) (hQpi : Q ≤ Real.pi)
    (hR : 0 < R) (hRpi : R ≤ Real.pi) :
    (∫ p in closedBall (0 : (AddCircle (2 * Real.pi))) Q ×ˢ
          closedBall (0 : (AddCircle (2 * Real.pi))) R,
        circleAbelLogKernelOn 1 p.1 p.2
        ∂(volume.prod volume)) =
      4 * Q * R * circleArcEnergy Q R := by
  let S : Set ((AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi))) :=
    closedBall (0 : (AddCircle (2 * Real.pi))) Q ×ˢ closedBall (0 : (AddCircle (2 * Real.pi))) R
  let mu : Measure ((AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi))) :=
    (volume.prod volume).restrict S
  have hdiag : ∀ᵐ p ∂mu, p.1 ≠ p.2 :=
    ae_angleCircle_prod_ne.filter_mono ae_restrict_le
  have hnear : Ioi (1 / 2 : ℝ) ∈ nhdsWithin 1 (Iio 1) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  have hDCT : Tendsto
      (fun rho : ℝ ↦ ∫ p, circleAbelLogKernelOn rho p.1 p.2 ∂mu)
      (nhdsWithin 1 (Iio 1))
      (nhds (∫ p, circleAbelLogKernelOn 1 p.1 p.2 ∂mu)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) ↦
        Real.log 2 + circleLogDeficitAt p.1 p.2)
    · exact Filter.Eventually.of_forall fun rho ↦
        (measurable_circleAbelLogKernelOn rho).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, hnear] with rho hrhoUpper hrhoLower
      filter_upwards [hdiag] with p hp
      rw [Real.norm_eq_abs]
      exact abs_circleAbelLogKernelOn_le_log_two_add_deficit
        hrhoLower.le hrhoUpper.le hp
    · exact integrableOn_logTwo_add_circleDeficit Q R
    · filter_upwards [hdiag] with p hp
      exact tendsto_circleAbelLogKernelOn_one hp
  have hInterior : ∀ᶠ rho in nhdsWithin 1 (Iio 1),
      (∫ p, circleAbelLogKernelOn rho p.1 p.2 ∂mu) =
        4 * Q * R * circleAbelArcEnergy rho Q R := by
    filter_upwards [self_mem_nhdsWithin, hnear] with rho hrho hrhoLower
    change (∫ p in S,
        circleAbelLogKernelOn rho p.1 p.2
        ∂(volume.prod volume)) = _
    exact setIntegral_circleAbelLogKernelOn_eq_arcEnergy
      (by
        change rho < 1 at hrho
        change 1 / 2 < rho at hrhoLower
        rw [abs_lt]
        constructor <;> linarith)
      hQ.le hQpi hR.le hRpi hQ.ne' hR.ne'
  have hFourier : Tendsto
      (fun rho : ℝ ↦ 4 * Q * R * circleAbelArcEnergy rho Q R)
      (nhdsWithin 1 (Iio 1))
      (nhds (4 * Q * R * circleArcEnergy Q R)) :=
    (tendsto_circleAbelArcEnergy_one hQ hR).const_mul (4 * Q * R)
  have hDCT' : Tendsto
      (fun rho : ℝ ↦ 4 * Q * R * circleAbelArcEnergy rho Q R)
      (nhdsWithin 1 (Iio 1))
      (nhds (∫ p, circleAbelLogKernelOn 1 p.1 p.2 ∂mu)) :=
    hDCT.congr' hInterior
  change (∫ p, circleAbelLogKernelOn 1 p.1 p.2 ∂mu) = _
  exact tendsto_nhds_unique hDCT' hFourier
private lemma setIntegral_circleLogDeficitAt_eq_twoArcEnergy_toReal
    (Q R : ℝ) :
    (∫ p in closedBall (0 : (AddCircle (2 * Real.pi))) Q ×ˢ
          closedBall (0 : (AddCircle (2 * Real.pi))) R,
        circleLogDeficitAt p.1 p.2 ∂(volume.prod volume)) =
      (circleLogTwoArcEnergy Q R 0).toReal := by
  let S : Set ((AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi))) :=
    closedBall (0 : (AddCircle (2 * Real.pi))) Q ×ˢ closedBall (0 : (AddCircle (2 * Real.pi))) R
  have hint := integrableOn_circleLogDeficitAt_prod_closedBalls Q R
  have hnonneg : 0 ≤ᵐ[(volume.prod volume).restrict S]
      Function.uncurry circleLogDeficitAt :=
    Filter.Eventually.of_forall fun p ↦ circleLogDeficitAt_nonneg p.1 p.2
  have hofReal : ENNReal.ofReal
      (∫ p in S, Function.uncurry circleLogDeficitAt p
        ∂(volume.prod volume)) =
      circleLogTwoArcEnergy Q R 0 := by
    calc
      ENNReal.ofReal
          (∫ p in S, Function.uncurry circleLogDeficitAt p
            ∂(volume.prod volume)) =
          ∫⁻ p in S,
            ENNReal.ofReal (Function.uncurry circleLogDeficitAt p)
            ∂(volume.prod volume) :=
        ofReal_integral_eq_lintegral_ofReal hint hnonneg
      _ = circleSetLogDeficit
          (closedBall (0 : (AddCircle (2 * Real.pi))) Q)
          (closedBall (0 : (AddCircle (2 * Real.pi))) R) := rfl
      _ = circleLogTwoArcEnergy Q R 0 := by
        simpa only [AddCircle.coe_zero] using!
          circleSetLogDeficit_closedBalls_zero Q R 0
  have hintegralNonneg : 0 ≤
      ∫ p in S, Function.uncurry circleLogDeficitAt p
        ∂(volume.prod volume) :=
    integral_nonneg_of_ae hnonneg
  have hreal := congrArg ENNReal.toReal hofReal
  rw [ENNReal.toReal_ofReal hintegralNonneg] at hreal
  exact hreal
private lemma setIntegral_logTwo_eq_four_mul
    {Q R : ℝ} (hQ0 : 0 ≤ Q) (hQpi : Q ≤ Real.pi)
    (hR0 : 0 ≤ R) (hRpi : R ≤ Real.pi) :
    (∫ _p in closedBall (0 : (AddCircle (2 * Real.pi))) Q ×ˢ
          closedBall (0 : (AddCircle (2 * Real.pi))) R,
        Real.log 2 ∂(volume.prod volume)) =
      4 * Q * R * Real.log 2 := by
  have hint : IntegrableOn
      (fun _p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) ↦ Real.log 2)
      (closedBall (0 : (AddCircle (2 * Real.pi))) Q ×ˢ
        closedBall (0 : (AddCircle (2 * Real.pi))) R)
      (volume.prod volume) := integrableOn_const
  rw [setIntegral_prod _ hint]
  have hinner : (∫ _y in closedBall (0 : (AddCircle (2 * Real.pi))) R,
      Real.log 2) = 2 * R * Real.log 2 := by
    rw [integral_centeredClosedBall_eq_interval hR0 hRpi,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hinner]
  rw [integral_centeredClosedBall_eq_interval hQ0 hQpi,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring
theorem circleLogTwoArcEnergy_zero_toReal_eq_arcEnergy
    {Q R : ℝ} (hQ : 0 < Q) (hQpi : Q ≤ Real.pi)
    (hR : 0 < R) (hRpi : R ≤ Real.pi) :
    (circleLogTwoArcEnergy Q R 0).toReal =
      4 * Q * R * (Real.log 2 - circleArcEnergy Q R) := by
  let S : Set ((AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi))) :=
    closedBall (0 : (AddCircle (2 * Real.pi))) Q ×ˢ closedBall (0 : (AddCircle (2 * Real.pi))) R
  have hdiag : ∀ᵐ p ∂(volume.prod volume).restrict S, p.1 ≠ p.2 :=
    ae_angleCircle_prod_ne.filter_mono ae_restrict_le
  have hboundary :=
    setIntegral_circleAbelLogKernelOn_one_eq_arcEnergy hQ hQpi hR hRpi
  have hcongr :
      (∫ p in S, circleAbelLogKernelOn 1 p.1 p.2
          ∂(volume.prod volume)) =
        ∫ p in S,
          (Real.log 2 - circleLogDeficitAt p.1 p.2)
          ∂(volume.prod volume) := by
    apply integral_congr_ae
    filter_upwards [hdiag] with p hp
    exact circleAbelLogKernelOn_one_eq_log_two_sub_deficit hp
  have hconst : IntegrableOn
      (fun _p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) ↦ Real.log 2) S
      (volume.prod volume) := integrableOn_const
  have hdeficit := integrableOn_circleLogDeficitAt_prod_closedBalls Q R
  have hdecomp :
      (∫ p in S, (Real.log 2 - circleLogDeficitAt p.1 p.2)
        ∂(volume.prod volume)) =
        4 * Q * R * Real.log 2 -
          (circleLogTwoArcEnergy Q R 0).toReal := by
    change IntegrableOn (Function.uncurry circleLogDeficitAt) S
      (volume.prod volume) at hdeficit
    change (∫ p in S,
        (fun _p : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) ↦ Real.log 2) p -
          Function.uncurry circleLogDeficitAt p
          ∂(volume.prod volume)) = _
    have hdefEval :
        (∫ p in S, Function.uncurry circleLogDeficitAt p
          ∂(volume.prod volume)) =
          (circleLogTwoArcEnergy Q R 0).toReal := by
      change (∫ p in closedBall (0 : (AddCircle (2 * Real.pi))) Q ×ˢ
          closedBall (0 : (AddCircle (2 * Real.pi))) R,
        circleLogDeficitAt p.1 p.2 ∂(volume.prod volume)) = _
      exact setIntegral_circleLogDeficitAt_eq_twoArcEnergy_toReal Q R
    rw [integral_sub hconst hdeficit,
      setIntegral_logTwo_eq_four_mul hQ.le hQpi hR.le hRpi,
      hdefEval]
  rw [hcongr, hdecomp] at hboundary
  linarith
end
end Erdos1038
end
section
open MeasureTheory Set Filter
open scoped Topology
namespace Erdos1038
noncomputable section
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
lemma integral_one_sub_mul_cos_mul {a : ℝ} (ha : a ≠ 0) :
    (∫ t : ℝ in 0..1, (1 - t) * Real.cos (a * t)) =
      (1 - Real.cos a) / a ^ 2 := by
  let F : ℝ → ℝ := fun t ↦
    (1 - t) * Real.sin (a * t) / a - Real.cos (a * t) / a ^ 2
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - t) * Real.cos (a * t)) t := by
    intro t _ht
    have harg : HasDerivAt (fun s : ℝ ↦ a * s) a t :=
      by
        convert! (hasDerivAt_id t).const_mul a using 1
        all_goals simp
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (a * s))
        (Real.cos (a * t) * a) t :=
      (Real.hasDerivAt_sin (a * t)).comp t harg
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (a * s))
        (-Real.sin (a * t) * a) t :=
      (Real.hasDerivAt_cos (a * t)).comp t harg
    have honeSub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      by
        convert! (hasDerivAt_const t 1).sub (hasDerivAt_id t) using 1
        all_goals simp
    have h := (honeSub.mul hsin).div_const a |>.sub (hcos.div_const (a ^ 2))
    convert! h using 1
    all_goals try dsimp [F]
    all_goals field_simp [ha]
    all_goals ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) * Real.cos (a * t)) volume 0 1 :=
    (by fun_prop : Continuous
      (fun t : ℝ ↦ (1 - t) * Real.cos (a * t))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  simp
  field_simp [ha]
  ring
lemma integral_one_sub_mul_cos_two_positiveFrequency
    {Q : ℝ} (hQ : 0 < Q) (n : ℕ) :
    (∫ t : ℝ in 0..1,
      (1 - t) * Real.cos
        (2 * ((n + 1 : ℕ) : ℝ) * Q * t)) =
      Real.sinc (((n + 1 : ℕ) : ℝ) * Q) ^ 2 / 2 := by
  have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hmQ : ((n + 1 : ℕ) : ℝ) * Q ≠ 0 :=
    (mul_pos hm hQ).ne'
  rw [integral_one_sub_mul_cos_mul (by positivity :
    2 * ((n + 1 : ℕ) : ℝ) * Q ≠ 0)]
  rw [show 2 * ((n + 1 : ℕ) : ℝ) * Q =
      2 * (((n + 1 : ℕ) : ℝ) * Q) by ring,
    Real.cos_two_mul', Real.sinc_of_ne_zero hmQ]
  have hunit := Real.sin_sq_add_cos_sq (((n + 1 : ℕ) : ℝ) * Q)
  field_simp [hmQ]
  nlinarith
def circleAbelSelfEnergy (rho Q : ℝ) : ℝ :=
  ∫ t : ℝ in 0..1,
    (2 * (1 - t)) * circleAbelLogKernel rho (2 * Q * t)
private def circleAbelSelfKernelTerm
    (rho Q : ℝ) (n : ℕ) : C(ℝ, ℝ) where
  toFun t :=
    (2 * (1 - t)) *
      (-(rho ^ (n + 1) *
        Real.cos (((n + 1 : ℕ) : ℝ) * (2 * Q * t)) /
          ((n + 1 : ℕ) : ℝ)))
  continuous_toFun := by fun_prop
private lemma summable_abs_pow_succ_self {rho : ℝ} (hrho : |rho| < 1) :
    Summable (fun n : ℕ ↦ |rho| ^ (n + 1)) := by
  have hgeom := summable_geometric_of_lt_one (abs_nonneg rho) hrho
  exact (hgeom.mul_left |rho|).congr fun n ↦ by
    rw [pow_succ]
    ring
private lemma circleAbelSelfKernelTerm_norm_restrict_le
    {rho Q : ℝ} (n : ℕ) :
    ‖(circleAbelSelfKernelTerm rho Q n).restrict
        (⟨uIcc (0 : ℝ) 1, isCompact_uIcc⟩ :
          TopologicalSpace.Compacts ℝ)‖ ≤
      2 * |rho| ^ (n + 1) := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (by norm_num)
    (pow_nonneg (abs_nonneg rho) _))).2
  intro t
  have ht : t.1 ∈ Icc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using! t.2
  have hone : |1 - t.1| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]
  have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hcos : |Real.cos
      (((n + 1 : ℕ) : ℝ) * (2 * Q * t.1))| ≤ 1 :=
    Real.abs_cos_le_one _
  change
    |(2 * (1 - t.1)) *
      (-(rho ^ (n + 1) *
        Real.cos (((n + 1 : ℕ) : ℝ) * (2 * Q * t.1)) /
          ((n + 1 : ℕ) : ℝ)))| ≤
      2 * |rho| ^ (n + 1)
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_neg, abs_div, abs_mul, abs_pow, abs_of_pos hm]
  calc
    2 * |1 - t.1| *
          (|rho| ^ (n + 1) *
            |Real.cos (((n + 1 : ℕ) : ℝ) * (2 * Q * t.1))| /
              ((n + 1 : ℕ) : ℝ)) ≤
        2 * 1 * (|rho| ^ (n + 1) * 1 / 1) := by
      gcongr
      norm_num
    _ = 2 * |rho| ^ (n + 1) := by ring
private lemma summable_circleAbelSelfKernelTerm_restrict_norm
    {rho Q : ℝ} (hrho : |rho| < 1) :
    Summable (fun n : ℕ ↦
      ‖(circleAbelSelfKernelTerm rho Q n).restrict
        (⟨uIcc (0 : ℝ) 1, isCompact_uIcc⟩ :
          TopologicalSpace.Compacts ℝ)‖) := by
  have hmajor : Summable (fun n : ℕ ↦ 2 * |rho| ^ (n + 1)) :=
    (summable_abs_pow_succ_self hrho).mul_left 2
  apply Summable.of_norm_bounded hmajor
  intro n
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact circleAbelSelfKernelTerm_norm_restrict_le n
lemma circleAbelSelfEnergy_eq_tsum_integral
    {rho : ℝ} (hrho : |rho| < 1) (Q : ℝ) :
    circleAbelSelfEnergy rho Q =
      ∑' n : ℕ, ∫ t : ℝ in 0..1,
        circleAbelSelfKernelTerm rho Q n t := by
  calc
    circleAbelSelfEnergy rho Q =
        ∫ t : ℝ in 0..1,
          ∑' n : ℕ, circleAbelSelfKernelTerm rho Q n t := by
      unfold circleAbelSelfEnergy
      apply intervalIntegral.integral_congr
      intro t _ht
      change
        (2 * (1 - t)) * circleAbelLogKernel rho (2 * Q * t) =
          ∑' n : ℕ, (2 * (1 - t)) *
            (-(rho ^ (n + 1) *
              Real.cos (((n + 1 : ℕ) : ℝ) * (2 * Q * t)) /
                ((n + 1 : ℕ) : ℝ)))
      rw [circleAbelLogKernel_eq_tsum hrho]
      rw [← tsum_mul_left]
    _ = ∑' n : ℕ, ∫ t : ℝ in 0..1,
          circleAbelSelfKernelTerm rho Q n t := by
      have hswap :=
        intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
          (a := (0 : ℝ)) (b := 1)
          (f := fun n : ℕ ↦ circleAbelSelfKernelTerm rho Q n)
          (summable_circleAbelSelfKernelTerm_restrict_norm hrho)
      exact hswap.symm
lemma integral_circleAbelSelfKernelTerm_eq
    (rho : ℝ) {Q : ℝ} (hQ : 0 < Q) (n : ℕ) :
    (∫ t : ℝ in 0..1, circleAbelSelfKernelTerm rho Q n t) =
      -(rho ^ (n + 1) * circleSincTerm Q Q n) := by
  have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  change (∫ t : ℝ in 0..1,
    (2 * (1 - t)) *
      (-(rho ^ (n + 1) *
        Real.cos (((n + 1 : ℕ) : ℝ) * (2 * Q * t)) /
          ((n + 1 : ℕ) : ℝ)))) = _
  rw [show (fun t : ℝ ↦
      (2 * (1 - t)) *
        (-(rho ^ (n + 1) *
          Real.cos (((n + 1 : ℕ) : ℝ) * (2 * Q * t)) /
            ((n + 1 : ℕ) : ℝ)))) =
      fun t ↦ (-(2 * rho ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) *
        ((1 - t) * Real.cos
          (2 * ((n + 1 : ℕ) : ℝ) * Q * t)) by
    funext t
    ring_nf]
  rw [intervalIntegral.integral_const_mul,
    integral_one_sub_mul_cos_two_positiveFrequency hQ n]
  unfold circleSincTerm
  field_simp [hm.ne']
theorem circleAbelSelfEnergy_eq_circleAbelArcEnergy
    {rho Q : ℝ} (hrho : |rho| < 1) (hQ : 0 < Q) :
    circleAbelSelfEnergy rho Q = circleAbelArcEnergy rho Q Q := by
  rw [circleAbelSelfEnergy_eq_tsum_integral hrho Q]
  simp_rw [integral_circleAbelSelfKernelTerm_eq rho hQ]
  unfold circleAbelArcEnergy
  rw [← tsum_neg]
lemma circleAbelLogKernel_one_two_mul_eq
    {Q t : ℝ} (hQ : 0 < Q) (hQpi : Q ≤ Real.pi)
    (ht0 : 0 < t) (ht1 : t < 1) :
    circleAbelLogKernel 1 (2 * Q * t) =
      Real.log (2 * Real.sin (Q * t)) := by
  have hQt0 : 0 < Q * t := mul_pos hQ ht0
  have hQtPi : Q * t < Real.pi := calc
    Q * t ≤ Real.pi * t := mul_le_mul_of_nonneg_right hQpi ht0.le
    _ < Real.pi * 1 := mul_lt_mul_of_pos_left ht1 Real.pi_pos
    _ = Real.pi := mul_one _
  have hsin : 0 < Real.sin (Q * t) :=
    Real.sin_pos_of_pos_of_lt_pi hQt0 hQtPi
  unfold circleAbelLogKernel
  rw [Complex.ofReal_one, one_mul, norm_sub_rev]
  rw [show ((2 * Q * t : ℝ) : ℂ) * Complex.I =
      Complex.I * (2 * Q * t : ℝ) by ring,
    Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [Real.norm_eq_abs,
    show 2 * Q * t / 2 = Q * t by ring,
    abs_of_pos (mul_pos (by norm_num) hsin)]
private lemma coe_two_mul_ne_zero
    {Q t : ℝ} (hQ : 0 < Q) (hQpi : Q ≤ Real.pi)
    (ht0 : 0 < t) (ht1 : t < 1) :
    ((2 * Q * t : ℝ) : (AddCircle (2 * Real.pi))) ≠ 0 := by
  have hu0 : 0 < 2 * Q * t := by positivity
  have huT : 2 * Q * t < 2 * Real.pi := by
    nlinarith [mul_le_mul_of_nonneg_right hQpi ht0.le,
      mul_lt_mul_of_pos_left ht1 Real.pi_pos]
  intro hzero
  have hreal : 2 * Q * t = 0 :=
    (AddCircle.coe_eq_zero_iff_of_mem_Ico
      (p := 2 * Real.pi)
      (show 2 * Q * t ∈ Ico (0 : ℝ) (2 * Real.pi) from
        ⟨hu0.le, huT⟩)).mp hzero
  linarith
private lemma circleLogDeficitAt_two_mul_coe_zero_eq
    {Q t : ℝ} (hQ : 0 < Q) (hQpi : Q ≤ Real.pi)
    (ht0 : 0 < t) (ht1 : t < 1) :
    circleLogDeficitAt ((2 * Q * t : ℝ) : (AddCircle (2 * Real.pi))) 0 =
      -Real.log (Real.sin (Q * t)) := by
  have hsin : 0 < Real.sin (Q * t) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos hQ ht0
    · calc
        Q * t ≤ Real.pi * t :=
          mul_le_mul_of_nonneg_right hQpi ht0.le
        _ < Real.pi * 1 := mul_lt_mul_of_pos_left ht1 Real.pi_pos
        _ = Real.pi := mul_one _
  have hboundary := circleAbelLogKernelOn_one_eq_log_two_sub_deficit
    (x := ((2 * Q * t : ℝ) : (AddCircle (2 * Real.pi))))
    (y := (0 : (AddCircle (2 * Real.pi))))
    (coe_two_mul_ne_zero hQ hQpi ht0 ht1)
  have hcoord : circleAbelLogKernelOn 1
      ((2 * Q * t : ℝ) : (AddCircle (2 * Real.pi))) 0 =
      circleAbelLogKernel 1 (2 * Q * t) := by
    simpa only [AddCircle.coe_zero, sub_zero] using!
      circleAbelLogKernelOn_coe_coe 1 (2 * Q * t) 0
  rw [hcoord, circleAbelLogKernel_one_two_mul_eq hQ hQpi ht0 ht1,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hsin.ne'] at hboundary
  linarith
private lemma abs_circleAbelLogKernel_two_mul_le
    {rho Q t : ℝ} (hrhoLower : (1 / 2 : ℝ) ≤ rho)
    (hrhoUpper : rho ≤ 1)
    (hQ : 0 < Q) (hQpi : Q ≤ Real.pi)
    (ht0 : 0 < t) (ht1 : t < 1) :
    |circleAbelLogKernel rho (2 * Q * t)| ≤
      Real.log 2 - Real.log (Real.sin (Q * t)) := by
  have hbound := abs_circleAbelLogKernelOn_le_log_two_add_deficit
    (x := ((2 * Q * t : ℝ) : (AddCircle (2 * Real.pi))))
    (y := (0 : (AddCircle (2 * Real.pi))))
    hrhoLower hrhoUpper (coe_two_mul_ne_zero hQ hQpi ht0 ht1)
  have hcoord : circleAbelLogKernelOn rho
      ((2 * Q * t : ℝ) : (AddCircle (2 * Real.pi))) 0 =
      circleAbelLogKernel rho (2 * Q * t) := by
    simpa only [AddCircle.coe_zero, sub_zero] using!
      circleAbelLogKernelOn_coe_coe rho (2 * Q * t) 0
  rw [hcoord,
    circleLogDeficitAt_two_mul_coe_zero_eq hQ hQpi ht0 ht1] at hbound
  linarith
private def circleSelfDominatingFunction (Q t : ℝ) : ℝ :=
  2 * (Real.log 2 - Real.log (Real.sin (Q * t)))
private lemma intervalIntegrable_circleSelfDominatingFunction
    {Q : ℝ} (hQ : 0 < Q) :
    IntervalIntegrable (circleSelfDominatingFunction Q) volume 0 1 := by
  have hsin := (intervalIntegrable_log_sin
    (a := (0 : ℝ)) (b := Q)).comp_mul_left (c := Q)
  have hsin' : IntervalIntegrable
      (fun t : ℝ ↦ Real.log (Real.sin (Q * t))) volume 0 1 := by
    simpa [Function.comp_apply, hQ.ne'] using! hsin
  have hconst : IntervalIntegrable
      (fun _t : ℝ ↦ Real.log 2) volume 0 1 := intervalIntegrable_const
  exact (hconst.sub hsin').const_mul 2
private lemma measurable_circleAbelLogKernel_real (rho : ℝ) :
    Measurable (circleAbelLogKernel rho) := by
  unfold circleAbelLogKernel
  exact Real.measurable_log.comp
    ((by fun_prop : Continuous (fun u : ℝ ↦
      (1 : ℂ) - (rho : ℂ) * Complex.exp (u * Complex.I))).norm.measurable)
theorem tendsto_circleAbelSelfEnergy_one
    {Q : ℝ} (hQ : 0 < Q) (hQpi : Q ≤ Real.pi) :
    Tendsto (fun rho : ℝ ↦ circleAbelSelfEnergy rho Q)
      (nhdsWithin 1 (Iio 1)) (nhds (circleSelfEnergy Q)) := by
  let mu : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun rho t ↦
    (2 * (1 - t)) * circleAbelLogKernel rho (2 * Q * t)
  let f : ℝ → ℝ := fun t ↦ 2 * circleSelfEnergyIntegrand Q t
  have hnear : Ioi (1 / 2 : ℝ) ∈ nhdsWithin 1 (Iio 1) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  have hDCT : Tendsto
      (fun rho : ℝ ↦ ∫ t, F rho t ∂mu)
      (nhdsWithin 1 (Iio 1))
      (nhds (∫ t, f t ∂mu)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (circleSelfDominatingFunction Q)
    · exact Filter.Eventually.of_forall fun rho ↦
        (by
          have hkernel : Measurable (fun t : ℝ ↦
              circleAbelLogKernel rho (2 * Q * t)) :=
            (measurable_circleAbelLogKernel_real rho).comp (by fun_prop)
          exact ((by fun_prop : Measurable (fun t : ℝ ↦ 2 * (1 - t))).mul
            hkernel).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin, hnear] with
        rho hrhoUpper hrhoLower
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hkernel := abs_circleAbelLogKernel_two_mul_le
        hrhoLower.le hrhoUpper.le hQ hQpi ht.1 ht.2
      have hkernelNonneg :
          0 ≤ Real.log 2 - Real.log (Real.sin (Q * t)) :=
        (abs_nonneg _).trans hkernel
      have hfactor : |2 * (1 - t)| ≤ 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (by linarith [ht.2])]
        linarith [ht.1]
      dsimp only [F, circleSelfDominatingFunction]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hfactor hkernel (abs_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 2)
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le
        (f := circleSelfDominatingFunction Q)
        (by norm_num : (0 : ℝ) ≤ 1)).mp
          (intervalIntegrable_circleSelfDominatingFunction hQ)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hxy := coe_two_mul_ne_zero hQ hQpi ht.1 ht.2
      have htendOn := tendsto_circleAbelLogKernelOn_one
        (x := ((2 * Q * t : ℝ) : (AddCircle (2 * Real.pi))))
        (y := (0 : (AddCircle (2 * Real.pi)))) hxy
      have hcoord (rho : ℝ) : circleAbelLogKernelOn rho
          ((2 * Q * t : ℝ) : (AddCircle (2 * Real.pi))) 0 =
          circleAbelLogKernel rho (2 * Q * t) := by
        simpa only [AddCircle.coe_zero, sub_zero] using!
          circleAbelLogKernelOn_coe_coe rho (2 * Q * t) 0
      have htend : Tendsto
          (fun rho : ℝ ↦ circleAbelLogKernel rho (2 * Q * t))
          (nhdsWithin 1 (Iio 1))
          (nhds (Real.log (2 * Real.sin (Q * t)))) := by
        have htendKernel := htendOn.congr'
          (Filter.Eventually.of_forall fun rho ↦ hcoord rho)
        simpa only [hcoord 1,
          circleAbelLogKernel_one_two_mul_eq hQ hQpi ht.1 ht.2] using!
            htendKernel
      have hweighted := htend.const_mul (2 * (1 - t))
      dsimp only [F, f, circleSelfEnergyIntegrand]
      convert! hweighted using 1
      ring_nf
  have hsource (rho : ℝ) :
      (∫ t, F rho t ∂mu) = circleAbelSelfEnergy rho Q := by
    dsimp only [F, mu]
    rw [circleAbelSelfEnergy]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
  have htarget : (∫ t, f t ∂mu) = circleSelfEnergy Q := by
    dsimp only [f, mu]
    unfold circleSelfEnergy
    rw [← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
  rw [htarget] at hDCT
  exact hDCT.congr' (Filter.Eventually.of_forall fun rho ↦
    hsource rho)
theorem circleArcEnergy_self_eq_circleSelfEnergy
    {Q : ℝ} (hQ : 0 < Q) (hQpi : Q ≤ Real.pi) :
    circleArcEnergy Q Q = circleSelfEnergy Q := by
  have hself := tendsto_circleAbelSelfEnergy_one hQ hQpi
  have harc := tendsto_circleAbelArcEnergy_one hQ hQ
  have hnear : Ioi (-1 : ℝ) ∈ nhdsWithin 1 (Iio 1) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  have heq : ∀ᶠ rho in nhdsWithin 1 (Iio 1),
      circleAbelSelfEnergy rho Q = circleAbelArcEnergy rho Q Q := by
    filter_upwards [self_mem_nhdsWithin, hnear] with
      rho hrhoUpper hrhoLower
    exact circleAbelSelfEnergy_eq_circleAbelArcEnergy
      (by
        rw [abs_lt]
        exact ⟨hrhoLower, hrhoUpper⟩)
      hQ
  have harcToSelf : Tendsto
      (fun rho : ℝ ↦ circleAbelArcEnergy rho Q Q)
      (nhdsWithin 1 (Iio 1)) (nhds (circleSelfEnergy Q)) :=
    hself.congr' heq
  exact tendsto_nhds_unique harc harcToSelf
end
end Erdos1038
end
