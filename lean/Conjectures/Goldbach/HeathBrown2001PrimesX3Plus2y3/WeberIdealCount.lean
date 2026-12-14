import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicUnitGroup

/-!
# Weber Ideal Count for Z[cbrt 2] (Heath-Brown 2001, Lemma 4.1 & Lemma 3.3)

Proves Weber's asymptotic ideal-counting theorem for `K = Q(cbrt 2)`:
  `|idealCount X - gamma0 * X| <= C * X^(2/3)` for all `X >= 1`,
where `gamma0 = pi * log eps0 / sqrt 27`, together with the Type I divisor-sum
corollary (Heath-Brown 2001, Lemma 3.3) for ideals divisible by a fixed ideal `(alpha)`.
-/

namespace HeathBrown2001

noncomputable section

open MeasureTheory Set
open scoped Classical

/-- Weber constant gamma0 = pi * log(eps0) / sqrt(27) for Q(cbrt 2). -/
def gamma0 : ℝ := Real.pi * Real.log eps0 / Real.sqrt 27

lemma gamma0_pos : 0 < gamma0 := by
  unfold gamma0
  exact div_pos (mul_pos Real.pi_pos log_eps0_pos) (Real.sqrt_pos.mpr (by norm_num))

/-- Linear embedding R x C -> R x C corresponding to (a, b + c*i) |-> (sigmaReal, sigma1). -/
def embedMap : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ) where
  toFun p :=
    (p.1 + p.2.re * cbrt2 + p.2.im * cbrt2 ^ 2,
      ⟨p.1 - (1 / 2 : ℝ) * p.2.re * cbrt2 - (1 / 2 : ℝ) * p.2.im * cbrt2 ^ 2,
       (Real.sqrt 3 / 2) * (p.2.re * cbrt2 - p.2.im * cbrt2 ^ 2)⟩)
  map_add' p q := by
    apply Prod.ext
    · simp; ring
    · apply Complex.ext <;> simp <;> ring
  map_smul' r p := by
    apply Prod.ext
    · simp; ring
    · apply Complex.ext <;> simp <;> ring

/-- Map a CubicInt to its coordinate point in R x C. -/
def toRC (z : CubicInt) : ℝ × ℂ := ((z.a : ℝ), ⟨(z.b : ℝ), (z.c : ℝ)⟩)

lemma embedMap_toRC (z : CubicInt) : embedMap (toRC z) = (sigmaReal z, sigma1 z) := by
  apply Prod.ext
  · simp [embedMap, toRC, sigma0_apply]
  · apply Complex.ext <;> simp [embedMap, toRC, sigma1Re, sigma1Im]

/-- Standard R-basis {(1,0), (0,1), (0,I)} of R x C. -/
def rcBasis : Module.Basis (Fin 3) ℝ (ℝ × ℂ) :=
  Module.Basis.ofEquivFun
    { toFun := fun p => ![p.1, p.2.re, p.2.im]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun r p => by ext i; fin_cases i <;> simp
      invFun := fun v => (v 0, ⟨v 1, v 2⟩)
      left_inv := fun p => by cases p with | mk x w => cases w; rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl }

lemma det_embedMap : LinearMap.det embedMap = Real.sqrt 27 := by
  rw [← LinearMap.det_toMatrix rcBasis]
  rw [Matrix.det_fin_three]
  have h00 : LinearMap.toMatrix rcBasis rcBasis embedMap 0 0 = 1 := by
    simp [LinearMap.toMatrix_apply, rcBasis, embedMap]
  have h01 : LinearMap.toMatrix rcBasis rcBasis embedMap 0 1 = cbrt2 := by
    simp [LinearMap.toMatrix_apply, rcBasis, embedMap]
  have h02 : LinearMap.toMatrix rcBasis rcBasis embedMap 0 2 = cbrt2 ^ 2 := by
    simp [LinearMap.toMatrix_apply, rcBasis, embedMap]
  have h10 : LinearMap.toMatrix rcBasis rcBasis embedMap 1 0 = 1 := by
    simp [LinearMap.toMatrix_apply, rcBasis, embedMap]
  have h11 : LinearMap.toMatrix rcBasis rcBasis embedMap 1 1 = -(1 / 2 : ℝ) * cbrt2 := by
    simp [LinearMap.toMatrix_apply, rcBasis, embedMap]
  have h12 : LinearMap.toMatrix rcBasis rcBasis embedMap 1 2 = -(1 / 2 : ℝ) * cbrt2 ^ 2 := by
    simp [LinearMap.toMatrix_apply, rcBasis, embedMap]
  have h20 : LinearMap.toMatrix rcBasis rcBasis embedMap 2 0 = 0 := by
    simp [LinearMap.toMatrix_apply, rcBasis, embedMap]
  have h21 : LinearMap.toMatrix rcBasis rcBasis embedMap 2 1 = (Real.sqrt 3 / 2) * cbrt2 := by
    simp [LinearMap.toMatrix_apply, rcBasis, embedMap]
  have h22 : LinearMap.toMatrix rcBasis rcBasis embedMap 2 2 = -(Real.sqrt 3 / 2) * cbrt2 ^ 2 := by
    simp [LinearMap.toMatrix_apply, rcBasis, embedMap]
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  have h27 : Real.sqrt 27 = 3 * Real.sqrt 3 := by
    have : (27 : ℝ) = 3 ^ 2 * 3 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h27]
  have h3 := cbrt2_pow_three
  linear_combination (3 / 2 * Real.sqrt 3) * h3

lemma embedMap_bijective : Function.Bijective embedMap := by
  have hdet : (LinearMap.toMatrix rcBasis rcBasis embedMap).det ≠ 0 := by
    rw [LinearMap.det_toMatrix, det_embedMap]
    exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 27)).ne'
  have hunit : IsUnit (LinearMap.toMatrix rcBasis rcBasis embedMap).det := isUnit_iff_ne_zero.mpr hdet
  exact (LinearEquiv.ofIsUnitDet hunit).bijective

lemma volume_embedMap_image (S : Set (ℝ × ℂ)) :
    volume (embedMap '' S) = ENNReal.ofReal (Real.sqrt 27) * volume S := by
  rw [Measure.volume_eq_prod, Measure.addHaar_image_linearMap, det_embedMap,
    abs_of_nonneg (Real.sqrt_nonneg 27)]

/-- Unit cube in R x C anchored at a lattice point z : CubicInt. -/
def unitCube (z : CubicInt) : Set (ℝ × ℂ) :=
  Ico (z.a : ℝ) ((z.a : ℝ) + 1) ×ˢ
    {w : ℂ | (z.b : ℝ) ≤ w.re ∧ w.re < (z.b : ℝ) + 1 ∧ (z.c : ℝ) ≤ w.im ∧ w.im < (z.c : ℝ) + 1}

lemma unitCube_disjoint {z₁ z₂ : CubicInt} (hne : z₁ ≠ z₂) :
    Disjoint (unitCube z₁) (unitCube z₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  simp only [unitCube, mem_prod, mem_Ico, mem_ofPred_eq] at hp₁ hp₂
  apply hne
  apply CubicInt.ext
  · have h1 : (z₁.a : ℝ) < (z₂.a : ℝ) + 1 := lt_of_le_of_lt hp₁.1.1 hp₂.1.2
    have h2 : (z₂.a : ℝ) < (z₁.a : ℝ) + 1 := lt_of_le_of_lt hp₂.1.1 hp₁.1.2
    have h1' : z₁.a < z₂.a + 1 := by exact_mod_cast h1
    have h2' : z₂.a < z₁.a + 1 := by exact_mod_cast h2
    omega
  · have h1 : (z₁.b : ℝ) < (z₂.b : ℝ) + 1 := lt_of_le_of_lt hp₁.2.1 hp₂.2.2.1
    have h2 : (z₂.b : ℝ) < (z₁.b : ℝ) + 1 := lt_of_le_of_lt hp₂.2.1 hp₁.2.2.1
    have h1' : z₁.b < z₂.b + 1 := by exact_mod_cast h1
    have h2' : z₂.b < z₁.b + 1 := by exact_mod_cast h2
    omega
  · have h1 : (z₁.c : ℝ) < (z₂.c : ℝ) + 1 := lt_of_le_of_lt hp₁.2.2.2.1 hp₂.2.2.2.2
    have h2 : (z₂.c : ℝ) < (z₁.c : ℝ) + 1 := lt_of_le_of_lt hp₂.2.2.2.1 hp₁.2.2.2.2
    have h1' : z₁.c < z₂.c + 1 := by exact_mod_cast h1
    have h2' : z₂.c < z₁.c + 1 := by exact_mod_cast h2
    omega

lemma measurableSet_unitCube (z : CubicInt) : MeasurableSet (unitCube z) := by
  unfold unitCube
  refine measurableSet_Ico.prod ?_
  have heq : {w : ℂ | (z.b : ℝ) ≤ w.re ∧ w.re < (z.b : ℝ) + 1 ∧
      (z.c : ℝ) ≤ w.im ∧ w.im < (z.c : ℝ) + 1} =
      Complex.measurableEquivRealProd ⁻¹'
        (Ico (z.b : ℝ) ((z.b : ℝ) + 1) ×ˢ Ico (z.c : ℝ) ((z.c : ℝ) + 1)) := by
    ext w; simp [Complex.measurableEquivRealProd, and_assoc]
  rw [heq]
  exact (measurableSet_Ico.prod measurableSet_Ico).preimage Complex.measurableEquivRealProd.measurable

lemma volume_unitCube (z : CubicInt) : volume (unitCube z) = 1 := by
  unfold unitCube
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
  have h2 : volume {w : ℂ | (z.b : ℝ) ≤ w.re ∧ w.re < (z.b : ℝ) + 1 ∧
      (z.c : ℝ) ≤ w.im ∧ w.im < (z.c : ℝ) + 1} = 1 := by
    have heq : {w : ℂ | (z.b : ℝ) ≤ w.re ∧ w.re < (z.b : ℝ) + 1 ∧
        (z.c : ℝ) ≤ w.im ∧ w.im < (z.c : ℝ) + 1} =
        Complex.measurableEquivRealProd ⁻¹'
          (Ico (z.b : ℝ) ((z.b : ℝ) + 1) ×ˢ Ico (z.c : ℝ) ((z.c : ℝ) + 1)) := by
      ext w; simp [Complex.measurableEquivRealProd, and_assoc]
    rw [heq, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    simp
  rw [h2]; simp

lemma volume_biUnion_unitCube (S : Finset CubicInt) :
    volume (⋃ z ∈ S, unitCube z) = (S.card : ENNReal) := by
  rw [measure_biUnion_finset]
  · simp [volume_unitCube]
  · intro z₁ _ z₂ _ hne
    exact unitCube_disjoint hne
  · intro z _
    exact measurableSet_unitCube z

/-- Every point of R x C belongs to the unit cube of its integer floor lattice point. -/
lemma mem_unitCube_floor (p : ℝ × ℂ) :
    p ∈ unitCube ⟨⌊p.1⌋, ⌊p.2.re⌋, ⌊p.2.im⌋⟩ := by
  simp only [unitCube, mem_prod, mem_Ico, mem_ofPred_eq]
  exact ⟨⟨Int.floor_le _, Int.lt_floor_add_one _⟩,
    ⟨Int.floor_le _, Int.lt_floor_add_one _, Int.floor_le _, Int.lt_floor_add_one _⟩⟩

/-- Perturbation bound for embedMap across a unit cube: |r - r0| <= 4 and ||w - w0|| <= 6. -/
lemma embedMap_unitCube_dist {z : CubicInt} {p : ℝ × ℂ} (hp : p ∈ unitCube z) :
    |(embedMap p).1 - sigmaReal z| ≤ 4 ∧ ‖(embedMap p).2 - sigma1 z‖ ≤ 6 := by
  simp only [unitCube, mem_prod, mem_Ico, mem_ofPred_eq] at hp
  set dx : ℝ := p.1 - (z.a : ℝ)
  set dy : ℝ := p.2.re - (z.b : ℝ)
  set dz : ℝ := p.2.im - (z.c : ℝ)
  have hdx0 : 0 ≤ dx := by linarith [hp.1.1]
  have hdx1 : dx ≤ 1 := by linarith [hp.1.2]
  have hdy0 : 0 ≤ dy := by linarith [hp.2.1]
  have hdy1 : dy ≤ 1 := by linarith [hp.2.2.1]
  have hdz0 : 0 ≤ dz := by linarith [hp.2.2.2.1]
  have hdz1 : dz ≤ 1 := by linarith [hp.2.2.2.2]
  have hdiff1 : (embedMap p).1 - sigmaReal z = dx + dy * cbrt2 + dz * cbrt2 ^ 2 := by
    simp only [embedMap, sigma0_apply, LinearMap.coe_mk, AddHom.coe_mk, dx, dy, dz]; ring
  have hdiff_re : ((embedMap p).2 - sigma1 z).re =
      dx - (1 / 2 : ℝ) * dy * cbrt2 - (1 / 2 : ℝ) * dz * cbrt2 ^ 2 := by
    simp only [embedMap, Complex.sub_re, sigma1_re, sigma1Re, LinearMap.coe_mk, AddHom.coe_mk,
      dx, dy, dz]; ring
  have hdiff_im : ((embedMap p).2 - sigma1 z).im =
      (Real.sqrt 3 / 2) * (dy * cbrt2 - dz * cbrt2 ^ 2) := by
    simp only [embedMap, Complex.sub_im, sigma1_im, sigma1Im, LinearMap.coe_mk, AddHom.coe_mk,
      dy, dz]; ring
  constructor
  · rw [hdiff1, abs_le]
    constructor <;> nlinarith [cbrt2_pos, cbrt2_lt, cbrt2_sq_lt]
  · have hre : |((embedMap p).2 - sigma1 z).re| ≤ 3 := by
      rw [hdiff_re, abs_le]
      constructor <;> nlinarith [cbrt2_pos, cbrt2_lt, cbrt2_sq_lt]
    have hs3 : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have him : |((embedMap p).2 - sigma1 z).im| ≤ 3 := by
      rw [hdiff_im, abs_le]
      have hnn : 0 ≤ Real.sqrt 3 / 2 := by positivity
      have h1 : -2 ≤ dy * cbrt2 - dz * cbrt2 ^ 2 := by nlinarith [cbrt2_pos, cbrt2_lt, cbrt2_sq_lt]
      have h2 : dy * cbrt2 - dz * cbrt2 ^ 2 ≤ 2 := by nlinarith [cbrt2_pos, cbrt2_lt, cbrt2_sq_lt]
      constructor <;> nlinarith
    have hnorm : ‖(embedMap p).2 - sigma1 z‖ ≤
        |((embedMap p).2 - sigma1 z).re| + |((embedMap p).2 - sigma1 z).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    linarith

/-- Volume of a 2D annulus {w : C | a < ||w||^2 <= b} for 0 <= a <= b. -/
lemma volume_annulus {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    volume {w : ℂ | a < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ b} = ENNReal.ofReal (Real.pi * (b - a)) := by
  have hb : 0 ≤ b := ha.trans hab
  have hset : {w : ℂ | a < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ b} =
      Metric.closedBall (0 : ℂ) (Real.sqrt b) \ Metric.closedBall (0 : ℂ) (Real.sqrt a) := by
    ext w
    simp only [mem_ofPred_eq, mem_sdiff, Metric.mem_closedBall, dist_zero_right, not_le]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(Real.le_sqrt (norm_nonneg w) hb).mpr h2,
        (Real.sqrt_lt' (by
          have : 0 < ‖w‖ ^ 2 := lt_of_le_of_lt ha h1
          exact norm_pos_iff.mpr (by intro h0; simp [h0] at this))).mpr h1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · have hsq : Real.sqrt a ^ 2 < ‖w‖ ^ 2 :=
          pow_lt_pow_left₀ h2 (Real.sqrt_nonneg a) (by norm_num)
        rwa [Real.sq_sqrt ha] at hsq
      · have hsq : ‖w‖ ^ 2 ≤ Real.sqrt b ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg w) h1 2
        rwa [Real.sq_sqrt hb] at hsq
  rw [hset, measure_sdiff (Metric.closedBall_subset_closedBall (Real.sqrt_le_sqrt hab))
    Metric.isClosed_closedBall.nullMeasurableSet (by
      rw [Complex.volume_closedBall]; exact ENNReal.mul_ne_top (by simp) (by simp))]
  rw [Complex.volume_closedBall, Complex.volume_closedBall]
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg b), Real.sq_sqrt hb,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg a), Real.sq_sqrt ha]
  have hpi : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl
  rw [hpi, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul ha,
    ← ENNReal.ofReal_sub _ (mul_nonneg ha Real.pi_pos.le)]
  congr 1; ring

/-- Volume upper bound for a closed annulus {w : C | a <= ||w||^2 <= b} for 0 <= b. -/
lemma volume_closed_annulus_le (a b : ℝ) (hb : 0 ≤ b) :
    volume {w : ℂ | a ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ b} ≤ ENNReal.ofReal (Real.pi * (b - max 0 a)) := by
  by_cases hab : max 0 a ≤ b
  · have hsub : {w : ℂ | a ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ b} ⊆
        Metric.closedBall (0 : ℂ) (Real.sqrt b) \ Metric.ball (0 : ℂ) (Real.sqrt (max 0 a)) := by
      intro w ⟨h1, h2⟩
      simp only [mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, not_lt]
      refine ⟨?_, ?_⟩
      · have hsq : ‖w‖ ^ 2 ≤ Real.sqrt b ^ 2 := by rw [Real.sq_sqrt hb]; exact h2
        nlinarith [norm_nonneg w, Real.sqrt_nonneg b]
      · have hle : max 0 a ≤ ‖w‖ ^ 2 := max_le (sq_nonneg _) h1
        have hsq : Real.sqrt (max 0 a) ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [Real.sq_sqrt (le_max_left 0 a)]; exact hle
        nlinarith [norm_nonneg w, Real.sqrt_nonneg (max 0 a)]
    calc volume {w : ℂ | a ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ b}
        ≤ volume (Metric.closedBall (0 : ℂ) (Real.sqrt b) \
            Metric.ball (0 : ℂ) (Real.sqrt (max 0 a))) := measure_mono hsub
      _ = volume (Metric.closedBall (0 : ℂ) (Real.sqrt b)) -
            volume (Metric.ball (0 : ℂ) (Real.sqrt (max 0 a))) := by
          rw [measure_sdiff (Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (Real.sqrt_le_sqrt hab)))
            Metric.isOpen_ball.nullMeasurableSet (by
              rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (by simp) (by simp))]
      _ = ENNReal.ofReal (Real.pi * (b - max 0 a)) := by
          rw [Complex.volume_closedBall, Complex.volume_ball]
          rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg b), Real.sq_sqrt hb,
            ← ENNReal.ofReal_pow (Real.sqrt_nonneg (max 0 a)), Real.sq_sqrt (le_max_left 0 a)]
          have hpi : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
            rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl
          rw [hpi, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul (le_max_left 0 a),
            ← ENNReal.ofReal_sub _ (mul_nonneg (le_max_left 0 a) Real.pi_pos.le)]
          congr 1; ring
  · have hempty : {w : ℂ | a ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ b} = ∅ := by
      ext w; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      intro h1
      have : max 0 a ≤ ‖w‖ ^ 2 := max_le (sq_nonneg _) h1
      linarith
    rw [hempty, measure_empty]
    exact zero_le

/-- Continuous fundamental domain Omega(R) in R x C corresponding to N(z) <= R^3. -/
def omegaSet (R : ℝ) : Set (ℝ × ℂ) :=
  {p : ℝ × ℂ | 0 < p.1 ∧ ‖p.2‖ ^ 2 ≤ p.1 ^ 2 ∧
    p.1 ^ 2 < eps0 ^ 3 * ‖p.2‖ ^ 2 ∧ p.1 * ‖p.2‖ ^ 2 ≤ R ^ 3}

lemma mem_omegaSet_toRC {R : ℝ} {z : CubicInt} :
    embedMap (toRC z) ∈ omegaSet R ↔ z ∈ fundDomainFinset (R ^ 3) := by
  rw [embedMap_toRC, mem_fundDomainFinset]
  simp only [omegaSet, mem_ofPred_eq, inFundDomain, sigma1NormSq_eq_norm_sq,
    norm_eq_sigma0_mul_sigma1NormSq]
  tauto

lemma measurableSet_omegaSet (R : ℝ) : MeasurableSet (omegaSet R) := by
  unfold omegaSet
  have h1 : MeasurableSet {p : ℝ × ℂ | (0 : ℝ) < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℂ | ‖p.2‖ ^ 2 ≤ p.1 ^ 2} :=
    measurableSet_le ((continuous_norm.comp continuous_snd).measurable.pow_const 2)
      (measurable_fst.pow_const 2)
  have h3 : MeasurableSet {p : ℝ × ℂ | p.1 ^ 2 < eps0 ^ 3 * ‖p.2‖ ^ 2} :=
    measurableSet_lt (measurable_fst.pow_const 2)
      (measurable_const.mul ((continuous_norm.comp continuous_snd).measurable.pow_const 2))
  have h4 : MeasurableSet {p : ℝ × ℂ | p.1 * ‖p.2‖ ^ 2 ≤ R ^ 3} :=
    measurableSet_le (measurable_fst.mul ((continuous_norm.comp continuous_snd).measurable.pow_const 2))
      measurable_const
  exact h1.inter (h2.inter (h3.inter h4))

/-- Exact volume of Omega(R): pi * log(eps0) * R^3. -/
theorem volume_omegaSet {R : ℝ} (hR : 0 < R) :
    volume (omegaSet R) = ENNReal.ofReal (Real.pi * Real.log eps0 * R ^ 3) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_omegaSet R)]
  have hslice : ∀ r : ℝ,
      volume (Prod.mk r ⁻¹' omegaSet R) =
        if r ∈ Ioc 0 R then ENNReal.ofReal (Real.pi * (1 - eps0⁻¹ ^ 3) * r ^ 2)
        else if r ∈ Ioc R (eps0 * R) then ENNReal.ofReal (Real.pi * (R ^ 3 / r - eps0⁻¹ ^ 3 * r ^ 2))
        else 0 := by
    intro r
    by_cases hr1 : r ∈ Ioc 0 R
    · simp only [hr1, ↓reduceIte]
      have hr0 : 0 < r := hr1.1
      have hrR : r ≤ R := hr1.2
      have heq : Prod.mk r ⁻¹' omegaSet R =
          {w : ℂ | eps0⁻¹ ^ 3 * r ^ 2 < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ r ^ 2} := by
        ext w
        simp only [mem_preimage, omegaSet, mem_ofPred_eq, hr0, true_and]
        have he3 : 0 < eps0 ^ 3 := pow_pos eps0_pos 3
        constructor
        · rintro ⟨h1, h2, _⟩
          refine ⟨?_, h1⟩
          rw [inv_pow, inv_mul_lt_iff₀ he3]; exact h2
        · rintro ⟨h1, h2⟩
          refine ⟨h2, ?_, ?_⟩
          · rw [inv_pow, inv_mul_lt_iff₀ he3] at h1; exact h1
          · calc r * ‖w‖ ^ 2 ≤ r * r ^ 2 := mul_le_mul_of_nonneg_left h2 hr0.le
              _ = r ^ 3 := by ring
              _ ≤ R ^ 3 := pow_le_pow_left₀ hr0.le hrR 3
      rw [heq, volume_annulus (mul_nonneg (pow_nonneg (inv_nonneg.mpr eps0_pos.le) 3) (sq_nonneg r)) (by
        have hinv : eps0⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr eps0_pos.le)
          (inv_le_one_of_one_le₀ eps0_gt_one.le)
        nlinarith [sq_nonneg r])]
      congr 1; ring
    · simp only [hr1, ↓reduceIte]
      by_cases hr2 : r ∈ Ioc R (eps0 * R)
      · simp only [hr2, ↓reduceIte]
        have hrR : R < r := hr2.1
        have hr0 : 0 < r := hR.trans hrR
        have hrE : r ≤ eps0 * R := hr2.2
        have heq : Prod.mk r ⁻¹' omegaSet R =
            {w : ℂ | eps0⁻¹ ^ 3 * r ^ 2 < ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ R ^ 3 / r} := by
          ext w
          simp only [mem_preimage, omegaSet, mem_ofPred_eq, hr0, true_and]
          have he3 : 0 < eps0 ^ 3 := pow_pos eps0_pos 3
          constructor
          · rintro ⟨_, h2, h3⟩
            refine ⟨?_, (le_div_iff₀ hr0).mpr (by linarith)⟩
            rw [inv_pow, inv_mul_lt_iff₀ he3]; exact h2
          · rintro ⟨h1, h2⟩
            refine ⟨?_, ?_, ?_⟩
            · have hR3 : R ^ 3 / r ≤ r ^ 2 := by
                rw [div_le_iff₀ hr0]
                have : R ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hR.le hrR.le 3
                linarith
              exact h2.trans hR3
            · rw [inv_pow, inv_mul_lt_iff₀ he3] at h1; exact h1
            · have := (le_div_iff₀ hr0).mp h2; linarith
        have hle : eps0⁻¹ ^ 3 * r ^ 2 ≤ R ^ 3 / r := by
          rw [le_div_iff₀ hr0, inv_pow]
          have hcube : r ^ 3 ≤ (eps0 * R) ^ 3 := pow_le_pow_left₀ hr0.le hrE 3
          have he3 : 0 < eps0 ^ 3 := pow_pos eps0_pos 3
          have : (eps0 ^ 3)⁻¹ * r ^ 2 * r = r ^ 3 / eps0 ^ 3 := by ring
          rw [this, div_le_iff₀ he3]
          linarith [show (eps0 * R) ^ 3 = R ^ 3 * eps0 ^ 3 by ring]
        rw [heq, volume_annulus (mul_nonneg (pow_nonneg (inv_nonneg.mpr eps0_pos.le) 3) (sq_nonneg r)) hle]
      · simp only [hr2, ↓reduceIte]
        have hempty : Prod.mk r ⁻¹' omegaSet R = ∅ := by
          ext w
          simp only [mem_preimage, omegaSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨hr0, _, h2, h3⟩
          have hr_gt : eps0 * R < r := by
            simp only [mem_Ioc, not_and, not_le] at hr1 hr2
            exact hr2 (hr1 hr0)
          have hcube : (eps0 * R) ^ 3 < r ^ 3 :=
            pow_lt_pow_left₀ hr_gt (mul_nonneg eps0_pos.le hR.le) (by norm_num)
          have h1 : r ^ 3 < eps0 ^ 3 * (r * ‖w‖ ^ 2) := by
            have := mul_lt_mul_of_pos_left h2 hr0; linarith
          have h4 : eps0 ^ 3 * (r * ‖w‖ ^ 2) ≤ eps0 ^ 3 * R ^ 3 :=
            mul_le_mul_of_nonneg_left h3 (pow_pos eps0_pos 3).le
          linarith [show (eps0 * R) ^ 3 = eps0 ^ 3 * R ^ 3 by ring]
        rw [hempty, measure_empty]
  simp_rw [hslice]
  have hsplit : (∫⁻ r : ℝ,
      if r ∈ Ioc 0 R then ENNReal.ofReal (Real.pi * (1 - eps0⁻¹ ^ 3) * r ^ 2)
      else if r ∈ Ioc R (eps0 * R) then ENNReal.ofReal (Real.pi * (R ^ 3 / r - eps0⁻¹ ^ 3 * r ^ 2))
      else 0 ∂volume) =
      (∫⁻ r in Ioc 0 R, ENNReal.ofReal (Real.pi * (1 - eps0⁻¹ ^ 3) * r ^ 2) ∂volume) +
      (∫⁻ r in Ioc R (eps0 * R), ENNReal.ofReal (Real.pi * (R ^ 3 / r - eps0⁻¹ ^ 3 * r ^ 2)) ∂volume) := by
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_left]
    · congr 1; ext r
      by_cases h1 : r ∈ Ioc 0 R
      · have h2 : r ∉ Ioc R (eps0 * R) := fun h => not_lt.mpr h1.2 h.1
        simp [Set.indicator, h1, h2]
      · by_cases h2 : r ∈ Ioc R (eps0 * R)
        · simp [Set.indicator, h1, h2]
        · simp [Set.indicator, h1, h2]
    · exact (measurable_const.mul (measurable_id.pow_const 2)).ennreal_ofReal.indicator measurableSet_Ioc
  rw [hsplit]
  have hint1 : ∫⁻ r in Ioc 0 R, ENNReal.ofReal (Real.pi * (1 - eps0⁻¹ ^ 3) * r ^ 2) ∂volume =
      ENNReal.ofReal (Real.pi * (1 - eps0⁻¹ ^ 3) * (R ^ 3 / 3)) := by
    have hnn : ∀ r ∈ Ioc 0 R, 0 ≤ Real.pi * (1 - eps0⁻¹ ^ 3) * r ^ 2 := by
      intro r _
      have hinv : eps0⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr eps0_pos.le)
        (inv_le_one_of_one_le₀ eps0_gt_one.le)
      have : 0 ≤ 1 - eps0⁻¹ ^ 3 := by linarith
      positivity
    have hint : IntegrableOn (fun r : ℝ => Real.pi * (1 - eps0⁻¹ ^ 3) * r ^ 2) (Ioc 0 R) volume :=
      (continuous_const.mul (continuous_pow 2)).integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
    rw [← intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_const_mul,
      integral_pow]
    congr 1; ring
  have hint2 : ∫⁻ r in Ioc R (eps0 * R),
      ENNReal.ofReal (Real.pi * (R ^ 3 / r - eps0⁻¹ ^ 3 * r ^ 2)) ∂volume =
      ENNReal.ofReal (Real.pi * (R ^ 3 * Real.log eps0 - (1 - eps0⁻¹ ^ 3) * (R ^ 3 / 3))) := by
    have hR_le : R ≤ eps0 * R := by nlinarith [eps0_gt_one]
    have hnn : ∀ r ∈ Ioc R (eps0 * R), 0 ≤ Real.pi * (R ^ 3 / r - eps0⁻¹ ^ 3 * r ^ 2) := by
      intro r hr
      have hr0 : 0 < r := hR.trans hr.1
      have hcube : r ^ 3 ≤ (eps0 * R) ^ 3 := pow_le_pow_left₀ hr0.le hr.2 3
      have hdiff : 0 ≤ R ^ 3 / r - eps0⁻¹ ^ 3 * r ^ 2 := by
        rw [sub_nonneg, le_div_iff₀ hr0, inv_pow]
        have he3 : 0 < eps0 ^ 3 := pow_pos eps0_pos 3
        have : (eps0 ^ 3)⁻¹ * r ^ 2 * r = r ^ 3 / eps0 ^ 3 := by ring
        rw [this, div_le_iff₀ he3]
        linarith [show (eps0 * R) ^ 3 = R ^ 3 * eps0 ^ 3 by ring]
      exact mul_nonneg Real.pi_pos.le hdiff
    have hint : IntegrableOn (fun r : ℝ => Real.pi * (R ^ 3 / r - eps0⁻¹ ^ 3 * r ^ 2))
        (Ioc R (eps0 * R)) volume := by
      have hcont : ContinuousOn (fun r : ℝ => Real.pi * (R ^ 3 / r - eps0⁻¹ ^ 3 * r ^ 2))
          (Icc R (eps0 * R)) := by
        refine continuousOn_const.mul ((continuousOn_const.div continuousOn_id ?_).sub
          (continuousOn_const.mul (continuous_pow 2).continuousOn))
        intro r hr; exact (lt_of_lt_of_le hR hr.1).ne'
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
    rw [← intervalIntegral.integral_of_le hR_le, intervalIntegral.integral_const_mul]
    have hdiv_int : IntervalIntegrable (fun r : ℝ => R ^ 3 / r) volume R (eps0 * R) := by
      refine (ContinuousOn.intervalIntegrable ?_)
      rw [uIcc_of_le hR_le]
      exact continuousOn_const.div continuousOn_id (fun r hr => (lt_of_lt_of_le hR hr.1).ne')
    have hpow_int : IntervalIntegrable (fun r : ℝ => eps0⁻¹ ^ 3 * r ^ 2) volume R (eps0 * R) :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hdiv_int hpow_int]
    have h1 : ∫ r in R..(eps0 * R), R ^ 3 / r = R ^ 3 * Real.log eps0 := by
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hR (mul_pos eps0_pos hR),
        mul_div_cancel_right₀ _ hR.ne']
    have h2 : ∫ r in R..(eps0 * R), eps0⁻¹ ^ 3 * r ^ 2 = (1 - eps0⁻¹ ^ 3) * (R ^ 3 / 3) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      have hne : eps0 ≠ 0 := eps0_pos.ne'
      field_simp [hne]; ring
    rw [h1, h2]
  rw [hint1, hint2, ← ENNReal.ofReal_add]
  · congr 1; ring
  · have hinv : eps0⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr eps0_pos.le)
      (inv_le_one_of_one_le₀ eps0_gt_one.le)
    have : 0 ≤ 1 - eps0⁻¹ ^ 3 := by linarith
    positivity
  · have h1 : (1 - eps0⁻¹ ^ 3) / 3 ≤ Real.log eps0 := by
      have hlog : (1 : ℝ) < Real.log eps0 := by
        have hgt : Real.exp 1 < eps0 := by linarith [Real.exp_one_lt_d9, eps0_gt]
        have := Real.log_lt_log (Real.exp_pos 1) hgt
        rwa [Real.log_exp] at this
      have : 0 ≤ eps0⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr eps0_pos.le) 3
      linarith
    have : 0 ≤ R ^ 3 * Real.log eps0 - (1 - eps0⁻¹ ^ 3) * (R ^ 3 / 3) := by
      have : R ^ 3 * Real.log eps0 - (1 - eps0⁻¹ ^ 3) * (R ^ 3 / 3) =
          R ^ 3 * (Real.log eps0 - (1 - eps0⁻¹ ^ 3) / 3) := by ring
      rw [this]; exact mul_nonneg (by positivity) (by linarith)
    exact mul_nonneg Real.pi_pos.le this

/-- Boundary shell covering all embedMap images of unit cubes that straddle the boundary of Omega(R). -/
def shell0 : Set (ℝ × ℂ) := {q : ℝ × ℂ | |q.1| ≤ 8 ∧ ‖q.2‖ ≤ 16}

def shell1 (R : ℝ) : Set (ℝ × ℂ) :=
  {q : ℝ × ℂ | 0 ≤ q.1 ∧ q.1 ≤ 5 * R ∧ |‖q.2‖ ^ 2 - q.1 ^ 2| ≤ 120 * R}

def shell2 (R : ℝ) : Set (ℝ × ℂ) :=
  {q : ℝ × ℂ | 0 ≤ q.1 ∧ q.1 ≤ 5 * R ∧ |‖q.2‖ ^ 2 - eps0⁻¹ ^ 3 * q.1 ^ 2| ≤ 120 * R}

def weberShell3 (R : ℝ) : Set (ℝ × ℂ) :=
  {q : ℝ × ℂ | R / 2 ≤ q.1 ∧ q.1 ≤ 5 * R ∧ |q.1 * ‖q.2‖ ^ 2 - R ^ 3| ≤ 1200 * R ^ 2}

def weberShellSet (R : ℝ) : Set (ℝ × ℂ) := shell0 ∪ shell1 R ∪ shell2 R ∪ weberShell3 R

lemma volume_shell0_le : volume shell0 ≤ ENNReal.ofReal (4096 * Real.pi) := by
  have heq : shell0 = Icc (-8 : ℝ) 8 ×ˢ Metric.closedBall (0 : ℂ) 16 := by
    ext ⟨r, w⟩
    simp [shell0, abs_le, Metric.mem_closedBall, dist_zero_right]
  rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Complex.volume_closedBall]
  have hpi : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]; rfl
  rw [hpi, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 16),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16 ^ 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8 - -8)]
  apply ENNReal.ofReal_le_ofReal
  linarith [Real.pi_pos]

private lemma volume_strip_annulus_le {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    (g : ℝ → ℝ) (hg : Measurable g) :
    volume {q : ℝ × ℂ | a ≤ q.1 ∧ q.1 ≤ b ∧ |‖q.2‖ ^ 2 - g q.1| ≤ M} ≤
      ENNReal.ofReal (2 * Real.pi * M * (b - a)) := by
  have hmeas : MeasurableSet {q : ℝ × ℂ | a ≤ q.1 ∧ q.1 ≤ b ∧ |‖q.2‖ ^ 2 - g q.1| ≤ M} := by
    have h1 : MeasurableSet {q : ℝ × ℂ | a ≤ q.1} :=
      measurableSet_le measurable_const measurable_fst
    have h2 : MeasurableSet {q : ℝ × ℂ | q.1 ≤ b} :=
      measurableSet_le measurable_fst measurable_const
    have hnorm : Measurable (fun q : ℝ × ℂ => ‖q.2‖ ^ 2) :=
      (continuous_norm.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℂ → ℂ))).measurable.pow_const 2
    have h3 : MeasurableSet {q : ℝ × ℂ | |‖q.2‖ ^ 2 - g q.1| ≤ M} :=
      measurableSet_le (continuous_abs.measurable.comp (hnorm.sub (hg.comp measurable_fst)))
        measurable_const
    exact h1.inter (h2.inter h3)
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hle : ∀ r : ℝ,
      volume (Prod.mk r ⁻¹' {q : ℝ × ℂ | a ≤ q.1 ∧ q.1 ≤ b ∧ |‖q.2‖ ^ 2 - g q.1| ≤ M}) ≤
        (Icc a b).indicator (fun _ => ENNReal.ofReal (2 * Real.pi * M)) r := by
    intro r
    by_cases hr : r ∈ Icc a b
    · rw [Set.indicator_of_mem hr]
      by_cases hpos : 0 ≤ g r + M
      · have hsub : Prod.mk r ⁻¹' {q : ℝ × ℂ | a ≤ q.1 ∧ q.1 ≤ b ∧ |‖q.2‖ ^ 2 - g q.1| ≤ M} ⊆
            {w : ℂ | g r - M ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ g r + M} := by
          intro w hw
          simp only [mem_preimage, mem_ofPred_eq] at hw ⊢
          have := abs_le.mp hw.2.2
          exact ⟨by linarith, by linarith⟩
        calc volume (Prod.mk r ⁻¹' _)
            ≤ volume {w : ℂ | g r - M ≤ ‖w‖ ^ 2 ∧ ‖w‖ ^ 2 ≤ g r + M} := measure_mono hsub
          _ ≤ ENNReal.ofReal (Real.pi * (g r + M - max 0 (g r - M))) :=
              volume_closed_annulus_le _ _ hpos
          _ ≤ ENNReal.ofReal (2 * Real.pi * M) := by
              apply ENNReal.ofReal_le_ofReal
              have hmax : g r - M ≤ max 0 (g r - M) := le_max_right _ _
              nlinarith [Real.pi_pos]
      · have hempty : Prod.mk r ⁻¹' {q : ℝ × ℂ | a ≤ q.1 ∧ q.1 ≤ b ∧ |‖q.2‖ ^ 2 - g q.1| ≤ M} = ∅ := by
          ext w; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          intro hw; have := (abs_le.mp hw.2.2).2; nlinarith [sq_nonneg ‖w‖]
        rw [hempty, measure_empty]; exact zero_le
    · rw [Set.indicator_of_notMem hr]
      have hempty : Prod.mk r ⁻¹' {q : ℝ × ℂ | a ≤ q.1 ∧ q.1 ≤ b ∧ |‖q.2‖ ^ 2 - g q.1| ≤ M} = ∅ := by
        ext w; simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hw; exact hr ⟨hw.1, hw.2.1⟩
      rw [hempty, measure_empty]
  calc (∫⁻ r : ℝ, volume (Prod.mk r ⁻¹' _) ∂volume)
      ≤ ∫⁻ r : ℝ, (Icc a b).indicator (fun _ => ENNReal.ofReal (2 * Real.pi * M)) r ∂volume :=
        lintegral_mono hle
    _ = ENNReal.ofReal (2 * Real.pi * M) * volume (Icc a b) := by
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
    _ = ENNReal.ofReal (2 * Real.pi * M * (b - a)) := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]

lemma volume_weberShellSet_le {R : ℝ} (hR : 20 ≤ R) :
    volume (weberShellSet R) ≤ ENNReal.ofReal (27000 * Real.pi * R ^ 2) := by
  have hR0 : 0 < R := by linarith
  have hs0 : volume shell0 ≤ ENNReal.ofReal (4096 * Real.pi) := volume_shell0_le
  have hs1 : volume (shell1 R) ≤ ENNReal.ofReal (1200 * Real.pi * R ^ 2) := by
    have h := volume_strip_annulus_le (by linarith : (0 : ℝ) ≤ 5 * R) (by positivity : 0 ≤ 120 * R)
      (fun r : ℝ => r ^ 2) (measurable_id.pow_const 2)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    ring_nf; linarith
  have hs2 : volume (shell2 R) ≤ ENNReal.ofReal (1200 * Real.pi * R ^ 2) := by
    have h := volume_strip_annulus_le (by linarith : (0 : ℝ) ≤ 5 * R) (by positivity : 0 ≤ 120 * R)
      (fun r : ℝ => eps0⁻¹ ^ 3 * r ^ 2) (measurable_const.mul (measurable_id.pow_const 2))
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    ring_nf; linarith
  have hs3 : volume (weberShell3 R) ≤ ENNReal.ofReal (21600 * Real.pi * R ^ 2) := by
    have hsub : weberShell3 R ⊆ {q : ℝ × ℂ | R / 2 ≤ q.1 ∧ q.1 ≤ 5 * R ∧
        |‖q.2‖ ^ 2 - R ^ 3 / q.1| ≤ 2400 * R} := by
      intro q ⟨hq1, hq2, hq3⟩
      refine ⟨hq1, hq2, ?_⟩
      have hqpos : 0 < q.1 := by linarith
      have hmul : |q.1| * |‖q.2‖ ^ 2 - R ^ 3 / q.1| = |q.1 * ‖q.2‖ ^ 2 - R ^ 3| := by
        rw [← abs_mul]; congr 1; field_simp [hqpos.ne']
      rw [abs_of_pos hqpos] at hmul
      nlinarith
    have h := volume_strip_annulus_le (by linarith : R / 2 ≤ 5 * R) (by positivity : 0 ≤ 2400 * R)
      (fun r : ℝ => R ^ 3 / r) (measurable_const.div measurable_id)
    refine (measure_mono hsub).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
    nlinarith [Real.pi_pos]
  calc volume (weberShellSet R)
      ≤ volume shell0 + volume (shell1 R) + volume (shell2 R) + volume (weberShell3 R) := by
        unfold weberShellSet
        calc volume (shell0 ∪ shell1 R ∪ shell2 R ∪ weberShell3 R)
            ≤ volume (shell0 ∪ shell1 R ∪ shell2 R) + volume (weberShell3 R) := measure_union_le _ _
          _ ≤ (volume (shell0 ∪ shell1 R) + volume (shell2 R)) + volume (weberShell3 R) := by
              gcongr; exact measure_union_le _ _
          _ ≤ (volume shell0 + volume (shell1 R) + volume (shell2 R)) + volume (weberShell3 R) := by
              gcongr; exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (4096 * Real.pi) + ENNReal.ofReal (1200 * Real.pi * R ^ 2) +
          ENNReal.ofReal (1200 * Real.pi * R ^ 2) + ENNReal.ofReal (21600 * Real.pi * R ^ 2) := by
        gcongr
    _ = ENNReal.ofReal (4096 * Real.pi + 1200 * Real.pi * R ^ 2 +
          1200 * Real.pi * R ^ 2 + 21600 * Real.pi * R ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (27000 * Real.pi * R ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        have hR2 : 400 ≤ R ^ 2 := by nlinarith
        nlinarith [Real.pi_pos]

/-- If q = embedMap p and q0 = embedMap (toRC z) with p in unitCube z disagree on
    membership in omegaSet R (for R >= 20), then q lies in weberShellSet R. -/
lemma mem_weberShellSet_of_disagree {R : ℝ} (hR : 20 ≤ R) {z : CubicInt} {p : ℝ × ℂ}
    (hp : p ∈ unitCube z) (hdis : (embedMap p ∈ omegaSet R) ↔ ¬ (embedMap (toRC z) ∈ omegaSet R)) :
    embedMap p ∈ weberShellSet R := by
  set q : ℝ × ℂ := embedMap p
  set q0 : ℝ × ℂ := embedMap (toRC z)
  have hdist := embedMap_unitCube_dist hp
  have hr_dist : |q.1 - q0.1| ≤ 4 := by
    simpa only [q, q0, embedMap_toRC] using hdist.1
  have hw_dist : ‖q.2 - q0.2‖ ≤ 6 := by
    simpa only [q, q0, embedMap_toRC] using hdist.2
  have hnorm_dist : |‖q.2‖ - ‖q0.2‖| ≤ 6 :=
    (abs_norm_sub_norm_le q.2 q0.2).trans hw_dist
  have hR0 : 0 < R := by linarith
  have hin_bnd : ∀ x : ℝ × ℂ, x ∈ omegaSet R → 0 < x.1 ∧ x.1 ≤ eps0 * R ∧ ‖x.2‖ ≤ R := by
    intro x ⟨hx1, hx2, hx3, hx4⟩
    refine ⟨hx1, ?_, ?_⟩
    · have hcube : x.1 ^ 3 ≤ (eps0 * R) ^ 3 := by
        have h1 : x.1 ^ 3 < eps0 ^ 3 * (x.1 * ‖x.2‖ ^ 2) := by
          have := mul_lt_mul_of_pos_left hx3 hx1; linarith
        have h2 : eps0 ^ 3 * (x.1 * ‖x.2‖ ^ 2) ≤ (eps0 * R) ^ 3 := by
          have : (eps0 * R) ^ 3 = eps0 ^ 3 * R ^ 3 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hx4 (pow_pos eps0_pos 3).le
        linarith
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (mul_nonneg eps0_pos.le hR0.le) (by norm_num : 3 ≠ 0)
      linarith
    · have hcube : ‖x.2‖ ^ 3 ≤ R ^ 3 := by
        have hle : ‖x.2‖ ≤ x.1 := by nlinarith [norm_nonneg x.2, hx1]
        have : ‖x.2‖ ^ 3 ≤ x.1 * ‖x.2‖ ^ 2 := by nlinarith [sq_nonneg ‖x.2‖]
        linarith
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt hR0.le (by norm_num : 3 ≠ 0)
      linarith
  have hq_in_or_q0_in : q ∈ omegaSet R ∨ q0 ∈ omegaSet R := by
    by_cases h : q ∈ omegaSet R
    · exact Or.inl h
    · exact Or.inr (by by_contra h0; exact h (hdis.mpr h0))
  have hq_le_5R : |q.1| ≤ 5 * R ∧ |q0.1| ≤ 5 * R ∧ ‖q.2‖ ≤ 2 * R ∧ ‖q0.2‖ ≤ 2 * R := by
    rcases hq_in_or_q0_in with hq | hq0
    · have ⟨h1, h2, h3⟩ := hin_bnd q hq
      have h4 := abs_le.mp hr_dist
      have h5 := abs_le.mp hnorm_dist
      refine ⟨by rw [abs_of_pos h1]; nlinarith [eps0_lt],
        by rw [abs_le]; constructor <;> nlinarith [eps0_lt],
        by linarith, by linarith⟩
    · have ⟨h1, h2, h3⟩ := hin_bnd q0 hq0
      have h4 := abs_le.mp hr_dist
      have h5 := abs_le.mp hnorm_dist
      refine ⟨by rw [abs_le]; constructor <;> nlinarith [eps0_lt],
        by rw [abs_of_pos h1]; nlinarith [eps0_lt],
        by linarith, by linarith⟩
  -- Case 1: q.1 <= 0 or q0.1 <= 0 (then q in shell0)
  by_cases hsign : q.1 ≤ 0 ∨ q0.1 ≤ 0
  · apply Or.inl; apply Or.inl; apply Or.inl
    have h4 := abs_le.mp hr_dist
    have h5 := abs_le.mp hnorm_dist
    rcases hq_in_or_q0_in with hq | hq0
    · have hq0_le : q0.1 ≤ 0 := by rcases hsign with h | h; linarith [hq.1]; exact h
      have hq1_le : q.1 ≤ 4 := by linarith
      have hw_le : ‖q.2‖ ≤ 4 := by nlinarith [hq.2.1, hq.1, norm_nonneg q.2]
      exact ⟨by rw [abs_le]; constructor <;> linarith [hq.1], by linarith⟩
    · have hq_le : q.1 ≤ 0 := by rcases hsign with h | h; exact h; linarith [hq0.1]
      have hq01_le : q0.1 ≤ 4 := by linarith
      have hw0_le : ‖q0.2‖ ≤ 4 := by nlinarith [hq0.2.1, hq0.1, norm_nonneg q0.2]
      exact ⟨by rw [abs_le]; constructor <;> linarith [hq0.1], by linarith⟩
  push Not at hsign
  have hq1_pos : 0 < q.1 := hsign.1
  have hq01_pos : 0 < q0.1 := hsign.2
  have hq1_le : q.1 ≤ 5 * R := by linarith [(abs_le.mp hq_le_5R.1).2]
  have hdiff_w2 : |‖q.2‖ ^ 2 - ‖q0.2‖ ^ 2| ≤ 24 * R := by
    have hfac : ‖q.2‖ ^ 2 - ‖q0.2‖ ^ 2 = (‖q.2‖ - ‖q0.2‖) * (‖q.2‖ + ‖q0.2‖) := by ring
    rw [hfac, abs_mul]
    have hsum : |‖q.2‖ + ‖q0.2‖| ≤ 4 * R := by
      rw [abs_of_nonneg (by positivity)]; linarith [hq_le_5R.2.2.1, hq_le_5R.2.2.2]
    nlinarith [abs_nonneg (‖q.2‖ - ‖q0.2‖)]
  have hdiff_r2 : |q.1 ^ 2 - q0.1 ^ 2| ≤ 40 * R := by
    have hfac : q.1 ^ 2 - q0.1 ^ 2 = (q.1 - q0.1) * (q.1 + q0.1) := by ring
    rw [hfac, abs_mul]
    have hsum : |q.1 + q0.1| ≤ 10 * R := by
      rw [abs_of_pos (by linarith)]; linarith [(abs_le.mp hq_le_5R.1).2, (abs_le.mp hq_le_5R.2.1).2]
    nlinarith [abs_nonneg (q.1 - q0.1)]
  -- Case 2: condition 2 (||w||^2 <= r^2) disagrees
  by_cases hc2 : (‖q.2‖ ^ 2 ≤ q.1 ^ 2) ↔ (‖q0.2‖ ^ 2 ≤ q0.1 ^ 2)
  · -- Case 3: condition 3 (r^2 < eps0^3 * ||w||^2) disagrees
    by_cases hc3 : (q.1 ^ 2 < eps0 ^ 3 * ‖q.2‖ ^ 2) ↔ (q0.1 ^ 2 < eps0 ^ 3 * ‖q0.2‖ ^ 2)
    · -- Case 4: condition 4 (r * ||w||^2 <= R^3) must disagree
      apply Or.inr
      have hc4 : ¬ ((q.1 * ‖q.2‖ ^ 2 ≤ R ^ 3) ↔ (q0.1 * ‖q0.2‖ ^ 2 ≤ R ^ 3)) := by
        intro h4
        have heqv : q ∈ omegaSet R ↔ q0 ∈ omegaSet R := by
          simp only [omegaSet, mem_ofPred_eq, hq1_pos, hq01_pos, true_and]
          exact and_congr hc2 (and_congr hc3 h4)
        by_cases hq : q ∈ omegaSet R
        · exact hdis.mp hq (heqv.mp hq)
        · exact hq (hdis.mpr (fun h0 => hq (heqv.mpr h0)))
      have hq1_ge : R / 2 ≤ q.1 := by
        by_contra hlt
        push Not at hlt
        have h4 := abs_le.mp hr_dist
        have h5 := abs_le.mp hnorm_dist
        have hq0_lt : q0.1 < R / 2 + 4 := by linarith
        have hboth_w : ‖q.2‖ ≤ R / 2 + 10 ∧ ‖q0.2‖ ≤ R / 2 + 10 := by
          rcases hq_in_or_q0_in with hq | hq0
          · have hw : ‖q.2‖ ≤ q.1 := by nlinarith [hq.2.1, hq.1, norm_nonneg q.2]
            exact ⟨by linarith, by linarith⟩
          · have hw0 : ‖q0.2‖ ≤ q0.1 := by nlinarith [hq0.2.1, hq0.1, norm_nonneg q0.2]
            exact ⟨by linarith, by linarith⟩
        have hq_prod : q.1 * ‖q.2‖ ^ 2 ≤ R ^ 3 := by
          have hw2 : ‖q.2‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg q.2]
          nlinarith [sq_nonneg ‖q.2‖]
        have hq0_prod : q0.1 * ‖q0.2‖ ^ 2 ≤ R ^ 3 := by
          have hw2 : ‖q0.2‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg q0.2]
          nlinarith [sq_nonneg ‖q0.2‖]
        exact hc4 ⟨fun _ => hq0_prod, fun _ => hq_prod⟩
      refine ⟨hq1_ge, hq1_le, ?_⟩
      have hdiff : |q.1 * ‖q.2‖ ^ 2 - q0.1 * ‖q0.2‖ ^ 2| ≤ 136 * R ^ 2 := by
        have hre : q.1 * ‖q.2‖ ^ 2 - q0.1 * ‖q0.2‖ ^ 2 =
            (q.1 - q0.1) * ‖q.2‖ ^ 2 + q0.1 * (‖q.2‖ ^ 2 - ‖q0.2‖ ^ 2) := by ring
        rw [hre]
        have htri := abs_add_le ((q.1 - q0.1) * ‖q.2‖ ^ 2) (q0.1 * (‖q.2‖ ^ 2 - ‖q0.2‖ ^ 2))
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖q.2‖)] at htri
        have h1 : |q.1 - q0.1| * ‖q.2‖ ^ 2 ≤ 4 * (4 * R ^ 2) := by
          have hw2 : ‖q.2‖ ^ 2 ≤ 4 * R ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg q.2) hq_le_5R.2.2.1 2; linarith
          exact mul_le_mul hr_dist hw2 (sq_nonneg ‖q.2‖) (by norm_num)
        have h2 : |q0.1| * |‖q.2‖ ^ 2 - ‖q0.2‖ ^ 2| ≤ (5 * R) * (24 * R) :=
          mul_le_mul hq_le_5R.2.1 hdiff_w2 (abs_nonneg _) (by linarith)
        linarith
      have h1 := abs_le.mp hdiff
      have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
      by_cases h : q.1 * ‖q.2‖ ^ 2 ≤ R ^ 3
      · have h0 : R ^ 3 < q0.1 * ‖q0.2‖ ^ 2 := by
          by_contra hle; push Not at hle; exact hc4 ⟨fun _ => hle, fun _ => h⟩
        rw [abs_le]; constructor <;> linarith
      · push Not at h
        have h0 : q0.1 * ‖q0.2‖ ^ 2 ≤ R ^ 3 := by
          by_contra hgt; exact hc4 ⟨fun hh => absurd hh h.not_ge, fun hh => absurd hh hgt⟩
        rw [abs_le]; constructor <;> linarith
    · apply Or.inl; apply Or.inr
      refine ⟨hq1_pos.le, hq1_le, ?_⟩
      have he3 : 0 < eps0 ^ 3 := pow_pos eps0_pos 3
      have hinv_nn : 0 ≤ eps0⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr eps0_pos.le) 3
      have hinv_le : eps0⁻¹ ^ 3 ≤ 1 :=
        pow_le_one₀ (inv_nonneg.mpr eps0_pos.le) (inv_le_one_of_one_le₀ eps0_gt_one.le)
      have hdiff : |(‖q.2‖ ^ 2 - eps0⁻¹ ^ 3 * q.1 ^ 2) - (‖q0.2‖ ^ 2 - eps0⁻¹ ^ 3 * q0.1 ^ 2)| ≤
          64 * R := by
        have hre : (‖q.2‖ ^ 2 - eps0⁻¹ ^ 3 * q.1 ^ 2) - (‖q0.2‖ ^ 2 - eps0⁻¹ ^ 3 * q0.1 ^ 2) =
            (‖q.2‖ ^ 2 - ‖q0.2‖ ^ 2) - eps0⁻¹ ^ 3 * (q.1 ^ 2 - q0.1 ^ 2) := by ring
        rw [hre]
        have htri := abs_sub (‖q.2‖ ^ 2 - ‖q0.2‖ ^ 2) (eps0⁻¹ ^ 3 * (q.1 ^ 2 - q0.1 ^ 2))
        rw [abs_mul, abs_of_nonneg hinv_nn] at htri
        have hmul : eps0⁻¹ ^ 3 * |q.1 ^ 2 - q0.1 ^ 2| ≤ 1 * (40 * R) :=
          mul_le_mul hinv_le hdiff_r2 (abs_nonneg _) zero_le_one
        linarith
      have h1 := abs_le.mp hdiff
      by_cases h : q.1 ^ 2 < eps0 ^ 3 * ‖q.2‖ ^ 2
      · have h0 : eps0 ^ 3 * ‖q0.2‖ ^ 2 ≤ q0.1 ^ 2 := by
          by_contra hlt; push Not at hlt; exact hc3 ⟨fun _ => hlt, fun _ => h⟩
        have ha : eps0⁻¹ ^ 3 * q.1 ^ 2 < ‖q.2‖ ^ 2 := by
          rw [inv_pow, inv_mul_lt_iff₀ he3]; exact h
        have hb : ‖q0.2‖ ^ 2 ≤ eps0⁻¹ ^ 3 * q0.1 ^ 2 := by
          rw [inv_pow, le_inv_mul_iff₀ he3]; exact h0
        rw [abs_le]; constructor <;> linarith
      · push Not at h
        have h0 : q0.1 ^ 2 < eps0 ^ 3 * ‖q0.2‖ ^ 2 := by
          by_contra hle; exact hc3 ⟨fun hh => absurd hh h.not_gt, fun hh => absurd hh hle⟩
        have ha : ‖q.2‖ ^ 2 ≤ eps0⁻¹ ^ 3 * q.1 ^ 2 := by
          rw [inv_pow, le_inv_mul_iff₀ he3]; exact h
        have hb : eps0⁻¹ ^ 3 * q0.1 ^ 2 < ‖q0.2‖ ^ 2 := by
          rw [inv_pow, inv_mul_lt_iff₀ he3]; exact h0
        rw [abs_le]; constructor <;> linarith
  · apply Or.inl; apply Or.inl; apply Or.inr
    refine ⟨hq1_pos.le, hq1_le, ?_⟩
    have hdiff : |(‖q.2‖ ^ 2 - q.1 ^ 2) - (‖q0.2‖ ^ 2 - q0.1 ^ 2)| ≤ 64 * R := by
      have hre : (‖q.2‖ ^ 2 - q.1 ^ 2) - (‖q0.2‖ ^ 2 - q0.1 ^ 2) =
          (‖q.2‖ ^ 2 - ‖q0.2‖ ^ 2) - (q.1 ^ 2 - q0.1 ^ 2) := by ring
      rw [hre]
      have := abs_sub (‖q.2‖ ^ 2 - ‖q0.2‖ ^ 2) (q.1 ^ 2 - q0.1 ^ 2)
      linarith
    have h1 := abs_le.mp hdiff
    by_cases h : ‖q.2‖ ^ 2 ≤ q.1 ^ 2
    · have h0 : q0.1 ^ 2 < ‖q0.2‖ ^ 2 := by
        by_contra hle; push Not at hle; exact hc2 ⟨fun _ => hle, fun _ => h⟩
      rw [abs_le]; constructor <;> linarith
    · push Not at h
      have h0 : ‖q0.2‖ ^ 2 ≤ q0.1 ^ 2 := by
        by_contra hgt; exact hc2 ⟨fun hh => absurd hh h.not_ge, fun hh => absurd hh hgt⟩
      rw [abs_le]; constructor <;> linarith

/-- Weber's Ideal Count for R >= 20: |idealCount (R^3) - gamma0 * R^3| <= C * R^2. -/
lemma weber_ideal_count_large {R : ℝ} (hR : 20 ≤ R) :
    |(idealCount (R ^ 3) : ℝ) - gamma0 * R ^ 3| ≤ (27000 * Real.pi / Real.sqrt 27) * R ^ 2 := by
  have hR0 : 0 < R := by linarith
  set S : Finset CubicInt := fundDomainFinset (R ^ 3)
  set U : Set (ℝ × ℂ) := ⋃ z ∈ S, unitCube z
  have hvolU : volume (embedMap '' U) =
      ENNReal.ofReal (Real.sqrt 27 * (idealCount (R ^ 3) : ℝ)) := by
    rw [volume_embedMap_image, volume_biUnion_unitCube]
    unfold idealCount
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg 27), ENNReal.ofReal_natCast]
  have hsub_hi : embedMap '' U ⊆ omegaSet R ∪ weberShellSet R := by
    rintro q ⟨p, hpU, rfl⟩
    simp only [U, mem_iUnion] at hpU
    rcases hpU with ⟨z, hzS, hpz⟩
    by_cases hq : embedMap p ∈ omegaSet R
    · exact Or.inl hq
    · refine Or.inr (mem_weberShellSet_of_disagree hR hpz ?_)
      have hz_om : embedMap (toRC z) ∈ omegaSet R := mem_omegaSet_toRC.mpr hzS
      tauto
  have hsub_lo : omegaSet R ⊆ embedMap '' U ∪ weberShellSet R := by
    intro q hq
    obtain ⟨p, rfl⟩ := embedMap_bijective.surjective q
    let z : CubicInt := ⟨⌊p.1⌋, ⌊p.2.re⌋, ⌊p.2.im⌋⟩
    have hpz : p ∈ unitCube z := mem_unitCube_floor p
    by_cases hzS : z ∈ S
    · exact Or.inl ⟨p, mem_biUnion hzS hpz, rfl⟩
    · refine Or.inr (mem_weberShellSet_of_disagree hR hpz ?_)
      have hz_not : embedMap (toRC z) ∉ omegaSet R := mt mem_omegaSet_toRC.mp hzS
      tauto
  have hhi_enn : ENNReal.ofReal (Real.sqrt 27 * (idealCount (R ^ 3) : ℝ)) ≤
      ENNReal.ofReal (Real.pi * Real.log eps0 * R ^ 3 + 27000 * Real.pi * R ^ 2) := by
    rw [← hvolU]
    calc volume (embedMap '' U)
        ≤ volume (omegaSet R ∪ weberShellSet R) := measure_mono hsub_hi
      _ ≤ volume (omegaSet R) + volume (weberShellSet R) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.pi * Real.log eps0 * R ^ 3) +
            ENNReal.ofReal (27000 * Real.pi * R ^ 2) := by
          rw [volume_omegaSet hR0]
          gcongr; exact volume_weberShellSet_le hR
      _ = ENNReal.ofReal (Real.pi * Real.log eps0 * R ^ 3 + 27000 * Real.pi * R ^ 2) := by
          rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg Real.pi_pos.le log_eps0_pos.le) (by positivity))
            (by positivity)]
  have hlo_enn : ENNReal.ofReal (Real.pi * Real.log eps0 * R ^ 3) ≤
      ENNReal.ofReal (Real.sqrt 27 * (idealCount (R ^ 3) : ℝ) + 27000 * Real.pi * R ^ 2) := by
    rw [← volume_omegaSet hR0]
    calc volume (omegaSet R)
        ≤ volume (embedMap '' U ∪ weberShellSet R) := measure_mono hsub_lo
      _ ≤ volume (embedMap '' U) + volume (weberShellSet R) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.sqrt 27 * (idealCount (R ^ 3) : ℝ)) +
            ENNReal.ofReal (27000 * Real.pi * R ^ 2) := by
          rw [hvolU]
          gcongr; exact volume_weberShellSet_le hR
      _ = ENNReal.ofReal (Real.sqrt 27 * (idealCount (R ^ 3) : ℝ) + 27000 * Real.pi * R ^ 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hhi : Real.sqrt 27 * (idealCount (R ^ 3) : ℝ) ≤
      Real.pi * Real.log eps0 * R ^ 3 + 27000 * Real.pi * R ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by
      have := Real.pi_pos; have := log_eps0_pos; positivity)).mp hhi_enn
  have hlo : Real.pi * Real.log eps0 * R ^ 3 ≤
      Real.sqrt 27 * (idealCount (R ^ 3) : ℝ) + 27000 * Real.pi * R ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlo_enn
  have hs27 : 0 < Real.sqrt 27 := Real.sqrt_pos.mpr (by norm_num)
  rw [abs_le]
  unfold gamma0
  constructor
  · have : -27000 * Real.pi * R ^ 2 ≤ Real.sqrt 27 * (idealCount (R ^ 3) : ℝ) -
        Real.pi * Real.log eps0 * R ^ 3 := by linarith
    have hdiv := div_le_div_of_nonneg_right this hs27.le
    have hlhs : -27000 * Real.pi * R ^ 2 / Real.sqrt 27 =
        -(27000 * Real.pi / Real.sqrt 27 * R ^ 2) := by ring
    have hrhs : (Real.sqrt 27 * (idealCount (R ^ 3) : ℝ) - Real.pi * Real.log eps0 * R ^ 3) /
        Real.sqrt 27 = (idealCount (R ^ 3) : ℝ) - Real.pi * Real.log eps0 / Real.sqrt 27 * R ^ 3 := by
      field_simp [hs27.ne']
    linarith
  · have : Real.sqrt 27 * (idealCount (R ^ 3) : ℝ) - Real.pi * Real.log eps0 * R ^ 3 ≤
        27000 * Real.pi * R ^ 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right this hs27.le
    have hrhs : 27000 * Real.pi * R ^ 2 / Real.sqrt 27 =
        27000 * Real.pi / Real.sqrt 27 * R ^ 2 := by ring
    have hlhs : (Real.sqrt 27 * (idealCount (R ^ 3) : ℝ) - Real.pi * Real.log eps0 * R ^ 3) /
        Real.sqrt 27 = (idealCount (R ^ 3) : ℝ) - Real.pi * Real.log eps0 / Real.sqrt 27 * R ^ 3 := by
      field_simp [hs27.ne']
    linarith

lemma idealCount_mono {X Y : ℝ} (hXY : X ≤ Y) : idealCount X ≤ idealCount Y := by
  unfold idealCount
  apply Finset.card_le_card
  intro z hz
  rw [mem_fundDomainFinset] at hz ⊢
  exact ⟨hz.1, hz.2.trans hXY⟩

/-- Heath-Brown (2001) Lemma 4.1 (Weber's Ideal Count for Q(cbrt 2)):
    there exists C > 0 such that for all X >= 1,
      |idealCount X - gamma0 * X| <= C * X^(2/3). -/
theorem weber_ideal_count :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      |(idealCount X : ℝ) - gamma0 * X| ≤ C * X ^ ((2 : ℝ) / 3) := by
  let C0 : ℝ := 27000 * Real.pi / Real.sqrt 27
  let C : ℝ := max C0 ((idealCount (20 ^ 3) : ℝ) + gamma0 * 20 ^ 3)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro X hX
  have hXpos : 0 < X := by linarith
  set R : ℝ := X ^ ((1 : ℝ) / 3)
  have hR_ge1 : 1 ≤ R := Real.one_le_rpow hX (by norm_num)
  have hR3 : R ^ 3 = X := by
    dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
  have hR2 : R ^ 2 = X ^ ((2 : ℝ) / 3) := by
    dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
  by_cases h20 : 20 ≤ R
  · have h := weber_ideal_count_large h20
    rw [hR3, hR2] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at h20
    have hX_le : X ≤ 20 ^ 3 := by
      rw [← hR3]; exact pow_le_pow_left₀ (by linarith) h20.le 3
    have hic_le : (idealCount X : ℝ) ≤ (idealCount (20 ^ 3) : ℝ) := by
      exact_mod_cast idealCount_mono hX_le
    have hR2_ge1 : 1 ≤ X ^ ((2 : ℝ) / 3) := Real.one_le_rpow hX (by norm_num)
    have habs : |(idealCount X : ℝ) - gamma0 * X| ≤
        (idealCount (20 ^ 3) : ℝ) + gamma0 * 20 ^ 3 := by
      rw [abs_le]
      have hgp := gamma0_pos
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (idealCount X)]
    calc |(idealCount X : ℝ) - gamma0 * X|
        ≤ (idealCount (20 ^ 3) : ℝ) + gamma0 * 20 ^ 3 := habs
      _ ≤ C := le_max_right _ _
      _ ≤ C * X ^ ((2 : ℝ) / 3) := by
          have hCpos : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
          nlinarith

/-- Heath-Brown (2001) Lemma 3.3 (Type I ideal count for multiples of alpha):
    for any nonzero alpha and X >= |N(alpha)|,
      |#{z in fundDomainFinset X : alpha | z} - gamma0 * X / |N(alpha)|| <= C * (X / |N(alpha)|)^(2/3). -/
theorem typeI_ideal_count_B :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : CubicInt) (_ : α ≠ 0) (X : ℝ), (α.norm.natAbs : ℝ) ≤ X →
      |(((fundDomainFinset X).filter (fun z => α ∣ z)).card : ℝ) -
        gamma0 * X / (α.norm.natAbs : ℝ)| ≤
        C * (X / (α.norm.natAbs : ℝ)) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C, hCpos, hC⟩ := weber_ideal_count
  refine ⟨C, hCpos, ?_⟩
  intro α hα X hX
  have hN_pos : (0 : ℝ) < (α.norm.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (mt (CubicInt.norm_eq_zero_iff α).mp hα)
  rw [card_ideal_dvd_eq_idealCount hα X]
  have h1 : 1 ≤ X / (α.norm.natAbs : ℝ) := (one_le_div hN_pos).mpr hX
  have h := hC (X / (α.norm.natAbs : ℝ)) h1
  rwa [← mul_div_assoc] at h

end

end HeathBrown2001
