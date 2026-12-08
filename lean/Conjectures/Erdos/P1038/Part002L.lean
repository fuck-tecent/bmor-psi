import Conjectures.Erdos.P1038.Part001

/-
External proof source: Shouqiao Wang; plby/lean-proofs revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
Public snapshot: https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
section
open Metric Set MeasureTheory
open scoped ENNReal
namespace Erdos1038
noncomputable section
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
theorem lintegral_density_mul_le_setLIntegral_of_threshold
    {X : Type*} [MeasurableSpace X] {mu : Measure X}
    {A : Set X} (hA : MeasurableSet A) (hmuA : mu A ≠ ∞)
    {f : X → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hmass : (∫⁻ x, ENNReal.ofReal (f x) ∂mu) = mu A)
    {w : X → ℝ≥0∞} (hw : Measurable w) (threshold : ℝ≥0∞)
    (hwInside : ∀ x ∈ A, threshold ≤ w x)
    (hwOutside : ∀ x ∉ A, w x ≤ threshold) :
    (∫⁻ x, ENNReal.ofReal (f x) * w x ∂mu) ≤
      ∫⁻ x in A, w x ∂mu := by
  let F : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (f x)
  let G : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (1 - f x)
  have hF : Measurable F := hf.ennreal_ofReal
  have hG : Measurable G :=
    (measurable_const.sub hf).ennreal_ofReal
  have hFleOne : ∀ x, F x ≤ 1 := by
    intro x
    simpa only [F, ENNReal.ofReal_one] using!
      ENNReal.ofReal_le_ofReal (hf1 x)
  have hFG : ∀ x, F x + G x = 1 := by
    intro x
    rw [← ENNReal.ofReal_add (hf0 x) (sub_nonneg.mpr (hf1 x))]
    norm_num
  have hFAle : (∫⁻ x in A, F x ∂mu) ≤ mu A := by
    calc
      (∫⁻ x in A, F x ∂mu) ≤ ∫⁻ _x in A, (1 : ℝ≥0∞) ∂mu :=
        setLIntegral_mono' hA fun x _hx ↦ hFleOne x
      _ = mu A := by simp
  have hFAfinite : (∫⁻ x in A, F x ∂mu) ≠ ∞ :=
    ne_top_of_le_ne_top hmuA hFAle
  have hmassSplit :
      (∫⁻ x in A, F x ∂mu) + (∫⁻ x in Aᶜ, F x ∂mu) = mu A := by
    rw [lintegral_add_compl F hA]
    simpa only [F] using! hmass
  have hmissingSplit :
      (∫⁻ x in A, F x ∂mu) + (∫⁻ x in A, G x ∂mu) = mu A := by
    calc
      (∫⁻ x in A, F x ∂mu) + (∫⁻ x in A, G x ∂mu) =
          ∫⁻ x in A, F x + G x ∂mu := by
        rw [lintegral_add_left hF]
      _ = ∫⁻ _x in A, (1 : ℝ≥0∞) ∂mu := by
        apply setLIntegral_congr_fun hA
        intro x _hx
        exact hFG x
      _ = mu A := by simp
  have hmassMissing :
      (∫⁻ x in Aᶜ, F x ∂mu) = ∫⁻ x in A, G x ∂mu := by
    apply (ENNReal.add_right_inj hFAfinite).mp
    exact hmassSplit.trans hmissingSplit.symm
  rw [← lintegral_add_compl (fun x ↦ F x * w x) hA]
  calc
    (∫⁻ x in A, F x * w x ∂mu) +
          (∫⁻ x in Aᶜ, F x * w x ∂mu) ≤
        (∫⁻ x in A, F x * w x ∂mu) +
          (∫⁻ x in Aᶜ, F x * threshold ∂mu) := by
      apply add_le_add le_rfl
      apply setLIntegral_mono' hA.compl
      intro x hx
      exact mul_le_mul_right (hwOutside x hx) (F x)
    _ = (∫⁻ x in A, F x * w x ∂mu) +
          (∫⁻ x in A, G x * threshold ∂mu) := by
      rw [lintegral_mul_const threshold hF,
        lintegral_mul_const threshold hG, hmassMissing]
    _ ≤ (∫⁻ x in A, F x * w x ∂mu) +
          (∫⁻ x in A, G x * w x ∂mu) := by
      apply add_le_add le_rfl
      apply setLIntegral_mono' hA
      intro x hx
      exact mul_le_mul_right (hwInside x hx) (G x)
    _ = ∫⁻ x in A, F x * w x + G x * w x ∂mu := by
      simpa only [Pi.mul_apply] using!
        (lintegral_add_left (μ := mu.restrict A) (hF.mul hw)
          (fun x => G x * w x)).symm
    _ = ∫⁻ x in A, w x ∂mu := by
      apply setLIntegral_congr_fun hA
      intro x _hx
      change F x * w x + G x * w x = w x
      rw [← add_mul, hFG x, one_mul]
def circleDensityLogPotential
    (g : (AddCircle (2 * Real.pi)) → ℝ) (x : (AddCircle (2 * Real.pi))) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (g y) *
    ENNReal.ofReal (circleLogDeficitAt x y)
lemma measurable_circleDensityLogPotential
    {g : (AddCircle (2 * Real.pi)) → ℝ} (hg : Measurable g) :
    Measurable (circleDensityLogPotential g) := by
  unfold circleDensityLogPotential
  apply Measurable.lintegral_prod_right
  exact (hg.comp measurable_snd).ennreal_ofReal.mul
    measurable_uncurry_circleLogDeficitAt_ofReal
theorem circleDensityLogPotential_eq_lintegral_superlevels
    {g : (AddCircle (2 * Real.pi)) → ℝ} (hg : Measurable g)
    (hg0 : ∀ y, 0 ≤ g y) (x : (AddCircle (2 * Real.pi))) :
    circleDensityLogPotential g x =
      ∫⁻ s in Ioi (0 : ℝ),
        ∫⁻ y in {y | s < g y},
          ENNReal.ofReal (circleLogDeficitAt x y) := by
  let kernel : (AddCircle (2 * Real.pi)) → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal (circleLogDeficitAt x y)
  let weighted : Measure (AddCircle (2 * Real.pi)) := volume.withDensity kernel
  have hkernel : Measurable kernel :=
    (measurable_circleLogDeficitAt x).ennreal_ofReal
  have hlayer := lintegral_eq_lintegral_meas_lt weighted
    (Filter.Eventually.of_forall hg0) hg.aemeasurable
  calc
    circleDensityLogPotential g x =
        ∫⁻ y, kernel y * ENNReal.ofReal (g y) := by
      unfold circleDensityLogPotential kernel
      apply lintegral_congr
      intro y
      rw [mul_comm]
    _ = ∫⁻ y, ENNReal.ofReal (g y) ∂weighted := by
      dsimp only [weighted]
      rw [lintegral_withDensity_eq_lintegral_mul
        volume hkernel hg.ennreal_ofReal]
      rfl
    _ = ∫⁻ s in Ioi (0 : ℝ),
          weighted {y | s < g y} := hlayer
    _ = ∫⁻ s in Ioi (0 : ℝ),
          ∫⁻ y in {y | s < g y},
            ENNReal.ofReal (circleLogDeficitAt x y) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro s _hs
      have hlevel : MeasurableSet {y : (AddCircle (2 * Real.pi)) | s < g y} :=
        measurableSet_lt measurable_const hg
      dsimp only [weighted, kernel]
      rw [withDensity_apply _ hlevel]
lemma addCircle_dist_zero_coe_eq
    {d : ℝ} (hd : d ∈ Icc (0 : ℝ) Real.pi) :
    dist (0 : (AddCircle (2 * Real.pi))) (d : (AddCircle (2 * Real.pi))) = d := by
  rw [dist_comm, dist_eq_norm, sub_zero]
  have hnorm := (AddCircle.norm_coe_eq_abs_iff
    (2 * Real.pi) (by positivity)).2 (by
      rw [abs_of_nonneg hd.1, abs_of_pos Real.two_pi_pos]
      linarith [hd.2])
  rw [hnorm, abs_of_nonneg hd.1]
theorem lintegral_circleLogDeficitAt_centeredClosedBall
    {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    (x : (AddCircle (2 * Real.pi))) :
    (∫⁻ y in closedBall (0 : (AddCircle (2 * Real.pi))) r,
        ENNReal.ofReal (circleLogDeficitAt x y)) =
      circleLogArcPotential r (dist x 0) := by
  have hd : dist x 0 ∈ Icc (0 : ℝ) Real.pi :=
    ⟨dist_nonneg, addCircle_dist_le_pi 0 x⟩
  rw [lintegral_circleLogDeficitAt_closedBall,
    circleLogArcPotential_eq_layerCake]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t _ht
  change
    volume
        (closedBall x (circleLogLayerRadius t) ∩
          closedBall (0 : (AddCircle (2 * Real.pi))) r) =
      volume
        (closedBall (0 : (AddCircle (2 * Real.pi))) (circleLogLayerRadius t) ∩
          closedBall ((dist x 0 : ℝ) : (AddCircle (2 * Real.pi))) r)
  rw [volume_inter_addCircle_closedBalls
      (circleLogLayerRadius_nonneg t)
      (circleLogLayerRadius_le_pi t) hr0 hrpi,
    volume_inter_addCircle_closedBalls
      (circleLogLayerRadius_nonneg t)
      (circleLogLayerRadius_le_pi t) hr0 hrpi,
    addCircle_dist_zero_coe_eq hd]
theorem circleDensityLogPotential_eq_coe_dist
    {g : (AddCircle (2 * Real.pi)) → ℝ} (hg : Measurable g)
    (hg0 : ∀ y, 0 ≤ g y) (radius : ℝ → ℝ)
    (hradius0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ radius s)
    (hradiusPi : ∀ s ∈ Ioi (0 : ℝ), radius s ≤ Real.pi)
    (hsuperlevel : ∀ s ∈ Ioi (0 : ℝ),
      {y | s < g y} =ᵐ[volume]
        closedBall (0 : (AddCircle (2 * Real.pi))) (radius s))
    (x : (AddCircle (2 * Real.pi))) :
    circleDensityLogPotential g x =
      circleDensityLogPotential g ((dist x 0 : ℝ) : (AddCircle (2 * Real.pi))) := by
  have hd : dist x 0 ∈ Icc (0 : ℝ) Real.pi :=
    ⟨dist_nonneg, addCircle_dist_le_pi 0 x⟩
  rw [circleDensityLogPotential_eq_lintegral_superlevels hg hg0,
    circleDensityLogPotential_eq_lintegral_superlevels hg hg0]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  change
    (∫⁻ y in {y | s < g y},
        ENNReal.ofReal (circleLogDeficitAt x y)) =
      ∫⁻ y in {y | s < g y},
        ENNReal.ofReal
          (circleLogDeficitAt ((dist x 0 : ℝ) : (AddCircle (2 * Real.pi))) y)
  rw [Measure.restrict_congr_set (hsuperlevel s hs),
    lintegral_circleLogDeficitAt_centeredClosedBall
      (hradius0 s hs) (hradiusPi s hs),
    lintegral_circleLogDeficitAt_centeredClosedBall
      (hradius0 s hs) (hradiusPi s hs),
    dist_comm (((dist x 0 : ℝ) : (AddCircle (2 * Real.pi)))) 0,
    addCircle_dist_zero_coe_eq hd]
theorem circleDensityLogPotential_coe_antitoneOn
    {g : (AddCircle (2 * Real.pi)) → ℝ} (hg : Measurable g)
    (hg0 : ∀ y, 0 ≤ g y) (radius : ℝ → ℝ)
    (hradius0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ radius s)
    (hradiusPi : ∀ s ∈ Ioi (0 : ℝ), radius s ≤ Real.pi)
    (hsuperlevel : ∀ s ∈ Ioi (0 : ℝ),
      {y | s < g y} =ᵐ[volume]
        closedBall (0 : (AddCircle (2 * Real.pi))) (radius s)) :
    AntitoneOn
      (fun d : ℝ ↦ circleDensityLogPotential g (d : (AddCircle (2 * Real.pi))))
      (Icc (0 : ℝ) Real.pi) := by
  intro d hd e he hde
  change circleDensityLogPotential g (e : (AddCircle (2 * Real.pi))) ≤
    circleDensityLogPotential g (d : (AddCircle (2 * Real.pi)))
  rw [circleDensityLogPotential_eq_lintegral_superlevels hg hg0,
    circleDensityLogPotential_eq_lintegral_superlevels hg hg0]
  apply setLIntegral_mono' measurableSet_Ioi
  intro s hs
  change
    (∫⁻ y in {y | s < g y},
        ENNReal.ofReal (circleLogDeficitAt (e : (AddCircle (2 * Real.pi))) y)) ≤
      ∫⁻ y in {y | s < g y},
        ENNReal.ofReal (circleLogDeficitAt (d : (AddCircle (2 * Real.pi))) y)
  rw [Measure.restrict_congr_set (hsuperlevel s hs),
    lintegral_circleLogDeficitAt_centeredClosedBall
      (hradius0 s hs) (hradiusPi s hs),
    lintegral_circleLogDeficitAt_centeredClosedBall
      (hradius0 s hs) (hradiusPi s hs),
    dist_comm ((d : ℝ) : (AddCircle (2 * Real.pi))) 0,
    dist_comm ((e : ℝ) : (AddCircle (2 * Real.pi))) 0,
    addCircle_dist_zero_coe_eq hd,
    addCircle_dist_zero_coe_eq he]
  exact circleLogArcPotential_antitoneOn
    (hradius0 s hs) (hradiusPi s hs) hd he hde
lemma circleDensityLogDeficit_eq_lintegral_mul_potential
    (f g : (AddCircle (2 * Real.pi)) → ℝ) :
    circleDensityLogDeficit f g =
      ∫⁻ x, ENNReal.ofReal (f x) * circleDensityLogPotential g x := by
  unfold circleDensityLogDeficit densityKernelEnergy
    circleDensityLogPotential
  apply lintegral_congr
  intro x
  rw [← lintegral_const_mul'
    (ENNReal.ofReal (f x))
    (fun y ↦ ENNReal.ofReal (g y) *
      ENNReal.ofReal (circleLogDeficitAt x y))
    ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  ac_rfl
theorem circleDensityLogDeficit_comm
    {f g : (AddCircle (2 * Real.pi)) → ℝ} (hf : Measurable f) (hg : Measurable g) :
    circleDensityLogDeficit f g = circleDensityLogDeficit g f := by
  unfold circleDensityLogDeficit densityKernelEnergy
  let integrand : (AddCircle (2 * Real.pi)) × (AddCircle (2 * Real.pi)) → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (f p.1) * ENNReal.ofReal (g p.2) *
      ENNReal.ofReal (circleLogDeficitAt p.1 p.2)
  have hintegrand : Measurable integrand := by
    unfold integrand
    exact ((hf.comp measurable_fst).ennreal_ofReal.mul
      (hg.comp measurable_snd).ennreal_ofReal).mul
        measurable_uncurry_circleLogDeficitAt_ofReal
  calc
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x) * ENNReal.ofReal (g y) *
          ENNReal.ofReal (circleLogDeficitAt x y)) =
        ∫⁻ y, ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g y) *
          ENNReal.ofReal (circleLogDeficitAt x y) := by
      apply lintegral_lintegral_swap
      exact hintegrand.aemeasurable
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (g y) * ENNReal.ofReal (f x) *
          ENNReal.ofReal (circleLogDeficitAt y x) := by
      apply lintegral_congr
      intro y
      apply lintegral_congr
      intro x
      have hkernel : circleLogDeficitAt x y = circleLogDeficitAt y x := by
        unfold circleLogDeficitAt
        rw [dist_comm]
      rw [hkernel]
      ac_rfl
def centeredArcIndicator (r : ℝ) (z : (AddCircle (2 * Real.pi))) : ℝ :=
  (closedBall (0 : (AddCircle (2 * Real.pi))) r).indicator (fun _ ↦ 1) z
lemma measurable_centeredArcIndicator (r : ℝ) :
    Measurable (centeredArcIndicator r) :=
  measurable_const.indicator measurableSet_closedBall
lemma centeredArcIndicator_mem_Icc (r : ℝ) (z : (AddCircle (2 * Real.pi))) :
    centeredArcIndicator r z ∈ Icc (0 : ℝ) 1 := by
  by_cases hz : z ∈ closedBall (0 : (AddCircle (2 * Real.pi))) r
  · simp [centeredArcIndicator, hz]
  · simp [centeredArcIndicator, hz]
lemma lintegral_centeredArcIndicator (r : ℝ) :
    (∫⁻ z, ENNReal.ofReal (centeredArcIndicator r z)) =
      volume (closedBall (0 : (AddCircle (2 * Real.pi))) r) := by
  have hfun : (fun z : (AddCircle (2 * Real.pi)) ↦
      ENNReal.ofReal (centeredArcIndicator r z)) =
      (closedBall (0 : (AddCircle (2 * Real.pi))) r).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext z
    by_cases hz : z ∈ closedBall (0 : (AddCircle (2 * Real.pi))) r
    · simp [centeredArcIndicator, hz]
    · simp [centeredArcIndicator, hz]
  rw [hfun, lintegral_indicator measurableSet_closedBall]
  simp
def centeredArcIndicatorSuperlevelRadius (r s : ℝ) : ℝ :=
  if s < 1 then r else 0
lemma centeredArcIndicator_superlevel_ae_eq_closedBall
    {r s : ℝ} (hs : 0 < s) :
    {z : (AddCircle (2 * Real.pi)) | s < centeredArcIndicator r z} =ᵐ[volume]
      closedBall (0 : (AddCircle (2 * Real.pi)))
        (centeredArcIndicatorSuperlevelRadius r s) := by
  by_cases hs1 : s < 1
  · have hset : {z : (AddCircle (2 * Real.pi)) | s < centeredArcIndicator r z} =
        closedBall (0 : (AddCircle (2 * Real.pi))) r := by
      ext z
      by_cases hz : z ∈ closedBall (0 : (AddCircle (2 * Real.pi))) r
      · simp [centeredArcIndicator, hz, hs1]
      · simp [centeredArcIndicator, hz, not_lt_of_ge hs.le]
    rw [hset]
    simp [centeredArcIndicatorSuperlevelRadius, hs1]
  · have hset : {z : (AddCircle (2 * Real.pi)) | s < centeredArcIndicator r z} =
        ball (0 : (AddCircle (2 * Real.pi))) 0 := by
      ext z
      by_cases hz : z ∈ closedBall (0 : (AddCircle (2 * Real.pi))) r
      · simp [centeredArcIndicator, hz, not_lt.mpr (not_lt.mp hs1)]
      · simp [centeredArcIndicator, hz, not_lt_of_ge hs.le]
    rw [hset]
    simpa [centeredArcIndicatorSuperlevelRadius, hs1] using!
      (AddCircle.closedBall_ae_eq_ball
        (x := (0 : (AddCircle (2 * Real.pi)))) (ε := (0 : ℝ))).symm
lemma circleDensityLogDeficit_centeredArcIndicator_left
    (r : ℝ) (g : (AddCircle (2 * Real.pi)) → ℝ) :
    circleDensityLogDeficit (centeredArcIndicator r) g =
      ∫⁻ x in closedBall (0 : (AddCircle (2 * Real.pi))) r,
        circleDensityLogPotential g x := by
  rw [circleDensityLogDeficit_eq_lintegral_mul_potential]
  have hfun : (fun x : (AddCircle (2 * Real.pi)) ↦
      ENNReal.ofReal (centeredArcIndicator r x) *
        circleDensityLogPotential g x) =
      (closedBall (0 : (AddCircle (2 * Real.pi))) r).indicator
        (circleDensityLogPotential g) := by
    funext x
    by_cases hx : x ∈ closedBall (0 : (AddCircle (2 * Real.pi))) r
    · simp [centeredArcIndicator, hx]
    · simp [centeredArcIndicator, hx]
  rw [hfun, lintegral_indicator measurableSet_closedBall]
theorem circleDensityLogDeficit_centeredArcIndicators
    (r s : ℝ) :
    circleDensityLogDeficit
        (centeredArcIndicator r) (centeredArcIndicator s) =
      circleLogTwoArcEnergy r s 0 := by
  rw [circleDensityLogDeficit_centeredArcIndicator_left]
  unfold circleDensityLogPotential circleLogTwoArcEnergy
  apply setLIntegral_congr_fun measurableSet_closedBall
  intro x _hx
  have hfun : (fun y : (AddCircle (2 * Real.pi)) ↦
      ENNReal.ofReal (centeredArcIndicator s y) *
        ENNReal.ofReal (circleLogDeficitAt x y)) =
      (closedBall (0 : (AddCircle (2 * Real.pi))) s).indicator
        (fun y ↦ ENNReal.ofReal (circleLogDeficitAt x y)) := by
    funext y
    by_cases hy : y ∈ closedBall (0 : (AddCircle (2 * Real.pi))) s
    · simp [centeredArcIndicator, hy]
    · simp [centeredArcIndicator, hy]
  change
    (∫⁻ y, ENNReal.ofReal (centeredArcIndicator s y) *
        ENNReal.ofReal (circleLogDeficitAt x y)) =
      ∫⁻ y in closedBall (0 : (AddCircle (2 * Real.pi))) s,
        ENNReal.ofReal (circleLogDeficitAt x y)
  rw [hfun, lintegral_indicator measurableSet_closedBall]
theorem circleDensityLogDeficit_le_centeredArcIndicator_left
    {f g : (AddCircle (2 * Real.pi)) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ y, 0 ≤ g y) {Q : ℝ}
    (hQ : Q ∈ Icc (0 : ℝ) Real.pi)
    (hmass : (∫⁻ x, ENNReal.ofReal (f x)) =
      volume (closedBall (0 : (AddCircle (2 * Real.pi))) Q))
    (radius : ℝ → ℝ)
    (hradius0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ radius s)
    (hradiusPi : ∀ s ∈ Ioi (0 : ℝ), radius s ≤ Real.pi)
    (hsuperlevel : ∀ s ∈ Ioi (0 : ℝ),
      {y | s < g y} =ᵐ[volume]
        closedBall (0 : (AddCircle (2 * Real.pi))) (radius s)) :
    circleDensityLogDeficit f g ≤
      circleDensityLogDeficit (centeredArcIndicator Q) g := by
  rw [circleDensityLogDeficit_eq_lintegral_mul_potential,
    circleDensityLogDeficit_centeredArcIndicator_left]
  apply lintegral_density_mul_le_setLIntegral_of_threshold
    measurableSet_closedBall (measure_ne_top volume _)
    hf hf0 hf1 hmass
    (measurable_circleDensityLogPotential hg)
    (circleDensityLogPotential g (Q : (AddCircle (2 * Real.pi))))
  · intro x hx
    have hdist : dist x 0 ∈ Icc (0 : ℝ) Real.pi :=
      ⟨dist_nonneg, addCircle_dist_le_pi 0 x⟩
    have hdistQ : dist x 0 ≤ Q := by
      simpa only [mem_closedBall, dist_comm] using! hx
    rw [circleDensityLogPotential_eq_coe_dist hg hg0 radius
      hradius0 hradiusPi hsuperlevel x]
    exact circleDensityLogPotential_coe_antitoneOn hg hg0 radius
      hradius0 hradiusPi hsuperlevel hdist hQ hdistQ
  · intro x hx
    have hdist : dist x 0 ∈ Icc (0 : ℝ) Real.pi :=
      ⟨dist_nonneg, addCircle_dist_le_pi 0 x⟩
    have hQdist : Q ≤ dist x 0 := by
      have hnot : ¬dist x 0 ≤ Q := by
        simpa only [mem_closedBall, dist_comm] using! hx
      exact (not_le.mp hnot).le
    rw [circleDensityLogPotential_eq_coe_dist hg hg0 radius
      hradius0 hradiusPi hsuperlevel x]
    exact circleDensityLogPotential_coe_antitoneOn hg hg0 radius
      hradius0 hradiusPi hsuperlevel hQ hdist hQdist
theorem circleDensityLogDeficit_le_twoArcEnergy_of_centeredSuperlevels
    {f g : (AddCircle (2 * Real.pi)) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1)
    {Q R : ℝ} (hQ : Q ∈ Icc (0 : ℝ) Real.pi)
    (hR : R ∈ Icc (0 : ℝ) Real.pi)
    (hmassF : (∫⁻ x, ENNReal.ofReal (f x)) =
      volume (closedBall (0 : (AddCircle (2 * Real.pi))) Q))
    (hmassG : (∫⁻ y, ENNReal.ofReal (g y)) =
      volume (closedBall (0 : (AddCircle (2 * Real.pi))) R))
    (radiusG : ℝ → ℝ)
    (hradiusG0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ radiusG s)
    (hradiusGPi : ∀ s ∈ Ioi (0 : ℝ), radiusG s ≤ Real.pi)
    (hsuperlevelG : ∀ s ∈ Ioi (0 : ℝ),
      {y | s < g y} =ᵐ[volume]
        closedBall (0 : (AddCircle (2 * Real.pi))) (radiusG s)) :
    circleDensityLogDeficit f g ≤ circleLogTwoArcEnergy Q R 0 := by
  let radiusQ : ℝ → ℝ :=
    centeredArcIndicatorSuperlevelRadius Q
  have hradiusQ0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ radiusQ s := by
    intro s _hs
    dsimp only [radiusQ, centeredArcIndicatorSuperlevelRadius]
    split_ifs
    · exact hQ.1
    · exact le_rfl
  have hradiusQPi : ∀ s ∈ Ioi (0 : ℝ), radiusQ s ≤ Real.pi := by
    intro s _hs
    dsimp only [radiusQ, centeredArcIndicatorSuperlevelRadius]
    split_ifs
    · exact hQ.2
    · exact Real.pi_pos.le
  have hsuperlevelQ : ∀ s ∈ Ioi (0 : ℝ),
      {y | s < centeredArcIndicator Q y} =ᵐ[volume]
        closedBall (0 : (AddCircle (2 * Real.pi))) (radiusQ s) := by
    intro s hs
    exact centeredArcIndicator_superlevel_ae_eq_closedBall hs
  calc
    circleDensityLogDeficit f g ≤
        circleDensityLogDeficit (centeredArcIndicator Q) g :=
      circleDensityLogDeficit_le_centeredArcIndicator_left
        hf hg hf0 hf1 hg0 hQ hmassF radiusG
        hradiusG0 hradiusGPi hsuperlevelG
    _ = circleDensityLogDeficit g (centeredArcIndicator Q) :=
      circleDensityLogDeficit_comm
        (measurable_centeredArcIndicator Q) hg
    _ ≤ circleDensityLogDeficit
        (centeredArcIndicator R) (centeredArcIndicator Q) :=
      circleDensityLogDeficit_le_centeredArcIndicator_left
        hg (measurable_centeredArcIndicator Q)
        hg0 hg1 (fun y ↦ (centeredArcIndicator_mem_Icc Q y).1)
        hR hmassG radiusQ hradiusQ0 hradiusQPi hsuperlevelQ
    _ = circleDensityLogDeficit
        (centeredArcIndicator Q) (centeredArcIndicator R) :=
      circleDensityLogDeficit_comm
        (measurable_centeredArcIndicator R)
        (measurable_centeredArcIndicator Q)
    _ = circleLogTwoArcEnergy Q R 0 :=
      circleDensityLogDeficit_centeredArcIndicators Q R
theorem integrable_circleLogDeficit :
    Integrable circleLogDeficit (volume : Measure (AddCircle (2 * Real.pi))) := by
  let F : ℝ → ℝ := fun q ↦
    -Real.log (Real.sin (|q| / 2))
  have hbase : IntervalIntegrable
      (fun q : ℝ ↦ Real.log (Real.sin (q / 2))) volume 0 Real.pi := by
    have h := (intervalIntegrable_log_sin
      (a := (0 : ℝ)) (b := Real.pi / 2)).comp_mul_left
        (c := (1 / 2 : ℝ))
    convert h using 1
    · funext q
      dsimp only [Function.comp_apply]
      congr 2
      ring
    · norm_num
    · ring
  have hpos : IntervalIntegrable F volume 0 Real.pi := by
    apply hbase.neg.congr
    intro q hq
    rw [uIoc_of_le Real.pi_pos.le] at hq
    dsimp only [F]
    simp only [Pi.neg_apply]
    rw [abs_of_nonneg hq.1.le]
  have hnegComp : IntervalIntegrable (fun q ↦ F (-q))
      volume (-Real.pi) 0 := by
    have h := (hpos.comp_sub_left 0).symm
    simpa only [zero_sub, neg_zero] using! h
  have hneg : IntervalIntegrable F volume (-Real.pi) 0 := by
    apply hnegComp.congr
    intro q _hq
    dsimp only [F]
    rw [abs_neg]
  have hwhole : IntervalIntegrable F volume (-Real.pi) Real.pi :=
    hneg.trans hpos
  have hFOn : Integrable F
      ((volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)).mp hwhole
  have hpreimage : Integrable
      (fun q : ℝ ↦ circleLogDeficit (q : (AddCircle (2 * Real.pi))))
      ((volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)) := by
    apply hFOn.congr
    filter_upwards
      [ae_restrict_mem (measurableSet_Ioc :
        MeasurableSet (Ioc (-Real.pi) Real.pi))] with q hq
    have hnorm : ‖(q : (AddCircle (2 * Real.pi)))‖ = |q| := by
      apply (AddCircle.norm_coe_eq_abs_iff
        (2 * Real.pi) (by positivity)).2
      rw [abs_of_pos Real.two_pi_pos]
      apply abs_le.2
      constructor <;> nlinarith [hq.1, hq.2]
    unfold circleLogDeficit circleLogDeficitAt
    dsimp only [F]
    rw [dist_eq_norm, sub_zero, hnorm]
  have hsource : Integrable
      (circleLogDeficit ∘ ((↑) : ℝ → (AddCircle (2 * Real.pi))))
      ((volume : Measure ℝ).restrict
        (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))) := by
    have hinterval : Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) =
        Ioc (-Real.pi) Real.pi := by
      congr 1
      ring
    rw [hinterval]
    simpa only [Function.comp_apply] using! hpreimage
  exact ((AddCircle.measurePreserving_mk
    (2 * Real.pi) (-Real.pi)).integrable_comp
      measurable_circleLogDeficit.aestronglyMeasurable).mp hsource
lemma lintegral_circleLogDeficitAt_univ (x : (AddCircle (2 * Real.pi))) :
    (∫⁻ y, ENNReal.ofReal (circleLogDeficitAt x y)) =
      ∫⁻ y, ENNReal.ofReal (circleLogDeficit y) := by
  have hpreserving := measurePreserving_sub_right
    (volume : Measure (AddCircle (2 * Real.pi))) x
  have hcomp := hpreserving.lintegral_comp
    measurable_circleLogDeficit.ennreal_ofReal
  simpa only [circleLogDeficit, circleLogDeficitAt, Function.comp_apply,
    dist_eq_norm, sub_zero] using! hcomp
theorem circleLogTwoArcEnergy_ne_top (r s d : ℝ) :
    circleLogTwoArcEnergy r s d ≠ ∞ := by
  let total : ℝ≥0∞ :=
    ∫⁻ y : (AddCircle (2 * Real.pi)), ENNReal.ofReal (circleLogDeficit y)
  have htotal : total ≠ ∞ := by
    exact (lintegral_ofReal_ne_top_iff_integrable
      measurable_circleLogDeficit.aestronglyMeasurable
      (Filter.Eventually.of_forall circleLogDeficit_nonneg)).2
        integrable_circleLogDeficit
  have hvolume : volume (closedBall (0 : (AddCircle (2 * Real.pi))) r) ≠ ∞ :=
    measure_ne_top volume _
  have hbound : circleLogTwoArcEnergy r s d ≤
      volume (closedBall (0 : (AddCircle (2 * Real.pi))) r) * total := by
    unfold circleLogTwoArcEnergy
    calc
      (∫⁻ x in closedBall (0 : (AddCircle (2 * Real.pi))) r,
          ∫⁻ y in closedBall (d : (AddCircle (2 * Real.pi))) s,
            ENNReal.ofReal (circleLogDeficitAt x y)) ≤
          ∫⁻ _x in closedBall (0 : (AddCircle (2 * Real.pi))) r, total := by
        apply setLIntegral_mono' measurableSet_closedBall
        intro x _hx
        calc
          (∫⁻ y in closedBall (d : (AddCircle (2 * Real.pi))) s,
              ENNReal.ofReal (circleLogDeficitAt x y)) ≤
              ∫⁻ y, ENNReal.ofReal (circleLogDeficitAt x y) :=
            setLIntegral_le_lintegral _ _
          _ = total := lintegral_circleLogDeficitAt_univ x
      _ = volume (closedBall (0 : (AddCircle (2 * Real.pi))) r) * total := by
        simp [mul_comm]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hvolume htotal) hbound
end
end Erdos1038
end
section
open Metric Set MeasureTheory
open scoped ENNReal
namespace Erdos1038
noncomputable section
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
def circleIntervalRadialDensity
    (density : ℝ → ℝ) (left right : ℝ) (z : (AddCircle (2 * Real.pi))) : ℝ :=
  (Icc left right).indicator density (dist z 0)
def circleIntervalCenteredCompressionDensity
    (density : ℝ → ℝ) (left right : ℝ) (z : (AddCircle (2 * Real.pi))) : ℝ :=
  circleIntervalRadialDensity (fun u ↦ density (right - u))
    0 (right - left) z
lemma measurable_circleIntervalRadialDensity
    {density : ℝ → ℝ} (hdensity : Measurable density)
    (left right : ℝ) :
    Measurable (circleIntervalRadialDensity density left right) := by
  exact (hdensity.indicator measurableSet_Icc).comp
    (measurable_dist.comp (measurable_id.prodMk measurable_const))
lemma measurable_circleIntervalCenteredCompressionDensity
    {density : ℝ → ℝ} (hdensity : Measurable density)
    (left right : ℝ) :
    Measurable
      (circleIntervalCenteredCompressionDensity density left right) := by
  apply measurable_circleIntervalRadialDensity
  exact hdensity.comp (measurable_const.sub measurable_id)
lemma circleIntervalRadialDensity_nonneg
    {density : ℝ → ℝ} {left right : ℝ}
    (hdensity : ∀ theta ∈ Icc left right, 0 ≤ density theta) :
    ∀ z, 0 ≤ circleIntervalRadialDensity density left right z := by
  intro z
  by_cases hz : dist z 0 ∈ Icc left right
  · rw [circleIntervalRadialDensity, indicator_of_mem hz]
    exact hdensity _ hz
  · rw [circleIntervalRadialDensity, indicator_of_notMem hz]
lemma circleIntervalRadialDensity_le_one
    {density : ℝ → ℝ} {left right : ℝ}
    (hdensity : ∀ theta ∈ Icc left right, density theta ≤ 1) :
    ∀ z, circleIntervalRadialDensity density left right z ≤ 1 := by
  intro z
  by_cases hz : dist z 0 ∈ Icc left right
  · rw [circleIntervalRadialDensity, indicator_of_mem hz]
    exact hdensity _ hz
  · rw [circleIntervalRadialDensity, indicator_of_notMem hz]
    norm_num
lemma circleIntervalCenteredCompressionDensity_mem_Icc
    {density : ℝ → ℝ} {left right : ℝ}
    (hdensity : ∀ theta ∈ Icc left right, density theta ∈ Icc 0 1) :
    ∀ z, circleIntervalCenteredCompressionDensity
      density left right z ∈ Icc 0 1 := by
  intro z
  constructor
  · apply circleIntervalRadialDensity_nonneg
    intro u hu
    exact (hdensity (right - u) (by constructor <;> linarith [hu.1, hu.2])).1
  · apply circleIntervalRadialDensity_le_one
    intro u hu
    exact (hdensity (right - u) (by constructor <;> linarith [hu.1, hu.2])).2
lemma circleIntervalRadialDensity_superlevel_iff
    {density : ℝ → ℝ} {left right t : ℝ} (ht : 0 < t)
    (z : (AddCircle (2 * Real.pi))) :
    t < circleIntervalRadialDensity density left right z ↔
      dist z 0 ∈ Icc left right ∧ t < density (dist z 0) := by
  by_cases hz : dist z 0 ∈ Icc left right
  · rw [circleIntervalRadialDensity, indicator_of_mem hz]
    exact and_iff_right hz |>.symm
  · rw [circleIntervalRadialDensity, indicator_of_notMem hz]
    simp only [not_lt_of_ge ht.le, hz, false_and]
def intervalSuperlevelLower
    (density : ℝ → ℝ) (left right t : ℝ) : ℝ :=
  sInf ({theta | theta ∈ Icc left right ∧ t < density theta} ∪ {right})
lemma intervalSuperlevelLower_mem_Icc
    (density : ℝ → ℝ) {left right t : ℝ} (hle : left ≤ right) :
    intervalSuperlevelLower density left right t ∈ Icc left right := by
  let S : Set ℝ :=
    {theta | theta ∈ Icc left right ∧ t < density theta} ∪ {right}
  have hright : right ∈ S := by
    exact Or.inr (mem_singleton right)
  have hnonempty : S.Nonempty := ⟨right, hright⟩
  have hlower : ∀ theta ∈ S, left ≤ theta := by
    intro theta htheta
    rcases htheta with htheta | htheta
    · exact htheta.1.1
    · rw [mem_singleton_iff] at htheta
      subst theta
      exact hle
  have hbdd : BddBelow S := ⟨left, hlower⟩
  change sInf S ∈ Icc left right
  exact ⟨le_csInf hnonempty hlower, csInf_le hbdd hright⟩
lemma intervalSuperlevel_iff_Icc_of_ne_lower
    {density : ℝ → ℝ} {left right t theta : ℝ}
    (hle : left ≤ right)
    (hmono : MonotoneOn density (Icc left right))
    (htheta : theta ≠ intervalSuperlevelLower density left right t) :
    (theta ∈ Icc left right ∧ t < density theta) ↔
      theta ∈ Icc (intervalSuperlevelLower density left right t) right := by
  let S : Set ℝ := {x | x ∈ Icc left right ∧ t < density x}
  let T : Set ℝ := S ∪ {right}
  have hright : right ∈ T := Or.inr (mem_singleton right)
  have hnonempty : T.Nonempty := ⟨right, hright⟩
  have hlowerBound : ∀ x ∈ T, left ≤ x := by
    intro x hx
    rcases hx with hx | hx
    · exact hx.1.1
    · rw [mem_singleton_iff] at hx
      subst x
      exact hle
  have hbdd : BddBelow T := ⟨left, hlowerBound⟩
  have hcut : intervalSuperlevelLower density left right t ∈ Icc left right :=
    intervalSuperlevelLower_mem_Icc density hle
  change (theta ∈ S) ↔ theta ∈ Icc (sInf T) right
  constructor
  · intro hthetaS
    exact ⟨csInf_le hbdd (Or.inl hthetaS), hthetaS.1.2⟩
  · intro hthetaIcc
    have hcutTheta : sInf T < theta := lt_of_le_of_ne
      hthetaIcc.1 (by
        simpa only [intervalSuperlevelLower, T, S] using! htheta.symm)
    obtain ⟨x, hxT, hxTheta⟩ := exists_lt_of_csInf_lt hnonempty hcutTheta
    rcases hxT with hxS | hxRight
    · have hthetaOriginal : theta ∈ Icc left right :=
        ⟨hcut.1.trans hthetaIcc.1, hthetaIcc.2⟩
      exact ⟨hthetaOriginal,
        hxS.2.trans_le (hmono hxS.1 hthetaOriginal hxTheta.le)⟩
    · rw [mem_singleton_iff] at hxRight
      subst x
      exact (not_lt_of_ge hthetaIcc.2 hxTheta).elim
lemma circleIntervalRadialDensity_superlevel_ae_eq_radial
    {density : ℝ → ℝ} {left right t : ℝ}
    (ht : 0 < t) (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi)
    (hmono : MonotoneOn density (Icc left right)) :
    {z : (AddCircle (2 * Real.pi)) | t < circleIntervalRadialDensity density left right z} =ᵐ[volume]
      {z : (AddCircle (2 * Real.pi)) |
        dist z 0 ∈ Icc (intervalSuperlevelLower density left right t) right} := by
  have hcut := intervalSuperlevelLower_mem_Icc density (t := t) hle
  have hcut0 : 0 ≤ intervalSuperlevelLower density left right t :=
    hleft.trans hcut.1
  have hcutPi : intervalSuperlevelLower density left right t ≤ Real.pi :=
    hcut.2.trans hright
  have hnull := volume_radial_level_zero hcut0 hcutPi
  have hae : ∀ᵐ z ∂(volume : Measure (AddCircle (2 * Real.pi))),
      z ∉ {w : (AddCircle (2 * Real.pi)) |
        dist w 0 ∈ Icc
          (intervalSuperlevelLower density left right t)
          (intervalSuperlevelLower density left right t)} := by
    rw [ae_iff]
    simpa only [Classical.not_not] using! hnull
  filter_upwards [hae] with z hz
  try apply propext
  change t < circleIntervalRadialDensity density left right z ↔
    dist z 0 ∈ Icc (intervalSuperlevelLower density left right t) right
  rw [circleIntervalRadialDensity_superlevel_iff ht]
  apply intervalSuperlevel_iff_Icc_of_ne_lower hle hmono
  intro heq
  apply hz
  simp only [mem_Icc]
  exact ⟨heq.ge, heq.le⟩
lemma circleIntervalCenteredCompressionDensity_superlevel_ae_eq_closedBall
    {density : ℝ → ℝ} {left right t : ℝ}
    (ht : 0 < t) (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi)
    (hmono : MonotoneOn density (Icc left right)) :
    {z : (AddCircle (2 * Real.pi)) |
        t < circleIntervalCenteredCompressionDensity density left right z} =ᵐ[volume]
      closedBall (0 : (AddCircle (2 * Real.pi)))
        (right - intervalSuperlevelLower density left right t) := by
  let cut : ℝ := intervalSuperlevelLower density left right t
  have hcut : cut ∈ Icc left right := by
    exact intervalSuperlevelLower_mem_Icc density (t := t) hle
  have hradius0 : 0 ≤ right - cut := by linarith [hcut.2]
  have hradiusPi : right - cut ≤ Real.pi := by
    linarith [hleft.trans hcut.1]
  have hnull := volume_radial_level_zero hradius0 hradiusPi
  have hae : ∀ᵐ z ∂(volume : Measure (AddCircle (2 * Real.pi))),
      z ∉ {w : (AddCircle (2 * Real.pi)) |
        dist w 0 ∈ Icc (right - cut) (right - cut)} := by
    rw [ae_iff]
    simpa only [Classical.not_not] using! hnull
  filter_upwards [hae] with z hz
  try apply propext
  have hdistNe : dist z 0 ≠ right - cut := by
    intro heq
    apply hz
    simp only [mem_Icc]
    exact ⟨heq.ge, heq.le⟩
  have hthetaNe : right - dist z 0 ≠ cut := by
    intro heq
    apply hdistNe
    linarith
  change
    (t < circleIntervalRadialDensity
        (fun u ↦ density (right - u)) 0 (right - left) z) ↔ _
  rw [circleIntervalRadialDensity_superlevel_iff ht]
  have hsupport :
      (dist z 0 ∈ Icc 0 (right - left) ∧
          t < density (right - dist z 0)) ↔
        ((right - dist z 0) ∈ Icc left right ∧
          t < density (right - dist z 0)) := by
    constructor
    · rintro ⟨hu, hdensity⟩
      exact ⟨⟨by linarith [hu.2], by linarith [hu.1]⟩, hdensity⟩
    · rintro ⟨htheta, hdensity⟩
      exact ⟨⟨dist_nonneg, by linarith [htheta.1]⟩, hdensity⟩
  rw [hsupport,
    intervalSuperlevel_iff_Icc_of_ne_lower hle hmono hthetaNe]
  change
    (intervalSuperlevelLower density left right t ≤ right - dist z 0 ∧
        right - dist z 0 ≤ right) ↔
      dist z 0 ≤ right - intervalSuperlevelLower density left right t
  constructor
  · intro h
    linarith [h.1]
  · intro h
    exact ⟨by linarith,
      by linarith [show 0 ≤ dist z 0 from dist_nonneg]⟩
theorem circleDensityLogDeficit_centeredCompressions_eq_twoArcLayerCake
    {f g : ℝ → ℝ} {left right : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ theta ∈ Icc left right, 0 ≤ f theta)
    (hg0 : ∀ theta ∈ Icc left right, 0 ≤ g theta)
    (hmonoF : MonotoneOn f (Icc left right))
    (hmonoG : MonotoneOn g (Icc left right))
    (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) :
    circleDensityLogDeficit
        (circleIntervalCenteredCompressionDensity f left right)
        (circleIntervalCenteredCompressionDensity g left right) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        circleLogTwoArcEnergy
          (right - intervalSuperlevelLower f left right t)
          (right - intervalSuperlevelLower g left right s) 0 := by
  have hfCentered : Measurable
      (circleIntervalCenteredCompressionDensity f left right) :=
    measurable_circleIntervalCenteredCompressionDensity hf left right
  have hgCentered : Measurable
      (circleIntervalCenteredCompressionDensity g left right) :=
    measurable_circleIntervalCenteredCompressionDensity hg left right
  have hfCentered0 : ∀ z,
      0 ≤ circleIntervalCenteredCompressionDensity f left right z := by
    intro z
    change 0 ≤ circleIntervalRadialDensity
      (fun u ↦ f (right - u)) 0 (right - left) z
    apply circleIntervalRadialDensity_nonneg
    intro u hu
    exact hf0 (right - u) (by constructor <;> linarith [hu.1, hu.2])
  have hgCentered0 : ∀ z,
      0 ≤ circleIntervalCenteredCompressionDensity g left right z := by
    intro z
    change 0 ≤ circleIntervalRadialDensity
      (fun u ↦ g (right - u)) 0 (right - left) z
    apply circleIntervalRadialDensity_nonneg
    intro u hu
    exact hg0 (right - u) (by constructor <;> linarith [hu.1, hu.2])
  rw [circleDensityLogDeficit_eq_lintegral_superlevels
    hfCentered hgCentered hfCentered0 hgCentered0]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hF :=
    circleIntervalCenteredCompressionDensity_superlevel_ae_eq_closedBall
      ht hleft hle hright hmonoF
  have hG :=
    circleIntervalCenteredCompressionDensity_superlevel_ae_eq_closedBall
      hs hleft hle hright hmonoG
  change circleSetLogDeficit
      {z | t < circleIntervalCenteredCompressionDensity f left right z}
      {z | s < circleIntervalCenteredCompressionDensity g left right z} = _
  rw [circleSetLogDeficit_congr hF hG]
  simpa using! circleSetLogDeficit_closedBalls_zero
    (right - intervalSuperlevelLower f left right t)
    (right - intervalSuperlevelLower g left right s) 0
lemma volume_intervalSuperlevel_eq_cut_length
    {density : ℝ → ℝ} {left right t : ℝ}
    (hle : left ≤ right)
    (hmono : MonotoneOn density (Icc left right)) :
    volume {theta : ℝ |
        theta ∈ Icc left right ∧ t < density theta} =
      ENNReal.ofReal
        (right - intervalSuperlevelLower density left right t) := by
  let cut : ℝ := intervalSuperlevelLower density left right t
  have hae : ∀ᵐ theta ∂(volume : Measure ℝ), theta ≠ cut :=
    Measure.ae_ne (volume : Measure ℝ) cut
  have hsets :
      {theta : ℝ | theta ∈ Icc left right ∧ t < density theta} =ᵐ[volume]
        Icc cut right := by
    filter_upwards [hae] with theta htheta
    try apply propext
    exact intervalSuperlevel_iff_Icc_of_ne_lower hle hmono htheta
  rw [measure_congr hsets, Real.volume_Icc]
lemma volume_circleIntervalCenteredCompressionDensity_superlevel
    {density : ℝ → ℝ} {left right t : ℝ}
    (ht : 0 < t) (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi)
    (hmono : MonotoneOn density (Icc left right)) :
    volume {z : (AddCircle (2 * Real.pi)) |
        t < circleIntervalCenteredCompressionDensity density left right z} =
      ENNReal.ofReal
        (2 * (right - intervalSuperlevelLower density left right t)) := by
  let radius : ℝ := right - intervalSuperlevelLower density left right t
  have hcut := intervalSuperlevelLower_mem_Icc density (t := t) hle
  have hradius0 : 0 ≤ radius := by
    dsimp only [radius]
    linarith [hcut.2]
  have hradiusPi : radius ≤ Real.pi := by
    dsimp only [radius]
    linarith [hleft.trans hcut.1]
  have hsets :=
    circleIntervalCenteredCompressionDensity_superlevel_ae_eq_closedBall
      ht hleft hle hright hmono
  rw [measure_congr hsets, AddCircle.volume_closedBall]
  have hmin : min (2 * Real.pi) (2 * radius) = 2 * radius := by
    exact min_eq_right (by linarith [hradiusPi])
  simp only [radius, hmin]
theorem lintegral_circleIntervalCenteredCompressionDensity
    {density : ℝ → ℝ} {left right : ℝ}
    (hdensity : Measurable density)
    (hdensity0 : ∀ theta ∈ Icc left right, 0 ≤ density theta)
    (hmono : MonotoneOn density (Icc left right))
    (hinterval : IntervalIntegrable density volume left right)
    (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) :
    (∫⁻ z : (AddCircle (2 * Real.pi)),
        ENNReal.ofReal
          (circleIntervalCenteredCompressionDensity density left right z)) =
      ENNReal.ofReal (2 * ∫ theta : ℝ in left..right, density theta) := by
  let centered : (AddCircle (2 * Real.pi)) → ℝ :=
    circleIntervalCenteredCompressionDensity density left right
  let cutRadius : ℝ → ℝ := fun t ↦
    right - intervalSuperlevelLower density left right t
  have hcenteredMeas : Measurable centered :=
    measurable_circleIntervalCenteredCompressionDensity hdensity left right
  have hcentered0 : ∀ z, 0 ≤ centered z := by
    intro z
    change 0 ≤ circleIntervalRadialDensity
      (fun u ↦ density (right - u)) 0 (right - left) z
    apply circleIntervalRadialDensity_nonneg
    intro u hu
    exact hdensity0 (right - u)
      (by constructor <;> linarith [hu.1, hu.2])
  have hcenterLayer :
      (∫⁻ z : (AddCircle (2 * Real.pi)), ENNReal.ofReal (centered z)) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (2 * cutRadius t) := by
    rw [lintegral_eq_lintegral_meas_lt volume
      (Filter.Eventually.of_forall hcentered0)
      hcenteredMeas.aemeasurable]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact volume_circleIntervalCenteredCompressionDensity_superlevel
      ht hleft hle hright hmono
  let intervalMeasure : Measure ℝ :=
    (volume : Measure ℝ).restrict (Icc left right)
  have hdensity0Ae : ∀ᵐ theta ∂intervalMeasure, 0 ≤ density theta := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with theta htheta
    exact hdensity0 theta htheta
  have hintervalLayer :
      (∫⁻ theta in Icc left right, ENNReal.ofReal (density theta)) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (cutRadius t) := by
    have hlayer := lintegral_eq_lintegral_meas_lt intervalMeasure
      hdensity0Ae hdensity.aemeasurable
    rw [hlayer]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t _ht
    change intervalMeasure {theta : ℝ | t < density theta} = _
    rw [Measure.restrict_apply
      (measurableSet_lt measurable_const hdensity)]
    have hset : {theta : ℝ | t < density theta} ∩ Icc left right =
        {theta : ℝ | theta ∈ Icc left right ∧ t < density theta} := by
      ext theta
      simp only [mem_inter_iff, mem_ofPred_eq]
      tauto
    rw [hset, volume_intervalSuperlevel_eq_cut_length hle hmono]
  have hIntegrableOn : Integrable density
      ((volume : Measure ℝ).restrict (Icc left right)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp hinterval
  have hintervalIntegral :
      (∫⁻ theta in Icc left right, ENNReal.ofReal (density theta)) =
        ENNReal.ofReal (∫ theta : ℝ in left..right, density theta) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      hIntegrableOn hdensity0Ae]
    congr 1
    rw [intervalIntegral.integral_of_le hle,
      setIntegral_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))]
  calc
    (∫⁻ z : (AddCircle (2 * Real.pi)), ENNReal.ofReal
        (circleIntervalCenteredCompressionDensity density left right z)) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (2 * cutRadius t) :=
      hcenterLayer
    _ = ∫⁻ t in Ioi (0 : ℝ),
          (2 : ℝ≥0∞) * ENNReal.ofReal (cutRadius t) := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro t _ht
      change ENNReal.ofReal (2 * cutRadius t) =
        (2 : ℝ≥0∞) * ENNReal.ofReal (cutRadius t)
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    _ = (2 : ℝ≥0∞) *
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (cutRadius t)) := by
      rw [lintegral_const_mul'
        (2 : ℝ≥0∞) (fun t ↦ ENNReal.ofReal (cutRadius t)) (by norm_num)]
    _ = (2 : ℝ≥0∞) *
        (∫⁻ theta in Icc left right,
          ENNReal.ofReal (density theta)) := by rw [hintervalLayer]
    _ = ENNReal.ofReal (2 * ∫ theta : ℝ in left..right, density theta) := by
      rw [hintervalIntegral,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
lemma measurable_platformNormalizedReferenceDensity (k a : ℝ) :
    Measurable (platformNormalizedReferenceDensity k a) := by
  unfold platformNormalizedReferenceDensity platformAngularDensity
    platformDensityCoefficient platformAngularDistance
  fun_prop
lemma measurable_platformNormalizedAdjointDensity
    (a xMinus xPlus sigmaMinus sigmaPlus : ℝ) :
    Measurable (platformNormalizedAdjointDensity
      a xMinus xPlus sigmaMinus sigmaPlus) := by
  unfold platformNormalizedAdjointDensity platformAngularAdjointDensity
    adjointNumerator platformAngularDistance
  fun_prop
def platformReferenceCircleDensity
    (k a left right : ℝ) : (AddCircle (2 * Real.pi)) → ℝ :=
  circleIntervalRadialDensity
    (platformNormalizedReferenceDensity k a) left right
def platformAdjointCircleDensity
    (a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ) :
    (AddCircle (2 * Real.pi)) → ℝ :=
  circleIntervalRadialDensity
    (platformNormalizedAdjointDensity
      a xMinus xPlus sigmaMinus sigmaPlus) left right
def platformReferenceCenteredCircleDensity
    (k a left right : ℝ) : (AddCircle (2 * Real.pi)) → ℝ :=
  circleIntervalCenteredCompressionDensity
    (platformNormalizedReferenceDensity k a) left right
def platformAdjointCenteredCircleDensity
    (a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ) :
    (AddCircle (2 * Real.pi)) → ℝ :=
  circleIntervalCenteredCompressionDensity
    (platformNormalizedAdjointDensity
      a xMinus xPlus sigmaMinus sigmaPlus) left right
def platformReferenceSuperlevelLower
    (k a left right t : ℝ) : ℝ :=
  intervalSuperlevelLower
    (platformNormalizedReferenceDensity k a) left right t
def platformAdjointSuperlevelLower
    (a xMinus xPlus sigmaMinus sigmaPlus left right t : ℝ) : ℝ :=
  intervalSuperlevelLower
    (platformNormalizedAdjointDensity
      a xMinus xPlus sigmaMinus sigmaPlus) left right t
lemma platformReferenceSuperlevelLower_mem_Icc
    (k a : ℝ) {left right t : ℝ} (hle : left ≤ right) :
    platformReferenceSuperlevelLower k a left right t ∈ Icc left right :=
  intervalSuperlevelLower_mem_Icc _ hle
lemma platformAdjointSuperlevelLower_mem_Icc
    (a xMinus xPlus sigmaMinus sigmaPlus : ℝ)
    {left right t : ℝ} (hle : left ≤ right) :
    platformAdjointSuperlevelLower
      a xMinus xPlus sigmaMinus sigmaPlus left right t ∈
        Icc left right :=
  intervalSuperlevelLower_mem_Icc _ hle
lemma measurable_platformReferenceCircleDensity
    (k a left right : ℝ) :
    Measurable (platformReferenceCircleDensity k a left right) := by
  exact measurable_circleIntervalRadialDensity
    (measurable_platformNormalizedReferenceDensity k a) left right
lemma measurable_platformAdjointCircleDensity
    (a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ) :
    Measurable (platformAdjointCircleDensity
      a xMinus xPlus sigmaMinus sigmaPlus left right) := by
  exact measurable_circleIntervalRadialDensity
    (measurable_platformNormalizedAdjointDensity
      a xMinus xPlus sigmaMinus sigmaPlus) left right
lemma measurable_platformReferenceCenteredCircleDensity
    (k a left right : ℝ) :
    Measurable (platformReferenceCenteredCircleDensity k a left right) :=
  measurable_circleIntervalCenteredCompressionDensity
    (measurable_platformNormalizedReferenceDensity k a) left right
lemma measurable_platformAdjointCenteredCircleDensity
    (a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ) :
    Measurable (platformAdjointCenteredCircleDensity
      a xMinus xPlus sigmaMinus sigmaPlus left right) :=
  measurable_circleIntervalCenteredCompressionDensity
    (measurable_platformNormalizedAdjointDensity
      a xMinus xPlus sigmaMinus sigmaPlus) left right
theorem platformReferenceCenteredCircleDensity_mem_Icc
    {k a left right : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a ≤ 2)
    (hthreshold : platformThreshold k ≤ a)
    (hleft : 0 ≤ left) (hright : right ≤ Real.pi) :
    ∀ z, platformReferenceCenteredCircleDensity k a left right z ∈
      Icc (0 : ℝ) 1 := by
  apply circleIntervalCenteredCompressionDensity_mem_Icc
  intro theta htheta
  exact platformNormalizedReferenceDensity_mem_Icc
    hk ha ha2 hthreshold
    ⟨hleft.trans htheta.1, htheta.2.trans hright⟩
theorem platformAdjointCenteredCircleDensity_mem_Icc
    {a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) (hleft : 0 ≤ left)
    (hright : right ≤ Real.pi) :
    ∀ z, platformAdjointCenteredCircleDensity
      a xMinus xPlus sigmaMinus sigmaPlus left right z ∈ Icc (0 : ℝ) 1 := by
  apply circleIntervalCenteredCompressionDensity_mem_Icc
  intro theta htheta
  exact platformNormalizedAdjointDensity_mem_Icc
    hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
    ⟨hleft.trans htheta.1, htheta.2.trans hright⟩
lemma platformReferenceCenteredCircleDensity_superlevel_ae_eq_closedBall
    {k a left right t : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a ≤ 2)
    (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) (ht : 0 < t) :
    {z : (AddCircle (2 * Real.pi)) |
        t < platformReferenceCenteredCircleDensity k a left right z} =ᵐ[volume]
      closedBall (0 : (AddCircle (2 * Real.pi)))
        (right - platformReferenceSuperlevelLower k a left right t) := by
  have hmono : MonotoneOn (platformNormalizedReferenceDensity k a)
      (Icc left right) :=
    (platformNormalizedReferenceDensity_monoOn hk ha ha2).mono
      (Icc_subset_Icc hleft hright)
  simpa only [platformReferenceCenteredCircleDensity,
    platformReferenceSuperlevelLower] using!
      circleIntervalCenteredCompressionDensity_superlevel_ae_eq_closedBall
        ht hleft hle hright hmono
lemma platformAdjointCenteredCircleDensity_superlevel_ae_eq_closedBall
    {a xMinus xPlus sigmaMinus sigmaPlus left right t : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) (ht : 0 < t) :
    {z : (AddCircle (2 * Real.pi)) | t < platformAdjointCenteredCircleDensity
      a xMinus xPlus sigmaMinus sigmaPlus left right z} =ᵐ[volume]
      closedBall (0 : (AddCircle (2 * Real.pi)))
        (right - platformAdjointSuperlevelLower
          a xMinus xPlus sigmaMinus sigmaPlus left right t) := by
  have hmono : MonotoneOn
      (platformNormalizedAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus) (Icc left right) :=
    (platformNormalizedAdjointDensity_strictMonoOn
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2).monotoneOn.mono
        (Icc_subset_Icc hleft hright)
  simpa only [platformAdjointCenteredCircleDensity,
    platformAdjointSuperlevelLower] using!
      circleIntervalCenteredCompressionDensity_superlevel_ae_eq_closedBall
        ht hleft hle hright hmono
theorem lintegral_platformReferenceCenteredCircleDensity
    {k a left right : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a ≤ 2)
    (hthreshold : platformThreshold k ≤ a)
    (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) :
    (∫⁻ z : (AddCircle (2 * Real.pi)),
        ENNReal.ofReal
          (platformReferenceCenteredCircleDensity k a left right z)) =
      ENNReal.ofReal (2 * ∫ theta : ℝ in left..right,
        platformNormalizedReferenceDensity k a theta) := by
  have hsubset : uIcc left right ⊆ uIcc 0 Real.pi := by
    rw [uIcc_of_le hle, uIcc_of_le Real.pi_pos.le]
    exact Icc_subset_Icc hleft hright
  have hinterval : IntervalIntegrable
      (platformNormalizedReferenceDensity k a) volume left right :=
    (intervalIntegrable_platformNormalizedReferenceDensity k ha ha2).mono_set
      hsubset
  have hmono : MonotoneOn (platformNormalizedReferenceDensity k a)
      (Icc left right) :=
    (platformNormalizedReferenceDensity_monoOn hk ha ha2).mono
      (Icc_subset_Icc hleft hright)
  apply lintegral_circleIntervalCenteredCompressionDensity
    (measurable_platformNormalizedReferenceDensity k a) _ hmono hinterval
    hleft hle hright
  intro theta htheta
  exact (platformNormalizedReferenceDensity_mem_Icc
    hk ha ha2 hthreshold
    ⟨hleft.trans htheta.1, htheta.2.trans hright⟩).1
theorem lintegral_platformAdjointCenteredCircleDensity
    {a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) :
    (∫⁻ z : (AddCircle (2 * Real.pi)), ENNReal.ofReal
      (platformAdjointCenteredCircleDensity
        a xMinus xPlus sigmaMinus sigmaPlus left right z)) =
      ENNReal.ofReal (2 * ∫ theta : ℝ in left..right,
        platformNormalizedAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus theta) := by
  have hsubset : uIcc left right ⊆ uIcc 0 Real.pi := by
    rw [uIcc_of_le hle, uIcc_of_le Real.pi_pos.le]
    exact Icc_subset_Icc hleft hright
  have hinterval : IntervalIntegrable
      (platformNormalizedAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus) volume left right :=
    (intervalIntegrable_platformNormalizedAdjointDensity
      hxMinus hxPlus ha2).mono_set hsubset
  have hmono : MonotoneOn
      (platformNormalizedAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus) (Icc left right) :=
    (platformNormalizedAdjointDensity_strictMonoOn
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2).monotoneOn.mono
        (Icc_subset_Icc hleft hright)
  apply lintegral_circleIntervalCenteredCompressionDensity
    (measurable_platformNormalizedAdjointDensity
      a xMinus xPlus sigmaMinus sigmaPlus) _ hmono hinterval
    hleft hle hright
  intro theta htheta
  exact (platformNormalizedAdjointDensity_mem_Icc
    hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
    ⟨hleft.trans htheta.1, htheta.2.trans hright⟩).1
theorem platformReferenceCircleDensity_mem_Icc
    {k a left right : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a ≤ 2)
    (hthreshold : platformThreshold k ≤ a)
    (hleft : 0 ≤ left) (hright : right ≤ Real.pi) :
    ∀ z, platformReferenceCircleDensity k a left right z ∈ Icc 0 1 := by
  intro z
  constructor
  · apply circleIntervalRadialDensity_nonneg
    intro theta htheta
    exact (platformNormalizedReferenceDensity_mem_Icc
      hk ha ha2 hthreshold
      ⟨hleft.trans htheta.1, htheta.2.trans hright⟩).1
  · apply circleIntervalRadialDensity_le_one
    intro theta htheta
    exact (platformNormalizedReferenceDensity_mem_Icc
      hk ha ha2 hthreshold
      ⟨hleft.trans htheta.1, htheta.2.trans hright⟩).2
theorem platformAdjointCircleDensity_mem_Icc
    {a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) (hleft : 0 ≤ left)
    (hright : right ≤ Real.pi) :
    ∀ z, platformAdjointCircleDensity
      a xMinus xPlus sigmaMinus sigmaPlus left right z ∈ Icc 0 1 := by
  intro z
  constructor
  · apply circleIntervalRadialDensity_nonneg
    intro theta htheta
    exact (platformNormalizedAdjointDensity_mem_Icc
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
      ⟨hleft.trans htheta.1, htheta.2.trans hright⟩).1
  · apply circleIntervalRadialDensity_le_one
    intro theta htheta
    exact (platformNormalizedAdjointDensity_mem_Icc
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
      ⟨hleft.trans htheta.1, htheta.2.trans hright⟩).2
lemma platformReferenceCircleDensity_superlevel_ae_eq_terminalShell
    {k a left right t : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a ≤ 2)
    (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) (ht : 0 < t) :
    {z : (AddCircle (2 * Real.pi)) | t < platformReferenceCircleDensity k a left right z} =ᵐ[volume]
      terminalShellSet
        (platformReferenceSuperlevelLower k a left right t) right := by
  have hmono : MonotoneOn (platformNormalizedReferenceDensity k a)
      (Icc left right) :=
    (platformNormalizedReferenceDensity_monoOn hk ha ha2).mono
      (Icc_subset_Icc hleft hright)
  have hradial := circleIntervalRadialDensity_superlevel_ae_eq_radial
    ht hleft hle hright hmono
  have hcut := platformReferenceSuperlevelLower_mem_Icc
    k a (t := t) hle
  have hshell := terminalShellSet_ae_eq_radial
    (hleft.trans hcut.1) hright
  have hradial' :
      {z : (AddCircle (2 * Real.pi)) | t < platformReferenceCircleDensity k a left right z} =ᵐ[volume]
        {z : (AddCircle (2 * Real.pi)) | dist z 0 ∈ Icc
          (platformReferenceSuperlevelLower k a left right t) right} := by
    simpa only [platformReferenceCircleDensity,
      platformReferenceSuperlevelLower] using! hradial
  exact hradial'.trans hshell.symm
lemma platformAdjointCircleDensity_superlevel_ae_eq_terminalShell
    {a xMinus xPlus sigmaMinus sigmaPlus left right t : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) (ht : 0 < t) :
    {z : (AddCircle (2 * Real.pi)) | t < platformAdjointCircleDensity
      a xMinus xPlus sigmaMinus sigmaPlus left right z} =ᵐ[volume]
      terminalShellSet
        (platformAdjointSuperlevelLower
          a xMinus xPlus sigmaMinus sigmaPlus left right t) right := by
  have hmono : MonotoneOn
      (platformNormalizedAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus) (Icc left right) :=
    (platformNormalizedAdjointDensity_strictMonoOn
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2).monotoneOn.mono
        (Icc_subset_Icc hleft hright)
  have hradial := circleIntervalRadialDensity_superlevel_ae_eq_radial
    ht hleft hle hright hmono
  have hcut := platformAdjointSuperlevelLower_mem_Icc
    a xMinus xPlus sigmaMinus sigmaPlus (t := t) hle
  have hshell := terminalShellSet_ae_eq_radial
    (hleft.trans hcut.1) hright
  have hradial' :
      {z : (AddCircle (2 * Real.pi)) | t < platformAdjointCircleDensity
        a xMinus xPlus sigmaMinus sigmaPlus left right z} =ᵐ[volume]
        {z : (AddCircle (2 * Real.pi)) | dist z 0 ∈ Icc
          (platformAdjointSuperlevelLower
            a xMinus xPlus sigmaMinus sigmaPlus left right t) right} := by
    simpa only [platformAdjointCircleDensity,
      platformAdjointSuperlevelLower] using! hradial
  exact hradial'.trans hshell.symm
theorem platformCircleSuperlevelLogDeficit_eq_terminalShellCrossDeficit
    {k a xMinus xPlus sigmaMinus sigmaPlus left right t s : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) (ht : 0 < t) (hs : 0 < s) :
    circleSuperlevelLogDeficit
        (platformReferenceCircleDensity k a left right)
        (platformAdjointCircleDensity
          a xMinus xPlus sigmaMinus sigmaPlus left right) t s =
      terminalShellCrossDeficit
        (platformReferenceSuperlevelLower k a left right t) right
        (platformAdjointSuperlevelLower
          a xMinus xPlus sigmaMinus sigmaPlus left right s) := by
  have hF := platformReferenceCircleDensity_superlevel_ae_eq_terminalShell
    hk ha ha2.le hleft hle hright ht
  have hG := platformAdjointCircleDensity_superlevel_ae_eq_terminalShell
    hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hleft hle hright hs
  have hcutF := platformReferenceSuperlevelLower_mem_Icc
    k a (t := t) hle
  have hcutG := platformAdjointSuperlevelLower_mem_Icc
    a xMinus xPlus sigmaMinus sigmaPlus (t := s) hle
  exact circleSuperlevelLogDeficit_eq_terminalShellCrossDeficit
    hF hG (hleft.trans hcutF.1) (hleft.trans hcutG.1)
    hcutF.2 hcutG.2 hright
theorem platformCircleDensity_logDeficit_le_centeredTerminalShellLayerCake
    {k a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hright : right ≤ Real.pi)
    (lowerF lowerG : ℝ → ℝ)
    (hlowerF0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ lowerF t)
    (hlowerG0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ lowerG s)
    (hlowerFRight : ∀ t ∈ Ioi (0 : ℝ), lowerF t ≤ right)
    (hlowerGRight : ∀ s ∈ Ioi (0 : ℝ), lowerG s ≤ right)
    (hsuperlevel : ∀ t ∈ Ioi (0 : ℝ), ∀ s ∈ Ioi (0 : ℝ),
      circleSuperlevelLogDeficit
          (platformReferenceCircleDensity k a left right)
          (platformAdjointCircleDensity
            a xMinus xPlus sigmaMinus sigmaPlus left right) t s =
        terminalShellCrossDeficit (lowerF t) right (lowerG s)) :
    circleDensityLogDeficit
        (platformReferenceCircleDensity k a left right)
        (platformAdjointCircleDensity
          a xMinus xPlus sigmaMinus sigmaPlus left right) ≤
      centeredTerminalShellLayerCakeDeficit lowerF lowerG right := by
  have hfBounds := platformReferenceCircleDensity_mem_Icc
    hk ha ha2.le hthreshold hleft hright
  have hgBounds := platformAdjointCircleDensity_mem_Icc
    hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hleft hright
  apply circleDensityLogDeficit_le_centeredTerminalShellLayerCake
    (measurable_platformReferenceCircleDensity k a left right)
    (measurable_platformAdjointCircleDensity
      a xMinus xPlus sigmaMinus sigmaPlus left right)
    (fun z ↦ (hfBounds z).1) (fun z ↦ (hgBounds z).1)
    lowerF lowerG right hlowerF0 hlowerG0
    hlowerFRight hlowerGRight hright
  intro t ht s hs
  exact (hsuperlevel t ht s hs).le
theorem platformCircleDensity_logDeficit_le_centeredCanonicalLayerCake
    {k a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi)
    (hsuperlevel : ∀ t ∈ Ioi (0 : ℝ), ∀ s ∈ Ioi (0 : ℝ),
      circleSuperlevelLogDeficit
          (platformReferenceCircleDensity k a left right)
          (platformAdjointCircleDensity
            a xMinus xPlus sigmaMinus sigmaPlus left right) t s =
        terminalShellCrossDeficit
          (platformReferenceSuperlevelLower k a left right t) right
          (platformAdjointSuperlevelLower
            a xMinus xPlus sigmaMinus sigmaPlus left right s)) :
    circleDensityLogDeficit
        (platformReferenceCircleDensity k a left right)
        (platformAdjointCircleDensity
          a xMinus xPlus sigmaMinus sigmaPlus left right) ≤
      centeredTerminalShellLayerCakeDeficit
        (platformReferenceSuperlevelLower k a left right)
        (platformAdjointSuperlevelLower
          a xMinus xPlus sigmaMinus sigmaPlus left right) right := by
  apply platformCircleDensity_logDeficit_le_centeredTerminalShellLayerCake
    hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
    hleft hright
  · intro t _ht
    exact hleft.trans
      (platformReferenceSuperlevelLower_mem_Icc k a hle).1
  · intro s _hs
    exact hleft.trans
      (platformAdjointSuperlevelLower_mem_Icc
        a xMinus xPlus sigmaMinus sigmaPlus hle).1
  · intro t _ht
    exact (platformReferenceSuperlevelLower_mem_Icc k a hle).2
  · intro s _hs
    exact (platformAdjointSuperlevelLower_mem_Icc
      a xMinus xPlus sigmaMinus sigmaPlus hle).2
  · exact hsuperlevel
theorem platformCircleDensity_logDeficit_le_centeredCanonicalLayerCake_unconditional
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
          a xMinus xPlus sigmaMinus sigmaPlus left right) ≤
      centeredTerminalShellLayerCakeDeficit
        (platformReferenceSuperlevelLower k a left right)
        (platformAdjointSuperlevelLower
          a xMinus xPlus sigmaMinus sigmaPlus left right) right := by
  apply platformCircleDensity_logDeficit_le_centeredCanonicalLayerCake
    hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
    hleft hle hright
  intro t ht s hs
  exact platformCircleSuperlevelLogDeficit_eq_terminalShellCrossDeficit
    hk ha ha2 hxMinus hxPlus hsigmaMinus hsigmaPlus
    hleft hle hright ht hs
theorem platformCircleDensity_logDeficit_le_centeredTwoArcLayerCake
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
          a xMinus xPlus sigmaMinus sigmaPlus left right) ≤
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        circleLogTwoArcEnergy
          (right - platformReferenceSuperlevelLower k a left right t)
          (right - platformAdjointSuperlevelLower
            a xMinus xPlus sigmaMinus sigmaPlus left right s) 0 := by
  let lowerF : ℝ → ℝ := platformReferenceSuperlevelLower k a left right
  let lowerG : ℝ → ℝ := platformAdjointSuperlevelLower
    a xMinus xPlus sigmaMinus sigmaPlus left right
  have hlowerF0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ lowerF t := by
    intro t _ht
    exact hleft.trans
      (platformReferenceSuperlevelLower_mem_Icc k a (t := t) hle).1
  have hlowerG0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ lowerG s := by
    intro s _hs
    exact hleft.trans
      (platformAdjointSuperlevelLower_mem_Icc
        a xMinus xPlus sigmaMinus sigmaPlus (t := s) hle).1
  have hlowerFRight : ∀ t ∈ Ioi (0 : ℝ), lowerF t ≤ right := by
    intro t _ht
    exact (platformReferenceSuperlevelLower_mem_Icc k a (t := t) hle).2
  have hlowerGRight : ∀ s ∈ Ioi (0 : ℝ), lowerG s ≤ right := by
    intro s _hs
    exact (platformAdjointSuperlevelLower_mem_Icc
      a xMinus xPlus sigmaMinus sigmaPlus (t := s) hle).2
  calc
    circleDensityLogDeficit
        (platformReferenceCircleDensity k a left right)
        (platformAdjointCircleDensity
          a xMinus xPlus sigmaMinus sigmaPlus left right) ≤
        centeredTerminalShellLayerCakeDeficit lowerF lowerG right := by
      exact platformCircleDensity_logDeficit_le_centeredCanonicalLayerCake_unconditional
        hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
        hleft hle hright
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          circleLogTwoArcEnergy
            (right - lowerF t) (right - lowerG s) 0 :=
      centeredTerminalShellLayerCakeDeficit_eq_twoArcEnergy
        lowerF lowerG right hlowerF0 hlowerG0
        hlowerFRight hlowerGRight hright
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          circleLogTwoArcEnergy
            (right - platformReferenceSuperlevelLower k a left right t)
            (right - platformAdjointSuperlevelLower
              a xMinus xPlus sigmaMinus sigmaPlus left right s) 0 := by
      rfl
theorem platformCenteredCanonicalLayerCakeDeficit_eq_centeredDensityLogDeficit
    {k a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) :
    centeredTerminalShellLayerCakeDeficit
        (platformReferenceSuperlevelLower k a left right)
        (platformAdjointSuperlevelLower
          a xMinus xPlus sigmaMinus sigmaPlus left right) right =
      circleDensityLogDeficit
        (platformReferenceCenteredCircleDensity k a left right)
        (platformAdjointCenteredCircleDensity
          a xMinus xPlus sigmaMinus sigmaPlus left right) := by
  let lowerF : ℝ → ℝ := platformReferenceSuperlevelLower k a left right
  let lowerG : ℝ → ℝ := platformAdjointSuperlevelLower
    a xMinus xPlus sigmaMinus sigmaPlus left right
  have hlowerF0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ lowerF t := by
    intro t _ht
    exact hleft.trans
      (platformReferenceSuperlevelLower_mem_Icc k a (t := t) hle).1
  have hlowerG0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ lowerG s := by
    intro s _hs
    exact hleft.trans
      (platformAdjointSuperlevelLower_mem_Icc
        a xMinus xPlus sigmaMinus sigmaPlus (t := s) hle).1
  have hlowerFRight : ∀ t ∈ Ioi (0 : ℝ), lowerF t ≤ right := by
    intro t _ht
    exact (platformReferenceSuperlevelLower_mem_Icc k a (t := t) hle).2
  have hlowerGRight : ∀ s ∈ Ioi (0 : ℝ), lowerG s ≤ right := by
    intro s _hs
    exact (platformAdjointSuperlevelLower_mem_Icc
      a xMinus xPlus sigmaMinus sigmaPlus (t := s) hle).2
  have hmonoF : MonotoneOn (platformNormalizedReferenceDensity k a)
      (Icc left right) :=
    (platformNormalizedReferenceDensity_monoOn hk ha ha2.le).mono
      (Icc_subset_Icc hleft hright)
  have hmonoG : MonotoneOn
      (platformNormalizedAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus) (Icc left right) :=
    (platformNormalizedAdjointDensity_strictMonoOn
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2).monotoneOn.mono
        (Icc_subset_Icc hleft hright)
  have hf0 : ∀ theta ∈ Icc left right,
      0 ≤ platformNormalizedReferenceDensity k a theta := by
    intro theta htheta
    exact (platformNormalizedReferenceDensity_mem_Icc
      hk ha ha2.le hthreshold
      ⟨hleft.trans htheta.1, htheta.2.trans hright⟩).1
  have hg0 : ∀ theta ∈ Icc left right,
      0 ≤ platformNormalizedAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus theta := by
    intro theta htheta
    exact (platformNormalizedAdjointDensity_mem_Icc
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
      ⟨hleft.trans htheta.1, htheta.2.trans hright⟩).1
  have henergy :=
    circleDensityLogDeficit_centeredCompressions_eq_twoArcLayerCake
      (measurable_platformNormalizedReferenceDensity k a)
      (measurable_platformNormalizedAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus)
      hf0 hg0 hmonoF hmonoG hleft hle hright
  calc
    centeredTerminalShellLayerCakeDeficit
        (platformReferenceSuperlevelLower k a left right)
        (platformAdjointSuperlevelLower
          a xMinus xPlus sigmaMinus sigmaPlus left right) right =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          circleLogTwoArcEnergy (right - lowerF t) (right - lowerG s) 0 :=
      centeredTerminalShellLayerCakeDeficit_eq_twoArcEnergy
        lowerF lowerG right hlowerF0 hlowerG0
        hlowerFRight hlowerGRight hright
    _ = circleDensityLogDeficit
        (platformReferenceCenteredCircleDensity k a left right)
        (platformAdjointCenteredCircleDensity
          a xMinus xPlus sigmaMinus sigmaPlus left right) := by
      simpa only [lowerF, lowerG, platformReferenceSuperlevelLower,
        platformAdjointSuperlevelLower,
        platformReferenceCenteredCircleDensity,
        platformAdjointCenteredCircleDensity] using! henergy.symm
end
end Erdos1038
end
section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace Erdos1038
noncomputable section
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
def platformReferenceCircleRadius (k a left right : ℝ) : ℝ :=
  ∫ theta : ℝ in left..right,
    platformNormalizedReferenceDensity k a theta
def platformAdjointCircleRadius
    (a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ) : ℝ :=
  ∫ theta : ℝ in left..right,
    platformNormalizedAdjointDensity
      a xMinus xPlus sigmaMinus sigmaPlus theta
def platformReferenceIntervalMass (k a left right : ℝ) : ℝ :=
  (1 / Real.pi) *
    ∫ theta : ℝ in left..right, platformAngularDensity k a theta
def platformAdjointIntervalMass
    (a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ) : ℝ :=
  (1 / Real.pi) *
    ∫ theta : ℝ in left..right,
      platformAngularAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus theta
def platformPotentialConstant (k a : ℝ) : ℝ :=
  Real.log (platformCapacity a) + k * Real.log (platformD0 a)
theorem platformReferenceCircleRadius_mem_Icc
    {k a left right : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) :
    platformReferenceCircleRadius k a left right ∈ Icc 0 Real.pi := by
  have hsubset : Set.uIcc left right ⊆ Set.uIcc 0 Real.pi := by
    rw [uIcc_of_le hle, uIcc_of_le Real.pi_pos.le]
    exact Icc_subset_Icc hleft hright
  have hIntegrable : IntervalIntegrable
      (platformNormalizedReferenceDensity k a) volume left right :=
    (intervalIntegrable_platformNormalizedReferenceDensity k ha ha2.le).mono_set
      hsubset
  have hbounds : ∀ theta ∈ Icc left right,
      platformNormalizedReferenceDensity k a theta ∈ Icc 0 1 := by
    intro theta htheta
    apply platformNormalizedReferenceDensity_mem_Icc
      hk ha ha2.le hthreshold
    exact ⟨hleft.trans htheta.1, htheta.2.trans hright⟩
  constructor
  · unfold platformReferenceCircleRadius
    exact intervalIntegral.integral_nonneg hle fun theta htheta ↦
      (hbounds theta htheta).1
  · unfold platformReferenceCircleRadius
    calc
      (∫ theta : ℝ in left..right,
          platformNormalizedReferenceDensity k a theta) ≤
          ∫ _theta : ℝ in left..right, (1 : ℝ) := by
        exact intervalIntegral.integral_mono_on hle hIntegrable
          intervalIntegrable_const fun theta htheta ↦
            (hbounds theta htheta).2
      _ = right - left := by simp
      _ ≤ Real.pi := by linarith
theorem platformAdjointCircleRadius_mem_Icc
    {a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) :
    platformAdjointCircleRadius
      a xMinus xPlus sigmaMinus sigmaPlus left right ∈ Icc 0 Real.pi := by
  have hsubset : Set.uIcc left right ⊆ Set.uIcc 0 Real.pi := by
    rw [uIcc_of_le hle, uIcc_of_le Real.pi_pos.le]
    exact Icc_subset_Icc hleft hright
  have hIntegrable : IntervalIntegrable
      (platformNormalizedAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus) volume left right :=
    (intervalIntegrable_platformNormalizedAdjointDensity
      hxMinus hxPlus ha2).mono_set hsubset
  have hbounds : ∀ theta ∈ Icc left right,
      platformNormalizedAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus theta ∈ Icc 0 1 := by
    intro theta htheta
    apply platformNormalizedAdjointDensity_mem_Icc
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
    exact ⟨hleft.trans htheta.1, htheta.2.trans hright⟩
  constructor
  · unfold platformAdjointCircleRadius
    exact intervalIntegral.integral_nonneg hle fun theta htheta ↦
      (hbounds theta htheta).1
  · unfold platformAdjointCircleRadius
    calc
      (∫ theta : ℝ in left..right,
          platformNormalizedAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta) ≤
          ∫ _theta : ℝ in left..right, (1 : ℝ) := by
        exact intervalIntegral.integral_mono_on hle hIntegrable
          intervalIntegrable_const fun theta htheta ↦
            (hbounds theta htheta).2
      _ = right - left := by simp
      _ ≤ Real.pi := by linarith
theorem platformReferenceCircleRadius_pos
    {k a left right : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hleft : 0 ≤ left) (hlt : left < right)
    (hright : right ≤ Real.pi) :
    0 < platformReferenceCircleRadius k a left right := by
  have hk0 : 0 ≤ k := le_trans (by norm_num) hk
  have hright0 : 0 < right := hleft.trans_lt hlt
  have hrightMem : right ∈ Icc (0 : ℝ) Real.pi :=
    ⟨hright0.le, hright⟩
  have hdlt : a < platformAngularDistance a right := by
    have hmono := platformAngularDistance_strictMonoOn ha2
      (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      hrightMem hright0
    simpa using! hmono
  have hs : 0 < Real.sqrt (2 * a) := Real.sqrt_pos.2 (by positivity)
  have hdiv : Real.sqrt (2 * a) / platformAngularDistance a right <
      Real.sqrt (2 * a) / a :=
    div_lt_div_of_pos_left hs ha hdlt
  have hmul : k * Real.sqrt (2 * a) / platformAngularDistance a right <
      k * Real.sqrt (2 * a) / a := by
    calc
      k * Real.sqrt (2 * a) / platformAngularDistance a right =
          k * (Real.sqrt (2 * a) /
            platformAngularDistance a right) := by ring
      _ < k * (Real.sqrt (2 * a) / a) :=
        mul_lt_mul_of_pos_left hdiv (lt_of_lt_of_le (by norm_num) hk)
      _ = k * Real.sqrt (2 * a) / a := by ring
  have hleftDensity : 0 ≤ platformDensityCoefficient k a a :=
    (platformDensityCoefficient_at_left_nonneg_iff hk0 ha).2 hthreshold
  unfold platformDensityCoefficient at hleftDensity
  have hrightDensity : 0 < platformAngularDensity k a right := by
    unfold platformAngularDensity platformDensityCoefficient
    linarith
  have hrightNormalized :
      0 < platformNormalizedReferenceDensity k a right := by
    exact div_pos hrightDensity (platformAPi_pos hk0 ha ha2.le)
  have hcont : ContinuousOn (platformNormalizedReferenceDensity k a)
      (Icc left right) := by
    have hden : ContinuousOn (platformAngularDistance a)
        (Icc left right) := by
      unfold platformAngularDistance
      fun_prop
    have hdenne : ∀ theta ∈ Icc left right,
        platformAngularDistance a theta ≠ 0 := by
      intro theta htheta
      exact (platformAngularDistance_pos ha ha2.le
        ⟨hleft.trans htheta.1, htheta.2.trans hright⟩).ne'
    unfold platformNormalizedReferenceDensity platformAngularDensity
      platformDensityCoefficient
    exact (continuousOn_const.sub
      (continuousOn_const.div hden hdenne)).div_const _
  unfold platformReferenceCircleRadius
  apply intervalIntegral.integral_pos hlt hcont
  · intro theta htheta
    exact (platformNormalizedReferenceDensity_mem_Icc hk0 ha ha2.le
      hthreshold ⟨hleft.trans htheta.1.le, htheta.2.trans hright⟩).1
  · exact ⟨right, ⟨hlt.le, le_rfl⟩, hrightNormalized⟩
theorem platformAdjointCircleRadius_pos
    {a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) (hleft : 0 ≤ left) (hlt : left < right)
    (hright : right ≤ Real.pi) :
    0 < platformAdjointCircleRadius
      a xMinus xPlus sigmaMinus sigmaPlus left right := by
  have hright0 : 0 < right := hleft.trans_lt hlt
  have hrightDensity : 0 < platformAngularAdjointDensity
      a xMinus xPlus sigmaMinus sigmaPlus right :=
    platformAngularAdjointDensity_pos hxMinus hxPlus
      hsigmaMinus hsigmaPlus ha2 ⟨hright0, hright⟩
  have hrightNormalized : 0 < platformNormalizedAdjointDensity
      a xMinus xPlus sigmaMinus sigmaPlus right :=
    div_pos hrightDensity
      (platformBPi_pos hxMinus hxPlus hsigmaMinus hsigmaPlus ha2)
  have hcont : ContinuousOn
      (platformNormalizedAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus) (Icc left right) := by
    have hd : ContinuousOn (platformAngularDistance a)
        (Icc left right) := by
      unfold platformAngularDistance
      fun_prop
    have hdm : ContinuousOn
        (fun theta ↦ platformAngularDistance a theta - xMinus)
        (Icc left right) := hd.sub continuousOn_const
    have hdp : ContinuousOn
        (fun theta ↦ platformAngularDistance a theta - xPlus)
        (Icc left right) := hd.sub continuousOn_const
    have hdmne : ∀ theta ∈ Icc left right,
        platformAngularDistance a theta - xMinus ≠ 0 := by
      intro theta htheta
      exact sub_ne_zero.mpr (ne_of_gt (hxMinus.trans_le
        (platformAngularDistance_mem_Icc ha2.le
          ⟨hleft.trans htheta.1, htheta.2.trans hright⟩).1))
    have hdpne : ∀ theta ∈ Icc left right,
        platformAngularDistance a theta - xPlus ≠ 0 := by
      intro theta htheta
      exact sub_ne_zero.mpr (ne_of_gt (hxPlus.trans_le
        (platformAngularDistance_mem_Icc ha2.le
          ⟨hleft.trans htheta.1, htheta.2.trans hright⟩).1))
    unfold platformNormalizedAdjointDensity platformAngularAdjointDensity
      adjointNumerator
    exact ((continuousOn_const.sub
      (continuousOn_const.div hdm hdmne)).sub
        (continuousOn_const.div hdp hdpne)).div_const _
  unfold platformAdjointCircleRadius
  apply intervalIntegral.integral_pos hlt hcont
  · intro theta htheta
    exact (platformNormalizedAdjointDensity_mem_Icc
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
      ⟨hleft.trans htheta.1.le, htheta.2.trans hright⟩).1
  · exact ⟨right, ⟨hlt.le, le_rfl⟩, hrightNormalized⟩
theorem platformReferenceIntervalMass_eq_endpoint_mul_radius
    {k a left right : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a ≤ 2) :
    platformReferenceIntervalMass k a left right =
      platformAPi k a * platformReferenceCircleRadius k a left right /
        Real.pi := by
  have hAPi : platformAPi k a ≠ 0 :=
    (platformAPi_pos hk ha ha2).ne'
  unfold platformReferenceIntervalMass platformReferenceCircleRadius
    platformNormalizedReferenceDensity
  rw [intervalIntegral.integral_div]
  field_simp [hAPi, Real.pi_ne_zero]
theorem platformAdjointIntervalMass_eq_endpoint_mul_radius
    {a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (ha2 : a < 2) :
    platformAdjointIntervalMass
        a xMinus xPlus sigmaMinus sigmaPlus left right =
      platformBPi a xMinus xPlus sigmaMinus sigmaPlus *
          platformAdjointCircleRadius
            a xMinus xPlus sigmaMinus sigmaPlus left right /
        Real.pi := by
  have hBPi : platformBPi
      a xMinus xPlus sigmaMinus sigmaPlus ≠ 0 :=
    (platformBPi_pos hxMinus hxPlus hsigmaMinus hsigmaPlus ha2).ne'
  unfold platformAdjointIntervalMass platformAdjointCircleRadius
    platformNormalizedAdjointDensity
  rw [intervalIntegral.integral_div]
  field_simp [hBPi, Real.pi_ne_zero]
theorem platformCenteredDensity_logDeficit_le_twoArcEnergy
    {k a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) :
    circleDensityLogDeficit
        (platformReferenceCenteredCircleDensity k a left right)
        (platformAdjointCenteredCircleDensity
          a xMinus xPlus sigmaMinus sigmaPlus left right) ≤
      circleLogTwoArcEnergy
        (platformReferenceCircleRadius k a left right)
        (platformAdjointCircleRadius
          a xMinus xPlus sigmaMinus sigmaPlus left right) 0 := by
  let Q : ℝ := platformReferenceCircleRadius k a left right
  let R : ℝ := platformAdjointCircleRadius
    a xMinus xPlus sigmaMinus sigmaPlus left right
  have hQ : Q ∈ Icc (0 : ℝ) Real.pi :=
    platformReferenceCircleRadius_mem_Icc
      hk ha ha2 hthreshold hleft hle hright
  have hR : R ∈ Icc (0 : ℝ) Real.pi :=
    platformAdjointCircleRadius_mem_Icc
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hleft hle hright
  have hfBounds := platformReferenceCenteredCircleDensity_mem_Icc
    hk ha ha2.le hthreshold hleft hright
  have hgBounds := platformAdjointCenteredCircleDensity_mem_Icc
    hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hleft hright
  have hmassF :
      (∫⁻ z : AddCircle (2 * Real.pi), ENNReal.ofReal
        (platformReferenceCenteredCircleDensity k a left right z)) =
        volume (Metric.closedBall (0 : AddCircle (2 * Real.pi)) Q) := by
    calc
      (∫⁻ z : AddCircle (2 * Real.pi), ENNReal.ofReal
          (platformReferenceCenteredCircleDensity k a left right z)) =
          ENNReal.ofReal (2 * Q) := by
        simpa only [Q, platformReferenceCircleRadius] using!
          lintegral_platformReferenceCenteredCircleDensity
            hk ha ha2.le hthreshold hleft hle hright
      _ = volume (Metric.closedBall (0 : AddCircle (2 * Real.pi)) Q) := by
        rw [AddCircle.volume_closedBall]
        congr 1
        exact (min_eq_right (by linarith [hQ.2])).symm
  have hmassG :
      (∫⁻ z : AddCircle (2 * Real.pi), ENNReal.ofReal
        (platformAdjointCenteredCircleDensity
          a xMinus xPlus sigmaMinus sigmaPlus left right z)) =
        volume (Metric.closedBall (0 : AddCircle (2 * Real.pi)) R) := by
    calc
      (∫⁻ z : AddCircle (2 * Real.pi), ENNReal.ofReal
          (platformAdjointCenteredCircleDensity
            a xMinus xPlus sigmaMinus sigmaPlus left right z)) =
          ENNReal.ofReal (2 * R) := by
        simpa only [R, platformAdjointCircleRadius] using!
          lintegral_platformAdjointCenteredCircleDensity
            hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
            hleft hle hright
      _ = volume (Metric.closedBall (0 : AddCircle (2 * Real.pi)) R) := by
        rw [AddCircle.volume_closedBall]
        congr 1
        exact (min_eq_right (by linarith [hR.2])).symm
  let radiusG : ℝ → ℝ := fun s ↦
    right - platformAdjointSuperlevelLower
      a xMinus xPlus sigmaMinus sigmaPlus left right s
  have hradiusG0 : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ radiusG s := by
    intro s _hs
    dsimp only [radiusG]
    linarith [
      (platformAdjointSuperlevelLower_mem_Icc
        a xMinus xPlus sigmaMinus sigmaPlus (t := s) hle).2]
  have hradiusGPi : ∀ s ∈ Ioi (0 : ℝ), radiusG s ≤ Real.pi := by
    intro s _hs
    dsimp only [radiusG]
    have hcut := platformAdjointSuperlevelLower_mem_Icc
      a xMinus xPlus sigmaMinus sigmaPlus (t := s) hle
    linarith [hleft.trans hcut.1]
  apply circleDensityLogDeficit_le_twoArcEnergy_of_centeredSuperlevels
    (measurable_platformReferenceCenteredCircleDensity k a left right)
    (measurable_platformAdjointCenteredCircleDensity
      a xMinus xPlus sigmaMinus sigmaPlus left right)
    (fun z ↦ (hfBounds z).1) (fun z ↦ (hfBounds z).2)
    (fun z ↦ (hgBounds z).1) (fun z ↦ (hgBounds z).2)
    hQ hR hmassF hmassG radiusG hradiusG0 hradiusGPi
  intro s hs
  exact platformAdjointCenteredCircleDensity_superlevel_ae_eq_closedBall
    hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
    hleft hle hright hs
theorem platformCircleDensity_logDeficit_le_twoArcEnergy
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
          a xMinus xPlus sigmaMinus sigmaPlus left right) ≤
      circleLogTwoArcEnergy
        (platformReferenceCircleRadius k a left right)
        (platformAdjointCircleRadius
          a xMinus xPlus sigmaMinus sigmaPlus left right) 0 := by
  calc
    circleDensityLogDeficit
        (platformReferenceCircleDensity k a left right)
        (platformAdjointCircleDensity
          a xMinus xPlus sigmaMinus sigmaPlus left right) ≤
        centeredTerminalShellLayerCakeDeficit
          (platformReferenceSuperlevelLower k a left right)
          (platformAdjointSuperlevelLower
            a xMinus xPlus sigmaMinus sigmaPlus left right) right :=
      platformCircleDensity_logDeficit_le_centeredCanonicalLayerCake_unconditional
        hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
        hleft hle hright
    _ = circleDensityLogDeficit
        (platformReferenceCenteredCircleDensity k a left right)
        (platformAdjointCenteredCircleDensity
          a xMinus xPlus sigmaMinus sigmaPlus left right) :=
      platformCenteredCanonicalLayerCakeDeficit_eq_centeredDensityLogDeficit
        hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
        hleft hle hright
    _ ≤ circleLogTwoArcEnergy
        (platformReferenceCircleRadius k a left right)
        (platformAdjointCircleRadius
          a xMinus xPlus sigmaMinus sigmaPlus left right) 0 :=
      platformCenteredDensity_logDeficit_le_twoArcEnergy
        hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
        hleft hle hright
theorem platformCircleTwoArcEnergy_ne_top
    (k a xMinus xPlus sigmaMinus sigmaPlus left right : ℝ) :
    circleLogTwoArcEnergy
        (platformReferenceCircleRadius k a left right)
        (platformAdjointCircleRadius
          a xMinus xPlus sigmaMinus sigmaPlus left right) 0 ≠ ∞ :=
  circleLogTwoArcEnergy_ne_top _ _ _
theorem platformInterval_twoArcDeficit_le_centered
    {k a xMinus xPlus sigmaMinus sigmaPlus left right distance : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) (hdistance : distance ∈ Icc 0 Real.pi) :
    circleLogTwoArcEnergy
        (platformReferenceCircleRadius k a left right)
        (platformAdjointCircleRadius
          a xMinus xPlus sigmaMinus sigmaPlus left right)
        distance ≤
      circleLogTwoArcEnergy
        (platformReferenceCircleRadius k a left right)
        (platformAdjointCircleRadius
          a xMinus xPlus sigmaMinus sigmaPlus left right)
        0 := by
  have hQ := platformReferenceCircleRadius_mem_Icc
    hk ha ha2 hthreshold hleft hle hright
  have hR := platformAdjointCircleRadius_mem_Icc
    hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hleft hle hright
  exact circleLogTwoArcEnergy_antitoneOn
    hQ.1 hQ.2 hR.1 hR.2
    ⟨le_rfl, Real.pi_pos.le⟩ hdistance hdistance.1
theorem platformCircleBlock_energy_bound_of_margin_nonneg
    {k a xMinus xPlus sigmaMinus sigmaPlus left right Ceff E : ℝ}
    (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hQ : 0 < platformReferenceCircleRadius k a left right)
    (hR : 0 < platformAdjointCircleRadius
      a xMinus xPlus sigmaMinus sigmaPlus left right)
    (henergy :
      Real.log (platformCapacity a) +
          circleSelfEnergy (platformReferenceCircleRadius k a left right) +
          circleSelfEnergy (platformAdjointCircleRadius
            a xMinus xPlus sigmaMinus sigmaPlus left right) +
          circleSincSquareGap
            (platformReferenceCircleRadius k a left right)
            (platformAdjointCircleRadius
              a xMinus xPlus sigmaMinus sigmaPlus left right) ≤
        E /
          (platformReferenceIntervalMass k a left right *
            platformAdjointIntervalMass
              a xMinus xPlus sigmaMinus sigmaPlus left right))
    (hmargin : 0 ≤ circleBlockMargin
      (platformCapacity a) (platformAPi k a)
      (platformBPi a xMinus xPlus sigmaMinus sigmaPlus) Ceff
      (platformReferenceCircleRadius k a left right)
      (platformAdjointCircleRadius
        a xMinus xPlus sigmaMinus sigmaPlus left right)) :
    platformReferenceIntervalMass k a left right *
          platformAdjointIntervalMass
            a xMinus xPlus sigmaMinus sigmaPlus left right *
          Real.log
            (platformReferenceIntervalMass k a left right *
                platformAdjointIntervalMass
                  a xMinus xPlus sigmaMinus sigmaPlus left right /
              2) +
        Ceff * platformAdjointIntervalMass
          a xMinus xPlus sigmaMinus sigmaPlus left right ≤ E := by
  apply circleBlock_energy_bound_of_margin_nonneg
    (platformCapacity_pos ha2)
    (platformAPi_pos hk ha ha2.le)
    (platformBPi_pos hxMinus hxPlus hsigmaMinus hsigmaPlus ha2)
    hQ hR
  · exact platformReferenceIntervalMass_eq_endpoint_mul_radius hk ha ha2.le
  · exact platformAdjointIntervalMass_eq_endpoint_mul_radius
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
  · exact henergy
  · exact hmargin
theorem platformConstantReference_potential_eq_platformPotentialConstant
    {k a d : ℝ} (hk : 0 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (hd : d ∈ Icc a 2) :
    k * Real.log d +
        (∫ e : ℝ, Real.log (abs (d - e))
          ∂(platformConstantReferenceMeasure k a)) =
      platformPotentialConstant k a := by
  exact integral_platformConstantReferenceMeasure_log_potential
    hk ha ha2 hthreshold hd
theorem finite_platformCircleBlock_reduction
    {ι : Type*} [Fintype ι]
    (left right energy targetRadius : ι → ℝ)
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff M0 L R0 : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : ∀ i, 0 ≤ left i) (hlr : ∀ i, left i < right i)
    (hright : ∀ i, right i ≤ Real.pi)
    (hTargetRadius : ∀ i, 0 < targetRadius i)
    (hAdjointMassSum :
      ∑ i, platformAdjointIntervalMass
        a xMinus xPlus sigmaMinus sigmaPlus (left i) (right i) = R0)
    (henergy : ∀ i,
      Real.log (platformCapacity a) +
          circleSelfEnergy
            (platformReferenceCircleRadius k a (left i) (right i)) +
          circleSelfEnergy
            (platformAdjointCircleRadius a xMinus xPlus
              sigmaMinus sigmaPlus (left i) (right i)) +
          circleSincSquareGap
            (platformReferenceCircleRadius k a (left i) (right i))
            (platformAdjointCircleRadius a xMinus xPlus
              sigmaMinus sigmaPlus (left i) (right i)) ≤
        energy i /
          (platformReferenceIntervalMass k a (left i) (right i) *
            platformAdjointIntervalMass a xMinus xPlus
              sigmaMinus sigmaPlus (left i) (right i)))
    (hmargin : ∀ i, 0 ≤ circleBlockMargin
      (platformCapacity a) (platformAPi k a)
      (platformBPi a xMinus xPlus sigmaMinus sigmaPlus) Ceff
      (platformReferenceCircleRadius k a (left i) (right i))
      (platformAdjointCircleRadius a xMinus xPlus
        sigmaMinus sigmaPlus (left i) (right i)))
    (hcalibration :
      M0 + (Ceff - platformPotentialConstant k a) * R0 = L) :
    L ≤ M0 + ∑ i, blockRadiusExpression
      (platformReferenceIntervalMass k a (left i) (right i))
      (platformAdjointIntervalMass a xMinus xPlus
        sigmaMinus sigmaPlus (left i) (right i))
      (platformPotentialConstant k a) (energy i) (targetRadius i) := by
  have hk0 : 0 ≤ k := le_trans (by norm_num) hk
  let q : ι → ℝ := fun i ↦
    platformReferenceIntervalMass k a (left i) (right i)
  let r : ι → ℝ := fun i ↦
    platformAdjointIntervalMass a xMinus xPlus
      sigmaMinus sigmaPlus (left i) (right i)
  have hQ : ∀ i, 0 <
      platformReferenceCircleRadius k a (left i) (right i) := by
    intro i
    exact platformReferenceCircleRadius_pos hk ha ha2 hthreshold
      (hleft i) (hlr i) (hright i)
  have hR : ∀ i, 0 <
      platformAdjointCircleRadius a xMinus xPlus
        sigmaMinus sigmaPlus (left i) (right i) := by
    intro i
    exact platformAdjointCircleRadius_pos
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
      (hleft i) (hlr i) (hright i)
  have hq : ∀ i, 0 < q i := by
    intro i
    dsimp only [q]
    rw [platformReferenceIntervalMass_eq_endpoint_mul_radius hk0 ha ha2.le]
    exact div_pos
      (mul_pos (platformAPi_pos hk0 ha ha2.le) (hQ i)) Real.pi_pos
  have hr : ∀ i, 0 < r i := by
    intro i
    dsimp only [r]
    rw [platformAdjointIntervalMass_eq_endpoint_mul_radius
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2]
    exact div_pos
      (mul_pos
        (platformBPi_pos hxMinus hxPlus hsigmaMinus hsigmaPlus ha2)
        (hR i)) Real.pi_pos
  have hblock : ∀ i,
      q i * r i * Real.log (q i * r i / 2) + Ceff * r i ≤ energy i := by
    intro i
    dsimp only [q, r]
    exact platformCircleBlock_energy_bound_of_margin_nonneg
      hk0 ha ha2 hxMinus hxPlus hsigmaMinus hsigmaPlus
      (hQ i) (hR i) (henergy i) (hmargin i)
  apply finite_block_reduction q r energy targetRadius
    hq hr hTargetRadius
  · simpa only [r] using! hAdjointMassSum
  · exact hblock
  · exact hcalibration
end
end Erdos1038
end
section
open Set MeasureTheory
namespace Erdos1038
noncomputable section
def platformReferenceCumulative (k a theta : ℝ) : ℝ :=
  (1 / Real.pi) *
    ∫ phi : ℝ in 0..theta, platformAngularDensity k a phi
lemma platformReferenceCumulative_eq_intervalMass (k a theta : ℝ) :
    platformReferenceCumulative k a theta =
      platformReferenceIntervalMass k a 0 theta := rfl
lemma platformReferenceCumulative_zero (k a : ℝ) :
    platformReferenceCumulative k a 0 = 0 := by
  simp [platformReferenceCumulative]
lemma platformReferenceCumulative_pi
    (k : ℝ) {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) :
    platformReferenceCumulative k a Real.pi = 1 := by
  exact normalized_integral_platformAngularDensity k ha ha2
lemma continuous_platformReferenceCumulative
    (k : ℝ) {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) :
    ContinuousOn (platformReferenceCumulative k a) (Icc 0 Real.pi) := by
  have hint := intervalIntegrable_platformAngularDensity k ha ha2
  have hprimitive : ContinuousOn
      (fun theta ↦ ∫ phi : ℝ in 0..theta,
        platformAngularDensity k a phi) (Icc 0 Real.pi) := by
    simpa only [uIcc_of_le Real.pi_pos.le] using!
      (intervalIntegral.continuousOn_primitive_interval' hint
        (show (0 : ℝ) ∈ Set.uIcc 0 Real.pi from left_mem_uIcc))
  unfold platformReferenceCumulative
  exact continuousOn_const.mul hprimitive
lemma platformReferenceCumulative_sub
    {k a left right : ℝ} (ha : 0 < a) (ha2 : a ≤ 2)
    (hleft : 0 ≤ left) (hle : left ≤ right)
    (hright : right ≤ Real.pi) :
    platformReferenceCumulative k a right -
        platformReferenceCumulative k a left =
      platformReferenceIntervalMass k a left right := by
  have hwhole := intervalIntegrable_platformAngularDensity k ha ha2
  have hleftInt : IntervalIntegrable (platformAngularDensity k a)
      volume 0 left := by
    apply hwhole.mono_set
    rw [uIcc_of_le Real.pi_pos.le, uIcc_of_le hleft]
    exact Icc_subset_Icc_right (hle.trans hright)
  have hrightInt : IntervalIntegrable (platformAngularDensity k a)
      volume left right := by
    apply hwhole.mono_set
    rw [uIcc_of_le Real.pi_pos.le, uIcc_of_le hle]
    exact Icc_subset_Icc hleft hright
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    hleftInt hrightInt
  have hdiff :
      (∫ phi : ℝ in 0..right, platformAngularDensity k a phi) -
          ∫ phi : ℝ in 0..left, platformAngularDensity k a phi =
        ∫ phi : ℝ in left..right, platformAngularDensity k a phi := by
    linarith
  unfold platformReferenceCumulative platformReferenceIntervalMass
  rw [← mul_sub, hdiff]
theorem platformReferenceCumulative_strictMonoOn
    {k a : ℝ} (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    StrictMonoOn (platformReferenceCumulative k a) (Icc 0 Real.pi) := by
  intro left hleft right hright hlr
  have hmass : 0 < platformReferenceIntervalMass k a left right := by
    rw [platformReferenceIntervalMass_eq_endpoint_mul_radius
      (le_trans (by norm_num) hk) ha ha2.le]
    exact div_pos
      (mul_pos (platformAPi_pos (le_trans (by norm_num) hk) ha ha2.le)
        (platformReferenceCircleRadius_pos hk ha ha2 hthreshold
          hleft.1 hlr hright.2))
      Real.pi_pos
  have hsub := platformReferenceCumulative_sub (k := k) ha ha2.le
    hleft.1 hlr.le hright.2
  linarith
theorem platformReferenceCumulative_mem_Icc
    {k a theta : ℝ} (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (htheta : theta ∈ Icc (0 : ℝ) Real.pi) :
    platformReferenceCumulative k a theta ∈ Icc (0 : ℝ) 1 := by
  have hmono :=
    (platformReferenceCumulative_strictMonoOn hk ha ha2 hthreshold).monotoneOn
  constructor
  · simpa [platformReferenceCumulative_zero] using!
      hmono (left_mem_Icc.2 Real.pi_pos.le) htheta htheta.1
  · simpa [platformReferenceCumulative_pi k ha ha2.le] using!
      hmono htheta (right_mem_Icc.2 Real.pi_pos.le) htheta.2
theorem existsUnique_platformReferenceCumulative_eq
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (u : Icc (0 : ℝ) 1) :
    ∃! theta : ℝ, theta ∈ Icc 0 Real.pi ∧
      platformReferenceCumulative k a theta = u := by
  have hcont := continuous_platformReferenceCumulative k ha ha2.le
  have hu : (u : ℝ) ∈ Icc
      (platformReferenceCumulative k a 0)
      (platformReferenceCumulative k a Real.pi) := by
    rw [platformReferenceCumulative_zero,
      platformReferenceCumulative_pi k ha ha2.le]
    exact u.property
  obtain ⟨theta, htheta, hvalue⟩ :=
    intermediate_value_Icc Real.pi_pos.le hcont hu
  refine ⟨theta, ⟨htheta, hvalue⟩, ?_⟩
  intro phi hphi
  exact (platformReferenceCumulative_strictMonoOn hk ha ha2 hthreshold).injOn
    hphi.1 htheta (hphi.2.trans hvalue.symm)
def platformReferenceCut
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (u : Icc (0 : ℝ) 1) : ℝ :=
  Classical.choose
    (existsUnique_platformReferenceCumulative_eq
      k a hk ha ha2 hthreshold u)
lemma platformReferenceCut_spec
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (u : Icc (0 : ℝ) 1) :
    platformReferenceCut k a hk ha ha2 hthreshold u ∈ Icc 0 Real.pi ∧
      platformReferenceCumulative k a
          (platformReferenceCut k a hk ha ha2 hthreshold u) = u := by
  exact (Classical.choose_spec
    (existsUnique_platformReferenceCumulative_eq
      k a hk ha ha2 hthreshold u)).1
lemma platformReferenceCut_mem_Icc
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (u : Icc (0 : ℝ) 1) :
    platformReferenceCut k a hk ha ha2 hthreshold u ∈ Icc 0 Real.pi :=
  (platformReferenceCut_spec k a hk ha ha2 hthreshold u).1
@[simp]
lemma platformReferenceCumulative_cut
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (u : Icc (0 : ℝ) 1) :
    platformReferenceCumulative k a
        (platformReferenceCut k a hk ha ha2 hthreshold u) = u :=
  (platformReferenceCut_spec k a hk ha ha2 hthreshold u).2
theorem platformReferenceCut_strictMono
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    StrictMono (platformReferenceCut k a hk ha ha2 hthreshold) := by
  intro u v huv
  have hcu := platformReferenceCut_mem_Icc k a hk ha ha2 hthreshold u
  have hcv := platformReferenceCut_mem_Icc k a hk ha ha2 hthreshold v
  apply lt_of_not_ge
  intro hnot
  have hrev :=
    (platformReferenceCumulative_strictMonoOn hk ha ha2 hthreshold).monotoneOn
      hcv hcu hnot
  rw [platformReferenceCumulative_cut, platformReferenceCumulative_cut] at hrev
  exact (not_le_of_gt huv) hrev
@[simp]
theorem platformReferenceCut_zero
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    platformReferenceCut k a hk ha ha2 hthreshold
        ⟨0, by constructor <;> norm_num⟩ = 0 := by
  apply (platformReferenceCumulative_strictMonoOn
    hk ha ha2 hthreshold).injOn
  · exact platformReferenceCut_mem_Icc k a hk ha ha2 hthreshold _
  · exact left_mem_Icc.2 Real.pi_pos.le
  · rw [platformReferenceCumulative_cut,
      platformReferenceCumulative_zero]
@[simp]
theorem platformReferenceCut_one
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    platformReferenceCut k a hk ha ha2 hthreshold
        ⟨1, by constructor <;> norm_num⟩ = Real.pi := by
  apply (platformReferenceCumulative_strictMonoOn
    hk ha ha2 hthreshold).injOn
  · exact platformReferenceCut_mem_Icc k a hk ha ha2 hthreshold _
  · exact right_mem_Icc.2 Real.pi_pos.le
  · rw [platformReferenceCumulative_cut,
      platformReferenceCumulative_pi k ha ha2.le]
theorem platformReferenceIntervalMass_cut
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {u v : Icc (0 : ℝ) 1} (huv : u ≤ v) :
    platformReferenceIntervalMass k a
        (platformReferenceCut k a hk ha ha2 hthreshold u)
        (platformReferenceCut k a hk ha ha2 hthreshold v) =
      (v : ℝ) - u := by
  have hcu := platformReferenceCut_mem_Icc k a hk ha ha2 hthreshold u
  have hcv := platformReferenceCut_mem_Icc k a hk ha ha2 hthreshold v
  have hcuts : platformReferenceCut k a hk ha ha2 hthreshold u ≤
      platformReferenceCut k a hk ha ha2 hthreshold v :=
    (platformReferenceCut_strictMono k a hk ha ha2 hthreshold).monotone huv
  rw [← platformReferenceCumulative_sub ha ha2.le
    hcu.1 hcuts hcv.2,
    platformReferenceCumulative_cut,
    platformReferenceCumulative_cut]
end
end Erdos1038
end
