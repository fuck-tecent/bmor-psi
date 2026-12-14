import Conjectures.Tfc.Tf086SmoothTests.Upstream.Compactness
/-
SPDX-License-Identifier: Apache-2.0
Original author: kamyururi (KamyuRuri), Goldbach Proofs, PR 10170.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests/FullLine.lean
Modified by mili-ux for TF086. Moved to a local module directory,
updated dependency paths and isolated names under Tf086LocalProof.
The mathematical proofs and original notices are preserved.
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/

namespace Tf086LocalProof

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal Convolution

noncomputable section
namespace TF086c



abbrev X := ℝ
abbrev μ : Measure (X × X) := (volume : Measure X).prod volume
def K (x : ℝ) : ℝ := Real.exp (-(3/2)*|x|) / (1 - Real.exp (-2*|x|))
theorem K_nonneg (x : ℝ) : 0 ≤ K x := by
  refine div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ?_)
  rw [Real.exp_le_one_iff]
  linarith [abs_nonneg x]

def near (h k : X → ℝ) (z : X × X) : ℝ :=
  ((h z.1-h z.2)*(k z.1-k z.2)) / (K (z.1-z.2))⁻¹
def Espace (h : X → ℝ) := MemLp h 2 volume ∧ Integrable (near h h) μ
def test (φ : X → ℝ) := (∀ k : ℕ, ContDiff ℝ k φ) ∧ HasCompactSupport φ
def band (_ _ b : ℝ) (x : X) := ‖x‖ ≤ b
def clip (k : ℕ) (h : X → ℝ) (x : X) : ℝ := min (k : ℝ) (max (-(k : ℝ)) (h x))

def moll (φ u : X → ℝ) : X → ℝ :=
  (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u)


theorem near_meas {h k : X → ℝ} (hh : AEStronglyMeasurable h volume)
    (hk : AEStronglyMeasurable k volume) : AEStronglyMeasurable (near h k) μ := by
  have hd : Measurable (fun z : X × X => K (z.1-z.2)) := by unfold K; fun_prop
  unfold near; simp only [div_inv_eq_mul]
  exact ((hh.comp_fst.sub hh.comp_snd).mul (hk.comp_fst.sub hk.comp_snd)).mul hd.aestronglyMeasurable
theorem near_nn (h : X → ℝ) (z : X × X) : 0 ≤ near h h z := by
  exact div_nonneg (mul_self_nonneg _) (inv_nonneg.mpr (K_nonneg _))

theorem near_bound (h k : X → ℝ) (z : X × X) {d : ℝ} (hd : 0 < d) :
    ‖near h k z‖ ≤ d⁻¹ * near h h z + d * near k k z := by
  simp only [near, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg
      (inv_nonneg.mpr (K_nonneg _)), ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (inv_nonneg.mpr (K_nonneg _))
  generalize h z.1 - h z.2 = a
  generalize k z.1 - k z.2 = b
  field_simp
  nlinarith [sq_nonneg (|a| - d * |b|), sq_abs a, sq_abs b,
    mul_nonneg (mul_nonneg hd.le (abs_nonneg a)) (abs_nonneg b),
    show (d * |b|)^2 = d^2 * b^2 by rw [mul_pow, sq_abs]]
theorem near_int {h k : X → ℝ} (hm : AEStronglyMeasurable h volume)
    (km : AEStronglyMeasurable k volume) (hh : Integrable (near h h) μ)
    (hk : Integrable (near k k) μ) : Integrable (near h k) μ := by
  refine (hh.add hk).mono' (near_meas hm km) (.of_forall fun z => ?_)
  simpa only [inv_one, one_mul, Pi.add_apply] using near_bound h k z zero_lt_one

theorem weak_aux {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {f : ℕ → Y → ℝ} {g : Y → ℝ} {e : ℕ → Y → ℝ} {M : ℝ}
    (hf : ∀ n, Integrable (f n) ν) (hg : Integrable g ν)
    (he : ∀ n, Integrable (e n) ν) (hp : ∀ n y, 0 ≤ e n y)
    (hb : ∀ n, (∫ y, e n y ∂ν) ≤ M)
    (hlim : ∀ᵐ y ∂ν, Tendsto (fun n => f n y) atTop (𝓝 (g y)))
    (hw : ∀ d : ℝ, 0 < d → ∃ w : Y → ℝ, Integrable w ν ∧
      ∀ n y, ‖f n y - g y‖ ≤ w y + d * e n y) :
    Tendsto (fun n => ∫ y, f n y ∂ν) atTop (𝓝 (∫ y, g y ∂ν)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm : 0 ≤ M := (integral_nonneg (hp 0)).trans (hb 0)
  let d := ε / 2 / (M + 1)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d * M ≤ ε / 2 := by
    apply (mul_le_mul_of_nonneg_left (show M ≤ M + 1 by linarith) hd.le).trans
    exact (div_mul_cancel₀ _ (by positivity : M + 1 ≠ 0)).le
  obtain ⟨w, hw', hwf⟩ := hw d hd
  let a := fun n y => max (‖f n y - g y‖ - d * e n y) 0
  have ha : ∀ n, AEStronglyMeasurable (a n) ν := fun n =>
    (((hf n).sub hg).norm.sub ((he n).const_mul d)).aestronglyMeasurable.sup
      aestronglyMeasurable_const
  have ha' : ∀ n, ∀ᵐ y ∂ν, ‖a n y‖ ≤ ‖w y‖ := by
    intro n
    apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_iff_le_add.mpr (hwf n y)).trans (le_abs_self _)) (abs_nonneg _)
  have lim : Tendsto (fun n => ∫ y, a n y ∂ν) atTop (𝓝 (∫ _ : Y, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖w y‖) ha hw'.norm ha' ?_
    filter_upwards [hlim] with y hy
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_norm_sub_tendsto_zero.mp hy)
      (fun n => le_max_right _ _) (fun n => max_le ?_ (norm_nonneg _))
    exact sub_le_self _ (mul_nonneg hd.le (hp n y))
  rw [integral_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [dist_eq_norm_sub, ← integral_sub (hf n) hg]
  apply (norm_integral_le_integral_norm _).trans_lt
  have ai := hw'.norm.mono' (ha n) (ha' n)
  calc
    _ ≤ ∫ y, a n y + d * e n y ∂ν := by
      apply integral_mono ((hf n).sub hg).norm (ai.add ((he n).const_mul d))
      exact fun y => sub_le_iff_le_add.mp (le_max_left _ _)
    _ = (∫ y, a n y ∂ν) + d * ∫ y, e n y ∂ν := by
      rw [integral_add ai ((he n).const_mul d), integral_const_mul]
    _ < ε := by
      change (∫ y, a n y ∂ν) < ε / 2 at hn
      linarith only [hn, (mul_le_mul_of_nonneg_left (hb n) hd.le).trans hd']


theorem mixed_near_lim {h v : X → ℝ} {u : ℕ → X → ℝ} {M : ℝ}
    (hh : Espace h)
    (hv : AEStronglyMeasurable v volume) (ev : Integrable (near v v) μ)
    (hu : ∀ n, AEStronglyMeasurable (u n) volume)
    (eu : ∀ n, Integrable (near (u n) (u n)) μ)
    (bu : ∀ n, (∫ z, near (u n) (u n) z ∂μ) ≤ M)
    (tu : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => ∫ z, near h (u n) z ∂μ) atTop (𝓝 (∫ z, near h v z ∂μ)) := by
  have hg := near_int hh.1.aestronglyMeasurable hv hh.2 ev
  apply weak_aux (f := fun n => near h (u n)) (g := near h v)
    (fun n => near_int hh.1.aestronglyMeasurable (hu n) hh.2 (eu n))
    hg eu (fun n => near_nn (u n)) bu
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae tu,
        Measure.quasiMeasurePreserving_snd.ae tu] with z hx hy

    exact ((hx.sub hy).const_mul (h z.1 - h z.2)).div_const (K (z.1-z.2))⁻¹
  · intro d hd
    refine ⟨fun z => d⁻¹ * near h h z + ‖near h v z‖,
      (hh.2.const_mul _).add hg.norm, fun n z => ?_⟩
    exact (norm_sub_le _ _).trans (by
      linarith only [near_bound h (u n) z hd])


def raw086 (r : ℝ) (x : X) := smoothTransition (2 - (2 * ‖x‖ ^ 2) / r ^ 2)

def ker086 (r : ℝ) (x : X) := raw086 r x / (∫ y, raw086 r y)

theorem raw086_diff (r : ℝ) (n : ℕ) : ContDiff ℝ n (raw086 r) := by
  exact smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul (contDiff_id.norm_sq ℝ)).div_const _))

theorem raw086_supp {r : ℝ} (hr : 0 < r) : support (raw086 r) ⊆ ball 0 r := by
  apply support_subset_iff'.mpr
  intro x hx
  rw [mem_ball_zero_iff, not_lt] at hx
  apply smoothTransition.zero_of_nonpos
  rw [sub_nonpos, le_div_iff₀ (by positivity : 0 < r ^ 2)]
  gcongr

theorem ker086_supp {r : ℝ} (hr : 0 < r) : support (ker086 r) ⊆ ball 0 r := by
  apply support_subset_iff'.mpr
  intro x hx
  rw [ker086, support_subset_iff'.mp (raw086_supp hr) x hx, zero_div]

theorem ker086_diff (r : ℝ) (n : ℕ) : ContDiff ℝ n (ker086 r) :=
  (raw086_diff r n).div_const _

theorem ker086_compact {r : ℝ} (hr : 0 < r) : HasCompactSupport (ker086 r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X) r)
    ((ker086_supp hr).trans ball_subset_closedBall)

theorem raw086_int {r : ℝ} (hr : 0 < r) :
    volume.real (closedBall (0 : X) (r/2)) ≤ ∫ x, raw086 r x := by
  have hi : Integrable (raw086 r) volume :=
    (raw086_diff r 1).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X) r)
        ((raw086_supp hr).trans ball_subset_closedBall))
  calc
    _ = ∫ _x in closedBall (0 : X) (r/2), (1:ℝ) := by simp
    _ = ∫ x in closedBall (0 : X) (r/2), raw086 r x := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro x hx
      rw [mem_closedBall_zero_iff] at hx
      symm
      apply smoothTransition.one_of_one_le
      have hc := pow_le_pow_left₀ (norm_nonneg x) hx 2
      have hd : 2 * ‖x‖ ^ 2 / r ^ 2 ≤ 1 := by
        rw [div_le_iff₀ (by positivity : 0 < r ^ 2)]
        nlinarith [sq_nonneg r]
      linarith
    _ ≤ _ := setIntegral_le_integral hi (.of_forall fun _ => smoothTransition.nonneg _)

theorem raw086_pos {r : ℝ} (hr : 0 < r) : 0 < ∫ x, raw086 r x := by
  apply lt_of_lt_of_le _ (raw086_int hr)
  exact ENNReal.toReal_pos
    (measure_closedBall_pos _ _ (by positivity : 0 < r/2)).ne' measure_closedBall_lt_top.ne

theorem ker086_integral {r : ℝ} (hr : 0 < r) : (∫ x, ker086 r x) = 1 := by
  unfold ker086
  rw [integral_div, div_self (raw086_pos hr).ne']

theorem ker086_nn {r : ℝ} (hr : 0 < r) (x : X) : 0 ≤ ker086 r x :=
  div_nonneg (smoothTransition.nonneg _) (raw086_pos hr).le

theorem ker086_bound {r : ℝ} (hr : 0 < r) (x : X) :
    ker086 r x ≤ 2 ^ Module.finrank ℝ X / volume.real (closedBall (0 : X) r) := by
  have hb : volume.real (closedBall (0 : X) r) =
      2 ^ Module.finrank ℝ X * volume.real (closedBall (0 : X) (r / 2)) := by
    rw [Measure.addHaar_real_closedBall' _ _ hr.le,
      Measure.addHaar_real_closedBall' _ _ (by positivity : 0 ≤ r / 2),
      ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hp : 0 < volume.real (closedBall (0 : X) r) :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ hr).ne' measure_closedBall_lt_top.ne
  rw [ker086, div_le_div_iff₀ (raw086_pos hr) hp]
  calc
    _ ≤ 1 * volume.real (closedBall (0 : X) r) :=
      mul_le_mul_of_nonneg_right (smoothTransition.le_one _) hp.le
    _ ≤ _ := by rw [one_mul, hb]; exact mul_le_mul_of_nonneg_left (raw086_int hr) (by positivity)


theorem ker086_band {R a b r : ℝ} {u : X → ℝ}
    (hr : 0 < r) (hra : r ≤ a/2) (hs : ∀ x, u x ≠ 0 → band R a b x)
    (x : X) (hx : moll (ker086 r) u x ≠ 0) : band R (a/2) (b + a/2) x := by
  obtain ⟨v, hv, y, hy, rfl⟩ :=
    support_convolution_subset (f := ker086 r) (g := u)
      (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ) (show x ∈ support (moll (ker086 r) u) from hx)
  have hv' := (mem_ball_zero_iff.mp (ker086_supp hr hv)).le.trans hra
  have hdist := abs_norm_sub_norm_le (v + y) y
  rw [add_sub_cancel_right] at hdist


  change ‖v+y‖ ≤ b+a/2
  linarith [(abs_le.mp hdist).2,show ‖y‖ ≤ b from hs y hy]

theorem ker086_test {R a b r : ℝ} {u : X → ℝ} (hr : 0 < r)
    (hra : r ≤ a/2) (hu : LocallyIntegrable u volume)
    (hs : ∀ x, u x ≠ 0 → band R a b x) : test (moll (ker086 r) u) := by
  have hb := ker086_band hr hra hs
  refine ⟨fun k => ?_, ?_⟩
  · exact (ker086_compact hr).contDiff_convolution_left (n := k) _ (ker086_diff r k) hu
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) (b+a/2))
    intro x hx
    exact mem_closedBall_zero_iff.mpr (hb x hx)
theorem ker086_bdd {C r : ℝ} {u : X → ℝ} (hr : 0 < r)
    (hu : LocallyIntegrable u volume) (hc : ∀ x, |u x| ≤ C) (x : X) :
    |moll (ker086 r) u x| ≤ C := by
  have hh := dist_convolution_le (x₀ := x) (z₀ := (0:ℝ))
    ((abs_nonneg _).trans (hc 0)) (ker086_supp hr) (ker086_nn hr) (ker086_integral hr)
    hu.aestronglyMeasurable (fun t _ => by simpa using hc t)
  simpa [moll] using hh

theorem ker086_ae {u : X → ℝ} {r : ℕ → ℝ} (hp : ∀ i, 0 < r i)
    (hr : Tendsto r atTop (𝓝 0)) (hu : LocallyIntegrable u volume) :
    ∀ᵐ x ∂volume, Tendsto (fun n => moll (ker086 (r n)) u x) atTop (𝓝 (u x)) := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average_norm_sub hu] with x hx
  simp only [moll, convolution_eq_swap, ContinuousLinearMap.lsmul_apply]
  have hr' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hr, Eventually.of_forall hp⟩
  have ht := (hx.comp (Besicovitch.tendsto_filterAt volume x)).comp hr'
  apply tendsto_integral_smul_of_tendsto_average_norm_sub (2 ^ Module.finrank ℝ X) ht
  · filter_upwards with i using hu.integrableOn_isCompact (isCompact_closedBall _ _)
  · apply tendsto_const_nhds.congr (fun i => ?_)
    rw [← integral_neg_eq_self]
    simp only [sub_neg_eq_add, integral_add_left_eq_self, ker086_integral (hp i)]
  · filter_upwards with i
    intro t ht
    have hb : x - t ∈ ball (0 : X) (r i) := ker086_supp (hp i) ht
    simpa [dist_eq_norm_sub'] using (mem_ball_zero_iff.mp hb).le
  · filter_upwards with i hi
    rw [abs_of_nonneg (ker086_nn (hp i) _), Measure.addHaar_real_closedBall_center]
    exact ker086_bound (hp i) _

theorem moll_seq {R a b C : ℝ} {u : X → ℝ} (ha : 0 < a)
    (hu : LocallyIntegrable u volume) (hc : ∀ x, |u x| ≤ C)
    (hs : ∀ x, u x ≠ 0 → band R a b x) :
    ∃ φ : ℕ → X → ℝ, (∀ n, Continuous (φ n)) ∧ (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n x, 0 ≤ φ n x) ∧ (∀ n, (∫ x, φ n x) = 1) ∧ (∀ n, test (moll (φ n) u)) ∧
      (∀ n x, |moll (φ n) u x| ≤ C) ∧
      (∀ n x, moll (φ n) u x ≠ 0 → band R (a/2) (b+a/2) x) ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => moll (φ n) u x) atTop (𝓝 (u x))) := by
  let r : ℕ → ℝ := fun n => (a/2) * (1 / ((n : ℝ) + 1))
  have hp (n : ℕ) : 0 < r n := by unfold r; positivity
  have hb (n : ℕ) : r n ≤ a/2 := by
    apply mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ a/2)
    exact div_le_self (by norm_num) (by simp)
  have hlim : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (a/2)
  exact ⟨fun n => ker086 (r n), fun n => (ker086_diff _ 1).continuous,
    fun n => ker086_compact (hp n), fun n => ker086_nn (hp n),
    fun n => ker086_integral (hp n), fun n => ker086_test (hp n) (hb n) hu hs,
    fun n => ker086_bdd (hp n) hu hc, fun n => ker086_band (hp n) (hb n) hs,
    ker086_ae hp hlim hu⟩

theorem square_moll_aux {w v : X → ℝ} {a : ℝ}
    (hw : Integrable w volume) (hp : ∀ y, 0 ≤ w y) (hn : (∫ y, w y) = 1)
    (hv : Integrable (fun y => w y * v y) volume)
    (ha : 0 ≤ a) (he : Integrable (fun y => w y * (v y * v y / a)) volume) :
    (∫ y, w y * v y) * (∫ y, w y * v y) / a ≤ ∫ y, w y * (v y * v y / a) := by
  let m := ∫ y, w y * v y
  calc
    _ = ∫ y, ((2 * m) * (w y * v y) - (m * m) * w y) / a := by
      rw [integral_div, integral_sub (hv.const_mul _) (hw.const_mul _),
        integral_const_mul, integral_const_mul, hn]
      unfold m
      ring
    _ ≤ _ := by
      refine integral_mono (((hv.const_mul _).sub (hw.const_mul _)).div_const a) he ?_
      intro y
      change ((2 * m) * (w y * v y) - (m * m) * w y) / a ≤ w y * (v y * v y / a)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg (hp y) (sq_nonneg (v y - m))]) ha

theorem moll_near {φ : X → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hp : ∀ x, 0 ≤ φ x) (hn : (∫ x, φ x) = 1) {u : X → ℝ} (hu : LocallyIntegrable u volume)
    (hE : Integrable (near u u) μ) :
    Integrable (near (moll φ u) (moll φ u)) μ ∧
    (∫ z, near (moll φ u) (moll φ u) z ∂μ) ≤ ∫ z, near u u z ∂μ := by
  have hw : Integrable φ volume := hφ.integrable_of_hasCompactSupport hc
  have hP : MeasurePreserving (fun p : X × (X × X) => (p.1, p.2 - (p.1,p.1)))
      (volume.prod μ) (volume.prod μ) := by
    exact MeasurePreserving.skew_product (g := fun y z => z - (y,y))
      (MeasurePreserving.id volume) (by unfold uncurry; fun_prop)
      (.of_forall fun y => map_sub_right_eq_self μ (y,y))
  let B := fun (y : X) (z : X × X) => φ y * near u u (z - (y,y))
  have hB : Integrable (uncurry B) (volume.prod μ) :=
    hP.integrable_comp_of_integrable (hw.mul_prod hE)
  have hmoll : Continuous (moll φ u) :=
    hc.continuous_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) hφ hu
  have hi (x : X) : Integrable (fun y => φ y * u (x-y)) volume :=
    hc.convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) hφ hu x
  have hj : ∀ᵐ z ∂μ, near (moll φ u) (moll φ u) z ≤ ∫ y, B y z := by
    filter_upwards [hB.prod_left_ae] with z hz
    change Integrable (fun y => B y z) volume at hz


    simp only [B, near, Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right] at hz ⊢
    have hd : Integrable (fun y => φ y * (u (z.1 - y) - u (z.2 - y))) volume := by
      simp_rw [mul_sub]
      exact (hi _).sub (hi _)
    have he : moll φ u z.1 - moll φ u z.2 = ∫ y, φ y * (u (z.1-y) - u (z.2-y)) := by
      simp_rw [mul_sub]
      rw [integral_sub (hi _) (hi _)]
      rfl
    rw [he]
    exact square_moll_aux hw hp hn hd (inv_nonneg.mpr (K_nonneg _)) hz
  have hm : Integrable (near (moll φ u) (moll φ u)) μ := by
    refine hB.integral_prod_right.mono'
      (near_meas hmoll.aestronglyMeasurable hmoll.aestronglyMeasurable) ?_
    filter_upwards [hj] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (near_nn _ _)]
    exact hz
  refine ⟨hm, (integral_mono_ae hm hB.integral_prod_right hj).trans_eq ?_⟩
  change (∫ z, ∫ y, B y z ∂volume ∂μ) = _
  rw [← integral_integral_swap hB]
  simp only [B, integral_const_mul, integral_sub_right_eq_self, integral_mul_const, hn, one_mul]


theorem clip_lim (h : X → ℝ) (x : X) : ∀ᶠ k in atTop, clip k h x = h x := by
  obtain ⟨N, hN⟩ := exists_nat_gt |h x|
  filter_upwards [eventually_ge_atTop N] with k hk
  have hb := abs_le.mp (hN.le.trans (Nat.cast_le.mpr hk))
  rw [clip, max_eq_right hb.1, min_eq_right hb.2]

theorem clip_contract (k a b : ℝ) :
    |min k (max (-k) a) - min k (max (-k) b)| ≤ |a - b| := by
  have hx := le_abs_self (a - b)
  have hy := neg_le_abs (a - b)
  apply abs_le.mpr
  simp only [min_def, max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (a - b)]

theorem clip_properties {h : X → ℝ} (hh : Espace h) (k : ℕ) :
    AEStronglyMeasurable (clip k h) volume ∧
    Integrable (near (clip k h) (clip k h)) μ ∧
    (∫ z, near (clip k h) (clip k h) z ∂μ) ≤ (∫ z, near h h z ∂μ) ∧
    (∀ x, |clip k h x| ≤ (k : ℝ)) ∧
    (∀ x, |clip k h x| ≤ |h x|) ∧ ∀ x, 0 ≤ h x * clip k h x := by
  have hcont : Continuous (fun y : ℝ => min (k : ℝ) (max (-(k : ℝ)) y)) := by fun_prop
  have hm : AEStronglyMeasurable (clip k h) volume :=
    hcont.comp_aestronglyMeasurable hh.1.aestronglyMeasurable
  have hb (z : X × X) : near (clip k h) (clip k h) z ≤ near h h z := by


    exact div_le_div_of_nonneg_right (by
      rw [← sq, ← sq, ← sq_abs, ← sq_abs (h z.1 - h z.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (clip_contract k _ _) 2) (inv_nonneg.mpr (K_nonneg _))
  have hi : Integrable (near (clip k h) (clip k h)) μ := by
    refine hh.2.mono' (near_meas hm hm) (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (near_nn _ _)]
    exact hb z
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hbd (x : X) : |clip k h x| ≤ (k : ℝ) :=
    abs_le.mpr ⟨le_min (neg_le_self hk) (le_max_left _ _), min_le_left _ _⟩
  refine ⟨hm, hi, integral_mono hi hh.2 hb, hbd, ?_, ?_⟩

  · intro x
    simpa only [clip, max_eq_right (neg_nonpos.mpr hk), min_eq_right hk, sub_zero] using
      clip_contract k (h x) 0
  · intro x
    rcases le_total 0 (h x) with hx | hx
    · exact mul_nonneg hx (le_min hk (le_max_of_le_right hx))
    · exact mul_nonneg_of_nonpos_of_nonpos hx
        (min_le_of_right_le (max_le (neg_nonpos.mpr hk) hx))

theorem positive_pass {F : ℕ → X → ℝ} {f : X → ℝ} {L : ℝ}
    (hi : ∀ n, Integrable (F n) volume) (hf : AEStronglyMeasurable f volume)
    (hb : ∀ n x, 0 ≤ F n x ∧ F n x ≤ f x)
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hl : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 L)) :
    Integrable f volume ∧ (∫ x, f x) = L := by
  have hnorm (n : ℕ) (x : X) : ‖F n x‖ = F n x := Real.norm_of_nonneg (hb n x).1
  have hlim : Tendsto (fun n => ∫⁻ x, ‖F n x‖ₑ) atTop (𝓝 (ENNReal.ofReal L)) := by
    refine (ENNReal.tendsto_ofReal hl).congr' (Eventually.of_forall fun n => ?_)
    simpa only [hnorm] using ofReal_integral_norm_eq_lintegral_eNorm (hi n)
  have hfi : Integrable f volume := by
    refine ⟨hf, ?_⟩
    change (∫⁻ x, ‖f x‖ₑ) < ∞
    calc
      _ = ∫⁻ x, liminf (fun n => ‖F n x‖ₑ) atTop := by
        apply lintegral_congr_ae
        filter_upwards [ht] with x hx using hx.eNorm.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ‖F n x‖ₑ) atTop :=
        lintegral_liminf_le' (fun n => (hi n).aestronglyMeasurable.eNorm)
      _ = ENNReal.ofReal L := hlim.liminf_eq
      _ < ∞ := ENNReal.ofReal_lt_top
  refine ⟨hfi, tendsto_nhds_unique ?_ hl⟩
  apply tendsto_integral_of_dominated_convergence f
    (fun n => (hi n).aestronglyMeasurable) hfi _ ht
  intro n
  exact Eventually.of_forall fun x => (hnorm n x).le.trans (hb n x).2


end TF086c
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal Convolution
noncomputable section
namespace TF086c

theorem near_eq (h k : X → ℝ) (z : X × X) :
    near h k z = K (z.1 - z.2) * (h z.1-h z.2) * (k z.1-k z.2) := by
  unfold near
  rw [div_inv_eq_mul]; ring

theorem K_est (x : ℝ) : K x * |x| ^ 2 ≤ 16 * rexp (-|x|) := by
  have hx := abs_nonneg x
  rcases hx.eq_or_lt with h|h
  · simp [K, ← h]
  have hd : 0 < 1 - rexp (-2*|x|) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hb : 2 * |x| ≤ (1 + 2 * |x|) * (1 - rexp (-2 * |x|)) := by
    rw [neg_mul, Real.exp_neg]
    have hh : (1 + 2 * |x|) * (rexp (2 * |x|))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (exp_pos _)]
      linarith [Real.add_one_le_exp (2 * |x|)]
    linarith
  have hb' : |x| * (1 + 2 * |x|) ≤ 32 * rexp (|x|/2) := by
    have he := Real.add_one_le_exp (|x|/4)
    have h1 : |x| ≤ 4 * rexp (|x|/4) := by linarith
    have h2 : 1 + 2 * |x| ≤ 8 * rexp (|x|/4) := by linarith
    apply (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq
    rw [show |x|/2 = |x|/4+|x|/4 by ring, Real.exp_add]; ring
  unfold K
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  have hh := mul_le_mul_of_nonneg_left hb (mul_nonneg (exp_pos (-(3/2)*|x|)).le hx)
  have hg := mul_le_mul_of_nonneg_left hb'
    (mul_nonneg (exp_pos (-(3/2)*|x|)).le hd.le)
  rw [show rexp (-(3/2)*|x|) * (1 - rexp (-2*|x|)) * (32 * rexp (|x|/2)) =
         (32 * (1 - rexp (-2*|x|))) * (rexp (-(3/2)*|x|) * rexp (|x|/2)) by ring,
      ← Real.exp_add, show -(3/2)*|x|+|x|/2 = -|x| by ring] at hg
  linarith only [hh,hg]

theorem exp_abs_int : Integrable (fun x : ℝ => rexp (-|x|)) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · apply (integrableOn_exp_Iic 0).congr_fun _ measurableSet_Iic
    intro x hx
    simp [abs_of_nonpos (show x ≤ 0 from hx)]
  · apply (integrableOn_exp_neg_Ioi 0).congr_fun _ measurableSet_Ioi
    intro x hx
    simp [abs_of_pos (show 0 < x from hx)]

def row (v : X → ℝ) (z : X × X) := v z.1 * rexp (-|z.1-z.2|)
theorem row_int {v : X → ℝ} (hv : Integrable v volume) :
    Integrable (row v) μ := by
  have tmp := (measurePreserving_prod_sub (volume : Measure X) volume).integrable_comp_of_integrable
    (hv.mul_prod exp_abs_int)
  refine tmp.congr (ae_of_all _ fun z => ?_)
  simp only [comp_apply, row, abs_sub_comm z.2 z.1]

theorem test_energy {φ : X → ℝ} (ht : test φ) : Integrable (near φ φ) μ := by
  have hd : ContDiff ℝ 1 φ := ht.1 1
  obtain ⟨C,hC⟩ := ht.2.deriv.exists_bound_of_continuous (hd.continuous_deriv (by norm_num))
  have hl (x y : X) : |φ x - φ y| ≤ C * |x-y| :=
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => hd.differentiable (by norm_num) t) (fun t _ => hC t) (mem_univ y) (mem_univ x)
  let v := (tsupport φ).indicator (fun _ : X => 16 * C^2)
  have vi : Integrable v volume := by
    refine (integrable_indicator_iff (isClosed_tsupport φ).measurableSet).mpr ?_
    exact integrableOn_const ht.2.isCompact.measure_lt_top.ne
  have nn (x : X) : 0 ≤ v x := by unfold v; simp only [indicator]; split <;> positivity
  have mi := row_int vi
  have m := hd.continuous.aestronglyMeasurable (μ := (volume : Measure X))
  refine (mi.add mi.swap).mono' (near_meas m m) (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (near_nn _ _), near_eq, Pi.add_apply]
  simp only [row, comp_apply, Prod.fst_swap, Prod.snd_swap, abs_sub_comm z.2 z.1]
  by_cases h : φ z.1 - φ z.2 = 0
  · rw [h,mul_zero]
    exact add_nonneg (mul_nonneg (nn _) (exp_pos _).le) (mul_nonneg (nn _) (exp_pos _).le)
  have hv : 16 * C^2 ≤ v z.1 + v z.2 := by
    by_cases h1 : φ z.1 = 0
    · have h2 : φ z.2 ≠ 0 := by intro he; simp [h1,he] at h
      apply le_add_of_nonneg_of_le (nn _)
      exact (indicator_of_mem (subset_tsupport φ h2) (fun _ => 16 * C^2)).symm.le
    · apply le_add_of_le_of_nonneg _ (nn _)
      exact (indicator_of_mem (subset_tsupport φ h1) (fun _ => 16 * C^2)).symm.le
  rw [mul_assoc, ← sq, ← sq_abs, ← add_mul]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hl z.1 z.2) 2) (K_nonneg _)).trans
  rw [mul_pow, mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (K_est _) (sq_nonneg C)).trans
  rw [← mul_assoc, mul_comm _ (16:ℝ)]
  exact mul_le_mul_of_nonneg_right hv (exp_pos _).le
end TF086c
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal Convolution
noncomputable section
namespace TF086c

def sel (s : X → ℝ) := (∀ x, |s x| ≤ 1) ∧ (∀ x y, |s x - s y| ≤ 2 * |x-y|)

theorem sel_cont {s : X → ℝ} (hs : sel s) : Continuous s := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) ?_).continuous
  intro x y
  simpa [Real.dist_eq] using hs.2 x y

def upper (h : X → ℝ) (z : X × X) :=
  2 * near h h z + 128 * row (fun x => h x ^ 2) z

theorem upper_int {h : X → ℝ} (hh : Espace h) : Integrable (upper h) μ :=
  (hh.2.const_mul _).add ((row_int hh.1.integrable_sq).const_mul _)

theorem sel_energy {s h v : X → ℝ} (hs : sel s) (hh : Espace h)
    (hm : AEStronglyMeasurable v volume) (hb : ∀ x, |v x| ≤ |h x|)
    (hd : ∀ z, near v v z ≤ near h h z) :
    Integrable (near (s*v) (s*v)) μ ∧
    (∫ z, near (s*v) (s*v) z ∂μ) ≤ ∫ z, upper h z ∂μ := by
  have ub (z : X × X) : near (s*v) (s*v) z ≤ upper h z := by
    have h1 : |(s*v) z.1 - (s*v) z.2| ≤ |v z.1-v z.2| + |h z.1| *(2*|z.1-z.2|) := by
      rw [Pi.mul_apply, Pi.mul_apply,show s z.1 * v z.1 - s z.2 * v z.2 =
          s z.2 * (v z.1 - v z.2) + v z.1 * (s z.1 - s z.2) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (hs.1 _))
        (mul_le_mul (hb _) (hs.2 _ _) (abs_nonneg _) (abs_nonneg _))
    have hn := K_nonneg (z.1-z.2)
    rw [near_eq, mul_assoc, ← sq, ← sq_abs]
    unfold upper row
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 2) hn).trans
    have hsq (a b : ℝ) : (a + b)^2 ≤ 2*a^2+2*b^2 := by nlinarith [sq_nonneg (a-b)]
    apply (mul_le_mul_of_nonneg_left (hsq _ _) hn).trans
    rw [mul_add]
    apply add_le_add
    · rw [sq_abs, mul_left_comm, sq, ← mul_assoc (K _) _ _, ← near_eq v v z]
      exact mul_le_mul_of_nonneg_left (hd _) (by norm_num)
    · rw [mul_pow,sq_abs,mul_pow]
      linarith only [mul_le_mul_of_nonneg_left (K_est (z.1-z.2)) (sq_nonneg (h z.1))]
  have m := (sel_cont hs).aestronglyMeasurable.mul hm
  have hi := (upper_int hh).mono' (near_meas m m) (Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (near_nn _ _)]; exact ub z)
  exact ⟨hi,integral_mono hi (upper_int hh) ub⟩

def cut (n : ℕ) (x : X) := min 1 (max 0 ((n:ℝ) - |x|))
def stage (h : X → ℝ) (n : ℕ) := cut n * clip n h

theorem cut_range (n : ℕ) (x : X) : 0 ≤ cut n x ∧ cut n x ≤ 1 := by
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem cut_diff (n : ℕ) (x y : X) : |cut n x - cut n y| ≤ |x-y| := by
  have hx := abs_le.mp (abs_abs_sub_abs_le_abs_sub x y)
  unfold cut
  apply abs_le.mpr
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (x-y)]

theorem cut_sel {s : X → ℝ} (hs : ∀ x, |s x| ≤ 1)
    (hd : ∀ x y, |s x - s y| ≤ |x-y|) (n : ℕ) : sel (s * cut n) := by
  have hc (x : X) : |cut n x| ≤ 1 := by
    rw [abs_of_nonneg (cut_range _ _).1]
    exact (cut_range _ _).2
  constructor
  · intro x
    rw [Pi.mul_apply, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hs _)).trans (hc x)
  · intro x y
    rw [Pi.mul_apply,Pi.mul_apply,show s x * cut n x - s y * cut n y =
      s y * (cut n x - cut n y) + cut n x * (s x - s y) by ring, two_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hs _)).trans (cut_diff _ _ _))
      ((mul_le_of_le_one_left (abs_nonneg _) (hc _)).trans (hd _ _))

theorem stage_lim (h : X → ℝ) (x : X) :
    ∀ᶠ n in atTop, stage h n x = h x := by
  obtain ⟨N,hN⟩ := exists_nat_gt (|x|+1)
  filter_upwards [clip_lim h x, eventually_ge_atTop N] with n hn h
  have hh := hN.trans_le (Nat.cast_le.mpr h)
  simp [stage,cut,hn,min_eq_left (show 1 ≤ max 0 ((n:ℝ)-|x|) by
    exact le_max_of_le_right (by linarith))]

theorem stage_data {h : X → ℝ} (hh : Espace h) (n : ℕ) :
    AEStronglyMeasurable (stage h n) volume ∧
    (∀ x, 0 ≤ h x * stage h n x) ∧ (∀ x, |stage h n x| ≤ |h x|) ∧
    (∀ x, |stage h n x| ≤ (n:ℝ)) ∧ (∀ x, stage h n x ≠ 0 → ‖x‖ ≤ (n:ℝ)) := by
  obtain ⟨hm,_,_,hk,hb,hp⟩ := clip_properties hh n
  have hcont : Continuous (cut n) := by unfold cut; fun_prop
  have hx (x : X) : |stage h n x| ≤ |clip n h x| := by
    rw [stage, Pi.mul_apply,abs_mul,abs_of_nonneg (cut_range _ _).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (cut_range _ _).2
  refine ⟨hcont.aestronglyMeasurable.mul hm, ?_,fun x => (hx x).trans (hb x),
    fun x => (hx x).trans (hk x), ?_⟩
  · intro x
    rw [stage,Pi.mul_apply,mul_left_comm]
    exact mul_nonneg (cut_range _ _).1 (hp _)
  · intro x hn
    by_contra! hv
    rw [Real.norm_eq_abs] at hv
    simp [stage,cut,max_eq_left (sub_nonpos.mpr hv.le)] at hn

theorem stage_energy {s h : X → ℝ} (hs : ∀ x, |s x| ≤ 1)
    (hd : ∀ x y, |s x - s y| ≤ |x-y|) (hh : Espace h) (n : ℕ) :
    Integrable (near (s * stage h n) (s * stage h n)) μ ∧
    (∫ z, near (s * stage h n) (s * stage h n) z ∂μ) ≤ ∫ z, upper h z ∂μ := by
  unfold stage
  rw [← mul_assoc]
  obtain ⟨hm,_,_,_,hb,_⟩ := clip_properties hh n
  apply sel_energy (cut_sel hs hd n) hh hm hb
  intro z
  unfold near
  refine div_le_div_of_nonneg_right ?_ (inv_nonneg.mpr (K_nonneg _))
  rw [← sq, ← sq, ← sq_abs, ← sq_abs (h z.1-h z.2)]
  exact pow_le_pow_left₀ (abs_nonneg _) (clip_contract n _ _) 2
end TF086c
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal Convolution
noncomputable section
namespace TF086c

def weak (q h : X → ℝ) := ∀ φ, test φ →
  (∫ z, near h φ z ∂μ) + (∫ x, q x*h x*φ x) = 0

def nice (q h : X → ℝ) := ∀ φ, test φ → Integrable (fun x => q x*h x*φ x) volume

theorem weak_zero {q h : X → ℝ} (hh : Espace h) (hw : weak q h) (hn : ¬ nice q h) :
    weak 0 h := by
  unfold nice at hn
  push Not at hn
  obtain ⟨ψ,tψ,bψ⟩ := hn
  have hz := hw ψ tψ
  rw [integral_undef bψ, add_zero] at hz
  intro φ tφ
  simp only [Pi.zero_apply,zero_mul,integral_zero,add_zero]
  by_cases hi : Integrable (fun x => q x*h x*φ x) volume
  · have t : test (ψ+φ) := ⟨fun k => (tψ.1 k).add (tφ.1 k), tψ.2.add tφ.2⟩
    have hi' : ¬ Integrable (fun x => q x*h x*(ψ+φ) x) volume := by
      intro hf
      apply bψ
      apply (hf.sub hi).congr
      exact .of_forall fun x => by simp only [Pi.add_apply,Pi.sub_apply]; ring
    have ht := hw _ t
    have hiw {v : X → ℝ} (tv : test v) : Integrable (near h v) μ :=
      near_int hh.1.aestronglyMeasurable (tv.1 0).continuous.aestronglyMeasurable hh.2 (test_energy tv)
    have he : near h (ψ+φ) = fun z => near h ψ z + near h φ z := by
      ext z
      simp only [Pi.add_apply,near]
      ring
    rw [integral_undef hi',add_zero,he,integral_add (hiw tψ) (hiw tφ),hz,zero_add] at ht
    exact ht
  · simpa only [integral_undef hi,add_zero] using hw φ tφ

theorem bound_test (b : ℝ) : ∃ ψ : X → ℝ, test ψ ∧ ∀ x, ‖x‖ ≤ b → ψ x = 1 := by
  let r := 2 * (|b|+1)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨raw086 r, ⟨raw086_diff r, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:X) r) ((raw086_supp hr).trans ball_subset_closedBall)⟩, ?_⟩
  intro x hx
  apply smoothTransition.one_of_one_le
  rw [le_sub_comm,div_le_iff₀ (by positivity : 0 < r^2)]
  have hb : ‖x‖ ≤ r / 2 := by unfold r; linarith [le_abs_self b]
  nlinarith [pow_le_pow_left₀ (norm_nonneg x) hb 2,sq_nonneg r]

theorem compact_sat {q h u : X → ℝ} {C b : ℝ} (hh : Espace h) (hq : AEStronglyMeasurable q volume)
    (hw : weak q h) (hn : nice q h) (hu : MemLp u 2 volume) (he : Integrable (near u u) μ)
    (hc : ∀ x, |u x| ≤ C) (hs : ∀ x, u x ≠ 0 → ‖x‖ ≤ b) :
    Integrable (fun x => q x*h x*u x) volume ∧
    (∫ z, near h u z ∂μ) + (∫ x, q x*h x*u x) = 0 := by
  have hl := hu.locallyIntegrable (by norm_num)
  obtain ⟨φ,hcφ,hsφ,hpφ,heφ,htφ,hbφ,hband,ht⟩ := moll_seq
    (R := 0) (b := b) zero_lt_one hl hc hs
  let v (n : ℕ) := moll (φ n) u
  have hv (n : ℕ) : AEStronglyMeasurable (v n) volume :=
    ((htφ n).1 0).continuous.aestronglyMeasurable
  have hev (n : ℕ) := moll_near (hcφ n) (hsφ n) (hpφ n) (heφ n) hl he
  have htL := mixed_near_lim hh hu.aestronglyMeasurable he hv
    (fun n => (hev n).1) (fun n => (hev n).2) ht
  obtain ⟨ψ,tψ,pψ⟩ := bound_test (b+1/2)
  have wd := (hn ψ tψ).norm.mul_const C
  have hm := hq.mul hh.1.aestronglyMeasurable
  have hb (w : X → ℝ) (hcw : ∀ x, |w x| ≤ C) (hsw : ∀ x, w x ≠ 0 → ‖x‖ ≤ b+1/2) :
      ∀ᵐ x ∂volume, ‖q x*h x*w x‖ ≤ ‖q x*h x*ψ x‖ * C := by
    apply Eventually.of_forall
    intro x
    by_cases hz : w x = 0
    · rw [hz,mul_zero,norm_zero]
      exact mul_nonneg (norm_nonneg _) ((abs_nonneg _).trans (hcw x))
    rw [pψ _ (hsw _ hz),mul_one,norm_mul]
    exact mul_le_mul_of_nonneg_left (hcw x) (norm_nonneg _)
  refine ⟨wd.mono' (hm.mul hu.aestronglyMeasurable) (hb u hc fun x hx => by linarith [hs x hx]),?_⟩
  have hrhs : Tendsto (fun n => ∫ x, q x*h x*v n x) atTop (𝓝 (∫ x, q x*h x*u x)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => hm.mul (hv n)) wd
      (fun n => hb (v n) (hbφ n) (hband n)) ?_
    filter_upwards [ht] with x hx using hx.const_mul _
  exact tendsto_nhds_unique (htL.add hrhs)
    (tendsto_const_nhds.congr (fun n => (hw (v n) (htφ n)).symm))
end TF086c
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal Convolution
noncomputable section
namespace TF086c

theorem stage_tendsto {s h q : X → ℝ} (hh : Espace h) (hq : AEStronglyMeasurable q volume)
    (hw : weak q h) (hn : nice q h) (hs : ∀ x, |s x| ≤ 1)
    (hd : ∀ x y, |s x - s y| ≤ |x-y|) :
    (∀ n, Integrable (fun x => q x*h x*(s x * stage h n x)) volume) ∧
    Tendsto (fun n => ∫ x, q x*h x*(s x * stage h n x)) atTop
      (𝓝 (-(∫ z, near h (s*h) z ∂μ))) := by
  have hs' : sel s := ⟨hs, fun x y => by linarith [hd x y,abs_nonneg (x-y)]⟩
  have sm := (sel_cont hs').aestronglyMeasurable (μ := (volume : Measure X))
  have hm (n : ℕ) := sm.mul (stage_data hh n).1
  have he := stage_energy hs hd hh
  have hlim := mixed_near_lim hh (sm.mul hh.1.aestronglyMeasurable)
    (sel_energy hs' hh hh.1.aestronglyMeasurable (fun _ => le_rfl) (fun _ => le_rfl)).1
    hm (fun n => (he n).1) (fun n => (he n).2)
    (Eventually.of_forall fun x => tendsto_const_nhds.congr'
      ((stage_lim h x).mono fun _ he => congrArg (s x * ·) he.symm))
  have sat (n : ℕ) : Integrable (fun x => q x*h x*(s x*stage h n x)) volume ∧
      (∫ z, near h (s * stage h n) z ∂μ) + (∫ x, q x*h x*(s x*stage h n x)) = 0 := by
    obtain ⟨_,_,hb,hk,hc⟩ := stage_data hh n
    have ha (x : X) : |(s * stage h n) x| ≤ |stage h n x| := by
      rw [Pi.mul_apply, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hs _)
    refine compact_sat (u := s * stage h n) (C := (n:ℝ)) (b := (n:ℝ))
      hh hq hw hn (hh.1.norm.mono' (hm n) (.of_forall fun x => (ha x).trans (hb x)))
      (he n).1 (fun x => (ha x).trans (hk x)) ?_
    intro x hx
    exact hc x fun he => hx (by simp [he])
  exact ⟨fun n => (sat n).1, hlim.neg.congr (fun n => by linarith only [(sat n).2])⟩

theorem product_bounds {h : X → ℝ} (hh : Espace h) (n : ℕ) (x : X) :
    0 ≤ h x * stage h n x ∧ h x * stage h n x ≤ (h x)^2 := by
  refine ⟨(stage_data hh n).2.1 x, (le_abs_self _).trans ?_⟩
  rw [abs_mul,← sq_abs (h x), sq]
  exact mul_le_mul_of_nonneg_left ((stage_data hh n).2.2.1 x) (abs_nonneg _)

theorem shifted {s h q : X → ℝ} {C : ℝ} (hh : Espace h) (hq : AEStronglyMeasurable q volume)
    (hw : weak q h) (hn : nice q h) (hs : ∀ x, |s x| ≤ 1)
    (hd : ∀ x y, |s x - s y| ≤ |x-y|) (hsign : ∀ x, |q x| ≤ q x*s x + C) :
    Integrable (fun x => |q x| * (h x)^2) volume := by
  have hs' : sel s := ⟨hs, fun x y => by linarith [hd x y,abs_nonneg (x-y)]⟩
  have sm := (sel_cont hs').aestronglyMeasurable (μ := (volume : Measure X))
  obtain ⟨hi,hl⟩ := stage_tendsto hh hq hw hn hs hd
  have hm (n : ℕ) := hh.1.aestronglyMeasurable.mul (stage_data hh n).1
  have hb (n : ℕ) : ∀ᵐ x ∂volume, ‖h x * stage h n x‖ ≤ (h x)^2 :=
    .of_forall fun x => by
      rw [Real.norm_of_nonneg (product_bounds hh n x).1]
      exact (product_bounds hh n x).2
  have hi' (n : ℕ) : Integrable (fun x => h x * stage h n x) volume := hh.1.integrable_sq.mono' (hm n) (hb n)
  have ht : Tendsto (fun n => ∫ x, h x*stage h n x) atTop (𝓝 (∫ x, (h x)^2)) := by
    refine tendsto_integral_of_dominated_convergence _ hm hh.1.integrable_sq hb ?_
    exact .of_forall fun x => tendsto_const_nhds.congr' ((stage_lim h x).mono
      fun n hne => by simp only [hne,sq])
  let F (n : ℕ) (x : X) := (q x*s x + C) * (h x*stage h n x)
  let f (x : X) := (q x*s x + C) * (h x)^2
  have he (n : ℕ) : F n = fun x => q x*h x*(s x*stage h n x) + C*(h x*stage h n x) := by
    funext x; unfold F; ring
  have hiF (n : ℕ) : Integrable (F n) volume := by
    rw [he]; exact (hi n).add ((hi' n).const_mul C)
  have hf : AEStronglyMeasurable f volume :=
    ((hq.mul sm).add aestronglyMeasurable_const).mul hh.1.integrable_sq.aestronglyMeasurable
  have hlim : Tendsto (fun n => ∫ x, F n x) atTop
      (𝓝 (-(∫ z, near h (s*h) z ∂μ) + C*(∫ x, (h x)^2))) := by
    refine (hl.add (ht.const_mul C)).congr (fun n => ?_)
    rw [he,integral_add (hi n) ((hi' n).const_mul C), integral_const_mul]
  have hib (n : ℕ) (x : X) : 0 ≤ F n x ∧ F n x ≤ f x := by
    have hp := (abs_nonneg _).trans (hsign x)
    exact ⟨mul_nonneg hp (product_bounds hh n x).1,
      mul_le_mul_of_nonneg_left (product_bounds hh n x).2 hp⟩
  have hiL : Integrable f volume :=
    (positive_pass hiF hf hib (.of_forall fun x =>
      tendsto_const_nhds.congr' ((stage_lim h x).mono fun n hne => by
        simp only [f,F,hne,sq])) hlim).1
  refine hiL.mono' (hq.norm.mul hh.1.integrable_sq.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hsign _) (sq_nonneg _)
end TF086c
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal Convolution
noncomputable section
namespace TF086c

theorem zero_pair {h : X → ℝ} (x y : X) (hxy : near h h (x,y) = 0) : h y = h x := by
  by_cases he : x = y
  · exact congrArg h he.symm
  have hp : 0 < K (x-y) := by
    apply div_pos (Real.exp_pos _)
    rw [sub_pos,Real.exp_lt_one_iff]
    have hne := abs_pos.mpr (sub_ne_zero.mpr he)
    linarith
  rw [near_eq] at hxy
  change K (x-y) * (h x-h y) * (h x-h y) = 0 at hxy
  simp only [mul_eq_zero,hp.ne',false_or,or_self] at hxy
  exact (sub_eq_zero.mp hxy).symm

theorem zero_const {h : X → ℝ} {r : ℝ} (hh : MemLp h 2 volume)
    (hc : h =ᵐ[volume] fun _ => r) : h =ᵐ[volume] 0 := by
  have hi : Integrable (fun _ : X => r ^ 2) volume := by
    apply hh.integrable_sq.congr
    filter_upwards [hc] with y hy using congrArg (fun z : ℝ => z^2) hy
  have hz : r ^ 2 = 0 := (integrable_const_iff.mp hi).resolve_right (fun hf =>
    (measure_lt_top (volume : Measure ℝ) univ).ne Real.volume_univ)
  exact hc.trans (.of_forall fun _ => sq_eq_zero_iff.mp hz)

theorem zero_self {h : X → ℝ} (hh : Espace h) (he : (∫ z, near h h z ∂μ) = 0) :
    h =ᵐ[volume] 0 := by
  have hz : near h h =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg (f := near h h) (μ := μ) (near_nn h) hh.2).mp he
  have hz' : ∀ᵐ x : X ∂volume, ∀ᵐ y : X ∂volume, near h h (x,y) = 0 :=
    Measure.ae_ae_of_ae_prod (μ := (volume : Measure X)) (ν := (volume : Measure X))
      (p := fun z => near h h z = 0) hz
  obtain ⟨x,hx⟩ := hz'.exists
  exact zero_const (r := h x) hh.1 (hx.mono fun y hy => zero_pair x y hy)
end TF086c
end
end

section
open MeasureTheory Filter Set Real Metric
noncomputable section
namespace TF086c

theorem profile_nn086 {f : EuclideanSpace ℝ (Fin 3) → ℝ} {fr : ℝ → ℝ}
    (hn : ∀ᵐ x ∂volume, 0 ≤ f x) (hr : ∀ᵐ x ∂volume, f x = fr ‖x‖)
    (hm : AntitoneOn fr (Set.Ioi 0)) {r : ℝ} (hp : 0 < r) : 0 ≤ fr r := by
  by_contra! hneg
  obtain ⟨z,hz⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) (by positivity : 0 ≤ r+1)
  have ho : IsOpen {x : EuclideanSpace ℝ (Fin 3) | r < ‖x‖} :=
    isOpen_lt continuous_const continuous_norm
  have hpos := ho.measure_pos volume ⟨z,show r < ‖z‖ by linarith⟩
  apply hpos.ne'
  refine measure_mono_null ?_ (ae_iff.mp (hn.and hr))
  intro x hx
  change r < ‖x‖ at hx
  rintro ⟨hnx,hrx⟩
  have := hm (mem_Ioi.mpr hp) (mem_Ioi.mpr (hp.trans hx)) hx.le
  linarith

theorem profile_bound086 {f : EuclideanSpace ℝ (Fin 3) → ℝ} {fr : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hb : (∫ x, (f x)^2) = 1)
    (hr : ∀ᵐ x ∂volume, f x = fr ‖x‖) (hm : AntitoneOn fr (Set.Ioi 0))
    {t : ℝ} (hp : 0 < fr (Real.exp t)) :
    3*t + Real.log (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) +
      2*Real.log (fr (Real.exp t)) ≤ 0 := by
  let B := closedBall (0 : EuclideanSpace ℝ (Fin 3)) (Real.exp t)
  have hne : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume, x ≠ 0 := by simp [ae_iff]
  have hI : volume.real B * fr (Real.exp t)^2 ≤ 1 := by
    calc
      _ = ∫ _x in B, fr (Real.exp t)^2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in B, (f x)^2 := by
        apply integral_mono_ae (integrableOn_const (s := B) (by exact measure_closedBall_lt_top.ne))
          hf.integrable_sq.integrableOn
        filter_upwards [ae_restrict_of_ae hr, ae_restrict_of_ae hne,
          ae_restrict_mem (show MeasurableSet B from measurableSet_closedBall)] with x hx h0 hB
        rw [hx]
        exact pow_le_pow_left₀ hp.le (hm (mem_Ioi.mpr (norm_pos_iff.mpr h0))
          (mem_Ioi.mpr (Real.exp_pos t)) (mem_closedBall_zero_iff.mp hB)) 2
      _ ≤ ∫ x, (f x)^2 := setIntegral_le_integral hf.integrable_sq (.of_forall fun x => sq_nonneg _)
      _ = 1 := hb
  unfold B at hI
  rw [Measure.addHaar_real_closedBall' _ _ (Real.exp_pos t).le, finrank_euclideanSpace_fin] at hI
  have hv : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hl := Real.log_nonpos (by positivity) hI
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hv.ne',
    Real.log_pow, Real.log_exp, Real.log_pow] at hl
  norm_num at hl
  exact hl

theorem sign_switch086 {P : ℝ → ℝ} {L D T : ℝ}
    (hlo : ∀ t, L ≤ P t ∨ P t = D - 2*t)
    (htail : ∀ t, T ≤ t → P t = D - 2*t) :
    ∃ (s : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ t, |s t| ≤ 1) ∧
      (∀ x y, |s x - s y| ≤ |x-y|) ∧ ∀ t, |P t| ≤ P t * s t + C := by
  let s := fun t : ℝ => max (-max (t-T-1) (-1)) (-1)
  let K := |D-2*T| + 4 + |L|
  have hK : 0 ≤ K := by unfold K; positivity
  have h1 (t : ℝ) : |s t| ≤ 1 := by
    apply abs_le.mpr
    exact ⟨le_max_right _ _,max_le (by linarith [le_max_right (t-T-1) (-1)]) (by norm_num)⟩
  refine ⟨s,2*K,by positivity,h1,?_,?_⟩
  · intro x y
    unfold s
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [neg_sub_neg, abs_sub_comm]
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  · intro t
    have hu : D-2*T ≤ K := by unfold K; linarith [le_abs_self (D-2*T),abs_nonneg L]
    have hd : -K ≤ D-2*T-4 := by unfold K; linarith [neg_le_abs (D-2*T),abs_nonneg L]
    by_cases h : t ≤ T
    · have hst : s t = 1 := by
        unfold s
        rw [max_eq_right (show t-T-1 ≤ -1 by linarith)]
        norm_num
      have hlow : -K ≤ P t := by
        rcases hlo t with hl | he
        · unfold K
          linarith [neg_le_abs L, abs_nonneg (D-2*T)]
        · linarith
      rw [hst, mul_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have he := htail t (not_le.mp h).le
    by_cases h' : T+2 ≤ t
    · have hst : s t = -1 := by
        unfold s
        rw [max_eq_right (show -max (t-T-1) (-1) ≤ -1 by
          linarith [le_max_left (t-T-1) (-1)])]
      rw [hst]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hp : |P t| ≤ K := abs_le.mpr ⟨by linarith,by linarith⟩
    have hm : |P t * s t| ≤ K := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (h1 t) (abs_nonneg _)).trans (by simpa)
    linarith [(abs_le.mp hm).1]

theorem sign_pot {τ A c : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {fr : ℝ → ℝ}
    (ht : 0 < τ) (hf : MemLp f 2 volume) (hn : ∀ᵐ x ∂volume, 0 ≤ f x)
    (hb : (∫ x, (f x)^2) = 1) (hr : ∀ᵐ x ∂volume, f x = fr ‖x‖)
    (hm : AntitoneOn fr (Set.Ioi 0)) :
    let lf := fun t : ℝ => Real.log (fr (Real.exp t))
    let pot := fun t : ℝ => c-2*t + 2*(A-(2/3)*(lf t+1)+(τ/2)*((lf t)^2+3*lf t+1))
    Measurable pot ∧ ∃ (s : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ t, |s t| ≤ 1) ∧
      (∀ x y, |s x - s y| ≤ |x-y|) ∧ ∀ t, |pot t| ≤ pot t * s t + C := by
  intro lf pot
  have hg : Antitone (fun t => fr (Real.exp t)) := by
    intro x y h
    exact hm (mem_Ioi.mpr (Real.exp_pos x)) (mem_Ioi.mpr (Real.exp_pos y))
      (Real.exp_le_exp.mpr h)
  have hnn (t : ℝ) : 0 ≤ fr (Real.exp t) := profile_nn086 hn hr hm (Real.exp_pos t)
  constructor
  · have hlf : Measurable lf := hg.measurable.log
    unfold pot
    fun_prop
  let V := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let L := c+2*A-4/3-5*τ/4+2/3*Real.log V
  let D := c+2*A-4/3+τ
  have hp (t : ℝ) (h : 0 < fr (Real.exp t)) : L ≤ pot t := by
    have hq : 3*t + Real.log V + 2*lf t ≤ 0 := profile_bound086 hf hb hr hm h
    have hs := mul_nonneg ht.le (sq_nonneg (lf t + 3/2))
    dsimp only [L,pot]
    linarith only [hq,hs]
  have hz (t : ℝ) (h : fr (Real.exp t) = 0) : pot t = D-2*t := by
    simp only [pot,lf,D,h,Real.log_zero]
    ring
  by_cases he : ∃ T : ℝ, fr (Real.exp T) = 0
  · obtain ⟨T,hT⟩ := he
    apply sign_switch086 (P := pot) (L := L) (D := D) (T := T)
    · intro t
      rcases (hnn t).eq_or_lt with h | h
      · exact Or.inr (hz t h.symm)
      · exact Or.inl (hp t h)
    · intro t ht'
      exact hz t (le_antisymm ((hg ht').trans hT.le) (hnn t))
  · refine ⟨fun _ => 1, 2*|L|, by positivity, fun _ => by norm_num,
      fun x y => by simp, ?_⟩
    intro t
    have hb' := hp t (lt_of_le_of_ne (hnn t) (fun h => he ⟨t,h.symm⟩))
    rw [mul_one]
    exact abs_le.mpr ⟨by linarith [neg_le_abs L],by linarith [abs_nonneg L]⟩

end TF086c
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal Convolution
noncomputable section
namespace TF086c

theorem identity {h q : X → ℝ} (hh : Espace h) (hq : AEStronglyMeasurable q volume)
    (hw : weak q h) (hn : nice q h) (hi : Integrable (fun x => |q x| * (h x)^2) volume) :
    (∫ z, near h h z ∂μ) + (∫ x, q x * (h x)^2) = 0 := by
  obtain ⟨hi',ht⟩ := stage_tendsto (s := 1) hh hq hw hn (by simp) (by simp)
  rw [one_mul] at ht
  have ht' : Tendsto (fun n => ∫ x, q x*h x*((1:X → ℝ) x * stage h n x)) atTop
      (𝓝 (∫ x, q x * (h x)^2)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (hi' n).aestronglyMeasurable)
      hi ?_ ?_
    · intro n
      refine .of_forall fun x => ?_
      rw [Pi.one_apply,one_mul,mul_assoc,Real.norm_eq_abs,abs_mul,
        abs_of_nonneg (product_bounds hh n x).1]
      exact mul_le_mul_of_nonneg_left (product_bounds hh n x).2 (abs_nonneg _)
    · exact .of_forall fun x => tendsto_const_nhds.congr' ((stage_lim h x).mono
        fun n hne => by simp only [hne, Pi.one_apply,one_mul,sq,mul_assoc])
  rw [tendsto_nhds_unique ht' ht,add_neg_cancel]

theorem weak_nice {h q : X → ℝ} (hh : Espace h) (hw : weak q h) : nice q h := by
  by_contra hn
  have hw' := weak_zero hh hw hn
  have hn' : nice 0 h := by intro φ _; simp
  have hi : Integrable (fun x => |(0:X → ℝ) x| * (h x)^2) volume := by simp
  have he := identity (q := (0:X → ℝ)) hh aestronglyMeasurable_const hw' hn' hi
  simp only [Pi.zero_apply,zero_mul,integral_zero,add_zero] at he
  have hz := zero_self hh he
  apply hn
  intro φ _
  apply (integrable_zero X ℝ volume).congr
  filter_upwards [hz] with x hx
  simp [hx]

theorem self_test {s h q : X → ℝ} {C : ℝ} (hh : Espace h) (hq : AEStronglyMeasurable q volume)
    (hw : weak q h) (hs : ∀ x, |s x| ≤ 1)
    (hd : ∀ x y, |s x - s y| ≤ |x-y|) (hsign : ∀ x, |q x| ≤ q x*s x + C) :
    Integrable (fun x => |q x| * (h x)^2) volume ∧
    (∫ z, near h h z ∂μ) + (∫ x, q x * (h x)^2) = 0 := by
  have hn := weak_nice hh hw
  have hi := shifted hh hq hw hn hs hd hsign
  exact ⟨hi,identity hh hq hw hn hi⟩
end TF086c
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
open Polynomial Polynomial.Chebyshev
namespace DotSpherical
/-- The degree-n Chebyshev polynomials of the second kind, n ≥ 0. -/
def USeq : Polynomial.Sequence ℝ :=
  ⟨fun n => U ℝ (n : ℤ), fun n => degree_U_natCast ℝ n⟩

theorem USeq_span : Submodule.span ℝ (Set.range USeq) = ⊤ := by
  apply USeq.span
  intro n
  rw [isUnit_iff_ne_zero]
  exact leadingCoeff_ne_zero.mpr (USeq.ne_zero n)

private theorem polynomial_pairing {μ : Measure ℝ} {f z : ℝ → ℝ}
    (hf : Integrable f μ) (hz : Continuous z)
    (he : ∀ᵐ x ∂μ, z x ∈ Icc (-1) 1)
    (p : ℝ[X]) : Integrable (fun x => p.eval (z x) * f x) μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    p.continuous.continuousOn
  exact hf.bdd_mul (p.continuous.comp hz).aestronglyMeasurable (he.mono fun _ hx => hC _ hx)

theorem U_all_polynomial {μ : Measure ℝ} {f z : ℝ → ℝ}
    (hf : Integrable f μ) (hz : Continuous z)
    (he : ∀ᵐ x ∂μ, z x ∈ Icc (-1) 1)
    (hU : ∀ n : ℕ, (∫ x, (U ℝ n).eval (z x) * f x ∂μ) = 0)
    (p : ℝ[X]) : (∫ x, p.eval (z x) * f x ∂μ) = 0 := by
  have hp : p ∈ Submodule.span ℝ (Set.range USeq) := by rw [USeq_span]; exact Submodule.mem_top
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨n, rfl⟩ := hq
    exact hU n
  | zero => simp
  | add q r _ _ hq hr =>
    simp only [eval_add, add_mul]
    rw [integral_add (polynomial_pairing hf hz he q) (polynomial_pairing hf hz he r), hq, hr, add_zero]
  | smul a q _ hq =>
    simp only [eval_smul, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, hq, mul_zero]

/-- A measure-theoretic completeness statement, valid even for L¹ pairings.
The coordinate z can be identity, cosine, or any continuous coordinate with
a continuous inverse on the support of the measure. -/
theorem U_complete_coord {μ : Measure ℝ} {f z v : ℝ → ℝ}
    (hf : Integrable f μ) (hz : Continuous z) (hv : Continuous v)
    (he : ∀ᵐ x ∂μ, z x ∈ Icc (-1) 1 ∧ v (z x) = x)
    (hU : ∀ n : ℕ, (∫ x, (U ℝ n).eval (z x) * f x ∂μ) = 0) :
    f =ᵐ[μ] (fun _ => 0) := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg hs
  have he' := he.mono (fun _ hx => hx.1)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hg.continuous
  have hi : Integrable (fun x => g x * f x) μ :=
    hf.bdd_mul hg.continuous.aestronglyMeasurable (.of_forall hC)
  simp only [smul_eq_mul]
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  let m := ∫ x, ‖f x‖ ∂μ
  have hm : 0 ≤ m := integral_nonneg (fun _ => norm_nonneg _)
  let δ := ε / (m+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (g ∘ v)
    (hg.continuous.comp hv).continuousOn δ hδ
  have hb : ‖∫ x, g x * f x - p.eval (z x) * f x ∂μ‖ ≤ ∫ x, δ * ‖f x‖ ∂μ := by
    apply norm_integral_le_of_norm_le (hf.norm.const_mul _)
    filter_upwards [he] with x hx
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, abs_sub_comm]
    have h := hp _ hx.1
    rw [Function.comp_apply, hx.2] at h
    exact mul_le_mul_of_nonneg_right h.le (norm_nonneg _)
  rw [integral_sub hi (polynomial_pairing hf hz he' p), U_all_polynomial hf hz he' hU p,
    sub_zero, integral_const_mul] at hb
  apply hb.trans
  rw [zero_add]
  exact (mul_le_mul_of_nonneg_left (show m ≤ m + 1 by linarith) hδ.le).trans_eq
    (div_mul_cancel₀ _ (by positivity : m+1 ≠ 0))

theorem U_complete {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ)
    (he : ∀ᵐ x ∂μ, x ∈ Icc (-1) 1)
    (hU : ∀ n : ℕ, (∫ x, (U ℝ n).eval x * f x ∂μ) = 0) :
    f =ᵐ[μ] (fun _ => 0) :=
  U_complete_coord hf continuous_id continuous_id (he.mono fun _ hx => ⟨hx, rfl⟩) hU

theorem U_complete_angle {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ)
    (he : ∀ᵐ θ ∂μ, θ ∈ Icc 0 Real.pi)
    (hU : ∀ n : ℕ, (∫ θ, (U ℝ n).eval (Real.cos θ) * f θ ∂μ) = 0) :
    f =ᵐ[μ] (fun _ => 0) :=
  U_complete_coord hf Real.continuous_cos Real.continuous_arccos (he.mono fun θ hθ =>
    ⟨⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩, Real.arccos_cos hθ.1 hθ.2⟩) hU

abbrev angVol : Measure ℝ := volume.restrict (Ioo (0:ℝ) Real.pi)
def uMode (n : ℕ) (θ : ℝ) := (U ℝ n).eval (Real.cos θ)
def uCoeff (f : ℝ → ℝ) (n : ℕ) := ∫ θ, uMode n θ * (f θ * Real.sin θ ^ 2) ∂angVol

theorem uMode_sin (n : ℕ) (θ : ℝ) :
    uMode n θ * Real.sin θ = Real.sin (((n:ℝ) + 1) * θ) := by
  rw [uMode, U_real_cos, Int.cast_natCast]

theorem uMode_ratio (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    uMode n θ = Real.sin (((n:ℝ) + 1) * θ) / Real.sin θ :=
  (eq_div_iff (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne').mpr (uMode_sin n θ)

private theorem cos_integral (n : ℤ) :
    (∫ θ, Real.cos ((n:ℝ) * θ) ∂angVol) = if n = 0 then Real.pi else 0 := by
  unfold angVol
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  by_cases hn : n = 0
  · simp [hn]
  rw [ite_eq_right hn, intervalIntegral.integral_comp_mul_left Real.cos
    (Int.cast_ne_zero.mpr hn), integral_cos, Real.sin_int_mul_pi]
  simp

private theorem ang_cont_int {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f angVol :=
  (hf.continuousOn.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self

theorem uMode_cont (n : ℕ) : Continuous (uMode n) :=
  (U ℝ n).continuous.comp Real.continuous_cos

theorem uMode_orthogonal (n m : ℕ) :
    uCoeff (uMode m) n = if n = m then Real.pi / 2 else 0 := by
  let a : ℤ := (n : ℤ) - m
  let b : ℤ := (n : ℤ) + m + 2
  have hx (θ : ℝ) :
      uMode n θ * (uMode m θ * Real.sin θ ^ 2) =
      (Real.cos ((a:ℝ)*θ) - Real.cos ((b:ℝ)*θ)) / 2 := by
    rw [show uMode n θ * (uMode m θ * Real.sin θ ^ 2) =
      uMode n θ * Real.sin θ * (uMode m θ * Real.sin θ) by ring,
      uMode_sin, uMode_sin]
    have ha : (a:ℝ)*θ = ((n:ℝ)+1)*θ - ((m:ℝ)+1)*θ := by unfold a; push_cast; ring
    have hb : (b:ℝ)*θ = ((n:ℝ)+1)*θ + ((m:ℝ)+1)*θ := by unfold b; push_cast; ring
    rw [ha, hb, Real.cos_sub, Real.cos_add]
    ring
  have hi (k : ℤ) : Integrable (fun θ => Real.cos ((k:ℝ)*θ)) angVol :=
    ang_cont_int (by fun_prop)
  unfold uCoeff
  simp only [hx]
  rw [integral_div, integral_sub (hi a) (hi b), cos_integral, cos_integral]
  have hb : b ≠ 0 := by unfold b; omega
  have ha : a = 0 ↔ n = m := by unfold a; omega
  by_cases h : n = m <;> simp [ha, h, hb]

theorem uCoeff_complete {f : ℝ → ℝ} (hf : Integrable (fun θ => f θ * Real.sin θ ^ 2) angVol)
    (hzero : ∀ n, uCoeff f n = 0) : f =ᵐ[angVol] (fun _ => 0) := by
  have hmem : ∀ᵐ θ ∂angVol, θ ∈ Ioo 0 Real.pi := ae_restrict_mem measurableSet_Ioo
  have hh := U_complete_angle hf (hmem.mono fun _ hx => Ioo_subset_Icc_self hx) hzero
  filter_upwards [hh, hmem] with θ hθ hm
  exact (mul_eq_zero.mp hθ).resolve_right
    (pow_ne_zero _ (Real.sin_pos_of_pos_of_lt_pi hm.1 hm.2).ne')

private theorem subtract_mode {f : ℝ → ℝ}
    (hf : Integrable (fun θ => f θ * Real.sin θ ^ 2) angVol) (c : ℝ) (m : ℕ) :
    let g := fun θ => f θ - c * uMode m θ
    Integrable (fun θ => g θ * Real.sin θ ^ 2) angVol ∧
      ∀ n, uCoeff g n = uCoeff f n - c * (if n = m then Real.pi / 2 else 0) := by
  dsimp only
  constructor
  · simp only [sub_mul]
    have hi : Integrable (fun θ => c * uMode m θ * Real.sin θ ^ 2) angVol :=
      ang_cont_int ((continuous_const.mul (uMode_cont _)).mul (Real.continuous_sin.pow _))
    exact hf.sub hi
  intro n
  have hi : Integrable (fun θ => uMode n θ * (f θ * Real.sin θ ^ 2)) angVol :=
    polynomial_pairing hf Real.continuous_cos
      (.of_forall fun θ => ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩) (U ℝ n)
  have hj : Integrable (fun θ => uMode n θ * (uMode m θ * Real.sin θ ^ 2)) angVol :=
    ang_cont_int ((uMode_cont _).mul ((uMode_cont _).mul (Real.continuous_sin.pow _)))
  rw [← uMode_orthogonal]
  unfold uCoeff
  rw [← integral_const_mul, ← integral_sub hi (hj.const_mul c)]
  apply integral_congr_ae
  filter_upwards with θ
  ring

/-- The only possible modes remaining when all coefficients of degree ≥ 2
vanish are a constant and the axial coordinate. -/
theorem u_high_rigidity {f : ℝ → ℝ}
    (hf : Integrable (fun θ => f θ * Real.sin θ ^ 2) angVol)
    (hzero : ∀ n : ℕ, 2 ≤ n → uCoeff f n = 0) :
    ∀ᵐ θ ∂angVol, f θ = (uCoeff f 0) / (Real.pi / 2) +
      (2 * uCoeff f 1 / (Real.pi / 2)) * Real.cos θ := by
  let a := uCoeff f 0 / (Real.pi / 2)
  let b := uCoeff f 1 / (Real.pi / 2)
  obtain ⟨hi, he⟩ := subtract_mode hf a 0
  obtain ⟨hj, hh⟩ := subtract_mode hi b 1
  have hπ : Real.pi / 2 ≠ 0 := by positivity
  have hz := uCoeff_complete hj (by
    intro n
    rw [hh n, he n]
    rcases n with _ | n
    · simp [a, div_mul_cancel₀ _ hπ]
    rcases n with _ | n
    · simp [b, div_mul_cancel₀ _ hπ]
    · simp [hzero _ (show 2 ≤ n.succ.succ by omega)])
  filter_upwards [hz] with θ hθ
  simp only [uMode, Nat.cast_zero, Nat.cast_one, U_zero, U_one, eval_one, eval_mul, eval_ofNat,
    eval_X] at hθ
  have eq : f θ = a + 2 * b * Real.cos θ := by linarith
  rw [eq]
  unfold a b
  ring

theorem u_l2_rigidity {f : ℝ → ℝ}
    (hf : MemLp (fun θ => f θ * Real.sin θ) 2 angVol)
    (hzero : ∀ n : ℕ, 2 ≤ n → uCoeff f n = 0) :
    ∃ a b : ℝ, ∀ᵐ θ ∂angVol, f θ = a + b * Real.cos θ := by
  have hs : MemLp Real.sin 2 angVol :=
    (memLp_two_iff_integrable_sq Real.continuous_sin.aestronglyMeasurable).mpr
      (ang_cont_int (Real.continuous_sin.pow _))
  have hi : Integrable (fun θ => f θ * Real.sin θ ^ 2) angVol := by
    refine (hf.integrable_mul hs).congr (.of_forall fun θ => ?_)
    simp only [Pi.mul_apply]
    ring
  exact ⟨_, _, u_high_rigidity hi hzero⟩
end DotSpherical
end
end

section
open MeasureTheory Set
open scoped Interval

namespace DotSpherical

noncomputable def pole (r : ℝ) : ℝ := (1-r^2)/(1+r^2)
noncomputable def rim (r : ℝ) : ℝ := 2*r/(1+r^2)
noncomputable def angular (r s u : ℝ) : ℝ :=
  2*(1-pole r*pole s-rim r*rim s*u)

theorem angular_pos {r s u : ℝ} (hr : 0 < r) (hrs : r < s) (hu : u ≤ 1) :
    0 < angular r s u := by
  have hs : 0 < s := hr.trans hrs
  have hrim : 0 ≤ rim r * rim s := by unfold rim; positivity
  have hmin : angular r s 1 = 4*(s-r)^2 / ((1+r^2)*(1+s^2)) := by
    unfold angular pole rim
    field_simp
    ring
  calc
    0 < angular r s 1 := by rw [hmin]; positivity
    _ ≤ angular r s u := by
      unfold angular
      linarith [mul_le_mul_of_nonneg_left hu hrim]

private theorem endpoint {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    (angular r s 1) ^ ((-1:ℝ)/2) =
      Real.sqrt ((1+r^2)*(1+s^2)) / (2*(s-r)) ∧
    (angular r s (-1)) ^ ((-1:ℝ)/2) =
      Real.sqrt ((1+r^2)*(1+s^2)) / (2*(s+r)) := by
  have hs := hr.trans hrs
  have hp : 0 < (1+r^2)*(1+s^2) := by positivity
  have ha : angular r s 1 = (2*(s-r))^2 / ((1+r^2)*(1+s^2)) := by
    unfold angular pole rim
    field_simp
    ring
  have hb : angular r s (-1) = (2*(s+r))^2 / ((1+r^2)*(1+s^2)) := by
    unfold angular pole rim
    field_simp
    ring
  have aux (b : ℝ) (hb : 0 < b) :
      (b^2 / ((1+r^2)*(1+s^2))) ^ ((-1:ℝ)/2) =
        Real.sqrt ((1+r^2)*(1+s^2)) / b := by
    rw [show (-1:ℝ)/2 = -(1/2) by ring,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hb.le, inv_div]
  exact ⟨ha ▸ aux _ (by linarith), hb ▸ aux _ (by linarith)⟩

/-- Angular average over the two-sphere of transverse directions. Distinct
positive radii keep the whole integration interval uniformly nonsingular. -/
theorem integrate_angular {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    (∫ u in (-1:ℝ)..1, (angular r s u) ^ ((-3:ℝ)/2)) / 2 =
    ((1+r^2)*(1+s^2))*Real.sqrt ((1+r^2)*(1+s^2)) /
      (8*s*(s^2-r^2)) := by
  have hs := hr.trans hrs
  let b := rim r*rim s
  have hb : 0 < b := by dsimp [b]; unfold rim; positivity
  let primitive := fun u : ℝ => (angular r s u) ^ ((-1:ℝ)/2) / b
  have hd (u : ℝ) (hu : u ∈ uIcc (-1:ℝ) 1) :
      HasDerivAt primitive ((angular r s u) ^ ((-3:ℝ)/2)) u := by
    have hu1 : u ≤ 1 := by rw [uIcc_of_le (by norm_num)] at hu; exact hu.2
    have ha := angular_pos hr hrs hu1
    have hlin : HasDerivAt (angular r s) (-2*b) u := by
      dsimp only [angular, b]
      convert (((hasDerivAt_id u).const_mul (rim r*rim s)).const_sub
        (1-pole r*pole s)).const_mul 2 using 1
      · funext t
        unfold angular
        simp only [id_eq]
      · ring
    have h := (hlin.rpow_const (Or.inl ha.ne') (p := ((-1:ℝ)/2))).div_const b
    convert h using 1
    rw [show (-1:ℝ)/2 - 1 = -3/2 by ring]
    field_simp [hb.ne']
  have hc : ContinuousOn (fun u => (angular r s u) ^ ((-3:ℝ)/2)) (uIcc (-1:ℝ) 1) := by
    apply (show Continuous (angular r s) by unfold angular; fun_prop).continuousOn.rpow_const
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    exact Or.inl (angular_pos hr hrs hu.2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
     (hc.intervalIntegrable)]
  obtain ⟨ha, ha'⟩ := endpoint hr hrs
  dsimp [primitive, b]
  rw [ha,ha']
  unfold rim
  have hn1 : s-r ≠ 0 := (sub_pos.mpr hrs).ne'
  have hn2 : s+r ≠ 0 := (add_pos hs hr).ne'
  have hn3 : s^2-r^2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hrs) (add_pos hs hr)]
  field_simp [hr.ne',hs.ne',hn1,hn2,hn3]
  ring

noncomputable def polarWeight (r : ℝ) : ℝ := (Real.sqrt (rim r))^3

/-- Conjugation by the two stereographic half-density factors recovers the
frozen cylinder kernel, written with the ratio of the two radii. -/
theorem angular_to_cylinder {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
    ((∫ u in (-1:ℝ)..1, (angular r s u) ^ ((-3:ℝ)/2)) / 2) *
      polarWeight r * polarWeight s =
      (Real.sqrt (r/s))^3 / (1 - (r/s)^2) := by
  have hs := hr.trans hrs
  have hR : 0 < rim r := by unfold rim; positivity
  have hS : 0 < rim s := by unfold rim; positivity
  have hrs1 : r/s < 1 := (div_lt_one hs).2 hrs
  have hsep : 0 < s^2-r^2 := by nlinarith [mul_pos (sub_pos.mpr hrs) (add_pos hs hr)]
  have hd : 0 < (1+r^2)*(1+s^2) := by positivity
  rw [integrate_angular hr hrs]
  let p := Real.sqrt ((1+r^2)*(1+s^2))
  let g := Real.sqrt (r/s)
  have hp : 0 < p := Real.sqrt_pos.2 hd
  have hg : 0 < g := Real.sqrt_pos.2 (by positivity)
  have hp2 : p^2 = (1+r^2)*(1+s^2) := Real.sq_sqrt hd.le
  have hg2 : g^2 = r/s := Real.sq_sqrt (by positivity)
  have hh : p * (Real.sqrt (rim r)) * (Real.sqrt (rim s)) = 2*s*g := by
    have hh' : (p * (Real.sqrt (rim r)) * (Real.sqrt (rim s)))^2 = (2*s*g)^2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hp2, hg2,
        Real.sq_sqrt hR.le, Real.sq_sqrt hS.le]
      unfold rim
      field_simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh' with h | he
    · exact h
    · exfalso
      have hp' : 0 < p * Real.sqrt (rim r) * Real.sqrt (rim s) := by positivity
      have hg' : 0 < 2*s*g := by positivity
      linarith
  change ((1+r^2)*(1+s^2))*p / (8*s*(s^2-r^2)) *
     (Real.sqrt (rim r))^3 * (Real.sqrt (rim s))^3 = _
  rw [← hp2, show p^2*p = p^3 by ring]
  calc
    p ^ 3 / (8 * s * (s ^ 2 - r ^ 2)) * (Real.sqrt (rim r)) ^ 3 * (Real.sqrt (rim s)) ^ 3 =
        (p * Real.sqrt (rim r) * Real.sqrt (rim s))^3 / (8*s*(s^2-r^2)) := by
          rw [mul_pow, mul_pow]; ring
    _ = g^3 / (1-(r/s)^2) := by
      rw [hh]
      have hq : 1-(r/s)^2 ≠ 0 := by
        nlinarith [mul_pos (sub_pos.mpr hrs1) (show 0 < 1+r/s by positivity)]
      field_simp [hs.ne',hsep.ne',hq]
      ring

end DotSpherical
end

section
open MeasureTheory Set

namespace DotSpherical

private theorem first_integrand (θ : ℝ) :
    (1 - Real.cos θ) * (Real.sin θ)^2 / (2*Real.sin (θ/2))^3 =
      Real.sin (θ/2) * (Real.cos (θ/2))^2 := by
  have hsin : Real.sin θ = 2*Real.sin (θ/2)*Real.cos (θ/2) := by
    rw [← Real.sin_two_mul, show 2*(θ/2)=θ by ring]
  have hcos : 1-Real.cos θ = 2*(Real.sin (θ/2))^2 := by
    have h := Real.cos_two_mul (θ/2)
    rw [show 2*(θ/2)=θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (θ/2)]
  by_cases hh : Real.sin (θ/2) = 0
  · simp [hsin,hcos,hh]
  · rw [hsin,hcos]
    field_simp [hh]

/-- Exact degree-one eigenvalue integral for the probability measure on S³.
Converting this difference operator back to the two-increment cylinder
form multiplies by π, so its degree-one eigenvalue is 4/3. -/
theorem first_eigen_integral :
    (2/Real.pi) * (∫ θ in (0:ℝ)..Real.pi,
      (1 - Real.cos θ) * (Real.sin θ)^2 / (2*Real.sin (θ/2))^3) = 4/(3*Real.pi) := by
  simp only [first_integrand]
  have hd (x : ℝ) : HasDerivAt (fun θ : ℝ => (-2/3)*(Real.cos (θ/2))^3)
      (Real.sin (x/2) * (Real.cos (x/2))^2) x := by
    have h := (((((hasDerivAt_id x).div_const 2).cos).pow 3).const_mul (-2/3))
    convert h using 1
    · rfl
    · simp only [id_eq]
      norm_num
      ring
  have hi : IntervalIntegrable (fun θ : ℝ => Real.sin (θ/2)*(Real.cos (θ/2))^2)
      volume 0 Real.pi := (by fun_prop : Continuous (fun θ : ℝ =>
      Real.sin (θ/2)*(Real.cos (θ/2))^2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi, Real.cos_pi_div_two]
  norm_num
  ring

end DotSpherical
end

section
open MeasureTheory Set
open scoped Interval

namespace DotSpherical

noncomputable def an (n : ℕ) (θ : ℝ) : ℝ :=
  (1 - Real.cos (n*θ))/Real.sin (θ/2)

noncomputable def bn (n : ℕ) (θ : ℝ) : ℝ :=
  Real.cos (θ/2)^2 / Real.sin (θ/2) *
    ((n:ℝ)+1 - Real.sin (((n:ℝ)+1)*θ)/Real.sin θ)

noncomputable def A (n : ℕ) : ℝ := ∫ θ in (0:ℝ)..Real.pi, an n θ
noncomputable def B (n : ℕ) : ℝ := ∫ θ in (0:ℝ)..Real.pi, bn n θ

private lemma an_step (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) Real.pi) :
    an (n+1) θ = an n θ + 2 * Real.sin (((n:ℝ)+1/2)*θ) := by
  have hs : Real.sin (θ/2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2,Real.pi_pos])).ne'
  have hc := Real.cos_sub_cos ((n:ℝ)*θ) (((n:ℝ)+1)*θ)
  rw [show ((n:ℝ)*θ + ((n:ℝ)+1)*θ)/2 = ((n:ℝ)+1/2)*θ by ring,
    show ((n:ℝ)*θ - ((n:ℝ)+1)*θ)/2 = -(θ/2) by ring, Real.sin_neg] at hc
  unfold an
  push_cast
  field_simp
  rw [show θ * ((n:ℝ) * 2 + 1) / 2 = ((n:ℝ)+1/2)*θ by ring]
  linear_combination hc

theorem an_int (n : ℕ) : IntervalIntegrable (an n) volume 0 Real.pi := by
  induction n with
  | zero =>
    have hz : an 0 = fun _ => 0 := by funext x; simp [an]
    rw [hz]
    exact intervalIntegrable_const
  | succ n ih =>
    have hcont : Continuous (fun θ : ℝ => 2 * Real.sin (((n:ℝ)+1/2)*θ)) := by fun_prop
    apply (intervalIntegrable_congr_uIoo (f := an (n+1))
      (g := fun θ => an n θ + 2 * Real.sin (((n:ℝ)+1/2)*θ)) ?_).2
      (ih.add (hcont.intervalIntegrable _ _))
    rw [uIoo_of_le Real.pi_pos.le]
    exact fun _ ht => an_step n ht

private lemma integrate_half (n : ℕ) :
    (∫ θ in (0:ℝ)..Real.pi, 2 * Real.sin (((n:ℝ)+1/2)*θ)) = 2/((n:ℝ)+1/2) := by
  let a : ℝ := n+1/2
  have ha : a ≠ 0 := by dsimp [a]; positivity
  have hder (x : ℝ) : HasDerivAt (fun y : ℝ => -2 * Real.cos (a*y)/a)
      (2 * Real.sin (a*x)) x := by
    convert (((((hasDerivAt_id' x).const_mul a).cos).const_mul (-2)).div_const a) using 1
    simp
    field_simp
  have hc : Continuous (fun x : ℝ => 2*Real.sin (a*x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
    (hc.intervalIntegrable _ _)]
  have hcos : Real.cos (a*Real.pi) = 0 := by
    rw [show a*Real.pi = (n:ℝ)*Real.pi + Real.pi/2 by dsimp [a]; ring, add_comm, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
  rw [hcos]
  simp [a, neg_div]

theorem A_step (n : ℕ) : A (n+1) = A n + 2/((n:ℝ)+1/2) := by
  unfold A
  have hc : Continuous (fun θ : ℝ => 2*Real.sin (((n:ℝ)+1/2)*θ)) := by fun_prop
  rw [intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le (fun _ ht => an_step n ht),
    intervalIntegral.integral_add (an_int n) (hc.intervalIntegrable _ _), integrate_half]

private lemma bn_step (n : ℕ) {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) Real.pi) :
    bn (n+1) θ = bn n θ + (an (n+2) θ + an (n+1) θ - an 1 θ)/2 := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hhalf : Real.sin (θ/2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2,Real.pi_pos])).ne'
  have hsh : Real.sin θ = 2*Real.sin (θ/2)*Real.cos (θ/2) := by
    rw [← Real.sin_two_mul, show 2*(θ/2)=θ by ring]
  have hch : Real.cos θ = 2*(Real.cos (θ/2))^2-1 := by
    have h := Real.cos_two_mul (θ/2)
    rw [show 2*(θ/2)=θ by ring] at h
    linarith [Real.sin_sq_add_cos_sq (θ/2)]
  have hcosHalf : Real.cos (θ/2) ≠ 0 := by
    intro hz
    apply hsin
    simp [hsh,hz]
  have hss := Real.sin_sub_sin (((n:ℝ)+2)*θ) (((n:ℝ)+1)*θ)
  rw [show (((n:ℝ)+2)*θ + ((n:ℝ)+1)*θ)/2 = ((n:ℝ)+3/2)*θ by ring,
    show (((n:ℝ)+2)*θ - ((n:ℝ)+1)*θ)/2 = θ/2 by ring] at hss
  have hcc : Real.cos (((n:ℝ)+2)*θ)+Real.cos (((n:ℝ)+1)*θ) =
      2*Real.cos (((n:ℝ)+3/2)*θ)*Real.cos (θ/2) := by
    rw [show ((n:ℝ)+2)*θ = ((n:ℝ)+3/2)*θ + θ/2 by ring,
      show ((n:ℝ)+1)*θ = ((n:ℝ)+3/2)*θ - θ/2 by ring,
      Real.cos_add,Real.cos_sub]
    ring
  unfold bn an
  push_cast
  simp only [one_mul]
  rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring, hsh, hch]
  field_simp [hhalf,hcosHalf]
  rw [show θ*((n:ℝ)+2)=((n:ℝ)+2)*θ by ring,
    show θ*((n:ℝ)+1)=((n:ℝ)+1)*θ by ring]
  linear_combination -Real.cos (θ/2) * hss + Real.sin (θ/2)*hcc

theorem bn_int (n : ℕ) : IntervalIntegrable (bn n) volume 0 Real.pi := by
  induction n with
  | zero =>
    apply (intervalIntegrable_congr_uIoo (g := fun _ => (0:ℝ)) ?_).2 (by simp)
    rw [uIoo_of_le Real.pi_pos.le]
    intro x hx
    simp [bn, (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne']
  | succ n ih =>
    have hN := ((an_int (n+2)).add (an_int (n+1))).sub (an_int 1)
    apply (intervalIntegrable_congr_uIoo (f := bn (n+1))
      (g := fun θ => bn n θ + (an (n+2) θ + an (n+1) θ - an 1 θ)/2) ?_).2
      (ih.add (hN.div_const 2))
    rw [uIoo_of_le Real.pi_pos.le]
    exact fun _ ht => bn_step n ht

theorem B_step (n : ℕ) : B (n+1) = B n + (A (n+2)+A (n+1)-A 1)/2 := by
  unfold A B
  have hN := ((an_int (n+2)).add (an_int (n+1))).sub (an_int 1)
  rw [intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le (fun _ ht => bn_step n ht),
    intervalIntegral.integral_add (bn_int n) (hN.div_const 2), intervalIntegral.integral_div,
    intervalIntegral.integral_sub ((an_int (n+2)).add (an_int (n+1))) (an_int 1),
    intervalIntegral.integral_add (an_int (n+2)) (an_int (n+1))]

private theorem B_zero : B 0 = 0 := by
  unfold B
  rw [intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le (g := fun _ => 0)]
  · simp
  · intro x hx
    simp [bn, (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne']

/-- Eigenvalue of the S³ angular difference form, times π. Multiplication by π
is precisely the normalization expected for the cylinder bilinear form. -/
noncomputable def eigenvalue (n : ℕ) : ℝ := B n/((n:ℝ)+1)

theorem eigenvalue_formula (n : ℕ) : eigenvalue n = A (n+1) - 4 := by
  have hz : A 0 = 0 := by
    unfold A
    have he : an 0 = fun _ => 0 := by funext x; simp [an]
    rw [he]
    simp
  have h1 : A 1 = 4 := by rw [show (1:ℕ)=0+1 by decide, A_step,hz]; norm_num
  induction n with
  | zero => simp [eigenvalue,B_zero,h1]
  | succ n ih =>
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    have hn2 : (n:ℝ)+2 ≠ 0 := by positivity
    have hN : (n:ℝ)+3/2 ≠ 0 := by positivity
    have he0 : A (n+2) = A (n+1) + 2/((n:ℝ)+3/2) := by
      rw [show n+2=(n+1)+1 by omega, A_step]
      push_cast
      ring
    unfold eigenvalue at *
    rw [B_step, h1] 
    push_cast
    field_simp [hn2] 
    field_simp [hn] at ih
    have he : (A (n+2)-A (n+1))*((n:ℝ)+3/2)=2 := by
      rw [he0]
      field_simp [hN]
      ring
    rw [ih]
    nlinarith only [he]

theorem eigenvalue_gap (n : ℕ) : eigenvalue (n+1) - eigenvalue n = 2/((n:ℝ)+3/2) := by
  rw [eigenvalue_formula, eigenvalue_formula, A_step]
  push_cast
  ring

end DotSpherical
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
open Polynomial Polynomial.Chebyshev
namespace DotSpherical
abbrev AngL2 := Lp ℝ 2 angVol
def uRaw (n : ℕ) (θ : ℝ) := uMode n θ * Real.sin θ

theorem uRaw_mem (n : ℕ) : MemLp (uRaw n) 2 angVol := by
  have hc : Continuous (uRaw n) := (uMode_cont n).mul Real.continuous_sin
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  exact ((hc.pow 2).continuousOn.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self

def uVector (n : ℕ) : AngL2 := (uRaw_mem n).toLp _
def uUnit (n : ℕ) : AngL2 := (Real.sqrt (Real.pi/2))⁻¹ • uVector n

theorem uVector_inner (n : ℕ) (F : AngL2) :
    inner ℝ (uVector n) F = ∫ θ, uMode n θ * (F θ * Real.sin θ) ∂angVol := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(uRaw_mem n).coeFn_toLp] with θ hθ
  unfold uVector
  rw [Real.inner_apply, hθ, uRaw]
  ring

theorem uUnit_orthonormal : Orthonormal ℝ uUnit := by
  apply orthonormal_iff_ite.mpr
  intro n m
  have he : inner ℝ (uVector n) (uVector m) = uCoeff (uMode m) n := by
    rw [uVector_inner, uCoeff]
    apply integral_congr_ae
    filter_upwards [(uRaw_mem m).coeFn_toLp] with θ hθ
    unfold uVector
    rw [hθ, uRaw]
    ring
  unfold uUnit
  rw [inner_smul_left, inner_smul_right, he, uMode_orthogonal, RCLike.conj_to_real]
  by_cases hn : n = m
  · simp only [hn, ite_true]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    exact inv_mul_cancel₀ (by positivity)
  · simp [hn]

theorem uUnit_total : (Submodule.span ℝ (Set.range uUnit))ᗮ = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro F hF
  have he (n : ℕ) : inner ℝ (uUnit n) F = 0 :=
    (Submodule.mem_orthogonal _ _).mp hF _ (Submodule.subset_span (Set.mem_range_self n))
  have hs : MemLp Real.sin 2 angVol :=
    (memLp_two_iff_integrable_sq Real.continuous_sin.aestronglyMeasurable).mpr
      ((Real.continuous_sin.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hi : Integrable (fun θ => F θ * Real.sin θ) angVol := (Lp.memLp F).integrable_mul hs
  have hmem : ∀ᵐ θ ∂angVol, θ ∈ Ioo 0 Real.pi := ae_restrict_mem measurableSet_Ioo
  have hz := U_complete_angle hi (hmem.mono fun _ hx => Ioo_subset_Icc_self hx) (by
    intro n
    have hn := he n
    rw [uUnit, inner_smul_left, RCLike.conj_to_real, uVector_inner] at hn
    exact (mul_eq_zero.mp hn).resolve_left (by positivity))
  apply Lp.ext
  filter_upwards [hz,hmem,Lp.coeFn_zero ℝ 2 angVol] with θ hθ ht he'
  rw [he']
  exact (mul_eq_zero.mp hθ).resolve_right (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'

def uBasis : HilbertBasis ℕ ℝ AngL2 := HilbertBasis.mkOfOrthogonalEqBot uUnit_orthonormal uUnit_total

theorem u_parseval {f : ℝ → ℝ} (hf : MemLp (fun θ => f θ * Real.sin θ) 2 angVol) :
    HasSum (fun n => (uCoeff f n)^2) ((Real.pi/2) * ∫ θ, (f θ * Real.sin θ)^2 ∂angVol) := by
  let F := hf.toLp _
  have hn : inner ℝ F F = ∫ θ, (f θ * Real.sin θ)^2 ∂angVol := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with θ hθ
    unfold F
    rw [Real.inner_apply, hθ, sq]
  have hi (n : ℕ) : inner ℝ (uBasis n) F =
      (Real.sqrt (Real.pi/2))⁻¹ * (uCoeff f n) := by
    rw [uBasis, HilbertBasis.coe_mkOfOrthogonalEqBot, uUnit, inner_smul_left,
      RCLike.conj_to_real, uVector_inner]
    congr 1
    unfold uCoeff
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with θ hθ
    unfold F
    rw [hθ]
    ring
  have h := (uBasis.hasSum_inner_mul_inner F F).mul_left (Real.pi/2)
  rw [hn] at h
  refine h.congr_fun fun n => ?_
  rw [real_inner_comm (uBasis n) F, hi, ← sq, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem eigen_strict : StrictMono eigenvalue := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [← sub_pos, eigenvalue_gap]
  positivity

theorem eigen_first : eigenvalue 1 = 4/3 := by
  have he : eigenvalue 0 = 0 := by
    unfold eigenvalue B
    rw [intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le (g := fun _ => 0)]
    · simp
    · intro θ hθ
      simp [bn, (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne']
  have hx := eigenvalue_gap 0
  rw [he] at hx
  norm_num at hx
  exact hx

/-- The finite projection inequalities suffice: no a priori expansion of the
singular quadratic form, just the ordinary weighted L² Parseval identity. -/
theorem u_energy_rigidity {f : ℝ → ℝ}
    (hf : MemLp (fun θ => f θ * Real.sin θ) 2 angVol)
    (h0 : uCoeff f 0 = 0)
    (hproj : ∀ N : ℕ, (∑ n ∈ Finset.range N, eigenvalue n * (uCoeff f n)^2) ≤
      (4/3) * ((Real.pi/2) * ∫ θ, (f θ * Real.sin θ)^2 ∂angVol)) :
    ∃ b : ℝ, ∀ᵐ θ ∂angVol, f θ = b * Real.cos θ := by
  let d := fun n => (eigenvalue n - 4/3) * (uCoeff f n)^2
  have hd (n : ℕ) : 0 ≤ d n := by
    cases n with
    | zero => simp [d, h0]
    | succ n =>
      exact mul_nonneg (sub_nonneg.mpr (eigen_first ▸ eigen_strict.monotone
        (show 1 ≤ n + 1 by omega))) (sq_nonneg _)
  have hz (n : ℕ) (hn : 2 ≤ n) : uCoeff f n = 0 := by
    have hle : d n ≤ 0 := by
      let L := (Real.pi/2) * ∫ θ, (f θ * Real.sin θ)^2 ∂angVol
      have ht : Tendsto (fun N => 4/3 * L - 4/3 *
          (∑ i ∈ Finset.range N, (uCoeff f i)^2)) atTop (𝓝 (4/3 * L - 4/3 * L)) :=
        (((u_parseval hf).tendsto_sum_nat).const_mul (4/3)).const_sub _
      rw [sub_self] at ht
      apply ge_of_tendsto ht
      filter_upwards [eventually_gt_atTop n] with N hN
      have hs : d n ≤ ∑ i ∈ Finset.range N, d i :=
        Finset.single_le_sum (fun i _ => hd i) (Finset.mem_range.mpr hN)
      apply hs.trans
      unfold d
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      exact sub_le_sub (hproj N) le_rfl
    have hpos : 0 < eigenvalue n - 4/3 :=
      sub_pos.mpr (by rw [← eigen_first]; exact eigen_strict (by omega))
    exact eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp (hle.antisymm (hd n))).resolve_left hpos.ne')
  have hs : MemLp Real.sin 2 angVol :=
    (memLp_two_iff_integrable_sq Real.continuous_sin.aestronglyMeasurable).mpr
      ((Real.continuous_sin.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have hi : Integrable (fun θ => f θ * Real.sin θ ^ 2) angVol := by
    refine (hf.integrable_mul hs).congr (.of_forall fun θ => ?_)
    simp only [Pi.mul_apply]
    ring
  refine ⟨2 * uCoeff f 1 / (Real.pi / 2), ?_⟩
  simpa only [h0, zero_div, zero_add] using u_high_rigidity hi hz
end DotSpherical
end
end

section
open Polynomial Polynomial.Chebyshev MeasureTheory Set

namespace DotSpherical

private lemma eval_linear (p : Polynomial ℝ) (a b v : ℝ) :
    HasDerivAt (fun w : ℝ => p.eval (a+b*w)) (p.derivative.eval (a+b*v)*b) v := by
  let g := fun w : ℝ => a+b*w
  have hlin : HasDerivAt g b v := by
    simpa only [g,id_eq,mul_one] using ((hasDerivAt_id' v).const_mul b).const_add a
  exact (p.hasDerivAt (g v)).comp v hlin

/-- Angular addition formula after averaging the transverse direction on S²,
where the axial coordinate has uniform density 1/2 on [-1,1]. -/
theorem cone_average (n : ℕ) {α β : ℝ}
    (hα : α ∈ Ioo (0:ℝ) Real.pi) (hβ : β ∈ Ioo (0:ℝ) Real.pi) :
    (∫ v in (-1:ℝ)..1, (U ℝ (n:ℤ)).eval
      (Real.cos α*Real.cos β + Real.sin α*Real.sin β*v)) / 2 =
      (U ℝ (n:ℤ)).eval (Real.cos α) * (U ℝ (n:ℤ)).eval (Real.cos β) / ((n:ℝ)+1) := by
  let a := Real.cos α * Real.cos β
  let b := Real.sin α * Real.sin β
  let k : ℝ := n+1
  have hb : 0 < b :=
    mul_pos (Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2)
      (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2)
  have hk : 0 < k := by dsimp [k]; positivity
  let P := fun v : ℝ => (T ℝ ((n:ℤ)+1)).eval (a+b*v) / (k*b)
  have hd (v : ℝ) : HasDerivAt P ((U ℝ (n:ℤ)).eval (a+b*v)) v := by
    have h := (eval_linear (T ℝ ((n:ℤ)+1)) a b v).div_const (k*b)
    have he : (T ℝ ((n:ℤ)+1)).derivative.eval (a+b*v) * b / (k*b) =
        (U ℝ (n:ℤ)).eval (a+b*v) := by
      rw [T_derivative_eq_U, add_sub_cancel_right, eval_mul, eval_intCast]
      push_cast
      change k * _ * b / (k*b) = _
      field_simp [hk.ne',hb.ne']
    exact he ▸ h
  have hc : Continuous (fun v : ℝ => (U ℝ (n:ℤ)).eval (a+b*v)) :=
    (U ℝ (n:ℤ)).continuous.comp (by fun_prop)
  change (∫ v in (-1:ℝ)..1, (U ℝ (n:ℤ)).eval (a+b*v))/2 = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) (hc.intervalIntegrable _ _)]
  dsimp [P]
  have ha1 : a+b*1=Real.cos (α-β) := by rw [Real.cos_sub]; simp [a,b]
  have ha2 : a+b*(-1)=Real.cos (α+β) := by rw [Real.cos_add]; dsimp [a,b]; ring
  rw [ha1,ha2, T_real_cos,T_real_cos]
  push_cast
  have hcoss := Real.cos_sub_cos (k*(α-β)) (k*(α+β))
  rw [show (k*(α-β)+k*(α+β))/2 = k*α by ring,
    show (k*(α-β)-k*(α+β))/2 = -(k*β) by ring, Real.sin_neg] at hcoss
  have hUα := U_real_cos α (n:ℤ)
  have hUβ := U_real_cos β (n:ℤ)
  push_cast at hUα hUβ
  change (U ℝ (n:ℤ)).eval (Real.cos α) * Real.sin α = Real.sin (k*α) at hUα
  change (U ℝ (n:ℤ)).eval (Real.cos β) * Real.sin β = Real.sin (k*β) at hUβ
  change (Real.cos (k*(α-β))/(k*b)-Real.cos (k*(α+β))/(k*b))/2 = _
  rw [← sub_div, hcoss, ← hUα, ← hUβ]
  change _ = _ / k
  field_simp [hk.ne',hb.ne']
  dsimp [b]
  ring

end DotSpherical
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
open Polynomial Polynomial.Chebyshev
namespace DotSpherical
def coneCos (α β v : ℝ) :=
  Real.cos α * Real.cos β + Real.sin α * Real.sin β * v

/-- Row at a fixed geodesic angle β. The factor 2 from the polar density
after multiplying by π cancels the transverse averaging factor 1/2. -/
def uRow (n : ℕ) (α β : ℝ) :=
  Real.sin β ^ 2 / (2 * Real.sin (β/2)) ^ 3 *
    ∫ v in (-1:ℝ)..1, uMode n α - (U ℝ n).eval (coneCos α β v)

def uCut (n : ℕ) (ε α : ℝ) :=
  ∫ β, (Ioi ε).indicator (uRow n α) β ∂angVol

def eigenCut (n : ℕ) (ε : ℝ) :=
  (∫ β, (Ioi ε).indicator (bn n) β ∂angVol) / ((n:ℝ)+1)

def weakCut (f : ℝ → ℝ) (n : ℕ) (ε : ℝ) :=
  ∫ α, uCut n ε α * (f α * Real.sin α ^ 2) ∂angVol

theorem uRow_eq (n : ℕ) {α β : ℝ} (ha : α ∈ Ioo 0 Real.pi) (hb : β ∈ Ioo 0 Real.pi) :
    uRow n α β = (uMode n α / ((n:ℝ)+1)) * bn n β := by
  let f := fun v => (U ℝ n).eval (coneCos α β v)
  have hc : Continuous f := (U ℝ n).continuous.comp (by unfold coneCos; fun_prop)
  have he : (∫ v in (-1:ℝ)..1, f v) =
      2 * (uMode n α * uMode n β / ((n:ℝ)+1)) := by
    have hh : (∫ v in (-1:ℝ)..1, f v) / 2 =
        uMode n α * uMode n β / ((n:ℝ)+1) := cone_average n ha hb
    linarith
  have hs : Real.sin β = 2 * Real.sin (β/2) * Real.cos (β/2) := by
    rw [← Real.sin_two_mul, show 2*(β/2)=β by ring]
  have hhalf : Real.sin (β/2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hb.1]) (by linarith [hb.2, Real.pi_pos])).ne'
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  unfold uRow bn
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, he, smul_eq_mul, ← uMode_ratio n hb, hs]
  field_simp
  ring

theorem uCut_eq (n : ℕ) (ε : ℝ) {α : ℝ} (ha : α ∈ Ioo 0 Real.pi) :
    uCut n ε α = eigenCut n ε * uMode n α := by
  unfold uCut eigenCut
  have he : (Ioi ε).indicator (uRow n α) =ᵐ[angVol]
      (fun β => (uMode n α / ((n:ℝ)+1)) * (Ioi ε).indicator (bn n) β) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo
      (a := (0:ℝ)) (b := Real.pi))] with β hb
    by_cases h : β ∈ Ioi ε
    · rw [indicator_of_mem h, indicator_of_mem h, uRow_eq n ha hb]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  rw [integral_congr_ae he, integral_const_mul]
  ring

theorem weakCut_eq (f : ℝ → ℝ) (n : ℕ) (ε : ℝ) :
    weakCut f n ε = eigenCut n ε * uCoeff f n := by
  unfold weakCut uCoeff
  rw [← integral_const_mul]
  apply integral_congr_ae
  have ha : ∀ᵐ α ∂angVol, α ∈ Ioo 0 Real.pi := ae_restrict_mem measurableSet_Ioo
  filter_upwards [ha] with α hα
  rw [uCut_eq n ε hα, mul_assoc]

theorem eigenCut_tendsto (n : ℕ) : Tendsto (eigenCut n) (𝓝 0) (𝓝 (eigenvalue n)) := by
  have hi : Integrable (bn n) angVol :=
    (bn_int n).1.mono_set Ioo_subset_Ioc_self
  have he : B n = ∫ β, bn n β ∂angVol := by
    rw [B, intervalIntegral.integral_of_le Real.pi_pos.le, angVol,
      setIntegral_congr_set Ioo_ae_eq_Ioc]
  rw [eigenvalue, he]
  suffices ht : Tendsto (fun ε => ∫ β, (Ioi ε).indicator (bn n) β ∂angVol)
      (𝓝 0) (𝓝 (∫ β, bn n β ∂angVol)) from ht.div_const _
  refine tendsto_integral_filter_of_dominated_convergence (fun β => ‖bn n β‖)
    (.of_forall fun ε => hi.aestronglyMeasurable.indicator measurableSet_Ioi)
    (.of_forall fun ε => .of_forall fun β => ?_) hi.norm ?_
  · by_cases h : β ∈ Ioi ε
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, norm_zero]; exact norm_nonneg _
  · have ha : ∀ᵐ β ∂angVol, β ∈ Ioo 0 Real.pi := ae_restrict_mem measurableSet_Ioo
    filter_upwards [ha] with β hb
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [gt_mem_nhds hb.1] with ε hε
    exact (indicator_of_mem (show β ∈ Ioi ε from hε) (bn n)).symm

theorem weakCut_tendsto (f : ℝ → ℝ) (n : ℕ) :
    Tendsto (weakCut f n) (𝓝 0) (𝓝 (eigenvalue n * uCoeff f n)) := by
  refine ((eigenCut_tendsto n).mul_const (uCoeff f n)).congr' (.of_forall fun ε => ?_)
  exact (weakCut_eq f n ε).symm
end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
open Polynomial Polynomial.Chebyshev
namespace DotSpherical
/-- Bessel's inequality for arbitrary truncated increment vectors. This
version avoids division by eigenvalues, including the constant zero mode. -/
theorem projected_bessel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (u : ℕ → E) {lam c : ℕ → ℝ} {p : ℝ} (hp : 0 < p)
    (hx : ∀ n, inner ℝ (u n) x = lam n * c n)
    (hu : ∀ n m, inner ℝ (u n) (u m) = lam n * (if n = m then p else 0))
    (S : Finset ℕ) : (∑ n ∈ S, lam n * (c n)^2) ≤ p * inner ℝ x x := by
  let w := ∑ n ∈ S, c n • u n
  have he : inner ℝ w x = ∑ n ∈ S, lam n * (c n)^2 := by
    unfold w
    rw [sum_inner]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [real_inner_smul_left, hx]
    ring
  have hw (n : ℕ) (hn : n ∈ S) : inner ℝ (u n) w = p * inner ℝ (u n) x := by
    unfold w
    rw [inner_sum, hx, Finset.sum_eq_single_of_mem n hn]
    · rw [real_inner_smul_right, hu]
      simp only [ite_true]; ring
    · intro m _ hmn
      rw [real_inner_smul_right, hu]
      simp [Ne.symm hmn]
  have hw' : inner ℝ w w = p * inner ℝ w x := by
    unfold w
    rw [sum_inner, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [real_inner_smul_left, real_inner_smul_left, hw n hn]
    ring
  have hpos : 0 ≤ inner ℝ (p • x - w) (p • x - w) := real_inner_self_nonneg
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm w x, hw'] at hpos
  rw [← he]
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem cut_bessel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → ℝ} {ε : ℝ} (x : E) (u : ℕ → E)
    (hx : ∀ n, inner ℝ (u n) x = weakCut f n ε)
    (hu : ∀ n m, inner ℝ (u n) (u m) = weakCut (uMode m) n ε)
    (S : Finset ℕ) :
    (∑ n ∈ S, eigenCut n ε * (uCoeff f n)^2) ≤ (Real.pi/2) * inner ℝ x x := by
  exact projected_bessel x u (by positivity)
    (fun n => (hx n).trans (weakCut_eq f n ε))
    (fun n m => (hu n m).trans (by rw [weakCut_eq, uMode_orthogonal])) S

/-- Only the truncated row pairing identities and an energy bound are
required. There is no interchange of an infinite series and a singular kernel. -/
theorem cut_rigidity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → ℝ} (hf : MemLp (fun θ => f θ * Real.sin θ) 2 angVol)
    (h0 : uCoeff f 0 = 0)
    (hproj : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ (x : E) (u : ℕ → E),
      (∀ n, inner ℝ (u n) x = weakCut f n ε) ∧
      (∀ n m, inner ℝ (u n) (u m) = weakCut (uMode m) n ε) ∧
      inner ℝ x x ≤ (4/3) * ∫ θ, (f θ * Real.sin θ)^2 ∂angVol) :
    ∃ b : ℝ, ∀ᵐ θ ∂angVol, f θ = b * Real.cos θ := by
  refine u_energy_rigidity hf h0 (fun N => ?_)
  have ht : Tendsto (fun ε => ∑ n ∈ Finset.range N, eigenCut n ε * (uCoeff f n)^2)
      (𝓝[>] 0) (𝓝 (∑ n ∈ Finset.range N, eigenvalue n * (uCoeff f n)^2)) :=
    tendsto_finsetSum _ (fun n _ =>
      ((eigenCut_tendsto n).mono_left nhdsWithin_le_nhds).mul_const _)
  apply le_of_tendsto ht
  filter_upwards [hproj] with ε he
  obtain ⟨x, u, hx, hu, hb⟩ := he
  apply (cut_bessel x u hx hu (Finset.range N)).trans
  rw [mul_left_comm (4/3:ℝ)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)
end DotSpherical
end
end

section
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
noncomputable section
open Polynomial Polynomial.Chebyshev
namespace DotSpherical
abbrev pairVol := angVol.prod angVol
abbrev PairL2 := Lp ℝ 2 pairVol

structure BoundedKernel (k : ℝ → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry k)
  nonneg : ∀ᵐ z ∂pairVol, 0 ≤ k z.1 z.2
  bound : ∃ C : ℝ, ∀ᵐ z ∂pairVol, k z.1 z.2 ≤ C
  symm : ∀ a b, k a b = k b a

def partV (k : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) :=
  Real.sqrt (k z.1 z.2) * ((f z.1 * Real.sin z.1) * Real.sin z.2)
def diffV (k : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) :=
  partV k f z - partV k f z.swap

theorem partV_mem {k : ℝ → ℝ → ℝ} (hk : BoundedKernel k) {f : ℝ → ℝ}
    (hf : MemLp (fun θ => f θ * Real.sin θ) 2 angVol) :
    MemLp (partV k f) 2 pairVol := by
  have hi : Integrable (fun θ => Real.sin θ ^ 2) angVol :=
    (Real.continuous_sin.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hm : AEStronglyMeasurable (partV k f) pairVol :=
    hk.meas.sqrt.aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_fst.mul Real.continuous_sin.aestronglyMeasurable.comp_snd)
  obtain ⟨C, hC⟩ := hk.bound
  have hb : ∀ᵐ z ∂pairVol, ‖Function.uncurry k z‖ ≤ C := by
    filter_upwards [hk.nonneg,hC] with z hz hc
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg hz]
    exact hc
  apply (memLp_two_iff_integrable_sq hm).mpr
  refine ((hf.integrable_sq.mul_prod hi).bdd_mul hk.meas.aestronglyMeasurable hb).congr ?_
  filter_upwards [hk.nonneg] with z hz
  simp only [partV, mul_pow, Real.sq_sqrt hz]
  rfl

theorem diffV_mem {k : ℝ → ℝ → ℝ} (hk : BoundedKernel k) {f : ℝ → ℝ}
    (hf : MemLp (fun θ => f θ * Real.sin θ) 2 angVol) :
    MemLp (diffV k f) 2 pairVol := by
  have hi := partV_mem hk hf
  have hs : MemLp (partV k f ∘ Prod.swap) 2 pairVol :=
    hi.comp_measurePreserving (Measure.measurePreserving_swap)
  exact hi.sub hs

theorem diffV_eq {k : ℝ → ℝ → ℝ} (hk : BoundedKernel k) (f : ℝ → ℝ) (a b : ℝ) :
    diffV k f (a,b) = Real.sqrt (k a b) * Real.sin a * Real.sin b * (f a - f b) := by
  simp only [diffV, partV, Prod.swap_prod_mk, hk.symm b a]
  ring

def jV (k : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) (z : ℝ × ℝ) :=
  diffV k g z * partV k f z

theorem jV_int {k : ℝ → ℝ → ℝ} (hk : BoundedKernel k) {f g : ℝ → ℝ}
    (hf : MemLp (fun θ => f θ * Real.sin θ) 2 angVol)
    (hg : MemLp (fun θ => g θ * Real.sin θ) 2 angVol) :
    Integrable (jV k f g) pairVol :=
  (diffV_mem hk hg).integrable_mul (partV_mem hk hf)

private theorem symm_pair {k : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hi : Integrable (jV k f g) pairVol) :
    (∫ z, diffV k g z * diffV k f z ∂pairVol) = 2 * ∫ z, jV k f g z ∂pairVol := by
  let j := jV k f g
  have e1 : (fun z => diffV k g z * diffV k f z) = fun z => j z + (j ∘ Prod.swap) z := by
    funext z
    simp only [j, jV, diffV, comp_apply, Prod.swap_swap]
    ring
  have hj : Integrable j pairVol := hi
  rw [e1, integral_add hj hj.swap]
  change _ + (∫ z, j z.swap ∂angVol.prod angVol) = _
  rw [integral_prod_swap, two_mul]

private theorem pair_L2 {u v : ℝ × ℝ → ℝ} (hu : MemLp u 2 pairVol) (hv : MemLp v 2 pairVol) :
    inner ℝ (hu.toLp u) (hv.toLp v) = ∫ z, u z * v z ∂pairVol := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with z hz hz'
  rw [Real.inner_apply, hz, hz']


private theorem jV_eq {k : ℝ → ℝ → ℝ} (hk : BoundedKernel k) (f g : ℝ → ℝ)
    {a b : ℝ} (hb : 0 ≤ k a b) :
    jV k f g (a,b) =
      Real.sin b ^ 2 * (k a b * (g a - g b)) * (f a * Real.sin a ^ 2) := by
  unfold jV
  rw [diffV_eq hk]
  simp only [partV]
  rw [show Real.sqrt (k a b) * Real.sin a * Real.sin b * (g a - g b) *
      (Real.sqrt (k a b) * (f a * Real.sin a * Real.sin b)) =
      (Real.sqrt (k a b))^2 * (Real.sin b ^2 * (g a - g b) * (f a * Real.sin a ^2)) by ring,
      Real.sq_sqrt hb]
  ring

private theorem jV_row {k : ℝ → ℝ → ℝ} (hk : BoundedKernel k) (f g : ℝ → ℝ)
    {a : ℝ} (ha : ∀ᵐ b ∂angVol, 0 ≤ k a b) :
    2 * (∫ b, jV k f g (a,b) ∂angVol) =
      (2 * (∫ b, Real.sin b ^ 2 * (k a b * (g a - g b)) ∂angVol)) *
        (f a * Real.sin a ^ 2) := by
  have he := integral_congr_ae (ha.mono fun b hb => jV_eq hk f g hb)
  rw [he, integral_mul_const, mul_assoc]

theorem diffV_inner {k : ℝ → ℝ → ℝ} (hk : BoundedKernel k) {f g : ℝ → ℝ}
    (hf : MemLp (fun θ => f θ * Real.sin θ) 2 angVol)
    (hg : MemLp (fun θ => g θ * Real.sin θ) 2 angVol) :
    inner ℝ ((diffV_mem hk hg).toLp _) ((diffV_mem hk hf).toLp _) =
      ∫ a, (2 * (∫ b, Real.sin b ^ 2 * (k a b * (g a - g b)) ∂angVol)) *
        (f a * Real.sin a ^ 2) ∂angVol := by
  have hi := jV_int hk hf hg
  rw [pair_L2, symm_pair hi]
  rw [integral_prod _ hi, ← integral_const_mul]
  apply integral_congr_ae
  exact (Measure.ae_ae_of_ae_prod hk.nonneg).mono fun a ha => jV_row hk f g ha

def angularEnergy (k : ℝ → ℝ → ℝ) (f : ℝ → ℝ) :=
  ∫ a, Real.sin a ^ 2 * (∫ b, Real.sin b ^ 2 * (k a b * (f a - f b)^2) ∂angVol) ∂angVol

theorem diffV_sq {k : ℝ → ℝ → ℝ} (hk : BoundedKernel k) {f : ℝ → ℝ}
    (hf : MemLp (fun θ => f θ * Real.sin θ) 2 angVol) :
    inner ℝ ((diffV_mem hk hf).toLp _) ((diffV_mem hk hf).toLp _) =
      angularEnergy k f := by
  have hi := (diffV_mem hk hf).integrable_sq
  rw [pair_L2]
  simp only [← sq]
  rw [integral_prod _ hi, angularEnergy]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hk.nonneg] with a ha
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ha] with b hb
  have hx : 0 ≤ k a b := hb
  rw [diffV_eq hk, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hx]
  ring

def angularRow (k : ℝ → ℝ → ℝ) (n : ℕ) (a : ℝ) :=
  2 * (∫ b, Real.sin b ^ 2 * (k a b * (uMode n a - uMode n b)) ∂angVol)

theorem row_to_inner {k : ℝ → ℝ → ℝ} (hk : BoundedKernel k) {f : ℝ → ℝ}
    (hf : MemLp (fun θ => f θ * Real.sin θ) 2 angVol)
    {n : ℕ} {ε : ℝ} (he : angularRow k n =ᵐ[angVol] uCut n ε) :
    inner ℝ ((diffV_mem hk (uRaw_mem n)).toLp _) ((diffV_mem hk hf).toLp _) =
      weakCut f n ε := by
  rw [diffV_inner hk hf (uRaw_mem n), weakCut]
  apply integral_congr_ae
  exact he.mono fun a ha => congrArg (fun z => z * (f a * Real.sin a ^ 2)) ha

/-- Bounded symmetric truncations with the cone row formula suffice for
axial rigidity. No separately assumed convergence of their energies is needed. -/
theorem symmetric_rigidity {f : ℝ → ℝ}
    (hf : MemLp (fun θ => f θ * Real.sin θ) 2 angVol) (h0 : uCoeff f 0 = 0)
    (ht : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ k : ℝ → ℝ → ℝ, BoundedKernel k ∧
      (∀ n : ℕ, angularRow k n =ᵐ[angVol] uCut n ε) ∧
      angularEnergy k f ≤ (4/3) * ∫ θ, (f θ * Real.sin θ)^2 ∂angVol) :
    ∃ b : ℝ, ∀ᵐ θ ∂angVol, f θ = b * Real.cos θ := by
  apply cut_rigidity (E := PairL2) hf h0
  filter_upwards [ht] with ε hε
  obtain ⟨k, hk, hr, he⟩ := hε
  refine ⟨(diffV_mem hk hf).toLp _, fun n => (diffV_mem hk (uRaw_mem n)).toLp _,
    fun n => row_to_inner hk hf (hr n), fun n m => row_to_inner hk (uRaw_mem m) (hr n), ?_⟩
  exact (diffV_sq hk hf).trans_le he
end DotSpherical
end
end

end Tf086LocalProof
