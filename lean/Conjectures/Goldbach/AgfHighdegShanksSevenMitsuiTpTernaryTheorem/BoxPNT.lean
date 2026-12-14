import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.ShiftedBox
import Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.ModePNT

/-! Major-arc prime estimate `box_major_estimateA` for any totally-positive shifted box
`boxA a X` (`∀ v, geoConst K7 + 2 ≤ realVal a v`) via totally-real Fourier + Walsh shell
approximation and `mode_pnt7`. -/

open NumberField Filter CMGold
open scoped Classical

noncomputable section

namespace Shanks7

/-! ### Smooth archimedean extension of `bumpA` and `wave h` to `ArchR K7` -/

private lemma boxR_circle_lipschitz (x y : ℝ) :
    ‖circleE x - circleE y‖ ≤ 2 * Real.pi * |x - y| := by
  have he : circleE x - circleE y = (circleE (x - y) - 1) * circleE y := by
    rw [sub_mul, one_mul, ← circleE_add, sub_add_cancel]
  rw [he, norm_mul, norm_circleE, mul_one, dirE_exp, mul_comm _ Complex.I]
  have hh := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x - y))
  rwa [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hh

private def boxTentA (a : 𝓞 K7) (z : ArchR K7) : ℝ :=
  max 0 (1 - ‖archInvR K7 (z - embR' a)‖)

private def boxPhaseA (X : ℕ) (h : Fr K7) (z : ArchR K7) : ℝ :=
  ∑ i, liftFr h i * ((X : ℝ) * archInvR K7 z i)

def boxWeightA (a : 𝓞 K7) (X : ℕ) (h : Fr K7) (z : ArchR K7) : ℂ :=
  (boxTentA a z : ℂ) * circleE (boxPhaseA X h z)

private lemma boxTentA_bounds (a : 𝓞 K7) (z : ArchR K7) :
    0 ≤ boxTentA a z ∧ boxTentA a z ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (norm_nonneg _))⟩

lemma norm_boxWeightA (a : 𝓞 K7) (X : ℕ) (h : Fr K7) (z : ArchR K7) :
    ‖boxWeightA a X h z‖ ≤ 1 := by
  rw [boxWeightA, norm_mul, norm_circleE, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (boxTentA_bounds a z).1]
  exact (boxTentA_bounds a z).2

lemma boxWeightA_emb {X : ℕ} (hX : 0 < X) (a : 𝓞 K7) (h : Fr K7) (x : 𝓞 K7) :
    boxWeightA a X h ((X : ℝ)⁻¹ • embR' x) = boxKernelA a X h x := by
  have hXp : (0 : ℝ) < X := by exact_mod_cast hX
  have hcent : embR' (centerA a X) = (X : ℝ) • embR' a := by
    funext v
    change realVal (centerA a X) v = (X : ℝ) * realVal a v
    rw [realVal_centerA, mul_comm]
  have he : (X : ℝ)⁻¹ • embR' x - embR' a = (X : ℝ)⁻¹ • embR' (x - centerA a X) := by
    rw [embR'_sub, hcent, smul_sub, inv_smul_smul₀ hXp.ne']
  have hb : boxTentA a ((X : ℝ)⁻¹ • embR' x) = bumpA a X x := by
    rw [boxTentA, he, map_smul, archInvR_embR', norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hXp), bumpA, ht, div_eq_inv_mul]
  have hw : circleE (boxPhaseA X h ((X : ℝ)⁻¹ • embR' x)) = wave h x := by
    rw [boxPhaseA, map_smul, archInvR_embR', wave, fr_apply_eq_lift]
    simp only [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hXp.ne']
    rfl
  rw [boxWeightA, hb, hw, boxKernelA]

lemma boxWeightA_support {a : 𝓞 K7} {X : ℕ} {h : Fr K7} {z : ArchR K7}
    (hz : boxWeightA a X h z ≠ 0) :
    ‖z‖ ≤ ‖(archFwR K7).toContinuousLinearMap‖ + ‖embR' a‖ := by
  have ht : ‖archInvR K7 (z - embR' a)‖ ≤ 1 := by
    by_contra! hgt
    have ht0 : boxTentA a z = 0 := max_eq_left (sub_nonpos.mpr hgt.le)
    exact hz (by rw [boxWeightA, ht0, Complex.ofReal_zero, zero_mul])
  have h1 : ‖z - embR' a‖ ≤ ‖(archFwR K7).toContinuousLinearMap‖ := by
    have h2 := (archFwR K7).toContinuousLinearMap.le_opNorm (archInvR K7 (z - embR' a))
    change ‖archFwR K7 _‖ ≤ _ at h2
    rw [archFwR_archInvR] at h2
    exact h2.trans (mul_le_of_le_one_right (norm_nonneg _) ht)
  exact (norm_le_norm_sub_add z (embR' a)).trans (add_le_add_left h1 _)

private lemma boxTentA_lipschitz (a : 𝓞 K7) (z w : ArchR K7) :
    |boxTentA a z - boxTentA a w| ≤ ‖(archInvR K7).toContinuousLinearMap‖ * ‖z - w‖ := by
  rw [boxTentA, boxTentA, max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← map_sub, sub_sub_sub_cancel_right]
  exact (archInvR K7).toContinuousLinearMap.le_opNorm _

private lemma boxPhaseA_lipschitz {X Q : ℕ} (hX : 0 < X) {h : Fr K7}
    (hh : near Q X h) (z w : ArchR K7) :
    |boxPhaseA X h z - boxPhaseA X h w| ≤
      (deg K7 : ℝ) * Q * ‖(archInvR K7).toContinuousLinearMap‖ * ‖z - w‖ := by
  have hXp : (0 : ℝ) < X := by exact_mod_cast hX
  have hF (i : Idx K7) : |liftFr h i| * X ≤ (Q : ℝ) := by
    apply (le_div_iff₀ hXp).mp
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans ((norm_liftFr h).le.trans hh)
  have hA (i : Idx K7) : |archInvR K7 z i - archInvR K7 w i| ≤
      ‖(archInvR K7).toContinuousLinearMap‖ * ‖z - w‖ := by
    rw [← Pi.sub_apply, ← map_sub, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans ((archInvR K7).toContinuousLinearMap.le_opNorm _)
  rw [boxPhaseA, boxPhaseA, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Idx K7, (Q : ℝ) * (‖(archInvR K7).toContinuousLinearMap‖ * ‖z - w‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos hXp, ← mul_assoc]
      exact mul_le_mul (hF i) (hA i) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, deg]; ring

private def boxLipR : ℝ :=
  (1 + 2 * Real.pi * (deg K7 : ℝ)) * ‖(archInvR K7).toContinuousLinearMap‖

private lemma boxLipR_nonneg : 0 ≤ boxLipR := by unfold boxLipR; positivity

lemma boxWeightA_lipschitz {X Q : ℕ} (hX : 0 < X) {h : Fr K7}
    (hh : near Q X h) (a : 𝓞 K7) (z w : ArchR K7) :
    ‖boxWeightA a X h z - boxWeightA a X h w‖ ≤ boxLipR * (Q + 1 : ℝ) * ‖z - w‖ := by
  have h1 := boxTentA_lipschitz a z w
  have h2 := (boxR_circle_lipschitz (boxPhaseA X h z) (boxPhaseA X h w)).trans
    (mul_le_mul_of_nonneg_left (boxPhaseA_lipschitz hX hh z w) (by positivity))
  have he : boxWeightA a X h z - boxWeightA a X h w =
      ((boxTentA a z : ℂ) - boxTentA a w) * circleE (boxPhaseA X h z) +
      (boxTentA a w : ℂ) * (circleE (boxPhaseA X h z) - circleE (boxPhaseA X h w)) := by
    unfold boxWeightA; ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_circleE, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (boxTentA_bounds a w).1]
  refine (add_le_add h1 ((mul_le_of_le_one_left (norm_nonneg _)
    (boxTentA_bounds a w).2).trans h2)).trans ?_
  unfold boxLipR
  have hq : 0 ≤ (Q : ℝ) * ‖(archInvR K7).toContinuousLinearMap‖ * ‖z - w‖ := by positivity
  have hd : 0 ≤ Real.pi * deg K7 * ‖(archInvR K7).toContinuousLinearMap‖ * ‖z - w‖ := by positivity
  linarith only [hq, hd]

/-! ### Orbit sum over units and uniform Lipschitz bounds -/

private def boxDirectionR (z : Arch K7) : ArchR K7 :=
  (archRadius z)⁻¹ • (fun v => (z v).re)

private def boxRawA (a : 𝓞 K7) (X : ℕ) (h : Fr K7) {d : 𝓞 K7} (χ : QChar d)
    (z : ArchR K7) : ℂ :=
  ∑' u : (𝓞 K7)ˣ, qCharEval χ (u : 𝓞 K7) * boxWeightA a X h (embR' (u : 𝓞 K7) * z)

private def boxProfileA (a : 𝓞 K7) (X : ℕ) (h : Fr K7) {d : 𝓞 K7} (χ : QChar d)
    (r : ℝ) (z : Arch K7) : ℂ :=
  boxRawA a X h χ (r • boxDirectionR z)

private lemma boxDirectionR_smul (z : Arch K7) {r : ℝ} (hr : 0 < r) :
    boxDirectionR (r • z) = boxDirectionR z := by
  funext v
  simp only [boxDirectionR, Pi.smul_apply, smul_eq_mul, archRadius_smul hr, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp

private lemma boxProfileA_smul (a : 𝓞 K7) (X : ℕ) (h : Fr K7) {d : 𝓞 K7} (χ : QChar d)
    (r : ℝ) (x : ArchR K7) {t : ℝ} (ht : 0 < t) :
    boxProfileA a X h χ r (t • ofRealArch x) = boxProfileA a X h χ r (ofRealArch x) := by
  rw [boxProfileA, boxProfileA, boxDirectionR_smul _ ht]

private lemma boxDirectionR_unit_mul (u : (𝓞 K7)ˣ) (x : ArchR K7) :
    boxDirectionR (emb (u : 𝓞 K7) * ofRealArch x) =
      embR' (u : 𝓞 K7) * boxDirectionR (ofRealArch x) := by
  funext v
  simp only [boxDirectionR, archRadius_unit_mul_real, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  simp only [← ofRealArch_embR', ofRealArch_apply, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

private lemma boxProfileA_unit (a : 𝓞 K7) (X : ℕ) (h : Fr K7) {d : 𝓞 K7} (χ : QChar d)
    (r : ℝ) (x : ArchR K7) (u : (𝓞 K7)ˣ) :
    qCharEval χ (u : 𝓞 K7) * boxProfileA a X h χ r (emb (u : 𝓞 K7) * ofRealArch x) =
      boxProfileA a X h χ r (ofRealArch x) := by
  have he : r • boxDirectionR (emb (u : 𝓞 K7) * ofRealArch x) =
      embR' (u : 𝓞 K7) * (r • boxDirectionR (ofRealArch x)) := by
    rw [boxDirectionR_unit_mul, mul_smul_comm]
  rw [boxProfileA, boxProfileA, he, boxRawA, boxRawA, ← tsum_mul_left]
  refine Eq.trans ?_ ((Equiv.mulRight u).tsum_eq (fun v =>
    qCharEval χ (v : 𝓞 K7) * boxWeightA a X h (embR' (v : 𝓞 K7) * (r • boxDirectionR (ofRealArch x)))))
  refine tsum_congr fun v => ?_
  rw [show (Equiv.mulRight u) v = v * u from rfl, Units.val_mul, qCharEval_mul, embR'_mul,
    mul_assoc (embR' (v : 𝓞 K7))]
  ring

private lemma boxRawA_finite {a : 𝓞 K7} {D : ℝ} (hD : 1 ≤ D)
    (X : ℕ) (h : Fr K7) {d : 𝓞 K7} (χ : QChar d) {z : ArchR K7}
    (hz : ∀ v, 1 / D ≤ |z v|) :
    boxRawA a X h χ z =
      ∑ u ∈ (finite_bounded_units K7
        ((‖(archFwR K7).toContinuousLinearMap‖ + ‖embR' a‖) * D)).toFinset,
        qCharEval χ (u : 𝓞 K7) * boxWeightA a X h (embR' (u : 𝓞 K7) * z) := by
  apply tsum_eq_sum
  intro u hu
  suffices he : boxWeightA a X h (embR' (u : 𝓞 K7) * z) = 0 by rw [he, mul_zero]
  by_contra hn
  have hb := boxWeightA_support hn
  apply hu
  rw [Set.Finite.mem_toFinset]
  intro v
  have hp := (norm_le_pi_norm _ v).trans hb
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul] at hp
  have hu_norm : ‖emb (u : 𝓞 K7) v‖ = |embR' (u : 𝓞 K7) v| := by
    rw [← ofRealArch_embR', ofRealArch_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [hu_norm, ← div_le_iff₀ (zero_lt_one.trans_le hD), div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left (hz v) (abs_nonneg _)).trans hp

private lemma boxRawA_uniform (a : 𝓞 K7) {D : ℝ} (hD : 1 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {X Q : ℕ}, 0 < X → ∀ {h : Fr K7}, near Q X h →
      ∀ {d : 𝓞 K7}, d ≠ 0 → ∀ χ : QChar d,
      (∀ z : ArchR K7, (∀ v, 1 / D ≤ |z v|) → ‖boxRawA a X h χ z‖ ≤ B) ∧
      (∀ z w : ArchR K7, (∀ v, 1 / D ≤ |z v|) → (∀ v, 1 / D ≤ |w v|) →
        ‖boxRawA a X h χ z - boxRawA a X h χ w‖ ≤ B * (Q + 1 : ℝ) * ‖z - w‖) := by
  let T := (‖(archFwR K7).toContinuousLinearMap‖ + ‖embR' a‖) * D
  let U := (finite_bounded_units K7 T).toFinset
  let B := max 1 (max (U.card : ℝ) ((U.card : ℝ) * boxLipR * T))
  have hcard : (U.card : ℝ) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hlip : (U.card : ℝ) * boxLipR * T ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, le_max_left _ _, ?_⟩
  intro X Q hX h hh d hd χ
  have he : ∀ z : ArchR K7, (∀ v, 1 / D ≤ |z v|) →
      boxRawA a X h χ z = ∑ u ∈ U,
        qCharEval χ (u : 𝓞 K7) * boxWeightA a X h (embR' (u : 𝓞 K7) * z) :=
    fun _ hz => boxRawA_finite hD X h χ hz
  constructor
  · intro z hz
    rw [he z hz]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _u ∈ U, (1 : ℝ)) (Finset.sum_le_sum fun u _ => ?_) ?_
    · rw [norm_mul, norm_qCharEval_unit hd, one_mul]
      exact norm_boxWeightA _ _ _ _
    · simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hcard
  · intro z w hz hw
    rw [he z hz, he w hw, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hb := boxLipR_nonneg
    refine le_trans (b := ∑ _u ∈ U, boxLipR * (Q + 1 : ℝ) * (T * ‖z - w‖))
      (Finset.sum_le_sum fun u hu => ?_) ?_
    · have hT : 0 ≤ T := by unfold T; have := zero_lt_one.trans_le hD; positivity
      have hu' : ‖embR' (u : 𝓞 K7)‖ ≤ T := by
        rw [← norm_ofRealArch, ofRealArch_embR']
        exact (pi_norm_le_iff_of_nonneg hT).mpr ((Set.Finite.mem_toFinset _).mp hu)
      rw [← mul_sub, norm_mul, norm_qCharEval_unit hd, one_mul]
      refine (boxWeightA_lipschitz hX hh _ _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← mul_sub]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hu' (norm_nonneg _))
    · rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ = (U.card : ℝ) * boxLipR * T * (Q + 1 : ℝ) * ‖z - w‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlip (by positivity)) (norm_nonneg _)

private lemma archRadius_archPointR (σ : InfinitePlace K7 → Bool)
    (s : Fin (NumberField.Units.rank K7) → ℝ) :
    archRadius (ofRealArch (archPointR σ s)) = 1 := by
  have hne : ∀ v, ofRealArch (archPointR σ s) v ≠ 0 :=
    fun v => ofRealArch_ne_zero_iff.mpr (archPointR_ne_zero σ s v)
  rw [archRadius, ite_eq_left hne]
  have hmean : meanLog (ofRealArch (archPointR σ s)) = 0 := by
    rw [meanLog]
    have hsum : ∑ v : InfinitePlace K7, Real.log ‖ofRealArch (archPointR σ s) v‖ = 0 := by
      have heq : ∀ v, Real.log ‖ofRealArch (archPointR σ s) v‖ = posLogLin s v := fun v => by
        rw [ofRealArch_apply, Complex.norm_real, Real.norm_eq_abs, abs_archPointR, Real.log_exp]
      simp_rw [heq]
      exact sum_posLogLin s
    rw [hsum, zero_div]
  rw [hmean, Real.exp_zero]

private lemma boxPointR_bounds :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ σ (s : Fin (NumberField.Units.rank K7) → ℝ), ‖s‖ ≤ 2 →
        ∀ v, 1 / C ≤ |archPointR σ s v|) ∧
      (∀ σ (s t : Fin (NumberField.Units.rank K7) → ℝ), ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
        ‖archPointR σ s - archPointR σ t‖ ≤ C * ‖s - t‖) := by
  let S := Metric.closedBall (0 : Fin (NumberField.Units.rank K7) → ℝ) 2
  have hc : IsCompact S := isCompact_closedBall _ _
  have hp : ∀ σ, ContDiff ℝ 1 (archPointR (K := K7) σ) := fun σ => by
    refine contDiff_pi.2 fun v => ?_
    unfold archPointR posLogLin
    fun_prop
  have hex : ∀ σ, ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ S, ∀ t ∈ S,
      ‖archPointR (K := K7) σ s - archPointR σ t‖ ≤ L * ‖s - t‖ := fun σ => by
    obtain ⟨L, hL⟩ := (hp σ).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) hc
    refine ⟨(L : ℝ), L.coe_nonneg, fun s hs t ht => ?_⟩
    simpa [dist_eq_norm] using hL.dist_le_mul s hs t ht
  choose Lf hLf_nn hLf using hex
  let Lmax : ℝ := Finset.univ.sup' Finset.univ_nonempty Lf
  have hinv : Continuous (fun s : Fin (NumberField.Units.rank K7) → ℝ =>
      fun v : InfinitePlace K7 => Real.exp (-posLogLin s v)) := by
    refine continuous_pi fun v => ?_
    unfold posLogLin
    fun_prop
  obtain ⟨T, hT⟩ := hc.exists_bound_of_continuousOn hinv.continuousOn
  let C := max 1 (max T Lmax)
  have hC : 1 ≤ C := le_max_left _ _
  have ht : T ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hl : Lmax ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hmem (s : Fin (NumberField.Units.rank K7) → ℝ) (hs : ‖s‖ ≤ 2) : s ∈ S := by
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using hs
  refine ⟨C, hC, ?_, ?_⟩
  · intro σ s hs v
    have h := (norm_le_pi_norm _ v).trans ((hT s (hmem s hs)).trans ht)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg] at h
    rw [abs_archPointR, one_div, inv_le_comm₀ (zero_lt_one.trans_le hC) (Real.exp_pos _)]
    exact h
  · intro σ s t hs ht'
    have hle : Lf σ ≤ C := (Finset.le_sup' Lf (Finset.mem_univ σ)).trans hl
    exact (hLf σ s (hmem s hs) t (hmem t ht')).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

private lemma boxGenR_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ I : Ideal (𝓞 K7), I ≠ 0 →
      ‖boxDirectionR (emb (gen I))‖ ≤ C ∧
      ∀ v, 1 / C ≤ |boxDirectionR (emb (gen I)) v| := by
  obtain ⟨C, hC, hb⟩ := gen_emb_bounds K7
  refine ⟨C, hC, ?_⟩
  intro I hI
  have hpos := archRadius_pos (emb_ne_zero (gen_ne_zero hI))
  have he (v : InfinitePlace K7) :
      |boxDirectionR (emb (gen I)) v| = ‖emb (gen I) v‖ / archRadius (emb (gen I)) := by
    rw [boxDirectionR, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos),
      div_eq_inv_mul]
    congr 1
    rw [← ofRealArch_embR', ofRealArch_apply, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · refine (pi_norm_le_iff_of_nonneg (zero_le_one.trans hC)).mpr fun v => ?_
    rw [Real.norm_eq_abs, he, div_le_iff₀ hpos, archRadius_emb_real, nrm_gen]
    exact (hb I v).2
  · intro v
    rw [he, le_div_iff₀ hpos, archRadius_emb_real, nrm_gen, one_div, inv_mul_eq_div]
    exact (hb I v).1

private lemma boxR_scaled_lower {z : ArchR K7} {D C : ℝ} (hc : 1 ≤ C) (hcd : C ≤ D)
    (hz : ∀ v, 1 / C ≤ |z v|) {r : ℝ} (hr : 1 ≤ r) :
    ∀ v, 1 / D ≤ |(r • z) v| := by
  intro v
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (zero_le_one.trans hr)]
  exact (div_le_div_of_nonneg_left zero_le_one (zero_lt_one.trans_le hc) hcd).trans
    ((hz v).trans (le_mul_of_one_le_left (abs_nonneg _) hr))

private lemma boxProfileA_uniform (a : 𝓞 K7) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Q : ℕ}, 0 < X → ∀ {h : Fr K7}, near Q X h →
      ∀ {d : 𝓞 K7}, d ≠ 0 → ∀ χ : QChar d, ∀ r : ℝ, 1 ≤ r → r ≤ R →
      (∀ σ (s : Fin (NumberField.Units.rank K7) → ℝ), ‖s‖ ≤ 2 →
        ‖boxProfileA a X h χ r (ofRealArch (archPointR σ s))‖ ≤ C) ∧
      (∀ σ (s t : Fin (NumberField.Units.rank K7) → ℝ), ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
        ‖boxProfileA a X h χ r (ofRealArch (archPointR σ s)) -
          boxProfileA a X h χ r (ofRealArch (archPointR σ t))‖ ≤ C * (Q + 1 : ℝ) * ‖s - t‖) ∧
      (∀ I : Ideal (𝓞 K7), I ≠ 0 → ∀ u : ℝ, 1 ≤ u →
        ‖boxProfileA a X h χ u (emb (gen I)) - boxProfileA a X h χ r (emb (gen I))‖ ≤
          C * (Q + 1 : ℝ) * |u - r|) := by
  obtain ⟨A, hA, ha, hl⟩ := boxPointR_bounds
  obtain ⟨G, hG, hg⟩ := boxGenR_bounds
  let D := max A G
  have haD : A ≤ D := le_max_left _ _
  have hgD : G ≤ D := le_max_right _ _
  obtain ⟨B, hB, hb⟩ := boxRawA_uniform a (hA.trans haD)
  let C := B * R * D
  have hc : B ≤ C := (le_mul_of_one_le_right (zero_le_one.trans hB) hR).trans
    (le_mul_of_one_le_right (by positivity) (hA.trans haD))
  refine ⟨C, hB.trans hc, ?_⟩
  intro X Q hX h hh d hd χ r hr hrR
  obtain ⟨hb1, hb2⟩ := hb hX hh hd χ
  have he (σ) (s : Fin (NumberField.Units.rank K7) → ℝ) :
      boxProfileA a X h χ r (ofRealArch (archPointR σ s)) =
        boxRawA a X h χ (r • archPointR σ s) := by
    rw [boxProfileA, boxDirectionR, archRadius_archPointR, inv_one, one_smul]
    rfl
  have hlo (σ) (s : Fin (NumberField.Units.rank K7) → ℝ) (hs : ‖s‖ ≤ 2) :=
    boxR_scaled_lower hA haD (ha σ s hs) hr
  refine ⟨?_, ?_, ?_⟩
  · intro σ s hs
    rw [he]
    exact (hb1 _ (hlo σ s hs)).trans hc
  · intro σ s t hs ht
    rw [he, he]
    refine (hb2 _ _ (hlo σ s hs) (hlo σ t ht)).trans ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hr)]
    have hst := (hl σ s t hs ht).trans (mul_le_mul_of_nonneg_right haD (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul hrR hst (norm_nonneg _) (zero_le_one.trans hR)) (by positivity)).trans_eq ?_
    unfold C; ring
  · intro I hI u hu
    obtain ⟨h1, h2⟩ := hg I hI
    rw [boxProfileA, boxProfileA]
    refine (hb2 _ _ (boxR_scaled_lower hG hgD h2 hu)
      (boxR_scaled_lower hG hgD h2 hr)).trans ?_
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hBG : B * ‖boxDirectionR (emb (gen I))‖ ≤ C :=
      mul_le_mul (le_mul_of_one_le_right (zero_le_one.trans hB) hR)
        (h1.trans hgD) (norm_nonneg _) (by positivity)
    calc
      _ = B * ‖boxDirectionR (emb (gen I))‖ * (Q + 1 : ℝ) * |u - r| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBG (by positivity)) (abs_nonneg _)

/-- Scaled norm radius for a nonzero ideal in `K7`. -/
private def boxRadius7 (X : ℕ) (I : Ideal (𝓞 K7)) : ℝ :=
  (Ideal.absNorm I : ℝ) ^ (1 / (deg K7 : ℝ)) / X

private lemma boxProfileA_gen {X : ℕ} (hX : 0 < X) (a : 𝓞 K7) (h : Fr K7)
    {d : 𝓞 K7} (χ : QChar d) {I : Ideal (𝓞 K7)} (hI : I ≠ 0) :
    boxProfileA a X h χ (boxRadius7 X I) (emb (gen I)) =
      ∑' u : (𝓞 K7)ˣ, qCharEval χ (u : 𝓞 K7) * boxKernelA a X h (gen I * (u : 𝓞 K7)) := by
  have hr : boxRadius7 X I = archRadius (emb (gen I)) / X := by
    rw [boxRadius7, archRadius_emb_real, nrm_gen]
  have hn := (archRadius_pos (emb_ne_zero (gen_ne_zero hI))).ne'
  have he : boxRadius7 X I • boxDirectionR (emb (gen I)) = (X : ℝ)⁻¹ • embR' (gen I) := by
    rw [hr, boxDirectionR, smul_smul, div_eq_inv_mul, mul_assoc, mul_inv_cancel₀ hn, mul_one]
    rfl
  rw [boxProfileA, he, boxRawA]
  refine tsum_congr fun u => ?_
  rw [← boxWeightA_emb hX, embR'_mul, mul_comm (embR' (gen I)), mul_smul_comm]

private def boxTermA (a : 𝓞 K7) (X : ℕ) (h : Fr K7) (κ : ℝ) {d : 𝓞 K7}
    (χ : QChar d) (x : 𝓞 K7) : ℂ :=
  ((wt x : ℂ) * qCharEval χ x - if χ = 1 then (κ : ℂ) else 0) * boxKernelA a X h x

private lemma boxProfileA_fiber {X : ℕ} (hX : 0 < X) (a : 𝓞 K7) (h : Fr K7) (κ : ℝ)
    {d : 𝓞 K7} (χ : QChar d) {I : Ideal (𝓞 K7)} (hI : I ≠ 0) :
    boxCross7 κ χ I * boxProfileA a X h χ (boxRadius7 X I) (emb (gen I)) =
      ∑ x ∈ (boxA a X).filter (fun x => spanI x = I), boxTermA a X h κ χ x := by
  let f (x : 𝓞 K7) := if spanI x = I then boxTermA a X h κ χ x else 0
  let g (u : (𝓞 K7)ˣ) := gen I * (u : 𝓞 K7)
  have hg : Function.Injective g := fun u v he =>
    Units.ext (mul_left_cancel₀ (gen_ne_zero hI) he)
  have hs : Function.support f ⊆ Set.range g := by
    intro x hx
    have he : spanI x = I := by
      by_contra hne
      exact hx (ite_eq_right hne)
    obtain ⟨u, hu⟩ := spanI_eq_iff_exists_unit.mp he
    exact ⟨u, hu.symm⟩
  have hzero (x : 𝓞 K7) (hx : x ∉ boxA a X) : f x = 0 := by
    simp [f, boxTermA, boxKernelA, bumpA_eq_zero_of_notMem_boxA hX hx]
  have hsum : ∑' x, f x = ∑ x ∈ boxA a X, f x := tsum_eq_sum hzero
  rw [Finset.sum_filter, ← hsum, ← hg.tsum_eq hs, boxProfileA_gen hX _ _ _ hI,
    ← tsum_mul_left]
  refine tsum_congr fun u => ?_
  have he : spanI (g u) = I := spanI_eq_iff_exists_unit.mpr ⟨u, rfl⟩
  rw [show f (g u) = boxTermA a X h κ χ (g u) from ite_eq_left he,
    boxTermA, wt, he, boxCross7]
  unfold g
  rw [qCharEval_mul]
  by_cases hχ : χ = 1
  · subst χ
    rw [ite_eq_left rfl, qCharEval_one_apply (d := d) (u : 𝓞 K7),
      ite_eq_left (qIsCoprime_unit d u)]
    ring
  · rw [ite_eq_right hχ]
    ring

private lemma boxCharErrorA_ideal_sum {X : ℕ} (hX : 0 < X) {a : 𝓞 K7} (h : Fr K7) (κ : ℝ)
    {d : 𝓞 K7} (χ : QChar d) {S : Finset (Ideal (𝓞 K7))}
    (hm : ∀ x ∈ boxA a X, spanI x ∈ S) (hs : ∀ I ∈ S, I ≠ 0) :
    boxCharErrorA a X h κ χ = ∑ I ∈ S,
      boxCross7 κ χ I * boxProfileA a X h χ (boxRadius7 X I) (emb (gen I)) := by
  calc
    _ = ∑ x ∈ boxA a X, boxTermA a X h κ χ x := by
      rw [boxCharErrorA, uSumA_eq_boxKernelA]
      by_cases hχ : χ = 1
      · simp only [boxTermA, hχ, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      · simp only [boxTermA, ite_eq_right hχ, sub_zero]
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to hm]
      exact Finset.sum_congr rfl fun I hI => (boxProfileA_fiber hX a h κ χ (hs I hI)).symm

/-! ### Radial shell decomposition and transfer from `ModeEstimateR7` -/

private def edge7 (P i : ℕ) : ℝ := 1 + (i : ℝ) / P
private def cut7 (X P i : ℕ) : ℕ := ⌊(edge7 P i * X) ^ deg K7⌋₊
private def shell7 (X P i : ℕ) : Finset (Ideal (𝓞 K7)) :=
  idealBall K7 (cut7 X P (i + 1)) \ idealBall K7 (cut7 X P i)
private def shells7 (X P D : ℕ) : Finset (Ideal (𝓞 K7)) :=
  idealBall K7 (cut7 X P (D * P)) \ idealBall K7 (cut7 X P 0)

private lemma edge7_ge (P i : ℕ) : 1 ≤ edge7 P i :=
  le_add_of_nonneg_right (by positivity)

private lemma edge7_pos (P i : ℕ) : 0 < edge7 P i :=
  zero_lt_one.trans_le (edge7_ge P i)

private lemma edge7_mono (P : ℕ) : Monotone (edge7 P) := by
  intro i j hij; unfold edge7; gcongr

private lemma edge7_last {P : ℕ} (hP : 1 ≤ P) (D : ℕ) : edge7 P (D * P) = D + (1 : ℝ) := by
  have hn : (P : ℝ) ≠ 0 := by positivity
  simp [edge7, hn, add_comm]

private lemma edge7_le {P i D : ℕ} (hP : 1 ≤ P) (hi : i ≤ D * P) :
    edge7 P i ≤ D + (1 : ℝ) := by
  rw [← edge7_last hP D]; exact edge7_mono P hi

private lemma cut7_mono (X P : ℕ) : Monotone (cut7 X P) := by
  intro i j hij
  apply Nat.floor_mono
  have he := edge7_pos P i
  have hm := edge7_mono P hij
  gcongr

private lemma cut7_ge {X : ℕ} (hX : 1 ≤ X) (P i : ℕ) : X ≤ cut7 X P i := by
  apply Nat.le_floor
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ = (X : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (X : ℝ) ^ deg K7 := pow_le_pow_right₀ hx (deg_pos K7)
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (edge7_ge P i)) _

private lemma cut7_le {P i D : ℕ} (hP : 1 ≤ P) (X : ℕ) (hi : i ≤ D * P) :
    (cut7 X P i : ℝ) ≤ (D + 1 : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7 := by
  have he := edge7_pos P i
  have hm := edge7_le hP hi
  refine (Nat.floor_le (by positivity : 0 ≤ (edge7 P i * X) ^ deg K7)).trans ?_
  rw [mul_pow]; gcongr

private lemma ball7_mono {X Y : ℕ} (hle : X ≤ Y) : idealBall K7 X ⊆ idealBall K7 Y := by
  intro I hi
  obtain ⟨hI, h⟩ := mem_idealBall.mp hi
  exact mem_idealBall.mpr ⟨hI, h.trans hle⟩

private lemma shell7_sum {G : Type} [AddCommGroup G] (X P D : ℕ) (f : Ideal (𝓞 K7) → G) :
    (∑ I ∈ shells7 X P D, f I) = ∑ i ∈ Finset.range (D * P), ∑ I ∈ shell7 X P i, f I := by
  rw [shells7, Finset.sum_sdiff_eq_sub (ball7_mono (cut7_mono X P (Nat.zero_le _)))]
  refine (Finset.sum_range_sub (fun i => ∑ I ∈ idealBall K7 (cut7 X P i), f I) (D * P)).symm.trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    (Finset.sum_sdiff_eq_sub (ball7_mono (cut7_mono X P (Nat.le_succ i)))).symm

private lemma shell7_radius {X P i : ℕ} (hX : 0 < X) {I : Ideal (𝓞 K7)} (hI : I ∈ shell7 X P i) :
    I ≠ 0 ∧ edge7 P i ≤ boxRadius7 X I ∧ boxRadius7 X I ≤ edge7 P i + 1 / (P : ℝ) := by
  obtain ⟨hu, hl⟩ := Finset.mem_sdiff.mp hI
  obtain ⟨hn, hb⟩ := mem_idealBall.mp hu
  have hl' : cut7 X P i < Ideal.absNorm I :=
    lt_of_not_ge fun h => hl (mem_idealBall.mpr ⟨hn, h⟩)
  have he := edge7_pos P i
  have hs := edge7_pos P (i + 1)
  have hx : (0 : ℝ) < X := by positivity
  have heq : edge7 P i + 1 / (P : ℝ) = edge7 P (i + 1) := by
    simp [edge7, add_div, add_assoc]
  rw [heq, boxRadius7, one_div, le_div_iff₀ hx, div_le_iff₀ hx]
  refine ⟨hn, ?_, ?_⟩
  · have hlt : (edge7 P i * X) ^ deg K7 < (Ideal.absNorm I : ℝ) := Nat.lt_of_floor_lt hl'
    have h := Real.rpow_le_rpow (by positivity) hlt.le (by positivity : 0 ≤ (deg K7 : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) (deg_pos K7).ne'] at h
  · have hle : (Ideal.absNorm I : ℝ) ≤ (edge7 P (i + 1) * X) ^ deg K7 :=
      (Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))
    have h := Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ (deg K7 : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) (deg_pos K7).ne'] at h

private lemma boxA_mem_shells7 {X P D : ℕ} (hX : 0 < X) (hP : 1 ≤ P) {a : 𝓞 K7}
    (ha : ∀ v, geoConst K7 + 2 ≤ realVal a v) (hD : ‖emb a‖ + geoConst K7 ≤ D)
    {x : 𝓞 K7} (hx : x ∈ boxA a X) : spanI x ∈ shells7 X P D := by
  have ha1 : ∀ v, geoConst K7 + 1 ≤ realVal a v := fun v => by linarith [ha v]
  have hx' : (0 : ℝ) < X := by positivity
  have hel : (X : ℝ) ^ deg K7 < (nrm x : ℝ) := by
    refine lt_of_lt_of_le (pow_lt_pow_left₀ (by linarith : (X : ℝ) < 2 * X)
      hx'.le (deg_pos K7).ne') (nrm_lower_of_le_emb (by positivity) fun v => ?_)
    exact (mul_le_mul_of_nonneg_right (by linarith [ha v] : 2 ≤ realVal a v - geoConst K7)
      hx'.le).trans (norm_emb_boxA_bounds ha1 hx v).1
  have hn : spanI x ≠ 0 := by
    rw [Ne, spanI_eq_zero, ← nrm_eq_zero]
    exact Nat.ne_of_gt (by exact_mod_cast (lt_trans (by positivity) hel : (0 : ℝ) < nrm x))
  refine Finset.mem_sdiff.mpr ⟨mem_idealBall.mpr ⟨hn, ?_⟩, ?_⟩
  · rw [absNorm_spanI, cut7, edge7_last hP]
    apply Nat.le_floor
    refine nrm_upper_of_emb_le (by positivity) fun v => (norm_emb_boxA_bounds ha1 hx v).2.trans ?_
    exact mul_le_mul_of_nonneg_right (hD.trans (le_add_of_nonneg_right zero_le_one)) hx'.le
  · intro h
    have h' := (mem_idealBall.mp h).2
    rw [absNorm_spanI, cut7, show edge7 P 0 = 1 by simp [edge7], one_mul] at h'
    exact hel.not_ge ((Nat.cast_le.mpr h').trans (Nat.floor_le (by positivity)))

private lemma cross7_bound {X P D : ℕ} (hX : 0 < X) (hl : 1 ≤ Real.log X) (hP : 1 ≤ P)
    (κ : ℝ) {d : 𝓞 K7} (hd : d ≠ 0) (χ : QChar d) {I : Ideal (𝓞 K7)}
    (hI : I ∈ shells7 X P D) :
    ‖boxCross7 κ χ I‖ ≤ (Real.log ((D + 1 : ℝ) ^ deg K7) + |κ| + deg K7) * Real.log X := by
  have hD : (1 : ℝ) ≤ (D + 1 : ℝ) ^ deg K7 :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg D))
  have hn := Real.log_nonneg hD
  obtain ⟨hI0, hN⟩ := mem_idealBall.mp (Finset.mem_sdiff.mp hI).1
  have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI0)
  have hb := Real.log_le_log (by positivity : 0 < (Ideal.absNorm I : ℝ))
    ((Nat.cast_le.mpr hN).trans (cut7_le hP X (le_refl (D * P))))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow (X : ℝ)] at hb
  have hv := vm_nonneg I
  have hif : ‖if χ = 1 then (κ : ℂ) else 0‖ ≤ |κ| := by split <;> simp
  refine (norm_sub_le _ _).trans (le_trans (add_le_add
    (show ‖(vm I : ℂ) * qCharEval χ (gen I)‖ ≤ vm I from ?_) hif) ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
    exact mul_le_of_le_one_right hv (norm_qCharEval_le_one hd _ _)
  · have hlog := le_mul_of_one_le_right (add_nonneg hn (abs_nonneg κ)) hl
    linarith only [hlog, (vm_le_log_absNorm I).trans hb]

private lemma total_cross7_bound (κ : ℝ) (D : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {X P : ℕ}, 0 < X → 1 ≤ Real.log X → 1 ≤ P →
    ∀ {d : 𝓞 K7}, d ≠ 0 → ∀ χ : QChar d,
    (∑ i ∈ Finset.range (D * P), ∑ I ∈ shell7 X P i, ‖boxCross7 κ χ I‖) ≤
      C * (X : ℝ) ^ deg K7 * Real.log X := by
  obtain ⟨G, hG, hg⟩ := card_idealBall_le K7
  let S := (D + 1 : ℝ) ^ deg K7
  let B := Real.log S + |κ| + (deg K7 : ℝ)
  have hS : 1 ≤ S := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg D))
  have hB : 0 ≤ B := add_nonneg
    (add_nonneg (Real.log_nonneg hS) (abs_nonneg _)) (Nat.cast_nonneg _)
  refine ⟨G * S * B + 1, le_add_of_nonneg_left (by positivity), ?_⟩
  intro X P hX hl hP d hd χ
  have hcard : ((shells7 X P D).card : ℝ) ≤ G * (S * (X : ℝ) ^ deg K7) := by
    have h1 : shells7 X P D ⊆ idealBall K7 (cut7 X P (D * P)) := Finset.sdiff_subset
    exact (Nat.cast_le.mpr (Finset.card_le_card h1)).trans
      ((hg _).trans (mul_le_mul_of_nonneg_left (cut7_le hP X le_rfl) (by positivity)))
  rw [← shell7_sum X P D (fun I => ‖boxCross7 κ χ I‖)]
  calc
    _ ≤ ∑ _I ∈ shells7 X P D, B * Real.log X :=
      Finset.sum_le_sum fun _ hI => cross7_bound hX hl hP κ hd χ hI
    _ = ((shells7 X P D).card : ℝ) * (B * Real.log X) := by simp
    _ ≤ G * (S * (X : ℝ) ^ deg K7) * (B * Real.log X) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = G * S * B * (X : ℝ) ^ deg K7 * Real.log X := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

private lemma shell_approxA (a : 𝓞 K7) (D : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {X P Q : ℕ}, 0 < X → 1 ≤ P → ∀ {h : Fr K7}, near Q X h →
      ∀ {d : 𝓞 K7}, d ≠ 0 → ∀ χ : QChar d, ∀ i : ℕ, i < D * P →
      ∃ c : RIdx K7 → ℂ, (∀ me, ‖c me‖ ≤ A) ∧ (∀ me, ¬ ModeCompatR χ me → c me = 0) ∧
        ∀ I ∈ shell7 X P i,
          ‖boxProfileA a X h χ (boxRadius7 X I) (emb (gen I)) -
            ∑ me ∈ freqBox (Fin (NumberField.Units.rank K7)) (P ^ 2) ×ˢ
              (Finset.univ : Finset (InfinitePlace K7 → Bool)),
              c me * modeR χ me (emb (gen I))‖ ≤ A * (Q + 1 : ℝ) / P := by
  obtain ⟨C, hC, hc⟩ := boxProfileA_uniform a
    (le_add_of_nonneg_left (Nat.cast_nonneg D) : 1 ≤ (D : ℝ) + 1)
  obtain ⟨B, hB, hb⟩ := exists_modeR_approx K7
  have ha : C ≤ C + 2 * B * C := le_add_of_nonneg_right (by positivity)
  refine ⟨C + 2 * B * C, hC.trans ha, ?_⟩
  intro X P Q hX hP h hh d hd χ i hi
  obtain ⟨hs, ht, hr⟩ := hc hX hh hd χ (edge7 P i) (edge7_ge P i) (edge7_le hP hi.le)
  obtain ⟨c, hcc, hcm, hcf⟩ := hb hd χ (boxProfileA a X h χ (edge7 P i))
    C (C * (Q + 1 : ℝ)) (by positivity) (by positivity) hs
    (fun x _ _ hu => boxProfileA_smul _ _ _ _ _ x hu)
    (fun x _ u => boxProfileA_unit _ _ _ _ _ x u) ht (P ^ 2) (Nat.one_le_pow _ _ hP)
  refine ⟨c, fun me => (hcc me).trans ha, hcm, ?_⟩
  intro I hI
  obtain ⟨hne, hl, hu⟩ := shell7_radius hX hI
  have hp : |boxRadius7 X I - edge7 P i| ≤ 1 / (P : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith only [hu]
  have hf := hcf (embR' (gen I)) (embR'_ne_zero (gen_ne_zero hne))
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg P), ofRealArch_embR', ← Finset.sum_product'] at hf
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (boxProfileA a X h χ (edge7 P i) (emb (gen I))) _).trans ?_
  refine (add_le_add ((hr I hne _ ((edge7_ge P i).trans hl)).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))) hf).trans ?_
  have hq : C ≤ C * (Q + 1 : ℝ) := le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_left (Nat.cast_nonneg Q))
  calc
    _ ≤ C * (Q + 1 : ℝ) * (1 / P) + B * (C * (Q + 1 : ℝ) + C * (Q + 1 : ℝ)) / P := by gcongr
    _ = _ := by ring

private lemma poly_bound7 {ι μ : Type} (T : Finset ι) (U : Finset μ) (g f : ι → ℂ)
    (a : μ → ℂ) (w : μ → ι → ℂ) {E H : ℝ}
    (hf : ∀ I ∈ T, ‖f I - ∑ m ∈ U, a m * w m I‖ ≤ E)
    (hw : ∀ m ∈ U, ‖a m * ∑ I ∈ T, g I * w m I‖ ≤ H) :
    ‖∑ I ∈ T, g I * f I‖ ≤ (∑ I ∈ T, ‖g I‖) * E + (U.card : ℝ) * H := by
  refine (norm_le_norm_sub_add _ (∑ I ∈ T, g I * ∑ m ∈ U, a m * w m I)).trans ?_
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    apply norm_sum_le_of_le
    intro I hI
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hf I hI) (norm_nonneg _)
  · have he : (∑ I ∈ T, g I * ∑ m ∈ U, a m * w m I) =
        ∑ m ∈ U, a m * ∑ I ∈ T, g I * w m I := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [he]
    exact (norm_sum_le_of_le U (n := fun _ => H) hw).trans (by simp)

private lemma freq_le7 {ι : Type} [Fintype ι] {M : ℕ} {m : ι → ℤ} (hm : m ∈ freqBox ι M) :
    ‖fun i => (m i : ℝ)‖ ≤ M := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have h : |m i| ≤ (M : ℤ) := abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hm i))
  exact_mod_cast h

private lemma mode_shell7 {X P D B k : ℕ} (hX : 2 ≤ X) (hl : 1 ≤ Real.log X) (hP : 1 ≤ P)
    {C : ℝ} (hC : 0 < C) (κ : ℝ) {d : 𝓞 K7} (hn : nrm d ≤ P) (χ : QChar d)
    {me : RIdx K7} (hm : me.1 ∈ freqBox (Fin (NumberField.Units.rank K7)) (P ^ 2))
    (he : ∀ N : ℕ, 2 ≤ N → ‖∑ I ∈ idealBall K7 N, boxCross7 κ χ I * modeR χ me (emb (gen I))‖ ≤
      C * ((nrm d : ℝ) + ‖fun i => (me.1 i : ℝ)‖ + 2) ^ k * N / Real.log N ^ B)
    {i : ℕ} (hi : i < D * P) :
    ‖∑ I ∈ shell7 X P i, boxCross7 κ χ I * modeR χ me (emb (gen I))‖ ≤
      2 * (C * (4 * (P : ℝ) ^ 2) ^ k * ((D + 1 : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7) / Real.log X ^ B) := by
  have hc : (nrm d : ℝ) + ‖fun i => (me.1 i : ℝ)‖ + 2 ≤ 4 * (P : ℝ) ^ 2 := by
    have h₁ : (nrm d : ℝ) ≤ P := by exact_mod_cast hn
    have h₂ := freq_le7 hm
    rw [Nat.cast_pow] at h₂
    have hp : (1 : ℝ) ≤ P := by exact_mod_cast hP
    nlinarith only [h₁, h₂, hp, sq_nonneg ((P : ℝ) - 1)]
  have hend (j : ℕ) (hj : j ≤ D * P) :
      ‖∑ I ∈ idealBall K7 (cut7 X P j), boxCross7 κ χ I * modeR χ me (emb (gen I))‖ ≤
      C * (4 * (P : ℝ) ^ 2) ^ k * ((D + 1 : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7) / Real.log X ^ B := by
    have hge := cut7_ge (show 1 ≤ X by omega) P j
    have hu := cut7_le hP X hj
    have hlo := Real.log_le_log (by positivity : 0 < (X : ℝ)) (Nat.cast_le.mpr hge)
    refine (he _ (hX.trans hge)).trans ?_
    exact div_le_div₀ (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) hC.le)
        hu (by positivity) (by positivity)) (by positivity)
      (pow_le_pow_left₀ (by positivity) hlo _)
  rw [shell7, Finset.sum_sdiff_eq_sub (ball7_mono (cut7_mono X P (Nat.le_succ i))), two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hend _ hi) (hend _ hi.le))

private lemma combine7 {Y L Z P A G D C R E : ℝ} (t k B : ℕ)
    (hY : 0 ≤ Y) (hL : 0 ≤ L) (hZ : 0 ≤ Z) (hP : 1 ≤ P)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hC : 0 ≤ C) (hR : 0 ≤ R) (hE : 0 ≤ E) :
    G * Y * L * (A * Z / P) +
      D * P * ((2 * P ^ 2 + 1) ^ t * E * (A * (2 * (C * (4 * P ^ 2) ^ k * (R * Y) / L ^ B)))) ≤
    max (G * A) (D * 3 ^ t * E * A * 2 * C * 4 ^ k * R) * Y *
      (Z * L / P + P ^ (1 + 2 * t + 2 * k) / L ^ B) := by
  have h : 2 * P ^ 2 + 1 ≤ 3 * P ^ 2 := by nlinarith only [hP, sq_nonneg (P - 1)]
  calc
    _ ≤ G * Y * L * (A * Z / P) +
        D * P * ((3 * P ^ 2) ^ t * E * (A * (2 * (C * (4 * P ^ 2) ^ k * (R * Y) / L ^ B)))) := by
      gcongr
    _ = G * A * Y * (Z * L / P) +
        D * 3 ^ t * E * A * 2 * C * 4 ^ k * R * Y * (P ^ (1 + 2 * t + 2 * k) / L ^ B) := by
      rw [mul_pow 3, mul_pow 4, pow_add, pow_add, pow_mul, pow_mul]; ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hY) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hY) (by positivity))

private lemma character_boundA {κ : ℝ} (hm : ModeEstimateR7 κ) {a : 𝓞 K7}
    (ha : ∀ v, geoConst K7 + 2 ≤ realVal a v) :
    ∃ T : ℕ, ∀ B : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ {X P Q : ℕ}, 2 ≤ X → 1 ≤ Real.log X → 1 ≤ P → ∀ {h : Fr K7}, near Q X h →
      ∀ {d : 𝓞 K7}, d ≠ 0 → nrm d ≤ P → ∀ χ : QChar d, ‖boxCharErrorA a X h κ χ‖ ≤
        C * (X : ℝ) ^ deg K7 *
          ((Q + 1 : ℝ) * Real.log X / P + (P : ℝ) ^ T / Real.log X ^ B) := by
  obtain ⟨D, hD⟩ := exists_nat_gt (‖emb a‖ + geoConst K7)
  obtain ⟨A, hA, ha'⟩ := shell_approxA a D
  obtain ⟨G, hG, hg⟩ := total_cross7_bound κ D
  obtain ⟨k, hk⟩ := hm
  let t := NumberField.Units.rank K7
  let Ec : ℝ := (Fintype.card (InfinitePlace K7 → Bool) : ℝ)
  refine ⟨1 + 2 * t + 2 * k, ?_⟩
  intro B
  obtain ⟨C, hC, he⟩ := hk B
  let R := (D + 1 : ℝ) ^ deg K7
  refine ⟨max (G * A) ((D : ℝ) * 3 ^ t * Ec * A * 2 * C * 4 ^ k * R),
    (one_le_mul_of_one_le_of_one_le hG hA).trans (le_max_left _ _), ?_⟩
  intro X P Q hX hl hP h hh d hd hn χ
  have hX' : 0 < X := by omega
  have hp : (1 : ℝ) ≤ P := by exact_mod_cast hP
  let E := A * (Q + 1 : ℝ) / P
  let H := 2 * (C * (4 * (P : ℝ) ^ 2) ^ k * (R * (X : ℝ) ^ deg K7) / Real.log X ^ B)
  let U := freqBox (Fin (NumberField.Units.rank K7)) (P ^ 2) ×ˢ
    (Finset.univ : Finset (InfinitePlace K7 → Bool))
  have hR : 0 ≤ R := by unfold R; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hEc : 0 ≤ Ec := Nat.cast_nonneg _
  rw [boxCharErrorA_ideal_sum hX' h κ χ
      (fun _ hx => boxA_mem_shells7 hX' hP ha hD.le hx)
      (fun _ hI => (mem_idealBall.mp (Finset.mem_sdiff.mp hI).1).1), shell7_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range (D * P),
        ((∑ I ∈ shell7 X P i, ‖boxCross7 κ χ I‖) * E + (U.card : ℝ) * (A * H)) := by
      apply norm_sum_le_of_le
      intro i hi
      have hi' := Finset.mem_range.mp hi
      obtain ⟨c, hc₁, hc₂, hcf⟩ := ha' hX' hP hh hd χ i hi'
      refine poly_bound7 _ U (boxCross7 κ χ)
        (fun I => boxProfileA a X h χ (boxRadius7 X I) (emb (gen I))) c
        (fun me I => modeR χ me (emb (gen I))) hcf ?_
      intro me hmem
      by_cases hmc : ModeCompatR χ me
      · rw [norm_mul]
        exact mul_le_mul (hc₁ _)
          (mode_shell7 hX hl hP hC κ hn χ (Finset.mem_product.mp hmem).1 (he hd χ me hmc) hi')
          (norm_nonneg _) (by positivity)
      · rw [hc₂ me hmc, zero_mul, norm_zero]
        positivity
    _ = (∑ i ∈ Finset.range (D * P), ∑ I ∈ shell7 X P i, ‖boxCross7 κ χ I‖) * E +
        (D : ℝ) * P * ((2 * (P : ℝ) ^ 2 + 1) ^ t * Ec * (A * H)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      simp only [U, Finset.card_product, card_freqBox, Fintype.card_fin, Finset.card_univ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, t, Ec]
    _ ≤ G * (X : ℝ) ^ deg K7 * Real.log X * E +
        (D : ℝ) * P * ((2 * (P : ℝ) ^ 2 + 1) ^ t * Ec * (A * H)) := by
      exact add_le_add_left (mul_le_mul_of_nonneg_right (hg hX' hl hP hd χ) hE) _
    _ ≤ _ := combine7 t k B (by positivity) (by positivity) (by positivity) hp
      (by positivity) (by positivity) hC.le hR hEc

private lemma box_log_balance7 {A B T S : ℕ} {L Q P C Y : ℝ}
    (hL : 1 ≤ L) (hq : Q ≤ L ^ A) (hp : L ^ (A + 1 + (B + 1)) ≤ P) (hu : P ≤ L ^ S)
    (hC : 1 ≤ C) (hc : 3 * C ≤ L) (hy : 0 ≤ Y) :
    C * Y * ((Q + 1) * L / P + P ^ T / L ^ (S * T + (B + 1))) ≤ Y / L ^ B := by
  have hq' : Q + 1 ≤ 2 * L ^ A := by linarith only [hq, one_le_pow₀ (n := A) hL]
  have hp' : 0 < P := lt_of_lt_of_le (by positivity) hp
  have h₁ : (Q + 1) * L / P ≤ 2 / L ^ (B + 1) := by
    calc
      _ ≤ 2 * L ^ (A + 1) / L ^ (A + 1 + (B + 1)) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) hp
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hq' (by positivity)
      _ = _ := by rw [pow_add L (A + 1)]; field_simp
  have h₂ : P ^ T / L ^ (S * T + (B + 1)) ≤ 1 / L ^ (B + 1) := by
    calc
      _ ≤ (L ^ S) ^ T / L ^ (S * T + (B + 1)) := by gcongr
      _ = _ := by rw [pow_add, pow_mul]; field_simp
  calc
    _ ≤ C * Y * (2 / L ^ (B + 1) + 1 / L ^ (B + 1)) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity)
    _ = (3 * C) * Y / L ^ (B + 1) := by ring
    _ ≤ L * Y / L ^ (B + 1) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

private lemma box_character_estimateA {κ : ℝ} (hm : ModeEstimateR7 κ) {a : 𝓞 K7}
    (ha : ∀ v, geoConst K7 + 2 ≤ realVal a v) (A B J : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ {h : Fr K7}, near (scale A X) X h →
      ∀ {d : 𝓞 K7}, d ≠ 0 → (nrm d : ℝ) ≤ Real.log (X : ℝ) ^ J →
      ∀ χ : QChar d, ‖boxCharErrorA a X h κ χ‖ ≤ skipBound K7 B X := by
  obtain ⟨T, ht⟩ := character_boundA hm ha
  let D := max (A + 1 + (B + 1)) J
  obtain ⟨C, hC, he⟩ := ht ((D + 1) * T + (B + 1))
  filter_upwards [eventually_ge_atTop 2, Minor.log_ge 1, Minor.log_ge (3 * C),
    Minor.scale_large D 1] with X hX hl hcl hp
  rw [one_mul] at hp
  intro h hh d hd hn χ
  have hnd : nrm d ≤ scale (D + 1) X :=
    Nat.cast_le (α := ℝ) |>.mp (hn.trans
      ((pow_le_pow_right₀ hl (le_max_right _ _)).trans hp))
  exact (he hX hl (Minor.scale_pos (D + 1) hl) hh hd hnd χ).trans
    (box_log_balance7 hl (Minor.scale_le A X)
      ((pow_le_pow_right₀ hl (le_max_left _ J)).trans hp)
      (Minor.scale_le (D + 1) X) hC hcl (by positivity))

/-- Major-arc prime estimate for any totally-positive shifted box `boxA a X`. -/
theorem box_major_estimateA {a : 𝓞 K7} (ha : ∀ v, geoConst K7 + 2 ≤ realVal a v) :
    MajorEstimateA a (dedekindZeta_residue K7)⁻¹ := by
  intro A B
  let J := A * deg K7
  filter_upwards [Minor.log_ge 3, box_character_estimateA mode_pnt7 ha A (B + (J + 1)) J] with X hL he
  intro r h hr hrA hh
  let q := addOrderOf r
  have hq : (q : 𝓞 K7) ≠ 0 := by exact_mod_cast hr.ne'
  have hl : 1 ≤ Real.log (X : ℝ) := by linarith only [hL]
  have hqJ : (q : ℝ) ^ deg K7 ≤ Real.log (X : ℝ) ^ J := by
    rw [show J = A * deg K7 from rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((Nat.cast_le.mpr hrA).trans (Minor.scale_le A X)) _
  have hn : (nrm (q : 𝓞 K7) : ℝ) ≤ Real.log (X : ℝ) ^ J := by
    rwa [nrm_natCast, Nat.cast_pow]
  have h1 : (nrm (1 : 𝓞 K7) : ℝ) ≤ Real.log (X : ℝ) ^ J := by
    have heq : nrm (1 : 𝓞 K7) = 1 := by simpa using nrm_natCast K7 1
    simpa only [heq, Nat.cast_one] using (one_le_pow₀ (n := J) hl)
  have h0 : near (scale A X) X (0 : Fr K7) := by
    rw [near, width_zero]; positivity
  have hq' : (q : ℝ) ^ deg K7 + 2 ≤ Real.log (X : ℝ) ^ (J + 1) := by
    rw [pow_succ]
    have hp := one_le_pow₀ (n := J) hl
    linarith only [hqJ, hp, mul_le_mul_of_nonneg_left hL (zero_le_one.trans hp)]
  refine (box_major_reductionA a X r h (dedekindZeta_residue K7)⁻¹ (q := q) rfl hr
    (Minor.skip_nonneg K7 (B + (J + 1)) X) (he hh hq hn)
    (he h0 one_ne_zero h1 1) (he h0 hq hn 1)).trans ?_
  exact (mul_le_mul_of_nonneg_right hq' (Minor.skip_nonneg _ _ _)).trans_eq
    (Minor.skip_mul K7 B (J + 1) (zero_lt_one.trans_le hl))

end Shanks7
end
