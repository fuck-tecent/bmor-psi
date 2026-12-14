import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.BoxWeight
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.BoxMode

/- Sum the rescaled box weight over all generators of an ideal.
On a fixed bounded set of directions, only finitely many units contribute.
The same set of units works for every frequency and every side parameter. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

def boxDirection (z : Arch K) : Arch K := (archRadius z)⁻¹ • z

private def boxRaw (c : ℤ) (X : ℕ) (h : Fr K) {d : 𝓞 K} (χ : QChar d)
    (z : Arch K) : ℂ :=
  ∑' u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * boxWeight c X h (emb (u : 𝓞 K) * z)

def boxProfile (c : ℤ) (X : ℕ) (h : Fr K) {d : 𝓞 K} (χ : QChar d)
    (r : ℝ) (z : Arch K) : ℂ :=
  boxRaw c X h χ (r • boxDirection z)

omit [IsTotallyComplex K] in
lemma boxDirection_smul (z : Arch K) {a : ℝ} (ha : 0 < a) :
    boxDirection (a • z) = boxDirection z := by
  rw [boxDirection, boxDirection, archRadius_smul ha, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

lemma boxProfile_smul (c : ℤ) (X : ℕ) (h : Fr K) {d : 𝓞 K} (χ : QChar d)
    (r : ℝ) (z : Arch K) {a : ℝ} (ha : 0 < a) :
    boxProfile c X h χ r (a • z) = boxProfile c X h χ r z := by
  rw [boxProfile, boxProfile, boxDirection_smul z ha]

lemma boxProfile_unit (c : ℤ) (X : ℕ) (h : Fr K) {d : 𝓞 K} (χ : QChar d)
    (r : ℝ) (z : Arch K) (u : (𝓞 K)ˣ) :
    qCharEval χ (u : 𝓞 K) * boxProfile c X h χ r (emb (u : 𝓞 K) * z) =
      boxProfile c X h χ r z := by
  have he : r • boxDirection (emb (u : 𝓞 K) * z) = emb (u : 𝓞 K) * (r • boxDirection z) := by
    rw [boxDirection, boxDirection, archRadius_unit_mul, mul_smul_comm, mul_smul_comm]
  rw [boxProfile, boxProfile, he, boxRaw, boxRaw, ← tsum_mul_left]
  refine Eq.trans ?_ ((Equiv.mulRight u).tsum_eq (fun v =>
    qCharEval χ (v : 𝓞 K) * boxWeight c X h (emb (v : 𝓞 K) * (r • boxDirection z))))
  refine tsum_congr fun v => ?_
  rw [show (Equiv.mulRight u) v = v * u from rfl, Units.val_mul, qCharEval_mul, emb_mul, mul_assoc (emb (v : 𝓞 K))]
  ring

private lemma boxRaw_finite {c : ℤ} {D : ℝ} (hD : 1 ≤ D)
    (X : ℕ) (h : Fr K) {d : 𝓞 K} (χ : QChar d) {z : Arch K}
    (hz : ∀ v, 1 / D ≤ ‖z v‖) :
    boxRaw c X h χ z =
      ∑ u ∈ (finite_bounded_units K
        ((‖(archFw K).toContinuousLinearMap‖ + ‖(c : Arch K)‖) * D)).toFinset,
        qCharEval χ (u : 𝓞 K) * boxWeight c X h (emb (u : 𝓞 K) * z) := by
  apply tsum_eq_sum
  intro u hu
  suffices he : boxWeight c X h (emb (u : 𝓞 K) * z) = 0 by rw [he, mul_zero]
  by_contra hn
  have hb := boxWeight_support hn
  apply hu
  rw [Set.Finite.mem_toFinset]
  intro v
  have hp := (norm_le_pi_norm _ v).trans hb
  rw [Pi.mul_apply, norm_mul] at hp
  rw [← div_le_iff₀ (zero_lt_one.trans_le hD), div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left (hz v) (norm_nonneg _)).trans hp

private theorem boxRaw_uniform (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (c : ℤ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {X Q : ℕ}, 0 < X → ∀ {h : Fr K}, near Q X h →
      ∀ {d : 𝓞 K}, d ≠ 0 → ∀ χ : QChar d,
      (∀ z : Arch K, (∀ v, 1 / D ≤ ‖z v‖) → ‖boxRaw c X h χ z‖ ≤ B) ∧
      (∀ z w : Arch K, (∀ v, 1 / D ≤ ‖z v‖) → (∀ v, 1 / D ≤ ‖w v‖) →
        ‖boxRaw c X h χ z - boxRaw c X h χ w‖ ≤ B * (Q + 1 : ℝ) * ‖z-w‖) := by
  let T := (‖(archFw K).toContinuousLinearMap‖ + ‖(c : Arch K)‖) * D
  let U := (finite_bounded_units K T).toFinset
  let B := max 1 (max (U.card : ℝ) ((U.card : ℝ) * boxLip K * T))
  have hcard : (U.card : ℝ) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hlip : (U.card : ℝ) * boxLip K * T ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, le_max_left _ _, ?_⟩
  intro X Q hX h hh d hd χ
  have he : ∀ z : Arch K, (∀ v, 1 / D ≤ ‖z v‖) →
      boxRaw c X h χ z = ∑ u ∈ U,
        qCharEval χ (u : 𝓞 K) * boxWeight c X h (emb (u : 𝓞 K) * z) :=
    fun _ hz => boxRaw_finite hD X h χ hz
  constructor
  · intro z hz
    rw [he z hz]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _u ∈ U, (1:ℝ)) (Finset.sum_le_sum fun u _ => ?_) ?_
    · rw [norm_mul, norm_qCharEval_unit hd, one_mul]
      exact norm_boxWeight _ _ _ _
    · simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hcard
  · intro z w hz hw
    rw [he z hz, he w hw, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hb := boxLip_nonneg K
    refine le_trans (b := ∑ _u ∈ U, boxLip K * (Q + 1 : ℝ) * (T * ‖z-w‖))
      (Finset.sum_le_sum fun u hu => ?_) ?_
    · have hT : 0 ≤ T := by unfold T; have := zero_lt_one.trans_le hD; positivity
      have hu' : ‖emb (u : 𝓞 K)‖ ≤ T :=
        (pi_norm_le_iff_of_nonneg hT).mpr ((Set.Finite.mem_toFinset _).mp hu)
      rw [← mul_sub, norm_mul, norm_qCharEval_unit hd, one_mul]
      refine (boxWeight_lipschitz hX hh _ _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← mul_sub]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hu' (norm_nonneg _))
    · rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ = (U.card : ℝ) * boxLip K * T * (Q + 1 : ℝ) * ‖z-w‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlip (by positivity)) (norm_nonneg _)

private theorem boxPoint_bounds (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ s : DIdx K → ℝ, ‖s‖ ≤ 2 → ∀ v, 1 / C ≤ ‖archPoint s v‖) ∧
      (∀ s t : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
        ‖archPoint s - archPoint t‖ ≤ C * ‖s-t‖) := by
  let S := Metric.closedBall (0 : DIdx K → ℝ) 2
  have hc : IsCompact S := isCompact_closedBall _ _
  have hp : ContDiff ℝ 1 (archPoint (K := K)) := by
    refine contDiff_pi.2 fun v => ?_
    simp only [archPoint, dirE_exp, logLin, phaseLin, ← Complex.ofRealCLM_apply]
    fun_prop
  obtain ⟨L, hL⟩ := hp.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) hc
  have hinv : Continuous (fun s : DIdx K → ℝ => (archPoint s)⁻¹) := by
    refine continuous_pi fun v => ?_
    exact ((continuous_apply v).comp hp.continuous).inv₀ (fun s => archPoint_ne_zero s v)
  obtain ⟨T, hT⟩ := hc.exists_bound_of_continuousOn hinv.continuousOn
  let C := max 1 (max T (L : ℝ))
  have hC : 1 ≤ C := le_max_left _ _
  have ht : T ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hl : (L : ℝ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hmem (s : DIdx K → ℝ) (hs : ‖s‖ ≤ 2) : s ∈ S := by
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using hs
  refine ⟨C, hC, ?_, ?_⟩
  · intro s hs v
    have h := (norm_le_pi_norm _ v).trans ((hT s (hmem s hs)).trans ht)
    rw [Pi.inv_apply, norm_inv] at h
    rw [one_div, inv_le_comm₀ (zero_lt_one.trans_le hC)
      (norm_pos_iff.mpr (archPoint_ne_zero s v))]
    exact h
  · intro s t hs ht'
    have hh := hL.dist_le_mul s (hmem s hs) t (hmem t ht')
    rw [dist_eq_norm, dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

variable [IsPrincipalIdealRing (𝓞 K)]

private theorem boxGen_bounds (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ I : Ideal (𝓞 K), I ≠ 0 →
      ‖boxDirection (emb (gen I))‖ ≤ C ∧
      ∀ v, 1 / C ≤ ‖boxDirection (emb (gen I)) v‖ := by
  obtain ⟨C, hC, hb⟩ := gen_emb_bounds K
  refine ⟨C, hC, ?_⟩
  intro I hI
  have hpos := archRadius_pos (emb_ne_zero (gen_ne_zero hI))
  have he (v : InfinitePlace K) :
      ‖boxDirection (emb (gen I)) v‖ = ‖emb (gen I) v‖ / archRadius (emb (gen I)) := by
    rw [boxDirection, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos), div_eq_inv_mul]
  constructor
  · refine (pi_norm_le_iff_of_nonneg (zero_le_one.trans hC)).mpr fun v => ?_
    rw [he, div_le_iff₀ hpos, archRadius_emb, nrm_gen]
    exact (hb I v).2
  · intro v
    rw [he, le_div_iff₀ hpos, archRadius_emb, nrm_gen, one_div, inv_mul_eq_div]
    exact (hb I v).1

omit [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)] in
private lemma box_scaled_lower {z : Arch K} {D C : ℝ} (hc : 1 ≤ C) (hcd : C ≤ D)
    (hz : ∀ v, 1 / C ≤ ‖z v‖) {r : ℝ} (hr : 1 ≤ r) :
    ∀ v, 1 / D ≤ ‖(r • z) v‖ := by
  intro v
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hr)]
  exact (div_le_div_of_nonneg_left zero_le_one (zero_lt_one.trans_le hc) hcd).trans
    ((hz v).trans (le_mul_of_one_le_left (norm_nonneg _) hr))

/-- Uniform bounds on the angular variable and on the radial variable.
For the latter only the values at the chosen balanced generators are needed. -/
theorem boxProfile_uniform (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (c : ℤ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Q : ℕ}, 0 < X → ∀ {h : Fr K}, near Q X h →
      ∀ {d : 𝓞 K}, d ≠ 0 → ∀ χ : QChar d, ∀ r : ℝ, 1 ≤ r → r ≤ R →
      (∀ s : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖boxProfile c X h χ r (archPoint s)‖ ≤ C) ∧
      (∀ s t : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
        ‖boxProfile c X h χ r (archPoint s) - boxProfile c X h χ r (archPoint t)‖ ≤
          C * (Q + 1 : ℝ) * ‖s-t‖) ∧
      (∀ I : Ideal (𝓞 K), I ≠ 0 → ∀ u : ℝ, 1 ≤ u →
        ‖boxProfile c X h χ u (emb (gen I)) - boxProfile c X h χ r (emb (gen I))‖ ≤
          C * (Q + 1 : ℝ) * |u-r|) := by
  obtain ⟨A, hA, ha, hl⟩ := boxPoint_bounds K
  obtain ⟨G, hG, hg⟩ := boxGen_bounds K
  let D := max A G
  have haD : A ≤ D := le_max_left _ _
  have hgD : G ≤ D := le_max_right _ _
  obtain ⟨B, hB, hb⟩ := boxRaw_uniform K c (hA.trans haD)
  let C := B * R * D
  have hc : B ≤ C := (le_mul_of_one_le_right (zero_le_one.trans hB) hR).trans
    (le_mul_of_one_le_right (by positivity) (hA.trans haD))
  refine ⟨C, hB.trans hc, ?_⟩
  intro X Q hX h hh d hd χ r hr hrR
  obtain ⟨hb1, hb2⟩ := hb hX hh hd χ
  have he (s : DIdx K → ℝ) : boxProfile c X h χ r (archPoint s) =
      boxRaw c X h χ (r • archPoint s) := by
    rw [boxProfile, boxDirection, archRadius_archPoint, inv_one, one_smul]
  have hlo (s : DIdx K → ℝ) (hs : ‖s‖ ≤ 2) :=
    box_scaled_lower hA haD (ha s hs) hr
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rw [he]
    exact (hb1 _ (hlo s hs)).trans hc
  · intro s t hs ht
    rw [he, he]
    refine (hb2 _ _ (hlo s hs) (hlo t ht)).trans ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hr)]
    have hst := (hl s t hs ht).trans (mul_le_mul_of_nonneg_right haD (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul hrR hst (norm_nonneg _) (zero_le_one.trans hR)) (by positivity)).trans_eq ?_
    unfold C
    ring
  · intro I hI u hu
    obtain ⟨h1,h2⟩ := hg I hI
    rw [boxProfile, boxProfile]
    refine (hb2 _ _ (box_scaled_lower hG hgD h2 hu)
      (box_scaled_lower hG hgD h2 hr)).trans ?_
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hBG : B * ‖boxDirection (emb (gen I))‖ ≤ C :=
      mul_le_mul ((le_mul_of_one_le_right (zero_le_one.trans hB) hR))
        (h1.trans hgD) (norm_nonneg _) (by positivity)
    calc
      _ = B * ‖boxDirection (emb (gen I))‖ * (Q + 1 : ℝ) * |u-r| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBG (by positivity)) (abs_nonneg _)

/-- The scaled norm radius for a nonzero ideal. -/
def boxRadius (X : ℕ) (I : Ideal (𝓞 K)) : ℝ :=
  (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) / X

private lemma boxProfile_gen {X : ℕ} (hX : 0 < X) (c : ℤ) (h : Fr K)
    {d : 𝓞 K} (χ : QChar d) {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    boxProfile c X h χ (boxRadius X I) (emb (gen I)) =
      ∑' u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * boxKernel c X h (gen I * (u : 𝓞 K)) := by
  have hr : boxRadius X I = archRadius (emb (gen I)) / X := by
    rw [boxRadius, archRadius_emb, nrm_gen]
  have hn := (archRadius_pos (emb_ne_zero (gen_ne_zero hI))).ne'
  have he : boxRadius X I • boxDirection (emb (gen I)) = (X : ℝ)⁻¹ • emb (gen I) := by
    rw [hr, boxDirection, smul_smul, div_eq_inv_mul, mul_assoc, mul_inv_cancel₀ hn, mul_one]
  rw [boxProfile, he, boxRaw]
  refine tsum_congr fun u => ?_
  rw [← boxWeight_emb hX, emb_mul, mul_comm (emb (gen I)), mul_smul_comm]

private def boxTerm (c : ℤ) (X : ℕ) (h : Fr K) (κ : ℝ) {d : 𝓞 K}
    (χ : QChar d) (x : 𝓞 K) : ℂ :=
  ((wt x : ℂ) * qCharEval χ x - if χ = 1 then (κ : ℂ) else 0) * boxKernel c X h x

private lemma boxProfile_fiber {X : ℕ} (hX : 0 < X) (c : ℤ) (h : Fr K) (κ : ℝ)
    {d : 𝓞 K} (χ : QChar d) {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    boxCross κ χ I * boxProfile c X h χ (boxRadius X I) (emb (gen I)) =
      ∑ x ∈ (box K c X).filter (fun x => spanI x = I), boxTerm c X h κ χ x := by
  let f (x : 𝓞 K) := if spanI x = I then boxTerm c X h κ χ x else 0
  let g (u : (𝓞 K)ˣ) := gen I * (u : 𝓞 K)
  have hg : Function.Injective g := fun u v he =>
    Units.ext (mul_left_cancel₀ (gen_ne_zero hI) he)
  have hs : Function.support f ⊆ Set.range g := by
    intro x hx
    have he : spanI x = I := by
      by_contra hne
      exact hx (ite_eq_right hne)
    obtain ⟨u,hu⟩ := spanI_eq_iff_exists_unit.mp he
    exact ⟨u, hu.symm⟩
  have hzero (x : 𝓞 K) (hx : x ∉ box K c X) : f x = 0 := by
    simp [f, boxTerm, boxKernel, bump_eq_zero_of_notMem_box hX hx]
  have hsum : ∑' x, f x = ∑ x ∈ box K c X, f x := tsum_eq_sum hzero
  rw [Finset.sum_filter, ← hsum, ← hg.tsum_eq hs, boxProfile_gen hX _ _ _ hI,
    ← tsum_mul_left]
  refine tsum_congr fun u => ?_
  have he : spanI (g u) = I := spanI_eq_iff_exists_unit.mpr ⟨u, rfl⟩
  rw [show f (g u) = boxTerm c X h κ χ (g u) from ite_eq_left he,
    boxTerm, wt, he, boxCross]
  unfold g
  rw [qCharEval_mul]
  by_cases hχ : χ = 1
  · subst χ
    rw [ite_eq_left rfl, qCharEval_one_apply (d := d) (u : 𝓞 K),
      ite_eq_left (qIsCoprime_unit d u)]
    ring
  · rw [ite_eq_right hχ]
    ring

/-- Reindex the element sum by ideals, including every associate and exactly
one copy of each generator that lies in the box. -/
theorem boxCharError_ideal_sum {X : ℕ} (hX : 0 < X) {c : ℤ} (h : Fr K) (κ : ℝ)
    {d : 𝓞 K} (χ : QChar d) {S : Finset (Ideal (𝓞 K))}
    (hm : ∀ x ∈ box K c X, spanI x ∈ S) (hs : ∀ I ∈ S, I ≠ 0) :
    boxCharError c X h κ χ = ∑ I ∈ S,
      boxCross κ χ I * boxProfile c X h χ (boxRadius X I) (emb (gen I)) := by
  calc
    _ = ∑ x ∈ box K c X, boxTerm c X h κ χ x := by
      rw [boxCharError, uSum_eq_boxKernel]
      by_cases hχ : χ = 1
      · simp only [boxTerm, hχ, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      · simp only [boxTerm, ite_eq_right hχ, sub_zero]
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to hm]
      exact Finset.sum_congr rfl fun I hI => (boxProfile_fiber hX c h κ χ (hs I hI)).symm

end CMGoldNine
end
