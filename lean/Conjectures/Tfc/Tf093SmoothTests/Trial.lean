import Conjectures.Tfc.Tf093SmoothTests.Bridge

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal

noncomputable section

namespace Tf093

/-- Elementary bound |log(1+u) - (u - u^2/2)| ≤ |u|^3 for |u| ≤ 1/2. -/
lemma log_one_add_approx {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ |u| ^ 3 := by
  let I : Set ℝ := Icc (-(1 / 2)) (1 / 2)
  let φ : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2)
  let ψ : ℝ → ℝ := fun t => (2 / 3) * t ^ 3 - φ t
  have hI : Convex ℝ I := convex_Icc _ _
  have hpos : ∀ t ∈ I, (0 : ℝ) < 1 + t := fun t ht => by linarith [ht.1]
  have hφ_deriv : ∀ t ∈ I, HasDerivAt φ (t ^ 2 / (1 + t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t :=
      h1.log (hpos t ht).ne'
    have hpoly : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2) (1 - t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        convert this using 1; ring
      exact (hasDerivAt_id t).sub hsq
    have hsub := hlog.sub hpoly
    convert hsub using 1
    have hp := (hpos t ht).ne'
    field_simp [hp]
    ring
  have hψ_deriv : ∀ t ∈ I, HasDerivAt ψ (2 * t ^ 2 - t ^ 2 / (1 + t)) t := by
    intro t ht
    have hcub : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * s ^ 3) (2 * t ^ 2) t := by
      have := (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)
      convert this using 1; ring
    exact hcub.sub (hφ_deriv t ht)
  have hφ_mono : MonotoneOn φ I := by
    refine monotoneOn_of_deriv_nonneg hI ?_ ?_ ?_
    · exact fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htm := interior_subset ht
      rw [(hφ_deriv t htm).deriv]
      exact div_nonneg (sq_nonneg t) (hpos t htm).le
  have hψ_mono : MonotoneOn ψ I := by
    refine monotoneOn_of_deriv_nonneg hI ?_ ?_ ?_
    · exact fun t ht => (hψ_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hψ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htm := interior_subset ht
      rw [(hψ_deriv t htm).deriv]
      have hp : (1 / 2 : ℝ) ≤ 1 + t := by linarith [htm.1]
      have hle : t ^ 2 / (1 + t) ≤ 2 * t ^ 2 := by
        rw [div_le_iff₀ (hpos t htm)]
        nlinarith [sq_nonneg t]
      linarith
  have h0I : (0 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have huI : u ∈ I := abs_le.mp hu
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hψ0 : ψ 0 = 0 := by simp [ψ, φ]
  change |φ u| ≤ |u| ^ 3
  rcases le_or_gt 0 u with hu0 | hu0
  · have h1 : 0 ≤ φ u := by simpa [hφ0] using hφ_mono h0I huI hu0
    have h2 : 0 ≤ ψ u := by simpa [hψ0] using hψ_mono h0I huI hu0
    have h3 : φ u ≤ (2 / 3) * u ^ 3 := by dsimp [ψ] at h2; linarith
    rw [abs_of_nonneg h1, abs_of_nonneg hu0]
    have : 0 ≤ u ^ 3 := pow_nonneg hu0 3
    linarith
  · have h1 : φ u ≤ 0 := by simpa [hφ0] using hφ_mono huI h0I hu0.le
    have h2 : ψ u ≤ 0 := by simpa [hψ0] using hψ_mono huI h0I hu0.le
    have h3 : (2 / 3) * u ^ 3 ≤ φ u := by dsimp [ψ] at h2; linarith
    rw [abs_of_nonpos h1, abs_of_neg hu0]
    have hneg : (-u) ^ 3 = -(u ^ 3) := by ring
    have hpos3 : 0 ≤ (-u) ^ 3 := pow_nonneg (neg_nonneg.mpr hu0.le) 3
    linarith

lemma ent_one_add_approx {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 + u) ^ 2 * Real.log (1 + u) - (u + (3 / 2) * u ^ 2)| ≤ 3 * |u| ^ 3 := by
  set r := Real.log (1 + u) - (u - u ^ 2 / 2)
  have hr : |r| ≤ |u| ^ 3 := log_one_add_approx hu
  have hlog : Real.log (1 + u) = u - u ^ 2 / 2 + r := by dsimp [r]; ring
  have hid : (1 + u) ^ 2 * Real.log (1 + u) - (u + (3 / 2) * u ^ 2) =
      -(1 / 2) * u ^ 4 + (1 + u) ^ 2 * r := by
    rw [hlog]; ring
  rw [hid]
  have habs := abs_le.mp hu
  have h1u : (1 + u) ^ 2 ≤ 9 / 4 := by nlinarith
  have hu4 : |u ^ 4| ≤ (1 / 2) * |u| ^ 3 := by
    rw [abs_pow, show (4 : ℕ) = 3 + 1 by rfl, pow_succ]
    nlinarith [pow_nonneg (abs_nonneg u) 3]
  have h1 : |-(1 / 2) * u ^ 4| ≤ (1 / 4) * |u| ^ 3 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have h2 : |(1 + u) ^ 2 * r| ≤ (9 / 4) * |u| ^ 3 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (1 + u))]
    exact mul_le_mul h1u hr (abs_nonneg r) (by norm_num)
  calc
    _ ≤ |-(1 / 2) * u ^ 4| + |(1 + u) ^ 2 * r| := abs_add_le _ _
    _ ≤ (1 / 4) * |u| ^ 3 + (9 / 4) * |u| ^ 3 := add_le_add h1 h2
    _ ≤ 3 * |u| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg u) 3]

lemma mom_one_add_approx {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |((1 + u) * Real.log (1 + u)) ^ 2 - u ^ 2| ≤ 5 * |u| ^ 3 := by
  set r := Real.log (1 + u) - (u - u ^ 2 / 2)
  have hr : |r| ≤ |u| ^ 3 := log_one_add_approx hu
  have hlog : Real.log (1 + u) = u - u ^ 2 / 2 + r := by dsimp [r]; ring
  set w := (1 / 2) * u ^ 2 - (1 / 2) * u ^ 3 + (1 + u) * r
  have hprod : (1 + u) * Real.log (1 + u) = u + w := by rw [hlog]; dsimp [w]; ring
  have habs := abs_le.mp hu
  have h1u : |1 + u| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hu_sq : |u| ^ 2 = u ^ 2 := sq_abs u
  have hru : |u| ^ 3 ≤ (1 / 2) * u ^ 2 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, hu_sq]
    nlinarith
  have hw : |w| ≤ (3 / 2) * u ^ 2 := by
    dsimp [w]
    have h1 : |(1 / 2) * u ^ 2 - (1 / 2) * u ^ 3| ≤ (3 / 4) * u ^ 2 := by
      calc
        _ ≤ |(1 / 2) * u ^ 2| + |(1 / 2) * u ^ 3| := abs_sub _ _
        _ = (1 / 2) * u ^ 2 + (1 / 2) * |u| ^ 3 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_nonneg hu2, abs_pow]
        _ ≤ (1 / 2) * u ^ 2 + (1 / 2) * ((1 / 2) * u ^ 2) := by linarith
        _ = (3 / 4) * u ^ 2 := by ring
    have h2 : |(1 + u) * r| ≤ (3 / 4) * u ^ 2 := by
      rw [abs_mul]
      calc
        |1 + u| * |r| ≤ (3 / 2) * |u| ^ 3 := mul_le_mul h1u hr (abs_nonneg r) (by norm_num)
        _ ≤ (3 / 2) * ((1 / 2) * u ^ 2) := by linarith
        _ = (3 / 4) * u ^ 2 := by ring
    calc
      _ ≤ |(1 / 2) * u ^ 2 - (1 / 2) * u ^ 3| + |(1 + u) * r| := abs_add_le _ _
      _ ≤ (3 / 4) * u ^ 2 + (3 / 4) * u ^ 2 := add_le_add h1 h2
      _ = (3 / 2) * u ^ 2 := by ring
  rw [hprod, show (u + w) ^ 2 - u ^ 2 = 2 * u * w + w ^ 2 by ring]
  calc
    |2 * u * w + w ^ 2| ≤ |2 * u * w| + |w ^ 2| := abs_add_le _ _
    _ = 2 * |u| * |w| + |w| ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_pow]
    _ ≤ 2 * |u| * ((3 / 2) * u ^ 2) + ((3 / 2) * u ^ 2) ^ 2 := by
      have hw2 : |w| ^ 2 ≤ ((3 / 2) * u ^ 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg w) hw 2
      have hlin : 2 * |u| * |w| ≤ 2 * |u| * ((3 / 2) * u ^ 2) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      linarith
    _ ≤ 5 * |u| ^ 3 := by
      have h3 : |u| * u ^ 2 = |u| ^ 3 := by rw [← hu_sq]; ring
      have h4 : (u ^ 2) ^ 2 ≤ (1 / 2) * |u| ^ 3 := by
        rw [← hu_sq]
        have : |u| ^ 4 = |u| ^ 3 * |u| := by ring
        nlinarith [pow_nonneg (abs_nonneg u) 3]
      nlinarith

lemma log_one_add_nonneg_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - x| ≤ x ^ 2 := by
  have h1 : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
    linarith
  have h2 : x - x ^ 2 ≤ Real.log (1 + x) := by
    let φ : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2)
    have hmono : MonotoneOn φ (Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · intro t ht
        have hp : (0 : ℝ) < 1 + t := by linarith [show (0 : ℝ) ≤ t from ht]
        exact (((continuousAt_const.add continuousAt_id).log hp.ne').sub
          (continuousAt_id.sub (continuousAt_id.pow 2))).continuousWithinAt
      · intro t ht
        have htm : (0 : ℝ) ≤ t := interior_subset ht
        have hp : (0 : ℝ) < 1 + t := by linarith
        have h1d : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
          simpa using (hasDerivAt_id t).const_add (1 : ℝ)
        have h2d : HasDerivAt (fun s : ℝ => s - s ^ 2) (1 - 2 * t) t := by
          have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
            simpa using hasDerivAt_pow 2 t
          exact (hasDerivAt_id t).sub hsq
        exact ((h1d.log hp.ne').sub h2d).differentiableAt.differentiableWithinAt
      · intro t ht
        have htm : (0 : ℝ) ≤ t := interior_subset ht
        have hp : (0 : ℝ) < 1 + t := by linarith
        have h1d : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
          simpa using (hasDerivAt_id t).const_add (1 : ℝ)
        have h2d : HasDerivAt (fun s : ℝ => s - s ^ 2) (1 - 2 * t) t := by
          have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
            simpa using hasDerivAt_pow 2 t
          exact (hasDerivAt_id t).sub hsq
        have hφd : HasDerivAt φ (1 / (1 + t) - (1 - 2 * t)) t := (h1d.log hp.ne').sub h2d
        rw [hφd.deriv]
        have hcalc : 1 / (1 + t) - (1 - 2 * t) = (t + 2 * t ^ 2) / (1 + t) := by
          field_simp [hp.ne']; ring
        rw [hcalc]
        positivity
    have h0 : φ 0 = 0 := by simp [φ]
    have hle := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hx) hx
    dsimp [φ] at hle h0
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Properties of a smooth compactly supported interior test h. -/
lemma smooth_test_radius {h : X → ℝ} (hh_cs : HasCompactSupport h)
    (hh_supp : tsupport h ⊆ {x : X | 0 < ‖x‖ ∧ ‖x‖ < R}) :
    ∃ r₁, 0 < r₁ ∧ r₁ < R ∧ ∀ x, r₁ < ‖x‖ → h x = 0 := by
  by_cases hne : (tsupport h).Nonempty
  · obtain ⟨x0, hx0_mem, hx0_max⟩ :=
      hh_cs.isCompact.exists_isMaxOn hne continuous_norm.continuousOn
    have hx0_in := hh_supp hx0_mem
    refine ⟨max (R / 2) ‖x0‖, by linarith [R_pos, le_max_left (R / 2) ‖x0‖],
      max_lt (by linarith [R_pos]) hx0_in.2, fun x hx => ?_⟩
    by_contra hnz
    have hmem : x ∈ tsupport h := subset_tsupport h hnz
    have hle : ‖x‖ ≤ ‖x0‖ := hx0_max hmem
    linarith [le_max_right (R / 2) ‖x0‖]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨R / 2, by linarith [R_pos], by linarith [R_pos], fun x _ => ?_⟩
    by_contra hnz
    have hmem : x ∈ tsupport h := subset_tsupport h hnz
    rw [hne] at hmem
    exact hmem

lemma smooth_test_bounded {h : X → ℝ} (hh_cd : ∀ k : ℕ, ContDiff ℝ k h)
    (hh_cs : HasCompactSupport h) : ∃ Mh : ℝ, 0 ≤ Mh ∧ ∀ x : X, |h x| ≤ Mh := by
  obtain ⟨C0, hC0⟩ := hh_cs.exists_bound_of_continuous (hh_cd 0).continuous
  refine ⟨max C0 0, le_max_right _ _, fun x => ?_⟩
  exact (show |h x| ≤ C0 by simpa [Real.norm_eq_abs] using hC0 x).trans (le_max_left _ _)

lemma smooth_test_mul_B {h : X → ℝ} (hh_supp : tsupport h ⊆ {x : X | 0 < ‖x‖ ∧ ‖x‖ < R}) (x : X) :
    B x * h x = h x := by
  by_cases hx : ‖x‖ < R
  · rw [B, ite_eq_left hx, one_mul]
  · have hzero : h x = 0 := by
      by_contra hnz
      exact hx (hh_supp (subset_tsupport h hnz)).2
    rw [hzero, mul_zero]

lemma smooth_test_mul_H₀ {h : X → ℝ} (hh_supp : tsupport h ⊆ {x : X | 0 < ‖x‖ ∧ ‖x‖ < R}) (x : X) :
    H₀ x * h x = 0 := by
  by_cases hx : ‖x‖ < R
  · rw [H₀, ite_eq_right (fun h1 => hx.not_ge h1.1), zero_mul]
  · have hzero : h x = 0 := by
      by_contra hnz
      exact hx (hh_supp (subset_tsupport h hnz)).2
    rw [hzero, mul_zero]

lemma smooth_test_memLp {h : X → ℝ} (hh_cd : ∀ k : ℕ, ContDiff ℝ k h)
    (hh_cs : HasCompactSupport h) : MemLp h 2 volume :=
  (hh_cd 0).continuous.memLp_of_hasCompactSupport hh_cs

lemma smooth_test_integrable {h : X → ℝ} (hh_cd : ∀ k : ℕ, ContDiff ℝ k h)
    (hh_cs : HasCompactSupport h) : Integrable h volume :=
  (hh_cd 0).continuous.integrable_of_hasCompactSupport hh_cs

lemma smooth_test_lipschitz {h : X → ℝ} (hh_cd : ∀ k : ℕ, ContDiff ℝ k h)
    (hh_cs : HasCompactSupport h) :
    ∃ Lh : ℝ, 0 ≤ Lh ∧ ∀ x y : X, |h x - h y| ≤ Lh * ‖x - y‖ := by
  have hcd1 : ContDiff ℝ 1 h := hh_cd 1
  have hcont_fd : Continuous (fderiv ℝ h) := hcd1.continuous_fderiv (by norm_num)
  have hcs_fd : HasCompactSupport (fderiv ℝ h) := hh_cs.fderiv ℝ
  obtain ⟨L0, hL0⟩ := hcs_fd.exists_bound_of_continuous hcont_fd
  let Lh := max L0 0
  refine ⟨Lh, le_max_right _ _, fun x y => ?_⟩
  have hbound : ∀ z ∈ (Set.univ : Set X), ‖fderiv ℝ h z‖ ≤ Lh :=
    fun z _ => (hL0 z).trans (le_max_left _ _)
  have hdiff : ∀ z ∈ (Set.univ : Set X), DifferentiableAt ℝ h z :=
    fun z _ => hcd1.differentiable (by norm_num) z
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound convex_univ
    (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using hmvt

lemma smooth_test_translationError_linear {h : X → ℝ} (hh_cd : ∀ k : ℕ, ContDiff ℝ k h)
    (hh_cs : HasCompactSupport h) (hh_supp : tsupport h ⊆ {x : X | 0 < ‖x‖ ∧ ‖x‖ < R}) :
    ∃ Kh : ℝ, ∀ z : X, TfcTf000.AlphaZero.translationError h z ≤ Kh * ‖z‖ := by
  obtain ⟨Lh, hLh, hlip⟩ := smooth_test_lipschitz hh_cd hh_cs
  have hmem := smooth_test_memLp hh_cd hh_cs
  let V := volume.real (Metric.closedBall (0 : X) (R + 1))
  let Kh := max (Lh ^ 2 * V) (4 * area h)
  refine ⟨Kh, fun z => ?_⟩
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hA_nn : 0 ≤ area h := integral_nonneg fun _ => sq_nonneg _
  have hKh_nn : 0 ≤ Kh := le_trans (by positivity) (le_max_left _ _)
  have htr_eq : TfcTf000.AlphaZero.translationError h z = ∫ x : X, (h x - h (x - z)) ^ 2 := by
    unfold TfcTf000.AlphaZero.translationError TfcTf000.massL2 TfcTf000.translate TfcTf000.lebesgue
    congr 1; funext x; simp [sq_abs]
  rw [htr_eq]
  by_cases hz : ‖z‖ ≤ 1
  · have hdom : Integrable ((Metric.closedBall (0 : X) (R + 1)).indicator
        (fun _ => (Lh * ‖z‖) ^ 2)) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const measure_closedBall_lt_top.ne)
    have hint : Integrable (fun x : X => (h x - h (x - z)) ^ 2) volume := by
      have hz_mem : MemLp (fun x : X => h (x - z)) 2 volume :=
        hmem.comp_measurePreserving (measurePreserving_sub_right volume z)
      exact (hmem.sub hz_mem).integrable_sq
    have hle : (∫ x : X, (h x - h (x - z)) ^ 2) ≤ (Lh * ‖z‖) ^ 2 * V := by
      calc
        _ ≤ ∫ x : X, (Metric.closedBall (0 : X) (R + 1)).indicator (fun _ => (Lh * ‖z‖) ^ 2) x := by
          refine integral_mono hint hdom fun x => ?_
          by_cases hx : x ∈ Metric.closedBall (0 : X) (R + 1)
          · rw [indicator_of_mem hx]
            have h1 := hlip x (x - z)
            rw [sub_sub_cancel] at h1
            have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            simpa [sq_abs] using h2
          · rw [indicator_of_notMem hx]
            have hgt : R + 1 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
            have hx0 : h x = 0 := by
              by_contra hnz
              have := (hh_supp (subset_tsupport h hnz)).2
              linarith
            have hxz0 : h (x - z) = 0 := by
              by_contra hnz
              have hlt := (hh_supp (subset_tsupport h hnz)).2
              have htri := norm_sub_norm_le x z
              linarith
            simp [hx0, hxz0]
        _ = (Lh * ‖z‖) ^ 2 * V := by
          rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm]
    have hsq : ‖z‖ ^ 2 ≤ ‖z‖ := by nlinarith [norm_nonneg z]
    calc
      (∫ x : X, (h x - h (x - z)) ^ 2) ≤ Lh ^ 2 * V * ‖z‖ ^ 2 := by nlinarith
      _ ≤ Lh ^ 2 * V * ‖z‖ := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ Kh * ‖z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z)
  · have h1 : 1 < ‖z‖ := not_le.mp hz
    have hinc : (∫ x : X, (h x - h (x - z)) ^ 2) = Tf093E.inc h (-z) := by
      unfold Tf093E.inc
      congr 1; funext x; rw [← sub_eq_add_neg]; ring
    rw [hinc, Tf093E.inc_eq hmem (-z)]
    have hc := (abs_le.mp (Tf093E.corr_le hmem (-z))).1
    have h4 : 2 * Tf093E.A h - 2 * Tf093E.corr h (-z) ≤ 4 * area h := by
      change 2 * area h - 2 * Tf093E.corr h (-z) ≤ 4 * area h
      change -area h ≤ Tf093E.corr h (-z) at hc
      linarith
    calc
      _ ≤ 4 * area h := h4
      _ ≤ 4 * area h * ‖z‖ := by nlinarith
      _ ≤ Kh * ‖z‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z)

lemma nice_smooth_test {h : X → ℝ} (hh_cd : ∀ k : ℕ, ContDiff ℝ k h)
    (hh_cs : HasCompactSupport h) (hh_supp : tsupport h ⊆ {x : X | 0 < ‖x‖ ∧ ‖x‖ < R}) :
    Nice h := by
  obtain ⟨Kh, hKh⟩ := smooth_test_translationError_linear hh_cd hh_cs hh_supp
  refine nice_of_linear (hh_cd 0).continuous.measurable (smooth_test_memLp hh_cd hh_cs)
    ⟨R, .of_forall fun x hx => ?_⟩ hKh
  by_contra hnz
  exact (hh_supp (subset_tsupport h hnz)).2.not_ge hx.le

/-- Exact pairing BJ B h = ∫ h * K for any smooth mean-zero compactly supported interior test h. -/
lemma BJ_B_h_eq_integral {h : X → ℝ} (hh_cd : ∀ k : ℕ, ContDiff ℝ k h)
    (hh_cs : HasCompactSupport h) (hh_supp : tsupport h ⊆ {x : X | 0 < ‖x‖ ∧ ‖x‖ < R})
    (hh_mean : (∫ x : X, h x) = 0) :
    BJ B h = ∫ x : X, h x * K x := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hr₁_zero⟩ := smooth_test_radius hh_cs hh_supp
  obtain ⟨Mh, hMh_nn, hMh⟩ := smooth_test_bounded hh_cd hh_cs
  obtain ⟨Kh, hKh⟩ := smooth_test_translationError_linear hh_cd hh_cs hh_supp
  have hmeas_h : Measurable h := (hh_cd 0).continuous.measurable
  have hmem_h : MemLp h 2 volume := smooth_test_memLp hh_cd hh_cs
  have hint_h : Integrable h volume := smooth_test_integrable hh_cd hh_cs
  have hmeas_B : Measurable B := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_measurable 3
  have hmem_B : MemLp B 2 volume := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_memLp 3 2
  have hint_B : Integrable B volume := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_integrable 3
  have hlin_B : ∀ z : X, TfcTf000.AlphaZero.translationError B z ≤
      TfcTf000.AlphaZero.ballLayerConstant 3 * ‖z‖ := by
    rw [← ballTrial_three]
    exact TfcTf000.AlphaZero.ballTrial_translationError_linear (N := 3) (by decide)
  have hlin_Bh : ∀ z : X, TfcTf000.AlphaZero.translationError (fun x => B x + h x) z ≤
      (2 * TfcTf000.AlphaZero.ballLayerConstant 3 + 2 * Kh) * ‖z‖ := by
    intro z
    have hadd : TfcTf000.AlphaZero.translationError (B + h) z ≤
        2 * TfcTf000.AlphaZero.translationError B z + 2 * TfcTf000.AlphaZero.translationError h z :=
      TfcTf000.AlphaZero.translationError_add_le hmem_B hmem_h z
    have h1 := hlin_B z
    have h2 := hKh z
    change TfcTf000.AlphaZero.translationError (B + h) z ≤ _
    linarith
  have hK_int : Integrable (fun x : X => h x * K x) volume := by
    have hgap : 0 < R ^ 2 - r₁ ^ 2 := by nlinarith
    let Ck := |κ| + (|Real.log (R ^ 2 - r₁ ^ 2)| + |Real.log (R ^ 2)|) / 2
    have hK_meas : Measurable K := by
      unfold K
      exact measurable_const.add
        ((measurable_const.sub (measurable_norm.pow_const 2)).log.div_const 2)
    refine (hint_h.norm.const_mul Ck).mono' (hmeas_h.mul hK_meas).aestronglyMeasurable
      (.of_forall fun x => ?_)
    by_cases hx : r₁ < ‖x‖
    · rw [hr₁_zero x hx]; simp
    · have hle : ‖x‖ ≤ r₁ := not_lt.mp hx
      have hlo : R ^ 2 - r₁ ^ 2 ≤ R ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have hhi : R ^ 2 - ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg ‖x‖]
      have hl1 := Real.log_le_log hgap hlo
      have hl2 := Real.log_le_log (hgap.trans_le hlo) hhi
      have hlog_abs : |Real.log (R ^ 2 - ‖x‖ ^ 2)| ≤
          |Real.log (R ^ 2 - r₁ ^ 2)| + |Real.log (R ^ 2)| := by
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (Real.log (R ^ 2 - r₁ ^ 2)), abs_nonneg (Real.log (R ^ 2))]
        · linarith [le_abs_self (Real.log (R ^ 2)), abs_nonneg (Real.log (R ^ 2 - r₁ ^ 2))]
      have hK_le : |K x| ≤ Ck := by
        unfold K
        have h1 := abs_add_le κ (Real.log (R ^ 2 - ‖x‖ ^ 2) / 2)
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1
        dsimp [Ck]
        linarith
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm Ck]
      exact mul_le_mul_of_nonneg_left hK_le (abs_nonneg (h x))
  -- For 0 < delta < R - r₁, compute the mixed cutoff pairEnergy exactly.
  have hmixed : ∀ delta : ℝ, 0 < delta → delta < R - r₁ →
      TfcTf000.AlphaZero.pairEnergy (TfcTf000.AlphaZero.criticalCutoffKernel 3 delta) B h =
        σ * ∫ x : X, h x * K x := by
    intro delta hd hclear
    rw [← TfcTf000.AlphaZero.pairEnergy_even_swap
      (TfcTf000.AlphaZero.criticalCutoffKernel_even 3 delta)]
    have hpair_int : Integrable (TfcTf000.AlphaZero.pairIntegrand
        (TfcTf000.AlphaZero.criticalCutoffKernel 3 delta) h B) (volume.prod volume) :=
      TfcTf000.AlphaZero.cutoff_pair_integrable (N := 3) hd hmeas_h hmeas_B hint_h hint_B
    have hrow : ∀ x : X,
        (∫ y : X, TfcTf000.AlphaZero.criticalCutoffKernel 3 delta (x - y) * B y) =
          TfcTf000.AlphaZero.cutoffBallIntegral 3 R delta x := by
      intro x
      let G : X → ℝ := fun z => TfcTf000.AlphaZero.criticalCutoffKernel 3 delta z * B (x - z)
      calc
        _ = ∫ y : X, G (x - y) := by
          congr 1; funext y; simp [G, sub_sub_cancel]
        _ = ∫ z : X, G z := integral_sub_left_eq_self G volume x
        _ = _ := by
          unfold TfcTf000.AlphaZero.cutoffBallIntegral
          change (∫ z : X, G z) = ∫ z : X, TfcTf000.AlphaZero.cutoffBallIntegrand 3 R delta x z
          congr 1; funext z
          unfold G TfcTf000.AlphaZero.criticalCutoffKernel TfcTf000.AlphaZero.cutoffBallIntegrand B
          by_cases hc : delta < ‖z‖
          · have hm1 : z ∈ {z : X | delta < ‖z‖} := hc
            by_cases hb : ‖x - z‖ < R
            · have hm2 : z ∈ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < R} := ⟨hc, hb⟩
              rw [indicator_of_mem hm1, ite_eq_left hb, mul_one, indicator_of_mem hm2]
            · have hm2 : z ∉ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < R} := fun h => hb h.2
              rw [indicator_of_mem hm1, ite_eq_right hb, mul_zero, indicator_of_notMem hm2]
          · have hm1 : z ∉ {z : X | delta < ‖z‖} := hc
            have hm2 : z ∉ {z : X | delta < ‖z‖ ∧ ‖x - z‖ < R} := fun h => hc h.1
            rw [indicator_of_notMem hm1, zero_mul, indicator_of_notMem hm2]
    have hFub : TfcTf000.AlphaZero.pairEnergy (TfcTf000.AlphaZero.criticalCutoffKernel 3 delta) h B =
        ∫ x : X, h x * TfcTf000.AlphaZero.cutoffBallIntegral 3 R delta x := by
      unfold TfcTf000.AlphaZero.pairEnergy
      change (∫ z, TfcTf000.AlphaZero.pairIntegrand
        (TfcTf000.AlphaZero.criticalCutoffKernel 3 delta) h B z ∂volume.prod volume) = _
      rw [integral_prod _ hpair_int]
      congr 1; funext x
      have heq : (fun y : X => h x * TfcTf000.AlphaZero.criticalCutoffKernel 3 delta (x - y) * B y) =
          fun y : X => h x * (TfcTf000.AlphaZero.criticalCutoffKernel 3 delta (x - y) * B y) := by
        funext y; ring
      change (∫ y : X, h x * TfcTf000.AlphaZero.criticalCutoffKernel 3 delta (x - y) * B y) = _
      rw [heq, integral_const_mul, hrow x]
    rw [hFub]
    have hpt : (fun x : X => h x * TfcTf000.AlphaZero.cutoffBallIntegral 3 R delta x) =
        fun x : X => σ * (h x * K x) - (σ * (κ + Real.log delta)) * h x := by
      funext x
      by_cases hx : r₁ < ‖x‖
      · rw [hr₁_zero x hx]; ring
      · have hle : ‖x‖ ≤ r₁ := not_lt.mp hx
        have hlt : ‖x‖ < R := hle.trans_lt hr₁_lt
        have hdx : delta < R - ‖x‖ := by linarith
        rw [TfcTf000.AlphaZero.cutoffBallIntegral_exact (N := 3) (by decide) R_pos hd hlt hdx,
          sphereCoefficient_three]
        unfold K
        ring
    rw [hpt, integral_sub (hK_int.const_mul σ) (hint_h.const_mul _),
      integral_const_mul, integral_const_mul, hh_mean, mul_zero, sub_zero]
  -- Pass delta → 0⁺ via renormalizedCutoffEnergy_tendsto on B, h, B + h.
  have hBh_quad : ∀ delta : ℝ, 0 < delta → delta < R - r₁ →
      TfcTf000.AlphaZero.renormalizedCutoffEnergy delta (B + h) =
        TfcTf000.AlphaZero.renormalizedCutoffEnergy delta B +
          2 * (∫ x : X, h x * K x) +
          TfcTf000.AlphaZero.renormalizedCutoffEnergy delta h := by
    intro delta hd hclear
    have hpair := TfcTf000.AlphaZero.cutoff_pairEnergy_quadratic (N := 3) hd hmeas_B hmeas_h
      hint_B hint_h 1
    have h1eq : B + TfcTf000.P2Mass.amplitude 1 h = B + h := by
      funext x; simp [TfcTf000.P2Mass.amplitude]
    rw [h1eq, hmixed delta hd hclear] at hpair
    have hmass := TfcTf000.AlphaZero.massL2_add_amplitude_quadratic hmem_B hmem_h 1
    rw [h1eq] at hmass
    have hcross_m : (∫ x : X, B x * h x ∂TfcTf000.lebesgue 3) = 0 := by
      change (∫ x : X, B x * h x) = 0
      simp_rw [smooth_test_mul_B hh_supp]
      exact hh_mean
    rw [hcross_m] at hmass
    unfold TfcTf000.AlphaZero.renormalizedCutoffEnergy
    rw [hpair, hmass, sphereCoefficient_three]
    have hσ := σ_pos.ne'
    field_simp [hσ]
    ring
  have htB := TfcTf000.AlphaZero.renormalizedCutoffEnergy_tendsto (N := 3) (by decide)
    hmeas_B hmem_B hint_B hlin_B
  have hth := TfcTf000.AlphaZero.renormalizedCutoffEnergy_tendsto (N := 3) (by decide)
    hmeas_h hmem_h hint_h hKh
  have htBh := TfcTf000.AlphaZero.renormalizedCutoffEnergy_tendsto (N := 3) (by decide)
    (hmeas_B.add hmeas_h) (hmem_B.add hmem_h) (hint_B.add hint_h) hlin_Bh
  have hright := (htB.add_const (2 * ∫ x : X, h x * K x)).add hth
  have hsame : Tendsto (fun delta : ℝ => TfcTf000.AlphaZero.renormalizedCutoffEnergy delta (B + h))
      (𝓝[>] (0 : ℝ))
      (𝓝 (TfcTf000.AlphaZero.criticalForm B + 2 * (∫ x : X, h x * K x) +
        TfcTf000.AlphaZero.criticalForm h)) := by
    apply hright.congr'
    have hsmall : ∀ᶠ delta in 𝓝[>] (0 : ℝ), delta < R - r₁ :=
      (gt_mem_nhds (sub_pos.mpr hr₁_lt)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hsmall] with delta hd hclear
    exact (hBh_quad delta hd hclear).symm
  have hcf := tendsto_nhds_unique htBh hsame
  have hJB : J B = TfcTf000.AlphaZero.criticalForm B :=
    J_eq_criticalForm hmeas_B hmem_B ⟨R, .of_forall fun x hx => by
      unfold B; rw [ite_eq_right (not_lt.mpr hx.le)]⟩ hlin_B
  have hJh : J h = TfcTf000.AlphaZero.criticalForm h :=
    J_eq_criticalForm hmeas_h hmem_h ⟨R, .of_forall fun x hx => by
      by_contra hnz; exact (hh_supp (subset_tsupport h hnz)).2.not_ge hx.le⟩ hKh
  have hJBh : J (fun x => B x + h x) = TfcTf000.AlphaZero.criticalForm (B + h) :=
    J_eq_criticalForm (hmeas_B.add hmeas_h) (hmem_B.add hmem_h)
      ⟨R, .of_forall fun x hx => by
        have hB0 : B x = 0 := by unfold B; rw [ite_eq_right (not_lt.mpr hx.le)]
        have hh0 : h x = 0 := by
          by_contra hnz; exact (hh_supp (subset_tsupport h hnz)).2.not_ge hx.le
        simp [hB0, hh0]⟩ hlin_Bh
  unfold BJ
  rw [hJBh, hJB, hJh, hcf]
  ring

/-- Standard scalar limits at atTop. -/
lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨(max 0 B) ^ 2, fun s hs => ?_⟩
  have h1 := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (le_max_left 0 B)] at h1
  exact (le_max_right 0 B).trans h1

lemma tendsto_log_sq_div_self :
    Tendsto (fun s : ℝ => (Real.log s) ^ 2 / s) atTop (𝓝 0) := by
  have hdom : Tendsto (fun s : ℝ => 16 / Real.sqrt s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs; positivity
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    have hs0 : 0 < s := zero_lt_one.trans hs
    have hq_pos : 0 < s ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hs0 _
    have hlog_nn : 0 ≤ Real.log s := Real.log_nonneg hs.le
    have hlog_le : Real.log s ≤ 4 * s ^ ((1 : ℝ) / 4) := by
      have h1 := Real.log_le_sub_one_of_pos hq_pos
      rw [Real.log_rpow hs0] at h1
      linarith
    have hsq : (Real.log s) ^ 2 ≤ 16 * Real.sqrt s := by
      have h1 := pow_le_pow_left₀ hlog_nn hlog_le 2
      have h2 : (4 * s ^ ((1 : ℝ) / 4)) ^ 2 = 16 * Real.sqrt s := by
        rw [mul_pow, ← Real.rpow_natCast (s ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hs0.le,
          Real.sqrt_eq_rpow]
        norm_num
      linarith
    have hdiv : (Real.log s) ^ 2 / s ≤ (16 * Real.sqrt s) / s :=
      div_le_div_of_nonneg_right hsq hs0.le
    refine hdiv.trans_eq ?_
    have hsq_s : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
    have hsq_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs0).ne'
    field_simp [hs0.ne', hsq_ne]
    nlinarith [hsq_s]

lemma tendsto_log_div_self :
    Tendsto (fun s : ℝ => Real.log s / s) atTop (𝓝 0) := by
  have hdom : Tendsto (fun s : ℝ => 2 / Real.sqrt s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    exact div_nonneg (Real.log_nonneg hs.le) (zero_lt_one.trans hs).le
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    have hs0 : 0 < s := zero_lt_one.trans hs
    have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
    have hlog_le : Real.log s ≤ 2 * Real.sqrt s := by
      have h1 := Real.log_le_sub_one_of_pos hsq_pos
      rw [Real.log_sqrt hs0.le] at h1
      linarith
    have hdiv : Real.log s / s ≤ (2 * Real.sqrt s) / s :=
      div_le_div_of_nonneg_right hlog_le hs0.le
    refine hdiv.trans_eq ?_
    have hsq_s : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs0.le
    field_simp [hs0.ne', hsq_pos.ne']
    nlinarith [hsq_s]

lemma tendsto_log_log_div_log :
    Tendsto (fun s : ℝ => Real.log (Real.log s) / Real.log s) atTop (𝓝 0) :=
  tendsto_log_div_self.comp Real.tendsto_log_atTop

lemma tendsto_log_beta_div_log {c0 : ℝ} (hc0 : 0 < c0) :
    Tendsto (fun s : ℝ => Real.log (c0 / (s * (Real.log s) ^ 2)) / Real.log s)
      atTop (𝓝 (-1)) := by
  have h1 : Tendsto (fun s : ℝ => Real.log c0 / Real.log s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h2 : Tendsto (fun s : ℝ => 2 * (Real.log (Real.log s) / Real.log s)) atTop (𝓝 0) := by
    simpa using tendsto_log_log_div_log.const_mul 2
  have hlim : Tendsto (fun s : ℝ => Real.log c0 / Real.log s - 1 -
      2 * (Real.log (Real.log s) / Real.log s)) atTop (𝓝 (-1)) := by
    convert (h1.sub_const 1).sub h2 using 1
    norm_num
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with s hs
  have hs0 : 0 < s := (Real.exp_pos 1).trans hs
  have hls : 0 < Real.log s := by
    have := Real.log_lt_log (Real.exp_pos 1) hs
    rw [Real.log_exp] at this
    linarith
  have hden : s * (Real.log s) ^ 2 ≠ 0 := (mul_pos hs0 (pow_pos hls 2)).ne'
  rw [Real.log_div hc0.ne' hden, Real.log_mul hs0.ne' (pow_pos hls 2).ne', Real.log_pow]
  push_cast
  field_simp [hls.ne']
  ring

/-- Pure scalar rational identity for splitting F s (trial s) - J B - 2*L^2/(Ah*s) - 2*C^2/(s*ls^2). -/
lemma trial_algebra_split
    (JB Jh JH0 Ah L C D α β b δ s ls rβ E_Mom Entg logb : ℝ)
    (hb : b = 1 + δ) (hδ : δ = α ^ 2 * Ah + β ^ 2)
    (hb0 : b ≠ 0) (hs0 : s ≠ 0) (hls0 : ls ≠ 0) (hAh0 : Ah ≠ 0)
    (h2αL : 2 * α * L = 4 * L ^ 2 / (Ah * s))
    (h2βC : 2 * β * C = 4 * C ^ 2 / (s * ls ^ 2))
    (hα2Ah : α ^ 2 * Ah = 4 * L ^ 2 / (Ah * s ^ 2))
    (hβ2log : β ^ 2 * (rβ * ls) ^ 2 = 4 * C ^ 2 / (s ^ 2 * ls ^ 2) * rβ ^ 2) :
    ((JB + 2 * α * L + 2 * β * C + α ^ 2 * Jh + 2 * α * β * D + β ^ 2 * JH0) / b +
        (2 / 3) * (Entg / b - logb / 2)) -
      s * ((α ^ 2 * Ah + β ^ 2 * (rβ * ls) ^ 2 + E_Mom) / b - (Entg / b) ^ 2) / 2 -
      JB - 2 * L ^ 2 / (Ah * s) - 2 * C ^ 2 / (s * ls ^ 2) =
      (α ^ 2 * (Jh - Ah * JB) + 2 * α * β * D + β ^ 2 * (JH0 - JB)) / b +
      (-(2 * α * L + 2 * β * C) * δ / b) +
      (2 / 3) * (Entg / b - logb / 2) +
      (-(s / 2) * (E_Mom / b)) +
      (s / 2) * (α ^ 2 * Ah + β ^ 2 * (rβ * ls) ^ 2) * δ / b +
      (s / 2) * (Entg / b) ^ 2 +
      (-2 * C ^ 2 / (s * ls ^ 2) * (rβ ^ 2 - 1)) := by
  have hsub1 : (JB + 2 * α * L + 2 * β * C + α ^ 2 * Jh + 2 * α * β * D + β ^ 2 * JH0) / b - JB =
      (2 * α * L + 2 * β * C) +
      (α ^ 2 * (Jh - Ah * JB) + 2 * α * β * D + β ^ 2 * (JH0 - JB)) / b -
      (2 * α * L + 2 * β * C) * δ / b := by
    field_simp [hb0]
    rw [hb, hδ]
    ring
  have hsub2 : s * ((α ^ 2 * Ah + β ^ 2 * (rβ * ls) ^ 2 + E_Mom) / b - (Entg / b) ^ 2) / 2 =
      (s / 2) * (α ^ 2 * Ah + β ^ 2 * (rβ * ls) ^ 2) +
      (s / 2) * (E_Mom / b) -
      (s / 2) * (α ^ 2 * Ah + β ^ 2 * (rβ * ls) ^ 2) * δ / b -
      (s / 2) * (Entg / b) ^ 2 := by
    field_simp [hb0]
    rw [hb]
    ring
  have hmain : (2 * α * L + 2 * β * C) - (s / 2) * (α ^ 2 * Ah + β ^ 2 * (rβ * ls) ^ 2) -
      2 * L ^ 2 / (Ah * s) - 2 * C ^ 2 / (s * ls ^ 2) =
      -2 * C ^ 2 / (s * ls ^ 2) * (rβ ^ 2 - 1) := by
    rw [h2αL, h2βC, hα2Ah, hβ2log]
    field_simp [hs0, hls0, hAh0]
    ring
  have hgoal : ((JB + 2 * α * L + 2 * β * C + α ^ 2 * Jh + 2 * α * β * D + β ^ 2 * JH0) / b +
      2 / 3 * (Entg / b - logb / 2)) -
      s * ((α ^ 2 * Ah + β ^ 2 * (rβ * ls) ^ 2 + E_Mom) / b - (Entg / b) ^ 2) / 2 -
      JB - 2 * L ^ 2 / (Ah * s) - 2 * C ^ 2 / (s * ls ^ 2) =
      ((JB + 2 * α * L + 2 * β * C + α ^ 2 * Jh + 2 * α * β * D + β ^ 2 * JH0) / b - JB) -
      (s * ((α ^ 2 * Ah + β ^ 2 * (rβ * ls) ^ 2 + E_Mom) / b - (Entg / b) ^ 2) / 2) +
      2 / 3 * (Entg / b - logb / 2) - 2 * L ^ 2 / (Ah * s) - 2 * C ^ 2 / (s * ls ^ 2) := by
    ring
  rw [hgoal, hsub1, hsub2, ← hmain]
  ring

/-- Standalone scalar bound for the 7 error terms at a single large s. -/
lemma trial_pointwise_bound
    (JB Jh JH0 Ah L C D M3 s ls lβ α β b Entg Momg : ℝ)
    (hAh : 0 < Ah) (hL : 0 < L) (hC : 0 < C) (hM3 : 0 ≤ M3)
    (hs1 : 1 < s) (hls2 : 2 < ls) (hlogβ2 : |lβ / ls| ≤ 2)
    (hα_def : α = 2 * L / (Ah * s))
    (hβ_def : β = 2 * C / (s * ls ^ 2))
    (hb_eq : b = 1 + α ^ 2 * Ah + β ^ 2)
    (hEnt_err : |Entg - ((3 / 2) * α ^ 2 * Ah + β ^ 2 * lβ)| ≤ 3 * α ^ 3 * M3)
    (hMom_err : |Momg - (α ^ 2 * Ah + β ^ 2 * lβ ^ 2)| ≤ 5 * α ^ 3 * M3) :
    let Fval := ((JB + 2 * α * L + 2 * β * C + α ^ 2 * Jh + 2 * α * β * D + β ^ 2 * JH0) / b +
        (2 / 3) * (Entg / b - Real.log b / 2)) -
        s * (Momg / b - (Entg / b) ^ 2) / 2
    let Cδ := (2 * L / Ah) ^ 2 * Ah + (2 * C) ^ 2
    let K_err :=
      |Jh - Ah * JB| * (2 * L / Ah) ^ 2 +
      2 * |D| * (2 * L / Ah) * (2 * C) +
      |JH0 - JB| * (2 * C) ^ 2 +
      (4 * L ^ 2 / Ah + 4 * C ^ 2) * Cδ +
      (2 / 3) * ((3 / 2) * (2 * L / Ah) ^ 2 * Ah + 3 * (2 * L / Ah) ^ 3 * M3 +
        (1 / 2) * Cδ + Cδ ^ 2) +
      (5 / 2) * (2 * L / Ah) ^ 3 * M3 +
      (2 * L ^ 2 / Ah + 2 * C ^ 2) * Cδ +
      (1 / 2) * ((3 / 2) * (2 * L / Ah) ^ 2 * Ah + (2 * C) ^ 2 +
        3 * (2 * L / Ah) ^ 3 * M3) ^ 2 + 1
    |s * ls ^ 2 * (Fval - JB - 2 * L ^ 2 / (Ah * s)) - 2 * C ^ 2| ≤
      K_err * (ls ^ 2 / s) +
      (8 / 3) * C ^ 2 * (|lβ / ls| / (s * ls)) +
      2 * C ^ 2 * |(lβ / ls) ^ 2 - 1| +
      2 * C ^ 2 * (lβ / ls) ^ 2 * (Cδ / s ^ 2) := by
  intro Fval Cδ K_err
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hls : 0 < ls := by linarith only [hls2]
  have hls_sq : 1 ≤ ls ^ 2 := by nlinarith only [hls2]
  have hα_pos : 0 < α := by rw [hα_def]; positivity
  have hβ_pos : 0 < β := by rw [hβ_def]; positivity
  set δ := α ^ 2 * Ah + β ^ 2
  have hδ_nn : 0 ≤ δ := by positivity
  have hb_def : b = 1 + δ := by dsimp [δ]; linarith only [hb_eq]
  have hb1 : 1 ≤ b := by linarith only [hb_def, hδ_nn]
  have hb0 : 0 < b := by linarith only [hb1]
  have hCδ_nn : 0 ≤ Cδ := by positivity
  have hα_val : α = (2 * L / Ah) / s := by rw [hα_def]; ring
  have hβ_le : β ≤ (2 * C) / s := by
    rw [hβ_def]
    exact div_le_div_of_nonneg_left (by positivity) hs0 (by nlinarith only [hs0, hls_sq])
  have hδ_le : δ ≤ Cδ / s ^ 2 := by
    have h1 : α ^ 2 * Ah = (2 * L / Ah) ^ 2 * Ah / s ^ 2 := by rw [hα_val]; ring
    have h2 : β ^ 2 ≤ (2 * C) ^ 2 / s ^ 2 := by
      have := pow_le_pow_left₀ hβ_pos.le hβ_le 2
      simpa [div_pow] using this
    dsimp [δ, Cδ]
    rw [h1, add_div]
    linarith only [h2]
  have h2αL : 2 * α * L = 4 * L ^ 2 / (Ah * s) := by rw [hα_def]; ring
  have h2βC : 2 * β * C = 4 * C ^ 2 / (s * ls ^ 2) := by rw [hβ_def]; ring
  have hα2Ah : α ^ 2 * Ah = 4 * L ^ 2 / (Ah * s ^ 2) := by
    rw [hα_def]; field_simp [hAh.ne']; ring
  have hrβ_mul : (lβ / ls) * ls = lβ := div_mul_cancel₀ _ hls.ne'
  have hβ2log : β ^ 2 * ((lβ / ls) * ls) ^ 2 =
      4 * C ^ 2 / (s ^ 2 * ls ^ 2) * (lβ / ls) ^ 2 := by
    rw [hrβ_mul, hβ_def]; field_simp [hs0.ne', hls.ne']; ring
  set E_Ent := Entg - ((3 / 2) * α ^ 2 * Ah + β ^ 2 * lβ)
  set E_Mom := Momg - (α ^ 2 * Ah + β ^ 2 * lβ ^ 2)
  have hEnt_eq : Entg = (3 / 2) * α ^ 2 * Ah + β ^ 2 * lβ + E_Ent := by dsimp [E_Ent]; ring
  have hMom_eq : Momg = α ^ 2 * Ah + β ^ 2 * lβ ^ 2 + E_Mom := by dsimp [E_Mom]; ring
  set T_Jquad := (α ^ 2 * (Jh - Ah * JB) + 2 * α * β * D + β ^ 2 * (JH0 - JB)) / b
  set T_Jlin := -(2 * α * L + 2 * β * C) * δ / b
  set T_shift := (2 / 3) * (Entg / b - Real.log b / 2)
  set T_M1 := -(s / 2) * (E_Mom / b)
  set T_M2 := (s / 2) * (α ^ 2 * Ah + β ^ 2 * lβ ^ 2) * δ / b
  set T_M3 := (s / 2) * (Entg / b) ^ 2
  set T_Mlog := -2 * C ^ 2 / (s * ls ^ 2) * ((lβ / ls) ^ 2 - 1)
  have hsplit : Fval - JB - 2 * L ^ 2 / (Ah * s) - 2 * C ^ 2 / (s * ls ^ 2) =
      T_Jquad + T_Jlin + T_shift + T_M1 + T_M2 + T_M3 + T_Mlog := by
    dsimp [Fval]
    rw [hMom_eq]
    have hmain := trial_algebra_split JB Jh JH0 Ah L C D α β b δ s ls (lβ / ls) E_Mom Entg
      (Real.log b) hb_def rfl hb0.ne' hs0.ne' hls.ne' hAh.ne' h2αL h2βC hα2Ah hβ2log
    rw [hrβ_mul] at hmain
    exact hmain
  have hmul_eq : s * ls ^ 2 * (Fval - JB - 2 * L ^ 2 / (Ah * s)) - 2 * C ^ 2 =
      s * ls ^ 2 * (T_Jquad + T_Jlin + T_shift + T_M1 + T_M2 + T_M3 + T_Mlog) := by
    rw [← hsplit]
    field_simp [hs0.ne', hls.ne']
  rw [hmul_eq, abs_mul, abs_of_pos (mul_pos hs0 (pow_pos hls 2))]
  have hs_le_s2 : s ≤ s ^ 2 := by nlinarith only [hs1, hs0]
  have hs2_ge1 : 1 ≤ s ^ 2 := by nlinarith only [hs1, hs0]
  have hs2_le_s3 : s ^ 2 ≤ s ^ 3 := by nlinarith only [hs1, hs2_ge1]
  have hs2_le_s4 : s ^ 2 ≤ (s ^ 2) ^ 2 := by nlinarith only [hs2_ge1]
  have hα_cub_le : α ^ 3 ≤ (2 * L / Ah) ^ 3 / s ^ 2 := by
    rw [hα_val, div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hs0 2) hs2_le_s3
  -- Bound each of the 7 terms times s * ls^2.
  have hB1 : s * ls ^ 2 * |T_Jquad| ≤
      (|Jh - Ah * JB| * (2 * L / Ah) ^ 2 + 2 * |D| * (2 * L / Ah) * (2 * C) +
        |JH0 - JB| * (2 * C) ^ 2) * (ls ^ 2 / s) := by
    dsimp [T_Jquad]
    rw [abs_div, abs_of_pos hb0]
    have hnum : |α ^ 2 * (Jh - Ah * JB) + 2 * α * β * D + β ^ 2 * (JH0 - JB)| ≤
        (|Jh - Ah * JB| * (2 * L / Ah) ^ 2 + 2 * |D| * (2 * L / Ah) * (2 * C) +
          |JH0 - JB| * (2 * C) ^ 2) / s ^ 2 := by
      have ha2 : α ^ 2 = (2 * L / Ah) ^ 2 / s ^ 2 := by rw [hα_val]; ring
      have hab : α * β ≤ (2 * L / Ah) * (2 * C) / s ^ 2 := by
        calc
          α * β ≤ α * (2 * C / s) := mul_le_mul_of_nonneg_left hβ_le hα_pos.le
          _ = (2 * L / Ah) * (2 * C) / s ^ 2 := by rw [hα_val]; ring
      have hb2 : β ^ 2 ≤ (2 * C) ^ 2 / s ^ 2 := by
        have h1 := pow_le_pow_left₀ hβ_pos.le hβ_le 2
        refine h1.trans_eq (by ring)
      calc
        _ ≤ |α ^ 2 * (Jh - Ah * JB)| + |2 * α * β * D| + |β ^ 2 * (JH0 - JB)| := by
          have ht1 := abs_add_le (α ^ 2 * (Jh - Ah * JB) + 2 * α * β * D) (β ^ 2 * (JH0 - JB))
          have ht2 := abs_add_le (α ^ 2 * (Jh - Ah * JB)) (2 * α * β * D)
          linarith only [ht1, ht2]
        _ = α ^ 2 * |Jh - Ah * JB| + 2 * (α * β) * |D| + β ^ 2 * |JH0 - JB| := by
          simp only [abs_mul, abs_of_pos (pow_pos hα_pos 2), abs_of_pos (two_pos : (0 : ℝ) < 2),
            abs_of_pos hα_pos, abs_of_pos hβ_pos, abs_of_pos (pow_pos hβ_pos 2)]
          ring
        _ ≤ ((2 * L / Ah) ^ 2 / s ^ 2) * |Jh - Ah * JB| +
            2 * ((2 * L / Ah) * (2 * C) / s ^ 2) * |D| +
            ((2 * C) ^ 2 / s ^ 2) * |JH0 - JB| := by
          have h1 : α ^ 2 * |Jh - Ah * JB| = ((2 * L / Ah) ^ 2 / s ^ 2) * |Jh - Ah * JB| := by
            rw [ha2]
          have h2 : 2 * (α * β) * |D| ≤ 2 * ((2 * L / Ah) * (2 * C) / s ^ 2) * |D| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (by norm_num)) (abs_nonneg D)
          have h3 : β ^ 2 * |JH0 - JB| ≤ ((2 * C) ^ 2 / s ^ 2) * |JH0 - JB| :=
            mul_le_mul_of_nonneg_right hb2 (abs_nonneg _)
          linarith only [h1, h2, h3]
        _ = _ := by ring
    have hdiv := (div_le_self (abs_nonneg _) hb1).trans hnum
    have hmul := mul_le_mul_of_nonneg_left hdiv (mul_pos hs0 (pow_pos hls 2)).le
    refine hmul.trans_eq ?_
    field_simp [hs0.ne']
  have hB2 : s * ls ^ 2 * |T_Jlin| ≤ ((4 * L ^ 2 / Ah + 4 * C ^ 2) * Cδ) * (ls ^ 2 / s) := by
    dsimp [T_Jlin]
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hb0, abs_of_nonneg hδ_nn,
      abs_of_pos (by positivity : 0 < 2 * α * L + 2 * β * C)]
    have hsum_le : 2 * α * L + 2 * β * C ≤ (4 * L ^ 2 / Ah + 4 * C ^ 2) / s := by
      rw [h2αL, h2βC]
      have h2 : 4 * C ^ 2 / (s * ls ^ 2) ≤ 4 * C ^ 2 / s :=
        div_le_div_of_nonneg_left (by positivity) hs0 (by nlinarith only [hs0, hls_sq])
      rw [add_div]
      have h1 : 4 * L ^ 2 / (Ah * s) = (4 * L ^ 2 / Ah) / s := by ring
      linarith only [h1, h2]
    have hprod : (2 * α * L + 2 * β * C) * δ / b ≤ ((4 * L ^ 2 / Ah + 4 * C ^ 2) * Cδ) / s ^ 2 := by
      calc
        _ ≤ (2 * α * L + 2 * β * C) * δ := div_le_self (by positivity) hb1
        _ ≤ ((4 * L ^ 2 / Ah + 4 * C ^ 2) / s) * (Cδ / s ^ 2) :=
          mul_le_mul hsum_le hδ_le hδ_nn (by positivity)
        _ = ((4 * L ^ 2 / Ah + 4 * C ^ 2) * Cδ) / s ^ 3 := by ring
        _ ≤ ((4 * L ^ 2 / Ah + 4 * C ^ 2) * Cδ) / s ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hs0 2) hs2_le_s3
    have hmul := mul_le_mul_of_nonneg_left hprod (mul_pos hs0 (pow_pos hls 2)).le
    refine hmul.trans_eq ?_
    field_simp [hs0.ne']
  have hEnt_abs_split : |Entg| ≤
      ((3 / 2) * (2 * L / Ah) ^ 2 * Ah + 3 * (2 * L / Ah) ^ 3 * M3) / s ^ 2 + β ^ 2 * |lβ| := by
    rw [hEnt_eq]
    have h1 : |(3 / 2) * α ^ 2 * Ah + β ^ 2 * lβ + E_Ent| ≤
        (3 / 2) * α ^ 2 * Ah + β ^ 2 * |lβ| + |E_Ent| := by
      have ha := abs_add_le ((3 / 2) * α ^ 2 * Ah + β ^ 2 * lβ) E_Ent
      have hb := abs_add_le ((3 / 2) * α ^ 2 * Ah) (β ^ 2 * lβ)
      rw [abs_of_nonneg (by positivity : 0 ≤ (3 / 2) * α ^ 2 * Ah),
        abs_mul, abs_of_nonneg (sq_nonneg β)] at hb
      linarith only [ha, hb]
    have h2 : (3 / 2) * α ^ 2 * Ah = ((3 / 2) * (2 * L / Ah) ^ 2 * Ah) / s ^ 2 := by
      rw [hα_val]; ring
    have h3 : |E_Ent| ≤ (3 * (2 * L / Ah) ^ 3 * M3) / s ^ 2 := by
      calc
        |E_Ent| ≤ 3 * α ^ 3 * M3 := hEnt_err
        _ ≤ 3 * ((2 * L / Ah) ^ 3 / s ^ 2) * M3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_cub_le (by norm_num)) hM3
        _ = _ := by ring
    have h4 : ((3 / 2) * (2 * L / Ah) ^ 2 * Ah + 3 * (2 * L / Ah) ^ 3 * M3) / s ^ 2 =
        (3 / 2) * (2 * L / Ah) ^ 2 * Ah / s ^ 2 + 3 * (2 * L / Ah) ^ 3 * M3 / s ^ 2 := by ring
    linarith only [h1, h2, h3, h4]
  have hlogb_le : |Real.log b| ≤ (Cδ + Cδ ^ 2) / s ^ 2 := by
    rw [hb_def]
    have h1 := log_one_add_nonneg_le hδ_nn
    have h2 : |Real.log (1 + δ)| ≤ δ + δ ^ 2 := by
      have ht := abs_add_le (Real.log (1 + δ) - δ) δ
      rw [sub_add_cancel, abs_of_nonneg hδ_nn] at ht
      linarith only [h1, ht]
    have h3 : δ ^ 2 ≤ Cδ ^ 2 / s ^ 2 := by
      have hsq := pow_le_pow_left₀ hδ_nn hδ_le 2
      rw [div_pow] at hsq
      exact hsq.trans (div_le_div_of_nonneg_left (sq_nonneg Cδ) (pow_pos hs0 2) hs2_le_s4)
    rw [add_div]
    linarith only [h2, hδ_le, h3]
  have hB3 : s * ls ^ 2 * |T_shift| ≤
      ((2 / 3) * ((3 / 2) * (2 * L / Ah) ^ 2 * Ah + 3 * (2 * L / Ah) ^ 3 * M3 +
        (1 / 2) * Cδ + Cδ ^ 2)) * (ls ^ 2 / s) +
      (8 / 3) * C ^ 2 * (|lβ / ls| / (s * ls)) := by
    dsimp [T_shift]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    have hdiff : |Entg / b - Real.log b / 2| ≤ |Entg| + |Real.log b| / 2 := by
      calc
        _ ≤ |Entg / b| + |Real.log b / 2| := abs_sub _ _
        _ = |Entg| / b + |Real.log b| / 2 := by
          rw [abs_div, abs_div, abs_of_pos hb0, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        _ ≤ |Entg| + |Real.log b| / 2 := by
          have hd := div_le_self (abs_nonneg Entg) hb1
          linarith only [hd]
    have hβ_term : s * ls ^ 2 * ((2 / 3) * (β ^ 2 * |lβ|)) =
        (8 / 3) * C ^ 2 * (|lβ / ls| / (s * ls)) := by
      rw [abs_div, abs_of_pos hls, hβ_def]
      field_simp [hs0.ne', hls.ne']; ring
    have hmain : (2 / 3) * (((3 / 2) * (2 * L / Ah) ^ 2 * Ah + 3 * (2 * L / Ah) ^ 3 * M3) / s ^ 2 +
        (Cδ + Cδ ^ 2) / s ^ 2 / 2) ≤
        (2 / 3) * ((3 / 2) * (2 * L / Ah) ^ 2 * Ah + 3 * (2 * L / Ah) ^ 3 * M3 +
          (1 / 2) * Cδ + Cδ ^ 2) / s ^ 2 := by
      have hC2 : 0 ≤ Cδ ^ 2 / s ^ 2 := by positivity
      have h1 : (Cδ + Cδ ^ 2) / s ^ 2 / 2 = (1 / 2) * Cδ / s ^ 2 + (1 / 2) * (Cδ ^ 2 / s ^ 2) := by
        ring
      have h2 : ((3 / 2) * (2 * L / Ah) ^ 2 * Ah + 3 * (2 * L / Ah) ^ 3 * M3 +
          (1 / 2) * Cδ + Cδ ^ 2) / s ^ 2 =
          ((3 / 2) * (2 * L / Ah) ^ 2 * Ah + 3 * (2 * L / Ah) ^ 3 * M3) / s ^ 2 +
          (1 / 2) * Cδ / s ^ 2 + Cδ ^ 2 / s ^ 2 := by ring
      have h3 : (2 / 3) * ((3 / 2) * (2 * L / Ah) ^ 2 * Ah + 3 * (2 * L / Ah) ^ 3 * M3 +
          (1 / 2) * Cδ + Cδ ^ 2) / s ^ 2 =
          (2 / 3) * (((3 / 2) * (2 * L / Ah) ^ 2 * Ah + 3 * (2 * L / Ah) ^ 3 * M3 +
            (1 / 2) * Cδ + Cδ ^ 2) / s ^ 2) := by ring
      rw [h3, h1, h2]
      linarith only [hC2]
    have htot : (2 / 3) * |Entg / b - Real.log b / 2| ≤
        (2 / 3) * ((3 / 2) * (2 * L / Ah) ^ 2 * Ah + 3 * (2 * L / Ah) ^ 3 * M3 +
          (1 / 2) * Cδ + Cδ ^ 2) / s ^ 2 +
        (2 / 3) * (β ^ 2 * |lβ|) := by linarith only [hdiff, hEnt_abs_split, hlogb_le, hmain]
    have hmul := mul_le_mul_of_nonneg_left htot (mul_pos hs0 (pow_pos hls 2)).le
    rw [mul_add, hβ_term] at hmul
    refine hmul.trans_eq ?_
    have hterm1 : s * ls ^ 2 * (2 / 3 * (3 / 2 * (2 * L / Ah) ^ 2 * Ah +
        3 * (2 * L / Ah) ^ 3 * M3 + 1 / 2 * Cδ + Cδ ^ 2) / s ^ 2) =
        2 / 3 * (3 / 2 * (2 * L / Ah) ^ 2 * Ah + 3 * (2 * L / Ah) ^ 3 * M3 +
          1 / 2 * Cδ + Cδ ^ 2) * (ls ^ 2 / s) := by
      field_simp [hs0.ne']
    rw [hterm1]
  have hB4 : s * ls ^ 2 * |T_M1| ≤ ((5 / 2) * (2 * L / Ah) ^ 3 * M3) * (ls ^ 2 / s) := by
    dsimp [T_M1]
    rw [abs_mul, abs_neg, abs_of_pos (half_pos hs0), abs_div, abs_of_pos hb0]
    have h1 : |E_Mom| / b ≤ 5 * (2 * L / Ah) ^ 3 * M3 / s ^ 3 := by
      calc
        |E_Mom| / b ≤ |E_Mom| := div_le_self (abs_nonneg _) hb1
        _ ≤ 5 * α ^ 3 * M3 := hMom_err
        _ = 5 * (2 * L / Ah) ^ 3 * M3 / s ^ 3 := by rw [hα_val]; ring
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (half_pos hs0).le)
      (mul_pos hs0 (pow_pos hls 2)).le
    refine hmul.trans_eq ?_
    field_simp [hs0.ne']
  have hB5 : s * ls ^ 2 * |T_M2| ≤
      ((2 * L ^ 2 / Ah + 2 * C ^ 2) * Cδ) * (ls ^ 2 / s) +
      2 * C ^ 2 * (lβ / ls) ^ 2 * (Cδ / s ^ 2) := by
    dsimp [T_M2]
    rw [abs_of_nonneg (by positivity)]
    have hβ2log_raw : β ^ 2 * lβ ^ 2 = 4 * C ^ 2 / (s ^ 2 * ls ^ 2) * (lβ / ls) ^ 2 := by
      simpa only [hrβ_mul] using hβ2log
    have h1 : s / 2 * (α ^ 2 * Ah + β ^ 2 * lβ ^ 2) * δ / b ≤
        s / 2 * (4 * L ^ 2 / (Ah * s ^ 2)) * (Cδ / s ^ 2) +
        s / 2 * (4 * C ^ 2 / (s ^ 2 * ls ^ 2) * (lβ / ls) ^ 2) * (Cδ / s ^ 2) := by
      calc
        _ ≤ s / 2 * (α ^ 2 * Ah + β ^ 2 * lβ ^ 2) * δ := div_le_self (by positivity) hb1
        _ ≤ s / 2 * (α ^ 2 * Ah + β ^ 2 * lβ ^ 2) * (Cδ / s ^ 2) :=
          mul_le_mul_of_nonneg_left hδ_le (by positivity)
        _ = _ := by rw [hα2Ah, hβ2log_raw]; ring
    have hmul := (mul_le_mul_of_nonneg_left h1 (mul_pos hs0 (pow_pos hls 2)).le).trans_eq
      (mul_add _ _ _)
    have hpart1 : s * ls ^ 2 * (s / 2 * (4 * L ^ 2 / (Ah * s ^ 2)) * (Cδ / s ^ 2)) ≤
        ((2 * L ^ 2 / Ah + 2 * C ^ 2) * Cδ) * (ls ^ 2 / s) := by
      have heq : s * ls ^ 2 * (s / 2 * (4 * L ^ 2 / (Ah * s ^ 2)) * (Cδ / s ^ 2)) =
          ((2 * L ^ 2 / Ah) * Cδ) * (ls ^ 2 / s ^ 2) := by
        field_simp [hs0.ne', hAh.ne']; ring
      rw [heq]
      have hsle : ls ^ 2 / s ^ 2 ≤ ls ^ 2 / s :=
        div_le_div_of_nonneg_left (sq_nonneg _) hs0 hs_le_s2
      have hcle : (2 * L ^ 2 / Ah) * Cδ ≤ (2 * L ^ 2 / Ah + 2 * C ^ 2) * Cδ := by
        have hC2 : 0 ≤ 2 * C ^ 2 * Cδ := by positivity
        linarith only [hC2]
      exact mul_le_mul hcle hsle (by positivity) (by positivity)
    have hpart2 : s * ls ^ 2 *
        (s / 2 * (4 * C ^ 2 / (s ^ 2 * ls ^ 2) * (lβ / ls) ^ 2) * (Cδ / s ^ 2)) =
        2 * C ^ 2 * (lβ / ls) ^ 2 * (Cδ / s ^ 2) := by
      field_simp [hs0.ne', hls.ne']; ring
    rw [hpart2] at hmul
    linarith only [hmul, hpart1]
  have hB6 : s * ls ^ 2 * |T_M3| ≤
      ((1 / 2) * ((3 / 2) * (2 * L / Ah) ^ 2 * Ah + (2 * C) ^ 2 +
        3 * (2 * L / Ah) ^ 3 * M3) ^ 2) * (ls ^ 2 / s) := by
    dsimp [T_M3]
    rw [abs_of_nonneg (by positivity)]
    have hβlog_le : β ^ 2 * |lβ| ≤ (2 * C) ^ 2 / s ^ 2 := by
      have h1 : |lβ| ≤ 2 * ls := by
        rw [abs_div, abs_of_pos hls] at hlogβ2
        exact (div_le_iff₀ hls).mp hlogβ2
      have hls_sq4 : 4 < ls ^ 2 := by nlinarith only [hls2]
      have h2 : 2 * ls ≤ ls ^ 4 := by
        have hls3 : 8 * ls ≤ ls ^ 3 * ls := by nlinarith only [hls2, hls_sq4]
        have : ls ^ 3 * ls = ls ^ 4 := by ring
        linarith only [hls3, this, hls]
      rw [hβ_def, div_pow, mul_pow s (ls ^ 2) 2]
      have h3 : (2 * C) ^ 2 / (s ^ 2 * (ls ^ 2) ^ 2) * |lβ| ≤
          (2 * C) ^ 2 / (s ^ 2 * (ls ^ 2) ^ 2) * ls ^ 4 :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      refine h3.trans_eq ?_
      field_simp [hs0.ne', hls.ne']
    have hEnt_tot : |Entg| ≤
        ((3 / 2) * (2 * L / Ah) ^ 2 * Ah + (2 * C) ^ 2 + 3 * (2 * L / Ah) ^ 3 * M3) / s ^ 2 := by
      have hsum : ((3 / 2) * (2 * L / Ah) ^ 2 * Ah + 3 * (2 * L / Ah) ^ 3 * M3) / s ^ 2 +
          (2 * C) ^ 2 / s ^ 2 =
          ((3 / 2) * (2 * L / Ah) ^ 2 * Ah + (2 * C) ^ 2 + 3 * (2 * L / Ah) ^ 3 * M3) / s ^ 2 := by
        ring
      linarith only [hEnt_abs_split, hβlog_le, hsum]
    have hEnt_div : |Entg / b| ≤
        ((3 / 2) * (2 * L / Ah) ^ 2 * Ah + (2 * C) ^ 2 + 3 * (2 * L / Ah) ^ 3 * M3) / s ^ 2 := by
      rw [abs_div, abs_of_pos hb0]
      exact (div_le_self (abs_nonneg _) hb1).trans hEnt_tot
    have hsq : (Entg / b) ^ 2 ≤
        (((3 / 2) * (2 * L / Ah) ^ 2 * Ah + (2 * C) ^ 2 + 3 * (2 * L / Ah) ^ 3 * M3) / s ^ 2) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hEnt_div 2
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (half_pos hs0).le)
      (mul_pos hs0 (pow_pos hls 2)).le
    have heq : s * ls ^ 2 * (s / 2 *
        (((3 / 2) * (2 * L / Ah) ^ 2 * Ah + (2 * C) ^ 2 + 3 * (2 * L / Ah) ^ 3 * M3) / s ^ 2) ^ 2) =
        ((1 / 2) * ((3 / 2) * (2 * L / Ah) ^ 2 * Ah + (2 * C) ^ 2 +
          3 * (2 * L / Ah) ^ 3 * M3) ^ 2) * (ls ^ 2 / s ^ 2) := by
      field_simp [hs0.ne']
    have hsle : ls ^ 2 / s ^ 2 ≤ ls ^ 2 / s :=
      div_le_div_of_nonneg_left (sq_nonneg _) hs0 hs_le_s2
    calc
      _ ≤ _ := hmul
      _ = _ := heq
      _ ≤ _ := mul_le_mul_of_nonneg_left hsle (by positivity)
  have hB7 : s * ls ^ 2 * |T_Mlog| = 2 * C ^ 2 * |(lβ / ls) ^ 2 - 1| := by
    dsimp [T_Mlog]
    rw [show -2 * C ^ 2 / (s * ls ^ 2) * ((lβ / ls) ^ 2 - 1) =
        -((2 * C ^ 2 / (s * ls ^ 2)) * ((lβ / ls) ^ 2 - 1)) by ring,
      abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * C ^ 2 / (s * ls ^ 2))]
    field_simp [hs0.ne', hls.ne']
  have htri : |T_Jquad + T_Jlin + T_shift + T_M1 + T_M2 + T_M3 + T_Mlog| ≤
      |T_Jquad| + |T_Jlin| + |T_shift| + |T_M1| + |T_M2| + |T_M3| + |T_Mlog| := by
    have h1 := abs_add_le (T_Jquad + T_Jlin + T_shift + T_M1 + T_M2 + T_M3) T_Mlog
    have h2 := abs_add_le (T_Jquad + T_Jlin + T_shift + T_M1 + T_M2) T_M3
    have h3 := abs_add_le (T_Jquad + T_Jlin + T_shift + T_M1) T_M2
    have h4 := abs_add_le (T_Jquad + T_Jlin + T_shift) T_M1
    have h5 := abs_add_le (T_Jquad + T_Jlin) T_shift
    have h6 := abs_add_le T_Jquad T_Jlin
    linarith only [h1, h2, h3, h4, h5, h6]
  have hmul_tri := mul_le_mul_of_nonneg_left htri (mul_pos hs0 (pow_pos hls 2)).le
  have hpos_q : 0 ≤ ls ^ 2 / s := by positivity
  dsimp [K_err]
  linarith only [hB1, hB2, hB3, hB4, hB5, hB6, hB7, hmul_tri, hpos_q]

/-- Goal 3: Eventual admissibility and exact two-term asymptotic expansion for trial s. -/
theorem trial_asymptotics {h : X → ℝ} (hh_cd : ∀ k : ℕ, ContDiff ℝ k h)
    (hh_cs : HasCompactSupport h) (hh_supp : tsupport h ⊆ {x : X | 0 < ‖x‖ ∧ ‖x‖ < R})
    (hh_mean : (∫ x : X, h x) = 0) (hh_area : 0 < area h)
    (hL : 0 < BJ B h) :
    let L := BJ B h
    let trial := fun (s : ℝ) =>
      restore (fun x => B x + (2 * L / (area h * s)) * h x +
        (2 * C / (s * (Real.log s) ^ 2)) * H₀ x)
    (∀ᶠ s in atTop, A (trial s)) ∧
    Tendsto (fun s => s * (Real.log s) ^ 2 *
        (F s (trial s) - J B - 2 * L ^ 2 / (area h * s)) - 2 * C ^ 2)
      atTop (𝓝 0) := by
  intro L trial
  set Ah := area h
  set D := BJ h H₀
  set α : ℝ → ℝ := fun s => 2 * L / (Ah * s)
  set β : ℝ → ℝ := fun s => 2 * C / (s * (Real.log s) ^ 2)
  set g : ℝ → X → ℝ := fun s x => B x + α s * h x + β s * H₀ x
  have hnice_h : Nice h := nice_smooth_test hh_cd hh_cs hh_supp
  obtain ⟨Mh, hMh_nn, hMh⟩ := smooth_test_bounded hh_cd hh_cs
  have hC_pos : 0 < C := C_pos
  have hH₀_int : Integrable H₀ volume := by
    rw [H₀_eq_sub]
    have h1 := TfcTf000.AlphaZero.scaledBall_integrable 3 ((2 : ℝ) ^ ((1 : ℝ) / 3))
    have h2 : Integrable B volume := by
      rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_integrable 3
    exact h1.sub h2
  have hH₀_sq : ∀ x : X, (H₀ x) ^ 2 = H₀ x := by
    intro x; unfold H₀; split_ifs <;> norm_num
  have hH₀_val : (∫ x : X, H₀ x) = 1 := by
    have heq : (fun x : X => (H₀ x) ^ 2) = H₀ := funext hH₀_sq
    rw [← heq]
    exact area_H₀
  have hB_int : Integrable B volume := by
    rw [← ballTrial_three]; exact TfcTf000.AlphaZero.ballTrial_integrable 3
  have hh_int : Integrable h volume := smooth_test_integrable hh_cd hh_cs
  have hh_sq_int : Integrable (fun x : X => (h x) ^ 2) volume :=
    (smooth_test_memLp hh_cd hh_cs).integrable_sq
  have hh_cub_int : Integrable (fun x : X => |h x| ^ 3) volume := by
    refine (hh_sq_int.const_mul Mh).mono'
      ((hh_cd 0).continuous.abs.pow 3).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3),
      show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, sq_abs]
    exact mul_le_mul_of_nonneg_right (hMh x) (sq_nonneg _)
  set M3 : ℝ := ∫ x : X, |h x| ^ 3
  have hM3_nn : 0 ≤ M3 := integral_nonneg fun _ => pow_nonneg (abs_nonneg _) 3
  -- Eventually s > exp 1, |α s| * Mh ≤ 1/2, β s > 0, β s < 1.
  have hα_zero : Tendsto α atTop (𝓝 0) := by
    dsimp [α]
    have : (fun s : ℝ => 2 * L / (Ah * s)) = fun s => (2 * L / Ah) * s⁻¹ := by
      funext s; ring
    rw [this]
    simpa using tendsto_inv_atTop_zero.const_mul (2 * L / Ah)
  have hβ_zero : Tendsto β atTop (𝓝 0) := by
    dsimp [β]
    have hlog2 : Tendsto (fun s : ℝ => (Real.log s) ^ 2) atTop atTop :=
      (Real.tendsto_log_atTop.atTop_mul_atTop₀ Real.tendsto_log_atTop).congr (fun s => (sq _).symm)
    have hden : Tendsto (fun s : ℝ => s * (Real.log s) ^ 2) atTop atTop :=
      Filter.Tendsto.atTop_mul_atTop₀ tendsto_id hlog2
    exact tendsto_const_nhds.div_atTop hden
  have hev_s : ∀ᶠ s : ℝ in atTop, Real.exp 1 < s := eventually_gt_atTop (Real.exp 1)
  have hev_α : ∀ᶠ s : ℝ in atTop, |α s| * Mh ≤ 1 / 2 := by
    have h1 : Tendsto (fun s => |α s| * Mh) atTop (𝓝 0) := by
      simpa using hα_zero.abs.mul_const Mh
    exact h1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev_β1 : ∀ᶠ s : ℝ in atTop, β s ≤ 1 :=
    hβ_zero.eventually (Iic_mem_nhds zero_lt_one)
  -- For any large s, establish exact identities for g s and restore (g s).
  have hgood : ∀ᶠ s : ℝ in atTop,
      A (trial s) ∧
      0 < s ∧ 0 < Real.log s ∧ 0 < α s ∧ 0 < β s ∧
      area (g s) = 1 + (α s) ^ 2 * Ah + (β s) ^ 2 ∧
      |Ent (g s) - ((3 / 2) * (α s) ^ 2 * Ah + (β s) ^ 2 * Real.log (β s))| ≤
        3 * (α s) ^ 3 * M3 ∧
      |M (g s) - ((α s) ^ 2 * Ah + (β s) ^ 2 * (Real.log (β s)) ^ 2)| ≤
        5 * (α s) ^ 3 * M3 ∧
      J (trial s) = J (g s) / area (g s) +
        (2 / 3) * (Ent (g s) / area (g s) - Real.log (area (g s)) / 2) ∧
      M (trial s) = M (g s) / area (g s) - (Ent (g s) / area (g s)) ^ 2 ∧
      J (g s) = J B + 2 * α s * L + 2 * β s * C +
        (α s) ^ 2 * J h + 2 * α s * β s * D + (β s) ^ 2 * J H₀ := by
    filter_upwards [hev_s, hev_α, hev_β1] with s hs hαM hβ1
    have hs0 : 0 < s := (Real.exp_pos 1).trans hs
    have hls : 0 < Real.log s := by
      have := Real.log_lt_log (Real.exp_pos 1) hs
      rw [Real.log_exp] at this; linarith
    have hα_pos : 0 < α s := div_pos (by positivity) (mul_pos hh_area hs0)
    have hβ_pos : 0 < β s := div_pos (by positivity) (mul_pos hs0 (pow_pos hls 2))
    have hαh_le : ∀ x : X, |α s * h x| ≤ 1 / 2 := fun x => by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hMh x) (abs_nonneg _)).trans hαM
    have hgnn : ∀ x : X, 0 ≤ g s x := by
      intro x
      dsimp [g]
      by_cases hx : ‖x‖ < R
      · rw [B, ite_eq_left hx, H₀, ite_eq_right (fun h1 => hx.not_ge h1.1), mul_zero, add_zero]
        have := (abs_le.mp (hαh_le x)).1
        linarith
      · have hh0 : h x = 0 := by
          by_contra hnz; exact hx (hh_supp (subset_tsupport h hnz)).2
        rw [B, ite_eq_right hx, hh0, mul_zero, add_zero, zero_add]
        have hH0 : 0 ≤ H₀ x := by unfold H₀; split_ifs <;> norm_num
        exact mul_nonneg hβ_pos.le hH0
    have hnice_g : Nice (g s) :=
      (nice_B.add (hnice_h.const_mul (α s))).add (nice_H₀.const_mul (β s))
    have harea_g : area (g s) = 1 + (α s) ^ 2 * Ah + (β s) ^ 2 := by
      have hpt : (fun x : X => (g s x) ^ 2) = fun x =>
          (B x) ^ 2 + (2 * α s) * h x + (α s) ^ 2 * (h x) ^ 2 + (β s) ^ 2 * (H₀ x) ^ 2 := by
        funext x
        dsimp [g]
        have h1 := B_mul_H₀ x
        have h2 := smooth_test_mul_B hh_supp x
        have h3 := smooth_test_mul_H₀ hh_supp x
        calc
          (B x + α s * h x + β s * H₀ x) ^ 2 =
              (B x) ^ 2 + 2 * α s * (B x * h x) + 2 * β s * (B x * H₀ x) +
              (α s) ^ 2 * (h x) ^ 2 + 2 * α s * β s * (H₀ x * h x) +
              (β s) ^ 2 * (H₀ x) ^ 2 := by ring
          _ = _ := by rw [h1, h2, h3]; ring
      have hB2 : Integrable (fun x : X => (B x) ^ 2) volume := nice_B.mem.integrable_sq
      have hH2 : Integrable (fun x : X => (H₀ x) ^ 2) volume := nice_H₀.mem.integrable_sq
      have hs1 : Integrable (fun x : X => (B x) ^ 2 + (2 * α s) * h x) volume :=
        hB2.add (hh_int.const_mul _)
      have hs2 : Integrable (fun x : X => (B x) ^ 2 + (2 * α s) * h x +
          (α s) ^ 2 * (h x) ^ 2) volume :=
        hs1.add (hh_sq_int.const_mul _)
      unfold area
      rw [hpt, integral_add hs2 (hH2.const_mul _), integral_add hs1 (hh_sq_int.const_mul _),
        integral_add hB2 (hh_int.const_mul _), integral_const_mul, integral_const_mul,
        integral_const_mul, hh_mean]
      change area B + 2 * α s * 0 + (α s) ^ 2 * Ah + (β s) ^ 2 * area H₀ = _
      rw [area_B, area_H₀]
      ring
    have harea_pos : 0 < area (g s) := by rw [harea_g]; positivity
    -- Pointwise decomposition of Ent (g s) and M (g s) into interior + shell.
    let fEnt : X → ℝ := fun x => (1 + α s * h x) ^ 2 * Real.log (1 + α s * h x)
    let fMom : X → ℝ := fun x => ((1 + α s * h x) * Real.log (1 + α s * h x)) ^ 2
    have hfEnt_eq : (fun x : X => (g s x) ^ 2 * Real.log (g s x)) =
        fun x => fEnt x + ((β s) ^ 2 * Real.log (β s)) * H₀ x := by
      funext x
      dsimp [g, fEnt]
      by_cases hx : ‖x‖ < R
      · rw [B, ite_eq_left hx, H₀, ite_eq_right (fun h1 => hx.not_ge h1.1),
          mul_zero, add_zero, mul_zero, add_zero]
      · have hh0 : h x = 0 := by
          by_contra hnz; exact hx (hh_supp (subset_tsupport h hnz)).2
        rw [B, ite_eq_right hx, hh0, mul_zero, add_zero, zero_add, add_zero, Real.log_one,
          mul_zero, zero_add]
        unfold H₀
        split_ifs <;> simp
    have hfMom_eq : (fun x : X => (g s x * Real.log (g s x)) ^ 2) =
        fun x => fMom x + ((β s) ^ 2 * (Real.log (β s)) ^ 2) * H₀ x := by
      funext x
      dsimp [g, fMom]
      by_cases hx : ‖x‖ < R
      · rw [B, ite_eq_left hx, H₀, ite_eq_right (fun h1 => hx.not_ge h1.1),
          mul_zero, add_zero, mul_zero, add_zero]
      · have hh0 : h x = 0 := by
          by_contra hnz; exact hx (hh_supp (subset_tsupport h hnz)).2
        rw [B, ite_eq_right hx, hh0, mul_zero, add_zero, zero_add, add_zero, Real.log_one,
          mul_zero, zero_pow (by decide), zero_add]
        unfold H₀
        split_ifs <;> simp [mul_pow]
    have hfEnt_cont : Continuous fEnt := by
      have hpos : ∀ x : X, 1 + α s * h x ≠ 0 := fun x => by
        have := (abs_le.mp (hαh_le x)).1; linarith
      exact (((continuous_const.add (continuous_const.mul (hh_cd 0).continuous)).pow 2).mul
        ((continuous_const.add (continuous_const.mul (hh_cd 0).continuous)).log hpos))
    have hfMom_cont : Continuous fMom := by
      have hpos : ∀ x : X, 1 + α s * h x ≠ 0 := fun x => by
        have := (abs_le.mp (hαh_le x)).1; linarith
      exact (((continuous_const.add (continuous_const.mul (hh_cd 0).continuous)).mul
        ((continuous_const.add (continuous_const.mul (hh_cd 0).continuous)).log hpos)).pow 2)
    have hfEnt_cs : HasCompactSupport fEnt := by
      refine HasCompactSupport.of_support_subset_isCompact hh_cs.isCompact fun x hx => ?_
      by_contra hnm
      have hh0 : h x = 0 := image_eq_zero_of_notMem_tsupport hnm
      exact hx (by simp [fEnt, hh0])
    have hfMom_cs : HasCompactSupport fMom := by
      refine HasCompactSupport.of_support_subset_isCompact hh_cs.isCompact fun x hx => ?_
      by_contra hnm
      have hh0 : h x = 0 := image_eq_zero_of_notMem_tsupport hnm
      exact hx (by simp [fMom, hh0])
    have hfEnt_int : Integrable fEnt volume := hfEnt_cont.integrable_of_hasCompactSupport hfEnt_cs
    have hfMom_int : Integrable fMom volume := hfMom_cont.integrable_of_hasCompactSupport hfMom_cs
    have hEnt_int : Integrable (fun x : X => (g s x) ^ 2 * Real.log (g s x)) volume := by
      rw [hfEnt_eq]; exact hfEnt_int.add (hH₀_int.const_mul _)
    have hMom_int : Integrable (fun x : X => (g s x * Real.log (g s x)) ^ 2) volume := by
      rw [hfMom_eq]; exact hfMom_int.add (hH₀_int.const_mul _)
    have hEnt_err : |Ent (g s) - ((3 / 2) * (α s) ^ 2 * Ah + (β s) ^ 2 * Real.log (β s))| ≤
        3 * (α s) ^ 3 * M3 := by
      have hEnt_val : Ent (g s) = (∫ x : X, fEnt x) + (β s) ^ 2 * Real.log (β s) := by
        unfold Ent
        rw [hfEnt_eq, integral_add hfEnt_int (hH₀_int.const_mul _), integral_const_mul,
          hH₀_val, mul_one]
      have hlin_int : Integrable (fun x : X => α s * h x + (3 / 2) * (α s) ^ 2 * (h x) ^ 2) volume :=
        (hh_int.const_mul _).add (hh_sq_int.const_mul _)
      have hlin_val : (∫ x : X, α s * h x + (3 / 2) * (α s) ^ 2 * (h x) ^ 2) =
          (3 / 2) * (α s) ^ 2 * Ah := by
        rw [integral_add (hh_int.const_mul _) (hh_sq_int.const_mul _),
          integral_const_mul, integral_const_mul, hh_mean]
        change α s * 0 + (3 / 2) * (α s) ^ 2 * Ah = _
        ring
      rw [hEnt_val, show (∫ x, fEnt x) + (β s) ^ 2 * Real.log (β s) -
          ((3 / 2) * (α s) ^ 2 * Ah + (β s) ^ 2 * Real.log (β s)) =
          (∫ x, fEnt x) - ∫ x, (α s * h x + (3 / 2) * (α s) ^ 2 * (h x) ^ 2) by
            rw [hlin_val]; ring]
      rw [← integral_sub hfEnt_int hlin_int]
      apply abs_integral_le_integral_abs.trans
      calc
        _ ≤ ∫ x : X, (3 * (α s) ^ 3) * |h x| ^ 3 := by
          refine integral_mono (hfEnt_int.sub hlin_int).abs (hh_cub_int.const_mul _) fun x => ?_
          have h1 := ent_one_add_approx (hαh_le x)
          rw [abs_mul, abs_of_pos hα_pos] at h1
          have h2 : α s * h x + 3 / 2 * (α s * h x) ^ 2 =
              α s * h x + 3 / 2 * (α s) ^ 2 * (h x) ^ 2 := by ring
          have h3 : 3 * (α s * |h x|) ^ 3 = 3 * (α s) ^ 3 * |h x| ^ 3 := by ring
          rw [h2, h3] at h1
          exact h1
        _ = 3 * (α s) ^ 3 * M3 := by rw [integral_const_mul]
    have hMom_err : |M (g s) - ((α s) ^ 2 * Ah + (β s) ^ 2 * (Real.log (β s)) ^ 2)| ≤
        5 * (α s) ^ 3 * M3 := by
      have hMom_val : M (g s) = (∫ x : X, fMom x) + (β s) ^ 2 * (Real.log (β s)) ^ 2 := by
        unfold M
        rw [hfMom_eq, integral_add hfMom_int (hH₀_int.const_mul _), integral_const_mul,
          hH₀_val, mul_one]
      have hq_val : (∫ x : X, (α s) ^ 2 * (h x) ^ 2) = (α s) ^ 2 * Ah := by
        rw [integral_const_mul]; rfl
      rw [hMom_val, show (∫ x, fMom x) + (β s) ^ 2 * (Real.log (β s)) ^ 2 -
          ((α s) ^ 2 * Ah + (β s) ^ 2 * (Real.log (β s)) ^ 2) =
          (∫ x, fMom x) - ∫ x, (α s) ^ 2 * (h x) ^ 2 by rw [hq_val]; ring]
      rw [← integral_sub hfMom_int (hh_sq_int.const_mul _)]
      apply abs_integral_le_integral_abs.trans
      calc
        _ ≤ ∫ x : X, (5 * (α s) ^ 3) * |h x| ^ 3 := by
          refine integral_mono (hfMom_int.sub (hh_sq_int.const_mul _)).abs
            (hh_cub_int.const_mul _) fun x => ?_
          have h1 := mom_one_add_approx (hαh_le x)
          rw [abs_mul, abs_of_pos hα_pos] at h1
          have h2 : (α s * h x) ^ 2 = (α s) ^ 2 * (h x) ^ 2 := by ring
          have h3 : 5 * (α s * |h x|) ^ 3 = 5 * (α s) ^ 3 * |h x| ^ 3 := by ring
          rw [h2, h3] at h1
          exact h1
        _ = 5 * (α s) ^ 3 * M3 := by rw [integral_const_mul]
    obtain ⟨hA_r, hJ_r, hM_r⟩ := restore_props hnice_g hgnn harea_pos hEnt_int hMom_int
    have hJg := J_triple_expand nice_B hnice_h nice_H₀ (α s) (β s)
    exact ⟨hA_r, hs0, hls, hα_pos, hβ_pos, harea_g, hEnt_err, hMom_err, hJ_r, hM_r, hJg⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hgood] with s hs; exact hs.1
  · -- Prove the exact two-term limit by showing every error term tends to 0.
    -- Auxiliary limits at atTop:
    have hlog2_s : Tendsto (fun s : ℝ => (Real.log s) ^ 2 / s) atTop (𝓝 0) :=
      tendsto_log_sq_div_self
    have h1_s : Tendsto (fun s : ℝ => (1 : ℝ) / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1_log : Tendsto (fun s : ℝ => (1 : ℝ) / Real.log s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h1_log2 : Tendsto (fun s : ℝ => (1 : ℝ) / (Real.log s) ^ 2) atTop (𝓝 0) := by
      simpa [one_div, inv_pow] using h1_log.pow 2
    have hlogβ_ratio : Tendsto (fun s : ℝ => Real.log (β s) / Real.log s) atTop (𝓝 (-1)) :=
      tendsto_log_beta_div_log (by positivity : (0 : ℝ) < 2 * C)
    have hlogβ_sq_ratio : Tendsto (fun s : ℝ => (Real.log (β s) / Real.log s) ^ 2) atTop (𝓝 1) := by
      simpa using hlogβ_ratio.pow 2
    -- Rewrite the target expression cleanly using `hgood` and bound its absolute value
    -- by a finite sum of expressions that tend to 0!
    let K_err : ℝ :=
      |J h - Ah * J B| * (2 * L / Ah) ^ 2 +
      2 * |D| * (2 * L / Ah) * (2 * C) +
      |J H₀ - J B| * (2 * C) ^ 2 +
      (4 * L ^ 2 / Ah + 4 * C ^ 2) * ((2 * L / Ah) ^ 2 * Ah + (2 * C) ^ 2) +
      (2 / 3) * ((3 / 2) * (2 * L / Ah) ^ 2 * Ah + 3 * (2 * L / Ah) ^ 3 * M3 +
        (1 / 2) * ((2 * L / Ah) ^ 2 * Ah + (2 * C) ^ 2) +
        ((2 * L / Ah) ^ 2 * Ah + (2 * C) ^ 2) ^ 2) +
      (5 / 2) * (2 * L / Ah) ^ 3 * M3 +
      (2 * L ^ 2 / Ah + 2 * C ^ 2) * ((2 * L / Ah) ^ 2 * Ah + (2 * C) ^ 2) +
      (1 / 2) * ((3 / 2) * (2 * L / Ah) ^ 2 * Ah + (2 * C) ^ 2 +
        3 * (2 * L / Ah) ^ 3 * M3) ^ 2 + 1
    let bound : ℝ → ℝ := fun s =>
      K_err * ((Real.log s) ^ 2 / s) +
      (8 / 3) * C ^ 2 * (|Real.log (β s) / Real.log s| / (s * Real.log s)) +
      2 * C ^ 2 * |(Real.log (β s) / Real.log s) ^ 2 - 1| +
      2 * C ^ 2 * (Real.log (β s) / Real.log s) ^ 2 *
        (((2 * L / Ah) ^ 2 * Ah + (2 * C) ^ 2) / s ^ 2)
    have hbound_zero : Tendsto bound atTop (𝓝 0) := by
      have ht1 : Tendsto (fun s => K_err * ((Real.log s) ^ 2 / s)) atTop (𝓝 0) := by
        simpa using hlog2_s.const_mul K_err
      have ht2 : Tendsto (fun s => (8 / 3) * C ^ 2 *
          (|Real.log (β s) / Real.log s| / (s * Real.log s))) atTop (𝓝 0) := by
        have hden : Tendsto (fun s : ℝ => s * Real.log s) atTop atTop :=
          Filter.Tendsto.atTop_mul_atTop₀ tendsto_id Real.tendsto_log_atTop
        have hq : Tendsto (fun s => |Real.log (β s) / Real.log s| / (s * Real.log s))
            atTop (𝓝 0) := by
          have := hlogβ_ratio.abs.div_atTop hden
          simpa using this
        simpa using hq.const_mul ((8 / 3) * C ^ 2)
      have ht3 : Tendsto (fun s => 2 * C ^ 2 * |(Real.log (β s) / Real.log s) ^ 2 - 1|)
          atTop (𝓝 0) := by
        have h := (hlogβ_sq_ratio.sub_const 1).abs
        simpa using h.const_mul (2 * C ^ 2)
      have ht4 : Tendsto (fun s => 2 * C ^ 2 * (Real.log (β s) / Real.log s) ^ 2 *
          (((2 * L / Ah) ^ 2 * Ah + (2 * C) ^ 2) / s ^ 2)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun s : ℝ => ((2 * L / Ah) ^ 2 * Ah + (2 * C) ^ 2) / s ^ 2)
            atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop ((tendsto_id.atTop_mul_atTop₀ tendsto_id).congr
            (fun s => by change s * s = s ^ 2; ring))
        have := (hlogβ_sq_ratio.const_mul (2 * C ^ 2)).mul hsq
        simpa using this
      simpa [bound] using ((ht1.add ht2).add ht3).add ht4
    have hev_logβ : ∀ᶠ s : ℝ in atTop, |Real.log (β s) / Real.log s| ≤ 2 := by
      have h := hlogβ_ratio.abs
      have h1 : Tendsto (fun s => |Real.log (β s) / Real.log s|) atTop (𝓝 1) := by
        simpa using h
      exact h1.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))
    refine squeeze_zero_norm' ?_ hbound_zero
    filter_upwards [hgood, eventually_gt_atTop (Real.exp 2), hev_logβ] with s hs hs2 hlogβ2
    rcases hs with ⟨_, hs0, hls, hα_pos, hβ_pos, hb_eq, hEnt_err, hMom_err, hJ_r, hM_r, hJg⟩
    have hs1 : 1 < s := by
      have : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
      linarith
    have hls2 : 2 < Real.log s := by
      have := Real.log_lt_log (Real.exp_pos 2) hs2
      rw [Real.log_exp] at this; exact this
    rw [Real.norm_eq_abs]
    have hF_eq : F s (trial s) =
        ((J B + 2 * α s * L + 2 * β s * C + (α s) ^ 2 * J h + 2 * α s * β s * D +
          (β s) ^ 2 * J H₀) / area (g s) +
          (2 / 3) * (Ent (g s) / area (g s) - Real.log (area (g s)) / 2)) -
          s * (M (g s) / area (g s) - (Ent (g s) / area (g s)) ^ 2) / 2 := by
      unfold F
      rw [hJ_r, hM_r, hJg]
    rw [hF_eq]
    exact trial_pointwise_bound (J B) (J h) (J H₀) Ah L C D M3 s (Real.log s) (Real.log (β s))
      (α s) (β s) (area (g s)) (Ent (g s)) (M (g s)) hh_area hL hC_pos hM3_nn hs1 hls2 hlogβ2
      rfl rfl hb_eq hEnt_err hMom_err

end Tf093
