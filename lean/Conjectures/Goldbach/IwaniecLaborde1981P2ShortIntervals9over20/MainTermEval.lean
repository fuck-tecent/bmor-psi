import Mathlib
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.Defs
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserProfiles
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.ProfileDecomp
import Conjectures.Goldbach.IwaniecLaborde1981P2ShortIntervals9over20.MertensSum

open Finset BigOperators MeasureTheory

namespace IwaniecLaborde

noncomputable section

/-! ### 4. Certified numerical positivity (`W₁ - W₂ ≥ 1/400`) and `ε`-perturbed margin -/

private def logPolyLo (u : ℝ) : ℝ :=
  (1023 / 1024 : ℝ) * u
  + (-1013 / 2048 : ℝ) * u ^ 2
  + (121 / 384 : ℝ) * u ^ 3
  + (-53 / 256 : ℝ) * u ^ 4
  + (319 / 2560 : ℝ) * u ^ 5
  + (-193 / 3072 : ℝ) * u ^ 6
  + (11 / 448 : ℝ) * u ^ 7
  + (-7 / 1024 : ℝ) * u ^ 8
  + (11 / 9216 : ℝ) * u ^ 9
  + (-1 / 10240 : ℝ) * u ^ 10

private def logPolyUp (u : ℝ) : ℝ :=
  logPolyLo u + (2 / 11 : ℝ) * (((u - 1) / 2) ^ 11 + (1 / 2 : ℝ) ^ 11)

private lemma hasDerivAt_logPolyLo (u : ℝ) :
    HasDerivAt logPolyLo
      ((1023 / 1024 : ℝ)
        + (-1013 / 1024 : ℝ) * u
        + (121 / 128 : ℝ) * u ^ 2
        + (-53 / 64 : ℝ) * u ^ 3
        + (319 / 512 : ℝ) * u ^ 4
        + (-193 / 512 : ℝ) * u ^ 5
        + (11 / 64 : ℝ) * u ^ 6
        + (-7 / 128 : ℝ) * u ^ 7
        + (11 / 1024 : ℝ) * u ^ 8
        + (-1 / 1024 : ℝ) * u ^ 9) u := by
  unfold logPolyLo
  have h1 := (hasDerivAt_id' u).const_mul (1023 / 1024 : ℝ)
  have h2 := (hasDerivAt_pow 2 u).const_mul (-1013 / 2048 : ℝ)
  have h3 := (hasDerivAt_pow 3 u).const_mul (121 / 384 : ℝ)
  have h4 := (hasDerivAt_pow 4 u).const_mul (-53 / 256 : ℝ)
  have h5 := (hasDerivAt_pow 5 u).const_mul (319 / 2560 : ℝ)
  have h6 := (hasDerivAt_pow 6 u).const_mul (-193 / 3072 : ℝ)
  have h7 := (hasDerivAt_pow 7 u).const_mul (11 / 448 : ℝ)
  have h8 := (hasDerivAt_pow 8 u).const_mul (-7 / 1024 : ℝ)
  have h9 := (hasDerivAt_pow 9 u).const_mul (11 / 9216 : ℝ)
  have h10 := (hasDerivAt_pow 10 u).const_mul (-1 / 10240 : ℝ)
  convert ((((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10 using 1
  ring

private lemma logPolyLo_deriv_identity (u : ℝ) :
    (1 + u) * ((1023 / 1024 : ℝ)
      + (-1013 / 1024 : ℝ) * u
      + (121 / 128 : ℝ) * u ^ 2
      + (-53 / 64 : ℝ) * u ^ 3
      + (319 / 512 : ℝ) * u ^ 4
      + (-193 / 512 : ℝ) * u ^ 5
      + (11 / 64 : ℝ) * u ^ 6
      + (-7 / 128 : ℝ) * u ^ 7
      + (11 / 1024 : ℝ) * u ^ 8
      + (-1 / 1024 : ℝ) * u ^ 9) = 1 - ((u - 1) / 2) ^ 10 := by
  ring

private lemma log_one_add_sandwich {u : ℝ} (hu0 : 0 ≤ u) :
    logPolyLo u ≤ Real.log (1 + u) ∧ Real.log (1 + u) ≤ logPolyUp u := by
  have hderiv_log : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 + t)⁻¹ t := by
    intro t ht
    simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log (by linarith)
  have hlo : logPolyLo u ≤ Real.log (1 + u) := by
    let F : ℝ → ℝ := fun x => Real.log (1 + x) - logPolyLo x
    have hF : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt F (((t - 1) / 2) ^ 10 / (1 + t)) t := by
      intro t ht
      have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
      convert (hderiv_log t ht.1).sub (hasDerivAt_logPolyLo t) using 1
      have hid := logPolyLo_deriv_identity t
      field_simp [h1t]
      linarith
    have hmono : MonotoneOn F (Set.Icc (0 : ℝ) u) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
        (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hF t (interior_subset ht)).hasDerivWithinAt) ?_
      intro t ht
      have ht' := interior_subset ht
      have h1t : (0 : ℝ) < 1 + t := by linarith [ht'.1]
      exact div_nonneg (by positivity) h1t.le
    have h0le := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    have hF0 : F 0 = 0 := by dsimp [F, logPolyLo]; norm_num
    dsimp [F] at h0le hF0
    linarith
  have hup : Real.log (1 + u) ≤ logPolyUp u := by
    let G : ℝ → ℝ := fun x => logPolyUp x - Real.log (1 + x)
    have hpow : ∀ t : ℝ, HasDerivAt
        (fun x : ℝ => (2 / 11 : ℝ) * (((x - 1) / 2) ^ 11 + (1 / 2 : ℝ) ^ 11))
        (((t - 1) / 2) ^ 10) t := by
      intro t
      have hlin : HasDerivAt (fun x : ℝ => (x - 1) / 2) (1 / 2 : ℝ) t := by
        simpa using ((hasDerivAt_id' t).sub_const (1 : ℝ)).div_const (2 : ℝ)
      have hp := (hlin.pow 11).add_const ((1 / 2 : ℝ) ^ 11)
      convert hp.const_mul (2 / 11 : ℝ) using 1
      norm_num; ring
    have hG : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt G (((t - 1) / 2) ^ 10 * (t / (1 + t))) t := by
      intro t ht
      have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
      convert ((hasDerivAt_logPolyLo t).add (hpow t)).sub (hderiv_log t ht.1) using 1
      · funext x; dsimp [G, logPolyUp]
      · have hid := logPolyLo_deriv_identity t
        field_simp [h1t]
        linear_combination -hid
    have hmono : MonotoneOn G (Set.Icc (0 : ℝ) u) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
        (fun t ht => (hG t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hG t (interior_subset ht)).hasDerivWithinAt) ?_
      intro t ht
      have ht' := interior_subset ht
      have ht0 : 0 ≤ t := ht'.1
      have h1t : (0 : ℝ) < 1 + t := by linarith
      exact mul_nonneg (by positivity) (div_nonneg ht0 h1t.le)
    have h0le := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    have hG0 : G 0 = 0 := by dsimp [G, logPolyUp, logPolyLo]; norm_num
    dsimp [G] at h0le hG0
    linarith
  exact ⟨hlo, hup⟩

private def pLo (u : ℝ) : ℝ :=
  (-1 / 6250 : ℝ)
  + (24863 / 50000 : ℝ) * u
  + (-9501 / 20000 : ℝ) * u ^ 2
  + (16279 / 50000 : ℝ) * u ^ 3
  + (-15533 / 100000 : ℝ) * u ^ 4
  + (4393 / 100000 : ℝ) * u ^ 5
  + (-539 / 100000 : ℝ) * u ^ 6

private def pUp (u : ℝ) : ℝ :=
  (17 / 50000 : ℝ)
  + (24863 / 50000 : ℝ) * u
  + (-9501 / 20000 : ℝ) * u ^ 2
  + (16279 / 50000 : ℝ) * u ^ 3
  + (-15533 / 100000 : ℝ) * u ^ 4
  + (4393 / 100000 : ℝ) * u ^ 5
  + (-539 / 100000 : ℝ) * u ^ 6

private def PLo (u : ℝ) : ℝ :=
  (-1 / 6250 : ℝ) * u
  + (24863 / 100000 : ℝ) * u ^ 2
  + (-3167 / 20000 : ℝ) * u ^ 3
  + (16279 / 200000 : ℝ) * u ^ 4
  + (-15533 / 500000 : ℝ) * u ^ 5
  + (4393 / 600000 : ℝ) * u ^ 6
  + (-77 / 100000 : ℝ) * u ^ 7

private def PUp (u : ℝ) : ℝ :=
  (17 / 50000 : ℝ) * u
  + (24863 / 100000 : ℝ) * u ^ 2
  + (-3167 / 20000 : ℝ) * u ^ 3
  + (16279 / 200000 : ℝ) * u ^ 4
  + (-15533 / 500000 : ℝ) * u ^ 5
  + (4393 / 600000 : ℝ) * u ^ 6
  + (-77 / 100000 : ℝ) * u ^ 7

private lemma diffLo_nonneg_01 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ logPolyLo u - (2 + u) * pLo u := by
  have hid : logPolyLo u - (2 + u) * pLo u =
      (1 / 3125 : ℝ) * (1 - u) ^ 10
      + (25163 / 3200000 : ℝ) * u * (1 - u) ^ 9
      + (3733 / 256000 : ℝ) * u ^ 2 * (1 - u) ^ 8
      + (329 / 30000 : ℝ) * u ^ 3 * (1 - u) ^ 7
      + (191267 / 4800000 : ℝ) * u ^ 4 * (1 - u) ^ 6
      + (85843 / 800000 : ℝ) * u ^ 5 * (1 - u) ^ 5
      + (207229 / 1600000 : ℝ) * u ^ 6 * (1 - u) ^ 4
      + (231157 / 2800000 : ℝ) * u ^ 7 * (1 - u) ^ 3
      + (666143 / 22400000 : ℝ) * u ^ 8 * (1 - u) ^ 2
      + (600623 / 100800000 : ℝ) * u ^ 9 * (1 - u)
      + (109843 / 201600000 : ℝ) * u ^ 10 := by
    unfold logPolyLo pLo; ring
  rw [hid]
  have h1u : 0 ≤ 1 - u := by linarith
  positivity

private lemma diffLo_nonneg_12 {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    0 ≤ logPolyLo u - (2 + u) * pLo u := by
  have hid : logPolyLo u - (2 + u) * pLo u =
      (109843 / 201600000 : ℝ) * (2 - u) ^ 10
      + (497807 / 100800000 : ℝ) * (u - 1) * (2 - u) ^ 9
      + (460511 / 22400000 : ℝ) * (u - 1) ^ 2 * (2 - u) ^ 8
      + (489631 / 8400000 : ℝ) * (u - 1) ^ 3 * (2 - u) ^ 7
      + (125771 / 960000 : ℝ) * (u - 1) ^ 4 * (2 - u) ^ 6
      + (173059 / 800000 : ℝ) * (u - 1) ^ 5 * (2 - u) ^ 5
      + (1091011 / 4800000 : ℝ) * (u - 1) ^ 6 * (2 - u) ^ 4
      + (112867 / 840000 : ℝ) * (u - 1) ^ 7 * (2 - u) ^ 3
      + (1730107 / 44800000 : ℝ) * (u - 1) ^ 8 * (2 - u) ^ 2
      + (1094129 / 201600000 : ℝ) * (u - 1) ^ 9 * (2 - u)
      + (61463 / 50400000 : ℝ) * (u - 1) ^ 10 := by
    unfold logPolyLo pLo; ring
  rw [hid]
  have hu1' : 0 ≤ u - 1 := by linarith
  have h2u : 0 ≤ 2 - u := by linarith
  positivity

private lemma diffUp_nonneg_01 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (2 + u) * pUp u - logPolyUp u := by
  have hid : (2 + u) * pUp u - logPolyUp u =
      (17 / 25000 : ℝ) * (1 - u) ^ 11
      + (117 / 50000 : ℝ) * u * (1 - u) ^ 10
      + (209099 / 6400000 : ℝ) * u ^ 2 * (1 - u) ^ 9
      + (565643 / 3840000 : ℝ) * u ^ 3 * (1 - u) ^ 8
      + (371867 / 1200000 : ℝ) * u ^ 4 * (1 - u) ^ 7
      + (2273 / 6000 : ℝ) * u ^ 5 * (1 - u) ^ 6
      + (24813 / 80000 : ℝ) * u ^ 6 * (1 - u) ^ 5
      + (542161 / 2800000 : ℝ) * u ^ 7 * (1 - u) ^ 4
      + (549119 / 5600000 : ℝ) * u ^ 8 * (1 - u) ^ 3
      + (1860773 / 50400000 : ℝ) * u ^ 9 * (1 - u) ^ 2
      + (429409 / 50400000 : ℝ) * u ^ 10 * (1 - u)
      + (480313 / 554400000 : ℝ) * u ^ 11 := by
    unfold logPolyUp logPolyLo pUp; ring
  rw [hid]
  have h1u : 0 ≤ 1 - u := by linarith
  positivity

private lemma diffUp_nonneg_12 {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    0 ≤ (2 + u) * pUp u - logPolyUp u := by
  have hid : (2 + u) * pUp u - logPolyUp u =
      (480313 / 554400000 : ℝ) * (2 - u) ^ 11
      + (531217 / 50400000 : ℝ) * (u - 1) * (2 - u) ^ 10
      + (2878853 / 50400000 : ℝ) * (u - 1) ^ 2 * (2 - u) ^ 9
      + (2965261 / 16800000 : ℝ) * (u - 1) ^ 3 * (2 - u) ^ 8
      + (2825779 / 8400000 : ℝ) * (u - 1) ^ 4 * (2 - u) ^ 7
      + (491579 / 1200000 : ℝ) * (u - 1) ^ 5 * (2 - u) ^ 6
      + (10031 / 30000 : ℝ) * (u - 1) ^ 6 * (2 - u) ^ 5
      + (1755967 / 8400000 : ℝ) * (u - 1) ^ 7 * (2 - u) ^ 4
      + (16110209 / 134400000 : ℝ) * (u - 1) ^ 8 * (2 - u) ^ 3
      + (22608029 / 403200000 : ℝ) * (u - 1) ^ 9 * (2 - u) ^ 2
      + (349693 / 25200000 : ℝ) * (u - 1) ^ 10 * (2 - u)
      + (668539 / 1108800000 : ℝ) * (u - 1) ^ 11 := by
    unfold logPolyUp logPolyLo pUp; ring
  rw [hid]
  have hu1' : 0 ≤ u - 1 := by linarith
  have h2u : 0 ≤ 2 - u := by linarith
  positivity

private lemma profileDensity_sandwich {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    pLo u ≤ Dyadic2k.RI.profileDensity u ∧ Dyadic2k.RI.profileDensity u ≤ pUp u := by
  have h2u : (0 : ℝ) < 2 + u := by linarith
  obtain ⟨hlog_lo, hlog_up⟩ := log_one_add_sandwich hu0
  have hlo_diff : 0 ≤ logPolyLo u - (2 + u) * pLo u := by
    rcases le_or_gt u 1 with h1 | h1
    · exact diffLo_nonneg_01 hu0 h1
    · exact diffLo_nonneg_12 h1.le hu2
  have hup_diff : 0 ≤ (2 + u) * pUp u - logPolyUp u := by
    rcases le_or_gt u 1 with h1 | h1
    · exact diffUp_nonneg_01 hu0 h1
    · exact diffUp_nonneg_12 h1.le hu2
  unfold Dyadic2k.RI.profileDensity
  constructor
  · rw [le_div_iff₀ h2u]; linarith
  · rw [div_le_iff₀ h2u]; linarith

private lemma hasDerivAt_PLo (u : ℝ) : HasDerivAt PLo (pLo u) u := by
  unfold PLo pLo
  have h1 := (hasDerivAt_id' u).const_mul (-1 / 6250 : ℝ)
  have h2 := (hasDerivAt_pow 2 u).const_mul (24863 / 100000 : ℝ)
  have h3 := (hasDerivAt_pow 3 u).const_mul (-3167 / 20000 : ℝ)
  have h4 := (hasDerivAt_pow 4 u).const_mul (16279 / 200000 : ℝ)
  have h5 := (hasDerivAt_pow 5 u).const_mul (-15533 / 500000 : ℝ)
  have h6 := (hasDerivAt_pow 6 u).const_mul (4393 / 600000 : ℝ)
  have h7 := (hasDerivAt_pow 7 u).const_mul (-77 / 100000 : ℝ)
  convert (((((h1.add h2).add h3).add h4).add h5).add h6).add h7 using 1
  ring

private lemma hasDerivAt_PUp (u : ℝ) : HasDerivAt PUp (pUp u) u := by
  unfold PUp pUp
  have h1 := (hasDerivAt_id' u).const_mul (17 / 50000 : ℝ)
  have h2 := (hasDerivAt_pow 2 u).const_mul (24863 / 100000 : ℝ)
  have h3 := (hasDerivAt_pow 3 u).const_mul (-3167 / 20000 : ℝ)
  have h4 := (hasDerivAt_pow 4 u).const_mul (16279 / 200000 : ℝ)
  have h5 := (hasDerivAt_pow 5 u).const_mul (-15533 / 500000 : ℝ)
  have h6 := (hasDerivAt_pow 6 u).const_mul (4393 / 600000 : ℝ)
  have h7 := (hasDerivAt_pow 7 u).const_mul (-77 / 100000 : ℝ)
  convert (((((h1.add h2).add h3).add h4).add h5).add h6).add h7 using 1
  ring

private lemma profilePrimitive_sandwich {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    PLo t ≤ Dyadic2k.RI.profilePrimitive t ∧ Dyadic2k.RI.profilePrimitive t ≤ PUp t := by
  have hpd_int : IntervalIntegrable Dyadic2k.RI.profileDensity volume 0 t := by
    refine ContinuousOn.intervalIntegrable_of_Icc ht0 ?_
    unfold Dyadic2k.RI.profileDensity
    have hc1 : ContinuousOn (fun v : ℝ => (1 : ℝ) + v) (Set.Icc 0 t) :=
      (continuous_const.add continuous_id).continuousOn
    have hc2 : ContinuousOn (fun v : ℝ => (2 : ℝ) + v) (Set.Icc 0 t) :=
      (continuous_const.add continuous_id).continuousOn
    exact (hc1.log fun v hv => show (1 : ℝ) + v ≠ 0 by linarith [hv.1]).div
      hc2 fun v hv => show (2 : ℝ) + v ≠ 0 by linarith [hv.1]
  have hpLo_int : IntervalIntegrable pLo volume 0 t :=
    (Continuous.intervalIntegrable (by unfold pLo; fun_prop) 0 t)
  have hpUp_int : IntervalIntegrable pUp volume 0 t :=
    (Continuous.intervalIntegrable (by unfold pUp; fun_prop) 0 t)
  have hPLo_eq : (∫ u in (0 : ℝ)..t, pLo u) = PLo t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_PLo u) hpLo_int]
    have h0 : PLo 0 = 0 := by unfold PLo; norm_num
    linarith
  have hPUp_eq : (∫ u in (0 : ℝ)..t, pUp u) = PUp t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_PUp u) hpUp_int]
    have h0 : PUp 0 = 0 := by unfold PUp; norm_num
    linarith
  unfold Dyadic2k.RI.profilePrimitive
  constructor
  · rw [← hPLo_eq]
    exact intervalIntegral.integral_mono_on ht0 hpLo_int hpd_int fun u hu =>
      (profileDensity_sandwich hu.1 (hu.2.trans ht2)).1
  · rw [← hPUp_eq]
    exact intervalIntegral.integral_mono_on ht0 hpd_int hpUp_int fun u hu =>
      (profileDensity_sandwich hu.1 (hu.2.trans ht2)).2

private lemma log_one_add_le_cubic {w : ℝ} (hw : 0 ≤ w) :
    Real.log (1 + w) ≤ w - (11 / 25 : ℝ) * w ^ 2 + (3 / 20 : ℝ) * w ^ 3 := by
  let F : ℝ → ℝ := fun x => x - (11 / 25 : ℝ) * x ^ 2 + (3 / 20 : ℝ) * x ^ 3 - Real.log (1 + x)
  have hF : ∀ t ∈ Set.Icc (0 : ℝ) w,
      HasDerivAt F (t * ((12 - 43 * t + 45 * t ^ 2) / (100 * (1 + t)))) t := by
    intro t ht
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have h1 := hasDerivAt_id' t
    have h2 := (hasDerivAt_pow 2 t).const_mul (11 / 25 : ℝ)
    have h3 := (hasDerivAt_pow 3 t).const_mul (3 / 20 : ℝ)
    have h4 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 + t)⁻¹ t := by
      simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log h1t
    convert ((h1.sub h2).add h3).sub h4 using 1
    field_simp [h1t]
    ring
  have hmono : MonotoneOn F (Set.Icc (0 : ℝ) w) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w)
      (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hF t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    have hquad : 0 ≤ 12 - 43 * t + 45 * t ^ 2 := by nlinarith [sq_nonneg (90 * t - 43)]
    have h1t : (0 : ℝ) < 100 * (1 + t) := by linarith [ht'.1]
    exact mul_nonneg ht'.1 (div_nonneg hquad h1t.le)
  have h0le := hmono ⟨le_rfl, hw⟩ ⟨hw, le_rfl⟩ hw
  have hF0 : F 0 = 0 := by dsimp [F]; norm_num
  dsimp [F] at h0le hF0
  linarith

private lemma integral_PUp_div_add3 :
    (∫ u in (0 : ℝ)..2, PUp u / (u + 3)) =
      (-79101671 / 5625000 : ℝ) + (13837809 / 500000 : ℝ) * (Real.log 5 - Real.log 3) := by
  let Q : ℝ → ℝ := fun u =>
    (-4612603 / 500000 : ℝ) * u
    + (1537591 / 1000000 : ℝ) * u ^ 2
    + (-117773 / 375000 : ℝ) * u ^ 3
    + (130639 / 2000000 : ℝ) * u ^ 4
    + (-59961 / 5000000 : ℝ) * u ^ 5
    + (5779 / 3600000 : ℝ) * u ^ 6
    + (-11 / 100000 : ℝ) * u ^ 7
    + (13837809 / 500000 : ℝ) * Real.log (u + 3)
  have hint : IntervalIntegrable (fun u : ℝ => PUp u / (u + 3)) volume 0 2 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    have hc1 : ContinuousOn PUp (Set.Icc 0 2) := (by unfold PUp; fun_prop : Continuous PUp).continuousOn
    have hc2 : ContinuousOn (fun u : ℝ => u + 3) (Set.Icc 0 2) := (continuous_id.add continuous_const).continuousOn
    exact hc1.div hc2 fun u hu => show u + 3 ≠ 0 by linarith [hu.1]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt Q (PUp u / (u + 3)) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hu
    have hu3 : u + 3 ≠ 0 := by linarith [hu.1]
    have h1 := (hasDerivAt_id' u).const_mul (-4612603 / 500000 : ℝ)
    have h2 := (hasDerivAt_pow 2 u).const_mul (1537591 / 1000000 : ℝ)
    have h3 := (hasDerivAt_pow 3 u).const_mul (-117773 / 375000 : ℝ)
    have h4 := (hasDerivAt_pow 4 u).const_mul (130639 / 2000000 : ℝ)
    have h5 := (hasDerivAt_pow 5 u).const_mul (-59961 / 5000000 : ℝ)
    have h6 := (hasDerivAt_pow 6 u).const_mul (5779 / 3600000 : ℝ)
    have h7 := (hasDerivAt_pow 7 u).const_mul (-11 / 100000 : ℝ)
    have h8 := (((hasDerivAt_id' u).add_const (3 : ℝ)).log hu3).const_mul (13837809 / 500000 : ℝ)
    convert ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8 using 1
    unfold PUp
    field_simp [hu3]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [Q]
  norm_num
  ring

private lemma integral_PLo_div_add3 :
    (∫ u in (0 : ℝ)..2, PLo u / (u + 3)) =
      (-9888412 / 703125 : ℝ) + (13838559 / 500000 : ℝ) * (Real.log 5 - Real.log 3) := by
  have hint1 : IntervalIntegrable (fun u : ℝ => PUp u / (u + 3)) volume 0 2 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    have hc1 : ContinuousOn PUp (Set.Icc 0 2) := (by unfold PUp; fun_prop : Continuous PUp).continuousOn
    have hc2 : ContinuousOn (fun u : ℝ => u + 3) (Set.Icc 0 2) := (continuous_id.add continuous_const).continuousOn
    exact hc1.div hc2 fun u hu => show u + 3 ≠ 0 by linarith [hu.1]
  have hint2 : IntervalIntegrable (fun u : ℝ => (1 / 2000 : ℝ) * (u / (u + 3))) volume 0 2 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    have hc2 : ContinuousOn (fun u : ℝ => u + 3) (Set.Icc 0 2) := (continuous_id.add continuous_const).continuousOn
    exact continuousOn_const.mul (continuousOn_id.div hc2 fun u hu => show u + 3 ≠ 0 by linarith [hu.1])
  have hcongr : (∫ u in (0 : ℝ)..2, PLo u / (u + 3)) =
      (∫ u in (0 : ℝ)..2, PUp u / (u + 3)) -
      ∫ u in (0 : ℝ)..2, (1 / 2000 : ℝ) * (u / (u + 3)) := by
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun u _ => ?_
    unfold PLo PUp; ring
  have hlin : (∫ u in (0 : ℝ)..2, (1 / 2000 : ℝ) * (u / (u + 3))) =
      (1 / 1000 : ℝ) - (3 / 2000 : ℝ) * (Real.log 5 - Real.log 3) := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 2,
        HasDerivAt (fun x : ℝ => (1 / 2000 : ℝ) * (x - 3 * Real.log (x + 3)))
          ((1 / 2000 : ℝ) * (u / (u + 3))) u := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hu
      have hu3 : u + 3 ≠ 0 := by linarith [hu.1]
      have hlog := (((hasDerivAt_id' u).add_const (3 : ℝ)).log hu3).const_mul (3 : ℝ)
      convert ((hasDerivAt_id' u).sub hlog).const_mul (1 / 2000 : ℝ) using 1
      field_simp [hu3]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
    norm_num; ring
  rw [hcongr, integral_PUp_div_add3, hlin]
  ring

private lemma integral_PUp_div_sub3 :
    (∫ u in (0 : ℝ)..2, PUp u / (3 - u)) =
      (-1409627 / 2812500 : ℝ) + (330351 / 500000 : ℝ) * Real.log 3 := by
  let Q : ℝ → ℝ := fun u =>
    (-110117 / 500000 : ℝ) * u
    + (-36649 / 1000000 : ℝ) * u ^ 2
    + (14611 / 750000 : ℝ) * u ^ 3
    + (-16651 / 2000000 : ℝ) * u ^ 4
    + (16031 / 5000000 : ℝ) * u ^ 5
    + (-3007 / 3600000 : ℝ) * u ^ 6
    + (11 / 100000 : ℝ) * u ^ 7
    + (-330351 / 500000 : ℝ) * Real.log (3 - u)
  have hint : IntervalIntegrable (fun u : ℝ => PUp u / (3 - u)) volume 0 2 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    have hc1 : ContinuousOn PUp (Set.Icc 0 2) := (by unfold PUp; fun_prop : Continuous PUp).continuousOn
    have hc2 : ContinuousOn (fun u : ℝ => (3 : ℝ) - u) (Set.Icc 0 2) := (continuous_const.sub continuous_id).continuousOn
    exact hc1.div hc2 fun u hu => show (3 : ℝ) - u ≠ 0 by linarith [hu.2]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt Q (PUp u / (3 - u)) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hu
    have h3u : 3 - u ≠ 0 := by linarith [hu.2]
    have h1 := (hasDerivAt_id' u).const_mul (-110117 / 500000 : ℝ)
    have h2 := (hasDerivAt_pow 2 u).const_mul (-36649 / 1000000 : ℝ)
    have h3 := (hasDerivAt_pow 3 u).const_mul (14611 / 750000 : ℝ)
    have h4 := (hasDerivAt_pow 4 u).const_mul (-16651 / 2000000 : ℝ)
    have h5 := (hasDerivAt_pow 5 u).const_mul (16031 / 5000000 : ℝ)
    have h6 := (hasDerivAt_pow 6 u).const_mul (-3007 / 3600000 : ℝ)
    have h7 := (hasDerivAt_pow 7 u).const_mul (11 / 100000 : ℝ)
    have h8 := (((hasDerivAt_id' u).const_sub (3 : ℝ)).log h3u).const_mul (-330351 / 500000 : ℝ)
    convert ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8 using 1
    unfold PUp
    field_simp [h3u]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [Q]
  norm_num

private lemma integral_PUp_div_add4 :
    (∫ u in (0 : ℝ)..2, PUp u / (u + 4)) =
      (-41515121 / 937500 : ℝ) + (20505947 / 187500 : ℝ) * (Real.log 3 - Real.log 2) := by
  let Q : ℝ → ℝ := fun u =>
    (-20505947 / 750000 : ℝ) * u
    + (10253101 / 3000000 : ℝ) * u ^ 2
    + (-2470039 / 4500000 : ℝ) * u ^ 3
    + (1116257 / 12000000 : ℝ) * u ^ 4
    + (-109009 / 7500000 : ℝ) * u ^ 5
    + (6241 / 3600000 : ℝ) * u ^ 6
    + (-11 / 100000 : ℝ) * u ^ 7
    + (20505947 / 187500 : ℝ) * Real.log (u + 4)
  have hint : IntervalIntegrable (fun u : ℝ => PUp u / (u + 4)) volume 0 2 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    have hc1 : ContinuousOn PUp (Set.Icc 0 2) := (by unfold PUp; fun_prop : Continuous PUp).continuousOn
    have hc2 : ContinuousOn (fun u : ℝ => u + 4) (Set.Icc 0 2) := (continuous_id.add continuous_const).continuousOn
    exact hc1.div hc2 fun u hu => show u + 4 ≠ 0 by linarith [hu.1]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt Q (PUp u / (u + 4)) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hu
    have hu4 : u + 4 ≠ 0 := by linarith [hu.1]
    have h1 := (hasDerivAt_id' u).const_mul (-20505947 / 750000 : ℝ)
    have h2 := (hasDerivAt_pow 2 u).const_mul (10253101 / 3000000 : ℝ)
    have h3 := (hasDerivAt_pow 3 u).const_mul (-2470039 / 4500000 : ℝ)
    have h4 := (hasDerivAt_pow 4 u).const_mul (1116257 / 12000000 : ℝ)
    have h5 := (hasDerivAt_pow 5 u).const_mul (-109009 / 7500000 : ℝ)
    have h6 := (hasDerivAt_pow 6 u).const_mul (6241 / 3600000 : ℝ)
    have h7 := (hasDerivAt_pow 7 u).const_mul (-11 / 100000 : ℝ)
    have h8 := (((hasDerivAt_id' u).add_const (4 : ℝ)).log hu4).const_mul (20505947 / 187500 : ℝ)
    convert ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).add h8 using 1
    unfold PUp
    field_simp [hu4]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [Q]
  have hlog64 : Real.log 6 - Real.log 4 = Real.log 3 - Real.log 2 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, show (4 : ℝ) = 2 * 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    ring
  norm_num
  linarith [hlog64]

private lemma integral_I2_poly_part :
    (∫ u in (0 : ℝ)..2, PUp u * (-(1 / 3 : ℝ) - (11 / 450 : ℝ) * (2 - u) ^ 2 +
        (1 / 720 : ℝ) * (2 - u) ^ 3 * (3 + u))) = (-5273470091 / 46777500000 : ℝ) := by
  let G : ℝ → ℝ := fun u =>
    (-3043 / 45000000 : ℝ) * u ^ 2
    + (-185399 / 5625000 : ℝ) * u ^ 3
    + (109159 / 5625000 : ℝ) * u ^ 4
    + (-685597 / 75000000 : ℝ) * u ^ 5
    + (37327151 / 10800000000 : ℝ) * u ^ 6
    + (-38114893 / 37800000000 : ℝ) * u ^ 7
    + (19408009 / 86400000000 : ℝ) * u ^ 8
    + (-876517 / 19440000000 : ℝ) * u ^ 9
    + (61963 / 7200000000 : ℝ) * u ^ 10
    + (-5779 / 4752000000 : ℝ) * u ^ 11
    + (77 / 864000000 : ℝ) * u ^ 12
  have hint : IntervalIntegrable
      (fun u : ℝ => PUp u * (-(1 / 3 : ℝ) - (11 / 450 : ℝ) * (2 - u) ^ 2 +
        (1 / 720 : ℝ) * (2 - u) ^ 3 * (3 + u))) volume 0 2 :=
    Continuous.intervalIntegrable (by unfold PUp; fun_prop) 0 2
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt G
      (PUp u * (-(1 / 3 : ℝ) - (11 / 450 : ℝ) * (2 - u) ^ 2 +
        (1 / 720 : ℝ) * (2 - u) ^ 3 * (3 + u))) u := by
    intro u _
    have h2 := (hasDerivAt_pow 2 u).const_mul (-3043 / 45000000 : ℝ)
    have h3 := (hasDerivAt_pow 3 u).const_mul (-185399 / 5625000 : ℝ)
    have h4 := (hasDerivAt_pow 4 u).const_mul (109159 / 5625000 : ℝ)
    have h5 := (hasDerivAt_pow 5 u).const_mul (-685597 / 75000000 : ℝ)
    have h6 := (hasDerivAt_pow 6 u).const_mul (37327151 / 10800000000 : ℝ)
    have h7 := (hasDerivAt_pow 7 u).const_mul (-38114893 / 37800000000 : ℝ)
    have h8 := (hasDerivAt_pow 8 u).const_mul (19408009 / 86400000000 : ℝ)
    have h9 := (hasDerivAt_pow 9 u).const_mul (-876517 / 19440000000 : ℝ)
    have h10 := (hasDerivAt_pow 10 u).const_mul (61963 / 7200000000 : ℝ)
    have h11 := (hasDerivAt_pow 11 u).const_mul (-5779 / 4752000000 : ℝ)
    have h12 := (hasDerivAt_pow 12 u).const_mul (77 / 864000000 : ℝ)
    convert (((((((((h2.add h3).add h4).add h5).add h6).add h7).add h8).add h9).add h10).add h11).add h12 using 1
    unfold PUp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [G]
  norm_num

/-! #### Certified rational bounds on the logarithms -/

private lemma log_bounds_of_series {r lo hi : ℝ} (hr : 1 ≤ r) (n : ℕ)
    (hlo : lo ≤ 2 * ∑ i ∈ Finset.range n, ((r - 1) / (r + 1)) ^ (2 * i + 1) / (2 * i + 1))
    (hhi : 2 * ((∑ i ∈ Finset.range n, ((r - 1) / (r + 1)) ^ (2 * i + 1) / (2 * i + 1)) +
      ((r - 1) / (r + 1)) ^ (2 * n + 1) / (1 - ((r - 1) / (r + 1)) ^ 2)) ≤ hi) :
    lo ≤ Real.log r ∧ Real.log r ≤ hi := by
  set x : ℝ := (r - 1) / (r + 1)
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hx1 : x < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hreq : (1 + x) / (1 - x) = r := by
    dsimp [x]
    have hr1 : r + 1 ≠ 0 := by linarith
    field_simp [hr1]; ring
  have h1 := Real.sum_range_le_log_div hx0 hx1 n
  have h2 := Real.log_div_le_sum_range_add hx0 hx1 n
  rw [hreq] at h1 h2
  constructor <;> linarith

private lemma log_2_bounds :
    (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (6931471808 / 10000000000 : ℝ) :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

private lemma log_3_div_2_bounds :
    (405465107 / 1000000000 : ℝ) ≤ Real.log (3 / 2) ∧ Real.log (3 / 2) ≤ (40546511 / 100000000 : ℝ) :=
  log_bounds_of_series (by norm_num) 6
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private lemma log_5_div_4_bounds :
    (223143551 / 1000000000 : ℝ) ≤ Real.log (5 / 4) ∧ Real.log (5 / 4) ≤ (1743309 / 7812500 : ℝ) :=
  log_bounds_of_series (by norm_num) 5
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private lemma log_3_bounds :
    (10986122873 / 10000000000 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (10986122908 / 10000000000 : ℝ) := by
  obtain ⟨h2l, h2u⟩ := log_2_bounds
  obtain ⟨h32l, h32u⟩ := log_3_div_2_bounds
  rw [Real.log_div (by norm_num) (by norm_num)] at h32l h32u
  constructor <;> linarith

private lemma log_5_bounds :
    (16094379116 / 10000000000 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ (16094379136 / 10000000000 : ℝ) := by
  obtain ⟨h2l, h2u⟩ := log_2_bounds
  obtain ⟨h54l, h54u⟩ := log_5_div_4_bounds
  rw [Real.log_div (by norm_num) (by norm_num),
    show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h54l h54u
  constructor <;> linarith

private lemma log_2000_div_1957_bounds :
    (2173449 / 100000000 : ℝ) ≤ Real.log (2000 / 1957) ∧
      Real.log (2000 / 1957) ≤ (43469 / 2000000 : ℝ) :=
  log_bounds_of_series (by norm_num) 2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private lemma log_2043_div_2000_bounds :
    (2127213 / 100000000 : ℝ) ≤ Real.log (2043 / 2000) ∧
      Real.log (2043 / 2000) ≤ (1063607 / 50000000 : ℝ) :=
  log_bounds_of_series (by norm_num) 2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private lemma log_5000_div_4871_bounds :
    (522773 / 20000000 : ℝ) ≤ Real.log (5000 / 4871) ∧
      Real.log (5000 / 4871) ≤ (1306933 / 50000000 : ℝ) :=
  log_bounds_of_series (by norm_num) 2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private lemma log_1129_div_1000_bounds :
    (3033307 / 25000000 : ℝ) ≤ Real.log (1129 / 1000) ∧
      Real.log (1129 / 1000) ≤ (1213323 / 10000000 : ℝ) :=
  log_bounds_of_series (by norm_num) 3
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private lemma log_94500_div_92549_bounds :
    (6519 / 312500 : ℝ) ≤ Real.log (94500 / 92549) ∧
      Real.log (94500 / 92549) ≤ (26079 / 1250000 : ℝ) :=
  log_bounds_of_series (by norm_num) 1
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private lemma log_21451_div_19500_bounds :
    (953567 / 10000000 : ℝ) ≤ Real.log (21451 / 19500) ∧
      Real.log (21451 / 19500) ≤ (238393 / 2500000 : ℝ) :=
  log_bounds_of_series (by norm_num) 2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private lemma log_pert_a_bounds :
    (2089 / 100000 : ℝ) ≤ Real.log (472479000 / 462710903) ∧
      Real.log (472479000 / 462710903) ≤ (52231 / 2500000 : ℝ) :=
  log_bounds_of_series (by norm_num) 1
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

private lemma log_pert_b_bounds :
    (119373 / 1250000 : ℝ) ≤ Real.log (107247097 / 97479000) ∧
      Real.log (107247097 / 97479000) ≤ (95499 / 1000000 : ℝ) :=
  log_bounds_of_series (by norm_num) 2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

/-! #### Certified termwise bounds on `fnorm 6`, `idealJ1`, `idealI2`, `idealI3`, `idealI4` -/

lemma fnorm_six_lower : (56136653 / 100000000 : ℝ) ≤ fnorm 6 := by
  rw [fnorm_six_eq]
  have hint1 : IntervalIntegrable (fun u : ℝ => PLo u / (3 + u)) volume 0 2 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    have hc1 : ContinuousOn PLo (Set.Icc 0 2) := (by unfold PLo; fun_prop : Continuous PLo).continuousOn
    have hc2 : ContinuousOn (fun u : ℝ => (3 : ℝ) + u) (Set.Icc 0 2) := (continuous_const.add continuous_id).continuousOn
    exact hc1.div hc2 fun u hu => show (3 : ℝ) + u ≠ 0 by linarith [hu.1]
  have hint2 : IntervalIntegrable (fun u : ℝ => Dyadic2k.RI.profilePrimitive u / (3 + u)) volume 0 2 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    have hc1 : ContinuousOn Dyadic2k.RI.profilePrimitive (Set.Icc 0 2) :=
      continuous_profilePrimitive_nonneg.mono fun u hu => hu.1
    have hc2 : ContinuousOn (fun u : ℝ => (3 : ℝ) + u) (Set.Icc 0 2) := (continuous_const.add continuous_id).continuousOn
    exact hc1.div hc2 fun u hu => show (3 : ℝ) + u ≠ 0 by linarith [hu.1]
  have hmono : (∫ u in (0 : ℝ)..2, PLo u / (3 + u)) ≤
      ∫ u in (0 : ℝ)..2, Dyadic2k.RI.profilePrimitive u / (3 + u) :=
    intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 fun u hu =>
      div_le_div_of_nonneg_right (profilePrimitive_sandwich hu.1 hu.2).1 (by linarith [hu.1])
  have hrew : (∫ u in (0 : ℝ)..2, PLo u / (3 + u)) = ∫ u in (0 : ℝ)..2, PLo u / (u + 3) :=
    intervalIntegral.integral_congr fun u _ => by ring_nf
  rw [hrew, integral_PLo_div_add3] at hmono
  obtain ⟨h3l, h3u⟩ := log_3_bounds
  obtain ⟨h5l, h5u⟩ := log_5_bounds
  linarith

lemma idealJ1_ilB_upper : idealJ1 ilB ≤ (112365172 / 100000000 : ℝ) := by
  rw [idealJ1_eq (by norm_num [ilB]) (by norm_num [ilB])]
  have hint1 : IntervalIntegrable
      (fun u : ℝ => Dyadic2k.RI.profilePrimitive u * (1 / (3 + u) + 1 / (3 - u))) volume 0 2 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    have hc1 : ContinuousOn Dyadic2k.RI.profilePrimitive (Set.Icc 0 2) :=
      continuous_profilePrimitive_nonneg.mono fun u hu => hu.1
    have hc2 : ContinuousOn (fun u : ℝ => (3 : ℝ) + u) (Set.Icc 0 2) := (continuous_const.add continuous_id).continuousOn
    have hc3 : ContinuousOn (fun u : ℝ => (3 : ℝ) - u) (Set.Icc 0 2) := (continuous_const.sub continuous_id).continuousOn
    exact hc1.mul ((continuousOn_const.div hc2 fun u hu => show (3 : ℝ) + u ≠ 0 by linarith [hu.1]).add
      (continuousOn_const.div hc3 fun u hu => show (3 : ℝ) - u ≠ 0 by linarith [hu.2]))
  have hint2 : IntervalIntegrable
      (fun u : ℝ => PUp u / (u + 3)) volume 0 2 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    exact (by unfold PUp; fun_prop : Continuous PUp).continuousOn.div
      (continuous_id.add continuous_const).continuousOn fun u hu => show u + 3 ≠ 0 by linarith [hu.1]
  have hint3 : IntervalIntegrable
      (fun u : ℝ => PUp u / (3 - u)) volume 0 2 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    exact (by unfold PUp; fun_prop : Continuous PUp).continuousOn.div
      (continuous_const.sub continuous_id).continuousOn fun u hu => show (3 : ℝ) - u ≠ 0 by linarith [hu.2]
  have hmono : (∫ u in (0 : ℝ)..2, Dyadic2k.RI.profilePrimitive u * (1 / (3 + u) + 1 / (3 - u))) ≤
      (∫ u in (0 : ℝ)..2, PUp u / (u + 3)) + ∫ u in (0 : ℝ)..2, PUp u / (3 - u) := by
    rw [← intervalIntegral.integral_add hint2 hint3]
    refine intervalIntegral.integral_mono_on (by norm_num) hint1 (hint2.add hint3) fun u hu => ?_
    have hnn : 0 ≤ 1 / (3 + u) + 1 / (3 - u) := by
      have h1 : (0 : ℝ) < 3 + u := by linarith [hu.1]
      have h2 : (0 : ℝ) < 3 - u := by linarith [hu.2]
      positivity
    have hle := mul_le_mul_of_nonneg_right (profilePrimitive_sandwich hu.1 hu.2).2 hnn
    have heq : PUp u * (1 / (3 + u) + 1 / (3 - u)) = PUp u / (u + 3) + PUp u / (3 - u) := by ring
    linarith
  rw [integral_PUp_div_add3, integral_PUp_div_sub3] at hmono
  have hlog_main : Real.log (5 * ilB / (6 - ilB)) =
      2 * Real.log 5 - Real.log (5000 / 4871) - Real.log (1129 / 1000) := by
    have harg : 5 * ilB / (6 - ilB) = (5 * 5) / ((5000 / 4871 : ℝ) * (1129 / 1000)) := by
      unfold ilB; norm_num
    rw [harg, Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [hlog_main]
  obtain ⟨h3l, h3u⟩ := log_3_bounds
  obtain ⟨h5l, h5u⟩ := log_5_bounds
  obtain ⟨h48l, h48u⟩ := log_5000_div_4871_bounds
  obtain ⟨h11l, h11u⟩ := log_1129_div_1000_bounds
  linarith

lemma idealI2_ilB_upper : idealI2 ilB ≤ (91552529 / 100000000 : ℝ) := by
  rw [idealI2_eq (by norm_num [ilB]) (by norm_num [ilB])]
  set B1 : ℝ := (ilB + 1) / 6
  have hB1_val : B1 = 1957 / 2000 := by dsimp [B1]; unfold ilB; norm_num
  have hmain_log :
      2 * (-B1 * Real.log (B1 / 2) - (2 - B1) * Real.log (1 - B1 / 2)
        + (B1 - 1 / 6) * Real.log (B1 - 1 / 6) + (5 / 6) * Real.log (5 / 6)
        + (1 / 6) * Real.log (1 / 6) + (7 / 6 - B1) * Real.log (7 / 6 - B1)) =
      2 * B1 * Real.log (2000 / 1957)
      - 2 * (2 - B1) * Real.log (2043 / 2000)
      - 2 * (B1 - 1 / 6) * Real.log (5000 / 4871)
      + 2 * (7 / 6 - B1) * Real.log (1129 / 1000)
      + 2 * (B1 + 2 / 3) * Real.log 5
      - 4 * Real.log 3 := by
    have hl1 : Real.log (B1 / 2) = -Real.log (2000 / 1957) - Real.log 2 := by
      rw [hB1_val, show (1957 / 2000 : ℝ) / 2 = ((2000 / 1957 : ℝ) * 2)⁻¹ by norm_num,
        Real.log_inv, Real.log_mul (by norm_num) (by norm_num)]
      ring
    have hl2 : Real.log (1 - B1 / 2) = Real.log (2043 / 2000) - Real.log 2 := by
      rw [hB1_val, show (1 : ℝ) - 1957 / 2000 / 2 = (2043 / 2000 : ℝ) / 2 by norm_num,
        Real.log_div (by norm_num) (by norm_num)]
    have hl3 : Real.log (B1 - 1 / 6) = -Real.log (5000 / 4871) + Real.log 5 - Real.log 2 - Real.log 3 := by
      rw [hB1_val, show (1957 / 2000 : ℝ) - 1 / 6 = (5 : ℝ) / ((5000 / 4871 : ℝ) * (2 * 3)) by norm_num,
        Real.log_div (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
      ring
    have hl4 : Real.log (5 / 6 : ℝ) = Real.log 5 - Real.log 2 - Real.log 3 := by
      rw [show (5 / 6 : ℝ) = 5 / (2 * 3) by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
      ring
    have hl5 : Real.log (1 / 6 : ℝ) = -Real.log 2 - Real.log 3 := by
      rw [show (1 / 6 : ℝ) = (2 * 3 : ℝ)⁻¹ by norm_num,
        Real.log_inv, Real.log_mul (by norm_num) (by norm_num)]
      ring
    have hl6 : Real.log (7 / 6 - B1) = Real.log (1129 / 1000) - Real.log 2 - Real.log 3 := by
      rw [hB1_val, show (7 / 6 : ℝ) - 1957 / 2000 = (1129 / 1000 : ℝ) / (2 * 3) by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
      ring
    rw [hl1, hl2, hl3, hl4, hl5, hl6]
    ring
  have hdel_le :
      2 * (∫ u in (0 : ℝ)..2,
        Dyadic2k.RI.profilePrimitive u / (u + 3) ^ 2 * Real.log ((3 - u) * (u + 4) / 6)) ≤
      (5 / 3 : ℝ) * (∫ u in (0 : ℝ)..2, PUp u / (u + 3)) +
      (∫ u in (0 : ℝ)..2, PUp u * (-(1 / 3 : ℝ) - (11 / 450 : ℝ) * (2 - u) ^ 2 +
        (1 / 720 : ℝ) * (2 - u) ^ 3 * (3 + u))) := by
    have hint_lhs : IntervalIntegrable
        (fun u : ℝ => 2 * (Dyadic2k.RI.profilePrimitive u / (u + 3) ^ 2 *
          Real.log ((3 - u) * (u + 4) / 6))) volume 0 2 := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
      have hc1 : ContinuousOn Dyadic2k.RI.profilePrimitive (Set.Icc 0 2) :=
        continuous_profilePrimitive_nonneg.mono fun u hu => hu.1
      have hc2 : ContinuousOn (fun u : ℝ => (u + 3) ^ 2) (Set.Icc 0 2) :=
        ((continuous_id.add continuous_const).pow 2).continuousOn
      have hc3 : ContinuousOn (fun u : ℝ => (3 - u) * (u + 4) / 6) (Set.Icc 0 2) :=
        (((continuous_const.sub continuous_id).mul (continuous_id.add continuous_const)).div_const 6).continuousOn
      exact continuousOn_const.mul
        ((hc1.div hc2 fun u hu => pow_ne_zero 2 (show u + 3 ≠ 0 by linarith [hu.1])).mul
          (hc3.log fun u hu => div_ne_zero (mul_ne_zero (by linarith [hu.2]) (by linarith [hu.1])) (by norm_num)))
    have hint_r1 : IntervalIntegrable (fun u : ℝ => (5 / 3 : ℝ) * (PUp u / (u + 3))) volume 0 2 := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
      exact continuousOn_const.mul ((by unfold PUp; fun_prop : Continuous PUp).continuousOn.div
        (continuous_id.add continuous_const).continuousOn fun u hu => show u + 3 ≠ 0 by linarith [hu.1])
    have hint_r2 : IntervalIntegrable
        (fun u : ℝ => PUp u * (-(1 / 3 : ℝ) - (11 / 450 : ℝ) * (2 - u) ^ 2 +
          (1 / 720 : ℝ) * (2 - u) ^ 3 * (3 + u))) volume 0 2 :=
      Continuous.intervalIntegrable (by unfold PUp; fun_prop) 0 2
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hint_r1 hint_r2]
    refine intervalIntegral.integral_mono_on (by norm_num) hint_lhs (hint_r1.add hint_r2) fun u hu => ?_
    set w : ℝ := (2 - u) * (3 + u) / 6
    have hw0 : 0 ≤ w := div_nonneg (mul_nonneg (by linarith [hu.2]) (by linarith [hu.1])) (by norm_num)
    have h1w : (3 - u) * (u + 4) / 6 = 1 + w := by dsimp [w]; ring
    have hlog_ub : Real.log ((3 - u) * (u + 4) / 6) ≤
        w - (11 / 25 : ℝ) * w ^ 2 + (3 / 20 : ℝ) * w ^ 3 := by
      rw [h1w]; exact log_one_add_le_cubic hw0
    have hlog_nn : 0 ≤ Real.log ((3 - u) * (u + 4) / 6) := by
      rw [h1w]; exact Real.log_nonneg (by linarith)
    have hp_nn : 0 ≤ Dyadic2k.RI.profilePrimitive u := Dyadic2k.RI.profilePrimitive_nonneg hu.1
    have hp_le : Dyadic2k.RI.profilePrimitive u ≤ PUp u := (profilePrimitive_sandwich hu.1 hu.2).2
    have hu3_pos : (0 : ℝ) < u + 3 := by linarith [hu.1]
    have hstep1 : 2 * (Dyadic2k.RI.profilePrimitive u / (u + 3) ^ 2 *
        Real.log ((3 - u) * (u + 4) / 6)) ≤
        PUp u * (2 / (u + 3) ^ 2 * (w - (11 / 25 : ℝ) * w ^ 2 + (3 / 20 : ℝ) * w ^ 3)) := by
      have ha : Dyadic2k.RI.profilePrimitive u * Real.log ((3 - u) * (u + 4) / 6) ≤
          PUp u * (w - (11 / 25 : ℝ) * w ^ 2 + (3 / 20 : ℝ) * w ^ 3) :=
        mul_le_mul hp_le hlog_ub hlog_nn (hp_nn.trans hp_le)
      have hb := mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ 2 / (u + 3) ^ 2 by positivity)
      linarith [show 2 / (u + 3) ^ 2 * (Dyadic2k.RI.profilePrimitive u * Real.log ((3 - u) * (u + 4) / 6)) =
          2 * (Dyadic2k.RI.profilePrimitive u / (u + 3) ^ 2 * Real.log ((3 - u) * (u + 4) / 6)) by ring,
        show 2 / (u + 3) ^ 2 * (PUp u * (w - (11 / 25 : ℝ) * w ^ 2 + (3 / 20 : ℝ) * w ^ 3)) =
          PUp u * (2 / (u + 3) ^ 2 * (w - (11 / 25 : ℝ) * w ^ 2 + (3 / 20 : ℝ) * w ^ 3)) by ring]
    have halg : PUp u * (2 / (u + 3) ^ 2 * (w - (11 / 25 : ℝ) * w ^ 2 + (3 / 20 : ℝ) * w ^ 3)) =
        (5 / 3 : ℝ) * (PUp u / (u + 3)) +
        PUp u * (-(1 / 3 : ℝ) - (11 / 450 : ℝ) * (2 - u) ^ 2 +
          (1 / 720 : ℝ) * (2 - u) ^ 3 * (3 + u)) := by
      have hu3 : u + 3 ≠ 0 := by linarith [hu.1]
      dsimp [w]
      field_simp [hu3]
      ring
    linarith
  rw [integral_PUp_div_add3, integral_I2_poly_part] at hdel_le
  rw [hmain_log, hB1_val]
  obtain ⟨h3l, h3u⟩ := log_3_bounds
  obtain ⟨h5l, h5u⟩ := log_5_bounds
  obtain ⟨h19l, h19u⟩ := log_2000_div_1957_bounds
  obtain ⟨h20l, h20u⟩ := log_2043_div_2000_bounds
  obtain ⟨h48l, h48u⟩ := log_5000_div_4871_bounds
  obtain ⟨h11l, h11u⟩ := log_1129_div_1000_bounds
  linarith

lemma idealI3_ilB_upper : idealI3 ilB ≤ (119794694 / 100000000 : ℝ) := by
  rw [idealI3_eq (by norm_num [ilB]) (by norm_num [ilB])]
  set B1 : ℝ := (ilB + 1) / 6
  have hB1_val : B1 = 1957 / 2000 := by dsimp [B1]; unfold ilB; norm_num
  have hmain_log :
      2 * B1 * Real.log (3 * B1) + (4 - 2 * B1) * Real.log ((6 - 3 * B1) / 5) =
      4 * Real.log 3 - 2 * B1 * Real.log (2000 / 1957) +
      (4 - 2 * B1) * Real.log (2043 / 2000) - (4 - 2 * B1) * Real.log 5 := by
    have hl1 : Real.log (3 * B1) = Real.log 3 - Real.log (2000 / 1957) := by
      rw [hB1_val, show (3 : ℝ) * (1957 / 2000) = 3 / (2000 / 1957 : ℝ) by norm_num,
        Real.log_div (by norm_num) (by norm_num)]
    have hl2 : Real.log ((6 - 3 * B1) / 5) = Real.log 3 + Real.log (2043 / 2000) - Real.log 5 := by
      rw [hB1_val, show (6 - 3 * (1957 / 2000 : ℝ)) / 5 = (3 * (2043 / 2000 : ℝ)) / 5 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    rw [hl1, hl2]; ring
  have hdel_le :
      2 * (∫ u in (0 : ℝ)..2, (B1 - 2 / (u + 4)) * Dyadic2k.RI.profilePrimitive u / (u + 3)) ≤
      2 * (B1 - 2) * (∫ u in (0 : ℝ)..2, PUp u / (u + 3)) +
      4 * (∫ u in (0 : ℝ)..2, PUp u / (u + 4)) := by
    have hint_l : IntervalIntegrable
        (fun u : ℝ => 2 * ((B1 - 2 / (u + 4)) * Dyadic2k.RI.profilePrimitive u / (u + 3))) volume 0 2 := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
      have hc1 : ContinuousOn Dyadic2k.RI.profilePrimitive (Set.Icc 0 2) :=
        continuous_profilePrimitive_nonneg.mono fun u hu => hu.1
      have hc3 : ContinuousOn (fun u : ℝ => u + 3) (Set.Icc 0 2) := (continuous_id.add continuous_const).continuousOn
      have hc4 : ContinuousOn (fun u : ℝ => u + 4) (Set.Icc 0 2) := (continuous_id.add continuous_const).continuousOn
      exact continuousOn_const.mul
        (((continuousOn_const.sub (continuousOn_const.div hc4 fun u hu => show u + 4 ≠ 0 by linarith [hu.1])).mul hc1).div
          hc3 fun u hu => show u + 3 ≠ 0 by linarith [hu.1])
    have hint_r1 : IntervalIntegrable (fun u : ℝ => 2 * (B1 - 2) * (PUp u / (u + 3))) volume 0 2 := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
      exact continuousOn_const.mul ((by unfold PUp; fun_prop : Continuous PUp).continuousOn.div
        (continuous_id.add continuous_const).continuousOn fun u hu => show u + 3 ≠ 0 by linarith [hu.1])
    have hint_r2 : IntervalIntegrable (fun u : ℝ => 4 * (PUp u / (u + 4))) volume 0 2 := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
      exact continuousOn_const.mul ((by unfold PUp; fun_prop : Continuous PUp).continuousOn.div
        (continuous_id.add continuous_const).continuousOn fun u hu => show u + 4 ≠ 0 by linarith [hu.1])
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint_r1 hint_r2]
    refine intervalIntegral.integral_mono_on (by norm_num) hint_l (hint_r1.add hint_r2) fun u hu => ?_
    have hu3 : (0 : ℝ) < u + 3 := by linarith [hu.1]
    have hu4 : (0 : ℝ) < u + 4 := by linarith [hu.1]
    have hcoeff_nn : 0 ≤ B1 - 2 / (u + 4) := by
      have : 2 / (u + 4) ≤ 1 / 2 := by rw [div_le_div_iff₀ hu4 (by norm_num)]; linarith [hu.1]
      linarith [hB1_val]
    have hstep := mul_le_mul_of_nonneg_left (profilePrimitive_sandwich hu.1 hu.2).2
      (show (0 : ℝ) ≤ 2 * (B1 - 2 / (u + 4)) / (u + 3) by positivity)
    have halg1 : 2 * (B1 - 2 / (u + 4)) / (u + 3) * Dyadic2k.RI.profilePrimitive u =
        2 * ((B1 - 2 / (u + 4)) * Dyadic2k.RI.profilePrimitive u / (u + 3)) := by ring
    have halg2 : 2 * (B1 - 2 / (u + 4)) / (u + 3) * PUp u =
        2 * (B1 - 2) * (PUp u / (u + 3)) + 4 * (PUp u / (u + 4)) := by
      field_simp [hu3.ne', hu4.ne']; ring
    linarith
  rw [integral_PUp_div_add3, integral_PUp_div_add4] at hdel_le
  rw [hmain_log]
  rw [hB1_val] at hdel_le ⊢
  obtain ⟨h2l, h2u⟩ := log_2_bounds
  obtain ⟨h3l, h3u⟩ := log_3_bounds
  obtain ⟨h5l, h5u⟩ := log_5_bounds
  obtain ⟨h19l, h19u⟩ := log_2000_div_1957_bounds
  obtain ⟨h20l, h20u⟩ := log_2043_div_2000_bounds
  obtain ⟨h32l, h32u⟩ := log_3_div_2_bounds
  rw [Real.log_div (by norm_num) (by norm_num)] at h32l h32u
  linarith

lemma idealI4_exact_upper :
    idealI4 ilB ilC (ilTheta / ilDelta) ≤ (1002284 / 100000000 : ℝ) := by
  rw [idealI4_eq (by norm_num [ilB]) (by norm_num [ilB, ilTheta, ilDelta])
    (by norm_num [ilTheta, ilDelta])]
  have harg1 : 6 * (ilTheta / ilDelta) / ilB = 94500 / 92549 := by
    unfold ilB ilTheta ilDelta; norm_num
  have harg2 : 6 * (1 - ilTheta / ilDelta) / (6 - ilB) = (21451 / 19500 : ℝ)⁻¹ := by
    unfold ilB ilTheta ilDelta; norm_num
  rw [harg1, harg2, Real.log_inv]
  obtain ⟨hal, hau⟩ := log_94500_div_92549_bounds
  obtain ⟨hbl, hbu⟩ := log_21451_div_19500_bounds
  unfold ilC
  linarith

/-- Certified numerical positivity of `W₁ - W₂ ≥ 1/400 > 0` at the exact Iwaniec-Laborde (1981)
rational parameters `(θ, δ, δ₁, b, c) = (9/20, 19/35, 7/40, 4.871, 210/19 - 1 - 4.871)`. -/
theorem certified_margin_exact :
    (1 / 400 : ℝ) ≤
      idealW1 ilB ilC (ilTheta / ilDelta) -
      idealW2 ilC (ilTheta / ilDelta) (ilD1Exp / ilDelta) := by
  unfold idealW1 idealI1 idealW2
  have hf6 := fnorm_six_lower
  have hj1 := idealJ1_ilB_upper
  have hi2 := idealI2_ilB_upper
  have hi3 := idealI3_ilB_upper
  have hi4 := idealI4_exact_upper
  unfold ilB at hj1 hi2 hi3
  unfold ilTheta ilDelta ilB ilC at hi4
  unfold ilTheta ilDelta ilD1Exp ilB ilC
  have hw2 : (2 * ((210 / 19 - 1 - 4871 / 1000) / 6 - 9 / 20 / (19 / 35)) / (7 / 40 / (19 / 35))) ^ 2 <
      (46233776 / 1000000000 : ℝ) := by norm_num
  linarith

/-- Certified numerical positivity `W₁ - W₂ ≥ 1/500 > 0` at the `ε₀ = 1/50000`-perturbed
parameters `(δ', θ', δ₁', b', c')` needed to absorb sieve and exponential-sum `x^{-ε}` losses. -/
theorem certified_margin_perturbed :
    let ε₀ : ℝ := 1 / 50000
    let δ' : ℝ := ilDelta - 2 * ε₀
    let θ' : ℝ := ilTheta - ε₀
    let δ₁' : ℝ := ilD1Exp - 2 * ε₀
    let b' : ℝ := ilB
    let c' : ℝ := 6 / δ' - 1 - b'
    (1 / 500 : ℝ) ≤ idealW1 b' c' (θ' / δ') - idealW2 c' (θ' / δ') (δ₁' / δ') := by
  intro ε₀ δ' θ' δ₁' b' c'
  have hi4p : idealI4 b' c' (θ' / δ') ≤ (1006622 / 100000000 : ℝ) := by
    rw [idealI4_eq (by norm_num [b', ilB])
      (by norm_num [b', θ', δ', ε₀, ilB, ilTheta, ilDelta])
      (by norm_num [θ', δ', ε₀, ilTheta, ilDelta])]
    have harg1 : 6 * (θ' / δ') / b' = 472479000 / 462710903 := by
      dsimp [b', θ', δ', ε₀]; unfold ilB ilTheta ilDelta; norm_num
    have harg2 : 6 * (1 - θ' / δ') / (6 - b') = (107247097 / 97479000 : ℝ)⁻¹ := by
      dsimp [b', θ', δ', ε₀]; unfold ilB ilTheta ilDelta; norm_num
    rw [harg1, harg2, Real.log_inv]
    obtain ⟨hal, hau⟩ := log_pert_a_bounds
    obtain ⟨hbl, hbu⟩ := log_pert_b_bounds
    dsimp [c', b', δ', ε₀]; unfold ilDelta ilB
    linarith
  unfold idealW1 idealI1 idealW2
  have hf6 := fnorm_six_lower
  have hj1 := idealJ1_ilB_upper
  have hi2 := idealI2_ilB_upper
  have hi3 := idealI3_ilB_upper
  change (1 / 500 : ℝ) ≤
    (2 * c' - b' - 1) * fnorm 6 - (c' - b') * idealJ1 b' - idealI2 b' - idealI3 b' -
      idealI4 b' c' (θ' / δ') - (2 * (c' / 6 - θ' / δ') / (δ₁' / δ')) ^ 2
  have hb' : b' = ilB := rfl
  rw [hb']
  dsimp [c', b', θ', δ', δ₁', ε₀] at hi4p ⊢
  unfold ilB at hj1 hi2 hi3
  unfold ilTheta ilDelta ilB at hi4p
  unfold ilTheta ilDelta ilD1Exp ilB
  have hw2p :
      (2 * ((6 / (19 / 35 - 2 * (1 / 50000)) - 1 - 4871 / 1000) / 6 -
        (9 / 20 - 1 / 50000) / (19 / 35 - 2 * (1 / 50000))) /
        ((7 / 40 - 2 * (1 / 50000)) / (19 / 35 - 2 * (1 / 50000)))) ^ 2 <
      (46546168 / 1000000000 : ℝ) := by norm_num
  linarith

/-- Existence of a concrete perturbation `ε₀ ∈ (0, 1/10000]` preserving all parameter
admissibility inequalities and a certified main-term margin `W₁ - W₂ ≥ 1/500`. -/
theorem exists_perturbed_margin :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 10000 ∧
      let δ' := ilDelta - 2 * ε₀
      let θ' := ilTheta - ε₀
      let δ₁' := ilD1Exp - 2 * ε₀
      let b' := ilB
      let c' := 6 / δ' - 1 - b'
      1 ≤ b' ∧ b' ≤ c' ∧ c' ≤ 6 ∧
      b' / 6 < θ' / δ' ∧ θ' / δ' < c' / 6 ∧
      0 < 2 * c' - b' - 1 ∧
      (1 / 500 : ℝ) ≤ idealW1 b' c' (θ' / δ') - idealW2 c' (θ' / δ') (δ₁' / δ') := by
  refine ⟨1 / 50000, by norm_num, by norm_num, ?_⟩
  refine ⟨by norm_num [ilB], by norm_num [ilB, ilDelta], by norm_num [ilB, ilDelta],
    by norm_num [ilB, ilTheta, ilDelta], by norm_num [ilB, ilTheta, ilDelta],
    by norm_num [ilB, ilDelta], certified_margin_perturbed⟩

end

end IwaniecLaborde
