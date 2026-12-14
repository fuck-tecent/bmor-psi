import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Lattice
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Torus
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Totient
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Shared
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Characters
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3HeckeL1a
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3SiegelWalfisz1
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3BoxGeom
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3SectorSW

/-!
# ZS3SiegelWalfisz: box Siegel-Walfisz theorem for `ZS3 = ℤ[√3]`

Port of Section 3 of the template QGold5SiegelWalfisz (Sections 1-2 are ZS3BoxGeom);
HECKE_DESIGN 3.9 and 5, RECONCILE items 1, 2, 8, 10. Namespace `ZS3Mitsui`.

## PUBLIC DECLARATION (exact statement)

* `theorem box_siegel_walfisz_of_siegel (hSiegel : QuadraticSiegelProp) : BoxSiegelWalfiszProp`

where `QuadraticSiegelProp` is the def of ZS3SiegelWalfisz1 and `BoxSiegelWalfiszProp` is exactly
the def of ZS3Shared (threshold `10000 ≤ qnorm z`, box half-width `⌊sqrt (qnorm z) / 100⌋₊`,
density constant `Real.sqrt 3 / (Real.log (2 + Real.sqrt 3) * (qTotientNat q : ℝ))`). Unfolded:
```
∀ A B : ℝ, 0 < A → 0 < B → ∃ C : ℝ, 0 < C ∧
  ∀ (z : ZS3), IsPrimary z → 10000 ≤ qnorm z →
  ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log (qnorm z : ℝ)) ^ A →
  ∀ (u1 u2 v1 v2 : ℤ),
    z.re / 3 - (boxHalfWidth z : ℤ) ≤ u1 → u1 ≤ u2 → u2 ≤ z.re / 3 + (boxHalfWidth z : ℤ) →
    z.im / 3 - (boxHalfWidth z : ℤ) ≤ v1 → v1 ≤ v2 → v2 ≤ z.im / 3 + (boxHalfWidth z : ℤ) →
  ∀ (b : ZS3), IsCoprime b (q : ZS3) →
    |(∑ x ∈ (rectBox u1 u2 v1 v2).filter (fun x => (q : ZS3) ∣ x - b), qLambda x) -
      (Real.sqrt 3 / (Real.log (2 + Real.sqrt 3) * (qTotientNat q : ℝ))) *
        (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ))| ≤
      C * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ B
```

## DIFFERENCES FROM THE BLUEPRINT AND FROM THE TEMPLATE

* Name and hypothesis: the blueprint's `box_siegel_walfisz : BoxSiegelWalfiszProp` is stated as
  `box_siegel_walfisz_of_siegel (hSiegel : QuadraticSiegelProp)` (RECONCILE item 10). No other
  change; no blueprint statement was found false.
* The constant. Each hyperbolic cell `(n, n'] × [θ, θ')` receives from `zs3_sector_sw` the main
  term `cellArea / (2 * qTotientNat q)` (factor `1 / 2`: narrow class number). The area lemma
  `area_S_int_ext_bounds` of ZS3BoxGeom converts `(Real.log etaR / (2 * Real.sqrt 3)) * ∑ cellArea`
  into the number of lattice points. The identity replacing the template's `hdiv_cphi` is
  `X / (2 * Φ) = (Real.sqrt 3 / (Real.log etaR * Φ)) * ((Real.log etaR / (2 * Real.sqrt 3)) * X)`,
  i.e. density per lattice point `(1 / (2 * Φ)) * (2 * sqrt 3 / log etaR) = sqrt 3 / (log etaR * Φ)`.
  The literal `Real.log (2 + Real.sqrt 3)` of the interface is turned into `Real.log etaR` by
  `log_two_add_sqrt3_eq` at the start of the proof.
* `Real.sqrt 3 / Real.log etaR ≤ 4` is proved from `1 ≤ Real.log etaR` (`exp 1 < 3 < etaR`) and
  `sqrt 3 < 2`.
* Threshold: ZS3BoxGeom works at `10000 ≤ qnorm z` (RECONCILE item 8), so no separate treatment
  of a range `10000 ≤ qnorm z < 1000000` is needed; small `N` (up to the SW threshold `N0`) is
  absorbed in the constant exactly as in the template.
* Box half-width: `boxHalfWidth_le` (`sqrt N / 100`); the side bounds `sqrt N / 20` of the
  template are kept (they are weaker). All other numerals (`62500`, `100000`, `2 * 10 ^ 8`,
  `1100`, grid `N / 200`, `N / 2 + 1`) are those of the template.
* `qnorm (q : ZS3) = q ^ 2` is `qnorm_natCast` of ZS3HeckeL1a; injectivity of `(re, im)` uses
  `Zsqrtd.re`, `Zsqrtd.im`.
-/

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter Topology

namespace ZS3Mitsui

noncomputable section

/-! ### Section 3: Main Theorem `box_siegel_walfisz_of_siegel` -/

set_option maxHeartbeats 1200000 in
/-- **Box Siegel-Walfisz Theorem for `ZS3`**, conditional on the Siegel bound:
matches `BoxSiegelWalfiszProp` of ZS3Shared identically. -/
theorem box_siegel_walfisz_of_siegel (hSiegel : QuadraticSiegelProp) : BoxSiegelWalfiszProp := by
  intro A B hA hB
  let A' : ℝ := 2 * A + 1
  let B' : ℝ := 3 * B + 6
  have hA' : 0 < A' := by dsimp [A']; linarith only [hA]
  have hB' : 0 < B' := by dsimp [B']; linarith only [hB]
  obtain ⟨Csw, hCsw, hsw⟩ := zs3_sector_sw hSiegel A' B' hA' hB'
  -- Threshold N₀ above which log N ≥ 2, (log N)^(B+2) ≤ √N / 100, and (log N)^(2A) ≤ (log (N/250))^(2A+1)
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (B + 2) (by norm_num : (0 : ℝ) < 1 / 4)
  have hev2 : ∀ᶠ x : ℝ in atTop, (100 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    filter_upwards [eventually_ge_atTop ((100 : ℝ) ^ 4)] with x hx
    have h := Real.rpow_le_rpow (by positivity) hx (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (100 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h; exact h
  have hev3 : ∀ᶠ x : ℝ in atTop,
      (62500 : ℝ) ≤ x ∧ Real.exp (max 4 ((2 : ℝ) ^ (2 * A + 1))) ≤ x :=
    (eventually_ge_atTop (62500 : ℝ)).and (eventually_ge_atTop _)
  have hev := hev1.and (hev2.and hev3)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 100000 ⌈X0⌉₊
  let Csmall : ℝ := (Real.log (N0 : ℝ) + 4) * (Real.log (N0 : ℝ)) ^ B
  let Cbig : ℝ := 8 * Csw * (2 : ℝ) ^ B' + 2 * 10 ^ 8
  refine ⟨max Csmall Cbig, lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _), ?_⟩
  intro z hz hN10000 q hq hq_le u1 u2 v1 v2 hu1 hu12 hu2 hv1 hv12 hv2 b hcop
  rw [log_two_add_sqrt3_eq]
  set N : ℕ := qnorm z
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have htot_eq : qTotient (q : ZS3) = qTotientNat q := qTotient_natCast hq
  have hq_ne : (q : ZS3) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have htot_pos : (0 : ℝ) < (qTotientNat q : ℝ) := by rw [← htot_eq]; exact_mod_cast qTotient_pos hq_ne
  have htot_ge1 : (1 : ℝ) ≤ (qTotientNat q : ℝ) := by rw [← htot_eq]; exact_mod_cast qTotient_pos hq_ne
  have hrect_sub : rectBox u1 u2 v1 v2 ⊆ primeBox z := by
    intro x hx
    rcases mem_rectBox.mp hx with ⟨h1, h2, h3, h4⟩
    exact mem_primeBox.mpr ⟨hu1.trans h1, h2.trans hu2, hv1.trans h3, h4.trans hv2⟩
  have hside_u : ((u2 - u1 : ℤ) : ℝ) ≤ Real.sqrt (N : ℝ) / 20 := by
    have h1 : u2 - u1 ≤ 2 * (boxHalfWidth z : ℤ) := by omega
    have h1r : ((u2 - u1 : ℤ) : ℝ) ≤ 2 * (boxHalfWidth z : ℝ) := by exact_mod_cast h1
    have hL : (boxHalfWidth z : ℝ) ≤ Real.sqrt (N : ℝ) / 100 := boxHalfWidth_le z
    linarith only [h1r, hL, hsqN]
  have hside_v : ((v2 - v1 : ℤ) : ℝ) ≤ Real.sqrt (N : ℝ) / 20 := by
    have h1 : v2 - v1 ≤ 2 * (boxHalfWidth z : ℤ) := by omega
    have h1r : ((v2 - v1 : ℤ) : ℝ) ≤ 2 * (boxHalfWidth z : ℝ) := by exact_mod_cast h1
    have hL : (boxHalfWidth z : ℝ) ≤ Real.sqrt (N : ℝ) / 100 := boxHalfWidth_le z
    linarith only [h1r, hL, hsqN]
  have hu12r : (u1 : ℝ) ≤ (u2 : ℝ) := by exact_mod_cast hu12
  have hv12r : (v1 : ℝ) ≤ (v2 : ℝ) := by exact_mod_cast hv12
  have hcard_rect : (((rectBox u1 u2 v1 v2).card : ℕ) : ℝ) =
      (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) := by
    unfold rectBox
    rw [Finset.card_image_of_injective _ (fun p1 p2 h =>
      Prod.ext (congrArg Zsqrtd.re h) (congrArg Zsqrtd.im h)),
      Finset.card_product, Int.card_Icc, Int.card_Icc, Nat.cast_mul]
    have h1 : ((u2 + 1 - u1).toNat : ℝ) = ((u2 - u1 + 1 : ℤ) : ℝ) := by
      have : ((u2 + 1 - u1).toNat : ℤ) = u2 - u1 + 1 := by omega
      exact_mod_cast this
    have h2 : ((v2 + 1 - v1).toNat : ℝ) = ((v2 - v1 + 1 : ℤ) : ℝ) := by
      have : ((v2 + 1 - v1).toNat : ℤ) = v2 - v1 + 1 := by omega
      exact_mod_cast this
    rw [h1, h2]
  have harea_le_N : (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) ≤ (N : ℝ) := by
    have hsq100 : (100 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have h1 : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10000
      have h2 := Real.sqrt_le_sqrt h1
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h2; exact h2
    have ha : ((u2 - u1 + 1 : ℤ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
      push_cast at hside_u ⊢; linarith only [hside_u, hsq100]
    have hb : ((v2 - v1 + 1 : ℤ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
      push_cast at hside_v ⊢; linarith only [hside_v, hsq100]
    have hnn1 : 0 ≤ ((u2 - u1 + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ u2 - u1 + 1)
    have hnn2 : 0 ≤ ((v2 - v1 + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ v2 - v1 + 1)
    calc _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := mul_le_mul ha hb hnn2 hsqN.le
      _ = (N : ℝ) := Real.mul_self_sqrt hNpos.le
  -- Constant sqrt 3 / log etaR ≤ 4
  have hcphi_pos : 0 < Real.sqrt 3 / Real.log etaR := div_pos sqrt3_pos log_etaR_pos
  have hcphi_le4 : Real.sqrt 3 / Real.log etaR ≤ 4 := by
    have hlog_ge : 1 ≤ Real.log etaR := by
      have hexp : Real.exp 1 ≤ etaR := by linarith only [Real.exp_one_lt_d9, three_lt_etaR]
      have h := Real.log_le_log (Real.exp_pos 1) hexp
      rwa [Real.log_exp] at h
    rw [div_le_iff₀ log_etaR_pos]
    linarith only [hlog_ge, sqrt3_lt_two]
  -- Case 1: N ≤ N0 (absorb into Csmall)
  by_cases hsmall : N ≤ N0
  · have hsum_nn : 0 ≤ ∑ x ∈ (rectBox u1 u2 v1 v2).filter (fun x => (q : ZS3) ∣ x - b), qLambda x :=
      Finset.sum_nonneg fun x _ => qLambda_nonneg x
    have hsum_le : ∑ x ∈ (rectBox u1 u2 v1 v2).filter (fun x => (q : ZS3) ∣ x - b), qLambda x ≤
        (N : ℝ) * Real.log (N : ℝ) := by
      calc _ ≤ ∑ x ∈ rectBox u1 u2 v1 v2, qLambda x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => qLambda_nonneg _
        _ ≤ ∑ _x ∈ rectBox u1 u2 v1 v2, Real.log (N : ℝ) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxp := hrect_sub hx
            have htp := isTP_of_mem_primeBox hz hN10000 hxp
            have hqn_le := qnorm_le_of_mem_primeBox hz hN10000 hxp
            have hgn_pos : (0 : ℝ) < (qnorm x : ℝ) := by exact_mod_cast (qnorm_pos_iff x).mpr htp.ne_zero
            exact (qLambda_le_log_qnorm htp.ne_zero).trans (Real.log_le_log hgn_pos (by exact_mod_cast hqn_le))
        _ = ((rectBox u1 u2 v1 v2).card : ℝ) * Real.log (N : ℝ) := by simp
        _ ≤ (N : ℝ) * Real.log (N : ℝ) := by rw [hcard_rect]; exact mul_le_mul_of_nonneg_right harea_le_N hlogN_pos.le
    have hmain_nn : 0 ≤ (Real.sqrt 3 / (Real.log etaR * (qTotientNat q : ℝ))) *
        (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) := by
      have h1 : 0 ≤ ((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ) :=
        mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ u2 - u1 + 1))
          (by exact_mod_cast (by omega : (0 : ℤ) ≤ v2 - v1 + 1))
      have h2 := log_etaR_pos
      have h3 := sqrt3_pos
      positivity
    have hmain_le : (Real.sqrt 3 / (Real.log etaR * (qTotientNat q : ℝ))) *
        (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) ≤ 4 * (N : ℝ) := by
      have hfac : Real.sqrt 3 / (Real.log etaR * (qTotientNat q : ℝ)) ≤ 4 := by
        rw [show Real.sqrt 3 / (Real.log etaR * (qTotientNat q : ℝ)) =
          (Real.sqrt 3 / Real.log etaR) / (qTotientNat q : ℝ) by ring]
        exact (div_le_self hcphi_pos.le htot_ge1).trans hcphi_le4
      have h1 : 0 ≤ ((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ) :=
        mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ u2 - u1 + 1))
          (by exact_mod_cast (by omega : (0 : ℤ) ≤ v2 - v1 + 1))
      exact (mul_le_mul hfac harea_le_N h1 (by norm_num)).trans_eq (by ring)
    have habs : |(∑ x ∈ (rectBox u1 u2 v1 v2).filter (fun x => (q : ZS3) ∣ x - b), qLambda x) -
        (Real.sqrt 3 / (Real.log etaR * (qTotientNat q : ℝ))) *
          (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ))| ≤ (Real.log (N0 : ℝ) + 4) * (N : ℝ) := by
      have hlog_le : Real.log (N : ℝ) ≤ Real.log (N0 : ℝ) := Real.log_le_log hNpos (by exact_mod_cast hsmall)
      have h1 : (N : ℝ) * Real.log (N : ℝ) ≤ Real.log (N0 : ℝ) * (N : ℝ) := by nlinarith only [hlog_le, hNpos]
      rw [abs_le]; constructor <;> linarith only [hsum_nn, hsum_le, hmain_nn, hmain_le, h1, hNpos]
    have hlogB_le : (Real.log (N : ℝ)) ^ B ≤ (Real.log (N0 : ℝ)) ^ B :=
      Real.rpow_le_rpow hlogN_pos.le (Real.log_le_log hNpos (by exact_mod_cast hsmall)) hB.le
    calc _ ≤ (Real.log (N0 : ℝ) + 4) * (N : ℝ) := habs
      _ = ((Real.log (N0 : ℝ) + 4) * (Real.log (N : ℝ)) ^ B) * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
          field_simp [(Real.rpow_pos_of_pos hlogN_pos B).ne']
      _ ≤ Csmall * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hNpos.le) (by positivity)
          dsimp only [Csmall]
          have h1 : 0 < Real.log (N0 : ℝ) + 4 := by
            have : 0 < Real.log (N0 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N0))
            linarith only [this]
          exact mul_le_mul_of_nonneg_left hlogB_le h1.le
      _ ≤ max Csmall Cbig * (N : ℝ) / (Real.log (N : ℝ)) ^ B :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hNpos.le) (by positivity)
  -- Case 2: N > N0 (full hyperbolic tiling + zs3_sector_sw)
  · push Not at hsmall
    have hN_ge_X0 : X0 ≤ (N : ℝ) := by
      have h1 : (⌈X0⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right 100000 ⌈X0⌉₊
      have h2 : (N0 : ℝ) < (N : ℝ) := by exact_mod_cast hsmall
      linarith only [Nat.le_ceil X0, h1, h2]
    obtain ⟨hlog_N14, h100_N14, hN62500, hNexp⟩ := hX0 (N : ℝ) hN_ge_X0
    have hlog_ge_max : max 4 ((2 : ℝ) ^ (2 * A + 1)) ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hNexp; rwa [Real.log_exp] at this
    have hL4 : 4 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlog_ge_max
    have hL1 : 1 ≤ Real.log (N : ℝ) := by linarith only [hL4]
    let L : ℝ := Real.log (N : ℝ)
    let R : ℕ := ⌈L ^ (B + 2)⌉₊
    have hLB2_ge4 : 4 ≤ L ^ (B + 2) := by
      calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hL4 zero_le_one
        _ ≤ L ^ (B + 2) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hB])
    have hR_ge2 : 2 ≤ R := by
      have h1 : (2 : ℝ) ≤ (R : ℝ) := (show (2 : ℝ) ≤ L ^ (B + 2) by linarith only [hLB2_ge4]).trans (Nat.le_ceil _)
      exact_mod_cast h1
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have hR_ge : L ^ (B + 2) ≤ (R : ℝ) := Nat.le_ceil _
    have hR_le_2 : (R : ℝ) ≤ 2 * L ^ (B + 2) := by
      have hlt : (R : ℝ) < L ^ (B + 2) + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith only [hlt, hLB2_ge4]
    have hR_le_sqrt : (R : ℝ) ≤ Real.sqrt (N : ℝ) / 50 := by
      have h1 : L ^ (B + 2) ≤ Real.sqrt (N : ℝ) / 100 := by
        rw [Real.sqrt_eq_rpow, le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
        calc L ^ (B + 2) * 100 ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul hlog_N14 h100_N14 (by norm_num) (by positivity)
          _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
      linarith only [hR_le_2, h1]
    let Nlo : ℕ := N / 200
    let Nhi : ℕ := N / 2 + 1
    let nGrid : ℕ → ℕ := fun i => ⌊(Nlo : ℝ) + ((i : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ))⌋₊
    let θGrid : ℕ → ℝ := fun j => -1 + 3 * (j : ℝ) / (R : ℝ)
    let δ_box : ℝ := 1100 * Real.sqrt (N : ℝ) / (R : ℝ)
    let uC : ℕ × ℕ → ℝ := fun p => hypU (nGrid p.1 : ℝ) (θGrid p.2)
    let vC : ℕ × ℕ → ℝ := fun p => hypV (nGrid p.1 : ℝ) (θGrid p.2)
    let S_int : Finset (ℕ × ℕ) := (Finset.range R ×ˢ Finset.range R).filter fun p =>
      (u1 : ℝ) + δ_box ≤ uC p ∧ uC p ≤ (u2 : ℝ) - δ_box ∧
      (v1 : ℝ) + δ_box ≤ vC p ∧ vC p ≤ (v2 : ℝ) - δ_box
    let S_ext : Finset (ℕ × ℕ) := (Finset.range R ×ˢ Finset.range R).filter fun p =>
      (u1 : ℝ) - δ_box ≤ uC p ∧ uC p ≤ (u2 : ℝ) + δ_box ∧
      (v1 : ℝ) - δ_box ≤ vC p ∧ vC p ≤ (v2 : ℝ) + δ_box
    let cellArea : ℕ × ℕ → ℝ := fun p => ((nGrid (p.1 + 1) : ℝ) - (nGrid p.1 : ℝ)) * (θGrid (p.2 + 1) - θGrid p.2)
    let cell1 : ℕ × ℕ → Finset ZS3 := fun p =>
      qSector (nGrid (p.1 + 1) : ℝ) (θGrid p.2) (θGrid (p.2 + 1)) \
      qSector (nGrid p.1 : ℝ) (θGrid p.2) (θGrid (p.2 + 1))
    -- Area bounds from Section 2
    obtain ⟨hA_int_lo, hA_int_hi, hA_ext_lo, hA_ext_hi⟩ :=
      area_S_int_ext_bounds hz hN10000 hu1 hu12 hu2 hv1 hv12 hv2 hR_ge2 hR_le_sqrt
    -- Compare cell-sum of qLambda with rectBox sum via M = 1 inclusions
    have hNlo_ge : (N : ℝ) / 250 ≤ (Nlo : ℝ) := by
      have h2 : (N : ℝ) / 250 ≤ (N / 250 : ℕ) + 1 := by
        have h1r : (250 : ℝ) * ((N / 250 : ℕ) : ℝ) + ((N % 250 : ℕ) : ℝ) = (N : ℝ) := by
          exact_mod_cast Nat.div_add_mod N 250
        have hmr : ((N % 250 : ℕ) : ℝ) < 250 := by exact_mod_cast Nat.mod_lt N (by norm_num)
        linarith only [h1r, hmr]
      have h3r : ((N / 250 : ℕ) : ℝ) + 1 ≤ (Nlo : ℝ) := by exact_mod_cast (by dsimp [Nlo]; omega : N / 250 + 1 ≤ Nlo)
      linarith only [h2, h3r]
    have hNlo_lt : (Nlo : ℝ) < (N : ℝ) / 100 := by
      have h1 : (200 : ℝ) * (Nlo : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 200
      linarith only [h1, hNpos]
    have hNhi_gt : (N : ℝ) / 2 < (Nhi : ℝ) := by
      dsimp [Nhi]; push_cast
      have h1r : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Nat.div_add_mod N 2
      have hmr : ((N % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast Nat.mod_lt N (by norm_num)
      linarith only [h1r, hmr]
    have hNhi_le : (Nhi : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by dsimp [Nhi]; omega : Nhi ≤ N)
    have hNlo_le_Nhi : (Nlo : ℝ) ≤ (Nhi : ℝ) := by linarith only [hNlo_lt, hNhi_gt, hNpos]
    have hnGrid_bounds : ∀ i ≤ R, (N : ℝ) / 250 ≤ (nGrid i : ℝ) ∧ (nGrid i : ℝ) ≤ (N : ℝ) := fun i hi => by
      constructor
      · have h1 : Nlo ≤ nGrid i := Nat.le_floor (by
          have hnn : 0 ≤ ((i : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ)) :=
            mul_nonneg (by positivity) (by linarith only [hNlo_le_Nhi])
          linarith only [hnn])
        exact hNlo_ge.trans (by exact_mod_cast h1)
      · have h1 : nGrid i ≤ Nhi := Nat.floor_le_of_le (by
          have hle : (i : ℝ) / (R : ℝ) ≤ 1 := (div_le_one hRpos).mpr (by exact_mod_cast hi)
          nlinarith only [hle, hNlo_le_Nhi])
        exact (show (nGrid i : ℝ) ≤ (Nhi : ℝ) by exact_mod_cast h1).trans hNhi_le
    have hnGrid_mono : ∀ i ≤ R, nGrid i ≤ nGrid (i + 1) := fun i _ => by
      dsimp [nGrid]; refine Nat.floor_mono ?_
      have hle : (i : ℝ) / (R : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (R : ℝ) :=
        div_le_div_of_nonneg_right (by push_cast; linarith only) hRpos.le
      nlinarith only [hle, hNlo_le_Nhi]
    have hnGrid_step : ∀ i < R, (nGrid (i + 1) : ℝ) - (nGrid i : ℝ) ≤ 2 * (N : ℝ) / (R : ℝ) := fun i _ => by
      dsimp [nGrid]
      have hhi := Nat.floor_le (a := (Nlo : ℝ) + (((i + 1 : ℕ) : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ))) (by
        have : 0 ≤ (Nhi : ℝ) - (Nlo : ℝ) := by linarith only [hNlo_le_Nhi]
        positivity)
      have hlo := Nat.sub_one_lt_floor ((Nlo : ℝ) + ((i : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ)))
      have hdiff : ((Nlo : ℝ) + (((i + 1 : ℕ) : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ))) -
          ((Nlo : ℝ) + ((i : ℝ) / (R : ℝ)) * ((Nhi : ℝ) - (Nlo : ℝ))) = ((Nhi : ℝ) - (Nlo : ℝ)) / (R : ℝ) := by
        push_cast; ring
      have h1_le : (1 : ℝ) ≤ (N : ℝ) / (R : ℝ) := by
        rw [one_le_div hRpos]
        have hsq_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
          rw [Real.sqrt_le_left hNpos.le]; nlinarith only [hNpos, show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N)]
        linarith only [hR_le_sqrt, hsq_le, hsqN]
      have hsub_le : ((Nhi : ℝ) - (Nlo : ℝ)) / (R : ℝ) ≤ (N : ℝ) / (R : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hNhi_le, Nat.cast_nonneg (α := ℝ) Nlo]) hRpos.le
      linarith only [hhi, hlo, hdiff, h1_le, hsub_le, show 2 * (N : ℝ) / (R : ℝ) = 2 * ((N : ℝ) / (R : ℝ)) by ring]
    have hθ_bounds : ∀ j ≤ R, -1 ≤ θGrid j ∧ θGrid j ≤ 2 := fun j hj => by
      dsimp [θGrid]
      have h1 : (0 : ℝ) ≤ (j : ℝ) / (R : ℝ) := by positivity
      have h2 : (j : ℝ) / (R : ℝ) ≤ 1 := (div_le_one hRpos).mpr (by exact_mod_cast hj)
      have h3 : 3 * (j : ℝ) / (R : ℝ) = 3 * ((j : ℝ) / (R : ℝ)) := by ring
      constructor <;> linarith only [h1, h2, h3]
    have hθ_step : ∀ j : ℕ, θGrid (j + 1) - θGrid j = 3 / (R : ℝ) := fun j => by dsimp [θGrid]; push_cast; ring
    have hmem_cell1 : ∀ p ∈ Finset.range R ×ˢ Finset.range R, ∀ x : ZS3,
        x ∈ cell1 p ↔ IsTP x ∧ (nGrid p.1 : ℝ) < (qnorm x : ℝ) ∧
          (qnorm x : ℝ) ≤ (nGrid (p.1 + 1) : ℝ) ∧ θGrid p.2 ≤ theta x ∧ theta x < θGrid (p.2 + 1) := by
      intro p hp x
      have hj : p.2 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      have hθa : -2 ≤ θGrid p.2 := by linarith only [(hθ_bounds p.2 hj.le).1]
      have hθb := (hθ_bounds (p.2 + 1) hj).2
      dsimp only [cell1]
      rw [Finset.mem_sdiff, mem_qSector (Nat.cast_nonneg _) hθa hθb, mem_qSector (Nat.cast_nonneg _) hθa hθb]
      constructor
      · rintro ⟨⟨htp, hle, hta, htb⟩, hnot⟩
        exact ⟨htp, by by_contra h; push Not at h; exact hnot ⟨htp, h, hta, htb⟩, hle, hta, htb⟩
      · rintro ⟨htp, hgt, hle, hta, htb⟩
        exact ⟨⟨htp, hle, hta, htb⟩, fun h => by linarith only [hgt, h.2.1]⟩
    have hcell1_osc : ∀ p ∈ Finset.range R ×ˢ Finset.range R, ∀ x ∈ cell1 p,
        |(x.re : ℝ) - uC p| ≤ δ_box ∧ |(x.im : ℝ) - vC p| ≤ δ_box := by
      intro p hp x hx
      have hi : p.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      have hj : p.2 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      obtain ⟨htp, hgt, hle, hta, htb⟩ := (hmem_cell1 p hp x).mp hx
      obtain ⟨hgi_lo, hgi_hi⟩ := hnGrid_bounds p.1 hi.le
      obtain ⟨_, hgi1_hi⟩ := hnGrid_bounds (p.1 + 1) hi
      obtain ⟨hθj_lo, hθj_hi⟩ := hθ_bounds p.2 hj.le
      obtain ⟨_, hθj1_hi⟩ := hθ_bounds (p.2 + 1) hj
      have hlip := hypUV_lipschitz hNpos (by linarith only [hgi_lo, hgt]) (hle.trans hgi1_hi)
        hgi_lo hgi_hi (hθj_lo.trans hta) (htb.le.trans hθj1_hi) hθj_lo hθj_hi
      have huv := hypUV_of_isTP htp le_rfl
      simp only [Nat.cast_one, one_pow, div_one] at huv
      rw [← huv.1, ← huv.2]
      have hdr : |(qnorm x : ℝ) - (nGrid p.1 : ℝ)| ≤ 2 * (N : ℝ) / (R : ℝ) := by
        rw [abs_of_nonneg (by linarith only [hgt])]
        exact (by linarith only [hle] : (qnorm x : ℝ) - (nGrid p.1 : ℝ) ≤ (nGrid (p.1 + 1) : ℝ) - (nGrid p.1 : ℝ)).trans (hnGrid_step p.1 hi)
      have hdθ : |theta x - θGrid p.2| ≤ 3 / (R : ℝ) := by
        rw [abs_of_nonneg (by linarith only [hta])]; linarith only [htb, hθ_step p.2]
      have hcomb : 400 / Real.sqrt (N : ℝ) * |(qnorm x : ℝ) - (nGrid p.1 : ℝ)| +
          100 * Real.sqrt (N : ℝ) * |theta x - θGrid p.2| ≤ δ_box := by
        have h1 : 400 / Real.sqrt (N : ℝ) * |(qnorm x : ℝ) - (nGrid p.1 : ℝ)| ≤ 800 * Real.sqrt (N : ℝ) / (R : ℝ) := by
          calc _ ≤ 400 / Real.sqrt (N : ℝ) * (2 * (N : ℝ) / (R : ℝ)) := mul_le_mul_of_nonneg_left hdr (by positivity)
            _ = 800 * ((N : ℝ) / Real.sqrt (N : ℝ)) / (R : ℝ) := by ring
            _ = 800 * Real.sqrt (N : ℝ) / (R : ℝ) := by rw [Real.div_sqrt]
        have h2 : 100 * Real.sqrt (N : ℝ) * |theta x - θGrid p.2| ≤ 300 * Real.sqrt (N : ℝ) / (R : ℝ) := by
          calc _ ≤ 100 * Real.sqrt (N : ℝ) * (3 / (R : ℝ)) := mul_le_mul_of_nonneg_left hdθ (by positivity)
            _ = 300 * Real.sqrt (N : ℝ) / (R : ℝ) := by ring
        dsimp only [δ_box]
        linarith only [h1, h2, show 1100 * Real.sqrt (N : ℝ) / (R : ℝ) =
          800 * Real.sqrt (N : ℝ) / (R : ℝ) + 300 * Real.sqrt (N : ℝ) / (R : ℝ) by ring]
      exact ⟨hlip.1.trans hcomb, hlip.2.trans hcomb⟩
    have hdisj_cell1 : Set.PairwiseDisjoint ((Finset.range R ×ˢ Finset.range R : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) cell1 := by
      intro p1 hp1 p2 hp2 hne
      have hp1' : p1 ∈ Finset.range R ×ˢ Finset.range R := Finset.mem_coe.mp hp1
      have hp2' : p2 ∈ Finset.range R ×ˢ Finset.range R := Finset.mem_coe.mp hp2
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      obtain ⟨_, hgt1, hle1, hta1, htb1⟩ := (hmem_cell1 p1 hp1' x).mp hx1
      obtain ⟨_, hgt2, hle2, hta2, htb2⟩ := (hmem_cell1 p2 hp2' x).mp hx2
      have hi1 : p1.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp1').1
      have hi2 : p2.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp2').1
      have heq1 : p1.1 = p2.1 := by
        by_contra hne1; rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · have hmon : nGrid (p1.1 + 1) ≤ nGrid p2.1 := by
            dsimp [nGrid]; refine Nat.floor_mono ?_
            have : ((p1.1 + 1 : ℕ) : ℝ) / (R : ℝ) ≤ (p2.1 : ℝ) / (R : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast (by omega : p1.1 + 1 ≤ p2.1)) hRpos.le
            nlinarith only [this, hNlo_le_Nhi]
          have : (nGrid (p1.1 + 1) : ℝ) ≤ (nGrid p2.1 : ℝ) := by exact_mod_cast hmon
          linarith only [hle1, hgt2, this]
        · have hmon : nGrid (p2.1 + 1) ≤ nGrid p1.1 := by
            dsimp [nGrid]; refine Nat.floor_mono ?_
            have : ((p2.1 + 1 : ℕ) : ℝ) / (R : ℝ) ≤ (p1.1 : ℝ) / (R : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast (by omega : p2.1 + 1 ≤ p1.1)) hRpos.le
            nlinarith only [this, hNlo_le_Nhi]
          have : (nGrid (p2.1 + 1) : ℝ) ≤ (nGrid p1.1 : ℝ) := by exact_mod_cast hmon
          linarith only [hle2, hgt1, this]
      have heq2 : p1.2 = p2.2 := by
        by_contra hne2; rcases lt_or_gt_of_ne hne2 with hlt | hgt
        · have : θGrid (p1.2 + 1) ≤ θGrid p2.2 := by
            dsimp [θGrid]
            have : ((p1.2 + 1 : ℕ) : ℝ) ≤ (p2.2 : ℝ) := by exact_mod_cast (by omega : p1.2 + 1 ≤ p2.2)
            linarith only [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 3)) hRpos.le]
          linarith only [htb1, hta2, this]
        · have : θGrid (p2.2 + 1) ≤ θGrid p1.2 := by
            dsimp [θGrid]
            have : ((p2.2 + 1 : ℕ) : ℝ) ≤ (p1.2 : ℝ) := by exact_mod_cast (by omega : p2.2 + 1 ≤ p1.2)
            linarith only [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 3)) hRpos.le]
          linarith only [htb2, hta1, this]
      exact hne (Prod.ext heq1 heq2)
    have hsub_int : S_int.biUnion (fun p => (cell1 p).filter (fun x => (q : ZS3) ∣ x - b)) ⊆
        (rectBox u1 u2 v1 v2).filter (fun x => (q : ZS3) ∣ x - b) := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨p, hp, hxp⟩
      rcases Finset.mem_filter.mp hxp with ⟨hxc, hdvd⟩
      rcases Finset.mem_filter.mp hp with ⟨hp_rng, h1, h2, h3, h4⟩
      obtain ⟨hox, hoy⟩ := hcell1_osc p hp_rng x hxc
      rcases abs_le.mp hox with ⟨hox1, hox2⟩
      rcases abs_le.mp hoy with ⟨hoy1, hoy2⟩
      refine Finset.mem_filter.mpr ⟨mem_rectBox.mpr ⟨?_, ?_, ?_, ?_⟩, hdvd⟩
      · exact_mod_cast (show (u1 : ℝ) ≤ (x.re : ℝ) by linarith only [h1, hox1])
      · exact_mod_cast (show (x.re : ℝ) ≤ (u2 : ℝ) by linarith only [h2, hox2])
      · exact_mod_cast (show (v1 : ℝ) ≤ (x.im : ℝ) by linarith only [h3, hoy1])
      · exact_mod_cast (show (x.im : ℝ) ≤ (v2 : ℝ) by linarith only [h4, hoy2])
    have hsub_ext : (rectBox u1 u2 v1 v2).filter (fun x => (q : ZS3) ∣ x - b) ⊆
        S_ext.biUnion (fun p => (cell1 p).filter (fun x => (q : ZS3) ∣ x - b)) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxr, hdvd⟩
      rcases mem_rectBox.mp hxr with ⟨hx1, hx2, hy1, hy2⟩
      have hsc := scaled_primeBox_hyperbolic_bounds hz hN10000 (M := 1) le_rfl
        (by simp only [Nat.cast_one, one_mul]; exact_mod_cast hu1.trans hx1)
        (by simp only [Nat.cast_one, one_mul]; exact_mod_cast hx2.trans hu2)
        (by simp only [Nat.cast_one, one_mul]; exact_mod_cast hv1.trans hy1)
        (by simp only [Nat.cast_one, one_mul]; exact_mod_cast hy2.trans hv2)
      simp only [Nat.cast_one, one_pow, one_mul] at hsc
      rcases hsc with ⟨htp, hqn_lo, hqn_hi, hth_lo, hth_hi⟩
      have hnGrid_0 : nGrid 0 = Nlo := by dsimp [nGrid]; simp
      have hnGrid_R : nGrid R = Nhi := by
        dsimp [nGrid]; rw [div_self hRpos.ne', one_mul, add_sub_cancel, Nat.floor_natCast]
      have hr_gt0 : (nGrid 0 : ℝ) < (qnorm x : ℝ) := by rw [hnGrid_0]; linarith only [hNlo_lt, hqn_lo]
      have hr_leR : (qnorm x : ℝ) ≤ (nGrid R : ℝ) := by rw [hnGrid_R]; linarith only [hNhi_gt, hqn_hi]
      let T := (Finset.range (R + 1)).filter (fun k => (nGrid k : ℝ) < (qnorm x : ℝ))
      have h0T : 0 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr_gt0⟩
      let i := T.max' ⟨0, h0T⟩
      have hiT : i ∈ T := Finset.max'_mem T ⟨0, h0T⟩
      rcases Finset.mem_filter.mp hiT with ⟨hi_rng, hi_lt⟩
      have hi_ltR : i < R := by
        have hleR : i ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_rng)
        by_contra hge; have heq : i = R := by omega
        rw [heq] at hi_lt; linarith only [hi_lt, hr_leR]
      have hi_le1 : (qnorm x : ℝ) ≤ (nGrid (i + 1) : ℝ) := by
        by_contra hnot; push Not at hnot
        have hmem1 : i + 1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩
        have hle := Finset.le_max' T (i + 1) hmem1; omega
      let j : ℕ := ⌊(theta x + 1) * (R : ℝ) / 3⌋₊
      have hj_lt : j < R := by
        have h1 : (theta x + 1) * (R : ℝ) / 3 < (R : ℝ) := by
          rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)]; nlinarith only [hth_hi, hRpos]
        exact (Nat.floor_lt (by
          have : 0 ≤ theta x + 1 := by linarith only [hth_lo]
          positivity)).mpr h1
      have hj1 : θGrid j ≤ theta x := by
        dsimp only [θGrid, j]
        have hfl := Nat.floor_le (a := (theta x + 1) * (R : ℝ) / 3) (by
          have : 0 ≤ theta x + 1 := by linarith only [hth_lo]
          positivity)
        have h1 : 3 * (⌊(theta x + 1) * (R : ℝ) / 3⌋₊ : ℝ) / (R : ℝ) ≤ theta x + 1 := by
          rw [div_le_iff₀ hRpos]; linarith only [hfl]
        linarith only [h1]
      have hj2 : theta x < θGrid (j + 1) := by
        dsimp only [θGrid, j]; push_cast
        have hfl := Nat.lt_floor_add_one ((theta x + 1) * (R : ℝ) / 3)
        have h1 : theta x + 1 < 3 * ((⌊(theta x + 1) * (R : ℝ) / 3⌋₊ : ℝ) + 1) / (R : ℝ) := by
          rw [lt_div_iff₀ hRpos]; linarith only [hfl]
        linarith only [h1]
      have hp_rng : (i, j) ∈ Finset.range R ×ˢ Finset.range R :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi_ltR, Finset.mem_range.mpr hj_lt⟩
      have hxc : x ∈ cell1 (i, j) := (hmem_cell1 (i, j) hp_rng x).mpr ⟨htp, hi_lt, hi_le1, hj1, hj2⟩
      obtain ⟨hox, hoy⟩ := hcell1_osc (i, j) hp_rng x hxc
      rcases abs_le.mp hox with ⟨hox1, hox2⟩
      rcases abs_le.mp hoy with ⟨hoy1, hoy2⟩
      have hx1r : (u1 : ℝ) ≤ (x.re : ℝ) := by exact_mod_cast hx1
      have hx2r : (x.re : ℝ) ≤ (u2 : ℝ) := by exact_mod_cast hx2
      have hy1r : (v1 : ℝ) ≤ (x.im : ℝ) := by exact_mod_cast hy1
      have hy2r : (x.im : ℝ) ≤ (v2 : ℝ) := by exact_mod_cast hy2
      exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨hp_rng,
        by linarith only [hx1r, hox2], by linarith only [hx2r, hox1],
        by linarith only [hy1r, hoy2], by linarith only [hy2r, hoy1]⟩,
        Finset.mem_filter.mpr ⟨hxc, hdvd⟩⟩
    -- Apply zs3_sector_sw to every cell p ∈ Finset.range R ×ˢ Finset.range R
    have hcell_sw : ∀ p ∈ Finset.range R ×ˢ Finset.range R,
        |(∑ x ∈ (cell1 p).filter (fun x => (q : ZS3) ∣ x - b), qLambda x) -
          cellArea p / (2 * (qTotientNat q : ℝ))| ≤
          2 * Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B' := by
      intro p hp
      have hi : p.1 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).1
      have hj : p.2 < R := Finset.mem_range.mp (Finset.mem_product.mp hp).2
      have hθa := (hθ_bounds p.2 hj.le).1
      have hθa2 : -2 ≤ θGrid p.2 := by linarith only [hθa]
      have hθb := (hθ_bounds (p.2 + 1) hj).2
      have hθab : θGrid p.2 ≤ θGrid (p.2 + 1) := by
        have : (0 : ℝ) ≤ 3 / (R : ℝ) := by positivity
        linarith only [hθ_step p.2, this]
      have hlog_ge : ∀ i ≤ R, 2 ≤ nGrid i ∧ L / 2 ≤ Real.log (nGrid i : ℝ) ∧
          (qnorm (q : ZS3) : ℝ) ≤ (Real.log (nGrid i : ℝ)) ^ A' := by
        intro i hi'
        obtain ⟨hlo, _⟩ := hnGrid_bounds i hi'
        have hge250 : (250 : ℝ) ≤ (nGrid i : ℝ) := by linarith only [hlo, hN62500]
        have hge2 : 2 ≤ nGrid i := by exact_mod_cast (show (2 : ℝ) ≤ (nGrid i : ℝ) by linarith only [hge250])
        have hsqrtN_le : Real.sqrt (N : ℝ) ≤ (nGrid i : ℝ) := by
          have h1 : (250 : ℝ) ≤ Real.sqrt (N : ℝ) := by
            have := Real.sqrt_le_sqrt hN62500
            rw [show (62500 : ℝ) = 250 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this; exact this
          have h2 : Real.sqrt (N : ℝ) * 250 ≤ (N : ℝ) := by
            have := Real.mul_self_sqrt hNpos.le; nlinarith only [h1, this, hsqN]
          linarith only [hlo, h2]
        have hlog_half : L / 2 ≤ Real.log (nGrid i : ℝ) := by
          have h1 := Real.log_le_log hsqN hsqrtN_le
          rw [Real.log_sqrt hNpos.le] at h1; exact h1
        have hlog_pos : 0 < Real.log (nGrid i : ℝ) := by linarith only [hlog_half, hL4]
        have hqnorm_eq : (qnorm (q : ZS3) : ℝ) = (q : ℝ) ^ 2 := by
          have h1 : qnorm (q : ZS3) = q ^ 2 := qnorm_natCast q
          exact_mod_cast h1
        have hq2_le : (qnorm (q : ZS3) : ℝ) ≤ L ^ (2 * A) := by
          rw [hqnorm_eq]
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le 2
          rw [← Real.rpow_natCast (L ^ A) 2, ← Real.rpow_mul hlogN_pos.le] at h1
          simpa only [show A * ((2 : ℕ) : ℝ) = 2 * A by push_cast; ring] using h1
        have hL_to_log : L ^ (2 * A) ≤ (Real.log (nGrid i : ℝ)) ^ A' := by
          have h2A : (2 : ℝ) ^ (2 * A) ≤ Real.log (nGrid i : ℝ) := by
            have h1 : (2 : ℝ) ^ (2 * A + 1) ≤ L := (le_max_right _ _).trans hlog_ge_max
            rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)] at h1
            linarith only [h1, hlog_half]
          calc L ^ (2 * A) ≤ (2 * Real.log (nGrid i : ℝ)) ^ (2 * A) :=
                Real.rpow_le_rpow hlogN_pos.le (by linarith only [hlog_half]) (by positivity)
            _ = (2 : ℝ) ^ (2 * A) * (Real.log (nGrid i : ℝ)) ^ (2 * A) :=
                Real.mul_rpow (by norm_num) hlog_pos.le
            _ ≤ Real.log (nGrid i : ℝ) * (Real.log (nGrid i : ℝ)) ^ (2 * A) :=
                mul_le_mul_of_nonneg_right h2A (by positivity)
            _ = (Real.log (nGrid i : ℝ)) ^ A' := by
                rw [mul_comm, ← Real.rpow_add_one hlog_pos.ne']
        exact ⟨hge2, hlog_half, hq2_le.trans hL_to_log⟩
      obtain ⟨hg1_2, hg1_log, hg1_q⟩ := hlog_ge (p.1 + 1) hi
      obtain ⟨hg0_2, hg0_log, hg0_q⟩ := hlog_ge p.1 hi.le
      have hsw1 := hsw (nGrid (p.1 + 1)) hg1_2 (q : ZS3) hq_ne hg1_q b hcop (θGrid p.2) (θGrid (p.2 + 1)) hθa hθab hθb
      have hsw0 := hsw (nGrid p.1) hg0_2 (q : ZS3) hq_ne hg0_q b hcop (θGrid p.2) (θGrid (p.2 + 1)) hθa hθab hθb
      rw [htot_eq] at hsw1 hsw0
      have hsub_s : (qSector (nGrid p.1 : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : ZS3) ∣ x - b) ⊆
          (qSector (nGrid (p.1 + 1) : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : ZS3) ∣ x - b) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxs, hdvd⟩
        rw [mem_qSector (Nat.cast_nonneg _) hθa2 hθb] at hxs
        have hmon : (nGrid p.1 : ℝ) ≤ (nGrid (p.1 + 1) : ℝ) := by exact_mod_cast hnGrid_mono p.1 hi.le
        exact Finset.mem_filter.mpr ⟨(mem_qSector (Nat.cast_nonneg _) hθa2 hθb).mpr
          ⟨hxs.1, hxs.2.1.trans hmon, hxs.2.2⟩, hdvd⟩
      have hfilt_diff : (cell1 p).filter (fun x => (q : ZS3) ∣ x - b) =
          (qSector (nGrid (p.1 + 1) : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : ZS3) ∣ x - b) \
          (qSector (nGrid p.1 : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : ZS3) ∣ x - b) := by
        ext x; dsimp only [cell1]; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
      have hsum_diff : ∑ x ∈ (cell1 p).filter (fun x => (q : ZS3) ∣ x - b), qLambda x =
          (∑ x ∈ (qSector (nGrid (p.1 + 1) : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : ZS3) ∣ x - b), qLambda x) -
          (∑ x ∈ (qSector (nGrid p.1 : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : ZS3) ∣ x - b), qLambda x) := by
        rw [hfilt_diff]
        have := Finset.sum_sdiff hsub_s (f := qLambda)
        linarith only [this]
      have herr_le : ∀ i ≤ R, Csw * (nGrid i : ℝ) / (Real.log (nGrid i : ℝ)) ^ B' ≤
          Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B' := fun i hi' => by
        obtain ⟨_, hlog_h, _⟩ := hlog_ge i hi'
        have hleN := (hnGrid_bounds i hi').2
        have hpow : (L / 2) ^ B' ≤ (Real.log (nGrid i : ℝ)) ^ B' :=
          Real.rpow_le_rpow (by positivity) hlog_h hB'.le
        calc Csw * (nGrid i : ℝ) / (Real.log (nGrid i : ℝ)) ^ B'
            ≤ Csw * (N : ℝ) / (L / 2) ^ B' :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hleN hCsw.le) (by positivity) hpow
          _ = Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B' := by
              have hLpos : 0 < L := hlogN_pos
              rw [Real.div_rpow hLpos.le (by norm_num)]
              field_simp [(Real.rpow_pos_of_pos hLpos B').ne']
      rw [hsum_diff]
      have hrew : (∑ x ∈ (qSector (nGrid (p.1 + 1) : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : ZS3) ∣ x - b), qLambda x) -
            (∑ x ∈ (qSector (nGrid p.1 : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : ZS3) ∣ x - b), qLambda x) -
            cellArea p / (2 * (qTotientNat q : ℝ)) =
          ((∑ x ∈ (qSector (nGrid (p.1 + 1) : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : ZS3) ∣ x - b), qLambda x) -
            (θGrid (p.2 + 1) - θGrid p.2) * (nGrid (p.1 + 1) : ℝ) / (2 * (qTotientNat q : ℝ))) -
          ((∑ x ∈ (qSector (nGrid p.1 : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : ZS3) ∣ x - b), qLambda x) -
            (θGrid (p.2 + 1) - θGrid p.2) * (nGrid p.1 : ℝ) / (2 * (qTotientNat q : ℝ))) := by
        dsimp only [cellArea]; ring
      rw [hrew]
      have htri := abs_sub
        ((∑ x ∈ (qSector (nGrid (p.1 + 1) : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : ZS3) ∣ x - b), qLambda x) -
          (θGrid (p.2 + 1) - θGrid p.2) * (nGrid (p.1 + 1) : ℝ) / (2 * (qTotientNat q : ℝ)))
        ((∑ x ∈ (qSector (nGrid p.1 : ℝ) (θGrid p.2) (θGrid (p.2 + 1))).filter (fun x => (q : ZS3) ∣ x - b), qLambda x) -
          (θGrid (p.2 + 1) - θGrid p.2) * (nGrid p.1 : ℝ) / (2 * (qTotientNat q : ℝ)))
      have he1 := hsw1.trans (herr_le (p.1 + 1) hi)
      have he0 := hsw0.trans (herr_le p.1 hi.le)
      linarith only [htri, he1, he0,
        show 2 * Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B' =
          Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B' + Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B' by ring]
    -- Sum hcell_sw over any S ⊆ range R ×ˢ range R
    have hsum_cells_sw : ∀ S : Finset (ℕ × ℕ), S ⊆ Finset.range R ×ˢ Finset.range R →
        |(∑ x ∈ S.biUnion (fun p => (cell1 p).filter (fun x => (q : ZS3) ∣ x - b)), qLambda x) -
          (∑ p ∈ S, cellArea p) / (2 * (qTotientNat q : ℝ))| ≤
          8 * Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B := by
      intro S hS
      have hdisjS : Set.PairwiseDisjoint (S : Set (ℕ × ℕ))
          (fun p => (cell1 p).filter (fun x => (q : ZS3) ∣ x - b)) := by
        intro p1 hp1 p2 hp2 hne
        exact (hdisj_cell1 (Finset.mem_coe.mpr (hS (Finset.mem_coe.mp hp1)))
          (Finset.mem_coe.mpr (hS (Finset.mem_coe.mp hp2))) hne).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [Finset.sum_biUnion hdisjS, Finset.sum_div, ← Finset.sum_sub_distrib]
      have hcardS : (S.card : ℝ) ≤ 4 * L ^ (2 * B + 4) := by
        have h1 : S.card ≤ (Finset.range R ×ˢ Finset.range R).card := Finset.card_le_card hS
        rw [Finset.card_product, Finset.card_range] at h1
        have h1r : (S.card : ℝ) ≤ (R : ℝ) ^ 2 := by
          have : (S.card : ℝ) ≤ (R : ℝ) * (R : ℝ) := by exact_mod_cast h1
          linarith only [this, show (R : ℝ) * (R : ℝ) = (R : ℝ) ^ 2 by ring]
        have h2 : (R : ℝ) ^ 2 ≤ 4 * L ^ (2 * B + 4) := by
          have h := pow_le_pow_left₀ hRpos.le hR_le_2 2
          rw [mul_pow, ← Real.rpow_natCast (L ^ (B + 2)) 2, ← Real.rpow_mul hlogN_pos.le] at h
          simpa only [show (B + 2) * ((2 : ℕ) : ℝ) = 2 * B + 4 by push_cast; ring,
            show (2 : ℝ) ^ 2 = 4 by norm_num] using h
        exact h1r.trans h2
      calc |∑ p ∈ S, ((∑ x ∈ (cell1 p).filter (fun x => (q : ZS3) ∣ x - b), qLambda x) -
              cellArea p / (2 * (qTotientNat q : ℝ)))|
          ≤ ∑ p ∈ S, |(∑ x ∈ (cell1 p).filter (fun x => (q : ZS3) ∣ x - b), qLambda x) -
              cellArea p / (2 * (qTotientNat q : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ S, (2 * Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B') := Finset.sum_le_sum fun p hp => hcell_sw p (hS hp)
        _ = (S.card : ℝ) * (2 * Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B') := by simp
        _ ≤ (4 * L ^ (2 * B + 4)) * (2 * Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B') :=
            mul_le_mul_of_nonneg_right hcardS (by positivity)
        _ = 8 * Csw * (2 : ℝ) ^ B' * (N : ℝ) * (L ^ (2 * B + 4) / L ^ B') := by ring
        _ ≤ 8 * Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B := by
            rw [div_eq_mul_inv (8 * Csw * (2 : ℝ) ^ B' * (N : ℝ)) (L ^ B)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Real.rpow_add hlogN_pos]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [B']; linarith only [hB])
    have hsw_int := (abs_le.mp (hsum_cells_sw S_int (Finset.filter_subset _ _))).1
    have hsw_ext := (abs_le.mp (hsum_cells_sw S_ext (Finset.filter_subset _ _))).2
    have hmono_int : ∑ x ∈ S_int.biUnion (fun p => (cell1 p).filter (fun x => (q : ZS3) ∣ x - b)), qLambda x ≤
        ∑ x ∈ (rectBox u1 u2 v1 v2).filter (fun x => (q : ZS3) ∣ x - b), qLambda x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_int fun _ _ _ => qLambda_nonneg _
    have hmono_ext : ∑ x ∈ (rectBox u1 u2 v1 v2).filter (fun x => (q : ZS3) ∣ x - b), qLambda x ≤
        ∑ x ∈ S_ext.biUnion (fun p => (cell1 p).filter (fun x => (q : ZS3) ∣ x - b)), qLambda x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_ext fun _ _ _ => qLambda_nonneg _
    -- Bound geometric discrepancy between L_int / qTotient, L_ext / qTotient, and main term by 2 * 10^8 * N / L^B
    have hNR_le : (N : ℝ) / (R : ℝ) ≤ (N : ℝ) / L ^ B := by
      refine div_le_div_of_nonneg_left hNpos.le (by positivity) ?_
      exact (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only)).trans hR_ge
    have hsqN_le_NR : Real.sqrt (N : ℝ) ≤ (N : ℝ) / (R : ℝ) := by
      rw [le_div_iff₀ hRpos]
      have h1 := mul_le_mul_of_nonneg_left hR_le_sqrt hsqN.le
      have h2 := Real.mul_self_sqrt hNpos.le
      nlinarith only [h1, h2]
    have hδ_sq_le : δ_box ^ 2 ≤ 1210000 * ((N : ℝ) / (R : ℝ)) := by
      dsimp only [δ_box]
      rw [div_pow, mul_pow, Real.sq_sqrt hNpos.le]
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
      have hdiv : (N : ℝ) / (R : ℝ) ^ 2 ≤ (N : ℝ) / (R : ℝ) :=
        div_le_div_of_nonneg_left hNpos.le hRpos (by nlinarith only [hR1])
      have h1100 : (1100 : ℝ) ^ 2 * (N : ℝ) / (R : ℝ) ^ 2 = 1210000 * ((N : ℝ) / (R : ℝ) ^ 2) := by ring
      linarith only [hdiv, h1100]
    have hδ_side : δ_box * (((u2 : ℝ) - (u1 : ℝ)) + ((v2 : ℝ) - (v1 : ℝ))) ≤ 110 * ((N : ℝ) / (R : ℝ)) := by
      have hsum : ((u2 : ℝ) - (u1 : ℝ)) + ((v2 : ℝ) - (v1 : ℝ)) ≤ Real.sqrt (N : ℝ) / 10 := by
        push_cast at hside_u hside_v; linarith only [hside_u, hside_v]
      calc δ_box * (((u2 : ℝ) - (u1 : ℝ)) + ((v2 : ℝ) - (v1 : ℝ)))
          ≤ (1100 * Real.sqrt (N : ℝ) / (R : ℝ)) * (Real.sqrt (N : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left hsum (by dsimp [δ_box]; positivity)
        _ = 110 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / (R : ℝ) := by ring
        _ = 110 * ((N : ℝ) / (R : ℝ)) := by rw [Real.mul_self_sqrt hNpos.le]; ring
    have hplus1_diff : (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) -
        ((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ)) ≤ 2 * ((N : ℝ) / (R : ℝ)) := by
      push_cast at hside_u hside_v ⊢
      have h1 : (((u2 : ℝ) - (u1 : ℝ) + 1) * ((v2 : ℝ) - (v1 : ℝ) + 1)) -
          ((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ)) =
          ((u2 : ℝ) - (u1 : ℝ)) + ((v2 : ℝ) - (v1 : ℝ)) + 1 := by ring
      rw [h1]
      have h1_le_sq : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt zero_le_one hNpos.le]; exact_mod_cast (by omega : 1 ≤ N)
      linarith only [hside_u, hside_v, h1_le_sq, hsqN_le_NR]
    have hfactor : (Real.sqrt 3 / (Real.log etaR * (qTotientNat q : ℝ))) =
        (Real.sqrt 3 / Real.log etaR) / (qTotientNat q : ℝ) := by ring
    have hdiv_cphi : ∀ X : ℝ, X / (2 * (qTotientNat q : ℝ)) =
        (Real.sqrt 3 / (Real.log etaR * (qTotientNat q : ℝ))) * ((Real.log etaR / (2 * Real.sqrt 3)) * X) := fun X => by
      have hlp : Real.log etaR ≠ 0 := log_etaR_pos.ne'
      have hsq5 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
      field_simp [htot_pos.ne', hlp, hsq5]
    have hcoef_le4 : Real.sqrt 3 / (Real.log etaR * (qTotientNat q : ℝ)) ≤ 4 := by
      rw [hfactor]; exact (div_le_self hcphi_pos.le htot_ge1).trans hcphi_le4
    have hcoef_pos : 0 < Real.sqrt 3 / (Real.log etaR * (qTotientNat q : ℝ)) := by
      rw [hfactor]; exact div_pos hcphi_pos htot_pos
    have hgeo_lo : (Real.sqrt 3 / (Real.log etaR * (qTotientNat q : ℝ))) *
          (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) - 2 * 10 ^ 8 * ((N : ℝ) / L ^ B) ≤
        (∑ p ∈ S_int, cellArea p) / (2 * (qTotientNat q : ℝ)) := by
      rw [hdiv_cphi]
      have h1 : (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) -
          (Real.log etaR / (2 * Real.sqrt 3)) * ∑ p ∈ S_int, cellArea p ≤ 500 * ((N : ℝ) / (R : ℝ)) := by
        linarith only [hA_int_lo, hδ_side, hplus1_diff, hNR_le, show 0 ≤ (N : ℝ) / (R : ℝ) by positivity]
      have h2 : (Real.sqrt 3 / (Real.log etaR * (qTotientNat q : ℝ))) *
          ((((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) -
            (Real.log etaR / (2 * Real.sqrt 3)) * ∑ p ∈ S_int, cellArea p) ≤
          2 * 10 ^ 8 * ((N : ℝ) / L ^ B) := by
        calc _ ≤ (Real.sqrt 3 / (Real.log etaR * (qTotientNat q : ℝ))) * (500 * ((N : ℝ) / (R : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 hcoef_pos.le
          _ ≤ 4 * (500 * ((N : ℝ) / L ^ B)) :=
              mul_le_mul hcoef_le4 (mul_le_mul_of_nonneg_left hNR_le (by norm_num)) (by positivity) (by norm_num)
          _ ≤ 2 * 10 ^ 8 * ((N : ℝ) / L ^ B) := by
              have hnn : 0 ≤ (N : ℝ) / L ^ B := by positivity
              linarith only [hnn]
      linarith only [h2]
    have hgeo_hi : (∑ p ∈ S_ext, cellArea p) / (2 * (qTotientNat q : ℝ)) ≤
        (Real.sqrt 3 / (Real.log etaR * (qTotientNat q : ℝ))) *
          (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) + 2 * 10 ^ 8 * ((N : ℝ) / L ^ B) := by
      rw [hdiv_cphi]
      have hplus1_ge : ((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ)) ≤
          (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) := by
        push_cast; nlinarith only [hu12r, hv12r]
      have h1 : (Real.log etaR / (2 * Real.sqrt 3)) * ∑ p ∈ S_ext, cellArea p -
          (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ)) ≤ 2 * 10 ^ 7 * ((N : ℝ) / (R : ℝ)) := by
        have hexp : (((u2 : ℝ) - (u1 : ℝ) + 4 * δ_box) * ((v2 : ℝ) - (v1 : ℝ) + 4 * δ_box)) -
            ((u2 : ℝ) - (u1 : ℝ)) * ((v2 : ℝ) - (v1 : ℝ)) =
            4 * (δ_box * (((u2 : ℝ) - (u1 : ℝ)) + ((v2 : ℝ) - (v1 : ℝ)))) + 16 * δ_box ^ 2 := by ring
        have hnn : 0 ≤ (N : ℝ) / (R : ℝ) := by positivity
        linarith only [hA_ext_hi, hplus1_ge, hexp, hδ_side, hδ_sq_le, hnn]
      have h2 : (Real.sqrt 3 / (Real.log etaR * (qTotientNat q : ℝ))) *
          ((Real.log etaR / (2 * Real.sqrt 3)) * ∑ p ∈ S_ext, cellArea p -
            (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ))) ≤
          2 * 10 ^ 8 * ((N : ℝ) / L ^ B) := by
        calc _ ≤ (Real.sqrt 3 / (Real.log etaR * (qTotientNat q : ℝ))) * (2 * 10 ^ 7 * ((N : ℝ) / (R : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 hcoef_pos.le
          _ ≤ 4 * (2 * 10 ^ 7 * ((N : ℝ) / L ^ B)) :=
              mul_le_mul hcoef_le4 (mul_le_mul_of_nonneg_left hNR_le (by norm_num)) (by positivity) (by norm_num)
          _ ≤ 2 * 10 ^ 8 * ((N : ℝ) / L ^ B) := by
              have hnn : 0 ≤ (N : ℝ) / L ^ B := by positivity
              linarith only [hnn]
      linarith only [h2]
    have habs : |(∑ x ∈ (rectBox u1 u2 v1 v2).filter (fun x => (q : ZS3) ∣ x - b), qLambda x) -
        (Real.sqrt 3 / (Real.log etaR * (qTotientNat q : ℝ))) *
          (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ))| ≤ Cbig * (N : ℝ) / L ^ B := by
      rw [abs_le]
      have hCeq : Cbig * (N : ℝ) / L ^ B =
          8 * Csw * (2 : ℝ) ^ B' * (N : ℝ) / L ^ B + 2 * 10 ^ 8 * ((N : ℝ) / L ^ B) := by
        dsimp only [Cbig]; ring
      constructor <;> linarith only [hmono_int, hmono_ext, hsw_int, hsw_ext, hgeo_lo, hgeo_hi, hCeq]
    exact habs.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hNpos.le) (by positivity))

end

end ZS3Mitsui
