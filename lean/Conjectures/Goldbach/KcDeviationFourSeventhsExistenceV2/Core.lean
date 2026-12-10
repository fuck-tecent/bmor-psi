import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationFourSeventhsExistenceV2.SelbergCore
import Conjectures.Goldbach.KcDeviationFourSeventhsExistenceV2.NpsAssembly

/-!
Smooth-window circle method under GRH for short windows of length W = M^beta
(beta > 11/20, covering 5/8 < beta < 1) along shifted prime powers M +- 2 r^d.
-/

open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase unitMean coefficient)
open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount
open SingleN2sSelberg
open scoped BigOperators

noncomputable section

namespace KcWPM


-- =========================================================================
-- Section 1: Globally C^2 quintic Hermite plateau bump and discrete window
-- =========================================================================

def quintic (s : ℝ) : ℝ := 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5

def quintic' (s : ℝ) : ℝ := 30 * s ^ 2 - 60 * s ^ 3 + 30 * s ^ 4

def quintic'' (s : ℝ) : ℝ := 60 * s - 180 * s ^ 2 + 120 * s ^ 3

lemma quintic_zero : quintic 0 = 0 := by unfold quintic; norm_num
lemma quintic_one : quintic 1 = 1 := by unfold quintic; norm_num
lemma quintic'_zero : quintic' 0 = 0 := by unfold quintic'; norm_num
lemma quintic'_one : quintic' 1 = 0 := by unfold quintic'; norm_num
lemma quintic''_zero : quintic'' 0 = 0 := by unfold quintic''; norm_num
lemma quintic''_one : quintic'' 1 = 0 := by unfold quintic''; norm_num

lemma quintic_nonneg {s : ℝ} (hs0 : 0 ≤ s) : 0 ≤ quintic s := by
  unfold quintic
  have h1 : 0 ≤ 6 * (s - 5 / 4) ^ 2 + 5 / 8 := by positivity
  have h2 : 10 - 15 * s + 6 * s ^ 2 = 6 * (s - 5 / 4) ^ 2 + 5 / 8 := by ring
  have h3 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
  have h4 : 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5 = s ^ 3 * (10 - 15 * s + 6 * s ^ 2) := by ring
  rw [h4, h2]
  exact mul_nonneg h3 h1

lemma quintic_le_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : quintic s ≤ 1 := by
  unfold quintic
  have h1 : 0 ≤ (1 - s) ^ 3 := pow_nonneg (by linarith) 3
  have h2 : 0 ≤ 1 + 3 * s + 6 * s ^ 2 := by positivity
  have h3 : 1 - (10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5) =
      (1 - s) ^ 3 * (1 + 3 * s + 6 * s ^ 2) := by ring
  have h4 : 0 ≤ (1 - s) ^ 3 * (1 + 3 * s + 6 * s ^ 2) := mul_nonneg h1 h2
  linarith

lemma abs_quintic'_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : |quintic' s| ≤ 2 := by
  unfold quintic'
  have hfac : 30 * s ^ 2 - 60 * s ^ 3 + 30 * s ^ 4 = 30 * (s * (1 - s)) ^ 2 := by ring
  rw [hfac, abs_of_nonneg (by positivity)]
  have hq : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hq0 : 0 ≤ s * (1 - s) := mul_nonneg hs0 (by linarith)
  have hsq : (s * (1 - s)) ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hq0 hq 2
  nlinarith

lemma abs_quintic''_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : |quintic'' s| ≤ 15 := by
  unfold quintic''
  have hfac : 60 * s - 180 * s ^ 2 + 120 * s ^ 3 = 60 * (s * (1 - s)) * (1 - 2 * s) := by ring
  rw [hfac, abs_mul, abs_mul]
  have hq0 : 0 ≤ s * (1 - s) := mul_nonneg hs0 (by linarith)
  have hq : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have h1 : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 60), abs_of_nonneg hq0]
  nlinarith [abs_nonneg (1 - 2 * s)]

lemma hasDerivAt_quintic (s : ℝ) : HasDerivAt quintic (quintic' s) s := by
  unfold quintic quintic'
  have h1 : HasDerivAt (fun t : ℝ => 10 * t ^ 3) (10 * (3 * s ^ 2)) s := by
    simpa using ((hasDerivAt_pow 3 s).const_mul (10 : ℝ))
  have h2 : HasDerivAt (fun t : ℝ => 15 * t ^ 4) (15 * (4 * s ^ 3)) s := by
    simpa using ((hasDerivAt_pow 4 s).const_mul (15 : ℝ))
  have h3 : HasDerivAt (fun t : ℝ => 6 * t ^ 5) (6 * (5 * s ^ 4)) s := by
    simpa using ((hasDerivAt_pow 5 s).const_mul (6 : ℝ))
  convert (h1.sub h2).add h3 using 1
  ring

lemma hasDerivAt_quintic' (s : ℝ) : HasDerivAt quintic' (quintic'' s) s := by
  unfold quintic' quintic''
  have h1 : HasDerivAt (fun t : ℝ => 30 * t ^ 2) (30 * (2 * s)) s := by
    simpa using ((hasDerivAt_pow 2 s).const_mul (30 : ℝ))
  have h2 : HasDerivAt (fun t : ℝ => 60 * t ^ 3) (60 * (3 * s ^ 2)) s := by
    simpa using ((hasDerivAt_pow 3 s).const_mul (60 : ℝ))
  have h3 : HasDerivAt (fun t : ℝ => 30 * t ^ 4) (30 * (4 * s ^ 3)) s := by
    simpa using ((hasDerivAt_pow 4 s).const_mul (30 : ℝ))
  convert (h1.sub h2).add h3 using 1
  ring

def bump (u : ℝ) : ℝ :=
  if u ≤ -1 then 0
  else if u ≤ -(3 / 4) then quintic (4 * (1 + u))
  else if u ≤ 3 / 4 then 1
  else if u ≤ 1 then quintic (4 * (1 - u))
  else 0

def bump' (u : ℝ) : ℝ :=
  if u ≤ -1 then 0
  else if u ≤ -(3 / 4) then 4 * quintic' (4 * (1 + u))
  else if u ≤ 3 / 4 then 0
  else if u ≤ 1 then -(4 * quintic' (4 * (1 - u)))
  else 0

def bump'' (u : ℝ) : ℝ :=
  if u ≤ -1 then 0
  else if u ≤ -(3 / 4) then 16 * quintic'' (4 * (1 + u))
  else if u ≤ 3 / 4 then 0
  else if u ≤ 1 then 16 * quintic'' (4 * (1 - u))
  else 0

lemma bump_eq_zero_of_abs_ge {u : ℝ} (hu : 1 ≤ |u|) : bump u = 0 := by
  unfold bump
  rcases le_or_gt u (-1) with h1 | h1
  · rw [ite_eq_left h1]
  · have h2 : 1 ≤ u := by
      rcases le_abs.mp hu with h | h <;> linarith
    rcases h2.eq_or_lt with rfl | hgt
    · have ha : ¬ ((1 : ℝ) ≤ -1) := by norm_num
      have hb : ¬ ((1 : ℝ) ≤ -(3 / 4)) := by norm_num
      have hc : ¬ ((1 : ℝ) ≤ 3 / 4) := by norm_num
      have hd : (1 : ℝ) ≤ 1 := le_rfl
      rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right hc, ite_eq_left hd]
      simpa using quintic_zero
    · have ha : ¬ (u ≤ -1) := by linarith
      have hb : ¬ (u ≤ -(3 / 4)) := by linarith
      have hc : ¬ (u ≤ 3 / 4) := by linarith
      have hd : ¬ (u ≤ 1) := by linarith
      rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right hc, ite_eq_right hd]

lemma bump_eq_one_of_abs_le {u : ℝ} (hu : |u| ≤ 3 / 4) : bump u = 1 := by
  have ⟨hl, hr⟩ := abs_le.mp hu
  unfold bump
  have ha : ¬ (u ≤ -1) := by linarith
  rcases hl.eq_or_lt with hEq | hGt
  · have hb : u ≤ -(3 / 4) := by linarith
    rw [ite_eq_right ha, ite_eq_left hb]
    have hs : 4 * (1 + u) = 1 := by linarith
    rw [hs, quintic_one]
  · have hb : ¬ (u ≤ -(3 / 4)) := by linarith
    rw [ite_eq_right ha, ite_eq_right hb, ite_eq_left hr]

lemma bump_nonneg (u : ℝ) : 0 ≤ bump u := by
  unfold bump
  split_ifs with h1 h2 h3 h4
  · exact le_rfl
  · exact quintic_nonneg (by linarith)
  · exact zero_le_one
  · exact quintic_nonneg (by linarith)
  · exact le_rfl

lemma bump_le_one (u : ℝ) : bump u ≤ 1 := by
  unfold bump
  split_ifs with h1 h2 h3 h4
  · exact zero_le_one
  · exact quintic_le_one (by linarith) (by linarith)
  · exact le_rfl
  · exact quintic_le_one (by linarith) (by linarith)
  · exact zero_le_one

lemma abs_bump_le_one (u : ℝ) : |bump u| ≤ 1 :=
  abs_le.mpr ⟨by linarith [bump_nonneg u], bump_le_one u⟩

lemma bump'_eq_zero_of_abs_ge {u : ℝ} (hu : 1 ≤ |u|) : bump' u = 0 := by
  unfold bump'
  rcases le_or_gt u (-1) with h1 | h1
  · rw [ite_eq_left h1]
  · have h2 : 1 ≤ u := by
      rcases le_abs.mp hu with h | h <;> linarith
    rcases h2.eq_or_lt with rfl | hgt
    · have ha : ¬ ((1 : ℝ) ≤ -1) := by norm_num
      have hb : ¬ ((1 : ℝ) ≤ -(3 / 4)) := by norm_num
      have hc : ¬ ((1 : ℝ) ≤ 3 / 4) := by norm_num
      have hd : (1 : ℝ) ≤ 1 := le_rfl
      rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right hc, ite_eq_left hd]
      simp [quintic'_zero]
    · have ha : ¬ (u ≤ -1) := by linarith
      have hb : ¬ (u ≤ -(3 / 4)) := by linarith
      have hc : ¬ (u ≤ 3 / 4) := by linarith
      have hd : ¬ (u ≤ 1) := by linarith
      rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right hc, ite_eq_right hd]

lemma abs_bump'_le (u : ℝ) : |bump' u| ≤ 8 := by
  unfold bump'
  split_ifs with h1 h2 h3 h4
  · norm_num
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have := abs_quintic'_le (s := 4 * (1 + u)) (by linarith) (by linarith)
    linarith
  · norm_num
  · rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have := abs_quintic'_le (s := 4 * (1 - u)) (by linarith) (by linarith)
    linarith
  · norm_num

lemma abs_bump''_le (u : ℝ) : |bump'' u| ≤ 240 := by
  unfold bump''
  split_ifs with h1 h2 h3 h4
  · norm_num
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
    have := abs_quintic''_le (s := 4 * (1 + u)) (by linarith) (by linarith)
    linarith
  · norm_num
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
    have := abs_quintic''_le (s := 4 * (1 - u)) (by linarith) (by linarith)
    linarith
  · norm_num

/-- Glue left and right derivatives at a junction point c. -/
lemma hasDerivAt_of_left_right {f g₁ g₂ : ℝ → ℝ} {c d : ℝ}
    (h1 : HasDerivAt g₁ d c) (h2 : HasDerivAt g₂ d c)
    (heq1 : ∃ ε > 0, ∀ x, c - ε < x → x ≤ c → f x = g₁ x)
    (heq2 : ∃ ε > 0, ∀ x, c ≤ x → x < c + ε → f x = g₂ x) :
    HasDerivAt f d c := by
  rcases heq1 with ⟨ε₁, hε₁, hf1⟩
  rcases heq2 with ⟨ε₂, hε₂, hf2⟩
  have hleft : HasDerivWithinAt f d (Iic c) c := by
    refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hf1 c (by linarith) le_rfl)
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith : c - ε₁ < c) (by linarith : c < c + ε₁)),
      self_mem_nhdsWithin] with x hx1 hx2
    exact hf1 x hx1.1 hx2
  have hright : HasDerivWithinAt f d (Ici c) c := by
    refine h2.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hf2 c le_rfl (by linarith))
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith : c - ε₂ < c) (by linarith : c < c + ε₂)),
      self_mem_nhdsWithin] with x hx1 hx2
    exact hf2 x hx2 hx1.2
  have hunion : HasDerivWithinAt f d (Iic c ∪ Ici c) c := hleft.union hright
  rw [Iic_union_Ici] at hunion
  exact hunion.hasDerivAt Filter.univ_mem

set_option maxHeartbeats 800000 in
lemma hasDerivAt_bump (u : ℝ) : HasDerivAt bump (bump' u) u := by
  let qL : ℝ → ℝ := fun x => quintic (4 * (1 + x))
  let qR : ℝ → ℝ := fun x => quintic (4 * (1 - x))
  have hqL : ∀ x, HasDerivAt qL (4 * quintic' (4 * (1 + x))) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => 4 * (1 + t)) 4 x := by
      simpa using ((hasDerivAt_id x).const_add 1).const_mul 4
    have hc := (hasDerivAt_quintic (4 * (1 + x))).comp x hlin
    rw [Function.comp_def] at hc
    exact hc.congr_deriv (by ring)
  have hqR : ∀ x, HasDerivAt qR (-(4 * quintic' (4 * (1 - x)))) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => 4 * (1 - t)) (-4) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).const_mul 4
    have hc := (hasDerivAt_quintic (4 * (1 - x))).comp x hlin
    rw [Function.comp_def] at hc
    exact hc.congr_deriv (by ring)
  by_cases h1 : u < -1
  · have hbv : bump' u = 0 := by unfold bump'; rw [ite_eq_left (le_of_lt h1)]
    rw [hbv]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h1] with x hx
    unfold bump
    rw [ite_eq_left (le_of_lt hx)]
  · push Not at h1
    rcases h1.eq_or_lt with rfl | h1gt
    · have hbv : bump' (-1) = 0 := by unfold bump'; norm_num
      rw [hbv]
      refine hasDerivAt_of_left_right (g₁ := fun _ => 0) (g₂ := qL)
        (hasDerivAt_const (-1) 0) ?_ ⟨1 / 8, by norm_num, ?_⟩ ⟨1 / 8, by norm_num, ?_⟩
      · have := hqL (-1)
        simpa [quintic'_zero] using this
      · intro x _ hx; unfold bump; rw [ite_eq_left hx]
      · intro x hx1 hx2
        rcases hx1.eq_or_lt with rfl | hgt
        · unfold bump; rw [ite_eq_left le_rfl]; simp [qL, quintic_zero]
        · unfold bump
          rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
    · by_cases h2 : u < -(3 / 4)
      · have hbv : bump' u = 4 * quintic' (4 * (1 + u)) := by
          unfold bump'; rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
        rw [hbv]
        refine (hqL u).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds h1gt h2] with x hx
        unfold bump; rw [ite_eq_right (by linarith [hx.1]), ite_eq_left (by linarith [hx.2])]
      · push Not at h2
        rcases h2.eq_or_lt with rfl | h2gt
        · have hbv : bump' (-(3 / 4)) = 0 := by
            unfold bump'
            have ha : ¬ (-(3 / 4 : ℝ) ≤ -1) := by norm_num
            have hb : (-(3 / 4 : ℝ) ≤ -(3 / 4)) := le_rfl
            rw [ite_eq_right ha, ite_eq_left hb]
            have : 4 * (1 + -(3 / 4 : ℝ)) = 1 := by norm_num
            rw [this, quintic'_one, mul_zero]
          rw [hbv]
          refine hasDerivAt_of_left_right (g₁ := qL) (g₂ := fun _ => 1)
            ?_ (hasDerivAt_const _ 1) ⟨1 / 8, by norm_num, ?_⟩ ⟨1 / 8, by norm_num, ?_⟩
          · have := hqL (-(3 / 4))
            have h4 : 4 * (1 + -(3 / 4 : ℝ)) = 1 := by norm_num
            rw [h4, quintic'_one, mul_zero] at this
            exact this
          · intro x hx1 hx2
            unfold bump; rw [ite_eq_right (by linarith), ite_eq_left hx2]
          · intro x hx1 hx2
            rcases hx1.eq_or_lt with rfl | hgt
            · unfold bump
              have ha : ¬ (-(3 / 4 : ℝ) ≤ -1) := by norm_num
              rw [ite_eq_right ha, ite_eq_left le_rfl]
              have : 4 * (1 + -(3 / 4 : ℝ)) = 1 := by norm_num
              rw [this, quintic_one]
            · unfold bump
              rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
        · by_cases h3 : u < 3 / 4
          · have hbv : bump' u = 0 := by
              unfold bump'
              rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
            rw [hbv]
            refine (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq ?_
            filter_upwards [Ioo_mem_nhds h2gt h3] with x hx
            unfold bump
            rw [ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.1]),
              ite_eq_left (by linarith [hx.2])]
          · push Not at h3
            rcases h3.eq_or_lt with rfl | h3gt
            · have hbv : bump' (3 / 4) = 0 := by
                unfold bump'
                rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left le_rfl]
              rw [hbv]
              refine hasDerivAt_of_left_right (g₁ := fun _ => 1) (g₂ := qR)
                (hasDerivAt_const _ 1) ?_ ⟨1 / 8, by norm_num, ?_⟩ ⟨1 / 8, by norm_num, ?_⟩
              · have := hqR (3 / 4)
                have h4 : 4 * (1 - (3 / 4 : ℝ)) = 1 := by norm_num
                rw [h4, quintic'_one, mul_zero, neg_zero] at this
                exact this
              · intro x hx1 hx2
                unfold bump
                rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left hx2]
              · intro x hx1 hx2
                rcases hx1.eq_or_lt with rfl | hgt
                · unfold bump
                  rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left le_rfl]
                  have : 4 * (1 - (3 / 4 : ℝ)) = 1 := by norm_num
                  simp [qR, this, quintic_one]
                · unfold bump
                  rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
                    ite_eq_right (by linarith), ite_eq_left (by linarith)]
            · by_cases h4 : u < 1
              · have hbv : bump' u = -(4 * quintic' (4 * (1 - u))) := by
                  unfold bump'
                  rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
                    ite_eq_right (by linarith), ite_eq_left (by linarith)]
                rw [hbv]
                refine (hqR u).congr_of_eventuallyEq ?_
                filter_upwards [Ioo_mem_nhds h3gt h4] with x hx
                unfold bump
                rw [ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.1]),
                  ite_eq_right (by linarith [hx.1]), ite_eq_left (by linarith [hx.2])]
              · push Not at h4
                rcases h4.eq_or_lt with rfl | h4gt
                · have hbv : bump' 1 = 0 := bump'_eq_zero_of_abs_ge (by norm_num)
                  rw [hbv]
                  refine hasDerivAt_of_left_right (g₁ := qR) (g₂ := fun _ => 0)
                    ?_ (hasDerivAt_const _ 0) ⟨1 / 8, by norm_num, ?_⟩ ⟨1 / 8, by norm_num, ?_⟩
                  · have := hqR 1
                    simpa [quintic'_zero] using this
                  · intro x hx1 hx2
                    unfold bump
                    rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
                      ite_eq_right (by linarith), ite_eq_left hx2]
                  · intro x hx1 _
                    rcases hx1.eq_or_lt with rfl | hgt
                    · exact bump_eq_zero_of_abs_ge (by norm_num)
                    · unfold bump
                      rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
                        ite_eq_right (by linarith), ite_eq_right (by linarith)]
                · have hbv : bump' u = 0 := bump'_eq_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; linarith)
                  rw [hbv]
                  refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
                  filter_upwards [Ioi_mem_nhds h4gt] with x hx
                  have hx' : 1 < x := Set.mem_Ioi.mp hx
                  exact bump_eq_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; linarith)

set_option maxHeartbeats 800000 in
lemma hasDerivAt_bump' (u : ℝ) : HasDerivAt bump' (bump'' u) u := by
  let pL : ℝ → ℝ := fun x => 4 * quintic' (4 * (1 + x))
  let pR : ℝ → ℝ := fun x => -(4 * quintic' (4 * (1 - x)))
  have hpL : ∀ x, HasDerivAt pL (16 * quintic'' (4 * (1 + x))) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => 4 * (1 + t)) 4 x := by
      simpa using ((hasDerivAt_id x).const_add 1).const_mul 4
    have hc := ((hasDerivAt_quintic' (4 * (1 + x))).comp x hlin).const_mul 4
    rw [Function.comp_def] at hc
    exact hc.congr_deriv (by ring)
  have hpR : ∀ x, HasDerivAt pR (16 * quintic'' (4 * (1 - x))) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => 4 * (1 - t)) (-4) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).const_mul 4
    have hc := (((hasDerivAt_quintic' (4 * (1 - x))).comp x hlin).const_mul 4).neg
    rw [Function.comp_def] at hc
    exact hc.congr_deriv (by ring)
  by_cases h1 : u < -1
  · have hbv : bump'' u = 0 := by unfold bump''; rw [ite_eq_left (le_of_lt h1)]
    rw [hbv]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h1] with x hx
    unfold bump'; rw [ite_eq_left (le_of_lt hx)]
  · push Not at h1
    rcases h1.eq_or_lt with rfl | h1gt
    · have hbv : bump'' (-1) = 0 := by unfold bump''; norm_num
      rw [hbv]
      refine hasDerivAt_of_left_right (g₁ := fun _ => 0) (g₂ := pL)
        (hasDerivAt_const (-1) 0) ?_ ⟨1 / 8, by norm_num, ?_⟩ ⟨1 / 8, by norm_num, ?_⟩
      · have := hpL (-1); simpa [quintic''_zero] using this
      · intro x _ hx; unfold bump'; rw [ite_eq_left hx]
      · intro x hx1 hx2
        rcases hx1.eq_or_lt with rfl | hgt
        · unfold bump'; rw [ite_eq_left le_rfl]; simp [pL, quintic'_zero]
        · unfold bump'; rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
    · by_cases h2 : u < -(3 / 4)
      · have hbv : bump'' u = 16 * quintic'' (4 * (1 + u)) := by
          unfold bump''; rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
        rw [hbv]
        refine (hpL u).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds h1gt h2] with x hx
        unfold bump'; rw [ite_eq_right (by linarith [hx.1]), ite_eq_left (by linarith [hx.2])]
      · push Not at h2
        rcases h2.eq_or_lt with rfl | h2gt
        · have hbv : bump'' (-(3 / 4)) = 0 := by
            unfold bump''
            have ha : ¬ (-(3 / 4 : ℝ) ≤ -1) := by norm_num
            rw [ite_eq_right ha, ite_eq_left le_rfl]
            have : 4 * (1 + -(3 / 4 : ℝ)) = 1 := by norm_num
            rw [this, quintic''_one, mul_zero]
          rw [hbv]
          refine hasDerivAt_of_left_right (g₁ := pL) (g₂ := fun _ => 0)
            ?_ (hasDerivAt_const _ 0) ⟨1 / 8, by norm_num, ?_⟩ ⟨1 / 8, by norm_num, ?_⟩
          · have := hpL (-(3 / 4))
            have h4 : 4 * (1 + -(3 / 4 : ℝ)) = 1 := by norm_num
            rw [h4, quintic''_one, mul_zero] at this
            exact this
          · intro x hx1 hx2
            unfold bump'; rw [ite_eq_right (by linarith), ite_eq_left hx2]
          · intro x hx1 hx2
            rcases hx1.eq_or_lt with rfl | hgt
            · unfold bump'
              have ha : ¬ (-(3 / 4 : ℝ) ≤ -1) := by norm_num
              rw [ite_eq_right ha, ite_eq_left le_rfl]
              have : 4 * (1 + -(3 / 4 : ℝ)) = 1 := by norm_num
              rw [this, quintic'_one, mul_zero]
            · unfold bump'
              rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
        · by_cases h3 : u < 3 / 4
          · have hbv : bump'' u = 0 := by
              unfold bump''
              rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
            rw [hbv]
            refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
            filter_upwards [Ioo_mem_nhds h2gt h3] with x hx
            unfold bump'
            rw [ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.1]),
              ite_eq_left (by linarith [hx.2])]
          · push Not at h3
            rcases h3.eq_or_lt with rfl | h3gt
            · have hbv : bump'' (3 / 4) = 0 := by
                unfold bump''
                rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left le_rfl]
              rw [hbv]
              refine hasDerivAt_of_left_right (g₁ := fun _ => 0) (g₂ := pR)
                (hasDerivAt_const _ 0) ?_ ⟨1 / 8, by norm_num, ?_⟩ ⟨1 / 8, by norm_num, ?_⟩
              · have := hpR (3 / 4)
                have h4 : 4 * (1 - (3 / 4 : ℝ)) = 1 := by norm_num
                rw [h4, quintic''_one, mul_zero] at this
                exact this
              · intro x hx1 hx2
                unfold bump'
                rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left hx2]
              · intro x hx1 hx2
                rcases hx1.eq_or_lt with rfl | hgt
                · unfold bump'
                  rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left le_rfl]
                  have : 4 * (1 - (3 / 4 : ℝ)) = 1 := by norm_num
                  simp [pR, this, quintic'_one]
                · unfold bump'
                  rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
                    ite_eq_right (by linarith), ite_eq_left (by linarith)]
            · by_cases h4 : u < 1
              · have hbv : bump'' u = 16 * quintic'' (4 * (1 - u)) := by
                  unfold bump''
                  rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
                    ite_eq_right (by linarith), ite_eq_left (by linarith)]
                rw [hbv]
                refine (hpR u).congr_of_eventuallyEq ?_
                filter_upwards [Ioo_mem_nhds h3gt h4] with x hx
                unfold bump'
                rw [ite_eq_right (by linarith [hx.1]), ite_eq_right (by linarith [hx.1]),
                  ite_eq_right (by linarith [hx.1]), ite_eq_left (by linarith [hx.2])]
              · push Not at h4
                rcases h4.eq_or_lt with rfl | h4gt
                · have hbv : bump'' 1 = 0 := by
                    unfold bump''
                    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num),
                      ite_eq_right (by norm_num), ite_eq_left le_rfl]
                    simp [quintic''_zero]
                  rw [hbv]
                  refine hasDerivAt_of_left_right (g₁ := pR) (g₂ := fun _ => 0)
                    ?_ (hasDerivAt_const _ 0) ⟨1 / 8, by norm_num, ?_⟩ ⟨1 / 8, by norm_num, ?_⟩
                  · have := hpR 1; simpa [quintic''_zero] using this
                  · intro x hx1 hx2
                    unfold bump'
                    rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
                      ite_eq_right (by linarith), ite_eq_left hx2]
                  · intro x hx1 _
                    rcases hx1.eq_or_lt with rfl | hgt
                    · exact bump'_eq_zero_of_abs_ge (by norm_num)
                    · exact bump'_eq_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; linarith)
                · have hbv : bump'' u = 0 := by
                    unfold bump''
                    rw [ite_eq_right (by linarith), ite_eq_right (by linarith),
                      ite_eq_right (by linarith), ite_eq_right (by linarith)]
                  rw [hbv]
                  refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
                  filter_upwards [Ioi_mem_nhds h4gt] with x hx
                  have hx' : 1 < x := Set.mem_Ioi.mp hx
                  exact bump'_eq_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; linarith)

lemma continuous_bump : Continuous bump :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_bump u).continuousAt

lemma continuous_bump' : Continuous bump' :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_bump' u).continuousAt

lemma continuous_bump'' : Continuous bump'' := by
  have hcL : Continuous (fun u : ℝ => 16 * quintic'' (4 * (1 + u))) := by
    unfold quintic''; fun_prop
  have hcR : Continuous (fun u : ℝ => 16 * quintic'' (4 * (1 - u))) := by
    unfold quintic''; fun_prop
  have h4 : Continuous (fun u : ℝ => if u ≤ 1 then 16 * quintic'' (4 * (1 - u)) else 0) := by
    refine Continuous.if_le hcR continuous_const continuous_id continuous_const ?_
    intro x hx; rw [hx]; simp [quintic''_zero]
  have h3 : Continuous (fun u : ℝ => if u ≤ 3 / 4 then 0
      else if u ≤ 1 then 16 * quintic'' (4 * (1 - u)) else 0) := by
    refine Continuous.if_le continuous_const h4 continuous_id continuous_const ?_
    intro x hx; rw [hx, ite_eq_left (by norm_num : (3 / 4 : ℝ) ≤ 1)]
    have : 4 * (1 - (3 / 4 : ℝ)) = 1 := by norm_num
    rw [this, quintic''_one, mul_zero]
  have h2 : Continuous (fun u : ℝ => if u ≤ -(3 / 4) then 16 * quintic'' (4 * (1 + u))
      else if u ≤ 3 / 4 then 0 else if u ≤ 1 then 16 * quintic'' (4 * (1 - u)) else 0) := by
    refine Continuous.if_le hcL h3 continuous_id continuous_const ?_
    intro x hx; rw [hx, ite_eq_left (by norm_num : -(3 / 4 : ℝ) ≤ 3 / 4)]
    have : 4 * (1 + -(3 / 4 : ℝ)) = 1 := by norm_num
    rw [this, quintic''_one, mul_zero]
  refine Continuous.if_le continuous_const h2 continuous_id continuous_const ?_
  intro x hx; rw [hx, ite_eq_left (by norm_num : (-1 : ℝ) ≤ -(3 / 4))]
  simp [quintic''_zero]

lemma abs_bump_sub_le (u v : ℝ) : |bump u - bump v| ≤ 8 * |u - v| := by
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := bump) (f' := bump') (s := Set.univ) (C := 8)
    (fun x _ => (hasDerivAt_bump x).hasDerivWithinAt)
    (fun x _ => by simpa [Real.norm_eq_abs] using abs_bump'_le x)
    convex_univ (Set.mem_univ v) (Set.mem_univ u)
  simpa [Real.norm_eq_abs] using hlip

-- Discrete window objects centered at M/2 with radius W
def winI (M : ℕ) (W : ℝ) : Finset ℕ := Finset.Icc (M / 2 - ⌊W⌋₊) (M / 2 + ⌊W⌋₊)

def bumpW (x W t : ℝ) : ℝ := bump ((t - x) / W)

def WΦ (M : ℕ) (W : ℝ) (α : ℝ) : ℂ :=
  ∑ m ∈ winI M W, ((bumpW ((M : ℝ) / 2) W (m : ℝ) * KcNPS.w m : ℝ) : ℂ) * phase ((m : ℝ) * α)

def VΦ (M : ℕ) (W : ℝ) (η : ℝ) : ℂ :=
  ∑ m ∈ winI M W, (bumpW ((M : ℝ) / 2) W (m : ℝ) : ℂ) * phase ((m : ℝ) * η)

def Vint (x W η : ℝ) : ℂ :=
  ∫ t in (x - W)..(x + W), (bumpW x W t : ℂ) * phase (t * η)

lemma norm_phase (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase; rw [← Complex.exp_add]; push_cast; congr 1; ring

lemma norm_phase_sub_one_ge {η : ℝ} (hη : |η| ≤ 1 / 2) : 4 * |η| ≤ ‖phase η - 1‖ := by
  have h1 : phase η - 1 = Complex.exp ((((Real.pi * η : ℝ) : ℂ)) * Complex.I) *
      (2 * Complex.I * ((Real.sin (Real.pi * η) : ℝ) : ℂ)) := by
    unfold phase
    have hcs : ((Real.sin (Real.pi * η) : ℝ) : ℂ) = Complex.sin ((Real.pi * η : ℝ) : ℂ) :=
      Complex.ofReal_sin (Real.pi * η)
    rw [hcs, Complex.sin]
    have hsin : (2 : ℂ) * Complex.I *
        ((Complex.exp (-((Real.pi * η : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((Real.pi * η : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) =
        Complex.exp (((Real.pi * η : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-((Real.pi * η : ℝ) : ℂ) * Complex.I) := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (Complex.exp (-((Real.pi * η : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((Real.pi * η : ℝ) : ℂ) * Complex.I)) * hI2
    rw [hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · have hz : ((Real.pi * η : ℝ) : ℂ) * Complex.I + -((Real.pi * η : ℝ) : ℂ) * Complex.I = 0 := by ring
      rw [hz, Complex.exp_zero]
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsin : 2 * |η| ≤ |Real.sin (Real.pi * η)| := by
    have hle : |Real.pi * η| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
    have hms := Real.mul_le_sin (abs_nonneg (Real.pi * η)) hle
    have habs : |Real.sin (Real.pi * η)| = Real.sin |Real.pi * η| := by
      rcases le_total 0 (Real.pi * η) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
          (by linarith [Real.pi_pos, abs_of_nonneg h ▸ hle]))]
      · rw [abs_of_nonpos h, Real.sin_neg, abs_of_nonpos]
        have hpos : 0 ≤ -(Real.pi * η) := by linarith
        have hle' : -(Real.pi * η) ≤ Real.pi := by
          have := abs_of_nonpos h ▸ hle; linarith [Real.pi_pos]
        have hs := Real.sin_nonneg_of_nonneg_of_le_pi hpos hle'
        rw [Real.sin_neg] at hs; linarith
    rw [habs]
    have hmul : 2 / Real.pi * |Real.pi * η| = 2 * |η| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; field_simp [Real.pi_ne_zero]
    linarith
  linarith

lemma norm_VΦ_le (M : ℕ) {W : ℝ} (hW : 1 ≤ W) (η : ℝ) : ‖VΦ M W η‖ ≤ 3 * W := by
  unfold VΦ
  calc ‖∑ m ∈ winI M W, (bumpW ((M : ℝ) / 2) W (m : ℝ) : ℂ) * phase ((m : ℝ) * η)‖
      ≤ ∑ m ∈ winI M W, ‖(bumpW ((M : ℝ) / 2) W (m : ℝ) : ℂ) * phase ((m : ℝ) * η)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _m ∈ winI M W, (1 : ℝ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact abs_bump_le_one _
    _ = ((winI M W).card : ℝ) := by simp
    _ ≤ 3 * W := by
        unfold winI
        rw [Nat.card_Icc]
        have hc : M / 2 + ⌊W⌋₊ + 1 - (M / 2 - ⌊W⌋₊) ≤ 2 * ⌊W⌋₊ + 1 := by omega
        have hcr : ((M / 2 + ⌊W⌋₊ + 1 - (M / 2 - ⌊W⌋₊) : ℕ) : ℝ) ≤ 2 * (⌊W⌋₊ : ℝ) + 1 := by
          exact_mod_cast hc
        have hf : (⌊W⌋₊ : ℝ) ≤ W := Nat.floor_le (by linarith)
        linarith

lemma norm_VΦ_decay {M : ℕ} (hMeven : Even M) {W : ℝ} (hW : 1 ≤ W) (hWM : W + 2 ≤ (M : ℝ) / 2)
    {η : ℝ} (hη0 : η ≠ 0) (hη : |η| ≤ 1 / 2) :
    ‖VΦ M W η‖ ≤ 8 / |η| := by
  have hWpos : 0 < W := by linarith
  have hMhalf : ((M / 2 : ℕ) : ℝ) = (M : ℝ) / 2 := by
    obtain ⟨k, rfl⟩ := hMeven
    have : (k + k) / 2 = k := by omega
    rw [this]; push_cast; ring
  set A : ℕ := M / 2 - ⌊W⌋₊
  set B : ℕ := M / 2 + ⌊W⌋₊
  have hF_le : (⌊W⌋₊ : ℝ) ≤ W := Nat.floor_le hWpos.le
  have hF_gt : W < (⌊W⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one W
  have hApos : 1 ≤ A := by
    have : ⌊W⌋₊ + 1 ≤ M / 2 := by
      have : ((⌊W⌋₊ + 1 : ℕ) : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by
        rw [hMhalf]; push_cast; linarith
      exact_mod_cast this
    omega
  have hAB : A ≤ B := by omega
  let φ : ℕ → ℝ := fun m => bumpW ((M : ℝ) / 2) W (m : ℝ)
  have hφ_left : φ (A - 1) = 0 := by
    apply bump_eq_zero_of_abs_ge
    have hsub : ((A - 1 : ℕ) : ℝ) = (M : ℝ) / 2 - ((⌊W⌋₊ : ℝ) + 1) := by
      rw [← hMhalf]
      have h1 : A - 1 + (⌊W⌋₊ + 1) = M / 2 := by omega
      have h2 : ((A - 1 : ℕ) : ℝ) + ((⌊W⌋₊ : ℝ) + 1) = ((M / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    rw [hsub, show ((M : ℝ) / 2 - ((⌊W⌋₊ : ℝ) + 1) - (M : ℝ) / 2) / W = -(((⌊W⌋₊ : ℝ) + 1) / W) by ring,
      abs_neg, abs_of_pos (by positivity)]
    exact (one_le_div hWpos).mpr hF_gt.le
  have hφ_right : φ (B + 1) = 0 := by
    apply bump_eq_zero_of_abs_ge
    have hadd : ((B + 1 : ℕ) : ℝ) = (M : ℝ) / 2 + ((⌊W⌋₊ : ℝ) + 1) := by
      rw [← hMhalf]; dsimp [B]; push_cast; ring
    rw [hadd, show ((M : ℝ) / 2 + ((⌊W⌋₊ : ℝ) + 1) - (M : ℝ) / 2) / W = ((⌊W⌋₊ : ℝ) + 1) / W by ring,
      abs_of_pos (by positivity)]
    exact (one_le_div hWpos).mpr hF_gt.le
  have hiden : (phase η - 1) * VΦ M W η =
      ∑ k ∈ Finset.Icc A (B + 1), (((φ (k - 1) - φ k : ℝ) : ℂ)) * phase ((k : ℝ) * η) := by
    unfold VΦ winI
    rw [Finset.mul_sum]
    have h1 : (∑ m ∈ Finset.Icc A B, (phase η - 1) * ((φ m : ℂ) * phase ((m : ℝ) * η))) =
        (∑ m ∈ Finset.Icc A B, (φ m : ℂ) * phase (((m + 1 : ℕ) : ℝ) * η)) -
        (∑ m ∈ Finset.Icc A B, (φ m : ℂ) * phase ((m : ℝ) * η)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hs : (((m + 1 : ℕ) : ℝ) * η) = (m : ℝ) * η + η := by push_cast; ring
      rw [hs, phase_add]; ring
    rw [h1]
    have hshift : (∑ m ∈ Finset.Icc A B, (φ m : ℂ) * phase (((m + 1 : ℕ) : ℝ) * η)) =
        ∑ k ∈ Finset.Icc A (B + 1), (φ (k - 1) : ℂ) * phase ((k : ℝ) * η) := by
      have hsplit : Finset.Icc A (B + 1) = insert A (Finset.Icc (A + 1) (B + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hφ_left,
        Complex.ofReal_zero, zero_mul, zero_add]
      refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ _ m₂ _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m _; simp
    have hpad : (∑ m ∈ Finset.Icc A B, (φ m : ℂ) * phase ((m : ℝ) * η)) =
        ∑ k ∈ Finset.Icc A (B + 1), (φ k : ℂ) * phase ((k : ℝ) * η) := by
      have hsplit : Finset.Icc A (B + 1) = insert (B + 1) (Finset.Icc A B) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hφ_right,
        Complex.ofReal_zero, zero_mul, zero_add]
    rw [hshift, hpad, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by push_cast; ring
  have hstep : ∀ k ∈ Finset.Icc A (B + 1), |φ (k - 1) - φ k| ≤ 8 / W := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans hApos (Finset.mem_Icc.mp hk).1
    dsimp only [φ, bumpW]
    have hsub := abs_bump_sub_le ((((k - 1 : ℕ) : ℝ) - (M : ℝ) / 2) / W) (((k : ℝ) - (M : ℝ) / 2) / W)
    have hdiff : ((((k - 1 : ℕ) : ℝ) - (M : ℝ) / 2) / W) - (((k : ℝ) - (M : ℝ) / 2) / W) = -(1 / W) := by
      rw [Nat.cast_sub hk1]; push_cast; ring
    rw [hdiff, abs_neg, abs_of_pos (one_div_pos.mpr hWpos)] at hsub
    have h8 : 8 * (1 / W) = 8 / W := by ring
    linarith
  have hrhs : ‖(phase η - 1) * VΦ M W η‖ ≤ 32 := by
    rw [hiden]
    calc ‖∑ k ∈ Finset.Icc A (B + 1), (((φ (k - 1) - φ k : ℝ) : ℂ)) * phase ((k : ℝ) * η)‖
        ≤ ∑ k ∈ Finset.Icc A (B + 1), ‖(((φ (k - 1) - φ k : ℝ) : ℂ)) * phase ((k : ℝ) * η)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc A (B + 1), (8 / W) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact hstep k hk
      _ = ((Finset.Icc A (B + 1)).card : ℝ) * (8 / W) := by simp
      _ ≤ (4 * W) * (8 / W) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [Nat.card_Icc]
          have hc : B + 1 + 1 - A ≤ 2 * ⌊W⌋₊ + 2 := by omega
          have hcr : ((B + 1 + 1 - A : ℕ) : ℝ) ≤ 2 * (⌊W⌋₊ : ℝ) + 2 := by exact_mod_cast hc
          linarith
      _ = 32 := by field_simp [hWpos.ne']; ring
  rw [norm_mul] at hrhs
  have hlow := norm_phase_sub_one_ge hη
  have hηpos : 0 < |η| := abs_pos.mpr hη0
  have hmul : 4 * |η| * ‖VΦ M W η‖ ≤ 32 :=
    (mul_le_mul_of_nonneg_right hlow (norm_nonneg _)).trans hrhs
  rw [le_div_iff₀ hηpos]
  linarith

lemma norm_VΦ_sub_Vint {M : ℕ} (hMeven : Even M) {W : ℝ} (hW : 1 ≤ W) (hWM : W + 2 ≤ (M : ℝ) / 2)
    (η : ℝ) :
    ‖VΦ M W η - Vint ((M : ℝ) / 2) W η‖ ≤ 32 + 28 * W * |η| := by
  have hWpos : 0 < W := by linarith
  have hMhalf : ((M / 2 : ℕ) : ℝ) = (M : ℝ) / 2 := by
    obtain ⟨k, rfl⟩ := hMeven
    have : (k + k) / 2 = k := by omega
    rw [this]; push_cast; ring
  set x : ℝ := (M : ℝ) / 2
  set F : ℕ := ⌊W⌋₊
  set A : ℕ := M / 2 - F
  set B : ℕ := M / 2 + F
  have hF_le : (F : ℝ) ≤ W := Nat.floor_le hWpos.le
  have hF_gt : W < (F : ℝ) + 1 := Nat.lt_floor_add_one W
  have hA1 : 1 ≤ A := by
    have : ((F + 1 : ℕ) : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by rw [hMhalf]; push_cast; linarith
    have : F + 1 ≤ M / 2 := by exact_mod_cast this
    omega
  set g : ℝ → ℂ := fun t => (bumpW x W t : ℂ) * phase (t * η)
  have hg_cont : Continuous g := by
    dsimp only [g, bumpW, phase]
    exact (Complex.continuous_ofReal.comp (continuous_bump.comp (by fun_prop))).mul (by fun_prop)
  have hg_zero : ∀ t : ℝ, W ≤ |t - x| → g t = 0 := by
    intro t ht
    dsimp only [g, bumpW]
    have h1 : 1 ≤ |(t - x) / W| := by
      rw [abs_div, abs_of_pos hWpos]; exact (one_le_div hWpos).mpr ht
    rw [bump_eq_zero_of_abs_ge h1, Complex.ofReal_zero, zero_mul]
  -- Extend integration from [x - W, x + W] to [A - 1, B + 1]
  have hA_lo : ((A - 1 : ℕ) : ℝ) ≤ x - W := by
    have h1 : A - 1 + (F + 1) = M / 2 := by omega
    have h2 : ((A - 1 : ℕ) : ℝ) + ((F : ℝ) + 1) = x := by
      rw [← hMhalf]; exact_mod_cast h1
    linarith
  have hB_hi : x + W ≤ ((B + 1 : ℕ) : ℝ) := by
    have : ((B + 1 : ℕ) : ℝ) = x + (F : ℝ) + 1 := by
      rw [← hMhalf]; dsimp [B]; push_cast; ring
    linarith
  have hint_ext : Vint x W η = ∫ t in (((A - 1 : ℕ) : ℝ))..(((B + 1 : ℕ) : ℝ)), g t := by
    unfold Vint
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (((A - 1 : ℕ) : ℝ)) (x - W))
      (hg_cont.intervalIntegrable (μ := volume) (x - W) (x + W))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (((A - 1 : ℕ) : ℝ)) (x + W))
      (hg_cont.intervalIntegrable (μ := volume) (x + W) (((B + 1 : ℕ) : ℝ)))
    have hL : (∫ t in (((A - 1 : ℕ) : ℝ))..(x - W), g t) = 0 := by
      apply intervalIntegral.integral_zero_ae
      refine Filter.Eventually.of_forall fun t ht => ?_
      rw [Set.uIoc_of_le hA_lo] at ht
      exact hg_zero t (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
    have hR : (∫ t in (x + W)..(((B + 1 : ℕ) : ℝ)), g t) = 0 := by
      apply intervalIntegral.integral_zero_ae
      refine Filter.Eventually.of_forall fun t ht => ?_
      rw [Set.uIoc_of_le hB_hi] at ht
      exact hg_zero t (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
    rw [hL, zero_add] at h1
    rw [hR, add_zero] at h2
    exact h1.trans h2
  -- Split integral into unit intervals [m, m + 1] for m in Icc (A - 1) B
  have hsplit : ∀ k : ℕ, (∫ t in (((A - 1 : ℕ) : ℝ))..(((A - 1 + k : ℕ) : ℝ)), g t) =
      ∑ j ∈ Finset.range k, ∫ t in (((A - 1 + j : ℕ) : ℝ))..(((A - 1 + j + 1 : ℕ) : ℝ)), g t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := volume) (((A - 1 : ℕ) : ℝ)) (((A - 1 + k : ℕ) : ℝ)))
        (hg_cont.intervalIntegrable (μ := volume) (((A - 1 + k : ℕ) : ℝ)) (((A - 1 + k + 1 : ℕ) : ℝ)))
      simpa only [Nat.add_assoc] using this.symm
  have hNlen : A - 1 + (B + 2 - A) = B + 1 := by omega
  have hint_sum : Vint x W η =
      ∑ m ∈ Finset.Icc (A - 1) B, ∫ t in ((m : ℝ))..((m : ℝ) + 1), g t := by
    rw [hint_ext, ← hNlen, hsplit (B + 2 - A)]
    refine Finset.sum_bij (fun j _ => A - 1 + j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ h; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm
      exact ⟨m - (A - 1), Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; push_cast; rfl
  have hV_pad : VΦ M W η = ∑ m ∈ Finset.Icc (A - 1) B, g (m : ℝ) := by
    have hs : Finset.Icc (A - 1) B = insert (A - 1) (Finset.Icc A B) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hgA : g ((A - 1 : ℕ) : ℝ) = 0 := by
      apply hg_zero
      rw [abs_of_nonpos (by linarith)]; linarith
    rw [hgA, zero_add]
    rfl
  rw [hV_pad, hint_sum, ← Finset.sum_sub_distrib]
  -- Lipschitz bound on g: |g(m) - g(t)| ≤ 8/W + 2π|η| for t ∈ [m, m+1]
  have hlip_g : ∀ (m : ℕ) (t : ℝ), (m : ℝ) ≤ t → t ≤ (m : ℝ) + 1 →
      ‖g (m : ℝ) - g t‖ ≤ 8 / W + 2 * Real.pi * |η| := by
    intro m t hm1 hm2
    have hdiff : g (m : ℝ) - g t =
        ((bumpW x W (m : ℝ) - bumpW x W t : ℝ) : ℂ) * phase ((m : ℝ) * η) +
        (bumpW x W t : ℂ) * (phase ((m : ℝ) * η) - phase (t * η)) := by
      dsimp only [g]; push_cast; ring
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    have hT1 : ‖((bumpW x W (m : ℝ) - bumpW x W t : ℝ) : ℂ) * phase ((m : ℝ) * η)‖ ≤ 8 / W := by
      rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h1 := abs_bump_sub_le (((m : ℝ) - x) / W) ((t - x) / W)
      have h2 : ((m : ℝ) - x) / W - (t - x) / W = ((m : ℝ) - t) / W := by ring
      rw [h2, abs_div, abs_of_pos hWpos] at h1
      have hmt : |(m : ℝ) - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |bumpW x W (m : ℝ) - bumpW x W t| ≤ 8 * (|(m : ℝ) - t| / W) := h1
        _ ≤ 8 * (1 / W) := by gcongr
        _ = 8 / W := by ring
    have hT2 : ‖(bumpW x W t : ℂ) * (phase ((m : ℝ) * η) - phase (t * η))‖ ≤ 2 * Real.pi * |η| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hph : phase ((m : ℝ) * η) - phase (t * η) =
          phase (t * η) * (phase (((m : ℝ) - t) * η) - 1) := by
        rw [mul_sub, mul_one, ← phase_add]
        have harg : t * η + ((m : ℝ) - t) * η = (m : ℝ) * η := by ring
        rw [harg]
      rw [hph, norm_mul, norm_phase, one_mul]
      have hexp : ‖phase (((m : ℝ) - t) * η) - 1‖ ≤ 2 * Real.pi * |η| := by
        unfold phase
        rw [show ((2 * Real.pi * (((m : ℝ) - t) * η) : ℝ) : ℂ) * Complex.I =
            Complex.I * ((2 * Real.pi * (((m : ℝ) - t) * η) : ℝ) : ℂ) by ring]
        refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
        have hmt : |(m : ℝ) - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        calc 2 * Real.pi * (|(m : ℝ) - t| * |η|) ≤ 2 * Real.pi * (1 * |η|) := by gcongr
          _ = 2 * Real.pi * |η| := by ring
      calc |bumpW x W t| * ‖phase (((m : ℝ) - t) * η) - 1‖
          ≤ 1 * (2 * Real.pi * |η|) := mul_le_mul (abs_bump_le_one _) hexp (norm_nonneg _) zero_le_one
        _ = 2 * Real.pi * |η| := one_mul _
    linarith
  have hpi : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
  calc ‖∑ m ∈ Finset.Icc (A - 1) B, (g (m : ℝ) - ∫ t in ((m : ℝ))..((m : ℝ) + 1), g t)‖
      ≤ ∑ m ∈ Finset.Icc (A - 1) B, ‖g (m : ℝ) - ∫ t in ((m : ℝ))..((m : ℝ) + 1), g t‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc (A - 1) B, (8 / W + 2 * Real.pi * |η|) := by
        refine Finset.sum_le_sum fun m _ => ?_
        have hconst : g (m : ℝ) = ∫ _t in ((m : ℝ))..((m : ℝ) + 1), g (m : ℝ) := by
          rw [intervalIntegral.integral_const, add_sub_cancel_left (m : ℝ) 1, one_smul]
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
          (hg_cont.intervalIntegrable (μ := volume) _ _)]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := 8 / W + 2 * Real.pi * |η|) fun t ht => ?_).trans_eq ?_
        · rw [Set.uIoc_of_le (by linarith)] at ht
          exact hlip_g m t ht.1.le ht.2
        · rw [add_sub_cancel_left (m : ℝ) 1, abs_one, mul_one]
    _ = ((Finset.Icc (A - 1) B).card : ℝ) * (8 / W + 2 * Real.pi * |η|) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * W) * (8 / W + 7 * |η|) := by
        apply mul_le_mul
        · rw [Nat.card_Icc]
          have hc : B + 1 - (A - 1) ≤ 2 * F + 2 := by dsimp only [A, B] at hA1 ⊢; omega
          have hcr : ((B + 1 - (A - 1) : ℕ) : ℝ) ≤ 2 * (F : ℝ) + 2 := by exact_mod_cast hc
          linarith
        · nlinarith [abs_nonneg η]
        · positivity
        · positivity
    _ = 32 + 28 * W * |η| := by field_simp [hWpos.ne']; ring

-- Discrete smooth convolution and lower bound
def convΦ (M : ℕ) (W : ℝ) (n : ℕ) : ℝ :=
  ∑ m₁ ∈ winI M W, ∑ m₂ ∈ winI M W,
    if m₁ + m₂ = n then bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * bumpW ((M : ℝ) / 2) W (m₂ : ℝ) else 0

lemma convΦ_ge {M n : ℕ} (hMeven : Even M) {W : ℝ} (hW : 16 ≤ W) (hWM : W + 2 ≤ (M : ℝ) / 2)
    (hn : |(n : ℝ) - (M : ℝ)| ≤ W / 16) :
    (5 / 4 : ℝ) * W - 1 ≤ convΦ M W n := by
  have hWpos : 0 < W := by linarith
  have hMhalf : ((M / 2 : ℕ) : ℝ) = (M : ℝ) / 2 := by
    obtain ⟨k, rfl⟩ := hMeven
    have : (k + k) / 2 = k := by omega
    rw [this]; push_cast; ring
  set L : ℕ := ⌊(5 / 8 : ℝ) * W⌋₊
  have hL_le : (L : ℝ) ≤ (5 / 8 : ℝ) * W := Nat.floor_le (by positivity)
  have hL_gt : (5 / 8 : ℝ) * W - 1 < (L : ℝ) := by
    have := Nat.lt_floor_add_one ((5 / 8 : ℝ) * W); linarith
  have hLF : L ≤ ⌊W⌋₊ := Nat.floor_mono (by linarith)
  have hF_le : (⌊W⌋₊ : ℝ) ≤ W := Nat.floor_le hWpos.le
  have hM2_ge : ⌊W⌋₊ + 2 ≤ M / 2 := by
    have : ((⌊W⌋₊ + 2 : ℕ) : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by rw [hMhalf]; push_cast; linarith
    exact_mod_cast this
  set J : Finset ℕ := Finset.Icc (M / 2 - L) (M / 2 + L)
  have hJsub : J ⊆ winI M W := Finset.Icc_subset_Icc (by omega) (by omega)
  have hinner : ∀ m₁ ∈ J,
      (1 : ℝ) ≤ ∑ m₂ ∈ winI M W,
        if m₁ + m₂ = n then bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * bumpW ((M : ℝ) / 2) W (m₂ : ℝ) else 0 := by
    intro m₁ hm₁
    have hm1_bounds := Finset.mem_Icc.mp hm₁
    have hm1_abs : |(m₁ : ℝ) - (M : ℝ) / 2| ≤ (5 / 8 : ℝ) * W := by
      have h1 : ((M / 2 - L : ℕ) : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm1_bounds.1
      have h2 : (m₁ : ℝ) ≤ ((M / 2 + L : ℕ) : ℝ) := by exact_mod_cast hm1_bounds.2
      rw [Nat.cast_sub (by omega), hMhalf] at h1
      rw [Nat.cast_add, hMhalf] at h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hm1_le_n : m₁ ≤ n := by
      have h1 : (m₁ : ℝ) ≤ (M : ℝ) / 2 + (5 / 8 : ℝ) * W := by linarith [(abs_le.mp hm1_abs).2]
      have h2 : (M : ℝ) - W / 16 ≤ (n : ℝ) := by linarith [(abs_le.mp hn).1]
      have h3 : (m₁ : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast h3
    set m₂ : ℕ := n - m₁
    have hm12 : m₁ + m₂ = n := Nat.add_sub_of_le hm1_le_n
    have hm2_abs : |(m₂ : ℝ) - (M : ℝ) / 2| ≤ (11 / 16 : ℝ) * W := by
      have heq : (m₂ : ℝ) - (M : ℝ) / 2 = ((n : ℝ) - (M : ℝ)) - ((m₁ : ℝ) - (M : ℝ) / 2) := by
        rw [Nat.cast_sub hm1_le_n]; ring
      rw [heq]
      calc |((n : ℝ) - (M : ℝ)) - ((m₁ : ℝ) - (M : ℝ) / 2)|
          ≤ |(n : ℝ) - (M : ℝ)| + |(m₁ : ℝ) - (M : ℝ) / 2| := abs_sub _ _
        _ ≤ W / 16 + (5 / 8 : ℝ) * W := add_le_add hn hm1_abs
        _ = (11 / 16 : ℝ) * W := by ring
    have hm2_mem : m₂ ∈ winI M W := by
      rw [winI, Finset.mem_Icc]
      have hF_gt : W - 1 < (⌊W⌋₊ : ℝ) := by have := Nat.lt_floor_add_one W; linarith
      have h11 : (11 / 16 : ℝ) * W ≤ (⌊W⌋₊ : ℝ) := by linarith
      have hlo : ((M / 2 - ⌊W⌋₊ : ℕ) : ℝ) ≤ (m₂ : ℝ) := by
        rw [Nat.cast_sub (by omega), hMhalf]; linarith [(abs_le.mp hm2_abs).1]
      have hhi : (m₂ : ℝ) ≤ ((M / 2 + ⌊W⌋₊ : ℕ) : ℝ) := by
        rw [Nat.cast_add, hMhalf]; linarith [(abs_le.mp hm2_abs).2]
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    have hb1 : bumpW ((M : ℝ) / 2) W (m₁ : ℝ) = 1 := by
      apply bump_eq_one_of_abs_le
      rw [abs_div, abs_of_pos hWpos, div_le_iff₀ hWpos]; linarith
    have hb2 : bumpW ((M : ℝ) / 2) W (m₂ : ℝ) = 1 := by
      apply bump_eq_one_of_abs_le
      rw [abs_div, abs_of_pos hWpos, div_le_iff₀ hWpos]; linarith
    have hsingle : (1 : ℝ) =
        if m₁ + m₂ = n then bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * bumpW ((M : ℝ) / 2) W (m₂ : ℝ) else 0 := by
      rw [ite_eq_left hm12, hb1, hb2, mul_one]
    rw [hsingle]
    refine Finset.single_le_sum (f := fun k =>
      if m₁ + k = n then bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * bumpW ((M : ℝ) / 2) W (k : ℝ) else 0)
      (fun k _ => ?_) hm2_mem
    split_ifs
    · exact mul_nonneg (bump_nonneg _) (bump_nonneg _)
    · exact le_rfl
  unfold convΦ
  have hge1 : (J.card : ℝ) ≤ ∑ m₁ ∈ winI M W, ∑ m₂ ∈ winI M W,
      if m₁ + m₂ = n then bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * bumpW ((M : ℝ) / 2) W (m₂ : ℝ) else 0 := by
    calc (J.card : ℝ) = ∑ _m₁ ∈ J, (1 : ℝ) := by simp
      _ ≤ ∑ m₁ ∈ J, ∑ m₂ ∈ winI M W,
            if m₁ + m₂ = n then bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * bumpW ((M : ℝ) / 2) W (m₂ : ℝ) else 0 :=
          Finset.sum_le_sum hinner
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hJsub fun m₁ _ _ =>
          Finset.sum_nonneg fun m₂ _ => by
            split_ifs
            · exact mul_nonneg (bump_nonneg _) (bump_nonneg _)
            · exact le_rfl
  have hJcard : (5 / 4 : ℝ) * W - 1 ≤ (J.card : ℝ) := by
    dsimp only [J]
    rw [Nat.card_Icc]
    have hc : M / 2 + L + 1 - (M / 2 - L) = 2 * L + 1 := by omega
    rw [hc]; push_cast; linarith
  linarith

-- =========================================================================
-- Section 2: Two-band bound on the oscillatory zero integral oscInt
-- =========================================================================

def oscInt (x W η : ℝ) (ρ : ℂ) : ℂ :=
  ∫ t in (x - W)..(x + W), (bumpW x W t : ℂ) * phase (η * t) * (t : ℂ) ^ (ρ - 1)

lemma norm_oscInt_trivial {x W η : ℝ} (hx : 16 ≤ x) (hW1 : 1 ≤ W) (hWx : W ≤ x / 4)
    {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ‖oscInt x W η ρ‖ ≤ 4 * W / Real.sqrt x := by
  unfold oscInt
  have hlo : x - W ≤ x + W := by linarith
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hpt : ∀ t ∈ Set.uIoc (x - W) (x + W),
      ‖(bumpW x W t : ℂ) * phase (η * t) * (t : ℂ) ^ (ρ - 1)‖ ≤ 2 / Real.sqrt x := by
    intro t ht
    rw [Set.uIoc_of_le hlo] at ht
    have htpos : 0 < t := by linarith [ht.1]
    have ht4 : x / 4 ≤ t := by linarith [ht.1]
    rw [norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    have hre1 : (ρ - 1).re = -(1 / 2 : ℝ) := by simp [hre]; norm_num
    rw [hre1, Real.rpow_neg htpos.le, ← Real.sqrt_eq_rpow, inv_eq_one_div]
    have hsqt : Real.sqrt x / 2 ≤ Real.sqrt t := by
      calc Real.sqrt x / 2 = Real.sqrt (x / 4) := by
            rw [Real.sqrt_div (by linarith), show Real.sqrt 4 = 2 by norm_num]
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht4
    have hinv : 1 / Real.sqrt t ≤ 2 / Real.sqrt x := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr htpos) hsqx]; linarith
    calc |bumpW x W t| * (1 / Real.sqrt t) ≤ 1 * (2 / Real.sqrt x) :=
          mul_le_mul (abs_bump_le_one _) hinv (by positivity) zero_le_one
      _ = 2 / Real.sqrt x := one_mul _
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq ?_
  rw [show x + W - (x - W) = 2 * W by ring, abs_of_pos (by linarith)]
  ring

set_option maxHeartbeats 1200000 in
/-- Two integrations by parts for off-resonance zeros. -/
lemma norm_oscInt_off_res {x W η : ℝ} (hx : 16 ≤ x) (hW1 : 1 ≤ W) (hWx : W ≤ x / 4)
    {ρ : ℂ} (hre : ρ.re = 1 / 2)
    (hres : 8 * Real.pi * |η| * W ≤ |ρ.im + 2 * Real.pi * η * x|)
    (hΔpos : 0 < |ρ.im + 2 * Real.pi * η * x|) :
    ‖oscInt x W η ρ‖ ≤ 6000 * x * Real.sqrt x / (W * |ρ.im + 2 * Real.pi * η * x| ^ 2) := by
  have hWpos : 0 < W := by linarith
  have hxpos : 0 < x := by linarith
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  set γ : ℝ := ρ.im
  set Δ : ℝ := γ + 2 * Real.pi * η * x
  -- Real amplitude F(t) = bump((t-x)/W) * t^(-1/2), phase φ(t) = 2π η t + γ log t
  let B : ℝ → ℝ := fun t => bump ((t - x) / W)
  let B' : ℝ → ℝ := fun t => bump' ((t - x) / W) / W
  let B'' : ℝ → ℝ := fun t => bump'' ((t - x) / W) / W ^ 2
  let F : ℝ → ℝ := fun t => B t * t ^ (-(1 / 2 : ℝ))
  let F' : ℝ → ℝ := fun t => B' t * t ^ (-(1 / 2 : ℝ)) - (1 / 2) * B t * t ^ (-(3 / 2 : ℝ))
  let F'' : ℝ → ℝ := fun t =>
    B'' t * t ^ (-(1 / 2 : ℝ)) - B' t * t ^ (-(3 / 2 : ℝ)) + (3 / 4) * B t * t ^ (-(5 / 2 : ℝ))
  let φ : ℝ → ℝ := fun t => 2 * Real.pi * η * t + γ * Real.log t
  let φ' : ℝ → ℝ := fun t => 2 * Real.pi * η + γ / t
  let φ'' : ℝ → ℝ := fun t => -(γ / t ^ 2)
  let φ''' : ℝ → ℝ := fun t => 2 * γ / t ^ 3
  -- Helper bounds on [x - W, x + W]
  have hI_pos : ∀ t ∈ Icc (x - W) (x + W), (3 / 4 : ℝ) * x ≤ t ∧ t ≤ (5 / 4 : ℝ) * x := by
    intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hφ'_low : ∀ t ∈ Icc (x - W) (x + W), |Δ| / (2 * x) ≤ |φ' t| := by
    intro t ht
    have ⟨htlo, hthi⟩ := hI_pos t ht
    have htpos : 0 < t := by linarith
    have hmul : t * φ' t = Δ + 2 * Real.pi * η * (t - x) := by
      dsimp only [φ', Δ]; field_simp [htpos.ne']; ring
    have htx : |t - x| ≤ W := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hshift : |2 * Real.pi * η * (t - x)| ≤ |Δ| / 4 := by
      calc |2 * Real.pi * η * (t - x)|
          = 2 * Real.pi * |η| * |t - x| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        _ ≤ 2 * Real.pi * |η| * W := by gcongr
        _ ≤ |Δ| / 4 := by linarith
    have htφ : (3 / 4 : ℝ) * |Δ| ≤ t * |φ' t| := by
      have h1 : |t * φ' t| = t * |φ' t| := by rw [abs_mul, abs_of_pos htpos]
      rw [← h1, hmul]
      have htri := abs_sub_abs_le_abs_sub Δ (-(2 * Real.pi * η * (t - x)))
      rw [sub_neg_eq_add, abs_neg] at htri
      linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg (φ' t)]
  have hφ'_ne : ∀ t ∈ Icc (x - W) (x + W), φ' t ≠ 0 := by
    intro t ht h0
    have := hφ'_low t ht
    rw [h0, abs_zero] at this
    have : (0 : ℝ) < |Δ| / (2 * x) := by positivity
    linarith
  -- Derivatives on [x - W, x + W]
  have hB : ∀ t, HasDerivAt B (B' t) t := by
    intro t
    have hlin : HasDerivAt (fun u : ℝ => (u - x) / W) (1 / W) t := by
      simpa using ((hasDerivAt_id t).sub_const x).div_const W
    have hc := (hasDerivAt_bump ((t - x) / W)).comp t hlin
    rw [Function.comp_def] at hc
    exact hc.congr_deriv (by dsimp only [B']; ring)
  have hB' : ∀ t, HasDerivAt B' (B'' t) t := by
    intro t
    have hlin : HasDerivAt (fun u : ℝ => (u - x) / W) (1 / W) t := by
      simpa using ((hasDerivAt_id t).sub_const x).div_const W
    have hc := ((hasDerivAt_bump' ((t - x) / W)).comp t hlin).div_const W
    rw [Function.comp_def] at hc
    exact hc.congr_deriv (by dsimp only [B'']; ring)
  have hF : ∀ t ∈ Icc (x - W) (x + W), HasDerivAt F (F' t) t := by
    intro t ht
    have htpos : 0 < t := by linarith [(hI_pos t ht).1]
    have hp : HasDerivAt (fun u : ℝ => u ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl htpos.ne')
    exact ((hB t).mul hp).congr_deriv (by
      dsimp only [F']; rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring)
  have hF' : ∀ t ∈ Icc (x - W) (x + W), HasDerivAt F' (F'' t) t := by
    intro t ht
    have htpos : 0 < t := by linarith [(hI_pos t ht).1]
    have hp1 : HasDerivAt (fun u : ℝ => u ^ (-(1 / 2 : ℝ)))
        (-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) t :=
      (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl htpos.ne')).congr_deriv (by
        rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num])
    have hp2 : HasDerivAt (fun u : ℝ => u ^ (-(3 / 2 : ℝ)))
        (-(3 / 2 : ℝ) * t ^ (-(5 / 2 : ℝ))) t :=
      (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl htpos.ne')).congr_deriv (by
        rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num])
    exact (((hB' t).mul hp1).sub (((hB t).const_mul (1 / 2 : ℝ)).mul hp2)).congr_deriv (by
      dsimp only [F'']; ring)
  have hφ : ∀ t ∈ Icc (x - W) (x + W), HasDerivAt φ (φ' t) t := by
    intro t ht
    have htpos : 0 < t := by linarith [(hI_pos t ht).1]
    have h1 : HasDerivAt (fun u : ℝ => 2 * Real.pi * η * u) (2 * Real.pi * η) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * η)
    have h2 : HasDerivAt (fun u : ℝ => γ * Real.log u) (γ / t) t :=
      ((Real.hasDerivAt_log htpos.ne').const_mul γ).congr_deriv (by ring)
    exact h1.add h2
  have hφ' : ∀ t ∈ Icc (x - W) (x + W), HasDerivAt φ' (φ'' t) t := by
    intro t ht
    have htpos : 0 < t := by linarith [(hI_pos t ht).1]
    have hinv : HasDerivAt (fun u : ℝ => u⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv htpos.ne'
    have h2 : HasDerivAt (fun u : ℝ => γ / u) (-(γ / t ^ 2)) t := by
      refine HasDerivAt.congr_deriv (hinv.const_mul γ) ?_
      ring
    refine HasDerivAt.congr_deriv ((hasDerivAt_const t (2 * Real.pi * η)).add h2) ?_
    dsimp only [φ'']; ring
  have hφ'' : ∀ t ∈ Icc (x - W) (x + W), HasDerivAt φ'' (φ''' t) t := by
    intro t ht
    have htpos : 0 < t := by linarith [(hI_pos t ht).1]
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hinv : HasDerivAt (fun u : ℝ => (u ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t :=
      hsq.inv (pow_ne_zero 2 htpos.ne')
    have h : HasDerivAt (fun u : ℝ => -(γ * (u ^ 2)⁻¹)) (φ''' t) t := by
      refine HasDerivAt.congr_deriv (hinv.const_mul γ).neg ?_
      dsimp only [φ''']; field_simp [htpos.ne']
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
    dsimp only [φ'']; ring
  -- Rewrite oscInt in terms of F and exp(I * φ)
  let E : ℝ → ℂ := fun t => Complex.exp (Complex.I * (φ t : ℂ))
  have hosc_eq : oscInt x W η ρ = ∫ t in (x - W)..(x + W), (F t : ℂ) * E t := by
    unfold oscInt
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    have htpos : 0 < t := by linarith [(hI_pos t ht).1]
    have hcp : (t : ℂ) ^ (ρ - 1) = ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((γ * Real.log t : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr htpos.ne'),
        ← Complex.ofReal_log htpos.le,
        Real.rpow_def_of_pos htpos, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      have hρ : ρ - 1 = (-(1 / 2 : ℝ) : ℂ) + (γ : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hre, γ]; norm_num
      rw [hρ]; push_cast; ring
    rw [hcp]
    dsimp only [F, B, bumpW, E, φ, phase]
    have he1 : (((bump ((t - x) / W) * t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
        (bump ((t - x) / W) : ℂ) * ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := Complex.ofReal_mul _ _
    rw [he1]
    set cB : ℂ := (bump ((t - x) / W) : ℂ)
    set cT : ℂ := ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
    calc cB * Complex.exp (((2 * Real.pi * (η * t) : ℝ) : ℂ) * Complex.I) *
          (cT * Complex.exp (Complex.I * ((γ * Real.log t : ℝ) : ℂ)))
        = cB * cT *
            (Complex.exp (((2 * Real.pi * (η * t) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (Complex.I * ((γ * Real.log t : ℝ) : ℂ))) := by ring
      _ = cB * cT * Complex.exp (Complex.I * ((2 * Real.pi * η * t + γ * Real.log t : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 2; push_cast; ring
  -- Derivative of E(t): E'(t) = I * φ'(t) * E(t)
  have hE : ∀ t ∈ Icc (x - W) (x + W), HasDerivAt E (Complex.I * (φ' t : ℂ) * E t) t := by
    intro t ht
    have hc : HasDerivAt (fun u : ℝ => (φ u : ℂ)) (φ' t : ℂ) t := (hφ t ht).ofReal_comp
    have hm : HasDerivAt (fun u : ℝ => Complex.I * (φ u : ℂ)) (Complex.I * (φ' t : ℂ)) t :=
      hc.const_mul Complex.I
    simpa [E, mul_comm, mul_left_comm, mul_assoc] using hm.cexp
  -- Define G1 = (F / φ')' and G2 = (G1 / φ')'
  let G1 : ℝ → ℝ := fun t => F' t / φ' t - F t * φ'' t / (φ' t) ^ 2
  let G2 : ℝ → ℝ := fun t =>
    F'' t / (φ' t) ^ 2 - 3 * F' t * φ'' t / (φ' t) ^ 3 -
    F t * φ''' t / (φ' t) ^ 3 + 3 * F t * (φ'' t) ^ 2 / (φ' t) ^ 4
  have hG1_deriv : ∀ t ∈ Icc (x - W) (x + W), HasDerivAt (fun u => F u / φ' u) (G1 t) t := by
    intro t ht
    exact ((hF t ht).div (hφ' t ht) (hφ'_ne t ht)).congr_deriv (by
      dsimp only [G1]; field_simp [hφ'_ne t ht])
  have hG2_deriv : ∀ t ∈ Icc (x - W) (x + W), HasDerivAt (fun u => G1 u / φ' u) (G2 t) t := by
    intro t ht
    have hne := hφ'_ne t ht
    have hG1 : HasDerivAt G1
        (F'' t / φ' t - 2 * F' t * φ'' t / (φ' t) ^ 2 - F t * φ''' t / (φ' t) ^ 2 +
          2 * F t * (φ'' t) ^ 2 / (φ' t) ^ 3) t := by
      have ha := (hF' t ht).div (hφ' t ht) hne
      have hb_num := (hF t ht).mul (hφ'' t ht)
      have hb_den := (hφ' t ht).pow 2
      have hb := hb_num.div hb_den (pow_ne_zero 2 hne)
      refine HasDerivAt.congr_deriv (ha.sub hb) ?_
      simp only [Pi.pow_apply, Pi.mul_apply]
      field_simp [hne]; ring
    refine HasDerivAt.congr_deriv (hG1.div (hφ' t ht) hne) ?_
    dsimp only [G2, G1]; field_simp [hne]; ring
  -- Boundary vanishing of F and G1 at x - W and x + W
  have hB_end : B (x - W) = 0 ∧ B (x + W) = 0 := by
    dsimp only [B]
    rw [show (x - W - x) / W = -1 by field_simp [hWpos.ne']; ring,
      show (x + W - x) / W = 1 by field_simp [hWpos.ne']; ring]
    exact ⟨bump_eq_zero_of_abs_ge (by norm_num), bump_eq_zero_of_abs_ge (by norm_num)⟩
  have hB'_end : B' (x - W) = 0 ∧ B' (x + W) = 0 := by
    dsimp only [B']
    rw [show (x - W - x) / W = -1 by field_simp [hWpos.ne']; ring,
      show (x + W - x) / W = 1 by field_simp [hWpos.ne']; ring,
      bump'_eq_zero_of_abs_ge (by norm_num), bump'_eq_zero_of_abs_ge (by norm_num)]
    simp
  have hF_end : F (x - W) = 0 ∧ F (x + W) = 0 := by
    dsimp only [F]; rw [hB_end.1, hB_end.2]; simp
  have hF'_end : F' (x - W) = 0 ∧ F' (x + W) = 0 := by
    dsimp only [F']; rw [hB_end.1, hB_end.2, hB'_end.1, hB'_end.2]; simp
  have hG1_end : G1 (x - W) = 0 ∧ G1 (x + W) = 0 := by
    dsimp only [G1]; rw [hF_end.1, hF_end.2, hF'_end.1, hF'_end.2]; simp
  -- Continuity on [x - W, x + W]
  have hcont_B : ContinuousOn B (Icc (x - W) (x + W)) :=
    (continuous_bump.comp (by fun_prop)).continuousOn
  have hcont_B' : ContinuousOn B' (Icc (x - W) (x + W)) :=
    ((continuous_bump'.comp (by fun_prop)).div_const W).continuousOn
  have hcont_B'' : ContinuousOn B'' (Icc (x - W) (x + W)) :=
    ((continuous_bump''.comp (by fun_prop)).div_const (W ^ 2)).continuousOn
  have hcont_F : ContinuousOn F (Icc (x - W) (x + W)) :=
    fun t ht => (hF t ht).continuousAt.continuousWithinAt
  have hcont_F' : ContinuousOn F' (Icc (x - W) (x + W)) :=
    fun t ht => (hF' t ht).continuousAt.continuousWithinAt
  have hcont_F'' : ContinuousOn F'' (Icc (x - W) (x + W)) := by
    have hr : ∀ p : ℝ, ContinuousOn (fun t : ℝ => t ^ p) (Icc (x - W) (x + W)) := fun p t ht =>
      (Real.continuousAt_rpow_const t p (Or.inl (by linarith [(hI_pos t ht).1]))).continuousWithinAt
    exact ((hcont_B''.mul (hr _)).sub (hcont_B'.mul (hr _))).add
      ((continuousOn_const.mul hcont_B).mul (hr _))
  have hcont_φ' : ContinuousOn φ' (Icc (x - W) (x + W)) :=
    fun t ht => (hφ' t ht).continuousAt.continuousWithinAt
  have hcont_φ'' : ContinuousOn φ'' (Icc (x - W) (x + W)) :=
    fun t ht => (hφ'' t ht).continuousAt.continuousWithinAt
  have hcont_φ''' : ContinuousOn φ''' (Icc (x - W) (x + W)) := fun t ht =>
    (ContinuousAt.div continuousAt_const (continuousAt_id.pow 3)
      (pow_ne_zero 3 (ne_of_gt (show (0 : ℝ) < t by linarith [(hI_pos t ht).1])))).continuousWithinAt
  have hcont_E : ContinuousOn E (Icc (x - W) (x + W)) :=
    fun t ht => (hE t ht).continuousAt.continuousWithinAt
  have hcont_G1 : ContinuousOn G1 (Icc (x - W) (x + W)) :=
    (hcont_F'.div hcont_φ' hφ'_ne).sub
      ((hcont_F.mul hcont_φ'').div (hcont_φ'.pow 2) fun t ht => pow_ne_zero 2 (hφ'_ne t ht))
  have hcont_G2 : ContinuousOn G2 (Icc (x - W) (x + W)) :=
    (((hcont_F''.div (hcont_φ'.pow 2) fun t ht => pow_ne_zero 2 (hφ'_ne t ht)).sub
      (((continuousOn_const.mul hcont_F').mul hcont_φ'').div (hcont_φ'.pow 3) fun t ht =>
        pow_ne_zero 3 (hφ'_ne t ht))).sub
      ((hcont_F.mul hcont_φ''').div (hcont_φ'.pow 3) fun t ht =>
        pow_ne_zero 3 (hφ'_ne t ht))).add
      (((continuousOn_const.mul hcont_F).mul (hcont_φ''.pow 2)).div (hcont_φ'.pow 4) fun t ht =>
        pow_ne_zero 4 (hφ'_ne t ht))
  -- First integration by parts: ∫ F * E = I * ∫ G1 * E
  have hIBP1 : (∫ t in (x - W)..(x + W), (F t : ℂ) * E t) =
      Complex.I * ∫ t in (x - W)..(x + W), (G1 t : ℂ) * E t := by
    have hmul : Complex.I * (∫ t in (x - W)..(x + W), (F t : ℂ) * E t) =
        ∫ t in (x - W)..(x + W), ((F t / φ' t : ℝ) : ℂ) * (Complex.I * (φ' t : ℂ) * E t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      have hne : (φ' t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ'_ne t ht)
      push_cast; field_simp [hne]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t => ((F t / φ' t : ℝ) : ℂ)) (u' := fun t => (G1 t : ℂ))
      (v := E) (v' := fun t => Complex.I * (φ' t : ℂ) * E t)
      (a := x - W) (b := x + W)
      (fun t ht => by rw [Set.uIcc_of_le (by linarith)] at ht; exact (hG1_deriv t ht).ofReal_comp)
      (fun t ht => by rw [Set.uIcc_of_le (by linarith)] at ht; exact hE t ht)
      ((Complex.continuous_ofReal.comp_continuousOn hcont_G1).intervalIntegrable_of_Icc (by linarith))
      (((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcont_φ')).mul
        hcont_E).intervalIntegrable_of_Icc (by linarith))
    rw [hF_end.1, hF_end.2] at hibp
    simp only [zero_div, Complex.ofReal_zero, zero_mul, sub_self, zero_sub] at hibp
    rw [hibp] at hmul
    have hI2 : (∫ t in (x - W)..(x + W), (F t : ℂ) * E t) =
        (-Complex.I) * (Complex.I * ∫ t in (x - W)..(x + W), (F t : ℂ) * E t) := by
      rw [← mul_assoc]; simp
    rw [hI2, hmul]; ring
  -- Second integration by parts: ∫ G1 * E = I * ∫ G2 * E
  have hIBP2 : (∫ t in (x - W)..(x + W), (G1 t : ℂ) * E t) =
      Complex.I * ∫ t in (x - W)..(x + W), (G2 t : ℂ) * E t := by
    have hmul : Complex.I * (∫ t in (x - W)..(x + W), (G1 t : ℂ) * E t) =
        ∫ t in (x - W)..(x + W), ((G1 t / φ' t : ℝ) : ℂ) * (Complex.I * (φ' t : ℂ) * E t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      have hne : (φ' t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ'_ne t ht)
      push_cast; field_simp [hne]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t => ((G1 t / φ' t : ℝ) : ℂ)) (u' := fun t => (G2 t : ℂ))
      (v := E) (v' := fun t => Complex.I * (φ' t : ℂ) * E t)
      (a := x - W) (b := x + W)
      (fun t ht => by rw [Set.uIcc_of_le (by linarith)] at ht; exact (hG2_deriv t ht).ofReal_comp)
      (fun t ht => by rw [Set.uIcc_of_le (by linarith)] at ht; exact hE t ht)
      ((Complex.continuous_ofReal.comp_continuousOn hcont_G2).intervalIntegrable_of_Icc (by linarith))
      (((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcont_φ')).mul
        hcont_E).intervalIntegrable_of_Icc (by linarith))
    rw [hG1_end.1, hG1_end.2] at hibp
    simp only [zero_div, Complex.ofReal_zero, zero_mul, sub_self, zero_sub] at hibp
    rw [hibp] at hmul
    have hI2 : (∫ t in (x - W)..(x + W), (G1 t : ℂ) * E t) =
        (-Complex.I) * (Complex.I * ∫ t in (x - W)..(x + W), (G1 t : ℂ) * E t) := by
      rw [← mul_assoc]; simp
    rw [hI2, hmul]; ring
  -- Pointwise bound on |G2 t| for t ∈ [x - W, x + W]
  have hG2_bd : ∀ t ∈ Icc (x - W) (x + W),
      |G2 t| ≤ 3000 * x * Real.sqrt x / (W ^ 2 * |Δ| ^ 2) := by
    intro t ht
    have ⟨htlo, hthi⟩ := hI_pos t ht
    have htpos : 0 < t := by linarith
    have hsqt_ge : Real.sqrt x / 2 ≤ Real.sqrt t := by
      calc Real.sqrt x / 2 = Real.sqrt (x / 4) := by
            rw [Real.sqrt_div hxpos.le, show Real.sqrt 4 = 2 by norm_num]
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (by linarith)
    have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
    have htm12 : t ^ (-(1 / 2 : ℝ)) ≤ 2 / Real.sqrt x := by
      rw [Real.rpow_neg htpos.le, ← Real.sqrt_eq_rpow, inv_eq_one_div,
        div_le_div_iff₀ hsqt_pos hsqx]
      linarith
    have htm32 : t ^ (-(3 / 2 : ℝ)) ≤ 4 / (x * Real.sqrt x) := by
      have he : t ^ (-(3 / 2 : ℝ)) = t ^ (-(1 / 2 : ℝ)) / t := by
        rw [div_eq_mul_inv (t ^ (-(1 / 2 : ℝ))) t, ← Real.rpow_neg_one t, ← Real.rpow_add htpos]
        congr 1; norm_num
      rw [he]
      calc t ^ (-(1 / 2 : ℝ)) / t ≤ (2 / Real.sqrt x) / ((3 / 4) * x) :=
            div_le_div₀ (by positivity) htm12 (by positivity) htlo
        _ ≤ 4 / (x * Real.sqrt x) := by
            rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_pos hxpos hsqx]
    have htm52 : t ^ (-(5 / 2 : ℝ)) ≤ 8 / (x ^ 2 * Real.sqrt x) := by
      have he : t ^ (-(5 / 2 : ℝ)) = t ^ (-(3 / 2 : ℝ)) / t := by
        rw [div_eq_mul_inv (t ^ (-(3 / 2 : ℝ))) t, ← Real.rpow_neg_one t, ← Real.rpow_add htpos]
        congr 1; norm_num
      rw [he]
      calc t ^ (-(3 / 2 : ℝ)) / t ≤ (4 / (x * Real.sqrt x)) / ((3 / 4) * x) :=
            div_le_div₀ (by positivity) htm32 (by positivity) htlo
        _ ≤ 8 / (x ^ 2 * Real.sqrt x) := by
            rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [mul_pos (pow_pos hxpos 2) hsqx]
    have hF_bd : |F t| ≤ 2 / Real.sqrt x := by
      dsimp only [F]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos htpos _)]
      calc |B t| * t ^ (-(1 / 2 : ℝ)) ≤ 1 * (2 / Real.sqrt x) :=
            mul_le_mul (abs_bump_le_one _) htm12 (by positivity) zero_le_one
        _ = 2 / Real.sqrt x := one_mul _
    have hF'_bd : |F' t| ≤ 18 / (W * Real.sqrt x) := by
      dsimp only [F', B']
      refine (abs_sub _ _).trans ?_
      have h1 : |bump' ((t - x) / W) / W * t ^ (-(1 / 2 : ℝ))| ≤ 16 / (W * Real.sqrt x) := by
        rw [abs_mul, abs_div, abs_of_pos hWpos, abs_of_pos (Real.rpow_pos_of_pos htpos _)]
        calc |bump' ((t - x) / W)| / W * t ^ (-(1 / 2 : ℝ))
            ≤ (8 / W) * (2 / Real.sqrt x) :=
              mul_le_mul (div_le_div_of_nonneg_right (abs_bump'_le _) hWpos.le) htm12
                (by positivity) (by positivity)
          _ = 16 / (W * Real.sqrt x) := by ring
      have h2 : |1 / 2 * B t * t ^ (-(3 / 2 : ℝ))| ≤ 2 / (W * Real.sqrt x) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (Real.rpow_pos_of_pos htpos _)]
        have hWx' : 1 / x ≤ 1 / W := one_div_le_one_div_of_le hWpos (by linarith)
        calc 1 / 2 * |B t| * t ^ (-(3 / 2 : ℝ))
            ≤ 1 / 2 * 1 * (4 / (x * Real.sqrt x)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (abs_bump_le_one _) (by positivity))
                htm32 (by positivity) (by positivity)
          _ = 2 / Real.sqrt x * (1 / x) := by ring
          _ ≤ 2 / Real.sqrt x * (1 / W) := mul_le_mul_of_nonneg_left hWx' (by positivity)
          _ = 2 / (W * Real.sqrt x) := by ring
      linarith [show 16 / (W * Real.sqrt x) + 2 / (W * Real.sqrt x) = 18 / (W * Real.sqrt x) by ring]
    have hF''_bd : |F'' t| ≤ 500 / (W ^ 2 * Real.sqrt x) := by
      dsimp only [F'', B'', B']
      refine (abs_add_le _ _).trans ?_
      have hsub := abs_sub (bump'' ((t - x) / W) / W ^ 2 * t ^ (-(1 / 2 : ℝ)))
        (bump' ((t - x) / W) / W * t ^ (-(3 / 2 : ℝ)))
      have h1 : |bump'' ((t - x) / W) / W ^ 2 * t ^ (-(1 / 2 : ℝ))| ≤ 480 / (W ^ 2 * Real.sqrt x) := by
        rw [abs_mul, abs_div, abs_of_pos (pow_pos hWpos 2), abs_of_pos (Real.rpow_pos_of_pos htpos _)]
        calc |bump'' ((t - x) / W)| / W ^ 2 * t ^ (-(1 / 2 : ℝ))
            ≤ (240 / W ^ 2) * (2 / Real.sqrt x) :=
              mul_le_mul (div_le_div_of_nonneg_right (abs_bump''_le _) (by positivity)) htm12
                (by positivity) (by positivity)
          _ = 480 / (W ^ 2 * Real.sqrt x) := by ring
      have h2 : |bump' ((t - x) / W) / W * t ^ (-(3 / 2 : ℝ))| ≤ 16 / (W ^ 2 * Real.sqrt x) := by
        rw [abs_mul, abs_div, abs_of_pos hWpos, abs_of_pos (Real.rpow_pos_of_pos htpos _)]
        have hWx' : 2 / x ≤ 1 / W := by rw [div_le_div_iff₀ hxpos hWpos]; linarith
        calc |bump' ((t - x) / W)| / W * t ^ (-(3 / 2 : ℝ))
            ≤ (8 / W) * (4 / (x * Real.sqrt x)) :=
              mul_le_mul (div_le_div_of_nonneg_right (abs_bump'_le _) hWpos.le) htm32
                (by positivity) (by positivity)
          _ = 16 / (W * Real.sqrt x) * (2 / x) := by ring
          _ ≤ 16 / (W * Real.sqrt x) * (1 / W) := mul_le_mul_of_nonneg_left hWx' (by positivity)
          _ = 16 / (W ^ 2 * Real.sqrt x) := by ring
      have h3 : |3 / 4 * B t * t ^ (-(5 / 2 : ℝ))| ≤ 4 / (W ^ 2 * Real.sqrt x) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
          abs_of_pos (Real.rpow_pos_of_pos htpos _)]
        have hW2 : 6 / x ^ 2 ≤ 4 / W ^ 2 := by
          rw [div_le_div_iff₀ (pow_pos hxpos 2) (pow_pos hWpos 2)]; nlinarith
        calc 3 / 4 * |B t| * t ^ (-(5 / 2 : ℝ))
            ≤ 3 / 4 * 1 * (8 / (x ^ 2 * Real.sqrt x)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (abs_bump_le_one _) (by positivity))
                htm52 (by positivity) (by positivity)
          _ = (6 / x ^ 2) / Real.sqrt x := by ring
          _ ≤ (4 / W ^ 2) / Real.sqrt x := div_le_div_of_nonneg_right hW2 hsqx.le
          _ = 4 / (W ^ 2 * Real.sqrt x) := by ring
      linarith [show 480 / (W ^ 2 * Real.sqrt x) + 16 / (W ^ 2 * Real.sqrt x) +
        4 / (W ^ 2 * Real.sqrt x) = 500 / (W ^ 2 * Real.sqrt x) by ring]
    -- Ratio bounds |φ''|/|φ'| ≤ 2/W and |φ'''|/|φ'| ≤ 2/W^2
    have hγ : |γ| ≤ |Δ| + 2 * Real.pi * |η| * x := by
      have heq : γ = Δ - 2 * Real.pi * η * x := by dsimp only [Δ]; ring
      rw [heq]
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos hxpos]
    have hφ'pos : 0 < |φ' t| := lt_of_lt_of_le (by positivity) (hφ'_low t ht)
    have hinv_φ' : 1 / |φ' t| ≤ 2 * x / |Δ| := by
      rw [div_le_div_iff₀ hφ'pos hΔpos, one_mul]
      have := hφ'_low t ht
      rwa [div_le_iff₀ (by positivity), mul_comm] at this
    have hrat1 : |φ'' t| / |φ' t| ≤ 2 / W := by
      have hnum : |φ'' t| ≤ 2 * (|Δ| + 2 * Real.pi * |η| * x) / x ^ 2 := by
        dsimp only [φ'']
        rw [abs_neg, abs_div, abs_of_pos (pow_pos htpos 2)]
        have ht2 : (1 / 2 : ℝ) * x ^ 2 ≤ t ^ 2 := by nlinarith
        calc |γ| / t ^ 2 ≤ (|Δ| + 2 * Real.pi * |η| * x) / ((1 / 2) * x ^ 2) :=
              div_le_div₀ (by positivity) hγ (by positivity) ht2
          _ = 2 * (|Δ| + 2 * Real.pi * |η| * x) / x ^ 2 := by ring
      calc |φ'' t| / |φ' t| = |φ'' t| * (1 / |φ' t|) := by ring
        _ ≤ (2 * (|Δ| + 2 * Real.pi * |η| * x) / x ^ 2) * (2 * x / |Δ|) :=
            mul_le_mul hnum hinv_φ' (by positivity) (by positivity)
        _ = 4 / x + 8 * Real.pi * |η| / |Δ| := by field_simp [hxpos.ne', hΔpos.ne']; ring
        _ ≤ 1 / W + 1 / W := by
            apply add_le_add
            · rw [div_le_div_iff₀ hxpos hWpos]; linarith
            · rw [div_le_div_iff₀ hΔpos hWpos]; linarith
        _ = 2 / W := by ring
    have hrat2 : |φ''' t| / |φ' t| ≤ 2 / W ^ 2 := by
      have heq : |φ''' t| = (2 / t) * |φ'' t| := by
        dsimp only [φ''', φ'']
        rw [abs_neg, abs_div, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (pow_pos htpos 3), abs_of_pos (pow_pos htpos 2)]
        field_simp [htpos.ne']
      rw [heq, mul_div_assoc]
      have h2t : 2 / t ≤ 1 / W := by rw [div_le_div_iff₀ htpos hWpos]; linarith
      calc (2 / t) * (|φ'' t| / |φ' t|) ≤ (1 / W) * (2 / W) :=
            mul_le_mul h2t hrat1 (by positivity) (by positivity)
        _ = 2 / W ^ 2 := by ring
    -- Combine the 4 terms of G2
    have hinv2 : 1 / |φ' t| ^ 2 ≤ 4 * x ^ 2 / |Δ| ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hinv_φ' 2
      simpa only [div_pow, one_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using this
    dsimp only [G2]
    have htri : |F'' t / (φ' t) ^ 2 - 3 * F' t * φ'' t / (φ' t) ^ 3 -
        F t * φ''' t / (φ' t) ^ 3 + 3 * F t * (φ'' t) ^ 2 / (φ' t) ^ 4| ≤
        |F'' t| / |φ' t| ^ 2 + 3 * |F' t| * (|φ'' t| / |φ' t|) / |φ' t| ^ 2 +
        |F t| * (|φ''' t| / |φ' t|) / |φ' t| ^ 2 +
        3 * |F t| * (|φ'' t| / |φ' t|) ^ 2 / |φ' t| ^ 2 := by
      have ha1 := abs_add_le
        (F'' t / (φ' t) ^ 2 - 3 * F' t * φ'' t / (φ' t) ^ 3 - F t * φ''' t / (φ' t) ^ 3)
        (3 * F t * (φ'' t) ^ 2 / (φ' t) ^ 4)
      have ha2 := abs_sub (F'' t / (φ' t) ^ 2 - 3 * F' t * φ'' t / (φ' t) ^ 3)
        (F t * φ''' t / (φ' t) ^ 3)
      have ha3 := abs_sub (F'' t / (φ' t) ^ 2) (3 * F' t * φ'' t / (φ' t) ^ 3)
      have e1 : |F'' t / (φ' t) ^ 2| = |F'' t| / |φ' t| ^ 2 := by rw [abs_div, abs_pow]
      have e2 : |3 * F' t * φ'' t / (φ' t) ^ 3| = 3 * |F' t| * (|φ'' t| / |φ' t|) / |φ' t| ^ 2 := by
        rw [abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        field_simp [hφ'pos.ne']
      have e3 : |F t * φ''' t / (φ' t) ^ 3| = |F t| * (|φ''' t| / |φ' t|) / |φ' t| ^ 2 := by
        rw [abs_div, abs_mul, abs_pow]; field_simp [hφ'pos.ne']
      have e4 : |3 * F t * (φ'' t) ^ 2 / (φ' t) ^ 4| =
          3 * |F t| * (|φ'' t| / |φ' t|) ^ 2 / |φ' t| ^ 2 := by
        rw [abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        field_simp [hφ'pos.ne']
      linarith
    have hsum_num : |F'' t| + 3 * |F' t| * (|φ'' t| / |φ' t|) +
        |F t| * (|φ''' t| / |φ' t|) + 3 * |F t| * (|φ'' t| / |φ' t|) ^ 2 ≤
        636 / (W ^ 2 * Real.sqrt x) := by
      have p2 : 3 * |F' t| * (|φ'' t| / |φ' t|) ≤ 108 / (W ^ 2 * Real.sqrt x) := by
        calc 3 * |F' t| * (|φ'' t| / |φ' t|)
            ≤ 3 * (18 / (W * Real.sqrt x)) * (2 / W) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hF'_bd (by positivity)) hrat1
                (by positivity) (by positivity)
          _ = 108 / (W ^ 2 * Real.sqrt x) := by ring
      have p3 : |F t| * (|φ''' t| / |φ' t|) ≤ 4 / (W ^ 2 * Real.sqrt x) := by
        calc |F t| * (|φ''' t| / |φ' t|)
            ≤ (2 / Real.sqrt x) * (2 / W ^ 2) :=
              mul_le_mul hF_bd hrat2 (by positivity) (by positivity)
          _ = 4 / (W ^ 2 * Real.sqrt x) := by ring
      have p4 : 3 * |F t| * (|φ'' t| / |φ' t|) ^ 2 ≤ 24 / (W ^ 2 * Real.sqrt x) := by
        have hsq : (|φ'' t| / |φ' t|) ^ 2 ≤ (2 / W) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hrat1 2
        calc 3 * |F t| * (|φ'' t| / |φ' t|) ^ 2
            ≤ 3 * (2 / Real.sqrt x) * (2 / W) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hF_bd (by positivity)) hsq
                (by positivity) (by positivity)
          _ = 24 / (W ^ 2 * Real.sqrt x) := by ring
      linarith [show 500 / (W ^ 2 * Real.sqrt x) + 108 / (W ^ 2 * Real.sqrt x) +
        4 / (W ^ 2 * Real.sqrt x) + 24 / (W ^ 2 * Real.sqrt x) =
        636 / (W ^ 2 * Real.sqrt x) by ring]
    have hcomb : |F'' t| / |φ' t| ^ 2 + 3 * |F' t| * (|φ'' t| / |φ' t|) / |φ' t| ^ 2 +
        |F t| * (|φ''' t| / |φ' t|) / |φ' t| ^ 2 +
        3 * |F t| * (|φ'' t| / |φ' t|) ^ 2 / |φ' t| ^ 2 =
        (|F'' t| + 3 * |F' t| * (|φ'' t| / |φ' t|) +
          |F t| * (|φ''' t| / |φ' t|) + 3 * |F t| * (|φ'' t| / |φ' t|) ^ 2) *
          (1 / |φ' t| ^ 2) := by ring
    calc |G2 t| ≤ _ := htri
      _ = _ := hcomb
      _ ≤ (636 / (W ^ 2 * Real.sqrt x)) * (4 * x ^ 2 / |Δ| ^ 2) :=
          mul_le_mul hsum_num hinv2 (by positivity) (by positivity)
      _ = 2544 * x * Real.sqrt x / (W ^ 2 * |Δ| ^ 2) := by
          have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
          field_simp [hWpos.ne', hsqx.ne', hΔpos.ne']
          nlinarith [hsq]
      _ ≤ 3000 * x * Real.sqrt x / (W ^ 2 * |Δ| ^ 2) := by gcongr; norm_num
  -- Conclude from double IBP
  rw [hosc_eq, hIBP1, hIBP2, ← mul_assoc, Complex.I_mul_I, neg_one_mul, norm_neg]
  have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const (a := x - W) (b := x + W)
    (f := fun t => (G2 t : ℂ) * E t) (C := 3000 * x * Real.sqrt x / (W ^ 2 * |Δ| ^ 2)) fun t ht => by
      rw [Set.uIoc_of_le (by linarith)] at ht
      have hE1 : ‖E t‖ = 1 := by
        dsimp only [E]
        rw [mul_comm Complex.I]
        exact Complex.norm_exp_ofReal_mul_I (φ t)
      rw [norm_mul, hE1, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hG2_bd t ⟨ht.1.le, ht.2⟩
  refine hint_bd.trans_eq ?_
  rw [show x + W - (x - W) = 2 * W by ring, abs_of_pos (show (0 : ℝ) < 2 * W by linarith)]
  field_simp [hWpos.ne', hΔpos.ne']; ring

/-- Elementary telescoping sum bound: ∑_{m = N+1}^{K} 1/m^2 ≤ 1/N. -/
lemma sum_inv_sq_tail (N K : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc (N + 1) K, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  rcases lt_or_ge K (N + 1) with hlt | hge
  · have hemp : Finset.Icc (N + 1) K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity
  · have hstep : ∀ m ∈ Finset.Icc (N + 1) K,
        (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      have hm2 : 2 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hmp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hm1p : (0 : ℝ) < (m - 1 : ℕ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hsub] at hm1p ⊢
      rw [div_sub_div _ _ hm1p.ne' hmp.ne', one_mul, mul_one, show (m : ℝ) - ((m : ℝ) - 1) = 1 by ring]
      exact one_div_le_one_div_of_le (mul_pos hm1p hmp) (by nlinarith)
    calc ∑ m ∈ Finset.Icc (N + 1) K, (1 : ℝ) / ((m : ℝ) ^ 2)
        ≤ ∑ m ∈ Finset.Icc (N + 1) K, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 1 / (N : ℝ) - 1 / (K : ℝ) := by
          obtain ⟨d, rfl⟩ : ∃ d, K = N + 1 + d := ⟨K - (N + 1), by omega⟩
          induction d with
          | zero =>
            simp only [add_zero, Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel]
          | succ d ih =>
            have hsp : Finset.Icc (N + 1) (N + 1 + (d + 1)) =
                insert (N + 1 + (d + 1)) (Finset.Icc (N + 1) (N + 1 + d)) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih (by omega)
              (fun m hm => hstep m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
                by have := (Finset.mem_Icc.mp hm).2; omega⟩))]
            have h1 : N + 1 + (d + 1) - 1 = N + 1 + d := by omega
            rw [h1]; ring
      _ ≤ 1 / (N : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity]

/-- Sum of m_ρ * ‖mellin δ ρ‖ * ‖oscInt x W η ρ‖ over all zeros ρ ∈ Z in |Im ρ| ≤ T. -/
lemma sum_zero_oscInt_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {x W η δ T : ℝ} (hx : 16 ≤ x) (hW1 : 1 ≤ W) (hWx : W ≤ x / 4)
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hT : 2 ≤ T) (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, ρ.re = 1 / 2 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0) :
    ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) * ‖mellin δ ρ‖ * ‖oscInt x W η ρ‖ ≤
      120000 * Real.sqrt x * (1 + 2 * Real.pi * |η| * W ^ 2 / x) *
        (zetaLowZeroConst + 5 * Real.log (96 * (q : ℝ) * (T + 4))) := by
  have hxpos : 0 < x := by linarith
  have hWpos : 0 < W := by linarith
  have hsqx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set LZ : ℝ := zetaLowZeroConst + 5 * Real.log (96 * (q : ℝ) * (T + 4))
  have hLZ0 : 0 ≤ LZ := by
    have h1 : 0 ≤ Real.log (96 * (q : ℝ) * (T + 4)) := Real.log_nonneg (by nlinarith)
    linarith [zetaLowZeroConst_nonneg]
  set γ₀ : ℝ := -(2 * Real.pi * η * x)
  set D₀ : ℝ := 8 * Real.pi * |η| * W + 2 * x / W
  have hD0_ge : 8 ≤ D₀ := by
    have : 8 ≤ 2 * x / W := by rw [le_div_iff₀ hWpos]; linarith
    have : 0 ≤ 8 * Real.pi * |η| * W := by positivity
    linarith
  set N₀ : ℕ := ⌈D₀⌉₊ + 1
  have hN0_ge : D₀ + 1 ≤ (N₀ : ℝ) := by
    dsimp only [N₀]; push_cast; linarith [Nat.le_ceil D₀]
  have hN0_le : (N₀ : ℝ) ≤ D₀ + 2 := by
    dsimp only [N₀]; push_cast; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ D₀)]
  set K : ℕ := max N₀ (⌈T + |γ₀|⌉₊ + 2)
  let bucket : ℤ → Finset ℂ := fun k =>
    Z.filter fun ρ => round (ρ.im - γ₀) = k
  have hcover : Z ⊆ (Finset.Icc (-(K : ℤ)) (K : ℤ)).biUnion bucket := by
    intro ρ hρ
    rw [Finset.mem_biUnion]
    refine ⟨round (ρ.im - γ₀), ?_, Finset.mem_filter.mpr ⟨hρ, rfl⟩⟩
    rw [Finset.mem_Icc]
    have hTρ : |ρ.im| ≤ T := (hZ ρ hρ).2.1
    have hdiff : |ρ.im - γ₀| ≤ T + |γ₀| := (abs_sub _ _).trans (add_le_add hTρ le_rfl)
    have hr : |(round (ρ.im - γ₀) : ℝ)| ≤ |ρ.im - γ₀| + 1 := by
      have := abs_sub_round (ρ.im - γ₀)
      have htri := abs_add_le (ρ.im - γ₀) (-(ρ.im - γ₀ - round (ρ.im - γ₀)))
      rw [show ρ.im - γ₀ + -(ρ.im - γ₀ - (round (ρ.im - γ₀) : ℝ)) = (round (ρ.im - γ₀) : ℝ) by ring,
        abs_neg] at htri
      linarith
    have hK : T + |γ₀| + 1 ≤ (K : ℝ) := by
      have h1 : ⌈T + |γ₀|⌉₊ + 2 ≤ K := le_max_right _ _
      have h2 : ((⌈T + |γ₀|⌉₊ + 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith [Nat.le_ceil (T + |γ₀|)]
    have hle : |(round (ρ.im - γ₀) : ℝ)| ≤ (K : ℝ) := by linarith
    have hab : |round (ρ.im - γ₀)| ≤ (K : ℤ) := by exact_mod_cast hle
    exact abs_le.mp hab
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc (-(K : ℤ)) (K : ℤ))) bucket := by
    intro k₁ _ k₂ _ hne
    show Disjoint (bucket k₁) (bucket k₂)
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hmel : ∀ ρ ∈ Z, ‖mellin δ ρ‖ ≤ 2 := by
    intro ρ hρ
    have hre := (hZ ρ hρ).1
    have hne : ρ ≠ 0 := fun h0 => by simp [h0] at hre
    have h1 := norm_mellin_le_exp hδ0 hne
    rw [hre, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at h1
    have h2 : Real.exp (δ * (1 / 2)) ≤ 2 := by
      have : δ * (1 / 2) ≤ 1 / 2 := by linarith
      calc Real.exp (δ * (1 / 2)) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr this
        _ ≤ 2 := by
            have := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 1) (by norm_num) (by norm_num)
            simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
              pow_one, Nat.factorial_one, mul_one] at this
            norm_num at this
            linarith [(abs_le.mp this).2]
    exact h1.trans h2
  have hbucket_cnt : ∀ k : ℤ, ((∑ ρ ∈ bucket k, analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) ≤ LZ := by
    intro k
    by_cases hemp : (bucket k).Nonempty
    · obtain ⟨ρ₀, hρ₀⟩ := hemp
      have hρ₀Z := (Finset.mem_filter.mp hρ₀).1
      have hρ₀k := (Finset.mem_filter.mp hρ₀).2
      have ht_bd : |γ₀ + (k : ℝ)| ≤ T + 1 := by
        have h1 : |ρ₀.im - (γ₀ + (k : ℝ))| ≤ 1 / 2 := by
          rw [show ρ₀.im - (γ₀ + (k : ℝ)) = (ρ₀.im - γ₀) - (round (ρ₀.im - γ₀) : ℝ) by rw [hρ₀k]; ring]
          exact abs_sub_round _
        have h2 : |ρ₀.im| ≤ T := (hZ ρ₀ hρ₀Z).2.1
        have htri := abs_sub_abs_le_abs_sub (γ₀ + (k : ℝ)) ρ₀.im
        rw [abs_sub_comm] at htri
        linarith
      have hcnt := primitive_unit_zero_count_all χ hχ (γ₀ + (k : ℝ)) (bucket k) fun ρ hρ => by
        have hρZ := (Finset.mem_filter.mp hρ).1
        have hρk := (Finset.mem_filter.mp hρ).2
        refine ⟨(hZ ρ hρZ).1, ?_, (hZ ρ hρZ).2.2⟩
        rw [show ρ.im - (γ₀ + (k : ℝ)) = (ρ.im - γ₀) - (round (ρ.im - γ₀) : ℝ) by rw [hρk]; ring]
        exact abs_sub_round _
      refine hcnt.trans ?_
      dsimp only [LZ]
      have hlog_le : Real.log (96 * (q : ℝ) * (|γ₀ + (k : ℝ)| + 3)) ≤
          Real.log (96 * (q : ℝ) * (T + 4)) := by
        apply Real.log_le_log (by positivity)
        have : |γ₀ + (k : ℝ)| + 3 ≤ T + 4 := by linarith
        gcongr
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty, Nat.cast_zero]
      exact hLZ0
  -- Per-bucket bound: inside |k| ≤ N₀ use trivial bound; outside use off-resonance bound
  let f : ℤ → ℝ := fun k =>
    if |k| ≤ (N₀ : ℤ) then 8 * W / Real.sqrt x
    else 48000 * x * Real.sqrt x / (W * ((k : ℝ) ^ 2))
  have hbucket_sum : ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      ∑ ρ ∈ bucket k, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) * ‖mellin δ ρ‖ * ‖oscInt x W η ρ‖ ≤
        f k * LZ := by
    intro k _
    have hpt : ∀ ρ ∈ bucket k,
        ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) * ‖mellin δ ρ‖ * ‖oscInt x W η ρ‖ ≤
          ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) * f k := by
      intro ρ hρ
      have hρZ := (Finset.mem_filter.mp hρ).1
      have hρk := (Finset.mem_filter.mp hρ).2
      have hre := (hZ ρ hρZ).1
      have hm0 : (0 : ℝ) ≤ (analyticOrderNatAt χ.LFunction ρ : ℕ) := Nat.cast_nonneg _
      have hmelρ := hmel ρ hρZ
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hm0
      dsimp only [f]
      split_ifs with hk
      · have ht := norm_oscInt_trivial (η := η) hx hW1 hWx hre
        calc ‖mellin δ ρ‖ * ‖oscInt x W η ρ‖ ≤ 2 * (4 * W / Real.sqrt x) :=
              mul_le_mul hmelρ ht (norm_nonneg _) (by norm_num)
          _ = 8 * W / Real.sqrt x := by ring
      · push Not at hk
        have hk_ge : (N₀ : ℝ) + 1 ≤ |(k : ℝ)| := by
          have : (N₀ : ℤ) + 1 ≤ |k| := by omega
          exact_mod_cast this
        have hdiff_k : |(ρ.im - γ₀) - (k : ℝ)| ≤ 1 / 2 := by
          rw [← hρk]; exact abs_sub_round _
        have hΔ_eq : ρ.im + 2 * Real.pi * η * x = ρ.im - γ₀ := by dsimp only [γ₀]; ring
        have hΔ_ge1 : |(k : ℝ)| - 1 / 2 ≤ |ρ.im + 2 * Real.pi * η * x| := by
          rw [hΔ_eq]
          have htri := abs_sub_abs_le_abs_sub (k : ℝ) (ρ.im - γ₀)
          rw [abs_sub_comm (k : ℝ) (ρ.im - γ₀)] at htri
          linarith
        have hΔ_ge_D : D₀ ≤ |ρ.im + 2 * Real.pi * η * x| := by linarith
        have hΔ_ge_half : |(k : ℝ)| / 2 ≤ |ρ.im + 2 * Real.pi * η * x| := by
          have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by linarith
          linarith
        have hkpos : 0 < |(k : ℝ)| := by linarith
        have hk2pos : 0 < (k : ℝ) ^ 2 := by
          have := pow_pos hkpos 2; rwa [sq_abs] at this
        have hΔpos : 0 < |ρ.im + 2 * Real.pi * η * x| := by linarith
        have hres : 8 * Real.pi * |η| * W ≤ |ρ.im + 2 * Real.pi * η * x| := by
          dsimp only [D₀] at hΔ_ge_D; linarith [show (0 : ℝ) ≤ 2 * x / W by positivity]
        have hoff := norm_oscInt_off_res hx hW1 hWx hre hres hΔpos
        have hsq : (k : ℝ) ^ 2 / 4 ≤ |ρ.im + 2 * Real.pi * η * x| ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hΔ_ge_half 2
          rw [div_pow, sq_abs (k : ℝ), show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
          exact h1
        have hoff2 : ‖oscInt x W η ρ‖ ≤ 24000 * x * Real.sqrt x / (W * (k : ℝ) ^ 2) := by
          refine hoff.trans ?_
          have h4 : 6000 * x * Real.sqrt x / (W * ((k : ℝ) ^ 2 / 4)) =
              24000 * x * Real.sqrt x / (W * (k : ℝ) ^ 2) := by ring
          rw [← h4]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hsq hWpos.le)
        calc ‖mellin δ ρ‖ * ‖oscInt x W η ρ‖
            ≤ 2 * (24000 * x * Real.sqrt x / (W * (k : ℝ) ^ 2)) :=
              mul_le_mul hmelρ hoff2 (norm_nonneg _) (by norm_num)
          _ = 48000 * x * Real.sqrt x / (W * (k : ℝ) ^ 2) := by ring
    calc ∑ ρ ∈ bucket k, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) * ‖mellin δ ρ‖ * ‖oscInt x W η ρ‖
        ≤ ∑ ρ ∈ bucket k, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) * f k := Finset.sum_le_sum hpt
      _ = ((∑ ρ ∈ bucket k, analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) * f k := by
          rw [← Finset.sum_mul]; push_cast; rfl
      _ ≤ LZ * f k := mul_le_mul_of_nonneg_right (hbucket_cnt k) (by
          dsimp only [f]; split_ifs <;> positivity)
      _ = f k * LZ := mul_comm _ _
  -- Sum f k over k ∈ Icc (-K) K
  have hf_sum : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f k ≤
      120000 * Real.sqrt x * (1 + 2 * Real.pi * |η| * W ^ 2 / x) := by
    have hinner_set : (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun k => |k| ≤ (N₀ : ℤ)) =
        Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
      have hNK : N₀ ≤ K := le_max_left _ _
      constructor
      · intro ⟨_, h2⟩; exact abs_le.mp h2
      · intro ⟨h1, h2⟩; exact ⟨⟨by omega, by omega⟩, abs_le.mpr ⟨h1, h2⟩⟩
    have hsplit_sum := (Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(K : ℤ)) (K : ℤ))
      (fun k : ℤ => |k| ≤ (N₀ : ℤ)) f).symm
    rw [hsplit_sum, hinner_set]
    -- Inner band: (2 N₀ + 1) * (8 W / √x)
    have hband1 : ∑ k ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), f k ≤
        200 * Real.sqrt x * (1 + 2 * Real.pi * |η| * W ^ 2 / x) := by
      have heq : ∑ k ∈ Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ), f k =
          ((Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card : ℝ) * (8 * W / Real.sqrt x) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hle : |k| ≤ (N₀ : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
        dsimp only [f]; rw [ite_eq_left hle]
      rw [heq]
      have hcard : ((Finset.Icc (-(N₀ : ℤ)) (N₀ : ℤ)).card : ℝ) = 2 * (N₀ : ℝ) + 1 := by
        rw [Int.card_Icc]
        have h1 : ((N₀ : ℤ) + 1 - -(N₀ : ℤ)).toNat = 2 * N₀ + 1 := by omega
        rw [h1]; push_cast; ring
      rw [hcard]
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
      have h2N : 2 * (N₀ : ℝ) + 1 ≤ 2 * D₀ + 5 := by linarith
      have hW_x : 5 * W ≤ 2 * x := by linarith
      calc (2 * (N₀ : ℝ) + 1) * (8 * W / Real.sqrt x)
          ≤ (2 * D₀ + 5) * (8 * W / Real.sqrt x) :=
            mul_le_mul_of_nonneg_right h2N (by positivity)
        _ = (16 * Real.pi * |η| * W + 4 * x / W + 5) * (8 * W / Real.sqrt x) := by
            dsimp only [D₀]; ring
        _ = (32 * x + 40 * W + 128 * Real.pi * |η| * W ^ 2) / Real.sqrt x := by
            field_simp [hWpos.ne', hsqx.ne']; ring
        _ ≤ (48 * x + 128 * Real.pi * |η| * W ^ 2) / Real.sqrt x := by
            apply div_le_div_of_nonneg_right _ hsqx.le; linarith
        _ ≤ 200 * Real.sqrt x * (1 + 2 * Real.pi * |η| * W ^ 2 / x) := by
            rw [div_le_iff₀ hsqx]
            have hrhs : 200 * Real.sqrt x * (1 + 2 * Real.pi * |η| * W ^ 2 / x) * Real.sqrt x =
                200 * x + 400 * Real.pi * |η| * W ^ 2 := by
              calc 200 * Real.sqrt x * (1 + 2 * Real.pi * |η| * W ^ 2 / x) * Real.sqrt x
                  = 200 * (Real.sqrt x * Real.sqrt x) * (1 + 2 * Real.pi * |η| * W ^ 2 / x) := by ring
                _ = 200 * x * (1 + 2 * Real.pi * |η| * W ^ 2 / x) := by rw [hsq]
                _ = 200 * x + 400 * Real.pi * |η| * W ^ 2 := by field_simp [hxpos.ne']; ring
            rw [hrhs]
            nlinarith [show (0 : ℝ) ≤ Real.pi * |η| * W ^ 2 by positivity]
    -- Outer band: ∑_{|k| > N₀} 48000 x √x / (W k^2)
    have hband2 : ∑ k ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun k => ¬ |k| ≤ (N₀ : ℤ)), f k ≤
        96000 * Real.sqrt x := by
      let Spos : Finset ℤ := (Finset.Icc (N₀ + 1) K).image (fun m : ℕ => (m : ℤ))
      let Sneg : Finset ℤ := (Finset.Icc (N₀ + 1) K).image (fun m : ℕ => -(m : ℤ))
      have hout_eq : (Finset.Icc (-(K : ℤ)) (K : ℤ)).filter (fun k => ¬ |k| ≤ (N₀ : ℤ)) =
          Spos ∪ Sneg := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Spos, Sneg]
        constructor
        · intro ⟨⟨h1, h2⟩, h3⟩
          rw [abs_le] at h3
          rcases le_or_gt 0 k with hk0 | hk0
          · left
            refine ⟨k.toNat, ⟨?_, ?_⟩, Int.toNat_of_nonneg hk0⟩ <;> omega
          · right
            refine ⟨(-k).toNat, ⟨?_, ?_⟩, by omega⟩ <;> omega
        · intro h
          rcases h with ⟨m, ⟨hm1, hm2⟩, rfl⟩ | ⟨m, ⟨hm1, hm2⟩, rfl⟩
          · refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [abs_le]; omega
          · refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [abs_le]; omega
      have hdisj_pn : Disjoint Spos Sneg := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Spos, Sneg, Finset.mem_image, Finset.mem_Icc] at hk1 hk2
        rcases hk1 with ⟨m₁, ⟨hm1, _⟩, rfl⟩
        rcases hk2 with ⟨m₂, ⟨hm2, _⟩, hEq⟩
        omega
      rw [hout_eq, Finset.sum_union hdisj_pn]
      have hval : ∀ m ∈ Finset.Icc (N₀ + 1) K,
          f (m : ℤ) = 48000 * x * Real.sqrt x / W * (1 / (m : ℝ) ^ 2) ∧
          f (-(m : ℤ)) = 48000 * x * Real.sqrt x / W * (1 / (m : ℝ) ^ 2) := by
        intro m hm
        have hm1 := (Finset.mem_Icc.mp hm).1
        have hnot1 : ¬ |(m : ℤ)| ≤ (N₀ : ℤ) := by rw [abs_le]; omega
        have hnot2 : ¬ |-(m : ℤ)| ≤ (N₀ : ℤ) := by rw [abs_le]; omega
        dsimp only [f]
        rw [ite_eq_right hnot1, ite_eq_right hnot2]
        constructor <;> (push_cast; ring)
      have hsum_pos : ∑ k ∈ Spos, f k =
          48000 * x * Real.sqrt x / W * ∑ m ∈ Finset.Icc (N₀ + 1) K, (1 : ℝ) / ((m : ℝ) ^ 2) := by
        dsimp only [Spos]
        rw [Finset.sum_image (f := f) (g := fun m : ℕ => (m : ℤ)) (fun _ _ _ _ h => Int.ofNat.inj h),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun m hm => (hval m hm).1
      have hsum_neg : ∑ k ∈ Sneg, f k =
          48000 * x * Real.sqrt x / W * ∑ m ∈ Finset.Icc (N₀ + 1) K, (1 : ℝ) / ((m : ℝ) ^ 2) := by
        dsimp only [Sneg]
        rw [Finset.sum_image (f := f) (g := fun m : ℕ => -(m : ℤ))
            (fun _ _ _ _ h => Int.ofNat.inj (neg_inj.mp h)),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun m hm => (hval m hm).2
      rw [hsum_pos, hsum_neg]
      have htail := sum_inv_sq_tail N₀ K (by dsimp only [N₀]; omega)
      have hN0_inv : 1 / (N₀ : ℝ) ≤ W / (2 * x) := by
        have h2 : 2 * x / W ≤ (N₀ : ℝ) := by
          dsimp only [D₀] at hN0_ge; linarith [show (0 : ℝ) ≤ 8 * Real.pi * |η| * W by positivity]
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have := (div_le_iff₀ hWpos).mp h2
        linarith
      calc 48000 * x * Real.sqrt x / W * ∑ m ∈ Finset.Icc (N₀ + 1) K, 1 / (m : ℝ) ^ 2 +
            48000 * x * Real.sqrt x / W * ∑ m ∈ Finset.Icc (N₀ + 1) K, 1 / (m : ℝ) ^ 2
          = 96000 * x * Real.sqrt x / W * ∑ m ∈ Finset.Icc (N₀ + 1) K, 1 / (m : ℝ) ^ 2 := by ring
        _ ≤ 96000 * x * Real.sqrt x / W * (W / (2 * x)) :=
            mul_le_mul_of_nonneg_left (htail.trans hN0_inv) (by positivity)
        _ = 48000 * Real.sqrt x := by field_simp [hWpos.ne', hxpos.ne']; ring
        _ ≤ 96000 * Real.sqrt x := by linarith
    have hnonneg_ex : 0 ≤ 2 * Real.pi * |η| * W ^ 2 / x := by positivity
    nlinarith [hband1, hband2, hsqx, hnonneg_ex]
  -- Assemble over the disjoint buckets covering Z
  calc ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) * ‖mellin δ ρ‖ * ‖oscInt x W η ρ‖
      ≤ ∑ ρ ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).biUnion bucket,
          ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) * ‖mellin δ ρ‖ * ‖oscInt x W η ρ‖ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
    _ = ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ∑ ρ ∈ bucket k, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) * ‖mellin δ ρ‖ * ‖oscInt x W η ρ‖ :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f k * LZ := Finset.sum_le_sum hbucket_sum
    _ = (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f k) * LZ := (Finset.sum_mul ..).symm
    _ ≤ 120000 * Real.sqrt x * (1 + 2 * Real.pi * |η| * W ^ 2 / x) * LZ :=
        mul_le_mul_of_nonneg_right hf_sum hLZ0


end KcWPM
