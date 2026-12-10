import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.AsmA
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.AsmD

/-! Block (c), assembly part E (owner KTc): the deterministic core of the proofs of
(10.10), (10.11), (10.18) for one `N`: Vaughan identity + Type I + Type II bounds for the
cut intervals, the signed-to-absolute step, and the ends.  Usable with any cutoffs. -/

namespace KcSec10.TypeI

open Finset
open Classical

/-- The cut intervals `J'_a = J_a ∩ [e, N - e]`. -/
noncomputable def cutJ (N : ℕ) (e : ℝ) (J : ℕ → ℝ × ℝ) : ℕ → ℝ × ℝ :=
  fun a => (max (J a).1 e, min (J a).2 ((N : ℝ) - e))

/-- The multipliers whose cut interval is nonempty. -/
noncomputable def cutS (N : ℕ) (e : ℝ) (J : ℕ → ℝ × ℝ) (As : Finset ℕ) : Finset ℕ :=
  As.filter (fun a => (cutJ N e J a).1 ≤ (cutJ N e J a).2)

theorem core_bound (N : ℕ) (As : Finset ℕ) (J : ℕ → ℝ × ℝ) (e z : ℝ) (U V : ℕ)
    (V₀ εI εII C₃ : ℝ)
    (hAs : ∀ a ∈ As, 0 < a)
    (hJ : ∀ a ∈ As, 0 ≤ (J a).1 ∧ (J a).1 ≤ (J a).2 ∧ (J a).2 ≤ (N : ℝ))
    (he : 0 ≤ e) (hz : z < e)
    (hVau : ∀ S ⊆ cutS N e J As,
      (∑ v ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) * Rz z v *
          Fcells N S (cutJ N e J) v) =
        T1 z N U (Fcells N S (cutJ N e J)) - T2 z N U V (Fcells N S (cutJ N e J)) +
          T3 z N U V V₀ (Fcells N S (cutJ N e J)))
    (hI : ∀ S ⊆ cutS N e J As,
      ‖T1 z N U (Fcells N S (cutJ N e J)) - T2 z N U V (Fcells N S (cutJ N e J)) -
        ((∑ a ∈ S, KcThm114.Sa N a * max 0 ((cutJ N e J a).2 - (cutJ N e J a).1) / (a : ℝ) : ℝ) : ℂ)‖
          ≤ εI)
    (hII : ∀ S ⊆ cutS N e J As, ‖T3 z N U V V₀ (Fcells N S (cutJ N e J))‖ ≤ εII)
    (hsv : ∀ a ∈ As, KcThm114.Rsum N a 0 e + KcThm114.Rsum N a ((N : ℝ) - e) N ≤
      2 * C₃ * KcThm114.Sa N a * e / (a : ℝ))
    (hSa : ∀ a ∈ As, 0 ≤ KcThm114.Sa N a) :
    ∑ a ∈ As, |KcThm114.Delta N a (J a).1 (J a).2| ≤
      2 * (εI + εII + (As.card : ℝ) * Real.log (N : ℝ) ^ 2 * ((Nat.sqrt N * Nat.log 2 N : ℕ) : ℝ)) +
        (2 * C₃ + 2) * e * ∑ a ∈ As, KcThm114.Sa N a / (a : ℝ) := by
  set J' := cutJ N e J
  set S₀ := cutS N e J As
  set K : ℝ := ((Nat.sqrt N * Nat.log 2 N : ℕ) : ℝ)
  set L := Real.log (N : ℝ)
  set f : ℕ → ℝ := fun a => KcThm114.Rsum N a (J' a).1 (J' a).2 -
    KcThm114.Sa N a * max 0 ((J' a).2 - (J' a).1) / (a : ℝ)
  have hS₀ : S₀ ⊆ As := filter_subset _ _
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  -- Step 1: signed bounds
  have step1 : ∀ S ⊆ S₀, |∑ a ∈ S, f a| ≤ εI + εII + (As.card : ℝ) * L ^ 2 * K := by
    intro S hS
    have hz' : ∀ a ∈ S, z < (J' a).1 := fun a _ => lt_of_lt_of_le hz (le_max_right _ _)
    obtain ⟨hpp0, hpp1⟩ := vaughan_sum_sub_Rsum z N S J' hz'
    set Vr := ∑ v ∈ Icc 1 N, ArithmeticFunction.vonMangoldt v * RzR z v * FcR N S J' v
    set M := ∑ a ∈ S, KcThm114.Sa N a * max 0 ((J' a).2 - (J' a).1) / (a : ℝ)
    have hcast : (∑ v ∈ Icc 1 N, ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) * Rz z v *
        Fcells N S J' v) = ((Vr : ℝ) : ℂ) := by
      simp only [Vr, Fcells_eq, Rz_eq]; push_cast; rfl
    have hVM : |Vr - M| ≤ εI + εII := by
      have h := hVau S hS
      rw [hcast] at h
      have : ((Vr - M : ℝ) : ℂ) =
          (T1 z N U (Fcells N S J') - T2 z N U V (Fcells N S J') - ((M : ℝ) : ℂ)) +
            T3 z N U V V₀ (Fcells N S J') := by
        push_cast; rw [h]; ring
      calc |Vr - M| = ‖((Vr - M : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ _ := by rw [this]; exact norm_add_le_of_le (hI S hS) (hII S hS)
    have hcard : (S.card : ℝ) ≤ As.card := by exact_mod_cast card_le_card (hS.trans hS₀)
    have hsumf : ∑ a ∈ S, f a = ∑ a ∈ S, KcThm114.Rsum N a (J' a).1 (J' a).2 - M := by
      simp only [f, M]; rw [sum_sub_distrib]
    rw [hsumf]
    have h3 : (S.card : ℝ) * L ^ 2 * K ≤ (As.card : ℝ) * L ^ 2 * K := by gcongr
    rw [abs_le] at hVM ⊢
    constructor <;> linarith
  -- Step 2: absolute values
  have step2 : ∑ a ∈ As, |f a| ≤ 2 * (εI + εII + (As.card : ℝ) * L ^ 2 * K) := by
    have h := abs_sum_le_of_subsets S₀ f _ step1
    have hz0 : ∀ a ∈ As, a ∉ S₀ → |f a| = 0 := by
      intro a ha hna
      have hlt : (J' a).2 < (J' a).1 := by
        by_contra h'; exact hna (mem_filter.mpr ⟨ha, not_lt.mp h'⟩)
      simp only [f, rsum_empty N a hlt, max_eq_left (by linarith : (J' a).2 - (J' a).1 ≤ 0)]
      simp
    rw [← sum_subset hS₀ hz0]; exact h
  -- Step 3: the ends
  have step3 : ∀ a ∈ As, |KcThm114.Delta N a (J a).1 (J a).2| ≤
      |f a| + (2 * C₃ + 2) * (KcThm114.Sa N a / (a : ℝ)) * e := by
    intro a ha
    obtain ⟨hx0, hxy, hyN⟩ := hJ a ha
    set x := (J a).1
    set y := (J a).2
    have ha0 : (0 : ℝ) < a := by exact_mod_cast hAs a ha
    have hq0 : 0 ≤ KcThm114.Sa N a / (a : ℝ) := div_nonneg (hSa a ha) ha0.le
    have hJ'1 : (J' a).1 = max x e := rfl
    have hJ'2 : (J' a).2 = min y ((N : ℝ) - e) := rfl
    have h1 := rsum_mono N a (le_max_left x e) (min_le_left y ((N : ℝ) - e))
    have h2 := rsum_cut N a x y e
    have h2' := hsv a ha
    set m := max 0 ((J' a).2 - (J' a).1)
    have hm1 : m ≤ y - x := by
      refine max_le (by linarith) ?_
      rw [hJ'1, hJ'2]; linarith [le_max_left x e, min_le_left y ((N : ℝ) - e)]
    have hm2 : y - x - m ≤ 2 * e := by
      have hm' : (J' a).2 - (J' a).1 ≤ m := le_max_right _ _
      rw [hJ'1, hJ'2] at hm'
      have hxe : max x e - x ≤ e := by
        rcases le_total x e with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      have hye : y - min y ((N : ℝ) - e) ≤ e := by
        rcases le_total y ((N : ℝ) - e) with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      linarith
    have hDf : KcThm114.Delta N a x y - f a =
        (KcThm114.Rsum N a x y - KcThm114.Rsum N a (J' a).1 (J' a).2) -
          (KcThm114.Sa N a / (a : ℝ)) * (y - x - m) := by
      simp only [KcThm114.Delta, f, m]; ring
    have hP0 : 0 ≤ KcThm114.Rsum N a x y - KcThm114.Rsum N a (J' a).1 (J' a).2 := by
      rw [hJ'1, hJ'2]; linarith
    have hP1 : KcThm114.Rsum N a x y - KcThm114.Rsum N a (J' a).1 (J' a).2 ≤
        2 * C₃ * (KcThm114.Sa N a / (a : ℝ)) * e := by
      rw [hJ'1, hJ'2]
      have : 2 * C₃ * KcThm114.Sa N a * e / (a : ℝ) = 2 * C₃ * (KcThm114.Sa N a / (a : ℝ)) * e := by
        ring
      linarith
    have hQ0 : 0 ≤ (KcThm114.Sa N a / (a : ℝ)) * (y - x - m) :=
      mul_nonneg hq0 (by linarith)
    have hQ1 : (KcThm114.Sa N a / (a : ℝ)) * (y - x - m) ≤ 2 * (KcThm114.Sa N a / (a : ℝ)) * e := by
      have := mul_le_mul_of_nonneg_left hm2 hq0
      linarith
    have : |KcThm114.Delta N a x y - f a| ≤ (2 * C₃ + 2) * (KcThm114.Sa N a / (a : ℝ)) * e := by
      rw [hDf, abs_le]; constructor <;> nlinarith
    calc |KcThm114.Delta N a x y| = |f a + (KcThm114.Delta N a x y - f a)| := by ring_nf
      _ ≤ |f a| + |KcThm114.Delta N a x y - f a| := abs_add_le _ _
      _ ≤ _ := by linarith
  calc ∑ a ∈ As, |KcThm114.Delta N a (J a).1 (J a).2|
      ≤ ∑ a ∈ As, (|f a| + (2 * C₃ + 2) * (KcThm114.Sa N a / (a : ℝ)) * e) := sum_le_sum step3
    _ = ∑ a ∈ As, |f a| + (2 * C₃ + 2) * e * ∑ a ∈ As, KcThm114.Sa N a / (a : ℝ) := by
        rw [sum_add_distrib, mul_sum]
        congr 1; exact sum_congr rfl fun a _ => by ring
    _ ≤ _ := by linarith

end KcSec10.TypeI
