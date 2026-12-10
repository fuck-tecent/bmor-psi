import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationSqrtBothSignsPairCount.MainTerm
import Conjectures.Goldbach.KcDeviationSqrtBothSignsPairCount.PowerMoment

/-!
For one even `M`, the set of shifts on which the smoothed binary count falls below `W / 8`
is controlled by the sup norm and mean square of the approximation error and by an even
moment of the dual sum.
-/

open Complex Real MeasureTheory Set Filter Finset
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase unitMean coefficient)
open scoped BigOperators

noncomputable section

namespace KcSqrtPair

open KcWPM

theorem bad_set_sq_le {M d Q m : ℕ} {W ℓ t a cL J₀ : ℝ} (hm : 2 ≤ m) (B : Finset ℕ)
    (plus : Bool) (hMeven : Even M) (hW16 : 16 ≤ W) (hWM : W + 2 ≤ (M : ℝ) / 2)
    (hQ : 1 ≤ Q) (hQW : 512 * (Q : ℝ) ^ 2 + 1 ≤ W / 4)
    (hB : ∀ r ∈ B, 2 * r ^ d ≤ M ∧ 2 * (r : ℝ) ^ d ≤ W / 16 ∧
      RΦ M W (target M d r plus) ≤ W / 8)
    (hsup : ∀ x, ‖WΦ M W x - QmodΦ M W Q (tauQ Q) x‖ ≤ a)
    (hLA : (∫ x in (0 : ℝ)..1, ‖WΦ M W x - QmodΦ M W Q (tauQ Q) x‖ ^ 2) ≤ cL * W * ℓ)
    (hLG : (∫ x in (0 : ℝ)..1, ‖WΦ M W x + QmodΦ M W Q (tauQ Q) x‖ ^ 2) ≤ cL * W * ℓ)
    (hJ : (∫ x in (0 : ℝ)..1, ‖Kdual M d B plus x‖ ^ m) ≤ J₀) (ht : 0 < t) :
    ((B.card : ℝ) * (W / 8)) ^ 2 ≤
      (t ^ 2 * (cL * W * ℓ) + a ^ 2 / t ^ (m - 2) * J₀) * (cL * W * ℓ) := by
  have hW0 : 0 < W := by linarith
  -- the deviation on the bad set
  have hδ : ∀ r ∈ B, W / 8 ≤ (∫ α in (0 : ℝ)..1, QmodΦ M W Q (tauQ Q) α ^ 2 *
      phase (-(((target M d r plus : ℕ) : ℝ) * α))).re - RΦ M W (target M d r plus) := by
    intro r hr
    obtain ⟨h1, h2, h3⟩ := hB r hr
    have hn_even : Even (target M d r plus) := by
      unfold target
      cases plus
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (Nat.even_sub h1).2 (iff_of_true hMeven (even_two_mul _))
      · simp only [↓reduceIte]
        exact hMeven.add (even_two_mul _)
    have hn_close : |((target M d r plus : ℕ) : ℝ) - (M : ℝ)| ≤ W / 16 := by
      unfold target
      cases plus
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.cast_sub h1]
        push_cast
        rw [show (M : ℝ) - 2 * (r : ℝ) ^ d - M = -(2 * (r : ℝ) ^ d) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
        exact h2
      · simp only [↓reduceIte]
        push_cast
        rw [show (M : ℝ) + 2 * (r : ℝ) ^ d - M = 2 * (r : ℝ) ^ d by ring,
          abs_of_nonneg (by positivity)]
        exact h2
    have hmain := main_term_ge hMeven hn_even hW16 hWM hn_close hQ hQW
    linarith
  -- a bound for the sum of the two sums
  obtain ⟨C1, hC1⟩ := KcNPS.assembly_arcSum_bdd Q (tauQ Q) (VΦ M W) ((winI M W).card : ℝ)
    fun η => by
      unfold VΦ
      calc ‖∑ m ∈ winI M W, (bumpW ((M : ℝ) / 2) W (m : ℝ) : ℂ) * phase ((m : ℝ) * η)‖
          ≤ ∑ m ∈ winI M W, ‖(bumpW ((M : ℝ) / 2) W (m : ℝ) : ℂ) * phase ((m : ℝ) * η)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _m ∈ winI M W, (1 : ℝ) := Finset.sum_le_sum fun m _ => by
            rw [norm_mul, KcWPM.norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact abs_bump_le_one _
        _ = ((winI M W).card : ℝ) := by simp
  have hGb : ∀ x, ‖WΦ M W x + QmodΦ M W Q (tauQ Q) x‖ ≤ a + 2 * C1 := by
    intro x
    have h1 : WΦ M W x + QmodΦ M W Q (tauQ Q) x =
        (WΦ M W x - QmodΦ M W Q (tauQ Q) x) + 2 * QmodΦ M W Q (tauQ Q) x := by ring
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have := hC1 x
    unfold QmodΦ at *
    linarith [hsup x]
  have hbase := bad_card_sq_le (M := M) (d := d) (W := W) (Q := Q) (τ := tauQ Q) (B := B)
    (plus := plus) (δ := W / 8) hδ hsup hGb hm ht (by linarith)
  have hLG0 : 0 ≤ ∫ x in (0 : ℝ)..1, ‖WΦ M W x + QmodΦ M W Q (tauQ Q) x‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun x _ => by positivity)
  have hfirst : 0 ≤ t ^ 2 * (∫ x in (0 : ℝ)..1, ‖WΦ M W x - QmodΦ M W Q (tauQ Q) x‖ ^ 2) +
      a ^ 2 / t ^ (m - 2) * ∫ x in (0 : ℝ)..1, ‖Kdual M d B plus x‖ ^ m := by
    have h1 : 0 ≤ ∫ x in (0 : ℝ)..1, ‖WΦ M W x - QmodΦ M W Q (tauQ Q) x‖ ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one (fun x _ => by positivity)
    have h2 : 0 ≤ ∫ x in (0 : ℝ)..1, ‖Kdual M d B plus x‖ ^ m :=
      intervalIntegral.integral_nonneg zero_le_one (fun x _ => by positivity)
    positivity
  have hfirst' : t ^ 2 * (∫ x in (0 : ℝ)..1, ‖WΦ M W x - QmodΦ M W Q (tauQ Q) x‖ ^ 2) +
      a ^ 2 / t ^ (m - 2) * (∫ x in (0 : ℝ)..1, ‖Kdual M d B plus x‖ ^ m) ≤
      t ^ 2 * (cL * W * ℓ) + a ^ 2 / t ^ (m - 2) * J₀ := by
    have hc : 0 ≤ a ^ 2 / t ^ (m - 2) := by positivity
    gcongr
  calc ((B.card : ℝ) * (W / 8)) ^ 2
      ≤ _ := hbase
    _ ≤ (t ^ 2 * (cL * W * ℓ) + a ^ 2 / t ^ (m - 2) * J₀) *
          ∫ x in (0 : ℝ)..1, ‖WΦ M W x + QmodΦ M W Q (tauQ Q) x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hfirst' hLG0
    _ ≤ (t ^ 2 * (cL * W * ℓ) + a ^ 2 / t ^ (m - 2) * J₀) * (cL * W * ℓ) := by
        have : 0 ≤ t ^ 2 * (cL * W * ℓ) + a ^ 2 / t ^ (m - 2) * J₀ := le_trans hfirst hfirst'
        exact mul_le_mul_of_nonneg_left hLG this

/-- Mean square of a sum or difference. -/
lemma int_norm_add_sq_le {f g : ℝ → ℂ} (hf : Measurable f) (hg : Measurable g)
    {Cf Cg : ℝ} (hCf : ∀ x, ‖f x‖ ≤ Cf) (hCg : ∀ x, ‖g x‖ ≤ Cg) (s : ℂ) (hs : ‖s‖ = 1) :
    (∫ x in (0 : ℝ)..1, ‖f x + s * g x‖ ^ 2) ≤
      2 * (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) + 2 * ∫ x in (0 : ℝ)..1, ‖g x‖ ^ 2 := by
  have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf 0)
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0)
  have i1 : IntervalIntegrable (fun x => ‖f x + s * g x‖ ^ 2) volume 0 1 := by
    refine ii_bdd_real (fun x => ‖f x + s * g x‖ ^ 2) ((hf.add (hg.const_mul s)).norm.pow_const 2)
      ((Cf + Cg) ^ 2) (fun x => ?_) 0 1
    show |‖f x + s * g x‖ ^ 2| ≤ (Cf + Cg) ^ 2
    rw [abs_of_nonneg (by positivity)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hs, one_mul]
    linarith [hCf x, hCg x]
  have i2 : IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume 0 1 := by
    refine ii_bdd_real _ (hf.norm.pow_const 2) (Cf ^ 2) (fun x => ?_) 0 1
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hCf x) 2
  have i3 : IntervalIntegrable (fun x => ‖g x‖ ^ 2) volume 0 1 := by
    refine ii_bdd_real _ (hg.norm.pow_const 2) (Cg ^ 2) (fun x => ?_) 0 1
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hCg x) 2
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (i2.const_mul _) (i3.const_mul _)]
  refine intervalIntegral.integral_mono_on zero_le_one i1 ((i2.const_mul _).add (i3.const_mul _))
    (fun x _ => ?_)
  have h := norm_add_le (f x) (s * g x)
  rw [norm_mul, hs, one_mul] at h
  have h2 : ‖f x + s * g x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

end KcSqrtPair
