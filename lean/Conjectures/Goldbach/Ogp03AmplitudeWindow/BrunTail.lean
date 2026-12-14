import Mathlib
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Density

open private ADouble.error_sum_exp from Conjectures.Goldbach.Anon03Double.Brun
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Ogp.Amp


variable {z : Params} {C A : ℝ}

lemma card_primes {x : ℝ} (hx : 0 ≤ x) : ((primes x).card : ℝ) ≤ x := by
  refine le_trans ?_ (Nat.floor_le hx)
  apply Nat.cast_le.mpr
  rw [primes_eq]
  exact (card_filter_le _ _).trans (by rw [Nat.card_Icc];omega)

lemma Big.tail (hb : Big z C) (A : ℝ) :
    (∑ j ∈ range (2*⌈10*z.U⌉₊+1), ((2*(z.sift A).card:ℕ) : ℝ)^j) ≤ Real.exp (z.L/2) := by
  have hl := hb.lp
  have hu := hb.up
  have hP : ((z.sift A).card:ℝ) ≤ z.Y :=
    (Nat.cast_le.mpr (card_le_card (show z.sift A ⊆ primes z.Y from sdiff_subset))).trans
      (card_primes (Real.exp_nonneg _))
  have hs : ((2*(z.sift A).card:ℕ):ℝ) ≤ Real.exp (1+z.L/z.U^2) := by
    push_cast
    rw [Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp 1]) hP (Nat.cast_nonneg _) (Real.exp_nonneg _)
  apply (ADouble.error_sum_exp (by positivity) hs).trans
  rw [Real.exp_le_exp]
  have hr : ((2*⌈10*z.U⌉₊:ℕ):ℝ) ≤ 22*z.U := by
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 10*z.U by positivity),hb.u]
  have hq := (one_le_div (pow_pos hu 2)).mpr hb.sq
  calc
    _ ≤ 22*z.U*(3*(z.L/z.U^2)) := mul_le_mul hr (by linarith) (by positivity) (by positivity)
    _ = 66*z.L/z.U := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_iff₀ hu]
      linarith [mul_le_mul_of_nonneg_left hb.u hl.le]

lemma Big.sieve (hb : Big z C) (hm : Mertens C)
    {q h : ℕ} {d e : ℕ → ℝ} (hq : 0 < q)
    (hg : Good (z.sift A) d e q h) (a T b : ℕ) :
    (∑ n ∈ ap a T q b, ∏ p ∈ z.sift A, (1 - loc d e h n p)) ≤
      2 * ((T : ℝ) / q) * Real.exp (-(∑ p ∈ z.sift A, density d e p)) +
        Real.exp (z.L/2) := by
  have hsum : (∑ p ∈ z.sift A, density d e p) ≤ 2 * mass (primes z.X) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mass_mono (show z.sift A ⊆ primes z.X from sdiff_subset.trans (primes_mono hb.mid.2)))
      (by norm_num : (0:ℝ) ≤ 2))
    rw [mass,mul_sum]
    refine sum_le_sum fun p hp => (density_bd hg p hp).2.1.trans ?_
    rw [← mul_div_assoc, mul_one]
  have hma : mass (primes z.X) - z.U ≤ C := (abs_le.mp (hm _ hb.x)).2
  have hr : 5 * (∑ p ∈ z.sift A, density d e p) ≤ 2 * (⌈10*z.U⌉₊:ℝ) := by
    linarith only [hsum,hma,hb.c,Nat.le_ceil (10*z.U)]
  exact (weighted hq a T b _ h _ _ _ hg hr).trans (add_le_add le_rfl (hb.tail A))
end Ogp.Amp
