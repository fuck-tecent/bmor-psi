import Mathlib
import Conjectures.Goldbach.AgfImagZnegTwentyoneIrreducibleAllplaneConjecture.Scope

-- Adapted for the field of discriminant -84 from andrewli06, ed5f9ad1f, Geometric.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred21

namespace Sieve

open Mine41 Real Residues

variable {f : Idl → ℝ} {k : ℕ} {B M L : ℝ} {s d : Finset Idl}

variable {P : ℕ → ℕ} {σ b c t y r : ℝ} {a : Weight R} {m : Idl → R → Prop}


def Decay (f : Idl → ℝ) (b B : ℝ) : Prop :=
  ∀ n : ℕ, Covers f 1 (12 + 2*n) (b*(1/3)^n) B

theorem geometric (h : Dimension f k) (hb : 2 ≤ B) (hm : 0 < M) (hs : s ⊆ band B M)
    (hw : (∑ p ∈ band B M, ell p * g p) ≤ 201/100 * M) (n : ℕ) :
    1 - cdf f ell s ((6+n)*M) ≤ (1 - cdf f ell s (6*M))*(1/3)^n := by
  have he := (h.regular hb M).sub hs
  have hr (n : ℕ) := tail_recur he (fun i hi => weights_nn _ _ _ (hs hi))
    M ((6+n)*M) (fun i hi => (mem_band.mp (hs hi)).2.2)
  have hs' : (∑ p ∈ s, ell p * f p) ≤ 201/100 * M := by
    apply le_trans _ hw
    refine le_trans (b:=∑ p ∈ s, ell p * g p) (sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (h.dominated hb M _ (hs hi)).2 (weights_nn _ _ _ (hs hi))) ?_
    exact sum_le_sum_of_subset_of_nonneg hs fun i hi _ =>
      mul_nonneg (weights_nn B M i hi) (reg hb M i hi).1
  induction n with
  | zero => simp
  | succ n ih =>
    have hl : 0 ≤ 1-cdf f ell s ((6+n)*M) := sub_nonneg.mpr (cdf_le_one he _ _)
    have hu : 0 ≤ 1-cdf f ell s ((6+n)*M+M) := sub_nonneg.mpr (cdf_le_one he _ _)
    rw [Nat.cast_succ,← add_assoc,add_mul,one_mul,pow_succ,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 1/3))
    apply (mul_le_mul_iff_right₀ hm).mp
    have he' := (hr n).trans (mul_le_mul_of_nonneg_right hs' hl)
    have hw' := mul_le_mul_of_nonneg_right (show (201:ℝ)/100*3*M ≤ (6+n)*M+M by
      nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]) hu
    linarith

theorem decay (h : Dimension f k) (v : Valid f P) (hb : 0 ≤ b)
    (hp : 1 ≤ probLow P 3651 * (1+b)) : ∀ᶠ B in atTop, Decay f b B := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp v
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (2:ℝ),weighted_all]
    with B h₁ h₂ h₃ n M hm s hs y t hy ht a m
  have ht' : 2*((6+(n:ℝ))*M) ≤ t := by linarith
  by_cases hM : M ≤ B
  · rw [band_empty hM,subset_empty] at hs
    rw [hs]
    exact empty a m f ell hy (le_trans (by positivity) ht) (by norm_num) (by positivity)
  have hsub := hs.trans (band_subset h₂ le_rfl)
  have hu : 1 ≤ cdf f ell s (6*M) * (1+b) := by
    apply hp.trans
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    apply le_trans _ (cdf_sub (h.regular le_rfl M) (weights_nn 2 M) hsub _)
    exact hT M (by linarith) 3651 (by norm_num) _ (by push_cast;linarith)
  have hw := h₃ M
  rw [max_eq_left hm.le] at hw
  have he := geometric h h₂ hm hs hw n
  have hv := (h.regular h₂ M).sub hs
  have hw' : ∀ p ∈ s, 0 ≤ ell p := fun _ hx => weights_nn B M _ (hs hx)
  have hc := cdf_mono hv ell (show 6*M ≤ (6+n)*M from
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hm.le)
  refine upper hv hw' hy (by positivity) ht' ?_
  have hi : 1 - cdf f ell s (6*M) ≤ cdf f ell s ((6+n)*M) * b := by
    linarith [mul_le_mul_of_nonneg_right hc hb]
  linarith [he.trans (mul_le_mul_of_nonneg_right hi (by positivity))]

theorem tail_lower (h : Dimension f k) (hB : 10 ≤ B) (hb : 0 ≤ b)
    (hd : Decay f b B) (hr : ∀ M > B, (V f (band (13/15*M) M))⁻¹ ≤ 27/20)
    (N : ℕ) (hN : M ≤ N) (hm : 0 < M) (hs : s ⊆ band B M)
    (n : ℕ) (hy : 0 ≤ y) (ht : (13+2*n)*M ≤ t) :
    Control a m f ell s y t (-1) (b*(1/3)^n) := by
  induction N generalizing M s n with
  | zero => simp only [Nat.cast_zero] at hN;linarith
  | succ N ih =>
    by_cases hM : M ≤ B
    · rw [band_empty hM,subset_empty] at hs
      rw [hs]
      exact empty a m f ell hy (le_trans (by positivity) ht) (by norm_num) (by positivity)
    have hb' : 2 ≤ B := by linarith
    have hv := (h.regular hb' M).sub hs
    have hn : 13/15*M ≤ (N:ℝ) := by push_cast at hN;linarith
    have hh : (13+2*((n+1:ℕ):ℝ))*(13/15*M) ≤ t := by
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    have hs' : s ∩ band B (13/15*M) ⊆ band B (13/15*M) := inter_subset_right
    have hl := ih hn (by positivity) hs' (n+1) hh
    refine step (c:=b*(1/3)^n) hv hy inter_subset_left hl ?_
      (shrink_ratio h hb' (by linarith) hs (hr M (by linarith))) (by positivity) ?_
    · intro i hi e he _
      rw [neg_neg]
      exact hd n hm (he.trans hs) (mul_nonneg hy (hv i hi).1)
        (by linarith [(mem_band.mp (hs hi)).2.2]) _ _
    · rw [pow_succ]
      linarith [show 0 ≤ b*(1/3)^n by positivity]

theorem top_lower (h : Dimension f k) (v : Valid f P) (hb : 0 ≤ b)
    (hp : 1 ≤ probLow P 3651 * (1+b))
    (hk : ((1:ℝ)/(13/15))^k < 27/20) : Bound f (-1) 13 b := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((h.ratio (a:=13/15)
    (by norm_num) (by norm_num)).eventually_lt_const hk)
  filter_upwards [decay h v hb hp,eventually_ge_atTop T,eventually_ge_atTop (10:ℝ)]
    with B hd h₁ h₂ M hm s hs y t hy ht a m
  simpa using tail_lower (a:=a) (m:=m) h h₂ hb hd
    (fun L hl => (hT L (by linarith)).le) ⌈M⌉₊ (Nat.le_ceil _) hm hs 0 hy (by simpa using ht)

end Sieve
end Irred21
