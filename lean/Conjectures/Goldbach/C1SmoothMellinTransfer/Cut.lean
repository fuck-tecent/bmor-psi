import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Shape

open Finset Filter Topology MeasureTheory Real
open scoped ContDiff
open scoped Classical
noncomputable section
namespace SmoothCOne


def cut (x : ℝ) := smoothTransition (16*x-1)*smoothTransition (1025-x)
def ψ (x : ℝ) := cut (1+x)
def veil (L x : ℝ) := ψ (x/L)

lemma cut_smooth : ContDiff ℝ ∞ cut := by
  have hs : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  unfold cut
  exact (hs.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 16*x-1))).mul
    (hs.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 1025-x)))

lemma cut_le (x : ℝ) : cut x ≤ 1 :=
  (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
    (smoothTransition.le_one _)

lemma cut_nn (x : ℝ) : 0 ≤ cut x :=
  mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)

lemma cut_out {x : ℝ} (hx : x ≤ 1/16 ∨ 1025 ≤ x) : cut x = 0 := by
  unfold cut
  rcases hx with h|h
  · rw [smoothTransition.zero_of_nonpos (by linarith : 16*x-1 ≤ 0),zero_mul]
  · rw [smoothTransition.zero_of_nonpos (by linarith : 1025-x ≤ 0),mul_zero]

lemma cut_one {x : ℝ} (hx : 1/8 ≤ x) (hy : x ≤ 1024) : cut x = 1 := by
  unfold cut
  rw [smoothTransition.one_of_one_le (by linarith : 1 ≤ 16*x-1),
    smoothTransition.one_of_one_le (by linarith : 1 ≤ 1025-x), mul_one]

lemma ψ_smooth : ContDiff ℝ ∞ ψ :=
  cut_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 1+x))

lemma ψ_compact : HasCompactSupport ψ := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-1:ℝ)) (b:=1024))
  intro x hx
  change -1 ≤ x ∧ x ≤ 1024
  by_contra! hh
  apply hx
  unfold ψ
  apply cut_out
  by_cases h : -1 ≤ x
  · right;have ht := hh h;linarith
  · left;linarith

lemma veil_smooth (L : ℝ) : ContDiff ℝ ∞ (veil L) :=
  ψ_smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => x/L))
lemma veil_nn (L x : ℝ) : 0 ≤ veil L x := cut_nn _
lemma veil_le (L x : ℝ) : veil L x ≤ 1 := cut_le _

lemma veil_one {L x : ℝ} (hL : 0 < L) (hx : -(7*L/8) ≤ x) (hy : x ≤ 1023*L) :
    veil L x = 1 := by
  apply cut_one
  · have := (le_div_iff₀ hL).mpr (by linarith : -(7/8:ℝ)*L ≤ x)
    linarith
  · have := (div_le_iff₀ hL).mpr hy
    linarith

lemma ψ_int : Integrable ψ :=
  ψ_smooth.continuous.integrable_of_hasCompactSupport ψ_compact
lemma ψ_fint : Integrable (ft (liftC ψ)) := ft_int_smooth ψ_smooth ψ_compact
lemma veil_int {L : ℝ} (hL : 0 < L) : Integrable (veil L) := by
  unfold veil
  simpa only [div_eq_mul_inv,mul_comm _ L⁻¹] using
    ψ_int.comp_mul_left' (inv_pos.mpr hL).ne'

end SmoothCOne
