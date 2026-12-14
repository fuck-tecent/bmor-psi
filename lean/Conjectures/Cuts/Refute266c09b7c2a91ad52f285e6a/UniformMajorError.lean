import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.SmoothedMajor
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.FrozenAnnulus
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.WindowTail
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset MeasureTheory AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Interval
namespace SignedArcs

noncomputable def smoothPageError (X K U A B : ℝ) : ℝ :=
  (A+4*Real.pi*B)*K^2*(2*U+4*Real.log X+2*Real.sqrt X*Real.log X+1)

theorem uniform_smoothed_major (w : ℝ → ℂ) {N q : ℕ}
    (hN : 1≤N) (hq : 1≤q) {a : ℤ} (ha : a.natAbs.Coprime q) {K U v A B : ℝ}
    (hK : 1≤K) (hqK : (q:ℝ)≤K) (hU : 0≤U) (hv : |v|≤2*K)
    (hA : 0≤A) (hB : 0≤B)
    (hψ : ∀ k∈Icc 1 N, |Chebyshev.psi k-k|≤U)
    (hchar : ∀ k∈Icc 1 N, ∀ χ : DirichletCharacter ℂ q, χ≠1 → ‖psiChar k χ‖≤U)
    (hw : ContDiff ℝ 1 w) (hw0 : w 0=0) (hw1 : w 1=0)
    (hw' : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖deriv w t‖≤A)
    (hwB : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖w t‖≤B) :
    ‖windowLogPrimeSum w N ((a:ℝ)/q+v/N) -
      rationalSlope q*((N:ℂ)*(∫ t in (0:ℝ)..1, w t*WeightedTwists.expTwist v t))‖ ≤
      smoothPageError N K U A B := by
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hK0 : 0≤K := zero_le_one.trans hK
  have hL := Real.log_nonneg hN1
  have hφ : (q.totient:ℝ)≤K := (Nat.cast_le.mpr (Nat.totient_le q)).trans hqK
  have hL2 : (1/2:ℝ)≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogq : Real.log q/Real.log 2 ≤ 2*K := by
    apply (div_le_iff₀ (Real.log_pos one_lt_two)).2
    have h := (Real.log_le_self (zero_le_one.trans hq1)).trans hqK
    have hh := mul_le_mul_of_nonneg_right hL2 (show 0≤2*K by positivity)
    nlinarith only [h,hh]
  have h₁ : U+2*(Real.log q/Real.log 2*Real.log N)+(q.totient:ℝ)*U+
      2*Real.sqrt N*Real.log N+1 ≤ K*(2*U+4*Real.log N+2*Real.sqrt N*Real.log N+1) := by
    have h1 := mul_le_mul_of_nonneg_right hφ hU
    have h2 := mul_le_mul_of_nonneg_right hlogq hL
    have h3 := mul_le_mul_of_nonneg_right hK hU
    have h4 := mul_le_mul_of_nonneg_right hK (show 0≤2*Real.sqrt N*Real.log N+1 by positivity)
    nlinarith only [h1,h2,h3,h4]
  have h₂ : A+2*Real.pi* |v| * B ≤ (A+4*Real.pi*B)*K := by
    have h1 := mul_le_mul_of_nonneg_right hv (show 0≤2*Real.pi*B by positivity)
    have h2 := mul_le_mul_of_nonneg_right hK hA
    nlinarith only [h1,h2]
  refine (smoothed_principal_major_approx w hN hq ha hU hU hψ hchar hw hw0 hw1 hw' hwB).trans ?_
  unfold smoothPageError
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)

end SignedArcs
