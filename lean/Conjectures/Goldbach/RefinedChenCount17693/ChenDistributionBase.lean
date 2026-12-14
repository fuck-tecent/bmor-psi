import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Shape
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Progressions
import Conjectures.Goldbach.RefinedChenCount17693.LiPrimeSieveWeights

/-!
Adapted from CGandGameEngineLearner/goldbach-proofs, Apache-2.0,
at c6a5a42cd0b842eec733443a0beacaa839792dba, under lean/Conjectures/Goldbach/
PortWangSieveS7ThirdBandSingleMarkUpper.Distribution and
WeakChenLi2026S1SieveLower.Sieve.Weights. The error in each dyadic
block is arbitrary. We use a zero expansion when the marked weight
is wholly supported below the low modulus cutoff.
-/
noncomputable section
namespace ChenMass.Progressions
open Finset Filter WangSieve Goldbach.Dyadic2k.HighModulus
open Dyadic2k.RI hiding progressionError DirichletGRH
open FIGold (smallMods upperSum)
open WeakChenS1.Wang (largeMods)
open private WeakChenS1.Wang.AP.split_error from Conjectures.Goldbach.RefinedChenCount17693.LiPrimeSieveWeights

variable {k N : ℕ} {w : ArithmeticFunction ℝ}

private theorem tau_bound {J : ℕ} (hj : 2 ≤ J)
    (h : ∀ d, |w d| ≤ (d.divisors.card : ℝ)^2) (d : ℕ) :
    |w d| ≤ ((J:ℝ)+1) * (d.divisors.card : ℝ)^J := by
  by_cases hd : d = 0
  · subst d
    simp only [ArithmeticFunction.map_zero, abs_zero]
    positivity
  have hc : (1:ℝ) ≤ d.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hd⟩
  exact (h d).trans ((pow_le_pow_right₀ hc hj).trans
    (le_mul_of_one_le_left (by positivity) (by simp)))

private theorem progression (hs : Supported (WeakChenS1.Wang.totalLevel k) w)
    (hc : ∀ d, w d ≠ 0 → Nat.Coprime N d) :
    upperSum N w = (N:ℝ) * oddTotientMass (WeakChenS1.Wang.totalLevel k) w +
      (weightedError (smallMods k N) w (progressionError N) +
        weightedError (largeMods k N) w (progressionError N)) := by
  rw [← WeakChenS1.Wang.AP.split_error k N _ hc]
  exact FIGold.upper_expansion N _ _ (fun d hd => Classical.byContradiction fun hn => hd (hs d hn))

theorem raw_of_low (hs : Supported (lowCutoff k) w) :
    WangS1.RawSplit565 1 k (↑w : ℕ → ℝ) := by
  intro ν _ _
  refine ⟨0, 0, 0, 0, ?_, fun i => Fin.elim0 i, ?_⟩
  · simp only [univ_eq_empty, sum_empty]
    positivity
  intro r hr
  have hgt : lowCutoff k < r := (mem_Ioc.mp (mem_filter.mp hr).1).1
  rw [hs r fun h => hgt.not_ge h.2]
  simp

theorem eventual_uniform (hgrh : DirichletGRH) (high : WangS1.WindowHigh565)
    (J : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Even N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ w : ArithmeticFunction ℝ, Supported (WeakChenS1.Wang.totalLevel k) w →
        (∀ r, w r ≠ 0 → Nat.Coprime N r) →
        (∀ r, |w r| ≤ (r.divisors.card : ℝ)^2) →
        WangS1.RawSplit565 J k (↑w : ℕ → ℝ) →
        upperSum N w ≤ (N:ℝ) * oddTotientMass (WeakChenS1.Wang.totalLevel k) w +
          δ * base N := by
  have he : 0 < δ / 8 := by positivity
  filter_upwards [FIGold.low_estimate hgrh 3 _ he,
    high hgrh (J+J+4) _ he, eventually_ge_atTop 200] with k hlo hhi hk
  intro N heven hl hu w hsup hc hb hf
  have hN : 1 < N := by
    have h : 4 ≤ (2:ℕ)^k := by
      exact (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hl' := hlo N heven hl hu w (fun r _ => tau_bound (by decide : 2 ≤ 3) hb r)
  have hh' := hhi N heven hl hu w ⟨(fun r _ => tau_bound (by omega : 2 ≤ J+J+4) hb r),
    hf.window hk⟩
  change |weightedError (largeMods k N) w (progressionError N)| ≤ δ / 8 * scale k at hh'
  have hscale := mul_le_mul_of_nonneg_left
    (WeakChenS1.Wang.AP.dyadic_scale universal_half hN hl hu) he.le
  rw [progression hsup hc]
  refine add_le_add le_rfl ((add_le_add ((abs_le.mp hl').2.trans hscale)
    ((abs_le.mp hh').2.trans hscale)).trans_eq ?_)
  ring

end ChenMass.Progressions
end
