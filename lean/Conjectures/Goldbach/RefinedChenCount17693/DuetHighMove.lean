import Conjectures.Goldbach.RefinedChenCount17693.DuetHighEnergy
import Conjectures.Goldbach.RefinedChenCount17693.DuetBoxDefs
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenHighMove

/-!
SPDX-License-Identifier: Apache-2.0

Exposing the same explicit short-sequence condition allows us to apply
the moving-residue argument unchanged to two-prime boxes. The trimming
and rectangle identities are from nnzphy, the trilinear collection lemma
from qswsw (Goldbach-Proofs, Apache-2.0).
Upstream modules by nnzphy and qswsw
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c46408e8cfc7ba278353f68faebb1587bc62b920
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0d0371e439050f24097516f98ce9fdf93aacec4d
-/
noncomputable section
namespace DuetBox
open FIGold WangS1 Finset Filter Goldbach.Dyadic2k.HighModulus
open ChenBox (budget moving radius)
open scoped Classical
open private FIGold.trim_mask from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
open private FIGold.Rect.form_eq from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.Rect.mask_weight from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.Rect.mask_units from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private WangS1.collect from Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Progressions

private theorem short_ready (h : DirichletGRH) (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, ∀ B : Box k L, shortBudget J a (2^k) B.minor.D B.minor.coeff := by
  filter_upwards [Box.bdh h 8 (2*J+2) (r4ZeroBudget J a) (by decide)
    (by norm_num : (0:ℝ)<1/1000000)] with k hk
  intro L B d hd hd'
  rw [FIGold.trim_mask]
  exact hk L B d hd hd'

theorem blocks (hgrh : DirichletGRH) (h : AdaptedBound565 goodCost) (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, ∀ B : Box k L,
      BlockTest565 J k L B.ν (B.major.coeff * B.minor.coeff) (budget k a/2) := by
  have h' := adjusted_sum565 h adjusted_bad565 adjusted_mix565 adjusted_pp565
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [moving h' J 6 (a+4), WangS1.collect J a, Box.physical,
    short_ready hgrh J (r4CostPow J+2*(a+4+1)+2+1),
    ht.eventually r4_two_mem] with k hw hc hp hs h₂
  intro L B
  rw [B.nu_eq,← B.minor_eq]
  apply hc
  intro Q D R hscale hR γ ell hγ he hbox
  have hphys := hp L B
  have hi : Inside L B.major.coeff B.minor.coeff := B.sides_inside
  rw [FIGold.Rect.form_eq B.lower h₂ hphys hi Q D R γ ell]
  exact hw L B.even B.lower B.upper _ _ _ _ hphys hi (hs L B) Q D R hscale hR γ _
    hγ (FIGold.Rect.mask_weight L he) (FIGold.Rect.mask_units L ell) (hbox L)

theorem Box.weighted_centered {k L : ℕ} (B : Box k L)
    (h₂ : 2 ∈ r3Primes (2^k))
    (hp : R4Physical (2^k) 6 B.major.D B.minor.D B.major.coeff B.minor.coeff)
    (T : Finset ℕ) (w : ℕ → ℝ) :
    weightedError (T.filter (fun r => Nat.Coprime L r)) w B.err =
      weightedError T w (fun r => apCentered L r (B.major.coeff * B.minor.coeff)) := by
  unfold weightedError
  rw [sum_filter]
  refine sum_congr rfl fun r _ => ?_
  by_cases hc : Nat.Coprime L r
  · rw [ite_eq_left hc, ← B.centered_eq h₂ hp]
    simp only [hbCentered,apCentered,apKernel,ite_eq_left hc]
  · simp [apCentered,apKernel,hc]

theorem high_of_good (hgrh : DirichletGRH) (h : AdaptedBound565 goodCost) (J A : ℕ) :
    High J A := by
  let K := J+J+4
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [blocks hgrh h K (A+K+1), ChenBox.Box.split_budget K A, ht.eventually r4_two_mem,
    Box.physical, eventually_ge_atTop 200] with k hblock hb h₂ hp hk
  intro L B w hw
  rw [B.weighted_centered h₂ (hp L B)]
  have hl := Real.log_natCast_nonneg (2^k)
  have hc : 0 ≤ budget k (A+K+1)/2 := by unfold budget radius; positivity
  exact (hw.window hk hc (hblock L B)).trans hb

end DuetBox
end
