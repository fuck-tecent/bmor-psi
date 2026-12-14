import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenHighWindow
import Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Progressions

/-!
SPDX-License-Identifier: Apache-2.0

Moving-residue variance specialized to a box of three primes.

This adapts WangS1.adjusted_remainder565 and WangS1.common_of_mixed565 in
WeakChenLi2026S1SieveLower/Distribution/Progressions.lean. The smaller
sequence is no longer a grouping from the original prime identity. We keep
the shortBudget predicate explicit and use the independent GRH estimate
proved for our ordered products instead.
Source, Goldbach-Proofs, Apache-2.0
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c6a5a42cd0b842eec733443a0beacaa839792dba/lean/Conjectures/Goldbach/WeakChenLi2026S1SieveLower/Distribution
Upstream adaptations use logtrusoul's Dyadic2kLitHighModulusGhClosure,
Parts 011–019, and the Move modules of FouvryIwaniec1983GoldbachUpperBound34over9.
Upstream modules by nnzphy and qswsw
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c46408e8cfc7ba278353f68faebb1587bc62b920
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0d0371e439050f24097516f98ce9fdf93aacec4d
-/
noncomputable section
namespace ChenBox
open FIGold WangS1 Finset Filter Goldbach.Dyadic2k.HighModulus
open private FIGold.trim_mask from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.MotionEstimates
open private FIGold.Rect.form_eq from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.Rect.mask_weight from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private FIGold.Rect.mask_units from Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums
open private WangS1.collect from Conjectures.Goldbach.WeakChenLi2026S1SieveLower.Distribution.Progressions

theorem moving (h : AdaptedBound565 moveRemainder) (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Even L → 2^k ≤ 2*L → L ≤ 2^k →
      MixedMoveAt565 J P a k L (shortBudget J (r4CostPow J+2*(a+1)+2+1)) := by
  let b := r4CostPow J+2*(a+1)+2
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [adjusted_variance565 h J P b,ht.eventually (r4_outer_bound565 J),
    ht.eventually (move_replacement565 J (a+1)),trim_error565 J P (a+1),
    hlog.eventually_ge_atTop 2] with k hv hc he htrim hl
  intro L hL hlo hup
  dsimp only [MixedMoveAt565]
  intro M N B A hp hi ha Q D R hs hr γ ell hg hℓ hu hshape
  have hf := trim_physical hp L
  have hl' : 2 ≤ Real.log ((2^k:ℕ):ℝ) := hl
  have hl₀ : 0 < Real.log ((2^k:ℕ):ℝ) := by linarith
  have hq := hs.qpos
  have hd := hs.dpos
  have h₁ : ‖moveAverage (2^k) L M N Q D R B (trim L A) γ ell‖ ≤
      (((2^k:ℕ):ℝ) / (Real.log ((2^k:ℕ):ℝ))^(a+1))/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (move_cauchy _ _ _ _ _ _ _ _ _ _ _).trans ?_
    refine (mul_le_mul (hc P M N Q D R B A γ hp hs hg)
      (hv L hL hlo hup M N B A hp ha Q D R hs hr ell hℓ hu hshape)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
    exact r4_absorb (by positivity) (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast hp.upper) hl' _ _
  have h₂ := he L hL hlo hup P M N Q D R B (trim L A) γ ell hf (trim_inside hi) hs hg hℓ
  have h₃ := norm_sub_le (moveAverage (2^k) L M N Q D R B (trim L A) γ ell)
    (moveAverage (2^k) L M N Q D R B (trim L A) γ ell -
      moveForm (2^k) L Q D R γ ell (r4Rect L M N B (trim L A)))
  rw [sub_sub_cancel] at h₃
  have h₄ := h₃.trans ((add_le_add h₁ h₂).trans_eq (add_halves _))
  have h₅ := htrim L hL hlo hup M N B A hp hi Q D R hs γ ell hg hℓ hu
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h₅ h₄).trans ?_)
  rw [← two_mul, pow_succ (Real.log _) a]
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  convert mul_le_mul_of_nonneg_right hl'
    (show 0 ≤ ((2^k:ℕ):ℝ) * (Real.log ((2^k:ℕ):ℝ))^a by positivity) using 1 <;> ring

private theorem short_ready (h : DirichletGRH) (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, ∀ B : Box k L, shortBudget J a (2^k) B.shorter B.aShort := by
  filter_upwards [Box.bdh h 8 (2*J+2) (r4ZeroBudget J a) (by decide)
    (by norm_num : (0:ℝ)<1/1000000)] with k hk
  intro L B d hd hd'
  rw [FIGold.trim_mask]
  exact hk L B d hd hd'

theorem blocks (hgrh : DirichletGRH) (h : AdaptedBound565 goodCost) (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, ∀ B : Box k L,
      BlockTest565 J k L B.ν (B.bLong * B.aShort) (budget k a/2) := by
  have h' := adjusted_sum565 h adjusted_bad565 adjusted_mix565 adjusted_pp565
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [moving h' J 6 (a+4), WangS1.collect J a, Box.physical,
    short_ready hgrh J (r4CostPow J+2*(a+4+1)+2+1),
    ht.eventually r4_two_mem] with k hw hc hp hs h₂
  intro L B
  rw [B.nu_eq]
  apply hc
  intro Q D R hscale hR γ ell hγ he hbox
  have hphys := hp L B
  have hi : Inside L B.bLong B.aShort := B.sides_inside
  rw [FIGold.Rect.form_eq B.lower h₂ hphys hi Q D R γ ell]
  exact hw L B.even B.lower B.upper _ _ _ _ hphys hi (hs L B) Q D R hscale hR γ _
    hγ (FIGold.Rect.mask_weight L he) (FIGold.Rect.mask_units L ell) (hbox L)

theorem high_of_good (hgrh : DirichletGRH) (h : AdaptedBound565 goodCost) (J A : ℕ) :
    High J A := by
  let K := J+J+4
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [blocks hgrh h K (A+K+1), Box.split_budget K A, ht.eventually r4_two_mem,
    Box.physical, eventually_ge_atTop 200] with k hblock hb h₂ hp hk
  intro L B w hw
  rw [B.weighted_centered h₂ (hp L B)]
  have hl := Real.log_natCast_nonneg (2^k)
  have hc : 0 ≤ budget k (A+K+1)/2 := by unfold budget radius; positivity
  exact (hw.window hk hc (hblock L B)).trans hb

end ChenBox
end
