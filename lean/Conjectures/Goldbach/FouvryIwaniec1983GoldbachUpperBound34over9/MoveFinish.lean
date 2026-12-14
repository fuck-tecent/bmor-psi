import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.MoveExpansion
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.MoveZero
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.MoveReplace
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.MoveTrim
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.MoveBad
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.MoveMixed
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.MovePP

/-!
# From the nonzero frequencies to moving residue rectangles

We first discard the terms in the short sequence that are not coprime
to the target. The resulting residue mask can be included in the
character estimate. In the stationary term we may sum over all outer
factors again by positivity of the variance.

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure Parts 011-012
(Apache-2.0).
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus

theorem variance_bound (h : MoveBound moveRemainder) (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
      ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → shortBudget J (a+1) H N A →
      ∀ Q D R : ℕ, R4Scale H (r4X H N) Q D R →
      (R:ℝ) ≤ (H:ℝ)^(53/100-r4X H N) →
      ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell → RightUnits L ell →
      moveVariance H L M N Q D R (trim L A) ell ≤ r4V0 H M N Q D a := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [h J P (a+1), ht.eventually (r5_replacement J (a+1)),
    ht.eventually r4_zero_sum,hlog.eventually_ge_atTop (4+2*r5Integral)] with k hb he hz hl
  dsimp only
  intro L hL hlo hup M N B A hp ha Q D R hs hr ell hℓ hu'
  let H : ℕ := 2^k
  have hI := r5_integral_nonneg
  have hf := trim_physical hp L
  have hpos : 0 < L := by
    have : 0 < (2 : ℕ)^k := by positivity
    omega
  have hu := hb L hL hlo hup M N B (trim L A) hf (trim_units L A) Q D R hs hr ell hℓ hu'
  unfold moveRemainder at hu
  have hm := move_smooth H L M N Q D R (trim L A) ell
  have hv := he _ _ _ _ _ _ _ _ _ hf hs hℓ
  have h₀ := (move_zero_main_le H L N Q D R ell (fun n => (trim L A n : ℂ))).trans
    (hz J (a+1) P M N Q D R B A hp hs ell hℓ _ (ha L hpos hup))
  have h₁ : r5Integral * M * moveZeroMain H L N Q D R ell (fun n => (trim L A n:ℂ)) ≤
      r5Integral * r4V0 H M N Q D (a+1) := by
    exact (mul_le_mul_of_nonneg_left h₀ (show 0 ≤ r5Integral * M by positivity)).trans_eq
      (by unfold r4V0; ring)
  have hl' : 4+2*r5Integral ≤ Real.log H := hl
  have ht' := r5_pay M N Q D a hl' (by linarith)
  refine (move_split _ _ _ _ _ _ _ _ _).trans ?_
  unfold H at *
  linarith only [hu,hm,hv,h₁,ht']

theorem move_of_remainder (h : MoveBound moveRemainder) : MoveW := by
  intro hgrh J P a
  let b := r4CostPow J+2*(a+1)+2
  refine ⟨shortBudget J (b+1),short_available hgrh J (b+1),?_⟩
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht
  filter_upwards [variance_bound h J P b,ht.eventually (r4_outer_bound J),
    ht.eventually (move_replacement J (a+1)),trim_error J P (a+1),
    hlog.eventually_ge_atTop 2] with k hv hc he htrim hl
  intro L hL hlo hup
  dsimp only [MoveWAt]
  intro M N B A hp hi ha Q D R hs hr γ ell hg hℓ hu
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
      (hv L hL hlo hup M N B A hp ha Q D R hs hr ell hℓ hu)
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

theorem move_of_good (hj : MoveBound goodCost) : MoveW :=
  move_of_remainder (move_bound_of_four hj bad_bound mixed_bound pp_bound)

end FIGold
