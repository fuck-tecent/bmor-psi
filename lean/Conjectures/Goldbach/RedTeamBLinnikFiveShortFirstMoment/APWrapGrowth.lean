import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RWheelCompare

/- The pointwise divisor estimate and boundary budget adapt the Goldbach
   project authors’ BlueLinnikSubpowerTripleVariance.WheelCompare
   (FiberWrapGrowth), allowing a varying sieve level R. -/
noncomputable section
open Finset Filter GBLin.ShiftSel LinnikK3Outside.SteppedVariance
namespace Five.AP.Cyclic

private theorem bounded_series {R n : ℕ} {α : ℕ → ℝ} {B : ℝ}
    (hn : 0 < n) (hB : 0 ≤ B) (hα : ∀ q ∈ Icc 1 R, |α q| ≤ B) :
    |series R α n| ≤ (n.divisors.card:ℝ) * B := by
  let s := (Icc 1 R).filter (fun q => q ∣ n)
  have hsub : s ⊆ n.divisors := fun _ h =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, hn.ne'⟩
  simp only [series, Int.natCast_dvd_natCast, ← sum_filter]
  calc
    _ ≤ ∑ q ∈ s, |α q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ s, B := sum_le_sum fun _ h => hα _ (mem_filter.mp h).1
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) hB

theorem growth (u : ℝ → ℝ) (hu : ∀ x, |u x| ≤ 1)
    (hz : ∀ x : ℝ, 1 ≤ x → u x = 0)
    : ∃ C : ℝ, 0 < C ∧ ∀ {N R : ℕ}, 1 ≤ N → 2 ≤ R → R ≤ N → 1 ≤ G u R 2 →
      ∀ n : ℕ, 0 < n → n ≤ N → |F u R n| ≤ C * (N:ℝ)^(0.2:ℝ) := by
  obtain ⟨A,hA,hcoef⟩ := coefficient_cost 0.1 (by norm_num)
  obtain ⟨B,hB,hdiv⟩ := InverseCompletion.farey_divisors_card_le_rpow 0.1 (by norm_num)
  refine ⟨B*A, by positivity, ?_⟩
  intro N R hN hR hRN hg n hn hn'
  have ha : (R:ℝ)^(0.1:ℝ) ≤ (N:ℝ)^(0.1:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hRN) (by norm_num)
  have hb : (n:ℝ)^(0.1:ℝ) ≤ (N:ℝ)^(0.1:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn') (by norm_num)
  rw [F, ← series_eq u hR hz, abs_div, abs_of_nonneg (zero_le_one.trans hg)]
  calc
    _ ≤ |series (R ^ 2) (sqCoef u R) n| :=
      div_le_self (abs_nonneg _) hg
    _ ≤ (n.divisors.card : ℝ) * (A * (R:ℝ)^(0.1:ℝ)) :=
      bounded_series hn (by positivity) (hcoef _ _ hR hu).1
    _ ≤ (B * (N:ℝ)^(0.1:ℝ)) * (A * (N:ℝ)^(0.1:ℝ)) :=
      mul_le_mul ((hdiv n hn).trans (mul_le_mul_of_nonneg_left hb (by positivity)))
        (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity : (0:ℝ) < N)]
      norm_num

theorem errors {M : ℕ} (hM : 0 < M) {ε C : ℝ} (he : 0 < ε) (B : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ H : ℝ, H ≤ ((M*T:ℕ):ℝ)^(0.281:ℝ) →
      C * ((M*T:ℕ):ℝ)^(0.999998:ℝ) + 2*H*(B * ((M*T:ℕ):ℝ)^(0.2:ℝ))^2 ≤ ε*T := by
  have hlim : Tendsto (fun T : ℕ => ((M*T:ℕ):ℝ)^(0.000002:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (0.000002 : ℝ))).comp
      (tendsto_natCast_atTop_atTop.comp (GBLin.Fiber.Wrap.mul_atTop hM))
  filter_upwards [hlim.eventually_ge_atTop (((C+2*B^2)*M) / ε), eventually_gt_atTop 0]
    with T hlarge ht H hpow
  have hn : (0:ℝ) < ((M*T:ℕ):ℝ) := by positivity
  have hn' : (1:ℝ) ≤ ((M*T:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hM ht
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (M:ℝ))
  calc
    _ ≤ (C * ((M*T:ℕ):ℝ)^(0.999998:ℝ) + 2 * ((M*T:ℕ):ℝ)^(0.281:ℝ) *
        (B * ((M*T:ℕ):ℝ)^(0.2:ℝ))^2) * M := by
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by norm_num)) (sq_nonneg _))) (by positivity)
    _ = (C * ((M*T:ℕ):ℝ)^(0.999998:ℝ) + 2 * B^2 * ((M*T:ℕ):ℝ)^(0.681:ℝ)) * M := by
      rw [show (0.681:ℝ) = 0.281 + (0.2+0.2) by norm_num, Real.rpow_add hn, Real.rpow_add hn]
      ring
    _ ≤ (C * ((M*T:ℕ):ℝ)^(0.999998:ℝ) + 2 * B^2 * ((M*T:ℕ):ℝ)^(0.999998:ℝ)) * M := by
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)) (by positivity))) (by positivity)
    _ = ((M*T:ℕ):ℝ)^(0.999998:ℝ) * ((C + 2*B^2) * M) := by ring
    _ ≤ ((M*T:ℕ):ℝ)^(0.999998:ℝ) * (((M*T:ℕ):ℝ)^(0.000002:ℝ) * ε) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp hlarge) (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← Real.rpow_add hn, show (0.999998:ℝ) + 0.000002 = 1 by norm_num,
        Real.rpow_one, Nat.cast_mul]
      ring

end Five.AP.Cyclic
