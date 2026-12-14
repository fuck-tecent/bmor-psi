import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.BufferHighDefs

/-! Translation and convexity extend GBLin.Fiber.site_high to an arbitrary average.
The argument for the constant coefficient is adapted from the original
BlueLinnikSubpowerTripleVariance, CycleBound (now in UnitEnergy). -/
noncomputable section
namespace Five.Line
open Finset Filter GBLin GBLin.Fiber
open scoped BigOperators ComplexConjugate
open LinnikK3Outside.SteppedVariance (model)
variable {T : ℕ} [NeZero T]

private theorem amp_translate (v j : ZMod T) (f : ZMod T → ℝ) :
    amp (fun t => f (t+v)) j = amp f j := by
  have he : Fiber.coef (fun t => (f (t+v):ℂ)) j =
      Fiber.coef (fun t => (f t:ℂ)) j * phase v j := by
    rw [Fiber.coef, Fiber.coef, expect_mul]
    symm
    refine Fintype.expect_equiv (Equiv.subRight v) _ _ fun t => ?_
    simp only [Equiv.subRight_apply, sub_add_cancel, phase_waves.sub,
      map_mul, starRingEnd_apply, star_star, mul_assoc]
  rw [amp, he, norm_mul, phase_waves.unit, mul_one, amp]

private theorem high_avg_le {d m : ℕ} (h : Fin d → Fin m → ZMod T)
    {I : Finset ℕ} (hI : I.Nonempty) (f : ℕ → ZMod T → ℝ) (v : ℕ → ZMod T)
    {δ : ℝ} (hf : ∀ i ∈ I, high h (f i) ≤ δ) :
    high h (fun t => 𝔼 i ∈ I, f i (t+v i)) ≤ δ := by
  have hp (j : ZMod T) :
      amp (fun t => 𝔼 i ∈ I, f i (t+v i)) j ^ 2 ≤ 𝔼 i ∈ I, amp (f i) j ^ 2 := by
    let B := fun i => Fiber.coef (fun t => (f i (t+v i):ℂ)) j
    have ha : amp (fun t => 𝔼 i ∈ I, f i (t+v i)) j = ‖𝔼 i ∈ I, B i‖ := by
      simp only [amp, Fiber.coef, Complex.ofReal_expect, expect_mul, B]
      rw [expect_comm]
    have hB (i : ℕ) : ‖B i‖ = amp (f i) j := amp_translate (v i) j (f i)
    rw [ha]
    refine (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 2).trans ?_
    simpa only [hB, one_pow, expect_const hI, mul_one] using
      expect_mul_sq_le_sq_mul_sq I (fun i => ‖B i‖) (fun _ => 1)
  unfold high
  apply (sum_le_sum (fun j _ => hp j)).trans
  rw [← expect_sum_comm]
  exact (expect_le_expect hf).trans_eq (expect_const hI _)

private theorem amp_center {j : ZMod T} (hj : j ≠ 0) (f : ZMod T → ℝ) :
    amp f j = amp (f-1) j := by
  have h := phase_orth 0 j
  have h₀ (t : ZMod T) : phase t 0 = 1 := by simp [phase_char]
  simp only [h₀, ite_eq_right (Ne.symm hj), one_mul] at h
  have h1 : Fiber.coef (1 : ZMod T → ℂ) j = 0 := by
    simp [Fiber.coef, Fintype.expect_eq_sum_div_card, h]
  have he : (fun t => ((f-1) t:ℂ)) = (fun t => (f t:ℂ)) - 1 := by
    ext t
    simp
  rw [amp, amp, he, coef_sub, h1, sub_zero]

private theorem transfer_high {d m : ℕ} [NeZero d] [NeZero m]
    (h : Fin d → Fin m → ZMod T) (f g : ZMod T → ℝ) {ε : ℝ} (he : 0 < ε)
    (hf : high h (f-g) ≤ min ε (ε^2) / 4)
    (hg : (𝔼 t, (g t - 1)^2) ≤ min ε (ε^2) / 4) :
    |(𝔼 t, f t) - 1| ≤ ε ∧
    (∑ j ∈ (univ.erase (0:ZMod T)).filter
      (fun j => 0.5221 < CP.density phase h j), amp f j ^ 2) ≤ ε := by
  have hg' : high h (g-1) ≤ min ε (ε^2) / 4 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity)) ?_
    rw [← parseval]
    simpa only [Pi.sub_apply, Pi.one_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hg
  have hb : high h (f-1) ≤ min ε (ε^2) := by
    have h' := high_add h (f-g) (g-1)
    rw [sub_add_sub_cancel] at h'
    linarith only [h', hf, hg']
  constructor
  · have hs := (high_mean h (f-1)).trans (hb.trans (min_le_right _ _))
    simp only [Pi.sub_apply, Pi.one_apply, expect_sub_distrib, Fintype.expect_const] at hs
    exact (sq_le_sq.mp hs).trans_eq (abs_of_pos he)
  · refine le_trans ?_ (hb.trans (min_le_left _ _))
    simp only [high, show (5221:ℝ)/10000 = 0.5221 by norm_num]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (erase_subset (0:ZMod T) univ)) (fun _ _ _ => by positivity))
    refine sum_le_sum ?_
    intro j hj
    exact le_of_eq (congrArg (fun t : ℝ => t ^ 2) (amp_center
      (mem_erase.mp (mem_filter.mp hj).1).1 f))

theorem site_avg_high (M d : ℕ) [NeZero d] (hM : 0 < M) {ε : ℝ} (he : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ E : ℕ, 0 < E → E.Coprime M →
      (∀ p : ℕ, p.Prime → p ≤ Y → p ∣ M*E) →
      ∀ᶠ T : ℕ in atTop, ∀ [NeZero T] (m : ℕ) [NeZero m],
      shiftDiv d m M → aligned d m M T →
      ∀ (I : Finset ℕ) (r : ℕ → ℕ) (v : ℕ → ZMod T), I.Nonempty →
      (∀ i ∈ I, 0 < r i ∧ r i < M ∧ (r i).Coprime M) →
      (𝔼 t, (modelAvg M E I r v t - 1)^2) ≤ min ε (ε^2) / 4 →
      |(𝔼 t, buffer M T I r v t)-1| ≤ ε ∧
      (∑ j ∈ (univ.erase (0:ZMod T)).filter
        (fun j => 0.5221 < CP.density phase (shifts T M d m) j),
        amp (buffer M T I r v) j ^ 2) ≤ ε := by

  obtain ⟨Y, hY, h⟩ := site_high M d hM
    (show 0 < min ε (ε^2) / 4 by positivity)
  refine ⟨Y, hY, ?_⟩
  intro E hE hc hpr
  filter_upwards [h E hE hc hpr] with T hT
  intro _ m _ hd hal I r v hI hr hmodel
  refine transfer_high (shifts T M d m) _ _ he ?_ hmodel
  let f := fun (i : ℕ) (t : ZMod T) => primeSite M T (r i) t - model E (r i + M*t.val)
  have heq : buffer M T I r v - modelAvg M E I r v = fun t => 𝔼 i ∈ I, f i (t+v i) := by
    funext t
    simp only [Pi.sub_apply, buffer, modelAvg, f, expect_sub_distrib]
  rw [heq]
  exact high_avg_le _ hI f v (fun i hi =>
    hT m (r i) (hr i hi).1 (hr i hi).2.1 (hr i hi).2.2 hd hal)

end Five.Line
