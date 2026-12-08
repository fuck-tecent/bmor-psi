import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Main

namespace Conjectures.Goldbach.KcShiftLem123V2Aux

open Filter Topology

theorem threshold (ζ : ℝ) (hζ : 5 / 6 ≤ ζ) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      1 / 2 ≤ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 := by
  have hpos : 0 < ζ := by linarith
  have hlim := (isLittleO_log_rpow_rpow_atTop 2 hpos).tendsto_div_nhds_zero.comp
    Real.tendsto_log_atTop
  have he : ∀ᶠ x : ℝ in atTop,
      (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ ζ < 1 / 4 := by
    simpa only [Function.comp_apply, Real.rpow_two] using
      hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨x₀, h⟩ := eventually_atTop.1 he
  refine ⟨max 3 x₀, le_max_left _ _, ?_⟩
  intro x hx
  have hx₃ : 3 ≤ x := (le_max_left _ _).trans hx
  have hh := h x ((le_max_right _ _).trans hx)
  rw [Real.rpow_neg (Real.log_nonneg (by linarith : 1 ≤ x))]
  rw [div_eq_mul_inv] at hh
  linarith only [hh]

theorem badImpossible {x ζ : ℝ}
    (hx : 1 / 2 ≤ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2)
    (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (hprim : χ.IsPrimitive)
    (hd : 1 < d) (s : ℂ) (hz : DirichletCharacter.LFunction χ s = 0)
    (hnear : 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s.re) : False := by
  have hnon : χ ≠ 1 := by
    rintro rfl
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hprim
    omega
  exact LFunction_ne_zero_of_half_lt_re d χ s (hx.trans_lt hnear) (Or.inl hnon) hz

end Conjectures.Goldbach.KcShiftLem123V2Aux

theorem Conjectures.Goldbach.KcShiftLem123ExceptionalShiftsRareV2 : (let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ; ∀ ζ : ℝ, 5 / 6 ≤ ζ → ∀ A₀ : ℝ, 0 < A₀ → ∀ A : ℝ, 0 < A → ∀ As : ℝ, 1 ≤ As → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let L := Real.log x;
  (∀ Y : ℝ, 1 ≤ Y → Y ≤ x → (((@Finset.filter ℕ (bad x ζ A₀) (Classical.decPred (bad x ζ A₀)) (Finset.Icc 1 (Nat.floor Y))).card : ℝ) ≤ Y * L ^ (-A))) ∧
  (∀ H : ℕ, 1 ≤ H → (H : ℝ) ≤ x → (∏ p ∈ H.primeFactors, (p : ℝ)) ≤ L ^ As → ¬ bad x ζ A₀ H) ∧
  (∀ f : ℕ, 1 ≤ f → (f : ℝ) ≤ L ^ As →
    (((@Finset.filter ℕ (fun l : ℕ => Nat.Prime l ∧ bad x ζ A₀ (f * l)) (Classical.decPred _) (Finset.Icc 1 (Nat.floor (x / (f : ℝ))))).card : ℝ) ≤ Real.exp (L ^ (1 - ζ) * (Real.log L) ^ 4)))) := by
  classical
  intro bad ζ hζ A₀ _ A _ As _
  obtain ⟨x₀, hx₀, hthreshold⟩ := Conjectures.Goldbach.KcShiftLem123V2Aux.threshold ζ hζ
  refine ⟨x₀, hx₀, ?_⟩
  intro x hx L
  have hL : 0 ≤ L := Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)
  have noBad : ∀ H : ℕ, ¬ bad x ζ A₀ H := by
    rintro H ⟨d, inst, χ, hprim, hd, ⟨s, hz, hnear, _⟩, _⟩
    exact Conjectures.Goldbach.KcShiftLem123V2Aux.badImpossible (hthreshold x hx) d χ hprim hd s hz hnear
  refine ⟨?_, ?_, ?_⟩
  · intro Y hY _
    have hcard : (@Finset.filter ℕ (bad x ζ A₀) (Classical.decPred (bad x ζ A₀))
        (Finset.Icc 1 (Nat.floor Y))).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro H hH
      exact noBad H (Finset.mem_filter.mp hH).2
    rw [hcard, Nat.cast_zero]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg hL _)
  · intro H _ _ _
    exact noBad H
  · intro f _ _
    have hcard : (@Finset.filter ℕ (fun l : ℕ => Nat.Prime l ∧ bad x ζ A₀ (f * l)) (Classical.decPred _)
        (Finset.Icc 1 (Nat.floor (x / (f : ℝ))))).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro l hl
      exact noBad _ ((@Finset.mem_filter ℕ _ (Classical.decPred _) _ l).mp hl).2.2
    rw [hcard, Nat.cast_zero]
    exact (Real.exp_pos _).le
