import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Main

namespace Conjectures.Goldbach.KcShiftLem122Aux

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

end Conjectures.Goldbach.KcShiftLem122Aux

theorem Conjectures.Goldbach.KcShiftLem122BadCharacters : (∀ ζ : ℝ, 5 / 6 ≤ ζ → ∀ K : ℝ, 0 < K → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let L := Real.log x;
  let bad := fun (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) => χ.IsPrimitive ∧ 1 < d ∧ ∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * L ^ (-ζ) * (Real.log L) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4;
  (∀ p : Σ d : ℕ, DirichletCharacter ℂ d, (∃ (_ : NeZero p.1), bad p.1 p.2 ∧ (p.1 : ℝ) ≤ Real.exp (L ^ (1 / 2 : ℝ))) →
      ∀ q : Σ d : ℕ, DirichletCharacter ℂ d, (∃ (_ : NeZero q.1), bad q.1 q.2 ∧ (q.1 : ℝ) ≤ Real.exp (L ^ (1 / 2 : ℝ))) → p = q) ∧
  (∀ p : Σ d : ℕ, DirichletCharacter ℂ d, (∃ (_ : NeZero p.1), bad p.1 p.2 ∧ (p.1 : ℝ) ≤ Real.exp (L ^ (1 / 2 : ℝ))) →
      ∃ (_ : NeZero p.1), (∀ a : ZMod p.1, (p.2 a).im = 0) ∧ L ^ K < (p.1 : ℝ)) ∧
  (∀ F : Finset (Σ d : ℕ, DirichletCharacter ℂ d), (∀ p ∈ F, ∃ (_ : NeZero p.1), bad p.1 p.2 ∧ (p.1 : ℝ) ≤ x ^ 4) →
      (F.card : ℝ) ≤ Real.exp (L ^ (1 - ζ) * (Real.log L) ^ 3))) := by
  classical
  intro ζ hζ K _
  obtain ⟨x₀, hx₀, hthreshold⟩ := Conjectures.Goldbach.KcShiftLem122Aux.threshold ζ hζ
  refine ⟨x₀, hx₀, ?_⟩
  intro x hx
  have noBad (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) :
      ¬ (χ.IsPrimitive ∧ 1 < d ∧ ∃ s : ℂ, DirichletCharacter.LFunction χ s = 0 ∧
        1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s.re ∧
        |s.im| ≤ x ^ 4) := by
    rintro ⟨hprim, hd, s, hz, hnear, _⟩
    exact Conjectures.Goldbach.KcShiftLem122Aux.badImpossible (hthreshold x hx) d χ hprim hd s hz hnear
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨inst, hbad, _⟩ := hp
    exact (@noBad p.1 inst p.2 hbad).elim
  · intro p hp
    obtain ⟨inst, hbad, _⟩ := hp
    exact (@noBad p.1 inst p.2 hbad).elim
  · intro F hF
    have hEmpty : F = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨inst, hbad, _⟩ := hF p hp
      exact @noBad p.1 inst p.2 hbad
    rw [hEmpty, Finset.card_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le
