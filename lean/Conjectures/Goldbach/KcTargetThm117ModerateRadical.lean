import Conjectures.Goldbach.KcTargetThm113SmallRadical

namespace GoldbachRadicalExtension

theorem moderate_of_seven_repr
    (hcore : ∃ T : ℕ, ∀ N ≥ T, Even N →
      ((N.primeFactors.prod id : ℕ) : ℝ) ≤
        (⌊Real.exp ((Real.log (N : ℝ)) ^ (4 / 5 : ℝ))⌋₊ : ℝ) →
      ∃ (p q : ℕ) (r : Fin 7 → ℕ),
        Nat.Prime p ∧ Nat.Prime q ∧ (∀ i : Fin 7, Nat.Prime (r i)) ∧ Function.Injective r ∧
        (∏ i : Fin 7, (r i : ℝ)) ≤ (Real.log (N : ℝ)) ^ (6300000000 : ℝ) ∧
        N = p + (∏ i : Fin 7, r i) * q) :
(∃ C : ℝ, 0 ≤ C ∧
∀ th : ℝ, 0 < th → th ≤ 7 / 10 → ∀ Ups : ℝ, 1 ≤ Ups →
  ∃ Ast : ℝ, 1 ≤ Ast ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ N : ℕ, (X : ℝ) ≤ (N : ℝ) → (N : ℝ) ≤ 2 * X → Even N →
      ((N.primeFactors.prod (fun p => p) : ℕ) : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ th) →
      (∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f), χ.IsPrimitive → (∀ n : ℕ, (χ (n : ZMod f)).im = 0) →
        (f : ℝ) ≤ Real.exp (3 * (Real.log X) ^ th) →
        (∃ β : ℝ, 1 - 2 * (Real.log X) ^ (-(19 / 20 : ℝ)) < β ∧ DirichletCharacter.LFunction χ (β : ℂ) = 0) →
        ¬ ((Real.log X) ^ Ups < (f : ℝ) ∧ ((f / Nat.gcd f N : ℕ) : ℝ) ≤ (Real.log X) ^ Ast)) →
      ∃ (p q : ℕ) (r : Fin 7 → ℕ),
        Nat.Prime p ∧ Nat.Prime q ∧ (∀ i : Fin 7, Nat.Prime (r i)) ∧ Function.Injective r ∧
        (∏ i : Fin 7, (r i : ℝ)) ≤ (Real.log (N : ℝ)) ^ C ∧
        N = p + (∏ i : Fin 7, r i) * q) := by
  obtain ⟨T, hT⟩ := hcore
  refine ⟨6300000000, by norm_num, ?_⟩
  intro th _ hth Ups _
  refine ⟨1, by norm_num, max (T : ℝ) (Real.exp 1), ?_⟩
  intro X hX N hXN _ heven hrad _
  have hNT : T ≤ N := by
    exact_mod_cast ((le_max_left (T : ℝ) (Real.exp 1)).trans (hX.trans hXN))
  have hN : Real.exp 1 ≤ (N : ℝ) :=
    (le_max_right (T : ℝ) (Real.exp 1)).trans (hX.trans hXN)
  have hlog : 1 ≤ Real.log (N : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hN
  have hp := Real.rpow_le_rpow_of_exponent_le hlog
    (hth.trans (by norm_num : (7 / 10 : ℝ) ≤ 4 / 5))
  have hbound := hrad.trans (Real.exp_le_exp.mpr hp)
  have hfloor : N.primeFactors.prod id ≤
      ⌊Real.exp ((Real.log (N : ℝ)) ^ (4 / 5 : ℝ))⌋₊ :=
    Nat.le_floor hbound
  exact hT N hNT heven (by exact_mod_cast hfloor)

end GoldbachRadicalExtension

theorem Conjectures.Goldbach.KcTargetThm117ModerateRadical : (∃ C : ℝ, 0 ≤ C ∧
∀ th : ℝ, 0 < th → th ≤ 7 / 10 → ∀ Ups : ℝ, 1 ≤ Ups →
  ∃ Ast : ℝ, 1 ≤ Ast ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ N : ℕ, (X : ℝ) ≤ (N : ℝ) → (N : ℝ) ≤ 2 * X → Even N →
      ((N.primeFactors.prod (fun p => p) : ℕ) : ℝ) ≤ Real.exp ((Real.log (N : ℝ)) ^ th) →
      (∀ (f : ℕ) [NeZero f] (χ : DirichletCharacter ℂ f), χ.IsPrimitive → (∀ n : ℕ, (χ (n : ZMod f)).im = 0) →
        (f : ℝ) ≤ Real.exp (3 * (Real.log X) ^ th) →
        (∃ β : ℝ, 1 - 2 * (Real.log X) ^ (-(19 / 20 : ℝ)) < β ∧ DirichletCharacter.LFunction χ (β : ℂ) = 0) →
        ¬ ((Real.log X) ^ Ups < (f : ℝ) ∧ ((f / Nat.gcd f N : ℕ) : ℝ) ≤ (Real.log X) ^ Ast)) →
      ∃ (p q : ℕ) (r : Fin 7 → ℕ),
        Nat.Prime p ∧ Nat.Prime q ∧ (∀ i : Fin 7, Nat.Prime (r i)) ∧ Function.Injective r ∧
        (∏ i : Fin 7, (r i : ℝ)) ≤ (Real.log (N : ℝ)) ^ C ∧
        N = p + (∏ i : Fin 7, r i) * q) := by
  exact GoldbachRadicalExtension.moderate_of_seven_repr GoldbachRadicalExtension.seven_repr
