import Mathlib

open Polynomial

namespace Conjectures.Goldbach.AntoPolyCuspidalCubicMonicIrreducibleConjecture_aux

theorem liftIrred (f : Polynomial ℤ) {d : ℕ} (hd : f.natDegree < d)
    (a p : ℤ) (hp : Prime p) (ha : p ^ 2 ∣ a) (hs : p ∣ 6) (hns : ¬ p ^ 2 ∣ 6) :
    Irreducible (X ^ d + (C a * f + C 6)) := by
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hd
  have ht : (C a * f + C 6).natDegree < d := by
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) hd
    · simpa using hd0
  have hm : (X ^ d + (C a * f + C 6)).Monic :=
    monic_X_pow_add (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr ht))
  have he : (X ^ d + (C a * f + C 6)).natDegree = d := by
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    rwa [natDegree_X_pow]
  apply irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    exact fun h => hp.not_isUnit (isUnit_of_dvd_one h)
  · intro i hi
    have hi' := coe_lt_degree.mp hi
    rw [he] at hi'
    rw [Ideal.mem_span_singleton, coeff_add, coeff_X_pow, ite_eq_right hi'.ne, zero_add,
      coeff_add, coeff_C_mul, coeff_C]
    refine dvd_add (dvd_mul_of_dvd_left ((dvd_pow_self p (by decide : 2 ≠ 0)).trans ha) _) ?_
    split
    · exact hs
    · exact dvd_zero _
  · rw [← natDegree_pos_iff_degree_pos, he]
    exact hd0
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_add, coeff_X_pow,
      ite_eq_right hd0.ne, zero_add, coeff_add, coeff_C_mul, coeff_C, ite_eq_left rfl]
    intro h
    exact hns ((dvd_add_right (dvd_mul_of_dvd_left ha (f.coeff 0))).mp h)
  · exact hm.isPrimitive

theorem unitForm {u : Polynomial ℤ} (hu : IsUnit u) : u = 1 ∨ u = -1 := by
  obtain ⟨z, hz, rfl⟩ := Polynomial.isUnit_iff.mp hu
  rcases Int.isUnit_iff.mp hz with rfl | rfl <;> simp

theorem atom {g : Polynomial ℤ} (hg : Irreducible g) (hc : g.coeff 1 = 0) :
    g.coeff 1 = 0 ∧ ¬ (g = 1 ∨ g = -1) ∧
      ∀ a b : Polynomial ℤ, a.coeff 1 = 0 → b.coeff 1 = 0 → g = a * b →
        ((a = 1 ∨ a = -1) ∨ (b = 1 ∨ b = -1)) := by
  refine ⟨hc, ?_, fun a b _ _ he => (hg.isUnit_or_isUnit he).imp unitForm unitForm⟩
  rintro (rfl | rfl) <;> exact hg.not_isUnit (by simp)

end Conjectures.Goldbach.AntoPolyCuspidalCubicMonicIrreducibleConjecture_aux

open Conjectures.Goldbach.AntoPolyCuspidalCubicMonicIrreducibleConjecture_aux

theorem Conjectures.Goldbach.AntoPolyCuspidalCubicMonicIrreducibleConjecture : (by
  classical
  exact
    let inCusp : Polynomial ℤ → Prop := fun f => f.coeff 1 = 0
    let isUnitCusp : Polynomial ℤ → Prop := fun u => u = 1 ∨ u = -1
    let isIrredCusp : Polynomial ℤ → Prop := fun g =>
      inCusp g ∧ ¬ isUnitCusp g ∧
      ∀ a b : Polynomial ℤ, inCusp a → inCusp b → g = a * b → (isUnitCusp a ∨ isUnitCusp b)
    ∀ n : ℕ, 2 ≤ n → ∀ f : Polynomial ℤ,
      inCusp f → f.Monic → f.natDegree = n →
      ∃ g h : Polynomial ℤ, isIrredCusp g ∧ isIrredCusp h ∧ g + h = f) := by
  dsimp only
  intro n hn f hc _ hf
  change f.coeff 1 = 0 at hc
  have hd : f.natDegree < n + 1 := by omega
  have hx : n ≠ 0 := by omega
  have h₁ := liftIrred f hd 28 2 (by rw [Int.prime_iff_natAbs_prime]; decide)
    (by decide) (by decide) (by decide)
  have h₂ := liftIrred f hd 27 3 (by rw [Int.prime_iff_natAbs_prime]; decide)
    (by decide) (by decide) (by decide)
  have h₃ := Associated.irreducible ⟨-1, mul_neg_one _⟩ h₂
  refine ⟨_, _, atom h₁ ?_, atom h₃ ?_, ?_⟩
  · simp [coeff_X_pow, hx, hc]
  · simp [coeff_X_pow, hx, hc]
  · have he : C (28 : ℤ) = C 27 + (1 : Polynomial ℤ) := by
      rw [← map_one (C : ℤ →+* Polynomial ℤ), ← map_add]
      rfl
    rw [he]
    ring
