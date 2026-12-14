import Conjectures.Erdos.EpsMrtL2ShortVariance.Cofactor

namespace MrtShortVariance

open Filter Finset OAI.TwoPointCorrelations
open scoped Classical Topology

noncomputable section

private theorem avoids_biUnion {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ) (n : ℕ) :
    mrtPrimeAvoids (J.biUnion P) n ↔ ∀ j ∈ J, mrtPrimeAvoids (P j) n := by
  unfold mrtPrimeAvoids
  simp only [mem_biUnion]
  constructor
  · intro h j hj p hp
    exact h p ⟨j, hj, hp⟩
  · rintro h p ⟨j, hj, hp⟩
    exact h j hj p hp

theorem typical_coefficient_powerset {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
    (f : ℕ → ℂ) (n : ℕ) :
    mrtTypicalCoefficient J P f n =
      ∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card * mrtMissingCoefficient f (I.biUnion P) n := by
  let m := fun j => (mrtPrimeMask (P j) n : ℂ)
  have hprod (I : Finset ι) : (∏ j ∈ I, m j) = (mrtPrimeMask (I.biUnion P) n : ℂ) := by
    rw [mrtPrimeMask, avoids_biUnion]
    by_cases h : ∀ j ∈ I, mrtPrimeAvoids (P j) n
    · rw [ite_eq_left h, Complex.ofReal_one]
      exact prod_eq_one (fun j hj => by simp [m, mrtPrimeMask, h j hj])
    · push Not at h
      obtain ⟨j, hj, hn⟩ := h
      have hnot : ¬∀ i ∈ I, mrtPrimeAvoids (P i) n := fun h => hn (h j hj)
      have hh : (∏ j ∈ I, m j) = 0 := prod_eq_zero hj (by simp [m, mrtPrimeMask, hn])
      simpa only [hnot, ite_false, Complex.ofReal_zero] using hh
  have htyp : mrtTypicalCoefficient J P f n = f n * ∏ j ∈ J, (1 - m j) := by
    unfold mrtTypicalCoefficient
    by_cases h : mrtTypical J P n
    · rw [ite_eq_left h, prod_eq_one]
      · rw [mul_one]
      · intro j hj
        obtain ⟨p, hp, hpd⟩ := h j hj
        have hn : ¬mrtPrimeAvoids (P j) n := fun h => h p hp hpd
        simp [m, mrtPrimeMask, hn]
    · rw [ite_eq_right h]
      unfold mrtTypical at h
      push Not at h
      obtain ⟨j, hj, hn⟩ := h
      have hd : mrtPrimeAvoids (P j) n := fun p hp => hn p hp
      rw [prod_eq_zero hj (by simp [m, mrtPrimeMask, hd]), mul_zero]
  rw [htyp, Finset.prod_sub (fun _ => (1 : ℂ)) m J, mul_sum]
  apply sum_congr rfl
  intro I _
  rw [hprod, mrtMissingCoefficient]
  simp only [prod_const_one, mul_one]
  ring

theorem typical_cofactor_powerset {ι : Type*} (J : Finset ι) (P : ι → Finset ℕ)
    (f : ℕ → ℂ) (A : Finset ℕ) (N : ℕ) (a t : ℝ) :
    mrtCofactorPolynomial A (mrtTypicalCoefficient J P f) N a t =
      ∑ I ∈ J.powerset, (-1 : ℂ) ^ I.card *
        mrtCofactorPolynomial A (mrtMissingCoefficient f (I.biUnion P)) N a t := by
  unfold mrtCofactorPolynomial
  simp_rw [mul_sum, sum_comm (s := J.powerset)]
  apply sum_congr rfl
  intro n _
  split_ifs with h
  · simp_rw [mrtDirichletAtom, typical_coefficient_powerset J P f n, sum_div, sum_mul, sum_div]
    apply sum_congr rfl
    intro I _
    ring
  · simp

theorem typical_cofactor_away_from_center :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ f : ℕ → ℂ, f 1 = 1 → Multiplicative f → OneBounded f →
      ∀ t₀ : ℝ, |t₀| ≤ X →
        (∀ u : ℝ, |u| ≤ X → distanceSquared f ⌊4 * X⌋₊ t₀ ≤ distanceSquared f ⌊4 * X⌋₊ u) →
      ∀ (N : ℕ) (a : ℝ), X / 2 ≤ (N : ℝ) → (N : ℝ) ≤ 2 * X →
        1 ≤ a → a ≤ X ^ (1 / 10 : ℝ) →
      ∀ (J : Finset ℕ) (P : ℕ → Finset ℕ) (A : Finset ℕ),
        (∀ j ∈ J, ∀ p ∈ P j, p.Prime) → (∀ p ∈ A, p.Prime) →
      ∀ t : ℝ, |t| ≤ X / 2 →
        (Real.log (Real.log (4 * X)) / 8 ≤ distanceSquared f ⌊4 * X⌋₊ t₀ ∨
          (Real.log (4 * X)) ^ 8 + 1 ≤ |t - t₀|) →
        ‖mrtCofactorPolynomial A (mrtTypicalCoefficient J P f) N a t‖ ≤
          2 ^ J.card * C * (Real.log X) ^ (-(81 / 2000 : ℝ)) := by
  obtain ⟨C, hC, hcof⟩ := cofactor_away_from_center
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcof] with X hX
  intro f hf₁ hfm hf t₀ ht₀ hmin N a hNlo hNhi ha haX J P A hP hA t ht hsep
  rw [typical_cofactor_powerset]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _I ∈ J.powerset, C * (Real.log X) ^ (-(81 / 2000 : ℝ)) := by
      apply sum_le_sum
      intro I hI
      have hIP : I ⊆ J := mem_powerset.mp hI
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      apply hX f hf₁ hfm hf t₀ ht₀ hmin N a hNlo hNhi ha haX (I.biUnion P) A _ hA t ht hsep
      intro p hp
      obtain ⟨j, hj, hp⟩ := mem_biUnion.mp hp
      exact hP j (hIP hj) p hp
    _ = _ := by simp only [sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

end

end MrtShortVariance
