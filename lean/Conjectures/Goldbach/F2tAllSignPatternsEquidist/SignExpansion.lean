import Mathlib

namespace F2tSignPatterns

open scoped BigOperators Classical
open Finset

abbrev Poly := Polynomial (ZMod 2)

noncomputable def monic (d : ℕ) (c : Fin d → ZMod 2) : Poly :=
  Polynomial.X ^ d + ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ (j : ℕ)

/-- A signed sum over one ordinary polynomial progression. -/
noncomputable def signedAP {k : ℕ} (h : Fin k → Poly) (S : Finset (Fin k))
    (d : ℕ) (Q a : Poly) : ℝ :=
  ∑ c ∈ (Finset.univ : Finset (Fin d → ZMod 2)).filter (fun c => Q ∣ monic d c - a),
    ∏ i ∈ S, (UniqueFactorizationMonoid.moebius (monic d c + h i) : ℝ)

noncomputable def coeffEquiv (d : ℕ) : (Fin d → ZMod 2) ≃ {F : Poly // F.Monic ∧ F.natDegree = d} :=
  (Polynomial.degreeLTEquiv (ZMod 2) d).toEquiv.symm.trans (@Polynomial.monicEquivDegreeLT (ZMod 2) _ _ d).symm

theorem coeffEquiv_apply (d : ℕ) (c : Fin d → ZMod 2) :
    ((coeffEquiv d c).1 : Poly) = monic d c := by
  change Polynomial.X ^ d + (∑ i : Fin d, Polynomial.monomial (i : ℕ) (c i)) = _
  simp only [monic, Polynomial.C_mul_X_pow_eq_monomial]


theorem sum_coeff_monic (d : ℕ) [Fintype {F : Poly // F.Monic ∧ F.natDegree = d}]
    (w : Poly → ℝ) :
    (∑ c : Fin d → ZMod 2, w (monic d c)) = ∑ F : {F : Poly // F.Monic ∧ F.natDegree = d}, w F.1 :=
  Fintype.sum_equiv (coeffEquiv d) _ _ (fun c => congrArg w (coeffEquiv_apply d c).symm)

/-- The complementary squarefree indicators sieved only at the given finite set. -/
noncomputable def truncatedMean {k : ℕ} (h : Fin k → Poly) (S : Finset (Fin k))
    (small : Finset Poly) (d : ℕ) : ℝ :=
  (∑ c : Fin d → ZMod 2, if ∀ i ∈ Sᶜ, ∀ P ∈ small, ¬P ^ 2 ∣ monic d c + h i
    then ∏ i ∈ S, (UniqueFactorizationMonoid.moebius (monic d c + h i) : ℝ) else 0) / (2 : ℝ)^d

noncomputable def sqfInd (p : Poly) : ℝ := if Squarefree p then 1 else 0

noncomputable def mixedTerm {k : ℕ} (S : Finset (Fin k)) (p : Fin k → Poly) : ℝ :=
  (∏ i ∈ S, (UniqueFactorizationMonoid.moebius (p i) : ℝ)) *
    ∏ i ∈ Sᶜ, sqfInd (p i)

noncomputable def mixedMean {k : ℕ} (h : Fin k → Poly) (S : Finset (Fin k)) (d : ℕ) : ℝ :=
  (∑ c : Fin d → ZMod 2, mixedTerm S (fun i => monic d c + h i)) / (2 : ℝ) ^ d

noncomputable def signCount {k : ℕ} (h : Fin k → Poly) (ε : Fin k → ℤ) (d : ℕ) : ℕ :=
  (@Finset.filter (Fin d → ZMod 2) (fun c =>
    ∀ i, UniqueFactorizationMonoid.moebius (monic d c + h i) = ε i) (Classical.decPred _) Finset.univ).card

noncomputable def sqfCount {k : ℕ} (h : Fin k → Poly) (d : ℕ) : ℕ :=
  (@Finset.filter (Fin d → ZMod 2) (fun c => ∀ i, Squarefree (monic d c + h i))
    (Classical.decPred _) Finset.univ).card

private theorem coordinate (p : Poly) (e : ℤ) (he : e = 1 ∨ e = -1) :
    (2 : ℝ) * (if UniqueFactorizationMonoid.moebius p = e then 1 else 0) =
      (e : ℝ) * (UniqueFactorizationMonoid.moebius p : ℝ) + sqfInd p := by
  by_cases hp : Squarefree p
  · obtain h | h := neg_one_pow_eq_or ℤ (UniqueFactorizationMonoid.factors p).card <;>
      rcases he with rfl | rfl <;> norm_num [sqfInd, hp, h, hp.moebius_eq]
  · rcases he with rfl | rfl <;>
      norm_num [sqfInd, hp, UniqueFactorizationMonoid.moebius_of_not_squarefree hp]

private theorem point_expansion {k : ℕ} (p : Fin k → Poly) (ε : Fin k → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    (2 : ℝ)^k * (if ∀ i, UniqueFactorizationMonoid.moebius (p i) = ε i then 1 else 0) =
      ∑ S : Finset (Fin k), (∏ i ∈ S, (ε i : ℝ)) * mixedTerm S p := by
  classical
  calc
    _ = ∏ i : Fin k, (2 : ℝ) *
          (if UniqueFactorizationMonoid.moebius (p i) = ε i then 1 else 0) := by
            rw [Finset.prod_mul_distrib, Fintype.prod_boole]
            simp
    _ = ∏ i : Fin k, ((ε i : ℝ) * (UniqueFactorizationMonoid.moebius (p i) : ℝ) +
          sqfInd (p i)) := Finset.prod_congr rfl (fun i _ => coordinate _ _ (hε i))
    _ = _ := by
      rw [Fintype.prod_add]
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.prod_mul_distrib, mixedTerm, mul_assoc]

private theorem signCount_expansion {k : ℕ} (h : Fin k → Poly) (ε : Fin k → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (d : ℕ) :
    (2 : ℝ)^k * (signCount h ε d : ℝ) / (2 : ℝ)^d =
      ∑ S : Finset (Fin k), (∏ i ∈ S, (ε i : ℝ)) * mixedMean h S d := by
  classical
  have hs : (signCount h ε d : ℝ) =
      ∑ c : Fin d → ZMod 2,
        (if ∀ i, UniqueFactorizationMonoid.moebius (monic d c + h i) = ε i then 1 else 0) := by
    simp [signCount]
    congr 1
    ext c
    simp
  rw [hs, Finset.mul_sum]
  have hp := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d → ZMod 2))) rfl
    (fun c _ => point_expansion (fun i => monic d c + h i) ε hε)
  rw [hp, Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.mul_sum, mixedMean, mul_div_assoc]

theorem mixedMean_empty {k : ℕ} (h : Fin k → Poly) (d : ℕ) :
    mixedMean h ∅ d = (sqfCount h d : ℝ) / (2 : ℝ)^d := by
  classical
  simp [mixedMean, mixedTerm, sqfInd, Fintype.prod_boole, sqfCount]
  congr 1
  ext c
  simp

/-- The exact signed expansion, including the prescribed normalization by the number of monics. -/
theorem sign_difference {k : ℕ} (h : Fin k → Poly) (ε : Fin k → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (d : ℕ) :
    (signCount h ε d : ℝ) / (2 : ℝ) ^ d -
        (1 / (2 : ℝ)^k) * ((sqfCount h d : ℝ) / (2 : ℝ)^d) =
      (1 / (2 : ℝ)^k) * ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
        (∏ i ∈ S, (ε i : ℝ)) * mixedMean h S d := by
  classical
  let f := fun S : Finset (Fin k) => (∏ i ∈ S, (ε i : ℝ)) * mixedMean h S d
  have hsum := signCount_expansion h ε hε d
  change _ = ∑ S : Finset (Fin k), f S at hsum
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Finset (Fin k))) f
    (Finset.mem_univ (∅ : Finset (Fin k)))
  have he : f ∅ = (sqfCount h d : ℝ) / (2 : ℝ)^d := by simp [f, mixedMean_empty]
  rw [he, ← hsum] at hsplit
  change _ = (1 / (2 : ℝ)^k) * ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅, f S
  have hK : (2 : ℝ)^k ≠ 0 := by positivity
  calc
    _ = (1 / (2 : ℝ)^k) *
        ((2 : ℝ)^k * (signCount h ε d : ℝ) / (2 : ℝ)^d - (sqfCount h d : ℝ) / (2 : ℝ)^d) := by
          field_simp
    _ = _ := by rw [← hsplit]; ring

/-- A separate constant is permitted for each nonempty subset of shifts. -/
theorem equidistribution_of_mixed {k : ℕ} (h : Fin k → Poly) (ε : Fin k → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hmix : ∀ S : Finset (Fin k), S.Nonempty → ∃ C : ℝ, 0 < C ∧
      ∀ d : ℕ, 2 ≤ d → |mixedMean h S d| ≤ C * Real.log (d : ℝ) / (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d →
      |(signCount h ε d : ℝ) / (2 : ℝ)^d -
        (1 / (2 : ℝ)^k) * ((sqfCount h d : ℝ) / (2 : ℝ)^d)| ≤
        C * Real.log (d : ℝ) / (d : ℝ) := by
  classical
  have hfull : ∀ S : Finset (Fin k), ∃ C : ℝ, 0 < C ∧
      (S.Nonempty → ∀ d : ℕ, 2 ≤ d →
        |mixedMean h S d| ≤ C * Real.log (d : ℝ) / (d : ℝ)) := by
    intro S
    by_cases hS : S.Nonempty
    · obtain ⟨C, hC, h⟩ := hmix S hS
      exact ⟨C, hC, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => (hS h).elim⟩
  choose C hC hbound using hfull
  let T := (Finset.univ : Finset (Finset (Fin k))).erase ∅
  have hnorm (S : Finset (Fin k)) : |∏ i ∈ S, (ε i : ℝ)| = 1 := by
    rw [Finset.abs_prod]
    apply Finset.prod_eq_one
    intro i _
    rcases hε i with h | h <;> simp [h]
  have htotal : 0 ≤ ∑ S ∈ T, C S := Finset.sum_nonneg (fun S _ => (hC S).le)
  let K : ℝ := (1 / (2 : ℝ)^k) * ∑ S ∈ T, C S
  have hK : 0 ≤ K := mul_nonneg (by positivity) htotal
  refine ⟨K + 1, by linarith, ?_⟩
  intro d hd
  have hnonneg : 0 ≤ Real.log (d : ℝ) / (d : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))) (Nat.cast_nonneg d)
  rw [sign_difference h ε hε d, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 : ℝ)^k)]
  calc
    _ ≤ (1 / (2 : ℝ)^k) * ∑ S ∈ T, |(∏ i ∈ S, (ε i : ℝ)) * mixedMean h S d| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (2 : ℝ)^k) * ∑ S ∈ T, C S * (Real.log (d : ℝ) / (d : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro S hS
      rw [abs_mul, hnorm, one_mul, ← mul_div_assoc]
      exact hbound S (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1) d hd
    _ = K * (Real.log (d : ℝ) / (d : ℝ)) := by rw [← Finset.sum_mul, ← mul_assoc]
    _ ≤ (K + 1) * Real.log (d : ℝ) / (d : ℝ) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hnonneg

end F2tSignPatterns
