import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem Conjectures.Cuts.Refutecb0f55dd1923af1da433740f : ¬ (by
  classical
  exact (
  let monicOf : ∀ (K : Type) [Field K] (d : ℕ), (Fin d → K) → Polynomial K :=
    fun _ _ d c => Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let polyVec : ∀ (K : Type) [Field K] (d : ℕ), (Fin d → K) → Polynomial K :=
    fun _ _ d c => ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.image (Fin d → K) (Polynomial K) (Classical.decEq _) (monicOf K d) Finset.univ;
  let vecFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.image (Fin d → K) (Polynomial K) (Classical.decEq _) (polyVec K d) Finset.univ;
  let primeFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.filter (Polynomial K) (fun P => Irreducible P) (Classical.decPred _) (monicFinset K d);
  let isHayesChar : ∀ (K : Type) [Field K], Polynomial K → ℕ → (Polynomial K → ℂ) → Prop :=
    fun K _ D l chi => chi 1 = 1 ∧
      (∀ A B : Polynomial K, A.Monic → B.Monic → chi (A * B) = chi A * chi B) ∧
      (∀ A : Polynomial K, A.Monic → ¬IsCoprime A D → chi A = 0) ∧
      (∀ A : Polynomial K, A.Monic → IsCoprime A D → ‖chi A‖ = 1) ∧
      (∀ A B : Polynomial K, A.Monic → B.Monic → D ∣ (A - B) →
        (∀ i : ℕ, i ≤ l → A.reverse.coeff i = B.reverse.coeff i) → chi A = chi B);
  (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (C ε₀ : ℝ) (b₀ : ℕ),
    0 < C → 0 < ε₀ → ε₀ < (1 : ℝ) / 2 → 1 ≤ b₀ →
    let q : ℕ := Fintype.card K;
    let tau : Polynomial K → ℕ := fun F =>
      if F = 0 then 0 else (∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors F).toFinset, ((UniqueFactorizationMonoid.normalizedFactors F).count p + 1));
    ∃ C_R C_d C_b : ℝ, 0 < C_R ∧ 0 < C_d ∧ 1 ≤ C_b ∧
      (∀ (n m z : ℕ) (Eset : Finset (Polynomial K)),
        1 ≤ n → 1 ≤ m → 1 ≤ z →
        (∀ P ∈ Eset, P.Monic ∧ Irreducible P) →
        ((@Finset.filter (Polynomial K) (fun P => z < P.natDegree) (Classical.decPred _) Eset).card : ℝ) ≤ C * (n : ℝ) →
        (((@Finset.filter (Polynomial K) (fun P => z < P.natDegree) (Classical.decPred _) Eset).Nonempty) →
          (10 : ℝ) * (Real.log ((n + 2 : ℕ) : ℝ) / Real.log (q : ℝ)) ≤ (z : ℝ)) →
        (∑ F ∈ monicFinset K m, Real.exp (
          ((∑ P ∈ (@Finset.filter (Polynomial K) (fun P => P.Monic ∧ Irreducible P ∧ P ∣ F ∧ (P.natDegree ≤ z ∨ P ∈ Eset)) (Classical.decPred _) (UniqueFactorizationMonoid.normalizedFactors F).toFinset), P.natDegree : ℕ) : ℝ) / (z : ℝ)))
          ≤ C_R * ((q : ℝ) ^ m)) ∧
      (∀ (n : ℕ) (F : Polynomial K), F ≠ 0 → F.natDegree ≤ 2 * n →
        ((tau F : ℝ) ^ b₀) ≤ C_d * ∑ D ∈ (@Finset.filter (Polynomial K) (fun D => D.Monic ∧ D ∣ F ∧ (D.natDegree : ℝ) ≤ ε₀ * (n : ℝ)) (Classical.decPred _) ((Finset.range (2 * n + 1)).biUnion (monicFinset K))), ((tau D : ℝ) ^ C_b)) ∧
      (∀ (n j : ℕ) (F₀ L₀ : Polynomial K),
        1 ≤ b₀ → b₀ ≤ 4 → L₀ ≠ 0 → ε₀ * (n : ℝ) ≤ (j : ℝ) →
        (∀ t ∈ vecFinset K j, F₀ + L₀ * t ≠ 0 ∧ (F₀ + L₀ * t).natDegree ≤ 2 * n) →
        (∑ t ∈ vecFinset K j, ((tau (F₀ + L₀ * t) : ℝ) ^ b₀)) / ((q : ℝ) ^ j) ≤
          C_d * ((n : ℝ) ^ C_b) * ((tau (EuclideanDomain.gcd F₀ L₀) : ℝ) ^ C_b)))
)) := by
  classical
  intro h
  dsimp only at h
  obtain ⟨CR, Cd, Cb, hCR, hCd, hCb, htail, hshort, havg⟩ :=
    h (ZMod 3) 1 (1/4) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hCb0 : Cb ≠ 0 := by linarith
  have hv : (Finset.univ.image (fun c : Fin 0 → ZMod 3 =>
      ∑ i : Fin 0, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ))) =
      ({0} : Finset (Polynomial (ZMod 3))) := by simp
  have hs := havg 0 0 1 1 (by norm_num) (by norm_num) one_ne_zero (by norm_num)
  simp only [Finset.sum_empty, Finset.univ_eq_empty, Finset.image_const,
    Finset.univ_nonempty, if_true] at hs
  have hinputs : ∀ t ∈ ({0} : Finset (Polynomial (ZMod 3))),
      (1 : Polynomial (ZMod 3)) + 1*t ≠ 0 ∧ (1+1*t).natDegree ≤ 2*0 := by
    simp
  have hh := hs hinputs
  norm_num [UniqueFactorizationMonoid.normalizedFactors_one, Real.zero_rpow hCb0] at hh
