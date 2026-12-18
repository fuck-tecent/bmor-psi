import Conjectures.TwinPrimes.F3bgcHayesFakeLambdaObstruction.HayesShared
import Conjectures.TwinPrimes.F3bgcHayesFakeLambdaObstruction.HayesRealBound

open Polynomial
open scoped BigOperators Classical

namespace FHayes

def RawAPBound : Prop :=
  ∀ (n : ℕ) (m a : Poly), 4 ≤ n → m.Monic → m.natDegree ≤ n / 2 →
    |(∑ F ∈ (monicSet3 n).filter (fun F => m ∣ F - a), lamFake n F) -
      (3 : ℝ) ^ n * (if IsCoprime a m then 1 / phiM m else 0)| ≤
        3 * (m.natDegree : ℝ) * Real.sqrt ((3 : ℝ) ^ n) + 3 * (m.natDegree : ℝ)

theorem finish (hAP : RawAPBound) : (by
  classical
  exact (
  let poly3 : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monic3 : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => Polynomial.X ^ k + poly3 k c;
  let monicSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.image (Fin d → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _) (monic3 d) Finset.univ;
  let vecSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.image (Fin d → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _) (poly3 d) Finset.univ;
  let primeSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.filter (Polynomial (ZMod 3)) (fun P => Irreducible P) (Classical.decPred _) (monicSet3 d);
  let mu3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic then 0 else if ¬Squarefree F then 0
    else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  let lam3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic then 0 else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  let vonM3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic ∨ F.natDegree = 0 then 0 else
      let fac := (UniqueFactorizationMonoid.normalizedFactors F).toFinset;
      if fac.card = 1 then ((∑ p ∈ fac, p.natDegree : ℕ) : ℝ) else 0;
  (∀ (n : ℕ), 4 ≤ n →
    let lamFake : Polynomial (ZMod 3) → ℝ := fun F => if F.coeff (n - 1) = 0 then 3 * vonM3 F else 0;
    let hShift : Polynomial (ZMod 3) := Polynomial.X ^ (n - 1);
    let hRefl : Polynomial (ZMod 3) := 2 * Polynomial.X ^ n + Polynomial.X ^ (n - 1);
    (∀ F ∈ monicSet3 n, lamFake F * lamFake (F + hShift) = 0) ∧
    (∀ F ∈ monicSet3 n, lamFake F * lamFake (hRefl - F) = 0)) ∧
  (∃ C₀ > (0 : ℝ), ∀ (n : ℕ) (m a : Polynomial (ZMod 3)),
    4 ≤ n → m.Monic → m.natDegree ≤ n / 2 →
    let lamFake : Polynomial (ZMod 3) → ℝ := fun F => if F.coeff (n - 1) = 0 then 3 * vonM3 F else 0;
    let phiM : ℝ := ((@Finset.filter (Polynomial (ZMod 3)) (fun x => IsCoprime x m) (Classical.decPred _) (vecSet3 m.natDegree)).card : ℝ);
    |(∑ F ∈ (@Finset.filter (Polynomial (ZMod 3)) (fun F => m ∣ (F - a)) (Classical.decPred _) (monicSet3 n)), lamFake F) / ((3 : ℝ) ^ n) -
      (if IsCoprime a m then (1 : ℝ) / phiM else 0)| ≤ C₀ * (n : ℝ) * (3 : ℝ) ^ (-(n : ℝ) / 2))
)) := by
  classical
  dsimp only
  constructor
  · intro n hn
    constructor
    · intro F _
      exact (fake_obstruction n hn F).1
    · intro F _
      exact (fake_obstruction n hn F).2
  · refine ⟨3, by norm_num, ?_⟩
    intro n m a hn hm hd
    have h := HayesReal.normalize_three_error n m.natDegree hd
      (∑ F ∈ (monicSet3 n).filter (fun F => m ∣ F - a), lamFake n F)
      (if IsCoprime a m then 1 / phiM m else 0) (hAP n m a hn hm hd)
    dsimp only [lamFake, phiM, vonM3, HayesFrozen.vonM3, monicSet3,
      HayesSets.monicSet3, HayesSets.monic3, HayesSets.poly3, vecSet3,
      HayesSets.vecSet3] at h
    unfold HayesSets.monic3 HayesSets.poly3 at h
    have he : (fun a b : Polynomial (ZMod 3) => AddMonoidAlgebra.instDecidableEq a b) =
        Classical.decEq (Polynomial (ZMod 3)) := Subsingleton.elim _ _
    rw [he] at h ⊢
    with_reducible exact h


end FHayes
