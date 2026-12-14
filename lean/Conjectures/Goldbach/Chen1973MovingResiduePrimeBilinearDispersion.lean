import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenFrozenAssembly
import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenProvedBlockControl

theorem Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion : (letI := Classical.propDecidable;
∀ (A : ℝ), 0 < A →
  ∃ (B C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ (N : ℕ) (β : ℕ → ℝ),
      16 ≤ N → (∀ m : ℕ, |β m| ≤ 1) →
      (let X : ℝ := 2 * (N : ℝ);
       let D_cut : ℕ := ⌊(X ^ ((1 : ℝ) / 2)) / ((Real.log X) ^ B)⌋₊;
       let Q₁_set := (Finset.Ico ⌈X ^ ((1 : ℝ) / 10)⌉₊ ⌈X ^ ((1 : ℝ) / 3)⌉₊).filter
         (fun q₁ : ℕ => Nat.Prime q₁ ∧ Nat.Coprime q₁ (2 * N));
       ∑ d ∈ (Finset.Icc 1 D_cut).filter (fun d : ℕ => Nat.Coprime d (2 * N)),
         |(∑ q₁ ∈ Q₁_set,
             ∑ m ∈ (Finset.Icc 1 ((2 * N - 1) / q₁)).filter
               (fun m : ℕ => Nat.Coprime m (2 * N) ∧ (d ∣ (2 * N - q₁ * m))),
               β m) -
          (1 / (Nat.totient d : ℝ)) *
            (∑ q₁ ∈ Q₁_set,
              ∑ m ∈ (Finset.Icc 1 ((2 * N - 1) / q₁)).filter
                (fun m : ℕ => Nat.Coprime m (2 * N) ∧ Nat.Coprime (q₁ * m) d),
                β m)| ≤
        C * X / ((Real.log X) ^ A))) := by
  exact ChenMoving.frozen_of_blocks ChenMoving.chen_block_control
