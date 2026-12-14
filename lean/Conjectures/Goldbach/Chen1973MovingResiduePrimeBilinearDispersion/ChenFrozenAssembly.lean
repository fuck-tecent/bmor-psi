import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenMovingClosing
open Finset Filter
namespace ChenMoving

theorem frozen_of_blocks (hc : BlockControl) : (letI := Classical.propDecidable;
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
  classical
  intro A hA
  obtain ⟨B,C,hB,hC,h⟩:=full_bound_of_blocks hc A hA
  refine ⟨B,C,hB,hC,?_⟩
  intro N β hN hb
  have hh:=h N β hN hb
  dsimp only at hh ⊢
  rw [finalMass_expand] at hh
  simp only [finalLevel,finalBand,Nat.cast_mul,Nat.cast_ofNat] at hh
  convert! hh using 1 <;> congr! 25

end ChenMoving
