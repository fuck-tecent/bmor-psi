import Mathlib

















namespace Conjectures.Goldbach.Maynard11over21

open Finset
open scoped BigOperators Classical

noncomputable section




def dyadicIoc (N : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊


def z0Param (x : ℝ) : ℝ :=
  x ^ ((1 : ℝ) / (Real.log (Real.log x)) ^ 3)


def y0Param (x : ℝ) : ℝ :=
  x ^ ((1 : ℝ) / Real.log (Real.log x))


def IsRoughGt (z : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → z < (p : ℝ)


def IsRoughGe (z : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → z ≤ (p : ℝ)


def RoughSupported (z : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, f n ≠ 0 → IsRoughGt z n


def DivisorBounded (B₀ : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ ((Nat.divisors n).card : ℝ) ^ B₀



def apWeightR (a : ℤ) (q n : ℕ) : ℝ :=
  (if ((q : ℤ) ∣ ((n : ℤ) - a)) then (1 : ℝ) else 0) -
    (if Nat.Coprime n q then (1 : ℝ) / (Nat.totient q : ℝ) else 0)


def apWeightC (a : ℤ) (q n : ℕ) : ℂ :=
  (apWeightR a q n : ℂ)


def psiDisc (a : ℤ) (x : ℝ) (q : ℕ) : ℝ :=
  (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
      ArithmeticFunction.vonMangoldt n) -
    (1 / (Nat.totient q : ℝ)) *
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n)


def piDisc (a : ℤ) (x : ℝ) (q : ℕ) : ℝ :=
  (((Finset.Icc 1 ⌊x⌋₊).filter
      (fun p : ℕ => p.Prime ∧ ((q : ℤ) ∣ ((p : ℤ) - a)))).card : ℝ) -
    (((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime)).card : ℝ) /
      (Nat.totient q : ℝ)




def SiegelWalfiszAt (B₀ : ℝ) (C_SW : ℝ → ℝ) (N : ℝ) (α : ℕ → ℂ) : Prop :=
  ∀ (A : ℝ), 1 < A →
    ∀ (d q : ℕ), 1 ≤ d → 1 ≤ q →
      ∀ (b : ℤ), Nat.Coprime q b.natAbs →
        ‖∑ n ∈ (dyadicIoc N).filter (fun n => Nat.Coprime n d),
            α n * apWeightC b q n‖ ≤
          C_SW A * N * ((Nat.divisors d).card : ℝ) ^ (max B₀ 1) / (Real.log N) ^ A


def bilinearDisc (a : ℤ) (q : ℕ) (M N : ℝ) (α β : ℕ → ℂ) : ℂ :=
  ∑ m ∈ dyadicIoc M, ∑ n ∈ dyadicIoc N, α n * β m * apWeightC a q (m * n)


def trilinearDisc (a : ℤ) (q : ℕ) (K L M : ℝ) (η lam β : ℕ → ℂ) : ℂ :=
  ∑ k ∈ dyadicIoc K, ∑ ℓ ∈ dyadicIoc L, ∑ m ∈ dyadicIoc M,
    η k * lam ℓ * β m * apWeightC a q (k * ℓ * m)


def tripleSmoothDisc (a : ℤ) (q : ℕ) (x K M : ℝ) (L₁ L₂ : ℕ) (η β : ℕ → ℂ) : ℂ :=
  ∑ k ∈ dyadicIoc K, ∑ m ∈ dyadicIoc M,
    ∑ ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGe (z0Param x)),
      η k * β m * apWeightC a q (k * m * ℓ)


def tripleDivisorDisc (a : ℤ) (q : ℕ) (x M : ℝ) (I₁ I₂ I₃ : Finset ℕ) (α : ℕ → ℂ) : ℂ :=
  ∑ m ∈ dyadicIoc M, α m *
    ∑ n₁ ∈ I₁.filter (IsRoughGe (z0Param x)),
      ∑ n₂ ∈ I₂.filter (IsRoughGe (z0Param x)),
        ∑ n₃ ∈ I₃.filter (IsRoughGe (z0Param x)),
          apWeightC a q (m * n₁ * n₂ * n₃)




def Part1Statement : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (δ η A : ℝ),
      0 < δ → δ < (1 : ℝ) / 42 →
      0 < η → 2 * δ + η / 2 < min ((1 : ℝ) / 10 - 7 * δ / 5 - η) ((1 : ℝ) / 2 - 19 * δ - η) →
      0 < A →
      ∃ C_may : ℝ, 0 < C_may ∧
        ∀ (x : ℝ), 3 ≤ x →
          (let D₁ : ℝ := x ^ (2 * δ + η / 2);
           let D₂ : ℝ := min (x ^ ((1 : ℝ) / 10 - 7 * δ / 5 - η))
                             (x ^ ((1 : ℝ) / 2 - 19 * δ - η));
           ∑ q ∈ (Finset.Icc 1 ⌊x ^ (((1 : ℝ) / 2) + δ)⌋₊).filter
             (fun q : ℕ =>
               Nat.Coprime q (Int.natAbs a) ∧
               ∃ d ∈ q.divisors, D₁ ≤ (d : ℝ) ∧ (d : ℝ) ≤ D₂),
             |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
                 ArithmeticFunction.vonMangoldt n) -
              (1 / (Nat.totient q : ℝ)) *
                (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
                  ArithmeticFunction.vonMangoldt n)| ≤
           C_may * x / ((Real.log x) ^ A))


def Part2Statement : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (δ A : ℝ), 0 < δ → δ < (1 : ℝ) / 55 → 0 < A →
      ∃ x₀ : ℝ, 3 ≤ x₀ ∧
        ∀ (x Q : ℝ), x₀ ≤ x → 1 ≤ Q → Q ≤ (x ^ (((1 : ℝ) / 2) + δ)) →
          ∃ B : Finset ℕ,
            B ⊆ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊ ∧
            (B.card : ℝ) ≤ 18 * δ * Q ∧
            ∀ q ∈ Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊,
              q ∉ B → Nat.Coprime q (Int.natAbs a) →
              |(((Finset.Icc 1 ⌊x⌋₊).filter
                  (fun p : ℕ => p.Prime ∧ ((q : ℤ) ∣ ((p : ℤ) - a)))).card : ℝ) -
               (((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime)).card : ℝ) /
                 (Nat.totient q : ℝ)| ≤
              x / ((Nat.totient q : ℝ) * ((Real.log x) ^ A))




def MaynardModuliRegion (x ε Q₁ Q₂ : ℝ) : Prop :=
  1 ≤ Q₁ ∧ 1 ≤ Q₂ ∧
  Q₁ * Q₂ ^ 2 < x ^ (1 - 100 * ε) ∧
  Q₁ ^ 12 * Q₂ ^ 7 < x ^ (4 - 100 * ε) ∧
  Q₁ ^ 20 * Q₂ ^ 19 < x ^ (10 - 100 * ε)


def Theorem11PsiHyp : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (ε A : ℝ), 0 < ε → 0 < A →
      ∃ C : ℝ, 0 < C ∧
        ∀ (x Q₁ Q₂ : ℝ), 3 ≤ x →
          MaynardModuliRegion x ε Q₁ Q₂ →
          ∑ q₁ ∈ (Finset.Icc 1 ⌊Q₁⌋₊).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (Finset.Icc 1 ⌊Q₂⌋₊).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              |psiDisc a x (q₁ * q₂)| ≤
            C * x / (Real.log x) ^ A



def Theorem11PrimeIntervalHyp : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (ε A : ℝ), 0 < ε → 0 < A →
      ∃ C : ℝ, 0 < C ∧
        ∀ (x Q₁ Q₂ : ℝ), 16 ≤ x →
          MaynardModuliRegion x ε Q₁ Q₂ →
          ∀ (L U : ℕ), ⌊x / 2⌋₊ ≤ L → U ≤ ⌊x⌋₊ →
            ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                |∑ p ∈ (Finset.Icc L U).filter Nat.Prime, apWeightR a (q₁ * q₂) p| ≤
              C * x / (Real.log x) ^ A





def PropFouvryHyp : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (ε A B₀ c₁ c₂ : ℝ) (C_SW : ℝ → ℝ),
      0 < ε → ε ≤ (1 : ℝ) / 1000 → 0 < A → 1 ≤ B₀ → 0 < c₁ → c₁ ≤ c₂ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (x N M Q₁ Q₂ : ℝ), 16 ≤ x →
          (1 : ℝ) / 2 ≤ Q₁ → 1 ≤ Q₂ → 3 ≤ N → 1 ≤ M →
          x ^ ((1 : ℝ) / 2 - ε) ≤ Q₁ * Q₂ → Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) →
          c₁ * x ≤ N * M → N * M ≤ c₂ * x →
          x ^ ε * Q₁ < N →
          N ^ 6 * Q₁ ^ 3 * Q₂ ^ 2 < x ^ (2 - 15 * ε) →
          N ^ 3 * Q₁ ^ 3 * Q₂ ^ 3 < x ^ (2 - 15 * ε) →
          N ^ 3 * Q₁ ^ 3 * Q₂ ^ 4 < x ^ ((5 : ℝ) / 2 - 15 * ε) →
          Q₁ * Q₂ < x ^ ((1 : ℝ) / 2 - 2 * ε) * N ^ ((1 : ℝ) / 2) →
          ∀ (α β : ℕ → ℂ),
            DivisorBounded B₀ α → DivisorBounded B₀ β →
            RoughSupported (z0Param x) α →
            SiegelWalfiszAt B₀ C_SW N α →
            ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ‖bilinearDisc a (q₁ * q₂) M N α β‖ ≤
              C * x / (Real.log x) ^ A



def PropSmallDivisorHyp : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (ε A B₀ c₁ c₂ : ℝ) (C_SW : ℝ → ℝ),
      0 < ε → ε ≤ (1 : ℝ) / 1000 → 0 < A → 1 ≤ B₀ → 0 < c₁ → c₁ ≤ c₂ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (x N M Q₁ Q₂ : ℝ), 16 ≤ x →
          (1 : ℝ) / 2 ≤ Q₁ → (1 : ℝ) / 2 ≤ Q₂ → 3 ≤ N → 1 ≤ M →
          x ^ ε ≤ N →
          x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q₁ * Q₂ → Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) →
          c₁ * x ≤ N * M → N * M ≤ c₂ * x →
          N ^ 6 * Q₁ ^ 7 * Q₂ ^ 8 < x ^ (4 - 13 * ε) →
          Q₁ ^ 2 * Q₂ < x ^ (1 - 7 * ε) * N →
          ∀ (α β : ℕ → ℂ),
            DivisorBounded B₀ α → DivisorBounded B₀ β →
            RoughSupported (z0Param x) α →
            SiegelWalfiszAt B₀ C_SW N α →
            ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ‖bilinearDisc a (q₁ * q₂) M N α β‖ ≤
              C * x / (Real.log x) ^ A



def PropZhangHyp : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (ε A B₀ c₁ c₂ : ℝ) (C_SW : ℝ → ℝ),
      0 < ε → ε ≤ (1 : ℝ) / 1000 → 0 < A → 1 ≤ B₀ → 0 < c₁ → c₁ ≤ c₂ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (x N M Q₁ Q₂ : ℝ), 16 ≤ x →
          1 ≤ Q₁ → 1 ≤ Q₂ → 3 ≤ N → 1 ≤ M →
          x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q₁ * Q₂ → Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21) →
          c₁ * x ≤ N * M → N * M ≤ c₂ * x →
          Q₁ ^ 12 * Q₂ ^ 7 < x ^ (4 - 19 * ε) →
          x ^ ε * Q₂ < N → N < x ^ (1 - 6 * ε) / Q₂ →
          ∀ (α β : ℕ → ℂ),
            DivisorBounded B₀ α → DivisorBounded B₀ β →
            RoughSupported (z0Param x) α →
            SiegelWalfiszAt B₀ C_SW N α →
            ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
              ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
                ‖bilinearDisc a (q₁ * q₂) M N α β‖ ≤
              C * x / (Real.log x) ^ A








def LemmaTripleCombinedHyp : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (ε A B₀ c₁ c₂ : ℝ) (C_SW : ℝ → ℝ),
      0 < ε → ε ≤ (1 : ℝ) / 1000 → 0 < A → 1 ≤ B₀ → 0 < c₁ → c₁ ≤ c₂ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (x Q K L M : ℝ), 16 ≤ x →
          c₁ * x ≤ K * L * M → K * L * M ≤ c₂ * x →
          x ^ ε ≤ K → x ^ ε ≤ L → x ^ ε ≤ M →
          x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q → Q ≤ x ^ ((11 : ℝ) / 21) →
          Q * x ^ ε ≤ K * L →
          L ≤ K →
          ((K * L ≤ x ^ ((4 : ℝ) / 7 - ε) ∧ K ≤ (K * L) ^ ((3 : ℝ) / 4)) ∨
           (x ^ ((1 : ℝ) / 7) ≤ L ∧ K ≤ x ^ ((3 : ℝ) / 7 + ε) ∧
            K * L ≤ x ^ ((3 : ℝ) / 5 + ε) ∧ K * L ^ 4 ≤ x ^ ((26 : ℝ) / 21 + 2 * ε))) →
          ∀ (η lam β : ℕ → ℂ),
            DivisorBounded B₀ η → DivisorBounded B₀ lam → DivisorBounded B₀ β →
            RoughSupported (z0Param x) η → RoughSupported (z0Param x) lam →
            SiegelWalfiszAt B₀ C_SW K η →
            ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
              ‖trilinearDisc a q K L M η lam β‖ ≤
            C * x / (Real.log x) ^ A



def LemmaTripleSmoothHyp : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (ε A B₀ c₁ c₂ : ℝ),
      0 < ε → ε ≤ (1 : ℝ) / 1000 → 0 < A → 0 ≤ B₀ → 0 < c₁ → c₁ ≤ c₂ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (x Q K L M : ℝ), 16 ≤ x →
          1 ≤ Q →
          c₁ * x ≤ K * L * M → K * L * M ≤ c₂ * x →
          x ^ ε ≤ K → x ^ ε ≤ L → x ^ ε ≤ M →
          Q * x ^ ε < K * L →
          K ^ 3 * Q < L * x ^ (1 - ε) →
          K * Q ^ 2 < L * x ^ (1 - ε) →
          ∀ (η β : ℕ → ℂ),
            DivisorBounded B₀ η → DivisorBounded B₀ β →
            ∀ (L₁ L₂ : ℕ), ⌊L⌋₊ ≤ L₁ → L₂ ≤ ⌊2 * L⌋₊ →
              ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
                ‖tripleSmoothDisc a q x K M L₁ L₂ η β‖ ≤
              C * x / (Real.log x) ^ A





def PropTripleDivisorHyp : Prop :=
  ∀ (a : ℤ), a ≠ 0 →
    ∀ (ε A B₀ c₁ c₂ : ℝ),
      0 < ε → ε ≤ (1 : ℝ) / 1000 → 0 < A → 0 ≤ B₀ → 0 < c₁ → c₁ ≤ c₂ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (x Q R N₁ N₂ N₃ M : ℝ), 16 ≤ x →
          (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R →
          x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q * R →
          Q ^ 7 * R ^ 9 < x ^ 4 →
          Q ^ 9 * R < x ^ ((32 : ℝ) / 7) →
          Q * R < x ^ ((11 : ℝ) / 21) →
          x ^ ε ≤ N₃ → N₃ ≤ N₂ → N₂ ≤ N₁ → N₁ ≤ x ^ ((3 : ℝ) / 7 + ε) →
          (1 : ℝ) / 2 ≤ M →
          c₁ * x ≤ N₁ * N₂ * N₃ * M → N₁ * N₂ * N₃ * M ≤ c₂ * x →
          M < x ^ (1 - 20 * ε) / (Q * R) ^ ((15 : ℝ) / 8) →
          ∀ (α : ℕ → ℂ),
            DivisorBounded B₀ α →
            ∀ (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ),
              ⌊N₁⌋₊ ≤ L₁ → U₁ ≤ ⌊2 * N₁⌋₊ →
              ⌊N₂⌋₊ ≤ L₂ → U₂ ≤ ⌊2 * N₂⌋₊ →
              ⌊N₃⌋₊ ≤ L₃ → U₃ ≤ ⌊2 * N₃⌋₊ →
              ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
                ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
                  ‖tripleDivisorDisc a (q * r) x M
                      (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α‖ ≤
                C * x / (Real.log x) ^ A

end

end Conjectures.Goldbach.Maynard11over21
