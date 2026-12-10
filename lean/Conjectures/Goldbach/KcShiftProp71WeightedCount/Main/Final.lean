import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Assemble
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Vaughan
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeII
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.SquareSigma
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.AssembleSigma
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.PerronSigma
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.SigmaBridge

/-!
# Proposition 7.1 from the three remaining blocks (KSH)

Everything except Prop33h (major arcs), Prop34h (minor arcs) and the Type I part is proved;
this theorem composes the chain
Square(ς) + Prop33h + Prop34h ⇒ Thm 2.3(ς) ⇒ (Perron) Cor 6.2(ς) ⇒ blockII(ς) ⇒ Type II part,
and the Vaughan identity, the left side, the trivial case and the Type I part.
-/

namespace KcShiftP71

theorem prop71_final (h33 : KcShiftTII.Prop33hStmt) (h34 : KcShiftTII.Prop34hStmt)
    (hI : TypeIPartStmt) : (∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C E : ℝ), 0 < C → 0 < E →
      let F := E + 4 * C - 2 * ζ;
      F > 0 →
      ∀ k : ℕ, 1 ≤ k →
        ι * (k : ℝ) > 2 * F + ϱ →
        let t := F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F));
        let A₀ := t + 1;
        let A₂ := (E + 10 * A₀ + 1 + A₀ + 4 * C + 4) / 2;
        let B₀ := max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3)) (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2))) (600 * (4 * A₂ + 2 * (k : ℝ) + 3) / (1 / 11 : ℝ) ^ 3);
      ∀ A : ℝ, 0 < A →
      ∀ N : ℤ, N ≠ 0 → Even N →
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
          let L := Real.log x;
          let Ser := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
          let Sa := fun (N : ℤ) (a : ℕ) => Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA;
              let Scl := (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3;
            ∀ W : ℝ → ℝ, (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ 1) → (∀ s t : ℝ, s ≤ t → W s ≤ W t) →
              ∀ u v : ℕ → ℝ, (∀ a ∈ Aset, 4 * x ^ (3 / 4 : ℝ) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
                |(∑ a ∈ Aset, ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * W (q : ℝ) else 0) - (∑ a ∈ Aset, Sa N a * ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a) then W (q : ℝ) else 0)| ≤ C₀ * (Scl * x * L ^ (3 / 2 - C - E / 2) * Real.log L + x * L ^ (-A))) :=
  prop71_of_blocks vaughanRough lhs
    (typeIIPart_of_blockII
      (KcShiftTII.cor62Sigma_to_blockIISigma
        (KcShiftTII.F.perronSigma
          (KcShiftTII.HA.thm23hSigma_assemble KcShiftTII.HA.squareSigma h33 h34))))
    hI trivialCase

end KcShiftP71
