import Mathlib
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Major.Prop33X
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Minor.ExciseX
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Minor.L93X
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Minor.SabsPrimX
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Minor.SDSumX
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Minor.BadX
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Minor.Transfer.Main
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Minor.ContrX
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Minor.Prop34X
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.TypeI.TypeIX
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.TypeII.SquarePerronX
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.TypeII.TypeIIX
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.AssembleX

private lemma kcShift148_typeIPartX : KcShift148.TypeIPartXStmt := by
  intro θ₂ ζ k hθ hθ2 hθζ hζ1 hk B₀ hB₀ A hA
  obtain ⟨C₀, hC₀, x₀, hx₀, hbound⟩ :=
    KcShift148.TypeI.typeIX_bound θ₂ ζ k hθ hθ2 hθζ hζ1 hk B₀ hB₀ A hA
  refine ⟨C₀, hC₀, x₀, hx₀, fun x hx N hN hNe hN1000 lam hFam W u v hWJ => ?_⟩
  have hF : KcShift148.TypeII.F148 x N k lam W u v = KcShift148.TypeI.F148 x N k lam W u v := by
    funext n
    unfold KcShift148.TypeII.F148 KcShift148.TypeI.F148
    congr 1
  have hM : KcShift148.main148 x N k lam W u v = KcShift148.TypeI.main148 x N k lam W u v := by
    unfold KcShift148.main148 KcShift148.TypeI.main148
    refine Finset.sum_congr rfl fun a _ =>
      congrArg _ (Finset.sum_congr rfl fun q _ => by split_ifs <;> rfl)
  rw [hF, hM]
  exact hbound x hx N hN hNe hN1000 lam hFam W u v hWJ

theorem KcShift148.prop148_main : (let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ; 
∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 5 / 6 ≤ ζ → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C E : ℝ), 0 < C → 0 < E →
    let F := E + 4 * C - 2 * ζ;
    F > 0 →
    ∀ k : ℕ, 1 ≤ k →
      ι * (k : ℝ) > 2 * F + ϱ →
        let δ := 1 / 20;
      let t := F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F));
      let A₀ := t + 1;
      let c₀ := 2 * (k : ℝ) + 3 * A₀ + 1;
      let Es := E + 9 * A₀ + 1;
      let D₁ := (Es + 2 * A₀ + 4 * C + 3) / 2;
        let B₀ := max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3)) (10 * (c₀ + t + 2))) (1000 * (8 * D₁ + 4 * (k : ℝ) + 5));
      ∀ A : ℝ, 0 < A →
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
          let L := Real.log x;
          let Ser := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
          let Sa := fun (N : ℤ) (a : ℕ) => Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
          ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x / 1000 → ¬ bad x ζ A₀ N.natAbs →
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA;
              let Scl := (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3;
            ∀ W : ℝ → ℝ, (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ 1) → (∀ s t : ℝ, s ≤ t → W s ≤ W t) →
              ∀ u v : ℕ → ℝ, (∀ a ∈ Aset, max (4 * x ^ (3 / 4 : ℝ)) (1000 * (N.natAbs : ℝ)) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
                |(∑ a ∈ Aset, ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * W (q : ℝ) else 0) - (∑ a ∈ Aset, Sa N a * ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a) then W (q : ℝ) else 0)| ≤ C₀ * (Scl * x * L ^ (3 / 2 - C - E / 2) * Real.log L + x * L ^ (-A))) :=
  KcShift148.prop148_of_blocks
    kcShift148_typeIPartX
    (KcShift148.TypeII.typeIIPartX_of_cor147
      (KcShift148.TypeII.cor147SigmaX_of_thm144
        (KcShift148.TypeII.thm144SigmaX_of_major_minor
          KcShift148.Major.prop33X
          (KcShift148.Minor.prop34X_of_blocks
            KcShift148.Minor.exciseX
            KcShift148.Minor.lem93AbsX
            KcShift148.Minor.sabsPrimX
            KcShift148.Minor.sdSumX
            KcShift148.Minor.minBadX
            KcShift148.Minor.minTransferX
            KcShift148.Minor.minContrX))))
