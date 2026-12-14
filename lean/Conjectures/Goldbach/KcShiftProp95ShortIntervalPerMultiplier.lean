import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.FrozenBridge

open scoped BigOperators

set_option maxHeartbeats 2000000 in

theorem Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier : (let mult := fun (k : ℕ) (B x : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i;
let mset := fun (k : ℕ) (B x : ℝ) => @Finset.filter ℕ (mult k B x) (Classical.decPred (mult k B x)) (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1));
let Ser := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
let Sa := fun (N : ℤ) (a : ℕ) => Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
let Rw := fun (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) => ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * Real.log (q : ℝ) else 0;
∀ γ : ℝ, 0 < γ →
  ∀ k : ℕ, (k : ℝ) > 7 + 4 * γ →
    let g := ((k : ℝ) - 7) / 4 - γ;
    let C := min (1 / 100 : ℝ) (g / 16);
    let E := 5 + 2 * γ + g / 2;
    let ζ := 1 - C;
    let ι := 1 - g / (2 * (k : ℝ));
    let ϱ := 1 - g / (2 * (k : ℝ));
    let F := E + 4 * C - 2 * ζ;
    let d₁ := 2 * γ + 1;
    let t := F + min (min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F))) ((1 / 2) * (ι * (k : ℝ) - ϱ - d₁ - F));
    let A₀ := t + d₁ + 3;
    let c₀ := 2 * (k : ℝ) + 3 * A₀ + 1;
    let En := E + d₁ + 3;
    let E₁ := En + 10 * A₀ + 1;
    let A₂ := (E₁ + A₀ + 4 * C + 4) / 2;
    let B₃ := max (max (12 * (2 * (k : ℝ) * ι + En + 4 * C + 3 * A₀ + 3)) (10 * (c₀ + t + d₁ + 2))) (600 * (4 * A₂ + 2 * (k : ℝ) + 3) / (1 / 11 : ℝ) ^ 3);
    ∀ B : ℝ, B₃ ≤ B →
    ∀ N : ℤ, N ≠ 0 → Even N →
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        let L := Real.log x;
        ∀ l : ℝ, 0 < l → l ≤ x → Real.sqrt (x * l) ≤ l * L ^ (γ + 1 / 2) →
          ∀ u v : ℕ → ℝ, (∀ a ∈ mset k B x, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x ∧ v a - u a ≤ l) →
            ∑ a ∈ mset k B x, |Rw x N a (u a) (v a) - Sa N a * (v a - u a) / (a : ℝ)| ≤
              C₀ * (Real.sqrt (x * l) * L ^ (-γ - g / 4 - C) * (Real.log L) ^ 2 + x * L ^ (-5 * γ - 5))) := by
  dsimp only
  intro γ hγ k hk B hB N hN hNe
  obtain ⟨K,hK,x₀,hx₀,h⟩ := KcShift95.prop95_core γ hγ k hk B hB N hN hNe
  refine ⟨K,hK,x₀,hx₀,?_⟩
  intro x hx l hl hlx hshort u v huv
  have h' := h x hx l hl hlx hshort u v huv
  simp only [KcShift95.err,KcShift95.pairCount_unfold] at h'
  exact h'
