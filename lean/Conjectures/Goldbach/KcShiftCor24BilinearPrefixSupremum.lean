import Mathlib
import Conjectures.Goldbach.KcShiftCor62BilinearPrefixSupremum

theorem Conjectures.Goldbach.KcShiftCor24BilinearPrefixSupremum : (by
  classical
  exact
    ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
      ∀ (δ C E : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E →
        ∀ ζβ : ℝ, (ζβ = 0 ∨ ζβ = ζ) →
          let F := E + 4 * C - ζ - ζβ;
          F > 0 →
          ∀ k : ℕ, 1 ≤ k →
            ι * (k : ℝ) > 2 * F + ϱ →
            let t := F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F));
            let A₀ := t + 1;
            let A₁ := (E + 10 * A₀ + 1 + 2 * C + 2) / 2;
            let A₂ := (E + 10 * A₀ + 1 + A₀ + 4 * C + 4) / 2;
            let B₀ := max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3)) (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2))) (600 * (4 * A₂ + 2 * (k : ℝ) + 3) / δ ^ 3);
            ∀ N : ℤ, N ≠ 0 →
              ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
                let L := Real.log x;
                let z := Real.exp (L ^ ζ);
                ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
                  let P := fun i : Fin k => (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)));
                  let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
                  let V := ∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ);
                  let G := fun (c : ℕ → ℂ) (u : ℤ) => if 0 < u then (1 / (V : ℂ)) * ∑ a ∈ (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun a => inA a ∧ a ∣ u.toNat), c (u.toNat / a) else 0;
                  ∀ M₁ M₂ : ℕ, x ^ δ ≤ (M₁ : ℝ) → x ^ δ ≤ (M₂ : ℝ) → x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
                    ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
                      ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 5 * x →
                        ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C) →
                          (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧ (ζβ = 0 ∨ n = 1 ∨ z < (n.minFac : ℝ))) → β n = 0) →
                          ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
                            let supMean := sSup ((fun Q : ℝ => Real.sqrt ((1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2)) '' Set.Ici (x ^ (1 / 2 : ℝ)));
                              ‖∑ m ∈ Finset.Ioc a b, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
                                  ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs ∧ u ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ v),
                                    β n * G c (((m * n : ℕ) : ℤ) - N)‖ ≤
                                C₀ * ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * (supMean + 1 / L) * Real.log L) := by
  classical
  intro θ ζ ι ϱ hθ hθ' hζ hζ' hι hρ hρ' δ C E hδ hδ' hC hE ζβ hζβ F hF k hk hkι
    t A₀ A₁ A₂ B₀ N hN
  obtain ⟨C₀, hC₀, x₀, hx₀, h62⟩ :=
    Conjectures.Goldbach.KcShiftCor62BilinearPrefixSupremum θ ζ ι ϱ hθ hθ' hζ hζ' hι hρ hρ'
      δ C E hδ hδ' hC hE ζβ hζβ hF k hk hkι N hN
  refine ⟨C₀, hC₀, x₀, hx₀, ?_⟩
  intro x hx L z lam hlow hhigh hgrowth P inA V G M₁ M₂ hM₁ hM₂ hMlo hMhi
    a b ha hb u v hu huv hv β hβ hsupport c hc supMean
  have h := h62 x hx lam hlow hhigh hgrowth M₁ M₂ hM₁ hM₂ hMlo hMhi a b ha hb
    (fun _ => u) (fun _ => v) (fun _ => ⟨hu, huv, hv⟩) β hβ hsupport c hc
  refine Eq.trans_le ?_ h
  apply congrArg (fun y : ℂ => ‖y‖)
  apply Finset.sum_congr rfl
  intro m _
  apply congrArg (fun y : ℂ => _ * y)
  change (∑ n ∈ (Finset.Ioc M₂ (2*M₂)).filter (fun n => n.Coprime N.natAbs ∧
      u ≤ ((m*n : ℕ) : ℝ) ∧ ((m*n : ℕ) : ℝ) ≤ v), β n * G c (((m*n : ℕ) : ℤ) - N)) =
    ∑ n ∈ (Finset.Ioc M₂ (2*M₂)).filter (fun n => n.Coprime N.natAbs),
      β n * (1/(V : ℂ)) * ∑ d ∈ ((Finset.Icc 1 (Nat.floor (5*x) + N.natAbs)).filter inA).filter
        (fun d => 0 < ((m*n : ℕ) : ℤ) - N ∧ d ∣ (((m*n : ℕ) : ℤ) - N).toNat ∧
          u ≤ ((m*n : ℕ) : ℝ) ∧ ((m*n : ℕ) : ℝ) ≤ v), c ((((m*n : ℕ) : ℤ) - N).toNat / d)
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hwin : u ≤ ((m*n : ℕ) : ℝ) ∧ ((m*n : ℕ) : ℝ) ≤ v
  · by_cases hpos : 0 < ((m*n : ℕ) : ℤ) - N
    · simp only [G, hwin, hpos, true_and, and_true, ite_true, Finset.filter_filter, mul_assoc]
    · simp only [G, hwin, hpos, false_and, and_true, ite_false,
        Finset.filter_false, Finset.sum_empty, mul_zero]
  · simp only [hwin, and_false, ite_false, Finset.filter_false, Finset.sum_empty, mul_zero, ite_self]
