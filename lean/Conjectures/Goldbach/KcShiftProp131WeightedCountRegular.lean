import Mathlib
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular

theorem Conjectures.Goldbach.KcShiftProp131WeightedCountRegular : (let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ; 
∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 5 / 6 ≤ ζ → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ θ : ℝ, 0 < θ → θ < 1 / 2 →
  ∀ (C E : ℝ), 0 < C → 0 < E →
    let F := E + 4 * C - 2 * ζ;
    F > 0 →
    ∀ k : ℕ, 1 ≤ k →
      ι * (k : ℝ) > 2 * F + ϱ →
        let m₀ := 1 / 2 - θ;
        let δ := m₀ / 8;
        let ε₁ := m₀ / 8;
      let t := F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F));
      let A₀ := t + 1;
      let c₀ := 2 * (k : ℝ) + 3 * A₀ + 1;
      let Es := E + 9 * A₀ + 1;
      let D₁ := (Es + 2 * A₀ + 4 * C + 3) / 2;
      let cs := ε₁ ^ 3 / 4800;
        let B₀ := max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3)) (10 * (c₀ + t + 2))) ((6 * D₁ + 3 * (k : ℝ) + 4) / cs);
      ∀ A : ℝ, 0 < A →
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
          let L := Real.log x;
          let Ser := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
          let Sa := fun (N : ℤ) (a : ℕ) => Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
          ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ → ¬ bad x ζ A₀ N.natAbs →
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA;
              let Scl := (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3;
            ∀ W : ℝ → ℝ, (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ 1) → (∀ s t : ℝ, s ≤ t → W s ≤ W t) →
              ∀ u v : ℕ → ℝ, (∀ a ∈ Aset, 4 * x ^ (3 / 4 : ℝ) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
                |(∑ a ∈ Aset, ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * W (q : ℝ) else 0) - (∑ a ∈ Aset, Sa N a * ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a) then W (q : ℝ) else 0)| ≤ C₀ * (Scl * x * L ^ (3 / 2 - C - E / 2) * Real.log L + x * L ^ (-A))) := by
  -- Parameter bounds follow the Corollary 13.2 construction in KcShiftCor132SumOverMultipliersRegular.
  intro bad θ₂ ζ ι ϱ hθ₂0 hθ₂h hθ₂ζ hζ1 hζ56 hι0 hθιϱ hϱ1 θ hθ0 hθh C E hC hE F hF k hk h2Fϱ
    m₀ δ ε₁ t A₀ c₀ Es D₁ cs B₀ A hA
  have hmin_pos : 0 < min (1 : ℝ) ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F)) :=
    lt_min one_pos (mul_pos (by norm_num) (by linarith only [h2Fϱ]))
  have hFt : KcShiftReg.FparR C E ζ < t := by
    change E + 4 * C - 2 * ζ < F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F))
    dsimp [F]
    linarith only [hmin_pos]
  have ht_hi : t ≤ F + (1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F) := by
    dsimp [t]
    linarith only [min_le_right (1 : ℝ) ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F))]
  have hϱ0 : 0 < ϱ := by linarith only [hθ₂0, hι0, hθιϱ]
  have h2t : 2 * t < ι * (k : ℝ) := by linarith only [ht_hi, h2Fϱ, hϱ0]
  have htϱ : t + ϱ < ι * (k : ℝ) := by linarith only [ht_hi, h2Fϱ, hF, hϱ0]
  have hP : KcShiftReg.ParamHypR θ θ₂ ζ ι ϱ C E t k :=
    ⟨hθ0, hθh, hθ₂0, hθ₂h, hθ₂ζ, hζ1, hζ56, hι0, hθιϱ, hϱ1, hC, hE, hF, hk, hFt, h2t, htϱ⟩
  obtain ⟨C₀, hC₀, x₀, hx₀, hcount⟩ :=
    KcShiftReg.prop71R_assembled θ θ₂ ζ ι ϱ C E t k hP A hA
  refine ⟨C₀, hC₀, x₀, hx₀, ?_⟩
  intro x hx L Ser Sa N hN hEven hNx hreg lam hfirst hlast hspace P inA Aset Scl
  intro W hW hmono u v huv
  have hfam : KcShiftP71.Fam71 x k lam B₀ θ₂ := ⟨hfirst, hlast, hspace⟩
  have hPeq : ∀ i : Fin k, P i = KcShiftReg.markSet71R N k lam i := fun i => by
    ext ℓ
    simp [P, KcShiftReg.markSet71R]
  have hAeq : Aset = KcShiftReg.Aset71R N k lam := by
    ext a
    simp only [Aset, KcShiftReg.Aset71R, inA, KcShiftReg.InA71R, Finset.mem_filter, hPeq]
  have hWJ : KcShiftReg.WJ71R x N k lam W u v := ⟨hW, hmono, hAeq ▸ huv⟩
  have he := hcount x hx N hN hEven hNx hreg lam hfam W u v hWJ
  unfold KcShiftReg.lhs71R KcShiftReg.main71R at he
  rw [← hAeq] at he
  exact he
