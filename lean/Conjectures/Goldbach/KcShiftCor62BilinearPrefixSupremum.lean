import Conjectures.Goldbach.KcShiftCor62BilinearPrefixSupremum.Assembly
import Conjectures.Goldbach.KcShiftCor62BilinearPrefixSupremum.Major
import Conjectures.Goldbach.KcShiftCor62BilinearPrefixSupremum.Inputs

namespace KcShiftTII

section

set_option maxHeartbeats 1000000 in
private theorem cor62Sigma_to_blockIISigmaAllZeta : Cor62SigmaStmtAllZeta → BlockIISigmaStmtAllZeta := by
  intro hC θ₂ ζ ι ϱ h1 h2 h3 h4 h6 h7 h8 δ C E hδ hδ2 hC0 hE ζβ hζβ F hF k hk hι
    t A₀ A₁ A₂ B₀ N hN
  have hP : ParamHypAllZeta θ₂ ζ ι ϱ δ C E ζβ k :=
    ⟨h1, h2, h3, h4, h6, h7, h8, hδ, hδ2, hC0, hE, hζβ, hF, hk, hι⟩
  obtain ⟨C₀, hC₀, x₀, hx₀, hmain⟩ := hC θ₂ ζ ι ϱ δ C E ζβ k hP N hN
  refine ⟨C₀, hC₀, x₀, hx₀, fun x hx => ?_⟩
  intro L z lam hl1 hlk hsep P inA V Aset uval M₁ M₂ hM₁ hM₂ hX1 hX2 a b ha hb u v huv β hβ
    hβs c hc ς hς hcs
  have key := hmain x hx lam ⟨hl1, hlk, hsep⟩ M₁ M₂
    ⟨hM₁, hM₂, hX1, hX2, le_rfl, le_rfl, le_rfl, le_rfl⟩ a b ha hb u v huv β hβ hβs c hc
    ς hς hcs
  convert key using 7
  all_goals (try rfl)
  all_goals (ext y; simp only [Aset, KcShiftTII.Aset, inA, InA, P, markSet, uval, Finset.mem_filter])

end

end KcShiftTII

private theorem cor62_prefixMean_bound (x : ℝ) (hx : 0 < x) (c : ℕ → ℂ)
    (hc : ∀ w, ‖c w‖ ≤ 1) :
    let means := (fun Q : ℝ =>
      Real.sqrt ((1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2)) ''
        Set.Ici (x ^ (1 / 2 : ℝ))
    0 ≤ sSup means ∧
      ∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
        ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ (sSup means) ^ 2 * Q := by
  let threshold := x ^ (1 / 2 : ℝ)
  let mass (Q : ℝ) := ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2
  let means := (fun Q : ℝ => Real.sqrt ((1 / Q) * mass Q)) '' Set.Ici threshold
  change 0 ≤ sSup means ∧ ∀ Q : ℝ, threshold ≤ Q → mass Q ≤ (sSup means) ^ 2 * Q
  have hth : 0 < threshold := Real.rpow_pos_of_pos hx _
  have hmass0 (Q : ℝ) : 0 ≤ mass Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmass (Q : ℝ) (hQ : threshold ≤ Q) : mass Q ≤ Q := by
    calc
      mass Q ≤ ∑ _q ∈ Finset.Icc 1 (Nat.floor Q), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro q _
        nlinarith [hc q, norm_nonneg (c q), mul_nonneg (sub_nonneg.mpr (hc q)) (norm_nonneg (c q))]
      _ = (Nat.floor Q : ℝ) := by simp [Nat.card_Icc]
      _ ≤ Q := Nat.floor_le (hth.le.trans hQ)
  have hbdd : BddAbove means := by
    refine ⟨1, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have hQ0 : 0 < Q := hth.trans_le hQ
    apply (Real.sqrt_le_iff).2
    refine ⟨zero_le_one, ?_⟩
    rw [one_div_mul_eq_div, one_pow, div_le_iff₀ hQ0, one_mul]
    exact hmass Q hQ
  have hsup (Q : ℝ) (hQ : threshold ≤ Q) :
      Real.sqrt ((1 / Q) * mass Q) ≤ sSup means :=
    le_csSup hbdd ⟨Q, hQ, rfl⟩
  have hs0 : 0 ≤ sSup means := (Real.sqrt_nonneg _).trans (hsup threshold le_rfl)
  refine ⟨hs0, fun Q hQ => ?_⟩
  have hQ0 : 0 < Q := hth.trans_le hQ
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsup Q hQ) 2
  rw [Real.sq_sqrt (mul_nonneg (by positivity) (hmass0 Q)), one_div_mul_eq_div,
    div_le_iff₀ hQ0] at hsq
  exact hsq

private theorem cor62_typeII_all_zeta : KcShiftTII.BlockIISigmaStmtAllZeta :=
  KcShiftTII.cor62Sigma_to_blockIISigmaAllZeta
    (KcShiftTII.F.perronSigmaAllZeta
      (KcShiftTII.HA.thm23hSigma_assembleAllZeta KcShiftTII.HA.squareSigma
        (KcShiftTII.HB.prop33h_of_lem41AllZeta KcShiftTII.L41.lem41)
        (KcShiftTII.C2Red.prop34h_of_section5AllZeta KcShiftTII.C2Red.lem93ShiftAbsAllZeta
          KcShiftTII.C2Red.sabsPrimAllZeta KcShiftTII.C2Bad.minBadShiftAllZeta
          KcShiftTII.minTransferShiftAllZeta KcShiftTII.C1.minContrShift
          KcShiftTII.lem51 KcShiftTII.lem52)))

theorem Conjectures.Goldbach.KcShiftCor62BilinearPrefixSupremum : (by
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
                  let Aset := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter inA;
                  let uval := fun (m n : ℕ) => ((m * n : ℕ) : ℤ) - N;
                  ∀ M₁ M₂ : ℕ, x ^ δ ≤ (M₁ : ℝ) → x ^ δ ≤ (M₂ : ℝ) → x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
                    ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
                      ∀ u v : ℕ → ℝ, (∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x) →
                        ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C) →
                          (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧ (ζβ = 0 ∨ n = 1 ∨ z < (n.minFac : ℝ))) → β n = 0) →
                          ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
                            let supMean := sSup ((fun Q : ℝ => Real.sqrt ((1 / Q) * ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2)) '' Set.Ici (x ^ (1 / 2 : ℝ)));
                              ‖∑ m ∈ Finset.Ioc a b, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
                                  ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
                                    β n * (1 / (V : ℂ)) * ∑ a' ∈ Aset.filter (fun a' => 0 < uval m n ∧ a' ∣ (uval m n).toNat ∧ u a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ v a'), c ((uval m n).toNat / a')‖ ≤
                                C₀ * ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * (supMean + 1 / L) * Real.log L) := by
  classical
  intro θ₂ ζ ι ϱ hθ₂ hθhalf hθζ hζ hι hθι hϱ δ C E hδ hδhalf hC hE ζβ hζβ F hF k hk hik
    t A₀ A₁ A₂ B₀ N hN
  obtain ⟨C₀, hC₀, x₀, hx₀, hmain⟩ :=
    cor62_typeII_all_zeta θ₂ ζ ι ϱ hθ₂ hθhalf hθζ hζ hι hθι hϱ
      δ C E hδ hδhalf hC hE ζβ hζβ hF k hk hik N hN
  refine ⟨C₀, hC₀, x₀, hx₀, ?_⟩
  intro x hx L z lam hlam₁ hlamk hsep P inA V Aset uval M₁ M₂ hM₁ hM₂ hX₁ hX₂
    a b ha hb u v huv β hβ hβs c hc supMean
  have hxpos : 0 < x := by linarith [hx₀.trans hx]
  obtain ⟨hs0, hmass⟩ := cor62_prefixMean_bound x hxpos c hc
  exact hmain x hx lam hlam₁ hlamk hsep M₁ M₂ hM₁ hM₂ hX₁ hX₂
    a b ha hb u v huv β hβ hβs c hc supMean hs0 hmass
