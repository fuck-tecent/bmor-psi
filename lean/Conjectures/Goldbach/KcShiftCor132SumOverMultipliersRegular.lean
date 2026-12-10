import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Vaughan
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.RegDefs
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.Prop33R
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.ExciseR
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.L93SabsR
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.ContrR
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.BadR
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.TransferR
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.Prop34R
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.SquareR
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.PerronR
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.B5R
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.PerAR
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.LhsR
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.MassR
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.Cor132Sharp

/-!
# Regular-shift Corollary 13.2 (Karalis--Cleveland v4, pp. 76--77)

Assembles the full regular-shift sharp engine (`KcShiftReg.cor132Sharp_assembled` and
`KcShiftReg.massR`) and proves `Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular`.
-/

namespace KcShiftReg

theorem prop34R_assembled : Prop34RStmt :=
  prop34R_of_blocks exciseR lem93ShiftR sdSumR minBadR minTransferR minContrR

theorem thm23R_assembled : Thm23RStmt :=
  thm23R_assemble squareR prop33R prop34R_assembled

theorem cor62R_assembled : Cor62RStmt :=
  cor62R_of_thm23 thm23R_assembled

theorem typeIIR_assembled : TypeIIRStmt :=
  typeIIR_of_cor62 cor62R_assembled

theorem typeIR_assembled : TypeIRStmt :=
  typeIR_of_b5 b5R

theorem prop71R_assembled : Prop71RStmt :=
  prop71R_of_blocks KcShiftP71.vaughanRough lhsR typeIIR_assembled typeIR_assembled

theorem cor132Sharp_assembled : Cor132SharpStmt :=
  cor132Sharp_of_prop71 prop71R_assembled

end KcShiftReg

theorem Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular : (let bad := fun (x ζ A₀ : ℝ) (H : ℕ) => ∃ (d : ℕ) (_ : NeZero d) (χ : DirichletCharacter ℂ d), χ.IsPrimitive ∧ 1 < d ∧ (∃ s₀ : ℂ, DirichletCharacter.LFunction χ s₀ = 0 ∧ 1 - 2 * (Real.log x) ^ (-ζ) * (Real.log (Real.log x)) ^ 2 < s₀.re ∧ |s₀.im| ≤ x ^ 4) ∧ ∃ κ : ℕ, 1 ≤ κ ∧ (κ : ℝ) ≤ (Real.log x) ^ A₀ ∧ d ∣ H * κ; 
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
          let Rw := fun (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) => ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * Real.log (q : ℝ) else 0;
          ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ x ^ θ → ¬ bad x ζ A₀ N.natAbs →
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA;
              let Scl := (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3;
            (∀ u v : ℕ → ℝ, (∀ a ∈ Aset, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
              (∑ a ∈ Aset, |Rw x N a (u a) (v a) - Sa N a * (v a - u a) / (a : ℝ)| ≤ C₀ * (Scl * x * L ^ (5 / 2 - C - E / 2) * Real.log L + x * L ^ (-A)))) ∧
            (|∑ a ∈ Aset, Sa N a / (a : ℝ) - (Real.log 2) ^ k * Ser N| ≤ C₀ * (Real.log 2) ^ k * Ser N / Real.log L ∧
             (2 : ℝ) ^ (-(k : ℝ)) ≤ ∑ a ∈ Aset, Sa N a / (a : ℝ) ∧ ∑ a ∈ Aset, Sa N a / (a : ℝ) ≤ 2 * Ser N)) := by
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
  have hB36 : 36 ≤ B₀ := (KcShiftReg.paramHypR_facts hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨C₁, hC₁, x₁, hx₁, h1⟩ := KcShiftReg.cor132Sharp_assembled θ θ₂ ζ ι ϱ C E t k hP A hA
  obtain ⟨C₂, hC₂, x₂, hx₂, h2⟩ := KcShiftReg.massR θ θ₂ B₀ k hθ0 hθh hθ₂0 hθ₂h hB36 hk
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), max x₁ x₂,
    le_trans hx₁ (le_max_left _ _), ?_⟩
  intro x hx L Ser Sa Rw N hN hNe hNx hreg lam hlam1 hlamk hlam7 P inA Aset Scl
  have hx1' : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have hx2' : x₂ ≤ x := le_trans (le_max_right _ _) hx
  have hfam : KcShiftP71.Fam71 x k lam B₀ θ₂ := ⟨hlam1, hlamk, hlam7⟩
  have hLpos : 0 < L := Real.log_pos (by linarith only [hx₁, hx1'])
  have hL1 : 1 ≤ L := by
    have hx3 : 3 ≤ x := le_trans hx₁ hx1'
    have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
    have : Real.log 3 ≤ L := Real.log_le_log (by norm_num) hx3
    linarith
  have hPeq : ∀ i : Fin k, P i = KcShiftReg.markSet71R N k lam i := fun i => by
    ext ℓ; simp [P, KcShiftReg.markSet71R]
  have hAeq : Aset = KcShiftReg.Aset71R N k lam := by
    ext a
    simp only [Aset, KcShiftReg.Aset71R, inA, KcShiftReg.InA71R, Finset.mem_filter, hPeq]
  have hSereq : Ser N = KcShiftP71.Ser N := rfl
  have hSaeq : ∀ a, Sa N a = KcShiftP71.Sa N a := fun _ => rfl
  have hm := h2 x hx2' N hN hNe hNx lam hfam
  rw [← hAeq] at hm
  refine ⟨fun u v huv => ?_, ?_, hm.2.1, hm.2.2⟩
  · have huv' : ∀ a ∈ KcShiftReg.Aset71R N k lam, 0 ≤ u a ∧ u a ≤ v a ∧ v a ≤ x := by
      rw [← hAeq]; exact huv
    have hc1 := h1 x hx1' N hN hNe hNx hreg lam hfam u v huv'
    rw [← hAeq] at hc1
    have hnn : 0 ≤ Scl * x * L ^ (5 / 2 - C - E / 2) * Real.log L + x * L ^ (-A) := by
      have hlam1_0 : 0 ≤ lam 1 := le_trans (mul_nonneg (by linarith only [hB36])
        (Real.log_nonneg hL1)) hlam1
      have hlam_nn : ∀ i, 1 ≤ i → i ≤ k → 0 ≤ lam i := by
        intro i
        induction i with
        | zero => omega
        | succ i ih =>
          intro _ hi'
          by_cases hi0 : i = 0
          · simpa [hi0] using hlam1_0
          · exact le_trans (mul_nonneg (by norm_num) (ih (by omega) (by omega)))
              (hlam7 i (by omega) (by omega))
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i :=
        Finset.sum_nonneg fun i hi => hlam_nn i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
      have hScl_nn : 0 ≤ Scl := by
        dsimp [Scl]
        have : 0 ≤ (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 :=
          div_nonneg hsum_nn (Real.log_pos (by norm_num)).le
        linarith
      have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
      have hx0 : 0 ≤ x := by linarith only [hx₁, hx1']
      positivity
    exact hc1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hnn)
  · have hnn : 0 ≤ (Real.log 2) ^ k * Ser N / Real.log L := by
      have hS := KcShiftReg.ser_nonneg N
      have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
      have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
      exact div_nonneg (mul_nonneg (pow_nonneg hlog2 k) hS) hlogL
    calc |∑ a ∈ Aset, Sa N a / (a : ℝ) - (Real.log 2) ^ k * Ser N|
        ≤ C₂ * (Real.log 2) ^ k * Ser N / Real.log L := hm.1
      _ = C₂ * ((Real.log 2) ^ k * Ser N / Real.log L) := by ring
      _ ≤ max C₁ C₂ * ((Real.log 2) ^ k * Ser N / Real.log L) :=
          mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hnn
      _ = max C₁ C₂ * (Real.log 2) ^ k * Ser N / Real.log L := by ring
