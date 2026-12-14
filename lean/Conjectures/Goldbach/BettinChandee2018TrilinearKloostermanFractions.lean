import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.FinalReduction
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagAssembly
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagVNonzero
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.OffDiagUStar

private lemma sumDFI_eq_frozen (M N : ℝ) (a : ℤ) (α β : ℕ → ℂ) :
    (letI := Classical.propDecidable;
      ∑ m ∈ Finset.Ioc ⌊M / 2⌋₊ ⌊M⌋₊,
        ∑ n ∈ (Finset.Ioc ⌊N / 2⌋₊ ⌊N⌋₊).filter (fun n : ℕ => Nat.Coprime m n),
          (let inv_m : ℤ := (ZMod.val ((m : ZMod n)⁻¹) : ℕ);
           α m * β n *
             Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
               (((a * inv_m : ℤ) : ℂ) / (n : ℂ))))) =
      BettinChandee.sumDFI M N a α β := by
  classical
  unfold BettinChandee.sumDFI BettinChandee.dyadic BettinChandee.eC BettinChandee.invVal
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Finset.sum_congr (by ext n; simp only [Finset.mem_filter]) fun n _ => ?_
  dsimp only
  congr 2
  congr 1
  push_cast
  rfl

private lemma sumBC_eq_frozen (A M N : ℝ) (ϑ : ℤ) (ν α β : ℕ → ℂ) :
    (letI := Classical.propDecidable;
      ∑ a ∈ Finset.Ioc ⌊A / 2⌋₊ ⌊A⌋₊,
        ∑ m ∈ Finset.Ioc ⌊M / 2⌋₊ ⌊M⌋₊,
          ∑ n ∈ (Finset.Ioc ⌊N / 2⌋₊ ⌊N⌋₊).filter (fun n : ℕ => Nat.Coprime m n),
            (let inv_m : ℤ := (ZMod.val ((m : ZMod n)⁻¹) : ℕ);
             ν a * α m * β n *
               Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                 (((ϑ * (a : ℤ) * inv_m : ℤ) : ℂ) / (n : ℂ))))) =
      BettinChandee.sumBC A M N ϑ 0 ν α β := by
  classical
  unfold BettinChandee.sumBC BettinChandee.dyadic BettinChandee.eC BettinChandee.invVal
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Finset.sum_congr (by ext n; simp only [Finset.mem_filter]) fun n _ => ?_
  dsimp only
  congr 2
  congr 1
  simp only [zero_mul, zero_div, add_zero]
  push_cast
  rfl

theorem Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions : (letI := Classical.propDecidable;
(∀ (ε : ℝ), 0 < ε →
  ∃ C_dfi : ℝ, 0 < C_dfi ∧
    ∀ (M N : ℝ) (a : ℤ) (α β : ℕ → ℂ),
      1 ≤ M → 1 ≤ N → a ≠ 0 →
      ‖∑ m ∈ Finset.Ioc ⌊M / 2⌋₊ ⌊M⌋₊,
        ∑ n ∈ (Finset.Ioc ⌊N / 2⌋₊ ⌊N⌋₊).filter (fun n : ℕ => Nat.Coprime m n),
          (let inv_m : ℤ := (ZMod.val ((m : ZMod n)⁻¹) : ℕ);
           α m * β n *
             Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
               (((a * inv_m : ℤ) : ℂ) / (n : ℂ))))‖ ≤
      C_dfi * ((((Int.natAbs a : ℝ) + M * N) * (M + N)) ^ ε) *
        Real.sqrt (∑ m ∈ Finset.Ioc ⌊M / 2⌋₊ ⌊M⌋₊, ‖α m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Ioc ⌊N / 2⌋₊ ⌊N⌋₊, ‖β n‖ ^ 2) *
        (((Int.natAbs a : ℝ) + M * N) ^ ((3 : ℝ) / 8)) *
        ((M + N) ^ ((11 : ℝ) / 48))) ∧
(∀ (ε : ℝ), 0 < ε →
  ∃ C_bc : ℝ, 0 < C_bc ∧
    ∀ (A M N : ℝ) (ϑ : ℤ) (ν α β : ℕ → ℂ),
      1 ≤ A → 1 ≤ M → 1 ≤ N → ϑ ≠ 0 →
      ‖∑ a ∈ Finset.Ioc ⌊A / 2⌋₊ ⌊A⌋₊,
        ∑ m ∈ Finset.Ioc ⌊M / 2⌋₊ ⌊M⌋₊,
          ∑ n ∈ (Finset.Ioc ⌊N / 2⌋₊ ⌊N⌋₊).filter (fun n : ℕ => Nat.Coprime m n),
            (let inv_m : ℤ := (ZMod.val ((m : ZMod n)⁻¹) : ℕ);
             ν a * α m * β n *
               Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                 (((ϑ * (a : ℤ) * inv_m : ℤ) : ℂ) / (n : ℂ))))‖ ≤
      C_bc * ((((Int.natAbs ϑ : ℝ) + A * M * N) * (M + N)) ^ ε) *
        Real.sqrt (∑ a ∈ Finset.Ioc ⌊A / 2⌋₊ ⌊A⌋₊, ‖ν a‖ ^ 2) *
        Real.sqrt (∑ m ∈ Finset.Ioc ⌊M / 2⌋₊ ⌊M⌋₊, ‖α m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Ioc ⌊N / 2⌋₊ ⌊N⌋₊, ‖β n‖ ^ 2) *
        Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A) / (M * N)) *
        (((A * M * N) ^ ((7 : ℝ) / 20)) * ((M + N) ^ ((1 : ℝ) / 4)) +
         ((A * M * N) ^ ((3 : ℝ) / 8)) * ((A * N + A * M) ^ ((1 : ℝ) / 8))))) := by
  classical
  have hFull := BettinChandee.bettin_chandee_full
    (BettinChandee.sumOb_bound_of_parts
      BettinChandee.sumVNonzero_bound
      BettinChandee.sumUStar_bound)
  refine ⟨?_, ?_⟩
  · intro ε hε
    obtain ⟨C, hC, hB⟩ := hFull.1 ε hε
    refine ⟨C, hC, fun M N a α β hM hN ha => ?_⟩
    have h := hB M N a α β hM hN ha
    dsimp only [BettinChandee.l2Norm, BettinChandee.dyadic] at h
    rw [sumDFI_eq_frozen]
    exact h
  · intro ε hε
    obtain ⟨C, hC, hB⟩ := hFull.2 ε hε
    refine ⟨C, hC, fun A M N ϑ ν α β hA hM hN hϑ => ?_⟩
    have h := hB A M N ϑ ν α β hA hM hN hϑ
    dsimp only [BettinChandee.l2Norm, BettinChandee.dyadic] at h
    rw [sumBC_eq_frozen]
    exact h
