import Mathlib
import Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2.Core

theorem Conjectures.Goldbach.KcDeviationMultiplesAsymptoticV2 : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let R := fun n : ℕ => ∑ p ∈ Finset.range (n+1), w p * w (n-p); let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ (γ δ : ℝ), 0 < γ → γ < 1/2 → 0 < δ → ∃ c lam0 : ℝ, 0 < c ∧ 2 ^ 10 ≤ lam0 ∧ ∀ (M K : ℕ), 2 ≤ M → Even M → 2 ≤ K → Real.log (K : ℝ) ≥ max lam0 ((1 + Real.log (Real.log (3 * ((K * M : ℕ) : ℝ)))) ^ (2 + δ)) → ((Finset.Ico K (2 * K)).filter (fun k : ℕ => |R (k * M) - ((k * M : ℕ) : ℝ) * S (k * M)| > ((k * M : ℕ) : ℝ) * Real.exp (-(Real.log (K : ℝ)) ^ γ))).card < Real.sqrt (K : ℝ) * Real.exp (-c * Real.sqrt (Real.log (K : ℝ) * Real.log (Real.log (K : ℝ))))) := by
  classical
  dsimp only
  intro γ δ hγ0 hγ1 hδ
  obtain ⟨c, lam0, hc, hlam0, hmain⟩ := KcDevProgSqrtMain.progression_sqrt_saving_core γ δ hγ0 hγ1 hδ
  refine ⟨c, lam0, hc, hlam0, ?_⟩
  intro M K hM hMeven hK hfloor
  have hN3 : (3 : ℝ) ≤ ((K * M : ℕ) : ℝ) := by
    have : 3 ≤ K * M := by nlinarith
    exact_mod_cast this
  have hd : (M : ℤ) ≠ 0 := by omega
  have hwin : ∀ j : ℕ, j ∈ Finset.range K →
      ((K * M : ℕ) : ℝ) ≤ ((((K * M : ℕ) : ℤ) + (M : ℤ) * (j : ℤ) : ℤ) : ℝ) ∧
      ((((K * M : ℕ) : ℤ) + (M : ℤ) * (j : ℤ) : ℤ) : ℝ) ≤ 2 * ((K * M : ℕ) : ℝ) := by
    intro j hj
    have hjlt : j < K := Finset.mem_range.mp hj
    have heq : ((((K * M : ℕ) : ℤ) + (M : ℤ) * (j : ℤ) : ℤ) : ℝ) = (((K + j) * M : ℕ) : ℝ) := by
      push_cast; ring
    rw [heq]
    constructor
    · exact_mod_cast Nat.mul_le_mul_right M (show K ≤ K + j by omega)
    · have : (K + j) * M ≤ 2 * (K * M) := by nlinarith
      exact_mod_cast this
  have hϑ : (1 / 2 : ℝ) * Real.exp (-(Real.log (K : ℝ)) ^ γ) ≤ Real.exp (-(Real.log (K : ℝ)) ^ γ) := by
    linarith [Real.exp_pos (-(Real.log (K : ℝ)) ^ γ)]
  have hbound := hmain ((K * M : ℕ) : ℝ) ((K * M : ℕ) : ℤ) (M : ℤ) K hN3 hd hwin hfloor
    (Real.exp (-(Real.log (K : ℝ)) ^ γ)) hϑ
  have hcard :
      (((Finset.Ico K (2 * K)).filter (fun k : ℕ =>
        |KcDeviation.goldbachR (k * M) - ((k * M : ℕ) : ℝ) * KcDeviation.singularSeriesS (k * M)| >
          ((k * M : ℕ) : ℝ) * Real.exp (-(Real.log (K : ℝ)) ^ γ))).card : ℝ) ≤
      (((Finset.range K).filter (fun j : ℕ =>
        let n := ((K * M : ℕ) : ℤ) + (M : ℤ) * (j : ℤ)
        Even n ∧ |KcDeviation.goldbachR n.toNat - (n : ℝ) * KcDeviation.singularSeriesS n.toNat| >
          Real.exp (-(Real.log (K : ℝ)) ^ γ) * (n : ℝ))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn (fun k : ℕ => k - K)
      (fun k hk => by
        dsimp only
        obtain ⟨hIco, hgt⟩ := Finset.mem_filter.mp hk
        obtain ⟨hKk, hk2K⟩ := Finset.mem_Ico.mp hIco
        have hn_nat : K * M + M * (k - K) = k * M := by
          rw [mul_comm M (k - K), ← Nat.add_mul, Nat.add_sub_of_le hKk]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
        · obtain ⟨r, hr⟩ := hMeven
          refine ⟨((k * r : ℕ) : ℤ), ?_⟩
          rw [hn_nat, hr]; push_cast; ring
        · rw [hn_nat, Int.toNat_natCast]
          simpa only [Int.cast_natCast, mul_comm] using hgt)
      (fun k₁ hk₁ k₂ hk₂ heq => by
        dsimp only at heq
        have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk₁).1).1
        have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk₂).1).1
        omega)
  exact lt_of_le_of_lt hcard hbound
