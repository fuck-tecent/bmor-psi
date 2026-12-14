import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Cover
import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.CRT
import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Reduce1
import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Reduce12
import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Reduce121
import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Input11
import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Input13
import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Input1212
import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Input1213
import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Input1214
import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Input122
import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Input2
import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Input3

theorem fgkmt_from_prime_distribution
    (hBV : OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1.H1) : (letI := Classical.propDecidable;
(∀ (x y : ℕ) (a : ℕ → ℕ),
  2 ≤ x → 1 ≤ y →
  (∀ t ∈ Finset.Icc 1 y,
    ∃ p ∈ (Finset.Icc 2 x).filter (fun p : ℕ => p.Prime),
      t % p = (a p) % p) →
  ∃ m ∈ Finset.Icc (x + 1)
      (x + (∏ p ∈ (Finset.Icc 2 x).filter (fun p : ℕ => p.Prime), p)),
    ∀ t ∈ Finset.Icc 1 y, ¬(m + t).Prime) ∧
(∃ (c_cov : ℝ) (X₀ : ℕ),
  0 < c_cov ∧ 30 ≤ X₀ ∧
  ∀ x : ℕ, X₀ ≤ x →
    ∃ a : ℕ → ℕ,
      ∀ t ∈ Finset.Icc 1
          ⌊c_cov * (x : ℝ) * Real.log (x : ℝ) *
            Real.log (Real.log (Real.log (x : ℝ))) /
              Real.log (Real.log (x : ℝ))⌋₊,
        ∃ p ∈ (Finset.Icc 2 x).filter (fun p : ℕ => p.Prime),
          t % p = (a p) % p)) := by
  classical
  have hprime (s : Finset ℕ) :
      @Finset.filter ℕ Nat.Prime (fun n => Classical.propDecidable (Nat.Prime n)) s =
        @Finset.filter ℕ Nat.Prime Nat.decidablePrime s :=
    Finset.filter_congr_decidable s _ _
  simp only [hprime]
  refine ⟨fgkmt_crt, OMA.R_Erdos687_erdos_687_variants_fgkmt_R1.cover_from_inputs ?_ FgkmtInput2.OMA.solution FgkmtInput3.OMA.solution⟩
  apply OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1.main FgkmtInput11.OMA.solution _ FgkmtInput13.OMA.solution
  apply OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1.main _ FgkmtInput122.OMA.solution
  exact OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1.main hBV FgkmtInput1212.OMA.solution
    FgkmtInput1213.OMA.solution FgkmtInput1214.OMA.solution
