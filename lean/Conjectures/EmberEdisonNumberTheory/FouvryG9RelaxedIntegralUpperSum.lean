import Mathlib
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuFouvryG9FiniteTransport
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuFouvryG9LiteralMother
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuFouvryG9SieveTotal
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuFouvryG9WeightedBoundaryIntegral

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
-/

theorem Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum :
    (∀ (n : ℕ) (hn : 0 < n) (h : ℝ) (hh : 0 ≤ h), (∑ q ∈ (@Finset.filter (Fin n × Fin n) (fun q => (4/53 : ℝ) ≤ ( 1 / 20 + (((q.1+1)) : ℝ) / (n : ℝ) * ( 17 / 60)) ∧ ( 1 / 20 + (q.1 : ℝ) / (n : ℝ) * ( 17 / 60)) < (1/10 : ℝ) ∧ (1/3 : ℝ) ≤ ( 1 / 4 + (((q.2+1)) : ℝ) / (n : ℝ) * ( 1 / 4)) ∧ ( 1 / 20 + (q.1 : ℝ) / (n : ℝ) * ( 17 / 60)) + 2*( 1 / 4 + (q.2 : ℝ) / (n : ℝ) * ( 1 / 4)) < 1+h) (fun _ => Classical.propDecidable _) Finset.univ), ( 1 / ((1-( 1 / 20 + (((q.1+1)) : ℝ) / (n : ℝ) * ( 17 / 60))-( 1 / 4 + (((q.2+1)) : ℝ) / (n : ℝ) * ( 1 / 4)))* ((5/9 : ℝ)*(1-( 1 / 20 + (((q.1+1)) : ℝ) / (n : ℝ) * ( 17 / 60)))-0))) * ( Real.log (((( 1 / 20 + (((q.1+1)) : ℝ) / (n : ℝ) * ( 17 / 60)))) / ((( 1 / 20 + (q.1 : ℝ) / (n : ℝ) * ( 17 / 60))))) * Real.log (((( 1 / 4 + (((q.2+1)) : ℝ) / (n : ℝ) * ( 1 / 4)))) / ((( 1 / 4 + (q.2 : ℝ) / (n : ℝ) * ( 1 / 4))))))) ≤ (9/5 : ℝ)*( ∫ u in (4/53 : ℝ)..(1/10), ∫ v in (1/3 : ℝ)..((1-u)/2), 1/(u*v*(1-u-v)*(1-u))) + 30000*(h+1/(n : ℝ))) := by
  intro n hn h hh
  classical
  have bound := MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9RelaxedIntegralUpperSum_le_low_add_error n hn h hh
  simp only [MathlibNt.SieveTheory.PrimeReciprocalLogRectangle.logarithmicRectangleMass,
      MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9RelaxedIntegralUpperSum,
      MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9RelaxedIntegralCells,
      MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9RelaxedIntegralCorner,
      MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.fouvryG9RelaxedIntegralLow,
      MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachB9AlphaGridPoint,
      MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachB9BetaGridPoint,
      MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachB9AlphaGridWidth,
      MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachB9BetaGridWidth,
      Nat.cast_add, Nat.cast_one, Nat.cast_succ] at bound ⊢
  convert bound using 1
  all_goals
    first
    | rfl
    | apply Finset.sum_congr
      · ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      · intro a ha
        rfl
