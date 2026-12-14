import Mathlib
import Conjectures.QuadraticPrimes.SemiprimeGapConicBijection
import Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudget.MarkedLower
import Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudget.Counting

open Filter Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudgetAux

theorem Conjectures.QuadraticPrimes.SeparatedSemiprimeConicBudget : (letI := Classical.propDecidable; ∃ b : ℝ, 0≤b ∧ b<1 ∧ ∀ N : ℕ, ∃ x z : ℕ, N<x ∧ 4*x^2+1≤z^3 ∧ (z-1)^3<4*x^2+1 ∧ (let F := fun k : ℕ => 4*k^2+1; let z₀ := Nat.nthRoot 5 (x^2); let H := x / (Nat.log 2 (2+x))^2; let K := Finset.Ioc (x/2) x; let R := (K.filter fun k => z₀ < (F k).minFac).card; ((K.filter fun k => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*z<p ∧ p<q ∧ H<q-p ∧ F k=p*q).card : ℝ) ≤ b*R)) := by
  classical
  obtain ⟨C,hC,hupper⟩ := rough_upper
  obtain ⟨c,hc,hlower⟩ := marked_tally_lower
  -- Each marked value contributes at most eight times to the lower sieve bound.
  let δ : ℝ := min (1/2) (c / (8*C))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ2 : δ ≤ 1/2 := min_le_left _ _
  have hδC : 8*δ*C ≤ c := by
    have h := (le_div_iff₀ (by positivity : 0 < 8*C)).mp (min_le_right (1/2) (c/(8*C)))
    dsimp only [δ]; linarith only [h]
  refine ⟨1-δ,by linarith only [hδ2],by linarith only [hδ],?_⟩
  have hall := (hupper.and hlower).and marked_complement
  obtain ⟨M,hM⟩ := eventually_atTop.mp hall
  intro N
  let x := 2*(max N M+2)
  have hN : N < x := by dsimp [x]; omega
  have hx : M ≤ x := by dsimp [x]; omega
  have hx1 : 1 < x := by dsimp [x]; omega
  have hxev : Even x := ⟨max N M+2,by dsimp [x]; omega⟩
  let z := Nat.nthRoot 3 (4*x^2) + 1
  have hz : 4*x^2+1 ≤ z^3 := (Nat.nthRoot_lt_iff (by decide : 3 ≠ 0)).mp (Nat.lt_succ_self _)
  have hz' : (z-1)^3 < 4*x^2+1 := by
    dsimp only [z]; rw [Nat.add_sub_cancel]
    exact Nat.lt_succ_of_le ((Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mp le_rfl)
  refine ⟨x,z,hN,hz,hz',?_⟩
  obtain ⟨⟨hu,hl⟩,hg⟩ := hM x hx
  have hlog : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast hx1)
  have hbound : 8*δ*((roughSet x).card:ℝ) ≤ c*(x:ℝ)/Real.log x := by
    calc _ ≤ (8*δ) * (C*x/Real.log x) := mul_le_mul_of_nonneg_left hu (by positivity)
         _ = (8*δ*C)*((x:ℝ)/Real.log x) := by ring
         _ ≤ c*((x:ℝ)/Real.log x) := mul_le_mul_of_nonneg_right hδC (by positivity)
         _ = _ := by ring
  have hfinal : ((separated x z).card : ℝ) ≤ (1-δ)*((roughSet x).card:ℝ) := by
    linarith only [hbound,hl hxev,hg z hz]
  dsimp only
  convert hfinal using 1 <;> congr!
  ext k
  simp only [roughSet, Finset.mem_filter]
