import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowLargeAll
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowSmallX
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowFrozenEncoding

open Set Finset MeasureTheory
open scoped BigOperators
open StepWindowModelProfile StepWindowNumericalBudget StepWindowResidualData StepWindowWindowTiling
noncomputable section

set_option maxHeartbeats 3000000 in
theorem Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare : (
by
  classical
  exact
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2) →
    ∀ (t : ℝ) (k : ℕ), 1/15 < t → t < 1/6 → 0 < k → (k : ℝ)*t ≤ 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ B : ℕ,
        ∀ (X d H : ℕ) (l u : Fin k → ℝ) (w : ℝ → ℝ),
          2 ≤ X → 0 < d → 0 < H → d*H ≤ X →
          (∀ i, 0 ≤ l i ∧ l i ≤ u i ∧ u i ≤ 2) →
          (k = 1 → ∀ i, l i = 0 ∧ u i = 2) →
          (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
          Function.support w ⊆ Set.Icc ((X : ℝ)/4) (X : ℝ) →
          (∀ x y, |w x-w y| ≤ (1000/(X : ℝ))*|x-y|) →
          let ell := Real.log (X : ℝ)
          let Z : ℕ := ⌈(2*(X : ℝ))^t⌉₊
          let primes := (Finset.Icc Z X).filter Nat.Prime
          let boxes : Finset (Fin k → ℕ) :=
            (Fintype.piFinset (fun _ : Fin k => primes)).filter (fun p =>
              ∀ i, Real.log (p i : ℝ)/ell ∈ Set.Ico (l i) (u i))
          let V := fun n : ℤ =>
            if 0 < n ∧ Squarefree n.natAbs then
              ell*w (n : ℝ)/(k.factorial : ℝ) *
                ((boxes.filter (fun p => ((∏ i, p i : ℕ) : ℤ) = n)).card : ℝ)
            else 0
          let A := fun y : ℝ =>
            ∫ p in {p : Fin k → ℝ |
              (∀ i, (Z : ℝ) ≤ p i ∧ Real.log (p i)/ell ∈ Set.Ico (l i) (u i)) ∧
              (∏ i, p i) ≤ y}, ∏ i, (Real.log (p i))⁻¹
          let ρ := fun n : ℤ =>
            ell*w (n : ℝ)/(k.factorial : ℝ) * (A (n : ℝ)-A ((n : ℝ)-1))
          let ud := fun n : ℤ => if n.natAbs.Coprime d then (d : ℝ)/(d.totient : ℝ) else 0
          let F := fun n : ℤ => V n-ρ n*ud n
          (∑' s : ℤ, (∑ j ∈ Finset.range H, F (s+(d : ℤ)*(j : ℤ)))^2) ≤
            C*(X : ℝ)*(1+Real.log (2*(X : ℝ)))^B*((H : ℝ)+(H : ℝ)^2/(Z : ℝ))) := by
  classical
  intro hGRH t k ht ht' hk hkt
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨C,hC,hLarge⟩ := StepWindowLargeAll.large_all hGRH k
    obtain ⟨S,hS,hSmall⟩ := StepWindowSmallX.small_case (k+1)
    refine ⟨C+S,by positivity,8*(k+1)+3,?_⟩
    intro X d H l u w hX hd hH hDH hbox h1 hw hsup hLip ℓ Z primes boxes V A ρ ud F
    have hZ : 2 ≤ Z := (cutoff_lower X t hX (by linarith)).1
    let lp := fun i => Real.exp (l i * Real.log (X : ℝ))
    let up := fun i => Real.exp (u i * Real.log (X : ℝ))
    have hEnc : (∑' s : ℤ, (∑ j ∈ Finset.range H, F (s+(d : ℤ)*(j : ℤ)))^2) =
        energy (residual (k+1) X Z d hX lp up w hsup) d H :=
      StepWindowFrozenEncoding.frozen_encoding (k+1) X Z d H hX hZ l u w hsup
    rw [hEnc]
    change _ ≤ (C+S)*(X : ℝ)*(ell X)^(8*(k+1)+3)*((H : ℝ)+(H : ℝ)^2/(Z : ℝ))
    by_cases hXL : 64≤X
    · have hB := hLarge X d H t l u w hXL hd hH hDH ht ht' hbox
        (fun h => h1 (by omega)) hw hsup hLip
      have hB' : energy (residual (k+1) X Z d hX lp up w hsup) d H ≤
          C*(X : ℝ)*(ell X)^(8*(k+1)+3)*((H : ℝ)+(H : ℝ)^2/(Z : ℝ)) := hB
      refine hB'.trans ?_
      have hL : 0 ≤ ell X := zero_le_one.trans (ell_one X hX)
      have hQ : 0 ≤ (H : ℝ)+(H : ℝ)^2/(Z : ℝ) := by
        exact add_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hS.le) (Nat.cast_nonneg _))
        (pow_nonneg hL _)) hQ
    · have hB := hSmall X Z d H hX (by omega) hZ hd hDH lp up w hw hsup
      refine hB.trans ?_
      have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1≤X by omega)
      have hLp : (1 : ℝ) ≤ (ell X)^(8*(k+1)+3) := one_le_pow₀ (ell_one X hX)
      have hZ0 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
      have hQ : (0 : ℝ) ≤ (H : ℝ)^2/(Z : ℝ) := div_nonneg (sq_nonneg _) hZ0
      calc
        S*(H : ℝ) = S*1*1*(H : ℝ) := by ring
        _ ≤ (C+S)*(X : ℝ)*(ell X)^(8*(k+1)+3)*((H : ℝ)+(H : ℝ)^2/(Z : ℝ)) := by
          have hC0 := hC.le
          gcongr
          · exact le_add_of_nonneg_left hC0
          · exact le_add_of_nonneg_right hQ

end
