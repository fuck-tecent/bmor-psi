import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowDyadicAssembly
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowIntegerCellEnergy

open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section
namespace StepWindowAggregateBand
open scoped Classical

open StepWindowDyadicAssembly StepWindowIntegerCellEnergy StepWindowPrimeAdditiveEnergy

set_option maxHeartbeats 1800000 in
private theorem finite_energy_sum {α ι : Type*} (T : Finset α) (S : Finset ι)
    (a : ι → α → ℂ) (E : ℝ) (h : ∀ i ∈ S, (∑ j ∈ T, ‖a i j‖^2) ≤ E) :
    (∑ j ∈ T, ‖∑ i ∈ S, a i j‖^2) ≤ (S.card : ℝ)^2*E := by
  have hp (j : α) : ‖∑ i ∈ S, a i j‖^2 ≤ (S.card : ℝ)*∑ i ∈ S, ‖a i j‖^2 := by
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => ‖a i j‖))
  calc
    _ ≤ ∑ j ∈ T, (S.card : ℝ)*∑ i ∈ S, ‖a i j‖^2 := Finset.sum_le_sum fun j _ => hp j
    _ = (S.card : ℝ)*∑ i ∈ S, ∑ j ∈ T, ‖a i j‖^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (S.card : ℝ)*∑ _i ∈ S, E :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (Nat.cast_nonneg _)
    _ = _ := by simp [nsmul_eq_mul]; ring

set_option maxHeartbeats 1800000 in
def extendedCDF (k d : ℕ) (χ : DirichletCharacter ℂ d) (Z X : ℝ)
    (l u : Fin (k+1) → ℝ) (x : ℝ) : ℂ :=
  ∑ c ∈ cells Z X l u, evaluate k d χ (cellLower Z l c) (cellUpper Z u c) x

set_option maxHeartbeats 1800000 in
theorem grh_global_band (hGRH : StepWindowPrimeBlock.GRH) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (k d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (X Z : ℝ)
        (l u : Fin (k+1) → ℝ) (R h : ℕ), 2 ≤ X → 2 ≤ Z → (d : ℝ) ≤ X →
        0 < R → 0 < h → h ≤ R →
        let P := (C*(1+Real.log (2*X))^3)^(k+1)
        let D := if χ = 1 then (2 : ℝ)^(k+1)-1 else 0
        let G := 12/Real.log (2 : ℝ)
        let Q := 3^(k+1)+G^(k+1)
        let f := extendedCDF k d χ Z X l u
        let E := 60*(R : ℝ)*(2*(P*Real.sqrt X)^2*(2*(h : ℝ)/(R : ℝ)) +
          4*(D*P*X/Real.sqrt Z)^2*(2*(h : ℝ)/(R : ℝ))^2 + 2*(Q*X)^2/X^3) +
          2*(R : ℝ)*(2/Real.log 2)^2
        (∑ i ∈ Finset.range R, ‖f ((R+i+h : ℕ) : ℝ)-f ((R+i : ℕ) : ℝ)‖^2) ≤
          ((cells Z X l u).card : ℝ)^2*E := by
  classical
  obtain ⟨C,hC,hband⟩ := grh_linear_energy hGRH
  refine ⟨C,hC,?_⟩
  intro k d _ χ X Z l u R h hX hZ hd hR hh hhR P D G Q f E
  let S := cells Z X l u
  let F (c : Fin (k+1) → ℕ) := evaluate k d χ (cellLower Z l c) (cellUpper Z u c)
  let g (c : Fin (k+1) → ℕ) (i : ℕ) :=
    F c ((R+i+h : ℕ) : ℝ)-F c ((R+i : ℕ) : ℝ)
  have hN (c) (hc : c ∈ S) : (∑ i ∈ Finset.range R, ‖g c i‖^2) ≤ E := by
    let Y (i : Fin (k+1)) := Z*2^(c i)
    have hp := cell_params Z X l u c (by linarith) hc
    have hyp (i : Fin (k+1)) : Z ≤ Y i ∧ Y i ≤ 2*X ∧ Y i ≤ cellLower Z l c i ∧
        cellLower Z l c i ≤ cellUpper Z u c i ∧ cellUpper Z u c i ≤ 2*Y i := by
      obtain ⟨h1,h2,h3,h4,h5⟩ := hp.1 i
      exact ⟨h1,h2.trans (by linarith),h3,h4,h5⟩
    have hyp' (i : Fin (k+1)) : 2 ≤ Y i ∧ Y i ≤ cellLower Z l c i ∧ cellUpper Z u c i ≤ 2*Y i :=
      ⟨hZ.trans (hyp i).1,(hyp i).2.2.1,(hyp i).2.2.2.2⟩
    have hi := integer_energy k d χ Y (cellLower Z l c) (cellUpper Z u c) hyp' R h hR
    have hlin := hband k d χ X Z (R : ℝ) (h : ℝ) Y (cellLower Z l c) (cellUpper Z u c)
      hX hZ hd (by exact_mod_cast hR) (by exact_mod_cast hh) (by exact_mod_cast hhR) hyp hp.2
    change (∫ x in Icc (R : ℝ) (2*(R : ℝ)), ‖F c (x+(h : ℝ))-F c x‖^2) ≤
      30*(R : ℝ)*(2*(P*Real.sqrt X)^2*(2*(h : ℝ)/(R : ℝ)) +
      4*(D*P*X/Real.sqrt Z)^2*(2*(h : ℝ)/(R : ℝ))^2 + 2*(Q*X)^2/X^3) at hlin
    exact hi.trans ((add_le_add (mul_le_mul_of_nonneg_left hlin (by norm_num : (0:ℝ)≤2)) le_rfl).trans_eq
      (by change _ = 60*(R : ℝ)*_ + 2*(R : ℝ)*(2/Real.log 2)^2; ring))
  have hEq (i : ℕ) :
      f ((R+i+h : ℕ) : ℝ)-f ((R+i : ℕ) : ℝ) = ∑ c ∈ S, g c i := by
    change (∑ c ∈ S, F c ((R+i+h : ℕ) : ℝ)) -
      (∑ c ∈ S, F c ((R+i : ℕ) : ℝ)) = _
    rw [← Finset.sum_sub_distrib]
  simp_rw [hEq]
  exact finite_energy_sum (Finset.range R) S g E hN

end StepWindowAggregateBand
end
