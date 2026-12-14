import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowSmallX
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowLargeShort
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowSupportTiling

open Finset Set
open scoped BigOperators
noncomputable section
namespace StepWindowLargeAll

open StepWindowResidualData StepWindowRawData StepWindowLargeShort StepWindowSmallX StepWindowModelProfile
  StepWindowSupportTiling StepWindowWindowTiling StepWindowSparseMasks
  StepWindowActualRough StepWindowNumericalBudget

set_option maxHeartbeats 3000000 in
theorem large_all (hGRH : StepWindowPrimeBlock.GRH) :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (X d H : ℕ) (t : ℝ) (l u : Fin (k+1) → ℝ) (w : ℝ → ℝ)
        (hX : 64 ≤ X), 0<d → 0<H → d*H≤X →
        1/15 < t → t < 1/6 →
        (∀ i, 0 ≤ l i ∧ l i ≤ u i ∧ u i ≤ 2) →
        (k=0 → ∀ i, l i=0 ∧ u i=2) →
        (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
        ∀ (hsup : Function.support w ⊆ Set.Icc ((X : ℝ)/4) X),
        (∀ x y, |w x-w y| ≤ (1000/(X : ℝ))*|x-y|) →
        let Z := cutoff X t
        let lp := fun i => Real.exp (l i*Real.log (X : ℝ))
        let up := fun i => Real.exp (u i*Real.log (X : ℝ))
        energy (residual (k+1) X Z d (by omega) lp up w hsup) d H ≤
          C*(X : ℝ)*(ell X)^(8*(k+1)+3)*((H : ℝ)+(H : ℝ)^2/(Z : ℝ)) := by
  intro k
  obtain ⟨C,hC,hShort⟩ := large_short hGRH k
  let P := 1+totientBudget*modelBud1 k
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hP : 0 ≤ P := by dsimp [P,totientBudget,modelBud1]; positivity
  let A := C+P^2
  have hA : 0 < A := add_pos_of_pos_of_nonneg hC (sq_nonneg P)
  refine ⟨4^128*A,by positivity,?_⟩
  intro X d H t l u w hX hd hH hdH ht ht' hbox h1 hw hsup hLip Z lp up
  have hx : 2≤X := by omega
  have hXR : (64 : ℝ)≤X := by exact_mod_cast hX
  have hR1 : (1 : ℝ)≤X := by linarith
  have ht0 : 0<t := by linarith
  obtain ⟨hZ,hpow⟩ := cutoff_lower X t hx ht0
  have hZ0 : (0 : ℝ)<Z := by exact_mod_cast (by omega : 0<Z)
  have hzx := cutoff_upper X t hX ht'.le
  have hdX : d ≤ X := (Nat.le_mul_of_pos_right d hH).trans hdH
  have hL1 := ell_one X hx
  have hL0 : 0 ≤ ell X := zero_le_one.trans hL1
  let R := X/32
  let K := max 1 (R/d)
  let B := 8*(k+1)+3
  let B' := (ell X)^B
  let M := P*(ell X)^(k+2)
  let E := A*(X : ℝ)*B'*((H : ℝ)+(H : ℝ)^2/(Z:ℝ))
  let F := residual (k+1) X Z d hx lp up w hsup
  let v := castComplex (rawV (k+1) X Z hx lp up w hsup)
  let ρ := castComplex (modelR (k+1) X Z hx lp up w hsup)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hE : 0 ≤ E := by dsimp [E,B']; positivity
  have hch := chunk_length X d H hX hd hdH
  have hHk : H ≤ 128*(min K H) := by
    have hh := hch.1
    by_cases hk : K≤H
    · simpa only [min_eq_left hk] using hh
    · rw [min_eq_right (by omega)]
      omega
  have hend : (d ≤ R ∧ d*K ≤ R) ∨ (R < d ∧ K = 1) := hch.2
  have hρ := (model_control k X Z l u w hX hZ hzx hbox h1 hw hsup hLip).1
  have hV := (masks_data Z X d lp up t w hx hZ hd hdX ht0 hpow hw hsup).1
  have hF (n : ℤ) : ‖F n‖ ≤ M := by
    have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hR1
    have hCρ : 0 ≤ modelBud1 k := by dsimp [modelBud1]; positivity
    have hbn : 0 ≤ modelBud1 k*(ell X)^(k+1) := by positivity
    have hρ' : ‖ρ n‖ ≤ modelBud1 k*(ell X)^(k+1) := by
      simpa only [ρ,castComplex_apply,Complex.norm_real,Real.norm_eq_abs] using hρ n
    have hh := residual_point d v ρ n (Real.log (X : ℝ))
      (modelBud1 k*(ell X)^(k+1)) hlog hbn (hV n) hρ'
    refine hh.trans ?_
    calc
      _ ≤ ell X+(totientBudget*ell X)*(modelBud1 k*(ell X)^(k+1)) := by
        exact add_le_add (log_le_ell X hx) (mul_le_mul_of_nonneg_right (totient_le d X hx hd hdX) hbn)
      _ = ell X+(totientBudget*modelBud1 k)*(ell X)^(k+2) := by
        rw [show k+2=(k+1)+1 by omega,pow_succ]
        ring
      _ ≤ _ := by
        have hl : ell X ≤ (ell X)^(k+2) := by
          simpa only [pow_one] using (pow_le_pow_right₀ hL1 (by omega : 1≤k+2))
        change _ ≤ (1+totientBudget*modelBud1 k)*(ell X)^(k+2)
        linarith only [hl]
  have hSmall (h : ℕ) (hh : h ≤ min K H) : energy F d h ≤ E := by
    by_cases hh0 : h=0
    · rw [hh0,energy_zero]
      exact hE
    have hhp : 0<h := Nat.pos_of_ne_zero hh0
    rcases hend with ⟨hdl,hdk⟩ | ⟨hdl,hdk⟩
    · have hdh : d*h ≤ X/32 := (Nat.mul_le_mul_left d (le_min_iff.mp hh).1).trans hdk
      have hhH : h ≤ H := (le_min_iff.mp hh).2
      have hh' := hShort X d h t l u w hX hd hhp hdh ht ht' hbox h1 hw hsup hLip
      refine hh'.trans ?_
      change C*(X:ℝ)*B'*((h:ℝ)+(h:ℝ)^2/(Z:ℝ)) ≤ E
      dsimp only [E]
      have hcA : C ≤ A := le_add_of_nonneg_right (sq_nonneg _)
      gcongr
    · have he : h=1 := by have hn := (le_min_iff.mp hh).1; omega
      subst h
      have hs := sparse_energy F (intSupport X) d 1 M hd hM
        (residual_outside (k+1) X Z d hx lp up w hsup) (fun n _ => hF n)
      rw [card_support] at hs
      simp only [Nat.cast_one,one_pow,one_mul] at hs
      refine hs.trans ?_
      have hPow : (ell X)^((k+2)*2) ≤ B' := pow_le_pow_right₀ hL1 (by dsimp [B]; omega)
      have hA' : P^2 ≤ A := le_add_of_nonneg_left hC.le
      have hh1 : (1:ℝ)≤(H:ℝ)+(H:ℝ)^2/(Z:ℝ) := by
        have hH1 : (1:ℝ)≤H := by exact_mod_cast hH
        linarith [div_nonneg (sq_nonneg (H:ℝ)) hZ0.le]
      change (X:ℝ)*(P*(ell X)^(k+2))^2 ≤ E
      rw [mul_pow,← pow_mul]
      have hBp : 0 ≤ B' := pow_nonneg hL0 _
      have hprod : P^2*(ell X)^((k+2)*2) ≤ A*B' :=
        mul_le_mul hA' hPow (pow_nonneg hL0 _) hA.le
      calc
        _ ≤ (X:ℝ)*(A*B') := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
        _ = A*(X:ℝ)*B' := by ring
        _ ≤ E := le_mul_of_one_le_right
          (mul_nonneg (mul_nonneg hA.le (Nat.cast_nonneg _)) hBp) hh1
  have htiled := tile F d (min K H) E hE hSmall 128 H hHk
  simpa only [E,B',B,A,F,mul_assoc] using htiled

end StepWindowLargeAll
end
