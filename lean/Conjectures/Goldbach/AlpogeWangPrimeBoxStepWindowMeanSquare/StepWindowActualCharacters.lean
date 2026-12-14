import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowRawData
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowWeightedSupport

open Finset Set
open scoped BigOperators
noncomputable section
namespace StepWindowActualCharacters

open StepWindowRawData StepWindowWeightedSupport StepWindowWeightedCDF
open scoped Classical

set_option maxHeartbeats 2400000 in
theorem characters (hGRH : StepWindowPrimeBlock.GRH) :
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (d X Z h : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
        (l u : Fin (k+1) → ℝ) (w : ℝ → ℝ)
        (hX : 64 ≤ X), 2 ≤ Z → Z ≤ X → d ≤ X → h ≤ X/32 →
        (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
        ∀ (hsup : Function.support w ⊆ Set.Icc ((X : ℝ)/4) X),
        (∀ x y, |w x-w y| ≤ (1000/(X : ℝ))*|x-y|) →
        let v := weightedReal (k+1) X (by omega) w hsup (count Z X l u)
        let ρ := weightedReal (k+1) X (by omega) w hsup (mass Z l u)
        (∑' s : ℤ,
          ‖(∑ j ∈ Finset.range h, χ ((s+(j : ℤ) : ℤ) : ZMod d)*(v (s+(j : ℤ)) : ℂ)) -
            (if χ = 1 then (∑ j ∈ Finset.range h, (ρ (s+(j : ℤ)) : ℂ)) else 0)‖^2) ≤
          C*(X : ℝ)*(1+Real.log (2*(X : ℝ)))^(8*(k+1)+2)*
            ((h : ℝ)+(if χ = 1 then (h : ℝ)^2/(Z : ℝ) else 0)) := by
  classical
  intro k
  obtain ⟨C,hC,hW⟩ := grh_weighted_prefix hGRH k
  refine ⟨C,hC,?_⟩
  intro d X Z h _ χ l u w hX hZ hZX hd hh hw hsup hLip v ρ
  let a := charCoeff k d χ Z X l u
  let κ := normalizer (k+1) X
  let L := 1+Real.log (2*(X : ℝ))
  have hX64 : (64 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ)≤X := by positivity
  have hZ0 : (0 : ℝ)<Z := by exact_mod_cast (by omega : 0<Z)
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
  have hκ : 0 ≤ κ := div_nonneg hlog (Nat.cast_nonneg _)
  have hκL : κ ≤ L := by
    calc
      _ ≤ Real.log (X : ℝ) := div_le_self hlog (by exact_mod_cast Nat.factorial_pos (k+1))
      _ ≤ _ := by
        have h := Real.log_le_log (by linarith : (0:ℝ)<X) (by linarith : (X:ℝ)≤2*X)
        dsimp [L]
        linarith
  have he (n : ℤ) (hn : w n ≠ 0) :
      a n = delta (fun m : ℤ => StepWindowAggregateBand.extendedCDF k d χ Z X l u m) n := by
    have hn' := hsup hn
    have hl : (2 : ℝ) ≤ n := by linarith [hn'.1]
    exact charCoeff_delta k d χ Z X l u hZ n (by exact_mod_cast hl) (by exact_mod_cast hn'.2)
  have H := hW d χ X Z l u h w a hX hZ hZX hd hh hw hsup hLip he
  have hterm (n : ℤ) :
      χ (n : ZMod d)*(v n : ℂ) - (if χ = 1 then (ρ n : ℂ) else 0) =
        (κ : ℂ)*(w n : ℂ)*a n := by
    have hv : v n = κ*w n*count Z X l u n := rfl
    have hr : ρ n = κ*w n*mass Z l u n := rfl
    rw [hv,hr]
    unfold a charCoeff
    push_cast
    by_cases hχ : χ=1
    · simp only [ite_eq_left hχ]; ring
    · simp only [ite_eq_right hχ]; ring
  have hrow (s : ℤ) :
      ((∑ j ∈ Finset.range h, χ ((s+(j : ℤ) : ℤ) : ZMod d)*(v (s+(j : ℤ)) : ℂ)) -
        (if χ = 1 then ∑ j ∈ Finset.range h, (ρ (s+(j : ℤ)) : ℂ) else 0)) =
          (κ : ℂ)*∑ j ∈ Finset.range h, (w ((s+(j : ℤ) : ℤ) : ℝ) : ℂ)*a (s+(j : ℤ)) := by
    have hI :
        (if χ = 1 then ∑ j ∈ Finset.range h, (ρ (s+(j : ℤ)) : ℂ) else 0) =
          ∑ j ∈ Finset.range h, (if χ = 1 then (ρ (s+(j : ℤ)) : ℂ) else 0) := by
      by_cases hc : χ=1
      · simp only [ite_eq_left hc]
      · simp only [ite_eq_right hc,Finset.sum_const_zero]
    rw [hI,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hterm,mul_assoc]
  let F (s : ℤ) := ‖(∑ j ∈ Finset.range h,
    χ ((s+(j : ℤ) : ℤ) : ZMod d)*(v (s+(j : ℤ)) : ℂ)) -
      (if χ = 1 then (∑ j ∈ Finset.range h, (ρ (s+(j : ℤ)) : ℂ)) else 0)‖^2
  have hp (s : ℤ) :
      F s = κ^2*‖∑ j ∈ Finset.range h, (w ((s+(j : ℤ) : ℤ) : ℝ) : ℂ)*a (s+(j : ℤ))‖^2 := by
    dsimp only [F]
    rw [hrow,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hκ]
  have hhB : 0 ≤ C*(X : ℝ)*L^(8*(k+1))*((h : ℝ)+(if χ = 1 then (h : ℝ)^2/(Z : ℝ) else 0)) :=
    by have hL : 0 ≤ L := add_nonneg zero_le_one (Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*(X:ℝ)))
       split_ifs <;> positivity
  calc
    _ = κ^2*(∑' s : ℤ, ‖∑ j ∈ Finset.range h, (w (s+(j : ℤ)) : ℂ)*a (s+(j : ℤ))‖^2) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun s => ?_
      have hps := hp s
      by_cases hc : χ = 1
      · simpa only [F,ite_eq_left hc,Int.cast_add,Int.cast_natCast] using hps
      · simpa only [F,ite_eq_right hc,Int.cast_add,Int.cast_natCast] using hps
    _ ≤ κ^2*(C*(X : ℝ)*L^(8*(k+1))*((h : ℝ)+(if χ = 1 then (h : ℝ)^2/(Z : ℝ) else 0))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg κ)
      by_cases hc : χ = 1
      · simpa only [L,ite_eq_left hc] using H
      · simpa only [L,ite_eq_right hc] using H
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ hκL 2) hhB).trans_eq ?_
      by_cases hc : χ = 1
      · simp only [ite_eq_left hc,← show L = 1+Real.log (2*(X:ℝ)) from rfl,pow_add L (8*(k+1)) 2]
        ring
      · simp only [ite_eq_right hc,add_zero,← show L = 1+Real.log (2*(X:ℝ)) from rfl,pow_add L (8*(k+1)) 2]
        ring

end StepWindowActualCharacters
end
