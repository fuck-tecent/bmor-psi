import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowDiscreteAssembly
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowSparseMasks
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowRawData

open Finset
open scoped BigOperators
noncomputable section
namespace StepWindowFinalShort

open StepWindowSparseMasks StepWindowWindowTiling StepWindowRawData
open scoped Classical

set_option maxHeartbeats 5000000 in
private theorem character_card (d : ℕ) [NeZero d] :
    Fintype.card (DirichletCharacter ℂ d) = d.totient := by
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

set_option maxHeartbeats 5000000 in
theorem principal_gain (d H : ℕ) [NeZero d] (v ρ : ℤ →₀ ℝ)
    (squares nonunits : Finset ℤ) (M E₁ E₂ : ℝ) (hM : 0 ≤ M)
    (hv : ∀ n, |v n| ≤ M)
    (hsq : ∀ n, ¬ Squarefree n.natAbs → v n ≠ 0 → n ∈ squares)
    (hnu : ∀ n : ℤ, ¬ IsUnit (n : ZMod d) → v n ≠ 0 → n ∈ nonunits)
    (hChar : ∀ χ : DirichletCharacter ℂ d,
      (∑' s : ℤ,
        ‖(∑ j ∈ Finset.range (d*H), χ ((s+(j : ℤ) : ℤ) : ZMod d)*(v (s+(j : ℤ)) : ℂ)) -
          (if χ = 1 then (∑ j ∈ Finset.range (d*H), (ρ (s+(j : ℤ)) : ℂ)) else 0)‖^2) ≤
        E₁+(if χ=1 then E₂ else 0)) :
    energy (weightedResidual d (castComplex v) (castComplex ρ)) d H ≤
      8*(E₁+E₂/(d.totient : ℝ))/(d : ℝ) +
        8*(d : ℝ)^2*(H : ℝ)*(∑' n : ℤ, |ρ (n+1)-ρ n|)^2/(d.totient : ℝ) +
        4*(H : ℝ)^2*(squares.card : ℝ)*M^2+2*(H : ℝ)^2*(nonunits.card : ℝ)*M^2 := by
  classical
  let P : ℝ := d.totient
  let E := E₁+E₂/P
  let U := 2*E/(d : ℝ) + 2*(d : ℝ)^2*(H : ℝ)*(∑' n : ℤ, |ρ (n+1)-ρ n|)^2/P
  have hP : 0 < P := by dsimp only [P]; exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  let F (χ : DirichletCharacter ℂ d) (s : ℤ) : ℝ :=
    ‖(∑ j ∈ Finset.range (d*H), χ ((s+(j : ℤ) : ℤ) : ZMod d)*(v (s+(j : ℤ)) : ℂ)) -
      (if χ = 1 then (∑ j ∈ Finset.range (d*H), (ρ (s+(j : ℤ)) : ℂ)) else 0)‖^2
  have hsum :
      (∑ χ : DirichletCharacter ℂ d, ∑' s : ℤ, F χ s) ≤ P*E := by
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ d, (E₁+(if χ=1 then E₂ else 0)) := by
        refine Finset.sum_le_sum fun χ _ => ?_
        have hh := hChar χ
        by_cases hc : χ = 1
        · simpa only [F,ite_eq_left hc] using hh
        · simpa only [F,ite_eq_right hc] using hh
      _ = P*E := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,character_card,
          nsmul_eq_mul,Finset.sum_ite_eq']
        simp only [Finset.mem_univ, if_true]
        dsimp only [E,P]
        field_simp [show (d.totient:ℝ) ≠ 0 from hP.ne']
        <;> ring
  have hU :
      (∑' s : ℤ, if IsUnit (s : ZMod d) then
        ‖∑ j ∈ Finset.range H, (castComplex v (s+(d : ℤ)*(j : ℤ)) -
          ((d : ℂ)/(d.totient : ℂ))*(castComplex ρ (s+(d : ℤ)*(j : ℤ))))‖^2 else 0) ≤ U := by
    have hh := StepWindowDiscreteAssembly.unitProgressionEnergy d H (castComplex v) ρ E
    refine hh ?_
    have he (s : ℤ) :
        ((∑ j ∈ Finset.range (d*H), ρ (s+(j : ℤ)) : ℝ) : ℂ) =
          ∑ j ∈ Finset.range (d*H), (ρ (s+(j : ℤ)) : ℂ) := Complex.ofReal_sum _ _
    have hF (χ : DirichletCharacter ℂ d) (s : ℤ) :
        ‖StepWindowDiscreteAssembly.row (d*H)
          (fun n => χ (n : ZMod d)*castComplex v n) s -
          (if χ = 1 then (Complex.ofReal (StepWindowDiscreteAssembly.row (β:=ℝ) (d*H) (⇑ρ) s)) else 0)‖^2 =
          F χ s := by
      by_cases hc : χ=1
      · simp only [F,StepWindowDiscreteAssembly.row,castComplex_apply,ite_eq_left hc,he]
      · simp only [F,StepWindowDiscreteAssembly.row,castComplex_apply,ite_eq_right hc]
    change (∑ χ : DirichletCharacter ℂ d, ∑' s : ℤ,
      ‖StepWindowDiscreteAssembly.row (d*H) (fun n => χ (n : ZMod d)*castComplex v n) s -
        (if χ=1 then (Complex.ofReal (StepWindowDiscreteAssembly.row (β:=ℝ) (d*H) (⇑ρ) s)) else 0)‖^2) ≤ _
    simp_rw [hF]
    exact hsum
  have hM' (n : ℤ) : ‖castComplex v n‖ ≤ M := by
    simpa only [castComplex_apply,Complex.norm_real,Real.norm_eq_abs] using hv n
  have hsq' (n : ℤ) (hn : ¬ Squarefree n.natAbs) (he : castComplex v n ≠ 0) : n ∈ squares :=
    hsq n hn (Complex.ofReal_ne_zero.mp he)
  have hnu' (n : ℤ) (hn : ¬ IsUnit (n : ZMod d)) (he : castComplex v n ≠ 0) : n ∈ nonunits :=
    hnu n hn (Complex.ofReal_ne_zero.mp he)
  have hb := masks d H (castComplex v) (castComplex ρ) squares nonunits M U (NeZero.pos d)
    hM hM' hsq' hnu' (by
      refine le_trans (le_of_eq (tsum_congr fun s => ?_)) hU
      by_cases hs : IsUnit (s : ZMod d)
      · simp only [ite_eq_left hs]
      · simp only [ite_eq_right hs])
  refine hb.trans_eq ?_
  dsimp only [U,E,P]
  ring

end StepWindowFinalShort
end
