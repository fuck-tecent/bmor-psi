import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleGoodFibres
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleFrobeniusMatrix
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleTupleBudget
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvillePaddedDensity

namespace LiouvilleFinalInputs
open Polynomial Finset LiouvilleAffine LiouvilleTupleBudget LiouvillePaddedDensity LiouvilleFrobeniusMatrix
open Char2Chowla.Part27a1 Char2Chowla.Part27b2C Char2Chowla.Part29b Char2Chowla.Part29c1 Char2Chowla.Part29d
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (m : ℕ) : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
noncomputable local instance (m : ℕ) : Fintype (MonicDegK K m) := fintypeMonicDegK K m

noncomputable def modulus {L : ℕ} (d : Fin L → K[X]) : K[X] := commonRoot d * X

omit [CharP K 2] in
theorem modulus_data {L B : ℕ} {d : Fin L → K[X]} (hd : d ∈ divisorTuples K L B) :
    (modulus d).Monic ∧ (modulus d).natDegree ≤ L*B+1 ∧
    ∀ i, (d i).Monic ∧ (d i).natDegree ≤ B ∧ d i ∣ modulus d ∧ d i * X ∣ modulus d := by
  have hs (i : Fin L) := mem_shortSet.mp (Fintype.mem_piFinset.mp hd i)
  have hm := commonRoot_monic (fun i => (hs i).1)
  refine ⟨hm.mul monic_X, ?_, fun i => ?_⟩
  · rw [modulus, natDegree_mul hm.ne_zero X_ne_zero, natDegree_X]
    have H := commonRoot_degree_le (fun i => (hs i).2)
    rw [natDegree_pow] at H
    omega
  · have hd' : d i ∣ commonRoot d := dvd_prod_of_mem _ (mem_univ i)
    exact ⟨(hs i).1,(hs i).2,hd'.trans (dvd_mul_right _ _),mul_dvd_mul_right hd' X⟩

theorem padded_shift {L N : ℕ} (h : Fin L → K[X]) (hL : 1 ≤ L) (hN : L ≤ N) :
    shiftMaxDegK h ≤ shiftMaxDegK (pad h hL hN) := by
  unfold shiftMaxDegK
  apply Finset.sup_le
  intro i _
  let j : Fin N := ⟨i.val,lt_of_lt_of_le i.isLt hN⟩
  have H := le_sup (s := (univ:Finset (Fin N))) (f := fun b => max (split0K (pad h hL hN b)).natDegree (split1K (pad h hL hN b)).natDegree) (mem_univ j)
  simpa only [shiftMaxDegK,pad,j,Nat.mod_eq_of_lt i.isLt] using H

/-- The only remaining local input is a bound on each genuine pair of columns,
normalized in the original row coordinate, for an enlarged admissible split. -/
structure GramBounds {L : ℕ} (h : Fin L → K[X]) (hL : 1 ≤ L) : Prop where
  even : ∀ {N m : ℕ} (hN : L ≤ N) (p : Exp2LargeMParams K (pad h hL hN) m)
    (d : Fin L → K[X]) (_hd : d ∈ divisorTuples K L (cutoff (qK K) (2*m)))
    (F G : MonicDegK K m),
    ¬ isBadColEvenK h m p.j₂ p.j₂ p.hstar p.D₀2 F.1 → ¬ isBadColEvenK h m p.j₂ p.j₂ p.hstar p.D₀2 G.1 →
    ¬ HasBadCrossGcdK (fun i => split0K (h i)) p.j₂ F.1 G.1 → (modulus d).natDegree ≤ min p.j₁ p.j₂ →
    ∀ S S₀ : TDualAdmissibleSplitK h 1 F.1 G.1 (m-1) p.j₂,
    S.R = (modulus d)^2*S₀.R → S.Bs=S₀.Bs → S.Qstar=S₀.Qstar → (modulus d)^2 ∣ S.R →
      (∑ x : degreeLT K m, (masked h d (F.1^2+X*x.1^2):ℝ)*(masked h d (G.1^2+X*x.1^2):ℝ)) ≤
        (qK K:ℝ)^m * tdualSplitVdCRhsK S
  odd : ∀ {N m : ℕ} (hN : L ≤ N) (p : Exp2LargeMParams K (pad h hL hN) m)
    (d : Fin L → K[X]) (_hd : d ∈ divisorTuples K L (cutoff (qK K) (2*m+1)))
    (c : Kˣ) (F G : degreeLT K (m+1)), F.1.leadingCoeff=(c:K) → G.1.leadingCoeff=(c:K) →
    ¬ isBadColOddK h m p.κ₀ p.j₂ p.j₂ p.hstar p.D₀2 F.1 → ¬ isBadColOddK h m p.κ₀ p.j₂ p.j₂ p.hstar p.D₀2 G.1 →
    ¬ HasBadCrossGcdK (fun i => split0K (h i)) p.j₂ F.1 G.1 → (modulus d).natDegree ≤ min p.j₁ p.j₂ →
    ∀ S S₀ : TDualAdmissibleSplitK h (c:K) F.1 G.1 (m-2*p.κ₀) p.j₂,
    S.R = (modulus d)^2*S₀.R → S.Bs=S₀.Bs → S.Qstar=S₀.Qstar → (modulus d)^2 ∣ S.R →
      (∑ x : MonicDegK K m, (masked h d (F.1^2+X*x.1^2):ℝ)*(masked h d (G.1^2+X*x.1^2):ℝ)) ≤
        (qK K:ℝ)^m * tdualSplitVdCRhsK S

end LiouvilleFinalInputs
