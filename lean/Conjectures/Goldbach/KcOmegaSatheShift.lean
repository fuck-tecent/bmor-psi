import Mathlib
import Conjectures.Goldbach.KcOmegaSatheShift.Spec
import Conjectures.Goldbach.KcOmegaSatheShift.Euler
import Conjectures.Goldbach.KcOmegaSatheShift.Convert
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110W
import Conjectures.Goldbach.KcOmegaSatheShift.Prop1110A
import Conjectures.Goldbach.KcOmegaSatheShift.TailU
import Conjectures.Goldbach.KcOmegaSatheShift.Prop118

theorem Conjectures.Goldbach.KcOmegaSatheShift : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sb : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let varpi : ℤ → ℕ := fun b => if Even b then 0 else 1
    let Pb : ℤ → ℕ := fun b => sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}
    let Phi : ℤ → ℝ → ℕ → ℝ := fun b ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ ((p:ℤ) ∣ b) then 1 + ((p:ℝ)-1)*ξ/(((p:ℝ)-2)*((p:ℝ)-ξ)) else if p = 2 then (if Even b then 1 else 1/(2-ξ)) else 1
    let Phib : ℤ → ℝ → ℕ → ℝ := fun b ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ ((p:ℤ) ∣ b) then 1 + ((p:ℝ)-1)*ξ/(((p:ℝ)-2)*(p:ℝ)) else if p = 2 then (if Even b then 1 else 1/2) else 1
    let pib : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j)).card
    let pibb : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ Squarefree (Int.natAbs ((p:ℤ)-b)) ∧ (Int.natAbs ((p:ℤ)-b)).primeFactors.card = j)).card
    ∀ b : ℤ, b ≠ 0 →
      (∀ R : ℝ, 0 < R → R < (Pb b : ℝ) → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x:ℝ)) →
        let L2 : ℝ := Real.log (Real.log (x:ℝ))
        let r' : ℕ := j - 1 - varpi b
        let ξ : ℝ := (r' : ℝ) / L2
        let M : ℝ := (x:ℝ) * L2^(r') / (((Nat.factorial r' : ℝ)) * (Real.log (x:ℝ))^2)
        ∃ G : ℝ, Filter.Tendsto (fun y : ℕ => ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (ξ * Real.log (1 - 1/(p:ℝ))) * Phi b ξ p) Filter.atTop (nhds G) ∧
          |(pib b j x : ℝ) - Sb b / Real.Gamma (1 + ξ) * G * M| ≤ (K * Real.exp (-c * (r' : ℝ)) + ε) * M) ∧
      (∀ R : ℝ, 0 < R → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x:ℝ)) →
        let L2 : ℝ := Real.log (Real.log (x:ℝ))
        let r' : ℕ := j - 1 - varpi b
        let ξ : ℝ := (r' : ℝ) / L2
        let M : ℝ := (x:ℝ) * L2^(r') / (((Nat.factorial r' : ℝ)) * (Real.log (x:ℝ))^2)
        ∃ G : ℝ, Filter.Tendsto (fun y : ℕ => ∏ p ∈ (Finset.range y).filter Nat.Prime, Real.exp (ξ * Real.log (1 - 1/(p:ℝ))) * Phib b ξ p) Filter.atTop (nhds G) ∧
          |(pibb b j x : ℝ) - Sb b / Real.Gamma (1 + ξ) * G * M| ≤ (K * Real.exp (-c * (r' : ℝ)) + ε) * M)) := by
  exact KcSatheShift.frozen_of_parts
    KcSatheShift.blkEuler_proof
    KcSatheShift.blk1110W_proof
    (KcSatheShift.blk1110A_of KcSatheShift.prop118_shift_proof)
    KcSatheShift.blk1110U_proof
