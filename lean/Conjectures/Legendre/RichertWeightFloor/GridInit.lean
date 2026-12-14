import Conjectures.Legendre.RichertWeightFloor.GridIndex
import Conjectures.Legendre.RichertWeightFloor.GridSlope
import Conjectures.Legendre.RichertWeightFloor.ProfileInit

namespace LegendreFloor.Grid

open Sieve

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → ℝ}

theorem grid_first {d : ℕ} (_hd : d < N) (h : AtCell K (col d) (row d) P) :
    (first d < top K → E P (2/(K:ℝ)) 1 (first d)) ∧
      E P (2/(K:ℝ)) (-1) (first d) := by
  let z : ℝ := 2/(K:ℝ)
  change (_ → E P z 1 (first d)) ∧ E P z (-1) (first d)
  have hz : 0 < z := by norm_num [z,K]
  have hz' : z < 1 := by norm_num [z,K]
  have hExpo (u v : ℝ) (hu : u < 1/2) (hv : v < 1/6) : StrictExpo u v :=
    ⟨hu, by linarith, Or.inl hv⟩
  by_cases h12 : readyCell K (col d) (row d) 12 = true
  · have hval : first d = S*K/20000000000+1 := by simp [first,startVal,init,h12]
    have hr : Ready P (12*z) := by
      convert h.ready (by decide : 0 < K) h12 hExpo using 1
      norm_num [z,K]
    have both (σ : ℝ) (hs : σ = 1 ∨ σ = -1) : E P z σ (first d) := by
      apply (error_init_twelve hr hz hz' hs).mono
      norm_num [hval,z,K,S]
    exact ⟨fun _ => both 1 (.inl rfl), both (-1) (.inr rfl)⟩
  · by_cases h5 : readyCell K (col d) (row d) 5 = true
    · have hval : first d = 9*S*K/10000+1 := by simp [first,startVal,init,h12,h5]
      have hr : Ready P (5*z) := by
        convert h.ready (by decide : 0 < K) h5 hExpo using 1
        norm_num [z,K]
      have both (σ : ℝ) (hs : σ = 1 ∨ σ = -1) : E P z σ (first d) := by
        apply (error_init_five hr hz hz' hs).mono
        norm_num [hval,z,K,S]
      exact ⟨fun _ => both 1 (.inl rfl), both (-1) (.inr rfl)⟩
    · have hval : first d = top K := by simp [first,startVal,init,h12,h5]
      refine ⟨fun hd => (not_lt_of_ge hval.ge hd).elim, ?_⟩
      apply (error_trivial P z).mono
      norm_num [hval,top,z,K,S]

end
end LegendreFloor.Grid
