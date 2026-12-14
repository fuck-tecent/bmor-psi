import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Pack
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace RadicalSieve.Mesh
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

/- A finite summation by parts bound. The induction removes one point
of largest norm and works also when several norms coincide. -/
variable {ι : Type*} {d : ι → ℝ} {S : Finset ι} {A X Y : ℝ}

theorem harmonic_step (hA : 0≤A) (hX : 0<X) (hxy : X≤Y)
    (hs : ∀ i ∈ S, X ≤ d i ∧ d i ≤ Y)
    (hb : ∀ T ⊆ S, ∀ u, X ≤ u → (∀ i ∈ T, d i ≤ u) → (T.card:ℝ) ≤ A*u) :
    ∑ i ∈ S, (1/d i - 1/Y) ≤ A*(Real.log Y-Real.log X) := by
  induction S using Finset.strongInductionOn generalizing Y with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty]
      exact mul_nonneg hA (sub_nonneg.mpr (Real.log_le_log hX hxy))
    obtain ⟨i,hi,hmax⟩ := exists_max_image S d h
    obtain ⟨hl,hu⟩ := hs i hi
    have hp := hX.trans_le hl
    have hy := hX.trans_le hxy
    have h' := ih (S.erase i) (erase_ssubset hi) hl (fun j hj =>
      ⟨(hs j (mem_of_mem_erase hj)).1,hmax j (mem_of_mem_erase hj)⟩)
      (fun T hT => hb T (hT.trans (erase_subset ..)))
    have hh : ∑ j ∈ S, (1/d j - 1/d i) ≤ A*(Real.log (d i)-Real.log X) := by
      rw [← add_sum_erase S _ hi,sub_self,zero_add]
      exact h'
    have hu' : (S.card:ℝ)*(1/d i - 1/Y) ≤ A*(Real.log Y - Real.log (d i)) := by
      refine (mul_le_mul_of_nonneg_right (hb S Subset.rfl _ hl hmax)
        (sub_nonneg.mpr (one_div_le_one_div_of_le hp hu))).trans ?_
      have e := Real.log_le_sub_one_of_pos (div_pos hp hy)
      rw [Real.log_div hp.ne' hy.ne'] at e
      rw [mul_assoc,mul_sub,mul_one_div_cancel hp.ne',mul_one_div]
      exact mul_le_mul_of_nonneg_left (by linarith) hA
    have he : ∑ j ∈ S, (1/d j - 1/Y) = (∑ j ∈ S, (1/d j - 1/d i)) +
        (S.card:ℝ)*(1/d i - 1/Y) := by
      simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
      ring
    linarith only [hh,hu',he]

theorem harmonic (hA : 0≤A) (hX : 0<X) (hxy : X≤Y)
    (hs : ∀ i ∈ S, X ≤ d i ∧ d i ≤ Y)
    (hb : ∀ T ⊆ S, ∀ u, X ≤ u → (∀ i ∈ T, d i ≤ u) → (T.card:ℝ) ≤ A*u) :
    ∑ i ∈ S, 1/d i ≤ A*(1+Real.log Y-Real.log X) := by
  have h := harmonic_step hA hX hxy hs hb
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one_div] at h
  have he := (div_le_iff₀ (hX.trans_le hxy)).mpr (hb S Subset.rfl Y hxy (fun i hi => (hs i hi).2))
  linarith

end
end RadicalSieve.Mesh
