import Mathlib
import Conjectures.TriangleLogSaving.B01e.PrimeGap186Data.ConvolutionCore

section
open Finset Polynomial

namespace Physical186
noncomputable section

def truncate (n : ℕ) (P : ℝ[X]) : Fin n → ℝ := fun k => P.coeff k.val

theorem truncate_mul (n : ℕ) (P Q : ℝ[X]) :
    truncate n (P * Q) = ConvolutionError.conv (truncate n P) (truncate n Q) := by
  funext k
  have h : ConvolutionError.conv (truncate n P) (truncate n Q) k =
      ∑ u : Fin n × Fin n, if u.1.val + u.2.val = k.val then
        P.coeff u.1.val * Q.coeff u.2.val else 0 := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [h,← sum_filter,truncate,coeff_mul]
  symm
  refine sum_bij (fun u _ => (u.1.val,u.2.val)) ?_ ?_ ?_ ?_
  · exact fun u hu => mem_antidiagonal.mpr (mem_filter.mp hu).2
  · intro u _ v _ hu
    exact Prod.ext (Fin.ext (congrArg Prod.fst hu)) (Fin.ext (congrArg Prod.snd hu))
  · rintro ⟨i,j⟩ hij
    have he : i+j = k.val := mem_antidiagonal.mp hij
    refine ⟨(⟨i,by omega⟩, ⟨j,by omega⟩),mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  · intros
    rfl

theorem truncate_poly (n : ℕ) (f : Fin n → ℝ) :
    truncate n (∑ i, C (f i) * X ^ i.val) = f := by
  funext k
  simp only [truncate,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj,Fintype.sum_ite_eq]

theorem truncate_add (n : ℕ) (P Q : ℝ[X]) :
    truncate n (P + Q) = truncate n P + truncate n Q := by
  ext i
  exact coeff_add _ _ _

theorem truncate_C_mul (n : ℕ) (a : ℝ) (P : ℝ[X]) :
    truncate n (C a * P) = fun i => a * truncate n P i := by
  ext i
  exact coeff_C_mul _

end
end Physical186
end
