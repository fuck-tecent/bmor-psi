import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.PrimitiveAbs
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.Dyadic
noncomputable section
open Finset Classical
namespace KcShift95.Reduction
open KcShiftTII KcShiftTII.C2Red
lemma primitive_dom (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ζ : ℝ)
    (W : KcSec10.W.TW) (a b c d Y : ℕ) (α β : ℕ → ℂ) :
    SabsPrimW x N k lam η ψ A₀ ζ W a b c d Y α β ≤
    SabsPrim x N k lam η ψ A₀ ζ (fun _ => 1) a b c d Y α β := by
  unfold SabsPrimW SabsPrim
  apply sum_le_sum; intro a' ha
  apply sum_le_sum; intro b' hb
  apply sum_le_sum; intro m hm
  apply sum_le_sum; intro r hr
  apply sum_le_sum; intro n hn
  apply sum_le_sum; intro s hs
  split_ifs
  · simp only [star_one,mul_one]
    have he : ((η ((a' : ℝ)/Y)*η ((b' : ℝ)/Y) : ℝ) : ℂ)*
        (W.w a' b' (m*n) (r*s) : ℂ)*α m*star (α r)*β n*star (β s)*
        Hmin x N ψ A₀ Y ((b' : ℤ)*m*n-(a' : ℤ)*r*s) a' b' =
        (W.w a' b' (m*n) (r*s) : ℂ)*
        (((η ((a' : ℝ)/Y)*η ((b' : ℝ)/Y) : ℝ) : ℂ)*α m*star (α r)*β n*star (β s)*
        Hmin x N ψ A₀ Y ((b' : ℤ)*m*n-(a' : ℤ)*r*s) a' b') := by ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (W.nonneg _ _ _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (W.le_one _ _ _ _)
  · exact le_rfl
end KcShift95.Reduction
