import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Major.Perron
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Major.Abs
noncomputable section
open Complex Finset
namespace KcShift95.Major
open KcSec10.Cells KcShiftTII
set_option maxHeartbeats 2000000 in
lemma coeffs_tw_shift (x : ℝ) (N : ℤ) (C ζ ζβ : ℝ) (a b c d : ℕ) (α β : ℕ → ℂ)
    (h : Coeffs x N C ζ ζβ a b c d α β) (t t' : ℝ) :
    Coeffs x N C ζ ζβ a b c d (tw α t) (tw β t') := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨fun m => (norm_tw_le α t m).trans (h1 m),fun n => (norm_tw_le β t' n).trans (h2 n),
    fun m hm => ?_,fun n hn => ?_⟩
  · simp only [tw,h3 m hm,zero_mul]
  · simp only [tw,h4 n hn,zero_mul]
set_option maxHeartbeats 2000000 in
lemma set_weight_le (U : Finset ℕ) (h : ℕ → ℂ) (hh : ∀ a, ‖h a‖ ≤ 1) :
    ∀ a, ‖h a*(KcSec10.W.setInd U a : ℂ)‖ ≤ 1 := by
  intro a
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hs := KcSec10.W.zero_one_mem_Icc (KcSec10.W.setInd_mem U a)
  rw [abs_of_nonneg hs.1]
  exact mul_le_one₀ (hh a) hs.1 hs.2
set_option maxHeartbeats 2000000 in
/-- The real fixed-shift cell-major sum is controlled by the diagonal major theorem,
not by an additional unproved mixed-coefficient premise. -/
lemma cell_major_of_diag (x : ℝ) (hx : 1 ≤ x) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ)
    (η ψ : ℝ → ℝ) (A₀ A₁ C ζ ζβ : ℝ) (M a b c d Y : ℕ)
    (α β : ℕ → ℂ) (U : Finset ℕ) (T : ℕ → ℝ × ℝ) (H R Ba : ℝ) (hH : 0 < H)
    (hprod : ∀ m ∈ Ioc a b, ∀ n ∈ Ioc c d, (m*n : ℕ) ≤ 4*x)
    (hT : ∀ a, 0 ≤ (T a).1 ∧ (T a).1 ≤ (T a).2 ∧ (T a).2 ≤ x)
    (habs : (∑ z ∈ sIdx x N k lam (Ioc a b) (Ioc c d) Y, ‖Gt x N η ψ A₀ α β Y U z‖) ≤ Ba)
    (hCo : Coeffs x N C ζ ζβ a b c d α β)
    (hTw : ∀ t : ℝ, |t| ≤ H → CondMStar x N A₀ A₁ M (tw α t))
    (hd : ∀ (h α β : ℕ → ℂ), (∀ n, ‖h n‖ ≤ 1) →
      Coeffs x N C ζ ζβ a b c d α β → CondMStar x N A₀ A₁ M α →
      ‖QmajY x N k lam η ψ A₀ h (Ioc a b) (Ioc c d) α β Y‖ ≤ R) :
    let P := 1+Real.log (max 1 (H*Real.log (2*x+1)))
    ‖KcShift95.Reduction.QmajYw x N k lam η ψ A₀ (KcSec10.W.cellTW U T)
      (Ioc a b) (Ioc c d) α β Y‖ ≤ P*(P*(64*R)+Ba*(8*x/H))+Ba*(8*x/H) := by
  apply cells_perron x hx N k lam η ψ A₀ (Ioc a b) (Ioc c d) α β Y U T H (64*R) Ba hH
    (fun m hm => by have := (mem_Ioc.mp hm).1; omega)
    (fun n hn => by have := (mem_Ioc.mp hn).1; omega) hprod hT habs
  intro t t' ht ht' h h' hh hh'
  exact cross_of_diag x N k lam η ψ A₀ A₁ C ζ ζβ R M a b c d Y hd _ _ _ _ _ _
    (set_weight_le U h hh) (fun z => by simpa only [norm_star] using set_weight_le U h' hh' z)
    (coeffs_tw_shift x N C ζ ζβ a b c d α β hCo t t)
    (coeffs_tw_shift x N C ζ ζβ a b c d α β hCo (-t') (-t'))
    (hTw t ht) (hTw (-t') (by simpa using ht'))
end KcShift95.Major
