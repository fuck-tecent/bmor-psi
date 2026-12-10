import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Lat

/-! H-C1, MinContrShift, kernels with the weight `h(a) conj(h(b))` of Proposition 6.1:
the transition kernel `Hrel` of ChowlaRelativeMomentContraction, its raw and major parts, and the
unlinked block kernel of KcTargetThm26BilinearV2/Minor/Contr/Base.lean (`unlinkKernel`). -/

namespace KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM Classical

def HK (hw : ℕ → ℂ) (ψ : ℝ → ℝ) (lev : ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) : ℂ :=
  hw a * star (hw b) * Hrel ψ lev Y u a b

def rawH (hw : ℕ → ℂ) (ψ : ℝ → ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) : ℂ :=
  hw a * star (hw b) * rawKernel ψ Y u a b

def majH (hw : ℕ → ℂ) (ψ : ℝ → ℝ) (lev : ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) : ℂ :=
  hw a * star (hw b) * majorKernel ψ lev Y u a b

theorem HK_split (hw : ℕ → ℂ) (ψ : ℝ → ℝ) (lev : ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) :
    HK hw ψ lev Y u a b = rawH hw ψ Y u a b - majH hw ψ lev Y u a b := by
  unfold HK rawH majH
  rw [kernel_split]
  ring

theorem rawH_symm (hw : ℕ → ℂ) {ψ : ℝ → ℝ} (hψ : ∀ u, ψ (-u) = ψ u) (Y : ℕ) :
    ∀ u a b, rawH hw ψ Y (-u) b a = star (rawH hw ψ Y u a b) := by
  intro u a b
  unfold rawH
  rw [raw_symmetry hψ, star_mul', star_mul', star_star]
  ring

theorem majH_symm (hw : ℕ → ℂ) {ψ : ℝ → ℝ} (hψ : ∀ u, ψ (-u) = ψ u) (Q : ℝ) (Y : ℕ) :
    ∀ u a b, majH hw ψ Q Y (-u) b a = star (majH hw ψ Q Y u a b) := by
  intro u a b
  unfold majH
  rw [major_symmetry hψ, star_mul', star_mul', star_star]
  ring

theorem norm_hw_mul {hw : ℕ → ℂ} (hh : ∀ a, ‖hw a‖ ≤ 1) (a b : ℕ) (z : ℂ) :
    ‖hw a * star (hw b) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, norm_mul, norm_star]
  have h1 := hh a
  have h2 := hh b
  have h3 := norm_nonneg z
  calc ‖hw a‖ * ‖hw b‖ * ‖z‖ ≤ 1 * 1 * ‖z‖ := by gcongr
    _ = ‖z‖ := by ring

/-- The unlinked block kernel with the weight `h`. -/
def ukH (lam : ℕ → ℝ) (H : ℕ) (Jp : Finset ℕ) (Y d : ℕ) (η ψ : ℝ → ℝ) (lev : ℝ)
    (hw : ℕ → ℂ) (u u' : Point × ℕ) : ℂ :=
  if Nat.Coprime u.2 u'.2 then
    ((η (u'.2 / (Y : ℝ)) * η (u.2 / (Y : ℝ)) *
      Real.sqrt (mwt lam H Jp u'.2 * mwt lam H Jp u.2)) : ℂ) *
      (hw u'.2 * star (hw u.2)) * Hrel ψ lev Y ((-det u.1 u'.1) / (d : ℤ)) u'.2 u.2
  else 0

end

end KcThm26.CM.KSC
