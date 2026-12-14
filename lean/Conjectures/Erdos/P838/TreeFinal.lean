import Conjectures.Erdos.P838.TreeEnd
import Conjectures.Erdos.P838.BandRoot
import Conjectures.Erdos.P838.SelectSmall
import Conjectures.Erdos.P838.Transfer

noncomputable section
open Filter
namespace Erdos838.Tree

theorem sampling : FiniteSampling := by
  apply finite_of_all
  intro C
  obtain ⟨X,a,ha,h,hh⟩ := C.ready.walk C.T (by simp [Setup.blank])
  have ht : a.t = C.T := by simpa [Setup.blank] using ha
  have he := (h.terminal ht).trans hh
  have hl : (C.T : ℝ)*C.loss ≤ C.unit / 8 := C.sm.loss
  exact C.extract (by linarith only [C.start_bound,he,hl,C.unit_pos])

theorem restrict (hDense : ∀ H : ℕ, 2 ≤ H → ∀ κ > 0, ∀ᶠ L : ℝ in atTop,
    ∃ m : ℕ, 2 ≤ m ∧ (m : ℝ) ≤ L ^ (1/16 : ℝ) ∧
      DenseScales H m ((Real.log L)^(-4 : ℤ)) κ) : Restriction :=
  restriction_of_sampling (sampling_of_finite hDense sampling)

end Erdos838.Tree
