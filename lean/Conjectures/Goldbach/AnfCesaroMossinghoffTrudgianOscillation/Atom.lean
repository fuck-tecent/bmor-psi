import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.AtomDefs
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.AtomBase
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ExpPhase

/-!
# Approximation to one critical-line power

The phase and reciprocal square root use the same precision. The input
approximations are kept separate so that a single computation of π/2 or
log n can be shared among many ordinates.
-/

namespace CesOsc.Fixed

theorem atom_bound_small {k h u l y n : ℕ} (hk : 24 ≤ k) (hn : 1 ≤ n) (hn' : n ≤ 4096)
    (hu : (u : ℝ) / S k ≤ 1601)
    (hh : |Real.pi / 2 - (h : ℝ) / S k| ≤ 10000 / S k)
    (hl : |v k 0 l - Real.log (n : ℝ)| ≤ 10000 / S k) (hy : sqrtCheck k n y = true) :
    ‖(n : ℂ) ^ (-rho ((u : ℝ) / S k)) - cv k (S k) (atom k h u l y)‖ ≤
      (2 : ℝ)^137 / S k := by
  have hp := phNeg_bound k h _ (Atom.angle_le hk hn hn' hu hl) (Atom.angle_bound hu hl) hh
  rw [norm_sub_rev] at hp
  rw [Atom.cpow_eq hn, atom]
  exact (smul_bound le_rfl (Atom.norm_phase _ _) (sqrt_recip_le_one hn)
    hp (sqrtCheck_bound hn hy)).trans (Atom.error_budget k)

theorem atom_bound {k h u l y n : ℕ} (hk : 512 ≤ k) (hn : 1 ≤ n) (hn' : n ≤ 4096)
    (hu : (u : ℝ) / S k ≤ 1601)
    (hh : |Real.pi / 2 - (h : ℝ) / S k| ≤ 10000 / S k)
    (hl : |v k 0 l - Real.log (n : ℝ)| ≤ 10000 / S k) (hy : sqrtCheck k n y = true) :
    ‖(n : ℂ) ^ (-rho ((u : ℝ) / S k)) - cv k (S k) (atom k h u l y)‖ ≤
      (2 : ℝ)^256 / S k := by
  refine (atom_bound_small (le_trans (by decide) hk) hn hn' hu hh hl hy).trans ?_
  exact div_le_div_of_nonneg_right (by norm_num) (cast_S_pos k).le

end CesOsc.Fixed
