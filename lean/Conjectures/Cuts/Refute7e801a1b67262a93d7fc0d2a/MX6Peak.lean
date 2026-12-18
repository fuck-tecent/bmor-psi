import Conjectures.Cuts.Refute7e801a1b67262a93d7fc0d2a.MX6Mixed
import Conjectures.Cuts.Refute7e801a1b67262a93d7fc0d2a.MX6Distortion
import Conjectures.Cuts.Refute7e801a1b67262a93d7fc0d2a.MX6Triangle
import Conjectures.Cuts.Refute7e801a1b67262a93d7fc0d2a.MX6Final

open Polynomial

namespace AR.MX6

theorem mapped_F_eval (a : ℕ → ℝ) (N : ℕ) (z : ℂ) :
    ((MX6Triangle.F a N).map Complex.ofRealHom).eval z = TMX6.F a N z := by
  change (MX6Triangle.FC a N).eval z = TMX6.F a N z
  rw [MX6Triangle.FC_eq]
  change (Polynomial.evalRingHom z) _ = _
  rw [map_sum]
  simp [TMX6.F]

theorem peak_distortion : TMX6.PeakDistortion := by
  intro N a d k f w ha hd hw hf0 hfk _hpoly hm
  let p := (MX6Triangle.F a N).map Complex.ofRealHom
  let q := C w * (MX6Triangle.F d N).map Complex.ofRealHom
  let A := (MX6Triangle.T a N).map Complex.ofRealHom
  let B := C (w^2) * (MX6Triangle.T d N).map Complex.ofRealHom
  have hA : (1-X)*A=p^2 := by
    have h := congrArg (Polynomial.map Complex.ofRealHom) (MX6Triangle.mul_T a N ha)
    simpa [A, p] using h
  have hdT : (1-X)*(MX6Triangle.T d N).map Complex.ofRealHom =
      ((MX6Triangle.F d N).map Complex.ofRealHom)^2 := by
    have h := congrArg (Polynomial.map Complex.ofRealHom) (MX6Triangle.mul_T d N hd)
    simpa using h
  have hB : (1-X)*B=q^2 := by
    dsimp [B, q]
    calc
      _ = C (w^2)*((1-X)*(MX6Triangle.T d N).map Complex.ofRealHom) := by ring
      _ = C (w^2)*((MX6Triangle.F d N).map Complex.ofRealHom)^2 := by rw [hdT]
      _ = _ := by rw [map_pow]; ring
  have hstart : ∀ z, f 0 z = p.eval z := by
    intro z
    rw [hf0]
    exact (mapped_F_eval a N z).symm
  have hend : ∀ z, f k z = q.eval z := by
    intro z
    simpa [q, mapped_F_eval] using hfk z
  have hm' : ∀ j < k, rootMove (f j) (f (j+1)) ∨ rootMove (f (j+1)) (f j) := by
    simpa only [rootMove, TMX6.move, starRingEnd_apply] using hm
  obtain ⟨l,r,Q,hlen,hl,hr,hleft,hright⟩ :=
    chain_triangular_common k f p q A B hstart hend hm' hA hB
  have hM : 0 ≤ MX6Triangle.P d N := MX6Triangle.P_nonneg d N
  have hcoeffB : ∀ n, ‖B.coeff n‖ ≤ MX6Triangle.P d N := by
    intro n
    change ‖(C (w^2)*MX6Triangle.TC d N).coeff n‖ ≤ MX6Triangle.P d N
    rw [phase_coeff_norm _ w hw]
    exact MX6Triangle.coeff_bound_TC d N hd n
  have hcoeffA := common_polynomial_distortion l r hl hr B A Q k hlen
    hleft hright (MX6Triangle.P d N) hM hcoeffB
  apply Finset.sup'_le
  intro t _ht
  have hh := hcoeffA t
  change ‖(MX6Triangle.TC a N).coeff t‖ ≤ _ at hh
  rw [MX6Triangle.coeff_TC a N t ha, Complex.norm_real, Real.norm_eq_abs] at hh
  exact hh

theorem refutation : ¬ TMX6.FrozenClaim :=
  TMX6.refute_of_peak_distortion peak_distortion


end AR.MX6
