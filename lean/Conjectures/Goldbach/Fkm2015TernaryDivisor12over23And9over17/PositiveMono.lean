import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositiveComm
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SplitDefs

/-! Monomial formulae and polynomial parameter dependence in the six steps
of positive-coordinate division. -/

noncomputable section
namespace Dwork.FKM
open DworkSpace

variable {p : ℕ} [Fact p.Prime]

abbrev oneAt (j : Fin 6) : Idx := Pi.single j 1

lemma var_mk (i : Fin 6) (v : Idx) : var i * (mk v : W p) = mk (v + oneAt i) := by
  simp only [var, mk, monomial_mul_monomial, mul_one, oneAt, add_comm v]

lemma X_mk (i : Fin 6) (v : Idx) :
    X i (mk v : W p) = (v i : ℂ_[p]) • mk v + dworkGamma p • mk (v + oneAt i) := by
  rw [X_apply, var_mk]
  exact congrArg (· + dworkGamma p • mk (v + oneAt i)) (eulerOp_monomial i v 1)

lemma R1_mk (a : ℂ_[p]) (v : Idx) :
    R1 a (mk v) = mk (v + oneAt 3 + oneAt 0) - a • mk v := by
  rw [R1, mulLeftCLM_apply, L1, M1, sub_mul, mul_assoc, var_mk, var_mk, Algebra.smul_def]

lemma R2_mk_big (b : ℂ_[p]) (v : Idx) :
    R2 true b (mk v) = mk (v + oneAt 4 + oneAt 1) - b • mk v := by
  simp only [R2, L2, M2, mulLeftCLM_apply, ite_true, sub_mul, mul_assoc, var_mk,
    Algebra.smul_def]

lemma R2_mk_small (b : ℂ_[p]) (v : Idx) :
    R2 false b (mk v) = mk (v + oneAt 4) - b • mk v := by
  simp [R2, L2, M2, sub_mul, var_mk, Algebra.smul_def]

lemma R3_mk_big (l : ℂ_[p]) (v : Idx) :
    R3 true l (mk v) = mk (v + oneAt 5 + oneAt 2) - l • mk (v + oneAt 4 + oneAt 3) := by
  simp only [R3, L3, M3, mulLeftCLM_apply, ite_true, sub_mul, smul_mul_assoc, mul_assoc, var_mk]

lemma R3_mk_small (l : ℂ_[p]) (v : Idx) :
    R3 false l (mk v) = mk (v + oneAt 5 + oneAt 2 + oneAt 1) - l • mk (v + oneAt 3) := by
  simp [R3, L3, M3, sub_mul, mul_assoc, var_mk]

def cx (e : Bool) (v : Idx) : ℂ_[p] :=
  (dworkGamma p)⁻¹ * ((v 3 : ℂ_[p]) + v 5 + (if e then 1 else 0) - v 0)

def cy (large e : Bool) (v : Idx) : ℂ_[p] :=
  (dworkGamma p)⁻¹ * ((if large then (v 4 : ℂ_[p]) else 0) + v 5 +
    (if large && e then 1 else 0) - v 1)

def cz (v : Idx) : ℂ_[p] := (dworkGamma p)⁻¹ * ((v 5 : ℂ_[p]) - v 2)

lemma ex_mk (e : Bool) (v : Idx) :
    ex e (mk v : W p) = mk (v + oneAt 0) - mk (v + oneAt 3) - mk (v + oneAt 5)
      - (cx e v : ℂ_[p]) • mk v := by
  cases e <;>
    simp [ex, dxe, dx, X_mk, cx, smul_sub, smul_add, smul_smul, gamma_ne] <;> module

lemma ey_mk_big (e : Bool) (v : Idx) :
    ey true e (mk v : W p) = mk (v + oneAt 1) - mk (v + oneAt 4) - mk (v + oneAt 5)
      - (cy true e v : ℂ_[p]) • mk v := by
  cases e <;>
    simp [ey, dye, dy, X_mk, cy, smul_sub, smul_add, smul_smul, gamma_ne] <;> module

lemma ey_mk_small (e : Bool) (v : Idx) :
    ey false e (mk v : W p) = mk (v + oneAt 1) - mk (v + oneAt 5)
      - (cy false e v : ℂ_[p]) • mk v := by
  simp [ey, dye, dy, X_mk, cy, smul_sub, smul_add, smul_smul, gamma_ne]
  module

lemma ez_mk (v : Idx) :
    ez (mk v : W p) = mk (v + oneAt 2) - mk (v + oneAt 5) - (cz v : ℂ_[p]) • mk v := by
  simp [ez, dz, X_mk, cz, smul_sub, smul_add, smul_smul, gamma_ne]
  module

section Polynomial
variable {τ : Type} {T : τ → ℂ_[p]} {large : Bool}

private lemma poly_const (T : τ → ℂ_[p]) (c : ℂ_[p]) (v : Idx) :
    PolyFam T (fun _ => c • mk v) := by
  simpa only [Polynomial.eval_C] using PolyFam.smul (Polynomial.C c) (PolyFam.mk (T := T) v)

lemma poly_ex (T : τ → ℂ_[p]) (e : Bool) : PolyOp T (fun _ => ex e) := by
  intro v
  simp only [ex_mk]
  exact .sub (.sub (.sub (.mk _) (.mk _)) (.mk _)) (poly_const _ _ _)

lemma poly_ey (T : τ → ℂ_[p]) (large e : Bool) : PolyOp T (fun _ => ey large e) := by
  intro v
  cases large
  · simp only [ey_mk_small]
    exact .sub (.sub (.mk _) (.mk _)) (poly_const _ _ _)
  · simp only [ey_mk_big]
    exact .sub (.sub (.sub (.mk _) (.mk _)) (.mk _)) (poly_const _ _ _)

lemma poly_ez (T : τ → ℂ_[p]) : PolyOp T (fun _ => ez) := by
  intro v
  simp only [ez_mk]
  exact .sub (.sub (.mk _) (.mk _)) (poly_const _ _ _)

lemma poly_R1 (A : Params large T) : PolyOp T (fun t => R1 (A.a t)) := by
  obtain ⟨F,h⟩ := A.ap
  intro v
  simp only [R1_mk, h]
  exact .sub (.mk _) (.smul F (.mk _))

lemma poly_R2 (A : Params large T) : PolyOp T (fun t => R2 large (A.b t)) := by
  obtain ⟨F,h⟩ := A.bp
  intro v
  cases large <;> simp only [R2_mk_big, R2_mk_small, h] <;> exact .sub (.mk _) (.smul F (.mk _))

lemma poly_R3 (A : Params large T) : PolyOp T (fun t => R3 large (A.l t)) := by
  obtain ⟨F,h⟩ := A.lp
  intro v
  cases large <;> simp only [R3_mk_big, R3_mk_small, h] <;> exact .sub (.mk _) (.smul F (.mk _))

end Polynomial

section Compression
variable {e large : Bool} {P : EndW p}

lemma proj_x (hx : ∀ f, P (dxe e f) = 0) (v : Idx) :
    P (mk (v + oneAt 0)) = P (mk (v + oneAt 3)) + P (mk (v + oneAt 5)) +
      (cx e v : ℂ_[p]) • P (mk v) := by
  have h : P (ex e (mk v)) = 0 := by rw [ex, smul_apply, map_smul, hx, smul_zero]
  rw [ex_mk, map_sub, map_sub, map_sub, map_smul] at h
  exact sub_eq_zero.mp (by rw [← h]; abel)

lemma proj_y_big (hy : ∀ f, P (dye true e f) = 0) (v : Idx) :
    P (mk (v + oneAt 1)) = P (mk (v + oneAt 4)) + P (mk (v + oneAt 5)) +
      (cy true e v : ℂ_[p]) • P (mk v) := by
  have h : P (ey true e (mk v)) = 0 := by
    rw [ey, smul_apply, map_smul, hy, smul_zero]
  rw [ey_mk_big, map_sub, map_sub, map_sub, map_smul] at h
  exact sub_eq_zero.mp (by rw [← h]; abel)

lemma proj_y_small (hy : ∀ f, P (dye false e f) = 0) (v : Idx) :
    P (mk (v + oneAt 1)) =
      P (mk (v + oneAt 5)) + (cy false e v : ℂ_[p]) • P (mk v) := by
  have h : P (ey false e (mk v)) = 0 := by
    rw [ey, smul_apply, map_smul, hy, smul_zero]
  rw [ey_mk_small, map_sub, map_sub, map_smul] at h
  exact sub_eq_zero.mp (by rw [← h]; abel)

lemma proj_z (hz : ∀ f, P (dz f) = 0) (v : Idx) :
    P (mk (v + oneAt 2)) =
      P (mk (v + oneAt 5)) + (cz v : ℂ_[p]) • P (mk v) := by
  have h : P (ez (mk v)) = 0 := by rw [ez, smul_apply, map_smul, hz, smul_zero]
  rw [ez_mk, map_sub, map_sub, map_smul] at h
  exact sub_eq_zero.mp (by rw [← h]; abel)

lemma proj_R1 {a : ℂ_[p]} (hx : ∀ f, P (dxe e f) = 0) (h₁ : ∀ f, P (R1 a f) = 0)
    (v : Idx) :
    P (mk (v + oneAt 3 + oneAt 3)) =
      a • P (mk v) - P (mk (v + oneAt 3 + oneAt 5)) -
        (cx e (v + oneAt 3) : ℂ_[p]) • P (mk (v + oneAt 3)) := by
  have h := h₁ (mk v)
  rw [R1_mk, map_sub, proj_x hx, map_smul] at h
  exact sub_eq_zero.mp (by rw [← h]; abel)

lemma proj_R2 {b : ℂ_[p]} (hy : ∀ f, P (dye true e f) = 0)
    (h₂ : ∀ f, P (R2 true b f) = 0) (v : Idx) :
    P (mk (v + oneAt 4 + oneAt 4)) =
      b • P (mk v) - P (mk (v + oneAt 4 + oneAt 5)) -
        (cy true e (v + oneAt 4) : ℂ_[p]) • P (mk (v + oneAt 4)) := by
  have h := h₂ (mk v)
  rw [R2_mk_big, map_sub, proj_y_big hy, map_smul] at h
  exact sub_eq_zero.mp (by rw [← h]; abel)

end Compression
end Dwork.FKM
