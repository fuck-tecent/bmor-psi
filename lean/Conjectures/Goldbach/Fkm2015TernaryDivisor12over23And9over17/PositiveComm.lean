import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositiveStages
import Mathlib.Tactic.Module

/-! Commutators of the positive-coordinate family.  Removing the third
relation shifts the two Euler operators on its source by the weight of
that relation.  The connection acts homogeneously on the left monomials. -/

noncomputable section
namespace Dwork.FKM
open DworkSpace

variable {p : ℕ} [Fact p.Prime]

lemma gamma_ne : dworkGamma p ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_dworkGamma]
  exact (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _).ne'

lemma X_apply (i : Fin 6) (f : W p) :
    X i f = eulerOp i f + dworkGamma p • (var i * f) := rfl

lemma X_mul (i : Fin 6) (f g : W p) :
    X i (f*g) = eulerOp i f * g + f * X i g := by
  rw [X_apply, X_apply, eulerOp_mul, mul_add, mul_smul_comm, add_assoc, mul_left_comm (var i)]

lemma euler_var (i j : Fin 6) :
    eulerOp i (var j : W p) = if i = j then var j else 0 := by
  unfold var
  rw [eulerOp_monomial]
  by_cases h : i = j
  · subst j; simp
  · simp [h, Pi.single_eq_of_ne]

lemma euler_scalar (i : Fin 6) (a : ℂ_[p]) :
    eulerOp i (algebraMap ℂ_[p] (W p) a) = 0 := by
  apply DworkSpace.ext
  intro v
  rw [coeff_eulerOp, coeff_algebraMap, coeff_zero]
  split
  next h => subst v; simp
  · rw [mul_zero]

lemma X_comm (i j : Fin 6) (f : W p) : X i (X j f) = X j (X i f) := by
  have he : eulerOp i (eulerOp j f) = eulerOp j (eulerOp i f) :=
    congrArg (fun L : EndW p => L f) (eulerOp_comm i j)
  simp only [X_apply, map_add, map_smul, eulerOp_mul, euler_var, he]
  by_cases h : i = j
  · subst j
    rfl
  · simp only [h, Ne.symm h, ite_false, zero_mul, zero_add, Algebra.smul_def]
    ring

lemma X_dxe (i : Fin 6) (e : Bool) (f : W p) :
    X i (dxe e f) = dxe e (X i f) := by
  cases e <;> simp [dxe, dx, X_comm i 0, X_comm i 3, X_comm i 5]

lemma X_dye (i : Fin 6) (large e : Bool) (f : W p) :
    X i (dye large e f) = dye large e (X i f) := by
  cases large <;> cases e <;> simp [dye, dy, X_comm i 1, X_comm i 4, X_comm i 5]

lemma X_dz (i : Fin 6) (f : W p) : X i (dz f) = dz (X i f) := by
  simp [dz, X_comm i 2, X_comm i 5]

lemma dxe_dye (large e : Bool) (f : W p) :
    dxe e (dye large e f) = dye large e (dxe e f) := by
  cases e <;> simp [dxe, dx, X_dye]

lemma dxe_dz (e : Bool) (f : W p) :
    dxe e (dz f) = dz (dxe e f) := by
  cases e <;> simp [dxe, dx, X_dz]

lemma dye_dz (large e : Bool) (f : W p) :
    dye large e (dz f) = dz (dye large e f) := by
  cases large <;> cases e <;> simp [dye, dy, X_dz]

lemma H_dxe (large e : Bool) (f : W p) :
    H large (dxe e f) = dxe e (H large f) := by
  simp [H, X_dxe]

lemma H_dye (large e : Bool) (f : W p) :
    H large (dye large e f) = dye large e (H large f) := by
  simp [H, X_dye]

lemma H_dz (large : Bool) (f : W p) :
    H large (dz f) = dz (H large f) := by
  simp [H, X_dz]

lemma X_R1 (i : Fin 6) (a : ℂ_[p]) (f : W p) :
    X i (R1 a f) = R1 a (X i f) + eulerOp i L1 * f := by
  simp only [R1, M1, mulLeftCLM_apply, X_mul, map_sub, euler_scalar, sub_zero, add_comm]

lemma X_R2 (i : Fin 6) (large : Bool) (b : ℂ_[p]) (f : W p) :
    X i (R2 large b f) = R2 large b (X i f) + eulerOp i (L2 large) * f := by
  simp only [R2, M2, mulLeftCLM_apply, X_mul, map_sub, euler_scalar, sub_zero, add_comm]

lemma X_R3 (i : Fin 6) (large : Bool) (l : ℂ_[p]) (f : W p) :
    X i (R3 large l f) = R3 large l (X i f) +
      (eulerOp i (L3 large) - eulerOp i (M3 large l)) * f := by
  simp only [R3, mulLeftCLM_apply, X_mul, map_sub, add_comm]

lemma dxe_R1 (e : Bool) (a : ℂ_[p]) (f : W p) :
    dxe e (R1 a f) = R1 a (dxe e f) := by
  cases e <;> simp [dxe, dx, X_R1, L1, eulerOp_mul, euler_var]

lemma dye_R1 (large e : Bool) (a : ℂ_[p]) (f : W p) :
    dye large e (R1 a f) = R1 a (dye large e f) := by
  cases large <;> cases e <;> simp [dye, dy, X_R1, L1, eulerOp_mul, euler_var]

lemma dz_R1 (a : ℂ_[p]) (f : W p) : dz (R1 a f) = R1 a (dz f) := by
  simp [dz, X_R1, L1, eulerOp_mul, euler_var]

lemma dxe_R2 (large e : Bool) (b : ℂ_[p]) (f : W p) :
    dxe e (R2 large b f) = R2 large b (dxe e f) := by
  cases large <;> cases e <;> simp [dxe, dx, X_R2, L2, eulerOp_mul, euler_var]

lemma dye_R2 (large e : Bool) (b : ℂ_[p]) (f : W p) :
    dye large e (R2 large b f) = R2 large b (dye large e f) := by
  cases large <;> cases e <;> simp [dye, dy, X_R2, L2, eulerOp_mul, euler_var]

lemma dz_R2 (large : Bool) (b : ℂ_[p]) (f : W p) :
    dz (R2 large b f) = R2 large b (dz f) := by
  cases large <;> simp [dz, X_R2, L2, eulerOp_mul, euler_var]

lemma dxe_R3 (large : Bool) (l : ℂ_[p]) (f : W p) :
    dxe false (R3 large l f) = R3 large l (dxe true f) := by
  cases large <;> simp [dxe, dx, L3, M3, eulerOp_mul, euler_var, R3, X_mul,
    sub_mul, mul_sub] <;> abel

lemma dye_R3 (large : Bool) (l : ℂ_[p]) (f : W p) :
    dye large false (R3 large l f) = R3 large l (dye large true f) := by
  cases large <;> simp [dye, dy, L3, M3, eulerOp_mul, euler_var, R3, X_mul,
    sub_mul, mul_sub] <;> abel

lemma dz_R3 (large : Bool) (l : ℂ_[p]) (f : W p) :
    dz (R3 large l f) = R3 large l (dz f) := by
  cases large <;> simp [dz, X_R3, L3, M3, eulerOp_mul, euler_var]

lemma R1_R2 (large : Bool) (a b : ℂ_[p]) (f : W p) :
    R1 a (R2 large b f) = R2 large b (R1 a f) := mul_left_comm _ _ _

lemma R1_R3 (large : Bool) (a l : ℂ_[p]) (f : W p) :
    R1 a (R3 large l f) = R3 large l (R1 a f) := mul_left_comm _ _ _

lemma R2_R3 (large : Bool) (b l : ℂ_[p]) (f : W p) :
    R2 large b (R3 large l f) = R3 large l (R2 large b f) := mul_left_comm _ _ _

lemma H_R1 (large : Bool) (a : ℂ_[p]) (f : W p) :
    H large (R1 a f) = R1 a (H large f) + (r large : ℂ_[p]) • (L1 * f) := by
  simp [H, X_R1, L1, eulerOp_mul, euler_var, smul_add]
  abel

lemma H_R2 (large : Bool) (b : ℂ_[p]) (f : W p) :
    H large (R2 large b f) = R2 large b (H large f) +
      ((if large then s large else 0 : ℕ) : ℂ_[p]) • (L2 large * f) := by
  cases large <;> simp [H, X_R2, L2, eulerOp_mul, euler_var, smul_add]; abel

lemma H_R3 (large : Bool) (l : ℂ_[p]) (f : W p) :
    H large (R3 large l f) = R3 large l (H large f) +
      ((if large then 0 else s large : ℕ) : ℂ_[p]) • (L3 large * f) := by
  cases large <;> simp [H, X_R3, L3, M3, eulerOp_mul, euler_var, smul_add]; abel

end Dwork.FKM
