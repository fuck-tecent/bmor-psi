import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftTerms
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftTheta
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositiveComm

/-!
The shift contributes p minus one to every Euler coordinate. In twisted
coordinates the two terms coming from the derivative of theta cancel.
The remaining weight of each geometric monomial is read off its exponent.
-/

noncomputable section
namespace Dwork.FKM.Shift
open DworkSpace Finset

variable (p : ℕ) [Fact p.Prime] (hp : 101 < p) (large j1 j2 j3 : Bool) (a b l : ℂ_[p])

private theorem euler_product (v : Idx) (i : Fin 6) (hi : ¬ (i = 4 ∧ large = false))
    (F : DworkSpace p 6 (rho p)) :
    eulerOp i (theta6 p hp large * monomial v 1 * F) =
      dworkGamma p • (theta6 p hp large * monomial v 1 * (var i * F)) -
      ((p:ℂ_[p]) * dworkGamma p) • (var i ^ p * (theta6 p hp large * monomial v 1 * F)) +
      (v i : ℂ_[p]) • (theta6 p hp large * monomial v 1 * F) +
      (theta6 p hp large * monomial v 1) * eulerOp i F := by
  rw [eulerOp_mul,eulerOp_mul,euler_theta6 p hp large i hi,
    eulerOp_monomial,add_mul,mul_smul_comm,smul_mul_assoc,sub_mul,sub_mul,sub_mul]
  simp only [smul_mul_assoc,mul_assoc]
  rw [mul_left_comm (var i),mul_left_comm (var i) (monomial v 1)]

private theorem collect {M : Type*} [AddCommGroup M] [Module ℂ_[p] M]
    (P g c : ℂ_[p]) (x y z w u : M)
    (he : g • y - (P*g) • w + c • u + x = P • z + (P-1) • u) :
    x + g • y = P • (z + g • w) + (P-1-c) • u := by
  calc
    _ = (g • y - (P*g) • w + c • u + x) + (P*g) • w - c • u := by module
    _ = _ := by rw [he]; module

theorem basis_X (v : Idx) (i : Fin 6) (hi : ¬ (i = 4 ∧ large = false)) (f : W p) :
    basisOp p hp large v (X i f) =
      (p:ℂ_[p]) • X i (basisOp p hp large v f) +
      ((p:ℂ_[p]) - 1 - (v i : ℂ_[p])) • basisOp p hp large v f := by
  have he := up_euler p i
    (theta6 p hp large * monomial v 1 * restrict (rho_lt p hp).le f)
  rw [euler_product p hp large v i hi] at he
  simp only [map_add,map_sub,map_smul,up_var_pow_mul] at he
  rw [basisOp,transfer_apply,transfer_apply,X_apply,X_apply,map_add (DworkSpace.restrict _),
    map_smul (DworkSpace.restrict _),map_mul (DworkSpace.restrict _),eulerOp_restrict,
    restrict_var,mul_add,mul_smul_comm,map_add,map_smul]
  exact collect p _ _ _ _ _ _ _ _ he

theorem atom_X (v : Triple) (i : Fin 6) (hi : ¬ (i = 4 ∧ large = false)) (f : W p) :
    atom p hp large j3 v (X i f) =
      (p:ℂ_[p]) • X i (atom p hp large j3 v f) +
      ((p:ℂ_[p]) - 1 - (exponent p large j3 v i : ℂ_[p])) • atom p hp large j3 v f :=
  basis_X p hp large _ i hi f


theorem gap_cast {j : Bool} {n : ℕ} (hn : n ∈ axis p j) :
    (gap p j n : ℂ_[p]) = (if j then 0 else (p:ℂ_[p]) - 1) - n := by
  have h := congrArg (Nat.cast : ℕ → ℂ_[p]) (gap_add (Fact.out : p.Prime).pos hn)
  apply eq_sub_of_add_eq
  simpa only [Nat.cast_add,apply_ite (Nat.cast : ℕ → ℂ_[p]),Nat.cast_zero,
    Nat.cast_sub (Fact.out : p.Prime).one_lt.le,Nat.cast_one] using h

private theorem atom_dxe (v : Triple) (hv : v.2.2 ∈ axis p j3) (f : W p) :
    atom p hp large j3 v (dxe j3 f) = (p:ℂ_[p]) • dxe j3 (atom p hp large j3 v f) := by
  have h := gap_cast p hv
  have h0 := atom_X p hp large j3 v 0 (by simp) f
  have h3 := atom_X p hp large j3 v 3 (by simp) f
  have h5 := atom_X p hp large j3 v 5 (by simp) f
  simp [exponent,exponents,h] at h0 h3 h5
  cases j3 <;>
    simp only [dxe,dx,sub_apply,one_apply_eq_self,
      zero_apply,Bool.false_eq_true,↓reduceIte,map_sub,map_zero,h0,h3,h5] <;>
    module

private theorem atom_dz (v : Triple) (f : W p) :
    atom p hp large j3 v (dz f) = (p:ℂ_[p]) • dz (atom p hp large j3 v f) := by
  have h2 := atom_X p hp large j3 v 2 (by simp) f
  have h5 := atom_X p hp large j3 v 5 (by simp) f
  simp [exponent,exponents] at h2 h5
  simp only [dz,sub_apply,map_sub,h2,h5]
  module

private theorem atom_dye (v : Triple) (hv : v.2.2 ∈ axis p j3) (f : W p) :
    atom p hp large j3 v (dye large j3 f) =
      (p:ℂ_[p]) • dye large j3 (atom p hp large j3 v f) := by
  have h1 := atom_X p hp large j3 v 1 (by simp) f
  have h5 := atom_X p hp large j3 v 5 (by simp) f
  cases large
  · simp [exponent,exponents] at h1 h5
    simp only [dye,dy,sub_apply,zero_apply,
      Bool.false_and,Bool.false_eq_true,↓reduceIte,map_sub,map_zero,h1,h5]
    module
  · have h := gap_cast p hv
    have h4 := atom_X p hp true j3 v 4 (by simp) f
    simp [exponent,exponents,h] at h1 h4 h5
    cases j3 <;>
      simp only [dye,dy,sub_apply,one_apply_eq_self,
        zero_apply,Bool.true_and,Bool.false_eq_true,↓reduceIte,
        map_sub,map_zero,h1,h4,h5] <;>
      module


private theorem T_euler (D : EndW p) (f : W p)
    (hc : ∀ v : Triple, v.2.2 ∈ axis p j3 →
      atom p hp large j3 v (D f) = (p:ℂ_[p]) • D (atom p hp large j3 v f)) :
    T p hp large j1 j2 j3 a b l (D f) =
      (p:ℂ_[p]) • D (T p hp large j1 j2 j3 a b l f) := by
  rw [T_sum,T_sum,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [hc v (mem_product.mp (mem_product.mp hv).2).2,map_smul,smul_comm]

theorem T_dxe (f : W p) :
    T p hp large j1 j2 j3 a b l (dxe j3 f) =
      (p:ℂ_[p]) • dxe j3 (T p hp large j1 j2 j3 a b l f) :=
  T_euler p hp large j1 j2 j3 a b l _ f fun v hv => atom_dxe p hp large j3 v hv f

theorem T_dye (f : W p) :
    T p hp large j1 j2 j3 a b l (dye large j3 f) =
      (p:ℂ_[p]) • dye large j3 (T p hp large j1 j2 j3 a b l f) :=
  T_euler p hp large j1 j2 j3 a b l _ f fun v hv => atom_dye p hp large j3 v hv f

theorem T_dz (f : W p) :
    T p hp large j1 j2 j3 a b l (dz f) =
      (p:ℂ_[p]) • dz (T p hp large j1 j2 j3 a b l f) :=
  T_euler p hp large j1 j2 j3 a b l _ f fun v _ => atom_dz p hp large j3 v f

end Dwork.FKM.Shift
