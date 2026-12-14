import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftCore
import Mathlib.Algebra.Ring.GeomSum

/-!
Omitting a geometric factor transports a relation to its Frobenius
translate. The extraction is shifted by p minus one in every coordinate.
-/

noncomputable section
namespace Dwork.FKM.Shift
open DworkSpace

variable (p : ℕ) [Fact p.Prime]

theorem frob_var {ρ : ℝ} (i : Fin 6) :
    dworkFrob p (Fact.out : p.Prime).pos (var i : DworkSpace p 6 ((p:ℝ)*ρ)) =
      var i ^ p := by
  have hp := (Fact.out : p.Prime).pos
  have he (j : Fin 6) : (Pi.single i p : Idx) j = p * ((Pi.single i 1 : Idx) j) := by
    by_cases h : j = i <;> simp [h]
  apply DworkSpace.ext
  intro v
  rw [coeff_dworkFrob,var_pow,var,coeff_monomial]
  by_cases hv : v = Pi.single i p
  · subst v
    have hd : ∀ j, p ∣ (Pi.single i p : Idx) j := fun j => (he j).symm ▸ dvd_mul_right p _
    have hh : (fun j => (Pi.single i p : Idx) j / p) = (Pi.single i 1 : Idx) :=
      funext fun j => by rw [he,Nat.mul_div_cancel_left _ hp]
    rw [ite_eq_left hd,hh,coeff_monomial_same,ite_eq_left rfl]
  · rw [coeff_monomial_ne hv]
    split
    · next hd =>
      apply ite_eq_right
      intro hc
      apply hv
      funext j
      rw [he,← hc]
      exact (Nat.mul_div_cancel' (hd j)).symm
    · rfl

theorem up_frob_mul (v : DworkSpace p 6 ((p:ℝ) * rho p)) (u : DworkSpace p 6 (rho p)) :
    up p (dworkFrob p (Fact.out : p.Prime).pos v * u) =
      restrict (le_mul_rho p) v * up p u := by
  have hp := (Fact.out : p.Prime).pos
  rw [up,ContinuousLinearMap.comp_apply,dworkUpShift_mul_dworkFrob hp (by omega),
    restrictCLM_apply,map_mul]
  rfl

theorem up_var_pow_mul (i : Fin 6) (u : DworkSpace p 6 (rho p)) :
    up p (var i ^ p * u) = var i * up p u := by
  rw [← frob_var p,up_frob_mul,restrict_var]

theorem up_euler (i : Fin 6) (u : DworkSpace p 6 (rho p)) :
    up p (eulerOp i u) =
    (p:ℂ_[p]) • eulerOp i (up p u) + ((p:ℂ_[p])-1) • up p u := by
  rw [up,ContinuousLinearMap.comp_apply,dworkUpShift_eulerOp,restrictCLM_apply,map_add,
    map_smul,map_smul,eulerOp_restrict,Nat.cast_sub (Fact.out : p.Prime).one_lt.le,
    Nat.cast_one]
  rfl

variable (hp : 101 < p) (large j1 j2 j3 : Bool) (a b l : ℂ_[p])

lemma transfer_apply (g : DworkSpace p 6 (rho p)) (f : W p) :
    transfer p hp large g f = up p ((theta6 p hp large * g) * restrict (rho_lt p hp).le f) :=
  rfl

private theorem reorder {A : Type*} [CommMonoid A] (a b c d e : A) :
    a * (b * c) * (d * e) = b * d * (a * c * e) := by ac_rfl

private lemma transfer_mul (g : DworkSpace p 6 (rho p)) (L M : W p)
    (L' M' : DworkSpace p 6 ((p:ℝ) * rho p))
    (hL : dworkFrob p (Fact.out : p.Prime).pos L' = (restrict (rho_lt p hp).le L) ^ p)
    (hM : dworkFrob p (Fact.out : p.Prime).pos M' = (restrict (rho_lt p hp).le M) ^ p)
    (f : W p) :
    transfer p hp large
        (h p (restrict (rho_lt p hp).le L) (restrict (rho_lt p hp).le M) * g) ((L-M)*f) =
      (restrict (le_mul_rho p) L' - restrict (le_mul_rho p) M') * transfer p hp large g f := by
  rw [transfer_apply,transfer_apply,map_mul (restrict _),map_sub (restrict _),
    ← map_sub (restrict (le_mul_rho p)),← up_frob_mul,map_sub (dworkFrob _ _),hL,hM,
    ← geom_sum₂_mul,h]
  exact congrArg (up p) (reorder _ _ _ _ _)

private lemma frob_M1 :
    dworkFrob p (Fact.out : p.Prime).pos (M1 (a ^ p) :
      DworkSpace p 6 ((p:ℝ) * rho p)) = (restrict (rho_lt p hp).le (M1 a)) ^ p := by
  rw [M1,M1,AlgHom.commutes,AlgHom.commutes,map_pow]

private lemma frob_M3 :
    dworkFrob p (Fact.out : p.Prime).pos (M3 large (l ^ p) :
      DworkSpace p 6 ((p:ℝ) * rho p)) = (restrict (rho_lt p hp).le (M3 large l)) ^ p := by
  cases large <;> simp only [M3, Bool.false_eq_true, ↓reduceIte,map_smul,map_mul,restrict_var,
    frob_var,smul_pow,mul_pow]

theorem T_R1 (f : W p) :
    T p hp large false j2 j3 a b l (R1 a f) =
      R1 (a^p) (T p hp large true j2 j3 a b l f) := by
  have hL : dworkFrob p (Fact.out : p.Prime).pos (L1 :
      DworkSpace p 6 ((p:ℝ) * rho p)) = (restrict (rho_lt p hp).le L1) ^ p := by
    simp only [L1,map_mul,frob_var,restrict_var,mul_pow]
  have ht := transfer_mul p hp large (Hprod p large true j2 j3 a b l)
    L1 (M1 a) L1 (M1 (a^p)) hL (frob_M1 p hp a) f
  simpa only [R1,T,Hprod,mulLeftCLM_apply,L1,M1,map_mul,restrict_var,AlgHom.commutes,
    Bool.false_eq_true,↓reduceIte,one_mul,mul_assoc] using ht

private theorem restrict_L2 (large : Bool) {u v : ℝ} (hu : u ≤ v) :
    restrict (p := p) hu (L2 large) = L2 large := by
  cases large <;> simp [L2]

private theorem restrict_L3 (large : Bool) {u v : ℝ} (hu : u ≤ v) :
    restrict (p := p) hu (L3 large) = L3 large := by
  cases large <;> simp [L3]

private theorem restrict_M3 (large : Bool) (l : ℂ_[p]) {u v : ℝ} (hu : u ≤ v) :
    restrict (p := p) hu (M3 large l) = M3 large l := by
  cases large <;> simp [M3]

private theorem drop2 {ρ : ℝ} :
    (Hprod p large j1 false j3 a b l : DworkSpace p 6 ρ) =
      h p (L2 large) (M2 b) * Hprod p large j1 true j3 a b l := by
  simp only [Hprod,Bool.false_eq_true,↓reduceIte,mul_one]
  rw [mul_assoc,mul_left_comm]

private theorem drop3 {ρ : ℝ} :
    (Hprod p large j1 j2 false a b l : DworkSpace p 6 ρ) =
      h p (L3 large) (M3 large l) * Hprod p large j1 j2 true a b l := by
  simp only [Hprod,Bool.false_eq_true,↓reduceIte,mul_one]
  rw [mul_comm]

theorem T_R2 (f : W p) :
    T p hp large j1 false j3 a b l (R2 large b f) =
      R2 large (b^p) (T p hp large j1 true j3 a b l f) := by
  have hL : dworkFrob p (Fact.out : p.Prime).pos (L2 large :
      DworkSpace p 6 ((p:ℝ) * rho p)) = (restrict (rho_lt p hp).le (L2 large)) ^ p := by
    cases large <;> simp [L2,frob_var,mul_pow]
  have ht := transfer_mul p hp large (Hprod p large j1 true j3 a b l)
    (L2 large) (M2 b) (L2 large) (M2 (b^p)) hL (frob_M1 p hp b) f
  rw [T,T,drop2]
  simpa only [R2,mulLeftCLM_apply,restrict_L2,M2,AlgHom.commutes] using ht

theorem T_R3 (f : W p) :
    T p hp large j1 j2 false a b l (R3 large l f) =
      R3 large (l^p) (T p hp large j1 j2 true a b l f) := by
  have hL : dworkFrob p (Fact.out : p.Prime).pos (L3 large :
      DworkSpace p 6 ((p:ℝ) * rho p)) = (restrict (rho_lt p hp).le (L3 large)) ^ p := by
    cases large <;> simp [L3,frob_var,mul_pow]
  have ht := transfer_mul p hp large (Hprod p large j1 j2 true a b l)
    (L3 large) (M3 large l) (L3 large) (M3 large (l^p)) hL (frob_M3 p hp large l) f
  rw [T,T,drop3]
  simpa only [R3,mulLeftCLM_apply,restrict_L3,restrict_M3] using ht

end Dwork.FKM.Shift
