import Conjectures.Goldbach.FctCube8.P01
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/- FctQuarticClass -/
section Bundled_FctQuarticClass

namespace FctCube8.QuarticDescent
open FctCube8.QuarticReduce

variable {O : Type*} [CommRing O]

def UnitClass (b x : O) : Prop :=
  ∃ d e f : O, (e=1 ∨ e=2+b^2) ∧ (f=1 ∨ f=2+b+b^2+b^3) ∧
    (x=e*f*d^2 ∨ x= -(e*f*d^2))

theorem UnitClass.mul_sq {b x : O} (h : UnitClass b x) (y : O) : UnitClass b (x*y^2) := by
  obtain ⟨d,e,f,he,hf,hx⟩ := h
  refine ⟨d*y,e,f,he,hf,?_⟩
  rcases hx with hx|hx
  · left; rw [hx]; ring
  · right; rw [hx]; ring

theorem UnitClass.mul_eps {b x : O} (h : UnitClass b x) : UnitClass b (x*(2+b^2)) := by
  obtain ⟨d,e,f,he,hf,hx⟩ := h
  rcases he with rfl|rfl
  · refine ⟨d,2+b^2,f,Or.inr rfl,hf,?_⟩
    rcases hx with hx|hx
    · left; rw [hx]; ring
    · right; rw [hx]; ring
  · refine ⟨d*(2+b^2),1,f,Or.inl rfl,hf,?_⟩
    rcases hx with hx|hx
    · left; rw [hx]; ring
    · right; rw [hx]; ring

theorem UnitClass.mul_eta {b x : O} (h : UnitClass b x) : UnitClass b (x*(2+b+b^2+b^3)) := by
  obtain ⟨d,e,f,he,hf,hx⟩ := h
  rcases hf with rfl|rfl
  · refine ⟨d,e,2+b+b^2+b^3,he,Or.inr rfl,?_⟩
    rcases hx with hx|hx
    · left; rw [hx]; ring
    · right; rw [hx]; ring
  · refine ⟨d*(2+b+b^2+b^3),e,1,he,Or.inl rfl,?_⟩
    rcases hx with hx|hx
    · left; rw [hx]; ring
    · right; rw [hx]; ring

private def epsInv : Raw := .mk 2 0 (-1) 0
private def etaInv : Raw := .mk 2 (-1) 1 (-1)
private def form (A B C D : ℤ) : Raw := .mk A C B D

private theorem eps_prod {b : O} (hb : b^4=3) :
    Raw.eval b epsInv * (2+b^2)=1 := by
  simp only [epsInv,Raw.eval,Int.cast_zero,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
  linear_combination -hb

private theorem eta_prod {b : O} (hb : b^4=3) :
    Raw.eval b etaInv * (2+b+b^2+b^3)=1 := by
  simp only [etaInv,Raw.eval,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
  linear_combination -(1+b^2)*hb

private theorem undo_neg {b y y' : O} {x g : Raw}
    (hb : b^4=3) (he : Raw.eval b g = y')
    (hg : y'*y=1) (step : ∀ t, UnitClass b t → UnitClass b (t*y))
    (h : UnitClass b (Raw.eval b (x.mul g))) :
    UnitClass b (Raw.eval b x) := by
  rw [Raw.eval_mul b hb,he] at h
  have h' := step _ h
  rwa [mul_assoc,hg,mul_one] at h'

private theorem undo_pos {b y y' : O} {x g : Raw}
    (hb : b^4=3) (he : Raw.eval b g = y)
    (hg : y'*y=1) (step : ∀ t, UnitClass b t → UnitClass b (t*y))
    (h : UnitClass b (Raw.eval b (x.mul g))) :
    UnitClass b (Raw.eval b x) := by
  rw [Raw.eval_mul b hb,he] at h
  have h' := (step _ h).mul_sq y'
  rw [show Raw.eval b x*y*y*y'^2 = Raw.eval b x*(y'*y)^2 by ring,hg,one_pow,mul_one] at h'
  exact h'

theorem relative_class (b : O) (hb : b^4=3) (A B C D : ℤ)
    (h0 : n0 A B C D=1) (h1 : n1 A B C D=0) :
    UnitClass b (Raw.eval b (.mk A C B D)) := by
  suffices aux : ∀ k : ℕ, ∀ A B C D : ℤ, |B| ≤ (k:ℤ) →
      n0 A B C D=1 → n1 A B C D=0 → UnitClass b (Raw.eval b (form A B C D)) from
    aux B.natAbs A B C D (by rw [Int.natCast_natAbs]) h0 h1
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a w c d hk ha hw
    by_cases hz : w=0
    · subst w
      unfold n0 at ha
      unfold n1 at hw
      have hc : c=0 := by nlinarith [sq_nonneg d]
      have hd : d=0 := by nlinarith [sq_nonneg c]
      subst c; subst d
      simp at ha
      have hsign : a=1 ∨ a= -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using ha)
      refine ⟨1,1,1,Or.inl rfl,Or.inl rfl,?_⟩
      rcases hsign with rfl|rfl <;> simp [form,Raw.eval]
    have hbound : ∀ w' a' c' d' : ℤ, |w'| < |w| → n0 a' w' c' d'=1 → n1 a' w' c' d'=0 →
        UnitClass b (Raw.eval b (form a' w' c' d')) := by
      intro w' a' c' d' ht
      exact ih w'.natAbs (by exact_mod_cast ((Int.natCast_natAbs w').le.trans_lt (ht.trans_le hk))) a' w' c' d' (by rw [Int.natCast_natAbs])
    rcases relative_decrease ha hw hz with h|h
    · apply undo_neg (x:=form a w c d) (g:=etaInv) hb rfl (eta_prod hb) (fun _ h => h.mul_eta)
      rw [show (form a w c d).mul etaInv =
        form (2*a+3*w-3*(c+d)) (a+2*w-(c+3*d)) (2*c+3*d-(a+3*w)) (c+2*d-(a+w)) by
          unfold form etaInv; simp only [Raw.mul]; congr 1 <;> ring]
      apply hbound _ _ _ _ h
      · unfold n0 at *; linear_combination ha
      · unfold n1 at *; linear_combination hw
    · apply undo_pos (x:=form a w c d) (g:=Raw.eta) hb (Raw.eval_eta b)
        (eta_prod hb) (fun _ h => h.mul_eta)
      rw [show (form a w c d).mul Raw.eta =
        form (2*a+3*w+3*(c+d)) (a+2*w+(c+3*d)) (2*c+3*d+(a+3*w)) (c+2*d+(a+w)) by
          unfold form Raw.eta; simp only [Raw.mul]; congr 1 <;> ring]
      apply hbound _ _ _ _ h
      · unfold n0 at *; linear_combination ha
      · unfold n1 at *; linear_combination hw

theorem norm_class (b : O) (hb : b^4=3) (A B C D : ℤ)
    (hn : (n0 A B C D)^2-3*(n1 A B C D)^2=1) :
    UnitClass b (Raw.eval b (.mk A C B D)) := by
  suffices aux : ∀ k : ℕ, ∀ A B C D : ℤ, |n1 A B C D| ≤ (k:ℤ) →
      (n0 A B C D)^2-3*(n1 A B C D)^2=1 → UnitClass b (Raw.eval b (form A B C D)) from
    aux (n1 A B C D).natAbs A B C D (by rw [Int.natCast_natAbs]) hn
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a w c d hk ha
    by_cases hz : n1 a w c d=0
    · rw [hz] at ha
      have h0 := norm_one_nonneg (by simpa using ha) hz
      exact relative_class b hb a w c d h0 hz
    have hbound : ∀ a' w' c' d' : ℤ, |n1 a' w' c' d'| < |n1 a w c d| →
        (n0 a' w' c' d')^2-3*(n1 a' w' c' d')^2=1 →
        UnitClass b (Raw.eval b (form a' w' c' d')) := by
      intro a' w' c' d' ht
      exact ih (n1 a' w' c' d').natAbs
        (by exact_mod_cast ((Int.natCast_natAbs _).le.trans_lt (ht.trans_le hk)))
        a' w' c' d' (by rw [Int.natCast_natAbs])
    have hi := no_abs_one ha
    have hp : 1 < |n1 a w c d| := by have := abs_pos.mpr hz; omega
    rcases pell_decrease ha hp with h|h
    · apply undo_neg (x:=form a w c d) (g:=epsInv) hb rfl (eps_prod hb) (fun _ h => h.mul_eps)
      rw [show (form a w c d).mul epsInv =
        form (2*a-3*w) (2*w-a) (2*c-3*d) (2*d-c) by
          unfold form epsInv; simp only [Raw.mul]; congr 1 <;> ring]
      have hr : n1 (2*a-3*w) (2*w-a) (2*c-3*d) (2*d-c) = 7*n1 a w c d-4*n0 a w c d := by
        unfold n0 n1; ring
      have ht : n0 (2*a-3*w) (2*w-a) (2*c-3*d) (2*d-c) = 7*n0 a w c d-12*n1 a w c d := by
        unfold n0 n1; ring
      apply hbound
      · rw [hr]; exact h
      · rw [ht,hr]; linear_combination ha
    · apply undo_pos (x:=form a w c d) (g:=Raw.epsilon) hb (Raw.eval_epsilon b)
        (eps_prod hb) (fun _ h => h.mul_eps)
      rw [show (form a w c d).mul Raw.epsilon =
        form (2*a+3*w) (2*w+a) (2*c+3*d) (2*d+c) by
          unfold form Raw.epsilon; simp only [Raw.mul]; congr 1 <;> ring]
      have hr : n1 (2*a+3*w) (2*w+a) (2*c+3*d) (2*d+c) = 7*n1 a w c d+4*n0 a w c d := by
        unfold n0 n1; ring
      have ht : n0 (2*a+3*w) (2*w+a) (2*c+3*d) (2*d+c) = 7*n0 a w c d+12*n1 a w c d := by
        unfold n0 n1; ring
      apply hbound
      · rw [hr]; exact h
      · rw [ht,hr]; linear_combination ha

private theorem norm_one_pell {a b c d : ℤ} (hr : a*c+3*b*d=1)
    (hi : a*d+b*c=0) : a^2-3*b^2=1 := by
  have h : (a^2-3*b^2)*(c^2-3*d^2)=1 := by
    rw [show (a^2-3*b^2)*(c^2-3*d^2)=(a*c+3*b*d)^2-3*(a*d+b*c)^2 by ring,hr,hi]
    norm_num
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h|h
  · exact h
  · have h2 := ((Int.mod_modEq a 3).pow 2).symm.eq
    have h3 : a % 3=0 ∨ a % 3=1 ∨ a % 3=2 := by omega
    rcases h3 with h3|h3|h3 <;> rw [h3] at h2 <;> norm_num at h2 <;> omega

private theorem norm_one_of_inverse {A B C D E F G H : ℤ}
    (h : (form A B C D).mul (form E F G H) = .mk 1 0 0 0) :
    (n0 A B C D)^2-3*(n1 A B C D)^2=1 := by
  let a := A*E+3*(C*H+B*F+D*G)
  let b := A*F+C*G+B*E+3*D*H
  let c := A*G+C*E+3*(B*H+D*F)
  let d := A*H+C*F+B*G+D*E
  have he : Raw.mk a c b d = .mk 1 0 0 0 := h
  have h0 : n0 a b c d = n0 A B C D*n0 E F G H + 3*n1 A B C D*n1 E F G H := by
    unfold n0 n1 a b c d; ring
  have h1 : n1 a b c d = n0 A B C D*n1 E F G H + n1 A B C D*n0 E F G H := by
    unfold n0 n1 a b c d; ring
  apply norm_one_pell (c:=n0 E F G H) (d:=n1 E F G H)
  · rw [← h0]
    obtain ⟨ha,hc,hb,hd⟩ := Raw.mk.inj he
    rw [ha,hb,hc,hd]
    decide
  · rw [← h1]
    obtain ⟨ha,hc,hb,hd⟩ := Raw.mk.inj he
    rw [ha,hb,hc,hd]
    decide

theorem unit_class (b : O) (hb : b^4=3)
    (inj : Function.Injective (Raw.eval b)) (sur : Function.Surjective (Raw.eval b))
    (x : Oˣ) : UnitClass b (x:O) := by
  obtain ⟨⟨A,C,B,D⟩,h⟩ := sur (x:O)
  obtain ⟨⟨E,G,F,H⟩,h'⟩ := sur ((x⁻¹:Oˣ):O)
  have hp : (form A B C D).mul (form E F G H) = .mk 1 0 0 0 := by
    apply inj
    rw [Raw.eval_mul b hb,form,form,h,h']
    simp [Raw.eval]
  rw [← h]
  exact norm_class b hb A B C D (norm_one_of_inverse hp)

end FctCube8.QuarticDescent

end Bundled_FctQuarticClass

/- K4Coordinates -/
section Bundled_K4Coordinates

open Polynomial Algebra

namespace FctCube8.K4

noncomputable def F : ℤ[X] := X^4-C 3
noncomputable def G : ℤ[X] := F.comp (X+C 1)

theorem monic_F : F.Monic := monic_X_pow_sub_C _ (by decide)
theorem degree_F : F.natDegree=4 := natDegree_X_pow_sub_C _
theorem monic_G : G.Monic := monic_F.comp (monic_X_add_C _) (by simp)
theorem degree_G : G.natDegree=4 := by rw [G,natDegree_comp,degree_F]; simp

theorem G_expansion :
    G = X^4+C 4*X^3+C 6*X^2+C 4*X-C 2 := by
  simp [G,F]; ring

theorem eisenstein_F : F.IsEisensteinAt (Ideal.span {(3:ℤ)}) := by
  constructor
  · rw [monic_F.leadingCoeff, Ideal.mem_span_singleton]; decide
  · intro n hn
    rw [degree_F] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [F,coeff_X_pow]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [F,coeff_X_pow]

theorem eisenstein_G : G.IsEisensteinAt (Ideal.span {(2:ℤ)}) := by
  constructor
  · rw [monic_G.leadingCoeff,Ideal.mem_span_singleton]; decide
  · intro n hn
    rw [degree_G] at hn
    rw [Ideal.mem_span_singleton,G_expansion]
    interval_cases n <;> norm_num [coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul,coeff_X]
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,G_expansion]
    norm_num [coeff_X_pow,coeff_C_mul_X_pow,coeff_C_mul,coeff_X]

theorem irreducible_F : Irreducible F :=
  eisenstein_F.irreducible ((Ideal.span_singleton_prime (by decide : (3:ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by decide))) monic_F.isPrimitive (by rw [degree_F]; decide)

theorem irreducible_G : Irreducible G :=
  eisenstein_G.irreducible ((Ideal.span_singleton_prime (by decide : (2:ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by decide))) monic_G.isPrimitive (by rw [degree_G]; decide)

variable {O : Type*} [CommRing O]

theorem aeval_F {b : O} (hb : b^4=3) : aeval b F = 0 := by
  rw [F,map_sub,map_pow,aeval_X,aeval_C,hb]; norm_num
theorem aeval_G {b : O} (hb : b^4=3) : aeval (b-1) G = 0 := by
  rw [G,aeval_comp,map_add,aeval_X,aeval_C]
  simpa using aeval_F hb

theorem integral_b {b : O} (hb : b^4=3) : IsIntegral ℤ b :=
  ⟨F,monic_F,aeval_F hb⟩

theorem mult_mod_F {b : O} (hb : b^4=3) (p q r s i j k l : O) :
    (p+q*b+r*b^2+s*b^3)*(i+j*b+k*b^2+l*b^3) =
      (p*i+3*(q*l+r*k+s*j)) + (p*j+q*i+3*(r*l+s*k))*b +
      (p*k+q*j+r*i+3*s*l)*b^2 + (p*l+q*k+r*j+s*i)*b^3 := by
  linear_combination (q*l+r*k+s*j+(r*l+s*k)*b+s*l*b^2)*hb

theorem adjoinCoordinates {b x : O} (hb : b^4=3) (hx : x ∈ adjoin ℤ ({b}:Set O)) :
    ∃ p q r s : ℤ, x=(p:O)+q*b+r*b^2+s*b^3 := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨0,1,0,0,by simp⟩
  | algebraMap a => exact ⟨a,0,0,0,by simp⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨p,q,r,s,rfl⟩ := h1
    obtain ⟨i,j,k,l,rfl⟩ := h2
    exact ⟨p+i,q+j,r+k,s+l,by push_cast; ring⟩
  | mul x y _ _ h1 h2 =>
    obtain ⟨p,q,r,s,rfl⟩ := h1
    obtain ⟨i,j,k,l,rfl⟩ := h2
    refine ⟨p*i+3*(q*l+r*k+s*j),p*j+q*i+3*(r*l+s*k),p*k+q*j+r*i+3*s*l,p*l+q*k+r*j+s*i,?_⟩
    push_cast
    exact mult_mod_F hb _ _ _ _ _ _ _ _

variable [IsDomain O] [CharZero O]

theorem int_minpoly_of_monic_irred {b : O} {p : ℤ[X]} (hp : p.Monic) (hi : Irreducible p)
    (he : aeval b p=0) : minpoly ℤ b=p := by
  have hb : IsIntegral ℤ b := ⟨p,hp,he⟩
  have hd : minpoly ℤ b ∣ p := minpoly.isIntegrallyClosed_dvd hb he
  have hd' : p ∣ minpoly ℤ b := (minpoly.irreducible hb).dvd_symm hi hd
  exact (minpoly.IsIntegrallyClosed.unique_of_degree_le_degree_minpoly hp he
    (degree_le_of_dvd hd' (minpoly.ne_zero hb))).symm

theorem minpoly_b {b : O} (hb : b^4=3) : minpoly ℤ b=F :=
  int_minpoly_of_monic_irred monic_F irreducible_F (aeval_F hb)

theorem minpoly_shift {b : O} (hb : b^4=3) : minpoly ℤ (b-1)=G :=
  int_minpoly_of_monic_irred monic_G irreducible_G (aeval_G hb)

theorem coordinates_unique {b : O} (hb : b^4=3) {p q r s : ℤ}
    (h : (p:O)+q*b+r*b^2+s*b^3=0) : p=0 ∧ q=0 ∧ r=0 ∧ s=0 := by
  let P : ℤ[X] := C p+C q*X^1+C r*X^2+C s*X^3
  have hP : aeval b P = 0 := by simpa [P] using h
  have h0 : P=0 := by
    by_contra hn
    have hd := minpoly.IsIntegrallyClosed.degree_le_of_ne_zero hn hP
    rw [minpoly_b hb,degree_eq_natDegree monic_F.ne_zero,degree_F] at hd
    apply (not_lt.mpr hd)
    apply (degree_lt_iff_coeff_zero _ _).mpr
    intro i hi
    have h0 : i≠0 := by omega
    have h1 : i≠1 := by omega
    have h2 : i≠2 := by omega
    have h3 : i≠3 := by omega
    simp only [P,coeff_add,coeff_C_mul_X_pow,coeff_C,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,add_zero]
  have hcoeff (i : ℕ) := congrArg (fun Q : ℤ[X] => Q.coeff i) h0
  have t0 := hcoeff 0
  have t1 := hcoeff 1
  have t2 := hcoeff 2
  have t3 := hcoeff 3
  simp only [P,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero] at t0 t1 t2 t3
  norm_num at t0 t1 t2 t3
  exact ⟨t0,t1,t2,t3⟩

end FctCube8.K4

end Bundled_K4Coordinates

/- FctQuarticCoordinatesBridge -/
section Bundled_FctQuarticCoordinatesBridge

namespace FctCube8.QuarticDescent
open FctCube8.QuarticReduce

variable {O : Type*} [CommRing O]

def betaAdj (b : O) : Algebra.adjoin ℤ ({b}:Set O) :=
  ⟨b, Algebra.subset_adjoin (Set.mem_singleton b)⟩

theorem betaAdj_pow {b : O} (hb : b^4=3) : (betaAdj b)^4=3 := by
  let S := Algebra.adjoin ℤ ({b}:Set O)
  apply Subtype.ext
  change S.val ((betaAdj b)^4) = S.val 3
  rw [map_pow, map_ofNat]
  exact hb

theorem eval_surjective_of_mem {b : O} (hb : b^4=3)
    (had : ∀ x : O, x ∈ Algebra.adjoin ℤ ({b}:Set O)) :
    Function.Surjective (Raw.eval b) := by
  intro x
  obtain ⟨p,q,r,s,h⟩ := K4.adjoinCoordinates hb (had x)
  exact ⟨.mk p q r s,h.symm⟩

theorem eval_surjective_adj {b : O} (hb : b^4=3) :
    Function.Surjective (Raw.eval (betaAdj b)) := by
  intro x
  obtain ⟨p,q,r,s,h⟩ := K4.adjoinCoordinates hb x.property
  refine ⟨.mk p q r s,?_⟩
  apply Subtype.ext
  simpa [Raw.eval,betaAdj] using h.symm

variable [IsDomain O] [CharZero O]

theorem eval_injective {b : O} (hb : b^4=3) : Function.Injective (Raw.eval b) := by
  rintro ⟨a,c,d,e⟩ ⟨f,g,h,i⟩ he
  have hz : ((a-f:ℤ):O)+((c-g:ℤ):O)*b+((d-h:ℤ):O)*b^2+((e-i:ℤ):O)*b^3=0 := by
    simp only [Int.cast_sub]
    simp only [Raw.eval] at he
    linear_combination he
  obtain ⟨ha,hc,hd,he'⟩ := K4.coordinates_unique hb hz
  rw [sub_eq_zero.mp ha,sub_eq_zero.mp hc,sub_eq_zero.mp hd,sub_eq_zero.mp he']

theorem eval_bijective_adj {b : O} (hb : b^4=3) :
    Function.Bijective (Raw.eval (betaAdj b)) :=
  ⟨eval_injective (betaAdj_pow hb),eval_surjective_adj hb⟩

theorem unit_class_adj {b : O} (hb : b^4=3) (x : (Algebra.adjoin ℤ ({b}:Set O))ˣ) :
    UnitClass (betaAdj b) (x:Algebra.adjoin ℤ ({b}:Set O)) :=
  unit_class _ (betaAdj_pow hb) (eval_bijective_adj hb).1 (eval_bijective_adj hb).2 x

end FctCube8.QuarticDescent

end Bundled_FctQuarticCoordinatesBridge

/- FctQuarticSpecialize -/
section Bundled_FctQuarticSpecialize

namespace FctCube8.QuarticDescent
open FctCube8.QuarticReduce

variable {O R : Type*} [CommRing O] [CommRing R]

theorem eval_bijective_of_coordinates [IsDomain O] [CharZero O] {b : O}
    (hb : b^4=3) (h : ∀ x : O, ∃ p q r s : ℤ, x=(p:O)+q*b+r*b^2+s*b^3) :
    Function.Bijective (Raw.eval b) := by
  refine ⟨eval_injective hb,?_⟩
  intro x
  obtain ⟨p,q,r,s,hx⟩ := h x
  exact ⟨.mk p q r s,hx.symm⟩

private def addRaw : Raw → Raw → Raw
  | .mk a b c d, .mk e f g h => .mk (a+e) (b+f) (c+g) (d+h)

private theorem eval_add (b : O) (x y : Raw) :
    Raw.eval b (addRaw x y) = Raw.eval b x+Raw.eval b y := by
  cases x; cases y
  simp [Raw.eval,addRaw]
  ring

noncomputable def transfer (b : O) (bij : Function.Bijective (Raw.eval b))
    (r : R) (x : O) : R := Raw.eval r ((Equiv.ofBijective (Raw.eval b) bij).symm x)

theorem transfer_eval (b : O) (bij : Function.Bijective (Raw.eval b)) (r : R) (x : Raw) :
    transfer b bij r (Raw.eval b x)=Raw.eval r x := by
  let E := Equiv.ofBijective (Raw.eval b) bij
  change Raw.eval r (E.symm (E x))=_
  rw [Equiv.symm_apply_apply]

noncomputable def specialize (b : O) (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) (r : R) (hr : r^4=3) : O →+* R where
  toFun := transfer b bij r
  map_zero' := by simpa [Raw.eval] using transfer_eval b bij r (.mk 0 0 0 0)
  map_one' := by simpa [Raw.eval] using transfer_eval b bij r (.mk 1 0 0 0)
  map_add' := by
    intro u v
    obtain ⟨x,rfl⟩ := bij.2 u
    obtain ⟨y,rfl⟩ := bij.2 v
    rw [← eval_add,transfer_eval,transfer_eval,transfer_eval,eval_add]
  map_mul' := by
    intro u v
    obtain ⟨x,rfl⟩ := bij.2 u
    obtain ⟨y,rfl⟩ := bij.2 v
    rw [← Raw.eval_mul b hb,transfer_eval,transfer_eval,transfer_eval,Raw.eval_mul r hr]

@[simp] theorem specialize_eval (b : O) (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) (r : R) (hr : r^4=3) (x : Raw) :
    specialize b hb bij r hr (Raw.eval b x)=Raw.eval r x :=
  transfer_eval b bij r x

@[simp] theorem specialize_b (b : O) (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) (r : R) (hr : r^4=3) :
    specialize b hb bij r hr b=r := by
  simpa [Raw.eval] using specialize_eval b hb bij r hr (.mk 0 1 0 0)

theorem specialize_zero_iff_dvd_prime (b : O) (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) (x : O) :
    specialize b hb bij (0:ZMod 3) (by decide) x=0 ↔ b ∣ x := by
  constructor
  · obtain ⟨⟨a,c,d,e⟩,rfl⟩ := bij.2 x
    rw [specialize_eval]
    simp only [Raw.eval,mul_zero,show (0:ZMod 3)^2=0 by decide,show (0:ZMod 3)^3=0 by decide,add_zero]
    intro ha
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha
    refine ⟨(k:O)*b^3+(c:O)+(d:O)*b+(e:O)*b^2,?_⟩
    rw [hk]
    push_cast
    linear_combination -(k:O)*hb
  · rintro ⟨t,rfl⟩
    rw [map_mul,specialize_b,zero_mul]

theorem fourth_real : (Real.sqrt (Real.sqrt 3))^4=3 := by
  rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num)]

noncomputable def real_hom (b : O) (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) : O →+* ℝ :=
  specialize b hb bij _ fourth_real

end FctCube8.QuarticDescent

end Bundled_FctQuarticSpecialize

/- C5Disk -/
section Bundled_C5Disk

namespace FctCube8.QuarticReduce
open FctCube8.QuarticSplit FctCube8.QuarticDescent FctCube8.C5

theorem betaH_disk {O : Type*} [CommRing O] (b : O) (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) {m n v : ℕ}
    (hc : Nat.Coprime m n) (he : 243*m^8=n^8+2*v^2) {s : O}
    (hh : (3*b-1)*s^2=121*(3*b*(m:O)^2-(n:O)^2)) :
    ¬13 ∣ m ∧ (n:C5.F)^2=(m:C5.F)^2 := by
  have aux (r : C5.F) (hr : r^4=3) :
      ∃ y : C5.F, (-3*r)*(m:C5.F)^2+(n:C5.F)^2=(1-3*r)*y^2 := by
    let f := specialize b hb bij r hr
    have h : (3*r-1)*(f s)^2=121*(3*r*(m:C5.F)^2-(n:C5.F)^2) := by
      simpa only [f,map_mul,map_sub,map_pow,map_natCast,map_ofNat,map_one,specialize_b]
        using congrArg f hh
    refine ⟨6*f s,?_⟩
    have h6 : (36:C5.F)*121=1 := by decide
    calc
      _ = 36*121*((-3*r)*(m:C5.F)^2+(n:C5.F)^2) := by rw [h6,one_mul]
      _ = _ := by linear_combination 36*h
  apply finite_disk hc he
  · simpa only [show (-3:C5.F)*(-2)=6 by decide,show 1-(3:C5.F)*(-2)=7 by decide]
      using aux (-2) (by decide)
  · simpa only [show (-3:C5.F)*(-3)=9 by decide,show 1-(3:C5.F)*(-3)=10 by decide]
      using aux (-3) (by decide)

variable {O K : Type*} [CommRing O] [IsDomain O] [CharZero O]
  [NormalizedGCDMonoid O] [Field K] [CharZero K]

theorem lift_octic_disk (b : O) (hb : b^4=3)
    (inj : Function.Injective (Raw.eval b)) (sur : Function.Surjective (Raw.eval b))
    (ι : O →+* K) (σ : O →+* ℝ)
    {m n v : ℕ} (hm : 0 < m) (hn : 0 < n) (hv : 0 < v)
    (hmo : Odd m) (hno : Odd n) (hcop : Nat.Coprime m n) (h3 : Nat.Coprime 3 n)
    (he : 243*m^8=n^8+2*v^2) :
    (¬13 ∣ m ∧ (n:C5.F)^2=(m:C5.F)^2) ∧
    ∃ X Y : K, D (ι b)*Y^2=V X ∧ (ι b)*(X+1)= -(n:K)^2/(3*(m:K)^2) := by
  obtain ⟨r,hr⟩ := odd_sq hmo
  obtain ⟨s,hs⟩ := odd_sq hno
  obtain ⟨d,u,hdu⟩ := betaH_unit_square b hb hmo hno hcop h3 he hr hs
  have hrZ : (m:ℤ)^2=8*(r:ℤ)+1 := by exact_mod_cast hr
  let t : ℤ := (r:ℤ)-(s:ℤ)
  have hdu' : betaH b ((m:ℤ):O) (Int.cast t) = (u:O)*d^2 := by simpa [t] using hdu
  have hpos := image_betaH_pos b hb σ hm hn hv he hr hs
  have hpos' : 0 < σ (betaH b ((m:ℤ):O) (Int.cast t)) := by simpa [t] using hpos
  obtain ⟨y,hy⟩ := betaH_square_of_classes b hb inj sur σ (t:=t) hrZ hpos' hdu' (unit_class b hb inj sur u)
  have hy' : betaH b (m:O) ((r:O)-(s:O)) = y^2 := by simpa [t] using hy
  have H := betaH_relation b hb hr hs
  rw [hy'] at H
  refine ⟨betaH_disk b hb ⟨inj,sur⟩ hcop he H,?_⟩
  have HK :
      (3*(ι b)-1)*(ι y)^2=121*(3*(ι b)*(m:K)^2-(n:K)^2) := by
    simpa only [map_mul,map_sub,map_ofNat,map_one,map_pow,map_natCast] using congrArg ι H
  have hbK : (ι b)^4=3 := by
    simpa only [map_ofNat,map_pow] using congrArg ι hb
  have heK : 243*(m:K)^8=(n:K)^8+2*(v:K)^2 := by exact_mod_cast he
  exact E7_lift (ι b) (m:K) (n:K) (v:K) (ι y) hbK (by exact_mod_cast hm.ne')
    (by exact_mod_cast hv.ne') heK HK

end FctCube8.QuarticReduce

end Bundled_C5Disk

/- C5DualFilter -/
section Bundled_C5DualFilter

namespace FctCube8.C5.DualFilter
abbrev Z := ZMod 16

structure Q where
  a : Z
  b : Z
  c : Z
  d : Z
  deriving DecidableEq

theorem Q.ext {x y : Q} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp_all

def mul (x y : Q) : Q :=
  ⟨x.a*y.a+3*(x.b*y.d+x.c*y.c+x.d*y.b),
   x.a*y.b+x.b*y.a+3*(x.c*y.d+x.d*y.c),
   x.a*y.c+x.b*y.b+x.c*y.a+3*x.d*y.d,
   x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩
def add (x y : Q) : Q := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def sq (x : Q) : Q := mul x x
def key (x : Q) : ℕ := x.a.val + 16*(x.b.val+16*(x.c.val+16*x.d.val))

def reps : List Q := do
  let a ← List.finRange 8
  let b ← List.finRange 8
  let c ← List.finRange 8
  let d ← List.finRange 8
  return ⟨a.val,b.val,c.val,d.val⟩

private theorem rep_mem (a b c d : Fin 8) :
    (⟨a.val,b.val,c.val,d.val⟩ : Q) ∈ reps := by
  unfold reps
  simp only [List.bind_eq_flatMap]
  rw [List.mem_flatMap]
  refine ⟨a,List.mem_finRange a,?_⟩
  rw [List.mem_flatMap]
  refine ⟨b,List.mem_finRange b,?_⟩
  rw [List.mem_flatMap]
  refine ⟨c,List.mem_finRange c,?_⟩
  rw [List.mem_flatMap]
  exact ⟨d,List.mem_finRange d,by simp⟩

private theorem repr_low (a : Z) :
    ∃ (r : Fin 8) (h : Z), a=(r.val:Z)+8*h := by
  refine ⟨⟨a.val % 8,Nat.mod_lt _ (by decide)⟩,(a.val/8:ℕ),?_⟩
  have h := congrArg (fun n : ℕ => (n:Z)) (Nat.mod_add_div a.val 8)
  simpa [ZMod.natCast_zmod_val] using h.symm

theorem rep_sq (x : Q) : ∃ y ∈ reps, sq x = sq y := by
  obtain ⟨a,b,c,d⟩ := x
  obtain ⟨a0,ha,ra⟩ := repr_low a
  obtain ⟨b0,hb,rb⟩ := repr_low b
  obtain ⟨c0,hc,rc⟩ := repr_low c
  obtain ⟨d0,hd,rd⟩ := repr_low d
  refine ⟨⟨a0.val,b0.val,c0.val,d0.val⟩,rep_mem a0 b0 c0 d0,?_⟩
  rw [ra,rb,rc,rd]
  apply Q.ext <;> simp only [sq,mul] <;> ring_nf <;>
    simp [show (16:Z)=0 by decide, show (48:Z)=0 by decide,
      show (64:Z)=0 by decide, show (128:Z)=0 by decide,
      show (192:Z)=0 by decide, show (384:Z)=0 by decide]

def mask : List Q → ℕ
  | [] => 0
  | x::xs => (2^(key (sq x))) ||| mask xs

private theorem mask_mem (l : List Q) (x : Q) (h : x ∈ l) :
    (mask l).testBit (key (sq x)) = true := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    rw [mask,Nat.testBit_or]
    rcases List.mem_cons.mp h with rfl|h
    · rw [Nat.testBit_two_pow_self]; rfl
    · rw [ih h]; exact Bool.or_true _

def A : Q := ⟨0,4,4,0⟩
def target (d e t2 : Q) : Q := add (add d (mul A t2)) (mul e (sq t2))

def check (d e : Q) : Bool :=
  let m := mask reps
  reps.any fun t => (m.testBit (key (target d e (sq t)))) ||
    (m.testBit (key (target e d (sq t))))

theorem check_sound {d e t u : Q} (h : sq u = target d e (sq t) ∨ sq u = target e d (sq t)) :
    check d e = true := by
  obtain ⟨rt,ht,het⟩ := rep_sq t
  obtain ⟨ru,hu,heu⟩ := rep_sq u
  unfold check
  apply List.any_eq_true.mpr
  refine ⟨rt,ht,?_⟩
  have hc := mask_mem reps ru hu
  rw [← heu] at hc
  rw [← het]
  rcases h with h|h
  · rw [h] at hc
    rw [hc]
    rfl
  · rw [h] at hc
    rw [hc]
    exact Bool.or_true _

end FctCube8.C5.DualFilter

end Bundled_C5DualFilter

/- C5DualMask -/
section Bundled_C5DualMask

namespace FctCube8.C5.DualFilter

def maskVal : ℕ → ℕ
  | 0 => 0x101000000000000101000000000000001010000000000001010000000000000000000000000000010000000000000000000000000000000001000000000000001010000000000001010000000000000010100000000000010100000000000000a0a000000000000b4e00000000000000a0a000000000000e0a5000008080000101000000808000001010000080800001010000008080000010100000000000000000000000000000010000000000000000000000000000010000000020200001010000002020000010100000202000010100000020200000101000000000000a0a00000000000000a0a000000000000a0a00000000000000b0b0000000000000101000000000000101000000000000001010000000000001010000000000000400000000000000000100000000000004000000000000000100000000000000001010000000000001010000000000000010100000000000010100000000000000a0a000000000000e0b40000000000000a0a000000000000a4e1000008080000101000000808000001010000080800001010000008080000010100000000000004000000000000001000000000000000040000000000000000100000020200001010000002020000010100000202000010100000020200000101000000000000a0a00000000000000a0a000000000000a0a00000000000001b1b
  | 2 => 0x1010000020200000010100000000000010100000202000000101000000000000000000000000000000000000000000000000000000000000000000000000000010100000808000000101000000000000101000008080000001010000000000000a0a000000000000a0a00000000000000a0a000000000000a0a0000000000000010100000000000010100000020200000101000000000000101000000202000000000000000000000000000000000000000000000000000000000000000000000101000000000000101000000808000001010000000000001010000008080000a0a00000000000000a0a000000000000a0a00000000000000a0a0000000000001010000020200000010100000000000010100000202000000101000000000000000000000000000000000000000000000000000000000000000000000000000010100000808000000101000000000000101000008080000001010000000000000a0a000000000000a0a00000000000000a0a000000000000a0a0000000000000010100000000000010100000020200000101000000000000101000000202000000000000000000000000000000000000000000000000000000000000000000000101000000000000101000000808000001010000000000001010000008080000a0a00000000000000a0a000000000000a0a00000000000000a0a00000000
  | 4 => 0x80800000101000008080000001010000808000001010000080800000010100000000000000100000000000000000000000000000100000000000000000040000202000001010000020200000010100002020000010100000202000000101000000000000a4e00000000000000a0a000000000000e0a40000000000000a0a0000000000000101000000000000101000000000000001010000000000001010000000000000100000000000000000000000000000000010000000000000004000000000000001010000000000001010000000000000010100000000000010100000000000000a0a000000000000a0a00000000000000a0a000000000000a0a0000080800000101000008080000001010000808000001010000080800000010100000000000010000000000000000400000000000000001000000000000000000000202000001010000020200000010100002020000010100000202000000101000000000000e0a40000000000000a0a000000000000a4e00000000000000a0a0000000000000101000000000000101000000000000001010000000000001010000000000000001000000000000040000000000000001000000000000000000000000000000001010000000000001010000000000000010100000000000010100000000000000a0a000000000000a0a00000000000000a0a000000000000a0a0
  | 6 => 0x10100002020000010100000000000000101000020200000101000000000000000000000000000000000000000000000000000000000000000000000000000000101000080800000101000000000000001010000808000001010000000000000a0a00000000000000a0a000000000000a0a00000000000000a0a0000000000001010000000000000010100000202000010100000000000000101000002020000000000000000000000000000000000000000000000000000000000000000000010100000000000000101000008080000101000000000000001010000080800000a0a000000000000a0a00000000000000a0a000000000000a0a0000000000000010100002020000010100000000000000101000020200000101000000000000000000000000000000000000000000000000000000000000000000000000000000101000080800000101000000000000001010000808000001010000000000000a0a00000000000000a0a000000000000a0a00000000000000a0a0000000000001010000000000000010100000202000010100000000000000101000002020000000000000000000000000000000000000000000000000000000000000000000010100000000000000101000008080000101000000000000001010000080800000a0a000000000000a0a00000000000000a0a000000000000a0a000000000
  | 8 => 0x101000000000000101000000000000001010000000000001010000000000000004000000000000000100000000000000040000000000000100000000000000001010000000000001010000000000000010100000000000010100000000000000a0a000000000000e0a50000000000000a0a000000000000a4f0000008080000101000000808000001010000080800001010000008080000010100000000000000040000000000001000000000000000000400000000000000100000020200001010000002020000010100000202000010100000020200000101000000000000a0a00000000000000a0a000000000000a0a00000000000000a0a0000000000000101000000000000101000000000000001010000000000001010000000000000000000000000000010000000000000000000000000000000001000000000000001010000000000001010000000000000010100000000000010100000000000000a0a000000000000a4e10000000000000a0a000000000000f0a4000008080000101000000808000001010000080800001010000008080000010100000000000000000000000000000010000000000000000000000000000010000000020200001010000002020000010100000202000010100000020200000101000000000000a0a00000000000001a1a000000000000a0a00000000000000a0a
  | 10 => 0x1010000020200000010100000000000010100000202000000101000000000000000000000000000000000000000000000000000000000000000000000000000010100000808000000101000000000000101000008080000001010000000000000a0a000000000000a0a00000000000000a0a000000000000a0a0000000000000010100000000000010100000020200000101000000000000101000000202000000000000000000000000000000000000000000000000000000000000000000000101000000000000101000000808000001010000000000001010000008080000a0a00000000000000a0a000000000000a0a00000000000000a0a0000000000001010000020200000010100000000000010100000202000000101000000000000000000000000000000000000000000000000000000000000000000000000000010100000808000000101000000000000101000008080000001010000000000000a0a000000000000a0a00000000000000a0a000000000000a0a0000000000000010100000000000010100000020200000101000000000000101000000202000000000000000000000000000000000000000000000000000000000000000000000101000000000000101000000808000001010000000000001010000008080000a0a00000000000000a0a000000000000a0a00000000000000a0a00000000
  | 12 => 0x80800000101000008080000001010000808000001010000080800000010100000000000010000000000000000000000000000000001000000000000000040000202000001010000020200000010100002020000010100000202000000101000000000000e0a40000000000000a0a000000000000a4e00000000000000a0a0000000000000101000000000000101000000000000001010000000000001010000000000000001000000000000000000000000000001000000000000000004000000000000001010000000000001010000000000000010100000000000010100000000000000a0a000000000000a0a00000000000000a0a000000000000a0a0000080800000101000008080000001010000808000001010000080800000010100000000000000100000000000000400000000000000100000000000000000000000202000001010000020200000010100002020000010100000202000000101000000000000a4e00000000000000a0a000000000000e0a40000000000000a0a0000000000000101000000000000101000000000000001010000000000001010000000000000100000000000000040000000000000000010000000000000000000000000000001010000000000001010000000000000010100000000000010100000000000000a0a000000000000a0a00000000000000a0a000000000000a0a0
  | 14 => 0x10100002020000010100000000000000101000020200000101000000000000000000000000000000000000000000000000000000000000000000000000000000101000080800000101000000000000001010000808000001010000000000000a0a00000000000000a0a000000000000a0a00000000000000a0a0000000000001010000000000000010100000202000010100000000000000101000002020000000000000000000000000000000000000000000000000000000000000000000010100000000000000101000008080000101000000000000001010000080800000a0a000000000000a0a00000000000000a0a000000000000a0a0000000000000010100002020000010100000000000000101000020200000101000000000000000000000000000000000000000000000000000000000000000000000000000000101000080800000101000000000000001010000808000001010000000000000a0a00000000000000a0a000000000000a0a00000000000000a0a0000000000001010000000000000010100000202000010100000000000000101000002020000000000000000000000000000000000000000000000000000000000000000000010100000000000000101000008080000101000000000000001010000080800000a0a000000000000a0a00000000000000a0a000000000000a0a000000000
  | _ => 0

def hasSquare (x : Q) : Bool :=
  (maskVal x.d.val).testBit (x.a.val+16*(x.b.val+16*x.c.val))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem mask_covers (a b c d : Fin 8) :
    hasSquare (sq ⟨a.val,b.val,c.val,d.val⟩) = true := by
  revert b c d
  fin_cases a <;> decide +kernel

end FctCube8.C5.DualFilter

end Bundled_C5DualMask

/- C5DualTargets -/
section Bundled_C5DualTargets

namespace FctCube8.C5.DualFilter

def scale (k : Z) (x : Q) : Q := ⟨k*x.a,k*x.b,k*x.c,k*x.d⟩

private theorem mul_add (x y z : Q) : mul x (add y z) = add (mul x y) (mul x z) := by
  apply Q.ext <;> simp only [mul,add] <;> ring
private theorem mul_scale (x y : Q) (k : Z) : mul x (scale k y) = scale k (mul x y) := by
  apply Q.ext <;> simp only [mul,scale] <;> ring
private theorem mul_scale_left (x y : Q) (k : Z) : mul (scale k x) y = scale k (mul x y) := by
  apply Q.ext <;> simp only [mul,scale] <;> ring
private theorem scale_scale (i j : Z) (x : Q) : scale i (scale j x) = scale (i*j) x := by
  apply Q.ext <;> simp only [scale] <;> ring
private theorem add_zero_scaled (x y : Q) : add x (scale (0:Z) y) = x := by
  apply Q.ext <;> simp [add,scale]
private theorem sq_add_four (x z : Q) :
    sq (add x (scale (4:Z) z)) = add (sq x) (scale (8:Z) (mul x z)) := by
  apply Q.ext <;> simp only [sq,add,scale,mul] <;> ring_nf <;>
    simp [show (16:Z)=0 by decide, show (32:Z)=0 by decide, show (48:Z)=0 by decide,show (96:Z)=0 by decide]

private theorem sq_add_eight (x z : Q) : sq (add x (scale (8:Z) z)) = sq x := by
  apply Q.ext <;> simp only [sq,add,scale,mul] <;> ring_nf <;>
    simp [show (16:Z)=0 by decide, show (48:Z)=0 by decide,
      show (64:Z)=0 by decide,show (128:Z)=0 by decide,
      show (192:Z)=0 by decide, show (384:Z)=0 by decide]

theorem target_add_four (d e x z : Q) :
    target d e (sq (add x (scale (4:Z) z))) = target d e (sq x) := by
  rw [sq_add_four]
  unfold target
  rw [sq_add_eight, mul_add, mul_scale]
  have hA : A = scale (4:Z) (⟨0,1,1,0⟩ : Q) := by decide
  nth_rw 2 [hA]
  rw [mul_scale_left, scale_scale, show (8:Z)*4=0 by decide,add_zero_scaled]

def reps4 : List Q := do
  let a ← List.finRange 4
  let b ← List.finRange 4
  let c ← List.finRange 4
  let d ← List.finRange 4
  return ⟨a.val,b.val,c.val,d.val⟩

private theorem repr4 (a : Z) :
    ∃ (r : Fin 4) (h : Z), a=(r.val:Z)+4*h := by
  refine ⟨⟨a.val % 4,Nat.mod_lt _ (by decide)⟩,(a.val/4:ℕ),?_⟩
  have h := congrArg (fun n : ℕ => (n:Z)) (Nat.mod_add_div a.val 4)
  simpa [ZMod.natCast_zmod_val] using h.symm

private theorem repr4Q (x : Q) : ∃ a b c d : Fin 4, ∃ h : Q,
    x=add ⟨a.val,b.val,c.val,d.val⟩ (scale (4:Z) h) := by
  obtain ⟨a,b,c,d⟩ := x
  obtain ⟨a0,A0,ra⟩ := repr4 a
  obtain ⟨b0,B0,rb⟩ := repr4 b
  obtain ⟨c0,C0,rc⟩ := repr4 c
  obtain ⟨d0,D0,rd⟩ := repr4 d
  exact ⟨a0,b0,c0,d0,⟨A0,B0,C0,D0⟩,by simp [add,scale,ra,rb,rc,rd]⟩

private theorem hasSquare_sq (x : Q) : hasSquare (sq x) = true := by
  obtain ⟨r,hr,he⟩ := rep_sq x
  rw [he]
  unfold reps at hr
  simp only [List.bind_eq_flatMap] at hr
  obtain ⟨a,_,b,_,c,_,d,_,hx⟩ := by
    simpa only [List.mem_flatMap] using hr
  change r ∈ [Q.mk (a.val:Z) (b.val:Z) (c.val:Z) (d.val:Z)] at hx
  have hx' := List.mem_singleton.mp hx
  subst r
  exact mask_covers a b c d

def fastCheck (d e : Q) : Bool :=
  reps4.any fun t => hasSquare (target d e (sq t)) || hasSquare (target e d (sq t))

theorem fastCheck_sound {d e t u : Q}
    (h : sq u = target d e (sq t) ∨ sq u = target e d (sq t)) :
    fastCheck d e = true := by
  obtain ⟨a,b,c,f,r,hr⟩ := repr4Q t
  rw [hr,target_add_four,target_add_four] at h
  have hsq := hasSquare_sq u
  apply List.any_eq_true.mpr
  refine ⟨⟨a.val,b.val,c.val,f.val⟩,?_,?_⟩
  · unfold reps4
    simp only [List.bind_eq_flatMap]
    rw [List.mem_flatMap]
    refine ⟨a,List.mem_finRange a,?_⟩
    rw [List.mem_flatMap]
    refine ⟨b,List.mem_finRange b,?_⟩
    rw [List.mem_flatMap]
    refine ⟨c,List.mem_finRange c,?_⟩
    rw [List.mem_flatMap]
    exact ⟨f,List.mem_finRange f,by simp⟩
  · rcases h with h|h <;> rw [h] at hsq <;> rw [hsq]
    · rfl
    · exact Bool.or_true _

end FctCube8.C5.DualFilter

end Bundled_C5DualTargets

/- C5DualCases -/
section Bundled_C5DualCases

namespace FctCube8.C5.DualFilter

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem reject_4 : fastCheck ⟨2,1,1,1⟩ ⟨4,0,4,0⟩ = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem reject_5 : fastCheck ⟨14,15,15,15⟩ ⟨12,0,12,0⟩ = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem reject_6 : fastCheck ⟨7,5,4,3⟩ ⟨12,0,4,0⟩ = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem reject_7 : fastCheck ⟨9,11,12,13⟩ ⟨4,0,12,0⟩ = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem reject_8 : fastCheck ⟨1,1,0,0⟩ ⟨0,0,12,12⟩ = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem reject_9 : fastCheck ⟨15,15,0,0⟩ ⟨0,0,4,4⟩ = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem reject_10 : fastCheck ⟨2,2,1,1⟩ ⟨12,12,8,8⟩ = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem reject_11 : fastCheck ⟨14,14,15,15⟩ ⟨4,4,8,8⟩ = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem reject_12 : fastCheck ⟨5,3,2,2⟩ ⟨0,0,4,12⟩ = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem reject_13 : fastCheck ⟨11,13,14,14⟩ ⟨0,0,12,4⟩ = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem reject_14 : fastCheck ⟨0,12,9,7⟩ ⟨4,12,8,8⟩ = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem reject_15 : fastCheck ⟨0,4,7,9⟩ ⟨12,4,8,8⟩ = false := by decide +kernel

end FctCube8.C5.DualFilter

end Bundled_C5DualCases

/- FctQuarticPrimes -/
section Bundled_FctQuarticPrimes

namespace FctCube8.QuarticDescent
open FctCube8.QuarticReduce

variable {O : Type*} [CommRing O]

theorem specialize_one_iff_dvd_prime (b : O) (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) (x : O) :
    specialize b hb bij (1:ZMod 2) (by decide) x=0 ↔ 1+b ∣ x := by
  constructor
  · obtain ⟨⟨a,c,d,e⟩,rfl⟩ := bij.2 x
    rw [specialize_eval]
    intro ha
    have h2 : (1:ZMod 2)= -1 := by decide
    have hx : ((a-c+d-e:ℤ):ZMod 2)=0 := by
      have h' : Raw.eval (-1:ZMod 2) (.mk a c d e)=0 := h2 ▸ ha
      simp only [Raw.eval] at h'
      push_cast
      linear_combination h'
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hx
    have hk' : (a:O)-c+d-e=2*(k:O) := by
      simpa using congrArg (fun x:ℤ => (x:O)) hk
    refine ⟨(k:O)*(b-1)*(b^2+1)+(c:O)+d*(b-1)+e*(b^2-b+1),?_⟩
    simp only [Raw.eval]
    linear_combination hk'-(k:O)*hb
  · rintro ⟨t,rfl⟩
    rw [map_mul,map_add,map_one,specialize_b,show (1:ZMod 2)+1=0 by decide,zero_mul]

private theorem prime_of_kernel {R : Type*} [CommRing R] [IsDomain R]
    {b : O} (hb : b ≠ 0) (ρ : O →+* R) (h : ∀ x, ρ x=0 ↔ b ∣ x) : Prime b := by
  refine ⟨hb,?_,?_⟩
  · intro hu
    have h1 := (h 1).mpr hu.dvd
    exact one_ne_zero ((map_one ρ).symm.trans h1)
  · intro x y he
    rw [← h,map_mul,mul_eq_zero,h,h] at he
    exact he

variable [CharZero O]

theorem prime_three (b : O) (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) : Prime b := by
  have hn : b ≠ 0 := by intro h; rw [h] at hb; norm_num at hb
  exact prime_of_kernel hn _ (specialize_zero_iff_dvd_prime b hb bij)

theorem prime_two (b : O) (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) : Prime (1+b) := by
  have hn : 1+b ≠ 0 := by
    intro h
    rw [show b= -1 by linear_combination h] at hb
    norm_num at hb
  exact prime_of_kernel hn _ (specialize_one_iff_dvd_prime b hb bij)

omit [CharZero O] in
theorem two_dvd_fourth {b : O} (hb : b^4=3) : 2 ∣ (1+b)^4 :=
  ⟨2+2*b+3*b^2+2*b^3,by linear_combination hb⟩

omit [CharZero O] in
theorem lambda_dvd {b l : O} (hb : b^4=3) (hl : l=2 ∨ l= -4) : l ∣ (1+b)^8 := by
  rw [show 8=4*2 by decide,pow_mul]
  rcases hl with rfl|rfl
  · exact (two_dvd_fourth hb).trans (dvd_pow_self _ (by decide : 2≠0))
  · rw [neg_dvd,show (4:O)=2^2 by ring]
    exact pow_dvd_pow_of_dvd (two_dvd_fourth hb) 2

variable [IsDomain O]

omit [CharZero O] in
private theorem drop_prime {b d x : O} (hp : Prime b) (hn : ¬b ∣ d)
    (hd : d ∣ b*x) : d ∣ x := by
  obtain ⟨u,hu⟩ := hd
  obtain ⟨y,hy⟩ := (hp.dvd_or_dvd (show b ∣ d*u from ⟨x,hu.symm⟩)).resolve_left hn
  exact ⟨y,mul_left_cancel₀ hp.ne_zero (by rw [hy] at hu; rw [hu]; ring)⟩

theorem prime_support {b l d e : O} (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) (hl : l=2 ∨ l= -4)
    (he : d*e=l*(-b*(1+b))^2) (hd : ¬ b ∣ d) :
    d ∣ (1+b)^10 := by
  obtain ⟨s,hs⟩ := lambda_dvd hb hl
  have h : d ∣ b*(b*(1+b)^10) := by
    refine ⟨e*s,?_⟩
    rw [← mul_assoc d e s,he,show 10=8+2 by decide,pow_add,hs]
    ring
  exact drop_prime (prime_three b hb bij) hd (drop_prime (prime_three b hb bij) hd h)

variable [DecompositionMonoid O]

theorem squarefree_class {b l d e : O} (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) (hl : l=2 ∨ l= -4)
    (he : d*e=l*(-b*(1+b))^2) (hd : ¬ b ∣ d) (hs : Squarefree d) :
    ∃ u : Oˣ, ∃ k : ℕ, (k=0 ∨ k=1) ∧ d=(u:O)*(1+b)^k := by
  have h := (hs.dvd_pow_iff_dvd (by decide : 10 ≠ 0)).mp (prime_support hb bij hl he hd)
  obtain ⟨z,hz⟩ := h
  rcases (prime_two b hb bij).irreducible.isUnit_or_isUnit hz with h1|h1
  · obtain ⟨u,hu⟩ := h1
    exact ⟨u,0,Or.inl rfl,by rw [pow_zero,mul_one,hu]⟩
  · obtain ⟨u,hu⟩ := h1
    refine ⟨u⁻¹,1,Or.inr rfl,?_⟩
    rw [pow_one,hz,← hu,mul_comm d,← mul_assoc,Units.inv_mul,one_mul]

theorem squarefree_unit_shape {b l d e : O} (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) (hl : l=2 ∨ l= -4)
    (he : d*e=l*(-b*(1+b))^2) (hd : ¬ b ∣ d) (hs : Squarefree d) :
    ∃ (s : O) (i j k : ℕ) (t : Oˣ), (s=1 ∨ s= -1) ∧
      (i=0 ∨ i=1) ∧ (j=0 ∨ j=1) ∧ (k=0 ∨ k=1) ∧
      d=s*(2+b^2)^i*(2+b+b^2+b^3)^j*(1+b)^k*(t:O)^2 := by
  obtain ⟨u,k,hk,hu⟩ := squarefree_class hb bij hl he hd hs
  obtain ⟨w,r,f,hr,hf,h⟩ := unit_class b hb bij.1 bij.2 u
  obtain ⟨i,hi,hi'⟩ : ∃ i : ℕ, (i=0 ∨ i=1) ∧ r=(2+b^2)^i := by
    rcases hr with rfl|rfl
    · exact ⟨0,Or.inl rfl,(pow_zero _).symm⟩
    · exact ⟨1,Or.inr rfl,(pow_one _).symm⟩
  obtain ⟨j,hj,hj'⟩ : ∃ j : ℕ, (j=0 ∨ j=1) ∧ f=(2+b+b^2+b^3)^j := by
    rcases hf with rfl|rfl
    · exact ⟨0,Or.inl rfl,(pow_zero _).symm⟩
    · exact ⟨1,Or.inr rfl,(pow_one _).symm⟩
  obtain ⟨s,hs',hw⟩ : ∃ s : O, (s=1 ∨ s= -1) ∧ (u:O)=s*r*f*w^2 := by
    rcases h with h|h
    · exact ⟨1,Or.inl rfl,by rw [one_mul,h]⟩
    · exact ⟨-1,Or.inr rfl,by rw [h]; ring⟩
  have hwu : IsUnit w := isUnit_of_dvd_unit
    (show w ∣ (u:O) by rw [hw]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _)
    u.isUnit
  obtain ⟨t,ht⟩ := hwu
  exact ⟨s,i,j,k,t,hs',hi,hj,hk,by rw [hu,hw,ht,hi',hj']; ring⟩

end FctCube8.QuarticDescent

end Bundled_FctQuarticPrimes

/- C5Descent -/
section Bundled_C5Descent

namespace FctCube8.C5.Descent

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem mod_three : ∀ d e u v : ZMod 3, d*e=2 →
    d*u^4-2*u^2*v^2+e*v^4=0 → u=0 ∧ v=0 := by
  decide +kernel

theorem no_beta {O : Type*} [CommRing O] [IsDomain O] {b : O} (hb : b≠0)
    (ρ : O →+* ZMod 3) (hρ : ∀ x, ρ x=0 ↔ b ∣ x)
    {l d e u v w : O} (hl : l=2 ∨ l= -4)
    (hd : ¬ b^2 ∣ d) (hde : d*e=l*(-b*(1+b))^2)
    (hw : w^2=d*u^4+l*(-b*(1+b))*u^2*v^2+e*v^4) (hp : ¬ b ∣ u ∨ ¬ b ∣ v) :
    ¬ b ∣ d := by
  rintro ⟨d',rfl⟩
  have hD : ρ d' ≠ 0 := by
    intro h
    apply hd
    rw [pow_two]
    exact mul_dvd_mul_left b ((hρ _).mp h)
  have h1 : d'*e=b*(l*(1+b)^2) := by
    apply mul_left_cancel₀ hb
    linear_combination hde
  have hB : ρ b=0 := (hρ _).mpr (dvd_refl _)
  have hE : ρ e=0 := by
    have h := congrArg ρ h1
    rw [map_mul,map_mul ρ b,hB,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hD
  obtain ⟨e',rfl⟩ := (hρ _).mp hE
  have h2 : d'*e'=l*(1+b)^2 := by
    apply mul_left_cancel₀ hb
    linear_combination h1
  let t := d'*u^4-l*(1+b)*u^2*v^2+e'*v^4
  have ht : w^2=b*t := by
    unfold t
    linear_combination hw
  have hW : ρ w=0 := by
    have h := congrArg ρ ht
    rw [map_pow,map_mul,hB,zero_mul] at h
    exact eq_zero_of_pow_eq_zero h
  obtain ⟨w',rfl⟩ := (hρ _).mp hW
  have hT : ρ t=0 := by
    apply (hρ _).mpr
    refine ⟨w'^2, ?_⟩
    apply mul_left_cancel₀ hb
    linear_combination -ht
  have hL : ρ l=2 := by
    rcases hl with hl|hl
    · rw [hl,map_ofNat]
    · rw [hl,map_neg,map_ofNat]; decide
  have hd'e' : ρ d'*ρ e'=2 := by
    rw [← map_mul,h2,map_mul,hL,map_pow,map_add,map_one,hB]; decide
  unfold t at hT
  simp only [map_add,map_mul,map_pow,map_sub,map_one,hB,hL,add_zero,mul_one] at hT
  obtain ⟨hu,hv⟩ := mod_three _ _ _ _ hd'e' hT
  exact hp.elim (fun h => h ((hρ _).mp hu)) (fun h => h ((hρ _).mp hv))

section Signs
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem positive_class {D d e u v w : K} (hD : D≠0) (hd : d≠0)
    (hde : d*e=2*D^2)
    (hw : w^2=d*u^4+2*D*u^2*v^2+e*v^4) (hp : u≠0 ∨ v≠0) :
    0 < d := by
  have h : d*w^2=(d*u^2+D*v^2)^2+(D*v^2)^2 := by
    linear_combination d*hw + v^4*hde
  have hpos : 0 < d*w^2 := by
    rw [h]
    by_cases hv : v=0
    · have hu := hp.resolve_right (not_not.mpr hv)
      rw [hv]; simp
      exact sq_pos_of_ne_zero (mul_ne_zero hd (pow_ne_zero 2 hu))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hD (pow_ne_zero 2 hv)))
  exact pos_of_mul_pos_left hpos (sq_nonneg _)

def eps (x : K) := 2+x^2
def eta (x : K) := 2+x+x^2+x^3

theorem eta_pos {x : K} (h : x^4=3) (hx : x< -1 ∨ 1<x) : 0 < eta x := by
  have he : (x-1)*eta x=x+1 := by
    unfold eta
    linear_combination h
  rcases hx with h'|h'
  · by_contra! hn
    have hd : 0 ≤ (x-1)*eta x := mul_nonneg_of_nonpos_of_nonpos (by linarith) hn
    linarith
  · exact pos_of_mul_pos_right (by rw [he]; linarith : 0 < (x-1)*eta x) (by linarith)

theorem both_signs {x s : K} (h : x^4=3) (hx : 1<x) (hs : s=1 ∨ s= -1)
    {i j k : ℕ} (hk : k=0 ∨ k=1)
    (hplus : 0 < s*eps x^i*eta x^j*(1+x)^k)
    (hminus : 0 < s*eps (-x)^i*eta (-x)^j*(1-x)^k) :
    s=1 ∧ k=0 := by
  have hp : 0 < eps x := by unfold eps; positivity
  have hn : 0 < eps (-x) := by unfold eps; positivity
  have hp' := eta_pos h (Or.inr hx)
  have hn' := eta_pos (x:= -x) (by rw [neg_pow,h]; norm_num) (Or.inl (by linarith))
  have hxp : 0 < 1+x := by linarith
  have hs' : s=1 := by
    rcases hs with hs|hs
    · exact hs
    · rw [hs,neg_one_mul,neg_mul,neg_mul] at hplus
      exact False.elim (not_lt_of_ge (neg_nonpos.mpr (by positivity)) hplus)
  refine ⟨hs', ?_⟩
  rcases hk with hk|hk
  · exact hk
  · rw [hk,pow_one,hs',one_mul] at hminus
    exact False.elim (not_lt_of_ge
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) hminus)

end Signs
end FctCube8.C5.Descent

end Bundled_C5Descent

/- FctQuarticHomogeneous -/
section Bundled_FctQuarticHomogeneous

namespace FctCube8.QuarticDescent
open FctCube8.QuarticReduce
open FctCube8.C5.Descent

variable {O : Type*} [CommRing O]

theorem specialize_injective {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (b : O) (hb : b^4=3) (bij : Function.Bijective (Raw.eval b))
    (r : R) (hr : r^4=3) : Function.Injective (specialize b hb bij r hr) := by
  intro u v huv
  obtain ⟨x,rfl⟩ := bij.2 u
  obtain ⟨y,rfl⟩ := bij.2 v
  rw [specialize_eval,specialize_eval] at huv
  exact congrArg _ (eval_injective hr huv)

theorem homogeneous_positive {b d e u v w : O} (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) {r : ℝ} (hr : r^4=3)
    (hde : d*e=2*(-b*(1+b))^2) (hw : w^2=d*u^4+2*(-b*(1+b))*u^2*v^2+e*v^4)
    (hp : IsCoprime u v) :
    0 < specialize b hb bij r hr d := by
  let σ := specialize b hb bij r hr
  have hD : -r*(1+r) ≠ 0 := by
    apply mul_ne_zero
    · intro h
      rw [neg_eq_zero.mp h] at hr
      norm_num at hr
    · intro h
      rw [show r= -1 by linarith only [h]] at hr
      norm_num at hr
  have hde' : σ d*σ e=2*(-r*(1+r))^2 := by
    simpa only [σ,map_mul,map_ofNat,map_pow,map_add,map_one,map_neg,specialize_b]
      using congrArg σ hde
  have hw' : σ w^2=σ d*σ u^4+2*(-r*(1+r))*σ u^2*σ v^2+σ e*σ v^4 := by
    simpa only [σ,map_mul,map_ofNat,map_pow,map_add,map_one,map_neg,specialize_b]
      using congrArg σ hw
  have hn : σ d ≠ 0 := by
    intro h
    rw [h,zero_mul] at hde'
    exact (mul_ne_zero (by norm_num : (2:ℝ)≠0) (pow_ne_zero 2 hD)) hde'.symm
  have hp' : σ u ≠ 0 ∨ σ v ≠ 0 := by
    by_cases hu : σ u=0
    · right
      intro hv
      obtain ⟨a,c,h⟩ := hp
      have ht := congrArg σ h
      rw [map_add,map_mul,map_mul,map_one,hu,hv,mul_zero,mul_zero,add_zero] at ht
      exact zero_ne_one ht
    · exact Or.inl hu
  exact positive_class hD hn hde' hw' hp'

def representative (b s : O) (i j k : ℕ) : O :=
  s*(2+b^2)^i*(2+b+b^2+b^3)^j*(1+b)^k

theorem representative_signs {b s e u v w : O} {i j k : ℕ} (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b))
    (hs : s=1 ∨ s= -1) (hk : k=0 ∨ k=1)
    (hde : representative b s i j k*e=2*(-b*(1+b))^2)
    (hw : w^2=representative b s i j k*u^4+2*(-b*(1+b))*u^2*v^2+e*v^4)
    (hp : IsCoprime u v) : s=1 ∧ k=0 := by
  let a : ℝ := Real.sqrt (Real.sqrt 3)
  have ha : a^4=3 := fourth_real
  have hna : (-a)^4=3 := by rw [neg_pow,ha]; norm_num
  have hpos : 1 < a := by
    have h0 : 0 ≤ a := Real.sqrt_nonneg _
    by_contra! h
    have hx := pow_le_pow_left₀ h0 h 4
    rw [ha,one_pow] at hx
    norm_num at hx
  let σ := specialize b hb bij a ha
  let τ := specialize b hb bij (-a) hna
  have hst : σ s=τ s := by rcases hs with rfl|rfl <;> simp
  have hs' : σ s=1 ∨ σ s= -1 := by rcases hs with rfl|rfl <;> simp
  have hp1 : 0 < σ s*eps a^i*eta a^j*(1+a)^k := by
    simpa only [representative,σ,eps,eta,map_mul,map_pow,map_add,map_ofNat,map_one,specialize_b]
      using homogeneous_positive hb bij ha hde hw hp
  have hp2 : 0 < σ s*eps (-a)^i*eta (-a)^j*(1-a)^k := by
    rw [hst]
    simpa only [representative,τ,eps,eta,map_mul,map_pow,map_add,map_ofNat,map_one,specialize_b,
      sub_eq_add_neg] using homogeneous_positive hb bij hna hde hw hp
  obtain ⟨h1,h2⟩ := both_signs ha hpos hs' hk hp1 hp2
  exact ⟨specialize_injective b hb bij a ha (h1.trans (map_one σ).symm),h2⟩

variable [IsDomain O] [CharZero O] [DecompositionMonoid O]

theorem normalize_homogeneous {b l d e u v w : O} (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) (hl : l=2 ∨ l= -4)
    (hde : d*e=l*(-b*(1+b))^2)
    (hw : w^2=d*u^4+l*(-b*(1+b))*u^2*v^2+e*v^4)
    (hp : IsCoprime u v) (hd : Squarefree d) :
    ∃ (s : O) (i j k : ℕ) (t : Oˣ),
      (s=1 ∨ s= -1) ∧ (i=0 ∨ i=1) ∧ (j=0 ∨ j=1) ∧ (k=0 ∨ k=1) ∧
      (l=2 → s=1 ∧ k=0) ∧
      d=representative b s i j k*(t:O)^2 ∧
      representative b s i j k*(e*(t:O)^2)=l*(-b*(1+b))^2 ∧
      (w*t)^2=representative b s i j k*(u*t)^4+l*(-b*(1+b))*(u*t)^2*v^2+(e*(t:O)^2)*v^4 ∧
      IsCoprime (u*(t:O)) v := by
  have pb := prime_three b hb bij
  have hn : ¬ b^2 ∣ d := by
    rw [sq]
    exact fun h => pb.not_isUnit (hd b h)
  have hpp : ¬ b ∣ u ∨ ¬ b ∣ v := by
    by_cases hu : b ∣ u
    · exact Or.inr fun hv => pb.not_isUnit (hp.isUnit_of_dvd' hu hv)
    · exact Or.inl hu
  have hbd := no_beta pb.ne_zero _ (specialize_zero_iff_dvd_prime b hb bij) hl hn hde hw hpp
  obtain ⟨s,i,j,k,t,hs,hi,hj,hk,ht⟩ := squarefree_unit_shape hb bij hl hde hbd hd
  change d=representative b s i j k*(t:O)^2 at ht
  have htp : IsCoprime (u*(t:O)) v := hp.mul_left
    ⟨((t⁻¹:Oˣ):O),0,by rw [zero_mul,add_zero,Units.inv_mul]⟩
  have hx : representative b s i j k*(e*(t:O)^2)=l*(-b*(1+b))^2 := by
    rw [← hde,ht]; ring
  have hw' : (w*t)^2=representative b s i j k*(u*t)^4+l*(-b*(1+b))*(u*t)^2*v^2+(e*(t:O)^2)*v^4 := by
    rw [mul_pow,hw,ht]
    ring
  refine ⟨s,i,j,k,t,hs,hi,hj,hk,?_,ht,hx,hw',htp⟩
  intro hl'
  rw [hl'] at hx hw'
  exact representative_signs hb bij hs hk hx hw' htp

end FctCube8.QuarticDescent

end Bundled_FctQuarticHomogeneous

/- C5DualRingBase -/
section Bundled_C5DualRingBase

namespace FctCube8.C5.DualFilter

instance : Zero Q := ⟨⟨0,0,0,0⟩⟩
instance : One Q := ⟨⟨1,0,0,0⟩⟩
instance : Add Q := ⟨add⟩
instance : Mul Q := ⟨mul⟩
instance : Neg Q := ⟨fun x => ⟨-x.a,-x.b,-x.c,-x.d⟩⟩

@[simp] theorem add_a (x y : Q) : (x+y).a=x.a+y.a := rfl
@[simp] theorem add_b (x y : Q) : (x+y).b=x.b+y.b := rfl
@[simp] theorem add_c (x y : Q) : (x+y).c=x.c+y.c := rfl
@[simp] theorem add_d (x y : Q) : (x+y).d=x.d+y.d := rfl
@[simp] theorem mul_a (x y : Q) : (x*y).a=x.a*y.a+3*(x.b*y.d+x.c*y.c+x.d*y.b) := rfl
@[simp] theorem mul_b (x y : Q) : (x*y).b=x.a*y.b+x.b*y.a+3*(x.c*y.d+x.d*y.c) := rfl
@[simp] theorem mul_c (x y : Q) : (x*y).c=x.a*y.c+x.b*y.b+x.c*y.a+3*x.d*y.d := rfl
@[simp] theorem mul_d (x y : Q) : (x*y).d=x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a := rfl
@[simp] theorem neg_a (x : Q) : (-x).a= -x.a := rfl
@[simp] theorem neg_b (x : Q) : (-x).b= -x.b := rfl
@[simp] theorem neg_c (x : Q) : (-x).c= -x.c := rfl
@[simp] theorem neg_d (x : Q) : (-x).d= -x.d := rfl
@[simp] theorem zero_a : (0:Q).a=0 := rfl
@[simp] theorem zero_b : (0:Q).b=0 := rfl
@[simp] theorem zero_c : (0:Q).c=0 := rfl
@[simp] theorem zero_d : (0:Q).d=0 := rfl
@[simp] theorem one_a : (1:Q).a=1 := rfl
@[simp] theorem one_b : (1:Q).b=0 := rfl
@[simp] theorem one_c : (1:Q).c=0 := rfl
@[simp] theorem one_d : (1:Q).d=0 := rfl

instance : CommRing Q :=
  { add_assoc _ _ _ := by apply Q.ext <;> simp <;> ring
    zero_add _ := by apply Q.ext <;> simp, add_zero _ := by apply Q.ext <;> simp, add_comm _ _ := by apply Q.ext <;> simp <;> ring
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel _ := by apply Q.ext <;> simp
    mul_assoc _ _ _ := by apply Q.ext <;> simp <;> ring
    one_mul _ := by apply Q.ext <;> simp
    mul_one _ := by apply Q.ext <;> simp
    zero_mul _ := by apply Q.ext <;> simp
    mul_zero _ := by apply Q.ext <;> simp
    left_distrib _ _ _ := by apply Q.ext <;> simp <;> ring
    right_distrib _ _ _ := by apply Q.ext <;> simp <;> ring
    mul_comm _ _ := by apply Q.ext <;> simp <;> ring }

def ofZ : Z →+* Q where
  toFun a := ⟨a,0,0,0⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := by apply Q.ext <;> simp
  map_add' _ _ := rfl

@[simp] theorem ofZ_a (z : Z) : (ofZ z).a=z := rfl
@[simp] theorem ofZ_b (z : Z) : (ofZ z).b=0 := rfl
@[simp] theorem ofZ_c (z : Z) : (ofZ z).c=0 := rfl
@[simp] theorem ofZ_d (z : Z) : (ofZ z).d=0 := rfl

def beta : Q := ⟨0,1,0,0⟩
def two : Z →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 16) (ZMod 2)
def res : Q →+* ZMod 2 where
  toFun x := two (x.a+x.b+x.c+x.d)
  map_zero' := by simp
  map_one' := by simp
  map_add' _ _ := by simp; ring
  map_mul' _ _ := by
    simp only [mul_a,mul_b,mul_c,mul_d,map_add,map_mul,map_ofNat]
    simp only [show (3:ZMod 2)=1 by decide,one_mul]
    ring

def qu (x : Q) : Z := x.a^2+3*x.c^2-6*x.b*x.d
def qv (x : Q) : Z := 2*x.a*x.c-x.b^2-3*x.d^2
def qnorm (x : Q) : Z := (qu x)^2-3*(qv x)^2
def adj (x : Q) : Q := mul ⟨x.a,-x.b,x.c,-x.d⟩ ⟨qu x,0,-qv x,0⟩

private theorem inverse_identity (x : Q) : x*adj x=ofZ (qnorm x) := by
  apply Q.ext <;> simp only [mul_a,mul_b,mul_c,mul_d,ofZ_a,ofZ_b,ofZ_c,ofZ_d] <;>
    dsimp only [adj,mul,qu,qv,qnorm] <;> ring

private theorem qnorm_reduce (x : Q) : two (qnorm x) = res x := by
  change two (qnorm x) = two (x.a+x.b+x.c+x.d)
  simp only [qnorm,qu,qv,map_sub,map_add,map_mul,map_pow,map_ofNat]
  generalize two x.a=a, two x.b=b, two x.c=c, two x.d=d
  revert a b c d
  decide

theorem isUnit_of_res_ne_zero (x : Q) (hx : res x ≠ 0) : IsUnit x := by
  have hn : two (qnorm x) ≠ 0 := by rwa [qnorm_reduce]
  have cv := ZMod.natCast_zmod_val (qnorm x)
  have h : ((qnorm x).val : ZMod 2) ≠ 0 := by
    rwa [← map_natCast two, cv]
  have hc : Nat.Coprime (qnorm x).val 16 := by
    have hb := ZMod.val_lt (qnorm x)
    generalize (qnorm x).val = n at hb h ⊢
    interval_cases n <;> first | decide | exact (h (by decide)).elim
  have hh := (ZMod.isUnit_iff_coprime (qnorm x).val 16).mpr hc
  rw [cv] at hh
  have hh' := hh.map ofZ
  rw [← inverse_identity x] at hh'
  exact isUnit_of_mul_isUnit_left hh'

theorem unit_of_coprime (u v : Q) (h : IsCoprime u v) : IsUnit u ∨ IsUnit v := by
  obtain ⟨a,b,h⟩ := h
  by_cases hu : res u = 0
  · right
    apply isUnit_of_res_ne_zero
    intro hv
    have hc := congrArg res h
    simp [hu,hv] at hc
  · exact Or.inl (isUnit_of_res_ne_zero u hu)

end FctCube8.C5.DualFilter

end Bundled_C5DualRingBase

/- C5DualNormalize -/
section Bundled_C5DualNormalize

namespace FctCube8.C5.DualFilter

private theorem sq_eq (x : Q) : sq x = x^2 := (pow_two x).symm
private theorem target_eq (d e t : Q) : target d e (sq t) = d+A*t^2+e*(t^2)^2 := by
  simp only [target,sq,pow_two]
  rfl

private theorem cover_first {R : Type*} [CommRing R] (d e A v w U Uinv : R)
    (hu : U*Uinv=1) (h : w^2=d*U^4+A*U^2*v^2+e*v^4) :
    (w*Uinv^2)^2=d+A*(v*Uinv)^2+e*((v*Uinv)^2)^2 := by
  have hI : U^4*Uinv^4=1 := by rw [←mul_pow,hu,one_pow]
  have hI2 : U^2*Uinv^2=1 := by rw [←mul_pow,hu,one_pow]
  rw [mul_pow,←pow_mul,h]
  linear_combination d*hI+A*v^2*Uinv^2*hI2

private theorem cover_second {R : Type*} [CommRing R] (d e A u w V Vinv : R)
    (hv : V*Vinv=1) (h : w^2=d*u^4+A*u^2*V^2+e*V^4) :
    (w*Vinv^2)^2=e+A*(u*Vinv)^2+d*((u*Vinv)^2)^2 :=
  cover_first e d A u w V Vinv hv (by rw [h]; ring)

theorem fastCheck_of_homogeneous {d e u v w : Q} (h : IsCoprime u v)
    (he : w^2=d*u^4+A*u^2*v^2+e*v^4) : fastCheck d e=true := by
  rcases unit_of_coprime u v h with ⟨U,rfl⟩|⟨V,rfl⟩
  · have h₁ := cover_first d e A v w (U:Q) ((U⁻¹:Qˣ):Q) (Units.mul_inv _) he
    have h₂ : sq (w*((U⁻¹:Qˣ):Q)^2)=target d e (sq (v*((U⁻¹:Qˣ):Q))) := by
      rw [target_eq, sq_eq]
      exact h₁
    exact @fastCheck_sound d e _ _ (.inl h₂)
  · have h₁ := cover_second d e A u w (V:Q) ((V⁻¹:Qˣ):Q) (Units.mul_inv _) he
    have h₂ : sq (w*((V⁻¹:Qˣ):Q)^2)=target e d (sq (u*((V⁻¹:Qˣ):Q))) := by
      rw [target_eq, sq_eq]
      exact h₁
    exact @fastCheck_sound d e _ _ (.inr h₂)

end FctCube8.C5.DualFilter

end Bundled_C5DualNormalize

/- C5DualBridge -/
section Bundled_C5DualBridge

namespace FctCube8.C5.DualFilter
open QuarticReduce QuarticDescent

theorem beta_four : beta^4 = (3:Q) := by decide
theorem A_eq : (-4:Q)*(-beta*(1+beta)) = A := by decide

variable {O : Type*} [CommRing O] [IsDomain O] [CharZero O]

def dualB : Raw := .mk (-12) 0 (-4) (-8)

theorem dualB_eval (b : O) (hb : b^4=3) :
    Raw.eval b dualB = (-4:O)*(-b*(1+b))^2 := by
  simp [dualB,Raw.eval]
  linear_combination 4*hb

theorem reject_cover {b : O} (hb : b^4=3) (bij : Function.Bijective (Raw.eval b))
    {d e : Raw} (hprod : d.mul e = dualB)
    (hbad : fastCheck (Raw.eval beta d) (Raw.eval beta e) = false)
    {e' u v w : O}
    (hp : IsCoprime u v)
    (hde : Raw.eval b d * e'=(-4:O)*(-b*(1+b))^2)
    (hw : w^2=Raw.eval b d*u^4+(-4:O)*(-b*(1+b))*u^2*v^2+e'*v^4) : False := by
  let ρ := specialize b hb bij beta beta_four
  have hb0 : b≠0 := by intro h; rw [h,zero_pow (by decide)] at hb; norm_num at hb
  have hb1 : 1+b≠0 := by
    intro h
    have hh : b= -1 := by linear_combination h
    rw [hh] at hb
    norm_num at hb
  have hd : Raw.eval b d ≠ 0 := by
    intro h
    rw [h,zero_mul] at hde
    exact (mul_ne_zero (by norm_num : (-4:O)≠0)
      (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr hb0) hb1))) hde.symm
  have he : e'=Raw.eval b e := by
    apply mul_left_cancel₀ hd
    rw [hde,←Raw.eval_mul b hb,hprod,dualB_eval b hb]
  have hw' : (ρ w)^2=Raw.eval beta d*(ρ u)^4+A*(ρ u)^2*(ρ v)^2+
      Raw.eval beta e*(ρ v)^4 := by
    rw [he] at hw
    simpa only [ρ,map_pow,map_add,map_mul,map_neg,map_ofNat,map_one,specialize_b,specialize_eval,A_eq]
      using congrArg ρ hw
  exact Bool.false_ne_true ((hbad.symm).trans (fastCheck_of_homogeneous (hp.map ρ) hw'))

end FctCube8.C5.DualFilter

end Bundled_C5DualBridge

/- C5DualClassification -/
section Bundled_C5DualClassification

namespace FctCube8.C5.DualFilter
open QuarticReduce QuarticDescent
variable {O : Type*} [CommRing O] [IsDomain O] [CharZero O]

set_option maxHeartbeats 1500000 in
theorem dual_of_normalized {b s e u v w : O} {i j k : ℕ} (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) (hp : IsCoprime u v)
    (hs : s=1 ∨ s= -1) (hi : i=0 ∨ i=1) (hj : j=0 ∨ j=1) (hk : k=0 ∨ k=1)
    (hde : representative b s i j k*e=(-4:O)*(-b*(1+b))^2)
    (hw : w^2=representative b s i j k*u^4+(-4:O)*(-b*(1+b))*u^2*v^2+e*v^4) :
    j=0 ∧ k=0 := by
  rcases hs with rfl|rfl <;> rcases hi with rfl|rfl <;>
    rcases hj with rfl|rfl <;> rcases hk with rfl|rfl
  · exact ⟨rfl,rfl⟩
  · exfalso
    let d : Raw := .mk 1 1 0 0
    let en : Raw := .mk 0 0 (-4) (-4)
    have hd : representative b (1) 0 0 1 = Raw.eval b d := by
      simp [representative,Raw.eval,d]
    rw [hd] at hde hw
    have red1 : Raw.eval beta d = ⟨1,1,0,0⟩ := by decide
    have red2 : Raw.eval beta en = ⟨0,0,12,12⟩ := by decide
    apply reject_cover hb bij (d:=d) (e:=en) (by rfl) _ hp hde hw
    rw [red1, red2]
    exact reject_8
  · exfalso
    let d : Raw := .mk 2 1 1 1
    let en : Raw := .mk (-12) 0 4 0
    have hd : representative b (1) 0 1 0 = Raw.eval b d := by
      simp [representative,Raw.eval,d]
    rw [hd] at hde hw
    have red1 : Raw.eval beta d = ⟨2,1,1,1⟩ := by decide
    have red2 : Raw.eval beta en = ⟨4,0,4,0⟩ := by decide
    apply reject_cover hb bij (d:=d) (e:=en) (by rfl) _ hp hde hw
    rw [red1, red2]
    exact reject_4
  · exfalso
    let d : Raw := .mk 5 3 2 2
    let en : Raw := .mk 0 0 4 (-4)
    have hd : representative b (1) 0 1 1 = Raw.eval b d := by
      simp [representative,Raw.eval,d]
      linear_combination (1)*hb
    rw [hd] at hde hw
    have red1 : Raw.eval beta d = ⟨5,3,2,2⟩ := by decide
    have red2 : Raw.eval beta en = ⟨0,0,4,12⟩ := by decide
    apply reject_cover hb bij (d:=d) (e:=en) (by rfl) _ hp hde hw
    rw [red1, red2]
    exact reject_12
  · exact ⟨rfl,rfl⟩
  · exfalso
    let d : Raw := .mk 2 2 1 1
    let en : Raw := .mk 12 12 (-8) (-8)
    have hd : representative b (1) 1 0 1 = Raw.eval b d := by
      simp [representative,Raw.eval,d]
      ring
    rw [hd] at hde hw
    have red1 : Raw.eval beta d = ⟨2,2,1,1⟩ := by decide
    have red2 : Raw.eval beta en = ⟨12,12,8,8⟩ := by decide
    apply reject_cover hb bij (d:=d) (e:=en) (by rfl) _ hp hde hw
    rw [red1, red2]
    exact reject_10
  · exfalso
    let d : Raw := .mk 7 5 4 3
    let en : Raw := .mk (-36) 0 20 0
    have hd : representative b (1) 1 1 0 = Raw.eval b d := by
      simp [representative,Raw.eval,d]
      linear_combination (b + 1)*hb
    rw [hd] at hde hw
    have red1 : Raw.eval beta d = ⟨7,5,4,3⟩ := by decide
    have red2 : Raw.eval beta en = ⟨12,0,4,0⟩ := by decide
    apply reject_cover hb bij (d:=d) (e:=en) (by rfl) _ hp hde hw
    rw [red1, red2]
    exact reject_6
  · exfalso
    let d : Raw := .mk 16 12 9 7
    let en : Raw := .mk (-12) 12 8 (-8)
    have hd : representative b (1) 1 1 1 = Raw.eval b d := by
      simp [representative,Raw.eval,d]
      linear_combination (b^2 + 2*b + 4)*hb
    rw [hd] at hde hw
    have red1 : Raw.eval beta d = ⟨0,12,9,7⟩ := by decide
    have red2 : Raw.eval beta en = ⟨4,12,8,8⟩ := by decide
    apply reject_cover hb bij (d:=d) (e:=en) (by rfl) _ hp hde hw
    rw [red1, red2]
    exact reject_14
  · exact ⟨rfl,rfl⟩
  · exfalso
    let d : Raw := .mk (-1) (-1) 0 0
    let en : Raw := .mk 0 0 4 4
    have hd : representative b (-1) 0 0 1 = Raw.eval b d := by
      simp [representative,Raw.eval,d]
      ring
    rw [hd] at hde hw
    have red1 : Raw.eval beta d = ⟨15,15,0,0⟩ := by decide
    have red2 : Raw.eval beta en = ⟨0,0,4,4⟩ := by decide
    apply reject_cover hb bij (d:=d) (e:=en) (by rfl) _ hp hde hw
    rw [red1, red2]
    exact reject_9
  · exfalso
    let d : Raw := .mk (-2) (-1) (-1) (-1)
    let en : Raw := .mk 12 0 (-4) 0
    have hd : representative b (-1) 0 1 0 = Raw.eval b d := by
      simp [representative,Raw.eval,d]
      ring
    rw [hd] at hde hw
    have red1 : Raw.eval beta d = ⟨14,15,15,15⟩ := by decide
    have red2 : Raw.eval beta en = ⟨12,0,12,0⟩ := by decide
    apply reject_cover hb bij (d:=d) (e:=en) (by rfl) _ hp hde hw
    rw [red1, red2]
    exact reject_5
  · exfalso
    let d : Raw := .mk (-5) (-3) (-2) (-2)
    let en : Raw := .mk 0 0 (-4) 4
    have hd : representative b (-1) 0 1 1 = Raw.eval b d := by
      simp [representative,Raw.eval,d]
      linear_combination (-1)*hb
    rw [hd] at hde hw
    have red1 : Raw.eval beta d = ⟨11,13,14,14⟩ := by decide
    have red2 : Raw.eval beta en = ⟨0,0,12,4⟩ := by decide
    apply reject_cover hb bij (d:=d) (e:=en) (by rfl) _ hp hde hw
    rw [red1, red2]
    exact reject_13
  · exact ⟨rfl,rfl⟩
  · exfalso
    let d : Raw := .mk (-2) (-2) (-1) (-1)
    let en : Raw := .mk (-12) (-12) 8 8
    have hd : representative b (-1) 1 0 1 = Raw.eval b d := by
      simp [representative,Raw.eval,d]
      ring
    rw [hd] at hde hw
    have red1 : Raw.eval beta d = ⟨14,14,15,15⟩ := by decide
    have red2 : Raw.eval beta en = ⟨4,4,8,8⟩ := by decide
    apply reject_cover hb bij (d:=d) (e:=en) (by rfl) _ hp hde hw
    rw [red1, red2]
    exact reject_11
  · exfalso
    let d : Raw := .mk (-7) (-5) (-4) (-3)
    let en : Raw := .mk 36 0 (-20) 0
    have hd : representative b (-1) 1 1 0 = Raw.eval b d := by
      simp [representative,Raw.eval,d]
      linear_combination (-b - 1)*hb
    rw [hd] at hde hw
    have red1 : Raw.eval beta d = ⟨9,11,12,13⟩ := by decide
    have red2 : Raw.eval beta en = ⟨4,0,12,0⟩ := by decide
    apply reject_cover hb bij (d:=d) (e:=en) (by rfl) _ hp hde hw
    rw [red1, red2]
    exact reject_7
  · exfalso
    let d : Raw := .mk (-16) (-12) (-9) (-7)
    let en : Raw := .mk 12 (-12) (-8) 8
    have hd : representative b (-1) 1 1 1 = Raw.eval b d := by
      simp [representative,Raw.eval,d]
      linear_combination (-b^2 - 2*b - 4)*hb
    rw [hd] at hde hw
    have red1 : Raw.eval beta d = ⟨0,4,7,9⟩ := by decide
    have red2 : Raw.eval beta en = ⟨12,4,8,8⟩ := by decide
    apply reject_cover hb bij (d:=d) (e:=en) (by rfl) _ hp hde hw
    rw [red1, red2]
    exact reject_15

end FctCube8.C5.DualFilter

end Bundled_C5DualClassification

/- FctQuarticFraction -/
section Bundled_FctQuarticFraction

namespace FctCube8.QuarticDescent

variable {O K : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    [Field K] [Algebra O K] [IsFractionRing O K]

theorem reduced_pair (O : Type*) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    [Algebra O K] [IsFractionRing O K] (x : K) :
    ∃ A B : O, IsCoprime A B ∧ B ≠ 0 ∧ x*algebraMap O K B=algebraMap O K A := by
  refine ⟨IsFractionRing.num O x,IsFractionRing.den O x,
    (IsFractionRing.num_den_reduced O x).isCoprime,?_,?_⟩
  · exact mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den O x).2
  · exact IsFractionRing.num_mul_den_eq_num_iff_eq.mpr rfl

theorem fraction_integral_square {t : O} {z : K} (h : z^2=algebraMap O K t) :
    ∃ w : O, w^2=t ∧ algebraMap O K w=z := by
  obtain ⟨A,B,hcop,hB,hz⟩ := reduced_pair O z
  have hB' : algebraMap O K B ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hB
  have hA : A^2=t*B^2 := by
    apply IsFractionRing.injective O K
    rw [map_pow,map_mul,map_pow,← hz,mul_pow,h]
  have hunit : IsUnit B := hcop.symm.pow_right.isUnit_of_dvd
    (show B ∣ A^2 by rw [hA]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _)
  obtain ⟨w,hw⟩ := (show B ∣ A from hunit.dvd)
  have hw' : algebraMap O K w = z := by
    rw [hw,map_mul,mul_comm] at hz
    exact mul_left_cancel₀ hB' hz.symm
  refine ⟨w,?_,hw'⟩
  apply IsFractionRing.injective O K
  rw [map_pow,hw',h]

omit [IsPrincipalIdealRing O] in
theorem support_squarefree [DecompositionMonoid O] {A B a c d r w : O}
    (hAB : IsCoprime A B) (hd : Squarefree d) (hd0 : d≠0) (hr : r^2*d=A*B)
    (hw : w^2=d*(A^2+a*A*B+c*B^2)) : d ∣ c := by
  have hwd : d ∣ w := (hd.dvd_pow_iff_dvd (by decide : 2≠0)).mp ⟨_,hw⟩
  obtain ⟨h,hh⟩ := hwd
  have hT : d ∣ A^2+a*A*B+c*B^2 := by
    refine ⟨h^2,?_⟩
    apply mul_left_cancel₀ hd0
    rw [← hw,hh]
    ring
  have hTB : IsCoprime (A^2+a*A*B+c*B^2) B := by
    rw [show A^2+a*A*B+c*B^2=A^2+B*(a*A+c*B) by ring]
    exact hAB.pow_left.add_mul_left_left _
  have hdB : IsCoprime d B := hTB.of_isCoprime_of_dvd_left hT
  have hdA := hdB.dvd_of_dvd_mul_right (show d ∣ A*B by rw [← hr]; exact dvd_mul_left _ _)
  have hdA2 : d ∣ A^2 := hdA.trans (dvd_pow_self _ (by decide : 2≠0))
  have hda : d ∣ a*A*B := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdA a) _
  exact hdB.pow_right.dvd_of_dvd_mul_right ((dvd_add_right (dvd_add hdA2 hda)).mp hT)

theorem point_squareclass (a c : O) {x y : K} (hx : x≠0)
    (hy : y^2=x^3+algebraMap O K a*x^2+algebraMap O K c*x) :
    ∃ (d e : O) (r : K), Squarefree d ∧ d*e=c ∧ x=algebraMap O K d*r^2 := by
  let f := algebraMap O K
  have hf := IsFractionRing.injective O K
  obtain ⟨A,B,hAB,hB,hx'⟩ := reduced_pair O x
  have hB' : f B ≠ 0 := (map_ne_zero_iff _ hf).mpr hB
  have hA : A ≠ 0 := by
    intro h0
    rw [h0,map_zero] at hx'
    exact mul_ne_zero hx hB' hx'
  obtain ⟨r,d,hr,hd⟩ := exists_sq_mul_squarefree (A*B)
  have h0 : r^2*d≠0 := hr.symm ▸ mul_ne_zero hA hB
  have hd0 : d≠0 := right_ne_zero_of_mul h0
  have hr0 : r≠0 := by intro h; rw [h] at h0; simp at h0
  have hr' : f r ≠ 0 := (map_ne_zero_iff _ hf).mpr hr0
  have ht : (y*(f B)^2/f r)^2 = f (d*(A^2+a*A*B+c*B^2)) := by
    rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 2 hr')).mpr
    calc
      _ = f ((A*B)*(A^2+a*A*B+c*B^2)) := by
        change x*f B=f A at hx'
        simp only [map_add,map_mul,map_pow,← hx']
        change y^2=x^3+f a*x^2+f c*x at hy
        linear_combination (f B)^4*hy
      _ = _ := by rw [← hr]; simp only [map_mul,map_pow]; ring
  obtain ⟨w,hw,_⟩ := fraction_integral_square ht
  obtain ⟨e,he⟩ := support_squarefree hAB hd hd0 hr hw
  refine ⟨d,e,f r/f B,hd,he.symm,?_⟩
  rw [div_pow,← mul_div_assoc]
  apply (eq_div_iff (pow_ne_zero 2 hB')).mpr
  have hs := congrArg f hr
  change x*f B=f A at hx'
  simp only [map_mul,map_pow,← hx'] at hs
  change x*(f B)^2=f d*(f r)^2
  linear_combination -hs

theorem fraction_curve_descent (a c : O) {x y : K} (hx : x≠0)
    (hy : y^2=x^3+algebraMap O K a*x^2+algebraMap O K c*x) :
    ∃ d e u v w : O, Squarefree d ∧ d*e=c ∧ IsCoprime u v ∧ v≠0 ∧ u≠0 ∧
      x=algebraMap O K d*(algebraMap O K u/algebraMap O K v)^2 ∧
      w^2=d*u^4+a*u^2*v^2+e*v^4 := by
  let f := algebraMap O K
  obtain ⟨d,e,r,hd,hde,hx'⟩ := point_squareclass a c hx hy
  obtain ⟨u,v,hp,hv,hr⟩ := reduced_pair O r
  have hv' : f v ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr hv
  have hr' : r=f u/f v := (eq_div_iff hv').mpr hr
  have hu : u≠0 := by
    intro h
    rw [hr',h,map_zero,zero_div] at hx'
    exact hx (by simpa using hx')
  have hxv : x*(f v)^2=f d*(f u)^2 := by
    rw [hx',← show r*f v=f u from hr,mul_pow,mul_assoc]
  have hy' : y^2=x^3+f a*x^2+f d*f e*x := by
    rw [← hde,map_mul] at hy
    exact hy
  have ht : (y/x*f u*f v)^2=f (d*u^4+a*u^2*v^2+e*v^4) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    rw [← mul_pow,show x*(y/x*f u*f v)=y*f u*f v by field_simp]
    simp only [map_add,map_mul,map_pow]
    linear_combination (f u)^2*(f v)^2*hy'+x*(x*(f u)^2-f e*(f v)^2)*hxv
  obtain ⟨w,hw,_⟩ := fraction_integral_square ht
  exact ⟨d,e,u,v,w,hd,hde,hp,hv,hu,hx'.trans (by rw [hr']),hw⟩

end FctCube8.QuarticDescent

end Bundled_FctQuarticFraction

/- FctQuarticPoint -/
section Bundled_FctQuarticPoint

namespace FctCube8.QuarticDescent
open FctCube8.QuarticReduce

variable {O K : Type*} [CommRing O] [IsDomain O] [CharZero O] [IsPrincipalIdealRing O]
    [Field K] [Algebra O K] [IsFractionRing O K]

theorem normalized_curve_descent {b l : O} (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) (hl : l=2 ∨ l= -4)
    {x y : K} (hx : x≠0)
    (hy : y^2=x^3+algebraMap O K (l*(-b*(1+b)))*x^2+algebraMap O K (l*(-b*(1+b))^2)*x) :
    ∃ (s : O) (i j k : ℕ) (e u v w : O),
      (s=1 ∨ s= -1) ∧ (i=0 ∨ i=1) ∧ (j=0 ∨ j=1) ∧ (k=0 ∨ k=1) ∧
      (l=2 → s=1 ∧ k=0) ∧
      representative b s i j k*e=l*(-b*(1+b))^2 ∧
      w^2=representative b s i j k*u^4+l*(-b*(1+b))*u^2*v^2+e*v^4 ∧
      IsCoprime u v ∧ v≠0 ∧ u≠0 ∧
      x=algebraMap O K (representative b s i j k)*(algebraMap O K u/algebraMap O K v)^2 := by
  obtain ⟨d,e,u,v,w,hd,hde,hp,hv,hu,hr,hw⟩ := fraction_curve_descent _ _ hx hy
  obtain ⟨s,i,j,k,t,hs,hi,hj,hk,h2,ht,hn,hq,hp'⟩ :=
    normalize_homogeneous hb bij hl hde hw hp hd
  refine ⟨s,i,j,k,e*(t:O)^2,u*t,v,w*t,hs,hi,hj,hk,h2,hn,hq,hp',hv,
    mul_ne_zero hu t.ne_zero,?_⟩
  rw [hr,ht,map_mul,map_pow,map_mul,div_pow,div_pow]
  ring

theorem primal_squareclass {b : O} (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b))
    {x y : K} (hx : x≠0)
    (hy : y^2=x^3+algebraMap O K (2*(-b*(1+b)))*x^2+algebraMap O K (2*(-b*(1+b))^2)*x) :
    ∃ (i j : ℕ) (z : K), (i=0 ∨ i=1) ∧ (j=0 ∨ j=1) ∧
      x=algebraMap O K ((2+b^2)^i*(2+b+b^2+b^3)^j)*z^2 := by
  obtain ⟨s,i,j,k,e,u,v,w,_,hi,hj,_,h2,_,_,_,_,_,he⟩ :=
    normalized_curve_descent hb bij (Or.inl rfl) hx hy
  obtain ⟨rfl,rfl⟩ := h2 rfl
  refine ⟨i,j,algebraMap O K u/algebraMap O K v,hi,hj,?_⟩
  simpa only [representative,one_mul,pow_zero,mul_one] using he

end FctCube8.QuarticDescent

end Bundled_FctQuarticPoint

/- C5DualPoint -/
section Bundled_C5DualPoint

namespace FctCube8.C5.DualFilter
open QuarticReduce QuarticDescent
variable {O K : Type*} [CommRing O] [IsDomain O] [CharZero O] [IsPrincipalIdealRing O]
    [Field K] [Algebra O K] [IsFractionRing O K]

theorem dual_squareclass {b : O} (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b))
    {x y : K} (hx : x≠0)
    (hy : y^2=x^3+algebraMap O K ((-4:O)*(-b*(1+b)))*x^2+
      algebraMap O K ((-4:O)*(-b*(1+b))^2)*x) :
    ∃ (s : O) (i : ℕ) (z : K), (s=1 ∨ s= -1) ∧ (i=0 ∨ i=1) ∧
      x=algebraMap O K (s*(2+b^2)^i)*z^2 := by
  obtain ⟨s,i,j,k,e,u,v,w,hs,hi,hj,hk,_,hde,hw,hp,_,_,he⟩ :=
    normalized_curve_descent hb bij (Or.inr rfl) hx hy
  obtain ⟨rfl,rfl⟩ := dual_of_normalized hb bij hp hs hi hj hk hde hw
  refine ⟨s,i,algebraMap O K u/algebraMap O K v,hs,hi,?_⟩
  simpa only [representative,pow_zero,mul_one] using he

end FctCube8.C5.DualFilter

end Bundled_C5DualPoint

/- FctSquareClass -/
section Bundled_FctSquareClass

noncomputable section
namespace FctCube8.Kummer
open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] {a b : K}

def curve (a b : K) : Affine K := ⟨0,a,0,b,0⟩

theorem eqn {x y : K} : (curve a b).Equation x y ↔ y^2=x^3+a*x^2+b*x := by
  simp [curve,equation_iff]

variable [DecidableEq K]

def val : (curve a b).Point → K
  | .zero => 1
  | .some x _ _ => if x=0 then b else x

@[simp] theorem val_zero : val (0 : (curve a b).Point) = 1 := rfl

@[simp] theorem val_some {x y : K} {h : (curve a b).Nonsingular x y} :
    val (.some x y h) = if x=0 then b else x := rfl

theorem val_ne_zero (hb : b≠0) (P : (curve a b).Point) : val P≠0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y h =>
    rw [val_some]
    split
    · exact hb
    · assumption

private theorem triple (hb : b≠0) {x y z n l : K}
    (hc : x*y*z=n^2) (hd : x*y+x*z+y*z=b-2*l*n) :
    ∃ r : K, (if x=0 then b else x)*(if y=0 then b else y)*
      (if z=0 then b else z)=r^2 := by
  by_cases hx : x=0
  · subst x
    have hn : n=0 := by simpa using hc.symm
    have h : y*z=b := by simpa [hn] using hd
    obtain ⟨hy,hz⟩ := mul_ne_zero_iff.mp (h.symm ▸ hb : y*z≠0)
    exact ⟨b, by simp [hy,hz,mul_assoc,h,pow_two]⟩
  by_cases hy : y=0
  · subst y
    have hn : n=0 := by simpa using hc.symm
    have h : x*z=b := by simpa [hn] using hd
    have hz := (mul_ne_zero_iff.mp (h.symm ▸ hb : x*z≠0)).2
    exact ⟨b, by simp [hx,hz, mul_comm x b,mul_assoc,h,pow_two]⟩
  by_cases hz : z=0
  · subst z
    have hn : n=0 := by simpa using hc.symm
    have h : x*y=b := by simpa [hn] using hd
    exact ⟨b, by simp [hx,hy,h,pow_two]⟩
  exact ⟨n, by simp [hx,hy,hz,hc]⟩

theorem chord (hb : b≠0) (P Q : (curve a b).Point) :
    ∃ r : K, val P * val Q * val (P+Q) = r^2 := by
  cases P with
  | zero =>
    rw [← Point.zero_def,zero_add,val_zero,one_mul]
    exact ⟨val Q, (pow_two _).symm⟩
  | some x u h =>
    cases Q with
    | zero =>
      rw [← Point.zero_def,add_zero,val_zero,mul_one]
      exact ⟨_, (pow_two _).symm⟩
    | some y v g =>
      by_cases hv : x=y ∧ u=(curve a b).negY y v
      · rw [Point.add_of_Y_eq hv.1 hv.2,val_zero,mul_one,val_some,val_some,hv.1]
        exact ⟨_, (pow_two _).symm⟩
      rw [Point.add_some hv,val_some,val_some,val_some]
      have hc := addPolynomial_slope h.1 g.1 hv
      rw [addPolynomial_eq,neg_inj,Cubic.prod_X_sub_C_eq,Cubic.toPoly_injective] at hc
      let l := (curve a b).slope x y u v
      let z := (curve a b).addX x y l
      have h₀ := congrArg Cubic.d hc
      have h₁ := congrArg Cubic.c hc
      change -x^2*l^2+(2*x*u+0*x)*l-(u^2+0*u-0)= -(x*y*z) at h₀
      change 2*x*l^2+(0*x-2*u-0)*l+(-0*u+b)= x*y+x*z+y*z at h₁
      apply triple hb (n:=u-l*x) (l:=l)
      · linear_combination h₀
      · linear_combination -h₁

end FctCube8.Kummer

end
end Bundled_FctSquareClass

/- FctKummer -/
section Bundled_FctKummer

noncomputable section
namespace FctCube8.Kummer
open WeierstrassCurve WeierstrassCurve.Affine

abbrev squares (K : Type*) [Field K] : Subgroup Kˣ :=
  (powMonoidHom (α:=Kˣ) 2).range
abbrev classes (K : Type*) [Field K] := Kˣ ⧸ squares K

variable {K : Type*} [Field K] {a b : K}

def sc (x : Kˣ) : classes K := QuotientGroup.mk' (squares K) x

theorem sc_one (x : Kˣ) : sc x = 1 ↔ ∃ r : K, (x:K) = r^2 := by
  rw [sc,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff,squares,MonoidHom.mem_range]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u,?_⟩
    rw [← hu,powMonoidHom_apply,Units.val_pow_eq_pow_val]
  · rintro ⟨r,hr⟩
    have h : r≠0 := by
      intro he
      apply x.ne_zero
      simp [he] at hr
    refine ⟨Units.mk0 r h,Units.ext ?_⟩
    rw [powMonoidHom_apply,Units.val_pow_eq_pow_val]
    exact hr.symm

theorem sc_eq (x y : Kˣ) : sc x = sc y ↔ ∃ r : K, (x:K) = (y:K)*r^2 := by
  rw [eq_comm,sc,sc,QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,QuotientGroup.eq,
    squares,MonoidHom.mem_range]
  constructor
  · rintro ⟨u,hu⟩
    have hm := inv_mul_eq_iff_eq_mul.mp hu.symm
    refine ⟨u,?_⟩
    rw [hm,Units.val_mul,powMonoidHom_apply,Units.val_pow_eq_pow_val]
  · rintro ⟨r,hr⟩
    have h : r≠0 := by
      intro he
      apply x.ne_zero
      simp [he] at hr
    refine ⟨Units.mk0 r h, Eq.symm (inv_mul_eq_iff_eq_mul.mpr (Units.ext ?_))⟩
    rw [Units.val_mul,powMonoidHom_apply,Units.val_pow_eq_pow_val]
    exact hr

theorem sc_mul (x y : Kˣ) : sc (x*y) = sc x * sc y :=
  map_mul (QuotientGroup.mk' (squares K)) x y

theorem sc_sq (x : Kˣ) : sc x * sc x = 1 := by
  rw [← sc_mul, sc_one]
  exact ⟨x, (pow_two _).symm⟩

variable [DecidableEq K]

def unitX (hb : b≠0) (P : (curve a b).Point) : Kˣ :=
  Units.mk0 (val P) (val_ne_zero hb P)

private theorem self_square_cancel {G : Type*} [Group G] {x y : G}
    (hxy : x*y=1) (hy : y*y=1) : y=x := mul_right_cancel (hy.trans hxy.symm)

theorem sc_add (hb : b≠0) (P Q : (curve a b).Point) :
    sc (unitX hb (P+Q)) = sc (unitX hb P) * sc (unitX hb Q) := by
  have ht : sc (unitX hb P) * sc (unitX hb Q) * sc (unitX hb (P+Q)) = 1 := by
    rw [← sc_mul,← sc_mul,sc_one]
    exact chord hb P Q
  exact self_square_cancel (G:=classes K) (x:=sc (unitX hb P) * sc (unitX hb Q))
    (y:=sc (unitX hb (P+Q))) ht (sc_sq _)

def alpha (a : K) (hb : b≠0) : (curve a b).Point →+ Additive (classes K) where
  toFun P := Additive.ofMul (sc (unitX hb P))
  map_zero' := by
    change sc (unitX hb (0 : (curve a b).Point)) = 1
    exact (sc_one _).mpr ⟨1,(one_pow 2).symm⟩
  map_add' P Q := sc_add hb P Q

theorem alpha_eq_zero_iff (hb : b≠0) (P : (curve a b).Point) :
    alpha a hb P = 0 ↔ ∃ r : K, val P = r^2 :=
  sc_one (unitX hb P)

theorem alpha_eq_iff (hb : b≠0) (P Q : (curve a b).Point) :
    alpha a hb P = alpha a hb Q ↔ ∃ r : K, val P = val Q * r^2 :=
  sc_eq (unitX hb P) (unitX hb Q)

theorem alpha_eq_of_class (hb : b≠0) {P Q : (curve a b).Point} {c u v : K}
    (hp : val P=c*u^2) (hq : val Q=c*v^2) :
    alpha a hb P = alpha a hb Q := by
  have hv : v ≠ 0 := by
    intro he
    apply val_ne_zero hb Q
    simpa [he] using hq
  rw [alpha_eq_iff hb]
  refine ⟨u/v,?_⟩
  rw [hp,hq,div_pow,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 2 hv)]

abbrev image (a : K) (hb : b≠0) : AddSubgroup (Additive (classes K)) :=
  AddMonoidHom.range (G := (curve a b).Point) (N := Additive (classes K)) (alpha a hb)

theorem range_bound (a : K) (hb : b≠0) {I : Type*} [Finite I]
    (c : I → K) (h : ∀ P : (curve a b).Point, ∃ i : I, ∃ z : K, val P=c i*z^2) :
    Finite (image a hb) ∧ Nat.card (image a hb) ≤ Nat.card I := by
  classical
  let p : (image a hb) → (curve a b).Point := fun x => x.property.choose
  have hp (x : (image a hb)) : alpha a hb (p x) = x.val := x.property.choose_spec
  let f : (image a hb) → I := fun x => (h (p x)).choose
  have hf (x : (image a hb)) : ∃ z : K, val (p x) = c (f x)*z^2 :=
    (h (p x)).choose_spec
  have hi : Function.Injective f := by
    intro x y he
    obtain ⟨u,hu⟩ := hf x
    obtain ⟨v,hv⟩ := hf y
    rw [he] at hu
    exact Subtype.ext ((hp x).symm.trans ((alpha_eq_of_class hb hu hv).trans (hp y)))
  exact ⟨Finite.of_injective f hi,Nat.card_le_card_of_injective f hi⟩

end FctCube8.Kummer

end
end Bundled_FctKummer

/- FctKummerPoint -/
section Bundled_FctKummerPoint

noncomputable section
namespace FctCube8.Kummer
open FctCube8.QuarticDescent FctCube8.QuarticReduce
open WeierstrassCurve WeierstrassCurve.Affine

variable {O K : Type*} [CommRing O] [IsDomain O] [CharZero O] [IsPrincipalIdealRing O]
    [Field K] [DecidableEq K] [Algebra O K] [IsFractionRing O K]

theorem primal_bound {b : O} (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) (D : K)
    (hD : D=algebraMap O K (-b*(1+b))) (h2 : 2*D^2≠0) :
    Finite (image (2*D) h2) ∧ Nat.card (image (2*D) h2) ≤ 4 := by
  let c : Fin 2 × Fin 2 → K :=
    fun i => algebraMap O K ((2+b^2)^i.1.val*(2+b+b^2+b^3)^i.2.val)
  suffices hp : ∀ P : (curve (2*D) (2*D^2)).Point, ∃ i, ∃ z : K, val P=c i*z^2 by
    have h := range_bound (2*D) h2 c hp
    rw [Nat.card_eq_fintype_card (α:=Fin 2 × Fin 2)] at h
    exact h
  intro P
  cases P with
  | zero =>
    refine ⟨(0,0),1,?_⟩
    rw [← Point.zero_def,val_zero]
    simp [c]
  | some x y h =>
    rw [val_some]
    by_cases hx : x=0
    · rw [ite_eq_left hx]
      refine ⟨(1,0),algebraMap O K (b^2-1)*D,?_⟩
      have hr : (2+b^2)*(b^2-1)^2 = 2 := by linear_combination b^2*hb
      change 2*D^2=algebraMap O K ((2+b^2)^1*(2+b+b^2+b^3)^0)*(algebraMap O K (b^2-1)*D)^2
      rw [pow_one,pow_zero,mul_one,mul_pow,← mul_assoc,← map_pow,← map_mul,hr,map_ofNat]
    rw [ite_eq_right hx]
    have he := eqn.mp h.1
    rw [hD,← map_pow,← map_ofNat (algebraMap O K) 2,← map_mul,← map_mul] at he
    obtain ⟨i,j,z,hi,hj,hz⟩ := primal_squareclass hb bij hx he
    exact ⟨(⟨i,by omega⟩,⟨j,by omega⟩),z,hz⟩

end FctCube8.Kummer

end
end Bundled_FctKummerPoint

/- C5DualBound -/
section Bundled_C5DualBound

noncomputable section
namespace FctCube8.Kummer
open FctCube8.QuarticReduce FctCube8.C5.DualFilter
open WeierstrassCurve WeierstrassCurve.Affine

variable {O K : Type*} [CommRing O] [IsDomain O] [CharZero O] [IsPrincipalIdealRing O]
  [Field K] [CharZero K] [DecidableEq K] [Algebra O K] [IsFractionRing O K]

theorem dual_bound {b : O} (hb : b^4=3)
    (bij : Function.Bijective (Raw.eval b)) (D : K)
    (hD : D=algebraMap O K (-b*(1+b))) (h4 : (-4)*D^2≠0) :
    Finite (image ((-4)*D) h4) ∧ Nat.card (image ((-4)*D) h4) ≤ 4 := by
  let c : Fin 2 × Fin 2 → K := fun i =>
    algebraMap O K ((-1:O)^i.1.val*(2+b^2)^i.2.val)
  suffices hp : ∀ P : (curve ((-4)*D) ((-4)*D^2)).Point, ∃ i, ∃ z : K, val P=c i*z^2 by
    have h := range_bound ((-4)*D) h4 c hp
    rw [Nat.card_eq_fintype_card (α:=Fin 2 × Fin 2)] at h
    exact h
  intro P
  cases P with
  | zero =>
    refine ⟨(0,0),1,?_⟩
    rw [← Point.zero_def,val_zero]
    simp [c]
  | some x y h =>
    rw [val_some]
    by_cases hx : x=0
    · rw [ite_eq_left hx]
      refine ⟨(1,0),2*D,?_⟩
      simp [c]
      ring
    rw [ite_eq_right hx]
    have he := eqn.mp h.1
    rw [hD,← map_pow,
      ← map_ofNat (algebraMap O K) 4, ← map_neg, ← map_mul, ← map_mul] at he
    obtain ⟨s,i,z,hs,hi,hz⟩ := dual_squareclass hb bij hx he
    rcases hs with rfl|rfl
    · exact ⟨(0,⟨i,by omega⟩),z,by simpa [c] using hz⟩
    · exact ⟨(1,⟨i,by omega⟩),z,by simpa [c] using hz⟩

end FctCube8.Kummer

end
end Bundled_C5DualBound

/- FctMapGraph -/
section Bundled_FctMapGraph

noncomputable section
namespace FctCube8.Kummer
open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] {a b c d t : K}

def Maps (t : K) : (curve a b).Point → (curve c d).Point → Prop
  | .zero, Q => Q=0
  | .some x _ _, .zero => x=0
  | .some x y _, .some X Y _ => x≠0 ∧ X*t^2=x+a+b/x ∧ Y*t^3=y*(1-b/x^2)

variable {P : (curve a b).Point} {Q R : (curve c d).Point}

theorem Maps.unique (h : Maps t P Q) (g : Maps t P R) (ht : t≠0) : Q=R := by
  cases P with
  | zero => exact Eq.trans (show Q=0 from h) (show R=0 from g).symm
  | some x y hs =>
    cases Q with
    | zero =>
      cases R with
      | zero => rfl
      | some Z W hR => exact (g.1 h).elim
    | some X Y hQ =>
      cases R with
      | zero => exact (h.1 g).elim
      | some Z W hR =>
        have hx : X=Z := mul_right_cancel₀ (pow_ne_zero 2 ht) (h.2.1.trans g.2.1.symm)
        have hy : Y=W := mul_right_cancel₀ (pow_ne_zero 3 ht) (h.2.2.trans g.2.2.symm)
        subst Z W
        rfl

theorem Maps.neg (h : Maps t P Q) : Maps t (-P) (-Q) := by
  cases P with
  | zero =>
    have hq : Q=0 := h
    rw [hq,Point.neg_zero]
    rfl
  | some x y hs =>
    cases Q with
    | zero => exact h
    | some X Y hQ =>
      rw [Point.neg_some,Point.neg_some]
      refine ⟨h.1,h.2.1,?_⟩
      simp only [negY,curve,zero_mul,sub_zero,neg_mul]
      exact congrArg Neg.neg h.2.2

end FctCube8.Kummer

end
end Bundled_FctMapGraph

/- C5IsogenyAlgebra -/
section Bundled_C5IsogenyAlgebra

namespace FctCube8.C5.IsogenyAlgebra
variable {K : Type*} [Field K] [CharZero K]

def rhs (a b x : K) : K := x^3+a*x^2+b*x

omit [CharZero K] in
theorem map_ordinary {a b x y : K} (hx : x ≠ 0)
    (he : y^2=rhs a b x) :
    let z := x+a+b/x
    let w := y*(1-b/x^2)
    w^2=rhs (-2*a) (a^2-4*b) z ∧ z=(y/x)^2 := by
  dsimp [rhs] at *
  constructor
  · field_simp
    linear_combination (x^2-b)^2*he
  · field_simp
    linear_combination -he

theorem preimage_ordinary {a b t w : K} (hb : b≠0) (ht : t≠0)
    (he : w^2=rhs (-2*a) (a^2-4*b) (t^2)) :
    ∃ x y : K, x≠0 ∧ y^2=rhs a b x ∧ x+a+b/x=t^2 ∧ y*(1-b/x^2)=w := by
  let x := (t^2-a+w/t)/2
  have hd : (w/t)^2=(t^2-a)^2-4*b := by
    unfold rhs at he
    field_simp
    linear_combination he
  have hxprod : x*(t^2-a-x)=b := by
    dsimp [x]
    linear_combination -(1/4:K)*hd
  have hx : x≠0 := by
    intro hz
    rw [hz,zero_mul] at hxprod
    exact hb hxprod.symm
  have hB : b/x=t^2-a-x := by
    apply (div_eq_iff hx).mpr
    rw [mul_comm,hxprod]
  refine ⟨x,t*x,hx,?_,?_,?_⟩
  · unfold rhs
    linear_combination x*hxprod
  · rw [hB]; ring
  · field_simp
    have hdiff : 2*x-(t^2-a)=w/t := by dsimp [x]; ring
    have htW : t*(w/t)=w := by field_simp
    linear_combination t*hxprod+t*x*hdiff+x*htW

theorem preimage_torsion {a b t : K} (hb : b≠0) (ht : t^2=a^2-4*b) :
    ∃ x : K, x≠0 ∧ rhs a b x=0 ∧ x+a+b/x=0 := by
  let x := (-a+t)/2
  have hxquad : x^2+a*x+b=0 := by dsimp [x]; linear_combination (1/4:K)*ht
  have hx : x≠0 := by
    intro hz
    rw [hz,zero_pow (by decide : 2≠0),mul_zero,zero_add,zero_add] at hxquad
    exact hb hxquad
  refine ⟨x,hx,?_ ,?_⟩
  · unfold rhs
    linear_combination x*hxquad
  · field_simp
    linear_combination hxquad

end FctCube8.C5.IsogenyAlgebra

end Bundled_C5IsogenyAlgebra

/- C5IsogenyDouble -/
section Bundled_C5IsogenyDouble

namespace FctCube8.C5.IsogenyAlgebra
variable {K : Type*} [Field K] [CharZero K]

def slope2 (a b x y : K) : K := (3*x^2+2*a*x+b)/(2*y)
def doubleX (a b x y : K) : K := (slope2 a b x y)^2-a-2*x
def doubleY (a b x y : K) : K := slope2 a b x y*(x-doubleX a b x y)-y

theorem compose_ordinary {a b x y : K} (hx : x≠0) (hy : y≠0) (he : y^2=rhs a b x) :
    let z := x+a+b/x
    let w := y*(1-b/x^2)
    (z-2*a+(a^2-4*b)/z)/4=doubleX a b x y ∧
      (w*(1-(a^2-4*b)/z^2))/8=doubleY a b x y := by
  dsimp only
  rw [(map_ordinary hx he).2]
  unfold rhs at he
  constructor
  · unfold doubleX slope2
    field_simp
    linear_combination 4*(3*a*x^2+b*x+9*x^3+y^2)*he
  · unfold doubleY doubleX slope2
    field_simp
    linear_combination 8*(-8*a^2*x^3-5*a*b*x^2-27*a*x^4-b^2*x-4*b*x^3-b*y^2-27*x^5+9*x^2*y^2)*he

theorem scaled_point {a b x y t : K} (ht : t≠0) {c d : K}
    (hc : c*t^2= -2*a) (hd : d*t^4=a^2-4*b)
    (hx : x≠0) (he : y^2=rhs a b x) :
    let z := (x+a+b/x)/t^2
    let w := (y*(1-b/x^2))/t^3
    w^2=rhs c d z := by
  let z := x+a+b/x
  let w := y*(1-b/x^2)
  have H : w^2=rhs (-2*a) (a^2-4*b) z := (map_ordinary hx he).1
  change (w/t^3)^2=rhs c d (z/t^2)
  apply mul_right_cancel₀ (pow_ne_zero 6 ht)
  calc
    _ = w^2 := by field_simp
    _ = rhs (-2*a) (a^2-4*b) z := H
    _ = _ := by
      unfold rhs
      field_simp
      linear_combination -z^2*hc-z*hd

end FctCube8.C5.IsogenyAlgebra

end Bundled_C5IsogenyDouble

/- C5Maps -/
section Bundled_C5Maps

noncomputable section
namespace FctCube8.Kummer
open WeierstrassCurve WeierstrassCurve.Affine
open FctCube8.C5.IsogenyAlgebra
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {a b c d t : K}

theorem Maps.exists_point (ht : t≠0) (hc : c*t^2= -2*a) (hd : d*t^4=a^2-4*b)
    [(curve c d).IsElliptic] (P : (curve a b).Point) :
    ∃ Q : (curve c d).Point, Maps t P Q := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
    by_cases hx : x=0
    · exact ⟨0,hx⟩
    · have he := eqn.mp h.1
      have hh : (curve c d).Nonsingular ((x+a+b/x)/t^2) ((y*(1-b/x^2))/t^3) :=
        equation_iff_nonsingular.mp (eqn.mpr (scaled_point ht hc hd hx he))
      refine ⟨.some _ _ hh,hx,?_,?_⟩
      · exact div_mul_cancel₀ _ (pow_ne_zero 2 ht)
      · exact div_mul_cancel₀ _ (pow_ne_zero 3 ht)

omit [CharZero K] [DecidableEq K] in
private theorem scale_back (hc : c*t^2= -2*a) (hd : d*t^4=a^2-4*b)
    {X Y : K} (he : (curve c d).Equation X Y) :
    (Y*t^3)^2=rhs (-2*a) (a^2-4*b) (X*t^2) := by
  have h := eqn.mp he
  unfold rhs
  linear_combination t^6*h + X^2*t^4*hc + X*t^2*hd

theorem Maps.preimage_iff_square (ht : t≠0) (hc : c*t^2= -2*a) (hd : d*t^4=a^2-4*b)
    (hb : b≠0) [(curve a b).IsElliptic] (Q : (curve c d).Point) :
    (∃ P : (curve a b).Point, Maps t P Q) ↔ ∃ r : K, val Q=r^2 := by
  cases Q with
  | zero =>
    constructor
    · intro _
      exact ⟨1,by simp [← Point.zero_def]⟩
    · intro _
      exact ⟨0,rfl⟩
  | some X Y hQ =>
    constructor
    · rintro ⟨P,h⟩
      cases P with
      | zero => exact (Point.some_ne_zero hQ h).elim
      | some x y hP =>
        obtain ⟨hx,hX,hY⟩ := h
        have he := eqn.mp hP.1
        have hratio := (map_ordinary hx he).2
        have hr := hX.trans hratio
        by_cases hi : X=0
        · rw [hi,zero_mul] at hr
          have hy : y=0 := by
            have hq : (y/x)=0 := by
              by_contra hn; exact (pow_ne_zero 2 hn hr.symm).elim
            exact (div_eq_zero_iff.mp hq).resolve_right hx
          have q : x^2+a*x+b=0 := by
            apply mul_right_cancel₀ hx
            rw [hy,zero_pow (by decide)] at he
            linear_combination -he
          refine ⟨(2*x+a)/t^2,?_⟩
          rw [val_some,ite_eq_left hi]
          field_simp
          linear_combination hd-4*q
        · refine ⟨(y/x)/t,?_⟩
          rw [val_some,ite_eq_right hi]
          rw [div_pow]
          exact (eq_div_iff (pow_ne_zero 2 ht)).mpr hr
    · rintro ⟨r,hr⟩
      by_cases hX0 : X=0
      · have hY0 : Y=0 := by
          have h := eqn.mp hQ.1
          rw [hX0] at h
          simp at h
          exact h
        have hr' : d=r^2 := by simpa [hX0] using hr
        have h0 : (r*t^2)^2=a^2-4*b := by rw [mul_pow,←hr',←pow_mul,hd]
        obtain ⟨x,hx,hx0,hx'⟩ := preimage_torsion hb h0
        have eq0 : (curve a b).Equation x 0 := by
          apply eqn.mpr
          simpa [rhs] using hx0.symm
        refine ⟨.some x 0 (equation_iff_nonsingular.mp eq0),hx,?_,?_⟩
        · rw [hX0,zero_mul,hx']
        · rw [hY0,zero_mul,zero_mul]
      · have hr' : X=r^2 := by simpa [hX0] using hr
        have hr0 : r≠0 := by intro h; rw [h,zero_pow (by decide)] at hr'; exact hX0 hr'
        have hback := scale_back hc hd hQ.1
        have hh : (Y*t^3)^2=rhs (-2*a) (a^2-4*b) ((r*t)^2) := by
          have heq : (r*t)^2=X*t^2 := by rw [mul_pow,←hr']
          rw [heq]
          exact hback
        obtain ⟨x,y,hx,hxy,hxt,hyt⟩ := preimage_ordinary hb (mul_ne_zero hr0 ht) hh
        have hs := equation_iff_nonsingular.mp (eqn.mpr hxy)
        refine ⟨.some x y hs,hx,?_,hyt.symm⟩
        rw [hxt,mul_pow,←hr']

end FctCube8.Kummer

end
end Bundled_C5Maps

/- K4MWIndex -/
section Bundled_K4MWIndex

open Module

namespace FctCube8.MW

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

theorem cover_index {ι : Type*} [Finite ι] (f : G →+ H) (r : ι → H)
    (h : ∀ x, ∃ i, x-r i ∈ f.range) :
    f.range.FiniteIndex ∧ f.range.index ≤ Nat.card ι := by
  let R : ι → H ⧸ f.range := fun i => QuotientAddGroup.mk (r i)
  have hs : Function.Surjective R := by
    intro q
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨i,hi⟩ := h x
    exact ⟨i,(QuotientAddGroup.eq_iff_sub_mem.mpr hi).symm⟩
  have : Finite (H ⧸ f.range) := Finite.of_surjective _ hs
  exact ⟨AddSubgroup.finiteIndex_of_finite_quotient,Nat.card_le_card_of_surjective _ hs⟩

theorem finite_index_comp (p : G →+ H) (q : H →+ G)
    (hp : p.range.FiniteIndex) (hq : q.range.FiniteIndex) :
    (q.comp p).range.FiniteIndex := by
  have h : (p.range ⊔ q.ker).index ≠ 0 :=
    ne_zero_of_dvd_ne_zero hp.index_ne_zero (AddSubgroup.index_dvd_of_le le_sup_left)
  rw [AddMonoidHom.range_comp]
  exact ⟨by rw [AddSubgroup.index_map]; exact mul_ne_zero h hq.index_ne_zero⟩

theorem torsion_of_multiple {x : G} {n : ℕ} (hn : n≠0)
    (h : n • x ∈ AddCommGroup.torsion G) : x ∈ AddCommGroup.torsion G := by
  obtain ⟨m,hm,he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨m*n,Nat.mul_pos hm (Nat.pos_of_ne_zero hn),by rw [mul_smul,he]⟩

theorem torsion_relative_index (G : Type*) [AddCommGroup G] [Finite (AddCommGroup.torsion G)]
    {n : ℕ} (hn : n≠0) :
    (nsmulAddMonoidHom (α:=G) n).range.relIndex
      ((nsmulAddMonoidHom (α:=G) n).range ⊔ AddCommGroup.torsion G) =
        Nat.card (nsmulAddMonoidHom (α:=G) n).ker := by
  let S := AddCommGroup.torsion G
  let φ := nsmulAddMonoidHom (α:=G) n
  have hk : φ.ker ≤ S := by
    intro x hx
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,Nat.pos_of_ne_zero hn,hx⟩
  have hs : φ.range ⊓ S = S.map φ := by
    ext x
    constructor
    · rintro ⟨⟨y,rfl⟩,hy⟩
      exact ⟨y,torsion_of_multiple hn hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,rfl⟩,S.nsmul_mem hy n⟩
  have hk' : (nsmulAddMonoidHom (α:=S) n).ker = φ.ker.addSubgroupOf S := by
    ext x
    change n • x = (0:S) ↔ n • (x:G)=0
    exact Subtype.ext_iff
  change φ.range.relIndex (φ.range ⊔ S) = Nat.card φ.ker
  rw [AddSubgroup.relIndex_sup_left,← AddSubgroup.inf_relIndex_right,hs,AddSubgroup.relIndex]
  unfold φ
  rw [AddSubgroup.addSubgroupOf_map_nsmulAddMonoidHom_eq_range, AddSubgroup.index_range,hk']
  exact Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hk).toEquiv

theorem quotient_index (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] (n : ℕ) :
    ((nsmulAddMonoidHom (α:=G) n).range ⊔ AddCommGroup.torsion G).index =
      n ^ finrank ℤ G := by
  let S := Submodule.torsion ℤ G
  let P := S.mkQ.toAddMonoidHom
  have hp : Function.Surjective P := S.mkQ_surjective
  have hk : P.ker = AddCommGroup.torsion G := by
    rw [← Submodule.torsion_int]
    ext x
    exact Submodule.Quotient.mk_eq_zero _
  have hm : (nsmulAddMonoidHom (α:=G) n).range.map P =
      (nsmulAddMonoidHom (α:=G ⧸ S) n).range := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨P y,(map_nsmul P n y).symm⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := hp y
      exact ⟨_,⟨z,rfl⟩,map_nsmul P n z⟩
  have h := AddSubgroup.index_map (nsmulAddMonoidHom (α:=G) n).range P
  rw [hm,hk,P.range_eq_top_of_surjective hp,AddSubgroup.index_top,mul_one,
    AddSubgroup.index_range_nsmul,finrank_quotient_eq_of_le_torsion (show S ≤ _ from le_rfl)] at h
  exact h.symm

theorem index_nsmul (G : Type*) [AddCommGroup G] [Module.Finite ℤ G]
    [Finite (AddCommGroup.torsion G)] {n : ℕ} (hn : n≠0) :
    (nsmulAddMonoidHom (α:=G) n).range.index =
      n ^ finrank ℤ G * Nat.card (nsmulAddMonoidHom (α:=G) n).ker := by
  rw [← AddSubgroup.relIndex_mul_index (show (nsmulAddMonoidHom (α:=G) n).range ≤
    (nsmulAddMonoidHom (α:=G) n).range ⊔ AddCommGroup.torsion G from le_sup_left),
    torsion_relative_index G hn,quotient_index,mul_comm]

end FctCube8.MW

end Bundled_K4MWIndex

/- C5MapsCover -/
section Bundled_C5MapsCover

noncomputable section
namespace FctCube8.Kummer
open WeierstrassCurve WeierstrassCurve.Affine
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {a b c d t : K}

theorem graph_range_cover (ht : t≠0) (hc : c*t^2= -2*a) (hd : d*t^4=a^2-4*b)
    (hb : b≠0) (hd0 : d≠0) [(curve a b).IsElliptic]
    (f : (curve a b).Point →+ (curve c d).Point)
    (hf : ∀ P, Maps t P (f P))
    (hfinit : Finite (image c hd0)) :
    f.range.FiniteIndex ∧ f.range.index ≤ Nat.card (image c hd0) := by
  let _ : Finite (image c hd0) := hfinit
  let R : (image c hd0) → (curve c d).Point := fun i => i.property.choose
  have hR (i : image c hd0) : alpha c hd0 (R i) = i.val := i.property.choose_spec
  refine FctCube8.MW.cover_index f R ?_
  intro Q
  let i : image c hd0 := ⟨alpha c hd0 Q,⟨Q,rfl⟩⟩
  have hα : alpha c hd0 (Q-R i) = 0 := by
    rw [map_sub,hR i]
    change alpha c hd0 Q - alpha c hd0 Q = 0
    exact @sub_self (Additive (classes K)) _ (alpha c hd0 Q)
  obtain ⟨P,hP⟩ := (Maps.preimage_iff_square ht hc hd hb (Q-R i)).mpr
    ((alpha_eq_zero_iff hd0 (Q-R i)).mp hα)
  exact ⟨i,P,Maps.unique (hf P) hP ht⟩

end FctCube8.Kummer

end
end Bundled_C5MapsCover
