import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Polynomial
namespace FctCube10.DirectHalf
variable {K : Type*} [Field K]

noncomputable def quad (a b : K) : K[X] := X ^ 2 + C a * X + C b
noncomputable def lin (c d : K) : K[X] := C c + C d * X

theorem quad_monic (a b : K) : (quad a b).Monic := by
  change (X ^ 2 + C a * X + C b : K[X]).leadingCoeff = 1
  simpa only [map_one, one_mul] using
    (leadingCoeff_quadratic (b := a) (c := b) (one_ne_zero : (1 : K) ≠ 0))

theorem quad_degree (a b : K) : (quad a b).natDegree = 2 := by
  simpa only [quad, map_one, one_mul] using
    (natDegree_quadratic (b := a) (c := b) (one_ne_zero : (1 : K) ≠ 0))

theorem quad_squarefree_discr {a b : K} (hd : a ^ 2 - 4 * b ≠ 0) :
    Squarefree (quad a b) := by
  let A := quad a b
  have hD : (derivative A)^2 - 4 * A = C (a ^ 2 - 4 * b) := by
    dsimp [A, quad]
    simp only [map_add, derivative_X_pow, derivative_mul, derivative_C,
      derivative_X, zero_mul, zero_add, mul_one, Nat.cast_ofNat, add_zero]
    simp only [map_mul, map_sub, map_pow, map_ofNat]
    ring
  apply Polynomial.Separable.squarefree
  change IsCoprime A (derivative A)
  refine ⟨-4 * C (a ^ 2 - 4 * b)⁻¹, derivative A * C (a ^ 2 - 4 * b)⁻¹, ?_⟩
  calc
    _ = ((derivative A)^2 - 4*A) * C (a ^ 2 - 4 * b)⁻¹ := by ring
    _ = 1 := by
      rw [hD, ← map_mul, mul_inv_cancel₀ hd, map_one]

theorem quad_squarefree [CharZero K] {α δ : K} (hδ : δ ≠ 0) :
    Squarefree (quad (-8*α) (16*(α^2-δ))) := by
  apply quad_squarefree_discr
  rw [show (-8*α)^2 - 4 * (16 * (α^2 - δ)) = 64 * δ from by ring]
  exact mul_ne_zero (by norm_num) hδ

theorem unpack_quad {D : K[X]} (hm : D.Monic) (hd : D.natDegree = 2) :
    ∃ a b : K, D = quad a b := by
  have h1 : D.eraseLead.natDegree ≤ 1 := by
    rcases D.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h | h
    · omega
    · simp [h]
  obtain ⟨a,b,h⟩ := exists_eq_X_add_C_of_natDegree_le_one h1
  refine ⟨a,b,?_⟩
  have e := D.eraseLead_add_C_mul_X_pow
  rw [hd, hm.leadingCoeff, map_one, one_mul, h] at e
  rw [← e, quad]
  ring

theorem normalize {f A B W Q : K[X]} (hf : f.natDegree = 5) (hA : A.natDegree = 2)
    (hm : A.Monic) (hw : W.natDegree ≤ 3)
    (he : W^2 - f = A * Q^2) (hb : A ∣ W + B) :
    ∃ a b c t : K, ∃ Z : K[X],
      quad a b ∣ (lin c t)^2 - f ∧ Z.natDegree = 3 ∧
      Z^2 - f = C (Z.leadingCoeff^2) * ((quad a b)^2 * A) ∧
      A ∣ Z + B ∧ quad a b ∣ Z - lin c t := by
  have hn : Q ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_eq_zero] at he
    have hd := congrArg natDegree he
    rw [natDegree_pow, hf] at hd
    omega
  have hd := congrArg natDegree he
  rw [natDegree_mul hm.ne_zero (pow_ne_zero _ hn), hA, natDegree_pow Q] at hd
  have h3 : W.natDegree = 3 := by
    by_contra h
    have hlt : (W^2).natDegree < f.natDegree := by rw [natDegree_pow, hf]; omega
    rw [natDegree_sub_eq_right_of_natDegree_lt hlt, hf] at hd
    omega
  have hgt : f.natDegree < (W^2).natDegree := by rw [natDegree_pow,h3,hf]; decide
  rw [natDegree_sub_eq_left_of_natDegree_lt hgt, natDegree_pow, h3] at hd
  have h2 : Q.natDegree = 2 := by omega
  have hl := congrArg leadingCoeff he
  rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hgt), leadingCoeff_pow,
    leadingCoeff_mul, hm.leadingCoeff, one_mul, leadingCoeff_pow] at hl
  let D := Q * C Q.leadingCoeff⁻¹
  have dm : D.Monic := monic_mul_leadingCoeff_inv hn
  have dn : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have dd : D.natDegree = 2 := by rw [show D = _ from rfl, natDegree_mul_C (inv_ne_zero dn), h2]
  have de : Q = D * C Q.leadingCoeff := by
    dsimp [D]
    rw [mul_assoc, ← map_mul, inv_mul_cancel₀ dn, map_one, mul_one]
  have hmain : W^2 - f = C (W.leadingCoeff^2) * (D^2 * A) := by
    rw [he, hl, map_pow]
    calc
      _ = A * (D * C Q.leadingCoeff)^2 := congrArg (fun P : K[X] => A * P^2) de
      _ = _ := by ring
  have d1 : D ≠ 1 := by intro h; simp [h] at dd
  let R := W %ₘ D
  have dr : R.natDegree ≤ 1 := by
    have h : R.natDegree < D.natDegree := natDegree_modByMonic_lt W dm d1
    omega
  have dv : D ∣ R - W := dvd_modByMonic_sub W D
  have dp : D ∣ R^2 - f := by
    have h1 : D ∣ W^2 - f := by
      rw [hmain]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _) _
    exact (show R^2 - f = (R-W)*(R+W)+(W^2-f) by ring) ▸
      (dvd_add (dvd_mul_of_dvd_left dv (R + W)) h1)
  obtain ⟨a,b,eq1⟩ := unpack_quad dm dd
  obtain ⟨t,c,h⟩ := exists_eq_X_add_C_of_natDegree_le_one dr
  have eq2 : R = lin c t := by rw [h, lin, add_comm]
  refine ⟨a,b,c,t,W,?_⟩
  rw [← eq1, ← eq2]
  exact ⟨dp,h3,hmain,hb,dvd_sub_comm.mp dv⟩

theorem square_lift {f A : K[X]} (h : IsSquare (AdjoinRoot.mk f A)) :
    ∃ T : K[X], f ∣ T^2 - A := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨T,rfl⟩ := AdjoinRoot.mk_surjective x
  refine ⟨T, AdjoinRoot.mk_eq_mk.mp ?_⟩
  rw [map_pow, sq, hx]

theorem coprime {f A : K[X]} (hf : f.natDegree = 5) (hi : Irreducible f)
    (hA : A.natDegree = 2) : IsCoprime f A := by
  apply hi.coprime_iff_not_dvd.mpr
  intro h
  have h0 : A ≠ 0 := by intro he; simp [he] at hA
  have := natDegree_le_of_dvd h h0
  omega

theorem shift_square [CharZero K] {L : Type*} [Field L] [Algebra K L] [CharZero L]
    {f : K[X]} (e : AdjoinRoot f ≃ₐ[K] L) {θ : L} (he : e (AdjoinRoot.root f) = θ)
    {α δ : K} (hs : IsSquare ((θ/4 - algebraMap K L α)^2 - algebraMap K L δ)) :
    IsSquare (AdjoinRoot.mk f (quad (-8*α) (16*(α^2-δ)))) := by
  have H : e (AdjoinRoot.mk f (quad (-8*α) (16*(α^2-δ)))) =
      16*((θ/4 - algebraMap K L α)^2 - algebraMap K L δ) := by
    rw [← AdjoinRoot.aeval_eq]
    simp only [quad, map_add, map_mul, map_pow, aeval_X, aeval_C, AlgEquiv.commutes,
      he, map_neg, map_sub, map_ofNat]
    ring
  have h' : IsSquare (e (AdjoinRoot.mk f (quad (-8*α) (16*(α^2-δ))))) := by
    rw [H]
    exact (show IsSquare (16 : L) from ⟨4,by norm_num⟩).mul hs
  simpa only [AlgEquiv.symm_apply_apply] using h'.map e.symm

end FctCube10.DirectHalf

