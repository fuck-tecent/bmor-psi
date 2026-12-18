import Mathlib
import Conjectures.Goldbach.AntoImagInertTwoFfourCosetAndNonufdThirtyfive

/-!
SPDX-License-Identifier: Apache-2.0
Integral model, ideal arithmetic and reduction maps adapted from the discriminant
−47 proof (Field, Generators, Lattice, Presieve) and andrewli06's Field for −164.
Here 2 is inert and 3 splits. Both primes over 3 are nonprincipal.
-/
open Finset Filter Topology
noncomputable section
namespace Disc35

open NumberField
open scoped Classical nonZeroDivisors

-- The integral model follows Field23 from the ternary theorem of ji-jia.
-- Apache-2.0. Here the polynomial is X²-X+9.

abbrev R35 := QuadraticAlgebra ℤ (-9) 1
abbrev R := R35
abbrev K := QuadraticAlgebra ℚ ((-9 : ℤ) : ℚ) ((1 : ℤ) : ℚ)

instance noRatRoot : Fact (∀ r : ℚ, r ^ 2 ≠ ((-9 : ℤ) : ℚ) + ((1 : ℤ) : ℚ) * r) := by
  constructor
  intro r h
  norm_num at h
  nlinarith [sq_nonneg (2*r-1)]

instance nf : NumberField K where

abbrev O := 𝓞 K
abbrev Idl := Ideal O

theorem discFund : Int.IsFundamentalDiscr (QuadraticAlgebra.discr (-9 : ℤ) 1) := by
  rw [QuadraticAlgebra.discr_def, Int.isFundamentalDiscr_iff_squarefree]
  left
  norm_num
  rw [← Int.squarefree_natAbs]
  exact (Nat.squarefree_mul (by decide : Nat.Coprime 5 7)).mpr
    ⟨(by decide : Nat.Prime 5).squarefree, (by decide : Nat.Prime 7).squarefree⟩

def iso : R ≃+* O :=
  (QuadraticAlgebra.Int.algEquivIntegralClosure discFund).toRingEquiv

def prin (a : R) : Idl := Ideal.span {iso a}

theorem norm_eq (a : R) :
    Algebra.norm ℤ (iso a) = a.re^2 + a.re*a.im + 9*a.im^2 := by
  change Algebra.norm ℤ (QuadraticAlgebra.Int.algEquivIntegralClosure discFund a) = _
  rw [Algebra.norm_eq_of_algEquiv,Algebra.norm_quadraticAlgebra_apply,QuadraticAlgebra.norm_def]
  ring

theorem norm_prin (a : R) :
    ((prin a).absNorm : ℤ) = a.re^2 + a.re*a.im + 9*a.im^2 := by
  rw [prin,Ideal.absNorm_span_singleton,norm_eq,Int.natCast_natAbs,abs_of_nonneg (by
    nlinarith [sq_nonneg (2*a.re+a.im),sq_nonneg a.im])]

theorem norm_cast (a : R) :
    ((prin a).absNorm : ℝ) = (a.re:ℝ)^2 + (a.re:ℝ)*a.im + 9*(a.im:ℝ)^2 := by
  exact_mod_cast norm_prin a

def residue {q : ℕ} (u : ZMod q) (hu : u * u = ((-9 : ℤ) : ZMod q) + u) : O →+* ZMod q :=
  (QuadraticAlgebra.lift (a := (-9:ℤ)) (b := (1:ℤ)) ⟨u,by
    simpa only [zsmul_eq_mul,mul_one,Int.cast_one,one_mul] using hu⟩).toRingHom.comp iso.symm.toRingHom

theorem residue_iso {q : ℕ} (u : ZMod q) (hu : u * u = ((-9 : ℤ) : ZMod q) + u) (a : R) :
    residue u hu (iso a) = a.re + a.im * u := by
  rw [residue,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]
  change a.re • (1:ZMod q) + a.im • u = _
  simp [zsmul_eq_mul]

theorem residue_surj {q : ℕ} (u : ZMod q) (hu : u * u = ((-9 : ℤ) : ZMod q) + u) :
    Function.Surjective (residue u hu) := by
  intro x
  obtain ⟨m,rfl⟩ := ZMod.intCast_surjective x
  exact ⟨m,map_intCast _ _⟩

def rootId {q : ℕ} (u : ZMod q) (hu : u * u = ((-9 : ℤ) : ZMod q) + u) : Idl :=
  RingHom.ker (residue u hu)

theorem norm_rootId {q : ℕ} [NeZero q] (u : ZMod q) (hu : u * u = ((-9 : ℤ) : ZMod q) + u) :
    (rootId u hu).absNorm = q := by
  rw [Ideal.absNorm_apply,Submodule.cardQuot]
  exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective
    (residue_surj u hu)).toEquiv).trans (by rw [Nat.card_eq_fintype_card,ZMod.card])

theorem rootId_ne {q : ℕ} {u v : ZMod q} (hu : u * u = ((-9 : ℤ) : ZMod q) + u)
    (hv : v * v = ((-9 : ℤ) : ZMod q) + v) (h : u ≠ v) : rootId u hu ≠ rootId v hv := by
  intro e
  obtain ⟨m,hm⟩ := ZMod.intCast_surjective (-u)
  let a : R := ⟨m,1⟩
  have ha : iso a ∈ rootId u hu := by
    rw [rootId,RingHom.mem_ker,residue_iso]
    simp [a,hm]
  rw [e,rootId,RingHom.mem_ker,residue_iso] at ha
  simp [a,hm] at ha
  exact h (by linear_combination -ha)

def cl (I : Idl) : ClassGroup O :=
  if h : I ≠ 0 then ClassGroup.mk0 ⟨I,mem_nonZeroDivisors_of_ne_zero h⟩ else 1

variable {I J : Idl}

theorem cl_eq (hi : I ≠ 0) :
    cl I = ClassGroup.mk0 ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩ := dite_eq_left hi

theorem cl_mul (hi : I ≠ 0) (hj : J ≠ 0) : cl (I*J) = cl I * cl J := by
  rw [cl_eq hi,cl_eq hj,cl_eq (mul_ne_zero hi hj), ← map_mul]
  rfl

theorem cl_principal (hi : I ≠ 0) : cl I = 1 ↔ ∃ a : R, I = prin a := by
  rw [cl_eq hi,ClassGroup.mk0_eq_one_iff,Submodule.isPrincipal_iff]
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨iso.symm r,by rw [prin,iso.apply_symm_apply];exact hr⟩
  · rintro ⟨r,hr⟩
    exact ⟨iso r,hr⟩

theorem cl_span (a : O) : cl (Ideal.span {a}) = 1 := by
  by_cases ha : Ideal.span {a} = (0:Idl)
  · simp [ha,cl]
  exact (cl_principal ha).mpr ⟨iso.symm a,by rw [prin,iso.apply_symm_apply]⟩

theorem nonzero_of_norm (hi : 0 < I.absNorm) : I ≠ 0 := by
  intro h
  rw [h,map_zero] at hi
  exact lt_irrefl _ hi

theorem norm_pos (hi : I ≠ 0) : 0 < I.absNorm := Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mpr
  (mem_nonZeroDivisors_of_ne_zero hi)

theorem norm_int (n : ℕ) : (Ideal.span {(n:O)}).absNorm = n^2 := by
  have h : ((prin n).absNorm:ℤ) = (n:ℤ)^2 := by
    rw [norm_prin]
    simp
  rw [prin,map_natCast] at h
  exact_mod_cast h

theorem complement (hi : I ≠ 0) :
    ∃ J : Idl, J ≠ 0 ∧ I*J = Ideal.span {(I.absNorm:O)} ∧
      J.absNorm = I.absNorm ∧ cl I * cl J = 1 := by
  have hv : I ∣ Ideal.span {(I.absNorm:O)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.absNorm_mem I))
  obtain ⟨J,hj⟩ := hv
  have hn := norm_int I.absNorm
  rw [hj,map_mul,sq] at hn
  have hnorm := Nat.eq_of_mul_eq_mul_left (norm_pos hi) hn
  have hnz := nonzero_of_norm (hnorm.symm ▸ norm_pos hi : 0 < J.absNorm)
  refine ⟨J,hnz,hj.symm,hnorm,?_⟩
  rw [← cl_mul hi hnz,← hj,cl_span]

theorem equal_norm_dvd {I J : Idl} (h : I ∣ J) (hi : I ≠ 0)
    (he : I.absNorm = J.absNorm) : I = J := by
  obtain ⟨A,rfl⟩ := h
  rw [map_mul] at he
  have ha : A.absNorm = 1 := Nat.eq_of_mul_eq_mul_left (norm_pos hi)
    (by rw [Nat.mul_one]; exact he.symm)
  rw [Ideal.absNorm_eq_one_iff] at ha
  rw [ha,← Ideal.one_eq_top,mul_one]

theorem prime_of_norm {I : Idl} (hp : I.absNorm.Prime) : Prime I :=
  (Ideal.prime_iff_isPrime (nonzero_of_norm hp.pos)).mpr
    (Ideal.isPrime_of_irreducible_absNorm hp)


theorem discriminant : QuadraticAlgebra.discr (-9 : ℤ) 1 = -35 := by
  rw [QuadraticAlgebra.discr_def]
  norm_num

/-- The absolute number field discriminant, computed on the transported integral basis. -/
theorem numberField_discr : NumberField.discr K = -35 := by
  let e : R ≃ₐ[ℤ] O := QuadraticAlgebra.Int.algEquivIntegralClosure discFund
  let b := QuadraticAlgebra.basis (-9:ℤ) 1
  rw [← NumberField.discr_eq_discr K (b.map e.toLinearEquiv)]
  change Algebra.discr ℤ (e ∘ b) = -35
  rw [← Algebra.discr_eq_discr_of_algEquiv]
  exact Algebra.discr_quadraticAlgebra.trans discriminant

abbrev Cl := ClassGroup O
def w : R := ⟨0,1⟩
theorem w_irreducible : Irreducible w :=
  Conjectures.Goldbach.AntoImagInertTwoFfourCosetAndNonufdThirtyfive.2.1.2

def ram : Idl := rootId (0 : ZMod 3) (by decide)
def other : Idl := rootId (1 : ZMod 3) (by decide)

theorem ram_norm : ram.absNorm = 3 := norm_rootId _ _
theorem other_norm : other.absNorm = 3 := norm_rootId _ _
theorem ram_prime : Prime ram := prime_of_norm (by rw [ram_norm]; decide)
theorem other_prime : Prime other := prime_of_norm (by rw [other_norm]; decide)
theorem ram_ne : ram ≠ other := rootId_ne _ _ (by decide)
theorem ram_nz : ram ≠ 0 := ram_prime.ne_zero

theorem ram_nonprincipal : cl ram ≠ 1 := by
  intro he
  obtain ⟨a,ha⟩ := (cl_principal ram_nz).mp he
  apply (Conjectures.Goldbach.AntoImagInertTwoFfourCosetAndNonufdThirtyfive.1 a).2
  dsimp only
  rw [← norm_prin,← ha,ram_norm]
  rfl

theorem norm_small {a : R} (ha : (prin a).absNorm ≤ 8) : a.im = 0 := by
  have h : ((prin a).absNorm:ℤ) ≤ 8 := by exact_mod_cast ha
  rw [norm_prin] at h
  by_contra hn
  have h1 : 1 ≤ a.im^2 := by
    have : 0 < a.im^2 := sq_pos_of_ne_zero hn
    omega
  nlinarith [sq_nonneg (2*a.re+a.im)]

instance domR : IsDomain R := Function.Injective.isDomain iso iso.injective

variable {a b c r x : R}

theorem prin_mul (a b : R) : prin (a*b) = prin a * prin b := by
  rw [prin,prin,prin,map_mul,Ideal.span_singleton_mul_span_singleton]

theorem prin_neg (a : R) : prin (-a) = prin a := by
  rw [prin,prin,map_neg,Ideal.span_singleton_neg]

theorem prin_nz (h : a ≠ 0) : prin a ≠ 0 := by
  rw [ne_eq,prin,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]
  exact (map_ne_zero_iff iso iso.injective).mpr h

theorem prin_zero : prin 0 = 0 := by simp [prin]

theorem ne_of_prin (h : prin a ≠ 0) : a ≠ 0 := by rintro rfl;exact h prin_zero

theorem prin_unit (a : R) : prin a = 1 ↔ IsUnit a := by
  rw [prin,Ideal.one_eq_top,Ideal.span_singleton_eq_top,isUnit_map_iff]

theorem prin_dvd : prin a ∣ prin b ↔ a ∣ b := by
  rw [prin,prin,Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  refine ⟨fun h => ?_,fun h => map_dvd iso h⟩
  simpa only [RingEquiv.symm_apply_apply] using map_dvd iso.symm h

theorem units {x : R} (h : IsUnit x) : x = 1 ∨ x = -1 := by
  have hn := norm_prin x
  rw [(prin_unit x).mpr h,map_one] at hn
  norm_num at hn
  have hi : x.im = 0 := norm_small (by rw [(prin_unit x).mpr h,map_one];decide)
  have hr : x.re = 1 ∨ x.re = -1 := by
    rw [hi] at hn
    exact eq_or_eq_neg_of_sq_eq_sq _ _ (by nlinarith)
  rcases hr with e|e
  · exact Or.inl (QuadraticAlgebra.ext e hi)
  · exact Or.inr (QuadraticAlgebra.ext e hi)

theorem pair_sign (h : prin a = prin b) : b = a ∨ b = -a := by
  obtain ⟨u,rfl⟩ := dvd_dvd_iff_associated.mp
    (show a ∣ b ∧ b ∣ a from ⟨prin_dvd.mp h.dvd,prin_dvd.mp h.symm.dvd⟩)
  rcases units u.isUnit with he|he
  · left;rw [he,mul_one]
  · right;rw [he,mul_neg_one]

def coords : (ℤ × ℤ) ≃ R where
  toFun v := ⟨v.1,v.2⟩
  invFun a := (a.re,a.im)
  left_inv _ := rfl
  right_inv _ := rfl

def red (I : Idl) : R →+* O ⧸ I := (Ideal.Quotient.mk I).comp iso.toRingHom

theorem red_surj (I : Idl) : Function.Surjective (red I) :=
  Ideal.Quotient.mk_surjective.comp iso.surjective

theorem red_zero (I : Idl) (a : R) : red I a = 0 ↔ iso a ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem

theorem red_card (I : Idl) : Nat.card (O ⧸ I) = I.absNorm := by
  rw [Ideal.absNorm_apply]
  rfl

theorem red_finite {I : Idl} (hi : I ≠ 0) : Finite (O ⧸ I) :=
  Nat.finite_of_card_ne_zero ((red_card I).trans_ne (norm_pos hi).ne')

theorem max_prime (hp : Prime I) : I.IsMaximal :=
  ((Ideal.prime_iff_isPrime hp.ne_zero).mp hp).isMaximal hp.ne_zero

theorem coprime_distinct (hi : Prime I) (hj : Prime J) (hne : I ≠ J) :
    IsCoprime I J := by
  have := max_prime hi
  have := max_prime hj
  exact Ideal.isCoprime_of_isMaximal hne

theorem crt (hc : IsCoprime I J) (r : O ⧸ I) (s : O ⧸ J) :
    ∃ w : O ⧸ (I*J), ∀ a : R, red (I*J) a = w ↔ red I a = r ∧ red J a = s := by
  rw [Ideal.mul_eq_inf_of_isCoprime hc]
  let e := Ideal.quotientInfEquivQuotientProd I J hc
  refine ⟨e.symm (r,s), fun a => ?_⟩
  rw [← e.injective.eq_iff,e.apply_symm_apply]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

theorem red_iff_dvd (I : Idl) (a : R) : red I a = 0 ↔ I ∣ prin a := by
  rw [red_zero,Ideal.dvd_iff_le,prin,Ideal.span_singleton_le_iff_mem]

theorem norm_le_of_dvd (hd : I ∣ J) (hj : J ≠ 0) : I.absNorm ≤ J.absNorm :=
  Nat.le_of_dvd (norm_pos hj) (Ideal.absNorm.map_dvd hd)

theorem prime_norm (hp : Prime I) : 1 < I.absNorm := by
  have h := norm_pos hp.ne_zero
  have h1 : I.absNorm ≠ 1 := by
    intro he
    rw [Ideal.absNorm_eq_one_iff,← Ideal.one_eq_top] at he
    exact hp.not_isUnit (he.symm ▸ isUnit_one)
  omega

end Disc35
end
