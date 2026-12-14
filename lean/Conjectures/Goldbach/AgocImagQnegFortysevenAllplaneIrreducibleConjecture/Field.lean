import Mathlib

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Field.
For discriminant -47 both two and three split.
The five ideals of norms 1, 2, 2, 3 and 3 represent distinct classes.
-/

open Finset Filter Topology
noncomputable section
namespace Disc47

open NumberField
open scoped Classical nonZeroDivisors

-- The integral model follows Field23 from the ternary theorem of ji-jia.
-- Apache-2.0. Here the polynomial is X²-X+12.

abbrev R := QuadraticAlgebra ℤ (-12) 1
abbrev K := QuadraticAlgebra ℚ ((-12 : ℤ) : ℚ) ((1 : ℤ) : ℚ)

instance noRatRoot : Fact (∀ r : ℚ, r ^ 2 ≠ ((-12 : ℤ) : ℚ) + ((1 : ℤ) : ℚ) * r) := by
  constructor
  intro r h
  norm_num at h
  nlinarith [sq_nonneg (2*r-1)]

instance nf : NumberField K where

abbrev O := 𝓞 K
abbrev Idl := Ideal O

theorem discFund : Int.IsFundamentalDiscr (QuadraticAlgebra.discr (-12 : ℤ) 1) := by
  rw [QuadraticAlgebra.discr_def, Int.isFundamentalDiscr_iff_squarefree]
  left
  norm_num
  exact (by decide : Prime (-47 : ℤ)).squarefree

def iso : R ≃+* O :=
  (QuadraticAlgebra.Int.algEquivIntegralClosure discFund).toRingEquiv

def prin (a : R) : Idl := Ideal.span {iso a}

theorem norm_eq (a : R) :
    Algebra.norm ℤ (iso a) = a.re^2 + a.re*a.im + 12*a.im^2 := by
  change Algebra.norm ℤ (QuadraticAlgebra.Int.algEquivIntegralClosure discFund a) = _
  rw [Algebra.norm_eq_of_algEquiv,Algebra.norm_quadraticAlgebra_apply,QuadraticAlgebra.norm_def]
  ring

theorem norm_prin (a : R) :
    ((prin a).absNorm : ℤ) = a.re^2 + a.re*a.im + 12*a.im^2 := by
  rw [prin,Ideal.absNorm_span_singleton,norm_eq,Int.natCast_natAbs,abs_of_nonneg (by
    nlinarith [sq_nonneg (2*a.re+a.im),sq_nonneg a.im])]

theorem norm_cast (a : R) :
    ((prin a).absNorm : ℝ) = (a.re:ℝ)^2 + (a.re:ℝ)*a.im + 12*(a.im:ℝ)^2 := by
  exact_mod_cast norm_prin a

end Disc47
end

open Finset Filter Topology
noncomputable section
namespace Disc47

open NumberField
open scoped Classical nonZeroDivisors

def residue {q : ℕ} (u : ZMod q) (hu : u * u = ((-12 : ℤ) : ZMod q) + u) : O →+* ZMod q :=
  (QuadraticAlgebra.lift (a := (-12:ℤ)) (b := (1:ℤ)) ⟨u,by
    simpa only [zsmul_eq_mul,mul_one,Int.cast_one,one_mul] using hu⟩).toRingHom.comp iso.symm.toRingHom

theorem residue_iso {q : ℕ} (u : ZMod q) (hu : u * u = ((-12 : ℤ) : ZMod q) + u) (a : R) :
    residue u hu (iso a) = a.re + a.im * u := by
  rw [residue,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]
  change a.re • (1:ZMod q) + a.im • u = _
  simp [zsmul_eq_mul]

theorem residue_surj {q : ℕ} (u : ZMod q) (hu : u * u = ((-12 : ℤ) : ZMod q) + u) :
    Function.Surjective (residue u hu) := by
  intro x
  obtain ⟨m,rfl⟩ := ZMod.intCast_surjective x
  exact ⟨m,map_intCast _ _⟩

def rootId {q : ℕ} (u : ZMod q) (hu : u * u = ((-12 : ℤ) : ZMod q) + u) : Idl :=
  RingHom.ker (residue u hu)

theorem norm_rootId {q : ℕ} [NeZero q] (u : ZMod q) (hu : u * u = ((-12 : ℤ) : ZMod q) + u) :
    (rootId u hu).absNorm = q := by
  rw [Ideal.absNorm_apply,Submodule.cardQuot]
  exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective
    (residue_surj u hu)).toEquiv).trans (by rw [Nat.card_eq_fintype_card,ZMod.card])

theorem rootId_ne {q : ℕ} {u v : ZMod q} (hu : u * u = ((-12 : ℤ) : ZMod q) + u)
    (hv : v * v = ((-12 : ℤ) : ZMod q) + v) (h : u ≠ v) : rootId u hu ≠ rootId v hv := by
  intro e
  obtain ⟨m,hm⟩ := ZMod.intCast_surjective (-u)
  let a : R := ⟨m,1⟩
  have ha : iso a ∈ rootId u hu := by
    rw [rootId,RingHom.mem_ker,residue_iso]
    simp [a,hm]
  rw [e,rootId,RingHom.mem_ker,residue_iso] at ha
  simp [a,hm] at ha
  exact h (by linear_combination -ha)

end Disc47
end

open Finset Filter Topology
noncomputable section
namespace Disc47

open NumberField
open scoped Classical nonZeroDivisors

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

end Disc47
end

open Finset Filter Topology
noncomputable section
namespace Disc47

open NumberField
open scoped Classical nonZeroDivisors

def small (p : ℕ) : Prop := p = 1 ∨ p = 2 ∨ p = 3

theorem small_pos {p : ℕ} (h : small p) : 0 < p ∧ p ≤ 3 := by
  unfold small at h
  omega

theorem norm_table {p q a : ℕ} (hp : small p) (hq : small q)
    (h : p*q = a^2) : p = q ∧ a = p := by
  have h1 := Nat.mul_le_mul (small_pos hp).2 (small_pos hq).2
  have ha : a < 4 := by nlinarith
  have ht : ∀ p q a : Fin 4, (p.val = 1 ∨ p.val = 2 ∨ p.val = 3) →
      (q.val = 1 ∨ q.val = 2 ∨ q.val = 3) → p.val*q.val = a.val^2 →
      p.val = q.val ∧ a.val = p.val := by decide
  exact ht ⟨p,Nat.lt_succ_of_le (small_pos hp).2⟩ ⟨q,Nat.lt_succ_of_le (small_pos hq).2⟩
    ⟨a,ha⟩ hp hq h

theorem norm_small {a : R} (ha : (prin a).absNorm ≤ 9) : a.im = 0 := by
  have h : ((prin a).absNorm:ℤ) ≤ 9 := by exact_mod_cast ha
  rw [norm_prin] at h
  by_contra hn
  have h1 : 1 ≤ a.im^2 := by
    have : 0 < a.im^2 := sq_pos_of_ne_zero hn
    omega
  nlinarith [sq_nonneg (2*a.re+a.im)]

theorem small_principal {p q : ℕ} (hp : small p) (hq : small q)
    {a : R} (h : p*q = (prin a).absNorm) :
    p = q ∧ prin a = Ideal.span {(p:O)} := by
  have h3 := norm_small (h ▸ Nat.mul_le_mul (small_pos hp).2 (small_pos hq).2 :
    (prin a).absNorm ≤ 9)
  have hn : p*q = a.re.natAbs^2 := by
    rw [h]
    zify
    rw [norm_prin,h3]
    simp
  obtain ⟨h1,h2⟩ := norm_table hp hq hn
  refine ⟨h1,?_⟩
  have hf : a = (p:R) ∨ a = -(p:R) := by
    have hr : a.re = (p:ℤ) ∨ a.re = -(p:ℤ) := by omega
    rcases hr with e|e
    · left
      exact QuadraticAlgebra.ext (by simpa) (by simp [h3])
    · right
      exact QuadraticAlgebra.ext (by simpa) (by simp [h3])
  rcases hf with rfl | rfl <;> simp [prin]

theorem class_small_inj {I J : Idl} (hI : small I.absNorm) (hJ : small J.absNorm)
    (he : cl I = cl J) : I = J := by
  have hi := nonzero_of_norm (small_pos hI).1
  have hj := nonzero_of_norm (small_pos hJ).1
  obtain ⟨D,hd,hm,hn,hc⟩ := complement hi
  have h : cl (J*D) = 1 := by rw [cl_mul hj hd,← he,hc]
  obtain ⟨a,ha⟩ := (cl_principal (mul_ne_zero hj hd)).mp h
  have he' : I.absNorm * J.absNorm = (prin a).absNorm := by
    rw [← ha,map_mul,hn,mul_comm]
  apply mul_right_cancel₀ hd
  rw [hm,ha,(small_principal hI hJ he').2]

end Disc47
end

open Finset Filter Topology
noncomputable section
namespace Disc47

open NumberField
open scoped Classical nonZeroDivisors

def ram : Idl := rootId (0 : ZMod 2) (by decide)

theorem ram_norm : ram.absNorm = 2 := norm_rootId _ _

theorem root_pair (q : ℕ) [NeZero q] (u v : ZMod q)
    (hu : u*u = ((-12:ℤ):ZMod q) + u) (hv : v*v = ((-12:ℤ):ZMod q) + v) (hne : u ≠ v) :
    ∃ S : Finset Idl, S.card = 2 ∧ ∀ I ∈ S, I.absNorm = q := by
  refine ⟨{rootId u hu, rootId v hv},?_,?_⟩
  · simp [rootId_ne hu hv hne]
  simp [norm_rootId]

theorem five_small :
    ∃ S : Finset Idl, S.card = 5 ∧ ∀ I ∈ S, small I.absNorm := by
  obtain ⟨V,hv,hv'⟩ := root_pair 2 0 1 (by decide) (by decide) (by decide)
  obtain ⟨S,hs,hs'⟩ := root_pair 3 0 1 (by decide) (by decide) (by decide)
  have hvs : Disjoint V S := disjoint_left.mpr fun I h e => by
    have := hv' I h
    have := hs' I e
    omega
  have hn : 1 ∉ V ∪ S := by
    intro he
    rcases mem_union.mp he with h|h
    · simpa using hv' 1 h
    simpa using hs' 1 h
  refine ⟨insert 1 (V ∪ S),?_,fun I h => ?_⟩
  · rw [card_insert_of_notMem hn,card_union_of_disjoint hvs,hs,hv]
  simp only [mem_union,mem_insert] at h
  unfold small
  rcases h with rfl|h|h
  · simp
  · rw [hv' I h];omega
  · rw [hs' I h];omega

theorem class_lower : 5 ≤ classNumber K := by
  obtain ⟨S,hS,hs⟩ := five_small
  have hi : Set.InjOn cl S :=
    fun I hI J hJ e => class_small_inj (hs I hI) (hs J hJ) e
  have h := card_le_univ (S.image cl)
  rw [card_image_of_injOn hi,hS] at h
  exact h

end Disc47
end

open Finset Filter Topology
noncomputable section
namespace Disc47

open NumberField
open scoped Classical nonZeroDivisors

theorem equal_norm_dvd {I J : Idl} (h : I ∣ J) (hi : I ≠ 0)
    (he : I.absNorm = J.absNorm) : I = J := by
  obtain ⟨A,rfl⟩ := h
  rw [map_mul] at he
  have ha : A.absNorm = 1 := Nat.eq_of_mul_eq_mul_left (norm_pos hi)
    (by rw [Nat.mul_one]; exact he.symm)
  rw [Ideal.absNorm_eq_one_iff] at ha
  rw [ha,← Ideal.one_eq_top,mul_one]

theorem ram_nz : ram ≠ 0 := nonzero_of_norm (by rw [ram_norm]; norm_num)

theorem prime_of_norm {I : Idl} (hp : I.absNorm.Prime) : Prime I :=
  (Ideal.prime_iff_isPrime (nonzero_of_norm hp.pos)).mpr
    (Ideal.isPrime_of_irreducible_absNorm hp)

theorem ram_prime : Prime ram := prime_of_norm (by rw [ram_norm]; decide)

theorem ram_nonprincipal : cl ram ≠ 1 := by
  intro he
  obtain ⟨a,ha⟩ := (cl_principal ram_nz).mp he
  have h : (2:ℕ)*1 = (prin a).absNorm := by rw [← ha,ram_norm]
  exact (by decide : (2:ℕ) ≠ 1) (small_principal (by unfold small;omega)
    (by unfold small;omega) h).1

def other : Idl := rootId (1 : ZMod 2) (by decide)

theorem other_norm : other.absNorm = 2 := norm_rootId _ _
theorem other_prime : Prime other := prime_of_norm (by rw [other_norm];decide)
theorem ram_ne : ram ≠ other := rootId_ne _ _ (by decide)

end Disc47
end
