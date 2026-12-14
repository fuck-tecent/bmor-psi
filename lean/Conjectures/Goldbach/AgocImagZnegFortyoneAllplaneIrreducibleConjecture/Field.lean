import Mathlib

open Finset Filter Topology
noncomputable section
namespace Disc164

open NumberField
open scoped Classical nonZeroDivisors

-- The integral model follows Field23 from the ternary theorem of ji-jia.
-- Apache-2.0. Here the radicand is minus forty-one and the trace of the generator is zero.

abbrev R := Zsqrtd (-41)
abbrev T := QuadraticAlgebra ℤ (-41) 0
abbrev K := QuadraticAlgebra ℚ ((-41 : ℤ) : ℚ) ((0 : ℤ) : ℚ)

instance noRatRoot : Fact (∀ r : ℚ, r ^ 2 ≠ ((-41 : ℤ) : ℚ) + ((0 : ℤ) : ℚ) * r) := by
  constructor
  intro r h
  norm_num at h
  nlinarith [sq_nonneg r]

instance nf : NumberField K where

abbrev O := 𝓞 K
abbrev Idl := Ideal O

theorem discFund : Int.IsFundamentalDiscr (QuadraticAlgebra.discr (-41 : ℤ) 0) := by
  rw [QuadraticAlgebra.discr_def, Int.isFundamentalDiscr_iff_squarefree]
  right
  exact ⟨by decide,(by decide : Prime (-41 : ℤ)).squarefree,by decide⟩

def quadEquiv : R ≃+* T where
  toFun z := ⟨z.re,z.im⟩
  invFun z := ⟨z.re,z.im⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    apply QuadraticAlgebra.ext
    · rfl
    simp only [QuadraticAlgebra.im_mul,Zsqrtd.im_mul,zero_mul,add_zero]

def iso : R ≃+* O :=
  quadEquiv.trans (QuadraticAlgebra.Int.algEquivIntegralClosure discFund).toRingEquiv

def prin (a : R) : Idl := Ideal.span {iso a}

theorem norm_eq (a : R) :
    Algebra.norm ℤ (iso a) = a.re^2 + 41*a.im^2 := by
  change Algebra.norm ℤ (QuadraticAlgebra.Int.algEquivIntegralClosure discFund (quadEquiv a)) = _
  rw [Algebra.norm_eq_of_algEquiv,Algebra.norm_quadraticAlgebra_apply,QuadraticAlgebra.norm_def]
  simp [quadEquiv]
  ring

theorem norm_prin (a : R) :
    ((prin a).absNorm : ℤ) = a.re^2 + 41*a.im^2 := by
  rw [prin,Ideal.absNorm_span_singleton,norm_eq,Int.natCast_natAbs,abs_of_nonneg (by positivity)]

theorem norm_cast (a : R) :
    ((prin a).absNorm : ℝ) = (a.re:ℝ)^2 + 41*(a.im:ℝ)^2 := by
  exact_mod_cast norm_prin a

end Disc164
end

open Finset Filter Topology
noncomputable section
namespace Disc164

open NumberField
open scoped Classical nonZeroDivisors

def residue {q : ℕ} (u : ZMod q) (hu : u * u = ((-41 : ℤ) : ZMod q)) : O →+* ZMod q :=
  (Zsqrtd.lift (d := -41) ⟨u,hu⟩).comp iso.symm.toRingHom

theorem residue_iso {q : ℕ} (u : ZMod q) (hu : u * u = ((-41 : ℤ) : ZMod q)) (a : R) :
    residue u hu (iso a) = a.re + a.im * u := by
  rw [residue,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]
  rfl

theorem residue_surj {q : ℕ} (u : ZMod q) (hu : u * u = ((-41 : ℤ) : ZMod q)) :
    Function.Surjective (residue u hu) := by
  intro x
  obtain ⟨m,rfl⟩ := ZMod.intCast_surjective x
  exact ⟨m,map_intCast _ _⟩

def rootId {q : ℕ} (u : ZMod q) (hu : u * u = ((-41 : ℤ) : ZMod q)) : Idl :=
  RingHom.ker (residue u hu)

theorem norm_rootId {q : ℕ} [NeZero q] (u : ZMod q) (hu : u * u = ((-41 : ℤ) : ZMod q)) :
    (rootId u hu).absNorm = q := by
  rw [Ideal.absNorm_apply,Submodule.cardQuot]
  exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective
    (residue_surj u hu)).toEquiv).trans (by rw [Nat.card_eq_fintype_card,ZMod.card])

theorem rootId_ne {q : ℕ} {u v : ZMod q} (hu : u * u = ((-41 : ℤ) : ZMod q))
    (hv : v * v = ((-41 : ℤ) : ZMod q)) (h : u ≠ v) : rootId u hu ≠ rootId v hv := by
  intro e
  obtain ⟨m,hm⟩ := ZMod.intCast_surjective (-u)
  let a : R := ⟨m,1⟩
  have ha : iso a ∈ rootId u hu := by
    rw [rootId,RingHom.mem_ker,residue_iso]
    simp [a,hm]
  rw [e,rootId,RingHom.mem_ker,residue_iso] at ha
  simp [a,hm] at ha
  exact h (by linear_combination -ha)

end Disc164
end

open Finset Filter Topology
noncomputable section
namespace Disc164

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

end Disc164
end

open Finset Filter Topology
noncomputable section
namespace Disc164

open NumberField
open scoped Classical nonZeroDivisors

def small (p : ℕ) : Prop := p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7

theorem small_pos {p : ℕ} (h : small p) : 0 < p ∧ p ≤ 7 := by
  unfold small at h
  omega

theorem norm_table {p q a b : ℕ} (hp : small p) (hq : small q)
    (h : p*q = a^2 + 41*b^2) : p = q ∧ a = p ∧ b = 0 := by
  have h1 := Nat.mul_le_mul (small_pos hp).2 (small_pos hq).2
  have ha : a < 8 := by nlinarith
  have hb : b < 2 := by nlinarith
  have ht : ∀ p q : Fin 8, ∀ a : Fin 8, ∀ b : Fin 2,
      (p.val = 1 ∨ p.val = 2 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 7) →
      (q.val = 1 ∨ q.val = 2 ∨ q.val = 3 ∨ q.val = 5 ∨ q.val = 7) →
      p.val*q.val = a.val^2 + 41*b.val^2 →
      p.val = q.val ∧ a.val = p.val ∧ b.val = 0 := by decide
  exact ht ⟨p,Nat.lt_succ_of_le (small_pos hp).2⟩ ⟨q,Nat.lt_succ_of_le (small_pos hq).2⟩ ⟨a,ha⟩ ⟨b,hb⟩ hp hq h

theorem small_principal {p q : ℕ} (hp : small p) (hq : small q)
    {a : R} (h : p*q = (prin a).absNorm) :
    p = q ∧ prin a = Ideal.span {(p:O)} := by
  have hn : p*q = a.re.natAbs^2 + 41*a.im.natAbs^2 := by
    rw [h]
    have hg := norm_prin a
    zify
    simp only [sq_abs]
    exact hg
  obtain ⟨h1,h2,h3⟩ := norm_table hp hq hn
  refine ⟨h1,?_⟩
  have hf : a = (p:R) ∨ a = -(p:R) := by
    have hr : a.re = (p:ℤ) ∨ a.re = -(p:ℤ) := by omega
    rcases hr with e|e
    · left
      exact Zsqrtd.ext (by simpa) (by simp;omega)
    · right
      exact Zsqrtd.ext (by simpa) (by simp;omega)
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

end Disc164
end

open Finset Filter Topology
noncomputable section
namespace Disc164

open NumberField
open scoped Classical nonZeroDivisors

def ram : Idl := rootId (1 : ZMod 2) (by decide)

theorem ram_norm : ram.absNorm = 2 := norm_rootId _ _

theorem root_pair (q : ℕ) [NeZero q] (u v : ZMod q)
    (hu : u*u = ((-41:ℤ):ZMod q)) (hv : v*v = ((-41:ℤ):ZMod q)) (hne : u ≠ v) :
    ∃ S : Finset Idl, S.card = 2 ∧ ∀ I ∈ S, I.absNorm = q := by
  refine ⟨{rootId u hu, rootId v hv},?_,?_⟩
  · simp [rootId_ne hu hv hne]
  simp [norm_rootId]

theorem eight_small :
    ∃ S : Finset Idl, S.card = 8 ∧ ∀ I ∈ S, small I.absNorm := by
  obtain ⟨S,hs,hs'⟩ := root_pair 3 1 2 (by decide) (by decide) (by decide)
  obtain ⟨T,ht,ht'⟩ := root_pair 5 2 3 (by decide) (by decide) (by decide)
  obtain ⟨U,hu,hu'⟩ := root_pair 7 1 6 (by decide) (by decide) (by decide)
  let V : Finset Idl := {1,ram}
  have hr : (1:Idl) ≠ ram := fun e => by
    have h := congrArg Ideal.absNorm e
    rw [map_one,ram_norm] at h
    contradiction
  have hv : V.card = 2 := by
    unfold V
    rw [card_insert_of_notMem (by simpa only [mem_singleton] using hr),card_singleton]
  have hv' (I : Idl) (hi : I ∈ V) : I.absNorm = 1 ∨ I.absNorm = 2 := by
    rcases (show I = 1 ∨ I = ram by simpa [V] using hi) with rfl|rfl
    · exact Or.inl (map_one _)
    · exact Or.inr ram_norm
  have hvs : Disjoint V S := disjoint_left.mpr fun I h e => by
    have := hv' I h
    have := hs' I e
    omega
  have htU : Disjoint T U := disjoint_left.mpr fun I h e => by
    have := ht' I h
    have := hu' I e
    omega
  have hd : Disjoint (V ∪ S) (T ∪ U) := by
    apply disjoint_left.mpr
    intro I h e
    have h₁ : I.absNorm ≤ 3 := (mem_union.mp h).elim
      (fun hh => by have := hv' I hh; omega) (fun hh => (hs' I hh).le)
    rcases mem_union.mp e with he|he
    · rw [ht' I he] at h₁; omega
    · rw [hu' I he] at h₁; omega
  refine ⟨(V ∪ S) ∪ (T ∪ U),?_,fun I h => ?_⟩
  · rw [card_union_of_disjoint hd, card_union_of_disjoint hvs,
      card_union_of_disjoint htU,hs,ht,hu,hv]
  simp only [mem_union] at h
  unfold small
  rcases h with (h|h)|(h|h)
  · have := hv' I h
    omega
  · exact Or.inr (Or.inr (Or.inl (hs' I h)))
  · rw [ht' I h]; omega
  · rw [hu' I h]; omega

theorem class_lower : 8 ≤ classNumber K := by
  obtain ⟨S,hS,hs⟩ := eight_small
  have hi : Set.InjOn cl S :=
    fun I hI J hJ e => class_small_inj (hs I hI) (hs J hJ) e
  have h := card_le_univ (S.image cl)
  rw [card_image_of_injOn hi,hS] at h
  exact h

end Disc164
end

open Finset Filter Topology
noncomputable section
namespace Disc164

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

theorem two_in_ram : (2:O) ∈ ram := by
  simpa only [ram_norm,Nat.cast_ofNat] using Ideal.absNorm_mem ram

theorem ram_sq : ram^2 = Ideal.span {(2:O)} := by
  refine equal_norm_dvd ?_ (pow_ne_zero 2 ram_nz) ?_
  · rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,sq]
    have h₁ : iso (⟨1,1⟩:R) ∈ ram := by
      rw [ram,rootId,RingHom.mem_ker,residue_iso]
      decide
    have h₂ : iso (⟨1,-1⟩:R) ∈ ram := by
      rw [ram,rootId,RingHom.mem_ker,residue_iso]
      decide
    have he : (2:O) =
        iso (⟨1,1⟩:R) * iso (⟨1,-1⟩:R) - 10 * (2*2) := by
      rw [← map_mul,show (⟨1,1⟩:R) * ⟨1,-1⟩ = 42 by decide,map_ofNat]
      ring
    rw [he]
    exact sub_mem (Ideal.mul_mem_mul h₁ h₂)
      (Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul two_in_ram two_in_ram))
  · rw [map_pow,ram_norm]
    simpa using (norm_int 2).symm

theorem norm_two_unique {I : Idl} (hi : I.absNorm = 2) : I = ram := by
  have hp := prime_of_norm (show I.absNorm.Prime by rw [hi];decide)
  have ht : I ∣ ram^2 := by
    rw [ram_sq,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    simpa only [hi,Nat.cast_ofNat] using Ideal.absNorm_mem I
  exact equal_norm_dvd (hp.dvd_of_dvd_pow ht) hp.ne_zero (hi.trans ram_norm.symm)

end Disc164
end
