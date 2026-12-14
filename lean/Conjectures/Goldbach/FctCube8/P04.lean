import Conjectures.Goldbach.FctCube8.P03
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Sqrt
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Ring.Basic

/- K4SmallIdeals -/
section Bundled_K4SmallIdeals

open NumberField Module Ideal
open scoped nonZeroDivisors

namespace FctCube8.K4

variable {K : Type*} [Field K] [NumberField K]

theorem principal_of_prime_norm_member {I : Ideal (𝓞 K)} (hI : I.IsPrime) {x : 𝓞 K}
    (hx : x ∈ I) (hn : (Algebra.norm ℤ x).natAbs.Prime) : Submodule.IsPrincipal I := by
  have hnorm : (Ideal.absNorm (Ideal.span {x})).Prime := by
    rw [Ideal.absNorm_span_singleton]; exact hn
  have hp := Ideal.isPrime_of_irreducible_absNorm hnorm.prime.irreducible
  have hne : Ideal.span {x} ≠ ⊥ := by
    intro h
    rw [h,Ideal.absNorm_bot] at hnorm
    exact hnorm.ne_zero rfl
  exact ⟨⟨x,((hp.isMaximal hne).eq_of_le hI.ne_top (I.span_singleton_le_iff_mem.mpr hx)).symm⟩⟩

theorem prime_containing_two {b : 𝓞 K} (hb : b^4=3) (hd : finrank ℚ K=4)
    {I : Ideal (𝓞 K)} (hI : I.IsPrime) (h2 : (2:𝓞 K) ∈ I) : Submodule.IsPrincipal I := by
  have h : (b-1)^4 ∈ I := by
    rw [show (b-1)^4=2*(2-2*b^3+3*b^2-2*b) by linear_combination hb]
    exact I.mul_mem_right _ h2
  apply principal_of_prime_norm_member hI (hI.mem_of_pow_mem (n:=4) h)
  rw [norm_shift hb hd]; decide

theorem prime_containing_three {b : 𝓞 K} (hb : b^4=3) (hd : finrank ℚ K=4)
    {I : Ideal (𝓞 K)} (hI : I.IsPrime) (h3 : (3:𝓞 K) ∈ I) : Submodule.IsPrincipal I := by
  have h : b^4 ∈ I := by rw [hb]; exact h3
  apply principal_of_prime_norm_member hI (hI.mem_of_pow_mem (n:=4) h)
  rw [norm_root hb hd]; decide

theorem finite_residue_incompatible {L : Type*} [Field L] {x : L} (hx : x^4=3)
    {q : ℕ} (hq : q=5 ∨ q=7) (hf : x^q=x) (hc : (q:L)=0) : False := by
  rcases hq with rfl|rfl
  · have e : (3:L)^2=3 := by
      calc
        _ = x^8 := by rw [← hx,← pow_mul]
        _ = x^5*x^3 := by ring
        _ = x^4 := by rw [hf]; ring
        _ = 3 := hx
    norm_num at hc
    exact one_ne_zero (α:=L) (by linear_combination e - hc)
  · have h2 : x^2=(3:L)^2 := by
      calc
        _ = x^7*x := by rw [hf]; ring
        _ = (x^4)^2 := by ring
        _ = (3:L)^2 := by rw [hx]
    have e : ((3:L)^2)^2=3 := by rw [← h2,← pow_mul]; exact hx
    norm_num at hc
    exact one_ne_zero (α:=L) (by linear_combination e - 11 * hc)

theorem not_norm_five_seven {b : 𝓞 K} (hb : b^4=3)
    {I : Ideal (𝓞 K)} (hI : I.IsPrime) (hI0 : I≠⊥)
    (hn : Ideal.absNorm I=5 ∨ Ideal.absNorm I=7) : False := by
  let : I.IsMaximal := hI.isMaximal hI0
  let := Ideal.Quotient.field I
  have he : Nat.card ((𝓞 K) ⧸ I) = Ideal.absNorm I := by
    rw [Ideal.absNorm_of_ne_bot hI0,Submodule.cardQuot_apply]
  have hp : 0 < Nat.card ((𝓞 K) ⧸ I) := by omega
  let : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero hp.ne'
  let := Fintype.ofFinite ((𝓞 K) ⧸ I)
  rw [Nat.card_eq_fintype_card] at he
  have heq : (Ideal.Quotient.mk I b)^4 = 3 := by rw [← map_pow,hb]; exact map_ofNat _ _
  apply finite_residue_incompatible heq hn
  · rw [← he]; exact FiniteField.pow_card _
  · rw [← map_natCast (Ideal.Quotient.mk I),Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.absNorm_mem I

theorem small_prime_principal {b : 𝓞 K} (hb : b^4=3) (hd : finrank ℚ K=4)
    {I : Ideal (𝓞 K)} (hI : I.IsPrime) (hI0 : I≠⊥)
    (hn : Ideal.absNorm I≤9) : Submodule.IsPrincipal I := by
  have h0 : Ideal.absNorm I ≠ 0 := by
    rw [Ne,Ideal.absNorm_eq_zero_iff]; exact hI0
  have h1 : Ideal.absNorm I ≠ 1 := by
    rw [Ne,Ideal.absNorm_eq_one_iff]; exact hI.ne_top
  have h := Ideal.absNorm_mem I
  have h2 := prime_containing_two hb hd hI
  have h3 := prime_containing_three hb hd hI
  have hs : Ideal.absNorm I=2 ∨ Ideal.absNorm I=3 ∨ Ideal.absNorm I=4 ∨
      (Ideal.absNorm I=5 ∨ Ideal.absNorm I=7) ∨ Ideal.absNorm I=6 ∨
      Ideal.absNorm I=8 ∨ Ideal.absNorm I=9 := by omega
  rcases hs with hh|hh|hh|hh|hh|hh|hh
  · rw [hh] at h; exact h2 (by simpa using h)
  · rw [hh] at h; exact h3 (by simpa using h)
  · rw [hh,show ((4:ℕ):𝓞 K)=2^2 by norm_num] at h
    exact h2 (hI.mem_of_pow_mem _ h)
  · exact (not_norm_five_seven hb hI hI0 hh).elim
  · rw [hh,show ((6:ℕ):𝓞 K)=2*3 by norm_num] at h
    exact (hI.mem_or_mem h).elim h2 h3
  · rw [hh,show ((8:ℕ):𝓞 K)=2^3 by norm_num] at h
    exact h2 (hI.mem_of_pow_mem _ h)
  · rw [hh,show ((9:ℕ):𝓞 K)=3^2 by norm_num] at h
    exact h3 (hI.mem_of_pow_mem _ h)

end FctCube8.K4

end Bundled_K4SmallIdeals

/- K4IdealCancel -/
section Bundled_K4IdealCancel

open NumberField Module Ideal
open scoped nonZeroDivisors

namespace FctCube8.K4

variable {K : Type*} [Field K] [NumberField K]

theorem all_small_principal {b : 𝓞 K} (hb : b^4=3) (hd : finrank ℚ K=4)
    {I : Ideal (𝓞 K)} (h0 : I≠0) (hn : Ideal.absNorm I ≤ 9) :
    Submodule.IsPrincipal I := by
  have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero
    (fun h => h0 (Ideal.absNorm_eq_zero_iff.mp h))
  have ha : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors I,
      P ∈ Ideal.isPrincipalSubmonoid (𝓞 K) := by
    intro P hp
    obtain ⟨hp',hdiv⟩ := (Ideal.mem_normalizedFactors_iff h0).mp hp
    have hdv : P ∣ I := Ideal.dvd_iff_le.mpr hdiv
    have hP : P ≠ 0 := ne_zero_of_dvd_ne_zero h0 hdv
    exact Ideal.mem_isPrincipalSubmonoid_iff.mpr
      (small_prime_principal hb hd hp' hP ((Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hdv)).trans hn))
  have h := (Ideal.isPrincipalSubmonoid (𝓞 K)).multiset_prod_mem _ ha
  rw [Ideal.prod_normalizedFactors_eq_self h0] at h
  exact h

theorem cancel_principal {I J : Ideal (𝓞 K)} {a : 𝓞 K} (hJ : J≠0)
    (h : Ideal.span {a} = I*J) (hp : Submodule.IsPrincipal J) :
    Submodule.IsPrincipal I := by
  obtain ⟨⟨b,hb⟩⟩ := hp
  change J=Ideal.span {b} at hb
  have hv : b ∣ a := by
    rw [← Ideal.mem_span_singleton,← hb,← Ideal.span_singleton_le_iff_mem,h]
    exact Ideal.mul_le_right
  obtain ⟨c,hc⟩ := hv
  refine ⟨⟨c,?_⟩⟩
  change I=Ideal.span {c}
  apply mul_right_cancel₀ hJ
  rw [← h,hb,Ideal.span_singleton_mul_span_singleton,hc,mul_comm]

end FctCube8.K4

end Bundled_K4IdealCancel

/- K4MinkowskiArithmetic -/
section Bundled_K4MinkowskiArithmetic

open scoped Real

namespace FctCube8.K4

theorem complex_count {r s : ℕ} (h : r+2*s=4)
    (hs : (-6912:ℤ).sign = (-1:ℤ)^s) : s=1 := by
  have he : s=0 ∨ s=1 ∨ s=2 := by omega
  rw [show (-6912:ℤ).sign = -1 by decide] at hs
  rcases he with rfl|rfl|rfl <;> norm_num at *

theorem quartic_minkowski_bound :
    (4/π)^1 * ((Nat.factorial 4:ℝ) / (4:ℝ)^4 * Real.sqrt |((-6912:ℤ):ℝ)|) < 10 := by
  have hs : Real.sqrt 6912 < 83.2 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).mpr
    norm_num
  norm_num [Nat.factorial]
  rw [div_mul_eq_mul_div,div_lt_iff₀ Real.pi_pos]
  linarith only [hs,Real.pi_gt_d2]

theorem natural_below {n : ℕ}
    (h : (n:ℝ) ≤ (4/π)^1 * ((Nat.factorial 4:ℝ) / (4:ℝ)^4 *
      Real.sqrt |((-6912:ℤ):ℝ)|)) : n ≤ 9 := by
  have h' : (n:ℝ) < (10:ℝ) := h.trans_lt quartic_minkowski_bound
  have h'' : n<10 := by exact_mod_cast h'
  omega

end FctCube8.K4

end Bundled_K4MinkowskiArithmetic

/- K4Principal -/
section Bundled_K4Principal

open NumberField NumberField.InfinitePlace Module Ideal
open scoped nonZeroDivisors Real

namespace FctCube8.K4

variable {K : Type*} [Field K] [NumberField K]

theorem complex_places {b : K} (hb : b^4=3) (hd : finrank ℚ K=4) :
    nrComplexPlaces K=1 := by
  have h := NumberField.sign_discr K
  rw [discr_K hb hd] at h
  exact complex_count ((card_add_two_mul_card_eq_rank K).trans hd) h

theorem principal_ring {b : 𝓞 K} (hb : b^4=3) (hd : finrank ℚ K=4) :
    IsPrincipalIdealRing (𝓞 K) := by
  constructor
  intro I
  by_cases hI : I=0
  · rw [hI,Ideal.zero_eq_bot]; infer_instance
  let P : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hI⟩
  obtain ⟨_,⟨a,ha,rfl⟩,ha0,hN⟩ :=
    exists_ne_zero_mem_ideal_of_norm_le_mul_sqrt_discr K (FractionalIdeal.mk0 K P)
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr (I.span_singleton_le_iff_mem.mpr ha)
  have hJ0 : J≠0 := by
    intro hz
    rw [hz,mul_zero,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot] at hJ
    exact ha0 (by rw [hJ,map_zero])
  have hb' := coe_root hb
  rw [Algebra.linearMap_apply,← FractionalIdeal.absNorm_span_singleton (𝓞 K),
    ← FractionalIdeal.coeIdeal_span_singleton,FractionalIdeal.coeIdeal_absNorm,
    FractionalIdeal.coe_mk0,FractionalIdeal.coeIdeal_absNorm,hJ,map_mul,
    Rat.cast_natCast,Rat.cast_natCast,Nat.cast_mul,complex_places hb' hd,
    hd,discr_K hb' hd] at hN
  have hp : (0:ℝ) < (Ideal.absNorm I:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun he => hI (Ideal.absNorm_eq_zero_iff.mp he))
  apply cancel_principal hJ0 hJ
  apply all_small_principal hb hd hJ0
  apply natural_below
  apply le_of_mul_le_mul_left _ hp
  exact hN.trans_eq (by change (Ideal.absNorm I:ℝ) * _ * _ / _ * _ = _; ring)

theorem quartic_pid : IsPrincipalIdealRing (𝓞 QuarticField) :=
  principal_ring quarticRoot_four quartic_degree

theorem quartic_class_card : Nat.card (ClassGroup (𝓞 QuarticField)) = 1 := by
  let : IsPrincipalIdealRing (𝓞 QuarticField) := quartic_pid
  rw [Nat.card_eq_fintype_card]
  exact card_classGroup_eq_one

noncomputable abbrev quartic_gcd : NormalizedGCDMonoid (𝓞 QuarticField) := by
  let : IsPrincipalIdealRing (𝓞 QuarticField) := quartic_pid
  exact Classical.choice inferInstance

end FctCube8.K4

end Bundled_K4Principal

/- C5Closed -/
section Bundled_C5Closed

namespace FctCube8.K4
open NumberField

theorem octic_diagonal : Bruin.OcticDiagonal := by
  let _ : IsPrincipalIdealRing (𝓞 QuarticField) := quartic_pid
  exact octic_of_number_field

theorem class1999 : Class1999 := Bruin.class1999_of_octic octic_diagonal

end FctCube8.K4

end Bundled_C5Closed

/- Bruin03Local -/
section Bundled_Bruin03Local

namespace FctCube8.Bruin03

structure Sextic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ

def Sextic.ev (F : Sextic) {R : Type} [CommRing R] (s t : R) : R :=
  F.a*s^6 + F.b*s^5*t + F.c*s^4*t^2 + F.d*s^3*t^3 +
  F.e*s^2*t^4 + F.f*s*t^5 + F.g*t^6

theorem Sextic.homog (F : Sextic) {R : Type} [CommRing R] (s t u : R) :
    F.ev (s*u) (t*u) = F.ev s t * (u^3)^2 := by
  unfold Sextic.ev
  ring

theorem Sextic.intCast (F : Sextic) {R : Type} [CommRing R] (s t : ℤ) :
    ((F.ev s t : ℤ) : R) = F.ev (s : R) (t : R) := by
  unfold Sextic.ev
  push_cast
  rfl

theorem unit_of_not_dvd (p k : ℕ) (hp : Nat.Prime p) (s : ℤ)
    (hs : ¬p ∣ s.natAbs) : IsUnit (s : ZMod (p^k)) := by
  have hu : IsUnit (s.natAbs : ZMod (p^k)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hs).symm.pow_right k)
  rcases Int.natAbs_eq s with h | h
  · have he : (s : ZMod (p^k)) = (s.natAbs : ZMod (p^k)) := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ZMod (p^k)) h
    rw [he]
    exact hu
  · have he : (s : ZMod (p^k)) = -(s.natAbs : ZMod (p^k)) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast : ℤ → ZMod (p^k)) h
    rw [he]
    exact hu.neg

theorem unit_or_unit (p k : ℕ) (hp : Nat.Prime p) {s t : ℤ} (hst : IsCoprime s t) :
    IsUnit (s : ZMod (p^k)) ∨ IsUnit (t : ZMod (p^k)) := by
  by_cases hs : p ∣ s.natAbs
  · right
    apply unit_of_not_dvd p k hp
    intro ht
    have hd := Nat.dvd_gcd hs ht
    rw [(Int.isCoprime_iff_nat_coprime.mp hst).gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  · exact Or.inl (unit_of_not_dvd p k hp s hs)

def Sextic.NoPrimitiveSquare (F : Sextic) : Prop :=
  ∀ s t : ℤ, IsCoprime s t → ¬IsSquare (F.ev s t)

theorem Sextic.localObstruction (F : Sextic) (p k : ℕ) (hp : Nat.Prime p)
    (bad : ZMod (p^k) → Prop)
    (disc : ∀ y, ¬bad (y^2))
    (marks : ∀ u, bad (F.ev 1 u) ∧ bad (F.ev u 1)) :
    F.NoPrimitiveSquare := by
  intro s t hst hsq
  have h : IsSquare (F.ev (s : ZMod (p^k)) (t : ZMod (p^k))) := by
    rw [← F.intCast]
    exact hsq.map (Int.castRingHom (ZMod (p^k)))
  have scaled (u : ZMod (p^k)) : ¬bad (F.ev ((s : ZMod (p^k))*u) ((t : ZMod (p^k))*u)) := by
    rw [F.homog]
    obtain ⟨y, hy⟩ := (isSquare_iff_exists_sq _).mp (h.mul (IsSquare.sq (u^3)))
    rw [hy]
    exact disc y
  rcases unit_or_unit p k hp hst with hs | ht
  · obtain ⟨u, hu⟩ := hs.exists_right_inv
    have hc := scaled u
    rw [hu] at hc
    exact hc (marks _).1
  · obtain ⟨u, hu⟩ := ht.exists_right_inv
    have hc := scaled u
    rw [hu] at hc
    exact hc (marks _).2

theorem Sextic.NoPrimitiveSquare.affine {F : Sextic} (h : F.NoPrimitiveSquare)
    (x : ℚ) : ¬IsSquare (F.ev x 1) := by
  intro hs
  apply h x.num (x.den : ℤ) (Int.isCoprime_iff_nat_coprime.mpr (by simpa using x.reduced))
  apply Rat.isSquare_intCast_iff.mp
  rw [F.intCast, Int.cast_natCast]
  have he := F.homog x 1 (x.den : ℚ)
  rw [Rat.mul_den_eq_num, one_mul] at he
  rw [he]
  exact hs.mul (IsSquare.sq _)

theorem Sextic.NoPrimitiveSquare.infinity {F : Sextic} (h : F.NoPrimitiveSquare) :
    ¬IsSquare (F.ev (1 : ℚ) 0) := by
  have h0 : IsCoprime (1 : ℤ) 0 := ⟨1,0,by norm_num⟩
  have he := F.intCast (R := ℚ) 1 0
  rw [Int.cast_one, Int.cast_zero] at he
  rw [← he, Rat.isSquare_intCast_iff]
  exact h 1 0 h0

def C1  : Sextic := ⟨1,0,15,0,-45,0,-27⟩
def C2  : Sextic := ⟨-1,0,-15,0,45,0,27⟩
def C5  : Sextic := ⟨1,0,0,40,0,0,-32⟩
def C6  : Sextic := ⟨-1,0,0,-40,0,0,32⟩
def C7  : Sextic := ⟨1,6,-15,20,15,30,-17⟩
def C8  : Sextic := ⟨-1,-6,15,-20,-15,-30,17⟩
def C9  : Sextic := ⟨1,-6,45,-180,135,162,-405⟩
def C10 : Sextic := ⟨-1,6,-45,180,-135,-162,405⟩
def C11 : Sextic := ⟨2,0,30,0,-90,0,-54⟩
def C12 : Sextic := ⟨-2,0,-30,0,90,0,54⟩

set_option maxHeartbeats 1200000 in
theorem exclude_C2 : C2.NoPrimitiveSquare := by
  apply C2.localObstruction 2 4 Nat.prime_two (fun v => v.val % 4 = 3 ∨ v = 8)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1200000 in
theorem exclude_C6 : C6.NoPrimitiveSquare := by
  apply C6.localObstruction 3 3 Nat.prime_three (fun v => v.val % 3 = 2 ∨ v = 18)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1200000 in
theorem exclude_C8 : C8.NoPrimitiveSquare := by
  apply C8.localObstruction 3 3 Nat.prime_three (fun v => v.val % 3 = 2 ∨ v = 18)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1200000 in
theorem exclude_C10 : C10.NoPrimitiveSquare := by
  apply C10.localObstruction 2 4 Nat.prime_two (fun v =>
    v.val % 8 = 5 ∨ v.val % 8 = 7 ∨ v = 8)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1200000 in
theorem exclude_C11 : C11.NoPrimitiveSquare := by
  apply C11.localObstruction 3 4 Nat.prime_three (fun v => v.val % 3 = 2 ∨ v = 27)
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 1200000 in
theorem exclude_C12 : C12.NoPrimitiveSquare := by
  apply C12.localObstruction 2 6 Nat.prime_two (fun v => v.val % 8 = 6 ∨ v = 48)
  · decide +kernel
  · decide +kernel

end FctCube8.Bruin03

end Bundled_Bruin03Local

/- Bruin03Table -/
section Bundled_Bruin03Table

namespace FctCube8.Bruin03

def C3 : Sextic := ⟨0,6,0,0,0,72,0⟩
def C4 : Sextic := ⟨0,18,0,0,0,24,0⟩

def A9 (s t : ℚ) : ℚ :=
  9*s^6 - 18*t*s^5 + 45*t^2*s^4 - 60*t^3*s^3 + 15*t^4*s^2 + 6*t^5*s - 5*t^6

def G1 (s t : ℚ) : ℚ :=
  -((s^2+2*t*s+3*t^2)*(s^2-2*t*s+3*t^2)*(s^2+6*t*s+3*t^2)*(s^2-6*t*s+3*t^2))

def G5 (s t : ℚ) : ℚ := -8*t*s*(s^3-16*t^3)*(s^3+2*t^3)

def G7 (s t : ℚ) : ℚ :=
  2*(s^4-4*t*s^3-6*t^2*s^2+4*t^3*s-7*t^4)*(s^4+6*t^2*s^2-8*t^3*s-3*t^4)

def G9 (s t : ℚ) : ℚ :=
  -2*(3*s^4-6*t^2*s^2+8*t^3*s-t^4)*(3*s^4-12*t*s^3+6*t^2*s^2-4*t^3*s+3*t^4)

def EitherSign (z q : ℚ) : Prop := z^2=q ∨ z^2= -q

def Table (v z : ℚ) : Prop :=
  ∃ s t : ℚ,
    (EitherSign z (C1.ev s t) ∧ v = G1 s t) ∨
    EitherSign z (C3.ev s t) ∨
    EitherSign z (C4.ev s t) ∨
    (EitherSign z (C5.ev s t) ∧ v = G5 s t) ∨
    (EitherSign z (C7.ev s t) ∧ v = G7 s t) ∨
    (EitherSign z (A9 s t) ∧ v = G9 s t) ∨
    EitherSign z (8*C1.ev s t)

def TableComplete : Prop :=
  ∀ (x : ℕ) (v : ℤ) (z : ℕ), 1 < x → 1 < v.natAbs → 1 < z →
    x.Coprime v.natAbs → x.Coprime z → v.natAbs.Coprime z →
    (z : ℤ)^8 + v^3 = (x : ℤ)^2 → Table (v : ℚ) (z : ℚ)

structure PointBounds : Prop where
  x1 : ∀ X : ℚ, ¬IsSquare (C1.ev X 1)
  x3 : ∀ X : ℚ, IsSquare (C3.ev X 1) → X=0
  x4 : ∀ X : ℚ, IsSquare (C4.ev X 1) → X=0
  x5 : ∀ X : ℚ, IsSquare (C5.ev X 1) → X=0 ∨ X=1
  x7 : ∀ X : ℚ, IsSquare (C7.ev X 1) → X=1/2
  x9 : ∀ X : ℚ, IsSquare (C9.ev X 1) → X=9/2

theorem c9_map (s t : ℚ) : C9.ev (3*s) t = 81*A9 s t := by
  norm_num [C9, Sextic.ev, A9]
  ring

theorem Sextic.affine_of_sq {F : Sextic} {z s t : ℚ} (ht : t ≠ 0)
    (h : z^2 = F.ev s t) : IsSquare (F.ev (s/t) 1) := by
  rw [div_eq_mul_inv, ← mul_inv_cancel₀ ht, F.homog, ← h]
  exact (IsSquare.sq _).mul (IsSquare.sq _)

theorem Sextic.NoPrimitiveSquare.not_rat {F : Sextic} (h : F.NoPrimitiveSquare)
    {z s t : ℚ} (hz : z ≠ 0) (he : z^2 = F.ev s t) : False := by
  by_cases ht : t = 0
  · subst t
    by_cases hs : s = 0
    · subst s
      simp [Sextic.ev, hz] at he
    apply h.infinity
    have hm := F.homog s 0 s⁻¹
    rw [mul_inv_cancel₀ hs, zero_mul, ← he] at hm
    rw [hm]
    exact (IsSquare.sq _).mul (IsSquare.sq _)
  exact h.affine _ (Sextic.affine_of_sq ht he)

theorem untwist {F G : Sextic} {s t z : ℚ} (hz : z ≠ 0)
    (hn : G.NoPrimitiveSquare) (hneg : G.ev s t = -F.ev s t)
    (h : EitherSign z (F.ev s t)) : z^2 = F.ev s t := by
  rcases h with he | he
  · exact he
  · exact (hn.not_rat hz (he.trans hneg.symm)).elim

theorem corrected_row {s t z : ℚ} (hz : z ≠ 0)
    (h : EitherSign z (8*C1.ev s t)) : False := by
  have h2 : z/2 ≠ 0 := div_ne_zero hz (by decide)
  rcases h with h | h
  · apply exclude_C11.not_rat (s := s) (t := t) h2
    norm_num [C1, C11, Sextic.ev] at h ⊢
    linarith only [h]
  · apply exclude_C12.not_rat (s := s) (t := t) h2
    norm_num [C1, C12, Sextic.ev] at h ⊢
    linarith only [h]

theorem odd_row {F : Sextic} {s t z : ℚ} (hz : z ≠ 0)
    (points : ∀ X : ℚ, IsSquare (F.ev X 1) → X=0)
    (odd : ∀ a b : ℚ, F.ev (-a) b = -F.ev a b)
    (left : ∀ a : ℚ, F.ev 0 a = 0) (right : ∀ a : ℚ, F.ev a 0 = 0)
    (h : EitherSign z (F.ev s t)) : False := by
  have aux (a : ℚ) (he : z^2 = F.ev a t) : False := by
    by_cases ht : t = 0
    · rw [ht, right] at he
      exact (pow_ne_zero 2 hz) he
    have ha : a = 0 := (div_eq_zero_iff.mp (points _ (Sextic.affine_of_sq ht he))).resolve_right ht
    rw [ha,left] at he
    exact (pow_ne_zero 2 hz) he
  rcases h with h | h
  · exact aux s h
  · exact aux (-s) (h.trans (odd s t).symm)

def Ratios (v z : ℚ) : Prop :=
  v^3 = -z^8 ∨
  9*v^3 = 64000*z^8 ∨
  v^3 = 8*z^8 ∨
  3515625*v^3 = 9883008136*z^8 ∨
  9*v^3 = -8*z^8 ∨
  11688200277601*v^3 = 890888060733048*z^8

theorem ratios_of_table (pts : PointBounds) {v z : ℚ} (hv : v ≠ 0) (hz : z ≠ 0)
    (h : Table v z) : Ratios v z := by
  obtain ⟨s,t,h⟩ := h
  have hz8 : z^8 = (z^2)^4 := by ring
  rcases h with ⟨h,he⟩ | h | h | ⟨h,he⟩ | ⟨h,he⟩ | ⟨h,he⟩ | h
  · have h1 := untwist hz exclude_C2
      (show C2.ev s t = -C1.ev s t by norm_num [C2,C1,Sextic.ev]; ring) h
    by_cases ht : t = 0
    · subst t
      left
      rw [he,hz8,h1]
      norm_num [C1,Sextic.ev,G1]
      ring
    exact (pts.x1 _ (Sextic.affine_of_sq ht h1)).elim
  · exact (odd_row hz pts.x3 (by intros; norm_num [C3,Sextic.ev]; ring)
      (by simp [C3,Sextic.ev]) (by simp [C3,Sextic.ev]) h).elim
  · exact (odd_row hz pts.x4 (by intros; norm_num [C4,Sextic.ev]; ring)
      (by simp [C4,Sextic.ev]) (by simp [C4,Sextic.ev]) h).elim
  · have h5 := untwist hz exclude_C6
      (show C6.ev s t = -C5.ev s t by norm_num [C6,C5,Sextic.ev]; ring) h
    have ht : t ≠ 0 := by intro ht; exact hv (by simpa [ht,G5] using he)
    rcases pts.x5 _ (Sextic.affine_of_sq ht h5) with hs | hs
    · have h0 := (div_eq_zero_iff.mp hs).resolve_right ht
      exact (hv (by simpa [h0,G5] using he)).elim
    · have hs' := (div_eq_iff ht).mp hs
      right; left
      rw [he,hz8,h5,hs']
      norm_num [G5,C5,Sextic.ev]
      ring
  · have h7 := untwist hz exclude_C8
      (show C8.ev s t = -C7.ev s t by norm_num [C8,C7,Sextic.ev]; ring) h
    by_cases ht : t = 0
    · right; right; left
      rw [he,hz8,h7,ht]
      norm_num [G7,C7,Sextic.ev]
      ring
    · have hs := (div_eq_iff ht).mp (pts.x7 _ (Sextic.affine_of_sq ht h7))
      right; right; right; left
      rw [he,hz8,h7,hs]
      norm_num [G7,C7,Sextic.ev]
      ring
  · have h9 : z^2 = A9 s t := by
      rcases h with h | h
      · exact h
      · have hn : 9*z ≠ 0 := mul_ne_zero (by decide) hz
        apply (exclude_C10.not_rat (s := 3*s) (t := t) hn _).elim
        have he' : C10.ev (3*s) t = -C9.ev (3*s) t := by
          norm_num [C10,C9,Sextic.ev]; ring
        rw [he',c9_map]
        linarith only [h]
    by_cases ht : t = 0
    · right; right; right; right; left
      rw [he,hz8,h9,ht]
      norm_num [G9,A9]
      ring
    · have h9' : (9*z)^2 = C9.ev (3*s) t := by rw [c9_map]; linarith only [h9]
      have hs : s = 3/2*t := by
        have hs' := (div_eq_iff ht).mp (pts.x9 _ (Sextic.affine_of_sq ht h9'))
        linarith only [hs']
      right; right; right; right; right
      rw [he,hz8,h9,hs]
      norm_num [G9,A9]
      ring
  · exact (corrected_row hz h).elim

end FctCube8.Bruin03

end Bundled_Bruin03Table

/- Bruin03Recover -/
section Bundled_Bruin03Recover

namespace FctCube8.Bruin03

theorem denominator {v : ℤ} {z d : ℕ} {n : ℤ}
    (hcop : v.natAbs.Coprime z) (hn : n.natAbs.Coprime d)
    (h : (d : ℚ)*(v : ℚ)^3 = (n : ℚ)*(z : ℚ)^8) : z^8 = d := by
  have he : (d : ℤ)*v^3 = n*(z : ℤ)^8 := by exact_mod_cast h
  have habs := congrArg Int.natAbs he
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul,
    Int.natAbs_pow, Int.natAbs_natCast] at habs
  apply Nat.dvd_antisymm
  · apply (hcop.symm.pow 8 3).dvd_of_dvd_mul_right
    rw [habs]
    exact dvd_mul_left _ _
  · apply hn.symm.dvd_of_dvd_mul_left
    rw [← habs]
    exact dvd_mul_right _ _

theorem not_eighth {d z m : ℕ} (lo : m^8 < d) (hi : d < (m+1)^8)
    (h : z^8=d) : False := by
  by_cases hzm : z ≤ m
  · exact (not_le.mpr lo) (h ▸ Nat.pow_le_pow_left hzm 8)
  · exact (not_le.mpr hi) (h ▸ Nat.pow_le_pow_left (Nat.lt_of_not_ge hzm) 8)

theorem primitive_recovery {v : ℤ} {z : ℕ} (hz : 1 < z) (hcop : v.natAbs.Coprime z)
    (hr : Ratios (v : ℚ) (z : ℚ)) : v=96222 ∧ z=43 := by
  rcases hr with h | h | h | h | h | h
  · have hd := denominator (d:=1) (n:= -1) hcop (by decide) (by simpa using h)
    have he : z=1 := Nat.pow_left_injective (n:=8) (by decide) (by simpa using hd)
    omega
  · have hd := denominator (d:=9) (n:=64000) hcop (by decide) (by simpa using h)
    exact (not_eighth (m:=1) (by decide) (by decide) hd).elim
  · have hd := denominator (d:=1) (n:=8) hcop (by decide) (by simpa using h)
    have he : z=1 := Nat.pow_left_injective (n:=8) (by decide) (by simpa using hd)
    omega
  · have hd := denominator (d:=3515625) (n:=9883008136) hcop (by decide) (by simpa using h)
    exact (not_eighth (m:=6) (by decide) (by decide) hd).elim
  · have hd := denominator (d:=9) (n:= -8) hcop (by decide) (by simpa using h)
    exact (not_eighth (m:=1) (by decide) (by decide) hd).elim
  · have hd := denominator (d:=11688200277601) (n:=890888060733048)
      hcop (by decide) (by simpa using h)
    have he : z=43 := Nat.pow_left_injective (n:=8) (by decide) hd
    refine ⟨?_, he⟩
    rw [he] at h
    have hv : (v : ℚ)^3 = (96222 : ℚ)^3 := by norm_num at h ⊢; linarith only [h]
    exact (show Odd 3 by decide).pow_injective (by exact_mod_cast hv : v^3 = (96222 : ℤ)^3)

theorem classification (param : TableComplete) (pts : PointBounds) : FctCube8.Class2003 := by
  intro x v z hx hv hz hxv hxz hvz he
  have h := param x v z hx hv hz hxv hxz hvz he
  have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast (show v ≠ 0 by omega)
  have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast (show z ≠ 0 by omega)
  obtain ⟨rfl, rfl⟩ := primitive_recovery hz hvz (ratios_of_table pts hv' hz' h)
  refine ⟨Nat.pow_left_injective (n:=2) (by decide) ?_, rfl, rfl⟩
  have hx2 : (x : ℤ)^2 = 30042907^2 := by norm_num at he ⊢; exact he.symm
  exact_mod_cast hx2

end FctCube8.Bruin03

end Bundled_Bruin03Recover

/- FctCube8Cert -/
section Bundled_FctCube8Cert

namespace FctCube8.Cert

private theorem cube_left {u w t : ℤ} (hc : IsCoprime u w) (hm : u * w = t^3) :
    ∃ a : ℤ, u = a^3 := by
  have hg : IsUnit (GCDMonoid.gcd u w) := by
    rw [← Int.coe_gcd, Int.isCoprime_iff_gcd_eq_one.mp hc, Int.ofNat_one]
    exact isUnit_one
  obtain ⟨a, e, he⟩ := exists_associated_pow_of_mul_eq_pow hg hm
  rcases Int.units_eq_one_or e with h | h
  · refine ⟨a, ?_⟩
    simpa [h] using he.symm
  · refine ⟨-a, ?_⟩
    rw [← he, h]
    change a^3 * (-1) = (-a)^3
    ring

theorem split_cubes {u w t : ℤ} (hc : IsCoprime u w) (hm : u * w = t^3) :
    ∃ a b : ℤ, IsCoprime a b ∧ u = a^3 ∧ w = b^3 ∧ t = a*b := by
  obtain ⟨a, rfl⟩ := cube_left hc hm
  obtain ⟨b, rfl⟩ := cube_left hc.symm ((mul_comm _ _).trans hm)
  have hodd : Odd 3 := ⟨1,rfl⟩
  exact ⟨a,b,(IsCoprime.pow_iff (by decide : 0 < 3) (by decide : 0 < 3)).mp hc,
    rfl,rfl,hodd.pow_inj.mp (hm.symm.trans (mul_pow a b 3).symm)⟩

private theorem split_double_right {u w t : ℤ} (hc : IsCoprime u w)
    (hm : u*w = 2*t^3) (hw : 2 ∣ w) :
    ∃ a b : ℤ, IsCoprime a b ∧ IsCoprime a 2 ∧ u = a^3 ∧ w = 2*b^3 ∧ t = a*b := by
  obtain ⟨d, rfl⟩ := hw
  have hd : u*d = t^3 := by linarith only [hm]
  obtain ⟨a,b,hab,ha,hb,ht⟩ := split_cubes hc.of_mul_right_right hd
  have h2 : IsCoprime a 2 := by
    have h := hc.of_mul_right_left
    rw [ha] at h
    exact (IsCoprime.pow_left_iff (by decide : 0 < 3)).mp h
  exact ⟨a,b,hab,h2,ha,by rw [hb],ht⟩

def OddModel (x v z : ℤ) : Prop :=
  ∃ a b : ℤ, IsCoprime a b ∧ ¬ 2 ∣ a ∧ ¬ 2 ∣ b ∧
    a^3 + b^3 = 2*z^4 ∧ a^3 - b^3 = 2*x ∧ v = -(a*b)

def EvenModel (x v z : ℤ) : Prop :=
  ∃ a b : ℤ, IsCoprime a b ∧ IsCoprime a 2 ∧
    a^3 + 2*b^3 = z^4 ∧ (a^3 - 2*b^3 = x ∨ a^3 - 2*b^3 = -x) ∧ v = -2*(a*b)

theorem signed_descent {x v z : ℤ} (hc : IsCoprime x z) (he : z^8 + v^3 = x^2) :
    (¬ 2 ∣ v ∧ OddModel x v z) ∨ (2 ∣ v ∧ EvenModel x v z) := by
  have hm : (z^4+x)*(z^4-x) = (-v)^3 := by linarith only [he]
  obtain ⟨c,d,hcd⟩ := (show IsCoprime x (z^4) from hc.pow_right)
  by_cases hp : 2 ∣ z^4+x
  · right
    have hp' : 2 ∣ z^4-x := by omega
    obtain ⟨u, hu⟩ := hp
    obtain ⟨w, hw⟩ := hp'
    have huw : IsCoprime u w := by
      have hx : x = u-w := by omega
      have hz : z^4 = u+w := by omega
      rw [hx, hz] at hcd
      exact ⟨c+d,d-c,by linarith only [hcd]⟩
    have hv : 2 ∣ v := by
      have h2 : 2 ∣ (-v)^3 := by
        rw [← hm, hu]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have hn : (2 : ℤ) ∣ -v := Int.Prime.dvd_pow' Nat.prime_two h2
      omega
    refine ⟨hv, ?_⟩
    obtain ⟨t, ht⟩ : 2 ∣ -v := by omega
    rw [hu, hw, ht] at hm
    have hm' : u*w = 2*t^3 := by linarith only [hm]
    have hd : (2 : ℤ) ∣ u*w := ⟨t^3,hm'⟩
    rcases Int.Prime.dvd_mul' Nat.prime_two hd with h | h
    · obtain ⟨a,b,hc',ha2,h1,h2,h3⟩ :=
        split_double_right huw.symm ((mul_comm w u).trans hm') h
      exact ⟨a,b,hc',ha2,by omega,Or.inr (by omega),by omega⟩
    · obtain ⟨a,b,hc',ha2,h1,h2,h3⟩ := split_double_right huw hm' h
      exact ⟨a,b,hc',ha2,by omega,Or.inl (by omega),by omega⟩
  · left
    have hp' : ¬ 2 ∣ z^4-x := by omega
    have hv : ¬ 2 ∣ v := by
      intro hv
      have hn : 2 ∣ -v := by omega
      have h2 : 2 ∣ (z^4+x)*(z^4-x) := by
        rw [hm]; exact dvd_pow hn (by decide)
      exact (Int.Prime.dvd_mul' Nat.prime_two h2).elim hp hp'
    have hcop : IsCoprime (z^4+x) (z^4-x) := by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, z^4+x = 2*k+1 := ⟨(z^4+x)/2,by omega⟩
      have htwo : (c+d)*(z^4+x)+(d-c)*(z^4-x) = 2 := by linarith only [hcd]
      refine ⟨1-k*(c+d),-k*(d-c),?_⟩
      calc
        _ = (z^4+x) - k*((c+d)*(z^4+x)+(d-c)*(z^4-x)) := by ring
        _ = 1 := by rw [htwo]; omega
    obtain ⟨a,b,hab,ha,hb,ht⟩ := split_cubes hcop hm
    have ha2 : ¬ 2 ∣ a := by
      intro h
      apply hp; rw [ha]; exact dvd_pow h (by decide)
    have hb2 : ¬ 2 ∣ b := by
      intro h
      apply hp'; rw [hb]; exact dvd_pow h (by decide)
    exact ⟨hv,a,b,hab,ha2,hb2,by omega,by omega,by omega⟩

theorem model_iff {x v z : ℤ} (hc : IsCoprime x z) :
    z^8 + v^3 = x^2 ↔ (¬ 2 ∣ v ∧ OddModel x v z) ∨ (2 ∣ v ∧ EvenModel x v z) := by
  refine ⟨signed_descent hc, ?_⟩
  rintro (⟨_,a,b,_,_,_,hz,hx,rfl⟩ | ⟨_,a,b,_,_,hz,hx,rfl⟩)
  · have hz' := congrArg (fun q : ℤ => q^2) hz
    have hx' := congrArg (fun q : ℤ => q^2) hx
    linarith only [hz',hx']
  · have hz' := congrArg (fun q : ℤ => q^2) hz
    rcases hx with h | h <;>
      have hx' := congrArg (fun q : ℤ => q^2) h <;>
      linarith only [hz',hx']

end FctCube8.Cert

namespace FctCube8.Cert
section FourthPower

private theorem fourth_left {u w t : ℤ} (hc : IsCoprime u w)
    (hu : 0 < u) (hm : u*w = t^4) : ∃ a : ℤ, 0 < a ∧ u = a^4 := by
  have hg : IsUnit (GCDMonoid.gcd u w) := by
    rw [← Int.coe_gcd, Int.isCoprime_iff_gcd_eq_one.mp hc, Int.ofNat_one]
    exact isUnit_one
  obtain ⟨a,e,he⟩ := exists_associated_pow_of_mul_eq_pow hg hm
  have ha : u = |a|^4 := by
    rw [← abs_pow, ← abs_of_pos hu, ← he, abs_mul]
    rcases Int.units_eq_one_or e with h | h <;> simp [h]
  refine ⟨|a|, lt_of_le_of_ne (abs_nonneg _) ?_, ha⟩
  intro h
  rw [← h] at ha
  norm_num at ha
  omega

private theorem fourth_split {u w k t : ℤ} (hc : IsCoprime u w)
    (hk : IsCoprime u k) (hu : 0 < u) (hw : 0 < w) (hk0 : 0 < k)
    (hm : u*w = k*t^4) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ u = a^4 ∧ w = k*b^4 := by
  obtain ⟨r,hr⟩ := hk.symm.dvd_of_dvd_mul_left (show k ∣ u*w from ⟨_,hm⟩)
  have hp : 0 < r := pos_of_mul_pos_right (hr ▸ hw : 0 < k*r) hk0.le
  rw [hr] at hm hc
  rw [mul_left_comm] at hm
  have he : u*r = t^4 := mul_left_cancel₀ hk0.ne' hm
  obtain ⟨a,ha,ha'⟩ := fourth_left hc.of_mul_right_right hu he
  obtain ⟨b,hb,hb'⟩ := fourth_left hc.of_mul_right_right.symm hp ((mul_comm _ _).trans he)
  exact ⟨a,b,ha,hb,ha',by rw [hr, hb']⟩

private theorem fourth_three {u w t : ℤ} (hc : IsCoprime u w)
    (hu : 0 < u) (hw : 0 < w) (hm : u*w = 3*t^4) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ ((u = a^4 ∧ w = 3*b^4) ∨ (u = 3*a^4 ∧ w = b^4)) := by
  by_cases h : 3 ∣ u
  · have hc3 : IsCoprime w 3 := hc.symm.of_isCoprime_of_dvd_right h
    obtain ⟨b,a,hb,ha,h1,h2⟩ :=
      fourth_split hc.symm hc3 hw hu (by decide) ((mul_comm _ _).trans hm)
    exact ⟨a,b,ha,hb,Or.inr ⟨h2,h1⟩⟩
  · have hc3 : IsCoprime u 3 := (Int.prime_three.coprime_iff_not_dvd.mpr h).symm
    obtain ⟨a,b,ha,hb,h1,h2⟩ := fourth_split hc hc3 hu hw (by decide) hm
    exact ⟨a,b,ha,hb,Or.inl ⟨h1,h2⟩⟩

private theorem res8 (x : ℤ) :
    (x^2 % 8 = 1 ∧ x^4 % 8 = 1 ∧ ¬ 2 ∣ x) ∨
    ((x^2 % 8 = 0 ∨ x^2 % 8 = 4) ∧ x^4 % 8 = 0 ∧ 2 ∣ x) := by
  have h2 := ((Int.mod_modEq x 8).pow 2).symm.eq
  have h4 := ((Int.mod_modEq x 8).pow 4).symm.eq
  have h : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
           x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> rw [h] at h2 h4 <;> norm_num at h2 h4 <;> omega

private theorem fourth8 (x : ℤ) : x^4 % 8 = 0 ∨ x^4 % 8 = 1 := by
  rcases res8 x with h|h
  · exact Or.inr h.2.1
  · exact Or.inl h.2.1

private theorem halve {p q : ℤ} (hp : 0 < p) (hd : 0 < p^2 - q^2)
    (he : 2 ∣ p+q) (hc : IsCoprime p q) :
    ∃ u w : ℤ, 0 < u ∧ 0 < w ∧ IsCoprime u w ∧ u+w = p ∧ u-w = q := by
  obtain ⟨u,hu⟩ := he
  obtain ⟨w,hw⟩ : 2 ∣ p-q := by omega
  have h1 : u+w = p := by omega
  have h2 : u-w = q := by omega
  rw [← h1, ← h2] at hc hd
  have hprod : 0 < u*w := by linarith only [hd]
  have hup : 0 < u := by
    rcases (mul_pos_iff.mp hprod) with h|h <;> omega
  have hwp : 0 < w := pos_of_mul_pos_right hprod hup.le
  obtain ⟨a,b,h⟩ := hc
  exact ⟨u,w,hup,hwp,⟨a+b,a-b,by linarith only [h]⟩,h1,h2⟩

private theorem fourth_first {u w x t : ℤ} (hu : 0 < u) (hw : 0 < w) (hc : IsCoprime u w)
    (hs : u+w = x^2) (hx : x^2 % 8 = 1) (hn : ¬ 2 ∣ u) (hm : u*w = 12*t^4) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ IsCoprime x (a^2) ∧ x^2 = a^4 + 12*b^4 := by
  have h2 : IsCoprime 2 u := Int.prime_two.coprime_iff_not_dvd.mpr hn
  have h4 : IsCoprime 4 u := by
    simpa only [show (2 : ℤ)^2 = 4 by decide] using (show IsCoprime (2^2) u from h2.pow_left)
  obtain ⟨v,hv⟩ := h4.dvd_of_dvd_mul_left (show 4 ∣ u*w by omega)
  rw [hv] at hc hw hm
  obtain ⟨a,b,ha,hb,h|h⟩ := fourth_three (t := t) hc.of_mul_right_right hu (by omega)
    (by linarith only [hm])
  · have hx2 : IsCoprime (x^2) u := by
      rw [← hs,hv]
      simpa only [mul_one] using hc.symm.mul_add_left_left 1
    have hxa : IsCoprime x (a^2) := by
      rw [h.1] at hx2
      have : IsCoprime x a := (IsCoprime.pow_iff (by decide : 0<2) (by decide : 0<4)).mp hx2
      exact this.pow_right
    exact ⟨a,b,ha,hb,hxa,by omega⟩
  · have ht := fourth8 a
    omega

private theorem fourth_second {x a b : ℤ} (hx : 0 < x) (hb : 0 < b)
    (hc : IsCoprime x (a^2)) (hx8 : x^2 % 8 = 1) (he : x^2 = a^4 + 12*b^4) :
    ∃ c d : ℤ, 0 < c ∧ c < x ∧ 0 < d ∧ IsCoprime c a ∧ c^4 = a^2 + 3*d^4 := by
  have hp : 0 < x^2 - (a^2)^2 := by linarith only [he,pow_pos hb 4]
  have hx' := res8 x
  have ha' := res8 a
  have he' : 2 ∣ x+a^2 := by omega
  obtain ⟨u,w,hu,hw,huw,hs,hd⟩ := halve hx hp he' hc
  have hm : u*w = 3*b^4 := by
    rw [← hs,show a^4 = (a^2)^2 by ring,← hd] at he
    linarith only [he]
  obtain ⟨c,d,hc',hd',h|h⟩ := fourth_three huw hu hw hm
  · have hca : IsCoprime u (a^2) := by
      rw [← hd]
      simpa only [mul_one] using (IsCoprime.mul_sub_left_right_iff
        (x := u) (y := w) (z := 1)).mpr huw
    rw [h.1] at hca
    have hcx : c < x := by
      have hle : c ≤ c^4 := by
        have h1 : 1 ≤ c := by omega
        exact le_self_pow₀ h1 (by decide)
      omega
    exact ⟨c,d,hc',hcx,hd',
      (IsCoprime.pow_iff (by decide : 0<4) (by decide : 0<2)).mp hca,by omega⟩
  · have ht := fourth8 c
    have ht' := fourth8 d
    omega

private theorem fourth_step {x y z : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hc : IsCoprime x z) (he : x^4 = z^2+3*y^4) :
    ∃ c d a : ℤ, 0 < c ∧ c < x ∧ 0 < d ∧ IsCoprime c a ∧ c^4 = a^2 + 3*d^4 := by
  have hpar : x^2 % 8 = 1 ∧ 2 ∣ y ∧ 2 ∣ x^2+z := by
    have h1 := res8 x
    have h2 := res8 y
    have h3 := res8 z
    have h4 : ¬ (2 ∣ x ∧ 2 ∣ z) := fun h => Int.prime_two.not_isUnit (hc.isUnit_of_dvd' h.1 h.2)
    omega
  have hp : 0 < (x^2)^2-z^2 := by linarith only [he,pow_pos hy 4]
  obtain ⟨u,w,hu,hw,huw,hs,hd⟩ := halve (pow_pos hx 2) hp hpar.2.2 hc.pow_left
  obtain ⟨t,ht⟩ := hpar.2.1
  have hm : u*w = 12*t^4 := by
    rw [show x^4 = (x^2)^2 by ring, ← hs, ← hd, ht] at he
    linarith only [he]
  have hf : ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ IsCoprime x (a^2) ∧ x^2 = a^4 + 12*b^4 := by
    by_cases hh : 2 ∣ u
    · exact fourth_first hw hu huw.symm ((add_comm _ _).trans hs) hpar.1 (by omega)
        ((mul_comm _ _).trans hm)
    · exact fourth_first hu hw huw hs hpar.1 hh hm
  obtain ⟨a,b,_,hb,hc',he'⟩ := hf
  obtain ⟨c,d,hcd⟩ := fourth_second hx hb hc' hpar.1 he'
  exact ⟨c,d,a,hcd⟩

theorem no_three_fourth {x y z : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hc : IsCoprime x z) (he : x^4 = z^2+3*y^4) : False := by
  suffices h : ∀ n : ℕ, ∀ p q r : ℤ, p ≤ (n : ℤ) → 0 < p → 0 < q →
      IsCoprime p r → p^4 = r^2 + 3*q^4 → False from
    h x.toNat x y z (by omega) hx hy hc he
  intro n
  induction n with
  | zero =>
    intro p q r hp hp'
    omega
  | succ n ih =>
    intro p q r hp hp' hq hc' he'
    obtain ⟨c,d,a,hc0,hlt,hd,hca,hm⟩ := fourth_step hp' hq hc' he'
    exact ih c d a (by omega) hc0 hd hca hm

end FourthPower

theorem odd_to_product {x v z : ℤ} (hx : 0 < x) (hz : 0 < z) (ho : OddModel x v z) :
    ∃ r s : ℤ, 0 < r ∧ 0 < s ∧ IsCoprime r s ∧
      z^4 = r*(r^2+3*s^2) ∧ x = s*(3*r^2+s^2) ∧ v = s^2-r^2 := by
  obtain ⟨a,b,hab,ha,hb,he1,he2,hv⟩ := ho
  obtain ⟨r,hr⟩ : 2 ∣ a+b := by omega
  obtain ⟨s,hs⟩ : 2 ∣ a-b := by omega
  have has : a = r+s := by omega
  have hbs : b = r-s := by omega
  have hs0 : 0 < s := by
    have hlt : b < a := (show Odd 3 from ⟨1,rfl⟩).pow_lt_pow.mp (by omega)
    omega
  rw [has,hbs] at he1 he2 hv hab
  have hz' : z^4 = r*(r^2+3*s^2) := by linarith only [he1]
  have hr0 : 0 < r := by
    have hpos : 0 < r*(r^2+3*s^2) := hz' ▸ pow_pos hz 4
    exact pos_of_mul_pos_left hpos (by linarith only [sq_nonneg r,sq_nonneg s])
  obtain ⟨c,d,hcd⟩ := hab
  exact ⟨r,s,hr0,hs0,⟨c+d,c-d,by linarith only [hcd]⟩,
    hz',by linarith only [he2],by linarith only [hv]⟩

private theorem product_regular {r s z : ℤ} (hr : 0 < r) (hs : 0 < s)
    (hc : IsCoprime r s) (h3 : ¬ 3 ∣ r) (he : z^4 = r*(r^2+3*s^2)) : False := by
  have hrc : IsCoprime r 3 := (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hc' : IsCoprime r (r^2+3*s^2) := by
    rw [sq r]
    exact (hrc.mul_right hc.pow_right).mul_add_left_right r
  have hp : 0 < r^2 + 3*s^2 := by linarith only [sq_nonneg r,pow_pos hs 2]
  obtain ⟨a,ha,ha4⟩ := fourth_left hc' hr he.symm
  obtain ⟨b,hb,hb4⟩ := fourth_left hc'.symm hp ((mul_comm _ _).trans he.symm)
  have hab : b^4 = (a^2)^4 + 3*s^2 := by rw [← hb4, ha4]; ring
  apply FctCube8.no_three_mul_square (u:=b.toNat) (v:=(a^2).toNat) (w:=s.toNat)
  · have := pow_pos ha 2
    omega
  · omega
  · apply Int.ofNat_inj.mp
    push_cast
    rw [Int.toNat_of_nonneg hb.le, Int.toNat_of_nonneg (sq_nonneg a), Int.toNat_of_nonneg hs.le]
    exact hab

private theorem product_exceptional {r s z : ℤ} (hr : 0 < r) (hs : 0 < s)
    (hc : IsCoprime r s) (h3 : 3 ∣ r) (he : z^4 = r*(r^2+3*s^2)) : False := by
  have hsc : IsCoprime s 3 := hc.symm.of_isCoprime_of_dvd_right h3
  have hz3 : 3 ∣ z := Int.prime_three.dvd_of_dvd_pow
    (show 3 ∣ z^4 by rw [he]; exact dvd_mul_of_dvd_left h3 _)
  obtain ⟨k,hk⟩ := h3
  obtain ⟨t,ht⟩ := hz3
  rw [hk] at hc
  have hk0 : 0 < k := by omega
  have hks : IsCoprime k s := hc.of_mul_left_right
  have hkp : 0 < s^2 + 3*k^2 := by linarith only [pow_pos hs 2,sq_nonneg k]
  have hm : (s^2+3*k^2)*k = 9*t^4 := by
    rw [hk, ht] at he
    linarith only [he]
  have hck : IsCoprime (s^2+3*k^2) k := by
    rw [show 3*k^2 = 3*k*k by ring]
    exact hks.symm.pow_left.add_mul_right_left _
  have hc3 : IsCoprime (s^2+3*k^2) 3 := hsc.pow_left.add_mul_left_left _
  have hc9 : IsCoprime (s^2+3*k^2) 9 := by
    rw [show (9:ℤ) = 3^2 by decide]; exact hc3.pow_right
  obtain ⟨a,b,ha,hb,ha4,hb4⟩ := fourth_split hck hc9 hkp hk0 (by decide) hm
  have hcs : IsCoprime (s^2+3*k^2) s := by
    rw [sq s]
    exact (hsc.symm.mul_left hks.pow_left).mul_add_left_left _
  rw [ha4] at hcs
  have has : IsCoprime a s := (IsCoprime.pow_left_iff (by decide : 0<4)).mp hcs
  apply no_three_fourth ha (show 0 < 3*b^2 from mul_pos (by decide) (pow_pos hb 2)) has
  rw [← ha4, hb4]
  ring

theorem odd_impossible {x v z : ℤ} (hx : 0 < x) (hz : 0 < z) (ho : OddModel x v z) : False := by
  obtain ⟨r,s,hr,hs,hc,he,_,_⟩ := odd_to_product hx hz ho
  by_cases h : 3 ∣ r
  · exact product_exceptional hr hs hc h he
  · exact product_regular hr hs hc h he

theorem even_only {x v z : ℤ} (hx : 0 < x) (hz : 0 < z) (hc : IsCoprime x z)
    (he : z^8 + v^3 = x^2) : 2 ∣ v ∧ EvenModel x v z := by
  rcases signed_descent hc he with h|h
  · exact (odd_impossible hx hz h.2).elim
  · exact h

end FctCube8.Cert

end Bundled_FctCube8Cert

/- FctEvenParam -/
section Bundled_FctEvenParam

namespace FctCube8.Cert

theorem even_param {x z : ℕ} {v : ℤ} (hx : 1 < x) (hz : 1 < z)
    (hc : x.Coprime z) (he : (z:ℤ)^8 + v^3 = (x:ℤ)^2) :
    ∃ a b : ℤ, IsCoprime a b ∧ IsCoprime a 2 ∧
      a^3 + 2*b^3 = (z:ℤ)^4 ∧ (a^3-2*b^3 = x ∨ a^3-2*b^3 = -(x:ℤ)) ∧ v = -2*(a*b) :=
  (even_only (by omega) (by omega) hc.isCoprime he).2

theorem root_mod_fourth {a b z : ℤ} (hc : IsCoprime a b) (he : a^3+2*b^3=z^4) :
    ∃ r : ℤ, z^4 ∣ r^3-2 ∧ z^4 ∣ a+b*r := by
  have hbz : IsCoprime b (z^4) := by
    rw [←he, show 2*b^3=(2*b^2)*b by ring]
    exact hc.symm.pow_right.add_mul_right_right _
  obtain ⟨u,v,huv⟩ := hbz
  refine ⟨-a*u,⟨-u^3-2*v*((u*b)^2+u*b+1),?_⟩,⟨a*v,?_⟩⟩
  · calc
      (-a*u)^3-2 = -u^3*(a^3+2*b^3) + 2*(u*b-1)*((u*b)^2+u*b+1) := by ring
      _ = _ := by rw [he,show u*b-1= -v*z^4 by linarith only [huv]]; ring
  · calc
      a+b*(-a*u) = a*(1-u*b) := by ring
      _ = _ := by rw [show 1-u*b=v*z^4 by linarith only [huv]]; ring

private theorem no_cube_two_mod_nine (r : ℤ) : ¬ 9 ∣ r^3-2 := by
  have h := ((Int.mod_modEq r 9).pow 3).symm.eq
  have hr : r % 9 = 0 ∨ r % 9 = 1 ∨ r % 9 = 2 ∨ r % 9 = 3 ∨ r % 9 = 4 ∨
           r % 9 = 5 ∨ r % 9 = 6 ∨ r % 9 = 7 ∨ r % 9 = 8 := by omega
  rcases hr with hr|hr|hr|hr|hr|hr|hr|hr|hr <;> rw [hr] at h <;> norm_num at h <;> omega

theorem regular_root {a b z : ℤ} (hc : IsCoprime a b) (ha : IsCoprime a 2)
    (he : a^3+2*b^3=z^4) :
    ∃ r : ℤ, z^4 ∣ r^3-2 ∧ z^4 ∣ a+b*r ∧ IsCoprime z (3*r^2) ∧ IsCoprime z 2 := by
  obtain ⟨r,hr,hb⟩ := root_mod_fourth hc he
  have h3 : ¬ 3 ∣ z := by
    rintro ⟨k,hk⟩
    apply no_cube_two_mod_nine r
    apply dvd_trans _ hr
    exact ⟨9*k^4,by rw [hk]; ring⟩
  have h2 : ¬ 2 ∣ z := by
    intro h
    have h4 : 2 ∣ z^4 := dvd_pow h (by decide)
    have h' : 2 ∣ a^3 := by omega
    exact Int.prime_two.not_isUnit (ha.symm.isUnit_of_dvd (Int.prime_two.dvd_of_dvd_pow h'))
  have hc2 : IsCoprime z 2 := (Int.prime_two.coprime_iff_not_dvd.mpr h2).symm
  have hc3 : IsCoprime z 3 := (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hcr : IsCoprime z (r^3) := by
    obtain ⟨w,hw⟩ := hr
    rw [show r^3 = 2+z*(z^3*w) by linarith only [hw]]
    exact hc2.add_mul_left_right _
  have hcr' : IsCoprime z r := (IsCoprime.pow_right_iff (by decide : 0 < 3)).mp hcr
  exact ⟨r,hr,hb,hc3.mul_right hcr'.pow_right,hc2⟩

end FctCube8.Cert

end Bundled_FctEvenParam

/- FctCubicSplit -/
section Bundled_FctCubicSplit

namespace FctCube8.Cert

def CubicSplit (a b z : ℤ) : Prop :=
  ∃ A B C : ℤ, A^3+2*B^3+4*C^3-6*A*B*C=z^2 ∧
    ((a=A^2+4*B*C ∧ b=2*A*B+2*C^2 ∧ B^2+2*A*C=0) ∨
     (a= -(A^2+4*B*C)+2*(B^2+2*A*C) ∧ b=A^2+4*B*C-(2*A*B+2*C^2) ∧
         2*A*B+2*C^2 = B^2+2*A*C))

def CubicSplitComplete : Prop :=
  ∀ {a b z : ℤ}, 0 < z → IsCoprime a b → IsCoprime a 2 → a^3+2*b^3=z^4 → CubicSplit a b z

theorem cubic_param_of (s : CubicSplitComplete) {x z : ℕ} {v : ℤ} (hx : 1 < x) (hz : 1 < z)
    (hc : x.Coprime z) (he : (z:ℤ)^8 + v^3 = (x:ℤ)^2) :
    ∃ a b : ℤ, IsCoprime a b ∧ IsCoprime a 2 ∧ a^3+2*b^3=(z:ℤ)^4 ∧
      v = -2*(a*b) ∧ CubicSplit a b z := by
  obtain ⟨a,b,hab,ha,hm,_,hv⟩ := even_param hx hz hc he
  exact ⟨a,b,hab,ha,hm,hv,s (by omega) hab ha hm⟩

end FctCube8.Cert

end Bundled_FctCubicSplit

/- Bruin03Conic -/
section Bundled_Bruin03Conic

namespace FctCube8.Bruin03

def PrimitiveTriple (A B C : ℤ) : Prop :=
  ∀ p : ℤ, p ∣ A → p ∣ B → p ∣ C → IsUnit p

theorem conic_coprime {W B U : ℤ} (h : B^2 + 2*W*U = 0)
    (hp : PrimitiveTriple W B U) : IsCoprime W U := by
  apply Int.isCoprime_iff_nat_coprime.mpr
  apply Nat.coprime_of_dvd
  intro p pp hW hU
  have hW' := Int.natCast_dvd.mpr hW
  have hU' := Int.natCast_dvd.mpr hU
  have hBB : (p : ℤ) ∣ B^2 := by
    rw [show B^2 = -(2*W*U) by linarith only [h]]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hU' _)
  exact (Nat.prime_iff_prime_int.mp pp).not_isUnit (hp _ hW' (Int.Prime.dvd_pow' pp hBB) hU')

theorem positive_conic {W B U : ℤ} (h : B^2 + 2*W*U = 0)
    (hW : 0 < W) (h2 : IsCoprime W 2) (hcop : IsCoprime W U) :
    ∃ s t : ℤ, W=s^2 ∧ B=2*s*t ∧ U= -2*t^2 := by
  have hc : IsCoprime W (-2*U) := h2.neg_right.mul_right hcop
  have he : W*(-2*U) = B^2 := by linarith only [h]
  have hU : 0 ≤ -2*U := by
    by_contra! hu
    have hneg := mul_neg_of_pos_of_neg hW hu
    exact hneg.not_ge (he.symm ▸ sq_nonneg B)
  obtain ⟨s,hs⟩ := Int.sq_of_isCoprime hc he
  have hs' : W=s^2 := hs.resolve_right (by intro hh; nlinarith only [hh,hW,sq_nonneg s])
  obtain ⟨r,hr⟩ := Int.sq_of_isCoprime hc.symm ((mul_comm ..).trans he)
  have hr' : -2*U=r^2 := by
    rcases hr with hr | hr
    · exact hr
    · nlinarith only [sq_nonneg r,hr,hU]
  have hr2 : (2:ℤ) ∣ r := Int.Prime.dvd_pow' (p:=2) Nat.prime_two
    (show (↑(2:ℕ) : ℤ) ∣ r^2 by rw [←hr']; norm_num)
  obtain ⟨t,rfl⟩ := hr2
  have ht : U= -2*t^2 := by linarith only [hr']
  have hb : B^2 = (2*s*t)^2 := by rw [←he,hs',ht]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with hb | hb
  · exact ⟨s,t,hs',hb,ht⟩
  · exact ⟨s,-t,hs',by rw [hb]; ring,by rw [neg_sq,ht]⟩

def Cone (W B U : ℤ) : Prop :=
  ∃ s t : ℤ, (W=s^2 ∧ B=2*s*t ∧ U= -2*t^2) ∨
    (W= -s^2 ∧ B= -(2*s*t) ∧ U=2*t^2)

theorem conic {W B U : ℤ} (h : B^2 + 2*W*U = 0)
    (h2 : IsCoprime W 2) (hcop : IsCoprime W U) : Cone W B U := by
  by_cases hw : 0 < W
  · obtain ⟨s,t,hs⟩ := positive_conic h hw h2 hcop
    exact ⟨s,t,Or.inl hs⟩
  · have ho := Int.odd_iff.mp (Int.isCoprime_two_right.mp h2)
    have hn : 0 < -W := by omega
    have hn' : (-B)^2 + 2*(-W)*(-U)=0 := by linarith only [h]
    obtain ⟨s,t,hs,ht,hu⟩ := positive_conic hn' hn h2.neg_left hcop.neg_left.neg_right
    exact ⟨s,t,Or.inr ⟨by omega,by omega,by omega⟩⟩

theorem untwisted_conic {a b A B C : ℤ} (hab : IsCoprime a b) (ha : IsCoprime a 2)
    (ha' : a=A^2+4*B*C) (hb' : b=2*A*B+2*C^2) (h : B^2+2*A*C=0) : Cone A B C := by
  have hA : IsCoprime A 2 := by
    rw [Int.isCoprime_two_right,Int.odd_iff] at ha ⊢
    have hA' : A^2 % 2=1 := by rw [mul_assoc] at ha'; omega
    rcases Int.even_or_odd A with he | ho
    · have he' := Int.even_iff.mp ((Int.even_pow' (by decide : 2≠0)).mpr he)
      omega
    exact Int.odd_iff.mp ho
  apply conic h hA
  apply conic_coprime h
  intro p hA hB hC
  apply hab.isUnit_of_dvd'
  · rw [ha']
    exact dvd_add (dvd_pow hA (by decide)) (dvd_mul_of_dvd_right hC _)
  · rw [hb']
    exact dvd_add (dvd_mul_of_dvd_right hB _) (dvd_mul_of_dvd_right (dvd_pow hC (by decide)) _)

theorem twisted_conic {a b A B C : ℤ} (hab : IsCoprime a b)
    (ha' : a= -(A^2+4*B*C)+2*(B^2+2*A*C))
    (hb' : b=A^2+4*B*C-(2*A*B+2*C^2))
    (h : 2*A*B+2*C^2 = B^2+2*A*C) :
    Cone (A-B-C) B (B-C) ∨ Cone (B-C) B (A-B-C) := by
  have he : B^2 + 2*(A-B-C)*(B-C)=0 := by linarith only [h]
  have hp : PrimitiveTriple (A-B-C) B (B-C) := by
    intro p hW hB hU
    have hC : p ∣ C := by simpa using dvd_sub hB hU
    have hA : p ∣ A := by simpa using dvd_add (dvd_add hW hC) hB
    have h1 := dvd_add (dvd_pow hA (by decide : 2 ≠ 0)) (dvd_mul_of_dvd_right hC (4*B))
    apply hab.isUnit_of_dvd'
    · rw [ha']
      exact dvd_add (dvd_neg.mpr h1)
        (dvd_mul_of_dvd_right (dvd_add (dvd_pow hB (by decide)) (dvd_mul_of_dvd_right hC _)) _)
    · rw [hb']
      exact dvd_sub h1 (dvd_add (dvd_mul_of_dvd_right hB _)
        (dvd_mul_of_dvd_right (dvd_pow hC (by decide)) _))
  have hcop := conic_coprime he hp
  by_cases hW : IsCoprime (A-B-C) 2
  · exact Or.inl (conic he hW hcop)
  · right
    have hu : IsCoprime (B-C) 2 := by
      rw [Int.isCoprime_two_right,Int.odd_iff] at hW ⊢
      have hd : (2 : ℤ) ∣ A-B-C := by omega
      have h2 : ¬ (2 : ℤ) ∣ B-C := fun hh => by
        have hunit := Int.isUnit_iff.mp (hcop.isUnit_of_dvd' hd hh)
        omega
      omega
    apply conic _ hu hcop.symm
    linarith only [he]

end FctCube8.Bruin03

end Bundled_Bruin03Conic

/- Bruin03Even -/
section Bundled_Bruin03Even

namespace FctCube8.Bruin03
open FctCube8.Cert

def EvenTable (v z : ℚ) : Prop :=
  ∃ s t : ℚ,
    (EitherSign z (C5.ev s t) ∧ v = G5 s t) ∨
    (EitherSign z (C7.ev s t) ∧ v = G7 s t) ∨
    (EitherSign z (A9 s t) ∧ v = G9 s t)

structure EvenPointBounds : Prop where
  x5 : ∀ X : ℚ, IsSquare (C5.ev X 1) → X=0 ∨ X=1
  x7 : ∀ X : ℚ, IsSquare (C7.ev X 1) → X=1/2
  x9 : ∀ X : ℚ, IsSquare (C9.ev X 1) → X=9/2

theorem coordinates5 {a b A B C z : ℤ}
    (ha : a=A^2+4*B*C) (hb : b=2*A*B+2*C^2)
    (hn : A^3+2*B^3+4*C^3-6*A*B*C=z^2)
    (cone : Cone A B C) : EvenTable ((-2*(a*b) : ℤ) : ℚ) (z : ℚ) := by
  have hz : (z : ℚ)^2 = ((A^3+2*B^3+4*C^3-6*A*B*C : ℤ) : ℚ) := by exact_mod_cast hn.symm
  obtain ⟨s,t,⟨hA,hB,hC⟩|⟨hA,hB,hC⟩⟩ := cone
  · refine ⟨s,t,Or.inl ⟨Or.inl ?_,?_⟩⟩
    · rw [hz,hA,hB,hC]; norm_num [C5,Sextic.ev]; ring
    · rw [ha,hb,hA,hB,hC]; norm_num [G5]; ring
  · refine ⟨s,t,Or.inl ⟨Or.inr ?_,?_⟩⟩
    · rw [hz,hA,hB,hC]; norm_num [C5,Sextic.ev]; ring
    · rw [ha,hb,hA,hB,hC]; norm_num [G5]; ring

theorem coordinates7 {a b A B C z : ℤ}
    (ha : a= -(A^2+4*B*C)+2*(B^2+2*A*C))
    (hb : b=A^2+4*B*C-(2*A*B+2*C^2))
    (hn : A^3+2*B^3+4*C^3-6*A*B*C=z^2)
    (cone : Cone (A-B-C) B (B-C)) : EvenTable ((-2*(a*b) : ℤ) : ℚ) (z : ℚ) := by
  have hz : (z : ℚ)^2 = ((A^3+2*B^3+4*C^3-6*A*B*C : ℤ) : ℚ) := by exact_mod_cast hn.symm
  obtain ⟨s,t,⟨hW,hB,hU⟩|⟨hW,hB,hU⟩⟩ := cone
  · have hA : A=s^2+4*s*t+2*t^2 := by linarith only [hW,hB,hU]
    have hC : C=2*s*t+2*t^2 := by linarith only [hB,hU]
    refine ⟨s+t,t,Or.inr (Or.inl ⟨Or.inl ?_,?_⟩)⟩
    · rw [hz,hA,hB,hC]; norm_num [C7,Sextic.ev]; ring
    · rw [ha,hb,hA,hB,hC]; norm_num [G7]; ring
  · have hA : A= -(s^2+4*s*t+2*t^2) := by linarith only [hW,hB,hU]
    have hC : C= -(2*s*t+2*t^2) := by linarith only [hB,hU]
    refine ⟨s+t,t,Or.inr (Or.inl ⟨Or.inr ?_,?_⟩)⟩
    · rw [hz,hA,hB,hC]; norm_num [C7,Sextic.ev]; ring
    · rw [ha,hb,hA,hB,hC]; norm_num [G7]; ring

theorem coordinates9 {a b A B C z : ℤ}
    (ha : a= -(A^2+4*B*C)+2*(B^2+2*A*C))
    (hb : b=A^2+4*B*C-(2*A*B+2*C^2))
    (hn : A^3+2*B^3+4*C^3-6*A*B*C=z^2)
    (cone : Cone (B-C) B (A-B-C)) : EvenTable ((-2*(a*b) : ℤ) : ℚ) (z : ℚ) := by
  have hz : (z : ℚ)^2 = ((A^3+2*B^3+4*C^3-6*A*B*C : ℤ) : ℚ) := by exact_mod_cast hn.symm
  obtain ⟨s,t,⟨hU,hB,hW⟩|⟨hU,hB,hW⟩⟩ := cone
  · have hA : A= -s^2+4*s*t-2*t^2 := by linarith only [hW,hB,hU]
    have hC : C= -s^2+2*s*t := by linarith only [hB,hU]
    refine ⟨-t,s-t,Or.inr (Or.inr ⟨Or.inl ?_,?_⟩)⟩
    · rw [hz,hA,hB,hC]; norm_num [A9]; ring
    · rw [ha,hb,hA,hB,hC]; norm_num [G9]; ring
  · have hA : A= -(-s^2+4*s*t-2*t^2) := by linarith only [hW,hB,hU]
    have hC : C= -(-s^2+2*s*t) := by linarith only [hB,hU]
    refine ⟨-t,s-t,Or.inr (Or.inr ⟨Or.inr ?_,?_⟩)⟩
    · rw [hz,hA,hB,hC]; norm_num [A9]; ring
    · rw [ha,hb,hA,hB,hC]; norm_num [G9]; ring

theorem cubic_to_even {a b z : ℤ} (hab : IsCoprime a b) (ha2 : IsCoprime a 2)
    (h : CubicSplit a b z) : EvenTable ((-2*(a*b) : ℤ) : ℚ) (z : ℚ) := by
  obtain ⟨A,B,C,hn,⟨ha,hb,he⟩|⟨ha,hb,he⟩⟩ := h
  · exact coordinates5 ha hb hn (untwisted_conic hab ha2 ha hb he)
  · rcases twisted_conic hab ha hb he with h7 | h9
    · exact coordinates7 ha hb hn h7
    · exact coordinates9 ha hb hn h9

theorem even_table_of_cubic_split (s : CubicSplitComplete) {x z : ℕ} {v : ℤ}
    (hx : 1<x) (hz : 1<z) (hc : x.Coprime z)
    (he : (z:ℤ)^8 + v^3 = (x:ℤ)^2) : EvenTable (v : ℚ) (z : ℚ) := by
  obtain ⟨a,b,hab,ha2,-,hv,hc⟩ := cubic_param_of s hx hz hc he
  rw [hv]
  simpa only [Int.cast_natCast] using cubic_to_even hab ha2 hc

end FctCube8.Bruin03

end Bundled_Bruin03Even

/- Bruin03Bridge -/
section Bundled_Bruin03Bridge

namespace FctCube8.Bruin03
open FctCube8.Cert

theorem ratios_of_even (pts : EvenPointBounds) {v z : ℚ} (hv : v ≠ 0) (hz : z ≠ 0)
    (h : EvenTable v z) : Ratios v z := by
  obtain ⟨s,t,h⟩ := h
  have hz8 : z^8 = (z^2)^4 := by ring
  rcases h with ⟨h,he⟩ | ⟨h,he⟩ | ⟨h,he⟩
  · have h5 := untwist hz exclude_C6
      (show C6.ev s t = -C5.ev s t by norm_num [C6,C5,Sextic.ev]; ring) h
    have ht : t ≠ 0 := by intro ht; exact hv (by simpa [ht,G5] using he)
    rcases pts.x5 _ (Sextic.affine_of_sq ht h5) with hs | hs
    · have h0 := (div_eq_zero_iff.mp hs).resolve_right ht
      exact (hv (by simpa [h0,G5] using he)).elim
    · have hs' := (div_eq_iff ht).mp hs
      right; left
      rw [he,hz8,h5,hs']
      norm_num [G5,C5,Sextic.ev]
      ring
  · have h7 := untwist hz exclude_C8
      (show C8.ev s t = -C7.ev s t by norm_num [C8,C7,Sextic.ev]; ring) h
    by_cases ht : t = 0
    · right; right; left
      rw [he,hz8,h7,ht]
      norm_num [G7,C7,Sextic.ev]
      ring
    · have hs := (div_eq_iff ht).mp (pts.x7 _ (Sextic.affine_of_sq ht h7))
      right; right; right; left
      rw [he,hz8,h7,hs]
      norm_num [G7,C7,Sextic.ev]
      ring
  · have h9 : z^2 = A9 s t := by
      rcases h with h | h
      · exact h
      · have hn : 9*z ≠ 0 := mul_ne_zero (by decide) hz
        apply (exclude_C10.not_rat (s := 3*s) (t := t) hn _).elim
        have he' : C10.ev (3*s) t = -C9.ev (3*s) t := by
          norm_num [C10,C9,Sextic.ev]; ring
        rw [he',c9_map]
        linarith only [h]
    by_cases ht : t = 0
    · right; right; right; right; left
      rw [he,hz8,h9,ht]
      norm_num [G9,A9]
      ring
    · have h9' : (9*z)^2 = C9.ev (3*s) t := by rw [c9_map]; linarith only [h9]
      have hs : s = 3/2*t := by
        have hs' := (div_eq_iff ht).mp (pts.x9 _ (Sextic.affine_of_sq ht h9'))
        linarith only [hs']
      right; right; right; right; right
      rw [he,hz8,h9,hs]
      norm_num [G9,A9]
      ring

theorem classification_even (split : CubicSplitComplete) (pts : EvenPointBounds) : FctCube8.Class2003 := by
  intro x v z hx hv hz hxv hxz hvz he
  have h := even_table_of_cubic_split split hx hz hxz he
  have hv' : (v : ℚ) ≠ 0 := by exact_mod_cast (show v ≠ 0 by omega)
  have hz' : (z : ℚ) ≠ 0 := by exact_mod_cast (show z ≠ 0 by omega)
  obtain ⟨rfl, rfl⟩ := primitive_recovery hz hvz (ratios_of_even pts hv' hz' h)
  refine ⟨Nat.pow_left_injective (n:=2) (by decide) ?_, rfl, rfl⟩
  have hx2 : (x : ℤ)^2 = 30042907^2 := by norm_num at he ⊢; exact he.symm
  exact_mod_cast hx2

end FctCube8.Bruin03

end Bundled_Bruin03Bridge
