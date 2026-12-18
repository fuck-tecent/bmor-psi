import Mathlib
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof.OddFive

def EllipticBound : Prop :=
  ∀ X P Q : ℚ, X ≠ 0 → IsSquare X → IsSquare |X^2-5| →
    P^2+5*Q^2 = |X^2-5| * (X+5) → P*Q = |X^2-5| → X = 1

open WeierstrassCurve

abbrev K := QuadraticAlgebra ℚ 5 0

theorem nonsquare : ¬ IsSquare (5:ℚ) := by
  exact_mod_cast (show ¬ IsSquare ((5:ℕ):ℚ) by rw [Rat.isSquare_natCast_iff]; exact (by decide : Nat.Prime 5).not_isSquare)

noncomputable section
abbrev C := algebraMap ℚ K
def D : K := ⟨5,2⟩

-- With sign s, use the abscissa sX so that the cubic is monic.
def twist (s : ℚ) : WeierstrassCurve K :=
  ⟨0, C s * D, 0, -5, -5 * (C s * D)⟩

theorem discriminant (s : ℚ) :
    (twist s).Δ = 320 * ((C s * D)^2 - 5)^2 := by
  simp only [twist,Δ,b₂,b₄,b₆,b₈]
  ring

theorem smooth {s : ℚ} (hs : s^2 = 1) : (twist s).IsElliptic := by
  let : Fact (¬IsSquare (5:ℚ)) := ⟨nonsquare⟩
  rw [isElliptic_iff, isUnit_iff_ne_zero, discriminant, mul_pow, ← map_pow,hs,map_one,one_mul]
  apply mul_ne_zero (by norm_num)
  apply pow_ne_zero
  intro h
  have e := congrArg (fun x : K => x.im) (sub_eq_zero.mp h)
  rw [← show C 5 = 5 by simp, sq] at e
  change (5:ℚ)*2 + 2*5 + 0*2*2 = 0 at e
  norm_num at e

theorem lift {s X P Q : ℚ} (hs : s^2 = 1) (hsX : s*(X^2-5) = |X^2-5|)
    (hP : P^2+5*Q^2 = |X^2-5| * (X+5)) (hQ : P*Q = |X^2-5|) :
    (twist s).toAffine.Equation (C (s*X)) ⟨P,Q⟩ := by
  have e : (⟨P,Q⟩ : K)^2 = C |X^2-5| * (C X + D) := by
    ext <;> simp [C,D,sq] at *
    · linear_combination hP
    · linear_combination 2*hQ
  rw [Affine.equation_iff, e, ← hsX, map_mul, map_sub, map_pow, map_ofNat, map_mul]
  have h : (C s)^2 = 1 := by rw [←map_pow,hs,map_one]
  simp only [twist,toAffine]
  linear_combination -(C s * (C X)^2 * (C X + D)) * h

def RationalAbscissae : Prop :=
  ∀ (s X : ℚ) (Y : K), s^2 = 1 → 0 ≤ s*(X^2-5) → X ≠ 0 → IsSquare X →
    IsSquare (s*(X^2-5)) → (twist s).toAffine.Equation (C (s*X)) Y → X = 1

theorem of_abscissae (h : RationalAbscissae) : EllipticBound := by
  intro X P Q hn hx hd hP hQ
  obtain ⟨s,hs,he⟩ : ∃ s : ℚ, s^2 = 1 ∧ s*(X^2-5) = |X^2-5| := by
    rcases le_total 0 (X^2-5) with h|h
    · exact ⟨1, by norm_num, by rw [one_mul,abs_of_nonneg h]⟩
    · exact ⟨-1, by norm_num, by rw [neg_one_mul,abs_of_nonpos h]⟩
  exact h s X _ hs (by rw [he]; positivity) hn hx (he.symm ▸ hd) (lift hs he hP hQ)

-- Write f = (1+√5)/2 and r = √5. Translate the abscissa by sD.
-- For an odd numerator a and denominator b², the key invariant in O/2 is
-- a = f c², where b = 2^k c and c is odd. The proof descends on the
-- absolute norm of b. It applies to both signs and to nonrational points.
namespace Descent
open QuadraticAlgebra

abbrev O := QuadraticAlgebra ℤ 1 1
local instance dom : IsDomain O := by
  rw [QuadraticAlgebra.Int.isDomain_iff]
  exact (show ¬ IsSquare ((5:ℕ):ℤ) by rw [Int.isSquare_natCast_iff]; exact (by decide : Nat.Prime 5).not_isSquare)

def f : O := ⟨0,1⟩
def r : O := 2*f-1
theorem ff : f^2 = f+1 := by rw [sq]; ext <;> norm_num [f]
theorem rr : r^2 = 5 := by unfold r; linear_combination 4*ff

theorem nz {x : O} (h : x ≠ 0) : x.norm ≠ 0 := by
  intro e
  have he := algebraMap_norm_eq_mul_star x
  rw [e,map_zero] at he
  exact mul_ne_zero h (star_ne_zero.mpr h) he.symm

theorem approx (a n : ℤ) (hn : n ≠ 0) :
    ∃ q : ℤ, 2*|a-n*q| ≤ |n| := by
  have e := Int.bmod_add_bdiv a n.natAbs
  have t := Int.emod_nonneg a (show (n.natAbs:ℤ) ≠ 0 by omega)
  have u := Int.emod_lt_of_pos a (show (0:ℤ) < n.natAbs by omega)
  have hh : 2*|a - (n.natAbs:ℤ)*a.bdiv n.natAbs| ≤ |n| := by
    rw [← show a.bmod n.natAbs = a - (n.natAbs:ℤ)*a.bdiv n.natAbs by omega, Int.bmod_def]
    split <;> simp only [← Int.natCast_natAbs] <;> omega
  rw [Int.natCast_natAbs] at hh
  rcases le_total 0 n with h|h
  · rw [abs_of_nonneg h] at hh
    exact ⟨_,by rw [abs_of_nonneg h]; exact hh⟩
  · refine ⟨-a.bdiv n.natAbs,?_⟩
    rw [abs_of_nonpos h,neg_mul] at hh
    rw [abs_of_nonpos h,mul_neg]; exact hh

-- Round both coordinates of x/y in the basis 1,f. The absolute norm of the error is less than one.
theorem reduce (x y : O) (hy : y ≠ 0) :
    ∃ q : O, (x-y*q).norm.natAbs < y.norm.natAbs := by
  obtain ⟨a,ha⟩ := approx (x*star y).re _ (nz hy)
  obtain ⟨b,hb⟩ := approx (x*star y).im _ (nz hy)
  let q : O := ⟨a,b⟩
  let z := x*star y - algebraMap ℤ O y.norm*q
  have h1 : 2*|z.re| ≤ |y.norm| := by simpa [z,q] using ha
  have h2 : 2*|z.im| ≤ |y.norm| := by simpa [z,q] using hb
  have h3 : |z.norm| < |y.norm|^2 := by
    rw [norm_def,abs_lt]
    have hp := sq_pos_of_ne_zero (nz hy)
    have := le_abs_self z.re
    have := neg_le_abs z.re
    have := le_abs_self z.im
    have := neg_le_abs z.im
    have h4 := sq_le_sq' (show -|y.norm| ≤ 2*z.re by omega) (show 2*z.re ≤ |y.norm| by omega)
    have h5 := sq_le_sq' (show -|y.norm| ≤ 2*z.im by omega) (show 2*z.im ≤ |y.norm| by omega)
    rw [sq_abs] at *
    constructor <;> nlinarith [sq_nonneg (z.re+z.im),sq_nonneg (z.re-z.im)]
  rw [show z=(x-y*q)*star y by unfold z; rw [algebraMap_norm_eq_mul_star]; ring,
    map_mul,QuadraticAlgebra.norm_star,abs_mul,sq] at h3
  refine ⟨q,?_⟩
  have := lt_of_mul_lt_mul_right h3 (abs_nonneg _)
  exact Int.ofNat_lt.mp (show ((x-y*q).norm.natAbs:ℤ) < y.norm.natAbs by simpa only [Int.natCast_natAbs] using this)

local instance pid : IsPrincipalIdealRing O := by
  classical
  constructor
  intro I
  by_cases h : ∃ n, ∃ y : O, y ∈ I ∧ y ≠ 0 ∧ y.norm.natAbs = n
  · obtain ⟨y,hi,hy,he⟩ := Nat.find_spec h
    refine ⟨y,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hi)⟩
    intro x hx
    obtain ⟨q,hq⟩ := reduce x y hy
    have hz : x-y*q = 0 := by
      by_contra hn
      have hm := Nat.find_min' h ⟨_,I.sub_mem hx (I.mul_mem_right q hi),hn,rfl⟩
      omega
    exact Ideal.mem_span_singleton.mpr ⟨q,sub_eq_zero.mp hz⟩
  · refine ⟨0,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr I.zero_mem)⟩
    intro x hx
    have : x = 0 := by by_contra hn; exact h ⟨_,x,hx,hn,rfl⟩
    exact Ideal.mem_span_singleton.mpr (by simp [this])

theorem fu : IsUnit f := isUnit_iff_norm_isUnit.mpr (by norm_num [norm_def,f])
theorem fi : f*(f-1) = 1 := by linear_combination ff

def Basic (x : O) := x=1 ∨ x= -1 ∨ x=f ∨ x= -f

theorem switch {u : O} (hu : Basic u) : ∃ v z : O, Basic v ∧ f*u=v*z^2 := by
  rcases hu with rfl|rfl|rfl|rfl
  · exact ⟨f,1,.inr (.inr (.inl rfl)),by ring⟩
  · exact ⟨-f,1,.inr (.inr (.inr rfl)),by ring⟩
  · exact ⟨1,f,.inl rfl,by ring⟩
  · exact ⟨-1,f,.inr (.inl rfl),by ring⟩

-- Multiplication by f or its inverse reduces the second coordinate of a unit
-- up to sign, except in the finite range where its absolute value is at most one.
set_option maxHeartbeats 1200000 in
theorem units (x : O) (h : IsUnit x) : ∃ u z : O, Basic u ∧ x=u*z^2 := by
  induction hn : x.im.natAbs using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    have he := Int.isUnit_iff.mp (isUnit_iff_norm_isUnit.mp h)
    simp only [norm_def,one_mul] at he
    by_cases h1 : x.im.natAbs ≤ 1
    · have bound : -2 ≤ x.re ∧ x.re ≤ 2 := by
        have h2 : x.im^2 ≤ 1 := by
          have hh : -1 ≤ x.im ∧ x.im ≤ 1 := by omega
          nlinarith
        rcases he with he|he <;> constructor <;> nlinarith [sq_nonneg (x.re+x.im)]
      have hy : -1 ≤ x.im ∧ x.im ≤ 1 := by omega
      obtain ⟨a,b⟩ := x
      simp only at he bound hy
      obtain ⟨_,_⟩ := bound
      obtain ⟨_,_⟩ := hy
      interval_cases b <;> interval_cases a <;> norm_num at he
      all_goals first
        | refine ⟨1,f,.inl rfl,?_⟩; decide
        | refine ⟨-1,f,.inr (.inl rfl),?_⟩; decide
        | refine ⟨1,f-1,.inl rfl,?_⟩; decide
        | refine ⟨-1,f-1,.inr (.inl rfl),?_⟩; decide
        | refine ⟨f,f-1,.inr (.inr (.inl rfl)),?_⟩; decide
        | refine ⟨-f,f-1,.inr (.inr (.inr rfl)),?_⟩; decide
        | refine ⟨1,1,.inl rfl,?_⟩; decide
        | refine ⟨-1,1,.inr (.inl rfl),?_⟩; decide
        | refine ⟨f,1,.inr (.inr (.inl rfl)),?_⟩; decide
        | refine ⟨-f,1,.inr (.inr (.inr rfl)),?_⟩; decide
    have hs : x.re.natAbs < x.im.natAbs ∨ (x.re+x.im).natAbs < x.im.natAbs := by
      rw [Int.natAbs_lt_iff_sq_lt, Int.natAbs_lt_iff_sq_lt]
      by_contra! hh
      have ht : 1 < x.im^2 := by
        have := Int.natAbs_lt_iff_sq_lt.mp (show (1:ℤ).natAbs < x.im.natAbs by omega)
        simpa using this
      have hz : (x.re^2-x.im^2)*((x.re+x.im)^2-x.im^2) =
          (x.re*x.re+x.re*x.im-x.im*x.im)^2-(x.im^2)^2 := by ring
      have := mul_nonneg (sub_nonneg.mpr hh.1) (sub_nonneg.mpr hh.2)
      rcases he with he|he <;> rw [he] at hz <;> nlinarith
    rcases hs with hs|hs
    · have hlt : (x*(f-1)).im.natAbs < n := by simpa [f,← hn] using hs
      obtain ⟨u,z,hu,eq⟩ := ih _ hlt _ (h.mul (isUnit_of_mul_isUnit_right (show IsUnit (f*(f-1)) by rw [fi]; exact isUnit_one))) rfl
      obtain ⟨v,w,hv,ev⟩ := switch hu
      exact ⟨v,w*z,hv,by
        calc x = f*(x*(f-1)) := by linear_combination -x*fi
             _ = _ := by rw [eq,← mul_assoc,ev]; ring⟩
    · have hlt : (x*f).im.natAbs < n := by simpa [f,← hn] using hs
      obtain ⟨u,z,hu,eq⟩ := ih _ hlt _ (h.mul fu) rfl
      obtain ⟨v,w,hv,ev⟩ := switch hu
      exact ⟨v,w*z*(f-1),hv,by
        calc x = (f*(x*f))*(f-1)^2 := by linear_combination -x*(f*(f-1)+1)*fi
             _ = _ := by rw [eq,← mul_assoc,ev]; ring⟩

theorem rp : Prime r := by
  apply Irreducible.prime
  have hr : r.norm = -5 := by norm_num [r,f,norm_def]
  have hp : Irreducible r.norm := (Int.prime_iff_natAbs_prime.mpr (by rw [hr]; decide)).irreducible
  rw [irreducible_iff] at hp ⊢
  refine ⟨fun h => hp.1 (isUnit_iff_norm_isUnit.mp h),?_⟩
  intro a b h
  rw [isUnit_iff_norm_isUnit,isUnit_iff_norm_isUnit]
  exact hp.2 (by rw [h,map_mul])

-- The maps m, n and l reduce modulo 2, 4 and r respectively.
abbrev T := QuadraticAlgebra (ZMod 2) 1 1
abbrev V := QuadraticAlgebra (ZMod 4) 1 1
def m : O →+* T := mapRingHom (Int.castRingHom (ZMod 2)) (1:ℤ) 1
def n : O →+* V := mapRingHom (Int.castRingHom (ZMod 4)) (1:ℤ) 1
def l : O →+* ZMod 5 := (QuadraticAlgebra.lift (a:=(1:ℤ)) (b:=1)
  (A:=ZMod 5) ⟨3,by norm_num; decide⟩).toRingHom
theorem lf : l f = 3 := by simp [l,f,lift_apply_apply]
theorem lr : l r = 0 := by rw [r,map_sub,map_mul,map_ofNat,lf,map_one]; decide
theorem two (z : O) : m z = 0 ↔ 2 ∣ z := by
  constructor
  · intro h
    have h1 := congrArg QuadraticAlgebra.re h
    have h2 := congrArg QuadraticAlgebra.im h
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re 2).mp h1
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im 2).mp h2
    exact ⟨⟨a,b⟩,by ext <;> norm_num at ha hb ⊢ <;> assumption⟩
  · rintro ⟨x,rfl⟩
    rw [map_mul,map_ofNat,show (2:T)=0 by decide,zero_mul]

theorem five (z : O) : l z = 0 ↔ r ∣ z := by
  constructor
  · intro h
    have h' : ((z.re + 3*z.im : ℤ) : ZMod 5) = 0 := by
      simpa [l,lift_apply_apply,zsmul_eq_mul,mul_comm] using h
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h'
    norm_num at ha
    exact ⟨⟨z.im-a,2*a-z.im⟩,by ext <;> norm_num [r,f] <;> linarith⟩
  · rintro ⟨x,rfl⟩
    rw [map_mul,lr,zero_mul]

theorem tmul (x y : T) : x*y=0 ↔ x=0 ∨ y=0 := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  revert a b c d
  decide
theorem tcube (x : T) (h : x ≠ 0) : x^3=1 := by
  obtain ⟨a,b⟩ := x
  revert a b
  decide
theorem tp : Prime (2:O) := by
  refine ⟨by intro h; have e := congrArg QuadraticAlgebra.re h; norm_num at e,
    fun h => ?_,fun a b e => ?_⟩
  · have := (two 1).mpr h.dvd
    rw [map_one] at this
    exact one_ne_zero this
  · rwa [← two,← two,← tmul,← map_mul,two]

def down : V →+* T := mapRingHom (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)) (1:ZMod 4) 1
theorem dn (x : O) : down (n x) = m x := by
  ext <;> change (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)) (↑(_ : ℤ)) = _ <;> rw [map_intCast] <;> rfl
theorem n6 {x : O} (h : m x ≠ 0) : n x ^ 6 = 1 := by
  rw [← dn] at h
  have e : ∀ a b : ZMod 4, down ⟨a,b⟩ ≠ 0 → (⟨a,b⟩:V)^6 = 1 := by decide
  exact e _ _ h
theorem nNorm {x : O} (h : m x ≠ 0) : (n x).norm^2 = 1 := by
  rw [← dn] at h
  have e : ∀ a b : ZMod 4, down ⟨a,b⟩ ≠ 0 → (⟨a,b⟩:V).norm^2 = 1 := by decide
  exact e _ _ h

-- The translated roots are 0, A and B. Their differences are associates of 2r.
def A (s : O) := 2*s*r*f
def B (s : O) := 2*s*r*f^2
def L (s a b : O) := a-A s*b^2
def R (s a b : O) := a-B s*b^2
def Pt (s a b : O) := IsSquare (a*L s a b*R s a b)
def Sign (s : O) := s=1 ∨ s= -1
theorem ml (s a b : O) : m (L s a b) = m a := by simp [L,A,show m 2=0 by decide]
theorem mr (s a b : O) : m (R s a b) = m a := by simp [R,B,show m 2=0 by decide]
theorem nz_m {a : O} (ha : m a ≠ 0) : a ≠ 0 := fun e => ha (by rw [e,map_zero])
theorem mprod {x y : O} (hx : m x ≠ 0) (hy : m y ≠ 0) : m (x*y) ≠ 0 := by
  rw [map_mul, Ne, tmul]; exact not_or.mpr ⟨hx,hy⟩

theorem modFour {s a b : O} (hs : Sign s) (h : Pt s a b) (ha : m a ≠ 0) :
    (n a - 2*(n b)^2)^3 = 1 := by
  obtain ⟨z,hz⟩ := h
  have hz' : m z ≠ 0 := by
    have hh := mprod (mprod ha (show m (L s a b) ≠ 0 by rwa [ml])) (show m (R s a b) ≠ 0 by rwa [mr])
    rw [hz,map_mul] at hh
    exact fun e => hh (by rw [e,zero_mul])
  have he : n (a*L s a b*R s a b) = n a^2*(n a - 2*(n b)^2) := by
    have e : n (A s)+n (B s)=2 := by rcases hs with rfl|rfl <;> decide
    have e' : n (A s)*n (B s)=0 := by rcases hs with rfl|rfl <;> decide
    simp only [L,R,map_mul,map_sub,map_pow]
    linear_combination -n a^2*n b^2*e + n a*n b^4*e'
  rw [hz,map_mul,← sq] at he
  have hh := congrArg (fun t : V => t^3) he
  rw [mul_pow,← pow_mul,← pow_mul,n6 ha,n6 hz',one_mul] at hh
  exact hh.symm

-- For odd b, normalize modulo 4 by multiplying by the inverse of b².
-- The cube of the resulting unit is one. The norm of the third factor
-- then singles out the residue of the numerator modulo 2.
theorem localUnit {s a b : O} (hs : Sign s) (h : Pt s a b) (ha : m a ≠ 0)
    (hb : m b ≠ 0) (hn : (n (R s a b)).norm = 1) : m a = m f * m b^2 := by
  let w := (n a-2*n b^2)*n b^4
  have hw : w^3 = 1 := by
    unfold w
    rw [mul_pow,modFour hs h ha,one_mul,← pow_mul,show 4*3=6*2 by decide,pow_mul,n6 hb,one_pow]
  have hB : 2-n (B s)=2*n f := by rcases hs with rfl|rfl <;> decide
  have he : w+2*n f=n (R s a b)*n b^4 := by
    unfold R w
    rw [map_sub,map_mul,map_pow]
    linear_combination -hB + (n (B s)-2)*n6 hb
  have hn' : (w+2*n f).norm=1 := by
    rw [he,map_mul,map_pow,hn,one_mul,show (n b).norm^4=((n b).norm^2)^2 by ring,nNorm hb,one_pow]
  have check : ∀ x y : ZMod 4, (⟨x,y⟩:V)^3=1 → (⟨x,y⟩+2*n f:V).norm=1 →
      down ⟨x,y⟩=m f := by decide
  have hw' := check _ _ hw hn'
  change down w=m f at hw'
  unfold w at hw'
  rw [map_mul,map_sub,map_mul,map_ofNat,map_pow,map_pow,dn,dn,show (2:T)=0 by decide,zero_mul,sub_zero] at hw'
  rw [← hw',mul_assoc,← pow_add,show 4+2=3*2 by decide,pow_mul,tcube _ hb,one_pow,mul_one]

theorem cancelSq {x y : O} (hx : x ≠ 0) (h : IsSquare (x^2*y)) : IsSquare y := by
  obtain ⟨z,hz⟩ := h
  rw [← sq] at hz
  obtain ⟨w,rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show x^2 ∣ z^2 from ⟨_,hz.symm⟩)
  rw [mul_pow] at hz
  exact ⟨w,(mul_left_cancel₀ (pow_ne_zero _ hx) hz).trans (sq _)⟩

-- With coprime coordinates and odd a, only r can divide two cubic factors.
-- Thus each squarefree part is a unit or r times a unit.
def ClassRep (x : O) := ∃ u z : O, Basic u ∧ (x=u*z^2 ∨ x=r*u*z^2)
theorem classify {x y z : O} (hx : m x ≠ 0) (h : IsSquare (x*y*z))
    (hd : ∀ p : O, Prime p → p ∣ x → p ∣ y*z → p ∣ r) : ClassRep x := by
  obtain ⟨e,d,he,hs⟩ := exists_sq_mul_squarefree x
  have hn : e ≠ 0 ∧ d ≠ 0 := by simpa [← he] using nz_m hx
  have hq : IsSquare (d*(y*z)) := cancelSq hn.1 (by rwa [← mul_assoc,he,← mul_assoc])
  obtain ⟨t,ht⟩ := hq
  obtain ⟨w,rfl⟩ := hs.isRadical 2 t ⟨_,by rw [sq,ht]⟩
  have hy : d ∣ y*z := ⟨w*w,mul_left_cancel₀ hn.2 (by linear_combination ht)⟩
  have aux (p : O) (hp : Prime p) (hpd : p ∣ d) : r ∣ p :=
    ((hp.dvd_prime_iff_associated rp).mp (hd p hp (he ▸ hpd.mul_left (e^2)) (hpd.trans hy))).symm.dvd
  by_cases hu : IsUnit d
  · obtain ⟨u,v,hb,ev⟩ := units d hu
    exact ⟨u,e*v,hb,.inl (by rw [← he,ev];ring)⟩
  obtain ⟨p,hp,hpd⟩ := WfDvdMonoid.exists_irreducible_factor hu hn.2
  obtain ⟨g,hg⟩ := (aux p hp.prime hpd).trans hpd
  have hgu : IsUnit g := by
    by_contra hu'
    obtain ⟨q,hq,hqg⟩ := WfDvdMonoid.exists_irreducible_factor hu' (right_ne_zero_of_mul (hg ▸ hn.2 : r*g ≠ 0))
    have hrg := (aux q hq.prime (hg.symm ▸ hqg.mul_left r)).trans hqg
    exact rp.not_isUnit (hs r (by rw [hg]; exact mul_dvd_mul_left r hrg))
  obtain ⟨u,v,hb,ev⟩ := units g hgu
  exact ⟨u,e*v,hb,.inr (by rw [← he,hg,ev];ring)⟩

theorem Aunit {s : O} (hs : Sign s) : IsUnit s := by rcases hs with rfl|rfl <;> simp
theorem BA (s : O) : B s-A s = 2*s*r := by unfold B A; rw [ff]; ring

theorem shared {s b a x y : O} (hs : Sign s) (hb : IsCoprime a b) (ha : m a ≠ 0)
    (h : x = a ∨ x=L s a b ∨ x=R s a b)
    (he : x-y=A s*b^2 ∨ x-y=B s*b^2 ∨ x-y=2*s*r*b^2 ∨
          y-x=A s*b^2 ∨ y-x=B s*b^2 ∨ y-x=2*s*r*b^2)
    {p : O} (hp : Prime p) (hx : p ∣ x) (hy : p ∣ y) : p ∣ r := by
  have hd : p ∣ 2*s*r*b^2 := by
    have aux (z : O) (hz : p ∣ z) (e : z=A s*b^2 ∨ z=B s*b^2 ∨ z=2*s*r*b^2) :
        p ∣ 2*s*r*b^2 := by
      rcases e with rfl|rfl|rfl
      · rw [A,mul_right_comm] at hz
        exact (hp.dvd_mul.mp hz).resolve_right fun h => hp.not_isUnit (isUnit_of_dvd_unit h fu)
      · rw [B,mul_right_comm] at hz
        exact (hp.dvd_mul.mp hz).resolve_right fun h => hp.not_isUnit (isUnit_of_dvd_unit h (fu.pow 2))
      · exact hz
    rcases he with e|e|e|e
    · exact aux _ (dvd_sub hx hy) (.inl e)
    · exact aux _ (dvd_sub hx hy) (.inr (.inl e))
    · exact aux _ (dvd_sub hx hy) (.inr (.inr e))
    · exact aux _ (dvd_sub hy hx) e
  have hx' : p ∣ a := by
    rcases h with rfl|rfl|rfl
    · exact hx
    · rw [L] at hx
      exact (dvd_sub_left (by rw [A,mul_right_comm]; exact hd.mul_right f)).mp hx
    · rw [R] at hx
      exact (dvd_sub_left (by rw [B,mul_right_comm]; exact hd.mul_right (f^2))).mp hx
  simp only [hp.dvd_mul] at hd
  rcases hd with ((h2|hu)|hr)|hpb
  · exact (ha ((two _).mpr (((hp.dvd_prime_iff_associated tp).mp h2).symm.dvd.trans hx'))).elim
  · exact (hp.not_isUnit (isUnit_of_dvd_unit hu (Aunit hs))).elim
  · exact hr
  · exact (hp.not_isUnit (hb.isUnit_of_dvd' hx' (hp.dvd_of_dvd_pow hpb))).elim

theorem classes {s a b : O} (hs : Sign s) (h : Pt s a b) (ha : m a ≠ 0) (hb : IsCoprime a b) :
    ClassRep a ∧ ClassRep (L s a b) ∧ ClassRep (R s a b) := by
  have hL : a-L s a b = A s*b^2 := by unfold L; ring
  have hR : a-R s a b = B s*b^2 := by unfold R; ring
  have hD : L s a b - R s a b = 2*s*r*b^2 := by unfold L R; linear_combination b^2 * BA s
  refine ⟨classify ha h ?_, classify (by rwa [ml]) (y:=a) (z:=R s a b) ?_ ?_,
    classify (by rwa [mr]) (y:=a) (z:=L s a b) ?_ ?_⟩
  · intro p hp hx hy
    rcases hp.dvd_mul.mp hy with h1|h1
    · exact shared hs hb ha (.inl rfl) (.inl hL) hp hx h1
    · exact shared hs hb ha (.inl rfl) (.inr (.inl hR)) hp hx h1
  · rwa [mul_comm (L s a b)]
  · intro p hp hx hy
    rcases hp.dvd_mul.mp hy with h1|h1
    · exact shared hs hb ha (.inr (.inl rfl)) (.inr (.inr (.inr (.inl hL)))) hp hx h1
    · exact shared hs hb ha (.inr (.inl rfl)) (.inr (.inr (.inl hD))) hp hx h1
  · rwa [mul_assoc,mul_comm (R s a b)]
  · intro p hp hx hy
    rcases hp.dvd_mul.mp hy with h1|h1
    · exact shared hs hb ha (.inr (.inr rfl)) (.inr (.inr (.inr (.inr (.inl hR))))) hp hx h1
    · exact shared hs hb ha (.inr (.inr rfl)) (.inr (.inr (.inr (.inr (.inr hD))))) hp hx h1

theorem nsq {x : O} (hx : m x ≠ 0) (h : IsSquare x) : n x^3=1 ∧ (n x).norm=1 := by
  obtain ⟨z,rfl⟩ := h
  rw [map_mul] at hx
  have hz : m z ≠ 0 := fun h => hx (by rw [h,zero_mul])
  rw [map_mul,← sq,← pow_mul,map_pow]
  exact ⟨n6 hz,nNorm hz⟩

theorem cls {x u z : O} (hx : m x ≠ 0) (he : x=u*z^2) :
    n x^3=n u^3 ∧ (n x).norm=(n u).norm := by
  rw [he,map_mul,map_pow] at hx ⊢
  have hz : m z ≠ 0 := by intro e; simp [e] at hx
  rw [mul_pow,← pow_mul,n6 hz,mul_one,map_mul,map_pow,nNorm hz,mul_one]
  exact ⟨rfl,rfl⟩

theorem plain {x : O} (hx : m x ≠ 0) (hc : ClassRep x) (hl : (l x)^2=1) :
    (n x).norm=1 ∧ (n x^3=1 → IsSquare x) := by
  obtain ⟨u,z,hu,he|he⟩ := hc
  · obtain ⟨h1,h2⟩ := cls hx he
    rw [he,map_mul,map_pow] at hl
    have h3 : u=1 ∨ u= -1 := by
      rcases hu with rfl|rfl|rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
      · exact (show ∀ t : ZMod 5, (l f*t^2)^2 ≠ 1 by decide) _ hl |>.elim
      · exact (show ∀ t : ZMod 5, (l (-f)*t^2)^2 ≠ 1 by decide) _ hl |>.elim
    rw [h1,h2]
    rcases h3 with rfl|rfl
    · exact ⟨by decide,fun _ => ⟨z,by rw [he,one_mul,sq]⟩⟩
    · exact ⟨by decide,fun h => (by decide : n (-1)^3 ≠ 1) h |>.elim⟩
  · rw [he,map_mul,map_mul,lr] at hl
    norm_num at hl
    exact (by decide : (0:ZMod 5) ≠ 1) hl |>.elim

theorem ram {x y : O} (hx : m x ≠ 0) (hc : ClassRep x) (he : x=r*y) (hy : l y ≠ 0) :
    ((l y)^2=1 → (n x).norm= -1) ∧ ((l y)^2= -1 → (n x).norm=1) ∧
    (n x^3=1 → ∃ z : O, x= -(r*f)*z^2) := by
  obtain ⟨u,z,hu,h|h⟩ := hc
  · have hu' : IsUnit u := by rcases hu with rfl|rfl|rfl|rfl <;> simp [fu]
    have hd := rp.dvd_of_dvd_pow ((rp.dvd_mul.mp (show r ∣ u*z^2 from ⟨y,h.symm.trans he⟩)).resolve_left
      fun h' => rp.not_isUnit (isUnit_of_dvd_unit h' hu'))
    obtain ⟨w,rfl⟩ := hd
    have ey : y=r*(u*w^2) := mul_left_cancel₀ rp.ne_zero (by linear_combination h-he)
    exact (hy (by rw [ey,map_mul,lr,zero_mul])).elim
  obtain ⟨h1,h2⟩ := cls hx h
  have ey : y=u*z^2 := mul_left_cancel₀ rp.ne_zero (by linear_combination h-he)
  rw [ey,map_mul,map_pow,h1,h2]
  have aux : ((l u*(l z)^2)^2=1 → (n (r*u)).norm= -1) ∧
      ((l u*(l z)^2)^2= -1 → (n (r*u)).norm=1) ∧ (n (r*u)^3=1 → u= -f) := by
    generalize l z = t
    rcases hu with rfl|rfl|rfl|rfl <;> revert t <;> decide
  exact ⟨aux.1,aux.2.1,fun ht => ⟨z,by rw [h,aux.2.2 ht,mul_neg]⟩⟩

theorem productNorm {s a b : O} (h : Pt s a b) (ha : m a ≠ 0) :
    (n a).norm * (n (L s a b)).norm * (n (R s a b)).norm=1 := by
  have he := (nsq (mprod (mprod ha (show m (L s a b) ≠ 0 by rwa [ml]))
    (show m (R s a b) ≠ 0 by rwa [mr])) h).2
  simpa only [map_mul] using he

theorem unramified {s a b : O} (ha : m a ≠ 0) (h : Pt s a b)
    (hc : ClassRep a ∧ ClassRep (L s a b) ∧ ClassRep (R s a b)) (hl : l a ≠ 0) :
    (n (R s a b)).norm=1 ∧ (n a^3=1 → n (L s a b)^3=1 → n (R s a b)^3=1 →
      IsSquare a ∧ IsSquare (L s a b) ∧ IsSquare (R s a b)) := by
  obtain ⟨z,hz⟩ := h
  have e := congrArg l hz
  simp only [L,R,A,B,map_mul,map_sub,lr,mul_zero,zero_mul,sub_zero] at e
  have h1 := (show ∀ x y : ZMod 5, x ≠ 0 → x*x*x=y*y → x^2=1 by decide) _ _ hl e
  have h2 := plain ha hc.1 h1
  have h3 := plain (x:=L s a b) (by rwa [ml]) hc.2.1 (by simp [L,A,lr,h1])
  have h4 := plain (x:=R s a b) (by rwa [mr]) hc.2.2 (by simp [R,B,lr,h1])
  exact ⟨h4.1,fun x y z => ⟨h2.2 x,h3.2 y,h4.2 z⟩⟩

theorem realPlace {s : O} (hs : Sign s) : ∃ g : O →ₐ[ℤ] ℝ, 0 < g (r*f) ∧ 0 < g (B s) := by
  have hh := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  rcases hs with rfl|rfl
  · let g : O →ₐ[ℤ] ℝ := QuadraticAlgebra.lift ⟨(1+Real.sqrt 5)/2,by simp; nlinarith⟩
    have he : g f = (1+Real.sqrt 5)/2 := by simp [g,lift_apply_apply,f]
    have hr : g r = Real.sqrt 5 := by rw [r,map_sub,map_mul,map_ofNat,he,map_one];ring
    exact ⟨g,by rw [map_mul,hr,he]; positivity,by simp only [B,map_mul,map_pow,map_one,map_ofNat,hr,he]; positivity⟩
  · let g : O →ₐ[ℤ] ℝ := QuadraticAlgebra.lift ⟨(1-Real.sqrt 5)/2,by simp; nlinarith⟩
    have he : g f = (1-Real.sqrt 5)/2 := by simp [g,lift_apply_apply,f]
    have hr : g r = -Real.sqrt 5 := by rw [r,map_sub,map_mul,map_ofNat,he,map_one];ring
    refine ⟨g,by rw [map_mul,hr,he]; nlinarith,?_⟩
    simp only [B,map_mul,map_pow,map_one,map_ofNat,map_neg,hr,he]
    exact mul_pos (by nlinarith) (sq_pos_of_ne_zero (by linarith))

theorem realExclude {s a b x y : O} (hs : Sign s) (ha : m a ≠ 0) (h : Pt s a b)
    (hx : a= -(r*f)*x^2) (hy : L s a b= -(r*f)*y^2) : False := by
  have hn := nz_m ha
  have hn' := nz_m (show m (L s a b) ≠ 0 by rwa [ml])
  rw [hx] at hn
  rw [hy] at hn'
  have hn'' : r*f*x*y ≠ 0 := by simp only [ne_eq,mul_eq_zero,neg_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0)] at hn hn' ⊢; tauto
  have he : IsSquare (R s a b) := by
    apply cancelSq hn''
    rw [show (r*f*x*y)^2 = a*L s a b by rw [hy,hx]; ring]
    exact h
  obtain ⟨z,hz⟩ := he
  obtain ⟨g,hg,hg'⟩ := realPlace hs
  have gx : g x ≠ 0 := by
    intro h0
    have hh := congrArg g (algebraMap_norm_eq_mul_star x)
    rw [map_mul,h0,zero_mul,algebraMap_int_eq,Int.coe_castRingHom,map_intCast] at hh
    exact nz (show x ≠ 0 by intro e; simp [e] at hn) (by exact_mod_cast hh)
  have h' := congrArg g hz
  simp only [R,hx,map_sub,map_mul,map_neg,map_pow] at h'
  rw [map_mul] at hg
  nlinarith [mul_pos hg (sq_pos_of_ne_zero gx), mul_nonneg hg'.le (sq_nonneg (g b)),sq_nonneg (g z)]

-- If r divides a, divide each factor by r. Their product must still be
-- divisible by r. The three possible vanishing factors modulo r give the
-- three cases below. The last uses a real embedding to exclude two negative factors.
theorem ramCases {s a b : O} (hs : Sign s) (ha : m a ≠ 0) (hb : IsCoprime a b)
    (h : Pt s a b) (hc : ClassRep a ∧ ClassRep (L s a b) ∧ ClassRep (R s a b)) (hl : l a = 0) :
    (n (R s a b)).norm=1 ∧ ¬(n a^3=1 ∧ n (L s a b)^3=1) := by
  obtain ⟨x,hx⟩ := (five a).mp hl
  have hb5 : l b ≠ 0 := fun e => rp.not_isUnit (hb.isUnit_of_dvd' ((five _).mp hl) ((five _).mp e))
  let y := x-2*s*f*b^2
  let z := x-2*s*f^2*b^2
  have hy : L s a b=r*y := by unfold L A y;rw [hx]; ring
  have hz : R s a b=r*z := by unfold R B z;rw [hx]; ring
  have hdiv : l x * l y * l z=0 := by
    obtain ⟨w,hw⟩ := h
    rw [hy,hz,hx,show r*x*(r*y)*(r*z)=r^2*(r*(x*y*z)) by ring] at hw
    obtain ⟨v,hv⟩ := cancelSq rp.ne_zero (show IsSquare (r^2*(r*(x*y*z))) from ⟨w,hw⟩)
    obtain ⟨k,rfl⟩ := rp.dvd_of_dvd_pow (show r ∣ v^2 from ⟨_,by rw [sq,hv]⟩)
    have he : x*y*z=r*(k*k) := mul_left_cancel₀ rp.ne_zero (by linear_combination hv)
    rw [← map_mul,← map_mul,five]; exact ⟨_,he⟩
  have ht : (l x=0 ∧ l y^2=1 ∧ l z^2= -1) ∨ (l y=0 ∧ l x^2=1 ∧ l z^2= -1) ∨
      (l z=0 ∧ l x^2= -1 ∧ l y^2= -1) := by
    unfold y z at hdiv ⊢
    simp only [map_sub,map_mul,map_pow,map_ofNat,lf] at hdiv ⊢
    have hsg : l s=1 ∨ l s= -1 := by rcases hs with rfl|rfl <;> simp
    generalize l s=t at hsg hdiv ⊢
    generalize l x=i at hdiv ⊢
    generalize l b=j at hb5 hdiv ⊢
    rcases hsg with rfl|rfl <;> revert i j <;> decide
  have hX := ram ha hc.1 hx
  have hY := ram (show m (L s a b) ≠ 0 by rwa [ml]) hc.2.1 hy
  have hZ := ram (show m (R s a b) ≠ 0 by rwa [mr]) hc.2.2 hz
  have sq1 (w : ZMod 5) (h1 : w^2=1) : w ≠ 0 := by revert w; decide
  have sq2 (w : ZMod 5) (h1 : w^2= -1) : w ≠ 0 := by revert w; decide
  have nc (w : O) (h1 : (n w).norm= -1) (h2 : n w^3=1) : False := by
    have e := congrArg QuadraticAlgebra.norm h2
    rw [map_pow,h1,map_one] at e
    exact (by decide : (-1:ZMod 4)^3 ≠ 1) e
  rcases ht with ⟨_,e1,e2⟩|⟨_,e1,e2⟩|⟨_,e1,e2⟩
  · exact ⟨(hZ (sq2 _ e2)).2.1 e2, fun h' => nc _ ((hY (sq1 _ e1)).1 e1) h'.2⟩
  · exact ⟨(hZ (sq2 _ e2)).2.1 e2, fun h' => nc _ ((hX (sq1 _ e1)).1 e1) h'.1⟩
  · specialize hX (sq2 _ e1)
    specialize hY (sq2 _ e2)
    have hN := productNorm h ha
    rw [hX.2.1 e1,hY.2.1 e2,one_mul,one_mul] at hN
    refine ⟨hN,fun h' => ?_⟩
    obtain ⟨u,hu⟩ := hX.2.2 h'.1
    obtain ⟨v,hv⟩ := hY.2.2 h'.2
    exact realExclude hs ha h hu hv

-- For even b the three factors are all squares, allowing a halving step.
theorem primitive {s a b : O} (hs : Sign s) (ha : m a ≠ 0) (hb : IsCoprime a b)
    (h : Pt s a b) :
    (m b ≠ 0 → m a=m f*m b^2) ∧
    (m b=0 → IsSquare a ∧ IsSquare (L s a b) ∧ IsSquare (R s a b)) := by
  have hc := classes hs h ha hb
  by_cases hl : l a=0
  · obtain ⟨h1,h2⟩ := ramCases hs ha hb h hc hl
    refine ⟨fun e => localUnit hs h ha e h1,fun e => (h2 ?_).elim⟩
    obtain ⟨w,rfl⟩ := (two _).mp e
    have hn : n (2*w)^2=0 := by rw [map_mul,mul_pow,show n 2^2=0 by decide,zero_mul]
    have he := modFour hs h ha
    rw [hn,mul_zero,sub_zero] at he
    exact ⟨he,by rw [L,map_sub,map_mul,map_pow,hn,mul_zero,sub_zero,he]⟩
  obtain ⟨h1,h2⟩ := unramified ha h hc hl
  refine ⟨fun e => localUnit hs h ha e h1,fun e => ?_⟩
  obtain ⟨w,rfl⟩ := (two _).mp e
  have hn : n (2*w)^2=0 := by rw [map_mul,mul_pow,show n 2^2=0 by decide,zero_mul]
  have he := modFour hs h ha
  rw [hn,mul_zero,sub_zero] at he
  exact h2 he (by rw [L,map_sub,map_mul,map_pow,hn,mul_zero,sub_zero,he])
    (by rw [R,map_sub,map_mul,map_pow,hn,mul_zero,sub_zero,he])

-- Choose the sign of y so that the half sum has the same residue as x.
theorem chooseRoot {x y : O} (h : 8 ∣ x^2-y^2) :
    ∃ u : O, m u=m x ∧ u*(x-u)*4=x^2-y^2 := by
  obtain ⟨k,hk⟩ := h
  have h2 : 2 ∣ x-y := by
    apply tp.dvd_of_dvd_pow (n:=2)
    exact ⟨4*k-x*y+y^2,by linear_combination hk⟩
  obtain ⟨v,hv⟩ := h2
  have hh : v*(x-v)*4=x^2-y^2 := by linear_combination -(x+y-2*v)*hv
  have ht : v*(x-v)=2*k := by
    apply mul_right_cancel₀ (show (4:O) ≠ 0 by decide)
    linear_combination hh+hk
  rcases tp.dvd_or_dvd (show 2 ∣ v*(x-v) from ⟨k,ht⟩) with h|h
  · exact ⟨x-v,by rw [map_sub,(two _).mpr h,sub_zero],by linear_combination hh⟩
  · exact ⟨v,(sub_eq_zero.mp (by rw [← map_sub,two]; exact h)).symm,hh⟩

-- With x², y² and z² the three factors, put u = (x+y)/2, v = (x+z)/2.
-- The new factors are uv, u(u+v−x) and v(u+v−x).
theorem halve {s a b : O} (hs : Sign s) (ha : m a ≠ 0) (hb : IsCoprime a (2*b))
    (h : Pt s a (2*b)) : ∃ c : O, m c=m a ∧ Pt s c b := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := (primitive hs ha hb h).2 (by rw [map_mul,show m 2=0 by decide,zero_mul])
  rw [← sq] at hx hy hz
  unfold L at hy
  unfold R at hz
  have ey : x^2-y^2=4*(A s*b^2) := by linear_combination hy-hx
  have ez : x^2-z^2=4*(B s*b^2) := by linear_combination hz-hx
  obtain ⟨u,hu,eu⟩ := chooseRoot (x:=x) (y:=y) ⟨s*r*f*b^2,by rw [ey,A];ring⟩
  obtain ⟨v,hv,ev⟩ := chooseRoot (x:=x) (y:=z) ⟨s*r*f^2*b^2,by rw [ez,B];ring⟩
  refine ⟨u*v,by rw [map_mul,hu,hv,hx,map_pow,sq],?_⟩
  have el : L s (u*v) b=u*(u+v-x) := by
    unfold L
    apply mul_left_cancel₀ (show (4:O) ≠ 0 by decide)
    linear_combination eu+ey
  have er : R s (u*v) b=v*(u+v-x) := by
    unfold R
    apply mul_left_cancel₀ (show (4:O) ≠ 0 by decide)
    linear_combination ev+ez
  exact ⟨u*v*(u+v-x),by rw [el,er];ring⟩

-- A prime common to a and b can be removed with its square from a.
theorem peel {s a b p : O} (h : Pt s a (p*b)) (hp : Prime p) (ha : p ∣ a) :
    ∃ c, a=p^2*c ∧ Pt s c b := by
  obtain ⟨w,rfl⟩ := ha
  have hw : p ∣ w := by
    have h' : IsSquare (p*(w*(w-p*A s*b^2)*(w-p*B s*b^2))) := by
      apply cancelSq hp.ne_zero
      unfold Pt L R at h
      convert h using 1
      ring
    obtain ⟨t,ht⟩ := h'
    obtain ⟨k,rfl⟩ := hp.dvd_of_dvd_pow (show p ∣ t^2 by rw [sq,← ht];exact dvd_mul_right _ _)
    have e : w*(w-p*A s*b^2)*(w-p*B s*b^2)=p*k^2 :=
      mul_left_cancel₀ hp.ne_zero (by linear_combination ht)
    have e1 : p ∣ p*A s*b^2 := by exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have e2 : p ∣ p*B s*b^2 := by exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have e' : p ∣ w*(w-p*A s*b^2)*(w-p*B s*b^2) := ⟨_,e⟩
    simp only [hp.dvd_mul,dvd_sub_left e1,dvd_sub_left e2,or_self] at e'
    exact e'
  obtain ⟨c,rfl⟩ := hw
  refine ⟨c,by ring,?_⟩
  unfold Pt L R at h ⊢
  apply cancelSq (pow_ne_zero 3 hp.ne_zero)
  convert h using 1
  ring

-- Both cancellation and halving preserve the asserted residue while
-- strictly reducing the absolute norm of the denominator parameter.
theorem descent {s a b c : O} {k : ℕ} (hs : Sign s) (h : Pt s a b)
    (ha : m a ≠ 0) (hb : b=2^k*c) (hc : m c ≠ 0) : m a=m f*m c^2 := by
  have hb0 : b ≠ 0 := hb.symm ▸ mul_ne_zero (pow_ne_zero k tp.ne_zero) (nz_m hc)
  induction hn : b.norm.natAbs using Nat.strong_induction_on generalizing a b c k with
  | ind i ih =>
    have lt (p d : O) (hp : Prime p) (e : b=p*d) : d.norm.natAbs < i := by
      have hn' := nz hb0
      rw [e,map_mul,Int.natAbs_mul] at hn
      have hp' := hp.not_isUnit
      rw [isUnit_iff_norm_isUnit,Int.isUnit_iff] at hp'
      have hp0 := nz hp.ne_zero
      have hd0 := nz (right_ne_zero_of_mul (show p*d ≠ 0 by rwa [← e]))
      nlinarith [show 1 < p.norm.natAbs by omega,show 0 < d.norm.natAbs by omega]
    by_cases hcp : IsCoprime a b
    · cases k with
      | zero =>
        rw [pow_zero,one_mul] at hb
        subst c
        exact (primitive hs ha hcp h).1 hc
      | succ k =>
        rw [pow_succ',mul_assoc] at hb
        subst b
        obtain ⟨u,hu,ht⟩ := halve hs ha hcp h
        rw [← hu]
        exact ih _ (lt 2 _ tp rfl) ht (hu.symm ▸ ha) rfl hc (right_ne_zero_of_mul hb0) rfl
    have hh := mt (isCoprime_of_prime_dvd (x:=a) (y:=b) (by simp [hb0])) hcp
    push Not at hh
    obtain ⟨p,hp,hpa,hpb⟩ := hh
    have hpc : p ∣ c := by
      rw [hb] at hpb
      rcases hp.dvd_or_dvd hpb with hh|hh
      · have e := ((hp.dvd_prime_iff_associated tp).mp (hp.dvd_of_dvd_pow hh)).symm.dvd
        exact (ha ((two _).mpr (e.trans hpa))).elim
      · exact hh
    obtain ⟨d,rfl⟩ := hpc
    have e : b=p*(2^k*d) := by rw [hb]; ring
    obtain ⟨u,hu,ht⟩ := peel (show Pt s a (p*(2^k*d)) by rwa [← e]) hp hpa
    rw [hu,map_mul,map_pow] at ha ⊢
    have hm : m u ≠ 0 := by intro e'; simp [e'] at ha
    have hd : m d ≠ 0 := by intro e'; simp [e'] at hc
    have hl := ih _ (lt p _ hp e) ht hm rfl hd (right_ne_zero_of_mul (show p*(2^k*d) ≠ 0 by rwa [← e])) rfl
    rw [hl,map_mul]; ring

theorem mint (a : ℤ) : m a = 0 ∨ m a = 1 := by
  rcases Int.emod_two_eq_zero_or_one a with h|h
  · obtain ⟨k,hk⟩ := (show 2 ∣ a by omega)
    exact .inl ((two _).mpr ⟨(k:O),by rw [hk];push_cast; rfl⟩)
  · obtain ⟨k,hk⟩ := (show 2 ∣ a-1 by omega)
    right
    rw [show a=2*k+1 by omega]
    push_cast
    rw [map_add,map_mul,show m 2=0 by decide,zero_mul,zero_add,map_one]

theorem intDen {s a : O} {b : ℤ} (hs : Sign s) (h : Pt s a b) (hb : b ≠ 0)
    (ha : m a ≠ 0) : m a=m f := by
  obtain ⟨c,he,hc⟩ := (Int.finiteMultiplicity_iff.mpr
    (show (2:ℤ).natAbs ≠ 1 ∧ b ≠ 0 from ⟨by decide,hb⟩)).exists_eq_pow_mul_and_not_dvd
  have mc : m c=1 := by
    obtain ⟨k,hk⟩ := (show 2 ∣ c-1 by omega)
    rw [show c=2*k+1 by omega]
    push_cast
    rw [map_add,map_mul,show m 2=0 by decide,zero_mul,zero_add,map_one]
  have he' : (b:O)=2^multiplicity 2 b*(c:O) := by rw [← Int.cast_ofNat (R:=O) (n:=2),← Int.cast_pow,← Int.cast_mul,he.symm]
  simpa only [mc,one_pow,mul_one] using descent hs h ha he' (by rw [mc];exact one_ne_zero)

-- Intersect the line of slope p with the monic cubic at its third root.
theorem chord {U V x y z w p : O} (hx : x*(x-U)*(x-V)=z^2)
    (hy : y*(y-U)*(y-V)=w^2) (hd : x ≠ y) (hp : z-w=p*(x-y)) :
    let t := p^2+U+V-x-y
    IsSquare (t*(t-U)*(t-V)) := by
  intro t
  have e : x^2+x*y+y^2-(U+V)*(x+y)+U*V=p*(z+w) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
    linear_combination hx-hy+(z+w)*hp
  refine ⟨z+p*(t-x),?_⟩
  unfold t
  linear_combination hx+(p^2+U+V-2*x-y)*e - p*(p^2+U+V-2*x-y)*hp

-- On the negative twist the point above X = 1 has translated coordinates
-- (−4(f+1), 4f). A difference of abscissae divisible by 8 forces the same
-- divisibility for the difference of ordinates.
def base : O := -4*(f+1)
theorem baseEq (b : O) :
    (base*b^2)*L (-1) (base*b^2) b*R (-1) (base*b^2) b = (4*f*b^3)^2 := by
  unfold L R
  have h : base*(base-A (-1))*(base-B (-1))=(4*f)^2 := by decide
  linear_combination b^6*h

theorem near {a b k y : O} (he : a=base*b^2+8*k)
    (hy : a*L (-1) a b*R (-1) a b=y^2) : 8 ∣ y-4*f*b^3 := by
  have hA : A (-1)=2*(-r*f) := by decide
  have hB : B (-1)=2*(-r*f^2) := by decide
  have hU : base=2*(-2*(f+1)) := by decide
  have h : 32 ∣ y^2-(4*f*b^3)^2 := by
    rw [← hy,← baseEq,he]
    unfold L R
    rw [hU,hA,hB]
    generalize -2*(f+1) = u
    generalize -r*f = v
    generalize -r*f^2 = w
    refine ⟨k*((u*b^2+4*k-v*b^2)*(u*b^2+4*k-w*b^2)+
      u*b^2*(u*b^2+4*k-w*b^2)+u*b^2*(u*b^2-v*b^2)),?_⟩
    ring
  obtain ⟨t,ht⟩ := h
  obtain ⟨q,hq⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show (4:O)^2 ∣ y^2 from ⟨2*t+(f*b^3)^2,by linear_combination ht⟩)
  have h2 : 2 ∣ q-f*b^3 := by
    apply tp.dvd_of_dvd_pow (n:=2)
    rw [hq] at ht
    refine ⟨t-q*(f*b^3)+(f*b^3)^2,?_⟩
    apply mul_left_cancel₀ (show (16:O) ≠ 0 by decide)
    linear_combination ht
  obtain ⟨p,hp⟩ := h2
  exact ⟨p,by linear_combination hq+4*hp⟩

-- Take the chord through the base point. Its slope has numerator p and
-- integer denominator bk. If p is odd, descent forces p² = f modulo 2.
theorem translated {a y p : O} {b k : ℤ} (hb : m b=1) (hk : k ≠ 0)
    (he : a=base*(b:O)^2+8*k) (hy : a*L (-1) a b*R (-1) a b=y^2)
    (hp : y-4*f*(b:O)^3=8*p) : m p=0 ∨ m p^2=m f := by
  let d : O := ↑(b*k)
  let U := A (-1)*d^2
  let V := B (-1)*d^2
  let x := a*(k:O)^2
  let q := base*d^2
  have ed : d=(b:O)*k := Int.cast_mul _ _
  have h1 : x*(x-U)*(x-V)=(y*(k:O)^3)^2 := by
    unfold x U V
    rw [ed]
    unfold L R at hy
    linear_combination (k:O)^6*hy
  have h2 : q*(q-U)*(q-V)=(4*f*d^3)^2 := baseEq d
  have hd : x-q=8*(k:O)^3 := by
    unfold x q
    rw [ed,he]
    ring
  have hk' : (k:O) ≠ 0 := by
    intro h
    have e := congrArg QuadraticAlgebra.re h
    simp at e
    contradiction
  have hd' : x ≠ q := sub_ne_zero.mp (by rw [hd];exact mul_ne_zero (by decide) (pow_ne_zero 3 hk'))
  have he' : y*(k:O)^3-4*f*d^3=p*(x-q) := by rw [ed,hd];linear_combination (k:O)^3*hp
  have ht : Pt (-1) (p^2+U+V-x-q) d := chord h1 h2 hd' he'
  have me : m (p^2+U+V-x-q) = m p^2 := by
    have ma : m a=0 := by rw [he,map_add,map_mul,map_mul,show m base=0 by decide,show m 8=0 by decide];simp
    unfold U V x q
    simp only [map_sub,map_add,map_mul,map_pow,show m base=0 by decide,
      show m (A (-1))=0 by decide,show m (B (-1))=0 by decide,ma,zero_mul,add_zero,sub_zero]
  by_cases h0 : m p=0
  · exact .inl h0
  have hb' : b ≠ 0 := by intro e; simp [e] at hb
  have hn : m (p^2+U+V-x-q) ≠ 0 := by rw [me,sq,Ne,tmul];simp [h0]
  exact .inr (me.symm.trans (intDen (.inr rfl) ht (mul_ne_zero hb' hk) hn))

-- The two choices of sign for y give slope numerators differing, up to
-- sign, by f modulo 2. They cannot both satisfy the preceding restriction.
theorem negative {a : O} {b k : ℤ} (hb : m b=1) (he : a=base*(b:O)^2+8*k)
    (h : Pt (-1) a b) : k=0 := by
  by_contra hk
  obtain ⟨y,hy⟩ := h
  rw [← sq] at hy
  obtain ⟨p,hp⟩ := near he hy
  have h1 := translated hb hk he hy hp
  have h2 := translated (p:= -p-f*(b:O)^3) (y:= -y) hb hk he (by rw [neg_sq,hy])
    (by linear_combination -hp)
  rw [map_sub,map_neg,map_mul,map_pow,hb,one_pow,mul_one] at h2
  have ht : ∀ u v : ZMod 2, let t : T := ⟨u,v⟩
      (t=0 ∨ t^2=m f) → (-t-m f=0 ∨ (-t-m f)^2=m f) → False := by decide
  exact ht _ _ h1 h2

def delta : O := 3+4*f
theorem eight {a : ℤ} (ha : m a=1) : ∃ k : ℤ, a^2=1+8*k := by
  have ho : ¬ 2 ∣ a := by
    rintro ⟨t,rfl⟩
    rw [Int.cast_mul,map_mul,show m ((2:ℤ):O)=0 by decide,zero_mul] at ha
    exact (by decide : (0:T) ≠ 1) ha
  obtain ⟨k,hk⟩ := (show 2 ∣ a-1 by omega)
  obtain ⟨w,hw⟩ := (show 2 ∣ k*(k+1) by
    rcases (show 2 ∣ k ∨ 2 ∣ k+1 by omega) with e|e
    · exact dvd_mul_of_dvd_left e _
    · exact dvd_mul_of_dvd_right e _)
  exact ⟨w,by rw [show a=2*k+1 by omega]; linear_combination 4*hw⟩

theorem oddSign {a b s : ℤ} (ha : m a=1) (hb : m b=1) (hs : s=1 ∨ s= -1)
    (h : IsSquare (s*(a^4-5*b^4))) : s= -1 := by
  obtain ⟨k,hk⟩ := eight ha
  obtain ⟨t,ht⟩ := eight hb
  rcases hs with rfl|hs
  · obtain ⟨z,hz⟩ := h
    have e : z^2=12+16*(k+4*k^2-5*t-20*t^2-1) := by
      rw [sq,← hz,show a^4=(a^2)^2 by ring,show b^4=(b^2)^2 by ring,hk,ht]
      ring
    have h' := congrArg (Int.castRingHom (ZMod 16)) e
    simp only [map_pow,map_add,map_mul,map_ofNat,show (16:ZMod 16)=0 by decide,zero_mul,add_zero] at h'
    exact (show ∀ x : ZMod 16, x^2 ≠ 12 by decide) _ h' |>.elim
  · exact hs

-- The invariant excludes opposite parities. For two odd coordinates,
-- the rational square condition modulo 16 forces the negative twist.
theorem intClass {a b s : ℤ} (hs : s=1 ∨ s= -1) (hc : IsCoprime a b) (hb : b ≠ 0)
    (hd : IsSquare (s*(a^4-5*b^4)))
    (h : Pt s (s*((a:O)^2+delta*b^2)) b) : a^2=b^2 := by
  have hs' : Sign s := by rcases hs with rfl|rfl <;> simp [Sign]
  have hm : m s=1 := by rcases hs with rfl|rfl <;> decide
  have h1 : m a=1 ∧ m b=1 := by
    have he : m (s*((a:O)^2+delta*b^2)) = m a^2+m b^2 := by
      rw [map_mul,hm,one_mul,map_add,map_mul,map_pow,map_pow,show m delta=1 by decide,one_mul]
    have bad : m a^2+m b^2 ≠ 1 := by
      intro e
      rw [e] at he
      have hh := intDen hs' h hb (by rw [he];exact one_ne_zero)
      exact (by decide : (1:T) ≠ m f) (he.symm.trans hh)
    rcases mint a with e|e <;> rcases mint b with e'|e'
    · obtain ⟨u,v,hu⟩ := hc
      have h' := congrArg m (show (u:O)*a+v*b=1 by exact_mod_cast hu)
      rw [map_add,map_mul,map_mul,e,e',mul_zero,mul_zero,zero_add,map_one] at h'
      exact (by decide : (0:T) ≠ 1) h' |>.elim
    · exact (bad (by rw [e,e'];decide)).elim
    · exact (bad (by rw [e,e'];decide)).elim
    · exact ⟨e,e'⟩
  obtain rfl := oddSign h1.1 h1.2 hs hd
  obtain ⟨i,hi⟩ := eight h1.1
  obtain ⟨j,hj⟩ := eight h1.2
  have e : ((-1:ℤ):O)*((a:O)^2+delta*b^2)=base*(b:O)^2+8*((j-i:ℤ):O) := by
    have he : (b:O)^2-(a:O)^2=8*((j-i:ℤ):O) := by exact_mod_cast (show b^2-a^2=8*(j-i) by omega)
    rw [Int.cast_neg,Int.cast_one]
    unfold delta base
    linear_combination he
  rw [Int.cast_neg,Int.cast_one] at h e
  have hz := negative h1.2 e h
  omega

-- Return to the original model by sending f to (1+√5)/2.
def emb : O →ₐ[ℤ] K :=
  QuadraticAlgebra.lift ⟨⟨1/2,1/2⟩,by
    ext <;> norm_num [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]⟩

theorem re_emb (x : O) : (emb x).re=x.re+x.im/2 := by
  simp [emb,QuadraticAlgebra.lift_apply_apply,zsmul_eq_mul]; ring
theorem im_emb (x : O) : (emb x).im=x.im/2 := by
  simp [emb,QuadraticAlgebra.lift_apply_apply,zsmul_eq_mul]; ring

theorem embInj : Function.Injective emb := by
  intro x y h
  have hi := congrArg QuadraticAlgebra.im h
  have hr := congrArg QuadraticAlgebra.re h
  rw [im_emb,im_emb] at hi
  rw [re_emb,re_emb] at hr
  ext
  · exact_mod_cast (show (x.re:ℚ)=y.re by linarith)
  · exact_mod_cast (show (x.im:ℚ)=y.im by linarith)

theorem clear (Y : K) : ∃ d x : O, d ≠ 0 ∧ emb x=emb d*Y := by
  let d := Y.re.den*Y.im.den
  have hd : d ≠ 0 := Nat.mul_ne_zero Y.re.den_nz Y.im.den_nz
  let u := Y.re.num*Y.im.den
  let v := Y.im.num*Y.re.den
  have hu : (u:ℚ)=d*Y.re := by unfold u d; push_cast; rw [← Rat.mul_den_eq_num]; ring
  have hv : (v:ℚ)=d*Y.im := by unfold v d; push_cast; rw [← Rat.mul_den_eq_num]; ring
  refine ⟨d,⟨u-v,2*v⟩,?_,?_⟩
  · intro e
    have h := congrArg QuadraticAlgebra.re e
    simp at h
    contradiction
  · ext
    · rw [re_emb,map_natCast]
      simp [hu,hv]
    · rw [im_emb,map_natCast]
      simp [hv]

-- Clear both rational coordinates, then cancel a square in the principal ideal ring.
theorem reflect {x : O} {Y : K} (h : emb x=Y^2) : IsSquare x := by
  obtain ⟨d,z,hd,hz⟩ := clear Y
  apply cancelSq hd
  refine ⟨z,embInj ?_⟩
  rw [map_mul,map_pow,map_mul,h,hz];ring

theorem deltaK : emb delta=D := by
  ext
  · rw [re_emb,show delta=⟨3,4⟩ by decide];norm_num [D]
  · rw [im_emb,show delta=⟨3,4⟩ by decide];norm_num [D]

theorem scale {s a b : ℤ} {X : ℚ} {Y : K} (hs : s=1 ∨ s= -1)
    (hx : X*(b:ℚ)^2=(a:ℚ)^2)
    (hy : (twist s).toAffine.Equation (C (s*X)) Y) :
    Pt s (s*((a:O)^2+delta*b^2)) b := by
  have hA : A s=(s:O)*(delta-r) := by unfold A;rw [show delta-r=2*r*f by decide];ring
  have hB : B s=(s:O)*(delta+r) := by unfold B;rw [show delta+r=2*r*f^2 by decide];ring
  have hx' : C X*(b:K)^2=(a:K)^2 := by simpa only [map_mul,map_pow,map_intCast] using congrArg C hx
  have hr : emb r^2=5 := by rw [← map_pow,rr,map_ofNat]
  rw [Affine.equation_iff,map_mul] at hy
  simp only [twist,toAffine,map_intCast,zero_mul,add_zero] at hy
  unfold Pt L R
  rw [hA,hB]
  apply reflect (Y:=Y*(b:K)^3)
  simp only [map_mul,map_add,map_sub,map_pow,map_intCast,deltaK]
  rw [← hx',mul_pow,hy]
  rcases hs with rfl|rfl <;> push_cast
  · linear_combination -(C X+D)*(b:K)^6 * hr
  · linear_combination (C X+D)*(b:K)^6 * hr

theorem signed {s : ℤ} {X : ℚ} {Y : K} (hs : s=1 ∨ s= -1) (hx : IsSquare X)
    (hd : IsSquare (s*(X^2-5))) (hy : (twist s).toAffine.Equation (C (s*X)) Y) : X=1 := by
  obtain ⟨q,hq⟩ := hx
  let a := q.num
  let b : ℤ := q.den
  have hb : b ≠ 0 := by simp [b]
  have hq' : X*(b:ℚ)^2=(a:ℚ)^2 := by
    rw [hq,← sq,← mul_pow]
    simp [b,a,Rat.mul_den_eq_num]
  have h1 : IsSquare (s*(a^4-5*b^4)) := by
    rw [← Rat.isSquare_intCast_iff]
    obtain ⟨w,hw⟩ := hd
    refine ⟨w*(b:ℚ)^2,?_⟩
    push_cast
    rw [show (a:ℚ)^4=((a:ℚ)^2)^2 by ring,← hq']
    linear_combination (b:ℚ)^4*hw
  have he := intClass hs (Rat.isCoprime_num_den q) hb h1 (scale hs hq' hy)
  apply mul_right_cancel₀ (pow_ne_zero 2 (show (b:ℚ) ≠ 0 by exact_mod_cast hb))
  rw [hq',one_mul]
  exact_mod_cast he
end Descent

theorem abscissae : RationalAbscissae := by
  intro s X Y hs _ _ hx hd hy
  obtain ⟨t,ht,rfl⟩ : ∃ t : ℤ, (t=1 ∨ t= -1) ∧ s=t := by
    rcases sq_eq_one_iff.mp hs with h|h
    · exact ⟨1,.inl rfl,by simp [h]⟩
    · exact ⟨-1,.inr rfl,by simp [h]⟩
  exact Descent.signed ht hx hd hy

theorem rationalPoints : EllipticBound := of_abscissae abscissae

end
end FctQuarticProof.OddFive
