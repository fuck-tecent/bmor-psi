import Conjectures.Goldbach.Anon16Fermat7p5.Part4Mumford

noncomputable section
namespace Fermat75.Jets

abbrev F := ZMod 7
instance prime : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Coefficients in the parameter t - 2, through degree two. -/
structure T where
  a : F
  b : F
  c : F
  deriving DecidableEq

theorem eq {x y : T} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x
  cases y
  congr

instance : Zero T := ⟨⟨0,0,0⟩⟩
instance : One T := ⟨⟨1,0,0⟩⟩
instance : Add T := ⟨fun x y => ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩⟩
instance : Neg T := ⟨fun x => ⟨-x.a,-x.b,-x.c⟩⟩
instance : Mul T := ⟨fun x y =>
  ⟨x.a*y.a,x.a*y.b+x.b*y.a,x.a*y.c+x.b*y.b+x.c*y.a⟩⟩

@[local simp] theorem sum (x y : T) : x+y = ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩ := rfl
@[local simp] theorem prod (x y : T) : x*y =
    ⟨x.a*y.a,x.a*y.b+x.b*y.a,x.a*y.c+x.b*y.b+x.c*y.a⟩ := rfl
@[local simp] theorem minus (x : T) : -x = ⟨-x.a,-x.b,-x.c⟩ := rfl
@[local simp] theorem zero : (0:T) = ⟨0,0,0⟩ := rfl
@[local simp] theorem one : (1:T) = ⟨1,0,0⟩ := rfl

instance : CommRing T := by
  apply CommRing.ofMinimalAxioms <;> intros <;> apply eq <;>
    simp only [sum,prod,minus,zero,one] <;> ring

def const : F →+* T where
  toFun x := ⟨x,0,0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by apply eq <;> simp
  map_mul' x y := by apply eq <;> simp

def res : T →+* F where
  toFun := T.a
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem intCast (i : ℤ) : (i:T) = ⟨↑i,0,0⟩ := (map_intCast const i).symm

theorem cancel {x y z : T} (hx : x.a ≠ 0) (h : x*y = x*z) : y = z := by
  have h₀ := congrArg T.a h
  have h₁ := congrArg T.b h
  have h₂ := congrArg T.c h
  simp only [prod] at h₀ h₁ h₂
  have h₀' := mul_left_cancel₀ hx h₀
  rw [h₀',add_left_inj] at h₁
  have h₁' := mul_left_cancel₀ hx h₁
  rw [h₀',h₁',add_left_inj,add_left_inj] at h₂
  exact eq h₀' h₁' (mul_left_cancel₀ hx h₂)

def τ : T := ⟨2,1,0⟩

theorem cubicT : τ^3 + τ^2 - 2*τ - 1 = 0 := by decide

theorem sevenT : (7:T) = 0 := by decide

/-- Simultaneous evaluation of a numerator and denominator. -/
def Red (x : K) (z : T) : Prop :=
  ∃ m a b c : ℤ, ¬ (7:ℤ) ∣ m ∧
    (m:K)*x = (a:K)+b*t+c*t^2 ∧ (m:T)*z = (a:T)+b*τ+c*τ^2

variable {x y : K} {z w : T}

theorem nz {m : ℤ} (hm : ¬ (7:ℤ) ∣ m) : (m:T).a ≠ 0 := by
  rw [intCast]
  exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hm

theorem Red.unique (h : Red x z) (g : Red x w) : z = w := by
  obtain ⟨m,a,b,c,hm,hx,hz⟩ := h
  obtain ⟨n,d,e,f,hn,hy,hw⟩ := g
  have H : ((n*a-m*d:ℤ):K) + ((n*b-m*e:ℤ):K)*t + ((n*c-m*f:ℤ):K)*t^2 = 0 := by
    push_cast
    linear_combination (m:K)*hy - (n:K)*hx
  obtain ⟨ha,hb,hc⟩ := linInd _ _ _ H
  apply cancel (nz hm)
  apply cancel (nz hn)
  rw [hz,mul_left_comm (n:T) (m:T),hw]
  have he : ((n*a-m*d:ℤ):T) + ((n*b-m*e:ℤ):T)*τ + ((n*c-m*f:ℤ):T)*τ^2 = 0 := by
    rw [ha,hb,hc]; simp only [Int.cast_zero,zero_mul,zero_add]
  push_cast at he
  linear_combination he

theorem Red.add (h : Red x z) (g : Red y w) : Red (x+y) (z+w) := by
  obtain ⟨m,a,b,c,hm,hx,hz⟩ := h
  obtain ⟨n,d,e,f,hn,hy,hw⟩ := g
  refine ⟨m*n,n*a+m*d,n*b+m*e,n*c+m*f,fun h => (prime_seven.dvd_or_dvd h).elim hm hn,?_,?_⟩
  · push_cast
    linear_combination (n:K)*hx + (m:K)*hy
  · push_cast
    linear_combination (n:T)*hz + (m:T)*hw

theorem Red.neg (h : Red x z) : Red (-x) (-z) := by
  obtain ⟨m,a,b,c,hm,hx,hz⟩ := h
  refine ⟨m,-a,-b,-c,hm,?_,?_⟩
  · push_cast
    linear_combination -hx
  · push_cast
    linear_combination -hz

theorem Red.sub (h : Red x z) (g : Red y w) : Red (x-y) (z-w) :=
  by simpa only [sub_eq_add_neg] using h.add g.neg

theorem Red.mul (h : Red x z) (g : Red y w) : Red (x*y) (z*w) := by
  obtain ⟨m,a,b,c,hm,hx,hz⟩ := h
  obtain ⟨n,d,e,f,hn,hy,hw⟩ := g
  refine ⟨m*n,a*d+b*f+c*e-c*f,a*e+b*d+2*(b*f+c*e)-c*f,
    a*f+b*e+c*d-(b*f+c*e)+3*c*f,fun h => (prime_seven.dvd_or_dvd h).elim hm hn,?_,?_⟩
  · push_cast
    rw [mul_mul_mul_comm,hx,hy]
    linear_combination ((b:K)*f+c*e+c*f*(t-1))*cubic
  · push_cast
    rw [mul_mul_mul_comm,hz,hw]
    linear_combination ((b:T)*f+c*e+c*f*(τ-1))*cubicT

theorem redInt (i : ℤ) : Red i i :=
  ⟨1,i,0,0,by decide,by simp,by simp only [Int.cast_one,one_mul,Int.cast_zero,zero_mul,add_zero]⟩

theorem redNat (i : ℕ) : Red i i := by simpa only [Int.cast_natCast] using redInt i
theorem redOne : Red 1 1 := by simpa only [Nat.cast_one] using redNat 1
theorem redZero : Red 0 0 := by simpa only [Nat.cast_zero] using redNat 0
theorem redT : Red t τ :=
  ⟨1,0,1,0,by decide,by simp,by simp only [Int.cast_one,Int.cast_zero,one_mul,zero_mul,zero_add,add_zero]⟩

theorem Red.pow (h : Red x z) (i : ℕ) : Red (x^i) (z^i) := by
  induction i with
  | zero => rw [pow_zero,pow_zero]; exact redOne
  | succ i ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Red.divInt {d : ℤ} (hd : ¬ (7:ℤ) ∣ d) (h : Red ((d:K)*x) ((d:T)*z)) :
    Red x z := by
  obtain ⟨m,a,b,c,hm,hx,hz⟩ := h
  refine ⟨m*d,a,b,c,fun h => (prime_seven.dvd_or_dvd h).elim hm hd,?_,?_⟩ <;>
    rw [Int.cast_mul,mul_assoc] <;> assumption

private def norm3 (a b c : ℤ) : ℤ :=
  a^3-a^2*b+5*a^2*c-2*a*b^2-a*b*c+6*a*c^2+b^3-b^2*c-2*b*c^2+c^3

theorem Red.inv (h : Red x z) (hu : z.a ≠ 0) : ∃ w, Red x⁻¹ w ∧ z*w = 1 := by
  obtain ⟨m,a,b,c,hm,hx,hz⟩ := h
  let d := a^2-a*b+5*a*c-2*b^2+b*c+5*c^2
  let e := -a*b+b^2-b*c-c^2
  let f := -a*c+b^2-b*c-2*c^2
  let n := norm3 a b c
  have hn : ¬ (7:ℤ) ∣ n := by
    intro hn
    have hn' := (ZMod.intCast_zmod_eq_zero_iff_dvd n 7).mpr hn
    have mod : ∀ u v r : F,
        u^3-u^2*v+5*u^2*r-2*u*v^2-u*v*r+6*u*r^2+v^3-v^2*r-2*v*r^2+r^3 =
          (u+v*2+r*2^2)^3 := by decide
    unfold n norm3 at hn'
    push_cast at hn'
    rw [mod] at hn'
    have hs := congrArg res hz
    rw [map_mul,map_add,map_add,map_mul,map_mul,map_pow,map_intCast,map_intCast,
      map_intCast,map_intCast,show res τ = 2 by rfl,eq_zero_of_pow_eq_zero hn',show res z = z.a by rfl] at hs
    exact mul_ne_zero (show (m:F) ≠ 0 by simpa only [intCast] using nz hm) hu hs
  have hi : (n:K) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 from fun he => hn (he ▸ dvd_zero _))
  have hK : x*((m:K)*((d:K)+e*t+f*t^2)) = (n:K) := by
    rw [mul_left_comm,← mul_assoc, hx]
    unfold d e f n norm3
    push_cast
    linear_combination (-2*(a:K)*b*c+a*c^2+b^3-b^2*c-2*b*c^2+c^3+
      t*(-a*c^2+b^2*c-b*c^2-2*c^3))*cubic
  have hT : z*((m:T)*((d:T)+e*τ+f*τ^2)) = (n:T) := by
    rw [mul_left_comm,← mul_assoc,hz]
    unfold d e f n norm3
    push_cast
    linear_combination (-2*(a:T)*b*c+a*c^2+b^3-b^2*c-2*b*c^2+c^3+
      τ*(-a*c^2+b^2*c-b*c^2-2*c^3))*cubicT
  have hx0 : x ≠ 0 := left_ne_zero_of_mul (hK ▸ hi : x*((m:K)*((d:K)+e*t+f*t^2)) ≠ 0)
  let w := const ((n:F)⁻¹) * ((m:T)*((d:T)+e*τ+f*τ^2))
  have hnT : (n:T)*const ((n:F)⁻¹) = 1 := by
    rw [← map_intCast const,← map_mul,mul_inv_cancel₀ (mt
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hn), map_one]
  refine ⟨w, Red.divInt hn ?_, ?_⟩
  · dsimp only [w]
    rw [← mul_assoc (n:T),hnT,one_mul,← hK,mul_comm _ x⁻¹,← mul_assoc,
      inv_mul_cancel₀ hx0,one_mul]
    exact (redInt m).mul (((redInt d).add ((redInt e).mul redT)).add
      ((redInt f).mul (redT.pow 2)))
  · unfold w
    rw [mul_left_comm,hT,mul_comm,hnT]

theorem Red.cancelUnit (h : Red x z) (hu : z.a ≠ 0) (g : Red (y*x) w) :
    ∃ v, Red y v ∧ v*z = w := by
  obtain ⟨i,hi,he⟩ := h.inv hu
  have hx : x ≠ 0 := fun hx => hu (by rw [(hx ▸ h : Red 0 z).unique redZero]; rfl)
  exact ⟨w*i, by simpa only [mul_inv_cancel_right₀ hx] using g.mul hi,
    by rw [mul_assoc,mul_comm i,he,mul_one]⟩

def R : Subring K := {
  carrier := {x | ∃ z, Red x z}
  zero_mem' := ⟨_,redZero⟩
  one_mem' := ⟨_,redOne⟩, add_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,g⟩; exact ⟨_,h.add g⟩
  mul_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,g⟩; exact ⟨_,h.mul g⟩
  neg_mem' := by rintro _ ⟨_,h⟩; exact ⟨_,h.neg⟩ }

def reduction : R →+* T where
  toFun x := Classical.choose (show ∃ z, Red x z from x.prop)
  map_zero' := Red.unique (Classical.choose_spec (show ∃ z, Red (0:R) z from (0:R).prop)) redZero
  map_one' := Red.unique (Classical.choose_spec (show ∃ z, Red (1:R) z from (1:R).prop)) redOne
  map_mul' x y := Red.unique (Classical.choose_spec (show ∃ z, Red (x*y:R) z from (x*y).prop))
    ((Classical.choose_spec (show ∃ z, Red x z from x.prop)).mul
      (Classical.choose_spec (show ∃ z, Red y z from y.prop)))
  map_add' x y := Red.unique (Classical.choose_spec (show ∃ z, Red (x+y:R) z from (x+y).prop))
    ((Classical.choose_spec (show ∃ z, Red x z from x.prop)).add
      (Classical.choose_spec (show ∃ z, Red y z from y.prop)))

theorem reduction_spec (x : R) : Red (x:K) (reduction x) :=
  Classical.choose_spec (show ∃ z, Red x z from x.prop)

def π : K := t-2
def ε : T := ⟨0,1,0⟩

theorem redπ : Red π ε := redT.sub (show Red 2 2 by simpa only [Nat.cast_ofNat] using redNat 2)

theorem π_cube : π^3 = 7*(-(t-1)^2) := by unfold π; linear_combination cubic

theorem π_ne : π ≠ 0 := fun h => (by decide : ε ≠ 0) ((h ▸ redπ : Red 0 ε).unique redZero)

theorem Red.divideπ (h : Red x z) (hu : z.a = 0) : x/π ∈ R := by
  obtain ⟨m,a,b,c,hm,hx,hz⟩ := h
  have he := congrArg res hz
  rw [map_mul,map_add,map_add,map_mul,map_mul,map_pow,map_intCast,map_intCast,
    map_intCast,map_intCast,show res τ = 2 by rfl,show res z = z.a by rfl,hu,mul_zero] at he
  obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a+b*2+c*2^2) 7).mp (by
    push_cast; exact he.symm)
  have hq' : (a:K)+b*2+c*2^2 = 7*q := by exact_mod_cast hq
  have h7 : π*(-t^2-3*t-4) = 7 := by unfold π; linear_combination -cubic
  have h1 : x/π*m = (b:K)+c*(t+2)+(-t^2-3*t-4)*q := by
    rw [div_mul_eq_mul_div,div_eq_iff π_ne,mul_comm x,hx]
    unfold π at *
    linear_combination hq' - (q:K)*h7
  have ht : t ∈ R := ⟨_,redT⟩
  have h2 : x/π*m ∈ R := by rw [h1]; apply_rules [R.add_mem, R.mul_mem, R.pow_mem,
    R.sub_mem, R.neg_mem, intCast_mem, natCast_mem]
  obtain ⟨v,hv⟩ := (show ∃ v, Red (x/π*m) v from h2)
  obtain ⟨w,hw,_⟩ := (redInt m).cancelUnit (nz hm) hv
  exact ⟨w,hw⟩

end Fermat75.Jets
end

noncomputable section
namespace Fermat75.Jets

theorem π_mem : π ∈ R := ⟨_,redπ⟩

theorem clearNat (n : ℕ) (hn : n ≠ 0) : ∃ k : ℕ, π^k * (n:K)⁻¹ ∈ R := by
  obtain ⟨d,hd⟩ := pow_multiplicity_dvd 7 n
  have h : ¬ 7 ∣ d := by
    intro h
    apply pow_succ_multiplicity_not_dvd (p := 7) hn
    rw [pow_succ]
    exact (mul_dvd_mul_left _ h).trans (dvd_of_eq hd.symm)
  obtain ⟨w,hw,_⟩ := (redNat d).inv (by
    have hz := nz (m := d) (by exact_mod_cast h)
    simpa only [Int.cast_natCast] using hz)
  have he : (n:K) = 7^multiplicity 7 n * (d:K) := by exact_mod_cast hd
  refine ⟨3*multiplicity 7 n, ?_⟩
  rw [← div_eq_mul_inv,pow_mul,π_cube,mul_pow,he,
    mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (7:K) ≠ 0)),div_eq_mul_inv]
  exact R.mul_mem (R.pow_mem (R.neg_mem (R.pow_mem
    (R.sub_mem (show t ∈ R from ⟨_,redT⟩) R.one_mem) _)) _) ⟨w,hw⟩

theorem clear (x : K) : ∃ k : ℕ, π^k*x ∈ R := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  induction p using Polynomial.induction_on with
  | C a =>
    obtain ⟨k,hk⟩ := clearNat a.den a.den_ne_zero
    refine ⟨k,?_⟩
    rw [AdjoinRoot.mk_C,eq_ratCast,Rat.cast_def,div_eq_mul_inv,mul_left_comm]
    exact R.mul_mem (intCast_mem _ _) hk
  | add p q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hn⟩ := hq
    refine ⟨m+n,?_⟩
    rw [map_add,pow_add,mul_add,mul_assoc,mul_assoc,mul_left_comm (π^m) (π^n)]
    exact R.add_mem (R.mul_mem (R.pow_mem π_mem _) hm) (R.mul_mem (R.pow_mem π_mem _) hn)
  | monomial n a ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k,?_⟩
    rw [pow_succ,← mul_assoc,map_mul,← mul_assoc,AdjoinRoot.mk_X]
    have hr : AdjoinRoot.root f = -π := by unfold π t; ring
    rw [hr]
    exact R.mul_mem hk (R.neg_mem π_mem)

theorem of_pow {x : K} {i : ℕ} (hi : i ≠ 0) (h : x^i ∈ R) : x ∈ R := by
  obtain ⟨k,hk⟩ := clear x
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    obtain ⟨w,hw⟩ := (show ∃ w, Red (x^i) w from h)
    obtain ⟨z,hz⟩ := (show ∃ z, Red (π^(k+1)*x) z from hk)
    have he := hz.pow i
    rw [mul_pow,← pow_mul,show (k+1)*i = ((k+1)*i-1)+1 by have := Nat.mul_pos (by omega : 0 < k+1) (by omega : 0 < i); omega,pow_succ',mul_assoc] at he
    have he' := he.unique (redπ.mul ((redπ.pow ((k+1)*i-1)).mul hw))
    have hu : z.a = 0 := by
      have e := congrArg res he'
      rw [map_pow,map_mul,show res ε = 0 by rfl,zero_mul] at e
      exact eq_zero_of_pow_eq_zero e
    apply ih
    simpa only [pow_succ,mul_right_comm (π^k) π,mul_div_cancel_right₀ _ π_ne] using
      hz.divideπ hu

def k : K := 4*(20*t^2+11*t-45)
def scale : T := ⟨1,0,4⟩

theorem coefficients : Red k (4*scale^5) := by
  have h : 4*scale^5 = 4*(20*τ^2+11*τ-45) := by decide
  rw [h]
  unfold k
  have num (n : ℕ) [n.AtLeastTwo] : Red (OfNat.ofNat n) (OfNat.ofNat n) := redNat n
  exact (num 4).mul ((((num 20).mul (redT.pow 2)).add ((num 11).mul redT)).sub (num 45))

theorem baseRed : Red (-(6*t^2+4*t-13)) ⟨2,0,1⟩ := by
  rw [show (⟨2,0,1⟩:T) = -(6*τ^2+4*τ-13) by decide]
  have num (n : ℕ) [n.AtLeastTwo] : Red (OfNat.ofNat n) (OfNat.ofNat n) := redNat n
  exact ((((num 6).mul (redT.pow 2)).add ((num 4).mul redT)).sub (num 13)).neg


theorem jetRed {y : K} (h : Jet y) : ∃ v, Red y v ∧ v.a = 2 ∧ v.b ≠ 0 := by
  obtain ⟨a,b,u,v,w,hd,hn,hc,hy⟩ := h
  let s := 1-τ-τ^2
  have hs : Red t₃ s := (redOne.sub redT).sub (redT.pow 2)
  have hd' := nz hd
  rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat] at hd'
  have ha : ((a:T)+s*b).a ≠ 0 := by
    rw [sum,prod] at hd'
    rw [sum,prod]
    exact hd'
  have hr : Red (y*((a:K)+t₃*b)) ((u:T)+v*τ+w*τ^2) := by
    rw [hy]
    exact ((redInt u).add ((redInt v).mul redT)).add ((redInt w).mul (redT.pow 2))
  obtain ⟨j,hj,he⟩ := ((redInt a).add (hs.mul (redInt b))).cancelUnit ha hr
  have hc' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hc
  have hn' : ((v+4*w+10*b:ℤ):F) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hn
  push_cast at hc' hn'
  have hs' : s = ⟨2,-5,-1⟩ := by decide
  rw [hs'] at he ha
  rw [show τ^2 = ⟨4,4,1⟩ by decide] at he
  simp only [sum,prod,intCast,τ] at he ha
  have he₀ := congrArg T.a he
  have he₁ := congrArg T.b he
  simp only at he₀ he₁
  have hj₀ : j.a = 2 := by
    apply mul_right_cancel₀ ha
    linear_combination he₀ + hc'
  refine ⟨j,hj,hj₀,?_⟩
  intro h
  rw [hj₀,h] at he₁
  apply hn'
  linear_combination -he₁

theorem trivialized {x y : K} (h : OnD4 x y) {v : T} (hv : Red y v) :
    ∃ u, Red x u ∧ v^2 = 1 - 4*(scale*u)^5 := by
  have hg : Red (x^5*k) (1-v^2) := by
    rw [show x^5*k = 1-y^2 by unfold OnD4 at h; unfold k; linear_combination h]
    exact redOne.sub (hv.pow 2)
  obtain ⟨w,hw,he⟩ := coefficients.cancelUnit (by decide) hg
  obtain ⟨u,hu⟩ := (show ∃ u, Red x u from of_pow (i := 5) (by decide) (x := x) ⟨w,hw⟩)
  rw [hw.unique (hu.pow 5)] at he
  refine ⟨u,hu,?_⟩
  linear_combination he

theorem first {u v : T} (ha : v.a = 2) (hb : v.b ≠ 0) (h : v^2 = 1-4*u^5) :
    u.a = 1 ∧ u.b ≠ 0 := by
  have h₀ := congrArg res h
  rw [map_pow,map_sub,map_one,map_mul,map_pow,map_ofNat,show res v = v.a by rfl,ha] at h₀
  have he : ∀ z : F, 2^2 = 1-4*z^5 → z = 1 := by decide
  refine ⟨he _ h₀,?_⟩
  intro hz
  have h₁ := congrArg T.b h
  simp only [sub_eq_add_neg,show (4:T) = ⟨4,0,0⟩ by decide,show (5:ℕ) = 4+1 by decide,
    pow_succ,pow_zero,sum,prod,minus,one,hz,ha,mul_zero,zero_mul,add_zero,neg_zero,one_mul] at h₁
  exact hb ((show ∀ x : F, 2*x+x*2 = 0 → x = 0 by decide) _ h₁)

end Fermat75.Jets
end

noncomputable section
namespace Fermat75.Jets

/-- An additive prescription on generators extends if every positive sum
in seven times the group has zero prescribed value. -/
theorem extend {G A : Type} [AddCommGroup G] {V : Type} [AddCommGroup V] [Module F V]
    (g : A → G) (v : A → V)
    (h : ∀ l : List A, ∀ Q : G, (l.map g).sum + (7:ℕ) • Q = 0 → (l.map v).sum = 0) :
    ∃ L : G →+ V, ∀ a, L (g a) = v a := by
  let t := Finsupp.linearCombination F (fun a => ModN.mkQ 7 (g a))
  let w := Finsupp.linearCombination F v
  have hs : ∀ z : A →₀ F, ∃ l : List A,
      t z = ModN.mkQ 7 (l.map g).sum ∧ w z = (l.map v).sum := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => exact ⟨[], by simp⟩
    | add f u hf hu =>
      obtain ⟨l,hl,hl'⟩ := hf
      obtain ⟨m,hm,hm'⟩ := hu
      exact ⟨l++m,by simp [hl,hl',hm,hm']⟩
    | single a c =>
      refine ⟨List.replicate c.val a,?_⟩
      simp only [t,w,Finsupp.linearCombination_single,List.map_replicate,List.sum_replicate,
        map_nsmul,← Nat.cast_smul_eq_nsmul F,ZMod.natCast_zmod_val,and_self]
  have ker (z : A →₀ F) (hz : t z = 0) : w z = 0 := by
    obtain ⟨l,hl,hl'⟩ := hs z
    rw [hl] at hz
    obtain ⟨Q,hQ⟩ := (Submodule.Quotient.mk_eq_zero
      (LinearMap.range (LinearMap.lsmul ℤ G (7:ℕ)))).mp hz
    rw [hl']
    apply h l (-Q)
    rw [smul_neg,← hQ]
    rw [LinearMap.lsmul_apply,natCast_zsmul,add_neg_cancel]
  have ht : Function.Surjective t.rangeRestrict := by
    rintro ⟨x,z,rfl⟩
    exact ⟨z,rfl⟩
  obtain ⟨i,hi⟩ := LinearMap.exists_rightInverse_of_surjective t.rangeRestrict
    (LinearMap.range_eq_top.mpr ht)
  obtain ⟨L,hL⟩ := LinearMap.exists_extend (w.comp i)
  have he (z : A →₀ F) : L (t z) = w z := by
    have hL' := DFunLike.congr_fun hL (t.rangeRestrict z)
    change L (t z) = w (i (t.rangeRestrict z)) at hL'
    rw [hL',← sub_eq_zero,← map_sub]
    apply ker
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val (DFunLike.congr_fun hi (t.rangeRestrict z))
  refine ⟨L.toAddMonoidHom.comp (ModN.mkQ 7),fun a => ?_⟩
  change L (ModN.mkQ 7 (g a)) = v a
  simpa only [t,w,Finsupp.linearCombination_single,one_smul] using he (Finsupp.single a 1)

structure Point where
  x : K
  y : K
  u : T
  v : T
  curve : OnD4 x y
  rx : Red x u
  ry : Red y v
  origin : (scale*u).a = 1
  branch : v.a = 2

def base : Point where
  x := 1
  y := -(6*t^2+4*t-13)
  u := 1
  v := ⟨2,0,1⟩
  curve := knownD4
  rx := redOne
  ry := baseRed
  origin := by decide
  branch := rfl

def Point.cls (p : Point) := abel d4 p.x p.y

/-- The first two coordinates of the integral of 2 dx/y at (1,2)
on the constant curve. -/
def Point.val (p : Point) : F × F :=
  let z := scale*p.u
  (z.b,2*z.c-z.b^2)

theorem base_val : base.val = (0,1) := by decide

theorem point {x y : K} (h : OnD4 x y) (hj : Jet y) :
    ∃ p : Point, p.cls = abel d4 x y ∧ p.val.1 ≠ 0 := by
  obtain ⟨v,hv,ha,hb⟩ := jetRed hj
  obtain ⟨u,hu,he⟩ := trivialized h hv
  obtain ⟨h₀,h₁⟩ := first ha hb he
  exact ⟨⟨x,y,u,v,h,hu,hv,h₀,ha⟩,rfl,h₁⟩

end Fermat75.Jets
end

noncomputable section
namespace Fermat75.Jets
open Polynomial Descent

theorem target : Target d4 := Or.inr (Or.inr rfl)

abbrev A := Coord d4

theorem regular : IsDedekindDomain A :=
  Descent.dedekind target

def Point.I (p : Point) := Ideal.span ({⟨X-C p.x,0⟩,⟨-C p.y,1⟩} : Set A)

theorem Point.ne (p : Point) : p.I ≠ ⊥ := by
  have he : Descent.base d4 (-C p.y) + Y d4 = ⟨-C p.y,1⟩ := by
    apply QuadraticAlgebra.ext <;> simp [Descent.base,Y]
  have h := mum_ne d4 (X-C p.x) (-C p.y)
  rw [mum,he] at h
  exact h

def points (l : List Point) := (l.map Point.I).prod
def poly (l : List Point) := (l.map (fun p => X-C p.x)).prod

theorem points_ne (l : List Point) : points l ≠ ⊥ := by
  have := regular
  induction l with
  | nil => exact (by simp [points])
  | cons p l ih =>
    change p.I * points l ≠ ⊥
    exact mt Ideal.mul_eq_bot.mp (not_or.mpr ⟨p.ne,ih⟩)

theorem poly_monic (l : List Point) : (poly l).Monic := by
  induction l with
  | nil => exact monic_one
  | cons p l ih => exact (monic_X_sub_C p.x).mul ih

theorem points_cls (l : List Point) : Descent.cls (points l) = (l.map Point.cls).sum := by
  induction l with
  | nil =>
    rw [points,List.map_nil,List.prod_nil,show (1:Ideal A) = Ideal.span {1} by simp,
      cls_principal]; rfl
  | cons p l ih =>
    change Descent.cls (p.I*points l) = p.cls + _
    rw [cls_mul (show p.I ≠ ⊥ from p.ne) (points_ne l),ih]
    rfl

theorem points_norm (l : List Point) :
    points l * bar (points l) = Ideal.span {Descent.base d4 (poly l)} := by
  induction l with
  | nil =>
    have h := norm_mum target 1 0 (one_dvd _)
    rw [show mum d4 1 0 = 1 by simp [mum,Ideal.span_insert]] at h
    exact h
  | cons p l ih =>
    change (p.I*points l) * bar (p.I*points l) =
      Ideal.span {Descent.base d4 ((X-C p.x)*poly l)}
    apply norm_mul _ ih
    have he : p.I = mum d4 (X-C p.x) (-C p.y) := by
      have he : Descent.base d4 (-C p.y) + Y d4 = ⟨-C p.y,1⟩ := by
        apply QuadraticAlgebra.ext <;> simp [Descent.base,Y]
      rw [mum,he]; rfl
    rw [he]
    apply norm_mum target
    rw [dvd_iff_isRoot,IsRoot]
    simp [← (eval_d4 ..).mp p.curve]

theorem cls_pow {I : Ideal A} (h : I ≠ ⊥) (n : ℕ) :
    Descent.cls (I^n) = n • Descent.cls I := by
  have := regular
  induction n with
  | zero =>
    rw [pow_zero,show (1:Ideal A) = Ideal.span {1} by simp,cls_principal,zero_smul]
  | succ n ih =>
    rw [pow_succ,cls_mul (pow_ne_zero _ h) h,ih,add_smul,one_smul]

theorem norm_pow {I : Ideal A} {u : K[X]} (h : I * bar I = Ideal.span {Descent.base d4 u})
    (n : ℕ) : I^n * bar (I^n) = Ideal.span {Descent.base d4 (u^n)} := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact points_norm []
  | succ n ih => rw [pow_succ,pow_succ]; exact norm_mul ih h

structure Relation (l : List Point) where
  u : K[X]
  v : K[X]
  g : A
  monic : u.Monic
  degree : u.natDegree ≤ 2
  dvd : u ∣ d4 - v^2
  equation : points l * mum d4 u v ^ 7 = Ideal.span {g}

theorem relation (l : List Point) (Q : Jac d4)
    (h : (l.map Point.cls).sum + (7:ℕ) • Q = 0) :
    ∃ r : Relation l, Descent.cls (mum d4 r.u r.v) = Q := by
  have := regular
  obtain ⟨u,_,⟨hm,hd,_,_⟩,v,hv,hQ⟩ := reduced target Q
  have hz : Descent.cls (points l * mum d4 u v ^ 7) = 0 := by
    rw [cls_mul (points_ne _) (pow_ne_zero _ (mum_ne d4 u v)),points_cls,
      cls_pow (mum_ne d4 u v),hQ,h]
  obtain ⟨g,hg⟩ := principal_of_zero target _ (mul_ne_zero (points_ne _) (pow_ne_zero _ (mum_ne d4 u v))) hz
  exact ⟨⟨u,v,g,hm,hd,hv,hg⟩,hQ⟩

variable {l : List Point}

theorem Relation.norm (r : Relation l) :
    Associated (poly l * r.u^7) r.g.norm := by
  have h := norm_mul (points_norm l) (norm_pow (norm_mum target _ _ r.dvd) 7)
  rw [r.equation,bar_span,Ideal.span_singleton_mul_span_singleton,
    ← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at h
  exact assoc_base _ _ (p := d4) h.symm

theorem Relation.divides (r : Relation l) (z : A) (hz : z ∈ mum d4 r.u r.v)
    (w : A) (hw : w ∈ points l) : r.g ∣ w * z^7 := by
  rw [← Ideal.mem_span_singleton,← r.equation]
  exact Ideal.mul_mem_mul hw (Ideal.pow_mem_pow hz _)

theorem Relation.positive (r : Relation l)
    (hq : Descent.cls (mum d4 r.u r.v) ≠ 0) : 0 < r.u.natDegree := by
  by_contra! h
  have hu := r.monic.natDegree_eq_zero.mp (by omega)
  apply hq
  have he : mum d4 r.u r.v = Ideal.span {1} := by simp [hu,mum,Ideal.span_insert]
  rw [he,cls_principal]

end Fermat75.Jets
end

noncomputable section
namespace Fermat75.Jets

/- A cubic over a linear polynomial cannot agree with the square
root of the shifted quintic through order six. -/
section
variable {L : Type} [Field L] [CharZero L]
set_option maxHeartbeats 2500000 in
private theorem bezout (t b : L)
    (h0 : 125*b*t^2/16 - 25*b*t/2 + 5*b - 3125*t^3/128 + 375*t^2/8 - 25*t + 5/2 = 0)
    (h1 : -3125*b*t^3/128 + 375*b*t^2/8 - 25*b*t + 5*b/2 + 21875*t^4/256 - 3125*t^3/16 + 1125*t^2/8 - 125*t/4 + 1/2 = 0)
    (h2 : 21875*b*t^4/256 - 3125*b*t^3/16 + 1125*b*t^2/8 - 125*b*t/4 + b/2 - 328125*t^5/1024 + 109375*t^4/128 - 3125*t^3/4 + 4375*t^2/16 - 105*t/4 = 0)
    : False := by
  have e0 : 1171875*t^6/16384 - 78125*t^5/256 + 140625*t^4/256 - 65625*t^3/128 + 7625*t^2/32 - 75*t/2 - 15/4 = 0 := by
    linear_combination (125*t^2/16 - 25*t/2 + 5)*h1 - (-3125*t^3/128 + 375*t^2/8 - 25*t + 5/2)*h0
  have e1 : 68359375*t^8/131072 - 41015625*t^7/16384 + 5078125*t^6/1024 - 1328125*t^5/256 + 1565625*t^4/512 - 33125*t^3/32 + 7125*t^2/32 - 275*t/8 - 1/4 = 0 := by
    linear_combination (-3125*t^3/128 + 375*t^2/8 - 25*t + 5/2)*h2 - (21875*t^4/256 - 3125*t^3/16 + 1125*t^2/8 - 125*t/4 + 1/2)*h1
  apply one_ne_zero (α := L)
  linear_combination (25824180859375*t^7/13526528 - 49078879921875*t^6/6763264 + 64527059859375*t^5/5917856 - 5990363328125*t^4/739732 + 2295708810375*t^3/739732 - 36397526475*t^2/52838 + 23462552980*t/184933 + 169350432/184933)*e0 + (-3098901703125*t^5/11835712 + 5063091803125*t^4/5917856 - 213802801875*t^3/184933 + 133483120250*t^2/184933 - 27953880350*t/184933 - 2540996212/184933)*e1
set_option maxHeartbeats 2500000 in
private theorem obstruction (x b q : L) (hq : q ≠ 0)
    (h0 : -5*q*x*(5*q*x^5 - 4)*(-40*b*q*x^6 + 32*b*x + 125*q^2*x^10 - 140*q*x^5 + 16)/128 = 0)
    (h1 : q*(-6250*b*q^3*x^16 + 12000*b*q^2*x^11 - 6400*b*q*x^6 + 640*b*x + 21875*q^4*x^20 - 50000*q^3*x^15 + 36000*q^2*x^10 - 8000*q*x^5 + 128)/256 = 0)
    (h2 : -q*(-87500*b*q^4*x^20 + 200000*b*q^3*x^15 - 144000*b*q^2*x^10 + 32000*b*q*x^5 - 512*b + 328125*q^5*x^24 - 875000*q^4*x^19 + 800000*q^3*x^14 - 280000*q^2*x^9 + 26880*q*x^4)/1024 = 0)
    : False := by
  apply bezout (q*x^5) (b*x)
  · by_cases hx : x = 0
    · subst x; norm_num at h1; contradiction
    apply mul_left_cancel₀ (mul_ne_zero hq hx)
    linear_combination h0
  · apply mul_left_cancel₀ hq
    linear_combination h1
  · apply mul_left_cancel₀ hq
    linear_combination x*h2

set_option maxHeartbeats 1200000 in
private theorem eq1 (x a c d b q h : L)
    (H : ∀ t : L, -h*t^7 - (b*t + 1)^2*(q*(-x^5 + (t + x)^5) + 1) + (a*t + c*t^2 + d*t^3 + 1)^2 = 0) :
    2*a - 2*b - 5*q*x^4 = 0 := by
  linear_combination (4/5)*H (1) + (-4/5)*H (-1) + (-1/5)*H (2) + (1/5)*H (-2) + (4/105)*H (3) + (-4/105)*H (-3) + (-1/280)*H (4) + (1/280)*H (-4)

set_option maxHeartbeats 1200000 in
private theorem eq2 (x a c d b q h : L)
    (H : ∀ t : L, -h*t^7 - (b*t + 1)^2*(q*(-x^5 + (t + x)^5) + 1) + (a*t + c*t^2 + d*t^3 + 1)^2 = 0) :
    a^2 - b^2 - 10*b*q*x^4 + 2*c - 10*q*x^3 = 0 := by
  linear_combination (-61/180)*H (1) + (-61/180)*H (-1) + (169/360)*H (2) + (169/360)*H (-2) + (-3/20)*H (3) + (-3/20)*H (-3) + (7/360)*H (4) + (7/360)*H (-4)

set_option maxHeartbeats 1200000 in
private theorem eq3 (x a c d b q h : L)
    (H : ∀ t : L, -h*t^7 - (b*t + 1)^2*(q*(-x^5 + (t + x)^5) + 1) + (a*t + c*t^2 + d*t^3 + 1)^2 = 0) :
    2*a*c - 5*b^2*q*x^4 - 20*b*q*x^3 + 2*d - 10*q*x^2 = 0 := by
  linear_combination (-61/180)*H (1) + (61/180)*H (-1) + (169/720)*H (2) + (-169/720)*H (-2) + (-1/20)*H (3) + (1/20)*H (-3) + (7/1440)*H (4) + (-7/1440)*H (-4)

set_option maxHeartbeats 1200000 in
private theorem eq4 (x a c d b q h : L)
    (H : ∀ t : L, -h*t^7 - (b*t + 1)^2*(q*(-x^5 + (t + x)^5) + 1) + (a*t + c*t^2 + d*t^3 + 1)^2 = 0) :
    2*a*d - 10*b^2*q*x^3 - 20*b*q*x^2 + c^2 - 5*q*x = 0 := by
  linear_combination (29/720)*H (1) + (29/720)*H (-1) + (-13/180)*H (2) + (-13/180)*H (-2) + (3/80)*H (3) + (3/80)*H (-3) + (-1/180)*H (4) + (-1/180)*H (-4)

set_option maxHeartbeats 1200000 in
private theorem eq5 (x a c d b q h : L)
    (H : ∀ t : L, -h*t^7 - (b*t + 1)^2*(q*(-x^5 + (t + x)^5) + 1) + (a*t + c*t^2 + d*t^3 + 1)^2 = 0) :
    -10*b^2*q*x^2 - 10*b*q*x + 2*c*d - q = 0 := by
  linear_combination (29/720)*H (1) + (-29/720)*H (-1) + (-13/360)*H (2) + (13/360)*H (-2) + (1/80)*H (3) + (-1/80)*H (-3) + (-1/720)*H (4) + (1/720)*H (-4)

set_option maxHeartbeats 1200000 in
private theorem eq6 (x a c d b q h : L)
    (H : ∀ t : L, -h*t^7 - (b*t + 1)^2*(q*(-x^5 + (t + x)^5) + 1) + (a*t + c*t^2 + d*t^3 + 1)^2 = 0) :
    -5*b^2*q*x - 2*b*q + d^2 = 0 := by
  linear_combination (-1/720)*H (1) + (-1/720)*H (-1) + (1/360)*H (2) + (1/360)*H (-2) + (-1/560)*H (3) + (-1/560)*H (-3) + (1/2520)*H (4) + (1/2520)*H (-4)

set_option maxHeartbeats 3000000 in
theorem taylor_obstruction (x a c d b q h : L) (hq : q ≠ 0)
    (H : ∀ t : L, -h*t^7 - (b*t + 1)^2*(q*(-x^5 + (t + x)^5) + 1) + (a*t + c*t^2 + d*t^3 + 1)^2 = 0) : False := by
  have h1 := eq1 _ _ _ _ _ _ _ H
  have h2 := eq2 _ _ _ _ _ _ _ H
  have h3 := eq3 _ _ _ _ _ _ _ H
  have h4 := eq4 _ _ _ _ _ _ _ H
  have h5 := eq5 _ _ _ _ _ _ _ H
  have h6 := eq6 _ _ _ _ _ _ _ H
  have e0 : a = (2*b + 5*q*x^4)/2 := by linear_combination h1/2
  subst a
  have e1 : c = -5*q*x^3*(-4*b*x + 5*q*x^5 - 8)/8 := by linear_combination h2/2
  subst c
  have e2 : d = 5*q*x^2*(-10*b*q*x^6 + 16*b*x + 25*q^2*x^10 - 40*q*x^5 + 16)/16 := by linear_combination h3/2
  subst d
  apply obstruction x b q hq
  · linear_combination (-1/2)*h4
  · linear_combination (b/2 + 5*q*x^4/4)*h4 + (-1/2)*h5
  · linear_combination (-b^2/2 - 5*b*q*x^4/4 - 75*q^2*x^8/16 + 5*q*x^3/2)*h4 + (b/2 + 5*q*x^4/4)*h5 + (-1/2)*h6
end
end Fermat75.Jets
end

noncomputable section
namespace Fermat75.Jets
open Polynomial Descent

theorem k_ne : k ≠ 0 := by
  intro he
  have h := coefficients
  rw [he] at h
  exact (by decide : (4:T)*scale^5 ≠ 0) (h.unique redZero)

theorem Relation.seven_norm (r : Relation []) :
    ∃ c : K, c ≠ 0 ∧ r.g.re^2-d4*r.g.im^2 = C c*r.u^7 := by
  obtain ⟨w,hw⟩ := r.norm
  obtain ⟨c,hc,he⟩ := Polynomial.isUnit_iff.mp w.isUnit
  rw [← he,norm_formula,show poly [] = 1 by rfl,one_mul,mul_comm] at hw
  exact ⟨c,hc.ne_zero,hw.symm⟩

theorem Relation.poles (r : Relation []) :
    2*r.g.re.natDegree ≤ 7*r.u.natDegree ∧
    (r.g.im = 0 ∨ 5 + 2*r.g.im.natDegree ≤ 7*r.u.natDegree) := by
  obtain ⟨c,hc,he⟩ := r.seven_norm
  have h := congrArg natDegree he
  rw [natDegree_C_mul hc,natDegree_pow] at h
  by_cases hz : r.g.im = 0
  · simp only [hz,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,natDegree_pow] at h
    exact ⟨h.le,Or.inl hz⟩
  have he' : (d4*r.g.im^2).natDegree = 5 + 2*r.g.im.natDegree := by
    rw [natDegree_mul (Descent.irreducible target).ne_zero (pow_ne_zero _ hz),
      quintic target,natDegree_pow]
  have := natDegree_pow r.g.re 2
  rcases lt_or_ge (r.g.re^2).natDegree (d4*r.g.im^2).natDegree with hlt|hge
  · rw [natDegree_sub_eq_right_of_natDegree_lt hlt] at h
    exact ⟨by omega,Or.inr (by omega)⟩
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)] at h
    exact ⟨by omega,Or.inr (by omega)⟩

set_option maxHeartbeats 800000 in
theorem Relation.coprime (r : Relation []) : IsCoprime r.u r.g.im := by
  have hu : IsCoprime r.u d4 := by
    apply IsCoprime.symm
    apply (Descent.irreducible target).coprime_iff_not_dvd.mpr
    intro h
    have h1 := natDegree_le_of_dvd h r.monic.ne_zero
    rw [quintic target] at h1
    exact (by omega : ¬ 5 ≤ 2) (h1.trans r.degree)
  apply isCoprime_of_irreducible_dvd (fun h => r.monic.ne_zero h.1)
  intro q hq hqu hqi
  have hp := hq.prime
  have hqd : ¬ q ∣ d4 := fun h => hq.not_isUnit (hu.isUnit_of_dvd' hqu h)
  obtain ⟨c,_,hc⟩ := r.seven_norm
  have hqr : q ∣ r.g.re := by
    apply hp.dvd_of_dvd_pow (n := 2)
    rw [sub_eq_iff_eq_add.mp hc]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow hqu (by decide)) _)
      (dvd_mul_of_dvd_right (dvd_pow hqi (by decide)) _)
  have hd : q ∣ d4 - r.v^2 := hqu.trans r.dvd
  obtain ⟨w,hw⟩ := r.divides (Descent.base d4 r.v + Y d4)
    (Ideal.subset_span (by simp)) 1 (by simp [points])
  rw [one_mul] at hw
  have hi : q ∣ ((Descent.base d4 r.v + Y d4)^7).im := by
    rw [hw,QuadraticAlgebra.im_mul,zero_mul,zero_mul,add_zero]
    exact dvd_add (dvd_mul_of_dvd_left hqr _) (dvd_mul_of_dvd_left hqi _)
  have he : ((Descent.base d4 r.v + Y d4)^7).im =
      64*d4^3 - (d4-r.v^2)*(63*d4^2+42*d4*r.v^2+7*r.v^4) := by
    simp only [pow_succ,pow_zero,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_add,QuadraticAlgebra.re_add,Descent.base,Y,
      QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.re_omega,QuadraticAlgebra.im_omega,
      zero_mul,add_zero,
      zero_add,one_mul,mul_one]
    ring
  rw [he] at hi
  have h64 : IsUnit (64:K[X]) :=
    by simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.mpr (by norm_num : (64:K) ≠ 0)).map C
  exact hqd (hp.dvd_of_dvd_pow (h64.dvd_mul_left.mp
    ((dvd_sub_left (dvd_mul_of_dvd_left hd _)).mp hi)))


theorem u_coprime (r : Relation []) : IsCoprime r.u d4 := by
  apply IsCoprime.symm
  apply (Descent.irreducible target).coprime_iff_not_dvd.mpr
  intro h
  have h1 := natDegree_le_of_dvd h r.monic.ne_zero
  rw [quintic target] at h1
  exact (by decide : ¬ 5 ≤ 2) (h1.trans r.degree)

theorem normalized {a b : K[X]} {x c : K} (ha : a.natDegree ≤ 3)
    (hb : b.natDegree ≤ 1) (hx : d4.eval x ≠ 0) (hy : b.eval x ≠ 0)
    (he : a^2-d4*b^2 = C c*(X-C x)^7) : False := by
  have h (z : K) := congrArg (Polynomial.eval z) he
  simp only [eval_sub,eval_mul,eval_X,eval_C,eval_pow] at h
  have h₀ := h x
  rw [sub_self,zero_pow (by decide : 7 ≠ 0),mul_zero,sub_eq_zero] at h₀
  have ha₀ : a.eval x ≠ 0 := fun he =>
    mul_ne_zero hx (pow_ne_zero 2 hy) (by rw [← h₀,he]; simp)
  let a' := taylor x a
  let b' := taylor x b
  have ha' (z : K) : a.eval (z+x) =
      a'.coeff 1*z+a'.coeff 2*z^2+a'.coeff 3*z^3+a.eval x := by
    rw [← taylor_eval]
    conv => lhs; rw [(taylor x a).as_sum_range_C_mul_X_pow' (n := 4)
      (by rw [natDegree_taylor]; omega)]
    simp [Finset.sum_range_succ,taylor_coeff_zero,a']
    ring
  have hb' (z : K) : b.eval (z+x) = b'.coeff 1*z+b.eval x := by
    rw [← taylor_eval]
    conv => lhs; rw [(taylor x b).as_sum_range_C_mul_X_pow' (n := 2)
      (by rw [natDegree_taylor]; omega)]
    simp [Finset.sum_range_succ,taylor_coeff_zero,b']
    ring
  apply taylor_obstruction x (a'.coeff 1/a.eval x) (a'.coeff 2/a.eval x)
    (a'.coeff 3/a.eval x) (b'.coeff 1/b.eval x) (-k/d4.eval x)
    (c/(a.eval x)^2) (div_ne_zero (neg_ne_zero.mpr k_ne) hx)
  intro z
  have hz := h (z+x)
  rw [ha',hb',add_sub_cancel_right] at hz
  have hk : -k * (-x^5 + (z+x)^5) + d4.eval x = d4.eval (z+x) := by
    simp [d4,k]
    ring
  field_simp
  linear_combination (b.eval x)^2*d4.eval x*hz -
    (b'.coeff 1*z+b.eval x)^2*d4.eval (z+x)*h₀ -
    (b'.coeff 1*z+b.eval x)^2*(a.eval x)^2*hk

theorem Relation.not_linear (r : Relation []) (hd : r.u.natDegree = 1) : False := by
  let x := -r.u.coeff 0
  have hu : r.u = X - C x := by rw [r.monic.eq_X_add_C hd]; simp [x]
  have nz (p : K[X]) (h : IsCoprime r.u p) : p.eval x ≠ 0 := by
    intro hp
    obtain ⟨a,b,he⟩ := h
    have h' := congrArg (Polynomial.eval x) he
    simp [hu,hp] at h'
  obtain ⟨c,_,he⟩ := r.seven_norm
  rw [hu] at he
  obtain ⟨ha,hb⟩ := r.poles
  apply normalized (by omega) _ (nz d4 (u_coprime r)) (nz r.g.im r.coprime) he
  rcases hb with hb|hb
  · simp [hb]
  · omega

end Fermat75.Jets
end

noncomputable section
namespace Fermat75.Jets.Cartier
open Polynomial

section
variable {S : Type} [CommRing S]
variable (D : S →+ S) (prod : ∀ x y : S, D (x*y) = D x*y+x*D y) (seven : (7:S) = 0)

include prod in
theorem Done : D 1 = 0 := by
  have e := prod 1 1
  rw [one_mul,mul_one,one_mul] at e
  exact (add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [← e,add_zero]))

include prod in
theorem Dnum (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n) = 0 := by
  have h := map_nsmul D n (1:S)
  rw [Done D prod,smul_zero,nsmul_eq_mul,mul_one] at h
  exact h

include prod seven

set_option maxHeartbeats 3000000 in
theorem seventh (x y : S) :
    D^[7] (x*y) = D^[7] x * y + x * D^[7] y := by
  let x1 := D x
  let x2 := D x1
  let x3 := D x2
  let x4 := D x3
  let x5 := D x4
  let x6 := D x5
  let x7 := D x6
  let y1 := D y
  let y2 := D y1
  let y3 := D y2
  let y4 := D y3
  let y5 := D y4
  let y6 := D y5
  let y7 := D y6
  have ex1 : D x = x1 := rfl
  have ex2 : D x1 = x2 := rfl
  have ex3 : D x2 = x3 := rfl
  have ex4 : D x3 = x4 := rfl
  have ex5 : D x4 = x5 := rfl
  have ex6 : D x5 = x6 := rfl
  have ex7 : D x6 = x7 := rfl
  have ey1 : D y = y1 := rfl
  have ey2 : D y1 = y2 := rfl
  have ey3 : D y2 = y3 := rfl
  have ey4 : D y3 = y4 := rfl
  have ey5 : D y4 = y5 := rfl
  have ey6 : D y5 = y6 := rfl
  have ey7 : D y6 = y7 := rfl
  have p1 : D^[1] (x*y) = x*y1 + x1*y := by
    change D (x*y) = _
    simp only [prod,ex1,ey1]
    ring
  have p2 : D^[2] (x*y) = x*y2 + 2*x1*y1 + x2*y := by
    change D (D^[1] (x*y)) = _
    rw [p1]
    simp only [map_add,prod,ex1,ex2,ey1,ey2]
    ring
  have p3 : D^[3] (x*y) = x*y3 + 3*x1*y2 + 3*x2*y1 + x3*y := by
    change D (D^[2] (x*y)) = _
    rw [p2]
    simp only [map_add,prod,ex1,ex2,ex3,ey1,ey2,ey3,Dnum D prod]
    ring
  have p4 : D^[4] (x*y) = x*y4 + 4*x1*y3 + 6*x2*y2 + 4*x3*y1 + x4*y := by
    change D (D^[3] (x*y)) = _
    rw [p3]
    simp only [map_add,prod,ex1,ex2,ex3,ex4,ey1,ey2,ey3,ey4,Dnum D prod]
    ring
  have p5 : D^[5] (x*y) = x*y5 + 5*x1*y4 + 10*x2*y3 + 10*x3*y2 + 5*x4*y1 + x5*y := by
    change D (D^[4] (x*y)) = _
    rw [p4]
    simp only [map_add,prod,ex1,ex2,ex3,ex4,ex5,ey1,ey2,ey3,ey4,ey5,Dnum D prod]
    ring
  have p6 : D^[6] (x*y) = x*y6 + 6*x1*y5 + 15*x2*y4 + 20*x3*y3 + 15*x4*y2 + 6*x5*y1 + x6*y := by
    change D (D^[5] (x*y)) = _
    rw [p5]
    simp only [map_add,prod,ex1,ex2,ex3,ex4,ex5,ex6,ey1,ey2,ey3,ey4,ey5,ey6,Dnum D prod]
    ring
  have p7 : D^[7] (x*y) = x*y7 + 7*x1*y6 + 21*x2*y5 + 35*x3*y4 + 35*x4*y3 + 21*x5*y2 + 7*x6*y1 + x7*y := by
    change D (D^[6] (x*y)) = _
    rw [p6]
    simp only [map_add,prod,ex1,ex2,ex3,ex4,ex5,ex6,ex7,ey1,ey2,ey3,ey4,ey5,ey6,ey7,Dnum D prod]
    ring
  change D^[7] (x*y) = x7*y+x*y7
  rw [p7]
  linear_combination (x1*y6 + 3*x2*y5 + 5*x3*y4 + 5*x4*y3 + 3*x5*y2 + x6*y1)*seven
set_option maxHeartbeats 5000000 in
theorem seventh_eigen (a0 y : S) (h : D y = a0*y) :
    D^[7] y = (D^[6] a0 + a0^7)*y := by
  let a1 := D a0
  let a2 := D a1
  let a3 := D a2
  let a4 := D a3
  let a5 := D a4
  let a6 := D a5
  have e1 : D a0 = a1 := rfl
  have e2 : D a1 = a2 := rfl
  have e3 : D a2 = a3 := rfl
  have e4 : D a3 = a4 := rfl
  have e5 : D a4 = a5 := rfl
  have e6 : D a5 = a6 := rfl
  have p1 : D^[1] y = a0*y := h
  have p2 : D^[2] y = (a0^2 + a1)*y := by
    change D (D^[1] y) = _
    rw [p1]
    simp only [pow_succ,pow_zero,prod,h,e1]
    ring
  have p3 : D^[3] y = (a0^3 + 3*a0*a1 + a2)*y := by
    change D (D^[2] y) = _
    rw [p2]
    simp only [pow_succ,pow_zero,map_add,prod,h,e1,e2,Done D prod]
    ring
  have p4 : D^[4] y = (a0^4 + 6*a0^2*a1 + 4*a0*a2 + 3*a1^2 + a3)*y := by
    change D (D^[3] y) = _
    rw [p3]
    simp only [pow_succ,pow_zero,map_add,prod,h,e1,e2,e3,Dnum D prod,Done D prod]
    ring
  have p5 : D^[5] y = (a0^5 + 10*a0^3*a1 + 10*a0^2*a2 + 15*a0*a1^2 + 5*a0*a3 + 10*a1*a2 + a4)*y := by
    change D (D^[4] y) = _
    rw [p4]
    simp only [pow_succ,pow_zero,map_add,prod,h,e1,e2,e3,e4,Dnum D prod,Done D prod]
    ring
  have p6 : D^[6] y = (a0^6 + 15*a0^4*a1 + 20*a0^3*a2 + 45*a0^2*a1^2 + 15*a0^2*a3 + 60*a0*a1*a2 + 6*a0*a4 + 15*a1^3 + 15*a1*a3 + 10*a2^2 + a5)*y := by
    change D (D^[5] y) = _
    rw [p5]
    simp only [pow_succ,pow_zero,map_add,prod,h,e1,e2,e3,e4,e5,Dnum D prod,Done D prod]
    ring
  have p7 : D^[7] y = (a0^7 + 21*a0^5*a1 + 35*a0^4*a2 + 105*a0^3*a1^2 + 35*a0^3*a3 + 210*a0^2*a1*a2 + 21*a0^2*a4 + 105*a0*a1^3 + 105*a0*a1*a3 + 70*a0*a2^2 + 7*a0*a5 + 105*a1^2*a2 + 21*a1*a4 + 35*a2*a3 + a6)*y := by
    change D (D^[6] y) = _
    rw [p6]
    simp only [pow_succ,pow_zero,map_add,prod,h,e1,e2,e3,e4,e5,e6,Dnum D prod,Done D prod]
    ring
  change D^[7] y = (a6+a0^7)*y
  rw [p7]
  linear_combination (3*a0^5*a1 + 5*a0^4*a2 + 15*a0^3*a1^2 + 5*a0^3*a3 + 30*a0^2*a1*a2 + 3*a0^2*a4 + 15*a0*a1^3 + 15*a0*a1*a3 + 10*a0*a2^2 + a0*a5 + 15*a1^2*a2 + 3*a1*a4 + 5*a2*a3)*y*seven
end

def p : F[X] := 1 - 4 * X^5
abbrev S := QuadraticAlgebra F[X] p 0
abbrev inc := algebraMap F[X] S
abbrev Y : S := QuadraticAlgebra.omega

theorem sev : (7:F[X]) = 0 := by
  simpa only [map_ofNat,map_zero] using congrArg (C : F →+* F[X]) (by decide : (7:F) = 0)

theorem sevS : (7:S) = 0 := by simpa only [map_ofNat,map_zero] using congrArg inc sev

def D : S →+ S where
  toFun z := ⟨p * derivative z.im - 3*X^4*z.im,derivative z.re⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp; ring

theorem leib (x y : S) : D (x*y) = D x*y+x*D y := by
  apply QuadraticAlgebra.ext
  · simp [D,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]; ring
  · have hd : derivative p = -6*X^4 := by
      simp only [p,map_sub,derivative_one,derivative_mul,derivative_ofNat,derivative_X_pow,Nat.cast_ofNat,map_ofNat,zero_mul,zero_add]
      change 0 - 4 * (5 * X^4) = _
      linear_combination -2*X^4*sev
    simp [D,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,hd]
    ring

theorem d1 : D (inc X) = Y := by apply QuadraticAlgebra.ext <;> simp [inc,D,Y]
theorem formula (u v : F[X]) : D ⟨u,v⟩ = ⟨p*derivative v-3*X^4*v,derivative u⟩ := rfl
theorem embed (u : F[X]) : inc u = ⟨u,0⟩ := rfl
theorem d2 : D Y = inc (-3*X^4) := by
  change D ⟨0,1⟩ = _
  rw [formula,embed]
  simp

theorem d6 : D^[6] (inc X) = inc (-2) := by
  have e3 : D (inc (-3*X^4)) = ⟨0,2*X^3⟩ := by
    rw [embed,formula]
    simp [map_ofNat]
    linear_combination -2*X^3*sev
  have e4 : D ⟨0,2*X^3⟩ = inc (-2*X^7-X^2) := by
    rw [embed,formula]
    apply QuadraticAlgebra.ext <;> simp [p,map_ofNat]
    linear_combination (-4*X^7+X^2)*sev
  have e5 : D (inc (-2*X^7-X^2)) = ⟨0,-2*X⟩ := by
    rw [embed,formula]
    simp [map_ofNat]
    linear_combination -2*X^6*sev
  have e6 : D ⟨0,-2*X⟩ = inc (-2) := by
    rw [embed,formula]
    apply QuadraticAlgebra.ext <;> simp [p]
    linear_combination 2*X^5*sev
  change D (D (D (D (D (D (inc X)))))) = _
  rw [d1,d2,e3,e4,e5,e6]

theorem constD (r : F) : D (inc (C r)) = 0 := by
  apply QuadraticAlgebra.ext <;> simp [inc,D]

theorem d7 (z : S) : D^[7] z = 0 := by
  have dx : D^[7] (inc X) = 0 := by
    change D (D^[6] (inc X)) = _
    rw [d6,← show C (-2:F) = (-2:F[X]) by simp [map_ofNat],constD]
  have dy : D^[7] Y = 0 := by
    rw [← d1,← Function.iterate_succ_apply,Function.iterate_succ_apply',dx,map_zero]
  have ds (u v : S) : D^[7] (u+v) = D^[7] u+D^[7] v :=
    map_add (D.comp (D.comp (D.comp (D.comp (D.comp (D.comp D)))))) u v
  have dp (u : F[X]) : D^[7] (inc u) = 0 := by
    induction u using Polynomial.induction_on with
    | C a =>
      change D^[6] (D (inc (C a))) = _
      rw [constD]
      exact Function.iterate_fixed (map_zero D) _
    | add u v hu hv => rw [map_add,ds,hu,hv,zero_add]
    | monomial n a ih =>
      rw [pow_succ,← mul_assoc,map_mul,seventh D leib sevS,ih,dx,zero_mul,mul_zero,zero_add]
  have hz : z = inc z.re+inc z.im*Y := by
    apply QuadraticAlgebra.ext <;> simp [inc,Y]
  rw [hz,ds,dp,seventh D leib sevS,dp,dy,zero_mul,mul_zero,zero_add,zero_add]

end Fermat75.Jets.Cartier
end

noncomputable section
namespace Fermat75.Jets.Cartier
open Polynomial

theorem degree_p : p.natDegree = 5 := by
  have h4 : (4:F[X]) ≠ 0 := by
    rw [← map_ofNat (C : F →+* F[X]) 4]
    exact mt C_eq_zero.mp (by decide)
  have h : ((4:F[X])*X^5).natDegree = 5 := by
    rw [natDegree_mul h4 (pow_ne_zero _ X_ne_zero),natDegree_ofNat,natDegree_X_pow]
  unfold p
  rw [natDegree_sub_eq_right_of_natDegree_lt (by simp [h]),h]

theorem p_ne : p ≠ 0 := fun h => by have := degree_p; simp [h] at this

theorem norm_formula (z : S) : z.norm = z.re^2 - p*z.im^2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

theorem norm_ne {z : S} (h : z ≠ 0) : z.norm ≠ 0 := by
  rw [norm_formula,ne_eq,sub_eq_zero]
  intro e
  by_cases hb : z.im = 0
  · simp [hb] at e
    exact h (QuadraticAlgebra.ext e hb)
  have hc := congrArg natDegree e
  rw [natDegree_mul p_ne (pow_ne_zero _ hb),degree_p,natDegree_pow,natDegree_pow] at hc
  omega

theorem domain : IsDomain S := by
  have : NoZeroDivisors S := by
    constructor
    intro x y h
    by_contra! hn
    apply mul_ne_zero (norm_ne hn.1) (norm_ne hn.2)
    rw [← map_mul,h,QuadraticAlgebra.norm_zero]
  exact NoZeroDivisors.to_isDomain _

theorem Dstar (g : S) : D (star g) = -star (D g) := by
  apply QuadraticAlgebra.ext <;> simp [D]; ring

theorem slope {g h : S} (hg : g ≠ 0) (hn : derivative g.norm = 0) (he : D g = h*g) :
    h = inc h.re := by
  have := domain
  have e : D (g*star g) = 0 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    change D ⟨g.norm,0⟩ = _
    rw [formula,hn]
    simp
  rw [leib,Dstar,he,star_mul] at e
  have hs : h = star h := by
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (mul_ne_zero hg (star_ne_zero.mpr hg))
    linear_combination e
  have hi := congrArg QuadraticAlgebra.im hs
  simp only [QuadraticAlgebra.im_star] at hi
  have h2 : (2:F[X]) ≠ 0 := by
    rw [← map_ofNat (C : F →+* F[X]) 2]
    exact mt C_eq_zero.mp (by decide)
  have hz : h.im = 0 := by
    apply mul_left_cancel₀ h2
    linear_combination hi
  exact QuadraticAlgebra.ext rfl hz

theorem slope_degree {a b w : F[X]} (hb : b ≠ 0) (hw : w ≠ 0)
    (h : D ⟨a,b⟩ = inc w * ⟨a,b⟩) : w.natDegree ≤ 1 := by
  have hi := congrArg QuadraticAlgebra.im h
  have hr := congrArg QuadraticAlgebra.re h
  rw [embed,formula] at hr hi
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,mul_zero,add_zero] at hr hi
  have hn : derivative a ≠ 0 := hi.symm ▸ mul_ne_zero hw hb
  have ha : a.natDegree ≠ 0 := mt derivative_of_natDegree_zero hn
  have ha' : a ≠ 0 := by rintro rfl; simp at ha
  have h1 := natDegree_derivative_le a
  rw [hi,natDegree_mul hw hb] at h1
  have h2 : (w*a).natDegree ≤ 4+b.natDegree := by
    rw [← hr]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · by_cases hb' : b.natDegree = 0
      · simp [derivative_of_natDegree_zero hb']
      have := natDegree_derivative_le b
      exact natDegree_mul_le.trans (by rw [degree_p]; omega)
    · exact natDegree_mul_le.trans (Nat.add_le_add (by compute_degree!) le_rfl)
  rw [natDegree_mul hw ha'] at h2
  omega

theorem iter_slope (w : F[X]) (hw : w.natDegree ≤ 1) :
    D^[6] (inc w) = inc (C (-2*w.coeff 1)) := by
  have h : w = C (w.coeff 1)*X+C (w.coeff 0) := by
    conv => lhs; rw [w.as_sum_range_C_mul_X_pow' (n := 2) (by omega)]
    simp [Finset.sum_range_succ,add_comm]
  have e (n : ℕ) : D^[n] (inc (C (w.coeff 1))*inc X) =
      inc (C (w.coeff 1))*D^[n] (inc X) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,leib,constD,zero_mul,zero_add,
        Function.iterate_succ_apply']
  conv => lhs; rw [h,map_add,map_mul]
  have aux (u v : S) : D^[6] (u+v) = D^[6] u + D^[6] v :=
    map_add (D.comp (D.comp (D.comp (D.comp (D.comp D))))) u v
  rw [aux,e,d6]
  have hc : D^[6] (inc (C (w.coeff 0))) = 0 := by
    change D^[5] (D (inc (C (w.coeff 0)))) = _
    rw [constD]
    exact Function.iterate_fixed (map_zero D) _
  rw [hc,add_zero,← map_mul, mul_comm (C _),map_mul C,map_neg C,map_ofNat C 2]

theorem zero_im {g : S} (hg : g ≠ 0) (hn : derivative g.norm = 0)
    (hb : g.im.natDegree ≤ 4) (hd : g ∣ D g) : g.im = 0 := by
  have := domain
  by_contra h
  obtain ⟨w,hw⟩ := hd
  rw [mul_comm] at hw
  have hs := slope hg hn hw
  rw [hs] at hw
  have hz : w.re = 0 := by
    by_contra he
    have hle := slope_degree (a := g.re) h he hw
    have heig := seventh_eigen D leib sevS _ g hw
    rw [d7,iter_slope _ hle,← map_pow,← map_add] at heig
    have h0 := (mul_eq_zero.mp heig.symm).resolve_right hg
    have h1 : C (-2*w.re.coeff 1) + w.re^7 = 0 := congrArg QuadraticAlgebra.re h0
    have h2 := congrArg natDegree (eq_neg_of_add_eq_zero_right h1)
    rw [natDegree_pow,natDegree_neg,natDegree_C] at h2
    rw [coeff_eq_zero_of_natDegree_lt (by omega)] at h1
    simp [he] at h1
  rw [hz,map_zero,zero_mul] at hw
  have he := congrArg QuadraticAlgebra.re hw
  change p*derivative g.im - 3*X^4*g.im = 0 at he
  have hc : IsCoprime p (3*X^4) := by
    refine ⟨1,6*X,?_⟩
    unfold p
    linear_combination 2*X^5*sev
  have hdiv := hc.dvd_of_dvd_mul_left (show p ∣ 3*X^4*g.im from ⟨_,(sub_eq_zero.mp he).symm⟩)
  have hh := natDegree_le_of_dvd hdiv h
  rw [degree_p] at hh
  omega
end Fermat75.Jets.Cartier
end

noncomputable section
namespace Fermat75.Jets.Cartier
open Polynomial

theorem sqfree : Squarefree p := by
  apply Polynomial.Separable.squarefree
  refine ⟨1,4*X,?_⟩
  simp only [p,map_sub,derivative_one,derivative_mul,derivative_ofNat,derivative_X_pow,
    Nat.cast_ofNat,map_ofNat,zero_mul,zero_add]
  change 1*(1-4*X^5)+4*X*(0-4*(5*X^4)) = 1
  linear_combination -12*X^5*sev

theorem char : CharP S 7 :=
  (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 7)).mpr sevS

theorem d_pow (g : S) : D (g^7) = 0 := by
  have h (n : ℕ) : D (g^(n+1)) = (n+1:S)*g^n*D g := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ g (n+1),leib,ih,Nat.cast_succ,pow_succ]
      ring
  rw [show g^7 = g^(6+1) by rfl,h,show ((6:ℕ):S)+1 = 7 by norm_num,sevS,zero_mul,zero_mul]

theorem inj : Function.Injective inc := fun _ _ h => congrArg QuadraticAlgebra.re h

theorem norm_eq (g : S) : inc g.norm = g * star g :=
  QuadraticAlgebra.algebraMap_norm_eq_mul_star _

set_option maxHeartbeats 900000 in
theorem stable {g z h : S} {u v w c : F[X]} (hcst : derivative c = 0) (hcun : IsUnit c) (hu : u ≠ 0)
    (hn : g.norm = c*u^7) (hz : z^7 = g*h) (hv : z + star z = inc (2*v))
    (he : z.norm = u*w) (hf : p-v^2 = u * (-w)) : g ∣ D g := by
  have := char
  have h1 : g ∣ D g * h := by
    have eq := d_pow z
    rw [hz,leib] at eq
    exact ⟨-D h,by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left eq⟩
  have hw : w^7 = c*h.norm := by
    have eq := congrArg QuadraticAlgebra.norm hz
    rw [map_pow,map_mul,hn,he,mul_pow,mul_comm c,mul_assoc] at eq
    exact mul_left_cancel₀ (pow_ne_zero _ hu) eq
  have h2 : g ∣ D g * inc (w^7) := by
    rw [hw,map_mul,norm_eq,mul_left_comm,← mul_assoc (D g)]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h1 _) _
  have h3 : g ∣ D g * inc (u^7) := by
    by_cases hc : c = 0
    · have : g = 0 := by_contra fun e => norm_ne e (by rw [hn,hc,zero_mul])
      simp [this]
    have heq := d_pow (inc u)
    rw [← map_pow] at heq
    have ec : IsUnit (inc c) := by
      exact IsUnit.map _ hcun
    apply (ec.dvd_mul_left).mp
    rw [mul_left_comm,← map_mul,← hn,norm_eq]
    exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  have h4 : g ∣ D g * inc ((2*v)^7) := by
    have e : D (g*star g) = 0 := by
      rw [← norm_eq,hn,map_mul,map_pow,leib,d_pow]
      have hc : D (inc c) = 0 := by
        change D ⟨c,0⟩ = _
        rw [formula]
        simp [hcst]
      rw [hc,zero_mul,mul_zero,zero_add]
    rw [leib] at e
    have hs : g ∣ D g * star g := ⟨-D (star g),by
      rw [mul_neg]; exact eq_neg_of_add_eq_zero_left e⟩
    rw [map_pow inc (2*v),← hv,add_pow_char,← star_pow,hz,star_mul,mul_add,
      mul_comm (star h),← mul_assoc (D g) (star g)]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right ..) _) (dvd_mul_of_dvd_left hs _)
  have hu2 : IsUnit (2:F[X]) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by decide : (2:F) ≠ 0)).map C
  obtain ⟨a,b,d,he⟩ := Descent.squarefree_mumford_bezout _ _ _ _ sqfree hf hu2
  have hh := congrArg (fun f : F[X] => inc (f^7)) he
  rw [add_pow_char,add_pow_char,mul_pow a,mul_pow b,mul_pow d,one_pow,map_one] at hh
  have hneg : (-w)^7 = -(w^7) := by ring
  rw [hneg] at hh
  rw [map_add,map_add,map_mul inc (a^7),map_mul inc (b^7),map_mul inc (d^7),map_neg] at hh
  rw [← mul_one (D g),← hh,mul_add,mul_add,mul_left_comm (D g) (inc (a^7)),
    mul_left_comm (D g) (inc (b^7)),mul_left_comm (D g) (inc (d^7)),mul_neg (D g)]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h3 _) (dvd_mul_of_dvd_right (dvd_neg.mpr h2) _))
    (dvd_mul_of_dvd_right h4 _)


theorem nodiv {u : F[X]} (hu : u ≠ 0) (hd : u.natDegree ≠ 0) :
    ¬ u^7 ∣ p^6 := by
  obtain ⟨q,hq,h⟩ := WfDvdMonoid.exists_irreducible_factor
    (not_isUnit_of_natDegree_pos u (Nat.pos_of_ne_zero hd)) hu
  have aux (n : ℕ) : ¬ q^(n+1) ∣ p^n := by
    induction n with
    | zero => simpa only [zero_add,pow_one,pow_zero,isUnit_iff_dvd_one] using hq.not_isUnit
    | succ n ih =>
      rw [pow_succ' p]
      exact fun hz => ih (sqfree.pow_dvd_of_squarefree_of_pow_succ_dvd_mul_right hq.prime hz)
  exact fun hz => aux 6 ((pow_dvd_pow_of_dvd h 7).trans hz)

theorem fiber {g : S} {u v c : F[X]} (hc : IsUnit c)
    (hu : u ≠ 0) (hd : u.natDegree ≠ 0) (hn : g.norm = c*u^7)
    (hb : g.im.natDegree ≤ 4) (hv : u ∣ p-v^2) (hm : g ∣ (⟨v,1⟩ : S)^7) :
    False := by
  have := char
  obtain ⟨w,hw⟩ := hv
  obtain ⟨h,hh⟩ := hm
  have cg : derivative c = 0 := derivative_of_natDegree_zero (natDegree_eq_zero_of_isUnit hc)
  have hD : g ∣ D g := by
    apply stable cg hc hu hn hh (w := -w) (v := v)
    · rw [embed]
      apply QuadraticAlgebra.ext <;> simp [two_mul]
    · rw [norm_formula]; simp
      linear_combination -hw
    · rw [neg_neg,hw]
  have hg : g ≠ 0 := by
    intro he
    rw [he,QuadraticAlgebra.norm_zero] at hn
    exact mul_ne_zero hc.ne_zero (pow_ne_zero 7 hu) hn.symm
  have hdn : derivative g.norm = 0 := by
    rw [hn,derivative_mul,cg,derivative_pow,show C ((7:ℕ):F) = 0 by rw [show ((7:ℕ):F) = 0 by decide,map_zero]]
    ring
  have hi := zero_im hg hdn hb hD
  rw [norm_formula,hi,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hn
  have hpow : ((⟨v,1⟩ : S)^7).im = p^3 := by
    have e : (⟨v,1⟩ : S) = inc v + Y := by rw [embed]; apply QuadraticAlgebra.ext <;> simp [Y]
    have hy : Y^2 = inc p := by
      rw [sq,embed]
      apply QuadraticAlgebra.ext <;> simp [Y]
    rw [e,add_pow_char,← map_pow inc v,show Y^7 = (Y^2)^3*Y by ring,hy,← map_pow inc p,embed (v^7),embed (p^3)]
    simp only [QuadraticAlgebra.im_add,QuadraticAlgebra.im_mul,QuadraticAlgebra.im_omega,Y,zero_mul,mul_one,add_zero,zero_add]
  rw [hh,QuadraticAlgebra.im_mul,hi,zero_mul,zero_mul,zero_mul,add_zero,add_zero] at hpow
  apply nodiv hu hd
  rw [show p^6 = (p^3)^2 by ring,← hpow,mul_pow,hn]
  exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

end Fermat75.Jets.Cartier
end

noncomputable section
namespace Fermat75.Jets
open Polynomial

def loc : R →+* F := res.comp reduction
def Q : R := ⟨π,π_mem⟩
theorem qne : Q ≠ 0 := fun h => π_ne (congrArg Subtype.val h)
theorem qzero : loc Q = 0 := by
  rw [loc,RingHom.comp_apply,(reduction_spec Q).unique redπ]
  rfl

theorem strip {x : R} (h : loc x = 0) : Q ∣ x :=
  ⟨⟨_,(reduction_spec x).divideπ h⟩, Subtype.ext (mul_div_cancel₀ _ π_ne).symm⟩

theorem un {x : R} (h : loc x ≠ 0) : IsUnit x := by
  obtain ⟨i,hi,_⟩ := (reduction_spec x).inv h
  exact isUnit_iff_exists_inv.mpr ⟨⟨_,show (x:K)⁻¹ ∈ R from ⟨i,hi⟩⟩,
    (Subtype.ext (mul_inv_cancel₀ (by
      intro he
      exact h (by rw [show x = 0 from Subtype.ext he,map_zero]))))⟩

theorem bound {x : R} (h : x ≠ 0) : ∃ n : ℕ, ¬ Q^n ∣ x := by
  obtain ⟨n,hn⟩ := clear (x:K)⁻¹
  refine ⟨n+1,?_⟩
  rintro ⟨b,hb⟩
  have hi : (x:K) ≠ 0 := fun e => h (Subtype.ext e)
  have e : Q * (b * ⟨_,hn⟩) = 1 := by
    apply Subtype.ext
    change π * (b.val * (π^n*(x:K)⁻¹)) = 1
    rw [show π * (b.val * (π^n*(x:K)⁻¹)) = (π^(n+1)*b.val)*(x:K)⁻¹ by ring,
      ← show x.val = π^(n+1)*b.val from congrArg Subtype.val hb, mul_inv_cancel₀ hi]
  have := congrArg loc e
  simp [qzero] at this

abbrev emb := Polynomial.mapRingHom R.subtype
abbrev sp := Polynomial.mapRingHom loc

theorem embed_inj : Function.Injective emb := Polynomial.map_injective R.subtype Subtype.val_injective

theorem emb_deg (a : R[X]) : (emb a).natDegree = a.natDegree :=
  natDegree_map_eq_of_injective Subtype.val_injective a

theorem sp_deg (a : R[X]) : (sp a).natDegree ≤ a.natDegree :=
  natDegree_map_le

theorem poly_strip {a : R[X]} (h : sp a = 0) : C Q ∣ a := by
  rw [C_dvd_iff_dvd_coeff]
  intro n
  apply strip
  change a.map loc = 0 at h
  rw [← coeff_map,h,coeff_zero]

theorem poly_bound {a : R[X]} (ha : a ≠ 0) : ∃ n : ℕ, ¬ C Q^n ∣ a := by
  obtain ⟨n,hn⟩ := bound (leadingCoeff_ne_zero.mpr ha)
  refine ⟨n,fun h => hn ?_⟩
  rw [← map_pow,C_dvd_iff_dvd_coeff] at h
  exact h _

theorem poly_clear (a : K[X]) : ∃ n : ℕ, ∃ A : R[X], emb A = C (π^n)*a := by
  induction a using Polynomial.induction_on' with
  | monomial n a =>
    obtain ⟨i,hi⟩ := clear a
    refine ⟨i,monomial n ⟨_,hi⟩,?_⟩
    rw [emb,coe_mapRingHom,map_monomial,C_mul_monomial]; rfl
  | add a b ha hb =>
    obtain ⟨i,A,hA⟩ := ha
    obtain ⟨j,B,hB⟩ := hb
    refine ⟨i+j,C (Q^j)*A+C (Q^i)*B,?_⟩
    simp only [map_add,map_mul,hA,hB,map_pow,
      show emb (C Q) = C π by rw [emb,coe_mapRingHom,Polynomial.map_C]; rfl,pow_add]
    ring

theorem primitive (x y : K[X]) (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ a b : R[X], ∃ c : K, c ≠ 0 ∧ emb a = C c*x ∧ emb b = C c*y ∧
      (sp a ≠ 0 ∨ sp b ≠ 0) := by
  classical
  obtain ⟨m,X₀,hx⟩ := poly_clear x
  obtain ⟨n,Y₀,hy⟩ := poly_clear y
  let A := C (Q^n)*X₀
  let B := C (Q^m)*Y₀
  have hm : emb A = C (π^(m+n))*x := by
    rw [show emb A = emb (C (Q^n))*emb X₀ from map_mul ..,hx,
      show emb (C (Q^n)) = C (π^n) by rw [emb,coe_mapRingHom,Polynomial.map_C]; rfl,add_comm,pow_add,map_mul,mul_assoc]
  have hn : emb B = C (π^(m+n))*y := by
    rw [show emb B = emb (C (Q^m))*emb Y₀ from map_mul ..,hy,
      show emb (C (Q^m)) = C (π^m) by rw [emb,coe_mapRingHom,Polynomial.map_C]; rfl,
      pow_add,map_mul,mul_assoc]
  have he : ∃ i : ℕ, ¬ (C Q^i ∣ A ∧ C Q^i ∣ B) := by
    have hc := mt C_eq_zero.mp (pow_ne_zero (m+n) π_ne)
    rcases h with h|h
    · have ha : A ≠ 0 := fun e => mul_ne_zero hc h (by rw [← hm,e,map_zero])
      obtain ⟨i,hi⟩ := poly_bound ha
      exact ⟨i,hi ∘ And.left⟩
    · have hb : B ≠ 0 := fun e => mul_ne_zero hc h (by rw [← hn,e,map_zero])
      obtain ⟨i,hi⟩ := poly_bound hb
      exact ⟨i,hi ∘ And.right⟩
  let i := Nat.find he
  have hi : ¬ (C Q^i ∣ A ∧ C Q^i ∣ B) := Nat.find_spec he
  have hp : 0 < i := Nat.pos_of_ne_zero (fun e => hi (by simp [e]))
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := not_not.mp (Nat.find_min he (show i-1 < i by omega))
  refine ⟨a,b,π^(m+n)/π^(i-1),div_ne_zero (pow_ne_zero _ π_ne) (pow_ne_zero _ π_ne),?_,?_,?_⟩
  · apply mul_left_cancel₀ (mt C_eq_zero.mp (pow_ne_zero (i-1) π_ne))
    rw [← mul_assoc,← map_mul,mul_div_cancel₀ _ (pow_ne_zero _ π_ne),← hm,ha,map_mul,
      map_pow emb,show emb (C Q) = C π by rw [emb,coe_mapRingHom,Polynomial.map_C]; rfl,map_pow]
  · apply mul_left_cancel₀ (mt C_eq_zero.mp (pow_ne_zero (i-1) π_ne))
    rw [← mul_assoc,← map_mul,mul_div_cancel₀ _ (pow_ne_zero _ π_ne),← hn,hb,map_mul,
      map_pow emb,show emb (C Q) = C π by rw [emb,coe_mapRingHom,Polynomial.map_C]; rfl,map_pow]
  · by_contra! hz
    apply hi
    rw [ha,hb,show (C Q:R[X])^i = C Q^(i-1)*C Q by rw [← pow_succ,Nat.sub_add_cancel hp]]
    exact ⟨mul_dvd_mul_left _ (poly_strip hz.1),mul_dvd_mul_left _ (poly_strip hz.2)⟩

theorem gauss {a b : R[X]} (ha : sp a ≠ 0) (h : emb a ∣ emb b) : a ∣ b := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨n,Z,hZ⟩ := poly_clear z
  have e : C Q^n * b = a * Z := by
    apply embed_inj
    rw [map_mul,map_mul,map_pow,hZ,hz,show emb (C Q) = C π by rw [emb,coe_mapRingHom,Polynomial.map_C]; rfl,
      map_pow,mul_left_comm]
  clear hz hZ
  induction n generalizing Z with
  | zero => exact ⟨Z, by simpa using e⟩
  | succ n ih =>
    have hh := congrArg sp e
    rw [map_mul,map_mul,map_pow,show sp (C Q) = 0 by
      rw [sp,coe_mapRingHom,Polynomial.map_C,qzero,map_zero],zero_pow (by omega),zero_mul] at hh
    obtain ⟨w,hw⟩ := poly_strip ((mul_eq_zero.mp hh.symm).resolve_left ha)
    rw [hw,pow_succ',mul_assoc,mul_left_comm a] at e
    exact ih _ (mul_left_cancel₀ (mt C_eq_zero.mp qne) e)


theorem emb_C (x : R) : emb (C x) = C x.val := by rw [emb,coe_mapRingHom,Polynomial.map_C]; rfl
theorem sp_C (x : R) : sp (C x) = C (loc x) := by rw [sp,coe_mapRingHom,Polynomial.map_C]
theorem sp_X : sp X = X := by rw [sp,coe_mapRingHom,map_X]
theorem emb_X : emb X = X := by rw [emb,coe_mapRingHom,map_X]

theorem emb_coeff (a : R[X]) (n : ℕ) : (emb a).coeff n = (a.coeff n).val :=
  coeff_map _ _
theorem sp_coeff (a : R[X]) (n : ℕ) : (sp a).coeff n = loc (a.coeff n) :=
  coeff_map _ _

def T0 : R := ⟨t,⟨_,redT⟩⟩
def κ : R := 4*(20*T0^2+11*T0-45)
def P : R[X] := 1-C κ*X^5

theorem emb_P : emb P = d4 := by
  rw [P,map_sub,map_one,map_mul,emb_C,map_pow,emb_X]
  rfl

theorem sp_P : sp P = Cartier.p := by
  have e : loc κ = 4 := by
    rw [loc,RingHom.comp_apply,(reduction_spec κ).unique coefficients]
    decide
  rw [P,map_sub,map_one,map_mul,sp_C,e,map_ofNat,map_pow,sp_X]
  rfl

theorem prim_const (x : K[X]) : ∃ a : R[X], ∃ c : K, c ≠ 0 ∧
    emb a = C c*x ∧ (sp a ≠ 0 ∨ x = 0) := by
  by_cases hx : x = 0
  · exact ⟨0,1,one_ne_zero,by simp [hx],Or.inr hx⟩
  obtain ⟨a,b,c,hc,ha,hb,hd⟩ := primitive x 0 (Or.inl hx)
  have e : b = 0 := embed_inj (by rw [hb,mul_zero,map_zero])
  exact ⟨a,c,hc,ha,Or.inl (hd.resolve_right (by simp [e]))⟩

theorem div_integral {a b : R[X]} (ha : sp a ≠ 0) {z : K[X]} (he : emb b = emb a * z) :
    ∃ w : R[X], emb w = z := by
  obtain ⟨w,hw⟩ := gauss ha ⟨z,he⟩
  rw [hw,map_mul] at he
  exact ⟨w,mul_left_cancel₀ (show emb a ≠ 0 by
    intro h; exact ha (by rw [embed_inj (h.trans (map_zero emb).symm),map_zero])) he⟩

theorem prim_pair (a : K[X]) :
    ∃ u : R[X], ∃ b : R, b ≠ 0 ∧ emb u = C b.val*a ∧
      (sp u ≠ 0 ∨ loc b ≠ 0) := by
  obtain ⟨u,v,c,hc,hu,hv,h⟩ := primitive a 1 (Or.inr one_ne_zero)
  rw [mul_one] at hv
  have hdeg := emb_deg v
  rw [hv,natDegree_C] at hdeg
  obtain ⟨b,hb⟩ := natDegree_eq_zero.mp hdeg.symm
  rw [← hb,emb_C] at hv
  rw [← hb,sp_C] at h
  have hbc := C_injective hv
  exact ⟨u,b,fun e => hc (hbc.symm.trans (congrArg Subtype.val e)),by rw [hbc,hu],
    h.imp_right fun he hz => he (by rw [hz,map_zero])⟩

end Fermat75.Jets
end

noncomputable section
namespace Fermat75.Jets
open Polynomial

abbrev B := QuadraticAlgebra R[X] P 0
def up : B →+* A where
  toFun z := ⟨emb z.re,emb z.im⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := by apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' _ _ := by apply QuadraticAlgebra.ext <;> simp
  map_mul' _ _ := by apply QuadraticAlgebra.ext <;>
    simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,show P.map R.subtype = d4 from emb_P]

def down : B →+* Cartier.S where
  toFun z := ⟨sp z.re,sp z.im⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := by apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' _ _ := by apply QuadraticAlgebra.ext <;> simp
  map_mul' _ _ := by apply QuadraticAlgebra.ext <;>
    simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,show P.map loc = Cartier.p from sp_P]

theorem normB (g : B) : g.norm = g.re^2 - P*g.im^2 := by
  rw [QuadraticAlgebra.norm_def]; ring

theorem down_norm (g : B) : (down g).norm = sp g.norm := by
  rw [Cartier.norm_formula,normB,map_sub,map_pow,map_mul,map_pow,sp_P]
  rfl

theorem up_norm (g : B) : (up g).norm = emb g.norm := by
  rw [Descent.norm_formula,normB,map_sub,map_pow,map_mul,map_pow,emb_P]
  rfl

theorem up_inj : Function.Injective up := fun _ _ e => QuadraticAlgebra.ext
  (embed_inj (congrArg QuadraticAlgebra.re e)) (embed_inj (congrArg QuadraticAlgebra.im e))

theorem divB {g z : B} (hg : sp g.norm ≠ 0) (h : up g ∣ up z) : g ∣ z := by
  obtain ⟨w,hw⟩ := h
  have he : up (star g*z) = Descent.base d4 (emb g.norm) * w := by
    rw [map_mul,hw,← mul_assoc,← up_norm,Descent.base,
      QuadraticAlgebra.algebraMap_norm_eq_mul_star,mul_comm (up g)]
    have e : up (star g) = star (up g) := by
      apply QuadraticAlgebra.ext <;> simp [up]
    rw [e]
  have hr := congrArg QuadraticAlgebra.re he
  have hi := congrArg QuadraticAlgebra.im he
  simp only [Descent.base,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.algebraMap_re,QuadraticAlgebra.algebraMap_im,zero_mul,mul_zero,add_zero] at hr hi
  obtain ⟨a,ha⟩ := div_integral (b := (star g*z).re) (z := w.re) hg hr
  obtain ⟨b,hb⟩ := div_integral (b := (star g*z).im) (z := w.im) hg hi
  refine ⟨⟨a,b⟩,up_inj ?_⟩
  rw [hw,map_mul,show up ⟨a,b⟩ = w from QuadraticAlgebra.ext ha hb]

structure Model where
  u : R[X]
  g : B
  c : R
  a : R[X]
  b : R
  prim : sp u ≠ 0
  deg : u.natDegree = 2
  cg : loc c ≠ 0
  norm : g.norm = C c * u^7
  degRe : g.re.natDegree ≤ 7
  degIm : g.im.natDegree ≤ 4
  ab : sp a ≠ 0 ∨ loc b ≠ 0
  bn : b ≠ 0
  adeg : a.natDegree ≤ 3
  drop : a.coeff (sp u).natDegree = 0
  drop' : a.coeff ((sp u).natDegree+1) = 0
  div : u ∣ a^2-P*C b^2
  mult : g ∣ (⟨a,C b⟩ : B)^7

theorem pivotAll (u : R[X]) (hp : sp u ≠ 0)
    (w : K[X]) (hw : w.natDegree ≤ 1) :
    ∃ v : K[X], v.natDegree ≤ u.natDegree+1 ∧ emb u ∣ v-w ∧
      v.coeff (sp u).natDegree = 0 ∧ v.coeff ((sp u).natDegree+1) = 0 := by
  let i := (sp u).natDegree
  let l := X*u
  let d := u.coeff i*l.coeff (i+1) - u.coeff (i+1)*l.coeff i
  have h1 : loc (u.coeff i) ≠ 0 := by
    rw [← sp_coeff]; exact leadingCoeff_ne_zero.mpr hp
  have h2 : loc (u.coeff (i+1)) = 0 := by
    rw [← sp_coeff]; exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)
  have hd : loc d ≠ 0 := by
    unfold d
    rw [map_sub,map_mul,map_mul,h2,zero_mul,sub_zero,show l.coeff (i+1) = u.coeff i from
      coeff_X_mul u i]
    exact mul_ne_zero h1 h1
  let f := emb u
  let g := emb l
  let e := f.coeff i*g.coeff (i+1) - f.coeff (i+1)*g.coeff i
  have hn : e ≠ 0 := by
    dsimp only [e,f,g]
    rw [emb_coeff,emb_coeff,emb_coeff,emb_coeff]
    exact fun h => (un hd).ne_zero (Subtype.ext h)
  let α := (g.coeff i*w.coeff (i+1) - g.coeff (i+1)*w.coeff i)/e
  let β := (f.coeff (i+1)*w.coeff i - f.coeff i*w.coeff (i+1))/e
  refine ⟨w+C α*f+C β*g,?_,?_,?_,?_⟩
  · have hf : f.natDegree = u.natDegree := emb_deg u
    have hg : g.natDegree ≤ u.natDegree+1 := by
      rw [show g = X*f by rw [show g = emb (X*u) from rfl,map_mul,emb_X]]
      exact natDegree_mul_le.trans (by rw [natDegree_X,hf,add_comm])
    exact (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans
      (max_le (by omega) ((natDegree_C_mul_le _ _).trans (by omega)))) ((natDegree_C_mul_le _ _).trans hg))
  · rw [show g = X*f by rw [show g = emb (X*u) from rfl,map_mul,emb_X]]
    exact ⟨C α+C β*X,by change _ = f*_; ring⟩
  all_goals
    rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
    unfold α β
    field_simp
    unfold e i
    ring

end Fermat75.Jets
end
