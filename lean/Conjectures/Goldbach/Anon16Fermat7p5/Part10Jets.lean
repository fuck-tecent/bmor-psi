import Conjectures.Goldbach.Anon16Fermat7p5.Part10SevenFree

/-!
Write ε = t − 2. The ring T keeps terms through ε². Differentiate by
ε d/dε, holding the rescaled abscissa (1 + 4 ε²) X fixed. This acts
on the original X by θ X and kills the polynomial defining the curve.

For a generator g of a principal relation, Ω(g) / norm(g) is the
coefficient of y in its logarithmic derivative. We work throughout
with cleared denominators. The point contributions have common
denominator s and numerator N. Seventh powers have zero derivative.

The ideal den records which factors clear the difference between
the logarithmic derivative and the point contributions. Two generators
of each point ideal and the auxiliary elements of the reduced Mumford
ideal show that den contains one. At infinity, the pole bound then
forces the leading coefficient of N to vanish. When the degree drops
under reduction, we apply this bound to the complementary generator.
-/

noncomputable section
namespace Fermat75.Jets
open Polynomial

instance : Nontrivial T := ⟨0,1,by decide⟩
instance : CharP T 7 :=
  (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 7)).mpr sevenT

abbrev ρ := Polynomial.mapRingHom reduction
abbrev ι := Polynomial.mapRingHom const

def dt (x : T) : T := ⟨0,x.b,2*x.c⟩
def θ : T := ⟨0,0,-8⟩

abbrev Dual := QuadraticAlgebra T[X] 0 0
def dc : R →+* Dual where
  toFun x := ⟨C (reduction x),C (dt (reduction x))⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp [dt,zero]
  map_one' := by
    apply QuadraticAlgebra.ext <;> simp [show dt 1 = 0 by decide,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' x y := by
    have h (u v : T) : dt (u+v) = dt u + dt v := by
      apply eq <;> simp only [dt,sum] <;> ring
    apply QuadraticAlgebra.ext <;> simp [h]
  map_mul' x y := by
    have h (u v : T) : dt (u*v) = u*dt v + dt u*v := by
      apply eq <;> simp only [dt,prod,sum] <;> ring
    apply QuadraticAlgebra.ext <;> simp only [h,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_mul,map_add] <;> ring

def diff := eval₂RingHom dc (⟨X,C θ*X⟩ : Dual)
def D (a : R[X]) := (diff a).im

theorem diff_C (x : R) : diff (C x) = ⟨C (reduction x),C (dt (reduction x))⟩ :=
  eval₂_C ..
theorem diff_X : diff X = ⟨X,C θ*X⟩ := eval₂_X ..
theorem ρC (x : R) : ρ (C x) = C (reduction x) := Polynomial.map_C ..
theorem ρX : ρ X = X := Polynomial.map_X ..
theorem diff_re (a : R[X]) : (diff a).re = ρ a := by
  induction a using Polynomial.induction_on with
  | C a => rw [diff_C,ρC]
  | add a b ha hb => rw [map_add,map_add,QuadraticAlgebra.re_add,ha,hb]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,diff_X,QuadraticAlgebra.re_mul,ih,
      map_mul ρ (C a*X^n),ρX,zero_mul,zero_mul,add_zero]

theorem D_C (x : R) : D (C x) = C (dt (reduction x)) := by rw [D,diff_C]
theorem D_X : D X = C θ*X := by rw [D,diff_X]
theorem D_add (a b : R[X]) : D (a+b) = D a + D b := by simp [D]
theorem D_sub (a b : R[X]) : D (a-b) = D a - D b := by simp [D]
theorem D_mul (a b : R[X]) : D (a*b) = ρ a*D b+D a*ρ b := by
  simp [D,QuadraticAlgebra.im_mul,diff_re]
theorem D_zero : D 0 = 0 := by simp [D]
theorem D_one : D 1 = 0 := by simp [D,QuadraticAlgebra.im_one]
theorem D_P : D P = 0 := by
  have e : dt (reduction κ) + 5*reduction κ*θ = 0 := by
    rw [(reduction_spec κ).unique coefficients]; decide
  have h := congrArg (C : T →+* T[X]) e
  simp only [map_add,map_mul,map_ofNat,map_zero] at h
  simp only [P,D_sub,D_one,D_mul,D_C,ρC,pow_succ,pow_zero,D_X,map_mul,map_one,ρX]
  linear_combination -X^5*h

theorem D_deg (a : R[X]) : (D a).natDegree ≤ a.natDegree := by
  have h (n : ℕ) (x : R) : (D (C x*X^n)).natDegree ≤ n := by
    induction n with
    | zero => simp [D_C]
    | succ n ih =>
      rw [pow_succ,← mul_assoc,D_mul,D_X,ρX,map_mul,ρC,map_pow,ρX]
      apply (natDegree_add_le ..).trans
      apply max_le
      · compute_degree!
      · exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  suffices ∀ s : Finset ℕ, s ⊆ Finset.range (a.natDegree+1) →
      (D (∑ i ∈ s,C (a.coeff i)*X^i)).natDegree ≤ a.natDegree by
    simpa only [← a.as_sum_range_C_mul_X_pow] using this _ (Finset.Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => simp [D_zero]
  | @insert i s hi ih =>
    intro hsub
    rw [Finset.sum_insert hi,D_add]
    exact (natDegree_add_le ..).trans (max_le
      ((h _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp (hsub (Finset.mem_insert_self ..)))))
      (ih (Finset.Subset.trans (Finset.subset_insert ..) hsub)))

def Ω (z : B) : T[X] := D z.im*ρ z.re - D z.re*ρ z.im

theorem Ω_mul (z w : B) :
    Ω (z*w) = Ω z * ρ w.norm + ρ z.norm * Ω w := by
  simp only [Ω,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,normB,zero_mul,add_zero,
    D_add,D_mul,D_P,map_add,map_mul,map_sub,map_pow]
  ring

theorem Ω_pow (z : B) : Ω (z^7) = 0 := by
  have h (n : ℕ) : Ω (z^(n+1)) = (n+1:T[X])*(ρ z.norm)^n*Ω z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ z (n+1),Ω_mul,ih,map_pow,map_pow,Nat.cast_succ,pow_succ]
      ring
  rw [h 6,show ((6:ℕ):T[X])+1 = 0 by norm_num; exact CharP.cast_eq_zero _ 7,zero_mul,zero_mul]
end Fermat75.Jets
end

noncomputable section
namespace Fermat75.Jets
open Polynomial

theorem ρ_pow (a : R[X]) : ρ a^7 = ι (sp a)^7 := by
  have h (x : R) : reduction x ^ 7 = const (loc x) ^ 7 := by
    have he : (reduction x - const (loc x))^3 = 0 := by
      simp only [sub_eq_add_neg,pow_succ,pow_zero]
      change (1:T) * (reduction x + -(⟨(reduction x).a,0,0⟩:T)) *
        (reduction x + -(⟨(reduction x).a,0,0⟩:T)) *
        (reduction x + -(⟨(reduction x).a,0,0⟩:T)) = 0
      apply eq <;> simp only [one,sum,prod,minus,zero] <;> ring
    have e := pow_eq_zero_of_le (by decide : 3 ≤ 7) he
    rwa [sub_pow_char,sub_eq_zero] at e
  induction a using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,map_add,map_add,add_pow_char,add_pow_char,ha,hb]
  | monomial n x =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,map_mul,ρC,sp_C,
      map_pow,map_pow,map_pow,ρX,sp_X,show ι X = X from Polynomial.map_X _,
      show ι (C (loc x)) = C (const (loc x)) from Polynomial.map_C ..,
      mul_pow,mul_pow,← map_pow,← map_pow C,h]

theorem const_inj : Function.Injective const := fun _ _ e => congrArg T.a e
theorem ιdeg (x : F[X]) : (ι x).natDegree = x.natDegree :=
  natDegree_map_eq_of_injective const_inj x

theorem lc_pow {a : R[X]} (ha : sp a ≠ 0) :
    IsUnit (ρ a ^ 7).leadingCoeff ∧ (ρ a ^ 7).natDegree = 7*(sp a).natDegree := by
  rw [ρ_pow,← map_pow]
  refine ⟨?_,by rw [ιdeg,natDegree_pow]⟩
  rw [← coeff_natDegree,ιdeg,ι,coe_mapRingHom,coeff_map,coeff_natDegree]
  exact (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (pow_ne_zero _ ha))).map const

theorem unit_lc_mul {a b : T[X]} (ha : IsUnit a.leadingCoeff) (hb : b ≠ 0) :
    a*b ≠ 0 ∧ (a*b).natDegree = a.natDegree+b.natDegree := by
  have h : a.leadingCoeff*b.leadingCoeff ≠ 0 := fun e =>
    leadingCoeff_ne_zero.mpr hb (ha.mul_left_cancel (by rw [e,mul_zero]))
  exact ⟨fun e => h (by rw [← leadingCoeff_mul' h,e,leadingCoeff_zero]),natDegree_mul' h⟩

theorem reg_pow {a : R[X]} (ha : sp a ≠ 0) : IsLeftRegular (ρ a^7) := by
  intro x y he
  by_contra h
  exact (unit_lc_mul (lc_pow ha).1 (sub_ne_zero.mpr h)).1
    (by rw [mul_sub,show ρ a ^7*x=ρ a ^7*y from he,sub_self])

theorem lift_coprime {a b : R[X]} (h : IsCoprime (sp a) (sp b)) : IsCoprime (ρ a) (ρ b) := by
  have h7 : IsCoprime (ρ a ^7) (ρ b ^7) := by
    rw [ρ_pow,ρ_pow]
    exact (h.map ι).pow
  obtain ⟨x,y,he⟩ := h7
  exact ⟨x*ρ a^6,y*ρ b^6,by rw [mul_assoc,mul_assoc y,← pow_succ,← pow_succ]; exact he⟩

theorem polesB (z : B) :
    2*z.re.natDegree ≤ z.norm.natDegree ∧
    (z.im = 0 ∨ 5 + 2*z.im.natDegree ≤ z.norm.natDegree) := by
  have h : P.natDegree = 5 := by
    have h1 := sp_deg P
    rw [sp_P,Cartier.degree_p] at h1
    exact le_antisymm (by unfold P; compute_degree!) h1
  rw [normB]
  by_cases he : z.im = 0
  · simp [he,natDegree_pow]
  have hp : P ≠ 0 := fun e => by simp [e] at h
  have hh : (P*z.im^2).natDegree = 5+2*z.im.natDegree := by
    rw [natDegree_mul hp (pow_ne_zero _ he),h,natDegree_pow]
  have hh' := natDegree_pow z.re 2
  rcases lt_or_ge (z.re^2).natDegree (P*z.im^2).natDegree with hl|hl
  · rw [natDegree_sub_eq_right_of_natDegree_lt hl]
    exact ⟨by omega,Or.inr (by omega)⟩
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)]
    exact ⟨by omega,Or.inr (by omega)⟩

theorem Ω_bound (z : B) (hz : Ω z ≠ 0) :
    (Ω z).natDegree + 3 ≤ z.norm.natDegree := by
  obtain ⟨h,h'|h'⟩ := polesB z
  · simp [Ω,h',D_zero] at hz
  have h1 : (ρ z.re).natDegree ≤ z.re.natDegree := natDegree_map_le
  have h2 : (ρ z.im).natDegree ≤ z.im.natDegree := natDegree_map_le
  have h3 := D_deg z.re
  have h4 := D_deg z.im
  unfold Ω
  have e := natDegree_sub_le (D z.im * ρ z.re) (D z.re * ρ z.im)
  have f := natDegree_mul_le (p := D z.im) (q := ρ z.re)
  have g := natDegree_mul_le (p := D z.re) (q := ρ z.im)
  omega
end Fermat75.Jets
end

noncomputable section
namespace Fermat75.Jets.Point
open Polynomial

variable (p : Point)
def xr : R := ⟨p.x,⟨_,p.rx⟩⟩
def yr : R := ⟨p.y,⟨_,p.ry⟩⟩
def L := X-C p.xr
def V := C κ*(X^4+C p.xr*X^3+C p.xr^2*X^2+C p.xr^3*X+C p.xr^4)
def wy : B := ⟨-C p.yr,1⟩
def wx : B := ⟨p.L,0⟩
/-- Scaling both infinitesimal coordinates by 5 identifies them with
the ε and ε² coefficients of the residue in the logarithmic derivative. -/
def jet : T := ⟨0,5*p.val.1,5*p.val.2⟩

theorem x0 : p.u.a = 1 := by
  have h := p.origin
  simpa only [prod,scale,one_mul] using h

theorem curveR : p.yr^2 = 1 - κ*p.xr^5 := by
  apply Subtype.ext
  exact p.curve

theorem ny : p.wy.norm = p.L*p.V := by
  rw [normB]
  change (-C p.yr)^2-P*1^2 = _
  rw [show (-C p.yr)^2 = C p.yr^2 by ring,← map_pow,p.curveR,map_sub,map_one,map_mul,map_pow]
  unfold P L V
  ring

theorem nx : p.wx.norm = p.L*p.L := by
  rw [normB]
  change p.L^2-P*0^2 = _
  ring

theorem ωx : Ω p.wx = 0 := by simp [Ω,wx,D_zero]

theorem memx : up p.wx ∈ p.I := by
  change (⟨emb (X-C p.xr),emb 0⟩ : A) ∈ _
  rw [map_sub,emb_X,emb_C,map_zero]
  exact Ideal.subset_span (by simp [xr])

theorem memy : up p.wy ∈ p.I := by
  change (⟨emb (-C p.yr),emb 1⟩ : A) ∈ _
  rw [map_neg,emb_C,map_one]
  exact Ideal.subset_span (by simp [yr])

theorem spL : sp p.L = X-1 := by
  have h : loc p.xr = 1 := by
    rw [loc,RingHom.comp_apply,(reduction_spec p.xr).unique p.rx]; exact p.x0
  rw [L,map_sub,sp_X,sp_C,h,map_one]

theorem spV : (sp p.V).eval 1 = 6 := by
  have h : loc p.xr = 1 := by
    rw [loc,RingHom.comp_apply,(reduction_spec p.xr).unique p.rx]; exact p.x0
  have h' : loc κ = 4 := by
    rw [loc,RingHom.comp_apply,(reduction_spec κ).unique coefficients]; decide
  simp only [V,map_mul,map_add,map_pow,sp_C,sp_X,h,h',eval_mul,eval_add,eval_pow,eval_C,eval_X]
  decide

theorem jet_eq : dt p.v = p.jet * (5*(4*scale^5)*p.u^4) := by
  obtain ⟨z,hz,e⟩ := trivialized p.curve p.ry
  rw [hz.unique p.rx] at e
  have h1 := congrArg T.b e
  have h2 := congrArg T.c e
  simp only [scale,sub_eq_add_neg,pow_succ,pow_zero,show (4:T) = ⟨4,0,0⟩ by decide,
    prod,sum,minus,one,p.x0,p.branch,zero_mul,zero_add,add_zero,mul_one,one_mul] at h1 h2
  have he : (7:F) = 0 := by decide
  have hb : p.v.b = 2*p.u.b := by
    linear_combination 2*h1 - (p.v.b+6*p.u.b)*he
  rw [hb] at h2
  have hc : p.v.c = 2*(p.u.c+4)+3*p.u.b^2 := by
    linear_combination 2*h2 - (p.v.c+6*(p.u.c+4)+13*p.u.b^2)*he
  apply eq <;>
    simp only [dt,jet,val,scale,pow_succ,pow_zero,show (4:T) = ⟨4,0,0⟩ by decide,
      show (5:T) = ⟨5,0,0⟩ by decide,prod,one,p.x0,hb,hc,zero_mul,mul_zero,zero_add,add_zero,mul_one,one_mul]
  · linear_combination -14*p.u.b*he
  · linear_combination (-28*(p.u.c+4)-42*p.u.b^2)*he

theorem ωy : ρ p.L ∣ Ω p.wy - C p.jet * ρ p.V := by
  have h : Ω p.wy = C (dt p.v) := by
    change D 1*ρ (-C p.yr)-D (-C p.yr)*ρ 1 = _
    rw [D_one,zero_mul,map_one,mul_one,← zero_sub (C p.yr),D_sub,D_zero,D_C,
      (reduction_spec p.yr).unique p.ry,sub_sub_cancel]
  rw [h,L,map_sub,ρX,ρC,(reduction_spec p.xr).unique p.rx,dvd_iff_isRoot,IsRoot]
  simp only [V,map_mul,map_add,map_pow,ρC,ρX,(reduction_spec p.xr).unique p.rx,
    (reduction_spec κ).unique coefficients,eval_sub,eval_mul,eval_add,eval_pow,eval_C,eval_X,p.jet_eq]
  ring

end Fermat75.Jets.Point
end

noncomputable section
namespace Fermat75.Jets
open Polynomial

structure Packet (l : List Point) where
  s : R[X]
  v : R[X]
  x : B
  y : B
  N : T[X]
  monic : s.Monic
  deg : s.natDegree = l.length
  image : emb s = poly l
  red : sp s = (X-1)^l.length
  avoid : (sp v).eval 1 ≠ 0
  mx : up x ∈ points l
  my : up y ∈ points l
  nx : x.norm = s*s
  ny : y.norm = s*v
  dx : Ω x = 0
  dy : ρ s ∣ Ω y - N*ρ v
  small : N = 0 ∨ N.natDegree < l.length
  lead : N.coeff (l.length-1) = (l.map Point.jet).sum

theorem rd {s : R[X]} (h : s.Monic) : (ρ s).natDegree = s.natDegree :=
  h.natDegree_map _

theorem packet (l : List Point) : Nonempty (Packet l) := by
  induction l with
  | nil =>
    refine ⟨⟨1,1,1,1,0,monic_one,by simp,by simp [poly],by simp,by simp,by simp [points],
      by simp [points],by simp,by simp,?_,?_,Or.inl rfl,by simp⟩⟩
    · simp [Ω,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,D_one,D_zero]
    · simp
  | cons p l ih =>
    obtain ⟨m⟩ := ih
    have hm : p.L.Monic := monic_X_sub_C _
    have hd : p.L.natDegree = 1 := natDegree_X_sub_C _
    refine ⟨⟨p.L*m.s,p.V*m.v,p.wx*m.x,p.wy*m.y,C p.jet*ρ m.s+ρ p.L*m.N,
      hm.mul m.monic,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    · rw [hm.natDegree_mul m.monic,hd,m.deg,List.length_cons,add_comm]
    · rw [map_mul,m.image,Point.L,map_sub,emb_X,emb_C]; rfl
    · rw [map_mul,p.spL,m.red,List.length_cons,pow_succ']
    · rw [map_mul,eval_mul,p.spV]
      exact mul_ne_zero (by decide) m.avoid
    · rw [map_mul]; exact Ideal.mul_mem_mul p.memx m.mx
    · rw [map_mul]; exact Ideal.mul_mem_mul p.memy m.my
    · rw [map_mul,p.nx,m.nx]; ring
    · rw [map_mul,p.ny,m.ny]; ring
    · rw [Ω_mul,p.ωx,m.dx,zero_mul,mul_zero,zero_add]
    · obtain ⟨a,ha⟩ := p.ωy
      obtain ⟨b,hb⟩ := m.dy
      rw [Ω_mul,m.ny,p.ny,map_mul,map_mul,map_mul,map_mul]
      refine ⟨a*ρ m.v + b*ρ p.V,?_⟩
      linear_combination ρ m.s*ρ m.v*ha + ρ p.L*ρ p.V*hb
    · right
      rw [List.length_cons]
      apply Nat.lt_succ_of_le
      apply (natDegree_add_le ..).trans
      refine max_le ((natDegree_C_mul_le ..).trans (by rw [rd m.monic,m.deg])) ?_
      rcases m.small with h|h
      · simp [h]
      exact natDegree_mul_le.trans (by rw [rd hm,hd]; omega)
    · rw [List.length_cons,Nat.add_sub_cancel,coeff_add,coeff_C_mul,
        show (ρ m.s).coeff l.length = 1 by
          rw [← m.deg,← rd m.monic,coeff_natDegree]; exact m.monic.map reduction,
        mul_one,List.map_cons,List.sum_cons,← m.lead]
      congr 1
      rcases m.small with h|h
      · simp [h]
      have e := coeff_mul_add_eq_of_natDegree_le
        (show (ρ p.L).natDegree ≤ 1 by rw [rd hm,hd])
        (show m.N.natDegree ≤ l.length-1 by omega)
      rw [show 1+(l.length-1) = l.length by omega,
        show (ρ p.L).coeff 1 = 1 by rw [← hd,← rd hm,coeff_natDegree]; exact hm.map reduction,
        one_mul] at e
      exact e

theorem Packet.cop {l : List Point} (m : Packet l) : IsCoprime (ρ m.s) (ρ m.v) := by
  apply lift_coprime
  rw [m.red]
  apply IsCoprime.pow_left
  rw [← map_one (C : F →+* F[X])]
  apply (irreducible_X_sub_C (1:F)).coprime_iff_not_dvd.mpr
  rw [dvd_iff_isRoot]
  exact m.avoid

end Fermat75.Jets
end

noncomputable section
namespace Fermat75.Jets
open Polynomial Descent

variable {l : List Point} {r : Relation l} {m : Packet l}

structure Cert (m : Packet l) (r : Relation l) where
  u : R[X]
  g : B
  c : Rˣ
  i : K
  ine : i ≠ 0
  image : emb u = C i*r.u
  prim : sp u ≠ 0
  deg : u.natDegree ≤ 2
  norm : g.norm = C c.val*m.s*u^7
  divides : ∀ w z : B, up w ∈ points l → up z ∈ mum d4 r.u r.v → g ∣ w*z^7

theorem cert (m : Packet l) (r : Relation l) : Nonempty (Cert m r) := by
  have := regular
  obtain ⟨u,j,hj,hj',hprim⟩ := prim_const r.u
  have hu := hprim.resolve_right r.monic.ne_zero
  have hd := emb_deg u
  rw [hj',natDegree_C_mul hj] at hd
  obtain ⟨w,hw⟩ := r.norm
  obtain ⟨c,hc,he⟩ := Polynomial.isUnit_iff.mp w.isUnit
  rw [← he,norm_formula,mul_comm] at hw
  have hn : r.g.re ≠ 0 ∨ r.g.im ≠ 0 := by
    by_contra! hz
    exact mul_ne_zero (mt C_eq_zero.mp hc.ne_zero)
      (mul_ne_zero (poly_monic l).ne_zero (pow_ne_zero _ r.monic.ne_zero))
      (by rw [hw,hz.1,hz.2]; simp)
  obtain ⟨a,b,i,hi,ha,hb,hp⟩ := Jets.primitive _ _ hn
  let g : B := ⟨a,b⟩
  have hg : sp g.norm ≠ 0 := by
    rw [← down_norm]
    apply Cartier.norm_ne
    intro h0
    exact hp.elim (fun hh => hh (congrArg QuadraticAlgebra.re h0))
      (fun hh => hh (congrArg QuadraticAlgebra.im h0))
  have e : emb g.norm = emb (m.s*u^7) * C (i^2*c/j^7) := by
    rw [normB,map_sub,map_pow,map_mul,map_pow,emb_P,show g.re = a from rfl,
      show g.im = b from rfl,ha,hb,map_mul,m.image,map_pow,hj',mul_pow (C j),
      show (C i*r.g.re)^2 - d4*(C i*r.g.im)^2 = (C i)^2*(r.g.re^2-d4*r.g.im^2) by ring,← hw]
    rw [show poly l*((C j)^7*r.u^7)*C (i^2*c/j^7) =
      (C j)^7*C (i^2*c/j^7)*(poly l*r.u^7) by ring,
      ← map_pow C j,← map_mul,mul_div_cancel₀ _ (pow_ne_zero _ hj),map_mul,map_pow,mul_assoc]
  have hsu : sp (m.s*u^7) ≠ 0 := by
    rw [map_mul,map_pow]
    exact mul_ne_zero (m.monic.map loc).ne_zero (pow_ne_zero _ hu)
  obtain ⟨v,hv,hn'⟩ := scale_const hsu hg e
  have hgg : up g = Descent.base d4 (C i)*r.g := by
    change (⟨emb a,emb b⟩ : A) = _
    rw [ha,hb]
    apply QuadraticAlgebra.ext <;> simp [Descent.base]
  refine ⟨⟨u,g,(un hv).unit,j,hj,hj',hu,hd ▸ r.degree,by rw [hn',mul_assoc]; rfl,?_⟩⟩
  intro t z ht hz
  apply divB hg
  rw [map_mul,map_pow,hgg]
  apply ((associated_unit_mul_left _ _ (((isUnit_iff_ne_zero.mpr hi).map C).map
    (Descent.base d4))).dvd_iff_dvd_left).mpr
  exact r.divides _ hz _ ht

namespace Cert
variable (f : Cert m r)
def Aux (q : R[X]) : Prop :=
  ∃ z : B, up z ∈ mum d4 r.u r.v ∧ z.norm = f.u*q

theorem member : up (⟨f.u,0⟩ : B) ∈ mum d4 r.u r.v := by
  have e : up (⟨f.u,0⟩ : B) = Descent.base d4 (C f.i)*Descent.base d4 r.u := by
    rw [← map_mul,← f.image]
    change (⟨emb f.u,emb 0⟩ : A) = _
    rw [map_zero]; rfl
  rw [e]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

theorem self : f.Aux f.u := by
  refine ⟨⟨f.u,0⟩,f.member,?_⟩
  rw [normB]
  change f.u^2-P*0^2 = _
  ring

def c0 := C (reduction f.c.val)
def ci := C (reduction (↑f.c⁻¹ : R))

theorem inv : f.ci*f.c0 = 1 := by
  rw [ci,c0,← map_mul,← map_mul,Units.inv_mul,map_one,map_one]

/-- The complementary generator h satisfies g h = w z⁷. This supplies
a second expression for the same differential with different poles. -/
theorem other {q : R[X]} (hq : f.Aux q) (w : B) {v : R[X]}
    (hm : up w ∈ points l) (hn : w.norm = m.s*v) :
    ∃ h : B, h.norm = C (↑f.c⁻¹ : R)*v*q^7 ∧
    f.ci * Ω f.g * ρ v * ρ q^7 + f.c0 * ρ m.s * ρ f.u^7 * Ω h =
      Ω w * ρ f.u^7 * ρ q^7 := by
  obtain ⟨z,hz,hz'⟩ := hq
  obtain ⟨h,he⟩ := f.divides w z hm hz
  have hu : f.u ≠ 0 := fun e => f.prim (by rw [e,map_zero])
  have hh : h.norm = C (↑f.c⁻¹ : R)*v*q^7 := by
    have e := congrArg QuadraticAlgebra.norm he
    rw [map_mul,map_pow,map_mul,hn,hz',f.norm,mul_pow] at e
    apply mul_left_cancel₀ (mul_ne_zero m.monic.ne_zero (pow_ne_zero 7 hu))
    have hi : C (↑f.c⁻¹ : R)*C f.c.val = 1 := by rw [← map_mul,Units.inv_mul,map_one]
    linear_combination -C (↑f.c⁻¹ : R)*e - m.s*f.u^7*h.norm*hi
  refine ⟨h,hh,?_⟩
  have e := congrArg Ω he
  rw [Ω_mul,Ω_mul,Ω_pow,mul_zero,add_zero,map_pow,hz',hh,f.norm] at e
  simp only [map_mul,map_pow,ρC,mul_pow] at e
  unfold ci c0
  linear_combination -e
end Cert
end Fermat75.Jets
end

noncomputable section
namespace Fermat75.Jets.Cert
open Polynomial

variable {l : List Point} {m : Packet l} {r : Relation l} (f : Cert m r)

def E := f.ci * Ω f.g - m.N*ρ f.u^7

def den : Ideal F[X] := {
  carrier := {a | ρ m.s*ρ f.u^7 ∣ f.E*ι a^7}, add_mem' := by
    intro a b ha hb
    change _ ∣ f.E * ι (a+b)^7
    rw [map_add,add_pow_char,mul_add]
    exact dvd_add ha hb
  zero_mem' := by change _ ∣ f.E * ι 0^7; simp
  smul_mem' := by
    intro a b hb
    change _ ∣ f.E * ι (a*b)^7
    rw [map_mul,mul_pow,mul_comm (ι a^7),← mul_assoc]
    exact dvd_mul_of_dvd_left hb _ }

theorem aux_mem {q : R[X]} (h : f.Aux q) : sp q ∈ f.den := by
  change ρ m.s*ρ f.u^7 ∣ f.E*ι (sp q)^7
  rw [← ρ_pow]
  have hv (w : B) {v : R[X]} (hm : up w ∈ points l) (hn : w.norm = m.s*v)
      (hw : ρ m.s ∣ Ω w - m.N*ρ v) :
      ρ m.s*ρ f.u^7 ∣ f.E*ρ q^7*ρ v := by
    obtain ⟨a,ha⟩ := hw
    obtain ⟨b,_,hb⟩ := f.other h w hm hn
    refine ⟨a*ρ q^7 - f.c0*Ω b,?_⟩
    unfold E
    linear_combination hb + ρ f.u^7*ρ q^7*ha
  obtain ⟨a,ha⟩ := hv m.x m.mx m.nx (by rw [m.dx,zero_sub]; exact dvd_neg.mpr (dvd_mul_left ..))
  obtain ⟨b,hb⟩ := hv m.y m.my m.ny m.dy
  obtain ⟨x,y,hxy⟩ := m.cop
  refine ⟨x*a+y*b,?_⟩
  linear_combination x*ha + y*hb - f.E*ρ q^7*hxy

theorem open_chart (h : (1:F[X]) ∈ f.den) :
    ∃ d : T[X], Ω f.g = f.c0*(m.N+ρ m.s*d)*ρ f.u^7 ∧
      ∀ q, f.Aux q → ∃ b : B, b.norm = C (↑f.c⁻¹ : R)*m.s*q^7 ∧
        Ω b = -f.ci*(m.N+ρ m.s*d)*ρ q^7 := by
  change ρ m.s * ρ f.u^7 ∣ f.E * ι 1^7 at h
  rw [map_one,one_pow,mul_one] at h
  obtain ⟨d,hd⟩ := h
  unfold E at hd
  refine ⟨d,?_,?_⟩
  · linear_combination f.c0*hd - Ω f.g*f.inv
  intro q hq
  obtain ⟨b,hb,he⟩ := f.other hq m.x m.mx m.nx
  rw [m.dx,zero_mul,zero_mul] at he
  refine ⟨b,hb,?_⟩
  apply (m.monic.map reduction).isRegular.left
  apply reg_pow f.prim
  change ρ f.u^7*(ρ m.s*Ω b) = ρ f.u^7*(ρ m.s*(-f.ci*(m.N+ρ m.s*d)*ρ q^7))
  linear_combination f.ci*he - f.ci*ρ m.s*ρ q^7*hd - ρ m.s*ρ f.u^7*Ω b*f.inv

theorem finite_chart {u v a b : F[X]} {I : Ideal F[X]} (hb : IsUnit b)
    (hu : u ∈ I) (hv : v ∈ I) (ha : a ∈ I) (hn : a^2-Cartier.p*b^2 = u*v)
    (hd : derivative b = 0) : (1:F[X]) ∈ I := by
  have h : Cartier.p*b^2 ∈ I := by
    rw [show Cartier.p*b^2 = a*a-u*v by linear_combination -hn]
    exact I.sub_mem (I.mul_mem_left a ha) (I.mul_mem_left u hv)
  have h' : derivative Cartier.p*b^2 ∈ I := by
    have e := congrArg derivative hn
    simp only [sq,map_sub,derivative_mul,hd,mul_zero,zero_mul,add_zero] at e
    rw [show derivative Cartier.p*b^2 =
      a*derivative a + derivative a*a - (u*derivative v + derivative u*v) by
        linear_combination -e]
    exact I.sub_mem (I.add_mem (I.mul_mem_right _ ha) (I.mul_mem_left _ ha))
      (I.add_mem (I.mul_mem_right _ hu) (I.mul_mem_left _ hv))
  obtain ⟨x,y,he⟩ := (show IsCoprime Cartier.p (derivative Cartier.p) from by
    refine ⟨1,4*X,?_⟩
    simp only [Cartier.p,map_sub,derivative_one,derivative_mul,derivative_ofNat,derivative_X_pow,
      Nat.cast_ofNat,map_ofNat,zero_mul,zero_add]
    change 1*(1-4*X^5)+4*X*(0-4*(5*X^4)) = 1
    linear_combination -12*X^5*Cartier.sev)
  have hz := I.add_mem (I.mul_mem_left x h) (I.mul_mem_left y h')
  rw [← mul_assoc,← mul_assoc,← add_mul,he,one_mul] at hz
  exact (Ideal.eq_top_of_isUnit_mem _ hz (hb.pow 2)) ▸ (Submodule.mem_top)

end Fermat75.Jets.Cert
end

noncomputable section
namespace Fermat75.Jets
open Polynomial
variable {l : List Point} {m : Packet l} {r : Relation l}

theorem infinity (m : Packet l) (g : B) (q : R[X]) (c : Rˣ) (e : Tˣ)
    (hq : sp q ≠ 0) (hd : (sp q).natDegree = q.natDegree)
    (hn : g.norm = C c.val*m.s*q^7)
    (d : T[X]) (he : Ω g = C e.val*(m.N+ρ m.s*d)*ρ q^7) :
    (l.map Point.jet).sum = 0 := by
  rw [← m.lead]
  have hs : (ρ m.s).Monic := m.monic.map reduction
  have hs' : (ρ m.s).natDegree = l.length := (rd m.monic).trans m.deg
  have small (h : m.N + ρ m.s*d ≠ 0) : (m.N+ρ m.s*d).natDegree + 3 ≤ l.length := by
    obtain ⟨h1,h2⟩ := lc_pow hq
    obtain ⟨h3,h4⟩ := unit_lc_mul h1 h
    have he' : IsUnit (C e.val).leadingCoeff := by rw [leadingCoeff_C]; exact e.isUnit
    obtain ⟨h5,h6⟩ := unit_lc_mul he' h3
    rw [mul_assoc,mul_comm (m.N+ρ m.s*d)] at he
    have h7 := Ω_bound g (by rw [he];exact h5)
    have hn' : q ≠ 0 := fun hz => hq (by rw [hz,map_zero])
    rw [he,h6,natDegree_C,h4,h2,hd,hn,natDegree_mul
      (mul_ne_zero (mt C_eq_zero.mp c.ne_zero) m.monic.ne_zero) (pow_ne_zero _ hn'),
      natDegree_C_mul c.ne_zero,m.deg,natDegree_pow] at h7
    omega
  have dz : d = 0 := by
    by_contra hd'
    have h1 := hs.natDegree_mul' hd'
    have h0 := hs.mul_right_ne_zero hd'
    have h2 : (m.N+ρ m.s*d).natDegree = (ρ m.s*d).natDegree ∧ m.N+ρ m.s*d ≠ 0 := by
      rcases m.small with e|e
      · rw [e,zero_add]; exact ⟨rfl,h0⟩
      have he' : m.N.natDegree < (ρ m.s*d).natDegree := by omega
      have h3 := natDegree_add_eq_right_of_natDegree_lt he'
      exact ⟨h3,fun h => by rw [h,natDegree_zero] at h3;omega⟩
    have h3 := small h2.2
    have h4 := h2.1
    omega
  rw [dz,mul_zero,add_zero] at small
  by_cases h : m.N = 0
  · simp [h]
  exact coeff_eq_zero_of_natDegree_lt (by have := small h;omega)

theorem jet_sum (l : List Point) (h : (l.map Point.jet).sum = 0) :
    (l.map Point.val).sum = 0 := by
  have he (l : List Point) : (l.map Point.jet).sum =
      ⟨0,5*(l.map Point.val).sum.1,5*(l.map Point.val).sum.2⟩ := by
    induction l with
    | nil => simp [zero]
    | cons p l ih =>
      simp only [List.map_cons,List.sum_cons,ih,Point.jet,Prod.fst_add,Prod.snd_add,
        sum,zero_add,mul_add]
  rw [he] at h
  have h1 := congrArg T.b h
  have h2 := congrArg T.c h
  exact Prod.ext ((mul_eq_zero.mp h1).resolve_left (by decide))
    ((mul_eq_zero.mp h2).resolve_left (by decide))

theorem Cert.finish (f : Cert m r) (h : (1 : F[X]) ∈ f.den)
    (cover : (sp f.u).natDegree = f.u.natDegree ∨
      ∃ q, f.Aux q ∧ sp q ≠ 0 ∧ (sp q).natDegree = q.natDegree) :
    (l.map Point.val).sum = 0 := by
  apply jet_sum
  obtain ⟨d,hd,hb⟩ := f.open_chart h
  rcases cover with h|⟨q,hq,hne,he⟩
  · exact infinity m f.g f.u f.c (Units.map reduction.toMonoidHom f.c)
      f.prim h f.norm d hd
  obtain ⟨b,hb,he'⟩ := hb q hq
  apply infinity m b q f.c⁻¹ (-(Units.map reduction.toMonoidHom f.c⁻¹)) hne he hb d
  rw [Units.val_neg,map_neg]; exact he'

end Fermat75.Jets
end

noncomputable section
namespace Fermat75.Jets
open Polynomial Descent
namespace Cert
variable {l : List Point} {m : Packet l} {r : Relation l} (f : Cert m r)

structure Data where
  a : R[X]
  b : R
  q : R[X]
  prim : sp a ≠ 0 ∨ loc b ≠ 0
  deg : a.natDegree ≤ f.u.natDegree+1
  drop : a.coeff (sp f.u).natDegree = 0
  drop' : a.coeff ((sp f.u).natDegree+1) = 0
  mem : up (⟨a,C b⟩ : B) ∈ mum d4 r.u r.v
  norm : a^2-P*C b^2 = f.u*q

theorem data (hd : f.u.natDegree ≠ 0) : Nonempty f.Data := by
  have he := emb_deg f.u
  rw [f.image,natDegree_C_mul f.ine] at he
  let w := r.v % r.u
  have hw : w.natDegree ≤ 1 := by
    have hh : w.natDegree < r.u.natDegree := natDegree_mod_lt _ (by omega)
    have := r.degree
    omega
  obtain ⟨v,hv,hvw,h1,h2⟩ := pivotAll f.u f.prim w hw
  have hdv : r.u ∣ v-r.v := by
    have h0 : r.u ∣ r.v-w := ⟨r.v/r.u,by
      unfold w; linear_combination -(EuclideanDomain.mod_add_div r.v r.u)⟩
    have hf : r.u ∣ emb f.u := by rw [f.image]; exact dvd_mul_left ..
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (hf.trans hvw) h0
  obtain ⟨a,b,hbn,hav,hab⟩ := prim_pair v
  have hb0 : b.val ≠ 0 := fun e => hbn (Subtype.ext e)
  have deg3 := emb_deg a
  rw [hav,natDegree_C_mul hb0] at deg3
  have hn : f.u ∣ a^2-P*C b^2 := by
    apply gauss f.prim
    rw [map_sub,map_pow,map_mul,map_pow,emb_P,emb_C,hav,f.image,
      ((associated_unit_mul_left r.u _ ((isUnit_iff_ne_zero.mpr f.ine).map C)).dvd_iff_dvd_left),
      show (C b.val*v)^2-d4*(C b.val)^2 = C b.val^2*((v-r.v)*(v+r.v)-(d4-r.v^2)) by ring]
    exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left hdv _) r.dvd) _
  obtain ⟨q,hq⟩ := hn
  refine ⟨⟨a,b,q,hab,by omega,?_,?_,?_,hq⟩⟩
  · apply Subtype.ext
    change (a.coeff _).val = (0:K)
    rw [← emb_coeff,hav,coeff_C_mul,h1,mul_zero]
  · apply Subtype.ext
    change (a.coeff _).val = (0:K)
    rw [← emb_coeff,hav,coeff_C_mul,h2,mul_zero]
  · have hm : Descent.base d4 v + Y d4 ∈ mum d4 r.u r.v := by
      rw [← mum_congr r.u v r.v hdv]
      exact Ideal.subset_span (by simp)
    have e : up ⟨a,C b⟩ = Descent.base d4 (C b.val)*(Descent.base d4 v + Y d4) := by
      change (⟨emb a,emb (C b)⟩ : A) = _
      rw [hav,emb_C]
      apply QuadraticAlgebra.ext <;> simp [Descent.base,Y]
    rw [e]; exact Ideal.mul_mem_left _ _ hm

namespace Data
variable {f : Cert m r} (z : Data f)

theorem aux : f.Aux z.q := ⟨⟨z.a,C z.b⟩,z.mem,by rw [normB]; exact z.norm⟩

theorem plus : f.Aux (z.q+2*z.a+f.u) := by
  refine ⟨(⟨z.a,C z.b⟩ : B) + ⟨f.u,0⟩,?_,?_⟩
  · rw [map_add]; exact Ideal.add_mem _ z.mem f.member
  rw [normB]
  change (z.a+f.u)^2 - P*(C z.b+0)^2 = _
  linear_combination z.norm

theorem norm0 : (sp z.a)^2-Cartier.p*(C (loc z.b))^2 = sp f.u*sp z.q := by
  have h := congrArg sp z.norm
  rw [map_sub,map_pow,map_mul,map_pow,sp_P,sp_C,map_mul] at h
  exact h

theorem good (hb : loc z.b ≠ 0) : (1 : F[X]) ∈ f.den := by
  have hu := f.aux_mem f.self
  have hq := f.aux_mem z.aux
  have hp := f.aux_mem z.plus
  rw [map_add,map_add,map_mul,map_ofNat] at hp
  have ha := f.den.sub_mem (f.den.sub_mem hp hu) hq
  rw [add_sub_cancel_right,add_sub_cancel_left] at ha
  have hx := f.den.mul_mem_left 4 ha
  rw [show (4:F[X])*(2*sp z.a) = sp z.a by linear_combination sp z.a*Cartier.sev] at hx
  exact finite_chart ((isUnit_iff_ne_zero.mpr hb).map C) hu hq hx z.norm0 derivative_C

end Data
end Cert
end Fermat75.Jets
end

noncomputable section
namespace Fermat75.Jets
open Polynomial

theorem unit_mem {I : Ideal F[X]} {a : F[X]} (ha : a ≠ 0) (hd : a.natDegree = 0)
    (h : a ∈ I) : (1 : F[X]) ∈ I := by
  obtain ⟨x,hx⟩ := natDegree_eq_zero.mp hd
  rw [← hx] at h ha
  have he : IsUnit (C x) := (isUnit_iff_ne_zero.mpr (fun e => ha (by rw [e,map_zero]))).map C
  rw [Ideal.eq_top_of_isUnit_mem I h he]
  exact Submodule.mem_top

namespace Cert.Data
variable {l : List Point} {m : Packet l} {r : Relation l} {f : Cert m r} (z : Data f)

theorem qdeg (hn : f.u.natDegree ≠ 0) : z.q.natDegree ≤ 4 := by
  by_cases h : z.q = 0
  · simp [h]
  have hu : f.u ≠ 0 := fun e => f.prim (by rw [e,map_zero])
  have hd := f.deg
  have hd' := z.deg
  have hp : P.natDegree ≤ 5 := by unfold P; compute_degree!
  have h1 : (z.a^2-P*C z.b^2).natDegree ≤ f.u.natDegree+4 := by
    apply (natDegree_sub_le ..).trans
    apply max_le
    · rw [natDegree_pow]; omega
    · apply natDegree_mul_le.trans
      rw [natDegree_pow,natDegree_C,mul_zero,add_zero]
      omega
  rw [z.norm,natDegree_mul hu h] at h1
  omega

include z in
theorem solve (hd : f.u.natDegree ≠ 0) : (l.map Point.val).sum = 0 := by
  have hu := f.aux_mem f.self
  have hq := f.aux_mem z.aux
  have h1 := f.deg
  have h2 := sp_deg f.u
  have h3 := z.qdeg hd
  have h4 := sp_deg z.q
  have h5 := z.norm0
  by_cases hb : loc z.b = 0
  · rw [hb,map_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at h5
    have ha := z.prim.resolve_right (not_not.mpr hb)
    have hn : sp z.q ≠ 0 := fun e => pow_ne_zero 2 ha (by rw [h5,e,mul_zero])
    have h6 := congrArg natDegree h5
    rw [natDegree_pow,natDegree_mul f.prim hn] at h6
    have h7 : (sp z.a).natDegree ≠ (sp f.u).natDegree := by
      intro e
      exact leadingCoeff_ne_zero.mpr ha (by rw [← coeff_natDegree,e,sp_coeff,z.drop,map_zero])
    have h8 : (sp z.a).natDegree ≠ (sp f.u).natDegree+1 := by
      intro e
      exact leadingCoeff_ne_zero.mpr ha (by rw [← coeff_natDegree,e,sp_coeff,z.drop',map_zero])
    by_cases h0 : (sp f.u).natDegree = 0
    · exact f.finish (unit_mem f.prim h0 hu) (Or.inr ⟨z.q,z.aux,hn,by omega⟩)
    exact f.finish (unit_mem hn (by omega) hq) (Or.inl (by omega))
  apply f.finish (z.good hb)
  by_cases e : (sp f.u).natDegree = f.u.natDegree
  · exact Or.inl e
  have hc : C (loc z.b) ≠ 0 := mt C_eq_zero.mp hb
  have h6 : (Cartier.p*C (loc z.b)^2).natDegree = 5 := by
    rw [natDegree_mul Cartier.p_ne (pow_ne_zero _ hc),Cartier.degree_p,natDegree_pow,natDegree_C]
  have h7 : 5 ≤ (sp f.u*sp z.q).natDegree := by
    rw [← h5]
    have := natDegree_pow (sp z.a) 2
    rcases lt_or_ge ((sp z.a)^2).natDegree 5 with h|h
    · rw [natDegree_sub_eq_right_of_natDegree_lt (by omega)];omega
    rw [natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
  have h8 := h7.trans natDegree_mul_le
  exact Or.inr ⟨z.q,z.aux,fun h => by rw [h,natDegree_zero] at h8;omega,by omega⟩

end Cert.Data

theorem zero_sum (l : List Point) (q : Jac d4) (h : (l.map Point.cls).sum + (7:ℕ) • q = 0) :
    (l.map Point.val).sum = 0 := by
  obtain ⟨r,_⟩ := relation l q h
  obtain ⟨m⟩ := packet l
  obtain ⟨f⟩ := cert m r
  by_cases hd : f.u.natDegree = 0
  · have h0 := sp_deg f.u
    exact f.finish (unit_mem f.prim (by omega) (f.aux_mem f.self)) (Or.inl (by omega))
  obtain ⟨z⟩ := f.data hd
  exact z.solve hd
end Fermat75.Jets
end

/- Adapted from the local Anon16Fermat7p11 team draft Part10LocalD4. -/

noncomputable section
namespace Fermat75

def baseD4 := abel d4 1 (-(6*t^2+4*t-13))

/-- Reduce modulo (t-2)^3, trivialize the unit coefficient by a fifth
root and use the first two infinitesimal coordinates of the Abel map. -/
theorem jetCharacters :
    ∃ L M : Jac d4 →+ ZMod 7, L baseD4 = 0 ∧ M baseD4 ≠ 0 ∧
      ∀ X Y : K, OnD4 X Y → Jet Y → L (abel d4 X Y) ≠ 0 := by
  obtain ⟨χ,hχ⟩ := Jets.extend Jets.Point.cls Jets.Point.val Jets.zero_sum
  have hb : χ baseD4 = (0,1) := (hχ Jets.base).trans Jets.base_val
  refine ⟨(AddMonoidHom.fst _ _).comp χ,(AddMonoidHom.snd _ _).comp χ,?_,?_,?_⟩
  · exact congrArg Prod.fst hb
  · exact (congrArg Prod.snd hb).trans_ne one_ne_zero
  intro x y h hj
  obtain ⟨p,hp,hv⟩ := Jets.point h hj
  rw [← hp]
  exact (congrArg Prod.fst (hχ p)).trans_ne hv

theorem seven_of_character {G : Type} [AddCommGroup G] (L : G →+ ZMod 7)
    {P Q : G} {a b : ℤ} (hP : L P ≠ 0) (hQ : L Q = 0)
    (h : a • P + b • Q = 0) : (7 : ℤ) ∣ a := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have he := congrArg L h
  rw [map_add, map_zsmul, map_zsmul, hQ, smul_zero, add_zero, map_zero, zsmul_eq_mul] at he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ((mul_eq_zero.mp he).resolve_right hP)

theorem jetIndependent {X Y : K} (h : OnD4 X Y) (hj : Jet Y)
    {a b : ℤ} (hab : a • abel d4 X Y + b • baseD4 = 0) :
    (7 : ℤ) ∣ a ∧ (7 : ℤ) ∣ b := by
  obtain ⟨L,M,hL,hM,hX⟩ := jetCharacters
  have ha := seven_of_character L (hX X Y h hj) hL hab
  have he := congrArg M hab
  rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul,
    (ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mpr ha, zero_mul, zero_add, map_zero] at he
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨ha, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ((mul_eq_zero.mp he).resolve_right hM)⟩

theorem d4_exclude {X Y : K} (h : OnD4 X Y) (hj : Jet Y)
    (hd : Dependent (abel d4 X Y) baseD4) : False := by
  obtain ⟨a, b, hab, he⟩ := hd
  induction hn : a.natAbs + b.natAbs using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := jetIndependent h hj he
    have hsmall : u.natAbs + v.natAbs < n := by
      simp only [Int.natAbs_mul, show (7 : ℤ).natAbs = 7 by rfl] at hn
      omega
    have he' : u • abel d4 X Y + v • baseD4 = 0 := by
      apply d4_no_seven
      rw [smul_add, ← mul_smul, ← mul_smul]
      exact he
    exact ih _ hsmall u v (by omega) he' rfl

end Fermat75
end
