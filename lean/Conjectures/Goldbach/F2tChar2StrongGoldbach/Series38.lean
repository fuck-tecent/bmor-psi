import Conjectures.Goldbach.F2tChar2StrongGoldbach.Part27a3ALocalPhaseAnd3StepFq
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series02
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series05
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series10
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series12
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series15
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series35
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.NumberTheory.GaussSum

-- Adapted for this bundle from SuperPolyChar2.Part48bPrimitiveOrthogonality. See entry for licenses and changes.
section Part48bPrimitiveOrthogonality
namespace SuperPolyChar2.Part48b

open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part47c Part47e Part32a
open scoped Classical ComplexConjugate

variable {K : Type*} [Field K]
noncomputable local instance localFinite38x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
noncomputable local instance localFinite38x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i


set_option maxHeartbeats 4000000 in
def Primitive {m : K[X]} (χ : PolynomialCharacter m) : Prop :=
  ∀ d : K[X], d ∣ m → ¬ m ∣ d → ∃ a : K[X], IsCoprime a m ∧ d ∣ a-1 ∧ χ.value a ≠ 1

set_option maxHeartbeats 4000000 in
theorem primitive_separation {m n : K[X]} (hm : m.Monic) (hn : n.Monic)
    (hd : m.natDegree=n.natDegree) (hne : m≠n) (χ : PolynomialCharacter m)
    (prim : Primitive χ) (ψ : PolynomialCharacter n) :
    ∃ w : K[X], IsCoprime w (m*n) ∧ χ.value w ≠ 1 ∧ ψ.value w = 1 := by
  have nd : ¬m∣gcd m n := fun h => hne
    (eq_of_monic_of_dvd_of_natDegree_le hm hn (h.trans (gcd_dvd_right ..)) hd.ge).symm
  obtain ⟨a,ha,ht,hv⟩ := prim (gcd m n) (gcd_dvd_left ..) nd
  obtain ⟨s,v,bez⟩ := (gcd_dvd_iff_exists m n).mp ht
  let w := 1+n*v
  have wm : m ∣ w-a := ⟨-s, by dsimp [w]; linear_combination -bez⟩
  have wn : n ∣ w-1 := ⟨v,by dsimp [w];ring⟩
  have cm := χ.periodic w a wm
  have cn := ψ.periodic w 1 wn
  rw [map_one] at cn
  have nz {D : K[X]} (c : PolynomialCharacter D) {x} (h : c.value x≠0) : IsCoprime x D := by
    by_contra h'
    have z := c.norm_eq x
    rw [ite_eq_right h',norm_eq_zero] at z
    exact h z
  have anum : χ.value a≠0 := norm_ne_zero_iff.mp (by rw [χ.norm_eq,ite_eq_left ha];norm_num)
  exact ⟨w,IsCoprime.mul_right_iff.mpr ⟨nz χ (cm ▸ anum), nz ψ (cn ▸ one_ne_zero)⟩,cm ▸ hv,cn⟩

variable [Fintype K]

set_option maxHeartbeats 4000000 in
theorem complete_sum {V : Type*} [AddCommMonoid V] {m : K[X]} (hm : m.Monic)
    (g : K[X]→V) (periodic : ∀ u v, m∣u-v → g u=g v)
    {N : ℕ} (hd : m.natDegree≤ N) {a : K[X]} (cop : IsCoprime m a) (b : K[X]) :
    (∑ F : MonicDegK K N, g (a*F.1+b)) =
      (qK K^(N-m.natDegree)) • ∑ x : degreeLT K m.natDegree, g x.1 := by
  classical
  let res (F : MonicDegK K N) : degreeLT K m.natDegree :=
    ⟨(a*F.1+b)%ₘm,modByMonic_mem_degreeLTK hm _⟩
  rw [←sum_fiberwise_of_maps_to (t:=univ) (g:=res) (fun _ _=> mem_univ _),Finset.smul_sum]
  apply sum_congr rfl
  intro x _
  have equiv (F : MonicDegK K N) : res F=x ↔ m∣(a*F.1+b)-x.1 := by
    rw [←modByMonic_eq_zero_iff_dvd hm,sub_modByMonic,modByMonic_eq_self_of_mem_degreeLTK hm x.2,sub_eq_zero]
    exact Subtype.ext_iff
  have mult : (univ.filter (fun F => res F=x)).card=qK K^(N-m.natDegree) := by
    convert Part34.card_monicDegK_ap_dvd_eq (w':=b-x.1) hm cop hd using 2
    ext F
    simp only [mem_filter,mem_univ,true_and,equiv,add_sub_assoc]
  rw [←mult,←sum_const]
  apply sum_congr rfl
  intro F hF
  exact periodic _ _ ((equiv F).mp (mem_filter.mp hF).2)

set_option maxHeartbeats 4000000 in
private theorem mixed_sum_zero {m n : K[X]} (hm : m.Monic) (hn : n.Monic)
    (χ : PolynomialCharacter m) (ψ : PolynomialCharacter n) {w : K[X]}
    (cop : IsCoprime w (m*n)) (neq : χ.value w*conj (ψ.value w) ≠ 1)
    {N : ℕ} (hN : m.natDegree+n.natDegree≤ N) (b : K[X]) :
    ∑ F : MonicDegK K N, χ.value (F.1+b)*conj (ψ.value (F.1+b)) = 0 := by
  let g (f : K[X]) := χ.value f*conj (ψ.value f)
  have per (u v : K[X]) (h : m*n∣u-v) : g u=g v := by
    dsimp only [g];rw [χ.periodic u v ((dvd_mul_right ..).trans h),
      ψ.periodic u v ((dvd_mul_left ..).trans h)]
  have deg : (m*n).natDegree≤ N := by rwa [hm.natDegree_mul hn]
  have e := (complete_sum (hm.mul hn) g per deg cop.symm (w*b)).trans
    (complete_sum (hm.mul hn) g per deg isCoprime_one_right b).symm
  simp only [one_mul,←mul_add,map_mul,g] at e
  have z : (χ.value w * conj (ψ.value w)) *
      (∑ F : MonicDegK K N, χ.value (F.1+b)*conj (ψ.value (F.1+b))) =
      ∑ F : MonicDegK K N, χ.value (F.1+b)*conj (ψ.value (F.1+b)) := by
    rw [mul_sum]
    exact (sum_congr rfl fun _ _=> by ring).trans e
  exact (mul_eq_zero.mp (show (χ.value w*conj (ψ.value w)-1)*_ = 0 by linear_combination z)).resolve_left
    (sub_ne_zero.mpr neq)

set_option maxHeartbeats 4000000 in
theorem distinct_moduli_orthogonal {m n : K[X]} (hm : m.Monic) (hn : n.Monic)
    (hd : m.natDegree=n.natDegree) (hne : m≠n) (χ : PolynomialCharacter m)
    (prim : Primitive χ) (ψ : PolynomialCharacter n)
    {N : ℕ} (hN : 2*m.natDegree≤ N) (b : K[X]) :
    ∑ F : MonicDegK K N, χ.value (F.1+b)*conj (ψ.value (F.1+b)) = 0 := by
  obtain ⟨w,hw,hχ,hψ⟩ := primitive_separation hm hn hd hne χ prim ψ
  apply mixed_sum_zero hm hn χ ψ hw _ (by omega) b
  simpa only [hψ,map_one,mul_one] using hχ

set_option maxHeartbeats 4000000 in
theorem same_modulus_orthogonal {m : K[X]} (hm : m.Monic)
    (χ ψ : PolynomialCharacter m) (hne : χ≠ψ)
    {N : ℕ} (hN : 2*m.natDegree≤ N) (b : K[X]) :
    ∑ F : MonicDegK K N, χ.value (F.1+b)*conj (ψ.value (F.1+b)) = 0 := by
  obtain ⟨w,hw⟩ : ∃ w,χ.value w ≠ ψ.value w := by
    by_contra! eq
    apply hne
    cases χ;cases ψ; congr 1; exact MonoidHom.ext eq
  have cop : IsCoprime w m := by
    by_contra h
    have a := χ.norm_eq w
    have c := ψ.norm_eq w
    simp only [ite_eq_right h,norm_eq_zero] at a c
    exact hw (a.trans c.symm)
  have unitNorm : ‖ψ.value w‖=1 := by rw [ψ.norm_eq,ite_eq_left cop]
  apply mixed_sum_zero hm hm χ ψ (IsCoprime.mul_right_iff.mpr ⟨cop,cop⟩) _ (by omega) b
  intro eq
  apply hw
  have mul : conj (ψ.value w)*ψ.value w = 1 := by rw [Complex.conj_mul',unitNorm];norm_num
  calc _ = χ.value w * (conj (ψ.value w)*ψ.value w) := by rw [mul,mul_one]
       _ = _ := by rw [←mul_assoc,eq,one_mul]

end SuperPolyChar2.Part48b

end Part48bPrimitiveOrthogonality

-- Adapted for this bundle from SuperPolyChar2.Part53FiniteGaussSupport. See entry for licenses and changes.
section Part53FiniteGaussSupport
namespace SuperPolyChar2.Part53FiniteGaussSupport
open Polynomial Finset Part47c Part48b
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
private def rep {m : K[X]} (x : AdjoinRoot m) : K[X] :=
  Classical.choose (AdjoinRoot.mk_surjective x)
set_option maxHeartbeats 4000000 in
private theorem rep_mk {m : K[X]} (x : AdjoinRoot m) : AdjoinRoot.mk m (rep x)=x :=
  Classical.choose_spec (AdjoinRoot.mk_surjective x)

set_option maxHeartbeats 4000000 in
def val {m : K[X]} (chi : PolynomialCharacter m) (x : AdjoinRoot m) : ℂ := chi.value (rep x)

set_option maxHeartbeats 4000000 in
@[simp] theorem val_mk {m : K[X]} (chi : PolynomialCharacter m) (a : K[X]) :
    val chi (AdjoinRoot.mk m a)=chi.value a :=
  chi.periodic _ _ (AdjoinRoot.mk_eq_mk.mp (rep_mk _))

set_option maxHeartbeats 4000000 in
def residueCharacter {m : K[X]} (chi : PolynomialCharacter m) : AdjoinRoot m →* ℂ where
  toFun := val chi
  map_one' := by rw [←map_one (AdjoinRoot.mk m),val_mk,map_one]
  map_mul' x y := by
    obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨b,rfl⟩ := AdjoinRoot.mk_surjective y
    rw [←map_mul,val_mk,val_mk,val_mk,map_mul]

set_option maxHeartbeats 4000000 in
theorem primitive_stabilizer {m : K[X]} (hm : m.Monic)
    (chi : PolynomialCharacter m) (prim : Primitive chi) {x : AdjoinRoot m}
    (nx : ¬IsUnit x) :
    ∃ e : (AdjoinRoot m)ˣ, x*(e:AdjoinRoot m)=x ∧ residueCharacter chi e≠1 := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  have cop : ¬IsCoprime a m := fun h => nx ((Part46l4.unit_mk_iff m a).mpr h)
  have H : ∃ p : K[X], Irreducible p ∧ p∣a ∧ p∣m := by
    by_contra! no
    apply cop
    apply isCoprime_of_irreducible_dvd (fun e => hm.ne_zero e.2)
    exact no
  obtain ⟨p,pi,⟨u,au⟩,⟨d,md⟩⟩ := H
  have dn : d≠0 := fun z => hm.ne_zero (by rw [md,z,mul_zero])
  have dlt : d.natDegree< m.natDegree := by
    rw [md,natDegree_mul pi.ne_zero dn]
    have pp := pi.natDegree_pos
    omega
  obtain ⟨w,wc,⟨j,wj⟩,wn⟩ := prim d (dvd_iff_exists_eq_mul_left.mpr ⟨p,md⟩)
    (fun h => (not_le.mpr dlt) (natDegree_le_of_dvd h dn))
  have wu := (Part46l4.unit_mk_iff m w).mpr wc
  refine ⟨wu.unit,?_ ,?_⟩
  · rw [wu.unit_spec,←map_mul,AdjoinRoot.mk_eq_mk]
    refine ⟨u*j,?_⟩
    calc
      a*w-a=a*(w-1) := by ring
      _=m*(u*j) := by rw [au,wj,md]; ring
  · change val chi (wu.unit:AdjoinRoot m)≠1
    rw [wu.unit_spec,val_mk]
    exact wn

section Fourier
variable {R : Type*} [CommRing R] [Fintype R]

set_option maxHeartbeats 4000000 in
def transform (f : R →* ℂ) (psi : R→ℂ) (x : R) : ℂ := ∑ y,f y*psi (x*y)

set_option maxHeartbeats 4000000 in
theorem unit_reindex (f : R →* ℂ) (psi : R→ℂ) (x : R) (u : Rˣ) :
    f (u:R) * transform f psi (x*u)=transform f psi x := by
  unfold transform
  rw [mul_sum]
  let e := Units.mulLeft u
  trans (∑ y,f (e y)*psi (x*(e y)))
  · apply sum_congr rfl
    intro y _
    change f (u:R)*(f y*psi ((x*u)*y))=f ((u:R)*y)*psi (x*((u:R)*y))
    rw [map_mul,mul_assoc x]
    ring
  · exact Fintype.sum_equiv e _ _ (fun _ => rfl)

set_option maxHeartbeats 4000000 in
theorem transform_vanish (f : R →* ℂ) (psi : R→ℂ) {x : R} (u : Rˣ)
    (fix : x*(u:R)=x) (nontriv : f (u:R)≠1) : transform f psi x=0 := by
  have r := unit_reindex f psi x u
  rw [fix] at r
  have H : (f (u:R)-1)*transform f psi x=0 := by rw [sub_mul,one_mul,r,sub_self]
  exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr nontriv)

end Fourier

set_option maxHeartbeats 4000000 in
theorem primitive_transform_support {m : K[X]} [Fintype (AdjoinRoot m)] (hm : m.Monic)
    (chi : PolynomialCharacter m) (prim : Primitive chi) (psi : AdjoinRoot m→ℂ)
    {x : AdjoinRoot m} (nx : ¬IsUnit x) :
    transform (residueCharacter chi) psi x=0 := by
  obtain ⟨u,E,H⟩ := primitive_stabilizer hm chi prim nx
  exact transform_vanish _ _ u E H

end
end SuperPolyChar2.Part53FiniteGaussSupport

end Part53FiniteGaussSupport

-- Adapted for this bundle from SuperPolyChar2.Part53FiniteGaussMass. See entry for licenses and changes.
section Part53FiniteGaussMass
namespace SuperPolyChar2.Part53FiniteGaussMass
open Polynomial Finset Part47c Part48b Part53FiniteGaussSupport
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
private theorem raw_parseval {I X : Type*} [Fintype I] [Fintype X]
    (w : I→X→ℝ) (f : X→ℂ) (C : ℝ)
    (orth : ∀ x y,(∑ i,w i x*w i y)=if x=y then C else 0) :
    (∑ i,‖∑ x,f x*(w i x:ℂ)‖^2)=C*∑ x,‖f x‖^2 := by
  have re (i : I) : (∑ x,f x*(w i x:ℂ)).re=∑ x,(f x).re*w i x := by
    simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have im (i : I) : (∑ x,f x*(w i x:ℂ)).im=∑ x,(f x).im*w i x := by
    simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
  simp_rw [Complex.sq_norm,Complex.normSq_apply,re,im,←pow_two]
  rw [sum_add_distrib,Part53HayesParseval.real_parseval w (fun x => (f x).re) C orth,
    Part53HayesParseval.real_parseval w (fun x => (f x).im) C orth,←mul_add,←sum_add_distrib]

variable {R : Type*} [CommRing R] [Fintype R]

set_option maxHeartbeats 4000000 in
theorem sign_orth (two : (2:R)=0) (psi : R→ℝ) (p0 : psi 0=1) (add : ∀ x y,psi (x+y)=psi x*psi y)
    (detect : ∀ x≠0, ∃ z,psi (z*x)= -1) (x y : R) :
    (∑ i,psi (i*x)*psi (i*y))=if x=y then (Fintype.card R:ℝ) else 0 := by
  classical
  simp_rw [←add,←mul_add]
  by_cases h : x=y
  · subst y
    have hz : x+x=0 := by
      rw [←two_mul,two,zero_mul]
    simp [hz,p0]
  · rw [ite_eq_right h]
    have nz : x+y≠0 := by
      intro xy
      have yy : y+y=0 := by
          rw [←two_mul,two,zero_mul]
      exact h (by calc
        x = x+(y+y) := by rw [yy,add_zero]
        _ = (x+y)+y := by rw [add_assoc]
        _ = y := by simp [xy])
    obtain ⟨z,hz⟩ := detect (x+y) nz
    have E : (∑ i,psi ((i+z)*(x+y)))=∑ i,psi (i*(x+y)) :=
      Fintype.sum_equiv (Equiv.addRight z) _ _ (fun _ => rfl)
    simp only [add_mul,add,hz,mul_neg,mul_one,sum_neg_distrib] at E
    linarith only [E]

variable {K : Type*} [Field K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem primitive_fourth_mass {m : K[X]} [Fintype (AdjoinRoot m)] (hm : m.Monic)
    (chi : PolynomialCharacter m) (prim : Primitive chi) (psi : AdjoinRoot m→ℝ)
    (p0 : psi 0=1) (add : ∀ x y,psi (x+y)=psi x*psi y)
    (detect : ∀ x≠0,∃ z,psi (z*x)= -1) :
    let phi := ((univ : Finset (AdjoinRoot m)).filter IsUnit).card
    (∑ x,‖transform (residueCharacter chi) (fun u => (psi u:ℂ)) x/(phi:ℂ)‖^4)
      = (Fintype.card (AdjoinRoot m):ℝ)^2/(phi:ℝ)^3 := by
  classical
  intro phi
  let g := transform (residueCharacter chi) (fun u => (psi u:ℂ))
  have phip : 0< phi := card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,isUnit_one⟩⟩
  have phir : (0:ℝ)< phi := by exact_mod_cast phip
  have input (x : AdjoinRoot m) : ‖residueCharacter chi x‖=if IsUnit x then 1 else 0 := by
    obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
    change ‖val chi (AdjoinRoot.mk m a)‖=_
    rw [val_mk,chi.norm_eq]
    by_cases h : IsCoprime a m
    · rw [ite_eq_left h,ite_eq_left ((Part46l4.unit_mk_iff m a).mpr h)]
    · rw [ite_eq_right h,ite_eq_right (fun hh => h ((Part46l4.unit_mk_iff m a).mp hh))]
  have flat (x : AdjoinRoot m) : ‖g x‖ = if IsUnit x then ‖g 1‖ else 0 := by
    by_cases hx : IsUnit x
    · have E := unit_reindex (residueCharacter chi) (fun u => (psi u:ℂ)) 1 hx.unit
      simp only [one_mul,hx.unit_spec] at E
      have eq := congrArg norm E
      change ‖residueCharacter chi x*g x‖=‖g 1‖ at eq
      rw [ite_eq_left hx]
      simpa only [norm_mul,input,ite_eq_left hx,one_mul] using eq
    · have E := primitive_transform_support hm chi prim (fun u => (psi u:ℂ)) hx
      change g x=0 at E
      rw [E,norm_zero,ite_eq_right hx]
  have scale (n : ℕ) (hn : n≠0) :
      (∑ x : AdjoinRoot m,‖g x‖^n)=(phi:ℝ)*‖g 1‖^n := by
    rw [sum_congr rfl (fun x _ => congrArg (fun t : ℝ => t^n) (flat x))]
    simp only [ite_pow,zero_pow hn]
    rw [←sum_filter]
    rw [sum_const,nsmul_eq_mul]
  have inp : (∑ x : AdjoinRoot m,‖residueCharacter chi x‖^2)=(phi:ℝ) := by
    simp_rw [input,ite_pow,one_pow,zero_pow (by decide : (2:ℕ)≠0)]
    exact sum_boole IsUnit _
  have two : (2:AdjoinRoot m)=0 := by
    change (↑(2:ℕ):AdjoinRoot m)=0
    rw [←map_natCast (AdjoinRoot.of m) 2,CharP.cast_eq_zero K 2,map_zero]
  have E := raw_parseval (fun i x : AdjoinRoot m => psi (i*x))
    (fun x => residueCharacter chi x) (Fintype.card (AdjoinRoot m):ℝ) (sign_orth two psi p0 add detect)
  change (∑ x : AdjoinRoot m,‖g x‖^2)=_ at E
  rw [inp,scale 2 (by decide),mul_comm (Fintype.card (AdjoinRoot m):ℝ)] at E
  have N : ‖g 1‖^2=(Fintype.card (AdjoinRoot m):ℝ) := mul_left_cancel₀ phir.ne' E
  change (∑ x : AdjoinRoot m,‖g x/(phi:ℂ)‖^4)=_
  simp only [norm_div,Complex.norm_natCast,div_pow,←sum_div]
  rw [scale 4 (by decide),show ‖g 1‖^4=(‖g 1‖^2)^2 by ring,N]
  field_simp

end
end SuperPolyChar2.Part53FiniteGaussMass

end Part53FiniteGaussMass

-- Adapted for this bundle from SuperPolyChar2.Part53FiniteGaussBinary. See entry for licenses and changes.
section Part53FiniteGaussBinary
namespace SuperPolyChar2.Part53FiniteGaussBinary
open Polynomial Finset Part47c Part48b Part42c Part53FiniteGaussSupport
open GoldbachF2tExp2CorrAux.Part27a1 Char2Chowla.Part25d1
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000 in
abbrev F := ZMod 2
local instance dFinite (d : ℕ) : Fintype (degreeLT F d) := fintypeDegreeLTK F d

set_option maxHeartbeats 4000000 in
private def repr {m : F[X]} (x : AdjoinRoot m) : F[X] :=
  Classical.choose (AdjoinRoot.mk_surjective x)
set_option maxHeartbeats 4000000 in
private theorem repr_eq {m : F[X]} (x : AdjoinRoot m) : AdjoinRoot.mk m (repr x)=x :=
  Classical.choose_spec (AdjoinRoot.mk_surjective x)

set_option maxHeartbeats 4000000 in
def phase {m : F[X]} (x : AdjoinRoot m) : ℝ := primeSign m 1 (repr x)

set_option maxHeartbeats 4000000 in
theorem phase_mk {m : F[X]} (hm : m.Monic) (a : F[X]) :
    phase (AdjoinRoot.mk m a)=primeSign m 1 a := by
  obtain ⟨z,hz⟩ := AdjoinRoot.mk_eq_mk.mp (repr_eq (AdjoinRoot.mk m a))
  have e : repr (AdjoinRoot.mk m a)=a+m*z := by rw [←hz]; ring
  rw [phase,e,primeSign_add,primeSign_multiple hm,mul_one]

set_option maxHeartbeats 4000000 in
theorem phase_mul_mk {m : F[X]} (hm : m.Monic) (a b : F[X]) :
    phase (AdjoinRoot.mk m a * AdjoinRoot.mk m b)=primeSign m a b := by
  rw [←map_mul,phase_mk hm]
  simp only [primeSign,one_mul]

set_option maxHeartbeats 4000000 in
theorem phase_zero {m : F[X]} (hm : m.Monic) : phase (0:AdjoinRoot m)=1 := by
  rw [←map_zero (AdjoinRoot.mk m),phase_mk hm]
  simpa only [mul_zero] using primeSign_multiple hm 1 0

set_option maxHeartbeats 4000000 in
theorem phase_add {m : F[X]} (hm : m.Monic) (x y : AdjoinRoot m) :
    phase (x+y)=phase x*phase y := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨b,rfl⟩ := AdjoinRoot.mk_surjective y
  rw [←map_add,phase_mk hm,phase_mk hm,phase_mk hm,primeSign_add]

set_option maxHeartbeats 4000000 in
theorem phase_detect {m : F[X]} (hm : m.Monic) (mp : 0 < m.natDegree)
    (x : AdjoinRoot m) (nx : x≠0) : ∃ z,phase (z*x)= -1 := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  have nda : ¬m∣a := fun h => nx (AdjoinRoot.mk_eq_zero.mpr h)
  have orth := residue_orthogonality hm rfl mp a
  rw [ite_eq_right nda] at orth
  by_contra! none
  have rows (u : degreeLT F m.natDegree) : primeSign m u.val a=1 := by
    have not := none (AdjoinRoot.mk m u.val)
    rw [phase_mul_mk hm] at not
    unfold primeSign at *
    unfold walshSign at *
    split_ifs at * <;> simp_all
  simp_rw [rows] at orth
  unfold SuperPolyChar2.Part39a.wAvg at orth
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at orth
  have c : (Fintype.card (degreeLT F m.natDegree):ℝ)≠0 :=
    by exact_mod_cast Fintype.card_ne_zero
  rw [div_self c] at orth
  exact one_ne_zero orth

set_option maxHeartbeats 4000000 in
theorem actual_binary_finite_mass {m : F[X]} [Fintype (AdjoinRoot m)] (hm : m.Monic)
    (mp : 0 < m.natDegree) (chi : PolynomialCharacter m) (prim : Primitive chi) :
    let phi := ((univ : Finset (AdjoinRoot m)).filter IsUnit).card
    (∑ x,‖transform (residueCharacter chi) (fun u => (phase u:ℂ)) x/(phi:ℂ)‖^4) =
      (Fintype.card (AdjoinRoot m):ℝ)^2/(phi:ℝ)^3 :=
  Part53FiniteGaussMass.primitive_fourth_mass hm chi prim phase
    (phase_zero hm) (phase_add hm) (phase_detect hm mp)

end
end SuperPolyChar2.Part53FiniteGaussBinary

end Part53FiniteGaussBinary

-- Adapted for this bundle from SuperPolyChar2.Part53FiniteGaussCRT. See entry for licenses and changes.
section Part53FiniteGaussCRT
namespace SuperPolyChar2.Part53FiniteGaussCRT
open Polynomial Part42c Part42b Part53FiniteGaussBinary
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
private theorem quotient_cancel_factor {A B : F[X]} (ha : A.Monic) (hb : B.Monic)
    (x : F[X]) : (B*x)/ₘ(A*B) = x/ₘA := by
  classical
  let r := x %ₘ A
  let q := x /ₘ A
  have xeq : B*x=B*r+(A*B)*q := by
    have e : r+A*q=x := modByMonic_add_div x A
    rw [←e]
    ring
  have low : (B*r).degree < (A*B).degree := by
    by_cases rz : r=0
    · rw [rz,mul_zero,degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (ha.mul hb).ne_zero)
    · rw [degree_mul,degree_mul]
      have rdeg := degree_modByMonic_lt x ha
      have H : B.degree+r.degree < B.degree+A.degree := by
        rw [degree_eq_natDegree hb.ne_zero,degree_eq_natDegree rz,degree_eq_natDegree ha.ne_zero]
        rw [degree_eq_natDegree rz,degree_eq_natDegree ha.ne_zero] at rdeg
        have hR : r.natDegree< A.natDegree := by exact_mod_cast rdeg
        exact_mod_cast Nat.add_lt_add_left hR B.natDegree
      simpa only [add_comm A.degree B.degree] using H
  rw [xeq,add_divByMonic,(divByMonic_eq_zero_iff (ha.mul hb)).mpr low,
    mul_divByMonic_cancel_left _ (ha.mul hb),zero_add]

set_option maxHeartbeats 4000000 in
theorem phase_embed {A B : F[X]} (ha : A.Monic) (hb : B.Monic) (s : F[X]) :
    primeSign (A*B) 1 (B*s)=primeSign A 1 s := by
  unfold primeSign frequencyWord
  simp only [pow_one,one_mul]
  rw [show X*(B*s)=B*(X*s) by ring,quotient_cancel_factor ha hb]

set_option maxHeartbeats 4000000 in
theorem phase_two_factors {A B : F[X]} (ha : A.Monic) (hb : B.Monic) (s t : F[X]) :
    phase (AdjoinRoot.mk (A*B) (B*s+A*t)) =
      phase (AdjoinRoot.mk A s)*phase (AdjoinRoot.mk B t) := by
  rw [phase_mk (ha.mul hb),primeSign_add,phase_embed ha hb,phase_mk ha,phase_mk hb]
  rw [mul_comm A B,phase_embed hb ha]

end
end SuperPolyChar2.Part53FiniteGaussCRT

end Part53FiniteGaussCRT

-- Adapted for this bundle from SuperPolyChar2.Part53PrincipalGauss. See entry for licenses and changes.
section Part53PrincipalGauss
namespace SuperPolyChar2.Part53PrincipalGauss
open Polynomial Finset Part53FiniteGaussBinary
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000 in
abbrev F := ZMod 2

set_option maxHeartbeats 4000000 in
private theorem coprime_add_supported {m d a : F[X]} (hm : m≠0)
    (support : ∀ p : F[X], Irreducible p → p∣m → p∣d) :
    IsCoprime (a+d) m ↔ IsCoprime a m := by
  constructor
  · intro h
    apply isCoprime_of_irreducible_dvd (fun z => hm z.2)
    intro p hp ha hpd
    apply (hp.coprime_iff_not_dvd.mp (h.symm.of_isCoprime_of_dvd_left hpd))
    exact dvd_add ha (support p hp hpd)
  · intro h
    apply isCoprime_of_irreducible_dvd (fun z => hm z.2)
    intro p hp had hpd
    apply (hp.coprime_iff_not_dvd.mp (h.symm.of_isCoprime_of_dvd_left hpd))
    have E : (a+d)-d=a := by ring
    rw [←E]
    exact dvd_sub had (support p hp hpd)

set_option maxHeartbeats 4000000 in
private theorem units_translate {m d : F[X]} (hm : m.Monic)
    (support : ∀ p : F[X], Irreducible p → p∣m → p∣d) (x : AdjoinRoot m) :
    IsUnit (x+AdjoinRoot.mk m d) ↔ IsUnit x := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [←map_add,Part46l4.unit_mk_iff,Part46l4.unit_mk_iff]
  exact coprime_add_supported hm.ne_zero support

set_option maxHeartbeats 4000000 in
def principalTransform {m : F[X]} [Fintype (AdjoinRoot m)] (a : AdjoinRoot m) : ℝ :=
  ∑ x, if IsUnit x then phase (a*x) else 0

set_option maxHeartbeats 4000000 in
theorem vanish_of_square_divisor {m : F[X]} [Fintype (AdjoinRoot m)] (hm : m.Monic)
    {p : F[X]} (hp : Irreducible p) (sq : p^2∣m) {a : AdjoinRoot m} (au : IsUnit a) :
    principalTransform a=0 := by
  classical
  obtain ⟨v,hv⟩ := sq
  let d := p*v
  have md : m=p*d := by rw [hv]; dsimp [d]; ring
  have dn : d≠0 := fun z => hm.ne_zero (by rw [md,z,mul_zero])
  have dm : ¬m∣d := by
    intro dv
    have deg := natDegree_le_of_dvd dv dn
    rw [md,natDegree_mul hp.ne_zero dn] at deg
    have pp := hp.natDegree_pos
    omega
  have dn' : AdjoinRoot.mk m d≠0 := fun z=> dm (AdjoinRoot.mk_eq_zero.mp z)
  have non : a*AdjoinRoot.mk m d≠0 := by
    intro eq
    exact dn' (au.mul_left_cancel (eq.trans (mul_zero a).symm))
  have dpos : 0 < m.natDegree := by
    rw [md,natDegree_mul hp.ne_zero dn]
    have pp := hp.natDegree_pos
    omega
  obtain ⟨z,zs⟩ := phase_detect hm dpos _ non
  obtain ⟨Z,rfl⟩ := AdjoinRoot.mk_surjective z
  let t := AdjoinRoot.mk m (d*Z)
  have ts : phase (a*t)= -1 := by
    dsimp only [t]; rw [map_mul]; convert zs using 2; ring
  have us (x : AdjoinRoot m) : IsUnit (x+t) ↔ IsUnit x := by
    apply units_translate hm _ x
    intro r ri rd
    rw [md] at rd
    rcases ri.prime.dvd_mul.mp rd with h|h
    · exact (h.trans (dvd_mul_right p v)).trans (dvd_mul_right d Z)
    · exact h.trans (dvd_mul_right d Z)
  let f (x : AdjoinRoot m) := if IsUnit x then phase (a*x) else 0
  have shift (x : AdjoinRoot m) : f (x+t) = -(f x) := by
    dsimp [f]
    by_cases H : IsUnit x
    · rw [ite_eq_left ((us x).mpr H),ite_eq_left H,mul_add,phase_add hm,ts,mul_neg,mul_one]
    · rw [ite_eq_right H,ite_eq_right (fun v => H ((us x).mp v)),neg_zero]
  have E : (∑ x,f (x+t))=∑ x,f x := Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
  simp only [shift,sum_neg_distrib] at E
  change (∑ x,f x)=0
  linarith only [E]

set_option maxHeartbeats 4000000 in
theorem prime_principal {m : F[X]} [Fact (Irreducible m)] [Fintype (AdjoinRoot m)]
    (hm : m.Monic) {a : AdjoinRoot m} (an : a≠0) :
    principalTransform a = -1 := by
  classical
  have mp := (Fact.out : Irreducible m).natDegree_pos
  obtain ⟨t,ht⟩ := phase_detect hm mp a an
  have shift (x : AdjoinRoot m) : phase (a*(x+t))= -(phase (a*x)) := by
    rw [mul_add,phase_add hm,mul_comm a t,ht,mul_neg,mul_one]
  have E : (∑ x : AdjoinRoot m,phase (a*(x+t))) = ∑ x : AdjoinRoot m,phase (a*x) :=
    Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
  simp only [shift,sum_neg_distrib] at E
  have allzero : (∑ x : AdjoinRoot m,phase (a*x))=0 := by linarith only [E]
  have f₀ : phase (a*0)=1 := by rw [mul_zero,phase_zero hm]
  have spl := sum_erase_add (univ : Finset (AdjoinRoot m)) (fun x => phase (a*x)) (mem_univ 0)
  rw [allzero,f₀] at spl
  unfold principalTransform
  simp only [isUnit_iff_ne_zero,←sum_filter]
  rw [show (univ.filter fun z : AdjoinRoot m => z≠0) = univ.erase 0 by ext x; simp]
  linarith only [spl]

set_option maxHeartbeats 4000000 in
theorem vanished_lift {m : F[X]} [Fintype (AdjoinRoot m)] (hm : m.Monic)
    {p v : F[X]} (hp : Irreducible p) (hv : m=p^2*v)
    (chi : Part47c.PolynomialCharacter m)
    (lift : ∀ x y : F[X], IsCoprime x m → IsCoprime y m →
      (p*v)∣x-y → chi.value x=chi.value y)
    {a : AdjoinRoot m} (au : IsUnit a) :
    Part53FiniteGaussSupport.transform (Part53FiniteGaussSupport.residueCharacter chi)
      (fun x => (phase x:ℂ)) a=0 := by
  classical
  let d := p*v
  have md : m=p*d := by rw [hv]; dsimp [d]; ring
  have dn : d≠0 := fun z => hm.ne_zero (by rw [md,z,mul_zero])
  have dm : ¬m∣d := by
    intro dv
    have deg := natDegree_le_of_dvd dv dn
    rw [md,natDegree_mul hp.ne_zero dn] at deg
    have pp := hp.natDegree_pos
    omega
  have dn' : AdjoinRoot.mk m d≠0 := fun z=> dm (AdjoinRoot.mk_eq_zero.mp z)
  have non : a*AdjoinRoot.mk m d≠0 := by
    intro eq
    exact dn' (au.mul_left_cancel (eq.trans (mul_zero a).symm))
  have dpos : 0 < m.natDegree := by
    rw [md,natDegree_mul hp.ne_zero dn]
    have pp := hp.natDegree_pos
    omega
  obtain ⟨z,zs⟩ := phase_detect hm dpos _ non
  obtain ⟨Z,rfl⟩ := AdjoinRoot.mk_surjective z
  let t := AdjoinRoot.mk m (d*Z)
  have ts : phase (a*t)= -1 := by
    dsimp only [t]; rw [map_mul]; convert zs using 2; ring
  have supp (r : F[X]) (ri : Irreducible r) (rd : r∣m) : r∣d*Z := by
    rw [md] at rd
    rcases ri.prime.dvd_mul.mp rd with h|h
    · exact (h.trans (dvd_mul_right p v)).trans (dvd_mul_right d Z)
    · exact h.trans (dvd_mul_right d Z)
  let c := Part53FiniteGaussSupport.residueCharacter chi
  have ct (x : AdjoinRoot m) : c (x+t)=c x := by
    obtain ⟨x,rfl⟩ := AdjoinRoot.mk_surjective x
    have H := coprime_add_supported hm.ne_zero (a:=x) supp
    change Part53FiniteGaussSupport.val chi (AdjoinRoot.mk m x+t) =
      Part53FiniteGaussSupport.val chi (AdjoinRoot.mk m x)
    have et : AdjoinRoot.mk m x + t=AdjoinRoot.mk m (x+d*Z) := by simp [t]
    rw [et,Part53FiniteGaussSupport.val_mk,Part53FiniteGaussSupport.val_mk]
    by_cases hc : IsCoprime x m
    · apply lift _ _ (H.mpr hc) hc
      exact ⟨Z,by dsimp [d]; ring⟩
    · have hnot : ¬IsCoprime (x+d*Z) m := fun h => hc (H.mp h)
      have xz : chi.value x=0 := norm_eq_zero.mp (by rw [chi.norm_eq,ite_eq_right hc])
      have yz : chi.value (x+d*Z)=0 := norm_eq_zero.mp (by rw [chi.norm_eq,ite_eq_right hnot])
      rw [xz,yz]
  let f (x : AdjoinRoot m) : ℂ := c x*(phase (a*x):ℂ)
  have shift (x : AdjoinRoot m) : f (x+t)= -(f x) := by
    dsimp only [f]
    rw [ct,mul_add,phase_add hm,ts,mul_neg,mul_one,Complex.ofReal_neg,mul_neg]
  have E : (∑ x,f (x+t))=∑ x,f x := Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
  simp only [shift,sum_neg_distrib] at E
  change (∑ x,f x)=0
  linear_combination (-(1/2:ℂ))*E

end
end SuperPolyChar2.Part53PrincipalGauss

end Part53PrincipalGauss

-- Adapted for this bundle from SuperPolyChar2.Part53GaussShell. See entry for licenses and changes.
section Part53GaussShell
namespace SuperPolyChar2.Part53GaussShell
open Polynomial Finset Part53FiniteGaussBinary Part53FiniteGaussCRT
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000 in
abbrev F := ZMod 2

set_option maxHeartbeats 4000000 in
private abbrev ide (A : F[X]) : Ideal F[X] := Ideal.span {A}

set_option maxHeartbeats 4000000 in
def crt {A B : F[X]} (h : IsCoprime A B) :
    AdjoinRoot (A*B) ≃+* AdjoinRoot A × AdjoinRoot B :=
  (Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton A B).symm).trans
    (Ideal.quotientMulEquivQuotientProd (ide A) (ide B)
      ((Ideal.isCoprime_span_singleton_iff A B).mpr h))

set_option maxHeartbeats 4000000 in
private theorem quot_crt_mk (A B : Ideal F[X]) (h : IsCoprime A B) (x : F[X]) :
    Ideal.quotientMulEquivQuotientProd A B h (Ideal.Quotient.mk (A*B) x) =
      (Ideal.Quotient.mk A x,Ideal.Quotient.mk B x) := by
  apply Prod.ext
  · rw [Ideal.quotientMulEquivQuotientProd_fst]; rfl
  · rw [Ideal.quotientMulEquivQuotientProd_snd]; rfl

set_option maxHeartbeats 4000000 in
@[simp] theorem crt_mk {A B : F[X]} (h : IsCoprime A B) (x : F[X]) :
    crt h (AdjoinRoot.mk (A*B) x)=(AdjoinRoot.mk A x,AdjoinRoot.mk B x) :=
  let c := (Ideal.isCoprime_span_singleton_iff A B).mpr h
  (congrArg (Ideal.quotientMulEquivQuotientProd (ide A) (ide B) c)
    (Ideal.quotEquivOfEq_mk (Ideal.span_singleton_mul_span_singleton A B).symm x)).trans
      (quot_crt_mk (ide A) (ide B) c x)

set_option maxHeartbeats 4000000 in
theorem crt_phase {A B : F[X]} (ha : A.Monic) (hb : B.Monic)
    (h : IsCoprime A B) {s t : F[X]} (bez : s*A+t*B=1) (x : AdjoinRoot (A*B)) :
    phase x = phase (AdjoinRoot.mk A t * (crt h x).1) *
      phase (AdjoinRoot.mk B s * (crt h x).2) := by
  obtain ⟨z,rfl⟩ := AdjoinRoot.mk_surjective x
  have E : B*(t*z)+A*(s*z)=z := by linear_combination (z*bez)
  rw [crt_mk,←map_mul,←map_mul]
  simpa only [E] using phase_two_factors ha hb (t*z) (s*z)

set_option maxHeartbeats 4000000 in
def nUnits (R : Type*) [Monoid R] [Fintype R] : ℕ :=
  ((univ : Finset R).filter IsUnit).card

set_option maxHeartbeats 4000000 in
theorem unit_crt {A B : F[X]} (h : IsCoprime A B) (x : AdjoinRoot (A*B)) :
    IsUnit x ↔ IsUnit (crt h x).1 ∧ IsUnit (crt h x).2 := by
  calc
    _ ↔ IsUnit (crt h x) := by
      constructor
      · intro H; exact H.map (crt h).toRingHom
      · intro H
        have G := H.map (crt h).symm.toRingHom
        change IsUnit ((crt h).symm (crt h x)) at G
        rwa [RingEquiv.symm_apply_apply] at G
    _ ↔ _ := Prod.isUnit_iff

set_option maxHeartbeats 4000000 in
theorem nUnits_crt {A B : F[X]} (h : IsCoprime A B)
    [Fintype (AdjoinRoot A)] [Fintype (AdjoinRoot B)] [Fintype (AdjoinRoot (A*B))] :
    nUnits (AdjoinRoot (A*B)) = nUnits (AdjoinRoot A)*nUnits (AdjoinRoot B) := by
  let e := (Equiv.subtypeEquiv (crt h).toEquiv (unit_crt h)).trans
    (Equiv.subtypeProdEquivProd (p:=IsUnit) (q:=IsUnit))
  have K := Fintype.card_congr e
  simpa only [Fintype.card_subtype,Fintype.card_prod,nUnits] using K

set_option maxHeartbeats 4000000 in
def normalized {A : F[X]} [Fintype (AdjoinRoot A)] (w : AdjoinRoot A→ℂ) (a : AdjoinRoot A) : ℂ :=
  (∑ x,if IsUnit x then w x*(phase (a*x):ℂ) else 0)/(nUnits (AdjoinRoot A):ℂ)

set_option maxHeartbeats 4000000 in
theorem normalized_crt {A B : F[X]} [Fintype (AdjoinRoot A)] [Fintype (AdjoinRoot B)]
    [Fintype (AdjoinRoot (A*B))] (ha : A.Monic) (hb : B.Monic) (h : IsCoprime A B)
    {s t : F[X]} (bez : s*A+t*B=1)
    (v : AdjoinRoot A→ℂ) (w : AdjoinRoot B→ℂ) (a : AdjoinRoot (A*B)) :
    normalized (fun x => v (crt h x).1*w (crt h x).2) a =
      normalized v (AdjoinRoot.mk A t*(crt h a).1) *
      normalized w (AdjoinRoot.mk B s*(crt h a).2) := by
  classical
  let v0 (x : AdjoinRoot A) := if IsUnit x then v x*(phase ((AdjoinRoot.mk A t*(crt h a).1)*x):ℂ) else 0
  let w0 (y : AdjoinRoot B) := if IsUnit y then w y*(phase ((AdjoinRoot.mk B s*(crt h a).2)*y):ℂ) else 0
  have E (x : AdjoinRoot (A*B)) :
      (if IsUnit x then v (crt h x).1*w (crt h x).2*(phase (a*x):ℂ) else 0) =
        v0 (crt h x).1*w0 (crt h x).2 := by
    have U := unit_crt h x
    have P := crt_phase ha hb h bez (a*x)
    simp only [map_mul,Prod.fst_mul,Prod.snd_mul] at P
    rw [←mul_assoc,←mul_assoc] at P
    by_cases h1 : IsUnit (crt h x).1 <;> by_cases h2 : IsUnit (crt h x).2
    · simp only [v0,w0,ite_eq_left h1,ite_eq_left h2,ite_eq_left (U.mpr ⟨h1,h2⟩),P,Complex.ofReal_mul]
      ring
    · have n : ¬IsUnit x := fun z => h2 (U.mp z).2
      simp [v0,w0,h1,h2,n]
    · have n : ¬IsUnit x := fun z => h1 (U.mp z).1
      simp [v0,w0,h1,h2,n]
    · have n : ¬IsUnit x := fun z => h1 (U.mp z).1
      simp [v0,w0,h1,h2,n]
  unfold normalized
  simp_rw [E]
  rw [nUnits_crt h,Nat.cast_mul,div_mul_div_comm]
  congr 1
  let g := fun x : AdjoinRoot A × AdjoinRoot B => v0 x.1*w0 x.2
  have G : (∑ x,g (crt h x))=∑ z,g z := Fintype.sum_equiv (crt h).toEquiv _ _ (fun _=> rfl)
  rw [Fintype.sum_prod_type] at G
  rw [sum_mul]
  simpa only [g,v0,w0,mul_sum] using G

set_option maxHeartbeats 4000000 in
private theorem left_twist_unit {A B : F[X]} {s t : F[X]} (h : s*A+t*B=1) :
    IsUnit (AdjoinRoot.mk A t) := by
  have e := congrArg (AdjoinRoot.mk A) h
  simp only [map_add,map_mul,map_one,AdjoinRoot.mk_self,mul_zero,zero_add] at e
  exact isUnit_iff_dvd_one.mpr ⟨AdjoinRoot.mk A B,e.symm⟩

set_option maxHeartbeats 4000000 in
private theorem right_twist_unit {A B : F[X]} {s t : F[X]} (h : s*A+t*B=1) :
    IsUnit (AdjoinRoot.mk B s) := by
  apply left_twist_unit (A:=B) (B:=A) (t:=s) (s:=t)
  simpa only [add_comm] using h

set_option maxHeartbeats 4000000 in
private theorem principal_one {m : F[X]} [Fintype (AdjoinRoot m)] (a : AdjoinRoot m) :
    normalized (fun _=>1) a =
      (Part53PrincipalGauss.principalTransform a:ℂ)/(nUnits (AdjoinRoot m):ℂ) := by
  unfold normalized Part53PrincipalGauss.principalTransform
  push_cast
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases h : IsUnit x <;> simp [h]

set_option maxHeartbeats 4000000 in
private theorem principal_prime {p : F[X]} [Fintype (AdjoinRoot p)] (pm : p.Monic)
    (pi : Irreducible p) (a : AdjoinRoot p) (au : IsUnit a) :
    ‖normalized (fun _=>1) a‖=(nUnits (AdjoinRoot p):ℝ)⁻¹ := by
  let : Fact (Irreducible p) := ⟨pi⟩
  have an : a≠0 := au.ne_zero
  rw [principal_one,Part53PrincipalGauss.prime_principal pm an]
  simp [div_eq_mul_inv]

set_option maxHeartbeats 4000000 in
private theorem principal_unit_modulus [Fintype (AdjoinRoot (1:F[X]))] (a : AdjoinRoot (1:F[X])) :
    ‖normalized (fun _=>1) a‖=(nUnits (AdjoinRoot (1:F[X])):ℝ)⁻¹ := by
  have allone (x : AdjoinRoot (1:F[X])) : x=1 := by
    obtain ⟨y,rfl⟩ := AdjoinRoot.mk_surjective x
    rw [←map_one (AdjoinRoot.mk (1:F[X]))]
    exact AdjoinRoot.mk_eq_mk.mpr (one_dvd _)
  have all0 : (0:AdjoinRoot (1:F[X]))=1 := allone 0
  have allphase (x : AdjoinRoot (1:F[X])) : phase x=1 :=
    ((allone x).trans all0.symm) ▸ phase_zero (monic_one (R:=F))
  have U : (univ : Finset (AdjoinRoot (1:F[X])))={1} := by
    ext x; simp [allone x]
  have ui (x : AdjoinRoot (1:F[X])) : IsUnit x := (allone x).symm ▸ isUnit_one
  have X : ((univ : Finset (AdjoinRoot (1:F[X]))).filter IsUnit)={1} := by
    rw [filter_true_of_mem (fun x _=> ui x),U]
  unfold normalized nUnits
  rw [X,U]
  simp [allphase,ui]

set_option maxHeartbeats 4000000 in
private theorem principal_product (S : Finset F[X])
    (pr : ∀ p∈ S,p.Monic ∧ Irreducible p) :
    ∀ [Fintype (AdjoinRoot (∏ p∈ S,p))] (a : AdjoinRoot (∏ p∈ S,p)), IsUnit a →
      ‖normalized (fun _=>1) a‖=(nUnits (AdjoinRoot (∏ p∈ S,p)):ℝ)⁻¹ := by
  classical
  let prop (M : F[X]) := ∀ [Fintype (AdjoinRoot M)] (a : AdjoinRoot M), IsUnit a →
    ‖normalized (fun _=>1) a‖=(nUnits (AdjoinRoot M):ℝ)⁻¹
  change prop (∏ p∈ S,p)
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    intro _ a _
    exact principal_unit_modulus a
  | @insert p S hp ih =>
    have pp := pr p (mem_insert_self ..)
    have rest q (hq : q∈ S) := pr q (mem_insert_of_mem hq)
    let B := ∏ q∈ S,q
    have Bm : B.Monic := monic_prod_of_monic S id (fun q hq => (rest q hq).1)
    have cop : IsCoprime p B := IsCoprime.prod_right (fun q hq=>
      pp.2.coprime_iff_not_dvd.mpr (fun d=> hp
        ((GoldbachF2tExp2CorrAux.Part27a1.monic_prime_dvd_prime_eq pp.1 (rest q hq).1 pp.2.prime
          (rest q hq).2.prime d) ▸ hq)))
    rw [prod_insert hp]
    intro _ a au
    let : Fintype (AdjoinRoot p) := Part46l4.residueFintype pp.1
    let : Fintype (AdjoinRoot B) := Part46l4.residueFintype Bm
    have co := cop
    obtain ⟨s,t,h⟩ := co
    have E := normalized_crt pp.1 Bm cop h (fun _=>1) (fun _=>1) a
    simp only [one_mul] at E
    rw [E,norm_mul,principal_prime pp.1 pp.2 _
      ((left_twist_unit h).mul ((unit_crt cop a).mp au).1),
      ih rest _ ((right_twist_unit h).mul ((unit_crt cop a).mp au).2),
      ←mul_inv]
    rw [nUnits_crt cop,Nat.cast_mul]

set_option maxHeartbeats 4000000 in
theorem squarefree_shell_norm {A : F[X]} [Fintype (AdjoinRoot A)]
    (hm : A.Monic) (sf : Squarefree A) (a : AdjoinRoot A) (au : IsUnit a) :
    ‖normalized (fun _=>1) a‖=(nUnits (AdjoinRoot A):ℝ)⁻¹ := by
  classical
  let prop (M : F[X]) := ∀ [Fintype (AdjoinRoot M)] (x : AdjoinRoot M), IsUnit x →
    ‖normalized (fun _=>1) x‖=(nUnits (AdjoinRoot M):ℝ)⁻¹
  have H : prop A := by
    rw [GoldbachF2tExp2CorrAux.Part27b1A.eq_prod_irredSuppK_of_monic_sqf hm sf]
    exact principal_product _ (fun p hp=>⟨GoldbachF2tExp2CorrAux.Part27a1.monic_of_mem_irredSuppK hp,
      GoldbachF2tExp2CorrAux.Part27a1.irreducible_of_mem_irredSuppK hp⟩)
  exact H a au

open Part53FiniteGaussSupport
open Part47c

set_option maxHeartbeats 4000000 in
theorem normalized_residue {m : F[X]} [Fintype (AdjoinRoot m)]
    (chi : PolynomialCharacter m) (a : AdjoinRoot m) :
    normalized (residueCharacter chi) a =
      transform (residueCharacter chi) (fun z => (phase z:ℂ)) a / (nUnits (AdjoinRoot m):ℂ) := by
  unfold normalized transform
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases xu : IsUnit x
  · rw [ite_eq_left xu]
  · rw [ite_eq_right xu]
    obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
    have h : ¬IsCoprime P m := fun hc=> xu ((Part46l4.unit_mk_iff m P).mpr hc)
    have Z : chi.value P=0 := norm_eq_zero.mp (by rw [chi.norm_eq,ite_eq_right h])
    change 0=val chi (AdjoinRoot.mk m P)*_
    rw [val_mk,Z,zero_mul]

set_option maxHeartbeats 4000000 in
private theorem normalized_unit_norm {m : F[X]} [Fintype (AdjoinRoot m)]
    (chi : PolynomialCharacter m) (a t : AdjoinRoot m) (tu : IsUnit t) :
    ‖normalized (residueCharacter chi) (t*a)‖=‖normalized (residueCharacter chi) a‖ := by
  let f := residueCharacter chi
  have H := unit_reindex f (fun z=>(phase z:ℂ)) a tu.unit
  rw [tu.unit_spec,mul_comm a t] at H
  have N : ‖f t‖=1 := by
    obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective t
    change ‖val chi (AdjoinRoot.mk m P)‖=1
    rw [val_mk,chi.norm_eq,ite_eq_left ((Part46l4.unit_mk_iff m P).mp tu)]
  have Z := congrArg norm H
  rw [norm_mul,N,one_mul] at Z
  simp only [normalized_residue,norm_div]
  change ‖transform f (fun z => (phase z:ℂ)) (t*a)‖ / _ =
    ‖transform f (fun z => (phase z:ℂ)) a‖ / _
  rw [Z]

set_option maxHeartbeats 4000000 in
theorem induced_shell_norm {A B : F[X]} [Fintype (AdjoinRoot A)] [Fintype (AdjoinRoot B)]
    [Fintype (AdjoinRoot (A*B))] (ha : A.Monic) (hb : B.Monic)
    (cop : IsCoprime A B) (sf : Squarefree B) (chi : PolynomialCharacter A)
    (a : AdjoinRoot (A*B)) (au : IsUnit a) :
    ‖normalized (fun x => residueCharacter chi (crt cop x).1) a‖ =
      ‖normalized (residueCharacter chi) (crt cop a).1‖ *
        (nUnits (AdjoinRoot B):ℝ)⁻¹ := by
  have c := cop
  obtain ⟨s,t,bez⟩ := c
  have repr := normalized_crt ha hb cop bez (residueCharacter chi) (fun _=>1) a
  simp only [mul_one] at repr
  rw [repr,norm_mul,normalized_unit_norm chi _ _ (left_twist_unit bez),
    squarefree_shell_norm hb sf _ ((right_twist_unit bez).mul ((unit_crt cop a).mp au).2)]

set_option maxHeartbeats 4000000 in
theorem induced_shell_fourth {A B : F[X]} [Fintype (AdjoinRoot A)] [Fintype (AdjoinRoot B)]
    [Fintype (AdjoinRoot (A*B))] (ha : A.Monic) (hb : B.Monic) (mp : 0 < A.natDegree)
    (cop : IsCoprime A B) (sf : Squarefree B)
    (chi : PolynomialCharacter A) (prim : Part48b.Primitive chi) :
    (∑ a,if IsUnit a then
      ‖normalized (fun x => residueCharacter chi (crt cop x).1) a‖^4 else 0) =
      (Fintype.card (AdjoinRoot A):ℝ)^2/(nUnits (AdjoinRoot A):ℝ)^3 *
        (nUnits (AdjoinRoot B):ℝ)⁻¹^3 := by
  classical
  let f (x : AdjoinRoot A) := ‖normalized (residueCharacter chi) x‖^4
  let q : ℝ := nUnits (AdjoinRoot B)
  let g (y : AdjoinRoot B) : ℝ := if IsUnit y then q⁻¹^4 else 0
  have p : 0< q := by
    have P : 0< nUnits (AdjoinRoot B) := card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,isUnit_one⟩⟩
    dsimp [q]
    exact_mod_cast P
  have fz (x : AdjoinRoot A) (xn : ¬IsUnit x) : f x=0 := by
    simp [f,normalized_residue,primitive_transform_support ha chi prim _ xn]
  have E (a : AdjoinRoot (A*B)) :
      (if IsUnit a then ‖normalized (fun x => residueCharacter chi (crt cop x).1) a‖^4 else 0)
        = f (crt cop a).1*g (crt cop a).2 := by
    have U := unit_crt cop a
    by_cases au : IsUnit a
    · obtain ⟨h1,h2⟩ := U.mp au
      simp only [ite_eq_left au,induced_shell_norm ha hb cop sf chi a au,g,ite_eq_left h2,mul_pow,f,q]
    · rw [ite_eq_right au]
      by_cases h1 : IsUnit (crt cop a).1
      · have nh2 : ¬IsUnit (crt cop a).2 := fun y=> au (U.mpr ⟨h1,y⟩)
        simp [g,nh2]
      · simp [fz _ h1]
  simp_rw [E]
  let w (z : AdjoinRoot A × AdjoinRoot B) := f z.1*g z.2
  have K : (∑ a,w (crt cop a))=∑ z,w z := Fintype.sum_equiv (crt cop).toEquiv _ _ (fun _=> rfl)
  change (∑ a,w (crt cop a))=_
  rw [K,Fintype.sum_prod_type]
  simp only [w,←mul_sum,←sum_mul]
  have I : (∑ x,f x)=(Fintype.card (AdjoinRoot A):ℝ)^2/(nUnits (AdjoinRoot A):ℝ)^3 := by
    simpa only [f,normalized_residue,nUnits] using
      Part53FiniteGaussBinary.actual_binary_finite_mass ha mp chi prim
  have J : (∑ y,g y)=q⁻¹^3 := by
    unfold g
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    change q*q⁻¹^4=q⁻¹^3
    field_simp
  rw [I,J]

end
end SuperPolyChar2.Part53GaussShell

end Part53GaussShell

-- Adapted for this bundle from SuperPolyChar2.Part56KloostermanCRT. See entry for licenses and changes.
section Part56KloostermanCRT
namespace SuperPolyChar2.Part56KloostermanCRT
open Finset Polynomial Part53GaussShell
open Part53FiniteGaussBinary (phase)
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
def complete {R V : Type*} [CommRing R] [CommSemiring V] [Fintype Rˣ]
    (phase : R→V) (a b : R) : V :=
  ∑ u : Rˣ, phase (a*(u:R)+b*(↑u⁻¹:R))

set_option maxHeartbeats 4000000 in
private def pairUnits {S T : Type*} [CommRing S] [CommRing T] :
    (S×T)ˣ ≃ Sˣ×Tˣ where
  toFun u := (Units.map (MonoidHom.fst S T) u,Units.map (MonoidHom.snd S T) u)
  invFun u := ⟨(u.1,u.2),(↑u.1⁻¹,↑u.2⁻¹),by simp,by simp⟩
  left_inv u := Units.ext rfl
  right_inv _ := Prod.ext (Units.ext rfl) (Units.ext rfl)

set_option maxHeartbeats 4000000 in
theorem complete_crt {R S T V : Type*} [CommRing R] [CommRing S] [CommRing T]
    [CommSemiring V] [Fintype Rˣ] [Fintype Sˣ] [Fintype Tˣ] (e : R≃+* S×T)
    (p : S→V) (q : T→V) (a b : R) :
    complete (fun x=>(p (e x).1)*(q (e x).2)) a b =
      complete p (e a).1 (e b).1 * complete q (e a).2 (e b).2 := by
  let E := (Units.mapEquiv e.toMulEquiv).toEquiv.trans (pairUnits (S:=S) (T:=T))
  let F (x : Sˣ×Tˣ) : V :=
    p ((e a).1*(x.1:S)+(e b).1*(↑x.1⁻¹:S)) *
      q ((e a).2*(x.2:T)+(e b).2*(↑x.2⁻¹:T))
  unfold complete
  rw [sum_mul]
  simp_rw [mul_sum]
  change _ = ∑ x : Sˣ, ∑ y : Tˣ, F (x,y)
  rw [←Fintype.sum_prod_type F]
  apply Fintype.sum_equiv E
  intro u
  simp only [map_add,map_mul,Prod.fst_add,Prod.snd_add,Prod.fst_mul,Prod.snd_mul]
  rfl

set_option maxHeartbeats 4000000 in
theorem binary_complete_crt {A B : F[X]} [Fintype (AdjoinRoot (A*B))ˣ]
    [Fintype (AdjoinRoot A)ˣ] [Fintype (AdjoinRoot B)ˣ]
    (ha : A.Monic) (hb : B.Monic) (cop : IsCoprime A B) {s t : F[X]}
    (bez : s*A+t*B=1) (a b : AdjoinRoot (A*B)) :
    complete (phase (m:=A*B)) a b =
      complete (phase (m:=A)) (AdjoinRoot.mk A t*(crt cop a).1) (AdjoinRoot.mk A t*(crt cop b).1) *
      complete (phase (m:=B)) (AdjoinRoot.mk B s*(crt cop a).2) (AdjoinRoot.mk B s*(crt cop b).2) := by
  calc
    _ = complete (fun x => phase (AdjoinRoot.mk A t*(crt cop x).1) *
        phase (AdjoinRoot.mk B s*(crt cop x).2)) a b := by
      unfold complete
      apply sum_congr rfl
      intro u _
      exact crt_phase ha hb cop bez _
    _ = _ := by
      rw [complete_crt (crt cop) (fun x=> phase (AdjoinRoot.mk A t*x))
        (fun x=> phase (AdjoinRoot.mk B s*x))]
      unfold complete
      simp only [mul_add,mul_assoc]

end
end SuperPolyChar2.Part56KloostermanCRT

end Part56KloostermanCRT

-- Adapted for this bundle from SuperPolyChar2.Part56PrimePhaseAdapter. See entry for licenses and changes.
section Part56PrimePhaseAdapter
namespace SuperPolyChar2.Part56PrimePhaseAdapter
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Char2Chowla.Part25d1 GoldbachF2tExp2CorrAux.Part1
open Part53FiniteGaussBinary (phase phase_mk phase_add phase_detect)
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
private theorem binary (x : ZMod 2) : x=0 ∨ x=1 := by decide +revert

set_option maxHeartbeats 4000000 in
private theorem walsh_inj : Function.Injective walshSign := by
  intro a b h
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl
  · rfl
  · norm_num [walshSign] at h
  · norm_num [walshSign] at h
  · rfl

set_option maxHeartbeats 4000000 in
private theorem walsh_eq_sign (x : ZMod 2) : walshSign x = (signZ2 x:ℝ) := by
  rcases binary x with rfl|rfl <;> norm_num [walshSign,signZ2_zero,signZ2_one]

section Trace
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
private def traceTimes (c : K) : K →+ ZMod 2 where
  toFun x := trK (c*x)
  map_zero' := by rw [mul_zero,map_zero]
  map_add' x y := by rw [mul_add,map_add]

set_option maxHeartbeats 4000000 in
private theorem traceTimes_injective : Function.Injective (traceTimes (K:=K)) := by
  intro c d h
  by_contra ne
  obtain ⟨u,hu⟩ := trK_ne_zero (K:=K)
  let v := u/(c-d)
  have he (x : K) : trK (c*x)=trK (d*x) := congrArg (fun f : K →+ ZMod 2 => f x) h
  have hv : (c-d)*v=u := mul_div_cancel₀ _ (sub_ne_zero.mpr ne)
  apply hu
  rw [←hv,sub_mul,map_sub,he,sub_self]

set_option maxHeartbeats 4000000 in
theorem trace_representation (f : K →+ ZMod 2) :
    ∃ c : K, ∀ x, f x=trK (c*x) := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let b := Module.finBasis (ZMod 2) K
  let a (c : K) (i : Fin (Module.finrank (ZMod 2) K)) := (traceTimes c) (b i)
  have inj : Function.Injective a := by
    intro c d e
    have E : (traceTimes c).toZModLinearMap 2 = (traceTimes d).toZModLinearMap 2 :=
      b.ext (congrFun e)
    apply traceTimes_injective
    ext x
    exact congrArg (fun f : K →ₗ[ZMod 2] ZMod 2 => f x) E
  have sur : Function.Surjective a :=
    ((Fintype.bijective_iff_injective_and_card a).mpr
      ⟨inj,Fintype.card_congr b.equivFun.toEquiv⟩).2
  obtain ⟨c,e⟩ := sur (fun i => f (b i))
  have E : (traceTimes c).toZModLinearMap 2=f.toZModLinearMap 2 := b.ext (congrFun e)
  exact ⟨c,fun x => (congrArg (fun g : K →ₗ[ZMod 2] ZMod 2 => g x) E).symm⟩

set_option maxHeartbeats 4000000 in
theorem complete_trace (c a b : K) [Fintype Kˣ] :
    Part56KloostermanCRT.complete (fun x => (signZ2 (trK (c*x)):ℝ)) a b =
      (Part56KloostermanCurve.kloosterman (c*a) (c*b):ℝ) := by
  let e : Kˣ ≃ {x : K // x≠0} :=
    ⟨fun u => ⟨u.val,Units.ne_zero u⟩,fun x => Units.mk0 x.val x.property,
      fun _ => Units.ext rfl,fun _ => rfl⟩
  unfold Part56KloostermanCRT.complete Part56KloostermanCurve.kloosterman
  rw [Int.cast_sum]
  apply Fintype.sum_equiv e
  intro u
  change (signZ2 (trK (c*(a*(u:K)+b*(↑u⁻¹:K)))):ℝ) =
    (signZ2 (trK ((c*a)*(u:K)+(c*b)/(u:K))):ℝ)
  have H : c*(a*(u:K)+b*(↑u⁻¹:K)) = (c*a)*(u:K)+(c*b)/(u:K) := by
    rw [Units.val_inv_eq_inv_val,div_eq_mul_inv]
    ring
  rw [H]

end Trace

set_option maxHeartbeats 4000000 in
abbrev F := ZMod 2

set_option maxHeartbeats 4000000 in
private theorem phase_is_walsh {P : F[X]} (pm : P.Monic) (x : AdjoinRoot P) :
    ∃ b : F, walshSign b=phase x := by
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [phase_mk pm]
  unfold Part42c.primeSign
  exact ⟨_,rfl⟩

set_option maxHeartbeats 4000000 in
private def phaseBit {P : F[X]} (pm : P.Monic) : AdjoinRoot P →+ F where
  toFun x := Classical.choose (phase_is_walsh pm x)
  map_zero' := walsh_inj ((Classical.choose_spec (phase_is_walsh pm 0)).trans
    ((Part53FiniteGaussBinary.phase_zero pm).trans walshSign_zero.symm))
  map_add' x y := by
    apply walsh_inj
    rw [Classical.choose_spec (phase_is_walsh pm (x+y)),walshSign_add,
      Classical.choose_spec (phase_is_walsh pm x),Classical.choose_spec (phase_is_walsh pm y),
      phase_add pm]

set_option maxHeartbeats 4000000 in
theorem prime_phase_trace {P : F[X]} (pm : P.Monic) (pos : 0< P.natDegree)
    [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] [CharP (AdjoinRoot P) 2] :
    ∃ c : AdjoinRoot P, c≠0 ∧ ∀ x, phase x=(signZ2 (trK (c*x)):ℝ) := by
  obtain ⟨c,e⟩ := trace_representation (phaseBit pm)
  have Eq (x : AdjoinRoot P) : phase x=(signZ2 (trK (c*x)):ℝ) := by
    rw [←e x,←walsh_eq_sign]
    exact (Classical.choose_spec (phase_is_walsh pm x)).symm
  refine ⟨c,?_,Eq⟩
  intro cz
  obtain ⟨z,hz⟩ := phase_detect pm pos (1:AdjoinRoot P) one_ne_zero
  have h := Eq (z*1)
  rw [hz,cz,zero_mul,map_zero,signZ2_zero] at h
  norm_num at h

set_option maxHeartbeats 4000000 in
theorem prime_complete_as_kloosterman {P : F[X]} (pm : P.Monic) (pos : 0< P.natDegree)
    [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] [CharP (AdjoinRoot P) 2]
    [Fintype (AdjoinRoot P)ˣ] :
    ∃ c : AdjoinRoot P, c≠0 ∧ ∀ a b,
      Part56KloostermanCRT.complete (phase (m:=P)) a b =
        (Part56KloostermanCurve.kloosterman (c*a) (c*b):ℝ) := by
  obtain ⟨c,cn,E⟩ := prime_phase_trace pm pos
  refine ⟨c,cn,fun a b => ?_⟩
  rw [show phase (m:=P) = (fun x => (signZ2 (trK (c*x)):ℝ)) from funext E]
  exact complete_trace c a b

set_option maxHeartbeats 4000000 in
theorem prime_complete_bound_of_field_bound {P : F[X]} (pm : P.Monic) (pos : 0< P.natDegree)
    [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] [CharP (AdjoinRoot P) 2]
    [Fintype (AdjoinRoot P)ˣ]
    (bound : ∀ a b : AdjoinRoot P, a≠0 → b≠0 →
      |(Part56KloostermanCurve.kloosterman a b:ℝ)|≤2*Real.sqrt (Fintype.card (AdjoinRoot P):ℝ))
    {a b : AdjoinRoot P} (ha : a≠0) (hb : b≠0) :
    |Part56KloostermanCRT.complete (phase (m:=P)) a b|≤
      2*Real.sqrt (Fintype.card (AdjoinRoot P):ℝ) := by
  obtain ⟨c,cn,E⟩ := prime_complete_as_kloosterman pm pos
  rw [E]
  exact bound _ _ (mul_ne_zero cn ha) (mul_ne_zero cn hb)

end
end SuperPolyChar2.Part56PrimePhaseAdapter

end Part56PrimePhaseAdapter

-- Adapted for this bundle from SuperPolyChar2.Part63EvenPrimePhase. See entry for licenses and changes.
section Part63EvenPrimePhase
namespace SuperPolyChar2.Part63
open Polynomial GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] {P : K[X]}

set_option maxHeartbeats 4000000 in
theorem laurent_top_digit (pm : P.Monic) (pos : 0 < P.natDegree) (u : K[X]) :
    ((X*u) /ₘ P).coeff 0 = (u %ₘ P).coeff (P.natDegree-1) := by
  let R := u %ₘ P
  have hd : R.natDegree < P.natDegree := natDegree_modByMonic_lt u pm (by
    intro h
    rw [h, natDegree_one] at pos
    exact (Nat.lt_irrefl 0) pos)
  have de : X*u = X*R + P*(X*(u /ₘ P)) := by
    calc
      _ = X*(R + P*(u /ₘ P)) := congrArg (X * ·) (modByMonic_add_div u P).symm
      _ = _ := by ring
  rw [de, add_divByMonic, mul_divByMonic_cancel_left _ pm, coeff_add, coeff_X_mul_zero, add_zero]
  change ((X*R) /ₘ P).coeff 0 = R.coeff (P.natDegree-1)
  by_cases hz : R = 0
  · simp [hz]
  have hdeg : (X*R).natDegree = R.natDegree+1 := by
    rw [natDegree_mul X_ne_zero hz, natDegree_X, add_comm]
  by_cases h : R.natDegree+1 < P.natDegree
  · have lt : (X*R).degree < P.degree := by
      rw [degree_eq_natDegree (mul_ne_zero X_ne_zero hz), degree_eq_natDegree pm.ne_zero, hdeg]
      exact_mod_cast h
    rw [(divByMonic_eq_zero_iff pm).mpr lt, coeff_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
  · have eq : (X*R).natDegree = P.natDegree := by omega
    have hle : P.degree ≤ (X*R).degree := by
      rw [degree_eq_natDegree (mul_ne_zero X_ne_zero hz), degree_eq_natDegree pm.ne_zero, eq]
    have dz : ((X*R) /ₘ P).natDegree = 0 := by
      rw [natDegree_divByMonic _ pm, eq, Nat.sub_self]
    have de2 : P.natDegree-1 = R.natDegree := by omega
    calc
      _ = ((X*R) /ₘ P).leadingCoeff := (congrArg ((X*R) /ₘ P).coeff dz).symm
      _ = (X*R).leadingCoeff := leadingCoeff_divByMonic_of_monic pm hle
      _ = R.coeff (P.natDegree-1) := by
        rw [leadingCoeff_mul, leadingCoeff_X, one_mul, de2, coeff_natDegree]

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
def evenResidueBit (pm : P.Monic) : AdjoinRoot P →+ ZMod 2 where
  toFun x := trK (((AdjoinRoot.modByMonicHom pm) x).coeff (P.natDegree-1))
  map_zero' := by simp
  map_add' x y := by simp

set_option maxHeartbeats 4000000 in
def evenPrimePhase (pm : P.Monic) (x : AdjoinRoot P) : ℝ :=
  binaryTraceChar ℝ (evenResidueBit pm x)

set_option maxHeartbeats 4000000 in
theorem even_prime_phase_mk (pm : P.Monic) (a b : K[X]) :
    letI : Algebra (ZMod 2) K := ZMod.algebra K 2
    evenPrimePhase pm (AdjoinRoot.mk P a * AdjoinRoot.mk P b) =
      residueFTPhase (binaryTraceChar ℝ) P a b := by
  rw [← map_mul]
  rfl

set_option maxHeartbeats 4000000 in
theorem even_prime_phase_laurent (pm : P.Monic) (pos : 0 < P.natDegree) (u : K[X]) :
    evenPrimePhase pm (AdjoinRoot.mk P u) =
      binaryTraceChar ℝ (trK (((X*u) /ₘ P).coeff 0)) := by
  rw [laurent_top_digit pm pos]
  rfl

variable [Fintype K]

set_option maxHeartbeats 4000000 in
theorem even_residue_bit_detect (pm : P.Monic) (pos : 0 < P.natDegree) :
    ∃ x : AdjoinRoot P, evenResidueBit pm x = 1 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  obtain ⟨x, -, hx⟩ := residue_trace_detects (k := ZMod 2) pm
    (one_ne_zero : (1:K[X]) ≠ 0) (by simpa using pos)
  rw [one_mul] at hx
  exact ⟨AdjoinRoot.mk P x, hx⟩

open GoldbachF2tExp2CorrAux.Part1 Char2Chowla.Part25d1
open Part56KloostermanCRT Part56KloostermanDegenerate

omit [Fintype K] in

set_option maxHeartbeats 4000000 in
theorem even_prime_phase_eq_primeSign (pm : P.Monic) (pos : 0 < P.natDegree) (a b : K[X]) :
    evenPrimePhase pm (AdjoinRoot.mk P a * AdjoinRoot.mk P b) = Part44b.primeSign P a b := by
  rw [← map_mul, even_prime_phase_laurent pm pos]
  unfold Part44b.primeSign Part42b.frequencyWord
  rw [pow_one]
  rfl

set_option maxHeartbeats 4000000 in
theorem even_prime_phase_eq_binary {D : (ZMod 2)[X]} (dm : D.Monic)
    (pos : 0 < D.natDegree) (x : AdjoinRoot D) :
    evenPrimePhase dm x = Part53FiniteGaussBinary.phase x := by
  have ht : ∀ t : ZMod 2, trK t = t := by
    obtain ⟨z, hz⟩ := trK_ne_zero (K := ZMod 2)
    have bit : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases bit z with h0 | h1
    · rw [h0, map_zero] at hz
      exact False.elim (hz rfl)
    rw [h1] at hz
    intro t
    rcases bit t with rfl | rfl
    · exact map_zero _
    exact (bit _).resolve_left hz
  obtain ⟨u,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [Part53FiniteGaussBinary.phase_mk dm, even_prime_phase_laurent dm pos, ht]
  unfold Part42c.primeSign Part42b.frequencyWord
  rw [pow_one, one_mul]
  rfl

section Prime

variable [Fact (Irreducible P)] [Fintype (AdjoinRoot P)] [CharP (AdjoinRoot P) 2]

set_option maxHeartbeats 4000000 in
theorem even_prime_phase_trace (pm : P.Monic) (pos : 0 < P.natDegree) :
    ∃ c : AdjoinRoot P, c ≠ 0 ∧ ∀ x,
      evenPrimePhase pm x = (signZ2 (trK (c*x)):ℝ) := by
  obtain ⟨c,hc⟩ := Part56PrimePhaseAdapter.trace_representation (evenResidueBit pm)
  refine ⟨c, ?_, fun x => ?_⟩
  · intro cz
    obtain ⟨x,hx⟩ := even_residue_bit_detect pm pos
    rw [hc, cz, zero_mul, map_zero] at hx
    exact zero_ne_one hx
  · unfold evenPrimePhase
    rw [hc]
    change (if trK (c*x) = 0 then (1:ℝ) else -1) = _
    rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) (trK (c*x)) with h | h <;>
      norm_num [h, signZ2_zero, signZ2_one]

variable [Fintype (AdjoinRoot P)ˣ]

set_option maxHeartbeats 4000000 in
theorem even_prime_complete_as_kloosterman (pm : P.Monic) (pos : 0 < P.natDegree) :
    ∃ c : AdjoinRoot P, c ≠ 0 ∧ ∀ a b,
      complete (evenPrimePhase pm) a b =
        (Part56KloostermanCurve.kloosterman (c*a) (c*b):ℝ) := by
  obtain ⟨c, cn, E⟩ := even_prime_phase_trace pm pos
  refine ⟨c, cn, fun a b => ?_⟩
  rw [show evenPrimePhase pm = (fun x => (signZ2 (trK (c*x)):ℝ)) from funext E]
  exact Part56PrimePhaseAdapter.complete_trace c a b

set_option maxHeartbeats 4000000 in
theorem even_prime_complete_right_zero (pm : P.Monic) (pos : 0 < P.natDegree)
    (a : AdjoinRoot P) (ha : a ≠ 0) :
    complete (evenPrimePhase pm) a 0 = -1 := by
  obtain ⟨c, cn, E⟩ := even_prime_complete_as_kloosterman pm pos
  rw [E, mul_zero, kloosterman_right_zero _ (mul_ne_zero cn ha), Int.cast_neg, Int.cast_one]

set_option maxHeartbeats 4000000 in
theorem even_prime_complete_left_zero (pm : P.Monic) (pos : 0 < P.natDegree)
    (b : AdjoinRoot P) (hb : b ≠ 0) :
    complete (evenPrimePhase pm) 0 b = -1 := by
  obtain ⟨c, cn, E⟩ := even_prime_complete_as_kloosterman pm pos
  rw [E, mul_zero, kloosterman_left_zero _ (mul_ne_zero cn hb), Int.cast_neg, Int.cast_one]

set_option maxHeartbeats 4000000 in
theorem even_prime_complete_both_zero (pm : P.Monic) (pos : 0 < P.natDegree) :
    complete (evenPrimePhase pm) 0 0 = (Fintype.card (AdjoinRoot P):ℝ)-1 := by
  obtain ⟨c, -, E⟩ := even_prime_complete_as_kloosterman pm pos
  rw [E, mul_zero, kloosterman_both_zero, Int.cast_sub, Int.cast_natCast, Int.cast_one]

set_option maxHeartbeats 4000000 in
theorem even_prime_complete_bound_or_one_zero (pm : P.Monic) (pos : 0 < P.natDegree)
    {a b : AdjoinRoot P} (h : a ≠ 0 ∨ b ≠ 0) :
    |complete (evenPrimePhase pm) a b| ≤ 2*Real.sqrt (Fintype.card (AdjoinRoot P):ℝ) := by
  obtain ⟨c, cn, E⟩ := even_prime_complete_as_kloosterman pm pos
  rw [E]
  exact sharp_or_one_zero (h.imp (mul_ne_zero cn) (mul_ne_zero cn))

end Prime

set_option maxHeartbeats 4000000 in
theorem even_prime_complete_bound_mk (pm : P.Monic) (pi : Irreducible P)
    [Fintype (AdjoinRoot P)ˣ] {a b : K[X]} (h : ¬ P ∣ a ∨ ¬ P ∣ b) :
    |complete (evenPrimePhase pm) (AdjoinRoot.mk P a) (AdjoinRoot.mk P b)| ≤
      2*Real.sqrt ((Fintype.card K:ℝ)^P.natDegree) := by
  let _ : Fact (Irreducible P) := ⟨pi⟩
  let _ : Fintype (AdjoinRoot P) := Part46l4.residueFintype pm
  let _ : CharP (AdjoinRoot P) 2 :=
    charP_of_injective_algebraMap (algebraMap K (AdjoinRoot P)).injective 2
  have H := even_prime_complete_bound_or_one_zero pm pi.natDegree_pos
    (a := AdjoinRoot.mk P a) (b := AdjoinRoot.mk P b)
    (h.imp (mt AdjoinRoot.mk_eq_zero.mp) (mt AdjoinRoot.mk_eq_zero.mp))
  rw [GoldbachF2tExp2CorrAux.Part27a3A.card_adjoinRootK P, Nat.cast_pow] at H
  exact H

set_option maxHeartbeats 4000000 in
theorem even_prime_complete_bound_all (pm : P.Monic) (pi : Irreducible P)
    [Fintype (AdjoinRoot P)ˣ] (a b : K[X]) :
    |complete (evenPrimePhase pm) (AdjoinRoot.mk P a) (AdjoinRoot.mk P b)| ≤
      2*Real.sqrt ((Fintype.card K:ℝ)^P.natDegree) *
        (if P ∣ a ∧ P ∣ b then Real.sqrt ((Fintype.card K:ℝ)^P.natDegree) else 1) := by
  by_cases hab : P ∣ a ∧ P ∣ b
  · let _ : Fact (Irreducible P) := ⟨pi⟩
    let _ : Fintype (AdjoinRoot P) := Part46l4.residueFintype pm
    let _ : CharP (AdjoinRoot P) 2 :=
      charP_of_injective_algebraMap (algebraMap K (AdjoinRoot P)).injective 2
    have hq : (1:ℝ) ≤ (Fintype.card K:ℝ)^P.natDegree :=
      one_le_pow₀ (by exact_mod_cast Fintype.card_pos (α := K))
    rw [ite_eq_left hab, AdjoinRoot.mk_eq_zero.mpr hab.1, AdjoinRoot.mk_eq_zero.mpr hab.2,
      even_prime_complete_both_zero pm pi.natDegree_pos,
      GoldbachF2tExp2CorrAux.Part27a3A.card_adjoinRootK P, Nat.cast_pow, qK, mul_assoc, Real.mul_self_sqrt
        (by positivity), abs_of_nonneg (sub_nonneg.mpr hq)]
    linarith
  · rw [ite_eq_right hab, mul_one]
    exact even_prime_complete_bound_mk pm pi (not_and_or.mp hab)

end
end SuperPolyChar2.Part63

end Part63EvenPrimePhase

-- Adapted for this bundle from SuperPolyChar2.Part63EvenLaurentCRT. See entry for licenses and changes.
section Part63EvenLaurentCRT
namespace SuperPolyChar2.Part63

open Polynomial Finset Part56KloostermanCRT
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
private theorem even_quotient_cancel_factor {A B : K[X]} (ha : A.Monic) (hb : B.Monic)
    (x : K[X]) : (B*x)/ₘ(A*B) = x/ₘA := by
  classical
  let r := x %ₘ A
  let q := x /ₘ A
  have xeq : B*x=B*r+(A*B)*q := by
    have e : r+A*q=x := modByMonic_add_div x A
    rw [←e]
    ring
  have low : (B*r).degree < (A*B).degree := by
    by_cases rz : r=0
    · rw [rz,mul_zero,degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (ha.mul hb).ne_zero)
    · rw [degree_mul,degree_mul]
      have rdeg := degree_modByMonic_lt x ha
      have H : B.degree+r.degree < B.degree+A.degree := by
        rw [degree_eq_natDegree hb.ne_zero,degree_eq_natDegree rz,degree_eq_natDegree ha.ne_zero]
        rw [degree_eq_natDegree rz,degree_eq_natDegree ha.ne_zero] at rdeg
        have hR : r.natDegree< A.natDegree := by exact_mod_cast rdeg
        exact_mod_cast Nat.add_lt_add_left hR B.natDegree
      simpa only [add_comm A.degree B.degree] using H
  rw [xeq,add_divByMonic,(divByMonic_eq_zero_iff (ha.mul hb)).mpr low,
    mul_divByMonic_cancel_left _ (ha.mul hb),zero_add]

set_option maxHeartbeats 4000000 in
def evenResidueCRT {A B : K[X]} (h : IsCoprime A B) :
    AdjoinRoot (A*B) ≃+* AdjoinRoot A × AdjoinRoot B :=
  (Ideal.quotEquivOfEq (Ideal.span_singleton_mul_span_singleton A B).symm).trans
    (Ideal.quotientMulEquivQuotientProd (Ideal.span {A}) (Ideal.span {B})
      ((Ideal.isCoprime_span_singleton_iff A B).mpr h))

set_option maxHeartbeats 4000000 in
private theorem even_quot_crt_mk (A B : Ideal K[X]) (h : IsCoprime A B) (x : K[X]) :
    Ideal.quotientMulEquivQuotientProd A B h (Ideal.Quotient.mk (A*B) x) =
      (Ideal.Quotient.mk A x,Ideal.Quotient.mk B x) := by
  apply Prod.ext
  · rw [Ideal.quotientMulEquivQuotientProd_fst]; rfl
  · rw [Ideal.quotientMulEquivQuotientProd_snd]; rfl

set_option maxHeartbeats 4000000 in
@[simp] theorem evenResidueCRT_mk {A B : K[X]} (h : IsCoprime A B) (x : K[X]) :
    evenResidueCRT h (AdjoinRoot.mk (A*B) x)=(AdjoinRoot.mk A x,AdjoinRoot.mk B x) :=
  let c := (Ideal.isCoprime_span_singleton_iff A B).mpr h
  (congrArg (Ideal.quotientMulEquivQuotientProd (Ideal.span {A}) (Ideal.span {B}) c)
    (Ideal.quotEquivOfEq_mk (Ideal.span_singleton_mul_span_singleton A B).symm x)).trans
      (even_quot_crt_mk (Ideal.span {A}) (Ideal.span {B}) c x)

variable [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem even_laurent_phase_add {A : K[X]} (ha : A.Monic) (x y : AdjoinRoot A) :
    evenPrimePhase ha (x+y) = evenPrimePhase ha x * evenPrimePhase ha y := by
  unfold evenPrimePhase
  rw [map_add, (binaryTraceChar ℝ).map_add_eq_mul]

set_option maxHeartbeats 4000000 in
theorem even_laurent_phase_embed {A B : K[X]} (ha : A.Monic) (hb : B.Monic)
    (hA : 0 < A.natDegree) (hB : 0 < B.natDegree) (u : K[X]) :
    evenPrimePhase (ha.mul hb) (AdjoinRoot.mk (A*B) (B*u)) =
      evenPrimePhase ha (AdjoinRoot.mk A u) := by
  have hAB : 0 < (A*B).natDegree := by rw [ha.natDegree_mul hb]; omega
  rw [even_prime_phase_laurent _ hAB, even_prime_phase_laurent _ hA,
    show X*(B*u)=B*(X*u) by ring, even_quotient_cancel_factor ha hb]

set_option maxHeartbeats 4000000 in
theorem even_laurent_phase_crt {A B : K[X]} (ha : A.Monic) (hb : B.Monic)
    (hA : 0 < A.natDegree) (hB : 0 < B.natDegree) (cop : IsCoprime A B)
    {s t : K[X]} (bez : s*A+t*B=1) (x : AdjoinRoot (A*B)) :
    evenPrimePhase (ha.mul hb) x =
      evenPrimePhase ha (AdjoinRoot.mk A t * (evenResidueCRT cop x).1) *
      evenPrimePhase hb (AdjoinRoot.mk B s * (evenResidueCRT cop x).2) := by
  obtain ⟨z,rfl⟩ := AdjoinRoot.mk_surjective x
  have E : B*(t*z)+A*(s*z)=z := by linear_combination (z*bez)
  rw [evenResidueCRT_mk, ← map_mul, ← map_mul]
  calc
    _ = evenPrimePhase (ha.mul hb)
          (AdjoinRoot.mk (A*B) (B*(t*z)) + AdjoinRoot.mk (A*B) (A*(s*z))) := by
        rw [← map_add, E]
    _ = evenPrimePhase ha (AdjoinRoot.mk A (t*z)) *
        evenPrimePhase hb (AdjoinRoot.mk B (s*z)) := by
      rw [even_laurent_phase_add, even_laurent_phase_embed ha hb hA hB]
      have h2 := even_laurent_phase_embed hb ha hB hA (s*z)
      have hswap : ∀ (P : K[X]) (hp : P.Monic),
          evenPrimePhase hp (AdjoinRoot.mk P (A*(s*z))) = evenPrimePhase hb (AdjoinRoot.mk B (s*z)) →
          ∀ (Q : K[X]) (hPQ : P = Q) (hq : Q.Monic),
          evenPrimePhase hq (AdjoinRoot.mk Q (A*(s*z))) = evenPrimePhase hb (AdjoinRoot.mk B (s*z)) := by
        intro P hp hp' Q hPQ hq
        subst Q
        exact hp'
      rw [hswap (B*A) (hb.mul ha) h2 (A*B) (mul_comm B A) (ha.mul hb)]

set_option maxHeartbeats 4000000 in
theorem even_laurent_complete_crt {A B : K[X]} (ha : A.Monic) (hb : B.Monic)
    (hA : 0 < A.natDegree) (hB : 0 < B.natDegree) (cop : IsCoprime A B)
    [Fintype (AdjoinRoot (A*B))ˣ] [Fintype (AdjoinRoot A)ˣ] [Fintype (AdjoinRoot B)ˣ]
    {s t : K[X]} (bez : s*A+t*B=1) (a b : AdjoinRoot (A*B)) :
    complete (evenPrimePhase (ha.mul hb)) a b =
      complete (evenPrimePhase ha)
        (AdjoinRoot.mk A t*(evenResidueCRT cop a).1) (AdjoinRoot.mk A t*(evenResidueCRT cop b).1) *
      complete (evenPrimePhase hb)
        (AdjoinRoot.mk B s*(evenResidueCRT cop a).2) (AdjoinRoot.mk B s*(evenResidueCRT cop b).2) := by
  calc
    _ = complete (fun x => evenPrimePhase ha (AdjoinRoot.mk A t*(evenResidueCRT cop x).1) *
        evenPrimePhase hb (AdjoinRoot.mk B s*(evenResidueCRT cop x).2)) a b := by
      unfold complete
      apply sum_congr rfl
      intro u _
      exact even_laurent_phase_crt ha hb hA hB cop bez _
    _ = _ := by
      rw [complete_crt (evenResidueCRT cop) (fun x=> evenPrimePhase ha (AdjoinRoot.mk A t*x))
        (fun x=> evenPrimePhase hb (AdjoinRoot.mk B s*x))]
      unfold complete
      simp only [mul_add,mul_assoc]

end
end SuperPolyChar2.Part63

end Part63EvenLaurentCRT

-- Adapted for this bundle from SuperPolyChar2.Part53RaySeries. See entry for licenses and changes.
section Part53RaySeries
namespace SuperPolyChar2.Part53RaySeries
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1
open Part53HayesUnits
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]
local instance monicFintype (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n

set_option maxHeartbeats 4000000 in
abbrev Ray (M : K[X]) (k : ℕ) := (AdjoinRoot M)ˣ × (oneUnits (K:=K) k)

set_option maxHeartbeats 4000000 in
def point (M : K[X]) (k n : ℕ) (P : MonicDegK K n) : Option (Ray M k) :=
  if h : IsUnit (AdjoinRoot.mk M P.val) then some (h.unit,reverseUnit k P.property.1)
  else none

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
private theorem mk_residue_iff {M a b : K[X]} (hm : M.Monic) :
    AdjoinRoot.mk M a=AdjoinRoot.mk M b ↔ a %ₘ M=b %ₘ M := by
  constructor
  · intro h
    exact modByMonic_eq_of_dvd_sub hm (AdjoinRoot.mk_eq_mk.mp h)
  · intro h
    have mod_eq (r : K[X]) : AdjoinRoot.mk M (r %ₘ M)=AdjoinRoot.mk M r :=
      AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub r M)
    rw [←mod_eq a,←mod_eq b,h]

set_option maxHeartbeats 4000000 in
theorem fibre {M : K[X]} (hm : M.Monic) {k n : ℕ} (size : M.natDegree+k≤ n)
    (g : Ray M k) :
    ((univ : Finset (MonicDegK K n)).filter (fun P => point M k n P=some g)).card =
      qK K^(n-k-M.natDegree) := by
  obtain ⟨a,ha⟩ := AdjoinRoot.mk_surjective (g.1 : AdjoinRoot M)
  obtain ⟨u,hu⟩ := AdjoinRoot.mk_surjective
    (((g.2.val : (Trunc K k)ˣ):Trunc K k))
  let U := u %ₘ powerMod (K:=K) k
  have hm0 : (powerMod (K:=K) k).Monic := (monic_X (R:=K)).pow _
  have degree0 : (powerMod (K:=K) k).natDegree=k+1 := natDegree_X_pow _
  have mne : powerMod (K:=K) k≠1 := by
    intro h
    have E := congrArg natDegree h
    rw [degree0,natDegree_one] at E
    omega
  have Uk : U.natDegree≤ k := by
    have H := natDegree_modByMonic_lt u hm0 mne
    rw [degree0] at H
    exact Nat.lt_succ_iff.mp H
  have Uv : AdjoinRoot.mk (powerMod (K:=K) k) U =
      (((g.2.val : (Trunc K k)ˣ):Trunc K k)) := by
    exact (AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub u _)).trans hu
  have Uone : U.coeff 0=1 := by
    rw [←constant_mk k,Uv]
    have h := g.2.property
    change Units.map (constant (K:=K) k).toMonoidHom g.2.val=1 at h
    exact congrArg Units.val h
  have E (P : MonicDegK K n) : point M k n P=some g ↔
      P.val %ₘ M=a %ₘ M ∧
      AdjoinRoot.mk (powerMod (K:=K) k) P.val.reverse=
        AdjoinRoot.mk (powerMod (K:=K) k) U := by
    by_cases h : IsUnit (AdjoinRoot.mk M P.val)
    · simp only [point,dite_eq_left h,Option.some.injEq]
      constructor
      · intro z
        have h1 := congrArg (fun p : Ray M k => ((p.1 : (AdjoinRoot M)ˣ):AdjoinRoot M)) z
        dsimp at h1
        rw [←ha] at h1
        have h2 := congrArg (fun p : Ray M k => (((p.2.val : (Trunc K k)ˣ):Trunc K k))) z
        change (((reverseUnit k P.property.1).val : (Trunc K k)ˣ):Trunc K k)=_ at h2
        rw [reverseUnit_coe,←Uv] at h2
        exact ⟨(mk_residue_iff hm).mp h1,h2⟩
      · rintro ⟨hp₁,hp₂⟩
        apply Prod.ext
        · apply Units.ext
          rw [h.unit_spec,←ha]
          exact (mk_residue_iff hm).mpr hp₁
        · apply Subtype.ext
          apply Units.ext
          change (((reverseUnit k P.property.1).val : (Trunc K k)ˣ):Trunc K k)=_
          rw [reverseUnit_coe,←Uv]
          exact hp₂
    · simp only [point,dite_eq_right h,reduceCtorEq,false_iff]
      intro H
      have hh := (mk_residue_iff hm).mpr H.1
      exact h (hh.trans ha ▸ g.1.isUnit)
  simp_rw [E]
  exact Part53RayCount.class_count hm size U Uk Uone a

set_option maxHeartbeats 4000000 in
theorem coefficient_zero {M : K[X]} (hm : M.Monic) {k n : ℕ}
    (size : M.natDegree+k≤ n) (chi : Ray M k →* ℂ)
    (nonprincipal : ∃ g,chi g≠1) :
    (∑ P : MonicDegK K n, (point M k n P).elim 0 chi)=0 := by
  classical
  let : Fintype (AdjoinRoot M) := Part46l4.residueFintype hm
  let : Fintype (Trunc K k) := Part46l4.residueFintype ((monic_X (R:=K)).pow _)
  let : Fintype (Ray M k) := Fintype.ofFinite _
  let i := point M k n
  let f (z : Option (Ray M k)) : ℂ := z.elim 0 chi
  change (∑ P : MonicDegK K n,f (i P))=0
  rw [←Finset.sum_fiberwise (univ : Finset (MonicDegK K n)) i (fun P => f (i P))]
  have E (z : Option (Ray M k)) :
      (∑ t∈(univ : Finset (MonicDegK K n)).filter (fun P => i P=z), f (i t)) =
      ((((univ : Finset (MonicDegK K n)).filter (fun P => i P=z)).card:ℕ):ℂ)*f z := by
    rw [sum_congr rfl (fun P h => congrArg f (mem_filter.mp h).2),sum_const,nsmul_eq_mul]
  simp only [E]
  rw [Fintype.sum_option]
  simp only [f,i,Option.elim_none,mul_zero,zero_add,Option.elim_some]
  simp_rw [fibre hm size]
  rw [←mul_sum]
  obtain ⟨g,hg⟩ := nonprincipal
  have z := Part53ConductorFilter.translation_vanish (fun x => chi x) g (chi g) hg
    (fun x => by rw [map_mul,mul_comm])
  rw [z,mul_zero]

end
end SuperPolyChar2.Part53RaySeries

end Part53RaySeries

