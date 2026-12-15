import Mathlib.Tactic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Away.Basic

section
namespace F519Half.Ideals
open Polynomial

theorem productPair {R : Type*} [CommRing R] {u v w : R}
    (h : u ∣ v*w) (hs : IsUnit (v+w)) :
    Ideal.span {u,v} * Ideal.span {u,w} = Ideal.span {u} := by
  apply le_antisymm
  · rw [Ideal.span_pair_mul_span_pair, Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases hr with rfl|rfl|rfl|rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact h
  · let I : Ideal R := Ideal.span {u,v}
    let J : Ideal R := Ideal.span {u,w}
    have h1 : v*u ∈ I*J := Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have h2 : u*w ∈ I*J := Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have hh : (v+w)*u ∈ I*J := by
      rw [add_mul, mul_comm w]
      exact (I*J).add_mem h1 h2
    obtain ⟨a,ha⟩ := hs.exists_left_inv
    rw [Ideal.span_singleton_le_iff_mem]
    have ht := (I*J).mul_mem_left a hh
    rwa [← mul_assoc, ha, one_mul] at ht

abbrev Curve (f : ℚ[X]) := QuadraticAlgebra ℚ[X] f 0
noncomputable abbrev embed (f : ℚ[X]) : ℚ[X] →+* Curve f := algebraMap _ _
noncomputable abbrev conjugate (f : ℚ[X]) : Curve f ≃ₐ[ℚ[X]] Curve f := QuadraticAlgebra.starAlgEquiv
noncomputable def linear (f : ℚ[X]) (y : ℚ) : Curve f := ⟨-C y, 1⟩
noncomputable def pointIdeal (f : ℚ[X]) (x y : ℚ) : Ideal (Curve f) :=
  Ideal.span {embed f (X-C x), linear f y}

private theorem normLinear (f : ℚ[X]) (y : ℚ) :
    QuadraticAlgebra.norm (linear f y) = C y ^2 - f := by
  rw [QuadraticAlgebra.norm_def]
  change (-C y)*(-C y) + 0*(-C y)*1 - f*1*1 = _
  ring

theorem productConjugate (f : ℚ[X]) {x y : ℚ} (hp : f.eval x = y^2) (hy : y ≠ 0) :
    pointIdeal f x y * Ideal.map (conjugate f) (pointIdeal f x y) =
    Ideal.span {embed f (X-C x)} := by
  have h1 : conjugate f (embed f (X-C x)) = embed f (X-C x) :=
    (conjugate f).commutes _
  unfold pointIdeal
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, h1]
  apply productPair
  · have hdiv : X-C x ∣ C y^2 - f := by
      rw [dvd_iff_isRoot]
      change (C y^2 - f).eval x = 0
      simp [hp]
    change embed f (X-C x) ∣ linear f y * star (linear f y)
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, normLinear]
    exact map_dvd (embed f) hdiv
  · have hh : linear f y + conjugate f (linear f y) = embed f (C (-(y+y))) := by
      change (⟨-C y,1⟩ : Curve f) + star (⟨-C y,1⟩ : Curve f) =
        (⟨C (-(y+y)), 0⟩ : Curve f)
      rw [QuadraticAlgebra.star_mk]
      ext <;> simp
    rw [hh]
    have hy' : -(y+y) ≠ 0 := by exact neg_ne_zero.mpr (by rw [← two_mul]; exact mul_ne_zero (by norm_num) hy)
    exact ((isUnit_iff_ne_zero.mpr hy').map C).map (embed f)

theorem reflectDvd (f p q : ℚ[X]) (h : embed f p ∣ embed f q) : p ∣ q := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z.re,?_⟩
  have hh := congrArg QuadraticAlgebra.re hz
  rw [QuadraticAlgebra.re_mul] at hh
  change q = p * z.re + f * 0 * z.im at hh
  simpa using hh

theorem powerNorm (f : ℚ[X]) {x y : ℚ} (hp : f.eval x = y^2) (hy : y ≠ 0)
    (n : ℕ) (h : Submodule.IsPrincipal ((pointIdeal f x y)^n : Ideal (Curve f))) :
    ∃ (A B : ℚ[X]) (c : ℚ), c ≠ 0 ∧ A^2 - f * B^2 = C c * (X-C x)^n := by
  let z := Submodule.IsPrincipal.generator ((pointIdeal f x y)^n : Ideal (Curve f))
  have hz : Ideal.span {z} = (pointIdeal f x y)^n := Ideal.span_singleton_generator _
  have hstar := congrArg (Ideal.map (conjugate f)) hz
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_pow] at hstar
  have hbase : Ideal.span {embed f (QuadraticAlgebra.norm z)} =
      Ideal.span {embed f ((X-C x)^n)} := by
    change Ideal.span {algebraMap ℚ[X] (Curve f) (QuadraticAlgebra.norm z)} = _
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    change Ideal.span {z * conjugate f z} = _
    rw [← Ideal.span_singleton_mul_span_singleton, hz, hstar, ← mul_pow,
      productConjugate f hp hy, Ideal.span_singleton_pow, map_pow]
  have hass := associated_of_dvd_dvd
    (reflectDvd f _ _ (Ideal.span_singleton_le_span_singleton.mp hbase.le))
    (reflectDvd f _ _ (Ideal.span_singleton_le_span_singleton.mp hbase.ge))
  obtain ⟨w,hw⟩ := hass
  obtain ⟨c,hc,hc'⟩ := Polynomial.isUnit_iff.mp w.isUnit
  refine ⟨z.re,z.im,c,hc.ne_zero,?_⟩
  rw [hc',mul_comm (w : ℚ[X]),hw,QuadraticAlgebra.norm_def]
  ring

end F519Half.Ideals
end

section
namespace F519Half.Saturation
variable {R k : Type*} [CommRing R] [CommRing k] [IsDomain k]

def Saturated (φ : R →+* k) (I : Ideal R) : Prop :=
  ∀ x ∈ I, φ x = 0 → x ∈ RingHom.ker φ * I

omit [IsDomain k] in
theorem factorMod {φ : R →+* k} (surj : Function.Surjective φ)
    {I : Ideal R} {C : Ideal k} {d : k}
    (hc : I.map φ*C=Ideal.span {d}) {c : k} (h : c ∈ C)
    {a : R} (ha : a ∈ I) : ∃ p : R, d*φ p=φ a*c := by
  have hh := Ideal.mul_mem_mul (Ideal.mem_map_of_mem φ ha) h
  rw [hc, Ideal.mem_span_singleton] at hh
  obtain ⟨y,hy⟩ := hh
  obtain ⟨p,rfl⟩ := surj y
  exact ⟨p,hy.symm⟩

theorem linearize {φ : R →+* k} (surj : Function.Surjective φ)
    {I J : Ideal R} (hi : Saturated φ I) {C : Ideal k} {d : k} (hd : d ≠ 0)
    (hc : I.map φ*C=Ideal.span {d}) {c : k} (h : c ∈ C)
    {a p : R} (ha : a ∈ I) (hp : d*φ p=φ a*c) {x : R} (hx : x ∈ I*J) :
    ∃ z ∈ J, d*φ z=φ x*c ∧ p*x-a*z ∈ RingHom.ker φ*(I*J) := by
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro i hi' j hj'
    obtain ⟨b,hb⟩ := factorMod surj hc h hi'
    refine ⟨b*j,J.mul_mem_left _ hj',?_,?_⟩
    · rw [map_mul,map_mul];linear_combination φ j*hb
    · have e : p*i-a*b ∈ RingHom.ker φ*I := by
        apply hi _ (I.sub_mem (I.mul_mem_left _ hi') (I.mul_mem_right _ ha))
        apply mul_left_cancel₀ hd
        rw [map_sub,map_mul,map_mul]
        linear_combination φ i*hp-φ a*hb
      rw [← mul_assoc p i,← mul_assoc a b,← sub_mul,← mul_assoc]
      exact Ideal.mul_mem_mul e hj'
  · intro x y ih ih'
    obtain ⟨s,hs,h1,h2⟩ := ih
    obtain ⟨t,ht,h3,h4⟩ := ih'
    refine ⟨s+t,J.add_mem hs ht,?_,?_⟩
    · rw [map_add,map_add];linear_combination h1+h3
    · rw [show p*(x+y)-a*(s+t) = (p*x-a*s)+(p*y-a*t) by ring]
      exact (RingHom.ker φ*(I*J)).add_mem h2 h4

theorem saturatedMul {φ : R →+* k} (surj : Function.Surjective φ)
    {I J : Ideal R} (hi : Saturated φ I) (hj : Saturated φ J)
    {C : Ideal k} {d : k} (hd : d ≠ 0) (hc : I.map φ*C=Ideal.span {d}) :
    Saturated φ (I*J) := by
  intro x hx hx0
  let P := RingHom.ker φ*(I*J)
  have hmem : d ∈ I.map φ*C := by rw [hc];exact Ideal.subset_span (by simp)
  have h1 : ∃ p : R, d*φ p=d ∧ p*x ∈ P := by
    refine Submodule.mul_induction_on (C:=fun y => ∃ p : R, d*φ p=y ∧ p*x ∈ P) hmem ?_ ?_
    · intro b hb c h
      obtain ⟨a,ha,rfl⟩ := (Ideal.mem_map_iff_of_surjective φ surj).mp hb
      obtain ⟨p,hp⟩ := factorMod surj hc h ha
      obtain ⟨z,hz,hz',he⟩ := linearize surj hi hd hc h ha hp hx
      have hz0 : φ z=0 := by apply mul_left_cancel₀ hd; rw [hz',hx0,zero_mul,mul_zero]
      have h2 : a*z ∈ P := by
        unfold P
        rw [← mul_assoc,mul_comm (RingHom.ker φ),mul_assoc]
        exact Ideal.mul_mem_mul ha (hj _ hz hz0)
      exact ⟨p,hp,by simpa using P.add_mem he h2⟩
    · intro a b ih ih'
      obtain ⟨u,hu,hu'⟩ := ih
      obtain ⟨v,hv,hv'⟩ := ih'
      exact ⟨u+v, by rw [map_add,mul_add,hu,hv],by rw [add_mul]; exact P.add_mem hu' hv'⟩
  obtain ⟨p,hp,hp'⟩ := h1
  have h2 : 1-p ∈ RingHom.ker φ := by
    have hp1 : φ p=1 := mul_left_cancel₀ hd (by rw [hp,mul_one])
    rw [RingHom.mem_ker,map_sub,map_one,hp1,sub_self]
  have hh := P.add_mem (Ideal.mul_mem_mul h2 hx) hp'
  rwa [sub_mul,one_mul,sub_add_cancel] at hh


section Away
variable {T : Type*} [CommRing T] [Algebra R T] {π : R} [IsLocalization.Away π T]
variable {φ : R →+* k}
omit [IsDomain k] in
theorem underSat (hφ : RingHom.ker φ = Ideal.span {π}) (I : Ideal T) :
    Saturated φ (I.under R) := by
  intro x hx hx0
  have h : x ∈ Ideal.span {π} := hφ ▸ (show x ∈ RingHom.ker φ from hx0)
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp h
  rw [hy,hφ,Ideal.mem_span_singleton_mul]
  refine ⟨y,?_,rfl⟩
  rw [Ideal.mem_under,hy,map_mul] at hx
  exact (I.unit_mul_mem_iff_mem (IsLocalization.Away.algebraMap_isUnit π)).mp hx

omit [IsDomain k] in
theorem cancelSat [IsDomain R] (hπ : π ≠ 0) (hφ : RingHom.ker φ = Ideal.span {π})
    {I : Ideal R} (hi : Saturated φ I) (x : R) (hx : π*x ∈ I) : x ∈ I := by
  have h : π*x ∈ RingHom.ker φ := by
    rw [hφ,Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have hh := hi _ hx h
  rw [hφ,Ideal.mem_span_singleton_mul] at hh
  obtain ⟨y,hy,he⟩ := hh
  exact (mul_left_cancel₀ hπ he) ▸ hy

theorem underMul [IsDomain R] (surj : Function.Surjective φ)
    (hπ : π ≠ 0) (hφ : RingHom.ker φ = Ideal.span {π})
    (I J : Ideal T) {C : Ideal k} {d : k} (hd : d ≠ 0)
    (hc : (I.under R).map φ*C=Ideal.span {d}) :
    (I*J).under R = I.under R * J.under R := by
  have hs := saturatedMul surj (underSat hφ I) (underSat hφ J) hd hc
  have hm : Ideal.map (algebraMap R T) (I.under R * J.under R) = I*J := by
    rw [Ideal.map_mul,IsLocalization.map_under (.powers π),IsLocalization.map_under (.powers π)]
  rw [← hm]
  apply le_antisymm _ Ideal.le_comap_map
  intro x hx
  obtain ⟨y,⟨n,rfl⟩,hy⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers π) T _ x).mp hx
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    change π^(n+1)*x ∈ I.under R * J.under R at hy
    rw [pow_succ',mul_assoc] at hy
    exact ih (cancelSat hπ hφ hs _ hy)

end Away
end F519Half.Saturation
end
