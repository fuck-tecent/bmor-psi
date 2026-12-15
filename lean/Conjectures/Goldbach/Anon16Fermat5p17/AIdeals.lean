import Mathlib.Tactic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Localization.Submodule

section
/- Adapted from Anon16Fermat5p11.Part004 by bangbangcow. -/
namespace F517Half.Ideals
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

end F517Half.Ideals
end

section
/- Adapted from Anon16Fermat5p11.Part005 by bangbangcow. -/
namespace F517Half.Saturation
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
end F517Half.Saturation
end

section
/- Adapted from Anon16Fermat5p11.Part026 by bangbangcow. -/
namespace F517Half.GoodTwo
open Polynomial Submodule.IsPrincipal

abbrev K := ZMod 2
abbrev Curve (f : K[X]) := QuadraticAlgebra K[X] f 1
noncomputable abbrev embed (f : K[X]) : K[X] →+* Curve f := algebraMap _ _
noncomputable def sectionY (f v : K[X]) : Curve f := ⟨-v,1⟩
noncomputable def pairIdeal (f u v : K[X]) : Ideal (Curve f) :=
  Ideal.span {embed f u, sectionY f v}

def imIdeal {f : K[X]} (I : Ideal (Curve f)) : Ideal K[X] := by
  refine { carrier := {b | ∃ z ∈ I, z.im = b}, zero_mem' := ⟨0,I.zero_mem,rfl⟩, add_mem' := ?_, smul_mem' := ?_ }
  · rintro x y ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨z+w,I.add_mem hz hw,rfl⟩
  · rintro a b ⟨z,hz,rfl⟩
    refine ⟨embed f a*z,I.mul_mem_left _ hz,?_⟩
    change a*z.im+0*z.re+1*0*z.im=a*z.im
    ring

theorem spanPairHNF {f : K[X]} (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ (a b : K[X]) (z : Curve f), b ≠ 0 ∧ z.im = b ∧ b ∣ a ∧ b ∣ z.re ∧
      (∀ t, embed f t ∈ I ↔ a ∣ t) ∧ I = Ideal.span {embed f a,z} := by
  let a := generator (I.comap (embed f))
  let b := generator (imIdeal I)
  have ha : ∀ t, embed f t ∈ I ↔ a ∣ t :=
    fun _ => mem_iff_generator_dvd (I.comap (embed f))
  have hb : ∀ z ∈ I, b ∣ z.im :=
    fun z hz => (mem_iff_generator_dvd (imIdeal I)).mp ⟨z,hz,rfl⟩
  have hb' : ∀ z ∈ I, b ∣ z.re := by
    intro z hz
    have hh := hb _ (I.mul_mem_left (⟨0,1⟩ : Curve f) hz)
    change b ∣ 0*z.im+1*z.re+1*1*z.im at hh
    apply (dvd_add_left (hb z hz)).mp
    simpa using hh
  have h0 : b ≠ 0 := by
    intro e
    apply hi
    apply le_antisymm _ bot_le
    intro z hz
    rw [Submodule.mem_bot]
    apply QuadraticAlgebra.ext
    · exact zero_dvd_iff.mp ((congrArg (fun q : K[X] => q ∣ z.re) e).mp (hb' z hz))
    · exact zero_dvd_iff.mp ((congrArg (fun q : K[X] => q ∣ z.im) e).mp (hb z hz))
  obtain ⟨z,hz,hz'⟩ := (show ∃ z ∈ I, z.im = b from generator_mem (imIdeal I))
  have ha' := (ha a).mpr (dvd_refl _)
  refine ⟨a,b,z,h0,hz',hb' _ ha',hb' z hz,ha,?_⟩
  apply le_antisymm
  · intro t ht
    obtain ⟨c,hc⟩ := hb t ht
    let w := t - embed f c * z
    have hw : w ∈ I := I.sub_mem ht (I.mul_mem_left _ hz)
    have he : embed f w.re = w := by
      apply QuadraticAlgebra.ext
      · rfl
      · change 0=t.im-(c*z.im+0*z.re+1*0*z.im)
        rw [hc,hz'];ring
    have hw' := (ha w.re).mp (he.symm ▸ hw)
    obtain ⟨d,hd⟩ := hw'
    rw [hd,map_mul] at he
    exact Ideal.mem_span_pair.mpr ⟨embed f d,embed f c,by rw [mul_comm,he];unfold w;ring⟩
  · rw [Ideal.span_le]
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · exact ha'
    · exact hz

theorem normalPair {f : K[X]} (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ b u v : K[X], b ≠ 0 ∧ u ∣ f-(v^2-v) ∧
      I = Ideal.span {embed f b} * pairIdeal f u v := by
  obtain ⟨a,b,z,hb,hz,⟨u,hu⟩,⟨w,hw⟩,ha,hI⟩ := spanPairHNF I hi
  let v := -w
  have he : z = embed f b * sectionY f v := by
    apply QuadraticAlgebra.ext
    · change z.re=b*(-v)+f*0*1
      rw [hw];unfold v;ring
    · change z.im=b*1+0*(-v)+1*0*1
      rw [hz];ring
  refine ⟨b,u,v,hb,?_,?_⟩
  · have hl : (sectionY f v)*star (sectionY f v)=embed f (v^2-v-f) := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
      apply congrArg (embed f)
      rw [QuadraticAlgebra.norm_def]
      change (-v)*(-v)+1*(-v)*1-f*1*1=v^2-v-f
      ring
    have hz' : z ∈ I := by rw [hI]; exact Ideal.subset_span (by simp)
    have hh := I.mul_mem_right (star (sectionY f v)) hz'
    rw [he,mul_assoc,hl,← map_mul] at hh
    have hd := (ha _).mp hh
    rw [hu] at hd
    exact dvd_sub_comm.mp ((mul_dvd_mul_iff_left hb).mp hd)
  · rw [hI,he,hu,map_mul]
    unfold pairIdeal
    rw [Ideal.span_insert,Ideal.span_insert (embed f u),Ideal.mul_sup,
      Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton]


theorem ASNormNe {f : K[X]} (hd : f.natDegree=17) {z : Curve f} (hz : z ≠ 0) :
    QuadraticAlgebra.norm z ≠ 0 := by
  intro h
  rw [QuadraticAlgebra.norm_def] at h
  have hh : z.re^2+z.re*z.im=f*z.im^2 := by linear_combination h
  by_cases he : z.im=0
  · have he' : z.re = 0 := by
      by_contra h'
      exact pow_ne_zero 2 h' (by simpa [he] using hh)
    exact hz (QuadraticAlgebra.ext he' he)
  have hf : f ≠ 0 := by intro e; rw [e,natDegree_zero] at hd;omega
  have hA := natDegree_pow z.re 2
  have hB := natDegree_mul_le (p:=z.re) (q:=z.im)
  have hC := natDegree_mul hf (pow_ne_zero 2 he)
  rw [hd,natDegree_pow] at hC
  have h0 := natDegree_add_le (z.re^2) (z.re*z.im)
  rw [hh] at h0
  have hlt : (z.re*z.im).natDegree < (z.re^2).natDegree := by omega
  have ht := congrArg natDegree hh
  rw [natDegree_add_eq_left_of_natDegree_lt hlt] at ht
  omega

theorem ASDomain {f : K[X]} (hd : f.natDegree = 17) : IsDomain (Curve f) := by
  apply (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr
  refine ⟨⟨?_⟩, inferInstance⟩
  intro a b h
  by_contra! hh
  have hn := congrArg QuadraticAlgebra.norm h
  rw [map_mul,QuadraticAlgebra.norm_zero] at hn
  exact mul_ne_zero (ASNormNe hd hh.1) (ASNormNe hd hh.2) hn

theorem ASInverse {f : K[X]} (hd : f.natDegree = 17) (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ (J : Ideal (Curve f)) (d : Curve f), d ≠ 0 ∧ I*J = Ideal.span {d} := by
  obtain ⟨b,u,v,hb,hp,hI⟩ := normalPair I hi
  let l := sectionY f v
  let t := star l
  have hl : l ≠ 0 := fun e => one_ne_zero (show (1:K[X]) = 0 from congrArg QuadraticAlgebra.im e)
  have hn : QuadraticAlgebra.norm l = v^2-v-f := by
    rw [QuadraticAlgebra.norm_def]
    change (-v)*(-v)+1*(-v)*1-f*1*1=v^2-v-f
    ring
  have hu : u ≠ 0 := by
    intro e
    apply ASNormNe hd hl
    rw [hn]
    exact zero_dvd_iff.mp (by simpa [e] using (dvd_sub_comm.mp hp))
  have hs : l+t=1 := by
    change (⟨-v,1⟩ : Curve f) + star (⟨-v,1⟩ : Curve f) = 1
    rw [QuadraticAlgebra.star_mk]
    apply QuadraticAlgebra.ext
    · change -v+(-v+1*1)=1
      have h0 : (2:K[X])=0 := by
        rw [← map_ofNat (C : K →+* K[X]) 2,show (2:K)=0 by decide,map_zero]
      linear_combination -v*h0
    · change (1:K[X])+(-1)=0
      ring
  have hh : embed f u ∣ l*t := by
    change embed f u ∣ l * star l
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star,hn]
    exact map_dvd (embed f) (dvd_sub_comm.mp hp)
  have he := Ideals.productPair hh (by rw [hs]; exact isUnit_one)
  refine ⟨Ideal.span {embed f u,t},embed f (b*u),?_,?_⟩
  · exact fun e => mul_ne_zero hb hu (congrArg QuadraticAlgebra.re e)
  · rw [hI,mul_assoc,show pairIdeal f u v * Ideal.span {embed f u,t}=Ideal.span {embed f u} from he,
      Ideal.span_singleton_mul_span_singleton,map_mul]

variable {R T : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing T] [Algebra R T] {π : R} [IsLocalization.Away π T]

theorem underNonzero {k : Type*} [CommRing k] [IsDomain k] {φ : R →+* k}
    (hφ : RingHom.ker φ = Ideal.span {π}) {I : Ideal T} (hi : I ≠ ⊥) :
    (I.under R).map φ ≠ ⊥ := by
  intro e
  have hl := (Ideal.map_eq_bot_iff_le_ker φ).mp e
  have hs := Saturation.underSat hφ I
  have hle : I.under R ≤ RingHom.ker φ * I.under R := fun x hx => hs x hx (hl hx)
  have hall : I.under R ≤ ⨅ n : ℕ, RingHom.ker φ ^ n := by
    apply le_iInf
    intro n
    induction n with
    | zero => rw [pow_zero,Ideal.one_eq_top]; exact le_top
    | succ n ih =>
      rw [pow_succ']
      exact hle.trans (Ideal.mul_mono le_rfl ih)
  rw [Ideal.iInf_pow_eq_bot_of_isDomain _ (RingHom.ker_ne_top φ)] at hall
  apply hi
  rw [← IsLocalization.map_under (.powers π) T I,eq_bot_iff.mpr hall,Ideal.map_bot]

theorem underMulGoodTwo {f : K[X]} (hd : f.natDegree = 17) {φ : R →+* Curve f}
    (surj : Function.Surjective φ) (hπ : π ≠ 0) (hφ : RingHom.ker φ = Ideal.span {π})
    (I J : Ideal T) :
    (I*J).under R = I.under R * J.under R := by
  let _ := ASDomain hd
  by_cases hi : I = ⊥
  · rw [hi,Ideal.bot_mul]
    have h0 : (⊥ : Ideal T).under R = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hx
      rw [Ideal.mem_under,Submodule.mem_bot] at hx
      rw [Submodule.mem_bot]
      obtain ⟨m,hm⟩ := (IsLocalization.map_eq_zero_iff (.powers π) T x).mp hx
      obtain ⟨n,hn⟩ := m.prop
      rw [← hn] at hm
      exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero n hπ)
    rw [h0,Ideal.bot_mul]
  obtain ⟨C,d,hd0,hc⟩ := ASInverse hd _ (underNonzero hφ hi)
  exact Saturation.underMul surj hπ hφ I J hd0 hc


theorem underPowGoodTwo {f : K[X]} (hd : f.natDegree = 17) {φ : R →+* Curve f}
    (surj : Function.Surjective φ) (hπ : π ≠ 0) (hφ : RingHom.ker φ = Ideal.span {π})
    (I : Ideal T) (n : ℕ) : (I^n).under R = (I.under R)^n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Ideal.one_eq_top,Ideal.one_eq_top]
    exact Ideal.comap_top
  | succ n ih => rw [pow_succ,pow_succ,underMulGoodTwo hd surj hπ hφ,ih]

end F517Half.GoodTwo
end

section
/- Adapted from Anon16Fermat5p11.Part041 by bangbangcow. -/
namespace F517Half.LocalTwo
open Polynomial
open GoodTwo

noncomputable section
def primeTwo := RingHom.ker (Int.castRingHom K)
instance : primeTwo.IsPrime := RingHom.ker_isPrime _
abbrev M := primeTwo.primeCompl
abbrev B := Localization.AtPrime primeTwo

theorem oddUnit (m : M) : IsUnit (Int.castRingHom K m) :=
  isUnit_iff_ne_zero.mpr m.prop

theorem oddUnitQ (m : M) : IsUnit (Int.castRingHom ℚ m) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  have e : m.val = 0 := Int.cast_eq_zero.mp h
  exact m.prop (by rw [e];exact primeTwo.zero_mem)

def down : B →+* K := IsLocalization.lift oddUnit
def up : B →+* ℚ := IsLocalization.lift oddUnitQ

theorem downSurj : Function.Surjective down := by
  intro x
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  exact ⟨a,map_intCast _ a⟩

theorem downKer {b : B} : down b=0 ↔ 2 ∣ b := by
  constructor
  · intro h
    obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq M b
    have hs := (IsLocalization.lift_mk'_spec (S:=B) oddUnit a 0 s).mp h
    rw [mul_zero] at hs
    have h2 : (2:ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp hs
    have hh := map_dvd (algebraMap ℤ B) h2
    rw [map_ofNat,← IsLocalization.mk'_spec B a s] at hh
    exact (IsLocalization.map_units B s).dvd_mul_right.mp hh
  · rintro ⟨c,rfl⟩
    rw [map_mul,map_ofNat,show (2:K)=0 by decide,zero_mul]

theorem upInj : Function.Injective up := by
  apply (IsLocalization.lift_injective_iff (S:=B) oddUnitQ).mpr
  intro a b
  constructor
  · intro h
    have hh := congrArg up h
    unfold up at hh
    rwa [IsLocalization.lift_eq,IsLocalization.lift_eq] at hh
  · intro h
    exact congrArg _ (Int.cast_injective (α:=ℚ) h)

theorem clearQ (x : ℚ) : ∃ (n : ℕ) (b : B), x*2^n=up b := by
  obtain ⟨n,m,hm,hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd x.den_ne_zero 2 (by decide)
  have hm' : (m : ℤ) ∈ M := by
    change (m:ℤ) ∉ RingHom.ker (Int.castRingHom K)
    rw [RingHom.mem_ker]
    change ¬ ((m:ℤ):ZMod 2)=0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hm
  let s : M := ⟨m,hm'⟩
  refine ⟨n,IsLocalization.mk' B x.num s,?_⟩
  symm
  apply (IsLocalization.lift_mk'_spec (S:=B) oddUnitQ _ _ _).mpr
  change (x.num:ℚ)=((m:ℤ):ℚ)*(x*2^n)
  have hx := Rat.num_div_den x
  rw [div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den:ℚ) ≠ 0), hd] at hx
  push_cast at hx ⊢
  rw [hx];ring

def upP : B[X] →+* ℚ[X] := Polynomial.mapRingHom up
def downP : B[X] →+* K[X] := Polynomial.mapRingHom down
theorem upPInj : Function.Injective upP := Polynomial.map_injective up upInj
theorem downPSurj : Function.Surjective downP := Polynomial.map_surjective down downSurj

theorem downPKer {p : B[X]} : downP p=0 ↔ 2 ∣ p := by
  rw [← map_ofNat (C : B →+* B[X]) 2, C_dvd_iff_dvd_coeff]
  change p.map down=0 ↔ _
  simp only [← downKer]
  constructor
  · intro h i
    rw [← coeff_map,h,coeff_zero]
  · intro h
    ext i
    rw [coeff_map,h,coeff_zero]

theorem clearP (p : ℚ[X]) : ∃ (n : ℕ) (b : B[X]), p*2^n=upP b := by
  let _ : Algebra B ℚ := up.toAlgebra
  have _ : IsLocalization.Away (2:B) ℚ := by
    apply IsLocalization.Away.mk
    · change IsUnit (up 2)
      rw [map_ofNat]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    · intro x
      change ∃ n : ℕ, ∃ b : B, x*up 2^n=up b
      rw [map_ofNat]
      exact clearQ x
    · intro a b h
      exact ⟨0,by rw [upInj (show up a=up b from h)]⟩
  let _ := Polynomial.algebra B ℚ
  have hp := Polynomial.isLocalization (Submonoid.powers (2:B)) ℚ
  rw [Submonoid.map_powers,map_ofNat] at hp
  have _ : IsLocalization.Away (2:B[X]) ℚ[X] := hp
  have he := IsLocalization.Away.surj (2:B[X]) p
  rw [map_ofNat] at he
  exact he

end
end F517Half.LocalTwo
end

section
/- Adapted from Anon16Fermat5p11.Part052 by bangbangcow. -/
namespace F517Half.LocalTwo
open Polynomial GoodTwo
noncomputable section

def translate {D E : Type*} [CommRing D] [CommRing E] (φ : D →+* E)
    {A B : D} {F G : E} (c : E)
    (ha : φ A = F+G*c-c^2) (hb : φ B = G-2*c) :
    QuadraticAlgebra D A B →+* QuadraticAlgebra E F G where
  toFun z := ⟨φ z.re-c*φ z.im,φ z.im⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · change φ 1-c*φ 0 = 1
      rw [map_one,map_zero,mul_zero,sub_zero]
    · exact map_zero _
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp; ring
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp [ha,hb] <;> ring

abbrev Fiber := GoodTwo.Curve (X^17+1)
end
end F517Half.LocalTwo
end
