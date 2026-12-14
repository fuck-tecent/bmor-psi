import Conjectures.Goldbach.Anon16Fermat5p7.Part060

section
namespace F57Half.Ideals
open Polynomial Submodule.IsPrincipal

def imIdeal {f : ℚ[X]} (I : Ideal (Curve f)) : Ideal ℚ[X] := by
  refine { carrier := {b | ∃ z ∈ I, z.im = b}, zero_mem' := ⟨0,I.zero_mem,rfl⟩, add_mem' := ?_, smul_mem' := ?_ }
  · rintro x y ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨z+w,I.add_mem hz hw,rfl⟩
  · rintro a b ⟨z,hz,rfl⟩
    refine ⟨embed f a*z,I.mul_mem_left _ hz,?_⟩
    change a*z.im+0*z.re+0*0*z.im=a*z.im
    ring

theorem spanPairHNF {f : ℚ[X]} (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ (a b : ℚ[X]) (z : Curve f), b ≠ 0 ∧ z.im = b ∧ b ∣ a ∧ b ∣ z.re ∧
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
    change b ∣ 0*z.im+1*z.re+0*1*z.im at hh
    simpa using hh
  have h0 : b ≠ 0 := by
    intro e
    apply hi
    apply le_antisymm _ bot_le
    intro z hz
    rw [Submodule.mem_bot]
    apply QuadraticAlgebra.ext
    · exact zero_dvd_iff.mp ((congrArg (fun q : ℚ[X] => q ∣ z.re) e).mp (hb' z hz))
    · exact zero_dvd_iff.mp ((congrArg (fun q : ℚ[X] => q ∣ z.im) e).mp (hb z hz))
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
      · change 0=t.im-(c*z.im+0*z.re+0*0*z.im)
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

theorem normalPair {f : ℚ[X]} (I : Ideal (Curve f)) (hi : I ≠ ⊥) :
    ∃ b u v : ℚ[X], b ≠ 0 ∧ u ∣ f-v^2 ∧
      I = Ideal.span {embed f b} * pairIdeal f u v := by
  obtain ⟨a,b,z,hb,hz,⟨u,hu⟩,⟨w,hw⟩,ha,hI⟩ := spanPairHNF I hi
  let v := -w
  have he : z = embed f b * sectionY f v := by
    apply QuadraticAlgebra.ext
    · change z.re=b*(-v)+f*0*1
      rw [hw];unfold v;ring
    · change z.im=b*1+0*(-v)+0*0*1
      rw [hz];ring
  refine ⟨b,u,v,hb,?_,?_⟩
  · have hl : (sectionY f v)*star (sectionY f v)=embed f (v^2-f) := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
      apply congrArg (embed f)
      rw [QuadraticAlgebra.norm_def]
      change (-v)*(-v)+0*(-v)*1-f*1*1=v^2-f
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


theorem separableTriple {f u g v : ℚ[X]} (hsep : IsCoprime f (derivative f))
    (hf : f=v^2+u*g) : ∃ a b c : ℚ[X], a*u+b*g+c*v=1 := by
  obtain ⟨p,q,h⟩ := hsep
  rw [hf] at h
  simp only [map_add,derivative_mul,derivative_pow,Nat.cast_ofNat,map_ofNat] at h
  exact ⟨p*g+q*derivative g, q*derivative u,p*v+2*q*derivative v,by linear_combination h⟩

theorem pairDrop {f u g v : ℚ[X]} (hsep : IsCoprime f (derivative f))
    (hf : f=v^2+u*g) :
    pairIdeal f u v * pairIdeal f g v = Ideal.span {sectionY f v} := by
  let φ := embed f
  let l := sectionY f v
  have hl : φ u * φ g = l*(l+φ (2*v)) := by
    rw [← map_mul]
    change (⟨u*g,0⟩ : Curve f) = (⟨-v,1⟩ : Curve f) * (⟨-v,1⟩ + ⟨2*v,0⟩ : Curve f)
    apply QuadraticAlgebra.ext
    · change u*g = -v*(-v+2*v)+f*1*(1+0)
      rw [hf];ring
    · change 0 = (-v)*(1+0)+1*(-v+2*v)+0*1*(1+0)
      ring
  unfold pairIdeal
  rw [Ideal.span_pair_mul_span_pair]
  let P := Ideal.span {φ u*φ g, φ u*l, l*φ g, l*l}
  change P = Ideal.span {l}
  apply le_antisymm
  · unfold P
    rw [Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe,Ideal.mem_span_singleton]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨_,hl⟩
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
  · rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨a,b,c,h⟩ := separableTriple hsep hf
    have he := congrArg φ h
    simp only [map_add,map_mul,map_one] at he
    have h2 : IsUnit (2:ℚ[X]) := by
      convert (isUnit_iff_ne_zero.mpr (show (2:ℚ) ≠ 0 by norm_num)).map (C : ℚ →+* ℚ[X]) using 1
      rw [map_ofNat]
    obtain ⟨d,hd⟩ := (h2.map φ).exists_left_inv
    have h1 : φ u*l ∈ P := Ideal.subset_span (by simp)
    have h3 : l*φ g ∈ P := Ideal.subset_span (by simp)
    have h4 : φ u*φ g ∈ P := Ideal.subset_span (by simp)
    have h5 : l*l ∈ P := Ideal.subset_span (by simp)
    rw [show l=φ a*(φ u*l)+φ b*(l*φ g)+(φ c*d)*(φ u*φ g-l*l) by
      rw [hl,map_mul]
      linear_combination -l*he - φ c*l*φ v*hd]
    exact P.add_mem (P.add_mem (P.mul_mem_left _ h1) (P.mul_mem_left _ h3))
      (P.mul_mem_left _ (P.sub_mem h4 h5))

end F57Half.Ideals
end

section
namespace F57Half.Ideals
open Polynomial

theorem notFSquare {f : ℚ[X]} (hd : f.natDegree=7) (v : ℚ[X]) : f-v^2 ≠ 0 := by
  intro e
  have hh := congrArg natDegree (sub_eq_zero.mp e)
  rw [hd,natDegree_pow] at hh
  omega

theorem curveNormNe {f : ℚ[X]} (hd : f.natDegree=7) {z : Curve f} (hz : z ≠ 0) :
    QuadraticAlgebra.norm z ≠ 0 := by
  intro h
  rw [QuadraticAlgebra.norm_def] at h
  have hh : z.re^2=f*z.im^2 := by linear_combination h
  by_cases he : z.im=0
  · have he' : z.re = 0 := by
      by_contra h'
      exact pow_ne_zero 2 h' (by rw [hh,he];ring)
    exact hz (QuadraticAlgebra.ext he' he)
  have hf : f ≠ 0 := by intro e; rw [e,natDegree_zero] at hd;omega
  have hh' := congrArg natDegree hh
  rw [natDegree_pow,natDegree_mul hf (pow_ne_zero 2 he),hd,natDegree_pow] at hh'
  omega

theorem curveMulNe {f : ℚ[X]} (hd : f.natDegree=7) {z w : Curve f} (hz : z ≠ 0) (hw : w ≠ 0) :
    z*w ≠ 0 := by
  intro h
  have hh := congrArg QuadraticAlgebra.norm h
  rw [map_mul,QuadraticAlgebra.norm_zero] at hh
  exact mul_ne_zero (curveNormNe hd hz) (curveNormNe hd hw) hh

theorem pairNormalize (f u v : ℚ[X]) : pairIdeal f u v = pairIdeal f (normalize u) v := by
  have he : Ideal.span {embed f u} = Ideal.span {embed f (normalize u)} := by
    apply le_antisymm
    · exact Ideal.span_singleton_le_span_singleton.mpr (map_dvd (embed f) (normalize_dvd_iff.mpr dvd_rfl))
    · exact Ideal.span_singleton_le_span_singleton.mpr (map_dvd (embed f) (dvd_normalize_iff.mpr dvd_rfl))
  unfold pairIdeal
  rw [Ideal.span_insert,Ideal.span_insert (embed f (normalize u)),he]

def SquareInput (f : ℚ[X]) : Prop :=
  ∀ u v : ℚ[X], u.Monic → 1 ≤ u.natDegree → u.natDegree ≤ 3 →
    v.natDegree < u.natDegree → u ∣ f-v^2 →
    IsSquare (AdjoinRoot.mk f ((-1)^u.natDegree*u))

def HasHalf {f : ℚ[X]} (I : Ideal (Curve f)) : Prop :=
  ∃ (J : Ideal (Curve f)) (s : Curve f), s ≠ 0 ∧ I * J^2 = Ideal.span {s}

theorem halfPairAll {f : ℚ[X]} (hf : f.Monic) (hd : f.natDegree=7) (hir : Irreducible f)
    (hs : SquareInput f) (u v : ℚ[X]) (hp : u ∣ f-v^2) : HasHalf (pairIdeal f u v) := by
  have hsep : IsCoprime f (derivative f) := hir.separable
  have hu : u ≠ 0 := ne_zero_of_dvd_ne_zero (notFSquare hd v) hp
  by_cases hz : u.natDegree = 0
  · rw [pairNormalize,eq_one_of_monic_natDegree_zero (monic_normalize hu) (by rw [natDegree_normalize,hz])]
    refine ⟨⊤,1,one_ne_zero,?_⟩
    unfold pairIdeal
    rw [map_one,Ideal.span_insert,Ideal.span_singleton_eq_top.mpr isUnit_one,top_sup_eq,sq,Ideal.mul_top,Ideal.mul_top]
  let r := v % u
  have hr : r.natDegree < u.natDegree := natDegree_mod_lt v hz
  have hvr : u ∣ v-r := by
    unfold r
    rw [EuclideanDomain.mod_eq_sub_mul_div,sub_sub_cancel]
    exact dvd_mul_right _ _
  have hdv : u ∣ f-r^2 := by
    rw [show f-r^2=(f-v^2)+(v-r)*(v+r) by ring]
    exact dvd_add hp (dvd_mul_of_dvd_left hvr _)
  rw [pairCongr f hvr]
  by_cases h3 : u.natDegree ≤ 3
  · rw [pairNormalize]
    have hm := monic_normalize hu
    have hd' : natDegree (normalize u) = u.natDegree := natDegree_normalize
    have hc : IsCoprime f (normalize u) := by
      apply hir.prime.coprime_iff_not_dvd.mpr
      exact hf.not_dvd_of_natDegree_lt hm.ne_zero (by omega)
    have hp' := normalize_dvd_iff.mpr hdv
    exact halveSmall hf hd hsep hm (by omega) (by omega) hc hp'
      (hs _ _ hm (by omega) (by omega) (by omega) hp')
  obtain ⟨g,hg⟩ := hdv
  have hg0 : g ≠ 0 := by intro e; exact notFSquare hd r (by rw [hg,e,mul_zero])
  have hgd : g.natDegree < u.natDegree := by
    have h := natDegree_sub_le f (r^2)
    rw [hg,natDegree_mul hu hg0,hd,natDegree_pow] at h
    omega
  have hgg : g ∣ f-r^2 := by rw [hg];exact dvd_mul_left _ _
  obtain ⟨J,s,hs0,he⟩ := halfPairAll hf hd hir hs g r hgg
  have hdrop := pairDrop (u:=u) (g:=g) (v:=r) hsep (by linear_combination hg)
  have hl : sectionY f r ≠ 0 := fun h => one_ne_zero
    (show (1:ℚ[X]) = 0 from congrArg QuadraticAlgebra.im h)
  refine ⟨pairIdeal f g r*J,sectionY f r*s,curveMulNe hd hl hs0,?_⟩
  rw [← Ideal.span_singleton_mul_span_singleton, ← hdrop, ← he]
  ring
termination_by u.natDegree

theorem halveAllIdeals {f : ℚ[X]} (hf : f.Monic) (hd : f.natDegree=7) (hir : Irreducible f)
    (hs : SquareInput f) (I : Ideal (Curve f)) (hi : I ≠ ⊥) : HasHalf I := by
  obtain ⟨b,u,v,hb,hp,hI⟩ := normalPair I hi
  obtain ⟨J,s,hs0,he⟩ := halfPairAll hf hd hir hs u v hp
  have h0 : embed f b ≠ 0 := fun e => hb (congrArg QuadraticAlgebra.re e)
  refine ⟨J,embed f b*s,curveMulNe hd h0 hs0,?_⟩
  rw [hI,mul_assoc,he,Ideal.span_singleton_mul_span_singleton]

end F57Half.Ideals
end
