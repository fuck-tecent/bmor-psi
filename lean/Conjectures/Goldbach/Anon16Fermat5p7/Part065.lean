import Conjectures.Goldbach.Anon16Fermat5p7.Part063
import Conjectures.Goldbach.Anon16Fermat5p7.Part064

section
namespace F57D7.Special
open Polynomial F57Half F57Half.GoodTwo Mumford
open scoped nonZeroDivisors
local instance : IsDomain S := domain
local instance : IsDedekindDomain S := dedekind

noncomputable def fromPair (t : Pairs) : ClassGroup S := cl t.val.1 t.val.2



theorem reduce (u v : K[X]) (h : u ∣ N v) :
    ∃ t : Pairs, fromPair t = cl u v := by
  have hu := ne_zero_of_dvd_ne_zero (N_ne v) h
  let r := v % u
  have hvr : u ∣ v-r := by
    unfold r
    rw [EuclideanDomain.mod_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  have hr : u ∣ N r := by
    rw [show N r = N v - (v-r)*(v+r+1) by unfold N; ring]
    exact dvd_sub h (dvd_mul_of_dvd_left hvr _)
  rw [cl_congr hvr]
  by_cases h3 : u.natDegree ≤ 3
  · have hr' : r.degree < (u.natDegree : WithBot ℕ) :=
      (degree_mod_lt v hu).trans_le degree_le_natDegree
    exact ⟨⟨(u,r),monic_of_ne hu,h3,hr',hr⟩,rfl⟩
  obtain ⟨g,hg⟩ := hr
  have hg' : g ∣ N r := by rw [hg]; exact dvd_mul_left _ _
  have hgd : g.natDegree < u.natDegree := by
    have hg0 := ne_zero_of_dvd_ne_zero (N_ne r) hg'
    have hrd : r.natDegree < u.natDegree := natDegree_mod_lt v (by omega)
    have ha := natDegree_add_le (r^2) r
    have hb : (N r).natDegree ≤ max (r^2+r).natDegree f.natDegree :=
      natDegree_add_le (r^2+r) f
    rw [natDegree_pow] at ha
    rw [hg, natDegree_mul hu hg0,seven] at hb
    omega
  rw [cl_drop hg, cl_shift hg', inv_inv]
  exact reduce g (r+1) (by rw [N_shift]; exact hg')
termination_by u.natDegree

theorem normalize_nonzero (i : (Ideal S)⁰) :
    ∃ u v : K[X], u ∣ N v ∧ ClassGroup.mk0 i = cl u v := by
  obtain ⟨b,u,v,hb,hp,hi⟩ := normalPair (f:=f) (i : Ideal S) (nonZeroDivisors.coe_ne_zero i)
  have hN : f-(v^2-v) = N v := by
    rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]
  rw [hN] at hp
  refine ⟨u,v,hp,?_⟩
  let j : (Ideal S)⁰ := ⟨Ideal.span {e b},mem_nonZeroDivisors_of_ne_zero
    (by rw [Ideal.zero_eq_bot,ne_eq,Ideal.span_singleton_eq_bot]; exact e_ne hb)⟩
  have hj : ClassGroup.mk0 j = 1 := by
    apply (ClassGroup.mk0_eq_one_iff j.prop).mpr
    exact ⟨e b,rfl⟩
  rw [show i = j * pair0 u v from Subtype.ext hi,map_mul,hj,one_mul]
  rfl

theorem surjective : Function.Surjective fromPair := by
  intro c
  obtain ⟨i,rfl⟩ := ClassGroup.mk0_surjective c
  obtain ⟨u,v,h,he⟩ := normalize_nonzero i
  rw [he]
  exact reduce u v h

end F57D7.Special
end

section
namespace F57D7.Special
open Polynomial F57Half F57Half.GoodTwo Mumford
open scoped nonZeroDivisors
local instance : IsDomain S := domain
local instance : IsDedekindDomain S := dedekind
noncomputable section

abbrev σ : S ≃ₐ[K[X]] S := QuadraticAlgebra.starAlgEquiv

theorem map_I (u v : K[X]) : Ideal.map σ (I u v) = I u (v+1) := by
  change Ideal.map σ (Ideal.span {e u,Y v}) = Ideal.span {e u,Y (v+1)}
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton,
    show σ (e u) = e u from σ.commutes _, show σ (Y v) = Y (v+1) from star_Y v]

theorem reflect_dvd {p q : K[X]} (h : e p ∣ e q) : p ∣ q := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z.re, ?_⟩
  have hh : q = p*z.re + f*0*z.im := congrArg QuadraticAlgebra.re hz
  simpa using hh

theorem norm_prod {u v w z : K[X]} (hu : u ∣ N v) (hw : w ∣ N z)
    {g : S} (hg : I u v * I w (z+1) = Ideal.span {g}) :
    QuadraticAlgebra.norm g = u*w := by
  have hs := congrArg (Ideal.map σ) hg
  rw [Ideal.map_span, Set.image_singleton, Ideal.map_mul, map_I, map_I] at hs
  rw [add_assoc z, CharTwo.add_self_eq_zero, add_zero] at hs
  have he : Ideal.span {e (QuadraticAlgebra.norm g)} = Ideal.span {e (u*w)} := by
    rw [show e (QuadraticAlgebra.norm g) = g * σ g from
      QuadraticAlgebra.algebraMap_norm_eq_mul_star g,← Ideal.span_singleton_mul_span_singleton,
      ← hg,← hs,map_mul,← Ideal.span_singleton_mul_span_singleton,
      ← conjugate_pair hu,← conjugate_pair hw]
    ring
  have h1 := reflect_dvd (Ideal.span_singleton_le_span_singleton.mp he.le)
  have h2 := reflect_dvd (Ideal.span_singleton_le_span_singleton.mp he.ge)
  have h3 : u*w ≠ 0 := mul_ne_zero (ne_zero_of_dvd_ne_zero (N_ne _) hu)
    (ne_zero_of_dvd_ne_zero (N_ne _) hw)
  have h4 := ne_zero_of_dvd_ne_zero h3 h2
  exact eq_of_monic_of_dvd_of_natDegree_le (monic_of_ne h3) (monic_of_ne h4) h1
    ((monic_of_ne h4).natDegree_le_of_dvd h3 h2)



theorem im_zero {g : S} (h : (QuadraticAlgebra.norm g).natDegree ≤ 6) : g.im = 0 := by
  by_contra hn
  have hf : f ≠ 0 := by
    intro hh
    have h7 := seven
    rw [hh,natDegree_zero] at h7
    omega
  have hs : g.re^2 + g.re*g.im = QuadraticAlgebra.norm g + f*g.im^2 := by
    rw [QuadraticAlgebra.norm_def]
    ring
  have hd := natDegree_mul hf (pow_ne_zero 2 hn)
  rw [seven,natDegree_pow] at hd
  have he := congrArg natDegree hs
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega :
    (QuadraticAlgebra.norm g).natDegree < (f*g.im^2).natDegree)] at he
  have h1 := natDegree_mul_le (p := g.re) (q := g.im)
  have h2 := natDegree_add_le (g.re^2) (g.re*g.im)
  rw [natDegree_pow] at h2
  have h3 : (g.re*g.im).natDegree < (g.re^2).natDegree := by rw [natDegree_pow]; omega
  rw [natDegree_add_eq_left_of_natDegree_lt h3, natDegree_pow] at he
  omega

theorem im_dvd {g t : S} (h : g.im = 0) (ht : t ∈ Ideal.span {g}) : g.re ∣ t.im := by
  obtain ⟨s,hs⟩ := Ideal.mem_span_singleton.mp ht
  refine ⟨s.im,?_⟩
  rw [hs, QuadraticAlgebra.im_mul, h]
  ring

theorem cross_dvd {u v w z : K[X]} {g : S} (h : g.im = 0)
    (hg : I u v * I w (z+1) = Ideal.span {g}) :
    g.re ∣ u ∧ g.re ∣ w ∧ g.re ∣ v-z := by
  have h1 : e u ∈ I u v := Ideal.subset_span (by simp)
  have h2 : e w ∈ I w (z+1) := Ideal.subset_span (by simp)
  have h3 : Y v ∈ I u v := Ideal.subset_span (by simp)
  have h4 : Y (z+1) ∈ I w (z+1) := Ideal.subset_span (by simp)
  have hm {a b : S} (ha : a ∈ I u v) (hb : b ∈ I w (z+1)) : g.re ∣ (a*b).im :=
    im_dvd h (by rw [← hg]; exact Ideal.mul_mem_mul ha hb)
  refine ⟨?_,?_,?_⟩
  · have he := hm h1 h4
    simpa [QuadraticAlgebra.im_mul, e, Y, embed, sectionY] using he
  · have he := hm h3 h2
    simpa [QuadraticAlgebra.im_mul, e, Y, embed, sectionY] using he
  · have he := hm h3 h4
    rw [QuadraticAlgebra.im_mul] at he
    change g.re ∣ -v*1 + 1*(-(z+1)) + 1*1*1 at he
    rw [show -v*1 + 1*(-(z+1)) + 1*1*1 = v-z by rw [CharTwo.neg_eq v];ring] at he
    exact he

theorem reduced_unique {u v w z : K[X]} (hu : Reduced u v) (hw : Reduced w z)
    (hc : cl u v = cl w z) : u = w ∧ v = z := by
  have he : cl u v = (cl w (z+1))⁻¹ := hc.trans (cl_shift hw.2.2.2)
  obtain ⟨g,hg0,hg⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp he
  change I u v * I w (z+1) = Ideal.span {g} at hg
  have hn := norm_prod hu.2.2.2 hw.2.2.2 hg
  have hi : g.im = 0 := im_zero (by
    rw [hn,natDegree_mul hu.1.ne_zero hw.1.ne_zero]
    exact Nat.add_le_add hu.2.1 hw.2.1)
  obtain ⟨h1,h2,h3⟩ := cross_dvd hi hg
  have hm := monic_of_ne (ne_zero_of_dvd_ne_zero hu.1.ne_zero h1)
  have hdu := hm.natDegree_le_of_dvd hu.1.ne_zero h1
  have hdw := hm.natDegree_le_of_dvd hw.1.ne_zero h2
  rw [QuadraticAlgebra.norm_def,hi,mul_zero,mul_zero,add_zero,sub_zero,←pow_two] at hn
  have hd := congrArg natDegree hn
  rw [natDegree_pow,natDegree_mul hu.1.ne_zero hw.1.ne_zero] at hd
  have he1 := eq_of_monic_of_dvd_of_natDegree_le hm hu.1 h1 (by omega)
  have he2 := eq_of_monic_of_dvd_of_natDegree_le hm hw.1 h2 (by omega)
  refine ⟨he1.trans he2.symm,?_⟩
  have hv := hu.2.2.1
  have hz := hw.2.2.1
  rw [he1] at hv
  rw [he2] at hz
  have hlt : (v-z).degree < g.re.degree := by
    rw [degree_eq_natDegree hm.ne_zero]
    exact (degree_sub_le _ _).trans_lt (max_lt hv hz)
  exact sub_eq_zero.mp (by by_contra h0; exact hlt.not_ge (degree_le_of_dvd h3 h0))

theorem injective : Function.Injective fromPair := by
  rintro ⟨⟨u,v⟩,hu⟩ ⟨⟨w,z⟩,hw⟩ hc
  obtain ⟨h1,h2⟩ := reduced_unique hu hw hc
  exact Subtype.ext (Prod.ext h1 h2)

def classEquiv : Pairs ≃ ClassGroup S := Equiv.ofBijective fromPair ⟨injective,surjective⟩

theorem class_card : Nat.card (ClassGroup S) = 11 :=
  (Nat.card_congr classEquiv.symm).trans Mumford.count

theorem eleven (i : Ideal S) (hi : i ≠ ⊥) : ∃ d : S, d ≠ 0 ∧ i ^ 11 = Ideal.span {d} := by
  have hj : i ∈ (Ideal S)⁰ := mem_nonZeroDivisors_of_ne_zero hi
  have hp : (i^11).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem hj 11),← SubmonoidClass.mk_pow, map_pow, ← class_card]
    · exact pow_card_eq_one'
    · exact hj
  obtain ⟨d,hd⟩ := hp.principal
  refine ⟨d,?_,hd⟩
  intro h0
  rw [h0,Submodule.span_zero_singleton] at hd
  exact (pow_ne_zero 11 (show i ≠ 0 from hi)) hd

end
end F57D7.Special
end
