import Conjectures.Goldbach.Anon16Fermat5p17.AIdeals
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
import Mathlib.RingTheory.LocalRing.Quotient

section
/- Adapted from Anon16Fermat5p11.Part042 by bangbangcow. -/
namespace F517Residue.Special
open Polynomial F517Half F517Half.GoodTwo
open scoped nonZeroDivisors
noncomputable section

open FractionalIdeal in
theorem dedekind_of_inverses {R : Type*} [CommRing R] [IsDomain R]
    (hs : ∀ I : Ideal R, I ≠ ⊥ → ∃ (J : Ideal R) (d : R), d ≠ 0 ∧ I*J = Ideal.span {d}) :
    IsDedekindDomain R := by
  let L := FractionRing R
  apply (isDedekindDomain_iff_mul_inv_cancel (K := L)).mpr
  intro I hi
  apply (FractionalIdeal.mul_inv_cancel_iff_isUnit L).mpr
  obtain ⟨a,J,ha,hJ⟩ := exists_eq_spanSingleton_mul I
  have hj : J ≠ ⊥ := by
    intro h
    apply hi
    rw [hJ,h,coeIdeal_bot,mul_zero]
    rfl
  obtain ⟨Q,d,hd,he⟩ := hs J hj
  have hu (r : R) (hr : r ≠ 0) : IsUnit (algebraMap R L r) :=
    isUnit_iff_ne_zero.mpr (mt IsFractionRing.to_map_eq_zero_iff.mp hr)
  rw [hJ]
  refine IsUnit.mul (((hu a ha).inv).map (spanSingleton R⁰)) ?_
  apply isUnit_of_mul_isUnit_left (y := (Q : FractionalIdeal R⁰ L))
  rw [← coeIdeal_mul,he,coeIdeal_span_singleton]
  exact (hu d hd).map (spanSingleton R⁰)

abbrev f : K[X] := X^17 + 1
abbrev S := Curve f
abbrev e := embed f
abbrev Y := sectionY f
abbrev N (v : K[X]) := v^2 + v + f

theorem seventeenDegree : f.natDegree = 17 := by
  unfold f
  rw [← map_one (C : K →+* K[X]),natDegree_X_pow_add_C]

theorem domain : IsDomain S := ASDomain seventeenDegree
local instance : IsDomain S := domain
theorem dedekind : IsDedekindDomain S := dedekind_of_inverses (ASInverse seventeenDegree)
local instance : IsDedekindDomain S := dedekind

theorem monic_of_ne {p : K[X]} (hp : p ≠ 0) : p.Monic := by
  have h : ∀ c : K, c ≠ 0 → c = 1 := by decide
  exact h _ (leadingCoeff_ne_zero.mpr hp)

theorem Y_ne (v : K[X]) : Y v ≠ 0 :=
  fun h => one_ne_zero (show (1 : K[X]) = 0 from congrArg QuadraticAlgebra.im h)

theorem e_ne {u : K[X]} (hu : u ≠ 0) : e u ≠ 0 :=
  fun h => hu (congrArg QuadraticAlgebra.re h)

theorem N_eq (v : K[X]) : N v = QuadraticAlgebra.norm (Y v) := by
  rw [QuadraticAlgebra.norm_def]
  change v^2+v+f = (-v)*(-v)+1*(-v)*1-f*1*1
  rw [CharTwo.neg_eq, CharTwo.sub_eq_add]
  ring

theorem N_ne (v : K[X]) : N v ≠ 0 := N_eq v ▸ ASNormNe seventeenDegree (Y_ne v)

theorem e_N (v : K[X]) : e (N v) = Y v * star (Y v) := by
  rw [N_eq]
  exact QuadraticAlgebra.algebraMap_norm_eq_mul_star _

theorem star_Y (v : K[X]) : star (Y v) = Y (v+1) := by
  change star (⟨-v,1⟩ : S) = ⟨-(v+1),1⟩
  rw [QuadraticAlgebra.star_mk]
  apply QuadraticAlgebra.ext
  · change -v+1*1 = -(v+1)
    rw [CharTwo.neg_eq,CharTwo.neg_eq,mul_one]
  · exact CharTwo.neg_eq _

theorem Y_sum (v : K[X]) : Y v + Y (v+1) = 1 := by
  apply QuadraticAlgebra.ext
  · change -v + -(v+1) = 1
    rw [CharTwo.neg_eq,CharTwo.neg_eq,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  · exact CharTwo.add_self_eq_zero _

theorem N_shift (v : K[X]) : N (v+1) = N v := by
  rw [N_eq,N_eq, ← star_Y, QuadraticAlgebra.norm_star]

abbrev I (u v : K[X]) := pairIdeal f u v

theorem conjugate_pair {u v : K[X]} (h : u ∣ N v) :
    I u v * I u (v+1) = Ideal.span {e u} := by
  apply Ideals.productPair
  · change e u ∣ Y v * Y (v+1)
    rw [← star_Y, ← e_N]
    exact map_dvd e h
  · rw [Y_sum]
    exact isUnit_one

theorem pair_drop {u g v : K[X]} (h : N v = u*g) :
    I u v * I g v = Ideal.span {Y v} := by
  have hl : e u * e g = Y v * Y (v+1) := by rw [← map_mul, ← h, e_N, star_Y]
  apply le_antisymm
  · unfold I pairIdeal
    rw [Ideal.span_pair_mul_span_pair,Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe,Ideal.mem_span_singleton]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨_,hl⟩
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
  · rw [Ideal.span_singleton_le_iff_mem]
    have h1 : e u * e g ∈ I u v * I g v :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have h2 : Y v * Y v ∈ I u v * I g v :=
      Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have ht := (I u v * I g v).add_mem h2 h1
    rwa [hl, ← mul_add, Y_sum, mul_one] at ht

theorem pair_congr {u v w : K[X]} (h : u ∣ v-w) : I u v = I u w := by
  obtain ⟨z,hz⟩ := h
  have he : Y v = Y w + e u * e (-z) := by
    rw [← map_mul]
    apply QuadraticAlgebra.ext
    · change -v = -w + u * (-z)
      linear_combination -hz
    · change (1:K[X]) = 1+0
      rw [add_zero]
  change Ideal.span {e u,Y v} = Ideal.span {e u,Y w}
  rw [he,Ideal.span_pair_add_left_mul]

theorem pair_ne (u v : K[X]) : I u v ≠ 0 := by
  intro h
  have h0 : Y v ∈ I u v := Ideal.subset_span (by simp)
  rw [h] at h0
  exact Y_ne v h0

def pair0 (u v : K[X]) : (Ideal S)⁰ :=
  ⟨I u v, mem_nonZeroDivisors_of_ne_zero (pair_ne u v)⟩

def cl (u v : K[X]) := ClassGroup.mk0 (pair0 u v)

theorem cl_congr {u v w : K[X]} (h : u ∣ v-w) : cl u v = cl u w :=
  congrArg ClassGroup.mk0 (Subtype.ext (pair_congr h))

theorem cl_drop {u g v : K[X]} (h : N v = u*g) : cl u v = (cl g v)⁻¹ :=
  ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨_,Y_ne v,pair_drop h⟩

theorem cl_shift {u v : K[X]} (h : u ∣ N v) : cl u v = (cl u (v+1))⁻¹ :=
  ClassGroup.mk0_eq_mk0_inv_iff.mpr
    ⟨_,e_ne (ne_zero_of_dvd_ne_zero (N_ne _) h),conjugate_pair h⟩

end
end F517Residue.Special
end

section
/- Adapted from Anon16Fermat5p11.Part053 by bangbangcow. -/
namespace F517Residue.Mumford
open Polynomial
private abbrev F := ZMod 2
private abbrev P := Polynomial (ZMod 2)

def Reduced (A B : P) : Prop :=
  A.Monic ∧ A.natDegree ≤ 8 ∧ B.degree < (A.natDegree : WithBot ℕ) ∧
  A ∣ B^2 + B + (X^17+1)

abbrev Pairs := {t : P × P // Reduced t.1 t.2}

private noncomputable def code (A : P) : Fin 9 → F := fun i => A.coeff i.val
private theorem code_inj {A B : P} (ha : A.natDegree ≤ 8) (hb : B.natDegree ≤ 8)
    (h : code A = code B) : A=B := by
  ext i
  by_cases hi : i<9
  · exact congrFun h ⟨i,hi⟩
  · rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega),
      coeff_eq_zero_of_natDegree_lt (show B.natDegree < i by omega)]

private theorem bound {A B : P} (h : Reduced A B) : B.natDegree ≤ 8 := by
  have hd : B.degree ≤ (8:WithBot ℕ) := h.2.2.1.le.trans (by exact_mod_cast h.2.1)
  exact natDegree_le_of_degree_le hd

theorem pairs_finite : Finite Pairs := by
  apply Finite.of_injective (fun p : Pairs => (code p.val.1, code p.val.2))
  rintro ⟨⟨a,b⟩,ha⟩ ⟨⟨c,d⟩,hc⟩ h
  exact Subtype.ext (Prod.ext (code_inj ha.2.1 hc.2.1 (congrArg Prod.fst h))
    (code_inj (bound ha) (bound hc) (congrArg Prod.snd h)))
end F517Residue.Mumford


section
namespace F517Residue.Special
open Polynomial F517Half F517Half.GoodTwo Mumford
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
  by_cases h3 : u.natDegree ≤ 8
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
    rw [hg, natDegree_mul hu hg0,seventeenDegree] at hb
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

end F517Residue.Special
end

section
namespace F517Residue.Special
open Polynomial F517Half F517Half.GoodTwo Mumford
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



theorem im_zero {g : S} (h : (QuadraticAlgebra.norm g).natDegree ≤ 16) : g.im = 0 := by
  by_contra hn
  have hf : f ≠ 0 := by
    intro hh
    have h7 := seventeenDegree
    rw [hh,natDegree_zero] at h7
    omega
  have hs : g.re^2 + g.re*g.im = QuadraticAlgebra.norm g + f*g.im^2 := by
    rw [QuadraticAlgebra.norm_def]
    ring
  have hd := natDegree_mul hf (pow_ne_zero 2 hn)
  rw [seventeenDegree,natDegree_pow] at hd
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

theorem no_two (c : ClassGroup S) (hc : c^2=1) : c=1 := by
  obtain ⟨⟨⟨u,v⟩,h⟩,rfl⟩ := surjective c
  change cl u v^2=1 at hc
  change cl u v=1
  by_cases hz : u.natDegree=0
  · have hu : u=1 := eq_one_of_monic_natDegree_zero h.1 hz
    apply (ClassGroup.mk0_eq_one_iff _).mpr
    change Submodule.IsPrincipal (I u v)
    rw [hu]
    unfold I pairIdeal
    rw [map_one,Ideal.span_insert,Ideal.span_singleton_eq_top.mpr isUnit_one,top_sup_eq]
    exact ⟨1,(Ideal.span_singleton_eq_top.mpr isUnit_one).symm⟩
  have hs : Reduced u (v+1) := by
    refine ⟨h.1,h.2.1,?_,?_⟩
    · apply lt_of_le_of_lt (degree_add_le _ _)
      apply max_lt h.2.2.1
      rw [degree_one]
      exact_mod_cast Nat.pos_of_ne_zero hz
    · change u ∣ N (v+1)
      rw [N_shift]
      exact h.2.2.2
  have he : cl u v = cl u (v+1) := by
    have hm := cl_shift (u:=u) (v:=v) h.2.2.2
    exact (eq_inv_of_mul_eq_one_right (by rw [←sq,hc] : cl u v*cl u v=1)).trans
      (by rw [hm,inv_inv])
  have h1 := (reduced_unique h hs he).2
  exact (one_ne_zero (show (1:K[X])=0 from add_left_cancel (h1.symm.trans (add_zero _).symm))).elim

theorem odd_card : Odd (Nat.card (ClassGroup S)) := by
  let _ := pairs_finite
  let _ := Finite.of_surjective fromPair surjective
  rw [←Nat.not_even_iff_odd,even_iff_two_dvd]
  intro hd
  obtain ⟨c,hc⟩ := exists_prime_orderOf_dvd_card' (G:=ClassGroup S) 2 hd
  have he := no_two c (by simpa only [hc] using pow_orderOf_eq_one c)
  rw [he,orderOf_one] at hc
  contradiction

theorem odd_principal (i : Ideal S) (hi : i ≠ ⊥) :
    ∃ d : S, d ≠ 0 ∧ i ^ Nat.card (ClassGroup S) = Ideal.span {d} := by
  have hj : i ∈ (Ideal S)⁰ := mem_nonZeroDivisors_of_ne_zero hi
  have hp : (i ^ Nat.card (ClassGroup S)).IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff (pow_mem hj _)).mp
    rw [← SubmonoidClass.mk_pow, map_pow]
    · exact pow_card_eq_one'
    · exact hj
  obtain ⟨d,hd⟩ := hp.principal
  refine ⟨d,?_,hd⟩
  intro h0
  rw [h0,Submodule.span_zero_singleton] at hd
  exact (pow_ne_zero _ (show i ≠ 0 from hi)) hd

end
end F517Residue.Special
end
end

section
/- Adapted from Anon16Fermat5p11.Part060 by bangbangcow. -/
namespace F517Half.Infinity
open IsLocalRing
variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem principalMaxImpliesPIR {v : R} (hm : maximalIdeal R = Ideal.span {v}) :
    IsPrincipalIdealRing R := by
  apply IsPrincipalIdealRing.of_prime_ne_bot
  intro P hp hne
  have hle := IsLocalRing.le_maximalIdeal hp.ne_top
  rw [hm] at hle
  by_cases h : v ∈ P
  · exact ⟨v, le_antisymm hle ((Ideal.span_singleton_le_iff_mem _).mpr h)⟩
  exfalso
  apply hne
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {v}) P (IsNoetherian.noetherian P)
  · intro x hx
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (hle hx)
    change x ∈ Ideal.span {v}*P
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨y,(hp.mem_or_mem (hy ▸ hx)).resolve_left h,hy.symm⟩
  · rw [← hm,← Ideal.jacobson_bot]
    exact maximalIdeal_le_jacobson _

theorem specialPIR {π v : R} (hm : maximalIdeal R = Ideal.span {π,v}) :
    IsPrincipalIdealRing (R ⧸ Ideal.span {π}) := by
  let p := Ideal.span {π}
  have hp : p ≤ maximalIdeal R := by rw [hm];exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))
  have : p ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hp
  let _ : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr this
  let q := Ideal.Quotient.mk p
  have hs : Function.Surjective q := Ideal.Quotient.mk_surjective
  let _ := IsLocalRing.of_surjective' q hs
  let _ := IsLocalHom.of_surjective q hs
  change IsPrincipalIdealRing (R ⧸ p)
  apply principalMaxImpliesPIR (v:=q v)
  have hq : (maximalIdeal (R ⧸ p)).comap q = maximalIdeal R := by
    ext x
    simp only [Ideal.mem_comap,mem_maximalIdeal,mem_nonunits_iff,isUnit_map_iff]
  have h0 : q π=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [← (maximalIdeal (R ⧸ p)).map_comap_of_surjective q hs,hq,hm,Ideal.map_span,
      Set.image_insert_eq,Set.image_singleton,h0,Ideal.span_insert_zero]

theorem localPrincipal {π v : R} (hm : maximalIdeal R = Ideal.span {π,v})
    (L : Ideal R) (hsat : ∀ x : R, π*x ∈ L → x ∈ L) : L.IsPrincipal := by
  let _ := specialPIR hm
  let q := Ideal.Quotient.mk (Ideal.span {π})
  let y := Submodule.IsPrincipal.generator (L.map q)
  obtain ⟨a,ha,h⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp
    (show y ∈ L.map q from Submodule.IsPrincipal.generator_mem _)
  refine ⟨a,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ha)⟩
  apply Submodule.le_of_le_smul_of_le_jacobson (I:=Ideal.span {π}) (IsNoetherian.noetherian L)
  · rw [← Ideal.jacobson_bot]
    apply le_trans _ (maximalIdeal_le_jacobson _)
    rw [hm]
    exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp))
  intro x hx
  obtain ⟨b,hb⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd (L.map q)).mp
    (Ideal.mem_map_of_mem q hx)
  obtain ⟨z,rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) b
  have h0 : q (x-a*z)=0 := by rw [map_sub,map_mul,h]; exact sub_eq_zero.mpr hb
  obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hw' : w ∈ L := hsat w (by rw [← hw]; exact L.sub_mem hx (L.mul_mem_right _ ha))
  change x ∈ Ideal.span {a} ⊔ Ideal.span {π}*L
  exact Submodule.mem_sup.mpr ⟨a*z,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),π*w,
    Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hw', by linear_combination -hw⟩

end F517Half.Infinity
end

section
/- Adapted from Anon16Fermat5p11.Part061 by bangbangcow. -/
namespace F517Half.CLocalTwo
open Polynomial GoodTwo
open LocalTwo (B M up down downP upP downKer upInj downPKer upPInj downPSurj clearP oddUnit)
open LocalTwo (translate)
noncomputable section

abbrev Integral := QuadraticAlgebra B[X] (X^17+5^16) (-390625)
abbrev Rational := QuadraticAlgebra ℚ[X] (X^17 - C (-(5^17/4))) 0
abbrev Fiber := LocalTwo.Fiber
def shift : ℚ[X] := C (390625/2)

def red : Integral →+* Fiber := by
  refine translate downP 0 ?_ ?_
  · rw [map_add,map_pow,map_pow,map_ofNat]
    have h5 : (5:K[X])=1 := by
      rw [← map_ofNat (C : K →+* K[X]) 5,show (5:K)=1 by decide,map_one]
    rw [h5,show downP X=X from Polynomial.map_X _]
    ring
  · rw [map_neg,map_ofNat,← map_ofNat (C : K →+* K[X]) 390625,← map_neg,
      show (-(390625:K))=1 by decide,map_one]
    ring

def inc : Integral →+* Rational := by
  refine translate upP shift ?_ ?_
  · rw [map_add,map_pow,map_pow,map_ofNat,show upP X=X from Polynomial.map_X _]
    unfold shift
    rw [zero_mul,add_zero,← map_pow,sub_sub]
    rw [show (5:ℚ[X])=C 5 by rw [map_ofNat], ← map_pow,← map_add]
    have he : -(5^17/4:ℚ)+(390625/2)^2 = -(5^16:ℚ) := by norm_num
    rw [he,map_neg];ring
  · rw [map_neg,map_ofNat,zero_sub]
    unfold shift
    rw [← map_ofNat (C : ℚ →+* ℚ[X]) 390625,← map_ofNat (C : ℚ →+* ℚ[X]) 2,← map_mul]
    norm_num

theorem incInj : Function.Injective inc := by
  intro x y he
  have him : upP x.im = upP y.im := congrArg QuadraticAlgebra.im he
  have hre : upP x.re - shift * upP x.im = upP y.re - shift * upP y.im :=
    congrArg QuadraticAlgebra.re he
  rw [him] at hre
  exact QuadraticAlgebra.ext (upPInj (sub_left_inj.mp hre)) (upPInj him)

theorem redSurj : Function.Surjective red := by
  intro z
  obtain ⟨x,hx⟩ := downPSurj z.re
  obtain ⟨y,hy⟩ := downPSurj z.im
  refine ⟨⟨x,y⟩,QuadraticAlgebra.ext ?_ hy⟩
  change downP x - 0*downP y=z.re
  rw [zero_mul,sub_zero,hx]

theorem redKer : RingHom.ker red = Ideal.span {(2:Integral)} := by
  apply Ideal.ext
  intro z
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  constructor
  · intro h
    have he : downP z.re - 0*downP z.im=0 := congrArg QuadraticAlgebra.re h
    have hi : downP z.im=0 := congrArg QuadraticAlgebra.im h
    rw [zero_mul,sub_zero] at he
    obtain ⟨x,hx⟩ := downPKer.mp he
    obtain ⟨y,hy⟩ := downPKer.mp hi
    refine ⟨⟨x,y⟩,?_⟩
    apply QuadraticAlgebra.ext <;> simp [hx,hy,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat]
  · rintro ⟨w,rfl⟩
    rw [map_mul,map_ofNat,show (2:Fiber)=0 by
      rw [←map_ofNat (algebraMap K[X] Fiber) 2,←map_ofNat (C : K →+* K[X]) 2,
        show (2:K)=0 by decide,map_zero,map_zero],zero_mul]


theorem denomChart (z : Rational) : ∃ (n : ℕ) (x : Integral), z*2^n=inc x := by
  obtain ⟨m,a,ha⟩ := clearP (z.re+shift*z.im)
  obtain ⟨n,b,hb⟩ := clearP z.im
  refine ⟨m+n,⟨a*2^n,b*2^m⟩,?_⟩
  rw [← map_ofNat (algebraMap ℚ[X] Rational) 2, ← map_pow]
  apply QuadraticAlgebra.ext
  · change z.re*2^(m+n)+(X^17-C (-(5^17/4)))*z.im*0=upP (a*2^n)-shift*upP (b*2^m)
    rw [map_mul,map_mul,map_pow,map_pow,map_ofNat,←ha,←hb,pow_add]
    ring
  · change z.re*0+z.im*2^(m+n)+0*z.im*0=upP (b*2^m)
    rw [map_mul,map_pow,map_ofNat,←hb,pow_add]
    ring

abbrev chartAlgebra : Algebra Integral Rational := inc.toAlgebra
local instance : Algebra Integral Rational := chartAlgebra

theorem awayChart : IsLocalization.Away (2:Integral) Rational := by
  apply IsLocalization.Away.mk
  · rw [map_ofNat,←map_ofNat (algebraMap ℚ[X] Rational) 2,←map_ofNat (C : ℚ →+* ℚ[X]) 2]
    exact ((isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ)≠0)).map _).map _
  · intro x
    rw [map_ofNat]
    exact denomChart x
  · intro a b e
    exact ⟨0,by rw [incInj (show inc a=inc b from e)]⟩

theorem rationalNormNe {z : Rational} (hz : z ≠ 0) : QuadraticAlgebra.norm z ≠ 0 := by
  let f : ℚ[X] := X^17-C (-(5^17/4))
  have hd : f.natDegree=17 := natDegree_X_pow_sub_C _
  intro h
  rw [QuadraticAlgebra.norm_def] at h
  have hh : z.re^2=f*z.im^2 := by unfold f; linear_combination h
  by_cases he : z.im=0
  · have he' : z.re = 0 := by
      by_contra h'
      exact pow_ne_zero 2 h' (by rw [hh,he];ring)
    exact hz (QuadraticAlgebra.ext he' he)
  have hf : f ≠ 0 := by intro e; rw [e,natDegree_zero] at hd;omega
  have hh' := congrArg natDegree hh
  rw [natDegree_pow,natDegree_mul hf (pow_ne_zero 2 he),hd,natDegree_pow] at hh'
  omega

theorem rationalDomain : IsDomain Rational := by
  apply (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr
  refine ⟨⟨?_⟩, inferInstance⟩
  intro a b h
  by_contra! hh
  have hn := congrArg QuadraticAlgebra.norm h
  rw [map_mul,QuadraticAlgebra.norm_zero] at hn
  exact mul_ne_zero (rationalNormNe hh.1) (rationalNormNe hh.2) hn

theorem integralDomain : IsDomain Integral := by
  let _ := rationalDomain
  exact Function.Injective.isDomain inc incInj

theorem integralNoetherian : IsNoetherianRing Integral := by
  have _ : IsNoetherianRing B := IsLocalization.isNoetherianRing M B inferInstance
  have _ : IsScalarTower B[X] Integral Integral := by
    refine ⟨?_⟩
    intro r x y
    change (r • x)*y=r • (x*y)
    apply QuadraticAlgebra.ext <;> simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_smul,QuadraticAlgebra.im_smul,smul_eq_mul] <;> ring
  exact IsNoetherianRing.of_finite B[X] Integral

theorem twoNe : (2:Integral) ≠ 0 := by
  intro h
  have hh := congrArg inc h
  rw [map_ofNat,map_zero] at hh
  have h2 : (2:ℚ[X])=0 := congrArg QuadraticAlgebra.re hh
  norm_num at h2

theorem chartSeventeen : (X^17+1 : K[X]).natDegree = 17 := by
  rw [← map_one (C : K →+* K[X]),natDegree_X_pow_add_C]

theorem contractMul (I J : Ideal Rational) :
    (I*J).comap inc = I.comap inc * J.comap inc := by
  let _ := awayChart
  let _ := integralDomain
  let _ := integralNoetherian
  exact underMulGoodTwo chartSeventeen redSurj twoNe redKer I J

theorem contractPow (I : Ideal Rational) (n : ℕ) :
    (I^n).comap inc = (I.comap inc)^n := by
  let _ := awayChart
  let _ := integralDomain
  let _ := integralNoetherian
  exact underPowGoodTwo chartSeventeen redSurj twoNe redKer I n

end
end F517Half.CLocalTwo
end
