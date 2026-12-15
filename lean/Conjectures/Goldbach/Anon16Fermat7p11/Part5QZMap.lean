import Conjectures.Goldbach.Anon16Fermat7p11.Part5QValue
import Conjectures.Goldbach.Anon16Fermat7p11.Part5Descent

noncomputable section
namespace F711.Descent
open Polynomial
variable {p : K[X]}

theorem conj_map (I : Ideal (Coord p)) : conjIdeal I = I.map starRingAut := by
  ext x
  rw [conj_mem,Ideal.mem_map_iff_of_surjective _ starRingAut.surjective]
  exact ⟨fun h => ⟨_,h,star_star _⟩, by
    rintro ⟨z,h,rfl⟩
    change star (star z) ∈ I
    rwa [star_star]⟩

theorem conj_mul (I J : Ideal (Coord p)) :
    conjIdeal (I*J) = conjIdeal I * conjIdeal J := by
  simp only [conj_map, Ideal.map_mul]

theorem principal_product (x : Coord p) :
    Ideal.span {x} * conjIdeal (Ideal.span {x}) = Ideal.span {base p x.norm} := by
  rw [conj_map, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton,
    base, QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  rfl

theorem base_dvd {d e : K[X]} (h : base p d ∣ base p e) : d ∣ e := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x.re,?_⟩
  have hr := congrArg QuadraticAlgebra.re hx
  change e = d*x.re + p*0*x.im at hr
  simpa using hr

theorem generator_ne (ho : Odd p.natDegree) {I : Ideal (Coord p)} (hi : I ≠ ⊥)
    {d : K[X]} (hd : I * conjIdeal I = Ideal.span {base p d}) : d ≠ 0 := by
  intro e
  apply hi
  apply le_antisymm _ bot_le
  intro x hx
  have hn := norm_product I hx
  rw [hd,e,map_zero,Ideal.span_singleton_zero,Submodule.mem_bot] at hn
  exact by_contra fun h => norm_ne ho h (congrArg QuadraticAlgebra.re hn)

variable [Fact (Irreducible p)]

def idealValue (I : Ideal (Coord p)) : SC (AdjoinRoot p) :=
  value p (conjugate_principal (Fact.out : Irreducible p).separable.squarefree I).choose

theorem idealValue_eq {I : Ideal (Coord p)} {d : K[X]} (hd : d ≠ 0)
    (h : I * conjIdeal I = Ideal.span {base p d}) : idealValue I = value p d := by
  let H := conjugate_principal (Fact.out : Irreducible p).separable.squarefree I
  have eq := h.symm.trans H.choose_spec
  apply Eq.symm
  apply value_assoc hd
  rw [← dvd_dvd_iff_associated]
  constructor
  · apply base_dvd (p := p)
    rw [← Ideal.mem_span_singleton, eq]
    exact Ideal.mem_span_singleton_self _
  · apply base_dvd (p := p)
    rw [← Ideal.mem_span_singleton, ← eq]
    exact Ideal.mem_span_singleton_self _

theorem idealValue_mul (ho : Odd p.natDegree)
    {I J : Ideal (Coord p)} (hi : I ≠ ⊥) (hj : J ≠ ⊥) :
    idealValue (I*J) = idealValue I + idealValue J := by
  have hs := (Fact.out : Irreducible p).separable.squarefree
  obtain ⟨a,ha⟩ := conjugate_principal hs I
  obtain ⟨b,hb⟩ := conjugate_principal hs J
  have hna := generator_ne ho hi ha
  have hnb := generator_ne ho hj hb
  rw [idealValue_eq hna ha, idealValue_eq hnb hb, ← value_mul hna hnb]
  apply idealValue_eq (mul_ne_zero hna hnb)
  rw [conj_mul,mul_mul_mul_comm,ha,hb,Ideal.span_singleton_mul_span_singleton,map_mul]

theorem idealValue_principal (ho : Odd p.natDegree) (x : Coord p) :
    idealValue (Ideal.span {x}) = 0 := by
  by_cases hx : x = 0
  · let I := Ideal.span {x}
    let H := conjugate_principal (Fact.out : Irreducible p).separable.squarefree I
    have h := H.choose_spec
    have he : I = ⊥ := Ideal.span_singleton_eq_bot.mpr hx
    have h0 : I * conjIdeal I = ⊥ := by rw [he,Ideal.bot_mul]
    have hz : H.choose = 0 :=
      congrArg QuadraticAlgebra.re (Ideal.span_singleton_eq_bot.mp (h.symm.trans h0))
    change value p H.choose = 0
    rw [hz,value,strip,EuclideanDomain.zero_div,adjust,zero_mul,map_zero]
    simp [sc]
  rw [idealValue_eq (norm_ne ho hx) (principal_product x),value_norm ho x hx]

/-- The norm-polynomial square class on the affine ideal presentation. -/
def delta (ho : Odd p.natDegree) : Jac p →+ SC (AdjoinRoot p) :=
  QuotientAddGroup.lift (relations p) (FreeAbelianGroup.lift idealValue) (by
    rw [relations, AddSubgroup.closure_le]
    rintro D (⟨I,J,hi,hj,rfl⟩ | ⟨a,rfl⟩)
    · rw [SetLike.mem_coe,AddMonoidHom.mem_ker,map_sub,map_sub]
      simp only [FreeAbelianGroup.lift_apply_of,idealValue_mul ho hi hj]
      abel
    · rw [SetLike.mem_coe,AddMonoidHom.mem_ker,FreeAbelianGroup.lift_apply_of,
        idealValue_principal ho])

theorem delta_cls (ho : Odd p.natDegree) (I : Ideal (Coord p)) :
    delta ho (cls I) = idealValue I := by
  rw [cls,delta,QuotientAddGroup.lift_mk',FreeAbelianGroup.lift_apply_of]

theorem delta_double (ho : Odd p.natDegree) (P : Jac p) : delta ho (2 • P) = 0 := by
  rw [map_nsmul]
  exact sc_even _

theorem c3_odd : Odd c3.natDegree := by rw [c3_degree]; decide

abbrev deltaC : Jac c3 →+ SC L := delta c3_odd

end F711.Descent
end
