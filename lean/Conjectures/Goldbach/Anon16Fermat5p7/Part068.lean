import Conjectures.Goldbach.Anon16Fermat5p7.Part067

namespace F57Half.LocalTwo
open Polynomial F57Half.GoodTwo F57Half.Overlap F57Half.Saturation
open scoped Pointwise
noncomputable section
local instance : Algebra Integral Rational := chartAlgebra



theorem full_generator (L : Ideal Integral) (k : Integral)
    (hs : Saturated red L) (hk : k ∈ L) (he : L.map red = Ideal.span {red k})
    (hl : down (QuadraticAlgebra.norm k).leadingCoeff ≠ 0) : L = Ideal.span {k} := by
  let _ := integralNoetherian
  have hL : L ≤ Ideal.span {k} ⊔ (RingHom.ker red) • L := by
    rw [Ideal.smul_eq_mul]
    intro x hx
    have h : red x ∈ Ideal.span {red k} := he ▸ Ideal.mem_map_of_mem red hx
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp h
    obtain ⟨b,rfl⟩ := redSurj y
    have hm : x-k*b ∈ RingHom.ker red * L :=
      hs _ (L.sub_mem hx (L.mul_mem_right b hk)) (by rw [map_sub,map_mul,hy,sub_self])
    exact Submodule.mem_sup.mpr
      ⟨k*b,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),x-k*b,hm,add_sub_cancel _ _⟩
  obtain ⟨r,hr,hsm⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (IsNoetherian.noetherian L) le_rfl hL
  rw [RingHom.mem_ker,map_sub,map_one,sub_eq_zero] at hr
  apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem L).mpr hk)
  intro x hx
  apply Ideal.mem_span_singleton.mpr
  exact (coprime_lift hl hr).dvd_of_dvd_mul_left
    (Ideal.mem_span_singleton.mp (hsm (Submodule.smul_mem_pointwise_smul x r L hx)))

theorem exact_section (J : Ideal Rational) (g : Fiber) (k : Integral)
    (he : (J.comap inc).map red = Ideal.span {g}) (hk : k ∈ J.comap inc) (hk0 : red k ≠ 0)
    (hd : (QuadraticAlgebra.norm k).natDegree ≤ (QuadraticAlgebra.norm g).natDegree) :
    J = Ideal.span {inc k} := by
  let _ := awayChart
  have h : red k ∈ Ideal.span {g} := he ▸ Ideal.mem_map_of_mem red hk
  obtain ⟨hgen,hl⟩ := residue_generator (Ideal.mem_span_singleton.mp h) hk0 hd
  have hsat : Saturated red (J.comap inc) := underSat redKer J
  have hmem := full_generator _ k hsat hk (he.trans hgen.symm) hl
  have hj : (J.comap inc).map inc = J := IsLocalization.map_under (.powers (2:Integral)) Rational J
  rw [←hj,hmem,Ideal.map_span,Set.image_singleton]

theorem exact_gen (I : Ideal Rational) (g : Fiber) (k : Integral)
    (he : ((I.comap inc).map red)^11 = Ideal.span {g}) (hk : k ∈ (I.comap inc)^11)
    (hk0 : red k ≠ 0)
    (hd : (QuadraticAlgebra.norm k).natDegree ≤ (QuadraticAlgebra.norm g).natDegree) :
    I^11 = Ideal.span {inc k} := by
  apply exact_section _ g k _ _ hk0 hd
  · rwa [contractPow,Ideal.map_pow]
  · rwa [contractPow]

end
end F57Half.LocalTwo
