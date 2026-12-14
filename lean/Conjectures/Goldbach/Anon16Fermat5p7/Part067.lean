import Conjectures.Goldbach.Anon16Fermat5p7.Part012
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Nakayama

namespace F57Half.LocalTwo
open Polynomial F57Half.GoodTwo F57Half.Overlap
open scoped Pointwise
noncomputable section

theorem norm_translate {D E : Type*} [CommRing D] [CommRing E] (φ : D →+* E)
    {A B : D} {F G : E} (c : E)
    (ha : φ A = F+G*c-c^2) (hb : φ B = G-2*c) (k : QuadraticAlgebra D A B) :
    QuadraticAlgebra.norm (translate φ c ha hb k) = φ (QuadraticAlgebra.norm k) := by
  rw [QuadraticAlgebra.norm_def,QuadraticAlgebra.norm_def]
  change (φ k.re - c*φ k.im)*(φ k.re-c*φ k.im) + G*(φ k.re-c*φ k.im)*φ k.im -
    F*φ k.im*φ k.im = _
  simp only [map_sub,map_mul,map_add,ha,hb]
  ring

theorem norm_red (k : Integral) :
    QuadraticAlgebra.norm (red k) = (QuadraticAlgebra.norm k).map down := by
  unfold red
  exact norm_translate _ _ _ _ _

theorem norm_inc (k : Integral) :
    QuadraticAlgebra.norm (inc k) = (QuadraticAlgebra.norm k).map up := by
  unfold inc
  exact norm_translate _ _ _ _ _



theorem coprime_poly {p q : B[X]} (hp : down p.leadingCoeff ≠ 0)
    (hq : q.map down = 1) : IsCoprime p q := by
  have hr : IsUnit (p.resultant q p.natDegree (q.natDegree+1)) := by
    apply unitLC
    rw [←resultant_map_map,hq,resultant_one_right,coeff_map,coeff_natDegree]
    exact pow_ne_zero _ hp
  obtain ⟨a,b,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant p q le_rfl
    (Nat.le_succ q.natDegree) (.inr (Nat.succ_ne_zero _))
  obtain ⟨u,hu⟩ := (hr.map (C : B →+* B[X])).exists_right_inv
  refine ⟨a*u,b*u,?_⟩
  rw [←hu,←he]
  ring

theorem coprime_lift {k r : Integral} (hk : down (QuadraticAlgebra.norm k).leadingCoeff ≠ 0)
    (hr : red r = 1) : IsCoprime k r := by
  have hh := coprime_poly (q:=QuadraticAlgebra.norm r) hk (by rw [←norm_red,hr,map_one])
  have hh' := hh.map (algebraMap B[X] Integral)
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    QuadraticAlgebra.algebraMap_norm_eq_mul_star] at hh'
  exact IsCoprime.mono (dvd_mul_right _ _) (dvd_mul_right _ _) hh'

theorem residue_generator {k : Integral} {g : Fiber} (hkg : g ∣ red k)
    (hk0 : red k ≠ 0)
    (hd : (QuadraticAlgebra.norm k).natDegree ≤ (QuadraticAlgebra.norm g).natDegree) :
    Ideal.span {red k} = Ideal.span {g} ∧
      down (QuadraticAlgebra.norm k).leadingCoeff ≠ 0 := by
  obtain ⟨w,hw⟩ := hkg
  have hne := ASNormNe chartSeven hk0
  have hmul := congrArg QuadraticAlgebra.norm hw
  rw [map_mul] at hmul
  have h0 := mul_ne_zero_iff.mp (hmul ▸ hne :
    QuadraticAlgebra.norm g * QuadraticAlgebra.norm w ≠ 0)
  have dd := congrArg natDegree hmul
  rw [natDegree_mul h0.1 h0.2] at dd
  have dle : (QuadraticAlgebra.norm (red k)).natDegree ≤
      (QuadraticAlgebra.norm k).natDegree := by rw [norm_red];exact natDegree_map_le
  have dw : (QuadraticAlgebra.norm w).natDegree = 0 := by omega
  have de : (QuadraticAlgebra.norm (red k)).natDegree =
      (QuadraticAlgebra.norm k).natDegree := by omega
  have hu : IsUnit w := by
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
    obtain ⟨c,hc⟩ := natDegree_eq_zero.mp dw
    exact Polynomial.isUnit_iff.mpr ⟨c,isUnit_iff_ne_zero.mpr
      (fun e => h0.2 (by rw [←hc,e,map_zero])),hc⟩
  refine ⟨by rw [hw,Ideal.span_singleton_mul_right_unit hu],?_⟩
  have hlead := leadingCoeff_ne_zero.mpr hne
  rw [leadingCoeff,de,norm_red,coeff_map,coeff_natDegree] at hlead
  exact hlead

end
end F57Half.LocalTwo
