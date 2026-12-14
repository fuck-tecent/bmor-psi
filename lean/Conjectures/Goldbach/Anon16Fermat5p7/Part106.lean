import Conjectures.Goldbach.Anon16Fermat5p7.Part105
import Conjectures.Goldbach.Anon16Fermat5p7.Part067

namespace F57Half.Ideals
open Polynomial
noncomputable section

theorem pair_conj_le {f p v : ℚ[X]} (h : p ∣ f-v^2) :
    pairIdeal f p v * Ideal.map (conjugate f) (pairIdeal f p v) ≤ Ideal.span {embed f p} := by
  have h1 : conjugate f (embed f p) = embed f p := (conjugate f).commutes _
  have hn : QuadraticAlgebra.norm (sectionY f v) = v^2-f := by
    rw [QuadraticAlgebra.norm_def]
    change (-v)*(-v)+0*(-v)*1-f*1*1=_
    ring
  unfold pairIdeal
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,h1,Ideal.span_pair_mul_span_pair,
      Ideal.span_le]
  intro x hx
  rw [SetLike.mem_coe,Ideal.mem_span_singleton]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact dvd_mul_right _ _
  · exact dvd_mul_right _ _
  · exact dvd_mul_left _ _
  · change embed f p ∣ sectionY f v * star (sectionY f v)
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,hn]
    exact map_dvd (embed f) (dvd_sub_comm.mp h)

theorem norm_twist {f p q : ℚ[X]} (I P : Ideal (Curve f))
    (hi : I * Ideal.map (conjugate f) I ≤ Ideal.span {embed f p})
    (hp : P * Ideal.map (conjugate f) P = Ideal.span {embed f q})
    {m n : ℕ} {z : Curve f} (hz : z ∈ (I*P^m)^n) :
    (p*q^m)^n ∣ z.norm := by
  have h : (I*P^m)^n * ((I*P^m)^n).map (conjugate f) ≤
      Ideal.span {embed f ((p*q^m)^n)} := by
    rw [Ideal.map_pow,Ideal.map_mul,Ideal.map_pow,←mul_pow,mul_mul_mul_comm,
        ←mul_pow,hp,map_pow,map_mul,map_pow,←Ideal.span_singleton_pow,
        ←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_pow]
    exact Ideal.pow_right_mono (Ideal.mul_mono hi le_rfl) _
  apply reflectDvd f
  change embed f ((p*q^m)^n) ∣ algebraMap ℚ[X] (Curve f) z.norm
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  exact Ideal.mem_span_singleton.mp (h (Ideal.mul_mem_mul hz (Ideal.mem_map_of_mem (conjugate f) hz)))

end
end F57Half.Ideals

namespace F57Half.COverlap
open Polynomial CLocalTwo
open LocalTwo (B upP up upInj)
noncomputable section

theorem norm_inc (k : Integral) :
    (inc k).norm = k.norm.map up := by
  unfold inc
  exact LocalTwo.norm_translate _ _ _ _ _

theorem twist_norm_dvd {p : B[X]} {v : ℚ[X]} (hm : p.Monic)
    (hp : upP p ∣ c7f-v^2) (m : ℕ) {z : Integral}
    (hz : z ∈ ((Ideals.pairIdeal c7f (upP p) v).comap inc * (pointP.comap inc)^m)^11) :
    (p*(X-C 5)^m)^11 ∣ z.norm := by
  let I : Ideal Rational := Ideals.pairIdeal c7f (upP p) v
  have hz' : inc z ∈ (I*pointP^m)^11 := by
    rw [← Ideal.mem_comap,contractPow,contractMul,contractPow]
    exact hz
  have hP : pointP * Ideal.map (Ideals.conjugate c7f) pointP =
      Ideal.span {Ideals.embed c7f (X-C 5)} :=
    Ideals.productConjugate c7f Fermat57.C7Monic.point (by norm_num)
  have h := Ideals.norm_twist I pointP (Ideals.pair_conj_le hp) hP hz'
  apply (Polynomial.map_dvd_map up upInj ((hm.mul ((monic_X_sub_C _).pow _)).pow _)).mp
  rw [Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    map_X,map_C,map_ofNat,←norm_inc]
  exact h

end
end F57Half.COverlap
