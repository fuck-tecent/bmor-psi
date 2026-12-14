import Conjectures.Goldbach.FctCube15.QGood
import Conjectures.Goldbach.FctCube15.QOdd
import Conjectures.Goldbach.FctCube15.QEliminate
import Conjectures.Goldbach.FctCube15.QClear

namespace FctCube15.Quintic
open NumberField Polynomial Algebra

/-- Eliminate the unit in the quintic field after testing all finite places.
The square root gives a polynomial representative modulo the curve polynomial. -/
theorem global_square (U V : ℚ[X]) (hg : CD.Good U V)
    (he : U ∣ V^2 + CD.A*V - X^5) : ∃ B : ℚ[X], CD.F ∣ B^2-U := by
  obtain ⟨y,b,p,q,r,hy,hn,hm,hp,hy'⟩ := clear_curve hg he
  have H (d : 𝓞 K) (hd : Prime d) : Even (multiplicity d y) := by
    by_cases h : d ∣ 2 ∨ d ∣ 5
    · exact even_bad hy hn hd h
    exact even_good hg.1 hg.2.1 he hy hy' hd (not_or.mp h).1 (not_or.mp h).2
  obtain ⟨u,z,hu,hz⟩ := associated_square hy H
  have hnonneg : 0 ≤ Algebra.norm ℤ y := by
    obtain ⟨t,ht⟩ := hn
    rw [ht]
    exact mul_self_nonneg _
  obtain ⟨w,hw⟩ := eliminate_unit hu hz hm hp hnonneg
  apply poly_square U
  have hbn : b ≠ 0 := by
    intro hb
    have hny : (y:K) ≠ 0 := by exact_mod_cast hy
    exact hny (by rw [hy',hb]; ring)
  refine ⟨(w:K)/b,?_⟩
  have h : (y:K)=(w:K)*(w:K) := by rw [hw]; rfl
  rw [hy'] at h
  field_simp
  linear_combination h

end FctCube15.Quintic
