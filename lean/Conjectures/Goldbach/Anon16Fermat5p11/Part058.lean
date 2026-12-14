import Conjectures.Goldbach.Anon16Fermat5p11.Part047

namespace F511Half
open Polynomial
abbrev two := Int.castRingHom (ZMod 2)

theorem irreducible_two : Irreducible (fZ.map two) := by
  have hm := fZ_monic.map two
  have h5 : (fZ.map two).natDegree = 5 := (fZ_monic.natDegree_map two).trans fZ_deg
  have h1 : fZ.map two ≠ 1 := by intro h; rw [h,natDegree_one] at h5; contradiction
  apply (hm.irreducible_iff_lt_natDegree_lt h1).mpr
  intro q hq hd hv
  rw [h5,Finset.mem_Ioc] at hd
  have no_root (a : ZMod 2) : q.eval a ≠ 0 := by
    intro h
    have hx : eval a (fZ.map two) = 0 := by
      obtain ⟨p,hp⟩ := hv
      rw [hp,eval_mul,h,zero_mul]
    change eval a (fZ.map (Int.castRingHom (ZMod 2))) = 0 at hx
    rw [fZ_mod_two] at hx
    simp only [eval_add,eval_pow,eval_X,eval_one] at hx
    exact (show ∀ t : ZMod 2, t^5+t^4+t^3+t+1 ≠ 0 by decide) a hx
  rcases (by omega : q.natDegree = 1 ∨ q.natDegree = 2) with d|d
  · apply no_root (-(q.coeff 0))
    nth_rw 2 [hq.eq_X_add_C d]
    simp only [eval_add, eval_X, eval_C, neg_add_cancel]
  have he : q = X^2 + C (q.coeff 1)*X + C (q.coeff 0) := by
    nth_rw 1 [hq.as_sum]
    rw [d]
    simp [Finset.sum_range_succ]
    ring
  have h : q.coeff 1 = 1 ∧ q.coeff 0 = 1 := by
    apply (show ∀ i j : ZMod 2, 0^2+i*0+j ≠ 0 → 1^2+i*1+j ≠ 0 →
      i=1 ∧ j=1 by decide)
    · have hh := no_root 0
      rw [he] at hh
      simpa using hh
    · have hh := no_root 1
      rw [he] at hh
      simpa using hh
  have hq' : q = X^2+X+1 := by rw [he,h.1,h.2]; simp
  have dv : q ∣ X+C 1 := by
    have hs := dvd_sub hv (dvd_mul_right q (X^3))
    change q ∣ fZ.map (Int.castRingHom (ZMod 2)) - q*X^3 at hs
    rw [fZ_mod_two,hq'] at hs
    rw [hq',C_1]
    convert hs using 1
    ring
  have hh := natDegree_le_of_dvd dv (by intro hh; have hn := natDegree_X_add_C (1:ZMod 2); rw [hh,natDegree_zero] at hn; contradiction)
  rw [natDegree_X_add_C,d] at hh
  contradiction

theorem f_irreducible : Irreducible f := by
  rw [← fZ_rat,← IsPrimitive.Int.irreducible_iff_irreducible_map_cast fZ_monic.isPrimitive]
  apply fZ_monic.irreducible_iff_natDegree.mpr
  refine ⟨by intro e; have h := fZ_deg; rw [e,natDegree_one] at h; contradiction,?_⟩
  intro a b ha hb he
  have he' : a.map two * b.map two = fZ.map two := by rw [← Polynomial.map_mul,he]
  have h := ((fZ_monic.map two).irreducible_iff_natDegree.mp irreducible_two).2
    _ _ (ha.map two) (hb.map two) he'
  rwa [ha.natDegree_map,hb.natDegree_map] at h

end F511Half
