import Conjectures.Goldbach.Anon16Fermat7p11.Part7Pairs

noncomputable section
namespace F711.Descent
open Polynomial D0
variable {p u v g : K[X]}

theorem pair_remainder (p u v : K[X]) :
    pairIdeal p u (v %ₘ u) = pairIdeal p u v := by
  obtain ⟨q,hq⟩ := dvd_modByMonic_sub v u
  have he : sectionY p (v %ₘ u) = sectionY p v - embed p u * embed p q := by
    rw [← map_mul,← hq]
    apply QuadraticAlgebra.ext
    · change -(v %ₘ u) = -v - (v %ₘ u - v)
      ring
    · change (1:K[X]) = 1 - 0
      exact (sub_zero 1).symm
  rw [pairIdeal,pairIdeal,he,Ideal.span_pair_sub_left_mul]

theorem pair_complement (h : Irreducible p) (he : v^2 - p = u*g) :
    cls (pairIdeal p u v) = -cls (pairIdeal p g v) := by
  rw [eq_neg_iff_add_eq_zero,← cls_mul (pair_ne _ _ _) (pair_ne _ _ _)]
  by_cases hc : p ∣ g
  · have hn : ¬p ∣ u := by
      intro hu
      have hv : p ∣ v := h.prime.dvd_of_dvd_pow
        (show p ∣ v^2 by rw [← sub_add_cancel (v^2) p,he]
                         exact dvd_add (dvd_mul_of_dvd_left hu g) dvd_rfl)
      have hs : p^2 ∣ p := by
        have hm := dvd_sub (pow_dvd_pow_of_dvd hv 2)
          (show p^2 ∣ u*g by rw [sq]; exact mul_dvd_mul hu hc)
        rwa [← he,sub_sub_cancel] at hm
      exact h.not_isUnit (h.squarefree p (by rwa [← sq]))
    rw [mul_comm,pair_swap (he.trans (mul_comm _ _)) (h.coprime_iff_not_dvd.mpr hn),
      cls_principal]
  · rw [pair_swap he (h.coprime_iff_not_dvd.mpr hc),cls_principal]

/-- Reduction of an affine ideal class to Mumford data of degree at most five.
No leading coefficient condition on the curve is needed. -/
theorem reduced_pair (h : Irreducible p) (hd : p.natDegree = 11) (P : Jac p) :
    ∃ a b : K[X], a.Monic ∧ IsCoprime p a ∧ a ∣ p-b^2 ∧ a.natDegree ≤ 5 ∧
      b.natDegree < a.natDegree + 1 ∧
      (P = cls (pairIdeal p a b) ∨ P = -cls (pairIdeal p a b)) := by
  classical
  let : IsDedekindDomain (Coord p) := coord_dedekind (by rw [hd]; decide) h.separable.squarefree
  let R (n : ℕ) := ∃ a b : K[X], a.Monic ∧ a ∣ p-b^2 ∧ a.natDegree = n ∧
      (P = cls (pairIdeal p a b) ∨ P = -cls (pairIdeal p a b))
  have ex : ∃ n, R n := by
    obtain ⟨a,b,ha,_,hv,he⟩ := represent_pair h hd P
    exact ⟨_,a,b,ha,hv,rfl,he⟩
  obtain ⟨a,b,ha,hv,hn,he⟩ := Nat.find_spec ex
  let w := b %ₘ a
  have hw : a ∣ p - w^2 := by
    have hh : a ∣ w^2 - b^2 := by
      rw [sq_sub_sq]
      exact dvd_mul_of_dvd_right (dvd_modByMonic_sub b a) _
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hv hh
  have he' : P = cls (pairIdeal p a w) ∨ P = -cls (pairIdeal p a w) := by
    rwa [show w = b %ₘ a from rfl,pair_remainder]
  have hw' : w.natDegree < a.natDegree ∨ w = 0 := by
    by_cases e : a = 1
    · exact Or.inr ((modByMonic_eq_zero_iff_dvd ha).mpr (by rw [e]; exact one_dvd _))
    · exact Or.inl (natDegree_modByMonic_lt b ha e)
  have hs : a.natDegree ≤ 5 := by
    by_contra! hl
    obtain ⟨g,hg⟩ := dvd_sub_comm.mp hw
    have hg0 : g ≠ 0 := by
      intro e
      rw [e,mul_zero] at hg
      exact notFSquare hd w (sub_eq_zero.mpr (sub_eq_zero.mp hg).symm)
    have hmin : Nat.find ex ≤ g.natDegree := by
      apply Nat.find_min' ex
      refine ⟨normalize g,w,monic_normalize hg0,normalize_dvd_iff.mpr ?_,
        natDegree_normalize,?_⟩
      · exact dvd_sub_comm.mp (by rw [hg]; exact dvd_mul_left _ _)
      · rw [normalize_pair]
        rw [pair_complement h hg,neg_neg] at he'
        exact he'.symm
    have hdeg := natDegree_sub_le (w^2) p
    rw [hg,natDegree_mul ha.ne_zero hg0,natDegree_pow,hd] at hdeg
    rcases hw' with hlt|hz
    · omega
    · rw [hz,natDegree_zero] at hdeg
      omega
  have hc : IsCoprime p a := h.coprime_iff_not_dvd.mpr fun e => by
    have := natDegree_le_of_dvd e ha.ne_zero
    omega
  refine ⟨a,w,ha,hc,hw,hs,?_,he'⟩
  rcases hw' with hlt|hz
  · omega
  · simp [hz]

end F711.Descent
end
