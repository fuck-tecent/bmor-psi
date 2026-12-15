import Conjectures.Goldbach.Anon16Fermat7p11.Part5QResidue

noncomputable section
namespace F711.Descent
open Polynomial

variable {p : K[X]} [Fact (Irreducible p)]

omit [Fact (Irreducible p)] in
theorem infinite_square (ho : Odd p.natDegree) (x : Coord p) :
    ∃ c : K, x.norm.leadingCoeff * (-p.leadingCoeff)^x.norm.natDegree = c^2 := by
  have hp : p ≠ 0 := by rintro rfl; simp at ho
  rw [norm_formula]
  by_cases hi : x.im = 0
  · refine ⟨x.re.leadingCoeff * (-p.leadingCoeff)^x.re.natDegree, ?_⟩
    rw [hi,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,leadingCoeff_pow,natDegree_pow,
      mul_pow, pow_mul, pow_right_comm]
  have hd : (p*x.im^2).natDegree = p.natDegree + 2*x.im.natDegree := by
    rw [natDegree_mul hp (pow_ne_zero _ hi),natDegree_pow]
  have he : (x.re^2).natDegree ≠ (p*x.im^2).natDegree := by
    obtain ⟨n,hn⟩ := ho
    rw [hd,natDegree_pow]
    omega
  rcases lt_or_gt_of_ne he with h|h
  · obtain ⟨n,hn⟩ := ho
    refine ⟨x.im.leadingCoeff * (-p.leadingCoeff)^(n+x.im.natDegree+1),?_⟩
    have h' : (x.re^2).degree < (p*x.im^2).degree := by
      rw [degree_eq_natDegree (mul_ne_zero hp (pow_ne_zero _ hi))]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr h)
    rw [leadingCoeff_sub_of_degree_lt' h', natDegree_sub_eq_right_of_natDegree_lt h,
      hd,hn,leadingCoeff_mul,leadingCoeff_pow,
      mul_pow, ← pow_mul]
    rw [show (n+x.im.natDegree+1)*2 = 2*n+1+2*x.im.natDegree+1 by omega,
      pow_succ]
    ring
  · have hr : x.re ≠ 0 := by rintro e; simp [e] at h
    have h' : (p*x.im^2).degree < (x.re^2).degree := by
      rw [degree_eq_natDegree (pow_ne_zero _ hr)]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr h)
    refine ⟨x.re.leadingCoeff * (-p.leadingCoeff)^x.re.natDegree, ?_⟩
    rw [leadingCoeff_sub_of_degree_lt h',natDegree_sub_eq_left_of_natDegree_lt h,
      leadingCoeff_pow,natDegree_pow,mul_pow,pow_mul,pow_right_comm]

theorem value_norm (ho : Odd p.natDegree) (x : Coord p) (hx : x ≠ 0) :
    value p x.norm = 0 := by
  have hp : Irreducible p := Fact.out
  induction hdeg : x.norm.natDegree using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hd : p ∣ x.norm
    · have hr : p ∣ x.re := by
        apply hp.prime.dvd_of_dvd_pow (n := 2)
        rw [norm_formula] at hd
        exact (dvd_sub_left (dvd_mul_right p _)).mp hd
      obtain ⟨r,hr⟩ := hr
      let y : Coord p := ⟨x.im,r⟩
      have he : x.norm = (-p)*y.norm := by
        rw [norm_formula,norm_formula,hr]
        change (p*r)^2 - p*x.im^2 = -p * (x.im^2-p*r^2)
        ring
      have hy := right_ne_zero_of_mul (show (-p)*y.norm ≠ 0 by rw [← he]; exact norm_ne ho hx)
      have hl : y.norm.natDegree < n := by
        rw [← hdeg, he, natDegree_mul (neg_ne_zero.mpr hp.ne_zero) hy, natDegree_neg]
        obtain ⟨k,hk⟩ := ho
        omega
      have hv : value p (-p) = 0 :=
        (value_assoc hp.ne_zero (show Associated p (-p) from ⟨-1,by simp⟩)).symm.trans
          (value_branch p)
      rw [he,value_mul (neg_ne_zero.mpr hp.ne_zero) hy,hv,
        ih _ hl y (fun h => hy (by rw [h,QuadraticAlgebra.norm_zero])) rfl]
      exact zero_add (0 : SC (AdjoinRoot p))
    · obtain ⟨c,hc⟩ := infinite_square ho x
      rw [value,strip_id hd,adjust,hc,map_mul,map_pow,map_pow,norm_formula,map_sub,map_mul,
        AdjoinRoot.mk_self,zero_mul,sub_zero,map_pow,← mul_pow,sc_sq]

end F711.Descent
end
