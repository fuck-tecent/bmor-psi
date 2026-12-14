import Conjectures.Goldbach.FctCube15.QField
import Conjectures.Goldbach.FctCube15.CDFifth

open Polynomial Algebra NumberField Module

namespace FctCube15.Quintic

noncomputable def theta : K := -5/a^2-5

theorem a_ne : a ≠ 0 := by
  intro h
  have := a_relation
  rw [h] at this
  norm_num at this

theorem a_from_theta : a = 2*(theta+5)^2/25 := by
  unfold theta
  rw [sub_add_cancel]
  field_simp [a_ne]
  linear_combination 25 * a_relation

theorem theta_aeval : aeval theta CD.F = 0 := by
  have h : (theta+5)^5 = -(5^5:K)/4 := by
    rw [theta, sub_add_cancel, div_pow,← pow_mul, mul_comm (2:ℕ),pow_mul,a_relation]
    norm_num
  unfold CD.F CD.A
  simp only [map_add,map_mul,map_pow,map_ofNat,aeval_X]
  linear_combination 4*h

theorem theta_top : adjoin ℚ ({theta} : Set K) = ⊤ := by
  apply top_unique
  have h := pb.adjoin_gen_eq_top
  rw [pb_gen] at h
  rw [← h]
  apply adjoin_singleton_le
  have ht : theta ∈ adjoin ℚ ({theta} : Set K) := subset_adjoin (Set.mem_singleton theta)
  rw [a_from_theta, show 2*(theta+5)^2/25=algebraMap ℚ K (2/25)*(theta+5)^2 by
    simp; ring]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (pow_mem (add_mem ht (by simp)) _)

noncomputable def theta_pb : PowerBasis ℚ K :=
  PowerBasis.ofAdjoinEqTop (IsIntegral.of_finite ℚ theta) theta_top

theorem theta_pb_gen : theta_pb.gen = theta := rfl

theorem theta_degree : (minpoly ℚ theta).natDegree = 5 :=
  theta_pb.finrank.symm.trans degree

theorem curve_degree : CD.F.natDegree = 5 := by
  unfold CD.F CD.A
  compute_degree!

theorem curve_lc : CD.F.leadingCoeff = 4 := by
  rw [leadingCoeff,curve_degree,CD.F,coeff_add,coeff_eq_zero_of_natDegree_lt
    (show (CD.A^2).natDegree < 5 by unfold CD.A; compute_degree!)]
  norm_num

theorem irr_curve : Irreducible CD.F :=
  (associated_of_dvd_of_natDegree_le (minpoly.dvd ℚ theta theta_aeval)
    (ne_zero_of_natDegree_gt (show 0 < CD.F.natDegree by rw [curve_degree]; decide))
    (by rw [curve_degree,theta_degree])).irreducible
    (minpoly.irreducible (IsIntegral.of_finite ℚ theta))

theorem theta_min : minpoly ℚ theta = C (1/4 : ℚ)*CD.F := by
  have h := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (IsIntegral.of_finite ℚ theta)) (minpoly.dvd ℚ theta theta_aeval)
    (by rw [curve_degree,theta_degree])
  rw [curve_lc] at h
  rw [h,← mul_assoc,← C_mul]
  norm_num

theorem poly_square (U : ℚ[X]) (hs : IsSquare (aeval theta U)) :
    ∃ B : ℚ[X], CD.F ∣ B^2-U := by
  obtain ⟨b,hb⟩ := (isSquare_iff_exists_sq _).mp hs
  obtain ⟨B,hB⟩ := theta_pb.exists_eq_aeval' b
  rw [theta_pb_gen] at hB
  have h : aeval theta (B^2-U)=0 := by rw [map_sub,map_pow,← hB,hb,sub_self]
  have hd := minpoly.dvd ℚ theta h
  rw [theta_min] at hd
  exact ⟨B,dvd_trans (dvd_mul_left CD.F _) hd⟩

end FctCube15.Quintic
