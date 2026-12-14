import Conjectures.Goldbach.FctCube10.QR1
import Conjectures.Goldbach.FctCube10.QuinticLeaves
import Conjectures.Goldbach.FctCube10.Rational
import Conjectures.Goldbach.FctCube10.TwoHalves
import Conjectures.Goldbach.FctCube10.Certificate
import Conjectures.Goldbach.FctCube10.OneHalves
import Conjectures.Goldbach.FctCube10.ZeroHalves
import Conjectures.Goldbach.FctCube10.Mu
import Conjectures.Goldbach.FctCube10.Jacobian
import Conjectures.Goldbach.FctCube10.QR6

section
-- Cube10SpecializedCheckpoint
open FctCube10.PureCubic NumberField
namespace FctCube10.PureCubic.Five.Specialized
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 2048 in
theorem projected_twist {u v z s:ℤ} {α:K} (hα:α≠0) (ee:(u:K)-v*a=eps s*α^5)
    (he:u^3-2*v^3=z^5) : IsTwist s ((z:K)/α^3) (3*(u+v*a)/α^5) := by
  have e : (u:K)^3-2*(v:K)^3=(z:K)^5 := by exact_mod_cast he
  let B : K := (u:K)^2+u*v*a+(v:K)^2*a^2
  have hB : eps s*α^5*B=(z:K)^5 := by
    rw [←ee]
    unfold B
    linear_combination e - (v:K)^3*a_relation
  have hY : (eps s*α^5)^2 + 3*((u:K)+v*a)^2 = 4*B := by
    rw [←ee];unfold B;ring
  unfold IsTwist
  field_simp [eps_ne s,hα]
  linear_combination eps s*α^5*hY+4*hB
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 2048 in
theorem one_project_of_trivial22 (H:PlusOne.Halve.Trivial22) :
    SpecializedCut 1 := by
  intro u v z α _ _ hc ho hz he hα ee
  have ht : Proj 1 u v ((z:K)/α^3) (3*(u+v*a)/α^5) := by
    refine ⟨hc,projected_twist hα ee he,?_⟩
    rw [ee]
    field_simp [hα]
  have hs := PlusOne.Halve.algebraic_sieve H ho ht
  have h3 : ¬(3:ℤ)∣u+v := by
    intro huv
    apply hz
    have pp : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    apply pp.dvd_of_dvd_pow (n:=5)
    rw [← he,show u^3-2*v^3=(u+v)*(u^2-u*v+v^2) - 3*v^3 by ring]
    exact dvd_sub (dvd_mul_of_dvd_left huv _) (dvd_mul_right _ _)
  have huu : u=v := by omega
  subst u
  have hunit : IsUnit v := hc.isUnit_of_dvd' (dvd_refl _) (dvd_refl _)
  have hn : z = -v := by
    apply (show Odd (5:ℕ) by decide).pow_injective
    change z^5=(-v)^5
    rcases Int.isUnit_iff.mp hunit with hh|hh <;> rw [← he,hh] <;> norm_num
  rcases Int.isUnit_iff.mp hunit with hh|hh <;> rw [hn,hh] <;> decide
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 2048 in
theorem zero_project_algebraic : SpecializedCut 0 := by
  intro u v z α hu hv _ ho _ _ _ ee
  exact (ZeroSeed.Model.Halve.no_alpha hu hv ho ee).elim
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 2048 in
theorem minus_two_project_algebraic : SpecializedCut (-2) := by
  intro u v z α _ _ hc ho hz he hα ee
  have ht : Proj (-2) u v ((z:K)/α^3) (3*(u+v*a)/α^5) := by
    refine ⟨hc,projected_twist hα ee he,?_⟩
    rw [ee]
    field_simp [hα]
  have hs : u = -v := MinusTwo.Halve.projected MinusTwo.Halve.trivial18 ho ht
  apply False.elim
  apply hz
  have pp : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  apply pp.dvd_of_dvd_pow (n:=5)
  rw [←he,hs]
  exact ⟨-v^3,by ring⟩
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 2048 in
theorem plus_one_pid : IsPrincipalIdealRing (𝓞 PlusOne.L) :=
  FctCube10.PCheck.sp1_pid (AlgEquiv.refl (R := K) (A₁ := PlusOne.L))
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 2048 in
theorem frozen_two_cut_specialized (hminus : SpecializedCut (-1)) (hplus : SpecializedCut 2) :
    frozenCube10 := by
  letI := plus_one_pid
  exact frozen_reduced Backward.minus_leaf Backward.plus_leaf
    (even_of_five_specialized minus_two_project_algebraic
    hminus zero_project_algebraic (one_project_of_trivial22 PlusOne.Halve.trivial22) hplus)
end FctCube10.PureCubic.Five.Specialized
end
section
-- Cube10CompleteSpecialized
namespace FctCube10.PureCubic.Five
theorem cube10_complete_specialized : frozenCube10 :=
  Specialized.frozen_two_cut_specialized CubicQR.specialized_m1 CubicQR.specialized_s2
end FctCube10.PureCubic.Five
end
