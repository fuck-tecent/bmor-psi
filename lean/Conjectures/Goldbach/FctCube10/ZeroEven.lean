import Conjectures.Goldbach.FctCube10.ZeroAdmit
import Conjectures.Goldbach.FctCube10.CleanSquareVal
section
-- C10ZeroUnits
open NumberField Module IsDedekindDomain
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
open Local Sieve
noncomputable section
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
def only_even := selmerGroup (R:=𝓞 K) (K:=K) (S:=∅) (n:=2)
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem even_range : only_even=iU.range := by
  have : Subsingleton (ClassGroup (𝓞 K)) :=
    (Nat.card_eq_one_iff_unique.mp (by rw [Nat.card_eq_fintype_card]; exact class_number_one)).1
  exact selmerGroup_empty
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8000 in
theorem exclude_even (z:Units.ModPow K 2) (h:Admissible z) (he:z∈only_even) : z=1 := by
  rw [even_range] at he
  obtain ⟨x,rfl⟩ := he
  obtain ⟨u,rfl⟩ := code_bijective.surjective x
  rw [code_trivial u h]
  simp [code]
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
end
section
-- C10ZeroWeak
open NumberField Module IsDedekindDomain
open Polynomial hiding map_div
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
noncomputable section
set_option maxHeartbeats 1900000 in
set_option maxRecDepth 9000 in
theorem not_sq_P (y : K) : 9-6*a+3*a^2 ≠ y^2 := by
  intro h
  let x : 𝓞 K := 9-6*A+3*A^2
  have hx : algebraMap (𝓞 K) K x=y^2 := by
    rw [show x=9-6*A+3*A^2 from rfl,map_add,map_mul,map_sub,map_mul,map_pow,map_ofNat,map_ofNat,map_ofNat]
    exact h
  have hi : IsIntegral ℤ y :=
    IsIntegral.of_pow (n:=2) (by decide) (by rw [←hx]; exact x.isIntegral_coe)
  let Y : 𝓞 K := ⟨y,hi⟩
  have he : x=Y^2 := RingOfIntegers.coe_injective (by rw [map_pow]; exact hx)
  have hv : aeval (4:ZMod 7) (minpoly ℤ pbZ.gen) = 0 := by
    rw [pbZ_gen,minpoly_b A_relation]; exact aeval_F (by decide)
  let φ := pbZ.lift (4:ZMod 7) hv
  have hA : φ A = 4 := by rw [← pbZ_gen]; exact pbZ.lift_gen _ hv
  have h7 := congrArg φ he
  simp only [x,map_add,map_sub,map_mul,map_pow,map_ofNat,hA] at h7
  exact (show ∀ t : ZMod 7, 9-6*4+3*4^2≠t^2 by decide) (φ Y) h7
set_option maxHeartbeats 1900000 in
set_option maxRecDepth 9000 in
theorem D_nontrivial : dClass ≠ 1 := by
  intro h
  obtain ⟨u,hu,hd⟩ := D_rep
  rw [hd] at h
  obtain ⟨x,hx⟩ := Units.ModPow.mk_eq_one_iff_exists_val_eq_pow.mp h
  exact not_sq_P x (hu.symm.trans hx)
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
end
