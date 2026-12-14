import Conjectures.Goldbach.Anon16Fermat5p11.Part059
import Conjectures.Goldbach.Anon16Fermat5p11.Part038
import Conjectures.Goldbach.Anon16Fermat5p11.Part017

namespace F511Twist

open Fermat511

variable {u b v w : ℤ} {β : Golden}

theorem no_twist (hd : DWitness u b v w) :
    (11:ℤ) ∣ u ∧ ∃ t : Golden, alpha u v = t^11 :=
  untwist F511Golden.twist hd

theorem sqrt5 : (2*phi-1)^2 = 5 := by
  have h : phi^2 = 1 + phi := by
    unfold phi
    rw [QuadraticAlgebra.omega_pow_two_eq_add, one_smul, one_smul]
  linear_combination 4*h

theorem conjugate (t : Golden) : t - star t = (t.im : Golden) * (2*phi-1) := by
  have h := twice t
  rw [QuadraticAlgebra.algebraMap_trace_eq_add_star, algebraMap_int_eq, Int.coe_castRingHom] at h
  linear_combination h

theorem norm_root (hd : DWitness u b v w) (he : alpha u v = β^11) :
    β * star β = (b:Golden) := by
  have h : β.norm = b := by
    apply Odd.pow_injective (by decide : Odd 11)
    dsimp only
    rw [← map_pow, ← he, alpha_norm hd]
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h, algebraMap_int_eq, Int.coe_castRingHom]

theorem diff_root (he : alpha u v = β^11) :
    β^11-(star β)^11 = 5^19*(2*phi-1)*(u:Golden)^22 := by
  rw [← star_pow, ← he, conjugate, show (alpha u v).im = 5^19*u^22 from rfl]
  rw [Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat]
  ring

theorem to_lucas (hd : DWitness u b v w) :
    (11:ℤ) ∣ u ∧ ∃ q : ℤ, q * F511Lucas.U b q = 5^19*u^22 := by
  obtain ⟨hu,t,ht⟩ := no_twist hd
  exact ⟨hu,t.im,F511Lucas.factor_identity sqrt5 (norm_root hd ht) (conjugate t) (diff_root ht)⟩

theorem to_genus_two (hd : DWitness u b v w) :
    ∃ X Y : ℚ, 0 < X ∧ Y^2 = F511Lucas.F X := by
  obtain ⟨hu,q,hq⟩ := to_lucas hd
  exact F511Lucas.reduce hd.bpos hd.b5 hd.coprime hd.nz hu hq

abbrev GenusTwo : Prop := ∀ X Y : ℚ, 0 < X → Y^2 ≠ F511Lucas.F X

theorem exclude_ramified (hG : GenusTwo) : NoRamified := by
  apply from_D_integral
  intro u b v w hd
  obtain ⟨X,Y,hX,hY⟩ := to_genus_two hd
  exact hG _ _ hX hY

theorem from_C11_and_genus_two (hC : C11Affine) (hG : GenusTwo) :
    (by
      classical
      exact
        ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^5 + y^5 ≠ z^11) :=
  from_C11_and_branch hC (exclude_ramified hG)

end F511Twist
