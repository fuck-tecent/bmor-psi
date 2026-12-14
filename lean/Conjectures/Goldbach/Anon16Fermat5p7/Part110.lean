import Conjectures.Goldbach.Anon16Fermat5p7.Part086
import Conjectures.Goldbach.Anon16Fermat5p7.Part106
import Conjectures.Goldbach.Anon16Fermat5p7.Part108
import Conjectures.Goldbach.Anon16Fermat5p7.Part109

noncomputable section
namespace F57Half.CPole
open Polynomial F57Profile Ideals F57Lattice
open LocalTwo (B up down upP)
open COverlap (Good affine z pointP)
open CLocalTwo (Integral Rational inc)

theorem seed_power {J : Ideal Integral} {F : Integral} (hf : Approx (J^11) 1 F)
    (k m : ℕ) : Approx ((J^m)^11) (depth k m) (F^m) := by
  by_cases hm : m=0
  · rw [hm, pow_zero, pow_zero]
    exact ⟨1,by rw [one_pow];simp,Close.refl _ _⟩
  obtain ⟨r,hr,_⟩ := (FiniteMultiplicity.of_prime_left
    (Nat.prime_iff.mp Nat.prime_two) hm).exists_eq_pow_mul_and_not_dvd
  have hp := hf.power_of_dvd (by decide) (r:=multiplicity 2 m) (m:=m) ⟨r,hr⟩
  rw [←pow_mul,Nat.mul_comm,pow_mul] at hp
  exact hp.weaken (by rw [depth,ite_eq_right hm]; exact min_le_right _ _)

theorem pole_near {k : ℕ} {J : Ideal Integral} {F E : Integral}
    (hf : Approx ((pointP.comap inc)^11) 1 F)
    (hz : z + 2^k * E ∈ J) (m : ℕ) :
    Approx ((J*(pointP.comap inc)^m)^11) (depth k m) (z^11*F^m) := by
  have ha : Approx (J^11) k (z^11) := by
    have h : Close k z (z+2^k*E) := ⟨-E,by ring⟩
    exact ⟨_,Ideal.pow_mem_pow hz 11,h.pow 11⟩
  rw [mul_pow]
  exact (ha.weaken (depth_le k m)).mul (seed_power hf k m)

theorem pole_norm {p : B[X]} {l : B} (hm : p.Monic)
    (hd : upP p ∣ model-(v l)^2) (m : ℕ) :
    ∀ t ∈ (((I p l).comap inc)*(pointP.comap inc)^m)^11, (p*(X-C 5)^m)^11 ∣ t.norm :=
  fun _ ht => COverlap.twist_norm_dvd hm hd m ht

end F57Half.CPole
