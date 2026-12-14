import Conjectures.Goldbach.FctCube9.EisensteinUnit
import Mathlib.RingTheory.PrincipalIdealDomain
namespace FctCube9
theorem norm_cube_in_coordinates
    {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (w : R)
    (hw : w^2 + w + 1 = 0)
    (hcoords : Function.Bijective (fun a : ℤ × ℤ => (a.1 : R)+(a.2 : R)*w))
    (hunit : ∀ u : Rˣ, (u : R) = 1 ∨ (u : R) = -1 ∨ (u : R) = w ∨
      (u : R) = -w ∨ (u : R) = w^2 ∨ (u : R) = -w^2)
    (a b c : ℤ) (hodd : (a+b) % 2 = 1)
    (hab : IsCoprime (a : R) (b : R)) (hc : IsCoprime (c : R) 12)
    (hN : a^2+3*b^2=c^3) :
    ∃ r s : ℤ, (a : R)+(b : R)*(1+2*w) = ((r : R)+(s : R)*(1+2*w))^3 := by
  let d : R := 1+2*w
  let x : R := (a : R)+(b : R)*d
  let y : R := (a : R)-(b : R)*d
  have hd : d^2 = -3 := by dsimp [d]; linear_combination 4*hw
  have hn : x*y=(c : R)^3 := by
    have e := congrArg (Int.castRingHom R) hN
    change ((a^2+3*b^2 : ℤ) : R) = ((c^3 : ℤ) : R) at e
    push_cast at e
    dsimp [x,y]; linear_combination e - (b : R)^2 * hd
  have nottwo : ¬ (2 : R) ∣ x := by
    rintro ⟨z,hz⟩
    obtain ⟨⟨u,v⟩,hu⟩ := hcoords.2 z
    change (u : R)+(v : R)*w = z at hu
    have E : ((a+b,2*b) : ℤ × ℤ) = (2*u,2*v) := by
      apply hcoords.1
      change ((a+b : ℤ) : R)+((2*b : ℤ) : R)*w =
        ((2*u : ℤ) : R)+((2*v : ℤ) : R)*w
      push_cast
      dsimp [x,d] at hz
      linear_combination hz - 2*hu
    have e := congrArg Prod.fst E
    change a+b=2*u at e
    omega
  have hx : x ≠ 0 := fun e => nottwo (e ▸ dvd_zero (2 : R))
  have H : IsCoprime x y := by
    apply isCoprime_of_irreducible_dvd (fun e => hx e.1)
    intro p hp hpx hpy
    exact no_common_prime_norm (a : R) (b : R) (c : R) d hd hn hab hc p hp.prime hpx hpy
  obtain ⟨z,⟨u,hu⟩⟩ := exists_associated_pow_of_mul_eq_pow' H hn
  obtain ⟨⟨A,B⟩,hAB⟩ := hcoords.2 z
  change (A : R)+(B : R)*w = z at hAB
  have hp : A % 2 ≠ 0 ∨ B % 2 ≠ 0 := by
    by_contra! HH
    have eA : (A : R) = 2 * ((A/2 : ℤ) : R) := by
      have e : A = 2*(A/2) := by omega
      simpa using congrArg (Int.castRingHom R) e
    have eB : (B : R) = 2 * ((B/2 : ℤ) : R) := by
      have e : B = 2*(B/2) := by omega
      simpa using congrArg (Int.castRingHom R) e
    apply nottwo
    refine ⟨(2 : R)^2 * (((A/2 : ℤ) : R)+((B/2 : ℤ) : R)*w)^3 * (u : R),?_⟩
    rw [← hu,← hAB,eA,eB]
    ring
  apply normalize_eisenstein_unit w hw hcoords.1 a b A B hp (u : R) (hunit u)
  change x = _
  rw [← hAB] at hu
  rw [← hu]
  ring

end FctCube9

