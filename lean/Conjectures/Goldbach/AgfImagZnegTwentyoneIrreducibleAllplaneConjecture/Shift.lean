import Mathlib
import Conjectures.Goldbach.AgfImagZnegTwentyoneIrreducibleAllplaneConjecture.High
import Conjectures.Goldbach.AgfImagZnegTwentyoneIrreducibleAllplaneConjecture.Generators
import Conjectures.Goldbach.AgfImagZnegTwentyoneIrreducibleAllplaneConjecture.Distribution
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYRayPrimeTheorem

-- Adapted for the field of discriminant -84 from andrewli06, ed5f9ad1f, Shift.lean.
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Irred21

variable {I : Idl} {a : R}

theorem unit_red : IsUnit (red I a) ↔ IsCoprime (prin a) I :=
  MaynardFiniteRay.unit_residue (iso a)

namespace Residues
variable {s t : Finset Idl} {p : Idl} {x y z c : R}

theorem product_unit (hs : Primes s) (hx : Good s x) : IsUnit (red (md s) x) := by
  rw [unit_red]
  apply IsCoprime.prod_right
  intro p hp
  have hm := max_prime (hs p hp)
  let := Ideal.Quotient.field p
  rw [← unit_red,isUnit_iff_ne_zero]
  exact hx p hp

theorem exists_match (hs : Primes s) (hy : Good s y) (z : R) :
    ∃ b : R, ∀ p ∈ s, red p y * red p b = red p z := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (product_unit hs hy)
  obtain ⟨b,hb⟩ := red_surj (md s) (u * red (md s) z)
  refine ⟨b,fun p hp => ?_⟩
  have h : red (md s) (y*b) = red (md s) z := by rw [map_mul,hb,← mul_assoc,hu,one_mul]
  rw [← map_mul]
  exact red_lower (Ideal.dvd_iff_le.mp (dvd_prod_of_mem id hp)) h

def matchAt (s : Finset Idl) (z y : R) :=
  if h : Primes s ∧ Good s y then (exists_match h.1 h.2 z).choose else 0

theorem match_eq (hs : Primes s) (hy : Good s y) (z : R) (hp : p ∈ s) :
    red p y * red p (matchAt s z y) = red p z := by
  rw [matchAt,dite_eq_left ⟨hs,hy⟩]
  exact (exists_match hs hy z).choose_spec p hp

theorem match_good (hs : Primes s) (hy : Good s y) (hz : Good s z) :
    Good s (matchAt s z y) := by
  intro p hp e
  apply hz p hp
  rw [← match_eq hs hy _ hp,e,mul_zero]

theorem match_equal (hs : Primes s) (hy : Good s y) (hx : Good s x) (hz : Good s z)
    (hp : p ∈ s) :
    red p y = red p x ↔ red p (matchAt s z y) = red p (matchAt s z x) := by
  have hm := max_prime (hs p hp)
  have h := (match_eq hs hy z hp).trans (match_eq hs hx z hp).symm
  constructor
  · intro he
    rw [he] at h
    exact mul_left_cancel₀ (hx p hp) h
  · intro he
    rw [he] at h
    exact mul_right_cancel₀ (match_good hs hx hz p hp) h

def test (s : Finset Idl) (z a : R) : ℝ :=
  ∏ p ∈ s, ((if red p a = red p z then 1 else 0) - freq p)

theorem Good.mul (hs : Primes s) (hx : Good s x) (hy : Good s y) :
    Good s (x*y) := by
  intro p hp
  have hm := max_prime (hs p hp)
  rw [map_mul]
  exact mul_ne_zero (hx _ hp) (hy _ hp)

theorem test_kernel (hs : Primes s) (hx : Good s x) (hy : Good s y) (hc : Good s c)
    (htt : t ⊆ s) (h : x * y = c * a) (z : R) :
    test t z a = kernel t (matchAt s (c*z) y) x := by
  apply prod_congr rfl
  intro p hp
  have hm := max_prime (hs p (htt hp))
  rw [centred_at (hx p (htt hp))]
  have e : red p a = red p z ↔ red p x = red p (matchAt s (c*z) y) := by
    conv_rhs => rw [← mul_right_inj' (hy p (htt hp)),match_eq hs hy _ (htt hp)]
    rw [← mul_right_inj' (hc p (htt hp)),← map_mul,← map_mul,← map_mul, ← h,mul_comm y x]
  simp only [e]

theorem test_unit (_hs : Primes s) (ha : Good s a) (z : R) :
    test s z a = kernel s z a :=
  prod_congr rfl fun p hp => (centred_at (ha p hp) z).symm

end Residues
end Irred21
