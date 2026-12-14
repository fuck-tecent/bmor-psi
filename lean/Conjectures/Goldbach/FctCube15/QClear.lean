import Conjectures.Goldbach.FctCube15.QResultant
import Conjectures.Goldbach.FctCube15.CDLift

open Polynomial NumberField
open scoped nonZeroDivisors

namespace FctCube15.Quintic

private theorem odd_den {x : ℚ} (h : CD.Div2 0 x) : (x.den : ℤ) % 2 = 1 := by
  rcases h with h|h
  · simp [h]
  have hm : multiplicity 2 x.den = 0 := by
    rw [padicValRat_def] at h
    rcases x.num_or_den_zero_padicVal Nat.prime_two with hh|hh <;> omega
  have hnd : ¬ (2:ℕ) ∣ x.den :=
    fun hd => (dvd_iff_multiplicity_ne_zero x.den_nz).mp hd hm
  omega

private theorem clear_coeff {x z : ℚ} (hx : CD.Div2 0 x) (hz : CD.Div2 0 z) :
    ∃ m i j : ℤ, m % 2 = 1 ∧
        (i:K) = (m:K)^2 * algebraMap ℚ K x ∧ (j:K) = (m:K)^2 * algebraMap ℚ K z := by
  let d := (x.den:ℤ)
  let e := (z.den:ℤ)
  refine ⟨d*e,x.num*d*e^2,z.num*e*d^2,?_,?_,?_⟩
  · rw [Int.mul_emod,odd_den hx,odd_den hz]
    decide
  · have h := congrArg (algebraMap ℚ K) (Rat.den_mul_eq_num x)
    rw [map_mul,map_natCast,map_intCast] at h
    unfold d e
    push_cast
    rw [← h]
    ring
  · have h := congrArg (algebraMap ℚ K) (Rat.den_mul_eq_num z)
    rw [map_mul,map_natCast,map_intCast] at h
    unfold d e
    push_cast
    rw [← h]
    ring

private theorem clear_eval {U : ℚ[X]} (hu : U.Monic) (hdeg : U.natDegree = 2)
    {m i j : ℤ} (hi : (i:K) = (m:K)^2 * algebraMap ℚ K (U.coeff 1))
    (hj : (j:K) = (m:K)^2 * algebraMap ℚ K (U.coeff 0)) :
    (25*(m:K)^2+(50*(m:K)^2-5*i)*a^2+(25*(m:K)^2-5*i+j)*a^4)
      = ((m:K)*a^2)^2*aeval theta U := by
  have hp := eq_quadratic_of_degree_le_two
    (show U.degree ≤ 2 by rw [degree_eq_natDegree hu.ne_zero,hdeg]; norm_num)
  rw [show U.coeff 2=1 by rw [← hdeg,hu.coeff_natDegree], map_one, one_mul] at hp
  have h := congrArg (aeval theta) hp
  rw [map_add,map_add,map_pow,map_mul,aeval_X,aeval_C,aeval_C] at h
  rw [h,hi,hj,theta]
  field_simp [a_ne]
  ring

theorem clear_curve {U V : ℚ[X]} (hg : CD.Good U V) (he : U ∣ V^2+CD.A*V-X^5) :
    ∃ (y : 𝓞 K) (b : K) (p q r : ℤ), y ≠ 0 ∧ IsSquare (Algebra.norm ℤ y) ∧
      2 ∣ y-((p:𝓞 K)+q*A^2+r*A^4) ∧ p % 2 = 1 ∧ (y:K)=b^2*aeval theta U := by
  obtain ⟨hu,hdeg,hpd,_⟩ := hg
  obtain ⟨hn,hs⟩ := norm_square hu hdeg he
  have hpu : CD.PD 0 U := by simpa using hpd.integral.add (CD.PD.xp 2)
  obtain ⟨m,i,j,hm,hi,hj⟩ := clear_coeff (hpu 1) (hpu 0)
  let p := 25*m^2
  let q := 50*m^2-5*i
  let r := 25*m^2-5*i+j
  let y : 𝓞 K := (p:𝓞 K)+q*A^2+r*A^4
  let b : K := (m:K)*a^2
  have hy : (y:K) = b^2*aeval theta U := by
    change algebraMap (𝓞 K) K y = _
    unfold y p q r
    simp only [map_add,map_mul,map_pow,map_intCast]
    push_cast
    exact clear_eval hu hdeg hi hj
  refine ⟨y,b,p,q,r,?_,?_,by rw [sub_self]; exact dvd_zero _,?_,hy⟩
  · have hb : b ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) (pow_ne_zero 2 a_ne)
    intro hz
    rw [hz] at hy
    exact (mul_ne_zero (pow_ne_zero 2 hb) hn) hy.symm
  · rw [← Rat.isSquare_intCast_iff]
    change IsSquare (algebraMap ℤ ℚ (Algebra.norm ℤ y))
    rw [← Algebra.norm_localization (Rₘ:=ℚ) (Sₘ:=K) ℤ (nonZeroDivisors ℤ)]
    change IsSquare (Algebra.norm ℚ (y:K))
    rw [hy,map_mul,map_pow]
    exact (IsSquare.sq _).mul hs
  · unfold p
    rw [Int.mul_emod,sq,Int.mul_emod m,hm]
    decide

end FctCube15.Quintic
