import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part10Transfer
import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part7Kummer

open scoped Classical
open Filter Topology FiniteLevel SieveBalance SieveIndex Finset
noncomputable section
namespace Cutoff

variable {W : WeierstrassCurve ℤ} {r : ℕ} (P : Fin r → (Curve W).Point)

def truncated (m : ℕ) (X Z : ℝ) :=
  ∑ A ∈ limited m Z, (-1:ℝ)^A.card * mass P A ∅ ⌊X⌋₊

def mainCoeff (m : ℕ) (Z : ℝ) :=
  ∑ A ∈ limited m Z, (-1:ℝ)^A.card * dens P A ∅

lemma as_sum (T : ℕ → Prop) (X : ℝ) :
    count T X = ∑ p ∈ primesTo ⌊X⌋₊, if T p then (1:ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

-- Summing only the omitted divisors costs a subpower factor on the
-- exceptional set of primes where the reduction index exceeds Z.
lemma trunc_error (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z →
      |count (pass P m) X - truncated P m X Z| ≤ C * X^e * count (exceptional P Z) X := by
  obtain ⟨C,hc,h⟩ := point_trunc P e he
  refine ⟨C,hc,fun m X Z hx hz => ?_⟩
  have t : truncated P m X Z = ∑ p ∈ primesTo ⌊X⌋₊,
      ∑ A ∈ limited m Z, (-1:ℝ)^A.card * (if event P A ∅ p then 1 else 0) := by
    rw [sum_comm (s := primesTo ⌊X⌋₊)]
    apply sum_congr rfl
    intro A _
    rw [← mul_sum, ← as_sum]
    rfl
  rw [t, as_sum, ← sum_sub_distrib, as_sum, mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (h m X Z hx hz))

lemma sum_error (m : ℕ) {X Z C e : ℝ} (hx : 1 ≤ X) (hz : 1 ≤ Z) (hc : 0 < C)
    (h : ∀ A : F, primes A → (modN A:ℝ) ≤ Z →
        |mass P A ∅ ⌊X⌋₊ - dens P A ∅ * li X| ≤
          C * X^e * X^((1:ℝ)/2) * (modN A:ℝ)) :
    |truncated P m X Z - mainCoeff P m Z * li X| ≤ C*X^e*(X^((1:ℝ)/2)*Z^2) := by
  have hp : primes (primesTo m) := fun _ hi => (mem_filter.mp hi).2
  have hcard : ((limited m Z).card : ℝ) ≤ Z := card_bound hp hz
  have hx0 : 0 < X := zero_lt_one.trans_le hx
  have hz0 : 0 < Z := zero_lt_one.trans_le hz
  rw [truncated,mainCoeff,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _A ∈ limited m Z, C * X^e * X^((1:ℝ)/2) * Z := by
      apply sum_le_sum
      intro A ha
      obtain ⟨hs,hz'⟩ := mem_filter.mp ha
      have pa : primes A := fun l hl => hp l (mem_powerset.mp hs hl)
      rw [mul_assoc, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact (h A pa hz').trans (mul_le_mul_of_nonneg_left hz' (by positivity))
    _ ≤ Z * (C * X^e * X^((1:ℝ)/2) * Z) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

theorem approximate [(Artin.Rational W).IsElliptic] (hr : 7 ≤ r) (hi : Artin.Free P)
    (psi : IdealCount.DegreeInput) :
    ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ m : ℕ, ∀ Z : ℝ, X^alpha r ≤ Z → Z ≤ 2*X^alpha r →
        |count (pass P m) X - mainCoeff P m Z * li X| ≤ C*X^(1-saving r+e) := by
  intro e he
  obtain ⟨C,hc,hu⟩ := IdealCount.estimates P psi hr (Artin.field_estimates P) e he
  obtain ⟨B,hb,ht⟩ := trunc_error P e he
  obtain ⟨H,hh,hxq⟩ := Tail.tail P (by omega) hi
  refine ⟨B*H + 5*C,by positivity,?_⟩
  filter_upwards [hu,eventually_ge_atTop (1:ℝ)] with X h hx
  intro m Z hz hz'
  have hr' : (7:ℝ) ≤ r := by exact_mod_cast hr
  have hx0 : 0 < X := zero_lt_one.trans_le hx
  have hz1 := (Real.one_le_rpow hx (exponents hr').1.le).trans hz
  have hz0 : 0 < Z := zero_lt_one.trans_le hz1
  have hu' : X^alpha r ≤ X := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (exponents hr').2.1
  obtain ⟨hp,hq⟩ := powers hr' hx hz hz'
  have htail := (hxq X Z hz0 (by linarith)).trans (mul_le_mul_of_nonneg_left hq hh.le)
  have hsmall := (le_add_of_nonneg_left (div_nonneg hx0.le hz0.le)).trans hp
  refine (abs_sub_le _ (truncated P m X Z) _).trans ?_
  refine (add_le_add (ht m X Z hx hz1)
    (sum_error P m hx hz1 hc (e := e) (fun A pa ha => h A pa (ha.trans hz')))).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ B*X^e))
    (mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ C*X^e))).trans_eq ?_
  rw [Real.rpow_add hx0]
  ring

end Cutoff
end
