import Conjectures.Goldbach.Ogp14Artin.Part10Transfer
import Conjectures.Goldbach.Ogp14Artin.Part7Kummer

open scoped Classical
open Filter Topology FiniteLevel SieveBalance SieveIndex Finset
noncomputable section
namespace Cutoff

variable {W : WeierstrassCurve ℤ} {r : ℕ} (P : Fin r → (Curve W).Point)

def truncated (X Z : ℝ) :=
  ∑ A ∈ truncSet Z, (-1:ℝ)^A.card * mass P A ∅ ⌊X⌋₊

def mainCoeff (Z : ℝ) :=
  ∑ A ∈ truncSet Z, (-1:ℝ)^A.card * dens P A ∅

lemma as_sum (T : ℕ → Prop) (X : ℝ) :
    count T X = ∑ p ∈ primesTo ⌊X⌋₊, if T p then (1:ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

-- Summing only the omitted divisors costs a subpower factor on the
-- exceptional set of primes where the reduction index exceeds Z.
lemma trunc_error (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Z : ℝ, 1 ≤ X → 1 ≤ Z →
      |count (gen P) X - truncated P X Z| ≤ C * X^e * count (exceptional P Z) X := by
  obtain ⟨C,hc,h⟩ := point_trunc P e he
  refine ⟨C,hc,fun X Z hx hz => ?_⟩
  have t : truncated P X Z = ∑ p ∈ primesTo ⌊X⌋₊,
      ∑ A ∈ truncSet Z, (-1:ℝ)^A.card * (if event P A ∅ p then 1 else 0) := by
    rw [sum_comm (s := primesTo ⌊X⌋₊)]
    apply sum_congr rfl
    intro A _
    rw [← mul_sum, ← as_sum]
    rfl
  rw [t, as_sum, ← sum_sub_distrib, as_sum, mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (h X Z hx hz))

lemma sum_error {X Z C e : ℝ} (hx : 1 ≤ X) (hz : 1 ≤ Z) (hc : 0 < C)
    (h : ∀ A : F, primes A → (modN A:ℝ) ≤ Z →
        |mass P A ∅ ⌊X⌋₊ - dens P A ∅ * li X| ≤
          C * X^e * X^((1:ℝ)/2) * (modN A:ℝ)) :
    |truncated P X Z - mainCoeff P Z * li X| ≤ C*X^e*(X^((1:ℝ)/2)*Z^2) := by
  have hp : primes (primesTo ⌊Z⌋₊) := fun _ hi => (mem_filter.mp hi).2
  have hcard : ((truncSet Z).card : ℝ) ≤ Z := card_bound hp hz
  have hx0 : 0 < X := zero_lt_one.trans_le hx
  have hz0 : 0 < Z := zero_lt_one.trans_le hz
  rw [truncated,mainCoeff,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _A ∈ truncSet Z, C * X^e * X^((1:ℝ)/2) * Z := by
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
      ∀ Z : ℝ, X^alpha r ≤ Z → Z ≤ 2*X^alpha r →
        |count (gen P) X - mainCoeff P Z * li X| ≤ C*X^(1-saving r+e) := by
  intro e he
  obtain ⟨C,hc,hu⟩ := IdealCount.estimates P psi hr (Artin.field_estimates P) e he
  obtain ⟨B,hb,ht⟩ := trunc_error P e he
  obtain ⟨H,hh,hxq⟩ := Tail.tail P (by omega) hi
  refine ⟨B*H + 5*C,by positivity,?_⟩
  filter_upwards [hu,eventually_ge_atTop (1:ℝ)] with X h hx
  intro Z hz hz'
  have hr' : (7:ℝ) ≤ r := by exact_mod_cast hr
  have hx0 : 0 < X := zero_lt_one.trans_le hx
  have hz1 := (Real.one_le_rpow hx (exponents hr').1.le).trans hz
  have hz0 : 0 < Z := zero_lt_one.trans_le hz1
  have hu' : X^alpha r ≤ X := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (exponents hr').2.1
  obtain ⟨hp,hq⟩ := powers hr' hx hz hz'
  have htail := (hxq X Z hz0 (by linarith)).trans (mul_le_mul_of_nonneg_left hq hh.le)
  have hsmall := (le_add_of_nonneg_left (div_nonneg hx0.le hz0.le)).trans hp
  refine (abs_sub_le _ (truncated P X Z) _).trans ?_
  refine (add_le_add (ht X Z hx hz1)
    (sum_error P hx hz1 hc (e := e) (fun A pa ha => h A pa (ha.trans hz')))).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ B*X^e))
    (mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ C*X^e))).trans_eq ?_
  rw [Real.rpow_add hx0]
  ring

-- The empty event controls all primes counted by generation.
theorem density_bounds [(Artin.Rational W).IsElliptic] (hr : 7 ≤ r) (hi : Artin.Free P)
    (psi : IdealCount.DegreeInput) {D : ℝ}
    (hd : Tendsto (fun X => count (gen P) X / li X) atTop (𝓝 D)) :
    0 ≤ D ∧ D ≤ 1 := by
  have pa : primes ∅ := by simp [primes]
  have hlim := all_limits P (by omega) hi ∅ pa
  have hd1 : dens P ∅ ∅ ≤ 1 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    have hpos : 0 < ((primesTo n).card:ℝ) := by
      exact_mod_cast card_pos.mpr (show (primesTo n).Nonempty from
        ⟨2,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hn⟩,Nat.prime_two⟩⟩)
    unfold ratio
    exact (div_le_one hpos).mpr (Nat.cast_le.mpr (card_filter_le ..))
  obtain ⟨C,hc,hu⟩ := IdealCount.estimates P psi hr (Artin.field_estimates P)
    (1/8) (by norm_num)
  have hp (X : ℝ) (hx : 4 ≤ X) : 0 < li X := by
    have hlog := Real.log_pos (show 1 < X by linarith)
    exact lt_of_lt_of_le (by positivity) (li_bounds hx).1
  constructor
  · refine ge_of_tendsto hd ?_
    filter_upwards [eventually_ge_atTop (4:ℝ)] with X hx
    exact div_nonneg (by unfold count; positivity) (hp X hx).le
  have ht : Tendsto (fun X : ℝ => 1 + (2*C/(1/8))*X^(-(1/4:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).const_mul (2*C/(1/8)))
  apply le_of_tendsto_of_tendsto hd ht
  filter_upwards [hu,eventually_ge_atTop (4:ℝ)] with X h hx
  have hx0 : 0 < X := by linarith
  have h1 := Real.one_le_rpow (show 1 ≤ X by linarith)
    (exponents (r := r) (by exact_mod_cast hr)).1.le
  have hm := h ∅ pa (by simp only [modN,prod_empty,Nat.cast_one]; linarith)
  simp only [modN,prod_empty,Nat.cast_one,mul_one] at hm
  rw [mul_assoc,← Real.rpow_add hx0] at hm
  have hn := normalize (k := 1/2) hx (by norm_num : (0:ℝ) < 1/8) hc
    (show |mass P ∅ ∅ ⌊X⌋₊ - dens P ∅ ∅ * li X| ≤ C*X^(1-1/2+1/8) by
      convert hm using 2
      norm_num)
  rw [show -(1/2:ℝ)+2*(1/8) = -(1/4:ℝ) by norm_num] at hn
  have sub : count (gen P) X ≤ mass P ∅ ∅ ⌊X⌋₊ := by
    apply Nat.cast_le.mpr
    apply card_le_card
    apply monotone_filter_right
    intro p _ hg
    exact ⟨gen_pass P hg,by simp,by simp⟩
  exact (div_le_div_of_nonneg_right sub (hp X hx).le).trans (by linarith [(abs_le.mp hn).2])

end Cutoff
end
