import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series01
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series02
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted for this bundle from SuperPolyChar2.Part63WitnessVariance. See entry for licenses and changes.
section Part63WitnessVariance
namespace SuperPolyChar2.Part63

open Finset
open scoped BigOperators

variable {I X G U V : Type*}

set_option maxHeartbeats 4000000 in
noncomputable def axisWitness (A : Finset I) (p : ℝ) (Z : I → X → ℝ) (x : X) : ℝ :=
  (𝔼 i ∈ A, Z i x) / p

set_option maxHeartbeats 4000000 in
theorem axisWitness_sub_one (A : Finset I) (p : ℝ) (Z : I → X → ℝ)
    (hA : A.Nonempty) (hp : p ≠ 0) (x : X) :
    axisWitness A p Z x - 1 = (∑ i ∈ A, (Z i x - p)) / ((A.card : ℝ) * p) := by
  rw [axisWitness, ← div_self hp, ← sub_div]
  have h : (𝔼 i ∈ A, Z i x) - p = 𝔼 i ∈ A, (Z i x - p) := by
    rw [expect_sub_distrib, expect_const hA]
  rw [h, expect_eq_sum_div_card, div_mul_eq_div_div]

set_option maxHeartbeats 4000000 in
theorem axisWitness_variance [DecidableEq I]
    (A : Finset I) (S : Finset X) (p : ℝ) (Z : I → X → ℝ)
    (hA : A.Nonempty) (hp : p ≠ 0) :
    (𝔼 x ∈ S, (axisWitness A p Z x - 1)^2) =
      ((∑ i ∈ A, 𝔼 x ∈ S, (Z i x - p)^2) +
        ∑ i ∈ A, ∑ j ∈ A.erase i, 𝔼 x ∈ S, (Z i x - p) * (Z j x - p)) /
          ((A.card : ℝ) * p)^2 := by
  simp_rw [axisWitness_sub_one A p Z hA hp, div_pow]
  rw [← expect_div]
  congr 1
  simp_rw [sq, sum_mul_sum]
  rw [expect_sum_comm, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [expect_sum_comm]
  exact (add_sum_erase A (fun j => 𝔼 x ∈ S, (Z i x - p) * (Z j x - p)) hi).symm

set_option maxHeartbeats 4000000 in
theorem axisWitness_insert_sq_le (A : Finset I) (S : Finset X)
    (p : ℝ) (Z : I → X → ℝ) (f : X → ℝ) :
    ((𝔼 x ∈ S, f x * axisWitness A p Z x) - (𝔼 x ∈ S, f x))^2 ≤
      (𝔼 x ∈ S, f x ^ 2) * (𝔼 x ∈ S, (axisWitness A p Z x - 1)^2) := by
  rw [← expect_sub_distrib]
  simpa only [mul_sub, mul_one] using
    expect_mul_sq_le_sq_mul_sq S f (fun x => axisWitness A p Z x - 1)

set_option maxHeartbeats 4000000 in
theorem axis_covariance_of_product_fibers
    (S : Finset X) (labels : Finset G) (left : Finset U) (right : Finset V)
    (p : ℝ) (f g : X → ℝ) (a : G → U → ℝ) (b : G → V → ℝ)
    (φ : G × U × V → X)
    (hφ : Set.BijOn φ (↑(labels ×ˢ (left ×ˢ right))) ↑S)
    (h : ∀ l ∈ labels, ∀ u ∈ left, ∀ v ∈ right,
      f (φ (l,u,v)) = a l u ∧ g (φ (l,u,v)) = b l v) :
    (𝔼 x ∈ S, (f x - p) * (g x - p)) =
      𝔼 l ∈ labels, (𝔼 u ∈ left, (a l u - p)) * (𝔼 v ∈ right, (b l v - p)) := by
  symm
  calc
    _ = 𝔼 z ∈ labels ×ˢ (left ×ˢ right), (a z.1 z.2.1 - p) * (b z.1 z.2.2 - p) := by
      rw [expect_product]
      apply expect_congr rfl
      intro l _
      rw [expect_product, expect_mul_expect]
    _ = _ := by
      refine expect_nbij φ (fun _ hx => hφ.mapsTo hx) ?_ hφ.injOn hφ.surjOn
      rintro ⟨l,u,v⟩ hz
      obtain ⟨hl, huv⟩ := mem_product.mp hz
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      obtain ⟨hf,hg⟩ := h l hl u hu v hv
      rw [hf, hg]

set_option maxHeartbeats 4000000 in
theorem axis_offdiag_swap [DecidableEq I] (A : Finset I) (f : I → I → ℝ) :
    (∑ i ∈ A, ∑ j ∈ A.erase i, f i j) =
      ∑ i ∈ A, ∑ j ∈ A.erase i, f j i := by
  have he (g : I → I → ℝ) :
      (∑ i ∈ A, ∑ j ∈ A.erase i, g i j) =
        (∑ i ∈ A, ∑ j ∈ A, g i j) - ∑ i ∈ A, g i i := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    exact sum_erase_eq_sub hi
  rw [he f, he (fun i j => f j i), sum_comm]

set_option maxHeartbeats 4000000 in
theorem axisWitness_variance_le_fiber [DecidableEq I]
    (A : Finset I) (S : Finset X) (p : ℝ) (Z : I → X → ℝ)
    (hA : A.Nonempty) (hp : p ≠ 0)
    (labels : Finset G) (box : Finset U) (Y : I → I → G → U → ℝ)
    (hpair : ∀ i ∈ A, ∀ j ∈ A.erase i, ∃ φ : G × U × U → X,
      Set.BijOn φ (↑(labels ×ˢ (box ×ˢ box))) ↑S ∧
      ∀ l ∈ labels, ∀ u ∈ box, ∀ v ∈ box,
        Z i (φ (l,u,v)) = Y i j l u ∧ Z j (φ (l,u,v)) = Y j i l v) :
    (𝔼 x ∈ S, (axisWitness A p Z x - 1)^2) ≤
      ((∑ i ∈ A, 𝔼 x ∈ S, (Z i x - p)^2) +
        ∑ i ∈ A, ∑ j ∈ A.erase i, 𝔼 l ∈ labels, (𝔼 u ∈ box, (Y i j l u - p))^2) /
          ((A.card : ℝ) * p)^2 := by
  rw [axisWitness_variance A S p Z hA hp]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply add_le_add_right
  let E (i j : I) := 𝔼 l ∈ labels, (𝔼 u ∈ box, (Y i j l u - p))^2
  have h2 :
      2 * (∑ i ∈ A, ∑ j ∈ A.erase i, 𝔼 x ∈ S, (Z i x - p) * (Z j x - p)) ≤
        ∑ i ∈ A, ∑ j ∈ A.erase i, (E i j + E j i) := by
    simp only [mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    obtain ⟨φ,hφ,h⟩ := hpair i hi j hj
    rw [axis_covariance_of_product_fibers S labels box box p (Z i) (Z j)
      (Y i j) (Y j i) φ hφ h]
    unfold E
    rw [mul_expect, ← expect_add_distrib]
    refine expect_le_expect fun l _ => ?_
    rw [← mul_assoc]
    exact two_mul_le_add_sq _ _
  simp only [sum_add_distrib] at h2
  rw [← axis_offdiag_swap A E, ← two_mul] at h2
  exact le_of_mul_le_mul_left h2 zero_lt_two

set_option maxHeartbeats 4000000 in
theorem axis_covariance_zero_of_fiber_mean
    (S : Finset X) (labels : Finset G) (left : Finset U) (right : Finset V)
    (p : ℝ) (f g : X → ℝ) (a : G → U → ℝ) (b : G → V → ℝ)
    (φ : G × U × V → X)
    (hφ : Set.BijOn φ (↑(labels ×ˢ (left ×ˢ right))) ↑S)
    (h : ∀ l ∈ labels, ∀ u ∈ left, ∀ v ∈ right,
      f (φ (l,u,v)) = a l u ∧ g (φ (l,u,v)) = b l v)
    (hl : left.Nonempty) (ha : ∀ l ∈ labels, (𝔼 u ∈ left, a l u) = p) :
    (𝔼 x ∈ S, (f x - p) * (g x - p)) = 0 := by
  rw [axis_covariance_of_product_fibers S labels left right p f g a b φ hφ h]
  refine expect_eq_zero fun l hmem => ?_
  rw [expect_sub_distrib, expect_const hl, ha l hmem, sub_self, zero_mul]

end SuperPolyChar2.Part63

end Part63WitnessVariance

-- Adapted for this bundle from SuperPolyChar2.Part63RatioMultiplicity. See entry for licenses and changes.
section Part63RatioMultiplicity
namespace SuperPolyChar2.Part63
open Polynomial
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
theorem det_eq_pair_eq {p₀ m₀ p p' m m' : K[X]} {r : ℕ}
    (h0 : IsMonicOfDegree p₀ r) (hp : IsMonicOfDegree p r)
    (hp' : IsMonicOfDegree p' r) (hc : IsCoprime p₀ m₀)
    (h : p*m₀ - p₀*m = p'*m₀ - p₀*m') : p = p' ∧ m = m' := by
  have he : (p-p')*m₀ = p₀*(m-m') := by linear_combination h
  have hd : p₀ ∣ p-p' := hc.dvd_of_dvd_mul_right ⟨m-m', he⟩
  have hpp : p = p' := by
    by_cases hr : r = 0
    · subst r
      rw [isMonicOfDegree_zero_iff.mp hp, isMonicOfDegree_zero_iff.mp hp']
    · by_contra hne
      have hn : p-p' ≠ 0 := sub_ne_zero.mpr hne
      apply hn
      apply eq_zero_of_dvd_of_degree_lt hd
      rw [degree_eq_natDegree hn, degree_eq_natDegree h0.monic.ne_zero, h0.natDegree_eq]
      exact_mod_cast hp.natDegree_sub_lt hr hp'
  subst p'
  have hz : p₀*(m-m') = 0 := by simpa using he.symm
  exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h0.monic.ne_zero)⟩

set_option maxHeartbeats 4000000 in
theorem quotient_natDegree_lt {p₀ m₀ p m q B : K[X]} {r e : ℕ}
    (hp0 : IsMonicOfDegree p₀ r) (hm0 : IsMonicOfDegree m₀ e)
    (hp : IsMonicOfDegree p r) (hm : IsMonicOfDegree m e)
    (hq : q ≠ 0) (hB : B ≠ 0)
    (h : p*m₀ - p₀*m = q*B) : B.natDegree < r+e-q.natDegree := by
  have hleft : IsMonicOfDegree (p*m₀) (r+e) := hp.mul hm0
  have hright : IsMonicOfDegree (p₀*m) (r+e) := hp0.mul hm
  have hn : r+e ≠ 0 := by
    intro he
    have hx := isMonicOfDegree_zero_iff.mp (he ▸ hleft)
    have hy := isMonicOfDegree_zero_iff.mp (he ▸ hright)
    rw [hx,hy,sub_self] at h
    exact (mul_ne_zero hq hB) h.symm
  have hh := hleft.natDegree_sub_lt hn hright
  rw [h,natDegree_mul hq hB] at hh
  omega

set_option maxHeartbeats 4000000 in
def RatioWithQuotient (p₀ m₀ q : K[X]) (r e : ℕ) :=
  {t : K[X] × K[X] × K[X] // IsMonicOfDegree t.1 r ∧ IsMonicOfDegree t.2.1 e ∧
    t.1*m₀ - p₀*t.2.1 = q*t.2.2}

set_option maxHeartbeats 4000000 in
theorem ratio_multiplicity_le [Fintype K] {p₀ m₀ q : K[X]} {r e : ℕ}
    (hp0 : IsMonicOfDegree p₀ r) (hm0 : IsMonicOfDegree m₀ e)
    (hc : IsCoprime p₀ m₀) (hq : q ≠ 0) :
    Nat.card (RatioWithQuotient p₀ m₀ q r e) ≤
      Fintype.card K ^ (r+e-q.natDegree) := by
  classical
  let code : RatioWithQuotient p₀ m₀ q r e → (Fin (r+e-q.natDegree) → K) :=
    fun t i => t.val.2.2.coeff i
  have narrow (t : RatioWithQuotient p₀ m₀ q r e) (j : ℕ)
      (hj : r+e-q.natDegree ≤ j) : t.val.2.2.coeff j = 0 := by
    by_cases hz : t.val.2.2 = 0
    · simp [hz]
    · exact coeff_eq_zero_of_natDegree_lt
        ((quotient_natDegree_lt hp0 hm0 t.property.1 t.property.2.1 hq hz
          t.property.2.2).trans_le hj)
  have hinj : Function.Injective code := by
    intro x y hxy
    have hB : x.val.2.2 = y.val.2.2 := by
      ext j
      by_cases hj : j < r+e-q.natDegree
      · exact congrFun hxy ⟨j,hj⟩
      · rw [narrow x j (le_of_not_gt hj), narrow y j (le_of_not_gt hj)]
    have hdet : x.val.1*m₀ - p₀*x.val.2.1 = y.val.1*m₀ - p₀*y.val.2.1 := by
      rw [x.property.2.2, y.property.2.2, hB]
    obtain ⟨hp,hm⟩ := det_eq_pair_eq hp0 x.property.1 y.property.1 hc hdet
    exact Subtype.ext (Prod.ext hp (Prod.ext hm hB))
  simpa [Nat.card_eq_fintype_card,Fintype.card_fun] using Nat.card_le_card_of_injective code hinj

end SuperPolyChar2.Part63

end Part63RatioMultiplicity

-- Adapted for this bundle from SuperPolyChar2.Part63LongAxisBudget. See entry for licenses and changes.
section Part63LongAxisBudget
namespace SuperPolyChar2.Part63

set_option maxHeartbeats 4000000 in
theorem exists_axis_with_slack (n d e s : Int)
    (hs : 1 ≤ s) (hde : e ≤ d) (hroom : 4*s+4 ≤ n-2*d) :
    ∃ r m : Int, s ≤ r ∧ n-d-e-r+1 = 2*m ∧
      s ≤ m ∧ 3*d-e-n-r-1 ≤ -s ∧ r ≤ n-d-e-2*s := by
  let a := n-d-e
  let g := max 0 (3*d-e-n)
  let x := g+s
  let z := (a-x+1) % 2
  have hz0 : 0 ≤ z := Int.emod_nonneg _ (by decide)
  have hz2 : z < 2 := Int.emod_lt_of_pos _ (by decide)
  have hj : a - x + 1 = 2 * ((a-x+1) / 2) + z := by
    dsimp [z]
    omega
  have hg0 : 0 ≤ g := Int.le_max_left _ _
  have hg1 : 3*d-e-n ≤ g := Int.le_max_right _ _
  have hg2 : g ≤ a - (4*s+4) := by
    apply Int.max_le.mpr
    constructor
    · dsimp [a]
      omega
    · dsimp [a]
      omega
  refine ⟨x+z, (a-x+1)/2, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp [x,a] at *
  all_goals omega

set_option maxHeartbeats 4000000 in
theorem bessel_exponent_after_multiplicity (d e n r b m : Int)
    (hm : 2*m = n-d-e-r+1) :
    (3*d-e-n-r-1)-2*b + 2*(max 0 (r+e-(d-2*b))) =
      max ((3*d-e-n-r-1)-2*b) (-2*m+2*b) := by
  by_cases h : 0 ≤ r+e-(d-2*b)
  · rw [Int.max_eq_right h, Int.max_eq_right (by omega)]
    omega
  · rw [Int.max_eq_left (by omega), Int.max_eq_left (by omega)]
    omega

set_option maxHeartbeats 4000000 in
theorem bessel_exponent_negative (d e n r b m s : Int)
    (hb : 0 ≤ b) (hsmall : 2*b ≤ s) (hm : 2*m = n-d-e-r+1)
    (hmLower : s ≤ m) (hgap : 3*d-e-n-r-1 ≤ -s) :
    (3*d-e-n-r-1)-2*b + 2*(max 0 (r+e-(d-2*b))) ≤ -s := by
  rw [bessel_exponent_after_multiplicity d e n r b m hm]
  exact Int.max_le.mpr ⟨by omega, by omega⟩

end SuperPolyChar2.Part63

end Part63LongAxisBudget

-- Adapted for this bundle from SuperPolyChar2.Part63WitnessDegrees. See entry for licenses and changes.
section Part63WitnessDegrees
namespace SuperPolyChar2.Part63

open Finset

set_option maxHeartbeats 4000000 in
def witnessDegree (J t : ℕ) (i : Fin J) : ℕ :=
  let T := t - J * (J-1) / 2
  T / J + i.val + (if J - T % J ≤ i.val then 1 else 0)

set_option maxHeartbeats 4000000 in
theorem witnessDegree_strictMono (J t : ℕ) : StrictMono (witnessDegree J t) := by
  intro i j hij
  have hv : i.val < j.val := hij
  simp only [witnessDegree]
  split <;> split <;> omega

set_option maxHeartbeats 4000000 in
private theorem suffix_sum (J s : ℕ) (hs : s ≤ J) :
    (∑ i ∈ range J, if J-s ≤ i then 1 else 0) = s := by
  let f (i : ℕ) : ℕ := if J-s ≤ i then 1 else 0
  have he := sum_range_add f (J-s) s
  rw [Nat.sub_add_cancel hs] at he
  have hzero : ∑ i ∈ range (J-s), f i = 0 := by
    exact sum_eq_zero fun i hi => ite_eq_right (not_le_of_gt (mem_range.mp hi))
  have hone : ∑ i ∈ range s, f (J-s+i) = s := by
    have h (i : ℕ) : f (J-s+i) = 1 := ite_eq_left (by omega)
    simp only [h, sum_const, card_range, smul_eq_mul, Nat.mul_one]
  rw [hzero, hone, zero_add] at he
  exact he

set_option maxHeartbeats 4000000 in
theorem witnessDegree_sum {J t : ℕ} (hJ : 0 < J) (ht : J * (J-1) / 2 ≤ t) :
    (∑ i : Fin J, witnessDegree J t i) = t := by
  let T := t - J * (J-1) / 2
  change (∑ i : Fin J, (T/J + i.val + if J-T % J ≤ i.val then 1 else 0)) = t
  rw [Fin.sum_univ_eq_sum_range (fun i => T/J + i + if J-T % J ≤ i then 1 else 0) J,
    sum_add_distrib, sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_range_id,
    suffix_sum J (T % J) (Nat.mod_lt T hJ).le]
  rw [add_right_comm, Nat.div_add_mod]
  exact Nat.sub_add_cancel ht

set_option maxHeartbeats 4000000 in
private theorem staircase_double (J : ℕ) :
    J * (J-1) / 2 * 2 + J = J * J := by
  have h := sum_range_id_mul_two J
  rw [sum_range_id] at h
  rw [h, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hJ : J ≤ J * J := Nat.le_mul_self J
  omega

set_option maxHeartbeats 4000000 in
theorem witnessDegree_window {J t L U : ℕ} (hJ : 0 < J)
    (hlo : J * L + J * (J-1) / 2 ≤ t)
    (hhi : t + J * (J-1) / 2 ≤ J * U) (i : Fin J) :
    L ≤ witnessDegree J t i ∧ witnessDegree J t i ≤ U := by
  let T := t - J * (J-1) / 2
  have hT : T + J * (J-1) / 2 = t := Nat.sub_add_cancel (by omega)
  have hde := Nat.div_add_mod T J
  have hd := staircase_double J
  have hb : L ≤ T/J := by
    rw [Nat.le_div_iff_mul_le hJ, Nat.mul_comm L J]
    omega
  change L ≤ T/J + i.val + (if J - T % J ≤ i.val then 1 else 0) ∧
    T/J + i.val + (if J - T % J ≤ i.val then 1 else 0) ≤ U
  by_cases h : T % J = 0
  · have hu : T/J+J ≤ U+1 := by
      apply Nat.le_of_mul_le_mul_left _ hJ
      rw [Nat.mul_add, Nat.mul_add J U, Nat.mul_one]
      omega
    rw [ite_eq_right (by omega : ¬ J - T % J ≤ i.val)]
    omega
  · have hu : T/J+J ≤ U := by
      have hx : T/J+(J-1) < U := by
        apply Nat.lt_of_mul_lt_mul_left (a := J)
        rw [Nat.mul_add, Nat.mul_sub_left_distrib, Nat.mul_one]
        omega
      omega
    split <;> omega

set_option maxHeartbeats 4000000 in
theorem witnessDegree_centered {J t : ℕ} (hJ : 0 < J) (ht : J * (J-1) / 2 ≤ t)
    (i : Fin J) :
    t/J ≤ witnessDegree J t i + J ∧ witnessDegree J t i ≤ t/J + J := by
  have hd := staircase_double J
  have hp := Nat.div_add_mod t J
  have hr := Nat.mod_lt t hJ
  have h₁ : J * (t/J-J) + J * (J-1) / 2 ≤ t := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have h₂ : t + J * (J-1) / 2 ≤ J * (t/J+J) := by
    rw [Nat.mul_add]
    omega
  have hw := witnessDegree_window hJ h₁ h₂ i
  omega

set_option maxHeartbeats 4000000 in
theorem exists_longAxis_witnessDegrees {J t L U r m : ℕ} (hJ : 0 < J) (hL : 0 < L)
    (hlo : J * L + J * (J-1) / 2 ≤ t) (hhi : t + J * (J-1) / 2 ≤ J * U)
    (hm : 3*U < m) (hr : 2*U < r) :
    ∃ ρ : Fin J → ℕ, StrictMono ρ ∧ Function.Injective ρ ∧ (∑ i, ρ i) = t ∧
      ∀ i, L ≤ ρ i ∧ ρ i ≤ U ∧ 0 < ρ i ∧ 3*ρ i < m ∧ 2*ρ i < r ∧ ρ i ≠ r ∧
        t/J ≤ ρ i + J ∧ ρ i ≤ t/J + J := by
  have ht : J * (J-1) / 2 ≤ t := by omega
  refine ⟨witnessDegree J t, witnessDegree_strictMono J t,
    (witnessDegree_strictMono J t).injective, witnessDegree_sum hJ ht, ?_⟩
  intro i
  have h := witnessDegree_window hJ hlo hhi i
  have hc := witnessDegree_centered hJ ht i
  omega

set_option maxHeartbeats 4000000 in
theorem witnessDegree_scaled_deviation {J t : ℕ} (hJ : 0 < J)
    (ht : J * (J-1) / 2 ≤ t) (i : Fin J) :
    2*t+2 ≤ 2*(J*witnessDegree J t i) + J*J + J ∧
    2*(J*witnessDegree J t i)+2 ≤ 2*t + J*J + J := by
  let T := t - J * (J-1) / 2
  have hT : T + J * (J-1) / 2 = t := Nat.sub_add_cancel ht
  have hde := Nat.div_add_mod T J
  have hd := staircase_double J
  have hs := Nat.mod_lt T hJ
  have hb : T/J ≤ witnessDegree J t i := by
    change T/J ≤ T/J + i.val + (if J - T % J ≤ i.val then 1 else 0)
    omega
  have hl := Nat.mul_le_mul_left J hb
  by_cases h : T % J = 0
  · have hu : witnessDegree J t i < T/J + J := by
      change T/J + i.val + (if J - T % J ≤ i.val then 1 else 0) < T/J + J
      rw [ite_eq_right (by omega : ¬ J - T % J ≤ i.val)]
      omega
    have hh := Nat.mul_le_mul_left J (Nat.succ_le_of_lt hu)
    rw [Nat.mul_succ, Nat.mul_add] at hh
    omega
  · have hu : witnessDegree J t i ≤ T/J + J := by
      change T/J + i.val + (if J - T % J ≤ i.val then 1 else 0) ≤ T/J + J
      split <;> omega
    have hh := Nat.mul_le_mul_left J hu
    rw [Nat.mul_add] at hh
    omega

set_option maxHeartbeats 4000000 in
theorem longAxis_witnessDegrees_of_budget {J t r m : ℕ} (hJ : 0 < J)
    (ht : J*J + J ≤ t) (hm : 9*t ≤ 2*(J*m)) (hr : 3*t ≤ J*r) :
    StrictMono (witnessDegree J t) ∧ Function.Injective (witnessDegree J t) ∧
    (∑ i, witnessDegree J t i) = t ∧
    ∀ i, let d := witnessDegree J t i
         0 < d ∧ t < 2*(J*d) ∧ 2*(J*d) < 3*t ∧ 3*d < m ∧ 2*d < r ∧ d ≠ r := by
  have hd := staircase_double J
  have ht' : J * (J-1) / 2 ≤ t := by omega
  refine ⟨witnessDegree_strictMono J t, (witnessDegree_strictMono J t).injective,
    witnessDegree_sum hJ ht', ?_⟩
  intro i
  dsimp only
  have hc := witnessDegree_scaled_deviation hJ ht' i
  have h₁ : 0 < witnessDegree J t i := by
    apply Nat.lt_of_mul_lt_mul_left (a := J)
    rw [Nat.mul_zero]
    omega
  have h₂ : 3*witnessDegree J t i < m := by
    apply Nat.lt_of_mul_lt_mul_left (a := J)
    rw [Nat.mul_left_comm J 3]
    omega
  have h₃ : 2*witnessDegree J t i < r := by
    apply Nat.lt_of_mul_lt_mul_left (a := J)
    rw [Nat.mul_left_comm J 2]
    omega
  omega

end SuperPolyChar2.Part63

end Part63WitnessDegrees

-- Adapted for this bundle from SuperPolyChar2.Part63OneSidedMoments. See entry for licenses and changes.
section Part63OneSidedMoments
namespace SuperPolyChar2.Part63
open Finset Filter
open scoped Topology
noncomputable section

set_option maxHeartbeats 4000000 in
theorem fiber_weighted_upper {X : Type*} [Fintype X]
    (w B : X → ℝ) (b m N : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hB : ∀ x, B x ≤ b) (hb : 0 ≤ b)
    (hwSum : ∑ x, w x ≤ m) (hBsum : N ≤ ∑ x, B x) :
    (∑ x, w x * B x) - (∑ x, B x) ≤ m*b-N := by
  have hterm : ∑ x, w x * B x ≤ m*b := calc
    _ ≤ ∑ x, w x*b := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hB x) (hw x)
    _ = (∑ x,w x)*b := by rw [sum_mul]
    _ ≤ m*b := mul_le_mul_of_nonneg_right hwSum hb
  exact sub_le_sub hterm hBsum

set_option maxHeartbeats 4000000 in
def seqAvg (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ range n, g i

set_option maxHeartbeats 4000000 in
theorem seqAvg_mono {g h : ℕ → ℝ} (hle : ∀ i, g i ≤ h i) (n : ℕ) :
    seqAvg g n ≤ seqAvg h n := by
  unfold seqAvg
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hle i) (by positivity)

set_option maxHeartbeats 4000000 in
theorem seqAvg_mul (c : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    seqAvg (fun j => c*g j) n = c*seqAvg g n := by
  simp only [seqAvg, ← mul_sum]
  ring

set_option maxHeartbeats 4000000 in
theorem seqAvg_add (g h : ℕ → ℝ) (n : ℕ) :
    seqAvg (fun j => g j + h j) n = seqAvg g n + seqAvg h n := by
  simp only [seqAvg, sum_add_distrib, mul_add]

set_option maxHeartbeats 4000000 in
theorem seqAvg_sub (g h : ℕ → ℝ) (n : ℕ) :
    seqAvg (fun j => g j - h j) n = seqAvg g n - seqAvg h n := by
  simp only [seqAvg, sum_sub_distrib, mul_sub]

set_option maxHeartbeats 4000000 in
theorem no_positive_square_mean_of_one_sided {u v : ℕ → ℝ} {C a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b)
    (habs : ∀ j, |u j| ≤ C) (hv0 : ∀ j, 0 ≤ v j) (hle : ∀ j, u j ≤ v j)
    (hu : Tendsto (seqAvg u) atTop (𝓝 a))
    (hv : Tendsto (seqAvg v) atTop (𝓝 0))
    (hu2 : Tendsto (seqAvg (fun j => (u j)^2)) atTop (𝓝 b)) : False := by
  have ha0 : a = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' hu hv (seqAvg_mono hle)) ha
  rw [ha0] at hu
  have habs0 : Tendsto (seqAvg (fun j => |u j|)) atTop (𝓝 0) := by
    apply squeeze_zero
    · intro n
      unfold seqAvg
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
        (sum_nonneg fun i _ => abs_nonneg (u i))
    · intro n
      have hh : seqAvg (fun j => |u j|) n ≤ seqAvg (fun j => 2*v j-u j) n :=
        seqAvg_mono (fun j => by
          by_cases huj : 0 ≤ u j
          · rw [abs_of_nonneg huj]
            linarith only [hle j]
          · rw [abs_of_neg (lt_of_not_ge huj)]
            linarith only [hv0 j]) n
      simpa only [seqAvg_sub, seqAvg_mul] using hh
    · simpa using (hv.const_mul (2:ℝ)).sub hu
  have h2upper (n : ℕ) : seqAvg (fun j => (u j)^2) n ≤ C*seqAvg (fun j => |u j|) n := by
    rw [← seqAvg_mul]
    apply seqAvg_mono
    intro j
    rw [← sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_right (habs j) (abs_nonneg _)
  have hb0 : b ≤ 0 := le_of_tendsto_of_tendsto' hu2
    (by simpa using habs0.const_mul C) h2upper
  exact (not_lt_of_ge hb0) hb

end
end SuperPolyChar2.Part63

end Part63OneSidedMoments

-- Adapted for this bundle from SuperPolyChar2.Part63OneSidedRadius. See entry for licenses and changes.
section Part63OneSidedRadius
namespace SuperPolyChar2.Part63
open Finset Filter Complex
open scoped Topology ComplexConjugate
noncomputable section

set_option maxHeartbeats 4000000 in
private theorem seqAvg_mode (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Tendsto (seqAvg fun n => (z^(n+1)).re) atTop (𝓝 (if z=1 then 1 else 0)) := by
  classical
  by_cases hz1 : z = 1
  · subst z
    simp only [ite_true, one_pow, Complex.one_re]
    change Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∑ _i ∈ range n, (1 : ℝ)) atTop (𝓝 1)
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).cesaro
  rw [ite_eq_right hz1]
  have hnorm (n : ℕ) : ‖∑ j ∈ range n, z^(j+1)‖ ≤ 2 / ‖z-1‖ := by
    simp_rw [pow_succ]
    rw [← sum_mul,geom_sum_eq hz1,norm_mul,norm_div]
    have htop : ‖z^n-1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by
        rw [norm_pow,norm_one]
        linarith [pow_le_one₀ (n:=n) (norm_nonneg z) hz])
    exact (mul_le_of_le_one_right (by positivity) hz).trans
      (div_le_div_of_nonneg_right htop (norm_nonneg _))
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ => abs_nonneg _) _
    (tendsto_const_div_atTop_nhds_zero_nat (2/‖z-1‖))
  intro n
  dsimp [seqAvg]
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),← Complex.re_sum]
  calc _ ≤ (n:ℝ)⁻¹ * (2/‖z-1‖) :=
        mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hnorm n)) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
private theorem seqAvg_modes {ι : Type*} [Fintype ι] (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    Tendsto (seqAvg fun n => (∑ i,(z i)^(n+1)).re) atTop
      (𝓝 (∑ i, if z i=1 then (1:ℝ) else 0)) := by
  classical
  simp only [Complex.re_sum]
  have he : (seqAvg fun n => ∑ i, ((z i)^(n+1)).re) =
      fun N => ∑ i, seqAvg (fun n => ((z i)^(n+1)).re) N := by
    funext N
    unfold seqAvg
    rw [sum_comm, mul_sum]
  rw [he]
  exact tendsto_finsetSum _ fun i _ => seqAvg_mode _ (hz i)

set_option maxHeartbeats 4000000 in
theorem reciprocal_bound_of_real_moments {ι : Type*} [Fintype ι]
    {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (α : ι → ℂ)
    (bound : ∀ n : ℕ, 0 < n → (∑ i,(α i)^n).re ≤ C*R^n)
    (i : ι) : ‖α i‖ ≤ R := by
  classical
  by_contra! hi
  obtain ⟨j,_,hmax⟩ := univ.exists_max_image (fun i => ‖α i‖) ⟨i,mem_univ _⟩
  let ρ := ‖α j‖
  have hlarge : R < ρ := hi.trans_le (hmax i (mem_univ i))
  have hρ : 0 < ρ := hR.trans hlarge
  let z (i : ι) := α i / (ρ : ℂ)
  have small (i : ι) : ‖z i‖ ≤ 1 := by
    change ‖α i / (ρ : ℂ)‖ ≤ 1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ,div_le_one hρ]
    exact hmax i (mem_univ i)
  have unit : ‖z j‖ = 1 := by
    change ‖α j / (ρ : ℂ)‖ = 1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
    exact div_self hρ.ne'
  let u (n : ℕ) := (∑ i,(z i)^(n+1)).re
  let v (n : ℕ) := C*(R/ρ)^(n+1)
  have hv0 (n : ℕ) : 0 ≤ v n := by dsimp [v]; positivity
  have hu_le (n : ℕ) : u n ≤ v n := by
    dsimp only [u,v,z]
    simp only [div_pow, ← Complex.ofReal_pow]
    have hs : (∑ t, (α t)^(n+1) / ((ρ^(n+1) : ℝ) : ℂ)) =
        (∑ t, (α t)^(n+1)) / ((ρ^(n+1) : ℝ) : ℂ) := by
      simp only [div_eq_mul_inv, sum_mul]
    rw [hs, Complex.div_ofReal_re, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (bound (n+1) (by omega))
      (show 0 ≤ ρ^(n+1) by positivity)
  have hv_single : Tendsto v atTop (𝓝 0) := by
    have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ R/ρ)
      ((div_lt_one hρ).mpr hlarge)).comp (tendsto_add_atTop_nat 1)
    simpa [v] using hs.const_mul C
  have hv := hv_single.cesaro
  let z₁ (i : ι) := z i * z j
  let z₂ (i : ι) := z i * conj (z j)
  let u₁ (n : ℕ) := (∑ i,(z₁ i)^(n+1)).re
  let u₂ (n : ℕ) := (∑ i,(z₂ i)^(n+1)).re
  let w (n : ℕ) := u n * (1 + ((z j)^(n+1)).re)
  have hz₁ (i : ι) : ‖z₁ i‖ ≤ 1 := by
    dsimp [z₁]
    rw [norm_mul,unit,mul_one]
    exact small i
  have hz₂ (i : ι) : ‖z₂ i‖ ≤ 1 := by
    dsimp [z₂]
    rw [norm_mul, norm_conj,unit,mul_one]
    exact small i
  have eq1 : z₂ j = 1 := by
    change z j * conj (z j) = 1
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, unit]
    norm_num
  have leWeight (n : ℕ) : |((z j)^(n+1)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_pow,unit,one_pow])
  have hw_upper (n : ℕ) : w n ≤ 2*v n := by
    have hr := abs_le.mp (leWeight n)
    dsimp [w]
    calc
      _ ≤ v n * (1+((z j)^(n+1)).re) :=
        mul_le_mul_of_nonneg_right (hu_le n) (by linarith only [hr.1])
      _ ≤ v n * 2 := mul_le_mul_of_nonneg_left (by linarith only [hr.2]) (hv0 n)
      _ = _ := by ring
  have he (n : ℕ) : w n = u n + (1/2:ℝ)*(u₁ n + u₂ n) := by
    have polar (a b : ℂ) : (a*b).re + (a*conj b).re = 2*a.re*b.re := by
      simp only [mul_re, conj_re, conj_im]
      ring
    dsimp only [w,u₁,u₂,z₁,z₂,u]
    simp only [mul_pow,← sum_mul,← map_pow]
    rw [polar]
    ring
  have hmeanW : seqAvg w =
      fun n => seqAvg u n + (1/2:ℝ)*(seqAvg u₁ n+seqAvg u₂ n) := by
    funext n
    simp only [seqAvg,he,sum_add_distrib,← mul_sum]
    ring
  let c := ∑ i, if z i=1 then (1:ℝ) else 0
  let c₁ := ∑ i, if z₁ i=1 then (1:ℝ) else 0
  let c₂ := ∑ i, if z₂ i=1 then (1:ℝ) else 0
  have hpos : (1:ℝ) ≤ c₂ := by
    have H := single_le_sum (f:=fun i => if z₂ i = 1 then (1:ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) (mem_univ j)
    simpa only [eq1,ite_true] using H
  have hc : 0 ≤ c := sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hc₁ : 0 ≤ c₁ := sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hwlim : Tendsto (seqAvg w) atTop (𝓝 (c+(1/2:ℝ)*(c₁+c₂))) := by
    rw [hmeanW]
    exact (seqAvg_modes z small).add (((seqAvg_modes z₁ hz₁).add
      (seqAvg_modes z₂ hz₂)).const_mul (1/2:ℝ))
  have hvmean : Tendsto (fun n => 2*seqAvg v n) atTop (𝓝 0) := by
    simpa [seqAvg] using hv.const_mul (2:ℝ)
  have hb := le_of_tendsto_of_tendsto' hwlim hvmean (fun n => by
    rw [← seqAvg_mul]
    exact seqAvg_mono hw_upper n)
  linarith only [hb,hpos,hc,hc₁]

set_option maxHeartbeats 4000000 in
theorem reciprocal_bound_of_progression_moments {ι : Type*} [Fintype ι]
    {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (α : ι → ℂ)
    {s : ℕ} (hs : 0 < s)
    (bound : ∀ n : ℕ, 0 < n → (∑ i,(α i)^(s*n)).re ≤ C*R^(s*n))
    (i : ι) : ‖α i‖ ≤ R := by
  have hpow := reciprocal_bound_of_real_moments (pow_pos hR s) hC
    (fun i => (α i)^s) (fun n hn => by simpa only [pow_mul] using bound n hn) i
  rw [norm_pow] at hpow
  by_contra! hi
  exact (not_lt_of_ge hpow) (pow_lt_pow_left₀ hi hR.le hs.ne')

set_option maxHeartbeats 4000000 in
theorem reciprocal_bound_of_eventual_progression_moments {ι : Type*} [Fintype ι]
    {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (α : ι → ℂ)
    {s : ℕ} (hs : 0 < s) (N : ℕ)
    (bound : ∀ n : ℕ, N ≤ n → 0 < n → (∑ i,(α i)^(s*n)).re ≤ C*R^(s*n))
    (i : ι) : ‖α i‖ ≤ R := by
  let T : ℝ := ∑ n ∈ range N, ‖∑ j, (α j)^(s*n)‖ / R^(s*n)
  have hT : 0 ≤ T := by
    unfold T
    exact sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (by positivity)
  apply reciprocal_bound_of_progression_moments hR (add_nonneg hC hT) α hs
  intro n hn
  by_cases hnN : N ≤ n
  · exact (bound n hnN hn).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hT) (by positivity))
  · have hd : 0 < R^(s*n) := by positivity
    have hsingle : ‖∑ j, (α j)^(s*n)‖ / R^(s*n) ≤ T :=
      single_le_sum (f:=fun n => ‖∑ j,(α j)^(s*n)‖ / R^(s*n))
        (fun _ _ => by positivity) (mem_range.mpr (lt_of_not_ge hnN))
    exact (Complex.re_le_norm _).trans (((div_le_iff₀ hd).mp hsingle).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hd.le))

end
end SuperPolyChar2.Part63

end Part63OneSidedRadius

-- Adapted for this bundle from SuperPolyChar2.Part63S85EulerCut. See entry for licenses and changes.
section Part63S85EulerCut
namespace SuperPolyChar2.Part63

set_option maxHeartbeats 4000000 in
theorem moving_euler_log_cut_bounds {q n : ℕ} (hq : 1 < q) (hn : n ≠ 0) :
    q ^ Nat.log q n ≤ n ∧ n < q * q ^ Nat.log q n := by
  exact ⟨Nat.pow_log_le_self q hn, by
    simpa only [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self hq n⟩

set_option maxHeartbeats 4000000 in
theorem moving_euler_log_cut_budget {q n : ℕ} (hq : 1 < q) (hn : n ≠ 0) :
    let D := Nat.log q n
    let R := (q:ℝ) ^ ((1:ℝ)/4)
    R^D + (n:ℝ)*(R/(q:ℝ))^D ≤ ((q:ℝ)+1) * (n:ℝ)^((1:ℝ)/4) := by
  dsimp only
  let D := Nat.log q n
  let R := (q:ℝ) ^ ((1:ℝ)/4)
  change R^D + (n:ℝ)*(R/(q:ℝ))^D ≤ ((q:ℝ)+1) * (n:ℝ)^((1:ℝ)/4)
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hq)
  have hqD : 0 < (q:ℝ)^D := pow_pos hq0 _
  obtain ⟨hsmall,hlarge⟩ := moving_euler_log_cut_bounds hq hn
  have hsmall' : (q:ℝ)^D ≤ n := by exact_mod_cast hsmall
  have hlarge' : (n:ℝ) < (q:ℝ)*(q:ℝ)^D := by exact_mod_cast hlarge
  have hmax : R^D ≤ (n:ℝ)^((1:ℝ)/4) := by
    calc
      R^D = ((q:ℝ)^D)^((1:ℝ)/4) := by
        dsimp [R]
        rw [← Real.rpow_mul_natCast hq0.le, mul_comm, Real.rpow_natCast_mul hq0.le]
      _ ≤ _ := Real.rpow_le_rpow hqD.le hsmall' (by norm_num)
  have hratio : (n:ℝ)/(q:ℝ)^D ≤ q := (div_le_iff₀ hqD).mpr hlarge'.le
  calc
    R^D + (n:ℝ)*(R/(q:ℝ))^D = R^D + R^D*((n:ℝ)/(q:ℝ)^D) := by
      rw [div_pow]
      ring
    _ ≤ (n:ℝ)^((1:ℝ)/4) + (n:ℝ)^((1:ℝ)/4)*(q:ℝ) := by
      exact add_le_add hmax (mul_le_mul hmax hratio (by positivity) (by positivity))
    _ = _ := by ring

end SuperPolyChar2.Part63

end Part63S85EulerCut

-- Adapted for this bundle from SuperPolyChar2.Part63LowDiagonalEndpoints. See entry for licenses and changes.
section Part63LowDiagonalEndpoints
namespace SuperPolyChar2.Part63

open Polynomial

variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
theorem lowDiagonal_residue_at_one (h : K[X]) : h %ₘ (1 : K[X]) = 0 := by
  simp

set_option maxHeartbeats 4000000 in
theorem lowDiagonal_left_one_exact {M h : K[X]} (hm : M.Monic)
    (hd : h.degree < M.degree) :
    h %ₘ M = h ∧ (h - (h %ₘ M)) /ₘ M = 0 := by
  rw [(modByMonic_eq_self_iff hm).mpr hd]
  simp

set_option maxHeartbeats 4000000 in
theorem lowDiagonal_left_one_exact_charTwo [CharP K 2] {M h : K[X]} (hm : M.Monic)
    (hd : h.degree < M.degree) :
    (1 : K[X]) * (h %ₘ M) + h = 0 ∧
      (((1 : K[X]) * (h %ₘ M) + h) /ₘ M) = 0 := by
  rw [(modByMonic_eq_self_iff hm).mpr hd, one_mul]
  have hh : h + h = 0 := CharTwo.add_self_eq_zero _
  simp [hh]

end SuperPolyChar2.Part63

end Part63LowDiagonalEndpoints

-- Adapted for this bundle from SuperPolyChar2.Part50. See entry for licenses and changes.
section Part50
namespace SuperPolyChar2.Part50

variable {V R S : Type*}

set_option maxHeartbeats 4000000 in
def shiftDiff [Add V] [Sub R] (h : V) (f : V → R) (x : V) : R :=
  f (x + h) - f x

set_option maxHeartbeats 4000000 in
def DiffDegree [Add V] [Sub R] (f : V → R) : ℕ → Prop
  | 0 => ∀ x y, f x = f y
  | n + 1 => ∀ h, DiffDegree (shiftDiff h f) n

section Degree
variable [AddCommGroup V] [CommRing R]

set_option maxHeartbeats 4000000 in
theorem DiffDegree.const (c : R) (n : ℕ) : DiffDegree (fun _ : V => c) n := by
  induction n generalizing c with
  | zero => intro x y; rfl
  | succ n ih =>
    intro h
    have heq : shiftDiff h (fun _ : V => c) = (fun _ : V => (0:R)) := by
      funext x
      exact sub_self c
    rw [heq]
    exact ih 0

set_option maxHeartbeats 4000000 in
theorem DiffDegree.succ {f : V → R} {n : ℕ} (hf : DiffDegree f n) :
    DiffDegree f (n + 1) := by
  induction n generalizing f with
  | zero =>
    intro h x y
    simp [shiftDiff, hf (x+h) x, hf (y+h) y]
  | succ n ih =>
    intro h
    exact ih (hf h)

set_option maxHeartbeats 4000000 in
theorem DiffDegree.mono {f : V → R} {m n : ℕ} (hf : DiffDegree f m) (h : m ≤ n) :
    DiffDegree f n := by
  induction h with
  | refl => exact hf
  | step h ih => exact ih.succ

set_option maxHeartbeats 4000000 in
theorem DiffDegree.add {f g : V → R} {n : ℕ}
    (hf : DiffDegree f n) (hg : DiffDegree g n) :
    DiffDegree (fun x => f x + g x) n := by
  induction n generalizing f g with
  | zero =>
    intro x y
    change f x + g x = f y + g y
    rw [hf x y, hg x y]
  | succ n ih =>
    intro h
    simpa [show shiftDiff h (fun x => f x + g x) =
      (fun x => shiftDiff h f x + shiftDiff h g x) by
      funext x; simp [shiftDiff]; ring] using ih (hf h) (hg h)

set_option maxHeartbeats 4000000 in
theorem DiffDegree.translate {f : V → R} {n : ℕ} (hf : DiffDegree f n) (a : V) :
    DiffDegree (fun x => f (x + a)) n := by
  induction n generalizing f with
  | zero => intro x y; exact hf (x+a) (y+a)
  | succ n ih =>
    intro h
    simpa [show shiftDiff h (fun x => f (x+a)) =
      (fun x => shiftDiff h f (x+a)) by
      funext x; simp only [shiftDiff]; rw [add_right_comm x h a]]
      using ih (hf h)

set_option maxHeartbeats 4000000 in
theorem DiffDegree.mul {f g : V → R} {m n : ℕ}
    (hf : DiffDegree f m) (hg : DiffDegree g n) :
    DiffDegree (fun x => f x * g x) (m + n) := by
  induction m generalizing f g n with
  | zero =>
    simp only [zero_add]
    induction n generalizing g with
    | zero =>
      intro x y
      change f x * g x = f y * g y
      rw [hf x y, hg x y]
    | succ n ih =>
      intro h
      have heq : shiftDiff h (fun x => f x * g x) =
          (fun x => f x * shiftDiff h g x) := by
        funext x
        simp only [shiftDiff]
        rw [hf (x + h) x]
        ring
      rw [heq]
      exact ih (hg h)
  | succ m ihm =>
    induction n generalizing g with
    | zero =>
      intro h
      have heq : shiftDiff h (fun x => f x * g x) =
          (fun x => shiftDiff h f x * g x) := by
        funext x
        simp only [shiftDiff]
        rw [hg (x + h) x]
        ring
      rw [heq]
      exact ihm (hf h) hg
    | succ n ihn =>
      intro h
      have heq : shiftDiff h (fun x => f x * g x) =
          (fun x => shiftDiff h f x * g (x + h) + f x * shiftDiff h g x) := by
        funext x
        simp only [shiftDiff]
        ring
      rw [heq]
      have h1 := ihm (hf h) ((hg).translate h)
      have h2 := ihn (hg h)
      change DiffDegree _ ((m+1)+n)
      rw [show (m+1)+n = m+(n+1) by omega]
      exact h1.add (by rwa [show m+(n+1) = (m+1)+n by omega])

set_option maxHeartbeats 4000000 in
theorem DiffDegree.sum {ι : Type*} (s : Finset ι) (f : ι → V → R) (n : ℕ)
    (hf : ∀ j ∈ s, DiffDegree (f j) n) :
    DiffDegree (fun x => ∑ j ∈ s, f j x) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DiffDegree.const (V := V) (0 : R) n
  | insert j s hjs ih =>
    simpa only [Finset.sum_insert hjs] using
      (hf j (Finset.mem_insert_self j s)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

set_option maxHeartbeats 4000000 in
theorem DiffDegree.addHom (f : V →+ R) : DiffDegree f 1 := by
  intro h x y
  simp [shiftDiff, map_add]

set_option maxHeartbeats 4000000 in
theorem DiffDegree.affine (c : R) (f : V →+ R) :
    DiffDegree (fun x => c + f x) 1 :=
  (DiffDegree.const c 1).add (DiffDegree.addHom f)

set_option maxHeartbeats 4000000 in
theorem DiffDegree.scale {f : V → R} {n : ℕ} (hf : DiffDegree f n) (a : R) :
    DiffDegree (fun x => a * f x) n := by
  simpa only [zero_add] using (DiffDegree.const (V := V) a 0).mul hf

set_option maxHeartbeats 4000000 in
theorem DiffDegree.postcompose [CommRing S] {f : V → R} {n : ℕ}
    (hf : DiffDegree f n) (a : R →+ S) : DiffDegree (fun x => a (f x)) n := by
  induction n generalizing f with
  | zero =>
    intro x y
    change a (f x) = a (f y)
    rw [hf x y]
  | succ n ih =>
    intro h
    have heq : shiftDiff h (fun x => a (f x)) =
        (fun x => a (shiftDiff h f x)) := by
      funext x
      simp [shiftDiff]
    rw [heq]
    exact ih (hf h)

end Degree

section CharacteristicTwo
variable [AddCommGroup V] [CommRing R] [CharP R 2]

set_option maxHeartbeats 4000000 in
private theorem add_self_eq_zero (a : R) : a + a = 0 := by
  have ht : (2:R) = 0 := CharP.cast_eq_zero R 2
  rw [← two_mul, ht, zero_mul]

set_option maxHeartbeats 4000000 in
private def squareAddHom : R →+ R where
  toFun x := x ^ 2
  map_zero' := by simp
  map_add' a b := by
    rw [add_sq, show (2 : R) = 0 from CharP.cast_eq_zero R 2]
    simp

set_option maxHeartbeats 4000000 in
theorem DiffDegree.square {f : V → R} {n : ℕ} (hf : DiffDegree f n) :
    DiffDegree (fun x => (f x)^2) n :=
  hf.postcompose squareAddHom

set_option maxHeartbeats 4000000 in
theorem DiffDegree.pow_of_lt_two_pow {f : V → R} (hf : DiffDegree f 1)
    {k j : ℕ} (hj : j < 2^k) :
    DiffDegree (fun x => (f x)^j) k := by
  induction k generalizing j with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst j
    simp only [pow_zero]
    exact DiffDegree.const 1 0
  | succ k ih =>
    have hj' : j / 2 < 2^k := by
      rw [pow_succ] at hj
      omega
    have hs := (ih hj').square
    by_cases he : j % 2 = 0
    · have hexp : j = j / 2 * 2 := by omega
      have heq : (fun x => (f x)^j) = (fun x => ((f x)^(j/2))^2) := by
        funext x
        rw [← pow_mul, ← hexp]
      rw [heq]
      exact hs.succ
    · have hexp : j = j / 2 * 2 + 1 := by omega
      have heq : (fun x => (f x)^j) =
          (fun x => ((f x)^(j/2))^2 * f x) := by
        funext x
        rw [← pow_mul, ← pow_succ, ← hexp]
      rw [heq]
      exact hs.mul hf

set_option maxHeartbeats 4000000 in
private theorem lt_two_pow_log2_succ (a : ℕ) : a < 2^(a.log2+1) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    rw [Nat.log2_def]
    split
    · rename_i h
      have hb := ih (a/2) (by omega)
      rw [pow_succ, pow_succ]
      omega
    · norm_num
      omega

set_option maxHeartbeats 4000000 in
private theorem one_add_mul_geom (a : R) (n : ℕ) :
    (1 + a) * (∑ i ∈ Finset.range n, a^i) = 1 + a^n := by
  induction n with
  | zero => simpa using (add_self_eq_zero (1 : R)).symm
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    have h : a^n + a^n = 0 := add_self_eq_zero _
    linear_combination h

set_option maxHeartbeats 4000000 in
def geometricInverse (b : R) (u : V → R) (J : ℕ) (x : V) : R :=
  b * (∑ j ∈ Finset.range (J+1), (b * u x)^j)

omit [AddCommGroup V] in
set_option maxHeartbeats 4000000 in
theorem geometricInverse_mul (a b : R) (u : V → R) (J : ℕ) (x : V)
    (hab : a*b = 1) (hnil : (b * u x)^(J+1) = 0) :
    (a + u x) * geometricInverse b u J x = 1 := by
  unfold geometricInverse
  rw [← mul_assoc, add_mul, hab, mul_comm (u x) b, one_add_mul_geom, hnil, add_zero]

set_option maxHeartbeats 4000000 in
theorem DiffDegree.geometricInverse (b : R) (u : V →+ R) (J : ℕ) :
    DiffDegree (geometricInverse b u J) (J.log2+1) := by
  apply DiffDegree.scale
  apply DiffDegree.sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact ((DiffDegree.addHom u).scale b).pow_of_lt_two_pow
    (lt_of_le_of_lt (by omega : j ≤ J) (lt_two_pow_log2_succ J))

set_option maxHeartbeats 4000000 in
def zeroCarryBit [CommRing S] (residue : R →+ S) (T c qinv u₀ : R)
    (dE invE : V → R) (x : V) : S :=
  let y := T * (dE x * invE x) + c * (invE x)^2
  let u := u₀ + qinv * (dE x)^2
  residue ((y+y^2)*u)

set_option maxHeartbeats 4000000 in
theorem DiffDegree.zeroCarryBit [CommRing S] (residue : R →+ S) (T c qinv u₀ : R)
    {dE invE : V → R} {k : ℕ}
    (hd : DiffDegree dE 1) (hi : DiffDegree invE k) :
    DiffDegree (zeroCarryBit residue T c qinv u₀ dE invE) (k+2) := by
  let y : V → R := fun x => T * (dE x * invE x) + c * (invE x)^2
  let u : V → R := fun x => u₀ + qinv * (dE x)^2
  have hy : DiffDegree y (1+k) :=
    ((hd.mul hi).scale T).add ((hi.square.scale c).mono (by omega))
  have hu : DiffDegree u 1 :=
    (DiffDegree.const u₀ 1).add ((hd.square).scale qinv)
  have hprod := (hy.add hy.square).mul hu
  have hfinal := hprod.postcompose residue
  rw [show 1+k+1 = k+2 by omega] at hfinal
  exact hfinal

set_option maxHeartbeats 4000000 in
private theorem square_add (a b : R) : (a+b)^2 = a^2+b^2 :=
  (squareAddHom : R →+ R).map_add a b

set_option maxHeartbeats 4000000 in
theorem zeroCarryBit_quadratic_of_cross [CommRing S] (residue : R →+ S)
    (T c qinv u₀ d₀ b : R) (u δ : V →+ R) (hU : ∀ W, (u W)^2 = 0)
    (hcross : DiffDegree (fun W => T*b^2*qinv*u W*(δ W)^3) 2) :
    DiffDegree (zeroCarryBit residue T c qinv u₀
      (fun W => d₀+δ W) (fun W => b+b^2*u W)) 2 := by
  let j : V → R := fun W => b^2*u W
  let y₀ := T*d₀*b+c*b^2
  let y₁ : V → R := fun W => T*(d₀*j W+b*δ W)
  let y₂ : V → R := fun W => T*(δ W*j W)
  let U₀ := u₀+qinv*d₀^2
  let U₁ : V → R := fun W => qinv*(δ W)^2
  let Z : V → R := fun W => (y₀+y₀^2)+(y₁ W+(y₁ W)^2)
  have hj := (DiffDegree.addHom u).scale (b^2)
  have hδ := DiffDegree.addHom δ
  have hy₁ : DiffDegree y₁ 1 := ((hj.scale d₀).add (hδ.scale b)).scale T
  have hy₂ : DiffDegree y₂ 2 := (hδ.mul hj).scale T
  have hU₁ : DiffDegree U₁ 1 := hδ.square.scale qinv
  have hZ : DiffDegree Z 1 := (DiffDegree.const (y₀+y₀^2) 1).add (hy₁.add hy₁.square)
  have h1 := hZ.mul ((DiffDegree.const U₀ 1).add hU₁)
  have h2 : DiffDegree (fun W => y₂ W*U₀) 2 := by
    simpa only [Nat.add_zero] using hy₂.mul (DiffDegree.const U₀ 0)
  have h3 := h1.add h2 |>.add hcross
  have heq : zeroCarryBit residue T c qinv u₀ (fun W => d₀+δ W) (fun W => b+b^2*u W)
      = fun W => residue (Z W*(U₀+U₁ W) + y₂ W*U₀ + T*b^2*qinv*u W*(δ W)^3) := by
    funext W
    unfold zeroCarryBit
    dsimp only
    congr 1
    have hj0 : (j W)^2 = 0 := by simp [j, mul_pow, hU W]
    have hy₂0 : (y₂ W)^2 = 0 := by simp [y₂, mul_pow, hj0]
    have hY : T*((d₀+δ W)*(b+b^2*u W))+ c*(b+b^2*u W)^2 = y₀+y₁ W+y₂ W := by
      change T*((d₀+δ W)*(b+j W))+ c*(b+j W)^2 = y₀+y₁ W+y₂ W
      rw [square_add, hj0, add_zero]
      dsimp [y₀,y₁,y₂]
      ring
    rw [hY, square_add, square_add, hy₂0, add_zero, square_add d₀ (δ W)]
    dsimp [Z,U₀,U₁,y₂,j]
    ring
  rw [heq]
  exact h3.postcompose residue

end CharacteristicTwo

section PolynomialCarry

open Polynomial
variable {K : Type*} [Field K] [CharP K 2]

set_option maxHeartbeats 4000000 in
noncomputable def oddInfinityCarry (e : ℕ) (B E : K[X]) : K :=
  (B^2 * E * derivative E).coeff (2*e)

set_option maxHeartbeats 4000000 in
private noncomputable def polynomialAffineShift (M : K[X]) : K[X] →+ K[X] where
  toFun W := M * W
  map_zero' := by simp
  map_add' W W' := by simp [mul_add]

set_option maxHeartbeats 4000000 in
private noncomputable def polynomialDerivativeShift (M : K[X]) : K[X] →+ K[X] where
  toFun W := derivative (M * W)
  map_zero' := by simp
  map_add' W W' := by simp [mul_add]

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem oddInfinityCarry_ddegree (e : ℕ) (B E₀ M : K[X]) :
    DiffDegree (fun W : K[X] => oddInfinityCarry e B (E₀+M*W)) 2 := by
  have hE : DiffDegree (fun W : K[X] => E₀+M*W) 1 :=
    DiffDegree.affine E₀ (polynomialAffineShift M)
  have hD : DiffDegree (fun W : K[X] => derivative (E₀+M*W)) 1 := by
    have hh := DiffDegree.affine (derivative E₀) (polynomialDerivativeShift M)
    change DiffDegree (fun W : K[X] => derivative E₀ + derivative (M*W)) 1 at hh
    simpa only [derivative_add] using hh
  have h := (hE.mul hD).scale (B^2)
  have hh := h.postcompose (lcoeff K (2*e)).toAddMonoidHom
  change DiffDegree (fun W : K[X] => (B^2*((E₀+M*W)*derivative (E₀+M*W))).coeff (2*e)) 2 at hh
  simpa only [oddInfinityCarry, mul_assoc] using hh

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem oddInfinityCarry_congr (e : ℕ) (B E W : K[X]) :
    oddInfinityCarry e B (E + X^(2*e+2)*W) = oddInfinityCarry e B E := by
  let a : K[X] := X^(2*e+1)
  let b : K[X] := C ((2*e+2 : ℕ) : K)*W + X*derivative W
  have hshift : X^(2*e+2)*W = a*(X*W) := by
    simp only [a, ← mul_assoc, ← pow_succ]
  have hd : derivative (X^(2*e+2)*W) = a*b := by
    rw [derivative_mul, derivative_X_pow]
    simp only [a, b, show 2*e+2-1 = 2*e+1 by omega, mul_add, pow_succ]
    ring
  unfold oddInfinityCarry
  rw [derivative_add, hd, hshift]
  have heq : B^2 * (E+a*(X*W)) * (derivative E+a*b) =
      B^2 * E * derivative E +
        a * (B^2*(E*b+(X*W)*derivative E+a*(X*W)*b)) := by ring
  rw [heq, coeff_add]
  have hz : (a * (B^2*(E*b+(X*W)*derivative E+a*(X*W)*b))).coeff (2*e) = 0 := by
    rw [show a = X^(2*e+1) from rfl, coeff_X_pow_mul']
    simp [show ¬ 2*e+1 ≤ 2*e by omega]
  rw [hz, add_zero]

set_option maxHeartbeats 4000000 in
theorem reciprocalDerivative_identity {A : Type*} [CommRing A] (m l : ℕ)
    (E Q : A[X]) :
    let H := E^2 + X^l * Q^2
    C (2*(m:A))*H-X*derivative H =
      C (2*(m:A))*E^2-X*(C 2*E*derivative E)
       + (C (2*(m:A)) * (X^l*Q^2) - X*derivative (X^l*Q^2)) := by
  dsimp
  rw [derivative_add, derivative_pow]
  simp only [pow_one, Nat.reduceSubDiff, Nat.cast_ofNat]
  ring

end PolynomialCarry

section PrimePower

open Polynomial
variable {K : Type*} [Field K] [CharP K 2]
variable [CommRing R] [CharP R 2] [CommRing S]

set_option maxHeartbeats 4000000 in
noncomputable def primePowerBit (π : K[X] →+* R) (readResidue : R →+ S)
    (P Q E₀ : K[X]) (e v : ℕ) (E₀inv QinvSq : R) (W : K[X]) : S :=
  let D := P^e * Q
  let c := π (X^2 * D * derivative D)
  let u₀ := π ((e : K[X]) * P^(2*e-1) * derivative P)
    + QinvSq * π (D * derivative D + X * (derivative D)^2)
  let vary := fun W : K[X] => π (P^v * W)
  let dE := fun W : K[X] => π (derivative (E₀ + P^v*W))
  zeroCarryBit readResidue (π X) c QinvSq u₀ dE
    (geometricInverse E₀inv vary ((2*e-1)/v)) W

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem primePower_geometricInverse (π : K[X] →+* R)
    (P E₀ : K[X]) (e v : ℕ) (W : K[X]) (b : R)
    (he : 0 < e) (hv : 0 < v) (hmod : π (P^(2*e)) = 0)
    (hinv : π E₀ * b = 1) :
    π (E₀+P^v*W) * geometricInverse b (fun W : K[X] => π (P^v*W))
      ((2*e-1)/v) W = 1 := by
  rw [map_add]
  apply geometricInverse_mul _ b _ _ _ hinv
  have hle : 2*e ≤ ((2*e-1)/v+1)*v := by
    have hh := (Nat.div_lt_iff_lt_mul hv).mp
      (Nat.lt_succ_self ((2*e-1)/v))
    have hh' : 2*e-1 < ((2*e-1)/v+1)*v := hh
    omega
  have hz : (π P)^(((2*e-1)/v+1)*v) = 0 := by
    rw [show ((2*e-1)/v+1)*v = 2*e + (((2*e-1)/v+1)*v - 2*e) by omega, pow_add]
    rw [show (π P)^(2*e) = 0 by simpa only [map_pow] using hmod, zero_mul]
  rw [map_mul, map_pow, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm v, hz]
  ring

omit [CharP K 2] in

set_option maxHeartbeats 4000000 in
theorem primePowerBit_log_degree (π : K[X] →+* R) (readResidue : R →+ S)
    (P Q E₀ : K[X]) (e v : ℕ) (E₀inv QinvSq : R) :
    DiffDegree (primePowerBit π readResidue P Q E₀ e v E₀inv QinvSq)
      (Nat.log2 ((2*e-1)/v)+3) := by
  let u := π.toAddMonoidHom.comp (polynomialAffineShift (P^v))
  have hI := DiffDegree.geometricInverse E₀inv u ((2*e-1)/v)
  have hD : DiffDegree (fun W : K[X] => π (derivative (E₀+P^v*W))) 1 := by
    have hh := (DiffDegree.affine (derivative E₀) (polynomialDerivativeShift (P^v))).postcompose
        π.toAddMonoidHom
    change DiffDegree (fun W : K[X] => π (derivative E₀ + derivative (P^v*W))) 1 at hh
    simpa only [derivative_add] using hh
  unfold primePowerBit
  apply DiffDegree.zeroCarryBit _ _ _ _ _ hD
  exact hI

omit [CharP R 2] in

set_option maxHeartbeats 4000000 in
theorem primePowerDerivative_eq_at_depth (π : K[X] →+* R) (P E₀ : K[X])
    (e v : ℕ) (hv : 2*e ≤ v) (hmod : π (P^(2*e)) = 0) (W : K[X]) :
    π (derivative (E₀+P^v*W)) = π (derivative E₀) := by
  have hSq : derivative ((P^e)^2) = 0 := by
    rw [pow_two, derivative_mul, mul_comm (P^e) (derivative (P^e))]
    exact add_self_eq_zero _
  have hP : π ((P^e)^2) = 0 := by
    rw [← pow_mul, Nat.mul_comm e 2]
    exact hmod
  have hs : P^v*W = (P^e)^2 * (P^(v-2*e)*W) := by
    rw [← pow_mul, ← mul_assoc, ← pow_add]
    congr 2
    omega
  rw [hs, derivative_add, derivative_mul, hSq]
  simp [hP]

omit [CharP R 2] in
set_option maxHeartbeats 4000000 in
theorem primePowerBit_constant_at_depth (π : K[X] →+* R) (readResidue : R →+ S)
    (P Q E₀ : K[X]) (e v : ℕ) (E₀inv QinvSq : R)
    (he : 0 < e) (hv : 2*e ≤ v) (hmod : π (P^(2*e)) = 0) :
    DiffDegree (primePowerBit π readResidue P Q E₀ e v E₀inv QinvSq) 0 := by
  have hJ : (2*e-1)/v = 0 := Nat.div_eq_of_lt (by omega)
  intro W₁ W₂
  unfold primePowerBit
  simp only [primePowerDerivative_eq_at_depth π P E₀ e v hv hmod, hJ,
    zeroCarryBit, geometricInverse, zero_add, Finset.sum_range_one, pow_zero, mul_one]

omit [CharP R 2] in
set_option maxHeartbeats 4000000 in
private theorem pow_zero_of_pow_zero_of_le (p : R) {a b : ℕ}
    (ha : p^a = 0) (hab : a ≤ b) : p^b = 0 := by
  rw [show b = a+(b-a) by omega, pow_add, ha, zero_mul]

set_option maxHeartbeats 4000000 in
theorem primePowerBit_quadratic_at_half_depth (π : K[X] →+* R)
    (readResidue : R →+ S) (P Q E₀ : K[X]) (e v : ℕ) (b qinv : R)
    (he : 0 < e) (hv : e ≤ v) (hmod : π (P^(2*e)) = 0) :
    DiffDegree (primePowerBit π readResidue P Q E₀ e v b qinv) 2 := by
  by_cases hlarge : 2*e ≤ v
  · exact (primePowerBit_constant_at_depth π readResidue P Q E₀ e v b qinv
      he hlarge hmod).mono (by decide)
  · have hv0 : 0 < v := by omega
    have hJ : (2*e-1)/v=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    let u := π.toAddMonoidHom.comp (polynomialAffineShift (P^v))
    let δ := π.toAddMonoidHom.comp (polynomialDerivativeShift (P^v))
    let D := P^e*Q
    let c := π (X^2*D*derivative D)
    let u₀ := π ((e:K[X])*P^(2*e-1)*derivative P) +
      qinv*π (D*derivative D + X*(derivative D)^2)
    have hp : (π P)^(2*e)=0 := by simpa only [map_pow] using hmod
    have hu₁ (W : K[X]) : u W = (π P)^v*π W := by
      change π (P^v*W)=_
      rw [map_mul,map_pow]
    have hu (W : K[X]) : (u W)^2=0 := by
      rw [hu₁,mul_pow,← pow_mul,pow_zero_of_pow_zero_of_le _ hp (by omega : 2*e ≤ v*2),
        zero_mul]
    have hδ₁ (W : K[X]) : δ W =
        (π P)^(v-1)*π (C (v:K)*derivative P*W+P*derivative W) := by
      change π (derivative (P^v*W)) = _
      have heq : derivative (P^v*W) =
          P^(v-1)*(C (v:K)*derivative P*W+P*derivative W) := by
        rw [derivative_mul,derivative_pow,show P^v = P^(v-1)*P by rw [←pow_succ]; congr 1; omega]
        ring
      rw [heq,map_mul,map_pow]
    have hcross : DiffDegree (fun W : K[X] => (π X)*b^2*qinv*u W*(δ W)^3) 2 := by
      by_cases he₂ : 2 ≤ e
      · have hz : (π P)^(v+(v-1)*3)=0 :=
          pow_zero_of_pow_zero_of_le _ hp (by omega)
        have hz' (W : K[X]) : (π X)*b^2*qinv*u W*(δ W)^3=0 := by
          rw [hu₁,hδ₁,mul_pow,←pow_mul]
          calc
            _ = (π X)*b^2*qinv*(π P)^(v+(v-1)*3)*π W*
                (π (C (v:K)*derivative P*W+P*derivative W))^3 := by rw [pow_add]; ring
            _ = 0 := by simp [hz]
        rw [show (fun W : K[X] => (π X)*b^2*qinv*u W*(δ W)^3) = (fun _ => 0) by
          funext W; exact hz' W]
        exact DiffDegree.const 0 2
      · have he1 : e=1 := by omega
        have hv1 : v=1 := by omega
        have ha : (π P)^2=0 := by simpa only [he1,mul_one] using hp
        have hsimple (W : K[X]) : δ W = π (derivative P)*π W+π P*π (derivative W) := by
          change π (derivative (P^v*W))=_
          simp only [hv1,pow_one,derivative_mul,map_add,map_mul]
        have hf := ((DiffDegree.addHom π.toAddMonoidHom).square.square).scale
          ((π X)*b^2*qinv*(π P)*(π (derivative P))^3)
        have hs (W : K[X]) : (π X)*b^2*qinv*u W*(δ W)^3 =
            ((π X)*b^2*qinv*(π P)*(π (derivative P))^3)*((π W)^2)^2 := by
          rw [hu₁,hsimple,hv1,pow_one]
          linear_combination ((π X)*b^2*qinv*
            (3*(π (derivative P))^2*(π W)^3*(π (derivative W))+
             3*(π P)*(π (derivative P))*(π W)^2*(π (derivative W))^2+
             (π P)^2*π W*(π (derivative W))^3))*ha
        have hfun : (fun W : K[X] => (π X)*b^2*qinv*u W*(δ W)^3) =
            (fun W => ((π X)*b^2*qinv*(π P)*(π (derivative P))^3)*((π W)^2)^2) := by
          funext W; exact hs W
        rw [hfun]
        exact hf.mono (by decide)
    have hi : geometricInverse b (fun W : K[X] => π (P^v*W)) ((2*e-1)/v)
        = (fun W => b+b^2*u W) := by
      funext W
      rw [hJ]
      unfold geometricInverse
      rw [show (1:ℕ)+1=2 by decide, Finset.sum_range_succ, Finset.sum_range_one]
      change b*((b*π (P^v*W))^0+(b*u W)^1)=_
      simp only [pow_zero,pow_one]
      ring
    have hd : (fun W : K[X] => π (derivative (E₀+P^v*W))) =
        fun W => π (derivative E₀)+δ W := by
      funext W
      change π (derivative (E₀+P^v*W))=π (derivative E₀)+π (derivative (P^v*W))
      rw [derivative_add,map_add]
    unfold primePowerBit
    dsimp only
    rw [hi,hd]
    exact zeroCarryBit_quadratic_of_cross readResidue (π X) c qinv u₀ (π (derivative E₀))
      b u δ hu hcross

set_option maxHeartbeats 4000000 in
noncomputable def oddInfinityBit (π : K[X] →+* R) (readResidue : R →+ S) (readCarry : K →+ S)
    (Q E₀ B : K[X]) (e v : ℕ) (E₀inv QinvSq : R) (W : K[X]) : S :=
  primePowerBit π readResidue X Q E₀ e v E₀inv QinvSq W
    + readCarry (oddInfinityCarry e B (E₀+X^v*W))

omit [CharP K 2] in
set_option maxHeartbeats 4000000 in
theorem oddInfinityBit_log_degree (π : K[X] →+* R) (readResidue : R →+ S)
    (readCarry : K →+ S) (Q E₀ B : K[X]) (e v : ℕ) (E₀inv QinvSq : R) :
    DiffDegree (oddInfinityBit π readResidue readCarry Q E₀ B e v E₀inv QinvSq)
      (Nat.log2 ((2*e-1)/v)+3) := by
  exact (primePowerBit_log_degree π readResidue X Q E₀ e v E₀inv QinvSq).add
    (((oddInfinityCarry_ddegree e B E₀ (X^v)).postcompose readCarry).mono (by omega))

set_option maxHeartbeats 4000000 in
theorem oddInfinityBit_quadratic_at_half_depth (π : K[X] →+* R)
    (readResidue : R →+ S) (readCarry : K →+ S) (Q E₀ B : K[X])
    (e v : ℕ) (E₀inv QinvSq : R) (he : 0 < e) (hv : e ≤ v)
    (hmod : π (X^(2*e)) = 0) :
    DiffDegree (oddInfinityBit π readResidue readCarry Q E₀ B e v E₀inv QinvSq) 2 :=
  (primePowerBit_quadratic_at_half_depth π readResidue X Q E₀ e v E₀inv QinvSq
    he hv hmod).add ((oddInfinityCarry_ddegree e B E₀ (X^v)).postcompose readCarry)

omit [CharP R 2] in
set_option maxHeartbeats 4000000 in
theorem oddInfinityBit_constant_at_depth (π : K[X] →+* R) (readResidue : R →+ S)
    (readCarry : K →+ S) (Q E₀ B : K[X]) (e v : ℕ) (E₀inv QinvSq : R)
    (he : 0 < e) (hv : 2*e+2 ≤ v) (hmod : π (X^(2*e)) = 0) :
    DiffDegree (oddInfinityBit π readResidue readCarry Q E₀ B e v E₀inv QinvSq) 0 := by
  have hC (W : K[X]) : oddInfinityCarry e B (E₀+X^v*W) = oddInfinityCarry e B E₀ := by
    rw [show v = (2*e+2)+(v-(2*e+2)) by omega, pow_add, mul_assoc, oddInfinityCarry_congr]
  apply (primePowerBit_constant_at_depth π readResidue X Q E₀ e v E₀inv QinvSq
    he (by omega) hmod).add
  intro W₁ W₂
  change readCarry (oddInfinityCarry e B (E₀+X^v*W₁)) =
    readCarry (oddInfinityCarry e B (E₀+X^v*W₂))
  rw [hC, hC]

end PrimePower

section NormExpansion

variable {A : Type*} [CommRing A]

set_option maxHeartbeats 4000000 in
private def rootSum : List A → A
  | [] => 0
  | a :: xs => a + rootSum xs

set_option maxHeartbeats 4000000 in
private def rootSquareSum : List A → A
  | [] => 0
  | a :: xs => a^2 + rootSquareSum xs

set_option maxHeartbeats 4000000 in
private def rootPairSum : List A → A
  | [] => 0
  | a :: xs => a * rootSum xs + rootPairSum xs

set_option maxHeartbeats 4000000 in
private def rootProduct : List A → A
  | [] => 1
  | a :: xs => (1+2*a)*rootProduct xs

set_option maxHeartbeats 4000000 in
private theorem newton_pair_sum (xs : List A) :
    2*rootPairSum xs = (rootSum xs)^2-rootSquareSum xs := by
  induction xs with
  | nil => simp [rootPairSum,rootSum,rootSquareSum]
  | cons x xs ih =>
    simp only [rootPairSum,rootSum,rootSquareSum]
    linear_combination ih

set_option maxHeartbeats 4000000 in
private theorem expand_rootProduct (xs : List A) (h8 : (8:A)=0) :
    rootProduct xs = 1+2*rootSum xs+4*rootPairSum xs := by
  induction xs with
  | nil => simp [rootProduct,rootSum,rootPairSum]
  | cons x xs ih =>
    simp only [rootProduct,rootSum,rootPairSum]
    rw [ih]
    linear_combination (x*rootPairSum xs)*h8

set_option maxHeartbeats 4000000 in
theorem zeroCarryNorm_of_even_traces (xs : List A) (a b : A)
    (h8 : (8:A)=0) (h1 : rootSum xs=2*a) (h2 : rootSquareSum xs=2*b) :
    rootProduct xs = 1+4*(a-b) := by
  rw [expand_rootProduct xs h8,h1]
  have hN := newton_pair_sum xs
  rw [h1,h2] at hN
  linear_combination 2*hN+a^2*h8

end NormExpansion

end SuperPolyChar2.Part50

end Part50

-- Adapted for this bundle from SuperPolyChar2.Part63LowDiagonalScalar. See entry for licenses and changes.
section Part63LowDiagonalScalar
namespace SuperPolyChar2.Part63

set_option maxHeartbeats 4000000 in
theorem compactLow_scalar_variance {N B C A Q r : ℝ}
    (hN : 1 ≤ N) (hB : 0 ≤ B) (hB' : B ≤ 4*N^2)
    (hC : 0 < C) (hC' : C ≤ 1) (hCI : 1/C ≤ 16*N^2)
    (hA : 0 < A) (hQ : 0 < Q) (hr : 0 ≤ r)
    (hAI : 1/A ≤ 4*r/Q) :
    2*(B+C)^2/(A*C^2)+4*B^2/(C^2*Q) ≤ 65536*N^8*(r+1)/Q := by
  have hN₂ : 1 ≤ N^2 := (one_pow 2).symm.le.trans (pow_le_pow_left₀ zero_le_one hN _)
  have hBC : B+C ≤ 5*N^2 := by linarith
  have hVa : 2*(B+C)^2/(A*C^2) ≤ 51200*N^8*r/Q := by
    calc
      _ = 2*(B+C)^2 * (1/A) * (1/C)^2 := by field_simp
      _ ≤ 2*(5*N^2)^2 * (4*r/Q) * (16*N^2)^2 := by gcongr
      _ = _ := by ring
  have hVb : 4*B^2/(C^2*Q) ≤ 16384*N^8/Q := by
    calc
      _ = 4*B^2 * (1/C)^2 * (1/Q) := by field_simp
      _ ≤ 4*(4*N^2)^2 * (16*N^2)^2 * (1/Q) := by gcongr
      _ = _ := by ring
  refine (add_le_add hVa hVb).trans ?_
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hQ.le
  have ht : 0 ≤ N^8 := by positivity
  have hr' : 0 ≤ N^8*r := mul_nonneg ht hr
  linarith only [ht,hr']

set_option maxHeartbeats 4000000 in
theorem compactLow_scalar_gate {N B C : ℝ} (_hB : 0 ≤ B) (hB' : B ≤ 4*N^2)
    (hC : 0 < C) (hCI : 1/C ≤ 16*N^2) :
    B/C ≤ 64*N^4 := by
  calc
    _ = B*(1/C) := by ring
    _ ≤ (4*N^2)*(16*N^2) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem compactLow_scalar_main {N B B₁ C T R E₀ E₁ T₀ T₁ : ℝ}
    (hN : 0 ≤ N) (_hB : 0 ≤ B) (hB' : B ≤ 4*N^2)
    (_hB₁ : 0 ≤ B₁) (hB₁' : B₁ ≤ 2*N)
    (hC : 0 < C) (hCI : 1/C ≤ 16*N^2) (hT : 0 ≤ T)
    (hR : 0 ≤ R) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁)
    (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT' : T₀ ≤ 2*N*T₁) :
    T*(B*(R+(E₀+E₁))+B₁*T₀)/C ≤ T*(64*N^4)*(R+E₀+E₁+T₁) := by
  calc
    _ = T*(B*(R+(E₀+E₁))+B₁*T₀)*(1/C) := by ring
    _ ≤ T*((4*N^2)*(R+(E₀+E₁))+(2*N)*(2*N*T₁))*(16*N^2) := by gcongr
    _ = _ := by ring

end SuperPolyChar2.Part63

end Part63LowDiagonalScalar

-- Adapted for this bundle from SuperPolyChar2.Part63LowDiagonalPowerScalar. See entry for licenses and changes.
section Part63LowDiagonalPowerScalar
namespace SuperPolyChar2.Part63

set_option maxHeartbeats 4000000 in
private theorem compactLow_scale_real {n : ℕ} (hn : 31 ≤ n) : 32 ≤ (n:ℝ)+1 := by
  exact_mod_cast (Nat.succ_le_succ hn)

set_option maxHeartbeats 4000000 in
theorem compactLow_axis_regular_power {q : ℝ} (hq : 0 < q) {n r B : ℕ}
    (hn : 31 ≤ n) (hr : r ≤ n) (hQr : ((n:ℝ)+1)^(9+(B+2)*2) ≤ q^r) :
    √(65536*((n:ℝ)+1)^8*((r:ℝ)+1)/q^r)*(n:ℝ)^B ≤ 1/4 := by
  let N : ℝ := (n:ℝ)+1
  have hN : 32 ≤ N := compactLow_scale_real hn
  have hN0 : 0 < N := by positivity
  have hNp (l : ℕ) : 0 < N^l := pow_pos hN0 _
  have hnB : (n:ℝ)^B ≤ N^B := pow_le_pow_left₀ (by positivity) (by unfold N; linarith) _
  have hRN : (r:ℝ)+1 ≤ N := by unfold N; exact_mod_cast Nat.succ_le_succ hr
  have hv : 65536*N^8*((r:ℝ)+1)/q^r ≤ (256/N^(B+2))^2 := by
    calc
      _ ≤ (65536*N^8*N)/q^r :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRN (by positivity)) (by positivity)
      _ ≤ (65536*N^8*N)/N^(9+(B+2)*2) :=
        div_le_div_of_nonneg_left (by positivity) (hNp _) hQr
      _ = _ := by rw [pow_add,pow_mul,show 65536*N^8*N=65536*N^9 by ring]; field_simp; norm_num
  have hz := (Real.sqrt_le_left (show 0 ≤ 256/N^(B+2) by positivity)).2 hv
  calc
    _ ≤ (256/N^(B+2))*N^B := mul_le_mul hz hnB (by positivity) (by positivity)
    _ = 256/N^2 := by rw [pow_add]; field_simp
    _ ≤ _ := by
      apply (div_le_iff₀ (hNp 2)).2
      have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤32) hN 2
      linarith

set_option maxHeartbeats 4000000 in
theorem compactLow_square_regular_power {q : ℝ} (hq : 0 < q) {n i j b B : ℕ}
    (hn : 31 ≤ n) (hi : i ≤ n) (hj : j ≤ n)
    (hQb : ((n:ℝ)+1)^(B+2) ≤ q^(b+1)) :
    (((i+1:ℕ):ℝ)/q^(b+1)+((j+1:ℕ):ℝ)/q^(b+1))*(n:ℝ)^B ≤ 1/4 := by
  let N : ℝ := (n:ℝ)+1
  have hN : 32 ≤ N := compactLow_scale_real hn
  have hN0 : 0 < N := by positivity
  have hNp (l : ℕ) : 0 < N^l := pow_pos hN0 _
  have hnB : (n:ℝ)^B ≤ N^B := pow_le_pow_left₀ (by positivity) (by unfold N; linarith) _
  have hii : ((i+1:ℕ):ℝ) ≤ N := by unfold N; exact_mod_cast Nat.succ_le_succ hi
  have hjj : ((j+1:ℕ):ℝ) ≤ N := by unfold N; exact_mod_cast Nat.succ_le_succ hj
  have hs : ((i+1:ℕ):ℝ)+((j+1:ℕ):ℝ) ≤ 2*N := by linarith
  rw [← add_div]
  calc
    _ ≤ (2*N/N^(B+2))*N^B := by
      apply mul_le_mul _ hnB (by positivity) (by positivity)
      exact (div_le_div_of_nonneg_right hs (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (hNp _) hQb)
    _ = 2/N := by rw [pow_add]; field_simp
    _ ≤ _ := by apply (div_le_iff₀ hN0).2; linarith

end SuperPolyChar2.Part63

end Part63LowDiagonalPowerScalar

-- Adapted for this bundle from SuperPolyChar2.Part56NativeGenericGroup. See entry for licenses and changes.
section Part56NativeGenericGroup
namespace SuperPolyChar2.Part56NativeGenericGroup

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Part56NativeKummerPrimitive
open scoped Classical WeierstrassCurve

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [CharP L 2]

set_option maxHeartbeats 4000000 in
def relativeFrob [Fintype K] (r : ℕ) (hq : Fintype.card K=2^r) : L →ₐ[K] L where
  toRingHom := iterateFrobenius L 2 r
  commutes' a := by
    change (algebraMap K L a)^(2^r)=algebraMap K L a
    rw [←map_pow,←hq,FiniteField.pow_card]

set_option maxHeartbeats 4000000 in
theorem relativeFrob_apply [Fintype K] (r : ℕ) (hq : Fintype.card K=2^r) (x : L) :
    relativeFrob (L:=L) r hq x=x^(2^r) := rfl

set_option maxHeartbeats 4000000 in
abbrev ordinaryOver (c : K) : WeierstrassCurve.Affine L :=
  (ordinaryCurve c).baseChange L

set_option maxHeartbeats 4000000 in
theorem generic_nonsingular (c : K) (x z : L) (hx : x≠0)
    (hz : z^2+z=x+algebraMap K L c/x^2) :
    (ordinaryOver (L:=L) c).Nonsingular x (x*z) := by
  rw [nonsingular_iff',equation_iff]
  have H : x^2*(x+algebraMap K L c/x^2)=x^3+algebraMap K L c := by field_simp
  have E : (x*z)^2+x*(x*z)=x^2*(z^2+z) := by ring
  have two : (2:L)=0 := CharP.cast_eq_zero L 2
  simp [ordinaryOver,ordinaryCurve,WeierstrassCurve.baseChange,WeierstrassCurve.map,
    two,E,hz,H,hx]

set_option maxHeartbeats 4000000 in
noncomputable def genericPoint (c : K) (x z : L) (hx : x≠0)
    (hz : z^2+z=x+algebraMap K L c/x^2) :
    (ordinaryOver (L:=L) c).Point :=
  .some x (x*z) (generic_nonsingular c x z hx hz)

set_option maxHeartbeats 4000000 in
noncomputable def act (c : K) (e : L →ₐ[K] L) :
    (ordinaryOver (L:=L) c).Point →+ (ordinaryOver (L:=L) c).Point :=
  Point.map (W':=ordinaryCurve c) e

omit [CharP L 2] in
set_option maxHeartbeats 4000000 in
theorem act_xRep (c : K) (e : L →ₐ[K] L) (P : (ordinaryOver (L:=L) c).Point) (i : Fin 2) :
    (act c e P).xRep i=e (P.xRep i) := by
  cases P <;> fin_cases i <;> simp [act,Point.map,xRep]

set_option maxHeartbeats 4000000 in
theorem involution_genericPoint (c : K) (σ : L →ₐ[K] L) (x z : L)
    (hx : x≠0) (hz : z^2+z=x+algebraMap K L c/x^2)
    (sx : σ x=x) (sz : σ z=z+1) :
    act c σ (genericPoint c x z hx hz) = -genericPoint c x z hx hz := by
  unfold genericPoint act
  rw [Point.map_some,neg_some,some.injEq]
  refine ⟨sx,?_⟩
  simp [map_mul,sx,sz,negY,ordinaryOver,ordinaryCurve,WeierstrassCurve.baseChange,
    WeierstrassCurve.map,CharTwo.neg_eq,sub_eq_add_neg,mul_add]

set_option maxHeartbeats 4000000 in
theorem act_commute_frob [Fintype K] (c : K) (σ : L →ₐ[K] L)
    (r : ℕ) (hq : Fintype.card K=2^r) (P : (ordinaryOver (L:=L) c).Point) :
    act c σ (act c (relativeFrob r hq) P) =
      act c (relativeFrob r hq) (act c σ P) := by
  unfold act
  rw [Point.map_map,Point.map_map]
  have H : σ.comp (relativeFrob r hq) = (relativeFrob r hq).comp σ := by
    ext a
    simp [relativeFrob_apply,map_pow]
  rw [H]

set_option maxHeartbeats 4000000 in
theorem generic_xRep_fixed [Fintype K] (c : K) (σ : L →ₐ[K] L)
    (r : ℕ) (hq : Fintype.card K=2^r) (x z : L)
    (hx : x≠0) (hz : z^2+z=x+algebraMap K L c/x^2)
    (sx : σ x=x) (sz : σ z=z+1) (m n : ℤ) (i : Fin 2) :
    let P := genericPoint c x z hx hz
    let Q := m • P + n • act c (relativeFrob r hq) P
    σ (Q.xRep i)=Q.xRep i := by
  dsimp only
  let P := genericPoint c x z hx hz
  let Q := m • P + n • act c (relativeFrob r hq) P
  change σ (Q.xRep i)=Q.xRep i
  have H : act c σ P = -P := involution_genericPoint c σ x z hx hz sx sz
  have Hq : act c σ Q = -Q := by
    dsimp [Q]
    rw [map_add,map_zsmul,map_zsmul,act_commute_frob c σ r hq,H,map_neg,
      zsmul_neg,zsmul_neg,neg_add]
  rw [←act_xRep c σ Q i,Hq,xRep_neg]

set_option maxHeartbeats 4000000 in
theorem frobenius_genericPoint_xRep [Fintype K] (c : K) (r : ℕ)
    (hq : Fintype.card K=2^r) (x z : L)
    (hx : x≠0) (hz : z^2+z=x+algebraMap K L c/x^2) :
    (act c (relativeFrob r hq) (genericPoint c x z hx hz)).xRep = ![x^(2^r),1] := by
  funext i
  rw [act_xRep,relativeFrob_apply]
  fin_cases i <;> simp [genericPoint]

end SuperPolyChar2.Part56NativeGenericGroup

end Part56NativeGenericGroup

-- Adapted for this bundle from SuperPolyChar2.Part56NativeGenericBaseDegree. See entry for licenses and changes.
section Part56NativeGenericBaseDegree
namespace SuperPolyChar2.Part56NativeGenericBaseDegree

open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Part56NativeGenericGroup Part56NativeGenericSubstitution
open Part56NativeDegreeAggregate Part56NativeKummerPrimitive
open scoped Classical Polynomial

variable {K L : Type*} [Field K] [Field L] [Fintype K]
  [CharP K 2] [CharP L 2] [Algebra K L] [Algebra (RatFunc K) L]
  [IsScalarTower K (RatFunc K) L]

set_option maxHeartbeats 4000000 in
noncomputable def abscissa : L := (polyToExtension : K[X] →+* L) Polynomial.X

omit [Fintype K] [CharP K 2] [CharP L 2] [Algebra K L] [IsScalarTower K (RatFunc K) L] in
set_option maxHeartbeats 4000000 in
theorem abscissa_eq : (abscissa (K:=K) : L) = algebraMap (RatFunc K) L RatFunc.X := by
  simp [abscissa,polyToExtension,RatFunc.algebraMap_X]

omit [Fintype K] [CharP K 2] [CharP L 2] [Algebra K L] [IsScalarTower K (RatFunc K) L] in
set_option maxHeartbeats 4000000 in
theorem abscissa_ne_zero : (abscissa (K:=K) : L) ≠ 0 := by
  rw [abscissa_eq]
  exact (map_ne_zero (algebraMap (RatFunc K) L)).mpr RatFunc.X_ne_zero

omit [CharP K 2] [CharP L 2] [Algebra K L] [IsScalarTower K (RatFunc K) L] in
set_option maxHeartbeats 4000000 in
theorem abscissa_ne_pow (r : ℕ) (hq : Fintype.card K=2^(r+1)) :
    (abscissa (K:=K) : L) ≠ (abscissa (K:=K))^(2^(r+1)) := by
  let E : K[X] →+* L := polyToExtension
  change E Polynomial.X ≠ (E Polynomial.X)^(2^(r+1))
  rw [←map_pow]
  intro h
  have I : Function.Injective E :=
    (algebraMap (RatFunc K) L).injective.comp (RatFunc.algebraMap_injective K)
  have D : (Polynomial.X : K[X])^(2^(r+1)) - Polynomial.X ≠ 0 := by
    rw [←hq]; exact Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card
  exact D (sub_eq_zero.mpr (I h).symm)

set_option maxHeartbeats 4000000 in
theorem generic_sub_frob_xRep (c : K) (r : ℕ)
    (hq : Fintype.card K=2^(r+1)) (z : L)
    (hz : z^2+z=(abscissa (K:=K) : L)+algebraMap K L c/(abscissa (K:=K))^2) :
    let P := genericPoint c (abscissa (K:=K)) z (abscissa_ne_zero (K:=K)) hz
    (P-act c (relativeFrob (r+1) hq) P).xRep =
      ![algebraMap (RatFunc K) L (frobRational c r),1] := by
  dsimp only
  let x : L := abscissa (K:=K)
  let W := ordinaryOver (L:=L) c
  let P := genericPoint c x z (abscissa_ne_zero (K:=K)) hz
  have hne : x ≠ x^(2^(r+1)) := abscissa_ne_pow r hq
  have eqc : polyToExtension (Polynomial.C c) = algebraMap K L c := by
    simp [polyToExtension,RatFunc.algebraMap_C,←RatFunc.algebraMap_eq_C,
      ←IsScalarTower.algebraMap_apply K (RatFunc K) L]
  have hsub :
      algebraMap (RatFunc K) L (frobRational c r) =
        W.addX x (x^(2^(r+1)))
          (W.slope x (x^(2^(r+1))) (x*z)
            (W.negY (x^(2^(r+1))) ((x*z)^(2^(r+1))))) := by
    apply generic_frobenius_minus_id c r hq W
      (by simp [W,ordinaryCurve,WeierstrassCurve.baseChange,WeierstrassCurve.map])
      (by simp [W,ordinaryCurve,WeierstrassCurve.baseChange,WeierstrassCurve.map])
      (by simp [W,ordinaryCurve,WeierstrassCurve.baseChange,WeierstrassCurve.map]) z
    simpa only [eqc,abscissa] using hz
  change (P-act c (relativeFrob (r+1) hq) P).xRep = _
  unfold P Part56NativeGenericGroup.genericPoint act
  rw [sub_eq_add_neg,Point.map_some,neg_some]
  simp only [relativeFrob_apply]
  rw [add_of_X_ne hne,xRep_some,hsub]

end SuperPolyChar2.Part56NativeGenericBaseDegree

end Part56NativeGenericBaseDegree

