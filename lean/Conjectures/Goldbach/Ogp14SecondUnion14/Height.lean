import Conjectures.Goldbach.Ogp14SecondUnion14.Reduction

open Finset WeierstrassCurve Affine FiniteLevel
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

lemma height_nonneg (pt : curve.Point) : 0 ≤ pt.naiveHeight := Height.logHeight_nonneg _

lemma height_zero : (0 : curve.Point).naiveHeight = 0 := by
  simp [Point.naiveHeight_eq_logHeight₁]

lemma height_law : ∃ cost : ℝ, 0 ≤ cost ∧ ∀ first second : curve.Point,
    (first + second).naiveHeight + (first - second).naiveHeight ≤
    2 * (first.naiveHeight + second.naiveHeight) + cost := by
  let _ : curve.IsElliptic := elliptic
  obtain ⟨cost,bound⟩ := approx_parallelogram_law curve
  refine ⟨cost, (abs_nonneg _).trans (bound 0 0), fun first second => ?_⟩
  linarith [(abs_le.mp (bound first second)).2]

lemma height_multiples (pt : curve.Point) :
    ∃ cost : ℝ, 0 ≤ cost ∧ ∀ coeff : ℤ,
      (coeff • pt).naiveHeight ≤ cost * (coeff.natAbs : ℝ)^2 := by
  obtain ⟨err,nonneg,bound⟩ := height_law
  let cost := pt.naiveHeight + err
  have dif (amount : ℕ) : ((amount+1) • pt).naiveHeight - (amount • pt).naiveHeight ≤
      cost * (2 * (amount : ℝ) + 1) := by
    induction amount with
    | zero => simpa [height_zero, cost]
    | succ amount ih =>
      have law := bound ((amount+1) • pt) pt
      have sub : (amount+1) • pt - pt = amount • pt := by rw [succ_nsmul, add_sub_cancel_right]
      rw [← succ_nsmul, sub] at law
      push_cast
      unfold cost at *
      linarith
  have pos (amount : ℕ) : (amount • pt).naiveHeight ≤ cost * (amount : ℝ)^2 := by
    induction amount with
    | zero => simp [height_zero]
    | succ amount ih => push_cast; linarith [dif amount]
  refine ⟨cost, add_nonneg (height_nonneg pt) nonneg, fun coeff => ?_⟩
  have h := pos coeff.natAbs
  rw [← natCast_zsmul, Int.natCast_natAbs] at h
  rcases le_total 0 coeff with hn | hn
  · rwa [abs_of_nonneg hn] at h
  · rwa [abs_of_nonpos hn, neg_zsmul, Point.naiveHeight, Point.xRep_neg] at h

variable {dim : ℕ}

lemma height_box (family : Fin dim → curve.Point) :
    ∃ cost : ℝ, 0 ≤ cost ∧ ∀ size : ℕ, 0 < size → ∀ vec, inBox size vec →
      (Fintype.linearCombination ℤ family vec).naiveHeight ≤ cost * (size : ℝ)^2 := by
  obtain ⟨err,he,law⟩ := height_law
  simp only [Fintype.linearCombination_apply]
  generalize (univ : Finset (Fin dim)) = indices
  induction indices using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,fun _ _ _ _ => by simp [height_zero]⟩
  | @insert idx rest hn ih =>
    obtain ⟨cost, hc, bound⟩ := ih
    obtain ⟨coef, hf, mulBound⟩ := height_multiples (family idx)
    refine ⟨2 * (coef + cost) + err, by positivity, fun size hs vec hv => ?_⟩
    rw [sum_insert hn]
    have hsl : 1 ≤ (size : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hs)
    have term := (mulBound (vec idx)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show ((vec idx).natAbs : ℝ) ≤ size by exact_mod_cast hv idx) 2) hf)
    have main := law (vec idx • family idx) (∑ pos ∈ rest, vec pos • family pos)
    linarith [bound size hs vec hv, height_nonneg (vec idx • family idx - ∑ pos ∈ rest, vec pos • family pos),
      mul_le_mul_of_nonneg_left hsl he]

lemma bad_count (pt : curve.Point) :
    ((px pt).den.primeFactors.card : ℝ) * Real.log 2 ≤ pt.naiveHeight := by
  cases pt with
  | zero => simp [px, ← Point.zero_def, height_zero]
  | some xx yy hn =>
    have hpow : 2 ^ xx.den.primeFactors.card ≤ xx.den := by
      calc
        _ = ∏ _idx ∈ xx.den.primeFactors, (2 : ℕ) := by simp
        _ ≤ ∏ val ∈ xx.den.primeFactors, val :=
          prod_le_prod fun _ hv => (Nat.prime_of_mem_primeFactors hv).two_le
        _ ≤ xx.den := Nat.le_of_dvd xx.den_pos (Nat.prod_primeFactors_dvd _)
    rw [Point.naiveHeight_eq_logHeight₁, Point.xRep_some, Matrix.cons_val_zero,
      Rat.logHeight₁_eq_log_max]
    change (xx.den.primeFactors.card : ℝ) * Real.log 2 ≤ _
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow.trans (le_max_right xx.num.natAbs _))

def vectors (dim size : ℕ) := Fintype.piFinset fun _ : Fin dim => Icc (-(size : ℤ)) (size : ℤ)

lemma vectors_iff {vec : Fin dim → ℤ} {size : ℕ} : vec ∈ vectors dim size ↔ inBox size vec := by
  simp only [vectors, Fintype.mem_piFinset, mem_Icc, inBox]
  exact forall_congr' fun idx => by omega

lemma vector_count (dim size : ℕ) : (vectors dim size).card = (2 * size + 1) ^ dim := by
  simp [vectors, Fintype.card_piFinset, Int.card_Icc]
  congr 1
  omega

def exceptions (family : Fin dim → curve.Point) (size : ℕ) :=
  (vectors dim size).biUnion fun vec => (px (Fintype.linearCombination ℤ family vec)).den.primeFactors

lemma clear_outside {prime size : ℕ} (hp : prime.Prime) {family : Fin dim → curve.Point}
    (out : prime ∉ exceptions family size) : clearBox prime size family := by
  intro vec hv dvd
  apply out
  exact mem_biUnion.mpr ⟨vec, vectors_iff.mpr hv, Nat.mem_primeFactors.mpr ⟨hp,dvd,Rat.den_ne_zero _⟩⟩

theorem exception_bound (family : Fin dim → curve.Point) :
    ∃ cost : ℝ, 0 ≤ cost ∧ ∀ size : ℕ, 0 < size →
      ((exceptions family size).card : ℝ) ≤ cost * (size : ℝ)^(dim + 2) := by
  obtain ⟨coef,hf,main⟩ := height_box family
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨3^dim * coef / Real.log 2, by positivity, fun size hs => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
  let support := fun vec => (px (Fintype.linearCombination ℤ family vec)).den.primeFactors
  calc
    _ ≤ (↑(∑ vec ∈ vectors dim size, (support vec).card) : ℝ) * Real.log 2 := by
      apply mul_le_mul_of_nonneg_right _ hlog.le
      exact Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _vec ∈ vectors dim size, coef * (size : ℝ)^2 := by
      rw [Nat.cast_sum, sum_mul]
      exact sum_le_sum fun vec hv => (bad_count _).trans (main size hs vec (vectors_iff.mp hv))
    _ ≤ ((3 * (size : ℝ)) ^ dim) * (coef * (size : ℝ)^2) := by
      rw [sum_const, nsmul_eq_mul, vector_count]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.pow_le_pow_left (show 2 * size + 1 ≤ 3 * size by omega) dim
    _ = _ := by rw [mul_pow, pow_add]; ring

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
