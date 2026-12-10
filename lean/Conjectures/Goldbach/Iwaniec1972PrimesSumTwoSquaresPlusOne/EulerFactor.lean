import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Reciprocals

open Finset Real
namespace IwaniecShift

/-- Reciprocal local densities for the half-dimensional prime sieve on a prime interval. -/
noncomputable def inverseSieveProduct (m n : ℕ) : ℝ :=
  ∏ p ∈ (Ioc m n).filter (fun p => p.Prime ∧ p % 4 = 3), (1 + 1/((p:ℝ)-2))

private lemma interval_square_tail (m n : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    (∑ p ∈ Ioc m n, 1/(p:ℝ)^2) ≤ 1/(m:ℝ) - 1/(n:ℝ) := by
  induction n, hmn using Nat.le_induction with
  | base => simp [Ioc_eq_empty_of_le (le_refl m)]
  | succ n hmn ih =>
    rw [sum_Ioc_succ_top hmn]
    have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hn' : 0 < (n:ℝ)+1 := by positivity
    have hs : 1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
      field_simp; nlinarith only [hn.le]
    push_cast; linarith only [ih,hs]

/-- The log of the reciprocal sieve density has a uniform error bounded by a constant
divided by the log of the smaller endpoint. Both endpoints are variable. -/
theorem mertens_inert_product :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      |Real.log (inverseSieveProduct m n) -
        (Real.log (Real.log n) - Real.log (Real.log m))/2| ≤ C/Real.log m := by
  obtain ⟨K,hK,hM⟩ := mertens_reciprocal_mod_four (a := 3) (Or.inr rfl)
  refine ⟨K+6,by positivity,?_⟩
  intro m n hm hmn
  let S := (Ioc m n).filter (fun p => p.Prime ∧ p % 4 = 3)
  let b (p : ℕ) := 1+1/((p:ℝ)-2)
  have hp3 {p : ℕ} (hp : p ∈ S) : (3:ℝ) ≤ p := by
    have := (mem_Ioc.mp (mem_filter.mp hp).1).1
    exact_mod_cast (show 3 ≤ p by omega)
  have hpos {p : ℕ} (hp : p ∈ S) : 0 < b p := by
    have h : 0 < (p:ℝ)-2 := by linarith only [hp3 hp]
    dsimp [b]; positivity
  have hlocal {p : ℕ} (hp : p ∈ S) :
      (1:ℝ)/p ≤ Real.log (b p) ∧ Real.log (b p) ≤ 1/p + 6/(p:ℝ)^2 := by
    have h := hp3 hp
    have h1 : (0:ℝ) < p := by linarith
    have h2 : 0 < (p:ℝ)-2 := by linarith
    have hinv : (b p)⁻¹ = ((p:ℝ)-2)/((p:ℝ)-1) := by
      have he : b p = ((p:ℝ)-1)/((p:ℝ)-2) := by
        apply (eq_div_iff h2.ne').mpr
        dsimp [b]; field_simp; ring
      rw [he,inv_div]
    constructor
    · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (hpos hp))
      rw [hinv]
      have hh : 0 < (p:ℝ)-1 := by linarith
      rw [show 1 - ((p:ℝ)-2)/((p:ℝ)-1) = 1/((p:ℝ)-1) by
        rw [sub_div' hh.ne']; congr 1; ring]
      exact one_div_le_one_div_of_le hh (by linarith)
    · refine (Real.log_le_sub_one_of_pos (hpos hp)).trans ?_
      dsimp [b]; field_simp; nlinarith only [h]
  have hlo := sum_le_sum (s := S) (fun p hp => (hlocal hp).1)
  have hhi := sum_le_sum (s := S) (fun p hp => (hlocal hp).2)
  simp only [sum_add_distrib,div_eq_mul_inv, ← mul_sum] at hhi
  have htail := (sum_le_sum_of_subset_of_nonneg (filter_subset (fun p => p.Prime ∧ p % 4 = 3) (Ioc m n))
    (fun i _ _ => by positivity : ∀ i ∈ Ioc m n, i ∉ S → 0 ≤ 1/(i:ℝ)^2)).trans (interval_square_tail m n hm hmn)
  have hlog : Real.log (inverseSieveProduct m n) = ∑ p ∈ S, Real.log (b p) :=
    Real.log_prod (fun p hp => (hpos hp).ne')
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmL : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hml : 1/(m:ℝ) ≤ 1/Real.log m := one_div_le_one_div_of_le hmL (by linarith [Real.log_le_sub_one_of_pos hm0])
  have hrest : 0 ≤ 1/(n:ℝ) := by positivity
  have hM' := abs_le.mp (hM m n hm hmn)
  rw [hlog,abs_le]
  change - (K / Real.log m) ≤ (∑ p ∈ S, 1/(p:ℝ)) - _ ∧ _ at hM'
  simp only [div_eq_mul_inv,one_mul] at hhi hlo hM' htail hml hrest ⊢
  have hpos' : 0 ≤ (Real.log m)⁻¹ := inv_nonneg.mpr hmL.le
  constructor <;> linarith only [hM'.1,hM'.2,hlo,hhi,htail,hml,hrest,hpos']

/-- The reciprocal of the cumulative sieve density grows as the square root of log. -/
theorem inert_product_size :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ n : ℕ, 2 ≤ n →
      L * Real.sqrt (Real.log n) ≤ inverseSieveProduct 2 n ∧
      inverseSieveProduct 2 n ≤ U * Real.sqrt (Real.log n) := by
  obtain ⟨C,_,hC⟩ := mertens_inert_product
  let B := Real.log (Real.log 2)/2
  refine ⟨Real.exp (-(C / Real.log 2) - B),Real.exp (C / Real.log 2 - B),
    Real.exp_pos _,Real.exp_pos _,?_⟩
  intro n hn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hpos : 0 < inverseSieveProduct 2 n := by
    apply prod_pos; intro p hp
    have hp2 : (2:ℝ) < p := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1
    positivity
  have h := abs_le.mp (hC 2 n (by decide) hn)
  push_cast at h
  have h1 : -(C / Real.log 2) - B + Real.log (Real.log n)/2 ≤ Real.log (inverseSieveProduct 2 n) := by
    dsimp [B]; linarith only [h.1]
  have h2 : Real.log (inverseSieveProduct 2 n) ≤ C / Real.log 2 - B + Real.log (Real.log n)/2 := by
    dsimp [B]; linarith only [h.2]
  have hlo := Real.exp_le_exp.mpr h1
  have hhi := Real.exp_le_exp.mpr h2
  simpa only [Real.exp_add,Real.exp_half,Real.exp_log hpos,Real.exp_log hlog] using And.intro hlo hhi

end IwaniecShift
