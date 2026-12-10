import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.EulerFactor

open Finset Real
namespace IwaniecShift

noncomputable def primeDensity (p : ℕ) : ℝ :=
  if p.Prime ∧ p % 4 = 3 then 1/((p:ℝ)-1) else 0

private noncomputable def H (n : ℕ) : ℝ := Real.log (Real.log n)/2

private theorem interval_error : ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
    |(∑ p ∈ Ioc m n, primeDensity p) - (H n - H m)| ≤ C/Real.log m := by
  obtain ⟨A,hA,hL⟩ := mertens_reciprocal_mod_four (a:=3) (Or.inr rfl)
  obtain ⟨B,hB,hU⟩ := mertens_inert_product
  refine ⟨A+B,by positivity,?_⟩
  intro m n hm hmn
  have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  let S := (Ioc m n).filter (fun p => p.Prime ∧ p % 4 = 3)
  have h3 (p : ℕ) (hp : p ∈ S) : (3:ℝ) ≤ p := by
    have := (mem_Ioc.mp (mem_filter.mp hp).1).1
    exact_mod_cast (show 3 ≤ p by omega)
  have hsum : (∑ p ∈ Ioc m n, primeDensity p) = ∑ p ∈ S, 1/((p:ℝ)-1) := by
    rw [Finset.sum_filter]; rfl
  have hlow : (∑ p ∈ S, (1:ℝ)/p) ≤ ∑ p ∈ S, 1/((p:ℝ)-1) :=
    sum_le_sum fun p hp => one_div_le_one_div_of_le (by linarith [h3 p hp]) (by linarith)
  have hupp : (∑ p ∈ S, 1/((p:ℝ)-1)) ≤ Real.log (inverseSieveProduct m n) := by
    unfold inverseSieveProduct
    rw [Real.log_prod (fun p hp => by
      have hpp : 0 < (p:ℝ)-2 := by linarith [h3 p hp];
      exact (by positivity : 0 < 1+(1:ℝ)/((p:ℝ)-2)).ne')]
    apply sum_le_sum
    intro p hp
    have hh := h3 p hp
    have hd : 0 < (p:ℝ)-2 := by linarith
    have hh' : 0 < 1+(1:ℝ)/((p:ℝ)-2) := by positivity
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos hh')
    apply le_of_eq
    rw [show 1+(1:ℝ)/((p:ℝ)-2) = ((p:ℝ)-1)/((p:ℝ)-2) by field_simp; ring,inv_div]
    field_simp [show (p:ℝ)-1 ≠ 0 by linarith]
    ring
  have h1 := (abs_le.mp (hL m n hm hmn)).1
  have h2 := (abs_le.mp (hU m n hm hmn)).2
  change -_ ≤ (∑ p ∈ S, (1:ℝ)/p) - _ at h1
  rw [hsum,abs_le,add_div]
  dsimp only [H]
  constructor <;> linarith [div_pos hA hlog,div_pos hB hlog]

/-- Uniform Abel estimate for increasing nonnegative test functions on a prime interval. -/
theorem mertens_weighted : ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
    ∀ f : ℕ → ℝ, (∀ k ∈ Icc m n, 0 ≤ f k) → MonotoneOn f (Set.Icc m n) →
    |∑ k ∈ Ioc m n, f k * (primeDensity k -
      (Real.log (Real.log k) - Real.log (Real.log (k-1:ℕ)))/2)| ≤
      C / Real.log m * f n := by
  obtain ⟨B,hB,hE⟩ := interval_error
  refine ⟨2*B,by positivity,?_⟩
  intro m n hm hmn f hpos hmono
  let g (p : ℕ) := primeDensity p - (H p - H (p-1))
  let E (k : ℕ) := (∑ p ∈ Ioc m k, primeDensity p) - (H k - H m)
  let L := B/Real.log m
  have herr (k : ℕ) (hk : m ≤ k) : |E k| ≤ L := hE m k hm hk
  have he (k : ℕ) (hk : m ≤ k) : E (k+1) = E k + g (k+1) := by
    simp only [E,g,show k+1-1=k by omega,sum_Ioc_succ_top hk]; ring
  have haux (k : ℕ) (hk : m ≤ k) (hkn : k ≤ n) :
      |(∑ p ∈ Ioc m k, f p*g p) - f k*E k| ≤ (f k-f m)*L := by
    induction k,hk using Nat.le_induction with
    | base => simp [E,Ioc_eq_empty_of_le (le_refl m)]
    | succ k hk ih =>
      have hfk : f k ≤ f (k+1) := hmono ⟨hk,by omega⟩ ⟨by omega,hkn⟩ (by omega)
      rw [sum_Ioc_succ_top hk,he k hk]
      have eq : (∑ p ∈ Ioc m k, f p*g p) + f (k+1)*g (k+1) - f (k+1)*(E k+g (k+1)) =
          ((∑ p ∈ Ioc m k, f p*g p) - f k*E k) + (f k-f (k+1))*E k := by ring
      rw [eq]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr hfk)]
      nlinarith only [ih (by omega),mul_le_mul_of_nonneg_left (herr k hk) (sub_nonneg.mpr hfk)]
  have hm0 := hpos m (mem_Icc.mpr ⟨le_rfl,hmn⟩)
  have hn0 := hpos n (mem_Icc.mpr ⟨hmn,le_rfl⟩)
  have hL0 : 0 ≤ L := div_nonneg hB.le (Real.log_natCast_nonneg m)
  have hsum : (∑ k ∈ Ioc m n, f k * (primeDensity k -
      (Real.log (Real.log k)-Real.log (Real.log (k-1:ℕ)))/2)) = ∑ k ∈ Ioc m n, f k*g k := by
    apply sum_congr rfl; intro k _; dsimp [g,H]; ring
  rw [hsum]
  have habs := abs_add_le ((∑ k ∈ Ioc m n, f k*g k)-f n*E n) (f n*E n)
  rw [sub_add_cancel,abs_mul,abs_of_nonneg hn0] at habs
  have hh := mul_le_mul_of_nonneg_left (herr n hmn) hn0
  dsimp only [L] at *
  rw [mul_div_assoc]
  nlinarith only [habs,haux n hmn le_rfl,hh,mul_nonneg hm0 hL0]

end IwaniecShift
