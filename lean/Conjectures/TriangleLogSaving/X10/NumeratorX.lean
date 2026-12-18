import Conjectures.TriangleLogSaving.X10.MassX

noncomputable section
namespace X10.Intp
open Finset Polynomial
open scoped Classical

lemma split_symm {α : Type} [CommMonoid α] (q : ℕ) (f : ℕ → α) :
    (∏ j ∈ range (2*q+1), f j) =
    f q * ∏ i ∈ range q, f (q-1-i)*f (q+1+i) := by
  rw [show 2*q+1=q+1+q by omega,prod_range_add,prod_range_succ,
    prod_mul_distrib,prod_range_reflect,mul_comm _ (f q),mul_assoc]
 
lemma erase_all {α : Type} [CommMonoid α] (q k : ℕ) (f : ℕ → α) (hk : k ≤ 2*q) :
    (∏ j ∈ (range (2*q+1)).erase k, f j) =
      ∏ j ∈ range (2*q+1), if j = k then 1 else f j := by
  have hi := mem_range.mpr (Nat.lt_succ_of_le hk)
  rw [← prod_erase_mul _ _ hi]
  simp only [ite_true,mul_one]
  exact prod_congr rfl (fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm)

def fac (q k j : ℕ) : ℝ[X] := if j = k then 1 else X - C ((j:ℝ)-q)

lemma fac_full (q k i : ℕ) (hi : i < q) (hl : q-1-i ≠ k) (hr : q+1+i ≠ k)
    (u : ℝ) (hu : 0 ≤ u) :
    mass u (fac q k (q-1-i)*fac q k (q+1+i)) ≤ u^2 + ((i:ℝ)+1)^2 := by
  have h : ((q-1-i:ℕ):ℝ) - q = -((i:ℝ)+1) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega),Nat.cast_one]; ring
  have h' : ((q+1+i:ℕ):ℝ) - q = ((i:ℝ)+1) := by push_cast; ring
  rw [fac,fac,ite_eq_right hl,ite_eq_right hr,h,h',map_neg,sub_neg_eq_add,
    show (X+C ((i:ℝ)+1))*(X-C ((i:ℝ)+1))=X^2-C (((i:ℝ)+1)^2) by
      rw [map_pow];ring]
  exact (mass_sub hu _ _).trans_eq (by rw [mass_Xpow,mass_C,abs_of_nonneg (by positivity)])

lemma fac_miss (q k i : ℕ) (hi : i < q) (hk : q ≠ k)
    (h : q-1-i = k ∨ q+1+i = k) (u : ℝ) (hu : 0 ≤ u) :
    mass u (fac q k q*(fac q k (q-1-i)*fac q k (q+1+i))) ≤
      2*(u^2 + ((i:ℝ)+1)^2) := by
  have hk' : fac q k q = X := by simp [fac,hk]
  have h' : mass u (fac q k (q-1-i)*fac q k (q+1+i)) ≤ u+((i:ℝ)+1) := by
    rcases h with h|h
    · have hj : q+1+i ≠ k := by omega
      have he : ((q+1+i:ℕ):ℝ) - q = ((i:ℝ)+1) := by push_cast; ring
      rw [fac,fac,ite_eq_left h,ite_eq_right hj,one_mul,he]
      exact (mass_sub hu _ _).trans_eq (by rw [mass_X,mass_C,abs_of_nonneg (by positivity)])
    · have hj : q-1-i ≠ k := by omega
      have he : ((q-1-i:ℕ):ℝ) - q = -((i:ℝ)+1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega),Nat.cast_one]; ring
      rw [fac,fac,ite_eq_left h,ite_eq_right hj,mul_one,he]
      exact (mass_sub hu _ _).trans_eq (by rw [mass_X,mass_C,abs_neg,abs_of_nonneg (by positivity)])
  rw [hk']
  refine (mass_mul hu _ _).trans ?_
  rw [mass_X]
  exact (mul_le_mul_of_nonneg_left h' hu).trans (by nlinarith [sq_nonneg (u-(i:ℝ)-1)])

lemma numerator (q k : ℕ) (hk : k ≤ 2*q) (u : ℝ) (hu : 0 ≤ u) :
    mass u (∏ j ∈ (range (2*q+1)).erase k, (X - C ((j:ℝ)-q))) ≤
      2 * ∏ i ∈ range q, (u^2 + ((i:ℝ)+1)^2) := by
  rw [erase_all q k _ hk,split_symm]
  let f := fun i => fac q k (q-1-i)*fac q k (q+1+i)
  let g := fun i : ℕ => u^2 + ((i:ℝ)+1)^2
  change mass u (fac q k q * ∏ i ∈ range q, f i) ≤ 2 * ∏ i ∈ range q, g i
  by_cases hq : q = k
  · have h0 : fac q k q = 1 := by simp [fac,hq]
    rw [h0,one_mul]
    refine (mass_prod hu _ _).trans ((prod_le_prod₀ (g := g) (fun i _ => mass_nonneg hu _) ?_).trans ?_)
    · exact fun i hi => fac_full q k i (mem_range.mp hi) (by have := mem_range.mp hi;omega)
        (by omega) u hu
    · exact le_mul_of_one_le_left (prod_nonneg (fun i _ => by unfold g; positivity))
        (by norm_num)
  obtain ⟨a,ha,ha'⟩ : ∃ a < q, q-1-a = k ∨ q+1+a = k := by
    by_cases h : q<k
    · exact ⟨k-q-1,by omega,Or.inr (by omega)⟩
    · exact ⟨q-k-1,by omega,Or.inl (by omega)⟩
  have ha0 := mem_range.mpr ha
  rw [← mul_prod_erase _ f ha0,← mul_prod_erase _ g ha0,← mul_assoc (fac q k q) (f a),← mul_assoc (2:ℝ) (g a)]
  refine (mass_mul hu _ _).trans (mul_le_mul (fac_miss q k a ha hq ha' u hu)
    ((mass_prod hu _ _).trans (prod_le_prod₀ (fun i _ => mass_nonneg hu _) ?_))
    (mass_nonneg hu _) (by unfold g; positivity))
  intro i hi
  obtain ⟨hi,hi'⟩ := mem_erase.mp hi
  rw [mem_range] at hi'
  exact fac_full q k i hi' (by omega) (by omega) u hu

end X10.Intp
end
