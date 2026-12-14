import Mathlib
open Finset

namespace BlockDeficit

theorem centered {m : ℕ} (w d : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) (hn : (∑ j,w j)=1)
    (hd : (∑ j,w j*d j)=0) (A : Finset (Fin m)) :
    let p := ∑ j ∈ A,w j
    (∑ j ∈ A,w j*d j)^2 ≤ p*(1-p)*(∑ j,w j*d j^2) := by
  intro p
  let f := fun j => Real.sqrt (w j) * ((if j ∈ A then 1 else 0) - p)
  let g := fun j => Real.sqrt (w j) * d j
  have he (j) : f j * g j = (if j ∈ A then w j*d j else 0) - p*(w j*d j) := by
    unfold f g
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (hw j)]
    split <;> ring
  have hf (j) : f j^2 = (1-2*p)*(if j ∈ A then w j else 0)+p^2*w j := by
    unfold f
    rw [mul_pow,Real.sq_sqrt (hw j)]
    split <;> ring
  have hg (j) : g j^2 = w j*d j^2 := by
    unfold g
    rw [mul_pow,Real.sq_sqrt (hw j)]
  have h := sum_mul_sq_le_sq_mul_sq univ f g
  simp only [he,hf,hg,sum_sub_distrib,sum_add_distrib,← mul_sum,hd,hn,mul_zero,sub_zero,
    ← sum_filter,filter_mem_eq_inter,univ_inter] at h
  have hq : (1-2*p)*p + p^2*1 = p*(1-p) := by ring
  rw [← hq]
  exact h

theorem cantelli {p v t q : ℝ} (hp : 0 ≤ p) (hv : 0 ≤ v) (ht : 0 < t)
    (he : q^2 ≤ p*(1-p)*v) (hd : q ≤ -(p*t)) : p ≤ v/(v+t^2) := by
  apply (le_div_iff₀ (show 0 < v+t^2 by positivity)).mpr
  rcases hp.eq_or_lt with h|h
  · rw [← h,zero_mul];exact hv
  apply (mul_le_mul_iff_right₀ h).mp
  have hh := pow_le_pow_left₀ (show 0 ≤ p*t by positivity) (show p*t ≤ -q by linarith) 2
  linarith only [he,hh]

end BlockDeficit

theorem Conjectures.Goldbach.FixedEvenIndependentBlockDeficitAndSelection : by
  classical
  exact ∀ (n m : ℕ) (w Y : Fin n → Fin m → ℝ) (t : Fin n → ℝ) (D : ℝ),
    1 ≤ n → 1 ≤ m → 0 < D →
    (∀ i j, 0 ≤ w i j ∧ 0 ≤ Y i j) →
    (∀ i, (∑ j, w i j) = 1) → (∀ i, 0 < t i) →
    let a := fun i => ∑ j, w i j * Y i j
    let v := fun i => ∑ j, w i j * (Y i j - a i)^2
    let b := fun i => v i / (v i + (t i)^2)
    let S := (Finset.univ : Finset (Fin n)).powerset.filter
      (fun I => D ≤ (∑ i, t i) + ∑ i ∈ I, max 0 (a i - t i))
    let T := (Finset.univ : Finset (Fin n → Fin m)).filter
      (fun x => D ≤ ∑ i, (a i - Y i (x i)))
    (∀ (i : Fin n) (A : Finset (Fin m)),
      let p := ∑ j ∈ A, w i j
      (∑ j ∈ A, w i j * (Y i j - a i))^2 ≤ p * (1-p) * v i) ∧
    (∑ x ∈ T, ∏ i, w i (x i)) ≤ ∑ I ∈ S, ∏ i ∈ I, b i := by
  classical
  intro n m w Y t D _ _ _ hw hn ht a v b S T
  have h (i : Fin n) (A : Finset (Fin m)) :
      (∑ j ∈ A, w i j * (Y i j - a i))^2 ≤
       (∑ j ∈ A,w i j)*(1-(∑ j ∈ A,w i j))*v i := by
    apply BlockDeficit.centered (w i) (fun j => Y i j - a i) (fun j => (hw i j).1) (hn i) _ A
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hn,one_mul,a,sub_self]
  refine ⟨h,?_⟩
  let A := fun i => univ.filter fun j => t i ≤ a i - Y i j
  have hc (i) : (∑ j ∈ A i,w i j) ≤ b i := by
    apply BlockDeficit.cantelli (sum_nonneg fun j _ => (hw i j).1)
      (sum_nonneg fun j _ => mul_nonneg (hw i j).1 (sq_nonneg _)) (ht i) (h i (A i))
    rw [sum_mul,← sum_neg_distrib]
    refine sum_le_sum fun j hj => ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith only [(mem_filter.mp hj).2]) (hw i j).1
  let L := fun (I : Finset (Fin n)) (i : Fin n) (j : Fin m) =>
    if i ∈ I then (if j ∈ A i then w i j else 0) else w i j
  have hl (I i j) : 0 ≤ L I i j := by unfold L;split_ifs <;> first | exact (hw i j).1 | exact le_rfl
  have mass (I) : (∑ x : Fin n → Fin m, ∏ i, L I i (x i)) ≤ ∏ i ∈ I, b i := by
    rw [← Fintype.prod_sum]
    have hi : (∏ i ∈ I,b i) = ∏ i, if i ∈ I then b i else 1 := by
      rw [← prod_filter,filter_mem_eq_inter,univ_inter]
    rw [hi]
    apply prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => hl I i j)
    intro i _
    by_cases hi : i ∈ I
    · simpa only [L,hi,ite_true,← sum_filter,filter_mem_eq_inter,univ_inter] using hc i
    · simp [L,hi,hn]
  have pos (x : Fin n → Fin m) (I) : 0 ≤ ∏ i, L I i (x i) :=
    prod_nonneg fun i _ => hl _ _ _
  have main (x) (hx : x ∈ T) : (∏ i,w i (x i)) ≤ ∑ I ∈ S, ∏ i, L I i (x i) := by
    let I := univ.filter fun i => x i ∈ A i
    have hi : I ∈ S := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),le_trans (mem_filter.mp hx).2 ?_⟩
      unfold I
      rw [sum_filter,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      split
      · linarith only [(hw i (x i)).2,le_max_right (0:ℝ) (a i-t i)]
      · rename_i hh
        have hn : ¬ t i ≤ a i - Y i (x i) := fun he => hh (mem_filter.mpr ⟨mem_univ _,he⟩)
        linarith
    apply le_trans _ (single_le_sum (fun I _ => pos x I) hi)
    exact le_of_eq (prod_congr rfl fun i _ => by by_cases hm : x i ∈ A i <;> simp [L,I,hm])
  calc
    _ ≤ ∑ x ∈ T, ∑ I ∈ S, ∏ i,L I i (x i) := sum_le_sum main
    _ ≤ ∑ x : Fin n → Fin m, ∑ I ∈ S, ∏ i,L I i (x i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun x _ _ => sum_nonneg fun I _ => pos x I)
    _ ≤ _ := by rw [sum_comm]; exact sum_le_sum fun I _ => mass I
