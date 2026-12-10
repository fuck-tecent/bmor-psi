import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleQuadrantNormalized
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleFrobeniusMatrix
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleTupleBudget

namespace LiouvilleFixedQuadrant
open Polynomial Finset LiouvilleTail LiouvilleSquare LiouvilleAffine
open LiouvilleFrobeniusMatrix LiouvilleTupleBudget LiouvilleCorrelation
open scoped Classical

/-- A fixed-shift correlation is bounded by the common exceptional row-column rectangle,
plus inverse-square errors. The row/Gram hypotheses concern one divisor tuple at a time.
Use `evenCoords` or `oddCoords` for the two Frobenius parametrizations. -/
theorem bound_of_coordinates {K α β : Type*} [Field K] [Fintype K]
    [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] [DecidableEq α] [DecidableEq β]
    {n L : ℕ} (hn : 2 ≤ n) (h : Fin L → K[X]) (hh : ∀ i, (h i).natDegree < n)
    (e : (Fin n → K) ≃ α × β) (F : α → β → K[X]) (hf : ∀ c, F (e c).1 (e c).2 = P n c)
    (er : Finset α) (ec : Finset β) (R G : ℝ) (hR : 0 ≤ R) (hG : 0 ≤ G)
    (hrow : ∀ d ∈ divisorTuples K L (cutoff (Fintype.card K) n), ∀ x ∈ univ \ er,
      |∑ y, (masked h d (F x y) : ℝ)| ≤ (Fintype.card β : ℝ) * (R/(n:ℝ)^(2*L+2)))
    (henergy : ∀ d ∈ divisorTuples K L (cutoff (Fintype.card K) n),
      (∑ x, (∑ y ∈ univ \ ec, (masked h d (F x y) : ℝ))^2) ≤
      (Fintype.card α : ℝ) * ((Fintype.card β : ℝ)*(G/(n:ℝ)^(2*L+2)))^2) :
    |weightedSum h (fun _ : Fin n → K => 1) lambda| / (Fintype.card K : ℝ)^n ≤
      ((er.card : ℝ)/Fintype.card α)*((ec.card : ℝ)/Fintype.card β) +
      ((Fintype.card K : ℝ)^(3*L)*(R+G)+L)/(n:ℝ)^2 := by
  classical
  let B := cutoff (Fintype.card K) n
  let T := divisorTuples K L B
  let W (d : Fin L → K[X]) (x : α) (y : β) : ℝ := masked h d (F x y)
  have hsize : (T.card : ℝ) ≤ (Fintype.card K : ℝ)^(3*L)*(n:ℝ)^(2*L) := by
    exact_mod_cast card_short_tuples hn T (fun d hd i =>
      (mem_shortSet.mp (Fintype.mem_piFinset.mp hd i)).2)
  have hm (x : α) (y : β) (i : Fin L) : (F x y + h i).Monic := by
    obtain ⟨c,hc⟩ := e.surjective (x,y)
    have hmon := (P_add_monic_degree n c (h i) (hh i)).1
    rwa [← hf c, hc] at hmon
  have hbound := LiouvilleQuadrant.normalized univ univ er ec (subset_univ _) (subset_univ _)
    univ_nonempty univ_nonempty T W n (by omega) (2*L) ((Fintype.card K:ℝ)^(3*L)) R G hR hG hsize
    (fun x _ y _ => abs_sum_masked h (hm x y) B) (by simpa only [card_univ] using hrow)
    (by simpa only [card_univ] using henergy)
  simp only [card_univ] at hbound
  have hsum : weightedSum h (fun _ : Fin n → K => 1) (truncated B) = ∑ x, ∑ y, ∑ d ∈ T, W d x y := by
    simp only [weightedSum, one_mul]
    let f (p : α × β) := ∑ d ∈ T, W d p.1 p.2
    calc
      _ = ∑ p, f p := by
        apply Fintype.sum_equiv e
        intro c
        simpa only [f,T,W,hf] using (sum_masked h (F := F (e c).1 (e c).2) (hm _ _) B).symm
      _ = _ := Fintype.sum_prod_type f
  have hcard : (Fintype.card K : ℝ)^n = (Fintype.card α : ℝ)*Fintype.card β := by
    exact_mod_cast (by simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod] using
      Fintype.card_congr e : Fintype.card K^n = Fintype.card α*Fintype.card β)
  have htr := tail (by omega : 0<n) h hh (fun _ : Fin n → K => (1:ℝ)) (fun _ => by norm_num)
  have hlow : |weightedSum h (fun _ : Fin n → K => 1) (truncated B)| / (Fintype.card K:ℝ)^n ≤ _ :=
    (by rw [hsum,hcard]; exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity) :
      _ ≤ (∑ x, |∑ y, ∑ d ∈ T, W d x y|)/((Fintype.card α:ℝ)*Fintype.card β)) |>.trans hbound
  calc
    _ ≤ (|weightedSum h (fun _ : Fin n → K => 1) lambda - weightedSum h (fun _ : Fin n → K => 1) (truncated B)| +
        |weightedSum h (fun _ : Fin n → K => 1) (truncated B)|) / (Fintype.card K:ℝ)^n := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [sub_add_cancel] using (abs_add_le
        (weightedSum h (fun _ : Fin n → K => 1) lambda - weightedSum h (fun _ : Fin n → K => 1) (truncated B))
        (weightedSum h (fun _ : Fin n → K => 1) (truncated B)))
    _ ≤ (L:ℝ)/(n:ℝ)^2 + _ := by rw [add_div]; exact add_le_add htr hlow
    _ = _ := by ring

end LiouvilleFixedQuadrant
