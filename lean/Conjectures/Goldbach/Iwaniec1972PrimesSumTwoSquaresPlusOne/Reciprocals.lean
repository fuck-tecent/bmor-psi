import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Mertens

open Finset Real
namespace IwaniecShift

private lemma log_div_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)/y ≤ Real.log y - Real.log x ∧ Real.log y - Real.log x ≤ (y-x)/x := by
  rw [← Real.log_div hy.ne' hx.ne']
  constructor
  · apply le_trans _ (Real.one_sub_inv_le_log_of_pos (div_pos hy hx))
    rw [inv_div]; field_simp; linarith
  · apply (Real.log_le_sub_one_of_pos (div_pos hy hx)).trans
    field_simp; linarith

/-- Partial summation on a prime interval. The constant in the error does not
depend on either endpoint. -/
theorem mertens_reciprocal_mod_four {a : ℕ} (ha : a = 1 ∨ a = 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      |(∑ p ∈ (Ioc m n).filter (fun p => p.Prime ∧ p % 4 = a), (1:ℝ)/p)
        - (Real.log (Real.log n) - Real.log (Real.log m))/2| ≤ C / Real.log m := by
  obtain ⟨K,hK,h⟩ := mertens_log_mod_four ha
  let P (p : ℕ) := p.Prime ∧ p % 4 = a
  let E (n : ℕ) := (∑ p ∈ (Icc 2 n).filter P, Real.log p / p) - Real.log n / 2
  let w (n : ℕ) := (Real.log n)⁻¹
  have herr (n : ℕ) (hn : 2 ≤ n) : |E n| ≤ K := h n (by omega)
  have hw (n : ℕ) (hn : 2 ≤ n) : 0 < w n :=
    inv_pos.mpr (Real.log_pos (by exact_mod_cast (show 1<n by omega)))
  have hstep (n : ℕ) (hn : 2 ≤ n) :
      let v := if P (n+1) then (1:ℝ)/(n+1:ℕ) else 0
      |v - (Real.log (Real.log (n+1:ℕ)) - Real.log (Real.log n))/2 -
        (w (n+1)*E (n+1)-w n*E n)| ≤ (K+1)*(w n-w (n+1)) := by
    dsimp only
    let x := Real.log n
    let y := Real.log (n+1:ℕ)
    have hx : 0 < x := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    have hnr : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hxy : x ≤ y := Real.log_le_log hnr (by exact_mod_cast Nat.le_succ n)
    have hy := hx.trans_le hxy
    have hdiff : y-x ≤ 1 := by
      apply (log_div_bounds hnr (by positivity : (0:ℝ)<(n+1:ℕ))).2.trans
      rw [Nat.cast_add_one]; apply (div_le_iff₀ hnr).mpr
      linarith [show (2:ℝ) ≤ n by exact_mod_cast hn]
    have hww : 0 ≤ w n - w (n+1) := sub_nonneg.mpr (inv_anti₀ hx hxy)
    have he : E (n+1)-E n =
        (if P (n+1) then Real.log (n+1:ℕ)/(n+1:ℕ) else 0) - (y-x)/2 := by
      dsimp only [E]; simp only [sum_filter]
      rw [← insert_Icc_right_eq_Icc_add_one (by omega : 2 ≤ n+1), sum_insert (by simp)]
      dsimp [x,y]; ring
    have hv : (if P (n+1) then (1:ℝ)/(n+1:ℕ) else 0) =
        w (n+1)*((E (n+1)-E n)+(y-x)/2) := by
      rw [he,sub_add_cancel]; change _ = y⁻¹ * (if P (n+1) then y / _ else 0)
      split_ifs <;> simp [hy.ne', ← mul_div_assoc]
    have hb := log_div_bounds hx hy
    have hrem : |(y-x)/y - (Real.log y-Real.log x)| ≤ w n-w (n+1) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hb.1)]
      calc _ ≤ (y-x)*(w n-w (n+1)) := by
             change _ ≤ (y-x)*(x⁻¹-y⁻¹)
             have hb2 := hb.2
             rw [div_eq_mul_inv] at hb2
             rw [div_eq_mul_inv, mul_sub]
             linarith only [hb2]
           _ ≤ _ := (mul_le_mul_of_nonneg_right hdiff hww).trans_eq (one_mul _)
    rw [hv]
    have hid : w (n+1)*((E (n+1)-E n)+(y-x)/2) -
        (Real.log y-Real.log x)/2 - (w (n+1)*E (n+1)-w n*E n) =
        (w n-w (n+1))*E n + ((y-x)/y - (Real.log y-Real.log x))/2 := by
      change y⁻¹*_ - _ - (y⁻¹*_-_) = _; ring
    rw [hid]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_of_nonneg hww, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [hrem,hww,mul_le_mul_of_nonneg_left (herr n hn) hww]
  refine ⟨3*K+1, by positivity, ?_⟩
  intro m n hm hmn
  let S (j : ℕ) := ∑ p ∈ (Ioc m j).filter P, (1:ℝ)/p
  let F (j : ℕ) := S j - (Real.log (Real.log j)-Real.log (Real.log m))/2 -
    (w j*E j-w m*E m)
  have hf : |F n| ≤ (K+1)*(w m-w n) := by
    induction n, hmn using Nat.le_induction with
    | base => simp [F,S,Ioc_eq_empty_of_le (le_refl m)]
    | succ n hmn ih =>
      have hs : S (n+1) = S n + (if P (n+1) then (1:ℝ)/(n+1:ℕ) else 0) := by
        simp only [S,sum_filter,sum_Ioc_succ_top hmn]
      have heq : F (n+1) = F n + ((if P (n+1) then (1:ℝ)/(n+1:ℕ) else 0) -
          (Real.log (Real.log (n+1:ℕ)) - Real.log (Real.log n))/2 -
          (w (n+1)*E (n+1)-w n*E n)) := by dsimp only [F]; rw [hs]; ring
      rw [heq]
      exact (abs_add_le ..).trans ((add_le_add ih (hstep n (hm.trans hmn))).trans_eq (by ring))
  have hd (j : ℕ) (hj : 2 ≤ j) : |w j*E j| ≤ w j*K := by
    rw [abs_mul, abs_of_pos (hw j hj)]; exact mul_le_mul_of_nonneg_left (herr _ hj) (hw _ hj).le
  have hmain := (abs_sub (w n*E n) (w m*E m)).trans (add_le_add (hd n (hm.trans hmn)) (hd m hm))
  change |S n - _| ≤ _
  rw [show S n - (Real.log (Real.log n) - Real.log (Real.log m))/2 =
        F n + (w n*E n-w m*E m) by dsimp [F]; ring]
  apply (abs_add_le ..).trans ((add_le_add hf hmain).trans ?_)
  change _ ≤ (3*K+1)*w m
  nlinarith only [hw _ (hm.trans hmn),mul_pos hK (hw _ hm)]

end IwaniecShift
