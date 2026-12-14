import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.DyadicQuarter
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeII
namespace KcShift95.Bilinear
open scoped BigOperators
open Finset Classical
open KcShiftP71 KcShiftP71.T2
noncomputable section

def vBox (G : ℕ → ℕ → ℝ) (p q : ℕ) : ℝ :=
  ∑ m ∈ Ioc p (2*p), ∑ n ∈ Ioc q (2*q), G m n

lemma dyadic_decomp (H J M : ℕ) (hM : 1 ≤ M) (hHJ : H ≤ M*2^J)
    (G : ℕ → ℕ → ℝ)
    (hzero : ∀ m n, 1 ≤ m → 1 ≤ n → (H < m ∨ H < n) → G m n = 0) :
    (∑ m ∈ Ioc M H, ∑ n ∈ Ioc M H, G m n) =
      ∑ i ∈ range J, ∑ j ∈ range J, vBox G (M*2^i) (M*2^j) := by
  have hs : Ioc M H ⊆ Ioc M (M*2^J) := Ioc_subset_Ioc_right hHJ
  have e : (∑ m ∈ Ioc M H, ∑ n ∈ Ioc M H, G m n) =
      ∑ m ∈ Ioc M (M*2^J), ∑ n ∈ Ioc M (M*2^J), G m n := by
    rw [sum_subset hs]
    · refine sum_congr rfl fun m hm => ?_
      refine sum_subset hs fun n hn hnm => ?_
      have hm' := mem_Ioc.mp hm
      have hn' := mem_Ioc.mp hn
      exact hzero m n (by omega) (by omega) (Or.inr (by
        by_contra h; exact hnm (mem_Ioc.mpr ⟨hn'.1,by omega⟩)))
    · intro m hm hmn
      have hm' := mem_Ioc.mp hm
      refine sum_eq_zero fun n hn => ?_
      have hn' := mem_Ioc.mp hn
      exact hzero m n (by omega) (by omega) (Or.inl (by
        by_contra h; exact hmn (mem_Ioc.mpr ⟨hm'.1,by omega⟩)))
  rw [e,dyadic_sum M _ J]
  refine sum_congr rfl fun i _ => ?_
  simp only [vBox,dyadic_sum M (G _) J]
  exact sum_comm

lemma vaughan_dyadic (H : ℕ) (z V : ℝ) (M J : ℕ) (hV : 0 ≤ V) (hM : M = ⌊V⌋₊)
    (hM1 : 1 ≤ M) (hHJ : H ≤ M*2^J) (F : ℕ → ℝ)
    (hF : ∀ n, H < n → F n = 0) :
    T3 H z V V F = ∑ i ∈ range J, ∑ j ∈ range J,
      vBox (fun m n => nuz z m*cV V n*Rz z n*F (m*n)) (M*2^i) (M*2^j) := by
  have hf : (Icc 1 H).filter (fun m : ℕ => V < (m:ℝ)) = Ioc M H := by
    ext m
    simp only [mem_filter,mem_Icc,mem_Ioc,hM,← Nat.floor_lt hV]
    constructor
    · rintro ⟨⟨_,hi⟩,hf⟩
      exact ⟨hf,hi⟩
    · rintro ⟨hf,hi⟩
      exact ⟨⟨by omega,hi⟩,hf⟩
  unfold T3
  rw [hf]
  refine dyadic_decomp H J M hM1 hHJ _ (fun m n hm hn hor => ?_)
  rw [hF (m*n),mul_zero]
  exact hor.elim
    (fun h => h.trans_le (Nat.le_mul_of_pos_right _ (by omega)))
    (fun h => h.trans_le (Nat.le_mul_of_pos_left _ (by omega)))

lemma dyadic_sum_abs (J M : ℕ) (x A D : ℝ) (hx : 0 ≤ x) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (G : ℕ → ℕ → ℝ)
    (hG : ∀ i j, i < J → j < J →
      |vBox G (M*2^i) (M*2^j)| ≤ A*
        (if ((M:ℝ)*2^i)*((M:ℝ)*2^j) ≤ x then
          (((M:ℝ)*2^i)*((M:ℝ)*2^j))^((1:ℝ)/4) else 0)+D) :
    |∑ i ∈ range J, ∑ j ∈ range J,vBox G (M*2^i) (M*2^j)| ≤
      A*((J:ℝ)*12*x^((1:ℝ)/4))+(J:ℝ)^2*D := by
  let P := fun i j : ℕ => if ((M:ℝ)*2^i)*((M:ℝ)*2^j) ≤ x then
          (((M:ℝ)*2^i)*((M:ℝ)*2^j))^((1:ℝ)/4) else 0
  calc
    _ ≤ ∑ i ∈ range J, ∑ j ∈ range J, (A*P i j+D) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j hj => hG i j (mem_range.mp hi) (mem_range.mp hj)))
    _ = A*(∑ i ∈ range J, ∑ j ∈ range J,P i j)+(J:ℝ)^2*D := by
      simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (prod_quarter_sum hx (Nat.cast_nonneg M)) hA) _

lemma cutoff_floor (H : ℕ) (hH : 1 ≤ H) (hL : 110 ≤ Real.log (H:ℝ)) :
    (H:ℝ)^((1:ℝ)/11) ≤ (⌊(H:ℝ)^((1:ℝ)/10)⌋₊:ℕ) := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hp : (0:ℝ) < H := by linarith
  have h11 : 1 ≤ (H:ℝ)^((1:ℝ)/11) := Real.one_le_rpow hh (by norm_num)
  have h110 : 2 ≤ (H:ℝ)^((1:ℝ)/110) := by
    rw [Real.rpow_def_of_pos hp]
    have := Real.add_one_le_exp (Real.log (H:ℝ)*(1/110))
    linarith
  have hF := Nat.sub_one_lt_floor ((H:ℝ)^((1:ℝ)/10))
  have e : (H:ℝ)^((1:ℝ)/10) = (H:ℝ)^((1:ℝ)/11)*(H:ℝ)^((1:ℝ)/110) := by
    rw [← Real.rpow_add hp]; norm_num
  linarith [mul_le_mul_of_nonneg_left h110 (zero_le_one.trans h11),e]

end
end KcShift95.Bilinear
