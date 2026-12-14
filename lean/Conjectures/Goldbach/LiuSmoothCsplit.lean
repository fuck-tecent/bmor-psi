import Mathlib

namespace LiuSmoothCsplitAux

theorem zero_large (W : ℝ → ℂ) (hW : HasCompactSupport W) :
    ∃ B : ℝ, ∀ y : ℝ, B < y →
      (∫ u in (0:ℝ)..y, W u * star (W (y-u))) = 0 ∧
      (∫ u in Set.Ioi (0:ℝ), W (u+y) * star (W u)) = 0 := by
  have hc : IsCompact (tsupport W) := hW
  obtain ⟨M, hM⟩ := hc.bddAbove
  have hz (x : ℝ) (hx : M < x) : W x = 0 := by
    by_contra hn
    exact (not_le_of_gt hx) (hM (subset_tsupport W hn))
  refine ⟨max (M + M) M, ?_⟩
  intro y hy
  obtain ⟨hyD, hyJ⟩ := max_lt_iff.mp hy
  constructor
  · have hd (u : ℝ) : W u * star (W (y-u)) = 0 := by
      rcases le_or_gt u M with hu | hu
      · rw [hz (y-u) (by linarith), star_zero, mul_zero]
      · rw [hz u hu, zero_mul]
    simp only [hd]
    simp
  · apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    change 0 < u at hu
    rw [hz (u+y) (by linarith), zero_mul]

theorem split_sum (S : ℕ → ℝ) (J : ℕ → ℝ) (D : ℕ → ℂ)
    (h : ∃ M : ℕ, ∀ k ≥ M, D k = 0 ∧ J k = 0) :
    (∑' k : ℕ, if k=0 then (0:ℂ) else (S k:ℂ)*(2*(J k:ℂ)-D k)) =
      2*((∑' k : ℕ, if k=0 then (0:ℝ) else S k*J k : ℝ):ℂ) -
      (∑' k : ℕ, if k=0 then (0:ℂ) else (S k:ℂ)*D k) := by
  obtain ⟨M, hM⟩ := h
  have hz (k : ℕ) (hk : k ∉ Finset.range M) := hM k (Nat.le_of_not_lt (mt Finset.mem_range.mpr hk))
  rw [tsum_eq_sum (s := Finset.range M) (by
        intro k hk
        simp [(hz k hk).1, (hz k hk).2]),
      tsum_eq_sum (s := Finset.range M) (by
        intro k hk
        simp [(hz k hk).2]),
      tsum_eq_sum (s := Finset.range M) (by
        intro k hk
        simp [(hz k hk).1]),
      Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  by_cases hk : k = 0
  · simp [hk]
  · simp only [ite_eq_right hk, Complex.ofReal_mul]
    ring

end LiuSmoothCsplitAux

theorem Conjectures.Goldbach.LiuSmoothCsplit : (by
  classical
  exact
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let B := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else R W X (k*n)
    let U := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else (S (k*n):ℂ)*D W (k*n/X)
    let T := fun (W : ℝ → ℂ) (X : ℝ) (n : ℕ) => ∑' k : ℕ, if k=0 then (0:ℝ) else S (k*n)*(J W (k*n/X)).re
    let H := fun (W : ℝ → ℂ) (X : ℝ) (N : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else
      (S (k*N):ℂ)*(2*((J W (k*N/X)).re:ℂ)-D W (k*N/X))
    ∀ W, Good W → ∀ X : ℝ, 0<X → ∀ n : ℕ, 0<n → H W X n=2*(T W X n:ℂ)-U W X n) := by
  intro twin S V R Good Small D J B U T H W hW X hX n hn
  refine LiuSmoothCsplitAux.split_sum (fun k => S (k*n)) (fun k => (J W ((k:ℝ)*n/X)).re)
    (fun k => D W ((k:ℝ)*n/X)) ?_
  obtain ⟨Y,hY⟩ := LiuSmoothCsplitAux.zero_large W hW.2.1
  obtain ⟨M,hM⟩ := exists_nat_gt (Y*X)
  refine ⟨M,?_⟩
  intro k hk
  have hkn : (M:ℝ) ≤ (k:ℝ)*n := by exact_mod_cast hk.trans (Nat.le_mul_of_pos_right k hn)
  obtain ⟨hd,hj⟩ := hY ((k:ℝ)*n/X) ((lt_div_iff₀ hX).mpr (hM.trans_le hkn))
  exact ⟨hd, by change (J W ((k:ℝ)*n/X)).re = 0; unfold J; rw [hj]; rfl⟩
