import Mathlib

open Finset
namespace WangLatticeTail

private theorem reciprocal (A B : ℕ) (ha : 0 < A) :
    ∑ m ∈ Ico A B, 1/(m:ℝ)^2 ≤ 2/(A:ℝ) := by
  by_cases hab : A ≤ B
  · have h : (∑ m ∈ Ico A B, 1/(m:ℝ)^2) ≤ 2/(A:ℝ)-2/(B:ℝ) := by
      induction B, hab using Nat.le_induction with
      | base => simp
      | succ B hab ih =>
        rw [sum_Ico_succ_top hab]
        have hp : (0:ℝ) < B := by exact_mod_cast ha.trans_le hab
        have h1 : (1:ℝ) ≤ B := by exact_mod_cast ha.trans_le hab
        have hstep : 1/(B:ℝ)^2 ≤ 2/(B:ℝ)-2/((B:ℝ)+1) := by
          field_simp
          nlinarith
        push_cast
        linarith
    exact h.trans (sub_le_self _ (by positivity))
  · simp [Finset.Ico_eq_empty_of_le (by omega : B ≤ A),show 0 ≤ 2/(A:ℝ) by positivity]

private theorem invSquares (T : Finset ℕ) (hT : ∀ j ∈ T, 1 ≤ j) :
    (∑ j ∈ T, 1/(j:ℝ)^2) ≤ 2 := by
  let B := T.sup id + 1
  have hs : T ⊆ Ico 1 B := by
    intro j hj
    exact mem_Ico.mpr ⟨hT j hj,Nat.lt_succ_of_le (Finset.le_sup (f:=id) hj)⟩
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    (by simpa using reciprocal 1 B (by decide))

theorem half (s : Finset ℤ) (u w : ℤ → ℝ) (A S C : ℝ) (k : ℕ)
    (ha : 0 < A) (hs : 0 < S) (hc : 0 ≤ C) (hk : 2 ≤ k)
    (hu : ∀ i ∈ s, A ≤ u i) (hw : ∀ i ∈ s, w i ≤ C*(S/u i)^k)
    (sep : ∀ i j : ℤ, i ≠ j → A ≤ |u i-u j|) :
    (∑ i ∈ s, w i) ≤ C*(S/A)^k*2 := by
  classical
  let b := fun i => ⌊u i/A⌋₊
  have low (i : ℤ) (hi : i ∈ s) : 1 ≤ b i := by
    exact Nat.le_floor ((one_le_div ha).mpr (hu i hi))
  have left (i : ℤ) (hi : i ∈ s) : (b i:ℝ)*A ≤ u i :=
    (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg (ha.le.trans (hu i hi)) ha.le))
  have right (i : ℤ) : u i < ((b i:ℝ)+1)*A :=
    (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have inj : ∀ i ∈ s, ∀ j ∈ s, b i = b j → i=j := by
    intro i hi j hj h
    by_contra hn
    have bad := sep i j hn
    have l := left i hi
    have r := right i
    rw [h] at l r
    have hab : |u i - u j| < A := abs_lt.mpr ⟨by linarith [right j],by linarith [left j hj]⟩
    linarith
  calc
    _ ≤ ∑ i ∈ s, (C*(S/A)^k)*(1/(b i:ℝ)^2) := by
      apply sum_le_sum
      intro i hi
      have h1 : (1:ℝ) ≤ b i := by exact_mod_cast low i hi
      have hb : 0 < (b i:ℝ) := by linarith
      have hratio : S/u i ≤ (S/A)/(b i:ℝ) := by
        rw [div_div]
        exact div_le_div_of_nonneg_left hs.le (mul_pos ha hb) (by simpa [mul_comm] using left i hi)
      apply (hw i hi).trans
      calc
        _ ≤ C*((S/A)/(b i:ℝ))^k := by
          apply mul_le_mul_of_nonneg_left _ hc
          exact pow_le_pow_left₀ (div_nonneg hs.le (ha.le.trans (hu i hi))) hratio k
        _ = (C*(S/A)^k)*(1/(b i:ℝ)^k) := by rw [div_pow]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact one_div_le_one_div_of_le (sq_pos_of_pos hb) (pow_le_pow_right₀ h1 hk)
    _ = (C*(S/A)^k)*∑ j ∈ s.image b, 1/(j:ℝ)^2 := by rw [sum_image inj,mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply invSquares
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact low _ hi
end WangLatticeTail

theorem Conjectures.Goldbach.AlpogeWangLowFareyFourierLatticeTail : (by
  classical
  exact
    ∀ (F : ℝ → ℂ) (a p A S C : ℝ) (k : ℕ),
      0 < A → A ≤ p → 0 < S → 0 ≤ C → 2 ≤ k →
      (∀ u : ℝ, A ≤ |u| → ‖F u‖ ≤ C * (S / |u|)^k) →
      let tail := fun n : ℤ =>
        if A ≤ |a + (n : ℝ) * p| then ‖F (a + (n : ℝ) * p)‖ else 0
      Summable tail ∧ (∑' n : ℤ, tail n) ≤ 4 * C * (S / A)^k) := by
  classical
  intro F a p A S C k hA hp hS hC hk hF tail
  let u := fun n : ℤ => a+(n:ℝ)*p
  have sep (i j : ℤ) (h : i≠j) : A ≤ |u i-u j| := by
    have hz : (1:ℤ) ≤ |i-j| := by have := abs_pos.mpr (sub_ne_zero.mpr h); omega
    have h1 : (1:ℝ) ≤ |(i:ℝ)-(j:ℝ)| := by exact_mod_cast hz
    rw [show u i-u j = ((i:ℝ)-(j:ℝ))*p by dsimp [u]; ring, abs_mul,abs_of_pos (hA.trans_le hp)]
    exact hp.trans (le_mul_of_one_le_left (hA.le.trans hp) h1)
  have hn (n : ℤ) : 0 ≤ tail n := by dsimp only [tail]; split_ifs <;> positivity
  have hsum (s : Finset ℤ) : (∑ n ∈ s, tail n) ≤ 4*C*(S/A)^k := by
    let P := s.filter (fun n => A ≤ u n)
    let N := s.filter (fun n => A ≤ -u n)
    have hpos := WangLatticeTail.half P u tail A S C k hA hS hC hk
      (fun i hi => (mem_filter.mp hi).2) (by
        intro i hi
        have h := (mem_filter.mp hi).2
        have he := abs_of_pos (hA.trans_le h)
        change (if A ≤ |u i| then ‖F (u i)‖ else 0) ≤ _
        simpa [he,h] using hF (u i) (by simpa [he] using h)) sep
    have hneg := WangLatticeTail.half N (fun i => -u i) tail A S C k hA hS hC hk
      (fun i hi => (mem_filter.mp hi).2) (by
        intro i hi
        have h := (mem_filter.mp hi).2
        have he := abs_of_neg (show u i < 0 by linarith [hA.trans_le h])
        change (if A ≤ |u i| then ‖F (u i)‖ else 0) ≤ _
        simpa [he,h] using hF (u i) (by simpa [he] using h)) (by
          intro i j hn
          simpa only [neg_sub_neg,abs_sub_comm (u j)] using sep i j hn)
    have he : ∑ n ∈ s, tail n = (∑ n ∈ P, tail n)+(∑ n ∈ N, tail n) := by
      dsimp only [P,N]
      rw [sum_filter,sum_filter,←sum_add_distrib]
      apply sum_congr rfl
      intro n _
      have ht : tail n = if A ≤ |u n| then ‖F (u n)‖ else 0 := rfl
      rw [ht]
      rcases le_total 0 (u n) with h|h
      · have hh : ¬ A ≤ -u n := by linarith
        by_cases hu : A ≤ u n <;> simp only [abs_of_nonneg h,hu,hh,ite_true,ite_false,add_zero]
      · have hh : ¬ A ≤ u n := by linarith
        by_cases hu : A ≤ -u n <;> simp only [abs_of_nonpos h,hu,hh,ite_true,ite_false,zero_add]
    rw [he]; linarith only [hpos,hneg]
  have hsum' := summable_of_sum_le hn hsum
  exact ⟨hsum',hsum'.tsum_le_of_sum_le hsum⟩
