import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTDecoupleDefs

/-! The law of differences gives a small total mass to thin fibres. -/
noncomputable section
namespace ShortAP.Decouple

open Finset Filter
open scoped BigOperators Classical

variable {X C : ℕ} {E : Finset ℤ}

def thick (X C : ℕ) (E : Finset ℤ) (h : ℤ) :=
  (X:ℝ) ≤ ((pairs E h).card:ℝ) * (L X:ℝ)^(2*C+100)

private theorem outer_diff (hr : ∀ n ∈ E, |n| ≤ 2*(X:ℤ))
    {n m : ℤ} (hn : n ∈ E) (hm : m ∈ E) : |m-n| ≤ 4*(X:ℤ) := by
  have := abs_sub m n
  linarith only [this, hr m hm, hr n hn]

private theorem thin_sum (hX : 1 ≤ X) (hL : 1 ≤ (L X:ℝ))
    (hr : ∀ n ∈ E, |n| ≤ 2*(X:ℤ)) (C : ℕ) :
    (∑ n ∈ E, ∑ m ∈ E, if thick X C E (m-n) then (0:ℝ) else 1) ≤
      9*X*((X:ℝ)/(L X:ℝ)^(2*C+100)) := by
  have hl : 0 < (L X:ℝ) := zero_lt_one.trans_le hL
  let H := Icc (-4*(X:ℤ)) (4*X)
  have hH : ∀ n ∈ E, ∀ m ∈ E, m-n ∈ H := by
    intro n hn m hm
    have := abs_le.mp (outer_diff hr hn hm)
    exact mem_Icc.mpr (by omega)
  rw [sum_pairs E H hH (fun _ h => if thick X C E h then (0:ℝ) else 1)]
  calc
    _ ≤ ∑ _h ∈ H, (X:ℝ)/(L X:ℝ)^(2*C+100) := by
      refine sum_le_sum fun h _ => ?_
      by_cases hh : thick X C E h
      · simp only [hh,ite_true,sum_const_zero]
        positivity
      · simp only [hh,ite_false,sum_const,nsmul_eq_mul,mul_one]
        exact (le_div_iff₀ (by positivity)).mpr (le_of_not_ge hh)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hc : H.card ≤ 9*X := by
        unfold H
        rw [Int.card_Icc]
        omega
      exact_mod_cast hc

theorem thin_probability (hX : 1 ≤ X) (hL : 1 ≤ (L X:ℝ))
    (hr : ∀ n ∈ E, |n| ≤ 2*(X:ℤ))
    (he : (X:ℝ) ≤ (E.card:ℝ)*(L X:ℝ)^C) :
    (𝔼 n ∈ E, 𝔼 m ∈ E, if thick X C E (m-n) then (0:ℝ) else 1) ≤
      9/(L X:ℝ)^100 := by
  have hl : 0 < (L X:ℝ) := zero_lt_one.trans_le hL
  have hx : 0 < (X:ℝ) := by exact_mod_cast hX
  have hn : 0 < (E.card:ℝ) := pos_of_mul_pos_left (hx.trans_le he) (by positivity)
  simp only [expect_eq_sum_div_card, ← sum_div]
  rw [div_le_iff₀ hn, div_le_iff₀ hn]
  refine (thin_sum hX hL hr C).trans ?_
  rw [pow_add, mul_comm 2 C, pow_mul]
  calc
    _ ≤ 9*((E.card:ℝ)*(L X:ℝ)^C)*
        (((E.card:ℝ)*(L X:ℝ)^C)/(((L X:ℝ)^C)^2 * (L X:ℝ)^100)) := by
        gcongr
    _ = _ := by field_simp

def goodDiff {ι : Type} (X C : ℕ) (E : Finset ℤ) (η : ℝ) (A : ι → ℤ) (h : ℤ) : Prop :=
  Clean X η A h ∧ |h| ≤ 4*(X:ℤ) ∧ thick X C E h

private theorem charge {u δ : ℝ} (hu : 1 ≤ u) (hd : 1000 ≤ δ^2*u) :
    (1/u^80 + 9/u^100) * (100 * (u^14)^3) ≤ δ^2 := by
  have hp := zero_lt_one.trans_le hu
  calc
    _ ≤ (1/u^80 + 9/u^80) * (100 * (u^14)^3) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply add_le_add le_rfl
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_right₀ hu (by decide)
    _ = 1000/u^38 := by field_simp; ring
    _ ≤ 1000/u := by
      apply div_le_div_of_nonneg_left (by norm_num) hp
      exact le_self_pow₀ hu (by decide)
    _ ≤ _ := (div_le_iff₀ hp).mpr hd

theorem good_probability {ι : Type} {A : ι → ℤ} {η δ : ℝ} (C : ℕ)
    (hX : 1 ≤ X) (hL : 1 ≤ (L X:ℝ)) (hd : 1000 ≤ δ^2*(L X:ℝ))
    (hr : ∀ n ∈ E, |n| ≤ 2*(X:ℤ))
    (he : (X:ℝ) ≤ (E.card:ℝ)*(L X:ℝ)^C)
    (ht : (𝔼 n ∈ E, 𝔼 m ∈ E, if Clean X η A (m-n) then (0:ℝ) else 1) ≤
      1/(L X:ℝ)^80) :
    (𝔼 n ∈ E, 𝔼 m ∈ E, if goodDiff X C E η A (m-n) then (0:ℝ) else 1) *
      (100 * ((L X:ℝ)^14)^3) ≤ δ^2 := by
  refine le_trans ?_ (charge hL hd)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (add_le_add ht (thin_probability hX hL hr he))
  rw [← expect_add_distrib]
  refine expect_le_expect fun n hn => ?_
  rw [← expect_add_distrib]
  refine expect_le_expect fun m hm => ?_
  simp only [goodDiff,outer_diff hr hn hm,true_and]
  split_ifs <;> norm_num
  tauto

end ShortAP.Decouple
