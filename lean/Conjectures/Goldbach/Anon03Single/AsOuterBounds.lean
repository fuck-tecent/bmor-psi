import Conjectures.Goldbach.Anon03Single.AsDefs

open Finset ArithmeticFunction
open scoped Classical
noncomputable section
namespace ASingle.Outer

/-- Translate a half-open interval to the difference of two open
initial intervals, keeping the Liouville factor on the larger argument. -/
theorem window (a T h H : ℕ) (ha : 1 ≤ a) (hend : a + T + h ≤ H)
    (P : ℕ → Prop) [DecidablePred P] (F : ℕ → ℂ) (R : ℝ)
    (hr : ∀ X : ℕ, X ≤ H →
      ‖∑ n ∈ (Ioo 0 X).filter (fun n => P (n-h)),
        ((liouville n : ℤ) : ℂ) * F (n-h)‖ ≤ R) :
    ‖∑ n ∈ (Ico a (a+T)).filter P,
        F n * (((-1 : ℝ)^(n+h).primeFactorsList.length : ℝ) : ℂ)‖ ≤ 2 * R := by
  let S (X : ℕ) := (Ioo 0 X).filter (fun n => P (n-h))
  let W (n : ℕ) := ((liouville n : ℤ) : ℂ) * F (n-h)
  have hsub : S (a+h) ⊆ S (a+T+h) := by
    exact filter_subset_filter _ (Ioo_subset_Ioo le_rfl (by omega))
  have heq : (∑ n ∈ (Ico a (a+T)).filter P,
        F n * (((-1 : ℝ)^(n+h).primeFactorsList.length : ℝ) : ℂ)) =
      ∑ n ∈ S (a+T+h) \ S (a+h), W n := by
    refine sum_nbij' (fun n => n+h) (fun n => n-h) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn,hp⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Ico.mp hn
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩,
        by simpa using hp⟩, fun h' => by
          have := (mem_Ioo.mp (mem_filter.mp h').1).2
          omega⟩
    · intro n hn
      obtain ⟨hn,hout⟩ := mem_sdiff.mp hn
      obtain ⟨hn,hp⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Ioo.mp hn
      have : ¬ n < a+h := fun h' => hout (mem_filter.mpr ⟨mem_Ioo.mpr ⟨hl,h'⟩,hp⟩)
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,hp⟩
    · intro n _
      exact Nat.add_sub_cancel n h
    · intro n hn
      obtain ⟨hn,hout⟩ := mem_sdiff.mp hn
      obtain ⟨hn,hp⟩ := mem_filter.mp hn
      obtain ⟨hl,_⟩ := mem_Ioo.mp hn
      have : ¬ n < a+h := fun h' => hout (mem_filter.mpr ⟨mem_Ioo.mpr ⟨hl,h'⟩,hp⟩)
      omega
    · intro n hn
      have := (mem_Ico.mp (mem_filter.mp hn).1).1
      unfold W
      rw [Nat.add_sub_cancel, mul_comm, liouville_apply (by omega : n+h ≠ 0), cardFactors_apply]
      push_cast
      rfl
  rw [heq, sum_sdiff_eq_sub hsub, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hr _ hend) (hr _ (by omega)))

theorem trivial_sum (S : Finset ℕ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (h : ℕ) :
    ‖∑ n ∈ S, f n * (((-1 : ℝ)^(n+h).primeFactorsList.length : ℝ) : ℂ)‖ ≤ (S.card:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _n ∈ S, (1:ℝ) := by
         refine sum_le_sum fun n _ => ?_
         simpa [norm_mul] using hf n
    _ = (S.card:ℝ) := by simp

/-- The enlarged scale covers both endpoints even when h is not small. -/
theorem endpoints {a T X h : ℕ} (hx : 1 ≤ X) (hh : 1 ≤ h) (ht : a+T ≤ 2*X) :
    X ≤ 4*X*h ∧ a+T+h ≤ 4*X*h := by
  have h1 := Nat.mul_le_mul_left X hh
  have h2 := Nat.mul_le_mul_right h hx
  constructor <;> nlinarith

theorem volume {L M X H T h B D : ℝ} (hx : 0 ≤ X) (ht : 0 ≤ T)
    (hb : 0 < B) (hd : 0 < D) (hl : 4 ≤ L) (hm : L ≤ M)
    (hh : h ≤ L^B) (he : H = 4*X*h) (hr : X/L^D ≤ T) :
    H / M ^ (D+B+1) ≤ T := by
  have hl0 : 0 < L := by linarith
  have hm0 : 0 < M := hl0.trans_le hm
  have hr' : X ≤ T * M ^ D :=
    ((div_le_iff₀ (Real.rpow_pos_of_pos hl0 D)).mp hr).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl0.le hm hd.le) ht)
  have hh' := hh.trans (Real.rpow_le_rpow hl0.le hm hb.le)
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hm0 _), Real.rpow_add_one hm0.ne',
    Real.rpow_add hm0]
  calc H = 4 * X * h := he
    _ ≤ 4 * X * M^B := mul_le_mul_of_nonneg_left hh' (by positivity)
    _ ≤ M * (T * M^D) * M^B := by gcongr; exact hl.trans hm
    _ = T * (M^D * M^B * M) := by ring

theorem gain {L M H T q B D ε : ℝ} (ht : 0 ≤ T) (hq : 0 < q)
    (hl : 4 ≤ L) (hm : L ≤ M) (he : 0 < ε) (he1 : ε < 1/2)
    (hb : q ≤ M^B) (hr : H / M^D ≤ T) :
    H / M ^ (D+B+1) ≤ T / q * L ^ (-1/2 + ε) ∧
    T / q * M ^ (-(1/2 : ℝ) + ε/2) ≤ T / q * L ^ (-1/2 + ε) := by
  have hl0 : 0 < L := by linarith
  have hm0 := hl0.trans_le hm
  constructor
  · calc H / M ^ (D+B+1) = (H / M^D) / M^B * M ^ (-1:ℝ) := by
           rw [Real.rpow_add_one hm0.ne', Real.rpow_add hm0, Real.rpow_neg_one]; ring
      _ ≤ T / q * L ^ (-1/2 + ε) := by
           refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
           · exact (div_le_div_of_nonneg_right hr (by positivity)).trans
               (div_le_div_of_nonneg_left ht hq hb)
           · exact (Real.rpow_le_rpow_of_nonpos hl0 hm (by norm_num : (-1:ℝ) ≤ 0)).trans
               (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  · exact mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_nonpos hl0 hm (by linarith : -(1/2:ℝ)+ε/2 ≤ 0)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))) (by positivity)

end ASingle.Outer
