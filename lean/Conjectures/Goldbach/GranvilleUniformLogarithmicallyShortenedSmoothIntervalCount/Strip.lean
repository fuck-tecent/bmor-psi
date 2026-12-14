import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.Core
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.StripExp
import Conjectures.Goldbach.GranvilleFejerStripVarianceBudget

/-!
Counting multiples in the reciprocal strip by the public
GranvilleFejerStripVarianceBudget. The first quotient point is kept separately
so that the remaining sum is on the half-open interval used by strip_exp.
-/

open Finset

namespace Slim

private theorem quotient_count {Y : ℝ} {r : ℕ} (hY : 0 < Y) (hr : 0 < r)
    (P : ℕ → Prop) [DecidablePred P] :
    (((Icc ⌈Y⌉₊ ⌊2*Y⌋₊).filter P).filter fun n => r ∣ n).card ≤
      ((Ioc ⌈Y/(r:ℝ)⌉₊ ⌊2*Y/(r:ℝ)⌋₊).filter fun j => P (r*j)).card + 1 := by
  apply le_trans _ (card_insert_le ⌈Y/(r:ℝ)⌉₊ _)
  apply card_le_card_of_injOn (fun n => n / r)
  · intro n hn
    obtain ⟨h,hd⟩ := mem_filter.mp hn
    obtain ⟨hi,hp⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have hr' : 0 < (r:ℝ) := by positivity
    have he : (↑(n/r:ℕ):ℝ) * r = n := by
      rw [mul_comm, ← Nat.cast_mul, Nat.mul_div_cancel' hd]
    have hlo : ⌈Y/(r:ℝ)⌉₊ ≤ n/r := by
      rw [Nat.ceil_le, div_le_iff₀ hr', he]
      exact Nat.ceil_le.mp hl
    have hhi : n/r ≤ ⌊2*Y/(r:ℝ)⌋₊ := by
      apply Nat.le_floor
      rw [le_div_iff₀ hr', he]
      exact (Nat.le_floor_iff (by positivity)).mp hu
    rcases hlo.eq_or_lt with h0|h0
    · exact mem_insert.mpr (Or.inl h0.symm)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨h0,hhi⟩, by rwa [Nat.mul_div_cancel' hd]⟩))
  · intro n hn m hm he
    exact (Nat.mul_div_cancel' (mem_filter.mp hn).2).symm.trans
      ((congrArg (r * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hm).2))

private theorem quotient_length {Y : ℝ} (hY : 0 < Y) (r : ℕ) :
    ((Ioc ⌈Y/(r:ℝ)⌉₊ ⌊2*Y/(r:ℝ)⌋₊).card : ℝ) ≤ Y/r := by
  rw [Nat.card_Ioc]
  rcases le_total ⌈Y/(r:ℝ)⌉₊ ⌊2*Y/(r:ℝ)⌋₊ with h|h
  · rw [Nat.cast_sub h]
    have lo := Nat.le_ceil (Y/(r:ℝ))
    have hi := Nat.floor_le (show 0 ≤ 2*Y/(r:ℝ) by positivity)
    linarith [show 2*Y/(r:ℝ) = 2*(Y/r) by ring]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    positivity

private theorem strip_params {N c H : ℝ} (hN : 0 < N) (hc : 0 < c)
    (hc1 : c ≤ 1) (hH : 1 ≤ H) :
    let M := ⌊H / c^2⌋₊
    let Y := 2 * H * N / c
    N ≤ Y ∧ 0 < M ∧ c^2 / (2 * H) ≤ 1 / (2*(M:ℝ)) ∧
      (M:ℝ)*N^2 ≤ Y^2 ∧ Y ≤ 4*(M:ℝ)*(c*N) := by
  intro M Y
  have hH0 : 0 < H := by linarith
  have hM : 0 < M := by
    apply (Nat.one_le_floor_iff _).mpr
    rw [le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_one₀ hc.le hc1).trans hH
  have hM' : 0 < (M:ℝ) := by positivity
  have hm : (M:ℝ) ≤ H/c^2 := Nat.floor_le (by positivity)
  refine ⟨?_, hM, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hc).mpr
    calc
      _ ≤ N * 1 := by gcongr
      _ ≤ 2 * H * N := by nlinarith
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith [(le_div_iff₀ (by positivity)).mp hm]
  · calc
      _ ≤ H/c^2 * N^2 := by gcongr
      _ ≤ (4*H^2)/c^2 * N^2 := by gcongr; nlinarith
      _ = Y^2 := by unfold Y; ring
  · have hup : H/c^2 ≤ 2*(M:ℝ) := by
      have ht : H/c^2 < (M:ℝ) + 1 := Nat.lt_floor_add_one _
      linarith [show 1 ≤ (M:ℝ) by exact_mod_cast hM]
    have hlow := (div_le_iff₀ (by positivity)).mp hup
    apply (div_le_iff₀ hc).mpr
    calc
      _ ≤ 2 * (2 * (M:ℝ) * c^2) * N := by gcongr
      _ = _ := by ring

private theorem strip_budget (I : Finset ℕ) (u : ℕ → ℝ) (M : ℕ) (t B : ℝ)
    (hM : 0 < M) (ht : t ≤ 1 / (2 * (M:ℝ))) (hB : 0 ≤ B)
    (he : ∀ k : ℕ, 1 ≤ k → k < M →
      ‖∑ j ∈ I, Complex.exp (((2 * Real.pi * ((k:ℝ) * u j) : ℝ) : ℂ) * Complex.I)‖ ≤ B) :
    ((I.filter fun j => min (Int.fract (u j)) (1 - Int.fract (u j)) ≤ t).card : ℝ) ≤
      Real.pi^2 / (4 * (M:ℝ)) * I.card + Real.pi^2 / 4 * B := by
  have hf := Conjectures.Goldbach.GranvilleFejerStripVarianceBudget I u (fun _ => 1) M B
    hM hB (fun _ _ => zero_le_one) (by simpa only [Complex.ofReal_one, one_mul] using he)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hf
  refine le_trans ?_ (hf.trans (add_le_add le_rfl ?_))
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro j hj
    obtain ⟨hjI,hjt⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hjI, hjt.trans ht⟩
  · apply mul_le_mul_of_nonneg_right _ hB
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

/-- Positive multiples in the narrow reciprocal strip, uniformly up to scale N. -/
theorem strip_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ (N c : ℝ) (H Z : ℕ),
    3 ≤ N → 0 < c → c ≤ 1 → 5 ≤ H → (Z : ℝ) ≤ N →
    DivBound (strip N c H) (C * (c*N))
      (1 + C * (2*H*N/c) * Real.sqrt (2*H*N/c) / N) Z := by
  obtain ⟨A,hA,he⟩ := strip_exp
  let C := 1 + Real.pi^2 + Real.pi^2 / 4 * A
  have hC₁ : Real.pi^2 ≤ C := by
    unfold C
    linarith [show 0 ≤ Real.pi^2 / 4 * A by positivity]
  have hC₂ : Real.pi^2 / 4 * A ≤ C := by
    unfold C
    linarith [sq_nonneg Real.pi]
  refine ⟨C, by unfold C; linarith [sq_nonneg Real.pi, show 0 ≤ Real.pi^2 / 4 * A by positivity], ?_⟩
  intro N c H Z hN hc hc1 hH hZ r hr hrZ
  have hN0 : 0 < N := by linarith
  have hH1 : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  let Y := 2*(H:ℝ)*N/c
  let M := ⌊(H:ℝ)/c^2⌋₊
  obtain ⟨hNY,hM,ht,hMY,hYc⟩ := strip_params hN0 hc hc1 hH1
  have hY : 0 < Y := hN0.trans_le hNY
  have hr' : 0 < (r:ℝ) := by positivity
  have hrY : (r:ℝ) ≤ Y := (Nat.cast_le.mpr hrZ).trans (hZ.trans hNY)
  let I := Ioc ⌈Y/(r:ℝ)⌉₊ ⌊2*Y/(r:ℝ)⌋₊
  let u := fun j : ℕ => N^2/((r:ℝ)*(j:ℝ))
  have hb := strip_budget I u M _ (A * Y * Real.sqrt Y / N) hM ht (by positivity)
    (fun k hk hkM => he N Y r k hN0 hNY hr hrY hk
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkM.le) (sq_nonneg N)).trans hMY))
  have hmap := quotient_count hY hr (fun n : ℕ =>
    min (Int.fract (N^2/(n:ℝ))) (1-Int.fract (N^2/(n:ℝ))) ≤ c^2/(2*(H:ℝ)))
  simp only [Nat.cast_mul] at hmap
  have hmain : Real.pi^2 / (4 * (M:ℝ)) * I.card ≤ C * (c*N)/r := by
    calc
      _ ≤ Real.pi^2 / (4 * (M:ℝ)) * (Y/r) :=
        mul_le_mul_of_nonneg_left (quotient_length hY r) (by positivity)
      _ ≤ Real.pi^2 / (4 * (M:ℝ)) * ((4*(M:ℝ)*(c*N))/r) := by gcongr
      _ = Real.pi^2 * (c*N)/r := by
        have hm : 0 < (M:ℝ) := by positivity
        field_simp
      _ ≤ _ := by gcongr
  have herr : Real.pi^2 / 4 * (A * Y * Real.sqrt Y / N) ≤ C * Y * Real.sqrt Y / N := by
    rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc]
    gcongr
  have hh := (Nat.cast_le (α := ℝ)).mpr hmap
  rw [Nat.cast_add, Nat.cast_one] at hh
  exact hh.trans ((add_le_add (hb.trans (add_le_add hmain herr)) le_rfl).trans_eq (by
    change _ = C*(c*N)/r + (1+C*Y*Real.sqrt Y/N)
    ring))

end Slim
