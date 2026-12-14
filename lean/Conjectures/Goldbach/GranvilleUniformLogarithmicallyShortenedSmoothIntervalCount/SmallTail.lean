import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.SmallPart

open Finset
namespace Slim

theorem tail_card {S : Finset ℕ} {f : ℕ → ℝ} {b t : ℝ} (ht : 0 < t)
    (hf : ∀ u ∈ S, 0 ≤ f u) (hb : ∑ u ∈ S, f u ≤ b * t) :
    ((S.filter fun u => t < f u).card : ℝ) ≤ b := by
  apply le_of_mul_le_mul_right _ ht
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum fun u hu => (mem_filter.mp hu).2.le).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun u hu _ => hf u hu)).trans hb)

private theorem log_sum_small (y : ℕ) (S : Finset ℕ) :
    ∑ u ∈ S, Real.log (smallPart y u) =
    ∑ p ∈ Nat.primesLE y, ((S.filter (fun u => p ∣ u)).card:ℝ) * Real.log p := by
  calc
    _ = ∑ u ∈ S, ∑ p ∈ Nat.primesLE y, if p ∣ u then Real.log p else 0 := by
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter, smallPart, Nat.cast_prod]
      exact Real.log_prod fun p hp =>
        Nat.cast_ne_zero.mpr (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.ne_zero
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun p _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]

private theorem all_mult (y p : ℕ) :
    (((Icc 1 y).filter (fun u => p ∣ u)).card) = y / p := by
  rw [← Nat.card_multiples']
  congr 1
  ext u
  simp only [mem_filter, mem_Icc, mem_range]
  omega

private theorem div_bound_alt {S : Finset ℕ} {B E : ℝ} {y Z p : ℕ}
    (hB : 0 < B) (hE : 0 ≤ E) (he : E * (Z:ℝ)^2 ≤ B)
    (hd : DivBound S B E Z) (hy : y ≤ Z) (hp : p ∈ Nat.primesLE y) :
    (y:ℝ) * ((S.filter (fun u => p ∣ u)).card:ℝ) ≤
      4 * B * (((Icc 1 y).filter fun u => p ∣ u).card:ℝ) := by
  obtain ⟨hpy,hp'⟩ := Nat.mem_primesLE.mp hp
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp'.pos
  have hep : E ≤ B / p := by
    rw [le_div_iff₀ hp0]
    have hpz : (p:ℝ) ≤ (Z:ℝ)^2 := by
      exact_mod_cast (hpy.trans hy).trans (Nat.le_self_pow (by decide : 2 ≠ 0) Z)
    exact (mul_le_mul_of_nonneg_left hpz hE).trans he
  have hcount := (hd p hp'.pos (hpy.trans hy)).trans (add_le_add_right hep (B / p))
  have hyc : (y:ℝ) ≤ (p:ℝ) * (2 * (↑(y / p) : ℝ)) := by
    have hpos := Nat.div_pos hpy hp'.pos
    have hh := (Nat.lt_mul_div_succ y hp'.pos).le.trans
      (Nat.mul_le_mul_left p (show y / p + 1 ≤ 2 * (y / p) by omega))
    exact_mod_cast hh
  rw [all_mult]
  refine (mul_le_mul hyc hcount (Nat.cast_nonneg _) (by positivity)).trans ?_
  field_simp
  exact le_of_eq (by ring)

private theorem log_small_bound {S : Finset ℕ} {B E : ℝ} {y Z : ℕ}
    (hB : 0 < B) (hE : 0 ≤ E) (he : E * (Z:ℝ)^2 ≤ B)
    (hd : DivBound S B E Z) (hy : 1 < y) (hyZ : y ≤ Z) :
    ∑ u ∈ S, Real.log (smallPart y u) ≤ 4 * B * Real.log y := by
  have hy0 : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  apply le_of_mul_le_mul_left _ hy0
  calc
    _ ≤ 4 * B * ∑ u ∈ Icc 1 y, Real.log (smallPart y u) := by
      rw [log_sum_small, log_sum_small, mul_sum, mul_sum]
      refine sum_le_sum fun p hp => ?_
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (div_bound_alt hB hE he hd hyZ hp)
        (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos))
    _ ≤ 4 * B * ∑ _u ∈ Icc 1 y, Real.log y := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => ?_) (by positivity)
      obtain ⟨hu,hu'⟩ := mem_Icc.mp hu
      exact Real.log_le_log (by exact_mod_cast smallPart_pos y u)
        (by exact_mod_cast (Nat.le_of_dvd hu (smallPart_dvd y u)).trans hu')
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      ring

theorem small_tail {S : Finset ℕ} {B E ρ : ℝ} {J y : ℕ}
    (hJ : 2 ≤ J) (hρ : 4 ≤ ρ * J) (hy : 1 < y) (hB : 0 < B)
    (hE : 0 ≤ E) (he : E * ((y^J : ℕ):ℝ)^2 ≤ B)
    (hd : DivBound S B E (y^J)) :
    ((S.filter fun u => y^J < smallPart y u).card:ℝ) ≤ ρ * B := by
  have hly := Real.log_pos (show (1:ℝ) < y by exact_mod_cast hy)
  have hj : 0 < J := by omega
  have ht : 0 < Real.log ((y^J:ℕ):ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    positivity
  refine le_trans (b := ((S.filter (fun u =>
    Real.log ((y^J:ℕ):ℝ) < Real.log (smallPart y u))).card:ℝ)) ?_ ?_
  · refine Nat.cast_le.mpr (card_le_card fun u hu => ?_)
    obtain ⟨hs,hu⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hs, Real.log_lt_log (by positivity) (by exact_mod_cast hu)⟩
  · refine tail_card (f := fun u => Real.log (smallPart y u)) ht
      (fun u _ => Real.log_nonneg (by exact_mod_cast smallPart_pos y u)) ?_
    rw [Nat.cast_pow, Real.log_pow]
    exact (log_small_bound hB hE he hd hy (Nat.le_self_pow hj.ne' y)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ hB.le) hly.le).trans_eq
        (by ring))

end Slim
