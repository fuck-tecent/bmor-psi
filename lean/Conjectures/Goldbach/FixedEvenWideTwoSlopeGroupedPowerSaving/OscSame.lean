import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.OscDefs
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.CellCong
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.CenterAvg

/-! A common hit at the two slopes forces divisibility of the shift. -/

open Finset
namespace Slope.Data

variable {p : Data}

private lemma lower_s {a b c d e f g h i j k : ℝ}
    (hp : p.OKBase a b c d e f g h i j k) {s : ℕ} (hs : s ∈ p.S) :
    k ≤ (s:ℝ) := (hp.s_lo s hs).le

private lemma two_pow_le {X : ℝ} (hX : 2 < X) (n m : ℕ) (h : n < m) :
    2 * X^n ≤ X^m := by
  have hx : 1 ≤ X := lt_trans one_lt_two hX |>.le
  calc
    _ ≤ X * X^n := mul_le_mul_of_nonneg_right hX.le (pow_nonneg (zero_le_one.trans hx) _)
    _ = X^(n+1) := (pow_succ' X n).symm
    _ ≤ _ := pow_le_pow_right₀ hx h

private lemma shift_lt (hp : p.OK) {f s : ℕ} (hf : f ∈ p.shifts) (hs : s ∈ p.S) :
    f < s := by
  have hx : 3 ≤ p.X := le_trans (by norm_num) hp.big
  have hx' : 1 ≤ p.X := le_trans (by norm_num) hx
  apply Nat.lt_of_succ_le
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_succ]
  calc
    (f:ℝ) + 1 ≤ (⌊2 * p.X^77⌋₊ : ℝ) + 1 := add_le_add_left (Nat.cast_le.mpr (mem_Icc.mp hf).2) _
    _ ≤ 2 * p.X^77 + p.X^77 := add_le_add (Nat.floor_le (by positivity)) (one_le_pow₀ hx')
    _ = 3 * p.X^77 := by ring
    _ ≤ p.X * p.X^77 := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = p.X^78 := (pow_succ' _ _).symm
    _ ≤ p.X^10080 := pow_le_pow_right₀ hx' (by decide)
    _ ≤ _ := lower_s hp hs

private lemma shift_dvd (hp : p.OK) {f u y s m : ℕ} (hu : u ∈ p.U) (hs : s ∈ p.S)
    (hn : ((p.q u * s : ℕ) : ℤ) ∣ p.val (p.nth f u y) m)
    (hy : ((p.q u * s : ℕ) : ℤ) ∣ p.val y m) : s ∣ f := by
  have he : p.val (p.nth f u y) m * (y:ℤ) - p.val y m * (p.nth f u y : ℤ) =
      (p.q u : ℤ) * ((f:ℤ) * p.A) := by
    unfold val nth
    push_cast
    ring
  have hd := dvd_sub (dvd_mul_of_dvd_left hn (y:ℤ))
    (dvd_mul_of_dvd_left hy (p.nth f u y:ℤ))
  have hq : (p.q u:ℤ) ≠ 0 := by exact_mod_cast (hp.q_pos u hu).ne'
  rw [he, Nat.cast_mul, mul_dvd_mul_iff_left hq, ← Int.natAbs_dvd_natAbs,
    Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hd
  exact (hp.s_A s hs).dvd_of_dvd_mul_right hd

private lemma res_distinct (hp : p.OK) {f u y : ℕ} (hf : f ∈ p.shifts) (hu : u ∈ p.U)
    (hv : p.valid f u y) {s : ℕ} (hs : s ∈ p.ss (p.nth f u y)) (ht : s ∈ p.ss y) :
    ¬ Nat.ModEq s (p.res u (p.nth f u y) s) (p.res u y s) := by
  intro h
  have h0 : p.m0 u (p.nth f u y) = p.m0 u y := by
    apply (m0_eq hp hu hv.2 hv.1).mpr
    rw [nth, mul_comm (p.q u) f, Nat.add_mul_modulus_modEq_iff]
  have hn := (qs_iff hp hu hv.2 hs _).mpr (Nat.ModEq.refl _)
  have hy := (qs_iff hp hu hv.1 ht _).mpr h
  rw [h0] at hn
  have hs' := (mem_filter.mp ht).1
  exact (shift_lt hp hf hs').not_ge (Nat.le_of_dvd (mem_Icc.mp hf).1
    (shift_dvd hp hu hs' hn hy))

theorem same_bound (hp : p.OK) {f u y : ℕ} (hf : f ∈ p.shifts) (hu : u ∈ p.U)
    (hv : p.valid f u y) {s : ℕ} (hs : s ∈ p.ss (p.nth f u y)) (ht : s ∈ p.ss y) :
    ‖tri p.D (fun k => center s (p.res u (p.nth f u y) s) k * center s (p.res u y s) k)‖ ≤
      2 / p.X^80 := by
  have hx : 2 < p.X := lt_of_lt_of_le (by norm_num) hp.big
  have hx' : 0 < p.X := lt_trans (by norm_num) hx
  have hD : 0 < p.D := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hp.D_lo)
  have hs' := (mem_filter.mp ht).1
  have hs0 := (hp.prime s hs').pos
  have hs1 : p.X^10080 ≤ (s:ℝ) := lower_s hp hs'
  refine (tri_same hD hs0 (res_distinct hp hf hu hv hs ht)).trans ?_
  have h₁ : (p.D:ℝ)/(s:ℝ)^2 ≤ 1/p.X^80 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ ≤ p.X^20080 * p.X^80 := mul_le_mul_of_nonneg_right hp.D_hi (by positivity)
      _ = (p.X^10080)^2 := by rw [← pow_add, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hs1 2
  have h₂ : 2/(s:ℝ) ≤ 1/p.X^80 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact (two_pow_le hx 80 10080 (by decide)).trans hs1
  exact (add_le_add h₁ h₂).trans (by rw [← add_div]; norm_num)

end Slope.Data
