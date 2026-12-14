import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Corr
import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Quant

/-!
The short and full levels have sizes at most the second and the
eighty-sixth powers of the scale. Each of the four products below fits
in the range for the uniform progression estimates.
-/

namespace FixedCluster.RangeData
open Finset

variable {X K B b Y V : ℕ} {C ε : ℝ} {A G H : Finset ℤ} {f g h : ℤ → ℝ}

theorem one (r : RangeData X K B C ε) (hb : b < wh X)
    (hf : Poly (cut X) Y A C ε f) (hY : 1 ≤ Y) (hY' : Y ≤ fullLevel X) :
    |(∑ n ∈ block X b, f n) - (block X b).card| ≤ 33 * ε * (block X b).card := by
  have hm : (Y : ℝ) ≤ (scale X)^200 :=
    (Nat.cast_le.mpr hY').trans ((full_size r.hx1).trans (pow_le_pow_right₀ r.hs1 (by decide)))
  exact (cor1 @corr4 (X := X) (b := b) hf hY r.hC r.hD r.he.le r.hsml).trans
    (r.small hb hm one_ne_zero (Nat.one_le_pow _ _ r.hx1))

theorem two (r : RangeData X K B C ε) (hb : b < wh X)
    (hf : Poly (cut X) (shortLevel X) A C ε f) (hg : Poly (cut X) (fullLevel X) G C ε g)
    (hv : V ≠ 0) (hv' : V ≤ X^(20*K^2))
    (hAG : ∀ a ∈ A, ∀ c ∈ G, (a - c).natAbs ∣ V) :
    |(∑ n ∈ block X b, f n * g n) - (block X b).card| ≤ 33 * ε * (block X b).card := by
  have hm : ((shortLevel X * fullLevel X : ℕ) : ℝ) ≤ (scale X)^200 := by
    rw [Nat.cast_mul]
    refine (mul_le_mul (short_size X) (full_size r.hx1) (by positivity) (sq_nonneg _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ r.hs1 (by decide)
  have hy := (short_pos r.hx1).trans (short_le_full r.hx1)
  exact (cor2 @corr4 (X := X) (b := b) hf hg (short_pos r.hx1) hy
    r.hC r.hD r.he.le r.hsml hAG).trans (r.small hb hm hv hv')

theorem three (r : RangeData X K B C ε) (hb : b < wh X)
    (hf : Poly (cut X) (shortLevel X) A C ε f) (hg : Poly (cut X) (fullLevel X) G C ε g)
    (hh : Poly (cut X) (fullLevel X) H C ε h)
    (hv : V ≠ 0) (hv' : V ≤ X^(20*K^2))
    (hAG : ∀ a ∈ A, ∀ c ∈ G, (a - c).natAbs ∣ V)
    (hAH : ∀ a ∈ A, ∀ z ∈ H, (a - z).natAbs ∣ V)
    (hGH : ∀ c ∈ G, ∀ z ∈ H, (c - z).natAbs ∣ V) :
    |(∑ n ∈ block X b, f n * g n * h n) - (block X b).card| ≤ 33 * ε * (block X b).card := by
  have hm : ((shortLevel X * fullLevel X * fullLevel X : ℕ) : ℝ) ≤ (scale X)^200 := by
    rw [Nat.cast_mul, Nat.cast_mul]
    have h₂ := mul_le_mul (short_size X) (full_size r.hx1) (by positivity) (sq_nonneg _)
    refine (mul_le_mul h₂ (full_size r.hx1) (by positivity) (by positivity)).trans ?_
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ r.hs1 (by decide)
  have hy := (short_pos r.hx1).trans (short_le_full r.hx1)
  exact (cor3 @corr4 (X := X) (b := b) hf hg hh (short_pos r.hx1) hy
    r.hC r.hD r.he.le r.hsml hAG hAH hGH).trans (r.small hb hm hv hv')

theorem four (r : RangeData X K B C ε) (hb : b < wh X)
    (hf : Poly (cut X) (shortLevel X) A C ε f) (hg : Poly (cut X) (shortLevel X) G C ε g) :
    (∑ n ∈ block X b, (f n * g n)^2) ≤ 40 * (lg X : ℝ)^B * (block X b).card := by
  have hm : ((shortLevel X * shortLevel X * shortLevel X * shortLevel X : ℕ) : ℝ) ≤
      (scale X)^200 := by
    simp only [Nat.cast_mul]
    rw [← pow_two, ← pow_succ, ← pow_succ]
    refine (pow_le_pow_left₀ (by positivity) (short_size X) _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ r.hs1 (by decide)
  refine le_trans ?_ (r.big hb hm)
  exact (sub_le_iff_le_add.mp (abs_le.mp (cor4sq @corr4 (X := X) (b := b) hf hg
    (short_pos r.hx1) (short_pos r.hx1) r.hC r.hD r.he.le r.hsml)).2)

end FixedCluster.RangeData
