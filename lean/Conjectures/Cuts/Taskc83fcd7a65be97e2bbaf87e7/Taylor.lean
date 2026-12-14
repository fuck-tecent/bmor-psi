import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Cubic
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Strict

/-!
For a fixed residue k, the displacement from the first cut is 4i+k.
On a page of length at most R/128 the fourth order error in the exponential
is at most 5/12288 times the cube of the normalized displacement.
The lower polynomial also allows a loss of one at the strict integer cut.
-/

namespace QuadAP.Taylor

open QuadAP.Cubic

def scale (R : ℕ) : ℤ := 2^32 * 12288 * (R : ℤ)^3

theorem scale_pos {R : ℕ} (hR : 0 < R) : 0 < scale R := by
  unfold scale
  positivity

private def shifted (R k : ℕ) (d : ℤ) : P :=
  let a : ℤ := 12288 * (R : ℤ)^3
  let b : ℤ := 12288 * (R : ℤ)^2
  let c : ℤ := 6144 * (R : ℤ)
  let t : ℤ := k
  ⟨a + t*(b + t*(c + t*d)), 4*(b + t*(2*c + 3*t*d)), 16*(c + 3*t*d), 64*d⟩

def lower (R L k : ℕ) : P :=
  (shifted R k 2048).scale L - Cubic.const (scale R)

def upper (R U k : ℕ) : P :=
  (shifted R k 2053).scale U

private def poly (r t d : ℝ) : ℝ :=
  12288*r^3 + 12288*r^2*t + 6144*r*t^2 + d*t^3

private theorem shifted_real (R k i : ℕ) (d : ℤ) :
    ((shifted R k d).eval i : ℝ) = poly R ((4*i+k : ℕ) : ℝ) d := by
  unfold shifted P.eval poly
  dsimp only
  push_cast
  ring

private theorem poly_div {r : ℝ} (hr : 0 < r) (t d : ℝ) :
    poly r t d = r^3 * poly 1 (t/r) d := by
  unfold poly
  field_simp

private theorem exp_poly {t : ℝ} (ht : 0 ≤ t) (hs : t ≤ 1/128) :
    poly 1 t 2048 ≤ 12288 * Real.exp t ∧
    12288 * Real.exp t ≤ poly 1 t 2053 := by
  have hl := Real.sum_le_exp_of_nonneg ht 4
  have hu := Real.exp_bound' ht (by linarith : t ≤ 1) (n := 4) (by decide)
  have h4 := mul_le_mul_of_nonneg_left hs (pow_nonneg ht 3)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hl hu
  unfold poly
  constructor
  · linarith only [hl]
  · linarith only [hu,h4]

private theorem scaled_exp {r t y L U : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hs : t/r ≤ 1/128)
    (hLU : L ≤ 2^32 * Real.exp y ∧ 2^32 * Real.exp y ≤ U) :
    L * poly r t 2048 ≤ (2^32 * 12288 * r^3) * Real.exp (y+t/r) ∧
    (2^32 * 12288 * r^3) * Real.exp (y+t/r) ≤ U * poly r t 2053 := by
  have ht' := div_nonneg ht hr.le
  obtain ⟨hl,hu⟩ := exp_poly ht' hs
  rw [poly_div hr t 2048, poly_div hr t 2053, Real.exp_add]
  have hp : 0 ≤ 2^32 * Real.exp y := by positivity
  rw [show 2^32 * 12288 * r^3 * (Real.exp y * Real.exp (t/r)) =
      (2^32 * Real.exp y) * (r^3 * (12288 * Real.exp (t/r))) by ring]
  exact ⟨mul_le_mul hLU.1 (mul_le_mul_of_nonneg_left hl (by positivity))
      (by unfold poly; positivity) hp,
    mul_le_mul hLU.2 (mul_le_mul_of_nonneg_left hu (by positivity))
      (by positivity) (hp.trans hLU.2)⟩

private theorem cut {R : ℕ+} (J t : ℕ) :
    let x := Real.exp ((J:ℝ)/(R:ℕ) + (t:ℝ)/(R:ℕ))
    x ≤ (Strict.node R (J+t) : ℝ) + 1 ∧ (Strict.node R (J+t) : ℝ) ≤ x := by
  rw [← add_div, ← Nat.cast_add]
  let x := Real.exp (((J+t:ℕ):ℝ)/(R:ℕ))
  have hpos : 0 < ⌈x⌉₊ := Nat.lt_ceil.mpr (by simpa only [Nat.cast_zero] using Real.exp_pos (((J+t:ℕ):ℝ)/(R:ℕ)))
  have hn : Strict.node R (J+t) + 1 = ⌈x⌉₊ := Nat.sub_add_cancel hpos
  constructor
  · rw [← Nat.cast_add_one, hn]
    exact Nat.le_ceil x
  · exact (Nat.lt_ceil.mp (show Strict.node R (J+t) < ⌈x⌉₊ by omega)).le

private theorem node_bounds {R : ℕ+} {J t L U : ℕ}
    (hLU : (L : ℝ) ≤ 2^32 * Real.exp ((J : ℝ) / (R : ℕ)) ∧
      2^32 * Real.exp ((J : ℝ) / (R : ℕ)) ≤ U)
    (ht : t ≤ (R : ℕ)/128) :
    (L : ℝ) * poly (R:ℕ) t 2048 - scale R ≤ (scale R : ℝ) * Strict.node R (J+t) ∧
      (scale R : ℝ) * Strict.node R (J+t) ≤ (U : ℝ) * poly (R:ℕ) t 2053 := by
  have hr : 0 < ((R : ℕ) : ℝ) := by exact_mod_cast R.2
  have hs : (t:ℝ) / (R:ℕ) ≤ 1/128 := by
    rw [div_le_div_iff₀ hr (by norm_num), one_mul]
    exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mp ht
  have hb := scaled_exp hr (Nat.cast_nonneg t) hs hLU
  have he : (scale R : ℝ) = 2^32 * 12288 * ((R : ℕ) : ℝ)^3 := by
    unfold scale
    push_cast
    norm_num
  rw [← he] at hb
  have hsc : (0 : ℝ) ≤ scale R := by exact_mod_cast (scale_pos R.2).le
  obtain ⟨hl,hu⟩ := cut (R := R) J t
  refine ⟨?_, (mul_le_mul_of_nonneg_left hu hsc).trans hb.2⟩
  rw [sub_le_iff_le_add]
  simpa only [mul_add, mul_one] using hb.1.trans (mul_le_mul_of_nonneg_left hl hsc)

theorem bounds {R : ℕ+} {J n i k L U : ℕ}
    (hLU : (L : ℝ) ≤ 2^32 * Real.exp ((J : ℝ) / (R : ℕ)) ∧
      2^32 * Real.exp ((J : ℝ) / (R : ℕ)) ≤ U)
    (hn : 4*n ≤ (R : ℕ)/128) (hi : i < n) (hk : k ≤ 2) :
    (lower R L k).eval i ≤ scale R * (Strict.node R (J+4*i+k) : ℤ) ∧
      scale R * (Strict.node R (J+4*i+k) : ℤ) ≤ (upper R U k).eval i := by
  have hb := node_bounds hLU (t := 4*i+k) (by omega)
  push_cast at hb
  rw [Nat.add_assoc]
  constructor
  · apply (Int.cast_le (R := ℝ)).mp
    rw [lower, eval_sub, eval_const, eval_scale, Int.cast_sub, Int.cast_mul, Int.cast_mul,
      shifted_real]
    push_cast
    exact hb.1
  · apply (Int.cast_le (R := ℝ)).mp
    rw [upper, eval_scale, Int.cast_mul, Int.cast_mul, shifted_real]
    push_cast
    exact hb.2

end QuadAP.Taylor
