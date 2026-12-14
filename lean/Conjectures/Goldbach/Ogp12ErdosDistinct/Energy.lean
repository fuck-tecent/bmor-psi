import Conjectures.Goldbach.Ogp12ErdosDistinct.LineAverage
import Conjectures.QuadraticPrimes.FiTorusParsevalAndGrouping

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset Filter
noncomputable section

def wave (t : ℝ) := Complex.exp (2 * Real.pi * Complex.I * t)

def liftResidue (i : ℕ × ℕ) : ℤ × ℤ := (i.1, i.2)

abbrev allowed (q c : ℕ) (w z : ℤ × ℤ) :=
  Int.ModEq (q : ℤ) ((z.1 ^ 2 + z.2 ^ 2) * ((turn w).1 ^ 2 + (turn w).2 ^ 2)) c

def spectrum (X : ℝ) (q : ℕ) (w : ℤ × ℤ) (i : ℕ × ℕ) (x y : ℝ) :=
  ∑' n : ℤ × ℤ, amplitude X w (liftResidue i + q • n) * wave (n.1 * x + n.2 * y)

def energy (X : ℝ) (q c : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) : ℝ := by
  classical
  exact ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    ‖∑' k : ℤ, p k * wave (-(k : ℝ) * ((turn w).1 * x + (turn w).2 * y))‖ ^ 2 *
      ∑ i ∈ range q ×ˢ range q, if allowed q c w (liftResidue i) then ‖spectrum X q w i x y‖ ^ 2 else 0

lemma allowed_iff (q c : ℕ) (w z : ℤ × ℤ) : allowed q c w z ↔ rad w * rad z % q = c % q := by
  rw [allowed, ← rad_int, ← rad_int, rad_turn, ← Nat.cast_mul, Int.natCast_modEq_iff, mul_comm]
  rfl

theorem energy_eq {X : ℝ} {q : ℕ} (hq : 1 ≤ q) (c : ℕ) {w : ℤ × ℤ} (hw : 0 < rad w)
    {p : ℤ → ℂ} (hp : Kernel X q w p) :
    (∑' z, ‖average X q c w p z‖ ^ 2) = energy X q c w p := by
  classical
  have hf : (Function.support (amplitude X w)).Finite :=
    (disc X).finite_toSet.subset (amplitude_support hw)
  have he := (Conjectures.QuadraticPrimes.FiTorusParsevalAndGrouping
    (amplitude X w) p q c (turn w) hq hf hp.1).2
  let g (z : ℤ × ℤ) := ∑' k, p k *
    (if allowed q c w (shift q w k z) then amplitude X w (shift q w k z) else 0)
  have hg : average X q c w p = g := by
    funext z
    unfold g average
    refine tsum_congr fun k => ?_
    by_cases h : allowed q c w (shift q w k z)
    · rw [ite_eq_left h, mask, ite_eq_left ((allowed_iff _ _ _ _).mp h)]
    · rw [ite_eq_right h, mask, ite_eq_right (mt (allowed_iff _ _ _ _).mpr h)]
  rw [hg]
  exact he

theorem line_cost {X θ T : ℝ} (hx : 1 ≤ X) (ht : 0 < T) {q : ℕ} (hq : 1 ≤ q) (c : ℕ)
    {w : ℤ × ℤ} (hw : w ∈ directions X θ) {p : ℤ → ℂ} (hp : Kernel X q w p) :
    ‖∑' z, coefficient X θ w z * mask q c w (amplitude X w) z‖ ≤
      ((window (4 * X) q c w).card : ℝ) * (Real.log X ^ 4 / T) + T * energy X q c w p := by
  have hw' := (direction_size hw).1
  rw [average_window hx hq c hw' hp, ← energy_eq hq c hw' hp]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ z ∈ window (4 * X) q c w, (Real.log X ^ 4 / T + T * ‖average X q c w p z‖ ^ 2) := by
      refine sum_le_sum fun z _ => ?_
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (coefficient_le hx hw z) (norm_nonneg _)).trans ?_
      rw [← sub_le_iff_le_add, le_div_iff₀ ht]
      nlinarith only [sq_nonneg (Real.log X ^ 2 - T * ‖average X q c w p z‖),
        sq_nonneg (Real.log X ^ 2), sq_nonneg (T * ‖average X q c w p z‖)]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left ((average_summable hx hq c hw' hp).sum_le_tsum
        _ (fun _ _ => sq_nonneg _)) ht.le) _

def EnergySaving (θ : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
  ∃ p : ℕ → ℤ × ℤ → ℤ → ℂ,
    (∀ q ∈ unitModuli X θ c, ∀ w ∈ directions X θ, Kernel X q w (p q w)) ∧
    ∑ q ∈ unitModuli X θ c, ∑ w ∈ directions X θ, energy X q (c q) w (p q w) ≤ X / Real.log X ^ j

theorem bilinear_bound {X θ T : ℝ} (hx : 1 ≤ X) (ht : 0 < T) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (c : ℕ → ℕ) (p : ℕ → ℤ × ℤ → ℤ → ℂ)
    (hp : ∀ q ∈ unitModuli X θ c, ∀ w ∈ directions X θ, Kernel X q w (p q w)) :
    ∑ q ∈ unitModuli X θ c, |bilinear X θ q (c q)| ≤
      192 * X * (1 + Real.log (4 * X)) ^ 64 * (Real.log X ^ 4 / T) +
      T * (∑ q ∈ unitModuli X θ c, ∑ w ∈ directions X θ, energy X q (c q) w (p q w)) := by
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right (window_count hx hθ hθ' c
    (directions X θ)) (by positivity : 0 ≤ Real.log X ^ 4 / T)) _)
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hq' := (mem_Icc.mp (mem_filter.mp hq).1).1
  rw [← Real.norm_eq_abs, ← Complex.norm_real, bilinear_eq_lines hx, sum_mul, mul_sum, ← sum_add_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum fun w hw => line_cost hx ht hq' (c q) hw (hp q hq w hw))

theorem second_estimate {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (h : EnergySaving θ) :
    UnitEstimate θ fun X => secondSum X θ := by
  intro j
  let m := 68 + (j + 1)
  filter_upwards [eventually_gt_atTop 1, log_large (1 + Real.log 4),
    log_large (192 * 2 ^ 64 + 1), h (m + (j + 1))] with X hx hl hl' he
  intro c
  obtain ⟨p, hp, he⟩ := he c
  have hlog := Real.log_pos hx
  have hx' : 0 < X := by linarith
  have hu : 1 + Real.log (4 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) hx'.ne']; linarith
  have hu' : 0 ≤ 1 + Real.log (4 * X) := by linarith [Real.log_nonneg (show 1 ≤ 4 * X by linarith)]
  simp_rw [secondSum_eq_bilinear hx.le]
  refine (bilinear_bound hx.le (by positivity : 0 < Real.log X ^ m) hθ hθ' c p hp).trans ?_
  calc
    _ ≤ 192 * X * (2 * Real.log X) ^ 64 * (Real.log X ^ 4 / Real.log X ^ m) +
        Real.log X ^ m * (X / Real.log X ^ (m + (j + 1))) := by gcongr
    _ = (192 * 2 ^ 64 + 1) * (X / Real.log X ^ (j + 1)) := by
      rw [pow_add _ m, show Real.log X ^ m = Real.log X ^ 68 * Real.log X ^ (j + 1) from pow_add _ _ _,
        mul_pow]
      field_simp
    _ ≤ Real.log X * (X / Real.log X ^ (j + 1)) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
