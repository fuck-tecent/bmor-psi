import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortScale
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortDifference
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortLong
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortPrime

namespace GranTwist
open Mr2016 Finset Filter

private theorem good_char {g : ℕ → ℂ} (hg : good g) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : good (fun n => g n * χ (n:ZMod q)) := by
  constructor
  · intro n
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)).trans
      ((mul_one _).le.trans (hg.1 n))
  · intro m n
    dsimp only
    rw [hg.2, Nat.cast_mul, map_mul]
    ring

private theorem average_point {z w : ℂ} {t : ℝ} (ht : 1 ≤ t) (hw : ‖w‖ ≤ 1/t) :
    ‖z‖^2 ≤ 2 * ‖z - w‖^2 + 2 / t := by
  have hw1 : ‖w‖ ≤ 1 := hw.trans (one_div_le_one_div_of_le zero_lt_one ht |>.trans_eq
    (one_div_one : (1:ℝ) / 1 = 1))
  have hw2 : ‖w‖^2 ≤ 1/t := (pow_le_of_le_one (norm_nonneg _) hw1
    (show (2:ℕ) ≠ 0 by decide)).trans hw
  have hz : ‖z‖ ≤ ‖z-w‖ + ‖w‖ := norm_le_norm_sub_add z w
  rw [show 2 / t = 2 * (1 / t) by ring]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2, hw2, sq_nonneg (‖z-w‖ - ‖w‖)]

private theorem average_bound {a : ℕ → ℂ} {Z ℓ h : ℕ} {t C : ℝ}
    (hZ : 1 ≤ Z) (ht : 1 ≤ t)
    (hd : (∑ x ∈ Icc Z (2*Z), ‖shortLong a x ℓ h‖ ^ 2) ≤ C * Z / t)
    (hl : ∀ x : ℕ, Z ≤ x → x ≤ 2*Z → ‖winSum a x h‖ ≤ (h:ℝ) / t) :
    (∑ x ∈ Icc Z (2*Z), ‖winSum a x ℓ / (ℓ:ℂ)‖ ^ 2) ≤ (2*C + 4) * Z / t := by
  calc
    _ ≤ ∑ x ∈ Icc Z (2*Z), (2 * ‖shortLong a x ℓ h‖ ^ 2 + 2 / t) := by
      refine sum_le_sum fun x hx => average_point (w:=winSum a x h / (h:ℂ)) ht ?_
      rw [norm_div, Complex.norm_natCast]
      rcases Nat.eq_zero_or_pos h with he|hp
      · rw [he, Nat.cast_zero, div_zero]
        exact one_div_nonneg.mpr (zero_le_one.trans ht)
      rw [div_le_iff₀ (by positivity), one_div_mul_eq_div]
      exact hl x (mem_Icc.mp hx).1 (mem_Icc.mp hx).2
    _ ≤ 2 * (C * Z / t) + (2 * (Z:ℝ)) * (2 / t) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      refine add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num))
        (mul_le_mul_of_nonneg_right ?_ (div_nonneg (by norm_num) (zero_le_one.trans ht)))
      rw [Nat.card_Icc]
      exact_mod_cast (show 2*Z+1-Z ≤ 2*Z by omega)
    _ = _ := by ring

theorem char_window (hGRH : GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, shortRange X H →
      ∀ T : ℝ, X ^ (21/20:ℝ) ≤ |T| → |T| ≤ X^4 →
      ∀ g : ℕ → ℂ, good g → primePhase g H T →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ wPar H →
      ∀ Z ℓ : ℕ, X ^ (1/2:ℝ) ≤ Z → (Z:ℝ) ≤ 3*X →
        smallQ H ≤ ℓ → (ℓ:ℝ) ≤ 2*H →
        (∑ x ∈ Icc Z (2*Z), ‖winSum (fun n => masked X H g n * χ (n : ZMod q)) x ℓ /
          (ℓ:ℂ)‖ ^ 2) ≤ C * Z / smallT X := by
  obtain ⟨C,hC,hd⟩ := short_difference
  refine ⟨2*C+4, by positivity, ?_⟩
  filter_upwards [hd, long_estimate, prime_input hGRH, scale, eventually_ge_atTop 1]
    with X hD hL hP hs hX
  intro H hH T hl hu g hg gp q hq0 χ hq Z ℓ hZ hZu hℓ hℓu
  have sc := hs H hH
  obtain ⟨h₁,h₂,h₃⟩ := hP H sc T hl hu g gp q χ hq
  have hdif := hD H hH _ (good_char hg χ) h₁ h₂ Z ℓ hZ hZu hℓ hℓu
  have hlong := hL H hH _ (good_char hg χ) (fun y y' hy hv hyy hy' _ => h₃ y y' hy hv hyy hy') Z
  have hpos : 1 ≤ Z := by exact_mod_cast (Real.one_le_rpow hX (by norm_num)).trans hZ
  have hM : (fun n => masked X H g n * χ (n:ZMod q)) =
      masked X H (fun n => g n * χ (n:ZMod q)) := by
    funext n
    exact mul_assoc _ _ _
  rw [hM]
  exact average_bound hpos (one_le_pow₀ sc.lx) hdif (fun x => hlong x hZ hZu)

end GranTwist
