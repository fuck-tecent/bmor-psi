import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.Ramare
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortScale
import Conjectures.Goldbach.GranvilleUniformHighTwistSmoothPairPrefixDecay.ShortMask
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! A long-window estimate for the one-scale Matomäki–Radziwiłł mask.
The definitions of the indicator and window sum are those of the public
MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Base module.
-/

noncomputable section
namespace GranTwist

open Filter Finset Mr2016

private lemma long_budget {X t : ℝ} (hX : 1 ≤ X) (ht : 100 ≤ t)
    (hlog : Real.log X ≤ t) {Z x : ℕ} (hZ : 2*t^3 ≤ Z) (hx : x ≤ 2*Z) :
    8*(x:ℝ)/t^6 * (1 + Real.log (10*X)) ≤ (⌊(Z:ℝ)/t^3⌋₊:ℝ)/t := by
  have ht0 : 0 < t := by linarith only [ht]
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hlog' : 1 + Real.log (10*X) ≤ 2*t := by
    rw [Real.log_mul (by norm_num) hX0.ne']
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10), ht, hlog]
  let k := ⌊(Z:ℝ)/t^3⌋₊
  have hk : (Z:ℝ) ≤ 2*k*t^3 := by
    have h2 : 2 ≤ (Z:ℝ)/t^3 := (le_div_iff₀ (by positivity)).mpr hZ
    rw [← div_le_iff₀ (by positivity)]
    have hk' : (Z:ℝ)/t^3 < (k:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [h2, hk']
  have hx' : (x:ℝ) ≤ 2*(2*k*t^3) := by
    have hx0 : (x:ℝ) ≤ 2*(Z:ℝ) := by exact_mod_cast hx
    linarith only [hx0, hk]
  calc 8*(x:ℝ)/t^6 * (1 + Real.log (10*X))
      ≤ 8*(x:ℝ)/t^6 * (2*t) := mul_le_mul_of_nonneg_left hlog' (by positivity)
    _ ≤ 8*(2*(2*k*t^3))/t^6 * (2*t) := by gcongr
    _ = ((k:ℝ)/t) * (64/t) := by field_simp; ring
    _ ≤ (k:ℝ)/t := mul_le_of_le_one_right (by positivity)
      ((div_le_one ht0).mpr (by linarith only [ht]))

private lemma long_scale {X : ℝ} (hl : 100 ≤ Real.log X) :
    100 ≤ smallT X ∧ Real.log X ≤ smallT X ∧ 2 * (smallT X ^ 6)^4 ≤ smallP X := by
  have h₁ : Real.log X ≤ smallT X :=
    le_self_pow₀ (by linarith only [hl]) (by decide : 100 ≠ 0)
  have ht := hl.trans h₁
  refine ⟨ht, h₁, ?_⟩
  rw [show smallP X = (smallT X)^60 from by rw [smallP_eq, smallT, ← pow_mul],
    ← pow_mul]
  have ht1 : 1 ≤ smallT X := by linarith only [ht]
  calc 2 * smallT X ^ (6*4)
      ≤ smallT X * smallT X ^ (6*4) :=
        mul_le_mul_of_nonneg_right (by linarith only [ht]) (by positivity)
    _ = smallT X ^ (6*4+1) := (pow_succ' _ _).symm
    _ ≤ smallT X ^ 60 := pow_le_pow_right₀ ht1 (by decide)

private lemma mask_hits {X H : ℝ} (hs : Scale X H) (f : ℕ → ℂ) (n : ℕ) :
    masked X H f n =
      if (((Icc ⌈smallP X⌉₊ ⌊smallQ H⌋₊).filter Nat.Prime).filter
        (fun p => p ∣ n)).Nonempty then f n else 0 := by
  have hQ : 0 < smallQ H := (Real.exp_pos 1).trans_le (hs.expP.trans hs.PQ)
  have he : (((Icc ⌈smallP X⌉₊ ⌊smallQ H⌋₊).filter Nat.Prime).filter
        (fun p => p ∣ n)).Nonempty ↔
      ¬ ∀ p : ℕ, p.Prime → smallP X ≤ (p:ℝ) → (p:ℝ) ≤ smallQ H → ¬p ∣ n := by
    simp only [Finset.Nonempty, mem_filter, mem_Icc, Nat.ceil_le, Nat.le_floor_iff hQ.le]
    push Not
    exact exists_congr fun p => by tauto
  rw [masked, hs.ind, roughInd]
  by_cases hn : ∀ p : ℕ, p.Prime → smallP X ≤ (p:ℝ) → (p:ℝ) ≤ smallQ H → ¬p ∣ n
  · rw [ite_eq_left hn, ite_eq_right (fun h => he.mp h hn)]
    norm_num
  · rw [ite_eq_right hn, ite_eq_left (he.mpr hn)]
    norm_num

/-- The prime sums used here have no weight and stop at the top of the
prime band. With `t = (log X)^100` and `P = t^60`, a loss of `1 + log (10 X)`
in each harmonic sum leaves enough room for the integer part of `Z/t^3`. -/
theorem long_estimate :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, shortRange X H →
      ∀ f : ℕ → ℂ, good f →
        (∀ y y' : ℝ, smallP X/2 ≤ y → y ≤ smallQ H → y ≤ y' → y' ≤ 2*y →
          y' ≤ smallQ H →
          ‖∑ p ∈ (Ioc ⌊y⌋₊ ⌊y'⌋₊).filter Nat.Prime, f p‖ ≤ 2*y*y^(-(1/4:ℝ))) →
        ∀ Z x : ℕ, X ^ (1/2:ℝ) ≤ Z → (Z:ℝ) ≤ 3*X → Z ≤ x → x ≤ 2*Z →
          let h₂ := ⌊(Z:ℝ) / smallT X ^ 3⌋₊
          ‖winSum (masked X H f) x h₂‖ ≤ (h₂:ℝ) / smallT X := by
  filter_upwards [scale, eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 100)] with X hs hX hl
  intro H hH f hf hpr Z x hZ hZ' hx hx'
  let h₂ := ⌊(Z:ℝ) / smallT X ^ 3⌋₊
  specialize hs H hH
  obtain ⟨ht, hlog, hP⟩ := long_scale hl
  have ht1 : 1 ≤ smallT X := by linarith only [ht]
  have hQ : 0 < smallQ H := (Real.exp_pos 1).trans_le (hs.expP.trans hs.PQ)
  have hQR : smallQ H ≤ 10*X := by linarith only [hX, hs.QH, hs.HX]
  have hZt : 2 * smallT X ^ 3 ≤ Z := by
    refine le_trans ?_ (hs.HZ.trans hZ)
    exact mul_le_mul_of_nonneg_right (by linarith only [hH.1]) (pow_nonneg (zero_le_one.trans ht1) _)
  have hh : h₂ ≤ Z := Nat.floor_le_of_le
    (div_le_self (by positivity) (one_le_pow₀ ht1))
  have hR : ((x+h₂:ℕ):ℝ) ≤ 10*X := by
    have h : (x+h₂:ℕ) ≤ 3*Z := by omega
    have h' : ((x+h₂:ℕ):ℝ) ≤ 3*(Z:ℝ) := by exact_mod_cast h
    linarith only [h', hZ', hX]
  simp only [winSum, mask_hits hs]
  exact (Ramare.estimate ht1 hP hQ (by linarith only [hX] : 1 ≤ 10*X) hQR hf.1 hf.2
    hpr (hh.trans hx) hR).trans (long_budget hX ht hlog hZt hx')

end GranTwist
