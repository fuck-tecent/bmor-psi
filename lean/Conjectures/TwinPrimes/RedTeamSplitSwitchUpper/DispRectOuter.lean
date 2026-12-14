import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyadicInput
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispLowAssemble

open Finset Filter Real Dyadic2k.RI
open scoped BigOperators

namespace TwinSwitch.Disp

private theorem exponent_limits {t q r s : ℝ} (ht : 9/20 ≤ t) (ht' : t ≤ 49/100)
    (h : Sieve.AnalyticShape (Sieve.binSlack/2) t q r s) :
    q ≤ 1 ∧ r ≤ 1 ∧ s ≤ 1 := by
  have hmargin : 0 ≤ Sieve.binSlack/2 := by unfold Sieve.binSlack; positivity
  have hq := h.q_nonneg
  have hr := h.r_nonneg
  have hs := h.s_nonneg
  have h₁ := h.short
  have h₂ := h.secondSpectral
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem floor_rpow_bound {X : ℕ} (hX : 1 ≤ (X:ℝ)) {a : ℝ} (ha : a ≤ 1) :
    (⌊(X:ℝ)^a⌋₊ : ℝ) ≤ X :=
  (Nat.floor_le (by positivity)).trans ((rpow_le_rpow_of_exponent_le hX ha).trans_eq (rpow_one _))

private theorem dyad_rpow_bound {D X : ℕ} {a : ℝ} {j : ℕ}
    (hX : 1 ≤ (X:ℝ)) (ha : 0 ≤ a) (hD : D = ⌊(X:ℝ)^a⌋₊)
    (hj : j ∈ dyadIndices D) :
    ((2^j : ℕ) : ℝ) ≤ 2*(X:ℝ)^a := by
  have hp : 1 ≤ (X:ℝ)^a := Real.one_le_rpow hX ha
  have hD₁ : 1 ≤ D := by rw [hD]; exact Nat.le_floor hp
  have hD₂ : (D:ℝ) ≤ (X:ℝ)^a := by rw [hD]; exact Nat.floor_le (by positivity)
  have h := dyad_scale_le hj
  rw [max_eq_right hD₁] at h
  exact ((show ((2^j:ℕ):ℝ) ≤ D by exact_mod_cast h).trans hD₂).trans (by linarith)

private theorem dyad_alpha_odd (D j : ℕ) (α : ℕ → ℂ) (n : ℕ) (hn : ¬Odd n) :
    dyadWeight D j α n = 0 :=
  ite_eq_right (fun h : dyadCut D j n => hn h.2.2)

private theorem dyad_beta_odd (D₂ D₃ j k : ℕ) (β : ℕ → ℕ → ℂ) (v w : ℕ)
    (hn : ¬Odd (v*w)) : dyadPairWeight D₂ D₃ j k β v w = 0 :=
  ite_eq_right (fun h : dyadCut D₂ j v ∧ dyadCut D₃ k w => hn (h.1.2.2.mul h.2.2.2))

private theorem dyad_beta_ne_zero (D₂ D₃ j k : ℕ) (β : ℕ → ℕ → ℂ) {v w : ℕ}
    (h : dyadPairWeight D₂ D₃ j k β v w ≠ 0) : β v w ≠ 0 := by
  intro hvw
  exact h (by simp [dyadPairWeight,hvw])

private theorem log_loss {X A : ℕ} {C : ℝ} (hX : 1 ≤ log (X:ℝ)) (hC : 0 ≤ C) :
    ((2 + (log 2)⁻¹) * log (X:ℝ))^3 * (C*X/(log (X:ℝ))^(A+4)) ≤
      ((2 + (log 2)⁻¹)^3*C)*X/(log (X:ℝ))^A := by
  have hL : 0 < log (X:ℝ) := by linarith
  rw [pow_add, mul_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpow : (log (X:ℝ))^3 ≤ (log (X:ℝ))^4 :=
    pow_le_pow_right₀ hX (by norm_num)
  calc
    _ = ((2 + (log 2)⁻¹)^3*C)*X*(log (X:ℝ))^A*(log (X:ℝ))^3 := by ring
    _ ≤ ((2 + (log 2)⁻¹)^3*C)*X*(log (X:ℝ))^A*(log (X:ℝ))^4 :=
      mul_le_mul_of_nonneg_left hpow
        (by positivity : 0 ≤ ((2 + (log 2)⁻¹)^3*C)*X*(log (X:ℝ))^A)
    _ = _ := by ring

private theorem high_global (h : DyadicHighDistribution) (u : ℝ) (hu : 0 < u) (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (t q r s : ℝ) (N U V : ℕ) (I : Finset ℕ),
        9/20 ≤ t → t ≤ 49/100 → Sieve.AnalyticShape (Sieve.binSlack/2) t q r s →
        (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
        X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
        (∀ p ∈ I, p.Prime ∧ N < p ∧ p ≤ 2*N) →
        ∀ (α : ℕ → ℂ) (β : ℕ → ℕ → ℂ),
          (∀ n, ‖α n‖ ≤ (n.divisors.card : ℝ)^B) →
          (∀ v w, ‖β v w‖ ≤ ((v*w).divisors.card : ℝ)^B) →
          (∀ v w, β v w ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ v*w → (X : ℝ)^u ≤ (p : ℝ)) →
          ‖∑ u ∈ oddModuli ⌊(X:ℝ)^q⌋₊, ∑ v ∈ oddModuli ⌊(X:ℝ)^r⌋₊,
              ∑ w ∈ oddModuli ⌊(X:ℝ)^s⌋₊,
                α u*β v w*highRect I (Sieve.ordinary U V) (u*v*w) (blockCutoff X (A+4) B)‖ ≤
            C*X/(log (X:ℝ))^A := by
  obtain ⟨C,hC,hev⟩ := h u hu (A+4) B
  let K : ℝ := 2 + (log 2)⁻¹
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K^3*C,by positivity,?_⟩
  have hlog : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hev, hlog.eventually_ge_atTop (1:ℝ), eventually_ge_atTop (1:ℕ)] with X hbox hL hX
  intro t q r s N U V I ht ht' hshape hn hn' hNU hNU' hUV hUV' hI α β hα hβ hrough
  let D₁ : ℕ := ⌊(X:ℝ)^q⌋₊
  let D₂ : ℕ := ⌊(X:ℝ)^r⌋₊
  let D₃ : ℕ := ⌊(X:ℝ)^s⌋₊
  let L := blockCutoff X (A+4) B
  let E := fun u v w => highRect I (Sieve.ordinary U V) (u*v*w) L
  let err := C*X/(log (X:ℝ))^(A+4)
  have hX' : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have hE : 0 ≤ err := by dsimp [err]; positivity
  obtain ⟨hq,hr,hs⟩ := exponent_limits ht ht' hshape
  have hsum : ‖∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      α u*β v w*E u v w‖ ≤ (dyadIndices D₁).card*(dyadIndices D₂).card*(dyadIndices D₃).card*err := by
    apply norm_sum_dyad_linked_le
    intro i hi j hj k hk
    have hb₁ := dyad_rpow_bound hX' hshape.q_nonneg (rfl : D₁ = _) hi
    have hb₂ := dyad_rpow_bound hX' hshape.r_nonneg (rfl : D₂ = _) hj
    have hb₃ := dyad_rpow_bound hX' hshape.s_nonneg (rfl : D₃ = _) hk
    apply hbox t q r s N U V (2^i) (2^j) (2^k) I
      ht ht' hshape hn hn' hNU hNU' hUV hUV' hI
      (dyad_scale_pos i) hb₁ (dyad_scale_pos j) hb₂ (dyad_scale_pos k) hb₃
    · exact fun n => (norm_dyadWeight_le D₁ i α n).trans (hα n)
    · exact dyad_alpha_odd D₁ i α
    · exact fun v w => (norm_dyadPairWeight_le D₂ D₃ j k β v w).trans (hβ v w)
    · exact dyad_beta_odd D₂ D₃ j k β
    · exact fun v w hb => hrough v w (dyad_beta_ne_zero D₂ D₃ j k β hb)
  have hcard (D : ℕ) (hD : (D:ℝ) ≤ X) : ((dyadIndices D).card : ℝ) ≤ K*log (X:ℝ) :=
    dyadIndices_card_le_log hX' hL (by linarith)
  have hD₁ := hcard D₁ (floor_rpow_bound hX' hq)
  have hD₂ := hcard D₂ (floor_rpow_bound hX' hr)
  have hD₃ := hcard D₃ (floor_rpow_bound hX' hs)
  refine hsum.trans ((?_ : _ ≤ (K*log (X:ℝ))^3*err).trans (log_loss hL hC.le))
  rw [pow_succ, pow_two]
  gcongr

private theorem sum_rect_combine {I J : Finset ℕ} {D₁ D₂ D₃ L : ℕ}
    (α : ℕ → ℝ) (β : ℕ → ℕ → ℝ) (C₁ C₂ : ℝ)
    (hh : ‖∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      (α u : ℂ) * (β v w : ℂ) * highRect I J (u*v*w) L‖ ≤ C₁)
    (hl : ‖∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      (α u : ℂ) * (β v w : ℂ) * lowRect I J (u*v*w) L‖ ≤ C₂) :
    |∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      α u * β v w * discPrimeRect I J (u*v*w)| ≤ C₁+C₂ := by
  have hcoe : (↑(∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      α u * β v w * discPrimeRect I J (u*v*w)) : ℂ) =
      (∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
        (α u : ℂ) * (β v w : ℂ) * highRect I J (u*v*w) L) +
        (∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
        (α u : ℂ) * (β v w : ℂ) * lowRect I J (u*v*w) L) := by
    push_cast
    simp_rw [← Finset.sum_add_distrib, ← mul_add, highRect, sub_add_cancel]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcoe]
  exact (norm_add_le _ _).trans (add_le_add hh hl)

/-- Decompose the exact real discrepancy into the low and high conductor contributions. -/
theorem rectangleDistribution_of_dyadic (h : DyadicHighDistribution) :
    Sieve.RectangleDistribution := by
  intro u hu A B
  obtain ⟨C₁,hC₁,h₁⟩ := high_global h u hu A B
  obtain ⟨C₂,hC₂,h₂⟩ := norm_lowRect_shape A B (blockCutoffPower (A+4) B)
  refine ⟨C₁+C₂,by positivity,?_⟩
  filter_upwards [h₁,h₂] with X hh hl
  intro t q r s N U V I ht ht' hshape hn hn' hNU hNU' hUV hUV' hI α β hα hrough hβ
  let a (n : ℕ) : ℂ := α n
  let b (v w : ℕ) : ℂ := β v w
  have ha (n : ℕ) : ‖a n‖ ≤ (n.divisors.card : ℝ)^B := by
    simpa only [a,Complex.norm_real,Real.norm_eq_abs] using hα n
  have hb (v w : ℕ) : ‖b v w‖ ≤ ((v*w).divisors.card : ℝ)^B := by
    simpa only [b,Complex.norm_real,Real.norm_eq_abs] using hβ v w
  have hR (v w : ℕ) (hv : b v w ≠ 0) : ∀ p : ℕ, p.Prime → p ∣ v*w → (X:ℝ)^u ≤ (p:ℝ) :=
    hrough v w (fun hz => hv (by simp [b,hz]))
  have hL : (blockCutoff X (A+4) B : ℝ) ≤ (log (X:ℝ))^(blockCutoffPower (A+4) B) :=
    Nat.floor_le (pow_nonneg (Real.log_natCast_nonneg X) _)
  have hmargin : 0 ≤ Sieve.binSlack/2 := by unfold Sieve.binSlack; positivity
  have hhigh := hh t q r s N U V I ht ht' hshape hn hn' hNU hNU' hUV hUV' hI a b ha hb hR
  have hlow := hl t q r s N U V I (blockCutoff X (A+4) B)
    ht ht' hshape hmargin hn hn' hNU hNU' hUV hUV' hI hL a b ha hb
  refine (sum_rect_combine α β _ _ hhigh hlow).trans_eq ?_
  rw [add_mul, add_div]

end TwinSwitch.Disp
