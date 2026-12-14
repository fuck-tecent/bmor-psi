import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.LossDensity
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.ReverseRosser

/-! A uniform bound for the normalized loss charged to a stopped prime set.
The slack in the level allows the nonintegral cut to be rounded down.
A residual prime is strictly smaller than the last stopped prime. -/

open Finset Filter Dyadic2k.RI WangSieve
noncomputable section
namespace Wang2.Cut

private lemma rest_bounds {M m N : ℕ} {y t θ : ℝ} (hN : 1 < (N:ℝ))
    (hM : 0 < M) (he : (N:ℝ)^y = M) (hm : (N:ℝ)^t = m)
    (hθ : y + 2*t ≤ θ) :
    let d := (⌊(N:ℝ)^θ⌋₊ - 1) / M
    (∀ p : ℕ, p < m → p^2 ≤ d) ∧ (d:ℝ) ≤ (N:ℝ)^(θ - y) := by
  have hn : 0 < (N:ℝ) := by linarith
  have hs : M * m^2 ≤ ⌊(N:ℝ)^θ⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul, Nat.cast_pow, ← hm, ← he, ← Real.rpow_mul_natCast hn.le,
      ← Real.rpow_add hn]
    apply Real.rpow_le_rpow_of_exponent_le hN.le
    push_cast
    linarith
  intro d
  constructor
  · intro p hp
    apply (Nat.le_div_iff_mul_le hM).mpr
    have hpm := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left hp (by decide : 2 ≠ 0)) hM
    rw [Nat.mul_comm (m^2)] at hpm
    omega
  rw [Real.rpow_sub hn, he]
  apply (le_div_iff₀ (by positivity : 0 < (M:ℝ))).mpr
  have hd : d * M ≤ ⌊(N:ℝ)^θ⌋₊ :=
    (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
  exact (show (d:ℝ) * M ≤ (⌊(N:ℝ)^θ⌋₊:ℝ) by exact_mod_cast hd).trans
    (Nat.floor_le (by positivity))

private lemma price_rate {s t Δ : ℝ}
    (ht : 0.01 ≤ t) (hΔ : 0 ≤ Δ) (hd : Δ ≤ t/2)
    (he : s*t = 2*t + Δ + 1/10^8) :
    2 ≤ s ∧ s ≤ 3 ∧ 0 ≤ (3.563 * Real.log (s-1) + 0.007) / s ∧
      (1.125 / t) * ((3.563 * Real.log (s-1) + 0.007) / s) ≤
      (4.009 * (Δ/t) + 0.008) / (2*t) := by
  have ht' : 0 < t := by linarith
  have h₂ : 2 ≤ s := le_of_mul_le_mul_right (by linarith) ht'
  have h₃ : s ≤ 3 := le_of_mul_le_mul_right (by linarith) ht'
  have hs : 0 < s := by linarith
  have hl : 0 ≤ Real.log (s-1) := Real.log_nonneg (by linarith)
  have hu : Real.log (s-1) ≤ Δ/t + 0.000001 := by
    apply (Real.log_le_sub_one_of_pos (by linarith : 0 < s-1)).trans
    rw [← sub_le_iff_le_add, le_div_iff₀ ht']
    linarith
  refine ⟨h₂,h₃,by positivity,?_⟩
  calc
    _ ≤ (1.125 / t) * ((3.563 * Real.log (s-1) + 0.007) / 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by norm_num) h₂)
        (by positivity)
    _ = (1.125 * (3.563 * Real.log (s-1) + 0.007)) / (2*t) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (by linarith only [hu, div_nonneg hΔ ht'.le]) (by positivity)

theorem lost_price_tight :
    ∀ᶠ N : ℕ in atTop, ∀ {η z θ : ℝ} {F : Finset ℕ},
      η ≤ 1/10^10 → z ≤ 1 → θ ≤ 0.582 →
      F ⊆ band η z N → ∀ hF : F.Nonempty,
      let t := Real.log (F.min' hF) / Real.log N
      let Δ := θ - (∑ p ∈ F, Real.log p / Real.log N) - 2*t
      0.01 ≤ t → 0 ≤ Δ → Δ ≤ t/2 →
      lost (band η z N) ⌊(N:ℝ)^θ⌋₊ F * densityLimit z ≤
        rosserDensityProduct (band η z N) * ((∏ q ∈ F, 1 / ((q:ℝ)-1)) *
          ((4.009*(Δ/t)+0.008)/(2*t))) := by
  filter_upwards [eventually_gt_atTop 1, remain_density,
    Reverse.reverse_bound (by norm_num : (0:ℝ) < 1/10^8)]
    with N hN hden hrev η z θ F hη hz hθ hf hF t Δ ht hΔ hd
  let P := band η z N
  let U := remain P F
  let M := ∏ p ∈ F, p
  let m := F.min' hF
  let D := ⌊(N:ℝ)^θ⌋₊
  let d := (D - 1) / M
  let y := ∑ p ∈ F, Real.log p / Real.log N
  let s := (θ - y + 1/10^8) / t
  let w := ∏ p ∈ F, 1 / ((p:ℝ)-1)
  let b := (3.563 * Real.log (s-1) + 0.007) / s
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := by linarith
  have hm : m ∈ P := hf (F.min'_mem hF)
  have hm' := (band_gt hm).1.pos
  have ht' : 0 < t := by linarith
  have htz : t ≤ z := price_log_le hN' hm
  have hP : 0 ≤ rosserDensityProduct P :=
    rosserDensityProduct_nonneg P (fun p hp => (band_gt hp).2)
  have hw : 0 ≤ w := prod_nonneg (fun p hp => (phiWeight_bounds (band_gt (hf hp)).2).1)
  have hz' : 0 < z := ht'.trans_le htz
  have hdz : 0 ≤ densityLimit z := by unfold densityLimit; positivity
  have hy : 0 ≤ y := sum_nonneg (fun p _ =>
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos hN').le)
  have hM : 0 < M := prod_pos (fun p hp => (band_gt (hf hp)).1.pos)
  have hy' : (N:ℝ)^y = M := by
    unfold y M
    rw [Real.rpow_sum_of_pos hn, Nat.cast_prod]
    exact prod_congr rfl (fun p hp => price_pow_log hN' (band_gt (hf hp)).1.pos)
  have hm'pow : (N:ℝ)^t = m := price_pow_log hN' hm'
  have hdiff : Δ = θ - y - 2*t := rfl
  obtain ⟨hsq,hdL⟩ := rest_bounds hN' hM hy' hm'pow (show y + 2*t ≤ θ by linarith)
  have hdpos : 0 < d := lt_of_lt_of_le (show 0 < (1:ℕ)^2 by decide)
    (hsq 1 (by have := (band_gt hm).2; omega))
  have hv : s*t = θ - y + 1/10^8 := div_mul_cancel₀ _ ht'.ne'
  obtain ⟨h₂,h₃,hb,hprice⟩ := price_rate ht hΔ hd
    (show s*t = 2*t + Δ + 1/10^8 by linarith)
  have hU (p) (hp : p ∈ U) : Nat.Prime p ∧ 2 < p ∧ p^2 ≤ d := by
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    exact ⟨(band_gt hp).1,(band_gt hp).2,hsq p (hu m (F.min'_mem hF))⟩
  have hfull (p) (hp : p ∈ band η t N) (hlt : (p:ℝ) < (N:ℝ)^t) : p ∈ U := by
    rw [hm'pow] at hlt
    obtain ⟨hp,ho,hp',hlo,hup⟩ := band_mem.mp hp
    have hpP : p ∈ P := band_mem.mpr ⟨hp,ho,hp',hlo,hup.trans
      (Real.rpow_le_rpow_of_exponent_le hN'.le htz)⟩
    rw [show U = P.filter (· < m) from remain_eq P hF]
    exact mem_filter.mpr ⟨hpP,by exact_mod_cast hlt⟩
  have hbound : (d:ℝ) ≤ (N:ℝ)^(s*t-1/10^8) := by
    rw [show s*t-1/10^8 = θ - y by linarith]
    exact hdL
  have htotal := hrev (η:=η) (a:=t) (s:=s) (P:=U) (d:=d)
    (by linarith only [hη]) ht' (by linarith) h₂ h₃ hU hfull hdpos hbound
  change w * oddTotientMass (d+1) (rosserArithmeticWeight U (d+1) false) * densityLimit z ≤
    rosserDensityProduct P * (w * _)
  calc
    _ ≤ w * (rosserDensityProduct U * b) * densityLimit z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htotal hw) hdz
    _ = w * (rosserDensityProduct U * densityLimit z) * b := by ring
    _ ≤ w * (rosserDensityProduct P * (1.125/t)) * b :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hden hz hf hF ht) hw) hb
    _ = rosserDensityProduct P * (w * (1.125/t * b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprice hw) hP

theorem lost_price :
    ∀ᶠ N : ℕ in atTop, ∀ {η z θ : ℝ} {F : Finset ℕ},
      η ≤ 1/10^10 → z ≤ 1 → θ ≤ 0.582 →
      F ⊆ band η z N → ∀ hF : F.Nonempty,
      let t := Real.log (F.min' hF) / Real.log N
      let Δ := θ - (∑ p ∈ F, Real.log p / Real.log N) - 2*t
      0.01 ≤ t → 0 ≤ Δ → Δ ≤ t/2 →
      lost (band η z N) ⌊(N:ℝ)^θ⌋₊ F * densityLimit z ≤
        rosserDensityProduct (band η z N) * ((∏ q ∈ F, 1 / ((q:ℝ)-1)) *
          ((4.01*(Δ/t)+0.009)/(2*t))) := by
  filter_upwards [lost_price_tight] with N he η z θ F hη hz hθ hf hF t Δ ht hΔ hd
  have hP := rosserDensityProduct_nonneg (band η z N) (fun p hp => (band_gt hp).2)
  have hw : 0 ≤ ∏ p ∈ F, 1 / ((p:ℝ)-1) :=
    prod_nonneg (fun p hp => (phiWeight_bounds (band_gt (hf hp)).2).1)
  have ht' : 0 < t := by linarith
  refine (he hη hz hθ hf hF ht hΔ hd).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hw) hP
  exact div_le_div_of_nonneg_right
    (show 4.009*(Δ/t)+0.008 ≤ 4.01*(Δ/t)+0.009 by
      linarith only [div_nonneg hΔ ht'.le]) (by positivity)

end Wang2.Cut
end
