import Mathlib
import Conjectures.Goldbach.ContinuousParseval

namespace SmallPrimeTruncation

open MeasureTheory
open scoped BigOperators Interval

private noncomputable def phase (t : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*t : ℝ) : ℂ) * Complex.I)

private noncomputable def fourier (X : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ p ∈ Finset.range (X+1), (w p : ℂ) * phase ((p : ℝ)*t)

private noncomputable def weight (z : ℝ) (p : ℕ) : ℝ :=
  if p.Prime ∧ z < (p : ℝ) then Real.log p else 0

private noncomputable def raw (X : ℕ) (z t : ℝ) : ℂ :=
  ∑ p ∈ (Finset.range (X+1)).filter (fun p : ℕ => p.Prime ∧ z < (p : ℝ)),
    (Real.log p : ℂ) * phase ((p : ℝ)*t)

private theorem raw_fourier (X : ℕ) (z t : ℝ) : raw X z t = fourier X (weight z) t := by
  classical
  unfold raw fourier
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p.Prime ∧ z < (p : ℝ) <;> simp [weight, h]

private theorem fourier_add_weights (X : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    fourier X (fun p => a p + b p) t = fourier X a t + fourier X b t := by
  simp [fourier, add_mul, Finset.sum_add_distrib]

private theorem fourier_sub_weights (X : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    fourier X (fun p => a p - b p) t = fourier X a t - fourier X b t := by
  simp [fourier, sub_mul, Finset.sum_sub_distrib]

private theorem fourier_cont (X : ℕ) (w : ℕ → ℝ) : Continuous (fourier X w) := by
  unfold fourier phase
  fun_prop

private theorem parseval (X : ℕ) (w : ℕ → ℝ) :
    (∫ t in (0:ℝ)..1, ‖fourier X w t‖^2) = ∑ p ∈ Finset.range (X+1), (w p)^2 :=
  Conjectures.Goldbach.ContinuousParseval X w

private theorem young_bound (u v scale : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : 0 < scale) :
    u*v ≤ scale*u^2+scale⁻¹*v^2 := by
  apply (mul_le_mul_iff_left₀ hl).mp
  have he : (scale*u^2+scale⁻¹*v^2)*scale = (scale*u)^2+v^2 := by
    calc _ = (scale*u)^2+(scale*scale⁻¹)*v^2 := by ring
         _ = _ := by rw [mul_inv_cancel₀ hl.ne', one_mul]
  rw [he]
  nlinarith [sq_nonneg (scale*u-v), mul_nonneg (mul_nonneg hl.le hu) hv]

private theorem integral_bound (X : ℕ) (a b : ℕ → ℝ) (N : ℤ) (B : Set ℝ)
    (scale : ℝ) (hl : 0 < scale) :
    ‖∫ t in (0:ℝ)..1, B.indicator (fun t =>
      fourier X a t * fourier X b t * phase (-(N : ℝ)*t)) t‖ ≤
      scale * (∑ p ∈ Finset.range (X+1), (a p)^2) +
      scale⁻¹ * (∑ p ∈ Finset.range (X+1), (b p)^2) := by
  classical
  have ha : Continuous (fun t => scale * ‖fourier X a t‖^2) :=
    continuous_const.mul ((fourier_cont X a).norm.pow 2)
  have hb : Continuous (fun t => scale⁻¹ * ‖fourier X b t‖^2) :=
    continuous_const.mul ((fourier_cont X b).norm.pow 2)
  calc
    _ ≤ ∫ t in (0:ℝ)..1, (scale*‖fourier X a t‖^2 + scale⁻¹*‖fourier X b t‖^2) := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Filter.Eventually.of_forall ?_)
        ((ha.add hb).intervalIntegrable _ _)
      intro t _
      by_cases ht : t ∈ B
      · rw [Set.indicator_of_mem ht, norm_mul, norm_mul]
        have he : ‖phase (-(N : ℝ)*t)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
        rw [he, mul_one]
        exact young_bound _ _ _ (norm_nonneg _) (norm_nonneg _) hl
      · rw [Set.indicator_of_notMem ht, norm_zero]
        exact add_nonneg (mul_nonneg hl.le (sq_nonneg _)) (mul_nonneg (inv_nonneg.mpr hl.le) (sq_nonneg _))
    _ = _ := by
      rw [intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, parseval, parseval]

private theorem weight_bounds {X p : ℕ} (hX : 1 ≤ X) (hp : p ≤ X) (z : ℝ) :
    0 ≤ weight z p ∧ weight z p ≤ Real.log X := by
  unfold weight
  split_ifs with h
  · have h1 : (1:ℝ) ≤ p := by exact_mod_cast h.1.one_le
    exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) (by exact_mod_cast hp)⟩
  · exact ⟨le_rfl, Real.log_nonneg (by exact_mod_cast hX)⟩

private theorem energy_small {X : ℕ} (hX : 1 ≤ X) {z : ℝ} (hz : 1 ≤ z) :
    (∑ p ∈ Finset.range (X+1), (weight 0 p - weight z p)^2) ≤
      2*z*(Real.log X)^2 := by
  classical
  let T := Finset.range (X+1)
  let U := T.filter (fun p : ℕ => (p : ℝ) ≤ z)
  have hcard : (U.card : ℝ) ≤ z+1 := by
    have sub : U ⊆ Finset.range (⌊z⌋₊+1) := by
      intro p hp
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (Finset.mem_filter.mp hp).2))
    have hc : (U.card : ℝ) ≤ ((⌊z⌋₊+1 : ℕ) : ℝ) := by
      exact_mod_cast (show U.card ≤ ⌊z⌋₊+1 by simpa using Finset.card_le_card sub)
    push_cast at hc
    linarith [Nat.floor_le (show 0 ≤ z by linarith)]
  calc
    _ ≤ ∑ p ∈ T, (if (p : ℝ) ≤ z then (Real.log X)^2 else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpx : p ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      obtain ⟨h0,h1⟩ := weight_bounds hX hpx 0
      by_cases hs : (p : ℝ) ≤ z
      · have he : weight z p = 0 := ite_eq_right (fun h => (not_lt.mpr hs) h.2)
        rw [ite_eq_left hs, he, sub_zero]
        exact pow_le_pow_left₀ h0 h1 2
      · have hh : z < (p : ℝ) := lt_of_not_ge hs
        have hp0 : 0 < (p : ℝ) := by linarith
        have he : weight 0 p = weight z p := by simp [weight,hh,hp0]
        simp [hs,he]
    _ = (U.card : ℝ)*(Real.log X)^2 := by
      rw [← Finset.sum_filter]
      simp [U]
    _ ≤ (z+1)*(Real.log X)^2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

private theorem energy_large {X : ℕ} (hX : 1 ≤ X) (z : ℝ) :
    (∑ p ∈ Finset.range (X+1), (weight 0 p + weight z p)^2) ≤
      8*(X : ℝ)*(Real.log X)^2 := by
  calc
    _ ≤ ∑ _p ∈ Finset.range (X+1), (2*Real.log X)^2 := by
      apply Finset.sum_le_sum
      intro p hp
      have hpx : p ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      obtain ⟨ha,ha'⟩ := weight_bounds hX hpx 0
      obtain ⟨hb,hb'⟩ := weight_bounds hX hpx z
      exact pow_le_pow_left₀ (add_nonneg ha hb) (by linarith) 2
    _ = ((X : ℝ)+1)*(2*Real.log X)^2 := by simp
    _ ≤ _ := by
      have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (Real.log X))]

end SmallPrimeTruncation

open SmallPrimeTruncation in
theorem Conjectures.Goldbach.RedBCircleSmallPrimeTruncationCost : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let S := fun (X : ℕ) (z : ℝ) (t : ℝ) =>
      ∑ p ∈ (Finset.range (X+1)).filter (fun (p : ℕ) => p.Prime ∧ z < (p : ℝ)),
        (Real.log p : ℂ)*e ((p : ℝ)*t)
    ∀ η : ℝ, 0 < η → η < 1 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      ∀ (N : ℤ) (B : Set ℝ), MeasurableSet B →
        ‖intervalIntegral (B.indicator (fun t =>
          ((S X 0 t)^2 - (S X ((X : ℝ)^(1-η)) t)^2) * e (-(N : ℝ)*t)))
            (0 : ℝ) 1 MeasureTheory.volume‖ ≤ C*(X : ℝ)^(1-η/2)*(Real.log X)^2) := by
  classical
  intro e S η hη hη1
  refine ⟨10, by norm_num, ?_⟩
  intro X hX N B hB
  let x : ℝ := X
  let z := x^(1-η)
  let scale := x^(η/2)
  have hx : 1 ≤ x := by change (1 : ℝ) ≤ X; exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : 0 < x := by linarith
  have hz : 1 ≤ z := Real.one_le_rpow hx (by linarith)
  have hs : 0 < scale := Real.rpow_pos_of_pos hx0 _
  have hzprod : scale*z = x^(1-η/2) := by
    change x^(η/2) * x^(1-η) = _
    rw [← Real.rpow_add hx0]
    congr 1 <;> ring
  have hxprod : scale⁻¹*x = x^(1-η/2) := by
    calc
      scale⁻¹*x = x^(-(η/2))*x^(1:ℝ) := by rw [Real.rpow_neg hx0.le, Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hx0]; congr 1 <;> ring
  let a : ℕ → ℝ := fun p => weight 0 p - weight z p
  let b : ℕ → ℝ := fun p => weight 0 p + weight z p
  have hzsmall := energy_small (X := X) (by omega) hz
  have hzlarge := energy_large (X := X) (by omega) z
  have heq (t : ℝ) : (raw X 0 t)^2 - (raw X z t)^2 =
      fourier X a t * fourier X b t := by
    rw [raw_fourier, raw_fourier]
    change _ = fourier X (fun p => weight 0 p-weight z p) t *
      fourier X (fun p => weight 0 p+weight z p) t
    rw [fourier_sub_weights, fourier_add_weights]
    ring
  change ‖∫ t in (0:ℝ)..1, B.indicator (fun t =>
    ((raw X 0 t)^2 - (raw X z t)^2) * phase (-(N : ℝ)*t)) t‖ ≤
    10*x^(1-η/2)*(Real.log X)^2
  simp_rw [heq]
  calc
    _ ≤ scale*(∑ p ∈ Finset.range (X+1), (a p)^2) +
        scale⁻¹*(∑ p ∈ Finset.range (X+1), (b p)^2) :=
      integral_bound X a b N B scale hs
    _ ≤ scale*(2*z*(Real.log X)^2) + scale⁻¹*(8*x*(Real.log X)^2) := by
      have hsmall : scale*(∑ p ∈ Finset.range (X+1), (a p)^2) ≤ scale*(2*z*(Real.log X)^2) :=
        mul_le_mul_of_nonneg_left hzsmall hs.le
      have hlarge : scale⁻¹*(∑ p ∈ Finset.range (X+1), (b p)^2) ≤ scale⁻¹*(8*x*(Real.log X)^2) :=
        mul_le_mul_of_nonneg_left hzlarge (inv_nonneg.mpr hs.le)
      linarith only [hsmall,hlarge]
    _ = (2*(scale*z)+8*(scale⁻¹*x))*(Real.log X)^2 := by ring
    _ = _ := by rw [hzprod,hxprod]; ring
