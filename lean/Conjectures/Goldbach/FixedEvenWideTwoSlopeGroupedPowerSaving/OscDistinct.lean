import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.OscDefs
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.WaveApprox
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.CenterAvg
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.CellCong
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.PhaseReduce
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.OscSmooth

/-! Approximate the two-prime centered row by its truncated inverse phases. -/

open Finset
namespace Slope.Data

variable {p : Data}

private lemma use_pair
    {z a b c d e f g i j Y : ℝ} (hp : p.OKBase z a b c d e f g i j Y)
    {s t : ℕ} {C : Prop} (hs : s ∈ p.S) (ht : t ∈ p.S)
    (h : Y < (s : ℝ) → (s : ℝ) ≤ 2*Y → Y < (t : ℝ) → (t : ℝ) ≤ 2*Y → C) : C :=
  h (hp.s_lo s hs) (hp.s_hi s hs) (hp.s_lo t ht) (hp.s_hi t ht)

private lemma weak_pair
    {z a b c d e f g i j Y : ℝ} (hp : p.OKBase z a b c d e f g i j Y)
    {s t : ℕ} (hs : s ∈ p.S) (ht : t ∈ p.S) :
    Y ≤ (s : ℝ) ∧ Y ≤ (t : ℝ) := ⟨(hp.s_lo s hs).le,(hp.s_lo t ht).le⟩

private lemma center_cost {s t : ℕ} (hp : p.OK) (hs : s ∈ p.S) (ht : t ∈ p.S) :
    1/(s:ℝ) + 1/(t:ℝ) ≤ 1 / p.X^94 := by
  have hx : 1 ≤ p.X := by linarith only [hp.big]
  have hx' : 0 < p.X := zero_lt_one.trans_le hx
  have hpow : 2 * p.X^94 ≤ p.X^10080 := by
    calc
      _ ≤ p.X * p.X^94 := mul_le_mul_of_nonneg_right
        (by linarith only [hp.big]) (by positivity)
      _ = p.X^95 := (pow_succ' p.X 94).symm
      _ ≤ _ := pow_le_pow_right₀ hx (by decide)
  calc
    _ ≤ 1 / p.X^10080 + 1 / p.X^10080 := add_le_add (one_div_le_one_div_of_le (by positivity) (weak_pair hp hs ht).1)
        (one_div_le_one_div_of_le (by positivity) (weak_pair hp hs ht).2)
    _ ≤ _ := by
      rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_add_one_eq_two]
      exact hpow

private lemma freq_cost (hp : p.OK) :
    ((freq ⌊p.X^180⌋₊).card : ℝ) * (1 / p.X^290) ≤ 1 / p.X^94 := by
  have hx : 1 ≤ p.X := by linarith only [hp.big]
  have hx' : 0 < p.X := zero_lt_one.trans_le hx
  have hcard (H : ℕ) : (freq H).card ≤ 2*H + 1 := by
    unfold freq
    refine card_erase_le.trans ?_
    rw [Int.card_Icc]
    omega
  have hcard' : ((freq ⌊p.X^180⌋₊).card : ℝ) ≤ 3 * p.X^180 := by
    have h := Nat.cast_le (α := ℝ) |>.mpr (hcard ⌊p.X^180⌋₊)
    push_cast at h
    linarith only [h, Nat.floor_le (show 0 ≤ p.X^180 by positivity), one_le_pow₀ (n := 180) hx]
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (3 * p.X^180) * p.X^94 := mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ = 3 * p.X^274 := by rw [mul_assoc, ← pow_add]
    _ ≤ p.X * p.X^274 := mul_le_mul_of_nonneg_right
      (by linarith only [hp.big]) (by positivity)
    _ = p.X^275 := (pow_succ' p.X 274).symm
    _ ≤ _ := pow_le_pow_right₀ hx (by decide)

private lemma atom_error (hp : p.OK) {f u y : ℕ} (hu : u ∈ p.U) (hv : p.valid f u y)
    {s t : ℕ} (hs : s ∈ p.ss (p.nth f u y)) (ht : t ∈ p.ss y) (hne : s ≠ t)
    {k : ℕ} (hks : Nat.ModEq s k (p.res u (p.nth f u y) s)) (hkt : Nat.ModEq t k (p.res u y t))
    (h : ℤ) (hh : h ∈ freq ⌊p.X^180⌋₊) :
    ‖p.L s * (wave p.D (s*t) h * e ((h:ℝ)*k/((s:ℝ)*t))) - p.atom f u y s t h‖ ≤
      1 / p.X^290 := by
  have hy := hp.y_pos _ (mem_filter.mp hv.1).1
  have hs' := (mem_filter.mp hs).1
  have ht' := (mem_filter.mp ht).1
  have hps := hp.prime s hs'
  have hpt := hp.prime t ht'
  have htc := ((hp.s_b t ht').mul_right
    ((hpt.coprime_iff_not_dvd).mpr (mem_filter.mp ht).2)).mul_right
      ((Nat.coprime_primes hpt hps).mpr hne.symm)
  have hd := (res_iff hp ht u k).mp hkt
  have hred := inv_reduce p.b y s t k _ _ h hp.b_pos hy hps.pos hpt.pos htc hks hd
  change _ = _ * p.phase f u y s t h at hred
  have he (x : ℝ) : ‖e x‖ = 1 := by simp [e, Complex.norm_exp]
  have hnorm : ‖p.phase f u y s t h‖ = 1 := he _
  rw [hred, atom, weight, ← mul_assoc (wave _ _ _), ← mul_assoc (p.L s),
    ← mul_assoc (p.L s), ← sub_mul, mul_assoc (p.L s), mul_assoc (p.L s), ← mul_sub,
    ← mul_sub, norm_mul, hnorm, mul_one, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hp.L_le s)).trans
    (smooth_approx hp hu hv.1 hs' ht' h hh)

theorem distinct_bound (hp : p.OK) {f u y : ℕ} (hu : u ∈ p.U) (hv : p.valid f u y)
    {s t : ℕ} (hs : s ∈ p.ss (p.nth f u y)) (ht : t ∈ p.ss y) (hne : s ≠ t) :
    ‖p.L s * tri p.D (fun k => center s (p.res u (p.nth f u y) s) k * center t (p.res u y t) k)
      - ∑ h ∈ freq ⌊p.X^180⌋₊, p.atom f u y s t h‖ ≤ 3 / p.X^94 := by
  have hs' := (mem_filter.mp hs).1
  have ht' := (mem_filter.mp ht).1
  have hps := hp.prime s hs'
  have hpt := hp.prime t ht'
  have hst := (Nat.coprime_primes hps hpt).mpr hne
  obtain ⟨k,hks,hkt⟩ := Nat.chineseRemainder hst (p.res u (p.nth f u y) s) (p.res u y t)
  have hx : 0 < p.X := by linarith only [hp.big]
  have hd : 0 < p.D := Nat.cast_pos.mp ((pow_pos hx _).trans_le hp.D_lo)
  have h₁ := (tri_center hd hps.pos hpt.pos hst hks hkt).trans (center_cost hp hs' ht')
  have h₂ := use_pair hp hs' ht' (tri_approx hp.big hp.D_lo hp.D_hi) k
  have h₃ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
  let v := fun h : ℤ => wave p.D (s*t) h * e ((h:ℝ)*k/((s:ℝ)*t))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (p.L s * ∑ h ∈ freq ⌊p.X^180⌋₊, v h) _).trans ?_
  rw [← mul_sub, norm_mul]
  have h₄ : ‖p.L s * ∑ h ∈ freq ⌊p.X^180⌋₊, v h -
      ∑ h ∈ freq ⌊p.X^180⌋₊, p.atom f u y s t h‖ ≤ 1 / p.X^94 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun h hh =>
      atom_error hp hu hv hs ht hne hks hkt h hh).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    exact freq_cost hp
  refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hp.L_le s)).trans h₃) h₄).trans ?_
  apply le_of_eq
  ring

end Slope.Data
