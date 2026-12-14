import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoGridSum
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPole
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleCombined
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoEnergyCS

/- TwoPBound -/
section

/-! L2 bound for the weighted dyadic shift operator and linearity of its Fourier wave. -/

namespace Lin2
open Finset MeasureTheory LinnikK3Outside.SteppedVariance

noncomputable section

private lemma norm_z_le (L : ℕ) (θ : ℝ) : ‖z L θ‖ ≤ 1 := by
  rw [z, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  simp only [norm_phase, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  by_cases h : L = 0
  · simp [h]
  · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h)]

private lemma mass_P_le {N : ℕ} {f : ℕ → ℝ} (hf : Small N f) (L : ℕ) :
    mass N (pad N L) (P L f) ≤ mass N N f := by
  rw [parseval, parseval, energy, energy]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ fun θ => ?_) (by positivity)
  · exact (((continuous_sharpSum (pad N L) (P L f)).norm.pow 2).intervalIntegrable 0 1).1
  · exact (((continuous_sharpSum N f).norm.pow 2).intervalIntegrable 0 1).1
  · dsimp only
    rw [fourier_P hf L θ, norm_mul]
    refine (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (norm_z_le L θ) (norm_nonneg _)) 2).trans_eq ?_
    rw [one_mul]

theorem mass_weighted_le {N : ℕ} {f : ℕ → ℝ} (hf : Small N f)
    (W : ℕ → ℝ) {B : ℝ} (hb : ∀ n, |W n| ≤ B) (L : ℕ) :
    mass N (pad N L) (weighted W L f) ≤ B^2 * mass N N f := by
  have hw : mass N (pad N L) (weighted W L f) ≤ B ^ 2 * mass N (pad N L) (P L f) := by
    unfold mass mean weighted
    refine (mul_le_mul_of_nonneg_left
      (sum_le_sum (g := fun n => B ^ 2 * P L f n ^ 2) fun n _ => ?_)
      (by positivity)).trans_eq ?_
    · rw [mul_pow, ← sq_abs (W n)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hb n) 2) (sq_nonneg _)
    · rw [← mul_sum]
      ring
  exact hw.trans (mul_le_mul_of_nonneg_left (mass_P_le hf L) (sq_nonneg B))

theorem wave_sub (W : ℕ → ℝ) (N L : ℕ) (f g : ℕ → ℝ) (x : ℝ) :
    wave W N L f x - wave W N L g x = wave W N L (fun n => f n - g n) x := by
  unfold wave sharpSum weighted P
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_sub_distrib]
  push_cast
  ring

end
end Lin2

end

/- TwoPoleEnergy -/
section

/-! Transfer the major-arc estimates from the half von Mangoldt weight
to the logarithmically weighted odd primes. The comparison only uses a
bound on the proxy over the chosen arcs. -/

namespace Lin2
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
noncomputable section

private theorem proxy_close {N : ℕ} {A : Set ℝ} (ha : A ⊆ line) {F G : ℝ → ℂ}
    (hf : Continuous F) (hg : Continuous G) {δ : ℝ} (hδ : 0 < δ) (hF : energy N A F ≤ 6)
    (he : (1+δ⁻¹) * energy N A (fun x => G x - F x) ≤ δ) :
    |energy N A F - energy N A G| ≤ 7*δ := by
  have h1 := energy_sub ha N G F hg hf hδ
  have h2 := energy_sub ha N F G hf hg hδ
  have heq : energy N A (fun x => F x - G x) = energy N A (fun x => G x - F x) := by
    unfold energy
    simp_rw [norm_sub_rev (F _) (G _)]
  rw [heq] at h2
  rw [abs_le]
  constructor
  · linarith only [h1,he,mul_le_mul_of_nonneg_left hF hδ.le]
  · rcases le_total (energy N A G) (energy N A F) with h|h
    · linarith only [h2,he,mul_le_mul_of_nonneg_left (h.trans hF) hδ.le]
    · linarith only [h,hδ]

private theorem proxy_waves {W : ℕ → ℝ} (hW : ∃ C, ∀ n, |W n| ≤ C)
    {δ : ℝ} (hδ : 0 < δ) (H : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ g : ℝ → ℂ, Continuous g → (∀ x : ℝ, ‖g x‖ ≤ 5) →
    (1+δ⁻¹) * energy N (major H N) (fun x =>
      g x * wave W N (len N) (prime N) x - g x * wave W N (len N) (proxy N) x) ≤ δ := by
  obtain ⟨C,hC⟩ := hW
  have ht := ((proxy_diff.const_mul (C^2)).const_mul (5^2)).const_mul (1+δ⁻¹)
  simp only [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hδ] with N hN
  intro g hg hb
  let D := fun n => prime N n - proxy N n
  have hd : Small N D := by
    exact ⟨by simp only [sub_zero,D,(small_prime N).1,(proxy_small N).1],
      fun n hn => by simp only [D,(small_prime N).2 n hn,(proxy_small N).2 n hn,sub_zero]⟩
  have hc (f : ℕ → ℝ) : Continuous (wave W N (len N) f) := continuous_sharpSum _ _
  have hL : energy N (major H N) (wave W N (len N) D) ≤ C^2 * mass N N D := by
    refine (energy_mono (major_subset H N) (Set.Subset.refl _) (hc D)).trans ?_
    rw [wave, ← parseval]
    exact mass_weighted_le hd W hC _
  have hup := energy_norm_le (N := N) (major_subset H N)
    ((hg.mul (hc (prime N))).sub (hg.mul (hc (proxy N)))) (hc D) (c := 5)
    fun x _ => by
      simp only [Pi.sub_apply, Pi.mul_apply]
      rw [← mul_sub, wave_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (hup.trans
    (mul_le_mul_of_nonneg_left hL (sq_nonneg _))) (by positivity :
    0 ≤ (1+δ⁻¹))).trans hN.le

private theorem pole_energy_of {W : ℕ → ℝ} (hW : ∃ C, ∀ n, |W n| ≤ C)
    (hmain : ∀ δ : ℝ, 0 < δ → Uniform W (fun H [NeZero H] N =>
      |Pole.wheel H N W false -
        (Wheel.joint H W (len N) + expo * factor * Wheel.diag H W (len N))| ≤ δ ∧
      Pole.wheel H N W true ≤ Wheel.joint H W (len N) +
        (1/50:ℝ)^2 * expo * factor * Wheel.diag H W (len N) + δ))
    {ε : ℝ} (he : 0 < ε) : Uniform W (fun H [NeZero H] N =>
      Wheel.joint H W (len N) + expo * factor * Wheel.diag H W (len N) - ε ≤
        energy N (major H N) (wave W N (len N) (prime N)) ∧
      energy N (major H N) (fun x => tilt (1/50) (len N) x * wave W N (len N) (prime N) x) ≤
        Wheel.joint H W (len N) + (1/50:ℝ)^2 * expo * factor * Wheel.diag H W (len N) + ε) := by
  let δ := min (ε/10) 1
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := min_le_right _ _
  have hde : 10*δ ≤ ε := by linarith only [show δ ≤ ε / 10 from min_le_left _ _]
  obtain ⟨Y,hY⟩ := hmain δ hd
  refine ⟨Y, ?_⟩
  intro H _ hf hfull
  filter_upwards [hY H hf hfull, pole_wave hf.1 δ hd, pole_tilt hf.1 δ hd,
    proxy_waves hW hd H, len_grows.eventually (hf.2.2.2.2.2 1 (by norm_num)),
    len_grows.eventually (eventually_gt_atTop 0)] with N hm hw ht hdif hj hl
  obtain ⟨h0,h1⟩ := hm
  have hdiag : factor * Wheel.diag H W (len N) ≤ 1 :=
    (mul_le_mul factor_le (Pole.diag_le hf _) (Pole.diag_nonneg _ _ _) (by norm_num)).trans
      (by norm_num)
  have hdiag0 : expo * factor * Wheel.diag H W (len N) ≤ 1 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hdiag (by norm_num [expo] : 0 ≤ expo)).trans
      (by norm_num [expo])
  have hdiag1 : (1/50:ℝ)^2 * expo * factor * Wheel.diag H W (len N) ≤ 1 := by
    rw [mul_assoc _ _ (Wheel.diag _ _ _), mul_assoc, ← mul_assoc expo]
    exact (mul_le_mul_of_nonneg_left hdiag0 (sq_nonneg _)).trans (by norm_num)
  have hw6 : energy N (major H N) (wave W N (len N) (proxy N)) ≤ 6 := by
    linarith only [(abs_le.mp hw).2,(abs_le.mp h0).2,hj,hdiag0,hd1]
  have ht6 : energy N (major H N)
      (fun x => tilt (1/50) (len N) x * wave W N (len N) (proxy N) x) ≤ 6 := by
    linarith only [(abs_le.mp ht).2,h1,hj,hdiag1,hd1]
  have hc (f : ℕ → ℝ) : Continuous (wave W N (len N) f) := continuous_sharpSum _ _
  have he1 := hdif (fun _ => (1:ℂ)) continuous_const (fun _ => by norm_num)
  simp only [one_mul] at he1
  have hwa := proxy_close (major_subset H N) (hc (proxy N)) (hc (prime N)) hd hw6 he1
  have hti (x : ℝ) : ‖tilt (1/50) (len N) x‖ ≤ 5 := by
    refine (tilt_le _ hl x).trans ?_
    have hL : (1:ℝ) ≤ len N := by exact_mod_cast hl
    have h4 : 4 / (len N:ℝ) ≤ 4 := div_le_self (by norm_num) hL
    linarith
  have he2 := hdif _ (continuous_tilt (1/50) (len N)) hti
  have hct (f : ℕ → ℝ) : Continuous (fun x => tilt (1/50) (len N) x * wave W N (len N) f x) :=
    (continuous_tilt _ _).mul (hc f)
  have hta := proxy_close (major_subset H N) (hct (proxy N)) (hct (prime N)) hd ht6 he2
  constructor
  · linarith only [(abs_le.mp hwa).2,(abs_le.mp hw).1,(abs_le.mp h0).1,hde,hd]
  · linarith only [(abs_le.mp hta).1,(abs_le.mp ht).2,h1,hde,hd]

theorem pole_energy {W : ℕ → ℝ} (hW : ∃ C, ∀ n, |W n| ≤ C)
    {ε : ℝ} (he : 0 < ε) : Uniform W (fun H [NeZero H] N =>
      Wheel.joint H W (len N) + expo * factor * Wheel.diag H W (len N) - ε ≤
        energy N (major H N) (wave W N (len N) (prime N)) ∧
      energy N (major H N) (fun x => tilt (1/50) (len N) x * wave W N (len N) (prime N) x) ≤
        Wheel.joint H W (len N) + (1/50:ℝ)^2 * expo * factor * Wheel.diag H W (len N) + ε) :=
  pole_energy_of hW (fun _ h => Pole.combined hW h) he

end
end Lin2

end
