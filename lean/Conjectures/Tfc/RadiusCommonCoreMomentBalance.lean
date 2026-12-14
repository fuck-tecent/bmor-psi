import Mathlib

open MeasureTheory Set Real

namespace TfcCoreMoment

noncomputable section

private lemma boundedPow {w : ℝ → ℝ} {b M : ℝ}
    (hw : Measurable w) (hb : ∀ t ∈ Ioo 0 b, 0 ≤ w t ∧ w t ≤ M) (n : ℕ) :
    IntegrableOn (fun t => t ^ 2 * w t ^ n) (Ioo 0 b) := by
  apply Integrable.of_bound (C := b ^ 2 * M ^ n) (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  obtain ⟨h₀, h₁⟩ := hb t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (pow_le_pow_left₀ ht.1.le ht.2.le 2)
    (pow_le_pow_left₀ h₀ h₁ n) (by positivity) (by positivity)

private lemma kernelInt {w : ℝ → ℝ} {b M : ℝ}
    (hw : Measurable w) (hb : ∀ t ∈ Ioo 0 b, 0 ≤ w t ∧ w t ≤ M)
    (hb₀ : 0 ≤ b) (t : ℝ) :
    IntegrableOn (fun s => s * w s ^ 3 * log |(t+s)/(t-s)|) (Ioo 0 b) := by
  have hm : MeromorphicOn (fun s : ℝ => (t+s)/(t-s)) (uIcc 0 b) := by fun_prop
  have hi : IntegrableOn (fun s => log |(t+s)/(t-s)|) (Ioo 0 b) := by
    simp only [log_abs]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hb₀).mp hm.intervalIntegrable_log
  apply Integrable.bdd_mul (f := fun s => s * w s ^ 3) (c := b * M ^ 3) hi (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  obtain ⟨h₀, h₁⟩ := hb s hs
  have hs₀ := hs.1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul hs.2.le (pow_le_pow_left₀ h₀ h₁ 3) (by positivity) hb₀

private lemma splitAtOne {b : ℝ} (hb : 1 < b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 b)) :
    (∫ t in Ioo 0 b, f t) = (∫ t in Ioo 0 1, f t) + ∫ t in Ioo 1 b, f t := by
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioo_of_le (zero_le_one : (0:ℝ) ≤ 1)).mpr
    (hf.mono_set (Ioo_subset_Ioo_right hb.le))
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr
    (hf.mono_set (Ioo_subset_Ioo_left zero_le_one))
  have h := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hb.le,
    intervalIntegral.integral_of_le (zero_le_one.trans hb.le)] at h
  simp only [integral_Ioc_eq_integral_Ioo] at h
  exact h.symm

private lemma factors {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    let a := (x ^ 2 + x * y + y ^ 2)⁻¹
    let B := a * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4)
    let m := a * (x + y) * (1 - ((x * y) ^ 2)⁻¹)
    a * (x ^ 3 - y ^ 3) = x - y ∧
    B * (x ^ 3 - y ^ 3) = x ^ 5 - y ^ 5 ∧
    m * (x ^ 3 - y ^ 3) = (x ^ 2 + (x ^ 2)⁻¹) - (y ^ 2 + (y ^ 2)⁻¹) := by
  intro a B m
  have ha : a * (x ^ 3 - y ^ 3) = x - y := by
    dsimp [a]
    field_simp
    ring
  refine ⟨ha, ?_, ?_⟩
  · dsimp [B]
    rw [mul_right_comm, ha]
    ring
  · dsimp [m]
    rw [mul_right_comm, mul_right_comm a, ha]
    field_simp
    ring

private lemma posShell {b : ℝ} (hb : 1 < b) {f : ℝ → ℝ}
    (hi : IntegrableOn f (Ioo 0 b)) (hp : ∀ t ∈ Ioo 1 b, 0 < f t) :
    0 < ∫ t in Ioo 1 b, f t := by
  have hs := hi.mono_set (Ioo_subset_Ioo_left zero_le_one)
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 1 b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using (hp t ht).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn hs]
  apply lt_of_lt_of_le (b := volume (Ioo 1 b))
  · rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr hb
  · exact measure_mono fun t ht => ⟨(hp t ht).ne', ht⟩

private lemma quotient_integral {Q : Set ℝ} {u v f : ℝ → ℝ} {H : ℝ}
    (hQ : MeasurableSet Q) (hu : IntegrableOn u Q) (hv : IntegrableOn v Q)
    (he : ∀ s ∈ Q, f s = (u s - v s) / H) :
    IntegrableOn f Q ∧ (∫ s in Q, f s) = ((∫ s in Q, u s) - ∫ s in Q, v s) / H := by
  have e : f =ᵐ[volume.restrict Q] (fun s => (u s - v s) / H) := by
    filter_upwards [ae_restrict_mem hQ] with s hs
    exact he s hs
  constructor
  · exact ((Integrable.sub hu hv).div_const H).congr e.symm
  · rw [integral_congr_ae e, integral_div, integral_sub hu hv]

private lemma weightedMoment {x y a : ℝ → ℝ} {n : ℕ} (H : ℝ)
    (hx : IntegrableOn (fun t => t ^ 2 * x t ^ n) (Ioo 0 1))
    (hy : IntegrableOn (fun t => t ^ 2 * y t ^ n) (Ioo 0 1))
    (ha : ∀ t ∈ Ioo (0:ℝ) 1, a t * (x t ^ 3 - y t ^ 3) = x t ^ n - y t ^ n) :
    let f := fun t => t * a t * (t * (x t ^ 3 - y t ^ 3) / H)
    IntegrableOn f (Ioo 0 1) ∧
    (∫ t in Ioo 0 1, f t) =
      ((∫ t in Ioo 0 1, t ^ 2 * x t ^ n) - ∫ t in Ioo 0 1, t ^ 2 * y t ^ n) / H := by
  intro f
  apply quotient_integral measurableSet_Ioo hx hy
  intro t ht
  dsimp [f]
  rw [← mul_sub, ← ha t ht]
  ring

private lemma balance {t R H m d A B X Y S : ℝ}
    (ht : 0 < t) (hR : 0 < R) (hH : 0 < H) (he : m * d = A - B) :
    m / R * (t * d / H) - ((X - Y) / H) / π + S / (π * H) =
    t * ((A - X * R / (π * t)) - (B - (Y + S) * R / (π * t))) / (R * H) := by
  have hπ := Real.pi_pos
  field_simp
  linear_combination π * t * he

end

end TfcCoreMoment

open TfcCoreMoment

set_option maxHeartbeats 1400000 in

theorem Conjectures.Tfc.RadiusCommonCoreMomentBalance : (by
    classical
    exact
      ∀ (R b : ℝ) (x y : ℝ → ℝ),
        let I := Set.Ioo (0 : ℝ) 1
        let shell := Set.Ioo (1 : ℝ) b
        let ball := Set.Ioo (0 : ℝ) b
        let μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict I
        let J := fun Q (w : ℝ → ℝ) (n : ℕ) => ∫ t in Q, t ^ 2 * w t ^ n
        let massX := 4 * Real.pi * R ^ 3 * J I x 1
        let massY := 4 * Real.pi * R ^ 3 * J ball y 1
        let tenthX := 4 * Real.pi * R ^ 3 * J I x 5
        let tenthY := 4 * Real.pi * R ^ 3 * J ball y 5
        let H := J shell y 1
        let β := J shell y 5 / H
        let a := fun t => (x t ^ 2 + x t * y t + y t ^ 2)⁻¹
        let B := fun t => a t *
          (x t ^ 4 + x t ^ 3 * y t + x t ^ 2 * y t ^ 2 + x t * y t ^ 3 + y t ^ 4)
        let m := fun t => a t * (x t + y t) * (1 - ((x t * y t) ^ 2)⁻¹)
        let z := fun t => t * (x t ^ 3 - y t ^ 3) / H
        let logKernel := fun (t s : ℝ) => Real.log |(t + s) / (t - s)|
        let pot := fun (Q : Set ℝ) (w : ℝ → ℝ) (t : ℝ) =>
          (∫ s in Q, s * w s ^ 3 * logKernel t s) * R / (Real.pi * t)
        let Tz := fun t => (∫ s in I, logKernel t s * z s) / Real.pi
        let K := fun t => (∫ s in shell, s * y s ^ 3 * logKernel t s) / (Real.pi * H)
        let defect := fun t =>
          (x t ^ 2 + (x t ^ 2)⁻¹ - pot I x t) - (y t ^ 2 + (y t ^ 2)⁻¹ - pot ball y t)
        let energy := fun (A B D : ℝ) => A / 2 + B / 10 - D / 12
        0 < R → 1 < b → Measurable x → Measurable y →
        (∃ l M : ℝ, 0 < l ∧ (∀ t ∈ I, l ≤ x t ∧ x t ≤ M) ∧
          (∀ t ∈ ball, l ≤ y t ∧ y t ≤ M)) →
        0 < H ∧
        (∀ Dx Dy : ℝ, Dx = massX + tenthX → Dy = massY + tenthY →
          3 * (massX / 2 + tenthX / 10) = Dx / 3 →
          3 * (massY / 2 + tenthY / 10) = Dy / 3 →
          energy massX tenthX Dx ≤ energy massY tenthY Dy →
          energy massY tenthY Dy ≤ energy massX tenthX Dx →
          massX = massY ∧ tenthX = tenthY ∧ tenthX = 35 * massX ∧ tenthY = 35 * massY ∧
          (∫ t, t * a t * z t ∂μ) = 1 ∧ (∫ t, t * (B t - β * a t) * z t ∂μ) = 0) ∧
        (∀ t ∈ I, (m t / R) * z t - Tz t + K t = t * defect t / (R * H)) ∧
        ((∀ᵐ t ∂μ, defect t = 0) → (∀ᵐ t ∂μ, (m t / R) * z t - Tz t = -K t))) := by
  classical
  intro R b x y I shell ball μ J massX massY tenthX tenthY H β a B m z logKernel pot
    Tz K defect energy hR hb hmx hmy hL
  obtain ⟨l, M, hl, hx, hy⟩ := hL
  have hsub : I ⊆ ball := Ioo_subset_Ioo_right hb.le
  have px : ∀ t ∈ I, 0 < x t := fun t ht => hl.trans_le (hx t ht).1
  have py : ∀ t ∈ ball, 0 < y t := fun t ht => hl.trans_le (hy t ht).1
  have bx : ∀ t ∈ I, 0 ≤ x t ∧ x t ≤ M :=
    fun t ht => ⟨(px t ht).le, (hx t ht).2⟩
  have by' : ∀ t ∈ ball, 0 ≤ y t ∧ y t ≤ M :=
    fun t ht => ⟨(py t ht).le, (hy t ht).2⟩
  have ix := boundedPow hmx bx
  have iy := boundedPow hmy by'
  have hH : 0 < H := by
    apply posShell hb (iy 1)
    intro t ht
    have ht₀ : 0 < t := zero_lt_one.trans ht.1
    have ht' := py t ⟨ht₀, ht.2⟩
    positivity
  have hpoint : ∀ t ∈ I, (m t / R) * z t - Tz t + K t = t * defect t / (R * H) := by
    intro t ht
    have ixk := kernelInt hmx bx zero_le_one t
    have iyk := kernelInt hmy by' (zero_le_one.trans hb.le) t
    have hz := (quotient_integral (H := H) (f := fun s => logKernel t s * z s)
      measurableSet_Ioo ixk (iyk.mono_set hsub) (by
        intro s _
        dsimp [z, logKernel]
        ring)).2
    have hm := (factors (px t ht) (py t (hsub ht))).2.2
    dsimp only [Tz, K, defect, pot]
    rw [hz]
    dsimp only [logKernel]
    rw [splitAtOne hb iyk]
    exact balance ht.1 hR hH hm
  refine ⟨hH, ?_, hpoint, ?_⟩
  · intro Dx Dy hDx hDy hvx hvy hxy hyx
    dsimp [energy] at hxy hyx
    have htX : tenthX = 35 * massX := by linarith only [hDx, hvx]
    have htY : tenthY = 35 * massY := by linarith only [hDy, hvy]
    have hM : massX = massY := by linarith only [hxy, hyx, hDx, hDy, htX, htY]
    have hT : tenthX = tenthY := by rw [htX, htY, hM]
    refine ⟨hM, hT, htX, htY, ?_⟩
    have hc : 4 * π * R ^ 3 ≠ 0 := by positivity
    have h1 : J I x 1 = J I y 1 + H :=
      (mul_left_cancel₀ hc hM).trans (splitAtOne hb (iy 1))
    have h5 : J I x 5 = J I y 5 + J shell y 5 :=
      (mul_left_cancel₀ hc hT).trans (splitAtOne hb (iy 5))
    obtain ⟨ia, ea⟩ := weightedMoment (a := a) H (ix 1) ((iy 1).mono_set hsub) (by
      intro t ht
      simp only [pow_one]
      exact (factors (px t ht) (py t (hsub ht))).1)
    obtain ⟨iB, eB⟩ := weightedMoment (a := B) H (ix 5) ((iy 5).mono_set hsub) (by
      intro t ht
      exact (factors (px t ht) (py t (hsub ht))).2.1)
    have ha : (∫ t, t * a t * z t ∂μ) = 1 := by
      change (∫ t, t * a t * z t ∂μ) = (J I x 1 - J I y 1) / H at ea
      rw [ea, h1, add_sub_cancel_left, div_self hH.ne']
    have hB : (∫ t, t * B t * z t ∂μ) = β := by
      change (∫ t, t * B t * z t ∂μ) = (J I x 5 - J I y 5) / H at eB
      rw [eB, h5, add_sub_cancel_left]
    refine ⟨ha, ?_⟩
    calc
      _ = ∫ t, (t * B t * z t - β * (t * a t * z t)) ∂μ := by
        apply integral_congr_ae
        filter_upwards with t
        ring
      _ = 0 := by
        rw [integral_sub iB (Integrable.const_mul ia β), integral_const_mul, ha, hB, mul_one,
          sub_self]
  · intro hd
    filter_upwards [hd, ae_restrict_mem (show MeasurableSet I from measurableSet_Ioo)]
      with t hdt ht
    have he := hpoint t ht
    rw [hdt, mul_zero, zero_div] at he
    exact eq_neg_of_add_eq_zero_left he
