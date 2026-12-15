import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth7
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth3
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth4
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth2
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth1
import Mathlib

namespace SphMS
/-!
# Delay Integral Equations, `f_ser 2 = 0`, and Uniqueness

Proves the delay integral equations for `F_ser` and `f_ser`, `f_ser 2 = 0` via self-averaging
of `g_ser t = t * (F_ser t - f_ser t)`, and uniqueness `F_ser = buchstabF (3 * F_ser 3)`,
`f_ser = buchstabf (3 * F_ser 3)` by step-by-step induction on `[n + 3, n + 4]`.
-/

namespace BuchstabSwitching.External

open MeasureTheory intervalIntegral Set Filter
open scoped Topology

noncomputable section

section SeriesUniqueness

lemma F_ser_on_one_three {s : ℝ} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    s * F_ser s = 3 * F_ser 3 := by
  have hs_not1 : ¬ s < 1 := not_lt.mpr hs1
  have h3_not1 : ¬ (3 : ℝ) < 1 := by norm_num
  have hterm : ∀ m : ℕ, s * fHat (2 * (m + 1) + 1) s = 3 * fHat (2 * (m + 1) + 1) 3 := by
    intro m
    have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by ring
    have hmod : ((2 * m + 1) + 2) % 2 ≠ 0 := by omega
    rw [heq]
    have hs_eq : fHat ((2 * m + 1) + 2) s =
        (1 / s) * ∫ t in (3 : ℝ)..(((2 * m + 1 : ℕ) : ℝ) + 4), fHat (2 * m + 2) (t - 1) := by
      conv_lhs => rw [fHat]
      simp only [hs_not1, ↓reduceIte, hmod, max_eq_left hs3]
    have h3_eq : fHat ((2 * m + 1) + 2) 3 =
        (1 / 3) * ∫ t in (3 : ℝ)..(((2 * m + 1 : ℕ) : ℝ) + 4), fHat (2 * m + 2) (t - 1) := by
      conv_lhs => rw [fHat]
      simp only [h3_not1, ↓reduceIte, hmod, max_self]
    have hs0 : 0 < s := by linarith
    rw [hs_eq, h3_eq]
    field_simp
  have hsum_s : Summable (fun k : ℕ => fHat (2 * k + 1) s) := summable_fHat_odd hs1
  have hsum_3 : Summable (fun k : ℕ => fHat (2 * k + 1) 3) := summable_fHat_odd (by norm_num)
  have hsplit_s := hsum_s.tsum_eq_zero_add
  have hsplit_3 := hsum_3.tsum_eq_zero_add
  have hf1_s : fHat 1 s = (3 - s) / s := fHat_one_of_Icc hs1 hs3
  have hf1_3 : fHat 1 3 = 0 := fHat_one_of_ge_three (le_refl 3)
  have htsum_eq : s * (∑' m : ℕ, fHat (2 * (m + 1) + 1) s) =
      3 * (∑' m : ℕ, fHat (2 * (m + 1) + 1) 3) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr hterm
  have hs0 : s ≠ 0 := by linarith
  unfold F_ser
  rw [hsplit_s, hsplit_3]
  simp only [mul_zero, zero_add] at hf1_3 hsplit_s hsplit_3 ⊢
  rw [hf1_s, hf1_3]
  have hlin : s * (1 + ((3 - s) / s + ∑' m : ℕ, fHat (2 * (m + 1) + 1) s)) =
      3 + s * ∑' m : ℕ, fHat (2 * (m + 1) + 1) s := by
    field_simp; ring
  rw [hlin, htsum_eq]
  ring

private lemma fHat_step_integral_diff {n : ℕ} (hn : 1 ≤ n) {a s : ℝ}
    (ha_ev : Even (n + 1) → 2 ≤ a) (ha_odd : Odd (n + 1) → 3 ≤ a) (has : a ≤ s) :
    s * fHat (n + 1) s - a * fHat (n + 1) a = - ∫ t in a..s, fHat n (t - 1) := by
  let M : ℝ := max s ((n : ℝ) + 3)
  have hM : (n : ℝ) + 3 ≤ M := le_max_right _ _
  have hsM : s ≤ M := le_max_left _ _
  have haM : a ≤ M := has.trans hsM
  have ha2 : 2 ≤ a := by
    rcases Nat.even_or_odd (n + 1) with hev | hodd
    · exact ha_ev hev
    · linarith [ha_odd hodd]
  have hs2 : 2 ≤ s := ha2.trans has
  have ha0 : a ≠ 0 := by linarith
  have hs0 : s ≠ 0 := by linarith
  have htail_a : fHat (n + 1) a = (1 / a) * ∫ t in a..M, fHat n (t - 1) := by
    rcases Nat.even_or_odd (n + 1) with hev | hodd
    · exact (fHat_tail_integral n hn hM).1 hev (ha_ev hev)
    · exact (fHat_tail_integral n hn hM).2 hodd (ha_odd hodd)
  have htail_s : fHat (n + 1) s = (1 / s) * ∫ t in s..M, fHat n (t - 1) := by
    rcases Nat.even_or_odd (n + 1) with hev | hodd
    · exact (fHat_tail_integral n hn hM).1 hev ((ha_ev hev).trans has)
    · exact (fHat_tail_integral n hn hM).2 hodd ((ha_odd hodd).trans has)
  have hcont : ContinuousOn (fun t => fHat n (t - 1)) (Set.Ici 2) :=
    (fHat_continuousOn n hn).comp (continuousOn_id.sub continuousOn_const) fun t ht => by
      simp only [Set.mem_Ici] at ht ⊢; linarith
  have hi1 : IntervalIntegrable (fun t => fHat n (t - 1)) volume a s :=
    (hcont.mono fun t ht => by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ici] <;> linarith).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t => fHat n (t - 1)) volume s M :=
    (hcont.mono fun t ht => by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ici] <;> linarith).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  rw [htail_a, htail_s]
  have ha_mul : a * ((1 / a) * ∫ t in a..M, fHat n (t - 1)) = ∫ t in a..M, fHat n (t - 1) := by
    field_simp
  have hs_mul : s * ((1 / s) * ∫ t in s..M, fHat n (t - 1)) = ∫ t in s..M, fHat n (t - 1) := by
    field_simp
  linarith

private lemma intervalIntegral_tsum_of_norm_le {F : ℕ → ℝ → ℝ} {u : ℕ → ℝ} {a b : ℝ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hcont : ∀ k, ContinuousOn (F k) (Set.Ici 1))
    (hu : Summable u) (hbound : ∀ k t, 1 ≤ t → ‖F k t‖ ≤ u k) :
    ∑' k : ℕ, ∫ t in a..b, F k (t - 1) = ∫ t in a..b, ∑' k : ℕ, F k (t - 1) := by
  have hIoc_sub : Set.Ioc a b ⊆ Set.Icc a b := Set.Ioc_subset_Icc_self
  have hint : ∀ k, IntegrableOn (fun t => F k (t - 1)) (Set.Ioc a b) := fun k => by
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set hIoc_sub
    exact (hcont k).comp (continuousOn_id.sub continuousOn_const) fun t ht => by
      simp only [Set.mem_Ici]; linarith [ht.1]
  have hsum_norm : Summable (fun k : ℕ => ∫ t in Set.Ioc a b, ‖F k (t - 1)‖) := by
    refine Summable.of_nonneg_of_le (fun k => setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _)
      (fun k => ?_) (hu.mul_left (b - a))
    calc ∫ t in Set.Ioc a b, ‖F k (t - 1)‖
        ≤ ∫ _ in Set.Ioc a b, u k := by
          refine setIntegral_mono_on (hint k).norm
            (continuousOn_const.integrableOn_Icc.mono_set hIoc_sub)
            measurableSet_Ioc fun t ht => hbound k (t - 1) (by linarith [ht.1])
      _ = (b - a) * u k := by
          simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  rw [intervalIntegral.integral_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hab]
  exact MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum_norm

lemma F_ser_integral_eq {a s : ℝ} (ha : 3 ≤ a) (has : a ≤ s) :
    s * F_ser s - a * F_ser a = ∫ t in a..s, f_ser (t - 1) := by
  have hs1 : 1 ≤ s := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hsum_s := summable_fHat_odd hs1
  have hsum_a := summable_fHat_odd ha1
  have hstep : ∀ m : ℕ,
      s * fHat (2 * (m + 1) + 1) s - a * fHat (2 * (m + 1) + 1) a =
        - ∫ t in a..s, fHat (2 * (m + 1)) (t - 1) := fun m => by
    have heq : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by ring
    rw [heq]
    exact fHat_step_integral_diff (n := 2 * m + 2) (by omega)
      (fun hev => absurd hev (by
        rw [show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring]
        exact Nat.not_even_two_mul_add_one _))
      (fun _ => ha) has
  have hsum_s' : Summable (fun m : ℕ => s * fHat (2 * (m + 1) + 1) s) :=
    ((summable_nat_add_iff 1).mpr hsum_s).mul_left s
  have hsum_a' : Summable (fun m : ℕ => a * fHat (2 * (m + 1) + 1) a) :=
    ((summable_nat_add_iff 1).mpr hsum_a).mul_left a
  have hLHS : s * F_ser s - a * F_ser a =
      (s - a) - ∑' m : ℕ, ∫ t in a..s, fHat (2 * (m + 1)) (t - 1) := by
    unfold F_ser
    rw [hsum_s.tsum_eq_zero_add, hsum_a.tsum_eq_zero_add]
    simp only [mul_zero, zero_add]
    rw [fHat_one_of_ge_three (by linarith), fHat_one_of_ge_three ha, zero_add, zero_add]
    have hm_sub : s * (∑' m, fHat (2 * (m + 1) + 1) s) - a * (∑' m, fHat (2 * (m + 1) + 1) a) =
        ∑' m, (s * fHat (2 * (m + 1) + 1) s - a * fHat (2 * (m + 1) + 1) a) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← hsum_s'.tsum_sub hsum_a']
    have hneg : ∑' m, (s * fHat (2 * (m + 1) + 1) s - a * fHat (2 * (m + 1) + 1) a) =
        - ∑' m, ∫ t in a..s, fHat (2 * (m + 1)) (t - 1) := by
      rw [← tsum_neg]
      exact tsum_congr fun m => by rw [hstep m]
    linarith
  have htsum : ∑' m : ℕ, ∫ t in a..s, fHat (2 * (m + 1)) (t - 1) =
      ∫ t in a..s, ∑' m : ℕ, fHat (2 * (m + 1)) (t - 1) :=
    intervalIntegral_tsum_of_norm_le (by linarith) has
      (fun k => fHat_continuousOn (2 * (k + 1)) (by omega))
      (summable_qBJS.mul_left 2) (fun k t ht => fHat_even_norm_le k ht)
  have hint_c : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a s := intervalIntegrable_const
  have hint_t : IntervalIntegrable (fun t => ∑' m : ℕ, fHat (2 * (m + 1)) (t - 1)) volume a s := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le has]
    refine (continuousOn_tsum (u := fun k => 2 * qBJS ^ k)
      (fun k => (fHat_continuousOn (2 * (k + 1)) (by omega)).comp (continuousOn_id.sub continuousOn_const)
        fun t ht => by simp only [Set.mem_Ici]; linarith [ht.1])
      (summable_qBJS.mul_left 2)
      (fun k t ht => fHat_even_norm_le k (by linarith [ht.1])))
  have hf_eq : ∫ t in a..s, f_ser (t - 1) =
      (s - a) - ∫ t in a..s, ∑' m : ℕ, fHat (2 * (m + 1)) (t - 1) := by
    unfold f_ser
    rw [intervalIntegral.integral_sub hint_c hint_t, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  linarith

lemma f_ser_integral_eq {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    s * f_ser s - a * f_ser a = ∫ t in a..s, F_ser (t - 1) := by
  have hs1 : 1 ≤ s := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hsum_s := summable_fHat_even hs1
  have hsum_a := summable_fHat_even ha1
  have hstep : ∀ m : ℕ,
      s * fHat (2 * (m + 1)) s - a * fHat (2 * (m + 1)) a =
        - ∫ t in a..s, fHat (2 * m + 1) (t - 1) := fun m => by
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
    rw [heq]
    exact fHat_step_integral_diff (n := 2 * m + 1) (by omega)
      (fun _ => ha) (fun hodd => absurd hodd (by
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
        exact Nat.not_odd_iff_even.mpr (even_two_mul _))) has
  have hsum_s' : Summable (fun m : ℕ => s * fHat (2 * (m + 1)) s) := hsum_s.mul_left s
  have hsum_a' : Summable (fun m : ℕ => a * fHat (2 * (m + 1)) a) := hsum_a.mul_left a
  have hLHS : s * f_ser s - a * f_ser a =
      (s - a) + ∑' m : ℕ, ∫ t in a..s, fHat (2 * m + 1) (t - 1) := by
    unfold f_ser
    have hm_sub : s * (∑' m, fHat (2 * (m + 1)) s) - a * (∑' m, fHat (2 * (m + 1)) a) =
        ∑' m, (s * fHat (2 * (m + 1)) s - a * fHat (2 * (m + 1)) a) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← hsum_s'.tsum_sub hsum_a']
    have hneg : ∑' m, (s * fHat (2 * (m + 1)) s - a * fHat (2 * (m + 1)) a) =
        - ∑' m, ∫ t in a..s, fHat (2 * m + 1) (t - 1) := by
      rw [← tsum_neg]
      exact tsum_congr fun m => by rw [hstep m]
    linarith
  have htsum : ∑' m : ℕ, ∫ t in a..s, fHat (2 * m + 1) (t - 1) =
      ∫ t in a..s, ∑' m : ℕ, fHat (2 * m + 1) (t - 1) :=
    intervalIntegral_tsum_of_norm_le ha has
      (fun k => fHat_continuousOn (2 * k + 1) (by omega))
      (summable_qBJS.mul_left 2) (fun k t ht => fHat_odd_norm_le k ht)
  have hint_c : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a s := intervalIntegrable_const
  have hint_t : IntervalIntegrable (fun t => ∑' m : ℕ, fHat (2 * m + 1) (t - 1)) volume a s := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le has]
    refine (continuousOn_tsum (u := fun k => 2 * qBJS ^ k)
      (fun k => (fHat_continuousOn (2 * k + 1) (by omega)).comp (continuousOn_id.sub continuousOn_const)
        fun t ht => by simp only [Set.mem_Ici]; linarith [ht.1])
      (summable_qBJS.mul_left 2)
      (fun k t ht => fHat_odd_norm_le k (by linarith [ht.1])))
  have hF_eq : ∫ t in a..s, F_ser (t - 1) =
      (s - a) + ∫ t in a..s, ∑' m : ℕ, fHat (2 * m + 1) (t - 1) := by
    unfold F_ser
    rw [intervalIntegral.integral_add hint_c hint_t, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  linarith

private def g_ser (t : ℝ) : ℝ := t * (F_ser t - f_ser t)

private lemma g_ser_continuousOn : ContinuousOn g_ser (Set.Ici 1) :=
  continuousOn_id.mul (F_ser_continuousOn.sub f_ser_continuousOn)

private lemma intervalIntegrable_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 1))
    {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) : IntervalIntegrable f volume a b :=
  (hf.mono fun t ht => by
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ici] <;> linarith).intervalIntegrable

private lemma intervalIntegrable_shift_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 1))
    {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) : IntervalIntegrable (fun t => f (t - 1)) volume a b := by
  have hcomp : ContinuousOn (fun t : ℝ => f (t - 1)) (Set.Ici 2) :=
    hf.comp (continuousOn_id.sub continuousOn_const) fun t (ht : t ∈ Set.Ici 2) => by
      simp only [Set.mem_Ici] at ht ⊢; linarith
  exact (hcomp.mono fun t ht => by
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ici] <;> linarith).intervalIntegrable

private lemma g_ser_self_invariant {s : ℝ} (hs : 3 ≤ s) :
    (s - 1) * g_ser s - ∫ t in (s - 1)..s, g_ser t =
      2 * g_ser 3 - ∫ t in (2 : ℝ)..3, g_ser t := by
  have hg_eq : ∀ t, 3 ≤ t → g_ser t = g_ser 3 - ∫ u in (3 : ℝ)..t, g_ser (u - 1) / (u - 1) := by
    intro t ht
    have hF := F_ser_integral_eq (le_refl 3) ht
    have hf := f_ser_integral_eq (by norm_num : (2 : ℝ) ≤ 3) ht
    have hiF : IntervalIntegrable (fun u => F_ser (u - 1)) volume 3 t :=
      intervalIntegrable_shift_Ici F_ser_continuousOn (by norm_num) (by linarith)
    have hif : IntervalIntegrable (fun u => f_ser (u - 1)) volume 3 t :=
      intervalIntegrable_shift_Ici f_ser_continuousOn (by norm_num) (by linarith)
    have hcongr : ∫ u in (3 : ℝ)..t, (F_ser (u - 1) - f_ser (u - 1)) =
        ∫ u in (3 : ℝ)..t, g_ser (u - 1) / (u - 1) := by
      refine integral_congr fun u hu => ?_
      rw [uIcc_of_le ht] at hu
      have hu1 : u - 1 ≠ 0 := by linarith [hu.1]
      dsimp [g_ser]
      field_simp
    have hsub := intervalIntegral.integral_sub hiF hif
    dsimp [g_ser] at hcongr ⊢
    linarith
  have hsub_cont : ContinuousOn (fun u => g_ser (u - 1) / (u - 1)) (Set.Ici 2) := by
    refine ContinuousOn.div ?_ (continuousOn_id.sub continuousOn_const) fun u hu => ?_
    · exact g_ser_continuousOn.comp (continuousOn_id.sub continuousOn_const) fun v (hv : v ∈ Set.Ici 2) => by
        show (1 : ℝ) ≤ v - 1; linarith [Set.mem_Ici.mp hv]
    · show u - 1 ≠ 0; linarith [Set.mem_Ici.mp hu]
  have hcont_prod : ContinuousOn (fun x => (x - 1) * g_ser x) (Set.Icc 3 s) :=
    (continuousOn_id.sub continuousOn_const).mul
      (g_ser_continuousOn.mono fun x hx => by simp only [Set.mem_Ici]; linarith [hx.1])
  have hderiv : ∀ t ∈ Set.Ioo 3 s,
      HasDerivAt (fun x => (x - 1) * g_ser x) (g_ser t - g_ser (t - 1)) t := by
    intro t ht
    have ht2 : 2 < t := by linarith [ht.1]
    have hi : IntervalIntegrable (fun u => g_ser (u - 1) / (u - 1)) volume 3 t := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hsub_cont.mono fun u hu => ?_
      rw [Set.mem_uIcc] at hu
      rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ici] <;> linarith
    have hca : ContinuousAt (fun u => g_ser (u - 1) / (u - 1)) t :=
      hsub_cont.continuousAt (Ici_mem_nhds ht2)
    have hmeas : StronglyMeasurableAtFilter (fun u => g_ser (u - 1) / (u - 1)) (𝓝 t) volume :=
      (hsub_cont.mono (Ioi_subset_Ici le_rfl)).stronglyMeasurableAtFilter isOpen_Ioi t ht2
    have hI := intervalIntegral.integral_hasDerivAt_right hi hmeas hca
    have hg_d : HasDerivAt g_ser (-(g_ser (t - 1) / (t - 1))) t := by
      have hsub : HasDerivAt (fun x => g_ser 3 - ∫ u in (3 : ℝ)..x, g_ser (u - 1) / (u - 1))
          (-(g_ser (t - 1) / (t - 1))) t :=
        ((hasDerivAt_const t (g_ser 3)).sub hI).congr_deriv (by simp)
      refine hsub.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht.1] with x hx
      exact hg_eq x hx.le
    have hlin : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
    convert hlin.mul hg_d using 1
    have ht1_ne : t - 1 ≠ 0 := by linarith [ht.1]
    field_simp
    ring
  have hint_3s : IntervalIntegrable g_ser volume 3 s :=
    intervalIntegrable_Ici g_ser_continuousOn (by norm_num) (by linarith)
  have hint_shift : IntervalIntegrable (fun t => g_ser (t - 1)) volume 3 s :=
    intervalIntegrable_shift_Ici g_ser_continuousOn (by norm_num) (by linarith)
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hs hcont_prod hderiv (hint_3s.sub hint_shift)
  rw [intervalIntegral.integral_sub hint_3s hint_shift] at hFTC
  have hshift := intervalIntegral.integral_comp_sub_right g_ser 1 (a := 3) (b := s)
  rw [show (3 : ℝ) - 1 = 2 by norm_num] at hshift
  rw [hshift] at hFTC
  have hi_23 : IntervalIntegrable g_ser volume 2 3 :=
    intervalIntegrable_Ici g_ser_continuousOn (by norm_num) (by norm_num)
  have hi_2s1 : IntervalIntegrable g_ser volume 2 (s - 1) :=
    intervalIntegrable_Ici g_ser_continuousOn (by norm_num) (by linarith)
  have hi_s1s : IntervalIntegrable g_ser volume (s - 1) s :=
    intervalIntegrable_Ici g_ser_continuousOn (by linarith) (by linarith)
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals hi_23 hint_3s
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals hi_2s1 hi_s1s
  linarith

lemma f_ser_two_eq_zero : f_ser 2 = 0 := by
  have h_inv_lim : Tendsto (fun s : ℝ => (s - 1) * g_ser s - ∫ t in (s - 1)..s, g_ser t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => (s - 1) * g_ser s) atTop (𝓝 0) := by
      have hrat : Tendsto (fun s : ℝ => (s - 1) / s) atTop (𝓝 1) := by
        have h' : Tendsto (fun s : ℝ => 1 - s⁻¹) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub tendsto_inv_atTop_zero
        simp only [sub_zero] at h'
        refine h'.congr' ?_
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
        have hs0 : s ≠ 0 := by linarith
        field_simp
      have hmul := hrat.mul tendsto_sq_mul_F_ser_sub_f_ser
      simp only [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      have hs0 : s ≠ 0 := by linarith
      dsimp [g_ser]
      field_simp
    have h2 : Tendsto (fun s : ℝ => ∫ t in (s - 1)..s, g_ser t) atTop (𝓝 0) := by
      set C₀ : ℝ := 2 * (2 * Real.exp 2 / (1 - qBJS))
      have hC₀_nn : 0 ≤ C₀ := by
        dsimp [C₀]
        have hq : 0 < 1 - qBJS := sub_pos.mpr qBJS_lt_one
        positivity
      have hbound_lim : Tendsto (fun s : ℝ => 3 * C₀ * Real.exp (-(s - 1))) atTop (𝓝 0) := by
        have : Tendsto (fun s : ℝ => Real.exp (-(s - 1))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id))
        simpa using this.const_mul (3 * C₀)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim ?_ ?_
      · filter_upwards [eventually_ge_atTop (4 : ℝ)] with s hs
        refine intervalIntegral.integral_nonneg (by linarith) fun t ht => ?_
        have ht1 : 1 ≤ t := by linarith [ht.1]
        have hF := (F_ser_sub_one_bounds ht1).1
        have hf := (one_sub_f_ser_bounds ht1).1
        exact mul_nonneg (by linarith) (by linarith)
      · filter_upwards [eventually_ge_atTop (4 : ℝ)] with s hs
        have hi : IntervalIntegrable g_ser volume (s - 1) s :=
          intervalIntegrable_Ici g_ser_continuousOn (by linarith) (by linarith)
        have hmono : ∫ t in (s - 1)..s, g_ser t ≤ ∫ _ in (s - 1)..s, (3 * C₀ * Real.exp (-(s - 1))) := by
          refine intervalIntegral.integral_mono_on (by linarith) hi intervalIntegrable_const fun t ht => ?_
          have ht3 : 3 ≤ t := by linarith [ht.1]
          have ht1 : 1 ≤ t := by linarith
          have hF := (F_ser_sub_one_bounds ht1).2
          have hf := (one_sub_f_ser_bounds ht1).2
          have hsub : F_ser t - f_ser t ≤ C₀ * h_bjs t := by dsimp [C₀]; linarith
          rw [h_bjs_of_three_le ht3] at hsub
          have ht0 : 0 < t := by linarith
          have hexp : Real.exp (-t) ≤ Real.exp (-(s - 1)) := Real.exp_le_exp.mpr (by linarith [ht.1])
          calc g_ser t = t * (F_ser t - f_ser t) := rfl
            _ ≤ t * (C₀ * ((3 / t) * Real.exp (-t))) := mul_le_mul_of_nonneg_left hsub ht0.le
            _ = 3 * C₀ * Real.exp (-t) := by field_simp
            _ ≤ 3 * C₀ * Real.exp (-(s - 1)) := mul_le_mul_of_nonneg_left hexp (by positivity)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        linarith
    simpa using h1.sub h2
  have hconst_zero : 2 * g_ser 3 - ∫ t in (2 : ℝ)..3, g_ser t = 0 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h_inv_lim
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with s hs
    exact (g_ser_self_invariant hs).symm
  set C : ℝ := 3 * F_ser 3
  have hg_23 : ∀ t ∈ Set.Icc (2 : ℝ) 3, g_ser t = C - 2 * f_ser 2 - C * Real.log (t - 1) := by
    intro t ht
    have hFt : t * F_ser t = C := F_ser_on_one_three (by linarith [ht.1]) ht.2
    have hft : t * f_ser t - 2 * f_ser 2 = ∫ u in (2 : ℝ)..t, F_ser (u - 1) :=
      f_ser_integral_eq (le_refl 2) ht.1
    have hcongr : ∫ u in (2 : ℝ)..t, F_ser (u - 1) = ∫ u in (2 : ℝ)..t, C * (u - 1)⁻¹ := by
      refine integral_congr fun u hu => ?_
      rw [uIcc_of_le ht.1] at hu
      have hu1 : u - 1 ≠ 0 := by linarith [hu.1]
      have hFu := F_ser_on_one_three (s := u - 1) (by linarith [hu.1]) (by linarith [hu.2, ht.2])
      calc F_ser (u - 1) = ((u - 1) * F_ser (u - 1)) * (u - 1)⁻¹ := by field_simp
        _ = C * (u - 1)⁻¹ := by rw [hFu]
    have hlog : ∫ u in (2 : ℝ)..t, (u - 1)⁻¹ = Real.log (t - 1) := by
      have hd : ∀ u ∈ uIcc (2 : ℝ) t, HasDerivAt (fun x : ℝ => Real.log (x - 1)) (u - 1)⁻¹ u := by
        intro u hu
        rw [uIcc_of_le ht.1] at hu
        have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 u := by
          simpa using (hasDerivAt_id u).sub_const (1 : ℝ)
        simpa using hsub.log (by linarith [hu.1])
      have hi : IntervalIntegrable (fun u : ℝ => (u - 1)⁻¹) volume 2 t := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le ht.1]
        exact (continuousOn_id.sub continuousOn_const).inv₀ fun u hu => by
          show u - 1 ≠ 0; linarith [hu.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
      norm_num
    rw [hcongr, intervalIntegral.integral_const_mul, hlog] at hft
    dsimp [g_ser]
    linarith
  have hg3 : g_ser 3 = C - 2 * f_ser 2 - C * Real.log 2 := by
    simpa [show (3 : ℝ) - 1 = 2 by norm_num] using hg_23 3 ⟨by norm_num, le_refl 3⟩
  have hI23 : ∫ t in (2 : ℝ)..3, g_ser t = 2 * C - 2 * f_ser 2 - 2 * C * Real.log 2 := by
    have hcongr : EqOn g_ser (fun t => (C - 2 * f_ser 2) - C * Real.log (t - 1)) (uIcc 2 3) := by
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      exact hg_23 t ht
    have hi1 : IntervalIntegrable (fun _ : ℝ => C - 2 * f_ser 2) volume 2 3 := intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun t : ℝ => C * Real.log (t - 1)) volume 2 3 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by norm_num)]
      exact continuousOn_const.mul (Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const)
        fun t ht => by show t - 1 ≠ 0; linarith [ht.1])
    have hlog_int : ∫ t in (2 : ℝ)..3, Real.log (t - 1) = 2 * Real.log 2 - 1 := by
      have hd : ∀ t ∈ uIcc (2 : ℝ) 3,
          HasDerivAt (fun x : ℝ => (x - 1) * Real.log (x - 1) - (x - 1)) (Real.log (t - 1)) t := by
        intro t ht
        rw [uIcc_of_le (by norm_num)] at ht
        have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
          simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
        have hlog := hsub.log (by linarith [ht.1])
        have hmul := hsub.mul hlog
        convert hmul.sub hsub using 1
        have ht1 : t - 1 ≠ 0 := by linarith [ht.1]
        field_simp
        ring
      have hi_l : IntervalIntegrable (fun t : ℝ => Real.log (t - 1)) volume 2 3 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le (by norm_num)]
        exact Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const)
          fun t ht => by show t - 1 ≠ 0; linarith [ht.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_l]
      norm_num; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, hlog_int]
    ring
  linarith

theorem F_ser_and_f_ser_eq_buchstab :
    (∀ s : ℝ, 1 ≤ s → F_ser s = buchstabF (3 * F_ser 3) s) ∧
    (∀ s : ℝ, 2 ≤ s → f_ser s = buchstabf (3 * F_ser 3) s) := by
  set C : ℝ := 3 * F_ser 3
  have hstep : ∀ n : ℕ,
      (∀ s : ℝ, 1 ≤ s → s ≤ (n : ℝ) + 3 → F_ser s = buchstabF C s) ∧
      (∀ s : ℝ, 2 ≤ s → s ≤ (n : ℝ) + 3 → f_ser s = buchstabf C s) := by
    intro n
    induction n with
    | zero =>
      have hF : ∀ s : ℝ, 1 ≤ s → s ≤ (0 : ℕ) + 3 → F_ser s = buchstabF C s := by
        intro s hs1 hs3
        norm_num at hs3
        have h1 := F_ser_on_one_three hs1 hs3
        have h2 := buchstabF_on_zero_three C (by linarith) hs3
        have hs0 : s ≠ 0 := by linarith
        rw [h2]
        exact eq_div_of_mul_eq hs0 (by linarith)
      have hf : ∀ s : ℝ, 2 ≤ s → s ≤ (0 : ℕ) + 3 → f_ser s = buchstabf C s := by
        intro s hs2 hs3
        norm_num at hs3
        have h1 := f_ser_integral_eq (le_refl 2) hs2
        rw [f_ser_two_eq_zero, mul_zero, sub_zero] at h1
        have h2 := buchstabf_on_two_three C hs2 hs3
        have hcongr : ∫ t in (2 : ℝ)..s, F_ser (t - 1) = ∫ t in (2 : ℝ)..s, buchstabF C (t - 1) := by
          refine integral_congr fun t ht => ?_
          rw [uIcc_of_le hs2] at ht
          exact hF (t - 1) (by linarith [ht.1]) (by norm_num; linarith [ht.2])
        rw [hcongr] at h1
        have hs0 : 0 < s := by linarith
        rw [h2, ← h1, one_div]
        field_simp
      exact ⟨hF, hf⟩
    | succ n ih =>
      have hk_ge3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith
      have hk_ge2 : (2 : ℝ) ≤ (n : ℝ) + 3 := by linarith
      have hF : ∀ s : ℝ, 1 ≤ s → s ≤ ((n + 1 : ℕ) : ℝ) + 3 → F_ser s = buchstabF C s := by
        intro s hs1 hs4
        by_cases hs3 : s ≤ (n : ℝ) + 3
        · exact ih.1 s hs1 hs3
        · have hks : (n : ℝ) + 3 ≤ s := (not_le.mp hs3).le
          have h1 := F_ser_integral_eq hk_ge3 hks
          have h2 := buchstabF_integral_eq C hk_ge2 hks
          have hcongr : ∫ t in ((n : ℝ) + 3)..s, f_ser (t - 1) =
              ∫ t in ((n : ℝ) + 3)..s, buchstabf C (t - 1) := by
            refine integral_congr fun t ht => ?_
            rw [uIcc_of_le hks] at ht
            push_cast at hs4
            exact ih.2 (t - 1) (by linarith [ht.1]) (by linarith [ht.2, hs4])
          rw [ih.1 ((n : ℝ) + 3) (by linarith) le_rfl, hcongr] at h1
          have hs0 : s ≠ 0 := by linarith
          exact mul_left_cancel₀ hs0 (by linarith)
      have hf : ∀ s : ℝ, 2 ≤ s → s ≤ ((n + 1 : ℕ) : ℝ) + 3 → f_ser s = buchstabf C s := by
        intro s hs2 hs4
        by_cases hs3 : s ≤ (n : ℝ) + 3
        · exact ih.2 s hs2 hs3
        · have hks : (n : ℝ) + 3 ≤ s := (not_le.mp hs3).le
          have h1 := f_ser_integral_eq hk_ge2 hks
          have h2 := buchstabf_integral_eq C hk_ge2 hks
          have hcongr : ∫ t in ((n : ℝ) + 3)..s, F_ser (t - 1) =
              ∫ t in ((n : ℝ) + 3)..s, buchstabF C (t - 1) := by
            refine integral_congr fun t ht => ?_
            rw [uIcc_of_le hks] at ht
            push_cast at hs4
            exact ih.1 (t - 1) (by linarith [ht.1]) (by linarith [ht.2, hs4])
          rw [ih.2 ((n : ℝ) + 3) (by linarith) le_rfl, hcongr] at h1
          have hs0 : s ≠ 0 := by linarith
          exact mul_left_cancel₀ hs0 (by linarith)
      exact ⟨hF, hf⟩
  constructor
  · intro s hs1
    obtain ⟨n, hn⟩ := exists_nat_gt s
    exact (hstep n).1 s hs1 (by linarith)
  · intro s hs2
    obtain ⟨n, hn⟩ := exists_nat_gt s
    exact (hstep n).2 s hs2 (by linarith)

end SeriesUniqueness

end

end BuchstabSwitching.External
end SphMS

namespace SphMS
/-!
# Buchstab Adjoint `pAdj` and Evaluation `3 * F_ser 3 = cBuchstab`

Formalizes the Buchstab adjoint `pAdj s = ∫_0^∞ exp (-s t - expIntE t) dt`, its ODE
`s * pAdj' s = -pAdj (s + 1)`, `pAdj 1 = exp (-γ)`, invariance of the pairing functional
`J_buf C s` on `[2, ∞)`, and concludes `three_mul_F_ser_three_eq_cBuchstab` and
`buchstabSeriesPremise_proved : BuchstabSeriesPremise`.
-/

namespace BuchstabSwitching.External

open MeasureTheory intervalIntegral Set Filter
open scoped Topology

noncomputable section

section AdjointEvaluation

/-- Buchstab adjoint function `p(s) = ∫_0^∞ exp(-s t - E(t)) dt` for `s > 0`. -/
def pAdj (s : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t - expIntE t)

lemma pAdj_integrableOn {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => Real.exp (-s * t - expIntE t)) (Set.Ioi 0) := by
  have hexp : IntegrableOn (fun t : ℝ => Real.exp (-s * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  refine hexp.mono' ?_ ?_
  · exact (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub continuous_expIntE)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith [expIntE_nonneg ht.le])

lemma pAdj_bounds {s : ℝ} (hs : 0 < s) : 1 / (s + 1) ≤ pAdj s ∧ pAdj s ≤ 1 / s := by
  have hi_lo : IntegrableOn (fun t : ℝ => Real.exp (-(s + 1) * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hi_hi : IntegrableOn (fun t : ℝ => Real.exp (-s * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hi_mid := pAdj_integrableOn hs
  have h1 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(s + 1) * t) ≤ pAdj s := by
    refine setIntegral_mono_on hi_lo hi_mid measurableSet_Ioi fun t ht => ?_
    exact Real.exp_le_exp.mpr (by linarith [expIntE_le ht.le])
  have h2 : pAdj s ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) := by
    refine setIntegral_mono_on hi_mid hi_hi measurableSet_Ioi fun t ht => ?_
    exact Real.exp_le_exp.mpr (by linarith [expIntE_nonneg ht.le])
  have h1' : -Real.exp (-(s + 1) * 0) / -(s + 1) = 1 / (s + 1) := by
    simp only [mul_zero, Real.exp_zero]; field_simp
  have h2' : -Real.exp (-s * 0) / -s = 1 / s := by
    simp only [mul_zero, Real.exp_zero]; field_simp
  rw [integral_exp_mul_Ioi (by linarith) 0, h1'] at h1
  rw [integral_exp_mul_Ioi (by linarith) 0, h2'] at h2
  exact ⟨h1, h2⟩

lemma tendsto_mul_pAdj_atTop : Tendsto (fun s : ℝ => s * pAdj s) atTop (𝓝 1) := by
  have hlo : Tendsto (fun s : ℝ => s / (s + 1)) atTop (𝓝 1) := by
    have h' : Tendsto (fun s : ℝ => 1 / (1 + s⁻¹)) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_inv_atTop_zero) (by norm_num)
    simp only [add_zero, div_one] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs0 : s ≠ 0 := by linarith
    have hs1 : s + 1 ≠ 0 := by linarith
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have h := (pAdj_bounds (by linarith : 0 < s)).1
    calc s / (s + 1) = s * (1 / (s + 1)) := by ring
      _ ≤ s * pAdj s := mul_le_mul_of_nonneg_left h (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have h := (pAdj_bounds (by linarith : 0 < s)).2
    have hs0 : 0 < s := by linarith
    calc s * pAdj s ≤ s * (1 / s) := mul_le_mul_of_nonneg_left h hs0.le
      _ = 1 := by field_simp

lemma pAdj_hasDerivAt {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt pAdj (-(pAdj (s₀ + 1)) / s₀) s₀ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℝ → ℝ → ℝ := fun s t => Real.exp (-s * t - expIntE t)
  let F' : ℝ → ℝ → ℝ := fun s t => -t * Real.exp (-s * t - expIntE t)
  let bound : ℝ → ℝ := fun t => (4 / s₀) * Real.exp (-(s₀ / 4) * t)
  have hs_nhds : Set.Ioo (s₀ / 2) (2 * s₀) ∈ 𝓝 s₀ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) μ := by
    filter_upwards with s
    exact (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub continuous_expIntE)).aestronglyMeasurable
  have hF_int : Integrable (F s₀) μ := pAdj_integrableOn hs₀
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ :=
    ((continuous_id.neg).mul (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub continuous_expIntE))).aestronglyMeasurable
  have hbound_int : Integrable bound μ :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul (4 / s₀)
  have h_bound : ∀ᵐ t ∂μ, ∀ s ∈ Set.Ioo (s₀ / 2) (2 * s₀), ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) s hs
    dsimp only [F', bound]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
    have hexp_e : Real.exp (-s * t - expIntE t) ≤ Real.exp (-(s₀ / 2) * t) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1, expIntE_nonneg ht.le])
    have hu : (s₀ / 4) * t ≤ Real.exp ((s₀ / 4) * t) := by
      linarith [Real.add_one_le_exp ((s₀ / 4) * t)]
    have hexp_u : (s₀ / 4) * t * Real.exp (-(s₀ / 4) * t) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hu (Real.exp_pos (-(s₀ / 4) * t)).le
      rwa [← Real.exp_add, show (s₀ / 4) * t + -(s₀ / 4) * t = 0 by ring, Real.exp_zero] at this
    have ht_le : t * Real.exp (-(s₀ / 4) * t) ≤ 4 / s₀ := by
      have := mul_le_mul_of_nonneg_left hexp_u (by positivity : 0 ≤ 4 / s₀)
      have heq : (4 / s₀) * ((s₀ / 4) * t * Real.exp (-(s₀ / 4) * t)) =
          t * Real.exp (-(s₀ / 4) * t) := by field_simp
      linarith
    have hsplit : Real.exp (-(s₀ / 2) * t) = Real.exp (-(s₀ / 4) * t) * Real.exp (-(s₀ / 4) * t) := by
      rw [← Real.exp_add]; ring_nf
    calc t * Real.exp (-s * t - expIntE t)
        ≤ t * Real.exp (-(s₀ / 2) * t) := mul_le_mul_of_nonneg_left hexp_e ht.le
      _ = (t * Real.exp (-(s₀ / 4) * t)) * Real.exp (-(s₀ / 4) * t) := by rw [hsplit]; ring
      _ ≤ (4 / s₀) * Real.exp (-(s₀ / 4) * t) :=
          mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le
  have h_diff : ∀ᵐ t ∂μ, ∀ s ∈ Set.Ioo (s₀ / 2) (2 * s₀), HasDerivAt (fun x => F x t) (F' s t) s := by
    filter_upwards with t s _
    have hlin : HasDerivAt (fun x : ℝ => -x * t - expIntE t) (-t) s := by
      simpa using (((hasDerivAt_id s).neg.mul_const t).sub_const (expIntE t))
    convert hlin.exp using 1
    dsimp [F']
    ring
  obtain ⟨hF'_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff
  have hIBP_eq : s₀ * ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-s₀ * t - expIntE t) = pAdj (s₀ + 1) := by
    have hIBP_T : ∀ T : ℝ, 0 ≤ T →
        T * Real.exp (-s₀ * T - expIntE T) =
          (∫ t in (0 : ℝ)..T, Real.exp (-(s₀ + 1) * t - expIntE t)) -
            s₀ * ∫ t in (0 : ℝ)..T, t * Real.exp (-s₀ * t - expIntE t) := by
      intro T hT
      have hderiv_t : ∀ t ∈ uIcc (0 : ℝ) T,
          HasDerivAt (fun x => x * Real.exp (-s₀ * x - expIntE x))
            (Real.exp (-(s₀ + 1) * t - expIntE t) - s₀ * (t * Real.exp (-s₀ * t - expIntE t))) t := by
        intro t ht
        rw [uIcc_of_le hT] at ht
        have hlin : HasDerivAt (fun x : ℝ => -s₀ * x) (-s₀) t := by
          simpa using (hasDerivAt_id' t).const_mul (-s₀)
        have hexp_d : HasDerivAt (fun x : ℝ => -s₀ * x - expIntE x) (-s₀ - expIntKernel t) t :=
          hlin.sub (hasDerivAt_expIntE t)
        refine ((hasDerivAt_id t).mul (hexp_d.exp)).congr_deriv ?_
        by_cases ht0 : t = 0
        · subst ht0
          simp [expIntE]
        · rw [expIntKernel_of_ne_zero ht0]
          have h1 : Real.exp (-(s₀ + 1) * t - expIntE t) =
              Real.exp (-t) * Real.exp (-s₀ * t - expIntE t) := by
            rw [← Real.exp_add]; ring_nf
          rw [h1]
          simp only [id_eq]
          field_simp [ht0]
          ring
      have hi1 : IntervalIntegrable (fun t : ℝ => Real.exp (-(s₀ + 1) * t - expIntE t)) volume 0 T :=
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_expIntE)).intervalIntegrable 0 T
      have hi2 : IntervalIntegrable (fun t : ℝ => s₀ * (t * Real.exp (-s₀ * t - expIntE t))) volume 0 T :=
        (continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp
          ((continuous_const.mul continuous_id).sub continuous_expIntE)))).intervalIntegrable 0 T
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t (hi1.sub hi2)
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at hFTC
      simp only [zero_mul, sub_zero] at hFTC
      linarith
    have hL : Tendsto (fun T : ℝ => T * Real.exp (-s₀ * T - expIntE T)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun T : ℝ => s₀⁻¹ * ((s₀ * T) * Real.exp (-(s₀ * T)))) atTop (𝓝 0) := by
        have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop hs₀)
        simpa using ht.const_mul s₀⁻¹
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
        exact mul_nonneg hT (Real.exp_pos _).le
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
        have hexp : Real.exp (-s₀ * T - expIntE T) ≤ Real.exp (-(s₀ * T)) :=
          Real.exp_le_exp.mpr (by linarith [expIntE_nonneg hT])
        have heq : s₀⁻¹ * ((s₀ * T) * Real.exp (-(s₀ * T))) = T * Real.exp (-(s₀ * T)) := by
          field_simp
        rw [heq]
        exact mul_le_mul_of_nonneg_left hexp hT
    have hI1 : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, Real.exp (-(s₀ + 1) * t - expIntE t))
        atTop (𝓝 (pAdj (s₀ + 1))) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 (pAdj_integrableOn (by linarith)) tendsto_id
    have ht_int : IntegrableOn (fun t : ℝ => t * Real.exp (-s₀ * t - expIntE t)) (Set.Ioi 0) := by
      change Integrable (fun t : ℝ => t * Real.exp (-s₀ * t - expIntE t)) μ
      have hneg : Integrable (fun t => -F' s₀ t) μ := hF'_int.neg
      simpa [F'] using hneg
    have hI2 : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, t * Real.exp (-s₀ * t - expIntE t))
        atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-s₀ * t - expIntE t))) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 ht_int tendsto_id
    have hR := hI1.sub (hI2.const_mul s₀)
    have hR' : Tendsto (fun T : ℝ => T * Real.exp (-s₀ * T - expIntE T))
        atTop (𝓝 (pAdj (s₀ + 1) - s₀ * ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-s₀ * t - expIntE t))) := by
      refine hR.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      linarith [hIBP_T T hT]
    have heq0 := tendsto_nhds_unique hL hR'
    linarith
  have hderiv_eq : ∫ t in Set.Ioi (0 : ℝ), F' s₀ t = -(pAdj (s₀ + 1)) / s₀ := by
    have hneg : ∫ t in Set.Ioi (0 : ℝ), F' s₀ t =
        - ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-s₀ * t - expIntE t) := by
      rw [← MeasureTheory.integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by dsimp [F']; ring
    rw [hneg]
    have hmul : s₀ * (- ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-s₀ * t - expIntE t)) = -(pAdj (s₀ + 1)) := by
      linarith
    exact eq_div_of_mul_eq hs₀.ne' (by linarith)
  have hderiv' : HasDerivAt pAdj (∫ a, F' s₀ a ∂μ) s₀ := hderiv
  rwa [hderiv_eq] at hderiv'

lemma pAdj_one_eq : pAdj 1 = Real.exp (-Real.eulerMascheroniConstant) := by
  have hT : ∀ T : ℝ, 0 ≤ T →
      ∫ t in (0 : ℝ)..T, Real.exp (-1 * t - expIntE t) = T * Real.exp (-expIntE T) := by
    intro T hT
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun x => x * Real.exp (-expIntE x)) (Real.exp (-1 * t - expIntE t)) t := by
      intro t _
      have hexp : HasDerivAt (fun x => Real.exp (-expIntE x))
          (Real.exp (-expIntE t) * (-expIntKernel t)) t :=
        (hasDerivAt_expIntE t).neg.exp
      refine ((hasDerivAt_id t).mul hexp).congr_deriv ?_
      by_cases ht0 : t = 0
      · subst ht0; simp [expIntE]
      · rw [expIntKernel_of_ne_zero ht0]
        have heq : Real.exp (-1 * t - expIntE t) = Real.exp (-t) * Real.exp (-expIntE t) := by
          rw [← Real.exp_add]; ring_nf
        rw [heq]
        simp only [id_eq]
        field_simp [ht0]
        ring
    have hi : IntervalIntegrable (fun t : ℝ => Real.exp (-1 * t - expIntE t)) volume 0 T :=
      (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_expIntE)).intervalIntegrable 0 T
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi
    simpa using hFTC
  have hL : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, Real.exp (-1 * t - expIntE t))
      atTop (𝓝 (pAdj 1)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 (pAdj_integrableOn one_pos) tendsto_id
  have hR : Tendsto (fun T : ℝ => T * Real.exp (-expIntE T))
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
    have h0 : Tendsto (fun T : ℝ => Real.exp (-(expIntE T - Real.log T)))
        atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) :=
      Real.continuous_exp.continuousAt.tendsto.comp tendsto_expIntE_sub_log.neg
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T (hT : 0 < T)
    rw [neg_sub, Real.exp_sub, Real.exp_log hT, mul_comm, div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  have hL' : Tendsto (fun T : ℝ => T * Real.exp (-expIntE T)) atTop (𝓝 (pAdj 1)) := by
    refine hL.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT_nonneg
    exact hT T hT_nonneg
  exact tendsto_nhds_unique hL' hR

lemma pAdj_continuousOn : ContinuousOn pAdj (Set.Ioi 0) := by
  intro s hs
  exact (pAdj_hasDerivAt (Set.mem_Ioi.mp hs)).continuousAt.continuousWithinAt

/-- Adjoint pairing functional `J(C, s) = s * (F(C, s) + f(C, s)) * p(s) + ∫_{s-1}^s (F(C, t) + f(C, t)) * p(t+1) dt`. -/
def J_buf (C s : ℝ) : ℝ :=
  s * (buchstabF C s + buchstabf C s) * pAdj s +
    ∫ t in (s - 1)..s, (buchstabF C t + buchstabf C t) * pAdj (t + 1)

lemma J_buf_const (C : ℝ) {s : ℝ} (hs : 2 ≤ s) : J_buf C s = J_buf C 2 := by
  let S : ℝ → ℝ := fun t => buchstabF C t + buchstabf C t
  let H : ℝ → ℝ := fun t => S t * pAdj (t + 1)
  have hS_cont : ContinuousOn S (Set.Ioi 0) :=
    (buchstabF_continuousOn C).add (buchstabf_continuousOn C)
  have hp1_cont : ContinuousOn (fun t : ℝ => pAdj (t + 1)) (Set.Ici 0) :=
    pAdj_continuousOn.comp (continuousOn_id.add continuousOn_const) fun t ht => by
      simp only [Set.mem_Ioi]; linarith [Set.mem_Ici.mp ht]
  have hH_cont : ContinuousOn H (Set.Ioi 0) :=
    hS_cont.mul (hp1_cont.mono fun _ ht => by simp only [Set.mem_Ici]; linarith [Set.mem_Ioi.mp ht])
  have hS_eq : ∀ t : ℝ, 2 ≤ t → t * S t = 2 * S 2 + ∫ u in (2 : ℝ)..t, S (u - 1) := by
    intro t ht
    have hF := buchstabF_integral_eq C (le_refl 2) ht
    have hf := buchstabf_integral_eq C (le_refl 2) ht
    have hiF : IntervalIntegrable (fun u => buchstabF C (u - 1)) volume 2 t :=
      buchstab_intervalIntegrable_shift (buchstabF_continuousOn C) (by norm_num) (by linarith)
    have hif : IntervalIntegrable (fun u => buchstabf C (u - 1)) volume 2 t :=
      buchstab_intervalIntegrable_shift (buchstabf_continuousOn C) (by norm_num) (by linarith)
    have hadd := intervalIntegral.integral_add hiF hif
    dsimp [S] at hadd ⊢
    linarith [hF, hf]
  have hH_int : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable H volume a b := fun a b ha hb =>
    (hH_cont.mono fun t ht => by
      rw [Set.mem_uIcc] at ht
      rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ioi] <;> linarith).intervalIntegrable
  have hJ_cont : ContinuousOn (J_buf C) (Set.Icc 2 s) := by
    have h1 : ContinuousOn (fun x => x * S x * pAdj x) (Set.Icc 2 s) :=
      (continuousOn_id.mul (hS_cont.mono fun x hx => by simp only [Set.mem_Ioi]; linarith [hx.1])).mul
        (pAdj_continuousOn.mono fun x hx => by simp only [Set.mem_Ioi]; linarith [hx.1])
    have hI_cont : ContinuousOn (fun x => ∫ t in (1 : ℝ)..x, H t) (Set.Ici 1) := by
      intro x hx
      have hx1 : 1 ≤ x := Set.mem_Ici.mp hx
      have hIcc : ContinuousOn (fun v => ∫ t in (1 : ℝ)..v, H t) (Set.Icc 1 (x + 1)) := by
        simpa [uIcc_of_le (by linarith : (1 : ℝ) ≤ x + 1)] using
          intervalIntegral.continuousOn_primitive_interval' (hH_int 1 (x + 1) (by norm_num) (by linarith)) left_mem_uIcc
      have hnhds : Set.Icc (1 : ℝ) (x + 1) ∈ 𝓝[Set.Ici 1] x := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        exact ⟨Set.Iio (x + 1), Iio_mem_nhds (by linarith), fun y ⟨hy1, hy2⟩ => ⟨hy2, hy1.le⟩⟩
      exact (hIcc x ⟨hx1, by linarith⟩).mono_of_mem_nhdsWithin hnhds
    have h2 : ContinuousOn (fun x => ∫ t in (x - 1)..x, H t) (Set.Icc 2 s) := by
      have hsub_eq : EqOn (fun x => ∫ t in (x - 1)..x, H t)
          (fun x => (∫ t in (1 : ℝ)..x, H t) - ∫ t in (1 : ℝ)..(x - 1), H t) (Set.Icc 2 s) := by
        intro x hx
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hH_int 1 (x - 1) (by norm_num) (by linarith [hx.1]))
          (hH_int (x - 1) x (by linarith [hx.1]) (by linarith [hx.1]))
        linarith
      refine ContinuousOn.congr ?_ hsub_eq
      refine (hI_cont.mono fun x hx => by simp only [Set.mem_Ici]; linarith [hx.1]).sub ?_
      exact hI_cont.comp (continuousOn_id.sub continuousOn_const) fun x hx => by
        simp only [Set.mem_Ici]; linarith [hx.1]
    exact h1.add h2
  have hderiv : ∀ x ∈ Set.Ioo 2 s, HasDerivAt (J_buf C) 0 x := by
    intro x hx
    have hx2 : 2 < x := hx.1
    have hx0 : 0 < x := by linarith
    have hx1 : 1 < x := by linarith
    have hS_shift_cont : ContinuousOn (fun u => S (u - 1)) (Set.Ioi 1) :=
      hS_cont.comp (continuousOn_id.sub continuousOn_const) fun u hu => by
        simp only [Set.mem_Ioi] at hu ⊢; linarith
    have hi_S : IntervalIntegrable (fun u => S (u - 1)) volume 2 x :=
      (hS_shift_cont.mono fun u hu => by
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ioi] <;> linarith).intervalIntegrable
    have hI_S := intervalIntegral.integral_hasDerivAt_right hi_S
      (hS_shift_cont.stronglyMeasurableAtFilter isOpen_Ioi x hx1)
      (hS_shift_cont.continuousAt (Ioi_mem_nhds hx1))
    have hxS_d : HasDerivAt (fun t => t * S t) (S (x - 1)) x := by
      refine (((hasDerivAt_const x (2 * S 2)).add hI_S).congr_deriv (by ring)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx2] with t ht
      exact hS_eq t ht.le
    have hp_d := pAdj_hasDerivAt hx0
    have hprod_d := hxS_d.mul hp_d
    have hI_top := intervalIntegral.integral_hasDerivAt_right (hH_int 1 x (by norm_num) hx0)
      (hH_cont.stronglyMeasurableAtFilter isOpen_Ioi x hx0)
      (hH_cont.continuousAt (Ioi_mem_nhds hx0))
    have hI_bot_base := intervalIntegral.integral_hasDerivAt_right (hH_int 1 (x - 1) (by norm_num) (by linarith))
      (hH_cont.stronglyMeasurableAtFilter isOpen_Ioi (x - 1) (by simp only [Set.mem_Ioi]; linarith))
      (hH_cont.continuousAt (Ioi_mem_nhds (by linarith)))
    have hI_bot : HasDerivAt (fun t => ∫ u in (1 : ℝ)..(t - 1), H u) (H (x - 1)) x := by
      have hlin : HasDerivAt (fun t : ℝ => t - 1) 1 x := by
        simpa using (hasDerivAt_id x).sub_const (1 : ℝ)
      simpa [Function.comp_def] using hI_bot_base.comp x hlin
    have hI_d : HasDerivAt (fun t => ∫ u in (t - 1)..t, H u) (H x - H (x - 1)) x := by
      refine (hI_top.sub hI_bot).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx2] with t (ht : (2 : ℝ) < t)
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hH_int 1 (t - 1) (by norm_num) (by linarith))
        (hH_int (t - 1) t (by linarith) (by linarith))
      exact eq_sub_iff_add_eq'.mpr hadd
    have hsum_d := hprod_d.add hI_d
    refine hsum_d.congr_deriv ?_
    dsimp [H, S]
    rw [show x - 1 + 1 = x by ring]
    field_simp [hx0.ne']
    ring
  have hFTC := integral_eq_sub_of_hasDerivAt_of_le hs hJ_cont hderiv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hFTC
  linarith

lemma J_buf_at_two (C : ℝ) : J_buf C 2 = C * Real.exp (-Real.eulerMascheroniConstant) := by
  have hF2 : buchstabF C 2 = C / 2 := buchstabF_on_zero_two C (by norm_num) (le_refl 2)
  have hf2 : buchstabf C 2 = 0 := buchstabf_le_two C (le_refl 2)
  have hcongr : ∫ t in (1 : ℝ)..2, (buchstabF C t + buchstabf C t) * pAdj (t + 1) =
      ∫ t in (1 : ℝ)..2, C * (pAdj (t + 1) / t) := by
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    rw [buchstabF_on_zero_two C (by linarith [ht.1]) ht.2, buchstabf_le_two C ht.2]
    ring
  have hIBP : ∫ t in (1 : ℝ)..2, pAdj (t + 1) / t = pAdj 1 - pAdj 2 := by
    have hderiv : ∀ t ∈ uIcc (1 : ℝ) 2, HasDerivAt (fun x => -pAdj x) (pAdj (t + 1) / t) t := by
      intro t ht
      rw [uIcc_of_le (by norm_num)] at ht
      exact (pAdj_hasDerivAt (by linarith [ht.1])).neg.congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t => pAdj (t + 1) / t) volume 1 2 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by norm_num)]
      refine (pAdj_continuousOn.comp (continuousOn_id.add continuousOn_const)
        fun t ht => by dsimp; simp only [Set.mem_Ioi]; linarith [ht.1]).div continuousOn_id
        fun t ht => by show t ≠ 0; linarith [ht.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  unfold J_buf
  rw [show (2 : ℝ) - 1 = 1 by norm_num, hF2, hf2, hcongr, intervalIntegral.integral_const_mul, hIBP,
    pAdj_one_eq]
  ring

lemma tendsto_J_buf_atTop : Tendsto (J_buf (3 * F_ser 3)) atTop (𝓝 2) := by
  set C : ℝ := 3 * F_ser 3
  have hF_lim : Tendsto (buchstabF C) atTop (𝓝 1) := by
    refine tendsto_F_ser_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact F_ser_and_f_ser_eq_buchstab.1 s hs
  have hf_lim : Tendsto (buchstabf C) atTop (𝓝 1) := by
    refine tendsto_f_ser_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
    exact F_ser_and_f_ser_eq_buchstab.2 s hs
  have h1 : Tendsto (fun s : ℝ => s * (buchstabF C s + buchstabf C s) * pAdj s) atTop (𝓝 2) := by
    have hmul := (hF_lim.add hf_lim).mul tendsto_mul_pAdj_atTop
    simp only [show (1 + 1 : ℝ) * 1 = 2 by norm_num] at hmul
    refine hmul.congr' ?_
    filter_upwards with s
    ring
  have h2 : Tendsto (fun s : ℝ => ∫ t in (s - 1)..s, (buchstabF C t + buchstabf C t) * pAdj (t + 1))
      atTop (𝓝 0) := by
    have hev_bd : ∀ᶠ t in atTop, |buchstabF C t + buchstabf C t| ≤ 3 := by
      have hlim : Tendsto (fun t : ℝ => |buchstabF C t + buchstabf C t|) atTop (𝓝 2) := by
        simpa [show |(1 : ℝ) + 1| = 2 by norm_num] using (hF_lim.add hf_lim).abs
      exact (hlim.eventually (Iio_mem_nhds (by norm_num))).mono fun _ h => h.le
    rw [eventually_atTop] at hev_bd
    obtain ⟨M, hM⟩ := hev_bd
    have hzero : Tendsto (fun s : ℝ => 3 / s) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 3
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hzero (Eventually.of_forall fun _ => norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop (max M 1 + 1)] with s hs
    have hsM : M ≤ s - 1 := by linarith [le_max_left M 1]
    have hs1 : 1 ≤ s - 1 := by linarith [le_max_right M 1]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := s - 1) (b := s)
      (C := 3 / s) (f := fun t => (buchstabF C t + buchstabf C t) * pAdj (t + 1)) fun t ht => by
        rw [uIoc_of_le (by linarith)] at ht
        have hpb := pAdj_bounds (s := t + 1) (by linarith [ht.1, hs1])
        have hp_nn : 0 ≤ pAdj (t + 1) := le_trans (div_nonneg zero_le_one (by linarith [ht.1, hs1])) hpb.1
        have hp_le : pAdj (t + 1) ≤ 1 / s :=
          hpb.2.trans (one_div_le_one_div_of_le (by linarith) (by linarith [ht.1, hs1]))
        have hS_bd : |buchstabF C t + buchstabf C t| ≤ 3 := hM t (by linarith [ht.1])
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp_nn]
        calc |buchstabF C t + buchstabf C t| * pAdj (t + 1)
            ≤ 3 * (1 / s) := mul_le_mul hS_bd hp_le hp_nn (by norm_num)
          _ = 3 / s := by ring
    simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)] using hnorm
  have h12 := h1.add h2
  simp only [add_zero] at h12
  exact h12

theorem three_mul_F_ser_three_eq_cBuchstab : 3 * F_ser 3 = cBuchstab := by
  have hconst : Tendsto (J_buf (3 * F_ser 3)) atTop (𝓝 (J_buf (3 * F_ser 3) 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
    exact (J_buf_const (3 * F_ser 3) hs).symm
  have h2 := tendsto_nhds_unique hconst tendsto_J_buf_atTop
  rw [J_buf_at_two] at h2
  unfold cBuchstab
  have hexp_ne : Real.exp (-Real.eulerMascheroniConstant) ≠ 0 := (Real.exp_pos _).ne'
  calc 3 * F_ser 3 = (3 * F_ser 3 * Real.exp (-Real.eulerMascheroniConstant)) *
      Real.exp Real.eulerMascheroniConstant := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = 2 * Real.exp Real.eulerMascheroniConstant := by rw [h2]

theorem buchstabSeriesPremise_proved : BuchstabSeriesPremise := by
  constructor
  · intro s hs
    have hsum := (summable_fHat_odd hs).hasSum
    have heq : ∑' k : ℕ, fHat (2 * k + 1) s = buchstabF cBuchstab s - 1 := by
      have h1 : F_ser s = buchstabF (3 * F_ser 3) s := F_ser_and_f_ser_eq_buchstab.1 s hs
      rw [three_mul_F_ser_three_eq_cBuchstab] at h1
      unfold F_ser at h1
      linarith
    rwa [heq] at hsum
  · intro s hs
    have hs1 : 1 ≤ s := by linarith
    have hsum := (summable_fHat_even hs1).hasSum
    have heq : ∑' k : ℕ, fHat (2 * (k + 1)) s = 1 - buchstabf cBuchstab s := by
      have h1 : f_ser s = buchstabf (3 * F_ser 3) s := F_ser_and_f_ser_eq_buchstab.2 s hs
      rw [three_mul_F_ser_three_eq_cBuchstab] at h1
      unfold f_ser at h1
      linarith
    rwa [heq] at hsum

end AdjointEvaluation

end

end BuchstabSwitching.External
end SphMS

namespace SphMS
namespace BjsBridge

open BuchstabSwitching
open MeasureTheory intervalIntegral
open scoped BigOperators

/-! ### 1. Discharged BJS Explicit Linear Sieve Bounds -/

/-- All-level upper sieve with the Buchstab-series premise discharged. -/
theorem upper_explicit {I Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) {z D ε : ℝ}
    (hz : 1 < z) (hDz : z ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (ha : ∀ n ∈ I, 0 ≤ a n)
    (hprime : ∀ p ∈ Q ∪ P', p.Prime)
    (hQ_V : 0 ≤ eulerProd g Q)
    (hP'_lt : ∀ p ∈ P', (p : ℝ) < z)
    (hg : ∀ p ∈ P', 0 ≤ g p ∧ g p ≤ 1)
    (hCond : AllLevelsMertensCond g P' (1 + ε)) :
    let s := Real.log D / Real.log z
    sieveCount I a (Q ∪ P') ≤
      (buchstabF cBuchstab s + ε * C1_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) *
          sieveMass I a * eulerProd g (Q ∪ P') + riRemPlus I a (gProd g) Q P' D := by
  have hs : 1 ≤ Real.log D / Real.log z :=
    (le_div_iff₀ (Real.log_pos hz)).2 (by simpa using Real.log_le_log (by linarith : 0 < z) hDz)
  exact bjs_linear_sieve_upper hdisj a g hz hDz hε0 hε validDecaySeq_const ha hprime hQ_V
    hP'_lt hg hCond (BuchstabSwitching.External.buchstabSeriesPremise_proved.1 _ hs)

/-- All-level lower sieve with the Buchstab-series premise discharged. -/
theorem lower_explicit {I Q P' : Finset ℕ} (hdisj : Disjoint Q P')
    (a g : ℕ → ℝ) {z D ε : ℝ}
    (hz : 1 < z) (hDz : z ^ 2 ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 74)
    (ha : ∀ n ∈ I, 0 ≤ a n)
    (hprime : ∀ p ∈ Q ∪ P', p.Prime)
    (hQ_V : 0 ≤ eulerProd g Q)
    (hP'_lt : ∀ p ∈ P', (p : ℝ) < z)
    (hg : ∀ p ∈ P', 0 ≤ g p ∧ g p ≤ 1)
    (hCond : AllLevelsMertensCond g P' (1 + ε)) :
    let s := Real.log D / Real.log z
    (buchstabf cBuchstab s - ε * C2_bjs constDecaySeq ε * Real.exp 2 * h_bjs s) *
          sieveMass I a * eulerProd g (Q ∪ P') - riRemMinus I a (gProd g) Q P' D ≤
      sieveCount I a (Q ∪ P') := by
  have hs : 2 ≤ Real.log D / Real.log z := by
    apply (le_div_iff₀ (Real.log_pos hz)).2
    have h := Real.log_le_log (by positivity : 0 < z ^ 2) hDz
    simpa [Real.log_pow] using h
  exact bjs_linear_sieve_lower hdisj a g hz hDz hε0 hε validDecaySeq_const ha hprime hQ_V
    hP'_lt hg hCond (BuchstabSwitching.External.buchstabSeriesPremise_proved.2 _ hs)

/-! ### 2. Lifting `AllLevelsMertensCondFrom` to `AllLevelsMertensCond` -/

/-- If all primes in `P'` satisfy `u ≤ p`, then `AllLevelsMertensCondFrom g P' u K`
upgrades directly to unconditional `AllLevelsMertensCond g P' K`. -/
theorem allLevelsMertensCond_of_from_and_ge {g : ℕ → ℝ} {P' : Finset ℕ} {u K : ℝ}
    (hg : ∀ p ∈ P', g p ≤ 1)
    (hP'_ge : ∀ p ∈ P', u ≤ (p : ℝ))
    (hK : 1 ≤ K)
    (hCond : AllLevelsMertensCondFrom g P' u K) :
    AllLevelsMertensCond g P' K := by
  intro w z₁ hw hwz
  rcases le_or_gt u w with huw | hwu
  · exact hCond hw huw hwz
  · have hemp_w : P'.filter (fun p : ℕ => (p : ℝ) < w) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hp hpw
      linarith [hP'_ge p hp]
    rw [hemp_w, sieveV, Finset.prod_empty]
    rcases le_or_gt z₁ u with hzu | huz
    · have hemp_z : P'.filter (fun p : ℕ => (p : ℝ) < z₁) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hp hpz
        linarith [hP'_ge p hp]
      rw [hemp_z, sieveV, Finset.prod_empty, mul_one]
      have hlogw : 0 < Real.log w := Real.log_pos hw
      have hlog_le : Real.log w ≤ Real.log z₁ := Real.log_le_log (by linarith) hwz
      have hratio : 1 ≤ Real.log z₁ / Real.log w := (one_le_div hlogw).mpr hlog_le
      nlinarith
    · have hu1 : 1 < u := lt_trans hw hwu
      have hfrom := hCond hu1 le_rfl huz.le
      have hemp_u : P'.filter (fun p : ℕ => (p : ℝ) < u) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hp hpu
        linarith [hP'_ge p hp]
      rw [hemp_u, sieveV, Finset.prod_empty] at hfrom
      have hlogw : 0 < Real.log w := Real.log_pos hw
      have hlogz : 0 < Real.log z₁ := Real.log_pos (lt_trans hu1 huz)
      have hlog_wu : Real.log w ≤ Real.log u := Real.log_le_log (by linarith) hwu.le
      have hdiv : Real.log z₁ / Real.log u ≤ Real.log z₁ / Real.log w :=
        div_le_div_of_nonneg_left hlogz.le hlogw hlog_wu
      have hV_nn : 0 ≤ sieveV g (P'.filter (fun p : ℕ => (p : ℝ) < z₁)) :=
        sieveV_nonneg fun p hp => hg p (Finset.filter_subset _ P' hp)
      have hK_nn : 0 ≤ K := by linarith
      exact hfrom.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv hK_nn) hV_nn)

/-! ### 3. Normalized Buchstab Functions `u_F`, `u_f` and Scaling Identities -/

/-- Normalized upper Buchstab function `u_F(s) = s * F(2, s) / 2`. -/
noncomputable def u_F (s : ℝ) : ℝ := s * buchstabF 2 s / 2

/-- Normalized lower Buchstab function `u_f(s) = s * f(2, s) / 2`. -/
noncomputable def u_f (s : ℝ) : ℝ := s * buchstabf 2 s / 2

theorem buchstabF_cBuchstab_eq (s : ℝ) :
    buchstabF cBuchstab s = Real.exp Real.eulerMascheroniConstant * buchstabF 2 s := by
  rw [buchstabF_smul cBuchstab s, buchstabF_smul 2 s, cBuchstab]
  ring

theorem buchstabf_cBuchstab_eq (s : ℝ) :
    buchstabf cBuchstab s = Real.exp Real.eulerMascheroniConstant * buchstabf 2 s := by
  rw [buchstabf_smul cBuchstab s, buchstabf_smul 2 s, cBuchstab]
  ring

theorem buchstabF_two_eq {s : ℝ} (hs : s ≠ 0) :
    buchstabF 2 s = 2 * u_F s / s := by
  unfold u_F
  field_simp

theorem buchstabf_two_eq {s : ℝ} (hs : s ≠ 0) :
    buchstabf 2 s = 2 * u_f s / s := by
  unfold u_f
  field_simp

theorem buchstabF_cBuchstab_mul_exp_neg_gamma {s : ℝ} (hs : s ≠ 0) :
    buchstabF cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) = 2 * u_F s / s := by
  rw [buchstabF_cBuchstab_eq, buchstabF_two_eq hs]
  have h1 : Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc Real.exp Real.eulerMascheroniConstant * (2 * u_F s / s) * Real.exp (-Real.eulerMascheroniConstant)
      = (Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant)) * (2 * u_F s / s) := by
        ring
    _ = 2 * u_F s / s := by rw [h1, one_mul]

theorem buchstabf_cBuchstab_mul_exp_neg_gamma {s : ℝ} (hs : s ≠ 0) :
    buchstabf cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) = 2 * u_f s / s := by
  rw [buchstabf_cBuchstab_eq, buchstabf_two_eq hs]
  have h1 : Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc Real.exp Real.eulerMascheroniConstant * (2 * u_f s / s) * Real.exp (-Real.eulerMascheroniConstant)
      = (Real.exp Real.eulerMascheroniConstant * Real.exp (-Real.eulerMascheroniConstant)) * (2 * u_f s / s) := by
        ring
    _ = 2 * u_f s / s := by rw [h1, one_mul]

theorem u_F_on_zero_three {s : ℝ} (hs0 : 0 < s) (hs3 : s ≤ 3) : u_F s = 1 := by
  unfold u_F
  rw [buchstabF_on_zero_three 2 hs0 hs3]
  have hne : s ≠ 0 := hs0.ne'
  field_simp

theorem u_f_le_two {s : ℝ} (hs : s ≤ 2) : u_f s = 0 := by
  unfold u_f
  rw [buchstabf_le_two 2 hs]
  ring

theorem u_F_integral_eq {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    u_F s - u_F a = ∫ t in a..s, u_f (t - 1) / (t - 1) := by
  have h := buchstabF_integral_eq 2 ha has
  have hcongr : ∫ t in a..s, buchstabf 2 (t - 1) = ∫ t in a..s, 2 * (u_f (t - 1) / (t - 1)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le has] at ht
    have ht1 : t - 1 ≠ 0 := by linarith [ht.1]
    rw [buchstabf_two_eq ht1]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul] at h
  unfold u_F
  linarith

theorem u_f_integral_eq {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    u_f s - u_f a = ∫ t in a..s, u_F (t - 1) / (t - 1) := by
  have h := buchstabf_integral_eq 2 ha has
  have hcongr : ∫ t in a..s, buchstabF 2 (t - 1) = ∫ t in a..s, 2 * (u_F (t - 1) / (t - 1)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le has] at ht
    have ht1 : t - 1 ≠ 0 := by linarith [ht.1]
    rw [buchstabF_two_eq ht1]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul] at h
  unfold u_f
  linarith

theorem u_F_continuousOn : ContinuousOn u_F (Set.Ioi 0) :=
  (continuousOn_id.mul (buchstabF_continuousOn 2)).div_const 2

theorem u_f_continuousOn : ContinuousOn u_f (Set.Ioi 0) :=
  (continuousOn_id.mul (buchstabf_continuousOn 2)).div_const 2

theorem u_f_nonneg (s : ℝ) : 0 ≤ u_f s := by
  by_cases hs : s ≤ 2
  · rw [u_f_le_two hs]
  · have hs2 : 2 < s := lt_of_not_ge hs
    have hmono := buchstabf_monotoneOn (c := 2) (by norm_num)
    have hf_nn : 0 ≤ buchstabf 2 s := by
      have h2 := hmono (by simp : (2 : ℝ) ∈ Set.Ioi 0) (by simp; linarith : s ∈ Set.Ioi 0) hs2.le
      rwa [buchstabf_le_two 2 le_rfl] at h2
    unfold u_f
    positivity

theorem u_F_ge_one {s : ℝ} (hs : 0 < s) : 1 ≤ u_F s := by
  by_cases hs3 : s ≤ 3
  · rw [u_F_on_zero_three hs hs3]
  · have h3s : 3 ≤ s := le_of_not_ge hs3
    have hI := u_F_integral_eq (a := 3) (by norm_num) h3s
    have hF3 : u_F 3 = 1 := u_F_on_zero_three (by norm_num) le_rfl
    have hint_nn : 0 ≤ ∫ t in (3 : ℝ)..s, u_f (t - 1) / (t - 1) := by
      refine intervalIntegral.integral_nonneg h3s fun t ht => ?_
      exact div_nonneg (u_f_nonneg _) (by linarith [ht.1])
    linarith

theorem u_F_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ u_F s :=
  le_trans zero_le_one (u_F_ge_one hs)

theorem u_F_monotoneOn : MonotoneOn u_F (Set.Ioi 0) := by
  intro a ha b hb hab
  rcases le_or_gt b 3 with hb3 | hb3
  · rw [u_F_on_zero_three ha (hab.trans hb3), u_F_on_zero_three hb hb3]
  · rcases le_or_gt a 3 with ha3 | ha3
    · rw [u_F_on_zero_three ha ha3]
      exact u_F_ge_one hb
    · have hI := u_F_integral_eq (a := a) (by linarith) hab
      have hint_nn : 0 ≤ ∫ t in a..b, u_f (t - 1) / (t - 1) := by
        refine intervalIntegral.integral_nonneg hab fun t ht => ?_
        exact div_nonneg (u_f_nonneg _) (by linarith [ht.1])
      linarith

theorem u_f_monotoneOn : MonotoneOn u_f (Set.Ioi 0) := by
  intro a ha b hb hab
  rcases le_or_gt b 2 with hb2 | hb2
  · rw [u_f_le_two (hab.trans hb2), u_f_le_two hb2]
  · rcases le_or_gt a 2 with ha2 | ha2
    · rw [u_f_le_two ha2]
      exact u_f_nonneg b
    · have hI := u_f_integral_eq (a := a) (by linarith) hab
      have hint_nn : 0 ≤ ∫ t in a..b, u_F (t - 1) / (t - 1) := by
        refine intervalIntegral.integral_nonneg hab fun t ht => ?_
        exact div_nonneg (u_F_nonneg (by linarith [ht.1])) (by linarith [ht.1])
      linarith

theorem u_F_le_self {s : ℝ} (hs : 1 ≤ s) : u_F s ≤ s := by
  have hanti := buchstabF_antitoneOn (c := 2) (by norm_num)
  have hle : buchstabF 2 s ≤ buchstabF 2 1 :=
    hanti (by simp : (1 : ℝ) ∈ Set.Ioi 0) (by simp; linarith : s ∈ Set.Ioi 0) hs
  have hF1 : buchstabF 2 1 = 2 := by
    rw [buchstabF_on_zero_two 2 (by norm_num) (by norm_num)]
    norm_num
  rw [hF1] at hle
  unfold u_F
  nlinarith

theorem u_f_le_self {s : ℝ} (hs : 1 ≤ s) : u_f s ≤ s := by
  have hlt := buchstabf_lt_buchstabF (c := 2) (by norm_num) (by linarith : 0 < s)
  have hle : u_f s ≤ u_F s := by
    unfold u_f u_F
    nlinarith
  exact hle.trans (u_F_le_self hs)

/-! ### 4. Exact Real Direct and Switched Integral Targets -/

/-- Direct sieve kernel `4 * u_{f/F}(rem / t_q) / rem`. -/
noncomputable def directKernel (q : ℕ) (isLower : Bool) (rem : ℝ) : ℝ :=
  4 * (if isLower then u_f (rem / ChenCore.cutR q) else u_F (rem / ChenCore.cutR q)) / rem

/-- Iterated direct integral over the marked bin intervals `[t_i, t_{i+1}]`. -/
noncomputable def directIterIntegral (q : ℕ) (isLower : Bool) : List ℕ → ℝ → ℝ
  | [], rem => directKernel q isLower rem
  | i :: rest, rem =>
      ∫ x in ChenCore.cutR i..ChenCore.cutR (i + 1),
        (1 / x) * directIterIntegral q isLower rest (rem - x)

/-- Weighted contribution of a single row `(ids, q, w)` in `ChenCore.weightTable`. -/
noncomputable def directRowIntegral (row : List ℕ × ℕ × ℤ) : ℝ :=
  let ids := row.1
  let q := row.2.1
  let w := row.2.2
  ((w : ℝ) / (1000 * (ChenCore.occFact ids : ℝ))) *
    directIterIntegral q (decide (0 < w)) ids ChenCore.θ

/-- Exact real direct sieve integral target `A`. -/
noncomputable def realDirectIntegral : ℝ :=
  (ChenCore.weightTable.map directRowIntegral).sum

/-- Iterated switching slice integral over `x_a ∈ [t_{v_a}, t_{v_a + 1}]` with `∑ x_a = rem`. -/
noncomputable def switchSliceIntegral : List ℕ → ℝ → ℝ
  | [], _ => 0
  | [i], rem =>
      if ChenCore.cutR i ≤ rem ∧ rem ≤ ChenCore.cutR (i + 1) then 1 / rem else 0
  | i :: rest, rem =>
      ∫ x in ChenCore.cutR i..ChenCore.cutR (i + 1),
        (1 / x) * switchSliceIntegral rest (rem - x)

/-- Normalized slice integral `J(v)` for a switching occupancy `v`. -/
noncomputable def switchOccJ (v : List ℕ) : ℝ :=
  switchSliceIntegral v 1 / (ChenCore.occFact v : ℝ)

/-- Exact real switching integral target `B = (4 / θ) * ∑_v max(W(v), 0) * J(v)`. -/
noncomputable def realSwitchIntegral : ℝ :=
  (4 / ChenCore.θ) *
    (ChenCore.allSwitchOccs.map (fun v => max (ChenCore.weightW v) 0 * switchOccJ v)).sum

theorem realSwitchIntegral_eq_sum_pos :
    realSwitchIntegral =
      (4 / ChenCore.θ) *
        ((ChenCore.allSwitchOccs.filter (fun v => decide (0 < ChenCore.weightMilli v))).map
          (fun v => ChenCore.weightW v * switchOccJ v)).sum := by
  unfold realSwitchIntegral
  apply congrArg ((4 / ChenCore.θ) * ·)
  have haux : ∀ l : List (List ℕ),
      (l.map (fun v => max (ChenCore.weightW v) 0 * switchOccJ v)).sum =
      ((l.filter (fun v => decide (0 < ChenCore.weightMilli v))).map
        (fun v => ChenCore.weightW v * switchOccJ v)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases hpos : 0 < ChenCore.weightMilli v
      · have hWpos : 0 < ChenCore.weightW v := by
          unfold ChenCore.weightW
          have hR : (0 : ℝ) < (ChenCore.weightMilli v : ℝ) := by exact_mod_cast hpos
          positivity
        simp [hpos, max_eq_left hWpos.le, ih]
      · have hWle : ChenCore.weightW v ≤ 0 := by
          unfold ChenCore.weightW
          have hle : ChenCore.weightMilli v ≤ 0 := not_lt.mp hpos
          have hR : (ChenCore.weightMilli v : ℝ) ≤ 0 := by exact_mod_cast hle
          linarith
        simp [hpos, max_eq_right hWle, ih]
  exact haux ChenCore.allSwitchOccs

end BjsBridge
end SphMS

namespace SphMS
namespace ExceptionalModuli

open Finset
open scoped BigOperators

/-! ### 1. Markov exceptional-modulus count, regrouping, CRT, and square hits -/

/-- A single Markov step, with a threshold lowered uniformly over the modulus range.
The error function may already include a maximum over all reduced residue classes. -/
theorem card_bad_moduli_le
    (D : Finset ℕ) (R : ℕ → ℝ) (T X L C : ℝ)
    (hD : ∀ d ∈ D, 0 < (d : ℝ) ∧ (d : ℝ) ≤ T)
    (hX : 0 < X) (hL : 0 < L) (hT : 0 < T)
    (hR : ∀ d ∈ D, 0 ≤ R d)
    (hTotal : ∑ d ∈ D, R d ≤ C * X / L ^ 9) :
    ((D.filter fun (d : ℕ) => X / ((d : ℝ) * L ^ 4) < R d).card : ℝ) ≤ C * T / L ^ 5 := by
  classical
  let B := D.filter fun (d : ℕ) => X / ((d : ℝ) * L ^ 4) < R d
  change (B.card : ℝ) ≤ _
  have hstep (d : ℕ) (hd : d ∈ B) : X / (T * L ^ 4) ≤ R d := by
    have hm := Finset.mem_filter.mp hd
    have hdt := hD d hm.1
    have hp : 0 < (d : ℝ) * L ^ 4 := mul_pos hdt.1 (pow_pos hL _)
    exact (div_le_div_of_nonneg_left hX.le hp
      (mul_le_mul_of_nonneg_right hdt.2 (pow_nonneg hL.le _))).trans hm.2.le
  have hs : (B.card : ℝ) * (X / (T * L ^ 4)) ≤ C * X / L ^ 9 := by
    calc
      _ = ∑ _d ∈ B, X / (T * L ^ 4) := by simp [nsmul_eq_mul]
      _ ≤ ∑ d ∈ B, R d := Finset.sum_le_sum hstep
      _ ≤ ∑ d ∈ D, R d := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun d hd _ => hR d hd)
      _ ≤ _ := hTotal
  have hz : 0 < X / (T * L ^ 4) := div_pos hX (mul_pos hT (pow_pos hL _))
  have ht := (le_div_iff₀ hz).2 hs
  calc
    (B.card : ℝ) ≤ (C * X / L ^ 9) / (X / (T * L ^ 4)) := ht
    _ = C * T / L ^ 5 := by
      field_simp [hL.ne', hX.ne', hT.ne']

/-- Natural-number product cutoff used before exceptional moduli are counted. -/
theorem product_pow_cutoff {N d k j : ℕ} (h : d ^ j * k ^ j ≤ N) :
    (d * k) ^ j ≤ N := by
  simpa [mul_pow] using h

/-- Every positive modulus `m` has at most one factor pair for each of its divisors.
Grouping the double sum avoids charging for a second copy of the number of moduli. -/
theorem regroup_modulus_errors (T D : ℕ) (W E : ℕ → ℝ)
    (hE : ∀ m, 0 ≤ E m) (hW0 : ∀ m, 0 ≤ W m) (hW : ∀ k m, 0 < m → k ∣ m → W k ≤ W m) :
    (∑ d ∈ Icc 1 T, ∑ k ∈ Icc 1 D, W k * E (d * k)) ≤
      ∑ m ∈ Icc 1 (T * D), (m.divisors.card : ℝ) * (W m * E m) := by
  classical
  let S := (Icc 1 T).product (Icc 1 D)
  let g : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  have hmaps : ∀ p ∈ S, g p ∈ Icc 1 (T * D) := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨h₁, h₂⟩
    rw [Finset.mem_Icc] at h₁ h₂ ⊢
    exact ⟨Nat.mul_pos h₁.1 h₂.1, Nat.mul_le_mul h₁.2 h₂.2⟩
  calc
    _ = ∑ p ∈ S, W p.2 * E (g p) :=
        (Finset.sum_product' (Icc 1 T) (Icc 1 D) (fun d k => W k * E (d * k))).symm
    _ = ∑ m ∈ Icc 1 (T * D),
          ∑ p ∈ S.filter (fun p => g p = m), W p.2 * E (g p) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro m hm
      have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
      have hmn : m ≠ 0 := hm_pos.ne'
      have hcard : (S.filter (fun p => g p = m)).card ≤ m.divisors.card := by
        have hsub : S.filter (fun p => g p = m) ⊆ m.divisorsAntidiagonal := by
          intro p hp
          exact Nat.mem_divisorsAntidiagonal.mpr ⟨(Finset.mem_filter.mp hp).2, hmn⟩
        simpa [← Nat.map_div_right_divisors] using Finset.card_le_card hsub
      have hnonneg : 0 ≤ W m * E m := mul_nonneg (hW0 m) (hE m)
      calc
        _ ≤ ∑ _p ∈ S.filter (fun p => g p = m), W m * E m := by
          apply Finset.sum_le_sum
          intro p hp
          have he := (Finset.mem_filter.mp hp).2
          have hdiv : p.2 ∣ m := he ▸ dvd_mul_left p.2 p.1
          rw [he]
          exact mul_le_mul_of_nonneg_right (hW _ _ hm_pos hdiv) (hE _)
        _ = ((S.filter (fun p => g p = m)).card : ℝ) * (W m * E m) := by
          simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnonneg

private theorem coprime_of_modEq_left {a b n : ℕ} (h : a ≡ b [MOD n])
    (hb : Nat.Coprime b n) : Nat.Coprime a n := by
  change a % n = b % n at h
  change a.gcd n = 1
  rw [Nat.gcd_comm a n, Nat.gcd_rec n a, h, ← Nat.gcd_rec n b, Nat.gcd_comm n b]
  exact hb

/-- Single reduced residue for two moduli, with uniqueness modulo the product. -/
theorem reduced_crt {d k a b : ℕ} (hd : 0 < d) (hk : 0 < k) (hdk : Nat.Coprime d k)
    (ha : Nat.Coprime a d) (hb : Nat.Coprime b k) :
    ∃ c < d * k, Nat.Coprime c (d * k) ∧
      ∀ x : ℕ, (x ≡ a [MOD d]) ∧ (x ≡ b [MOD k]) ↔ (x ≡ c [MOD d * k]) := by
  let C := Nat.chineseRemainder hdk a b
  refine ⟨C, Nat.chineseRemainder_lt_mul hdk a b hd.ne' hk.ne', ?_, ?_⟩
  · exact (coprime_of_modEq_left C.prop.1 ha).mul_right (coprime_of_modEq_left C.prop.2 hb)
  · intro x
    constructor
    · rintro ⟨h₁, h₂⟩
      exact Nat.chineseRemainder_modEq_unique hdk h₁ h₂
    · intro h
      obtain ⟨h₁, h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hdk).mpr h
      exact ⟨h₁.trans C.prop.1, h₂.trans C.prop.2⟩

/-- For an invertible residue class modulo `d` and a square with coprime base `r`,
there is at most one hit per block of size `d * r^2`. -/
theorem square_hits_le (N d a r : ℕ) (hcr : Nat.Coprime d r) :
    (((Finset.range (N + 1)).filter
      (fun m => (m ≡ a [MOD d]) ∧ r ^ 2 ∣ m)).card) ≤ N / (d * r ^ 2) + 1 := by
  classical
  let S := (Finset.range (N + 1)).filter (fun m => (m ≡ a [MOD d]) ∧ r ^ 2 ∣ m)
  let m₀ := d * r ^ 2
  have hcr₂ := (Nat.coprime_pow_right_iff (by decide : 0 < (2 : ℕ)) d r).2 hcr
  have hcard : S.card ≤ (Finset.range (N / m₀ + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x / m₀)
    · intro x hx
      have h := (Finset.mem_filter.mp hx).1
      have hn : x ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp h)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn))
    · intro x hx y hy hxy
      change x / m₀ = y / m₀ at hxy
      obtain ⟨_, hxa, hrx⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hya, hry⟩ := Finset.mem_filter.mp hy
      have hxy₁ : x ≡ y [MOD d] := hxa.trans hya.symm
      have hxy₂ : x ≡ y [MOD r ^ 2] :=
        (Nat.modEq_zero_iff_dvd.mpr hrx).trans (Nat.modEq_zero_iff_dvd.mpr hry).symm
      have hmod : Nat.mod x m₀ = Nat.mod y m₀ :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcr₂).mp ⟨hxy₁, hxy₂⟩
      calc
        x = Nat.mod x m₀ + m₀ * (x / m₀) := (Nat.mod_add_div x m₀).symm
        _ = Nat.mod y m₀ + m₀ * (y / m₀) := by rw [hmod, hxy]
        _ = y := Nat.mod_add_div y m₀
  simpa [S, m₀] using hcard

/-! ### 2. Divisor and totient helper lemmas for Tracks 1 and 4 -/

theorem divisors_card_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_image₂_le _ _ _

theorem divisors_card_le_of_dvd {k m : ℕ} (hkm : k ∣ m) (hm : m ≠ 0) :
    k.divisors.card ≤ m.divisors.card :=
  Finset.card_le_card (Nat.divisors_subset_of_dvd hm hkm)

/-- Specialization of `regroup_modulus_errors` to divisor-power weights `τ(k)^j`. -/
theorem regroup_modulus_errors_tau (T D j : ℕ) (E : ℕ → ℝ) (hE : ∀ m, 0 ≤ E m) :
    (∑ d ∈ Icc 1 T, ∑ k ∈ Icc 1 D, ((k.divisors.card : ℝ) ^ j) * E (d * k)) ≤
      ∑ m ∈ Icc 1 (T * D), ((m.divisors.card : ℝ) ^ (j + 1)) * E m := by
  have h := regroup_modulus_errors T D (fun k => (k.divisors.card : ℝ) ^ j) E hE
    (fun m => by positivity)
    (fun k m hm hkm => by
      have hc : (k.divisors.card : ℝ) ≤ (m.divisors.card : ℝ) := by
        exact_mod_cast divisors_card_le_of_dvd hkm hm.ne'
      exact pow_le_pow_left₀ (by positivity) hc j)
  refine h.trans_eq ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pow_succ']
  ring

private lemma sum_le_sum_of_maps_inj {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ} (e : α → β)
    (hmaps : ∀ a ∈ s, e a ∈ t) (hinj : Set.InjOn e (s : Set α))
    (hg_nn : ∀ b ∈ t, 0 ≤ g b) (hle : ∀ a ∈ s, f a ≤ g (e a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc ∑ a ∈ s, f a
      ≤ ∑ a ∈ s, g (e a) := Finset.sum_le_sum hle
    _ = ∑ b ∈ s.image e, g b := (Finset.sum_image hinj).symm
    _ ≤ ∑ b ∈ t, g b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun b hb _ => hg_nn b hb)

theorem totient_cast_eq_mul_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hfac := Nat.totient_eq_prod_factorization hn
  have hself := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at hfac hself
  have hcast_tot : (n.totient : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p - 1) * ((p : ℝ) - 1)) := by
    rw [hfac, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp1, Nat.cast_one]
  have hcast_n : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    conv_lhs => rw [← hself]
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => by rw [Nat.cast_pow]
  rw [hcast_tot, hcast_n, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpP.ne_zero
  have hk1 : 1 ≤ n.factorization p := by
    have hmem : p ∈ n.factorization.support := (Nat.support_factorization n).symm ▸ hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  have hpow : (p : ℝ) ^ (n.factorization p) = (p : ℝ) ^ (n.factorization p - 1) * (p : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
  rw [hpow]
  field_simp

theorem totient_mul_ge (a b : ℕ) : a.totient * b.totient ≤ (a * b).totient := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
  suffices hR : ((a.totient * b.totient : ℕ) : ℝ) ≤ ((a * b).totient : ℝ) by
    exact_mod_cast hR
  rw [Nat.cast_mul, totient_cast_eq_mul_prod_primeFactors ha,
    totient_cast_eq_mul_prod_primeFactors hb, totient_cast_eq_mul_prod_primeFactors hab,
    Nat.cast_mul, Nat.primeFactors_mul ha hb]
  let f : ℕ → ℝ := fun p => 1 - 1 / (p : ℝ)
  have hf : ∀ p ∈ a.primeFactors ∩ b.primeFactors, 0 ≤ f p ∧ f p ≤ 1 := by
    intro p hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    have hinv : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have hnn : 0 ≤ 1 / (p : ℝ) := by positivity
    exact ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
  have hmul : (∏ p ∈ a.primeFactors ∪ b.primeFactors, f p) *
      (∏ p ∈ a.primeFactors ∩ b.primeFactors, f p) =
      (∏ p ∈ a.primeFactors, f p) * (∏ p ∈ b.primeFactors, f p) :=
    Finset.prod_union_inter
  have hinter_le1 : ∏ p ∈ a.primeFactors ∩ b.primeFactors, f p ≤ 1 := by
    calc ∏ p ∈ a.primeFactors ∩ b.primeFactors, f p
        ≤ ∏ _p ∈ a.primeFactors ∩ b.primeFactors, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun p hp => (hf p hp).1) (fun p hp => (hf p hp).2)
      _ = 1 := Finset.prod_const_one
  have hunion_nn : 0 ≤ ∏ p ∈ a.primeFactors ∪ b.primeFactors, f p := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hpP : p.Prime := by
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact Nat.prime_of_mem_primeFactors h1
      · exact Nat.prime_of_mem_primeFactors h2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    have hinv : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    dsimp [f]
    linarith
  have hprod_le : (∏ p ∈ a.primeFactors, f p) * (∏ p ∈ b.primeFactors, f p) ≤
      ∏ p ∈ a.primeFactors ∪ b.primeFactors, f p := by
    rw [← hmul]
    calc (∏ p ∈ a.primeFactors ∪ b.primeFactors, f p) * (∏ p ∈ a.primeFactors ∩ b.primeFactors, f p)
        ≤ (∏ p ∈ a.primeFactors ∪ b.primeFactors, f p) * 1 :=
          mul_le_mul_of_nonneg_left hinter_le1 hunion_nn
      _ = ∏ p ∈ a.primeFactors ∪ b.primeFactors, f p := mul_one _
  have hab_nn : (0 : ℝ) ≤ (a : ℝ) * (b : ℝ) := by positivity
  calc (a : ℝ) * (∏ p ∈ a.primeFactors, f p) * ((b : ℝ) * ∏ p ∈ b.primeFactors, f p)
      = (a : ℝ) * (b : ℝ) * ((∏ p ∈ a.primeFactors, f p) * (∏ p ∈ b.primeFactors, f p)) := by ring
    _ ≤ (a : ℝ) * (b : ℝ) * ∏ p ∈ a.primeFactors ∪ b.primeFactors, f p :=
        mul_le_mul_of_nonneg_left hprod_le hab_nn

/-! ### 3. Harmonic sum, divisor moments, totient sums, and divisor rpow bound -/

theorem sum_inv_nat_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 1 k := by simp only [mem_Icc, not_and, not_le]; omega
    rw [hIcc, Finset.sum_insert hnot]
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog_step : (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by field_simp; ring
      linarith
    push_cast
    linarith

theorem sum_divisors_pow_div_le (j N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ j) / (n : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ (2 ^ j) := by
  induction j with
  | zero =>
    simpa using sum_inv_nat_le_one_add_log N hN
  | succ j ih =>
    let S := (Icc 1 N).product (Icc 1 N)
    let f : ℕ → ℝ := fun n => ((n.divisors.card : ℝ) ^ j) / (n : ℝ)
    have hstep : ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ (j + 1)) / (n : ℝ) ≤
        (∑ d ∈ Icc 1 N, f d) * (∑ m ∈ Icc 1 N, f m) := by
      have hrewrite : ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ (j + 1)) / (n : ℝ) =
          ∑ n ∈ Icc 1 N, ∑ _d ∈ n.divisors, f n := by
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [f, Finset.sum_const, nsmul_eq_mul, pow_succ']
        ring
      have hsig : (∑ n ∈ Icc 1 N, ∑ _d ∈ n.divisors, f n) =
          ∑ p ∈ (Icc 1 N).sigma Nat.divisors, f p.1 :=
        Finset.sum_sigma' (Icc 1 N) Nat.divisors (fun n _ => f n)
      rw [hrewrite, hsig]
      have hle_sigma :
          ∑ p ∈ (Icc 1 N).sigma Nat.divisors, f p.1 ≤
            ∑ p ∈ (Icc 1 N).sigma Nat.divisors, f p.2 * f (p.1 / p.2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rcases Finset.mem_sigma.mp hp with ⟨hn, hd⟩
        have hdm : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        have htau : (p.1.divisors.card : ℝ) ≤ (p.2.divisors.card : ℝ) * ((p.1 / p.2).divisors.card : ℝ) := by
          have := divisors_card_mul_le p.2 (p.1 / p.2)
          rw [hdm] at this
          exact_mod_cast this
        have hpow : (p.1.divisors.card : ℝ) ^ j ≤
            (p.2.divisors.card : ℝ) ^ j * ((p.1 / p.2).divisors.card : ℝ) ^ j := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) htau j
        have hden : (p.1 : ℝ) = (p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) := by exact_mod_cast hdm.symm
        dsimp [f]
        rw [hden, div_mul_div_comm]
        have hden_pos : 0 < (p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ) := by
          rw [← hden]
          have : 1 ≤ p.1 := (Finset.mem_Icc.mp hn).1
          positivity
        exact div_le_div_of_nonneg_right hpow hden_pos.le
      refine hle_sigma.trans ?_
      have hprod_eq : (∑ d ∈ Icc 1 N, f d) * (∑ m ∈ Icc 1 N, f m) =
          ∑ q ∈ S, f q.1 * f q.2 := by
        rw [Finset.sum_mul_sum]
        exact (Finset.sum_product' (Icc 1 N) (Icc 1 N) (fun d m => f d * f m)).symm
      rw [hprod_eq]
      refine sum_le_sum_of_maps_inj (fun p => (p.2, p.1 / p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hn, hd⟩
        have hn1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hn).1
        have hnN : p.1 ≤ N := (Finset.mem_Icc.mp hn).2
        have hdvd : p.2 ∣ p.1 := Nat.dvd_of_mem_divisors hd
        have hdpos : 0 < p.2 := Nat.pos_of_mem_divisors hd
        have hqpos : 0 < p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
        have hdle : p.2 ≤ N := le_trans (Nat.le_of_dvd (by omega) hdvd) hnN
        have hqle : p.1 / p.2 ≤ N := le_trans (Nat.div_le_self p.1 p.2) hnN
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, hdle⟩, Finset.mem_Icc.mpr ⟨hqpos, hqle⟩⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_sigma.mp hp₁ with ⟨_, hd₁⟩
        rcases Finset.mem_sigma.mp hp₂ with ⟨_, hd₂⟩
        have h2 : p₁.2 = p₂.2 := congrArg Prod.fst heq
        have hq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Prod.snd heq
        have h1 : p₁.1 = p₂.1 := by
          rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁),
              ← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂), hq, h2]
        cases p₁; cases p₂
        dsimp at h1 h2
        subst h1; subst h2; rfl
      · intro q _
        exact mul_nonneg (by dsimp [f]; positivity) (by dsimp [f]; positivity)
      · intro p _
        exact le_rfl
    have hnn : 0 ≤ ∑ n ∈ Icc 1 N, f n := Finset.sum_nonneg fun n _ => by dsimp [f]; positivity
    have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [Real.log_nonneg this]
    calc ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ (j + 1)) / (n : ℝ)
        ≤ (∑ d ∈ Icc 1 N, f d) * (∑ m ∈ Icc 1 N, f m) := hstep
      _ ≤ (1 + Real.log (N : ℝ)) ^ (2 ^ j) * (1 + Real.log (N : ℝ)) ^ (2 ^ j) :=
          mul_le_mul ih ih hnn (pow_nonneg hlog_nn _)
      _ = (1 + Real.log (N : ℝ)) ^ (2 ^ (j + 1)) := by
          rw [← pow_add, pow_succ, mul_two]

private lemma telescope_one_sub_inv_sq_em (M : ℕ) (hM : 1 ≤ M) :
    ∏ j ∈ Icc 2 M, (1 - 1 / (j : ℝ) ^ 2) = ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 2 k := by simp only [mem_Icc, not_and, not_le]; omega
    rw [hIcc, Finset.prod_insert hnot, ih]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma primeFactors_prod_eq_self {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hs_ne : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hs q hq).ne_zero
    rw [Finset.prod_insert hps, Nat.primeFactors_mul hp.ne_zero hs_ne,
      hp.primeFactors, ih hs, Finset.insert_eq]

private lemma prod_dvd_of_subset_primeFactors {q : ℕ} {S : Finset ℕ}
    (hS : S ⊆ q.primeFactors) : (∏ p ∈ S, p) ∣ q := by
  have h1 : (∏ p ∈ S, p) ∣ ∏ p ∈ q.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset S q.primeFactors id hS
  exact h1.trans (Nat.prod_primeFactors_dvd q)

theorem div_totient_le_two_mul_one_add_log (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) / (q.totient : ℝ) ≤ 2 * (1 + Real.log (q : ℝ)) := by
  have hq0 : q ≠ 0 := by omega
  have htot := totient_cast_eq_mul_prod_primeFactors hq0
  have hprod_pos : 0 < ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hlt : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hq_pos : (0 : ℝ) < q := by positivity
  have hratio : (q : ℝ) / (q.totient : ℝ) =
      (∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ))) *
      (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2))⁻¹ := by
    rw [htot, div_mul_eq_div_div, div_self hq_pos.ne', one_div, ← Finset.prod_inv_distrib,
      ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp1' : (p : ℝ) + 1 ≠ 0 := by linarith
    have hp2_ne : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [hp0, hp1, hp1', hp2_ne]
    ring
  rw [hratio]
  have hfirst : ∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ)) ≤ 1 + Real.log (q : ℝ) := by
    rw [Finset.prod_one_add]
    have hsum_le : ∑ S ∈ q.primeFactors.powerset, ∏ p ∈ S, (1 / (p : ℝ)) ≤
        ∑ n ∈ Icc 1 q, (1 : ℝ) / (n : ℝ) := by
      refine sum_le_sum_of_maps_inj (fun S => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
      · intro S hS
        have hsub : S ⊆ q.primeFactors := Finset.mem_powerset.mp hS
        have hdvd := prod_dvd_of_subset_primeFactors hsub
        have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp =>
          (Nat.prime_of_mem_primeFactors (hsub hp)).pos
        exact Finset.mem_Icc.mpr ⟨hpos, Nat.le_of_dvd (by omega) hdvd⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 : ∀ p ∈ S₁, p.Prime := fun p hp =>
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₁ hp)
        have h2 : ∀ p ∈ S₂, p.Prime := fun p hp =>
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₂ hp)
        dsimp only at heq
        rw [← primeFactors_prod_eq_self h1, ← primeFactors_prod_eq_self h2, heq]
      · intro n _; positivity
      · intro S _
        rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
    exact hsum_le.trans (sum_inv_nat_le_one_add_log q hq)
  have hsecond : (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2))⁻¹ ≤ 2 := by
    let M := max 2 q
    have hsub : q.primeFactors ⊆ Icc 2 M := by
      intro p hp
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hple : p ≤ q := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      exact Finset.mem_Icc.mpr ⟨hpP.two_le, le_trans hple (le_max_right 2 q)⟩
    have hprod_ge : (1 / 2 : ℝ) ≤ ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
      have hle_p : ∏ j ∈ Icc 2 M, (1 - 1 / (j : ℝ) ^ 2) ≤
          ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
        rw [← Finset.prod_sdiff hsub]
        have hle1 : ∏ j ∈ Icc 2 M \ q.primeFactors, (1 - 1 / (j : ℝ) ^ 2) ≤ 1 := by
          calc ∏ j ∈ Icc 2 M \ q.primeFactors, (1 - 1 / (j : ℝ) ^ 2)
              ≤ ∏ _j ∈ Icc 2 M \ q.primeFactors, (1 : ℝ) := by
                refine Finset.prod_le_prod₀ (fun j hj => ?_) (fun j _ => ?_)
                · have hj2 : (2 : ℝ) ≤ j := by
                    exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1).1
                  have hdiv : 1 / (j : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
                  linarith
                · have : (0 : ℝ) ≤ 1 / (j : ℝ) ^ 2 := by positivity
                  linarith
            _ = 1 := Finset.prod_const_one
        have hnn : 0 ≤ ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
          refine Finset.prod_nonneg fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have hdiv : 1 / (p : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
          linarith
        calc (∏ j ∈ Icc 2 M \ q.primeFactors, (1 - 1 / (j : ℝ) ^ 2)) *
              ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2)
            ≤ 1 * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hle1 hnn
          _ = ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := one_mul _
      have hM1 : 1 ≤ M := le_trans (by decide : 1 ≤ 2) (le_max_left 2 q)
      rw [telescope_one_sub_inv_sq_em M hM1] at hle_p
      have hhalf : (1 / 2 : ℝ) ≤ ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
        have hMpos : (0 : ℝ) < M := by positivity
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      exact hhalf.trans hle_p
    have hpos2 : 0 < ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := lt_of_lt_of_le (by norm_num) hprod_ge
    rw [inv_le_comm₀ hpos2 (by norm_num)]
    linarith
  have h1nn : 0 ≤ ∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have h2nn : 0 ≤ (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2))⁻¹ := by
    refine inv_nonneg.mpr (Finset.prod_nonneg fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hdiv : 1 / (p : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    linarith
  calc (∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ))) * (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ) ^ 2))⁻¹
      ≤ (1 + Real.log (q : ℝ)) * 2 := mul_le_mul hfirst hsecond h2nn (by linarith [hfirst, h1nn])
    _ = 2 * (1 + Real.log (q : ℝ)) := mul_comm _ _

theorem sum_divisors_pow_div_totient_le (j N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ j) / (n.totient : ℝ) ≤
      2 * (1 + Real.log (N : ℝ)) ^ (2 ^ j + 1) := by
  have hterm : ∀ n ∈ Icc 1 N,
      ((n.divisors.card : ℝ) ^ j) / (n.totient : ℝ) ≤
        2 * (1 + Real.log (N : ℝ)) * (((n.divisors.card : ℝ) ^ j) / (n : ℝ)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have htot := div_totient_le_two_mul_one_add_log n hn1
    have hlog : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hnN)
    have hle : (n : ℝ) / (n.totient : ℝ) ≤ 2 * (1 + Real.log (N : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hle (show 0 ≤ ((n.divisors.card : ℝ) ^ j) / (n : ℝ) by positivity)
    have hsimp : ((n : ℝ) / (n.totient : ℝ)) * (((n.divisors.card : ℝ) ^ j) / (n : ℝ)) =
        ((n.divisors.card : ℝ) ^ j) / (n.totient : ℝ) := by
      field_simp
    rwa [hsimp] at hmul
  calc ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ j) / (n.totient : ℝ)
      ≤ ∑ n ∈ Icc 1 N, 2 * (1 + Real.log (N : ℝ)) * (((n.divisors.card : ℝ) ^ j) / (n : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 2 * (1 + Real.log (N : ℝ)) * ∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ j) / (n : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (1 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ (2 ^ j) := by
        have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith [Real.log_nonneg this]
        exact mul_le_mul_of_nonneg_left (sum_divisors_pow_div_le j N hN) (by positivity)
    _ = 2 * (1 + Real.log (N : ℝ)) ^ (2 ^ j + 1) := by
        rw [pow_succ']
        ring

private lemma telescope_inv_mul_pred (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Icc 2 M, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 2 k := by simp only [mem_Icc, not_and, not_le]; omega
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring]
    field_simp
    ring

private lemma prod_totient_of_prime_finset {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : q.Prime := hs q hq
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact (Nat.coprime_primes hp hqp).mpr hne
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
      Nat.totient_prime hp, ih hs]

/-- Sharp `O(1 + log Y)` bound for `∑_{q ≤ Y} 1 / φ(q)`. -/
theorem sum_inv_totient_le (Y : ℕ) (hY : 1 ≤ Y) :
    ∑ q ∈ Icc 1 Y, (1 : ℝ) / (q.totient : ℝ) ≤ Real.exp 1 * (1 + Real.log (Y : ℝ)) := by
  let P : Finset ℕ := (Icc 2 Y).filter Nat.Prime
  have hterm : ∀ q ∈ Icc 1 Y,
      (1 : ℝ) / (q.totient : ℝ) =
        ∑ S ∈ q.primeFactors.powerset,
          (1 : ℝ) / ((q : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ)) := by
    intro q hq
    have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
    have hq_pos : (0 : ℝ) < q := by positivity
    have htot := totient_cast_eq_mul_prod_primeFactors hq0
    have hratio : (q : ℝ) / (q.totient : ℝ) =
        ∏ p ∈ q.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
      rw [htot, div_mul_eq_div_div, div_self hq_pos.ne', one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hdiv : (1 : ℝ) / (q.totient : ℝ) =
        (1 / (q : ℝ)) * ∑ S ∈ q.primeFactors.powerset, ∏ p ∈ S, (1 / ((p : ℝ) - 1)) := by
      rw [← Finset.prod_one_add, ← hratio]
      field_simp
    rw [hdiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSp : ∀ p ∈ S, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
    have hpt : (((∏ p ∈ S, p).totient : ℕ) : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
      rw [prod_totient_of_prime_finset hSp, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (hSp p hp).one_le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [hpt, Finset.prod_div_distrib, Finset.prod_const_one]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hsig :
      (∑ q ∈ Icc 1 Y, ∑ S ∈ q.primeFactors.powerset,
          (1 : ℝ) / ((q : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ))) =
      ∑ x ∈ (Icc 1 Y).sigma (fun q => q.primeFactors.powerset),
          (1 : ℝ) / ((x.1 : ℝ) * (((∏ p ∈ x.2, p).totient : ℕ) : ℝ)) :=
    Finset.sum_sigma' (Icc 1 Y) (fun q => q.primeFactors.powerset)
      (fun q S => (1 : ℝ) / ((q : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ)))
  rw [hsig]
  let T := P.powerset.product (Icc 1 Y)
  have hle_prod :
      ∑ x ∈ (Icc 1 Y).sigma (fun q => q.primeFactors.powerset),
          (1 : ℝ) / ((x.1 : ℝ) * (((∏ p ∈ x.2, p).totient : ℕ) : ℝ)) ≤
        ∑ y ∈ T, (1 : ℝ) / ((((∏ p ∈ y.1, p : ℕ) : ℝ) * (((∏ p ∈ y.1, p).totient : ℕ) : ℝ)) * (y.2 : ℝ)) := by
    refine sum_le_sum_of_maps_inj (fun x => (x.2, x.1 / ∏ p ∈ x.2, p)) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hq, hS⟩
      have hq1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hq).1
      have hqY : x.1 ≤ Y := (Finset.mem_Icc.mp hq).2
      have hsub : x.2 ⊆ x.1.primeFactors := Finset.mem_powerset.mp hS
      have hSP : x.2 ⊆ P := by
        intro p hp
        have hpP := Nat.prime_of_mem_primeFactors (hsub hp)
        have hple : p ≤ Y := le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors (hsub hp))) hqY
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.two_le, hple⟩, hpP⟩
      have hdvd := prod_dvd_of_subset_primeFactors hsub
      have hdpos : 0 < ∏ p ∈ x.2, p := Finset.prod_pos fun p hp =>
        (Nat.prime_of_mem_primeFactors (hsub hp)).pos
      have hmpos : 0 < x.1 / ∏ p ∈ x.2, p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
      have hmY : x.1 / ∏ p ∈ x.2, p ≤ Y := le_trans (Nat.div_le_self _ _) hqY
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hSP, Finset.mem_Icc.mpr ⟨hmpos, hmY⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases Finset.mem_sigma.mp hx₁ with ⟨_, hS₁⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨_, hS₂⟩
      have h2 : x₁.2 = x₂.2 := congrArg Prod.fst heq
      have hm : x₁.1 / ∏ p ∈ x₁.2, p = x₂.1 / ∏ p ∈ x₂.2, p := congrArg Prod.snd heq
      have hd₁ := prod_dvd_of_subset_primeFactors (Finset.mem_powerset.mp hS₁)
      have hd₂ := prod_dvd_of_subset_primeFactors (Finset.mem_powerset.mp hS₂)
      have h1 : x₁.1 = x₂.1 := by
        rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, hm, h2]
      cases x₁; cases x₂
      dsimp at h1 h2
      subst h1; subst h2; rfl
    · intro y _; positivity
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨_, hS⟩
      have hdvd := prod_dvd_of_subset_primeFactors (Finset.mem_powerset.mp hS)
      have hmul : ((∏ p ∈ x.2, p : ℕ) : ℝ) * ((x.1 / ∏ p ∈ x.2, p : ℕ) : ℝ) = (x.1 : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      apply le_of_eq
      rw [← hmul]
      ring
  refine hle_prod.trans ?_
  have hfactor :
      ∑ y ∈ T, (1 : ℝ) / ((((∏ p ∈ y.1, p : ℕ) : ℝ) * (((∏ p ∈ y.1, p).totient : ℕ) : ℝ)) * (y.2 : ℝ)) =
      (∑ S ∈ P.powerset, (1 : ℝ) / (((∏ p ∈ S, p : ℕ) : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ))) *
      (∑ m ∈ Icc 1 Y, (1 : ℝ) / (m : ℝ)) := by
    dsimp only [T]
    have hsp := Finset.sum_product' P.powerset (Icc 1 Y)
      (fun S m => (1 : ℝ) / ((((∏ p ∈ S, p : ℕ) : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ)) * (m : ℝ)))
    rw [show P.powerset.product (Icc 1 Y) = P.powerset ×ˢ Icc 1 Y from rfl, hsp]
    calc ∑ S ∈ P.powerset, ∑ m ∈ Icc 1 Y,
            (1 : ℝ) / ((((∏ p ∈ S, p : ℕ) : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ)) * (m : ℝ))
        = ∑ S ∈ P.powerset,
            ((1 : ℝ) / (((∏ p ∈ S, p : ℕ) : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ))) *
              ∑ m ∈ Icc 1 Y, (1 : ℝ) / (m : ℝ) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ = _ := (Finset.sum_mul _ _ _).symm
  rw [hfactor]
  have hP_sum : ∑ S ∈ P.powerset,
      (1 : ℝ) / (((∏ p ∈ S, p : ℕ) : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ)) ≤ Real.exp 1 := by
    have hprod_eq : ∑ S ∈ P.powerset,
        (1 : ℝ) / (((∏ p ∈ S, p : ℕ) : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ)) =
        ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSp : ∀ p ∈ S, p.Prime := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).2
      rw [prod_totient_of_prime_finset hSp, Nat.cast_prod, Nat.cast_prod,
        ← Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const_one]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (hSp p hp).one_le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [hprod_eq]
    have hle_exp : ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
        ∏ p ∈ P, Real.exp ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        have : (0 : ℝ) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
          positivity
        linarith
      · linarith [Real.add_one_le_exp ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))]
    refine hle_exp.trans ?_
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsub : P ⊆ Icc 2 (max 2 Y) := by
      intro p hp
      have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨hIcc.1, le_trans hIcc.2 (le_max_right 2 Y)⟩
    have hsum_sub : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ∑ n ∈ Icc 2 (max 2 Y), (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => ?_
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      positivity
    refine hsum_sub.trans ?_
    rw [telescope_inv_mul_pred (max 2 Y) (le_trans (by decide : 1 ≤ 2) (le_max_left 2 Y))]
    have : (0 : ℝ) ≤ 1 / ((max 2 Y : ℕ) : ℝ) := by positivity
    linarith
  have hm_nn : 0 ≤ ∑ m ∈ Icc 1 Y, (1 : ℝ) / (m : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  exact mul_le_mul hP_sum (sum_inv_nat_le_one_add_log Y hY) hm_nn (Real.exp_pos 1).le

/-- Convenient `∑_{k ≤ D} 1 / φ(d * k) ≤ exp 1 * (1 + log D) / φ(d)` bound. -/
theorem sum_inv_totient_mul_le (d D : ℕ) (hd : 1 ≤ d) (hD : 1 ≤ D) :
    ∑ k ∈ Icc 1 D, (1 : ℝ) / ((d * k).totient : ℝ) ≤
      Real.exp 1 * (1 + Real.log (D : ℝ)) / (d.totient : ℝ) := by
  have hd_pos : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hterm : ∀ k ∈ Icc 1 D,
      (1 : ℝ) / ((d * k).totient : ℝ) ≤ (1 / (d.totient : ℝ)) * (1 / (k.totient : ℝ)) := by
    intro k hk
    have hk_pos : 0 < (k.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    have hge : (d.totient : ℝ) * (k.totient : ℝ) ≤ ((d * k).totient : ℝ) := by
      exact_mod_cast totient_mul_ge d k
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (mul_pos hd_pos hk_pos) hge
  calc ∑ k ∈ Icc 1 D, (1 : ℝ) / ((d * k).totient : ℝ)
      ≤ ∑ k ∈ Icc 1 D, (1 / (d.totient : ℝ)) * (1 / (k.totient : ℝ)) := Finset.sum_le_sum hterm
    _ = (1 / (d.totient : ℝ)) * ∑ k ∈ Icc 1 D, (1 : ℝ) / (k.totient : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (d.totient : ℝ)) * (Real.exp 1 * (1 + Real.log (D : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_inv_totient_le D hD) (by positivity)
    _ = Real.exp 1 * (1 + Real.log (D : ℝ)) / (d.totient : ℝ) := by ring

private lemma finset_prod_rpow_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) (δ : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ δ = ∏ i ∈ s, (f i) ^ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma divisors_card_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  let r : ℝ := (2 : ℝ) ^ δ
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) hδ
  have hr_sub : 0 < r - 1 := by linarith
  let M : ℝ := 1 + 1 / (r - 1)
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 1 / (r - 1) := by positivity
    dsimp [M]
    linarith
  have hM_bound : ∀ e : ℕ, (e : ℝ) + 1 ≤ M * r ^ e := by
    intro e
    have hbern : 1 + (e : ℝ) * (r - 1) ≤ r ^ e := by
      have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r - 1) e
      simpa [add_sub_cancel] using h
    have hmul : (e : ℝ) + 1 ≤ M * (1 + (e : ℝ) * (r - 1)) := by
      have h1 : M * (1 + (e : ℝ) * (r - 1)) = 1 + 1 / (r - 1) + (e : ℝ) * (r - 1) + (e : ℝ) := by
        dsimp [M]
        field_simp
        ring
      have h2 : 0 ≤ 1 / (r - 1) + (e : ℝ) * (r - 1) := by positivity
      linarith
    exact hmul.trans (mul_le_mul_of_nonneg_left hbern (by linarith))
  let P : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / δ))
  refine ⟨M ^ P, by positivity, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn0, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => by push_cast; rfl
  have hself : (n : ℝ) ^ δ = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ δ := by
    have h1 := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at h1
    have hcast : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      conv_lhs => rw [← h1]
      rw [Nat.cast_prod]
      exact Finset.prod_congr rfl fun p _ => by rw [Nat.cast_pow]
    rw [hcast, finset_prod_rpow_aux _ _ _ (fun p _ => by positivity)]
  rw [hcard, hself]
  let S_small := n.primeFactors.filter (fun p => p < P)
  let S_big := n.primeFactors.filter (fun p => ¬ p < P)
  have hsplit_lhs : ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) =
      (∏ p ∈ S_small, ((n.factorization p : ℝ) + 1)) *
      (∏ p ∈ S_big, ((n.factorization p : ℝ) + 1)) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hsplit_rhs : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ δ =
      (∏ p ∈ S_small, ((p : ℝ) ^ (n.factorization p)) ^ δ) *
      (∏ p ∈ S_big, ((p : ℝ) ^ (n.factorization p)) ^ δ) :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [hsplit_lhs, hsplit_rhs]
  have hsmall_le : ∏ p ∈ S_small, ((n.factorization p : ℝ) + 1) ≤
      M ^ P * ∏ p ∈ S_small, ((p : ℝ) ^ (n.factorization p)) ^ δ := by
    have h1 : ∏ p ∈ S_small, ((n.factorization p : ℝ) + 1) ≤
        ∏ p ∈ S_small, (M * ((p : ℝ) ^ (n.factorization p)) ^ δ) := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
      have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
      have hrp : r ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by norm_num) hp2 hδ.le
      have hrpe : r ^ (n.factorization p) ≤ ((p : ℝ) ^ (n.factorization p)) ^ δ := by
        calc r ^ (n.factorization p)
            ≤ ((p : ℝ) ^ δ) ^ (n.factorization p) := pow_le_pow_left₀ (by positivity) hrp _
          _ = ((p : ℝ) ^ (n.factorization p)) ^ δ := by
              rw [← Real.rpow_natCast ((p : ℝ) ^ δ), ← Real.rpow_mul (by linarith), mul_comm,
                Real.rpow_mul (by linarith), Real.rpow_natCast]
      exact (hM_bound (n.factorization p)).trans (mul_le_mul_of_nonneg_left hrpe (by linarith))
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
    have hcard_le : S_small.card ≤ P := by
      have hsub : S_small ⊆ Finset.range P := fun p hp =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      exact (Finset.card_le_card hsub).trans (by simp)
    have hMpow : M ^ S_small.card ≤ M ^ P := pow_le_pow_right₀ hM1 hcard_le
    exact h1.trans (mul_le_mul_of_nonneg_right hMpow (Finset.prod_nonneg fun _ _ => by positivity))
  have hbig_le : ∏ p ∈ S_big, ((n.factorization p : ℝ) + 1) ≤
      ∏ p ∈ S_big, ((p : ℝ) ^ (n.factorization p)) ^ δ := by
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
    have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp_ge : P ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
    have h2le : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
      have hceil : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hp_ge)
      have h := Real.rpow_le_rpow (by positivity) hceil hδ.le
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one] at h
      exact h
    have he2 : (n.factorization p : ℝ) + 1 ≤ (2 : ℝ) ^ (n.factorization p) := by
      have hnat : n.factorization p + 1 ≤ 2 ^ (n.factorization p) := by
        induction (n.factorization p) with
        | zero => simp
        | succ k ih =>
          rw [pow_succ]
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          omega
      exact_mod_cast hnat
    have h2p : (2 : ℝ) ^ (n.factorization p) ≤ ((p : ℝ) ^ (n.factorization p)) ^ δ := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
      calc (2 : ℝ) ^ (n.factorization p)
          ≤ ((p : ℝ) ^ δ) ^ (n.factorization p) := pow_le_pow_left₀ (by norm_num) h2le _
        _ = ((p : ℝ) ^ (n.factorization p)) ^ δ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp0, mul_comm,
              Real.rpow_mul hp0, Real.rpow_natCast]
    exact he2.trans h2p
  have hnn1 : 0 ≤ ∏ p ∈ S_big, ((n.factorization p : ℝ) + 1) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hnn2 : 0 ≤ M ^ P * ∏ p ∈ S_small, ((p : ℝ) ^ (n.factorization p)) ^ δ :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  calc (∏ p ∈ S_small, ((n.factorization p : ℝ) + 1)) * (∏ p ∈ S_big, ((n.factorization p : ℝ) + 1))
      ≤ (M ^ P * ∏ p ∈ S_small, ((p : ℝ) ^ (n.factorization p)) ^ δ) *
          (∏ p ∈ S_big, ((p : ℝ) ^ (n.factorization p)) ^ δ) :=
        mul_le_mul hsmall_le hbig_le hnn1 hnn2
    _ = M ^ P * ((∏ p ∈ S_small, ((p : ℝ) ^ (n.factorization p)) ^ δ) *
          (∏ p ∈ S_big, ((p : ℝ) ^ (n.factorization p)) ^ δ)) := by ring

/-- Divisor power bound `τ(n)^j ≪_{j, ε} n^ε` for all `j : ℕ` and `ε > 0`. -/
theorem divisors_card_pow_le_rpow (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℝ) ^ j) ≤ C * (n : ℝ) ^ ε := by
  rcases eq_or_ne j 0 with rfl | hj
  · refine ⟨1, zero_lt_one, fun n hn => ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.one_le_rpow (by exact_mod_cast hn) hε.le
  · have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    obtain ⟨C₁, hC₁, hbd⟩ := divisors_card_le_rpow (div_pos hε hj_pos)
    refine ⟨C₁ ^ j, pow_pos hC₁ j, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < n := by positivity
    calc ((n.divisors.card : ℝ) ^ j)
        ≤ (C₁ * (n : ℝ) ^ (ε / (j : ℝ))) ^ j := pow_le_pow_left₀ (by positivity) (hbd n hn) j
      _ = C₁ ^ j * ((n : ℝ) ^ (ε / (j : ℝ))) ^ j := mul_pow _ _ _
      _ = C₁ ^ j * (n : ℝ) ^ ε := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (ε / (j : ℝ))) j, ← Real.rpow_mul hn_pos.le,
            div_mul_cancel₀ _ hj_pos.ne']

end ExceptionalModuli
end SphMS
