import Conjectures.Erdos.EpsMrtL2ShortVariance.SpectralWindow
import Conjectures.Erdos.EpsMrtL2ShortVariance.Windows

namespace MrtShortVariance

open Finset MeasureTheory OAI.JointDickman OAI.JointDickman.PublishedInputs
open OAI.TwoPointCorrelations
open scoped Classical

noncomputable section

theorem shortMean_of_affine_energy (f : ℕ → ℂ) (hf : OneBounded f) {X H A B : ℝ}
    (hX : 0 < X) (hH : 0 < H) (hHX : H ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : ∀ T : ℝ, 1 ≤ T →
      (∫ t in -T..T, ‖angularMellinPolynomial (Ioc ⌊X⌋₊ ⌊4 * X⌋₊) f t‖ ^ 2) ≤ A + B * T) :
    (∫ x in X..3 * X, ‖shortMean f x H‖ ^ 2) ≤
      5832 * X * (A + B * X / H) + 4 * X * ((H + 1) / X) ^ 2 := by
  let δ := H / X
  let S := Ioc ⌊X⌋₊ ⌊4 * X⌋₊
  let a := fun n : ℕ => f n / (n : ℂ)
  let r := fun n : ℕ => Real.log (n : ℝ)
  let R := fun x : ℝ => ∑ n ∈ S.filter
    (fun n => r n ∈ Set.Ioc (Real.log x) (Real.log (x + H))), a n
  have hδ : 0 < δ := div_pos hH hX
  have hδ₁ : δ ≤ 1 := (div_le_one hX).mpr hHX
  have he : mrtExponentialPolynomial S a (fun n => -r n) = angularMellinPolynomial S f := rfl
  have hcont := (angularMellinPolynomial_continuous S f).norm.pow 2
  have hspecInt : Integrable (fun t => cauchyWeight δ t * ‖angularMellinPolynomial S f t‖ ^ 2) := by
    let K := ∑ n ∈ S, ‖a n‖
    have hK : ∀ t, ‖angularMellinPolynomial S f t‖ ≤ K := by
      rw [← he]
      exact halasz_polynomial_norm_le S a _
    apply ((cauchyWeight_integrable hδ).const_mul (K ^ 2)).mono'
    · have hw : Measurable (cauchyWeight δ) :=
        (cauchyWeight_continuous δ).measurable
      exact (hw.mul hcont.measurable).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun t => by
        have hn : 0 ≤ cauchyWeight δ t := by unfold cauchyWeight; positivity
        rw [Real.norm_of_nonneg (mul_nonneg hn (sq_nonneg _)), mul_comm (K ^ 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hK t) 2) hn
  have hweighted := cauchyWeight_affine_bound (fun t => ‖angularMellinPolynomial S f t‖ ^ 2)
    hcont (fun _ => sq_nonneg _) hδ hδ₁ hA hB hspecInt hs
  have henergy := spectralWindow_bound S a r hX hH hHX
  change (∫ x in X..3 * X, ‖R x‖ ^ 2) ≤ _ at henergy
  rw [show (∫ v : ℝ, ‖exponentialSum S a r δ v‖ ^ 2) =
    ∫ t : ℝ, cauchyWeight δ t * ‖angularMellinPolynomial S f t‖ ^ 2 by
    unfold exponentialSum
    rw [exponentialTail_energy S a r hδ, he]] at henergy
  have hmass : (∫ x in X..3 * X, ‖R x‖ ^ 2) ≤ 324 * X * δ ^ 2 * (A + B / δ) := by
    apply henergy.trans ((mul_le_mul_of_nonneg_left hweighted (by positivity : 0 ≤ 36 * X)).trans ?_)
    have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hcost := div_le_self (sq_nonneg δ) hpi
    calc
      _ ≤ 36 * X * (9 * δ ^ 2 * (A + B / δ)) := by gcongr
      _ = _ := by ring
  let g := mrtArithmetic f
  have hg (n : ℕ) : ‖g n‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [g]
    · rw [mrtArithmetic_apply_pos f hn]
      exact hf n hn
  have hfilter (x : ℝ) (hx : x ∈ Set.Icc X (3 * X)) :
      S.filter (fun n => r n ∈ Set.Ioc (Real.log x) (Real.log (x + H))) =
        Ioc ⌊x⌋₊ ⌊x + H⌋₊ := by
    ext n
    have hx0 := hX.trans_le hx.1
    by_cases hn : n = 0
    · subst n
      simp [S]
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hxp : 0 < x + H := by positivity
    have hlog : r n ∈ Set.Ioc (Real.log x) (Real.log (x + H)) ↔ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊ := by
      unfold r
      rw [← Nat.cast_mem_Ioc_iff hx0.le]
      simp only [Set.mem_Ioc, Real.log_lt_log_iff hx0 hn0, Real.log_le_log_iff hn0 hxp]
    simp only [mem_filter, hlog]
    exact ⟨And.right, fun hn => ⟨Ioc_subset_Ioc
      (Nat.floor_mono hx.1) (Nat.floor_mono (by linarith [hx.2])) hn, hn⟩⟩
  have hR (x : ℝ) (hx : x ∈ Set.Icc X (3 * X)) :
      R x = ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, g n / (n : ℂ) := by
    unfold R
    rw [hfilter x hx]
    exact sum_congr rfl (fun n hn => by
      simp only [a, g, mrtArithmetic_apply_pos f ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1)])
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc X (3 * X)) :
      ‖shortMean f x H‖ ^ 2 ≤ 2 * (3 * X / H) ^ 2 * ‖R x‖ ^ 2 +
        2 * ((H + 1) / X) ^ 2 := by
    have hshort : shortMean f x H = complexShortAverage g H x := by
      have heq : (∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, g n) = ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n :=
        sum_congr rfl (fun n hn => mrtArithmetic_apply_pos f
          ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1))
      rw [shortMean, complexShortAverage, heq, Complex.ofReal_div, Complex.ofReal_one]
      ring
    have hR' : reciprocalShortAverage g H x = ((x / H : ℝ) : ℂ) * R x := by
      rw [reciprocalShortAverage, hR x hx, Complex.ofReal_div]
      ring
    have hx0 := hX.trans_le hx.1
    have herr := short_average_reciprocal_error g hg hx0 hH
    rw [← hshort, hR'] at herr
    have hn := (norm_sub_le_norm_sub_add_norm_sub
      (shortMean f x H) (((x / H : ℝ) : ℂ) * R x) 0)
    simp only [sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hx0.le hH.le)]
      at hn
    have hcoeff : (x / H) * ‖R x‖ ≤ (3 * X / H) * ‖R x‖ := by gcongr; exact hx.2
    have htail := div_le_div_of_nonneg_left (show 0 ≤ H + 1 by positivity) hX hx.1
    have hbound := hn.trans (add_le_add (herr.trans htail) hcoeff)
    have hh := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    nlinarith only [hh, sq_nonneg ((H + 1) / X - (3 * X / H) * ‖R x‖)]
  have hRi : IntervalIntegrable (fun x => ‖R x‖ ^ 2) volume X (3 * X) :=
    spectralWindow_intervalIntegrable S a r (show X ≤ 3 * X by linarith) H
  have hi := complexShortAverage_sq_integrable g hg hH X (3 * X)
  have hii : IntervalIntegrable (fun x => ‖shortMean f x H‖ ^ 2) volume X (3 * X) := by
    apply hi.congr
    intro x hx
    have heq : (∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, g n) = ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n :=
      sum_congr rfl (fun n hn => mrtArithmetic_apply_pos f ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1))
    change ‖complexShortAverage g H x‖ ^ 2 = ‖shortMean f x H‖ ^ 2
    rw [shortMean, complexShortAverage, heq, Complex.ofReal_div, Complex.ofReal_one]
    congr 2
    ring
  calc
    _ ≤ ∫ x in X..3 * X, 2 * (3 * X / H) ^ 2 * ‖R x‖ ^ 2 + 2 * ((H + 1) / X) ^ 2 :=
      intervalIntegral.integral_mono_on (by linarith) hii
        ((hRi.const_mul _).add intervalIntegrable_const) hpoint
    _ = 2 * (3 * X / H) ^ 2 * (∫ x in X..3 * X, ‖R x‖ ^ 2) +
        4 * X * ((H + 1) / X) ^ 2 := by
      rw [intervalIntegral.integral_add (hRi.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    _ ≤ 2 * (3 * X / H) ^ 2 * (324 * X * δ ^ 2 * (A + B / δ)) +
        4 * X * ((H + 1) / X) ^ 2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hmass (by positivity)) le_rfl
    _ = _ := by dsimp only [δ]; field_simp; ring

end

end MrtShortVariance
