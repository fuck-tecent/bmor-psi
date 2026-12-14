import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomCrossRam
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomUnclip
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomBump

/-!
Removing the displacement in the second Fricke test

For each nonzero modulus the displacement is at most 64/(|c| C)
on the test support. The constant term 8/M must be taken out before
using absolute values, so the sum over the first test is still complete.
The two errors then have a common majorant in terms of gcds.
-/

noncomputable section
open MeasureTheory Finset ComplexConjugate
namespace Dwork.Tau.Mean.Geom
namespace CrossRam

private def cost (s : Finset ℤ) (b : ℤ → ℂ) (c : ℤ) : ℝ :=
  ∑ n ∈ s, ‖b n‖ * (c.natAbs.gcd n.natAbs : ℝ)

private theorem cost_nonneg (s : Finset ℤ) (b : ℤ → ℂ) (c : ℤ) :
    0 ≤ cost s b c := sum_nonneg (fun _ _ => by positivity)

private theorem cost_ge {c : ℤ} (hc : c ≠ 0) (s : Finset ℤ) (b : ℤ → ℂ) :
    (∑ n ∈ s, ‖b n‖) ≤ cost s b c := by
  refine sum_le_sum fun n _ => le_mul_of_one_le_right (norm_nonneg _) ?_
  exact_mod_cast Nat.gcd_pos_of_pos_left n.natAbs (Int.natAbs_pos.mpr hc)

private theorem bump_shift {C M : ℝ} (hM : 32 ≤ M) (hMC : M ≤ C)
    {c : ℤ} (hc : c ≠ 0) (d : ℕ) {u u' : ℝ}
    (h₀ : 1 / 8 ≤ u) (h₁ : u ≤ 8) (h₂ : 1 / 8 ≤ u') :
    ‖fc M (crossY C c d u u') - fc M ((d : ℝ) / c)‖ ≤ 64 / |(c : ℝ)| := by
  have hp : 0 < C := by linarith
  have hu : 0 < u := by linarith
  have hu' : 0 < u' := by linarith
  have hc' : 0 < |(c : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hc)
  rw [fc, fc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine (f_lipschitz (by linarith : 16 ≤ M) _ _).trans ?_
  rw [crossY, sub_right_comm, sub_self, zero_sub, abs_neg, abs_div, abs_mul, abs_mul,
    abs_of_pos hu, abs_of_pos hu', abs_of_pos hp]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hMC hu.le]

private theorem test_diff {r : ℕ} {C M : ℝ} (hM : 32 ≤ M) (hMC : M ≤ C)
    {c : ℤ} (hc : c ≠ 0) (hr : r.Coprime c.natAbs)
    (s : Finset ℤ) (b : ℤ → ℂ) {u u' : ℝ}
    (h₀ : 1 / 8 ≤ u) (h₁ : u ≤ 8) (h₂ : 1 / 8 ≤ u') :
    ‖∑ d ∈ units c.natAbs, trig s b (crossX r C c d u u') *
      conj (fc M (crossY C c d u u') - (g M ((d : ℝ) / c) : ℂ))‖ ≤
      65 * cost s b c := by
  have hp : 0 < M := by linarith
  have hc' : 0 < |(c : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hc)
  have hk := cost_nonneg s b c
  let A (d : ℕ) := trig s b (crossX r C c d u u')
  let δ (d : ℕ) := conj (fc M (crossY C c d u u') - fc M ((d : ℝ) / c))
  have hδ : ‖∑ d ∈ units c.natAbs, A d * δ d‖ ≤ 64 * cost s b c := by
    have hcard : ((units c.natAbs).card : ℝ) ≤ |(c : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast (card_filter_le _ _).trans_eq (card_range c.natAbs)
    calc
      _ ≤ ∑ d ∈ units c.natAbs, ‖A d * δ d‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ units c.natAbs, cost s b c * (64 / |(c : ℝ)|) := by
        refine sum_le_sum fun d _ => ?_
        rw [norm_mul]
        exact mul_le_mul ((trig_bound s b _).trans (cost_ge hc s b)) (by
          dsimp only [δ]
          rw [RCLike.norm_conj]
          exact bump_shift hM hMC hc d h₀ h₁ h₂) (norm_nonneg _) hk
      _ ≤ |(c : ℝ)| * (cost s b c * (64 / |(c : ℝ)|)) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by field_simp
  have he (d : ℕ) : conj (fc M (crossY C c d u u') - (g M ((d : ℝ) / c) : ℂ)) =
      δ d - ((8 / M : ℝ) : ℂ) := by
    dsimp only [δ, g, fc]
    rw [Complex.ofReal_add, ← sub_sub, map_sub, Complex.conj_ofReal]
  simp_rw [he, mul_sub]
  rw [sum_sub_distrib, ← sum_mul]
  refine (norm_sub_le _ _).trans ?_
  have hav : ‖(∑ d ∈ units c.natAbs, A d) * ((8 / M : ℝ) : ℂ)‖ ≤ cost s b c := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((div_le_iff₀ hp).mpr (by linarith))).trans
      (trig_sum hc hr s b C u u')
  exact (add_le_add hδ hav).trans_eq (by ring)

private def region : Set ((ℝ × ℝ) × ℝ) :=
  (Set.Icc (1 / 8 : ℝ) 8 ×ˢ Set.Icc (1 / 8 : ℝ) 8) ×ˢ Set.Icc (-1000 : ℝ) 1000

private def frame (v : ℝ) (t : (ℝ × ℝ) × ℝ) : ℂ :=
  β₀ (t.1.1, t.2) * conj (β₀ (t.1.2, t.2 - v / (t.1.1 * t.1.2)))

private theorem frame_support {v : ℝ} {t : (ℝ × ℝ) × ℝ} (h : frame v t ≠ 0) : t ∈ region := by
  have h1 := β₀_good.support (t.1.1,t.2) (left_ne_zero_of_mul h)
  have h2 := β₀_good.support (t.1.2,t.2-v/(t.1.1*t.1.2)) (fun he => h (by
    unfold frame
    rw [he, map_zero, mul_zero]))
  exact ⟨⟨⟨h1.1, h1.2.1⟩, h2.1, h2.2.1⟩, abs_le.mp h1.2.2⟩

private theorem frame_bound (v : ℝ) (t : (ℝ × ℝ) × ℝ) : ‖frame v t‖ ≤ 1 := by
  rw [frame, norm_mul, RCLike.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (β₀_good.bound _)).trans (β₀_good.bound _)

private theorem mixed_diff {r : ℕ} {C M : ℝ} (hM : 32 ≤ M) (hMC : M ≤ C)
    {c : ℤ} (hc : c ≠ 0) (hr : r.Coprime c.natAbs) (s : Finset ℤ) (b : ℤ → ℂ) :
    ‖∑ d ∈ units c.natAbs,
      (mixed β₀ β₀ (trig s b) (fc M) (c/C) (crossX r C c d) (crossY C c d) -
       mixed β₀ β₀ (trig s b) (fun _ => (g M ((d : ℝ) / c) : ℂ))
         (c/C) (crossX r C c d) (crossY C c d))‖ ≤
      65 * cost s b c * volume.real region := by
  let ψ (d : ℕ) (_ : ℝ) := (g M ((d : ℝ) / c) : ℂ)
  let Φ (d : ℕ) (ξ : ℝ → ℂ) :=
    mixedFn β₀ β₀ (trig s b) ξ (c/C) (crossX r C c d) (crossY C c d)
  have hi (d : ℕ) (ξ : ℝ → ℂ) (hξ : Measurable ξ) (h : ∀ x, ‖ξ x‖ ≤ 2) :
      Integrable (Φ d ξ) := by
    apply mixed_integrable β₀_good β₀_good (trig_continuous s b).measurable hξ
    · exact ⟨max (∑ n ∈ s, ‖b n‖) 2, fun x =>
        ⟨(trig_bound s b x).trans (le_max_left _ _), (h x).trans (le_max_right _ _)⟩⟩
    · unfold Function.uncurry crossX
      fun_prop
    · unfold Function.uncurry crossY
      fun_prop
  have hf (d : ℕ) : Integrable (Φ d (fc M)) := by
    refine hi d _ (Complex.continuous_ofReal.measurable.comp (f_measurable M)) (fun x => ?_)
    rw [fc, Complex.norm_real, Real.norm_eq_abs]
    exact f_bound (by linarith) x
  have hg (d : ℕ) : Integrable (Φ d (ψ d)) := by
    refine hi d _ measurable_const (fun x => ?_)
    dsimp only [ψ]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (g_nonneg _ _)]
    exact (g_le_one _ _).trans (by norm_num)
  let W (t : (ℝ × ℝ) × ℝ) := ∑ d ∈ units c.natAbs, (Φ d (fc M) t - Φ d (ψ d) t)
  have he : (∑ d ∈ units c.natAbs,
      (mixed β₀ β₀ (trig s b) (fc M) (c/C) (crossX r C c d) (crossY C c d) -
       mixed β₀ β₀ (trig s b) (fun _ => (g M ((d : ℝ) / c) : ℂ))
         (c/C) (crossX r C c d) (crossY C c d))) = ∫ t, W t := by
    dsimp only [W]
    rw [integral_finsetSum (f := fun d t => Φ d (fc M) t - Φ d (ψ d) t) _
      (fun d _ => (hf d).sub (hg d))]
    refine sum_congr rfl fun d _ => ?_
    exact (congrArg₂ (· - ·) (mixed_eq_integral (hf d)) (mixed_eq_integral (hg d))).trans
      (integral_sub (hf d) (hg d)).symm
  have hw (t : (ℝ × ℝ) × ℝ) :
      W t = frame (c/C) t * (∑ d ∈ units c.natAbs,
        trig s b (crossX r C c d t.1.1 t.1.2) *
        conj (fc M (crossY C c d t.1.1 t.1.2) - (g M ((d : ℝ) / c) : ℂ))) := by
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [map_sub, mul_sub, mul_sub]
    rfl
  have hs : ∀ t ∉ region, W t = 0 := by
    intro t ht
    rw [hw, not_ne_iff.mp (mt frame_support ht), zero_mul]
  have hcp : IsCompact region := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  rw [he, ← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  refine norm_setIntegral_le_of_norm_le_const hcp.measure_lt_top (fun t ht => ?_)
  rw [hw, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (frame_bound _ _)).trans
    (test_diff hM hMC hc hr s b ht.1.1.1 ht.1.1.2 ht.1.2.1)

end CrossRam

open CrossRam in
theorem cross_error (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {r : ℕ} {C M : ℝ}, 2 ≤ r → 32 ≤ M → M ≤ C →
      ∀ (s : Finset ℤ) (b : ℤ → ℂ), (∀ n ∈ s, n ≠ 0) →
      ‖crossed r C β₀ β₀ (trig s b) (fc M) - mainCross r C M (trig s b)‖ ≤
        K * C ^ (1 + ε) * (∑ n ∈ s, ‖b n‖ * |(n : ℝ)| ^ ε) := by
  obtain ⟨D, hD, hsum⟩ := sum_bound ε hε
  let V := volume.real region
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨65 * (V + 1) * D, by positivity, ?_⟩
  intro r C M _hr hM hMC s b hs
  have hC : 0 < C := by linarith
  let B := 65 * (V + 1) * C
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rw [crossed, mainCross, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ c ∈ crossMods r C, B * (∑ n ∈ s,
        ‖b n‖ * ((c.natAbs.gcd n.natAbs : ℝ) / |(c : ℝ)|)) := by
      refine sum_le_sum fun c hc => ?_
      obtain ⟨hc0, hrc⟩ := (mem_filter.mp hc).2
      rw [← mul_sum, ← mul_sum, ← mul_sub, ← sum_sub_distrib, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left (mixed_diff hM hMC hc0 hrc s b) (by positivity)).trans ?_
      simp_rw [← mul_div_assoc]
      rw [← sum_div]
      change C / |(c : ℝ)| * (65 * cost s b c * V) ≤ B * (cost s b c / |(c : ℝ)|)
      have hk := cost_nonneg s b c
      calc
        _ ≤ C / |(c : ℝ)| * (65 * cost s b c * (V + 1)) := by gcongr; linarith
        _ = _ := by dsimp only [B]; ring
    _ = B * ∑ n ∈ s, ‖b n‖ * ∑ c ∈ crossMods r C,
        (c.natAbs.gcd n.natAbs : ℝ) / |(c : ℝ)| := by
      rw [← mul_sum, sum_comm]
      simp_rw [mul_sum]
    _ ≤ B * ∑ n ∈ s, ‖b n‖ * (D * C ^ ε * |(n : ℝ)| ^ ε) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun n hn => ?_) hB
      exact mul_le_mul_of_nonneg_left (hsum r (by linarith : 1 ≤ C) n (hs n hn)) (norm_nonneg _)
    _ = _ := by
      rw [Real.rpow_add hC, Real.rpow_one, mul_sum, mul_sum]
      refine sum_congr rfl fun n _ => ?_
      dsimp only [B]
      ring

end Dwork.Tau.Mean.Geom
