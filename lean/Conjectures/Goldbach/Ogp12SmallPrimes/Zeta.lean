import Conjectures.Goldbach.Ogp12SmallPrimes.AnalyticGrowth
import Conjectures.Goldbach.Ogp12SmallPrimes.Angular
import Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis
import Conjectures.Erdos.Beal55SplitPrimeEstimate.StripGrowth
import Conjectures.Erdos.SkolemPowerDiscriminant

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Filter Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardIdealAnalytic Complex.HadamardThreeLines
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical nonZeroDivisors
noncomputable section

lemma discriminant_le (D : ℕ) [NeZero D] : |(discr (ImagQuad D) : ℝ)| ≤ 4 * D := by
  have hd : 1 ≤ (D : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  have hr : 1 ≤ Real.sqrt D := by simpa using Real.sqrt_le_sqrt hd
  have hi : Function.Injective (fun σ : ImagQuad D →ₐ[ℚ] ℂ => σ (omega0 D)) := by
    intro σ ρ he
    change σ (omega0 D) = ρ (omega0 D) at he
    apply AlgHom.ext
    intro x
    obtain ⟨a, b, hab⟩ := imagQuad_decomp_rat D x
    rw [hab, map_add, map_mul, map_add, map_mul, he]
    simp
  have hnorm (σ : ImagQuad D →ₐ[ℚ] ℂ) : ‖σ (omega0 D)‖ ≤ Real.sqrt D := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← norm_pow, ← map_pow, omega0_sq, Real.sq_sqrt (by positivity)]
    simp
  have h := Conjectures.Erdos.SkolemPowerDiscriminant (ImagQuad D) (omega0 D) (Real.sqrt D)
    hr (omega0_isIntegral D) hi hnorm
  simp only [imagQuad_finrank, show 2 * (2 - 1) = (2 : ℕ) by decide, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)] at h
  exact h.trans_eq (by ring)

lemma quad_zeta_absolute {u : ℝ} (hu : 1 < u) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      ∀ s : ℂ, u ≤ s.re → ‖dedekindZeta K s‖ ≤ A := by
  let A := ∑' n : ℕ, tau n ^ 2 / (n : ℝ) ^ u
  refine ⟨max 1 A, le_max_left .., ?_⟩
  intro K _ _ hK s hs
  rw [← LSeries_qRepCount_eq_dedekindZeta]
  have hsum := (LSeriesSummable_qRepCount K (hu.trans_le hs)).norm
  refine (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum ?_
    (tau_rpow_summable hu 2)).trans (le_max_right _ A))
  intro n
  by_cases hn : n = 0
  · simp [hn, LSeries.term, tau]
  have hn1 : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
  have hn0 := zero_lt_one.trans_le hn1
  rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hn0]
  have hrep : (qRepCount K n : ℝ) ≤ tau n ^ 2 := by
    unfold tau; exact_mod_cast repCount_divisors K hK n
  exact div_le_div₀ (sq_nonneg _) hrep (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hn1 hs)

lemma quad_zeta_strip (K : Type) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    {D : ℝ} (hD : 1 ≤ D) (hd : |(discr K : ℝ)| ≤ D) {u A : ℝ} (hu : 1 < u) (hu' : u ≤ 2)
    (ha : 1 ≤ A) (hb : ∀ z : ℂ, u ≤ z.re → ‖dedekindZeta K z‖ ≤ A)
    {g : ℂ → ℂ} (hg : IsContinuation K g) {σ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ u) :
    ‖g σ‖ ≤ 8 ^ 3 * (288 * (3 * A)) * D ^ (u - 1) := by
  let f : ℂ → ℂ := fun z => g z / (z + 6) ^ 3
  have hu0 := zero_lt_one.trans hu
  have ha0 := zero_lt_one.trans_le ha
  have hD0 := zero_lt_one.trans_le hD
  have hden (z : ℂ) (hz : 0 ≤ z.re) : 6 ≤ ‖z + 6‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp; linarith
  have hbound (z : ℂ) (hz : z ∈ verticalClosedStrip 0 u) : ‖f z‖ ≤ 288 * D := by
    obtain ⟨hz0, hz1⟩ : 0 ≤ z.re ∧ z.re ≤ u := hz
    have hz6 := hden z hz0
    have ht : |z.im| ≤ ‖z + 6‖ := by simpa using Complex.abs_im_le_norm (z + 6)
    rw [show f z = _ from rfl, norm_div, norm_pow, div_le_iff₀ (by positivity)]
    have h := Beal55Split.norm_continuation_strip_le K hg (z := z) (by linarith) (by linarith)
    rw [hK] at h
    refine h.trans ?_
    calc
      _ ≤ (6 : ℝ) ^ 2 * D * (2 * ‖z + 6‖) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  have hright (z : ℂ) (hz : z.re = u) : ‖f z‖ ≤ 3 * A := by
    have hz6 := hden z (by linarith)
    have ht : ‖z - 1‖ ≤ 3 * ‖z + 6‖ ^ 3 := by
      have hh : ‖z - 1‖ ≤ ‖z + 6‖ + 7 := by
        rw [show z - 1 = (z + 6) - 7 by ring]
        simpa using norm_sub_le (z + 6) (7 : ℂ)
      have hp := le_self_pow₀ (by linarith : 1 ≤ ‖z + 6‖) (by decide : (3 : ℕ) ≠ 0)
      linarith
    unfold f
    rw [hg.eqOn _ (by linarith), norm_div, norm_mul, norm_pow, div_le_iff₀ (by positivity)]
    exact (mul_le_mul ht (hb z hz.ge) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hdiff : DiffContOnCl ℂ f (verticalStrip 0 u) := by
    apply DifferentiableOn.diffContOnCl
    rw [verticalStrip, Complex.closure_preimage_re, closure_Ioo hu0.ne]
    intro z hz
    have hpos : 0 < ‖z + 6‖ := lt_of_lt_of_le (by norm_num) (hden z hz.1)
    exact ((hg.entire z).div ((differentiableAt_id.add_const (6 : ℂ)).pow 3)
      (pow_ne_zero _ (norm_pos_iff.mp hpos))).differentiableWithinAt
  have hs : (σ : ℂ) ∈ verticalClosedStrip 0 u := ⟨zero_lt_one.le.trans hσ.le, hσ'⟩
  have hbb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 u) := by
    refine ⟨288 * D, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hbound z hz
  have hint := norm_le_interp_of_mem_verticalClosedStrip' hu0 hs hdiff hbb
    (a := 288 * D) (b := 3 * A) (fun z hz => hbound z (by
      change z.re = 0 at hz; exact ⟨hz.ge, hz.le.trans hu0.le⟩)) hright
  simp only [Complex.ofReal_re, sub_zero] at hint
  have hsu : σ / u ≤ 1 := (div_le_one hu0).mpr hσ'
  have hnet : 1 - σ / u ≤ u - 1 := by
    have hsu' : 2 - u ≤ σ / u := (le_div_iff₀ hu0).mpr (by nlinarith [sq_nonneg (u - 1)])
    linarith
  have hleft : (288 * D) ^ (1 - σ / u) ≤ 288 * D ^ (u - 1) := by
    rw [Real.mul_rpow (by norm_num) hD0.le]
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hD hnet) (by positivity) (by norm_num)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 288)
      (sub_le_self 1 (show 0 ≤ σ / u by positivity))).trans_eq (Real.rpow_one _)
  have hright' := (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 3 * A) hsu).trans_eq
    (Real.rpow_one _)
  have hfrac := hint.trans (mul_le_mul hleft hright' (by positivity) (by positivity))
  have hden' := hden (σ : ℂ) (by simp; linarith)
  have hnorm : ‖(σ : ℂ) + 6‖ ≤ 8 := by
    refine (norm_add_le _ _).trans ?_
    norm_num [abs_of_pos (zero_lt_one.trans hσ)]
    linarith
  unfold f at hfrac
  rw [norm_div, norm_pow, div_le_iff₀ (by positivity)] at hfrac
  exact hfrac.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 3)
    (by positivity)).trans_eq (by ring))

theorem quad_zeta_bound {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) : ∃ B : ℝ, 0 < B ∧
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ D : ℝ, 1 ≤ D →
      |(discr K : ℝ)| ≤ D → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
        ‖dedekindZeta K σ‖ ≤ B * D ^ ε / (σ - 1) := by
  obtain ⟨A, ha, hb⟩ := quad_zeta_absolute (show 1 < 1 + ε by linarith)
  have ha0 := zero_lt_one.trans_le ha
  refine ⟨8 ^ 3 * (288 * (3 * A)), by positivity, ?_⟩
  intro K _ _ hK D hD hd σ hσ hu
  rw [le_div_iff₀ (by linarith : 0 < σ - 1)]
  rcases le_total σ (1 + ε) with hs | hs
  · obtain ⟨g, hg, heq, hz⟩ := Conjectures.Goldbach.AlpogeExtendedRiemannHypothesis K
    have hc : IsContinuation K g := ⟨hg, fun h => by
      have := hz 1 (by simp) h; norm_num at this, heq⟩
    have hi := quad_zeta_strip K hK hD hd (u := 1 + ε) (by linarith) (by linarith) ha
      (hb K hK) hc hσ hs
    rw [heq _ (by simpa), norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < σ - 1)] at hi
    rw [add_sub_cancel_left, mul_comm (σ - 1)] at hi
    exact hi
  · have h1 := Real.one_le_rpow hD he.le
    exact (mul_le_of_le_one_right (norm_nonneg _) (by linarith : σ - 1 ≤ 1)).trans
      ((hb K hK σ hs).trans ((show A ≤ 8 ^ 3 * (288 * (3 * A)) by linarith).trans
        (le_mul_of_one_le_right (by positivity) h1)))

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
