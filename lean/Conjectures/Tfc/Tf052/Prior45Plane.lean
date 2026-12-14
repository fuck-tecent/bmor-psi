import Conjectures.Tfc.Tf042.Variation

-- Uniform version of Tf042.Variation.slope_expand (Goldbach Proofs, Apache-2.0).
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology
open Tf042Selection.Selection033 CriticalScale EuclideanGeometry Dot042
noncomputable section
namespace TF45
variable {N : ℕ} {m : ℝ} {f w g : Profile N}

private theorem slope_expand_all (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : Domain m f) (hw : Domain m w) :
    ∀ᶠ α in 𝓝[>] 0, ∀ t : ℝ, slopeQ α (perturb f w t) =
      slopeQ α f + 2*t*mixedSlope α f w + t^2*slopeQ α w := by
  have hp : 1 < 2/m := (one_lt_div hm).mpr hu
  have hs : ∀ᶠ α in 𝓝[>] (0:ℝ), α < alphaZeroWindow N (2/m) :=
    (gt_mem_nhds (alphaZeroWindow_pos hn hp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hs] with α ha hwin
  intro t
  have hpar := zeroParameters_isAdmissible hn hp le_rfl ha hwin.le
  rw [←show 2/(2/m) = m by field_simp] at hf hw
  let K := rieszKernel N α
  have hff := hf.pair_int hf ha hpar.alpha_lt_N hpar
  have hfg := hf.pair_int hw ha hpar.alpha_lt_N hpar
  have hgf := hw.pair_int hf ha hpar.alpha_lt_N hpar
  have hgg := hw.pair_int hw ha hpar.alpha_lt_N hpar
  have he : pairEnergy K (perturb f w t) (perturb f w t) =
      pairEnergy K f f + 2*t*pairEnergy K f w + t^2*pairEnergy K w w := by
    have hexp : pairIntegrand K (perturb f w t) (perturb f w t) =
        fun z => pairIntegrand K f f z + t * pairIntegrand K f w z +
          t * pairIntegrand K w f z + t ^ 2 * pairIntegrand K w w z := by
      funext z
      simp only [perturb,pairIntegrand, Pi.add_apply, P2Mass.amplitude]
      ring
    have hsum1 : Integrable (fun z => pairIntegrand K f f z + t * pairIntegrand K f w z)
        (pairs N) := hff.add (hfg.const_mul t)
    have hsum2 : Integrable (fun z => pairIntegrand K f f z + t * pairIntegrand K f w z +
        t * pairIntegrand K w f z) (pairs N) := hsum1.add (hgf.const_mul t)
    have heven (z) : K (-z) = K z := by
      simp only [K,rieszKernel_eq_norm_rpow (show α < N from hpar.alpha_lt_N),norm_neg]
    rw [pairEnergy_even_swap heven w f]
    unfold pairEnergy lebesgue
    rw [hexp,integral_add hsum2 (hgg.const_mul (t ^ 2)),integral_add hsum1 (hgf.const_mul t),
      integral_add hff (hfg.const_mul t),integral_const_mul,integral_const_mul,integral_const_mul]
    have hsym := pairEnergy_even_swap heven f w
    unfold pairEnergy lebesgue at hsym
    rw [hsym]
    ring
  unfold slopeQ mixedSlope rieszDensityEnergy dot
  unfold K at he
  rw [he,show massL2 (perturb f w t) = _ from massL2_add_amplitude_quadratic hf.l2 hw.l2 t]
  unfold lebesgue
  ring

private theorem slopeScale (a t : ℝ) (f : Profile N) :
    slopeQ a (fun x => t*f x) = t^2 * slopeQ a f := by
  have he : rieszDensityEnergy N a (P2Mass.amplitude t f) = t^2 * rieszDensityEnergy N a f := by
    unfold rieszDensityEnergy pairEnergy
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    unfold pairIntegrand P2Mass.amplitude
    ring
  change (rieszDensityEnergy N a (P2Mass.amplitude t f) - massL2 (P2Mass.amplitude t f)) / a = _
  rw [he,P2Mass.massL2_amplitude]
  unfold slopeQ
  ring

theorem slopePlane (hn : 1 ≤ N) (hm : 0 < m) (hu : m < 2)
    (hf : Domain m f) (hg : Domain m g) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ u v : ℝ, slopeQ a (fun x => u*f x + v*g x) =
      u^2*slopeQ a f + 2*u*v*mixedSlope a f g + v^2*slopeQ a g := by
  filter_upwards [slope_expand_all hn hm hu hf hg] with a h
  intro u v
  by_cases hzero : u = 0
  · subst u
    simpa only [zero_mul,zero_add,mul_zero,zero_pow (by decide : 2 ≠ 0)] using
      slopeScale a v g
  have hfun : (fun x => u*f x + v*g x) = (fun x => u*perturb f g (v/u) x) := by
    funext x
    simp only [perturb, Pi.add_apply,P2Mass.amplitude]
    field_simp
  rw [hfun,slopeScale,h]
  field_simp

theorem planeLower (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : Domain m f) (hg : Domain m g) (he : mixed f g = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ u v : ℝ,
      u^2*criticalForm f + v^2*criticalForm g - ε*(u^2+v^2) ≤
        slopeQ a (fun x => u*f x + v*g x) := by
  have hm0 := zero_lt_one.trans hm
  have hmixed := mixed_limit hn hm0 hu hf hg
  rw [he] at hmixed
  have he2 := half_pos hε
  filter_upwards [slopePlane hn hm0 hu hf hg,
    (slope_tendsto hn hm0 hu hf).eventually (lt_mem_nhds (sub_lt_self _ he2)),
    (slope_tendsto hn hm0 hu hg).eventually (lt_mem_nhds (sub_lt_self _ he2)),
    hmixed.eventually (lt_mem_nhds (neg_lt_zero.mpr he2)),
    hmixed.eventually (gt_mem_nhds he2)] with a ha h1 h2 h3 h4
  intro u v
  rw [ha]
  have h5 := mul_nonneg (sq_nonneg (u+v)) (show 0 ≤ ε/2 + mixedSlope a f g by linarith)
  have h6 := mul_nonneg (sq_nonneg (u-v)) (show 0 ≤ ε/2 - mixedSlope a f g by linarith)
  linarith only [h5, h6, mul_le_mul_of_nonneg_left h1.le (sq_nonneg u),
    mul_le_mul_of_nonneg_left h2.le (sq_nonneg v)]
end TF45
