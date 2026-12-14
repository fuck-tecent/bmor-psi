import Conjectures.Tfc.Tf052.Prior45LocalDefs
import Conjectures.Tfc.Tf052.Prior45BaseCore

namespace TF45
open TfcTf000 TfcTf000.CriticalProfile MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {N : ℕ} {p α c t : ℝ} {g : Profile N}

private theorem scaleRootQuotient (hN : 1 ≤ N) (hp : 1 < p)
    (h : (AlphaZero.zeroParameters N p (2*p) α).IsAdmissible)
    (hn : NonnegativeAE g) (hm : MemLp g (ENNReal.ofReal (2/p)) (lebesgue N))
    (h2 : MemLp g 2 (lebesgue N)) :
    densityRestoringQuotient p g α =
      AlphaZero.quotient (AlphaZero.zeroParameters N p (2*p) α) (densityRoot p g) := by
  have hp0 := zero_lt_one.trans hp
  change _ = interaction (AlphaZero.zeroParameters N p (2*p) α) (densityRoot p g) /
    (massL2 (densityRoot p g) ^ AlphaZero.massExponent (AlphaZero.zeroParameters N p (2*p) α) *
    localLq (2*p) (densityRoot p g) ^ AlphaZero.localExponent (AlphaZero.zeroParameters N p (2*p) α))
  rw [partial_root_interaction_eq_pair h hn hm h2, partial_root_massL2 hp0 hn,
    partial_root_localLq hp0 hn, AlphaZero.critical_massExponent hN hp α,
    AlphaZero.critical_localExponent hN hp α]
  rfl

theorem scaleDensityData (hN : 1 ≤ N) (hp : 1 < p)
    (h : (AlphaZero.zeroParameters N p (2*p) α).IsAdmissible)
    (hc : 0 < c) (ht : 0 < t)
    (hn : NonnegativeAE g) (hm : MemLp g (ENNReal.ofReal (2/p)) (lebesgue N))
    (h2 : MemLp g 2 (lebesgue N)) :
    let w := P2Mass.amplitude (c^p) (dilate t g)
    NonnegativeAE w ∧ MemLp w (ENNReal.ofReal (2/p)) (lebesgue N) ∧
      MemLp w 2 (lebesgue N) ∧ densityRestoringQuotient p w α = densityRestoringQuotient p g α := by
  let w := P2Mass.amplitude (c^p) (dilate t g)
  have cp := Real.rpow_pos_of_pos hc p
  have wn : NonnegativeAE w := by
    have he := (quasiMeasurePreserving_smul (volume : Measure (Space N)) (inv_ne_zero ht.ne')).ae hn
    filter_upwards [he] with x hx
    exact mul_nonneg cp.le hx
  have wm : MemLp w (ENNReal.ofReal (2/p)) (lebesgue N) := (memLp_dilate hm ht).const_mul _
  have w2 : MemLp w 2 (lebesgue N) := (memLp_dilate h2 ht).const_mul _
  refine ⟨wn,wm,w2,?_⟩
  have hroot : densityRoot p w = P2Mass.amplitude c (dilate t (densityRoot p g)) := by
    funext x
    simp only [w, densityRoot, P2Mass.amplitude, dilate, absPow, abs_mul, abs_of_pos cp,
      Real.mul_rpow cp.le (abs_nonneg _), one_div]
    rw [← Real.rpow_mul hc.le, mul_inv_cancel₀ (zero_lt_one.trans hp).ne', Real.rpow_one]
  change densityRestoringQuotient p w α = _
  rw [scaleRootQuotient hN hp h wn wm w2, scaleRootQuotient hN hp h hn hm h2]
  let P := AlphaZero.zeroParameters N p (2*p) α
  refine (congrArg (AlphaZero.quotient P) hroot).trans ?_
  let v : Profile P.N := densityRoot p g
  change AlphaZero.quotient P (P2Mass.amplitude c (dilate t v)) = AlphaZero.quotient P v
  have hf : 0 < c ^ (2 * P.p) * t ^ ((P.N : ℝ) + P.alpha) :=
    mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos ht _)
  unfold AlphaZero.quotient
  erw [AlphaZero.interaction_amplitude P (dilate t v) hc, interaction_dilate P v ht,
    AlphaZero.momentProduct_amplitude_dilate h v hc ht, ← mul_assoc, mul_div_mul_left _ _ hf.ne']

end TF45
