import Conjectures.Tfc.Tf022Part01.PowerMomentStrong
open MeasureTheory Filter TfcTf000 Topology
namespace CriticalScale
theorem double_strong {N : ℕ} {r p t : ℝ} (hr : 1≤r) (ht : 1≤t) (hp : 0<p) (hpt : p*t=r)
    {w : ℕ → Profile N} {b : Profile N}
    (hm : ∀ n, AEStronglyMeasurable (w n) (lebesgue N)) (hb : AEStronglyMeasurable b (lebesgue N))
    (hi : ∀ n, Integrable (absPow r (w n)) (lebesgue N)) (hbi : Integrable (absPow r b) (lebesgue N))
    (hnn : ∀ n x, 0≤w n x) (hn : ∀ x, 0≤b x)
    (hpoint : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (b x)))
    (hM : Tendsto (fun n => localLq r (w n)) atTop (𝓝 (localLq r b))) :
    Tendsto (fun n => eLpNorm (fun x => w n x-b x) (ENNReal.ofReal r) (lebesgue N)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => (w n x)^p-(b x)^p) (ENNReal.ofReal t) (lebesgue N)) atTop (𝓝 0) := by
  have mem {s : ℝ} (hs : 0<s) {f : Profile N} (hm' : AEStronglyMeasurable f (lebesgue N)) (hI : Integrable (absPow s f) (lebesgue N)) :
      MemLp f (ENNReal.ofReal s) (lebesgue N) := by
    apply (integrable_norm_rpow_iff hm' (ENNReal.ofReal_ne_zero_iff.mpr hs) ENNReal.ofReal_ne_top).mp
    change Integrable (fun x => |f x|^s) (lebesgue N) at hI
    simpa only [absPow,Real.norm_eq_abs,ENNReal.toReal_ofReal hs.le] using hI
  have eqn (f : Profile N) (h : ∀ x, 0≤f x) : absPow t (fun x => f x^p)=absPow r f := by
    funext x
    change |f x^p|^t=|f x|^r
    rw [abs_of_nonneg (Real.rpow_nonneg (h x) _),abs_of_nonneg (h x),←Real.rpow_mul (h x),hpt]
  refine ⟨strong_of_power_moments hr (fun n => mem (zero_lt_one.trans_le hr) (hm n) (hi n))
    (mem (zero_lt_one.trans_le hr) hb hbi) hnn hn hpoint hM,?_⟩
  apply strong_of_power_moments ht
  · intro n
    apply mem (zero_lt_one.trans_le ht) ((hm n).aemeasurable.pow_const _).aestronglyMeasurable
    rw [eqn _ (hnn n)]; exact hi n
  · apply mem (zero_lt_one.trans_le ht) (hb.aemeasurable.pow_const _).aestronglyMeasurable
    rw [eqn _ hn]; exact hbi
  · exact fun n x => Real.rpow_nonneg (hnn n x) _
  · exact fun x => Real.rpow_nonneg (hn x) _
  · exact fun x => (hpoint x).rpow_const (Or.inr hp.le)
  · simpa only [localLq,eqn _ hn,eqn _ (hnn _)] using hM
end CriticalScale
