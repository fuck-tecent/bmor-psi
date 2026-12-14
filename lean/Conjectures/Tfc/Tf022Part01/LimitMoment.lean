import Conjectures.Tfc.Tf022Part01.CriticalRowPassage
open MeasureTheory Filter TfcTf000 Topology
namespace CriticalScale
theorem limit_moment {N : ℕ} {r p B : ℝ} (hp : 0<p) (hpr : p≤r)
    {w : ℕ → Profile N} {b : Profile N} (hb : Continuous b)
    (hw : ∀ n x, 0≤w n x ∧ w n x≤1)
    (hi : ∀ n, Integrable (absPow p (w n)) (lebesgue N))
    (hB : ∀ᶠ n in atTop, localLq r (w n)≤B)
    (hl : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (b x))) :
    Integrable (absPow r b) (lebesgue N) ∧ localLq r b≤B := by
  let f := fun n => absPow r (w n)
  have hr := hp.trans_le hpr
  have hmeas n : AEStronglyMeasurable (f n) (lebesgue N) := by
    have hm := ((hi n).aestronglyMeasurable.aemeasurable.pow_const (r/p)).aestronglyMeasurable
    apply hm.congr (ae_of_all _ fun x => ?_)
    change (|w n x|^p)^(r/p)=|w n x|^r
    rw [←Real.rpow_mul (abs_nonneg _),show p*(r/p)=r by field_simp]
  have hI n : Integrable (f n) (lebesgue N) := by
    apply (hi n).mono' (hmeas n)
    apply ae_of_all
    intro x
    change ‖|w n x|^r‖≤|w n x|^p
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),abs_of_nonneg (hw n x).1]
    exact Real.rpow_le_rpow_of_exponent_ge' (hw n x).1 (hw n x).2 hp.le hpr
  have hbf : AEStronglyMeasurable (absPow r b) (lebesgue N) :=
    (hb.abs.rpow_const fun _ => Or.inr hr.le).aestronglyMeasurable
  have hlim : eLpNorm (absPow r b) 1 (lebesgue N)≤ENNReal.ofReal B := by
    apply Lp.eLpNorm_le_of_ae_tendsto (f:=f) _ hmeas hbf (ae_of_all _ fun x => (hl x).abs.rpow_const (Or.inr hr.le))
    filter_upwards [hB] with n hn
    rw [eLpNorm_one_eq_lintegral_eNorm (hmeas n),←ofReal_integral_norm_eq_lintegral_eNorm (hI n)]
    apply ENNReal.ofReal_le_ofReal
    have hpos x : 0≤f n x := Real.rpow_nonneg (abs_nonneg _) _
    simpa only [localLq,f,Real.norm_of_nonneg (hpos _)] using hn
  have hbi : Integrable (absPow r b) (lebesgue N) := memLp_one_iff_integrable.mp (hlim.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hbi,?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm hbf,←ofReal_integral_norm_eq_lintegral_eNorm hbi] at hlim
  have hB0 : 0≤B := by obtain ⟨n,hn⟩ := hB.exists; exact (localLq_nonneg r (w n)).trans hn
  have hval := (ENNReal.ofReal_le_ofReal_iff hB0).mp hlim
  have hpos x : 0≤absPow r b x := Real.rpow_nonneg (abs_nonneg _) _
  simpa only [localLq,Real.norm_of_nonneg (hpos _)] using hval
end CriticalScale
