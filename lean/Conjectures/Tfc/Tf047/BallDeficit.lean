import Conjectures.Tfc.Tf047.BallSharp

/- Based on Tf039.AlphaZeroMoments and AlphaZeroPhaseCapture. We compare at
the fixed lower endpoint q₀, where the moment may be strictly less than one. -/
namespace TF47
open MeasureTheory Filter Set Topology TfcTf000 TfcTf000.AlphaZero
noncomputable section
variable {N : ℕ} {p q₀ : ℝ} {s : Family N p q₀} {C : ℕ → ℝ}

theorem deficitUpper {P : Parameters} (hp : P.IsAdmissible)
    {u : Profile P.N} (hu : AdmissibleFunction P u) {z : ℝ}
    (hs : 2 ≤ z) (hsq : z ≤ P.q) (hA : massL2 u = 1) (hB : localLq P.q u ≤ 1) :
    (∫ x, scalarDeficit P.q z |u x| ∂lebesgue P.N) ≤ 1 - localLq z u := by
  have hqint : Integrable (fun x => |u x| ^ P.q) (lebesgue P.N) :=
    hu.localLq_integrable hp.q_pos
  have hsint : Integrable (fun x => |u x| ^ z) (lebesgue P.N) :=
    hu.absPow_integrable_between hp hs hsq
  have hmajorant : Integrable (fun x => interpolationWeight P.q z * |u x| ^ 2 +
      (1 - interpolationWeight P.q z) * |u x| ^ P.q) (lebesgue P.N) :=
    (hu.massL2_integrable.const_mul _).add (hqint.const_mul _)
  unfold scalarDeficit
  rw [integral_sub hmajorant hsint,
    integral_add (hu.massL2_integrable.const_mul (interpolationWeight P.q z))
      (hqint.const_mul (1 - interpolationWeight P.q z)),integral_const_mul,integral_const_mul]
  change interpolationWeight P.q z * massL2 u +
    (1 - interpolationWeight P.q z) * localLq P.q u - localLq z u ≤ _
  rw [hA]
  have h := interpolationWeight_le_one hp.q_gt_two hs
  linarith [mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr h)]

namespace State
variable (a : State s C)
def root (i : ℕ) : Profile N := normalizedProfile (s.par i) (a.v i)

lemma rootData (i : ℕ) :
    AdmissibleFunction (zeroParameters N p q₀ (s.α i)) (a.root i) ∧
    NonnegativeAE (a.root i) ∧ massL2 (a.root i) = 1 ∧ localLq q₀ (a.root i) ≤ 1 := by
  have h := a.ground i
  have ha := h.isAdmissible
  have hu := h.isPohozaevCompetitor.1
  have hn := h.isPohozaevCompetitor.2.1
  have hi := normalizedProfile_admissible ha hu hn
  have hA := normalizedProfile_massL2 ha hu hn
  have hB := normalizedProfile_localLq ha hu hn
  have hq : 2 < q₀ := by linarith [s.hp,s.hq]
  refine ⟨⟨hi.1,?_⟩,ground_normalizedProfile_nonnegativeAE h,hA,
    normalized_power_moment_le_one ha hi hq.le (s.hq' i) hA hB⟩
  change MemLp (a.root i) (ENNReal.ofReal q₀) (lebesgue N)
  have hm : AEStronglyMeasurable (a.root i) (lebesgue N) := hi.1.aestronglyMeasurable
  apply (integrable_norm_rpow_iff hm (ENNReal.ofReal_ne_zero_iff.mpr (by linarith : 0<q₀))
    ENNReal.ofReal_ne_top).mp
  have he := hi.absPow_integrable_between ha hq.le (s.hq' i)
  simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ q₀),Real.norm_eq_abs,absPow,root] using! he

lemma rootAdm (i : ℕ) : (zeroParameters N p q₀ (s.α i)).IsAdmissible :=
  ⟨(s.adm i).1,s.ha i,(s.adm i).alpha_lt_N,(s.adm i).2.2.2.1,by
    have ha := s.ha i
    have hn : 0 < (N:ℝ) := (s.adm i).N_pos_real
    have hp := s.hp
    change 2*N*p/(N+s.α i)<q₀
    refine lt_trans ?_ s.hq
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (zero_lt_one.trans hp) ha]⟩

theorem rootPhase (a : State s C) :
    Tendsto (fun i => massL2 (a.root i - phaseProfile (a.root i))) atTop (𝓝 0) := by
  have hs : 2 < 2*p := by linarith [s.hp]
  have hdiff : Tendsto (fun i => 1 - localLq (2*p) (a.root i)) atTop (𝓝 0) := by
    simpa only [root,sub_self] using! a.powerLimit.const_sub 1
  apply tendsto_order.mpr
  constructor
  · exact fun b hb => .of_forall fun _ => hb.trans_le (massL2_nonneg _)
  intro b hb
  let δ : ℝ := min (1 / 4) (b / 32)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hdfour : δ ≤ (1 / 4 : ℝ) := min_le_left _ _
  have hdb : δ ≤ b / 32 := min_le_right _ _
  have hdhalf : δ < (1 / 2 : ℝ) := hdfour.trans_lt (by norm_num)
  have hnear : 8 * δ ^ 2 < b / 2 := by
    nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hdfour)]
  obtain ⟨K,hK,hbound⟩ := normalized_phase_error_bound_uniform hs s.hq hd hdhalf
  filter_upwards [hdiff.eventually (gt_mem_nhds (div_pos (half_pos hb) hK))] with i hi
  obtain ⟨hu,hp,hA,hB⟩ := a.rootData i
  have had := rootAdm (s:=s) i
  have hI := (hbound _ rfl had _ hu hp hA).2.2
  have hU := deficitUpper had hu hs.le s.hq.le hA hB
  have htail := (lt_div_iff₀' hK).mp (hU.trans_lt hi)
  exact lt_of_le_of_lt ((le_add_of_nonneg_right (localLq_nonneg q₀ _)).trans hI)
    ((add_lt_add hnear htail).trans_eq (add_halves b))

end State
end
end TF47
