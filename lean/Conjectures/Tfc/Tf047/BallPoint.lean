import Conjectures.Tfc.Tf047.BallMass

namespace TF47.State
open MeasureTheory Filter Metric Set Topology TfcTf000 TfcTf000.AlphaZero
noncomputable section
variable {N : ℕ} {p q₀ : ℝ} {s : Family N p q₀} {C : ℕ → ℝ} (a : State s C)

lemma annulusClose {r t ε : ℝ} (hr : 0≤r) (ht : r<t) (hε : 0<ε) :
    ∀ᶠ i in atTop, ∃ x : Space N, r < ‖x‖ ∧ ‖x‖ < t ∧ |a.root i x - ballTrial N x| < ε := by
  let : Nonempty (Fin N) := ⟨⟨0,by have := s.hN; omega⟩⟩
  let S : Set (Space N) := (fun x => ‖x‖) ⁻¹' Ioo r t
  have ho : IsOpen S := isOpen_Ioo.preimage continuous_norm
  have hn : S.Nonempty := by
    obtain ⟨x,hx⟩ := exists_norm_eq (Space N) (show 0 ≤ (r+t)/2 by linarith)
    exact ⟨x,by change ‖x‖ ∈ Ioo r t; rw [hx]; constructor <;> linarith⟩
  have hf : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono (show S ⊆ ball 0 t from
    fun _ h => mem_ball_zero_iff.mpr h.2)) measure_ball_lt_top).ne
  have hvol : 0<volume.real S := ENNReal.toReal_pos (ho.measure_pos volume hn).ne' hf
  filter_upwards [a.rootMass.eventually (gt_mem_nhds
    (show 0<volume.real S * ε^2 by positivity))] with i hi
  have hm : MemLp (a.root i-ballTrial N) 2 (lebesgue N) :=
    (a.rootData i).1.1.sub (ballTrial_memLp _ _)
  have hI : Integrable (fun y => |a.root i y - ballTrial N y|^2) volume := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply,lebesgue] using
      (hm.integrable_norm_pow (p:=2) (by decide : (2:ℕ) ≠ 0))
  by_contra! h
  have hh : (∫ _ in S, ε^2) ≤ ∫ y, |a.root i y - ballTrial N y|^2 := by
    refine le_trans ?_ (setIntegral_le_integral (s:=S) hI (.of_forall fun _ => sq_nonneg _))
    refine integral_mono_ae (integrableOn_const hf) hI.integrableOn ?_
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
    exact pow_le_pow_left₀ hε.le (h y hy.1 hy.2) 2
  rw [setIntegral_const,smul_eq_mul] at hh
  exact hi.not_ge hh

theorem innerLimit (x : Space N) (hx : 0<‖x‖) (hr : ‖x‖<unitRadius N) :
    Tendsto (fun i => a.ρ i x) atTop (𝓝 1) := by
  have h : Tendsto (fun i => |a.root i x|) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [a.annulusClose le_rfl hx hε,a.annulusClose hx.le hr hε] with i h₁ h₂
    obtain ⟨y,_,hy,hy'⟩ := h₁
    obtain ⟨z,hz,hz₀,hz'⟩ := h₂
    rw [ballTrial,ballIndicator,indicator_of_mem (mem_ball_zero_iff.mpr (hy.trans hr))] at hy'
    rw [ballTrial,ballIndicator,indicator_of_mem (mem_ball_zero_iff.mpr hz₀)] at hz'
    rw [Real.dist_eq,abs_lt]
    constructor
    · linarith [(abs_lt.mp hz').1,le_abs_self (a.root i z),a.rootMonotone i x z hz.le]
    · have hu := abs_sub_abs_le_abs_sub (a.root i y) 1
      rw [abs_one] at hu
      linarith [a.rootMonotone i y x hy.le]
  have hp := h.rpow_const (p:=p) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hp
  exact hp.congr (fun i => by rw [a.norm]; rfl)

theorem outerLimit (x : Space N) (hr : unitRadius N < ‖x‖) :
    Tendsto (fun i => a.ρ i x) atTop (𝓝 0) := by
  have h : Tendsto (fun i => |a.root i x|) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [a.annulusClose (unitRadius_pos N).le hr hε] with i h₁
    obtain ⟨y,hy₀,hy,hy'⟩ := h₁
    rw [ballTrial,ballIndicator,indicator_of_notMem
      (mt mem_ball_zero_iff.mp (not_lt.mpr hy₀.le)),sub_zero] at hy'
    rw [Real.dist_eq,sub_zero,abs_abs]
    exact (a.rootMonotone i y x hy.le).trans_lt hy'
  exact (h.rpow_const_nhds_zero (zero_lt_one.trans s.hp)).congr
    (fun i => by rw [a.norm]; rfl)

end
end TF47.State
