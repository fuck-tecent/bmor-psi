import Conjectures.Tfc.Route256.RadialRecovery
namespace GroundTilt
open TfcRoute251 TfcTf000 RedRadius MeasureTheory Filter Set
open scoped Topology
def radialApprox := ∀ w : X3 → ℝ, admissibleFun w → ∀ ε : ℝ, 0 < ε →
  ∃ f, radialGood f ∧ AdmissibleFunction params (radialFn f) ∧
    TfcRoute251.CFun (radialFn f) ≤ TfcRoute251.CFun w + ε ∧ TfcRoute251.DFun w - ε ≤ TfcRoute251.DFun (radialFn f)
theorem select_radial (ha : radialApprox) {w : X3 → ℝ} (hw : admissibleFun w) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, radialGood k ∧ admissibleFun (radialFn k) ∧ TfcRoute251.EFun (radialFn k) < TfcRoute251.EFun w + ε := by
  let C := TfcRoute251.CFun w
  let D := TfcRoute251.DFun w
  have hc : 0 < C := ((admissible_iff _).2 hw).localEnergy_pos params_ok
  have hD : D = 9/4*C := by have hh := hw.2.2.2; change 3*C-(3+1)*D/(2*(3/2))=0 at hh; linarith
  have hd : 0 < D := by rw [hD]; positivity
  have hobj : quotient C D = TfcRoute251.EFun w := by
    change C/4*(9*C/(4*D))^3 = C-D/(2*(3/2))
    rw [hD]; field_simp; ring
  have hcont : ContinuousAt (fun e : ℝ => quotient (C+e) (D-e)) 0 := by
    unfold quotient; fun_prop (disch := simp [hd.ne'])
  have h₀ : quotient (C+0) (D-0) < TfcRoute251.EFun w + ε := by simpa [hobj] using lt_add_of_pos_right (TfcRoute251.EFun w) hε
  have ev := hcont.eventually (gt_mem_nhds h₀)
  have both : ∀ᶠ e in 𝓝[>] (0:ℝ), quotient (C+e) (D-e) < TfcRoute251.EFun w+ε ∧ e < D ∧ 0 < e :=
    (ev.filter_mono nhdsWithin_le_nhds).and (((gt_mem_nhds hd).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨e,he,hed,hep⟩ := both.exists
  obtain ⟨f,hf,hm,hC,hD'⟩ := ha w hw e hep
  have hd' : 0 < D-e := sub_pos.mpr hed
  have hcf : 0 ≤ TfcRoute251.CFun (radialFn f) := by unfold TfcRoute251.CFun; positivity
  obtain ⟨k,hk,hwk,hE⟩ := restore_profile hf hm (hd'.trans_le hD')
  refine ⟨k,hk,hwk,hE.trans_lt (lt_of_le_of_lt ?_ he)⟩
  have hdpos : 0 < TfcRoute251.DFun (radialFn f) := hd'.trans_le hD'
  unfold quotient
  gcongr <;> first | positivity | assumption
end GroundTilt
