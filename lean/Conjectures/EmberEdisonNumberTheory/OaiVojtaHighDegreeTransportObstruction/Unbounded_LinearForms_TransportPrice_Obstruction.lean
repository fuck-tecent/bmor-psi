import Conjectures.EmberEdisonNumberTheory.OaiVojtaTransportResidueDimension.Unbounded_LinearForms_TransportPrice_Endpoint
import Conjectures.EmberEdisonNumberTheory.OaiVojtaHighDegreeTransportObstruction.Unbounded_LinearForms_TransportPrice_DistinguishedTerm
import Conjectures.EmberEdisonNumberTheory.OaiVojtaHighDegreeTransportObstruction.Unbounded_LinearForms_TransportPrice_UniformBounds
import Conjectures.EmberEdisonNumberTheory.OaiVojtaHighDegreeTransportObstruction.Unbounded_LinearForms_TransportPrice_SingleTest
import Conjectures.EmberEdisonNumberTheory.OaiVojtaHighDegreeTransportObstruction.Unbounded_LinearForms_TransportPrice_Residue
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part113FiniteObstruction
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part112TailResult
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part110FocusResult
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part111MarkedResult
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part045Movement

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open Real (log)

 
private lemma price_growth {σ : Scale} {P y x : ℝ}
    (hy : y ≤ P) (hx : P - 3 * σ.n * σ.S ^ 120 ≤ x) :
    y - x ≤ 100 * σ.n * σ.B := by
  have := σ.S_gt_one.le
  calc
    _ ≤ 3 * σ.n * σ.S ^ 120 := by linear_combination hy + hx
    _ ≤ _ := by unfold Scale.B; gcongr <;> norm_num

 
set_option maxRecDepth 5000 in
theorem noTransport : NoTransport := by
  intro σ
  obtain ⟨h₀, pick⟩ := markedTensorBound σ
  refine ⟨h₀, ?_⟩
  intro K _ _ d tall decodes
  obtain ⟨H, menu, pf⟩ := HeightPrice.exists_price K
  have recover : OAI.NumberTheory.ABC.Cost.Recovery H := OAI.NumberTheory.ABC.Cost.recovery_of_productFormulaAt H pf

  
  obtain ⟨hU, hC⟩ := d.inRange_both H decodes
  obtain ⟨i, ipos, fee⟩ := pick d H tall menu
    (price_growth (hU _ σ.N_pos).upper (hU 1 zero_lt_one).lower)
  specialize hU i.val ipos
  specialize hC i

  
  obtain ⟨p, hp, r, R, b, back, focalSize, tailSize⟩ :=
    d.select_residue decodes recover (max 2 (Flat.width σ.scene.sites))
      (OAI.NumberTheory.ABC.Cost.focal d.layout σ.scene.M σ.scene.A σ.scene.T σ.mstar)
      (OAI.NumberTheory.ABC.Cost.focus σ.mstar (d.U i.val) (d.C i))
  have testOK := cheapTest d r R back.mid (le_max_left ..) tailSize i

  
  have size :
      log (Nat.card (Fin σ.n → r.V)) ≤
        σ.n * σ.S ^ 5 + log (Nat.card (Fin σ.n → r.B)) := by
    simpa only [Nat.card_eq_fintype_card] using OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.aspect d r
  refine (OAI.NumberTheory.ABC.Cost.Final.mismatch σ hU.upper size).not_ge ?_
  have activate : OAI.NumberTheory.ABC.Cost.Activation := @OAI.NumberTheory.ABC.Cost.activation
  unfold OAI.NumberTheory.ABC.Cost.Activation at activate
  refine activate σ.mstar_gt_one σ.scene.A_mem σ.scene.M_mem σ.scene.T_mem σ.scene.bonus
    ⟨d.baseLayout, rfl⟩ d.layout_supp (H.val_eq_real _ hU.ne) ?_ ?_ fee
    back (le_max_right ..) focalSize testOK
  · rw [H.val_eq_real _ hC.ne]
    exact WithBot.coe_le_coe.mpr hC.lower
  · have := H.width_nonneg _ σ.scene.sites_nonempty
    have := σ.zeta_pos
    unfold OAI.NumberTheory.ABC.Cost.markingCost
    positivity

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
