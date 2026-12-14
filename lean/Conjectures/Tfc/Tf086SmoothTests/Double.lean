import Conjectures.Tfc.Tf086SmoothTests.Shell
import Conjectures.Tfc.Tf086SmoothTests.Factor
import Conjectures.Tfc.Tf086SmoothTests.Upstream.Energy
/-
SPDX-License-Identifier: Apache-2.0
TF086 contribution by mili-ux. This revision uses a local copy of the
seven public helper modules by kamyururi (KamyuRuri), with adjusted
module paths and a separate namespace. See the Upstream sources.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/
open MeasureTheory Set Filter Topology Real Metric
open Tf086LocalProof TF086compact
open Tf086LocalProof.TF086transfer (μ)
open Tf086LocalProof.TF082 (σ)
noncomputable section
namespace Tf086Main

theorem polar_ae (p : ℝ → Prop) (h : ∀ᵐ x : X3, p ‖x‖) :
    ∀ᵐ t : ℝ, p (Real.exp t) := by
  classical
  let w := fun r => if p r then (0:ℝ) else 1
  have hw : (fun x : X3 => w ‖x‖) =ᵐ[volume] 0 := h.mono fun x hx => ite_eq_left hx
  obtain ⟨ha,hi⟩ := polar3 w
  have he := ha.symm.trans (integral_congr_ae hw)
  rw [Pi.zero_def,integral_zero] at he
  have hpos (t : ℝ) : 0 ≤ 4*Real.pi*(Real.exp t)^3*w (Real.exp t) := by
    unfold w
    split_ifs <;> positivity
  have hz := (integral_eq_zero_iff_of_nonneg hpos (hi ((integrable_zero _ _ _).congr hw.symm))).mp he
  filter_upwards [hz] with t ht
  by_contra hn
  simp only [w,hn,ite_false,Pi.zero_apply,mul_one] at ht
  exact (ne_of_gt (by positivity : 0 < 4*Real.pi*(Real.exp t)^3)) ht

def pair (hr : ℝ → ℝ) (z : X3 × X3) : ℝ :=
  factor hr ‖z.1‖ ‖z.2‖ / ‖z.1-z.2‖^3

theorem pair_energy (hr : ℝ → ℝ) (hm : Measurable hr) (hi : Integrable (pair hr) μ) :
    Integrable (E (ampl hr)) ν ∧ (∫ z, pair hr z ∂μ) = σ * ∫ z, E (ampl hr) z ∂ν := by
  let j := fun r => radial r (factor hr r)
  let J := fun r => ∫ u, j r u
  have hchange : ∀ᵐ x : X3, Integrable (j ‖x‖) volume ∧
      (∫ y : X3, pair hr (x,y)) = J ‖x‖ := by
    filter_upwards [hi.prod_right_ae,volume.ae_ne (0:X3)] with x hx hn
    refine shell_change x hn (factor hr ‖x‖) ?_ ?_ hx
    · unfold factor
      fun_prop
    · intro s hs
      unfold factor
      positivity
  have htrans := polar_ae (fun r => Integrable (j r) volume) (hchange.mono fun _ h => h.1)
  have hfun : ∀ t u, E (ampl hr) (t,u) = Real.exp t ^ 3 * j (Real.exp t) u := by
    intro t u
    rw [← factor_energy]
    unfold j radial
    ring
  have he : ∀ t, (∫ u, E (ampl hr) (t,u)) = Real.exp t ^ 3 * J (Real.exp t) := by
    intro t
    unfold J
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall (hfun t))
  have hnon : ∀ t u, 0 ≤ E (ampl hr) (t,u) := by
    intro t u
    unfold E
    rw [mul_assoc,← sq]
    exact mul_nonneg (K_nonneg _) (sq_nonneg _)
  have hJ : Integrable (fun x : X3 => J ‖x‖) volume :=
    hi.integral_prod_left.congr (hchange.mono fun _ h => h.2)
  have houter : Integrable (fun t => ∫ u, E (ampl hr) (t,u)) volume := by
    refine (((polar3 J).2 hJ).div_const (4*Real.pi)).congr ?_
    filter_upwards with t
    rw [he]
    field_simp
  have hme : Measurable (E (ampl hr)) := by
    unfold E ampl K
    fun_prop
  have hint : Integrable (E (ampl hr)) ν := by
    apply (integrable_prod_iff hme.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [htrans] with t ht
      exact (ht.const_mul (Real.exp t ^ 3)).congr (.of_forall fun u => (hfun t u).symm)
    · refine houter.congr ?_
      filter_upwards with t
      exact integral_congr_ae (.of_forall fun u => (Real.norm_of_nonneg (hnon t u)).symm)
  refine ⟨hint,?_⟩
  rw [integral_prod _ hi,integral_congr_ae (hchange.mono fun _ h => h.2),
    (polar3 J).1,integral_prod _ hint,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [he,σ]
  ring
end Tf086Main
