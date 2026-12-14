import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaJacobianDetDegree.Geometry_Jacobian_IntegerCriterion

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian

open MvPolynomial Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.Jacobian (clearedJacobian)

 


















def IntegerJacobianEstimate (t : ℕ) : Prop :=
  ∀ {I A : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A] [Nonempty A]
    (n c H : ℝ), 10 ≤ n → 1 ≤ c → exp^[t] (n+c) ≤ H →
    Fintype.card I ≤ n → Fintype.card A ≤ n →
  ∀ (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ),
    Z.totalDegree ≤ n → (∀ a i, (N a i).totalDegree ≤ n) →
    (∀ m, |((Z.coeff m : ℤ) : ℝ)| ≤ exp (H / exp^[t] (n+c))) →
    (∀ a i m, |(((N a i).coeff m : ℤ) : ℝ)| ≤ exp (H / exp^[t] (n+c))) →
  ∀ (x : I → ℤ) (y : A → I → ℤ),
    (∀ i, |(x i : ℝ)| ≤ exp H) →
    (∀ a i, |(y a i : ℝ)| ≤ exp H) →
    (∀ a i, y a i ≠ 0) →
    eval x Z ≠ 0 →
    (∀ a, eval x (clearedJacobian Z (N a)) ≠ 0) →
    (∀ a i, eval x (N a i) = eval x Z * y a i) →
    (∀ p : MvPolynomial I ℤ, p ≠ 0 → p.totalDegree ≤ exp^[t] n →
      (∀ m, |((p.coeff m : ℤ) : ℝ)| ≤ exp (H/c)) → eval x p ≠ 0) →
  ∀ chart : Place ℚ → A,
    Gauge.mean (fun v : Place ℚ =>
      log (v.abv (eval x (clearedJacobian Z (N (chart v))))) -
      Gauge.arch v (∑ i, log |(y (chart v) i : ℝ)|)) ≤ H/n

 

def IntegerJacobianBound : Prop := IntegerJacobianEstimate 100


private lemma exp_iterate_mono : Monotone fun t : ℕ => exp^[t] :=
  Function.monotone_iterate_of_id_le fun x =>
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)

theorem integerJacobianEstimate_of_le {t t' : ℕ} (ht : t ≤ t')
    (est : IntegerJacobianEstimate t) : IntegerJacobianEstimate t' := by
  intro I A _ _ _ _ _ n c H hn hc hH hi ha Z N hZd hNd hZc hNc x y hx hy hy0 hZ hJ hRel avoid chart
  have he : exp^[t] (n + c) ≤ exp^[t'] (n + c) := exp_iterate_mono ht _
  have hp : 0 < exp^[t] (n + c) :=
    (show 0 < n + c by linarith).trans_le (exp_iterate_mono (Nat.zero_le t) _)
  have hH0 : 0 ≤ H := hp.le.trans (he.trans hH)
  have hcoeff : exp (H / exp^[t'] (n + c)) ≤ exp (H / exp^[t] (n + c)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hH0 hp he)
  refine est n c H hn hc (he.trans hH) hi ha Z N hZd hNd
    (fun m => (hZc m).trans hcoeff) (fun a i m => (hNc a i m).trans hcoeff)
    x y hx hy hy0 hZ hJ hRel ?_ chart
  intro p p0 degree coeff
  exact avoid p p0 (degree.trans (exp_iterate_mono ht n)) coeff

end OAI.NumberTheory.EffectiveVojta.Jacobian
