import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part006Spec
import Conjectures.Goldbach.OaiDec12A14AlgebraicindependentExpPi.Part012Algebraic

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.Exclude
section

/-! From degree-one separation to exclusion. -/

section

namespace OAI.NumberTheory.Transcendence.Exponential

open Complex Arith ME

theorem transcendental_zpow {K L : Type*} [Field K] [Field L] [Algebra K L] {x : L}
    (hx : Transcendental K x) {m : ℤ} (hm : m ≠ 0) : Transcendental K (x ^ m) := by
  obtain (m|m) := m
  · change (m : ℤ) ≠ 0 at hm
    change Transcendental K (x ^ (m : ℤ))
    rw [zpow_natCast]
    apply hx.pow
    omega
  intro h
  apply hx.pow (Nat.succ_pos m)
  rw [zpow_negSucc] at h
  simpa only [inv_inv] using h.inv

lemma excludes_mixed {x : ℂ} (hx : ∀ α : qbar, Separated (x * exp α)) (σ : Scale) (β : qbar)
    {m : ℤ} (hm : m ≠ 0) : Transcendental σ.S (σ.ι (x ^ m * exp β)) := by
  have eq : exp β = exp (β / m : qbar) ^ m := by
    rw [← exp_int_mul]
    congr 1
    push_cast
    field_simp
  rw [eq, ← mul_zpow, map_zpow₀]
  exact transcendental_zpow (σ.transcendental_of_sep (hx _)) hm

theorem BasicExclusion.assemblyStep (te : TateSeparation) (ex : ExpSeparation) :
    BasicExclusion := by
  intro σ β hβ m
  by_cases hm : m = 0
  · rw [hm, zpow_zero, div_one]
    exact σ.transcendental_of_sep (ex β hβ)
  rw [div_eq_mul_inv, mul_comm, ← zpow_neg]
  exact excludes_mixed te σ β (neg_ne_zero.mpr hm)

end OAI.NumberTheory.Transcendence.Exponential

end
end
