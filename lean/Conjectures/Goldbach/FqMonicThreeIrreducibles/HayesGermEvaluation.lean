import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Algebra.Polynomial.Roots

namespace GoldbachDesk.Hayes
open Filter Polynomial
variable {Ω : Type*} [Field Ω]

abbrev curveGerm (Ω : Type*) := Germ (cofinite : Filter Ω) Ω

theorem ratDenomGood (r : RatFunc Ω) :
    ∀ᶠ x in (cofinite : Filter Ω), r.denom.eval₂ (RingHom.id Ω) x ≠ 0 := by
  simpa only [eval₂_id] using eventually_eval_ne_zero_cofinite (RatFunc.denom_ne_zero r)

noncomputable def ratCurveGerm (Ω : Type*) [Field Ω] : RatFunc Ω →+* curveGerm Ω where
  toFun r := Germ.ofFun (fun x => RatFunc.eval (RingHom.id Ω) x r)
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall (fun x => RatFunc.eval_one _ x))
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall (fun x => RatFunc.eval_zero _ x))
  map_mul' r s := by
    apply Germ.coe_eq.mpr
    filter_upwards [ratDenomGood r, ratDenomGood s] with x hr hs
    exact RatFunc.eval_mul _ x hr hs
  map_add' r s := by
    apply Germ.coe_eq.mpr
    filter_upwards [ratDenomGood r, ratDenomGood s] with x hr hs
    exact RatFunc.eval_add _ x hr hs

theorem ratCurveGermX : ratCurveGerm Ω RatFunc.X = Germ.ofFun (fun x : Ω => x) :=
  Germ.coe_eq.mpr (Eventually.of_forall (fun x => RatFunc.eval_X _ x))

theorem ratCurveGermC (a : Ω) :
    ratCurveGerm Ω (RatFunc.C a) = Germ.ofFun (fun _ : Ω => a) :=
  Germ.coe_eq.mpr (Eventually.of_forall (fun x => RatFunc.eval_C _ x))

theorem germRepresent {α R : Type*} (f : Filter α) (v : Germ f R) :
    ∃ r : α → R, (Germ.ofFun r : Germ f R) = v :=
  Germ.inductionOn v (fun r => ⟨r,rfl⟩)

theorem germUnitNonzero {α : Type*} (F : Filter α) (u : α → Ω)
    (h : IsUnit (Germ.ofFun u : Germ F Ω)) : ∀ᶠ x in F, u x ≠ 0 := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨f,rfl⟩ := germRepresent F v
  have he : ∀ᶠ x in F, u x*f x = 1 := Germ.coe_eq.mp hv
  filter_upwards [he] with x hx
  exact left_ne_zero_of_mul_eq_one hx

end GoldbachDesk.Hayes
