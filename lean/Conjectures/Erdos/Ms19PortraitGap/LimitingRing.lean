import Conjectures.Erdos.Ms19PortraitGap.Costs
import Conjectures.Erdos.Ms19PortraitGap.Places

/-! The logarithms bounded above up to a paid cost form a valuation
subring. All nonzero rational numbers are units in this ring. -/

noncomputable section

namespace Portrait
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Transfer
open Filter

universe u
variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]

variable {K : Type} [Field K] (U : Ultrafilter (M.Place F)) (ev : K →+* M.ty F)

lemma paid_of_limited {x : M.ty F} (h : Limited (M.height x)) :
    Paid U (M.logAbs x) := by
  rw [height_eq_mean] at h
  exact (Allowance.paid (U := U) (a := M.logAbs x ⊔ 0) ⟨le_sup_right,h⟩).mono le_sup_left

lemma paid_two : Paid U (0 ⊔ M.logAbs (2 : M.ty F)) := by
  have h := M.limited_height_natCast F 2
  rw [Nat.cast_ofNat] at h
  exact Paid.zero.sup (paid_of_limited U h)

def limitingRing : ValuationSubring K := by
  let S : Set K := {x | Paid U (M.logAbs (ev x))}
  refine ValuationSubring.mk (Subring.mk (Subsemiring.mk
    (Submonoid.mk (Subsemigroup.mk S ?prod) ?one) ?sum ?zero) ?negative) ?total
  case one =>
    change Paid U (M.logAbs (ev 1))
    rw [map_one,logAbs_one]
    exact .zero
  case zero =>
    change Paid U (M.logAbs (ev 0))
    rw [map_zero,logAbs_zero]
    exact .zero
  case negative =>
    intro x hx
    change Paid U (M.logAbs (ev (-x)))
    rwa [map_neg,logAbs_neg]
  case prod =>
    intro x y hx hy
    change Paid U (M.logAbs (ev x)) at hx
    change Paid U (M.logAbs (ev y)) at hy
    change Paid U (M.logAbs (ev (x*y)))
    rw [map_mul]
    by_cases h : ev x = 0
    · rw [h,zero_mul,logAbs_zero];exact .zero
    by_cases k : ev y = 0
    · rw [k,mul_zero,logAbs_zero];exact .zero
    rw [M.logAbs_mul h k]
    exact hx.add hy
  case sum =>
    intro x y hx hy
    change Paid U (M.logAbs (ev x)) at hx
    change Paid U (M.logAbs (ev y)) at hy
    change Paid U (M.logAbs (ev (x+y)))
    rw [map_add]
    by_cases h : ev x + ev y = 0
    · rw [h,logAbs_zero];exact .zero
    exact ((hx.sup hy).add (paid_two U)).mono (M.logAbs_add_le h)
  case total =>
    intro x
    change Paid U (M.logAbs (ev x)) ∨ Paid U (M.logAbs (ev x⁻¹))
    rw [map_inv₀,logAbs_inv]
    exact paid_total U _

lemma limiting_residue [CharZero K] :
    CharZero (IsLocalRing.ResidueField (limitingRing U ev)) := by
  apply residue_char_zero
  intro r
  change Paid U (M.logAbs (ev r))
  rw [map_ratCast]
  exact paid_of_limited U (show (r : M.ty F) ∈ M.limitedField F from SubfieldClass.ratCast_mem _ _)

lemma paid_le {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (e : (limitingRing U ev).valuation x ≤ (limitingRing U ev).valuation y) :
    Paid U (M.logAbs (ev x) - M.logAbs (ev y)) := by
  have he : (limitingRing U ev).valuation (x/y) ≤ 1 := by
    rw [map_div₀,div_le_one₀ ((limitingRing U ev).valuation.pos_iff.mpr hy)]
    exact e
  have hd : Paid U (M.logAbs (ev (x/y))) := (limitingRing U ev).mem_of_valuation_le_one _ he
  rwa [map_div₀,M.logAbs_div ((map_ne_zero_iff ev ev.injective).mpr hx)
    ((map_ne_zero_iff ev ev.injective).mpr hy)] at hd

lemma paid_unit {x : K} (hx : (limitingRing U ev).valuation x = 1) :
    Paid U |M.logAbs (ev x)| := by
  have ha : Paid U (M.logAbs (ev x)) := (limitingRing U ev).mem_of_valuation_le_one _ hx.le
  have hb : Paid U (M.logAbs (ev x⁻¹)) :=
    (limitingRing U ev).mem_of_valuation_le_one _ (by rw [map_inv₀,hx,inv_one])
  rw [map_inv₀,logAbs_inv] at hb
  exact ha.sup hb

lemma log_power {x : M.ty F} (hx : x ≠ 0) (n : ℕ) :
    M.logAbs (x^n) = n • M.logAbs x := by
  induction n with
  | zero => rw [pow_zero,logAbs_one,zero_smul]
  | succ n ih => rw [pow_succ,M.logAbs_mul (pow_ne_zero _ hx) hx,ih,succ_nsmul]

lemma penalty_const (x : M.ty F) : penalty (fun _ : Unit => x) ≤ |M.logAbs x| := by
  apply Cost.le_iff.mpr
  intro w
  rw [penalty,Cost.fold_sup_apply]
  exact (Finset.fold_max_le _).mpr ⟨Cost.le_iff.mp (abs_nonneg _) w,
    fun _ _ => Cost.le_iff.mp (M.hit_le_abs_logAbs x) w⟩

end Portrait
end
