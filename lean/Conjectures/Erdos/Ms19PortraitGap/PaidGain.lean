import Conjectures.Erdos.Ms19PortraitGap.LimitingRing

/-! Translate a divisor inequality back into an estimate on costs,
including the penalty of a unit logarithmic chart. -/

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

lemma paid_slope {c P j : K} {s k : ℕ} (hc : c ≠ 0) (hP : P ≠ 0) (hj : j ≠ 0)
    (h : (limitingRing U ev).valuation P ^ 2 * max ((limitingRing U ev).valuation c) 1 ^ s ≤ (limitingRing U ev).valuation j ^ k) :
    Paid U (2 • M.logAbs (ev P) + s • (M.logAbs (ev c) ⊔ 0) - k • M.logAbs (ev j)) := by
  have hc' := (map_ne_zero_iff ev ev.injective).mpr hc
  have hP' := (map_ne_zero_iff ev ev.injective).mpr hP
  have hj' := (map_ne_zero_iff ev ev.injective).mpr hj
  have h₁ : (limitingRing U ev).valuation (P^2*c^s) ≤ (limitingRing U ev).valuation (j^k) := by
    rw [map_mul,map_pow,map_pow,map_pow]
    exact (mul_le_mul_right (pow_le_pow_left₀ zero_le (le_max_left _ _) _) _).trans h
  have h₂ : (limitingRing U ev).valuation (P^2) ≤ (limitingRing U ev).valuation (j^k) := by
    rw [map_pow,map_pow]
    exact (le_mul_of_one_le_right zero_le (one_le_pow₀ (le_max_right _ _))).trans h
  have a := paid_le U ev (mul_ne_zero (pow_ne_zero _ hP) (pow_ne_zero _ hc))
    (pow_ne_zero _ hj) h₁
  have b := paid_le U ev (pow_ne_zero _ hP) (pow_ne_zero _ hj) h₂
  rw [map_mul,map_pow,map_pow,map_pow,M.logAbs_mul (pow_ne_zero _ hP') (pow_ne_zero _ hc'),
    log_power hP',log_power hc',log_power hj'] at a
  rw [map_pow,map_pow,log_power hP',log_power hj'] at b
  apply (a.sup b).mono
  refine Cost.le_iff.mpr fun w => ?_
  simp only [Cost.sup_apply,Cost.sub_apply,Cost.plus_apply,Cost.nsmul_apply,Cost.zero_apply]
  rcases le_total 0 (M.logAbs (ev c) w) with he|he
  · rw [sup_eq_left.mpr he];exact le_sup_left
  · rw [sup_eq_right.mpr he,mul_zero,add_zero];exact le_sup_right

lemma paid_gain {A : Type} [Fintype A] [Nonempty A] (f J : A → K)
    (a : A) (ha : (limitingRing U ev).valuation (f a) = 1) :
    Paid U (M.logAbs (ev (J a)) - gain (ev ∘ J) (fun i (_ : Unit) => ev (f i))) := by
  apply ((paid_unit U ev ha).mono (penalty_const _)).mono
  apply sub_le_comm.mp
  refine Cost.le_iff.mpr fun w => ?_
  rw [Cost.sub_apply]
  exact le_gain (ev ∘ J) (fun i (_ : Unit) => ev (f i)) w a

lemma Paid.join_gain {x y z : M.Cost F} {k : ℕ} {U : Ultrafilter (M.Place F)}
    (h : Paid U (x - k • y)) (g : Paid U (y-z)) : Paid U (x - k • z) := by
  have e := h.add (g.nsmul k)
  rw [smul_sub,sub_add_sub_cancel] at e
  exact e

end Portrait
end
