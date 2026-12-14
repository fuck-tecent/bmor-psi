import Conjectures.Erdos.Ms19PortraitGap.LimitingRing
import Mathlib.RingTheory.Valuation.Algebraic

/-! Height consequences of the same local-to-global argument.
We need no height axioms for algebraic roots or preperiodic points. -/

noncomputable section

namespace Portrait
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Transfer
open Filter

universe u
variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]


variable {K : Type} [Field K] [CharZero K] (ev : K →+* M.ty F) {c z : K}

theorem height_transcendental (hh : Unlimited (M.height (ev c))) :
    Transcendental ℚ c := by
  intro hc
  rw [height_eq_mean] at hh
  suffices ∀ U, Paid U (M.logAbs (ev c) ⊔ 0) by
    obtain ⟨d,hd⟩ := mean_bound _ this
    exact (hh d).not_ge hd
  intro U
  let O := limitingRing U ev
  obtain ⟨n,r,hn,_,e⟩ := O.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic hc
  have hr : algebraMap ℚ K r ∈ O := by
    change Paid U (M.logAbs (ev (r : K)))
    rw [map_ratCast]
    exact paid_of_limited U (show (r : M.ty F) ∈ M.limitedField F from
      SubfieldClass.ratCast_mem _ _)
  have le : O.valuation c ≤ 1 := by
    by_contra! h
    exact (one_lt_pow₀ h hn.ne').not_ge (e.le.trans ((O.valuation_le_one_iff _).mpr hr))
  have ha : Paid U (M.logAbs (ev c)) := O.mem_of_valuation_le_one _ le
  exact ha.sup Paid.zero

omit [CharZero K] in
lemma height_point_bound (hc : c ≠ 0) (h : Bounded c z) :
    ∃ d : ℕ, M.height (ev z) - M.height (ev c) ≤ d := by
  rw [height_eq_mean,height_eq_mean,← mean_sub]
  apply mean_bound
  intro U
  let O := limitingRing U ev
  rcases le_or_gt (O.valuation z) 1 with hz|hz
  · have ha : Paid U (M.logAbs (ev z)) := O.mem_of_valuation_le_one _ hz
    exact (ha.sup Paid.zero).mono (sub_le_self _ le_sup_right)
  have hn := O.valuation.ne_zero_iff.mp (zero_lt_one.trans hz).ne'
  have hzc : O.valuation z ≤ O.valuation c :=
    (lt_self_pow₀ hz (by decide : 1 < 2)).le.trans ((radius O.valuation h).resolve_left hz.not_ge)
  apply ((paid_le U ev hn hc hzc).sup Paid.zero).mono
  apply sub_le_iff_le_add.mpr
  apply sup_le
  · exact sub_le_iff_le_add.mp ((sub_le_sub_left le_sup_left _).trans le_sup_left)
  exact add_nonneg le_sup_right le_sup_right

omit [CharZero K] in
theorem modest_point (hh : Unlimited (M.height (ev c))) (h : Bounded c z) :
    Modest (M.height (ev c)) (M.height (ev z)) := by
  have hc : c ≠ 0 := by
    rintro rfl
    rw [map_zero,M.height_zero] at hh
    exact (lt_irrefl _ hh.pos)
  obtain ⟨d,hd⟩ := height_point_bound ev hc h
  refine ⟨2,?_⟩
  rw [abs_of_nonneg (M.height_nonneg _),Nat.cast_ofNat]
  linarith only [hd,hh d]

end Portrait
end
