import Conjectures.Goldbach.Anon13Positive.LocalSmall
import Conjectures.Goldbach.Anon13Positive.DifferentialDrop
import Conjectures.Goldbach.Anon13Zeros.Rigidity

noncomputable section
namespace APos
open Anon13Zeros
open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Transfer
open OAI.NumberTheory.Vojta.Geometry (dlog)
open Module IntermediateField

section
variable {context : Type 1} {model : ManySortedModel context} [model.Basic]
variable {fam : Fam context} [∀ ctx, Field (fam ctx)] [∀ ctx, NumberField (fam ctx)]
variable [model.NumberFieldTheory fam] {scale : model.R}

/- The denominator chart has small mean penalty and unit determinant.
The numerator chart pays no penalty at the place in question. -/
set_option maxHeartbeats 1200000 in
theorem log_coordinate (jac : NumberFieldJacobianBound model fam)
    (hdegree : ∃ degree : ℕ, model.degree fam ≤ degree)
    (hu : Unlimited scale) (hd : Minor scale (model.disc fam))
    (v : model.Place fam) (hv : v.step = 0) {B : ℕ}
    (heval : ∀ a : model.Cost fam, 0 ≤ a → a v ≤ B * model.mean a)
    {field : Type} [Field field] [CharZero field] [Algebra.EssFiniteType ℚ field]
    (ev : field →+* model.ty fam) (hmod : ∀ val, Modest scale (model.height (ev val)))
    {indices : Type} [Fintype indices] [DecidableEq indices]
    (basis : Basis indices field Ω[field⁄ℚ]) (terms : indices → field)
    (ht : ∀ idx, terms idx ≠ 0 ∧ Minor scale (model.mean (model.hit (ev (terms idx)))) ∧
      dlog ℚ (terms idx) = basis idx) (idx : indices) {val : field} (hval : val ≠ 0) :
    Minor scale (model.logAbs (ev (basis.coord idx (dlog ℚ val))) v) := by
  by_cases hz : basis.coord idx (dlog ℚ val) = 0
  · rw [hz,map_zero,model.logAbs_zero,Cost.zero_apply]
    exact Minor.zero hu.nonneg
  let charts : Bool → indices → field := fun flag =>
    if flag then Function.update terms idx val else terms
  let det := fun flag => basis.det (fun pos => dlog ℚ (charts flag pos))
  have hdet : det false = 1 := by
    have he (pos) : dlog ℚ (charts false pos) = basis pos := (ht pos).2.2
    unfold det
    rw [funext he, Basis.det_self]
  have hdet' : det true = basis.coord idx (dlog ℚ val) := by
    have he (pos) : dlog ℚ (charts true pos) = Function.update (⇑basis) idx (dlog ℚ val) pos := by
      by_cases hpos : pos = idx
      · simp [hpos,charts]
      · simp only [charts, ite_true, Function.update_of_ne hpos, (ht pos).2.2]
    unfold det
    rw [funext he, coord_det]
  have hcharts (flag pos) : charts flag pos ≠ 0 := by
    cases flag
    · exact (ht pos).1
    · by_cases hpos : pos = idx
      · simpa [charts,hpos] using hval
      · simpa [charts,hpos] using (ht pos).1
  have hg := jac hdegree scale hu ev hmod basis charts hcharts
    det (fun _ => rfl) (by rintro (_ | _); exact hdet ▸ one_ne_zero; rw [hdet']; exact hz)
  let f := fun flag pos => ev (charts flag pos)
  let g := gain (ev ∘ det) f
  have hgain : Minor scale (model.mean g) := by
    simpa only [sub_add_cancel] using hg.add hd
  have hnon : 0 ≤ g + penalty (f false) := by
    apply Cost.le_iff.mpr
    intro w
    rw [Cost.zero_apply,Cost.plus_apply]
    have hle : model.logAbs (ev (det false)) w - penalty (f false) w ≤ g w :=
      le_gain (ev ∘ det) f w false
    rw [hdet,map_one,model.logAbs_one,Cost.zero_apply] at hle
    exact sub_le_iff_le_add.mp hle
  have hmean : Minor scale (model.mean (g + penalty (f false))) := by
    rw [model.mean_add]
    exact hgain.add (penalty_minor hu _ fun i => (ht i).2.1)
  rw [← hdet']
  apply (eval_minor heval hnon hmean).of_le
  have hle : model.logAbs (ev (det true)) v - penalty (f true) v ≤ g v :=
    le_gain (ev ∘ det) f v true
  rw [Cost.plus_apply]
  have hp := Cost.le_iff.mp (penalty_nonneg (f false)) v
  rw [Cost.zero_apply] at hp
  exact (sub_le_iff_le_add.mp hle).trans
    (add_le_add le_rfl ((penalty_le_step _ v).trans (hv.le.trans hp)))

end

open OAI.NumberTheory.EffectiveVojta.Product (Context F)

set_option maxHeartbeats 2400000 in
theorem modelBound {M : ManySortedModel Context} [M.Basic] [M.NumberFieldTheory F]
    (jac : NumberFieldJacobianBound M F)
    (m B : ℕ) (hm : 0 < m) (H : M.R) (hu : Unlimited H)
    (hd : M.degree F ≤ B) (hdisc : M.disc F ≤ B)
    (x : Fin m → M.ty F) (hone : x ⟨0, hm⟩ = 1)
    (hx : ∀ i, x i ≠ 0 ∧ M.mean (M.hit (x i)) ≤ B ∧ M.height (x i) ≤ B * H)
    (hsep : ∀ i j, i ≠ j → H ≤ B * M.height (x i / x j))
    (v : M.Place F) (hv : v.step = 0)
    (heval : ∀ a : M.Cost F, 0 ≤ a → a v ≤ B * M.mean a)
    (hsmall : (∑ i, x i) = 0 ∨ H + B * M.logAbs (∑ i, x i) v ≤ 0) : False := by
  classical
  let field := IntermediateField.adjoin ℚ (Set.range x)
  let ev : field →+* M.ty F := field.val.toRingHom
  let vec : Fin m → field := fun idx =>
    ⟨x idx, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self idx)⟩
  have hgen : IntermediateField.adjoin ℚ (Set.range vec) = ⊤ := by
    apply field.lift_injective
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  let first : Fin m := ⟨0,hm⟩
  have hfirst : vec first = 1 := ev.injective (hone.trans (map_one ev).symm)
  have hnz (i) : vec i ≠ 0 := fun h => (hx i).1
    (show ev (vec i) = 0 by rw [h,map_zero])
  let ambient := M.modestField F hu
  let ambient' : IntermediateField ℚ (M.ty F) := ambient.toIntermediateField fun rat =>
    show (rat : M.ty F) ∈ ambient from map_ratCast ambient.subtype rat ▸ (rat : ambient).property
  have hsub : field ≤ ambient' := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨pos,rfl⟩
    exact (show Modest H (M.height (x pos)) from
      ⟨B, by rw [abs_of_nonneg (M.height_nonneg _)]; exact (hx pos).2.2⟩)
  have hmod (val : field) : Modest H (M.height (ev val)) := hsub val.property
  let small := (M.smallField F hu).comap ev
  let constants : IntermediateField ℚ field := small.toIntermediateField fun rat =>
    show (rat : field) ∈ small from map_ratCast small.subtype rat ▸ (rat : small).property
  let good := fun val => Minor H (M.mean (M.hit (ev val)))
  let tiny := fun val => LocalSmall H v (ev val)
  have hc (val : field) (h : val ∈ constants) : Little H (M.height (ev val)) := h
  have hconst (val : field) (h : val ∈ constants) : good val := by
    have hle := M.mean_mono (M.hit_le_abs_logAbs (ev val))
    rw [M.mean_abs_logAbs, two_mul] at hle
    exact ((hc val h).minor.add (hc val h).minor).of_le hle
  have hmB := ((Limited.natCast B).little hu).minor
  have hgood (i) : good (vec i) := hmB.of_le (hx i).2.1
  have halg (i) (hi : i ≠ first) : ¬ IsAlgebraic constants (vec i) := by
    intro h
    have hlt := (small_algebraic ev hu hmod constants hc h).minor.lt hu.pos B
    have hle := hsep i first hi
    rw [show x first = 1 from hone, div_one] at hle
    exact not_lt_of_ge hle hlt
  have hs : tiny (∑ i, vec i) := by
    unfold tiny
    rw [map_sum]
    refine hsmall.imp_right ?_
    intro hmin hneg
    change Minor H (-M.logAbs (∑ i, x i) v) at hneg
    have := hneg.lt hu.pos B
    linarith
  refine differential_drop vec first hfirst hgen constants good tiny hconst hgood halg ?_ ?_ ?_ ?_ hs
  · unfold tiny
    rw [map_one]
    exact local_one hu _
  · intro a b ha hb
    unfold tiny
    rw [map_sub]
    exact local_sub hu heval ha hb
  · intro a ha b hb
    unfold tiny
    rw [map_mul]
    exact local_mul (minor_log heval (hc a ha)) hb
  · intro indices _ _ basis terms ht idx
    refine ⟨fun pos => minor_coordinate jac ⟨B,hd⟩ hu (hmB.of_le hdisc) ev hmod basis terms ht idx
      (hnz pos) (hgood pos),?_⟩
    intro val h
    by_cases hz : val = 0
    · rw [hz,mul_zero]
      exact hz ▸ h
    unfold tiny
    rw [map_mul]
    exact local_mul (log_coordinate jac ⟨B,hd⟩ hu (hmB.of_le hdisc) v hv heval ev hmod
      basis terms ht idx hz) h

end APos
