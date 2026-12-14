import Conjectures.Goldbach.Anon13Zeros.Differentials
import Conjectures.Goldbach.Anon13Zeros.ModelHeight

noncomputable section

namespace Anon13Zeros

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Transfer
open OAI.NumberTheory.Vojta.Geometry (dlog)
open Module IntermediateField

variable {context : Type 1} {model : ManySortedModel context} [model.Basic]
variable {fam : Fam context} [∀ ctx, Field (fam ctx)] [∀ ctx, NumberField (fam ctx)]
variable [model.NumberFieldTheory fam] {scale : model.R}

set_option maxHeartbeats 800000 in
theorem minor_coordinate (jac : NumberFieldJacobianBound model fam)
    (hdegree : ∃ degree : ℕ, model.degree fam ≤ degree)
    (hu : Unlimited scale) (hd : Minor scale (model.disc fam))
    {field : Type} [Field field] [CharZero field] [Algebra.EssFiniteType ℚ field]
    (ev : field →+* model.ty fam) (hmod : ∀ val, Modest scale (model.height (ev val)))
    {indices : Type} [Fintype indices] [DecidableEq indices]
    (basis : Basis indices field Ω[field⁄ℚ]) (terms : indices → field)
    (ht : ∀ idx, terms idx ≠ 0 ∧ Minor scale (model.mean (model.hit (ev (terms idx)))) ∧
      dlog ℚ (terms idx) = basis idx) (idx : indices) {val : field} (hv : val ≠ 0)
    (hval : Minor scale (model.mean (model.hit (ev val)))) :
    Little scale (model.height (ev (basis.coord idx (dlog ℚ val)))) := by
  by_cases hz : basis.coord idx (dlog ℚ val) = 0
  · rw [hz, map_zero, model.height_zero]
    exact (Limited.one.little hu).of_le le_rfl zero_le_one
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
  have hcharts (flag pos) : charts flag pos ≠ 0 ∧
      Minor scale (model.mean (model.hit (ev (charts flag pos)))) := by
    cases flag
    · exact ⟨(ht pos).1,(ht pos).2.1⟩
    · by_cases hpos : pos = idx
      · simpa [charts,hpos] using And.intro hv hval
      · simpa [charts,hpos] using And.intro (ht pos).1 (ht pos).2.1
  have hgain := jac hdegree scale hu ev hmod basis charts (fun flag pos => (hcharts flag pos).1)
    det (fun _ => rfl) (by rintro (_ | _); exact hdet ▸ one_ne_zero; rw [hdet']; exact hz)
  rw [← hdet']
  exact two_charts hu hd (fun flag pos => ev (charts flag pos))
    (fun flag pos => (hcharts flag pos).2) (ev ∘ det) (by simp [hdet]) hgain

set_option maxHeartbeats 1400000 in
theorem negligible_height (jac : NumberFieldJacobianBound model fam)
    (hdegree : ∃ degree : ℕ, model.degree fam ≤ degree)
    (hu : Unlimited scale) (hd : Minor scale (model.disc fam))
    {arity : ℕ} (values : Fin arity → model.ty fam) (hmin : Minimal values)
    (hh : ∀ idx, model.height (values idx) ≤ scale)
    (hhit : ∀ idx, Minor scale (model.mean (model.hit (values idx)))) :
    ∀ idx, Little scale (model.height (values idx)) := by
  classical
  let field := IntermediateField.adjoin ℚ (Set.range values)
  let ev : field →+* model.ty fam := field.val.toRingHom
  let vec : Fin arity → field := fun idx =>
    ⟨values idx, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self idx)⟩
  have hgen : IntermediateField.adjoin ℚ (Set.range vec) = ⊤ := by
    apply field.lift_injective
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  obtain ⟨ha,⟨idx,hidx⟩,hnz,hsum,hproper⟩ := hmin
  have hvec : Minimal vec := by
    refine ⟨ha,⟨idx,ev.injective (hidx.trans (map_one ev).symm)⟩,?_,?_,?_⟩
    · intro pos he
      exact hnz pos (show ev (vec pos) = 0 by rw [he,map_zero])
    · apply ev.injective
      rw [map_sum,map_zero]
      exact hsum
    · intro part hpart hne hz
      have := congrArg ev hz
      rw [map_sum,map_zero] at this
      exact hproper part hpart hne this
  let ambient := model.modestField fam hu
  let ambient' : IntermediateField ℚ (model.ty fam) := ambient.toIntermediateField fun rat =>
    show (rat : model.ty fam) ∈ ambient from map_ratCast ambient.subtype rat ▸ (rat : ambient).property
  have hsub : field ≤ ambient' := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨pos,rfl⟩
    exact (Modest.self hu.nonneg).of_le (model.height_nonneg _) (hh pos)
  have hmod (val : field) : Modest scale (model.height (ev val)) := hsub val.property
  let small := (model.smallField fam hu).comap ev
  let constants : IntermediateField ℚ field := small.toIntermediateField fun rat =>
    show (rat : field) ∈ small from map_ratCast small.subtype rat ▸ (rat : small).property
  let good := fun val => Minor scale (model.mean (model.hit (ev val)))
  have hc (val : field) (hv : val ∈ constants) : Little scale (model.height (ev val)) := hv
  have hsmall (val : field) (hv : val ∈ constants) : good val := by
    have hle := model.mean_mono (model.hit_le_abs_logAbs (ev val))
    rw [model.mean_abs_logAbs, two_mul] at hle
    exact ((hc val hv).minor.add (hc val hv).minor).of_le hle
  have halg := differential_rigidity hvec hgen constants good hsmall hhit
    (fun basis terms ht item pos => minor_coordinate jac hdegree hu hd ev hmod basis terms ht item
      (hvec.2.2.1 pos) (hhit pos))
  exact fun pos => small_algebraic ev hu hmod constants hc (halg pos)

theorem no_unbounded_sum (jac : NumberFieldJacobianBound model fam)
    (hdegree : ∃ degree : ℕ, model.degree fam ≤ degree)
    {arity : ℕ} (values : Fin arity → model.ty fam) (hmin : Minimal values)
    (budget : model.Cost fam) (hq : 0 ≤ budget) (hits : ∀ idx, model.hit (values idx) ≤ budget)
    (failure : ∀ count : ℕ, (count : model.R) * (model.disc fam + model.mean budget + 1) <
      ∑ idx, model.height (values idx)) : False := by
  let total := ∑ idx, model.height (values idx)
  have hd := model.disc_nonneg (K := fam)
  have hb := model.mean_nonneg hq
  have hu : Unlimited total := fun count =>
    lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg count) (by linarith only [hd,hb]))
      (failure count)
  have hminor : Minor total (model.disc fam + model.mean budget + 1) := fun count => (failure count).le
  have hall := negligible_height jac hdegree hu (hminor.of_le (by linarith only [hb])) values hmin
    (fun idx => Finset.single_le_sum (f := fun pos => model.height (values pos))
      (fun _ _ => model.height_nonneg _) (Finset.mem_univ idx))
    (fun idx => hminor.of_le ((model.mean_mono (hits idx)).trans (by linarith only [hd])))
  have ht : Little total total := Little.sum hu.nonneg fun idx _ => hall idx
  have hlt := ht.lt hu.pos 1
  rw [Nat.cast_one, one_mul, abs_of_pos hu.pos] at hlt
  exact lt_irrefl _ hlt

end Anon13Zeros
