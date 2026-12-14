import Mathlib
import Conjectures.Erdos.Ms19VojtaProductCount.NumberFieldJacobianBound

noncomputable section

namespace Anon13Zeros

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel
open OAI.NumberTheory.EffectiveVojta.Transfer

variable {context : Type 1} {model : ManySortedModel context} [model.Basic]
variable {fam : Fam context} [∀ ctx, Field (fam ctx)] [∀ ctx, NumberField (fam ctx)]
variable [model.NumberFieldTheory fam] {scale : model.R}

theorem model_power (val : model.ty fam) (count : ℕ) :
    model.height (val ^ count) = count * model.height val := by
  by_cases hz : val = 0
  · subst val
    cases count <;> simp
  have hlog : model.logAbs (val ^ count) = count • model.logAbs val := by
    induction count with
    | zero => simp
    | succ count ih => rw [pow_succ, model.logAbs_mul (pow_ne_zero _ hz) hz, ih, succ_nsmul]
  have habs : |model.logAbs (val ^ count)| = count • |model.logAbs val| := by
    rw [hlog]
    apply Cost.ext
    intro place
    rw [Cost.abs_apply, Cost.nsmul_apply, Cost.nsmul_apply, Cost.abs_apply, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_left_cancel₀ (two_ne_zero' model.R)
  rw [← model.mean_abs_logAbs, habs, model.mean_nsmul, model.mean_abs_logAbs, mul_left_comm]

theorem model_sum {indices : Type} (vals : indices → model.ty fam) (items : Finset indices) :
    model.height (∑ idx ∈ items, vals idx) ≤ ∑ idx ∈ items, (1 + model.height (vals idx)) := by
  classical
  induction items using Finset.induction_on with
  | empty => simp
  | @insert idx items hidx ih =>
    rw [Finset.sum_insert hidx, Finset.sum_insert hidx]
    exact (model.height_add_le ..).trans (by
      linarith only [ih, model.log_le_sub_one_of_pos zero_lt_two])

set_option maxHeartbeats 900000 in
theorem small_algebraic {field : Type} [Field field] [CharZero field]
    (ev : field →+* model.ty fam) (hu : Unlimited scale)
    (hmod : ∀ val, Modest scale (model.height (ev val)))
    (constants : IntermediateField ℚ field)
    (hc : ∀ val ∈ constants, Little scale (model.height (ev val)))
    {val : field} (halg : IsAlgebraic constants val) : Little scale (model.height (ev val)) := by
  classical
  let ext := IntermediateField.adjoin constants ({val} : Set field)
  let : FiniteDimensional constants ext := IntermediateField.adjoin.finiteDimensional halg.isIntegral
  let basis := Module.Basis.ofVectorSpace constants ext
  let := FiniteDimensional.fintypeBasisIndex basis
  let cost := fun idx => 1 + model.height (ev (basis idx : field))
  have hcost : Modest scale (∑ idx, cost idx) :=
    Modest.sum fun idx _ => (Limited.one.modest hu).add (hmod _)
  obtain ⟨cap,hcap⟩ := hcost
  have hbound (elem : ext) : model.height (ev (elem : field)) ≤ ((cap : model.R)+1)*scale := by
    let coeff := fun idx => basis.repr elem idx
    let summand := fun idx => ev (coeff idx : field) * ev (basis idx : field)
    have he : (∑ idx, summand idx) = ev (elem : field) := by
      have hrepr := congrArg (fun vec : ext => ev (ext.val vec)) (basis.sum_repr elem)
      rw [map_sum, map_sum] at hrepr
      have he (scalar : constants) : ext.val (algebraMap constants ext scalar) = (scalar : field) := rfl
      simp only [Algebra.smul_def, map_mul, he] at hrepr
      exact hrepr
    have hsmall : Little scale (∑ idx, model.height (ev (coeff idx : field))) :=
      Little.sum hu.nonneg fun idx _ => hc _ (coeff idx).property
    have hle := hsmall.minor 1
    rw [Nat.cast_one, one_mul] at hle
    rw [← he, add_mul, one_mul]
    apply (model_sum summand Finset.univ).trans
    calc
      _ ≤ ∑ idx, (cost idx + model.height (ev (coeff idx : field))) := by
        refine Finset.sum_le_sum fun idx _ => ?_
        dsimp only [summand,cost]
        linarith only [model.height_mul_le (ev (coeff idx : field)) (ev (basis idx : field))]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add ((le_abs_self _).trans hcap) hle
  intro count
  rw [abs_of_nonneg (model.height_nonneg _)]
  let root : ext := ⟨val, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have hp := hbound (root ^ ((cap+1)*count))
  change model.height (ev (val ^ ((cap+1)*count))) ≤ _ at hp
  rw [map_pow, model_power, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc] at hp
  exact le_of_mul_le_mul_left hp (by positivity)

theorem penalty_minor {indices : Type} [Fintype indices] (hu : Unlimited scale)
    (terms : indices → model.ty fam) (hh : ∀ idx, Minor scale (model.mean (model.hit (terms idx)))) :
    Minor scale (model.mean (penalty terms)) := by
  have hle : penalty terms ≤ ∑ idx, model.hit (terms idx) := by
    apply Cost.le_iff.mpr
    intro place
    rw [penalty, Cost.fold_sup_apply]
    refine (Finset.fold_max_le _).mpr ⟨Cost.le_iff.mp (Finset.sum_nonneg
      (fun idx _ => model.hit_nonneg (terms idx))) place, ?_⟩
    intro idx hidx
    exact Cost.le_iff.mp (Finset.single_le_sum (f := fun pos => model.hit (terms pos))
      (fun pos _ => model.hit_nonneg _) hidx) place
  have hmean := model.mean_mono hle
  rw [model.mean_sum] at hmean
  exact (Minor.sum hu.nonneg (fun idx _ => hh idx)).of_le hmean

theorem two_charts (hu : Unlimited scale) (hd : Minor scale (model.disc fam))
    {indices : Type} [Fintype indices] (terms : Bool → indices → model.ty fam)
    (hh : ∀ flag idx, Minor scale (model.mean (model.hit (terms flag idx))))
    (det : Bool → model.ty fam) (hone : det false = 1)
    (hg : Minor scale (model.mean (gain det terms) - model.disc fam)) :
    Little scale (model.height (det true)) := by
  have hgain : Minor scale (model.mean (gain det terms)) := by
    simpa only [sub_add_cancel] using hg.add hd
  have hle (flag : Bool) : model.logAbs (det flag) ≤ gain det terms + penalty (terms flag) := by
    rw [← sub_le_iff_le_add]
    exact Cost.le_iff.mpr fun place => by
      rw [Cost.sub_apply]
      exact le_gain det terms place flag
  have htop : model.logAbs (det true) ⊔ 0 ≤
      gain det terms + penalty (terms true) + penalty (terms false) := by
    refine sup_le ((hle true).trans (le_add_of_nonneg_right (penalty_nonneg _))) ?_
    have hl := hle false
    rw [hone, model.logAbs_one] at hl
    exact hl.trans (add_le_add (le_add_of_nonneg_right (penalty_nonneg _)) le_rfl)
  have hmean := model.mean_mono htop
  rw [← model.height_eq_mean, model.mean_add, model.mean_add] at hmean
  exact (((hgain.add (penalty_minor hu _ (hh true))).add (penalty_minor hu _ (hh false))).of_le
    hmean).little (model.height_nonneg _)

end Anon13Zeros
