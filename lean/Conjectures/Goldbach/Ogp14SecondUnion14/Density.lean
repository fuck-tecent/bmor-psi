import Conjectures.Goldbach.Ogp14SecondUnion14.Fields
import Conjectures.Goldbach.Ogp14SecondUnion14.Orders

open Finset FiniteLevel Filter Topology
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

def admissible (pts : Points) (params : Finset ℤ) : Prop :=
  ∀ density : ℕ → ℝ, (∀ level, Tendsto (ratio (joint pts params level)) atTop (𝓝 (density level))) →
    ¬ Tendsto density atTop (𝓝 0)

def irregular (level bound : ℕ) :=
  (primesTo bound).filter fun prime => ¬ regularOrder level bound prime

def orderEstimate : Prop := ∀ eps : ℝ, 0 < eps → ∀ᶠ bound : ℕ in atTop,
  ∃ level : ℕ, scaleAt bound ^ 24 ≤ level ∧ level ≤ bound ∧
    (level : ℝ)^2 * errorScale bound ≤ eps * (primesTo bound).card ∧
    ((irregular level bound).card : ℝ) ≤ eps * (primesTo bound).card

def drops (pts : Points) (params : Finset ℤ) (small large bound : ℕ) :=
  params.biUnion fun param => dropSet pts param small large bound

lemma drops_estimate {pts : Points} {params : Finset ℤ}
    (fields : ∀ param ∈ params, FieldWitness pts param) :
    ∃ cost : ℝ, 0 ≤ cost ∧ ∀ᶠ small : ℕ in atTop, ∀ large bound : ℕ, small ≤ large → large ≤ bound →
      ((drops pts params small large bound).card : ℝ) ≤ (params.card : ℝ) *
        ((primesTo bound).card / (small : ℝ)) + cost * (large : ℝ)^2 * errorScale bound := by
  choose! cost pos estimate using fun param mem => drop_estimate (fields param mem)
  refine ⟨∑ param ∈ params, cost param, sum_nonneg (fun param mem => (pos param mem).le), ?_⟩
  filter_upwards [(eventually_all_finite params.finite_toSet).mpr estimate] with small hs
  intro large bound hsl hlb
  refine le_trans (Nat.cast_le.mpr (card_biUnion_le (s := params)
    (t := fun param => dropSet pts param small large bound))) ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum fun param mem => hs param mem large bound hsl hlb).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_mul, sum_mul]

lemma joint_lower {pts : Points} {params : Finset ℤ} (hp : GivenPoints pts)
    (pos : admissible pts params) :
    ∃ mass : ℝ, 0 < mass ∧ ∀ᶠ level : ℕ in atTop, ∀ᶠ bound : ℕ in atTop,
      mass * (primesTo bound).card ≤ (((primesTo bound).filter (joint pts params level)).card : ℝ) := by
  obtain ⟨density,limit,fixed,converges,nonneg,_⟩ := joint_limit hp params
  have positive : 0 < limit := nonneg.lt_of_ne fun eq => pos density fixed (eq ▸ converges)
  refine ⟨limit/2, by positivity, ?_⟩
  filter_upwards [converges.eventually (lt_mem_nhds (show limit/2 < limit by linarith))] with level hl
  filter_upwards [eventually_ge_atTop 2, (fixed level).eventually_const_le hl] with bound hb hh
  have nz : 0 < (primesTo bound).card := card_pos.mpr
    ⟨2, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hb⟩, Nat.prime_two⟩⟩
  exact (le_div_iff₀ (by exact_mod_cast nz : (0 : ℝ) < (primesTo bound).card)).mp hh

lemma count_screened {pts : Points} {params : Finset ℤ} (size : params.card = 14)
    (small level bound : ℕ) (height : scaleAt bound ^ 24 ≤ level) :
    (((primesTo bound).filter (joint pts params small)).card : ℝ) ≤
      (((primesTo bound).filter (screened pts params (scaleAt bound))).card : ℝ) +
      (drops pts params small level bound).card + (irregular level bound).card := by
  let source := (primesTo bound).filter (joint pts params small)
  let target := (primesTo bound).filter (screened pts params (scaleAt bound))
  have sub : source ⊆ target ∪ drops pts params small level bound ∪ irregular level bound := by
    intro prime mem
    obtain ⟨inSet,passed⟩ := mem_filter.mp mem
    by_cases order : regularOrder level bound prime
    · apply mem_union_left
      by_cases tested : joint pts params level prime
      · exact mem_union_left _ (mem_filter.mpr ⟨inSet, screened_of_order size
          (mem_Icc.mp (mem_filter.mp inSet).1).2 height tested order⟩)
      · unfold joint at tested
        push Not at tested
        obtain ⟨param,hm,hf⟩ := tested
        exact mem_union_right _ (mem_biUnion.mpr ⟨param,hm,mem_filter.mpr ⟨inSet,passed param hm,hf⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨inSet,order⟩)
  exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem screened_density {pts : Points} {params : Finset ℤ} (hp : GivenPoints pts)
    (size : params.card = 14) (pos : admissible pts params)
    (fields : ∀ param ∈ params, FieldWitness pts param) (orders : orderEstimate) :
    lowerBound (screened pts params) := by
  obtain ⟨mass,hm,hjoint⟩ := joint_lower hp pos
  obtain ⟨cost,hc,loss⟩ := drops_estimate fields
  have tiny := (tendsto_const_div_atTop_nhds_zero_nat (params.card : ℝ)).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < mass / 4))
  obtain ⟨small,hmain,hloss,hs⟩ := (hjoint.and (loss.and tiny)).exists
  let eps := mass / 4 / (cost+1)
  have he : 0 < eps := by unfold eps; positivity
  have budget : (cost+1) * eps = mass/4 := by unfold eps; field_simp
  refine ⟨mass/2, by positivity, ?_⟩
  filter_upwards [hmain, orders eps he, eventually_ge_atTop (small^100+1)] with bound hbound shape big
  obtain ⟨level,height,le,err,unusual⟩ := shape
  have smallLe : small ≤ level := by
    obtain ⟨one,low,_⟩ := scale_spec (by omega : 1 ≤ bound)
    have lt : small < scaleAt bound := by
      by_contra! contra
      exact (show small^100 < bound by omega).not_ge (low.trans (Nat.pow_le_pow_left contra _))
    have lePower : scaleAt bound ≤ scaleAt bound ^ 24 := by
      simpa using Nat.pow_le_pow_right one (by decide : 1 ≤ 24)
    exact lt.le.trans (lePower.trans height)
  have lost := hloss level bound smallLe le
  have smallCost := mul_le_mul_of_nonneg_right (le_of_lt hs)
    (Nat.cast_nonneg (α := ℝ) (primesTo bound).card)
  rw [div_mul_eq_mul_div,mul_div_assoc] at smallCost
  have bigCost := mul_le_mul_of_nonneg_left err hc
  have total := congrArg (fun val : ℝ => val * (primesTo bound).card) budget
  linarith only [total,bigCost,smallCost,lost,unusual,hbound,
    count_screened (pts := pts) size small level bound height]

theorem density_of_inputs {pts : Points} {params : Finset ℤ} (hp : GivenPoints pts)
    (size : params.card = 14) (pos : admissible pts params)
    (fields : ∀ param ∈ params, FieldWitness pts param) (orders : orderEstimate) :
    ∃ density : ℝ, 0 < density ∧ ∃ start : ℕ, ∀ bound : ℕ, start ≤ bound →
      density * (primesTo bound).card ≤ (((primesTo bound).filter (success pts params)).card : ℝ) :=
  transfer (screened_density hp size pos fields orders) (sparse_exceptional hp params) (survive size)

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
