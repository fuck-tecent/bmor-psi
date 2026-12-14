import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/- Periodic indicator argument adapted from the Apache-2.0 proof by qubyyang,
   Conjectures.LonelyRunner.EqualResidueSafeMeasure.
   https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/d0102b82619c69ee35e6f924c8009621749c3293
   This version treats arbitrary period-one predicates, integer dilations
   and translations. Problem formulation and overlap strategy by lXiaoSel1. -/

open Set MeasureTheory
open scoped Classical
noncomputable section

namespace CoreOverlap

def rho (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)
def hits (v : ℕ) (t : ℝ) : Prop := rho (v * t) ≤ 1 / 20
def spanSet (p : ℝ → Prop) := {t | t ∈ Ioo (0 : ℝ) 1 ∧ p t}
def bad (v : ℕ) := spanSet (hits v)
def vol (s : Set ℝ) : ℝ := volume.real s
def both (a b : ℕ) : ℝ := vol (bad a ∩ bad b)
def three (a b c : ℕ) : ℝ := vol (bad a ∩ bad b ∩ bad c)
def forbidden (S : Finset ℕ) := {t | ∃ v ∈ S, t ∈ bad v}
def saving (S : Finset ℕ) : ℝ := (S.card : ℝ) / 10 - vol (forbidden S)
def gain (a b c : ℕ) : ℝ :=
  max (vol (bad a ∩ (bad b ∪ bad c)))
    (max (vol (bad b ∩ (bad a ∪ bad c))) (vol (bad c ∩ (bad a ∪ bad b))))

theorem rho_iff (x : ℝ) :
    rho x ≤ 1/20 ↔ ∃ k : ℤ, -(1/20 : ℝ) ≤ x-k ∧ x-k ≤ 1/20 := by
  rw [rho, min_le_iff]
  have hx := Int.floor_le x
  have hy := Int.lt_floor_add_one x
  simp only [Int.fract]
  constructor
  · rintro (h|h)
    · exact ⟨⌊x⌋, by linarith, h⟩
    · refine ⟨⌊x⌋ + 1, ?_⟩
      push_cast
      constructor <;> linarith
  · rintro ⟨k,h₁,h₂⟩
    by_cases h : k ≤ ⌊x⌋
    · have hh : (k:ℝ) ≤ ⌊x⌋ := by exact_mod_cast h
      exact Or.inl (by linarith)
    · have hi : ⌊x⌋ + 1 ≤ k := by omega
      have hh : (⌊x⌋:ℝ) + 1 ≤ k := by exact_mod_cast hi
      exact Or.inr (by linarith)

theorem hits_meas (v : ℕ) : MeasurableSet {t | hits v t} := by
  have h : Measurable (fun t : ℝ => Int.fract ((v : ℝ)*t)) :=
    (measurable_const.mul measurable_id).fract
  exact measurableSet_le (h.min (measurable_const.sub h)) measurable_const

theorem bad_meas (v : ℕ) : MeasurableSet (bad v) :=
  measurableSet_Ioo.inter (hits_meas v)

theorem smallVol {s : Set ℝ} (h : s ⊆ Ioo (0 : ℝ) 1) : volume s ≠ ⊤ :=
  measure_ne_top_of_subset h (by simp)

theorem bad_sub (v : ℕ) : bad v ⊆ Ioo (0 : ℝ) 1 := fun _ ht => ht.1

theorem forbidden_sub (S : Finset ℕ) : forbidden S ⊆ Ioo (0 : ℝ) 1 := by
  rintro t ⟨v,_,hv⟩
  exact hv.1

theorem forbidden_meas (S : Finset ℕ) : MeasurableSet (forbidden S) := by
  have h : forbidden S = ⋃ v ∈ S, bad v := by
    ext t
    simp [forbidden]
  rw [h]
  exact S.measurableSet_biUnion fun v _ => bad_meas v

theorem hits_period (v : ℕ) (t : ℝ) : hits v (t + 1) ↔ hits v t := by
  simp only [hits, rho, mul_add, mul_one, Int.fract_add_natCast]

def pulse (p : ℝ → Prop) : ℝ → ℝ :=
  {x | p x}.indicator (1 : ℝ → ℝ)

theorem pulse_int {p : ℝ → Prop} (hm : MeasurableSet {x | p x}) (a b : ℝ) :
    IntervalIntegrable (pulse p) volume a b := by
  have h : IntervalIntegrable (fun _ => (1:ℝ)) volume a b := intervalIntegrable_const
  exact ⟨h.1.indicator hm, h.2.indicator hm⟩

theorem pulse_period {p : ℝ → Prop} (hp : ∀ x, p (x+1) ↔ p x) :
    Function.Periodic (pulse p) 1 := by
  intro t
  simp only [pulse, Set.indicator, Set.mem_ofPred_eq, hp, Pi.one_apply]

theorem pulse_vol {p : ℝ → Prop} (hm : MeasurableSet {x | p x}) :
    (∫ t in (0:ℝ)..1, pulse p t) = vol (spanSet p) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    pulse, integral_indicator_one hm, vol, Measure.real, Measure.restrict_apply hm,
    Set.inter_comm]
  rfl

theorem pulse_comp (p : ℝ → Prop) (f : ℝ → ℝ) (t : ℝ) :
    pulse (fun x => p (f x)) t = pulse p (f t) := by
  simp only [pulse, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]

theorem scale_vol {p : ℝ → Prop} (hm : MeasurableSet {x | p x})
    (hp : ∀ x, p (x+1) ↔ p x) {n : ℕ} (hn : 0 < n) :
    vol (spanSet (fun x => p (n*x))) = vol (spanSet p) := by
  have hnm : MeasurableSet {x : ℝ | p (n*x)} :=
    hm.preimage (measurable_const.mul measurable_id)
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have h := (pulse_period hp).intervalIntegral_add_zsmul_eq (n : ℤ) 0 (pulse_int hm)
  simp only [zero_add, zsmul_eq_mul, mul_one, Int.cast_natCast] at h
  rw [← pulse_vol hnm, ← pulse_vol hm]
  simp_rw [pulse_comp p (fun x => (n:ℝ)*x)]
  rw [intervalIntegral.integral_comp_mul_left (pulse p) hn', mul_zero, mul_one, h,
    smul_eq_mul]
  field_simp

theorem translate_vol {p : ℝ → Prop} (hm : MeasurableSet {x | p x})
    (hp : ∀ x, p (x+1) ↔ p x) (y : ℝ) :
    vol (spanSet (fun x => p (x+y))) = vol (spanSet p) := by
  have hym : MeasurableSet {x : ℝ | p (x+y)} :=
    hm.preimage (measurable_id.add measurable_const)
  rw [← pulse_vol hym, ← pulse_vol hm]
  simp_rw [pulse_comp p (fun x => x+y)]
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1:ℝ) y,
    (pulse_period hp).intervalIntegral_add_eq y 0, zero_add]

theorem scaled_hits (a n : ℕ) (t : ℝ) : hits (n*a) t ↔ hits a (n*t) := by
  simp only [hits, Nat.cast_mul, mul_left_comm, mul_comm]

theorem both_set (a b : ℕ) :
    bad a ∩ bad b = spanSet (fun t => hits a t ∧ hits b t) := by
  ext t
  simp only [bad, spanSet, mem_inter_iff, mem_ofPred_eq]
  tauto

theorem three_set (a b c : ℕ) :
    bad a ∩ bad b ∩ bad c = spanSet (fun t => hits a t ∧ hits b t ∧ hits c t) := by
  ext t
  simp only [bad, spanSet, mem_inter_iff, mem_ofPred_eq]
  tauto

theorem both_scale {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    both (n*a) (n*b) = both a b := by
  rw [both, both, both_set, both_set]
  simp_rw [scaled_hits]
  apply scale_vol (p := fun x => hits a x ∧ hits b x) _ _ hn
  · exact (hits_meas a).inter (hits_meas b)
  · intro x
    simp only [hits_period]

theorem three_scale {n : ℕ} (hn : 0 < n) (a b c : ℕ) :
    three (n*a) (n*b) (n*c) = three a b c := by
  rw [three, three, three_set, three_set]
  simp_rw [scaled_hits]
  apply scale_vol (p := fun x => hits a x ∧ hits b x ∧ hits c x) _ _ hn
  · exact (hits_meas a).inter ((hits_meas b).inter (hits_meas c))
  · intro x
    simp only [hits_period]

theorem bad_vol {a : ℕ} (ha : 0 < a) : vol (bad a) = 1/10 := by
  have one : bad 1 = Ioc (0:ℝ) (1/20) ∪ Ico (1-1/20) 1 := by
    ext t
    simp only [bad, spanSet, mem_ofPred_eq, hits, rho, Nat.cast_one, one_mul,
      mem_Ioo, mem_union, mem_Ioc, mem_Ico]
    constructor
    · rintro ⟨⟨ht,ht'⟩,h⟩
      rw [Int.fract_eq_self.mpr ⟨ht.le,ht'⟩, min_le_iff] at h
      rcases h with h|h
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr ⟨by linarith,ht'⟩
    · rintro (⟨h,g⟩|⟨h,g⟩)
      · have hl : t < 1 := by linarith
        rw [Int.fract_eq_self.mpr ⟨h.le, hl⟩]
        exact ⟨⟨h,hl⟩, min_le_of_left_le g⟩
      · have hl : 0 < t := by linarith
        rw [Int.fract_eq_self.mpr ⟨hl.le,g⟩]
        exact ⟨⟨hl,g⟩, min_le_of_right_le (by linarith)⟩
  have hd : Disjoint (Ioc (0:ℝ) (1/20)) (Ico (1-1/20) 1) := by
    apply Set.disjoint_left.mpr
    intro t ht ht'
    linarith [ht.2,ht'.1]
  have eq : vol (bad a) = vol (bad 1) := by
    have h := scale_vol (hits_meas 1) (hits_period 1) ha
    simp only [hits, Nat.cast_one, one_mul] at h
    exact h
  rw [eq, one, vol, measureReal_union hd measurableSet_Ico (by simp) (by simp)]
  norm_num [Real.volume_real_Ioc, Real.volume_real_Ico]

theorem three_le_left (a b c : ℕ) : three a b c ≤ both a b :=
  measureReal_mono inter_subset_left
    (smallVol (inter_subset_left.trans (bad_sub a)))

theorem both_comm (a b : ℕ) : both a b = both b a := by
  rw [both, both, inter_comm]

theorem three_swap (a b c : ℕ) : three a b c = three a c b := by
  rw [three, three, inter_assoc, inter_assoc, inter_comm (bad b) (bad c)]

theorem three_cycle (a b c : ℕ) : three a b c = three b c a := by
  rw [three, three, inter_assoc, inter_comm (bad a)]

end CoreOverlap
