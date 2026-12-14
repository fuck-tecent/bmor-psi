import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Poly

/-! Local coefficient bounds for multiplication by a model at a disjoint root. -/
namespace FixedCluster.ModelMul
open Finset
noncomputable section

abbrev slots (U : Finset ℕ) := U.powerset ×ˢ U.powerset

def gap (p : ℕ) : Bool → Bool → ℝ
  | false, false => 1
  | true, true => -1 / ((p : ℝ)-1)^2
  | _, _ => 0

def mass : Bool → Bool → ℝ
  | false, false => 0
  | true, true => 2
  | _, _ => 1

def localCost (p : ℕ) (a b r : Bool) : ℝ :=
  if r then mass a b else |gap p a b|

def cost (U s t v : Finset ℕ) : ℝ :=
  ∏ p ∈ U, localCost p (decide (p ∈ s)) (decide (p ∈ t)) (decide (p ∈ v))

def price (U : Finset ℕ) (C : ℝ) (v : Finset ℕ) (i : Finset ℕ × Finset ℕ) : ℝ :=
  C ^ i.1.card * cost U i.1 i.2 v

variable {U s t v : Finset ℕ} {C : ℝ}

theorem mass_nonneg (a b : Bool) : 0 ≤ mass a b := by
  cases a <;> cases b <;> simp [mass]

theorem cost_nonneg (U s t v : Finset ℕ) : 0 ≤ cost U s t v := by
  apply prod_nonneg
  intro p _
  unfold localCost
  split
  · exact mass_nonneg _ _
  · exact abs_nonneg _

theorem cost_support (hv : v ⊆ U) (h : cost U s t v ≠ 0) : v ⊆ s ∪ t := by
  intro p hp
  by_contra hn
  rw [mem_union, not_or] at hn
  apply h
  apply prod_eq_zero (hv hp)
  simp [localCost, hp, hn.1, hn.2, mass]

theorem cost_split (hv : v ⊆ U) (s t : Finset ℕ) :
    cost U s t v =
      |∏ p ∈ U \ v, gap p (decide (p ∈ s)) (decide (p ∈ t))| *
       ∏ p ∈ v, mass (decide (p ∈ s)) (decide (p ∈ t)) := by
  unfold cost
  rw [← prod_sdiff hv, Finset.abs_prod]
  congr 1
  · exact prod_congr rfl fun p hp => by simp [localCost, (mem_sdiff.mp hp).2]
  · exact prod_congr rfl fun p hp => by simp [localCost, hp]

theorem indicator_prod (hs : s ⊆ U) (f : ℕ → ℝ) :
    (∏ p ∈ U, if p ∈ s then f p else 1) = ∏ p ∈ s, f p := by
  symm
  refine prod_subset_one_on_sdiff hs ?_ ?_
  · exact fun p hp => ite_eq_right (mem_sdiff.mp hp).2
  · exact fun p hp => (ite_eq_left hp).symm

private theorem sum_states (U : Finset ℕ) (f : ℕ → Bool → ℝ) :
    (∑ s ∈ U.powerset, ∏ p ∈ U, f p (decide (p ∈ s))) =
      ∏ p ∈ U, (f p true + f p false) := by
  rw [prod_add]
  apply sum_congr rfl
  intro s hs
  rw [← prod_sdiff (mem_powerset.mp hs), mul_comm]
  congr 1
  · exact prod_congr rfl fun p hp => by simp [hp]
  · exact prod_congr rfl fun p hp => by simp [(mem_sdiff.mp hp).2]

private theorem local_sum (C : ℝ) (p : ℕ) (r : Bool) :
    let f := fun a b => (if a then C else 1) * localCost p a b r
    f true true + f true false + (f false true + f false false) =
      if r then 1+3*C else 1+C/((p : ℝ)-1)^2 := by
  cases r <;> simp [localCost, mass, gap, abs_div, abs_of_nonneg (sq_nonneg ((p : ℝ)-1))] <;> ring

theorem price_sum (U v : Finset ℕ) (C : ℝ) :
    (∑ i ∈ slots U, price U C v i) =
    ∏ p ∈ U, (if p ∈ v then 1+3*C else 1+C/((p : ℝ)-1)^2) := by
  let f := fun (p : ℕ) (a b : Bool) =>
    (if a then C else 1) * localCost p a b (decide (p ∈ v))
  rw [sum_product]
  calc
    _ = ∑ s ∈ U.powerset, ∑ t ∈ U.powerset,
          ∏ p ∈ U, f p (decide (p ∈ s)) (decide (p ∈ t)) := by
      apply sum_congr rfl
      intro s hs
      apply sum_congr rfl
      intro t _
      dsimp only [price, f]
      simp only [decide_eq_true_eq]
      rw [prod_mul_distrib, indicator_prod (mem_powerset.mp hs), prod_const]
      rfl
    _ = ∑ s ∈ U.powerset, ∏ p ∈ U,
          (f p (decide (p ∈ s)) true + f p (decide (p ∈ s)) false) :=
        sum_congr rfl fun s _ => sum_states U (fun p => f p (decide (p ∈ s)))
    _ = ∏ p ∈ U, (f p true true + f p true false + (f p false true + f p false false)) :=
        sum_states U (fun p a => f p a true + f p a false)
    _ = _ := prod_congr rfl fun p _ => by
      simpa only [f, decide_eq_true_eq] using local_sum C p (decide (p ∈ v))

theorem price_empty (U : Finset ℕ) (C : ℝ) : price U C ∅ (∅,∅) = 1 := by
  simp [price, cost, localCost, gap]

theorem price_sum_empty {D X : ℕ} (C : ℝ) :
    let U := (Nat.primesLE X).filter (D < ·)
    (∑ i ∈ slots U, price U C ∅ i) = corrEuler D X 1 C := by
  dsimp only
  rw [price_sum, corrEuler]
  apply prod_congr rfl
  intro p hp
  have hp' := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  simp [hp'.ne_one]

theorem price_bound {D X : ℕ} (hc : 0 ≤ C)
    (hv : v ⊆ (Nat.primesLE X).filter (D < ·)) :
    let U := (Nat.primesLE X).filter (D < ·)
    (∑ i ∈ slots U, price U C v i) ≤ (1+3*C)^v.card * corrEuler D X 1 C := by
  let U := (Nat.primesLE X).filter (D < ·)
  dsimp only
  rw [← price_sum_empty, price_sum, price_sum]
  have aux : (1+3*C)^v.card = ∏ p ∈ U, if p ∈ v then 1+3*C else 1 := by
    rw [indicator_prod hv, prod_const]
  rw [aux, ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro p _
    split <;> positivity
  · intro p _
    simp only [notMem_empty, ite_false]
    split
    · exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    · exact (one_mul _).ge

end
end FixedCluster.ModelMul
