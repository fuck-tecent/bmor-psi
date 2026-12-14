import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Evaluate
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Initial

namespace RadicalSieve.Mesh
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

def resolution : ℕ := 10000 * stepCount
def height (u : ℕ) : ℝ := (u:ℝ)/resolution

theorem res_pos : 0<resolution := by decide
theorem height_nonneg (u : ℕ) : 0 ≤ height u := by unfold height; positivity

theorem height_sum (x : Fin m → ℕ) (A : Finset (Fin m)) :
    mass (fun i => height (x i)) A = height (∑ i ∈ A, x i) := by
  rw [mass,height,Nat.cast_sum, sum_div]
  rfl

theorem height_iff {a b : ℕ} : height a ≤ height b ↔ a ≤ b := by
  rw [height,height,div_le_div_iff_of_pos_right (Nat.cast_pos.mpr res_pos), Nat.cast_le]

theorem height_num (n : ℕ) : height (n*stepCount) = (n:ℝ)/10000 := by
  unfold height resolution stepCount
  push_cast
  ring

theorem total_height {x : Fin m → ℕ} (hs : ∑ i, x i = whole*stepCount) :
    mass (fun i => height (x i)) univ = 220001/10000 := by
  rw [height_sum,hs,height_num,whole]
  norm_num

theorem first_row {x : Fin m → ℕ} (hm : 0<m) :
    value (ascending 0) x = x ⟨0,hm⟩ := by
  rw [value,sum_eq_single_of_mem (⟨0,hm⟩ : Fin m) (mem_univ _)]
  · simp [ascending]
  intro i _ hi
  have hn : i.val ≠ 0 := fun e => hi (Fin.ext e)
  simp [ascending,hn]

theorem next_row {j : ℕ} {x : Fin m → ℕ} (hj : j+1<m) :
    value (ascending (j+1)) x + x ⟨j,by omega⟩ = ∑ i, x i + x ⟨j+1,hj⟩ := by
  let a : Fin m := ⟨j,by omega⟩
  let b : Fin m := ⟨j+1,hj⟩
  have e (k : Fin m) : (∑ i : Fin m, if i=k then x i else 0) = x k := by simp
  change value _ _ + x a = _ + x b
  rw [← e a,← e b,value,← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : i=a ↔ i.val=j := Fin.ext_iff
  have he' : i=b ↔ i.val=j+1 := Fin.ext_iff
  simp only [ascending,he,he']
  split_ifs <;> omega

theorem stage_initial {x : Fin m → ℕ} (hm : 0<m)
    (hs : ∑ i, x i = whole*stepCount) (ha : Monotone x)
    (hx : ∀ i, narrow*stepCount ≤ x i) : stage (initial m) x := by
  intro p hp
  simp only [initial,List.mem_reverse,List.mem_map,List.mem_range] at hp
  obtain ⟨j,hj,rfl⟩ := hp
  cases j with
  | zero => rw [accepts,first_row hm];exact hx _
  | succ j =>
    change whole*stepCount ≤ value (ascending (j+1)) x
    have h := next_row (x:=x) hj
    rw [hs] at h
    have hl := ha (show (⟨j,by omega⟩:Fin m) ≤ ⟨j+1,hj⟩ by exact Nat.le_succ j)
    omega

theorem branch_value (x : Fin m → ℕ) (k : ℕ) :
    value (branchRow k false) x = ∑ i ∈ face m k, x i ∧
    value (branchRow k true) x = ∑ i ∈ univ \ face m k, x i := by
  constructor
  · rw [value,face,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    cases h : k.testBit i <;> simp [branchRow,h]
  · rw [value,show univ \ face m k = univ.filter (fun i => i ∉ face m k) by ext; simp,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    cases h : k.testBit i <;> simp [branchRow,h,mem_face]

end
end RadicalSieve.Mesh
