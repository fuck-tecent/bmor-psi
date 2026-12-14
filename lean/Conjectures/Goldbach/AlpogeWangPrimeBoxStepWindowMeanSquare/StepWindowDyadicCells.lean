import Mathlib

open Finset
open scoped BigOperators

namespace StepWindowDyadicCells
noncomputable section

def index (z x : ℝ) : ℕ := ⌊Real.log (x/z)/Real.log 2⌋₊

def shell (z : ℝ) (i : ℕ) : Set ℝ := Set.Ico (z*2^i) (z*2^(i+1))

theorem index_mem (z x : ℝ) (hz : 0 < z) (h : z ≤ x) : x ∈ shell z (index z x) := by
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hx : 0 < x := hz.trans_le h
  have hr : 0 < x/z := div_pos hx hz
  have hq : 1 ≤ x/z := (le_div_iff₀ hz).mpr (by simpa)
  have hlog : 0 ≤ Real.log (x/z)/Real.log 2 := div_nonneg (Real.log_nonneg hq) hl.le
  have hleft : ((index z x : ℕ) : ℝ) ≤ Real.log (x/z)/Real.log 2 := Nat.floor_le hlog
  have hright : Real.log (x/z)/Real.log 2 < ((index z x : ℕ) : ℝ)+1 := Nat.lt_floor_add_one _
  have hL : (2 : ℝ)^index z x ≤ x/z := by
    apply (Real.log_le_log_iff (by positivity) hr).mp
    rw [Real.log_pow]
    exact (le_div_iff₀ hl).mp hleft
  have hR : x/z < (2 : ℝ)^(index z x+1) := by
    apply (Real.log_lt_log_iff hr (by positivity)).mp
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hl).mp hright
  exact ⟨by simpa only [mul_comm z] using (le_div_iff₀ hz).mp hL,
         by simpa only [mul_comm z] using (div_lt_iff₀ hz).mp hR⟩

theorem index_mono (z : ℝ) (hz : 0 < z) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    index z x ≤ index z y := by
  unfold index
  apply Nat.floor_le_floor
  apply div_le_div_of_nonneg_right _ (Real.log_pos one_lt_two).le
  exact Real.log_le_log (div_pos hx hz) (div_le_div_of_nonneg_right h hz.le)

theorem shell_unique (z : ℝ) (hz : 0 < z) {x : ℝ} {i j : ℕ}
    (hi : x ∈ shell z i) (hj : x ∈ shell z j) : i = j := by
  apply le_antisymm
  · by_contra! hh
    have hm : z*(2 : ℝ)^(j+1) ≤ z*2^i := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hh)) hz.le
    exact (not_le_of_gt hj.2) (hm.trans hi.1)
  · by_contra! hh
    have hm : z*(2 : ℝ)^(i+1) ≤ z*2^j := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hh)) hz.le
    exact (not_le_of_gt hi.2) (hm.trans hj.1)

def prefixCells {ι : Type*} [Fintype ι] [DecidableEq ι] (z X : ℝ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι => Finset.range (index z X+1)).filter
    (fun c => (∏ i, z*2^(c i)) ≤ X)

theorem prefixCells_exact {ι : Type*} [Fintype ι] [DecidableEq ι] (z X : ℝ)
    (p : ι → ℝ) (hz : 1 ≤ z) (hp : ∀ i, z ≤ p i) (h : (∏ i, p i) ≤ X) :
    ∃! c : ι → ℕ, c ∈ prefixCells z X ∧ ∀ i, p i ∈ shell z (c i) := by
  classical
  have hzpos : 0 < z := zero_lt_one.trans_le hz
  have hpi (i : ι) : p i ≤ X := by
    refine le_trans ?_ h
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hb : (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase i, p j := by
      rw [show (1 : ℝ) = ∏ _j ∈ (Finset.univ : Finset ι).erase i, (1 : ℝ) by simp]
      exact Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun j _ => hz.trans (hp j))
    exact le_mul_of_one_le_left ((zero_lt_one.trans_le (hz.trans (hp i))).le) hb
  let c : ι → ℕ := fun i => index z (p i)
  have hm (i : ι) : p i ∈ shell z (c i) := index_mem z (p i) hzpos (hp i)
  refine ⟨c,⟨?_,hm⟩,?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le (index_mono z hzpos (hzpos.trans_le (hp i)) (hpi i))
    · exact le_trans (Finset.prod_le_prod₀ (fun i _ => by positivity)
        (fun i _ => (hm i).1)) h
  · intro c' hc'
    funext i
    exact shell_unique z hzpos (hc'.2 i) (hm i)

end
end StepWindowDyadicCells
