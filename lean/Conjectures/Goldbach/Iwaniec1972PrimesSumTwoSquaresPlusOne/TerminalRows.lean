import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.TreeContraction

open Finset Filter Real
namespace IwaniecShift

noncomputable def terminalRow (d : ℕ) (b : Bool) (y : ℝ) (z : ℕ) :=
  terminalMass (d+1) b y z - terminalMass d b y z

theorem terminalRow_succ (d : ℕ) (b : Bool) (y : ℝ) (z : ℕ) :
    terminalRow (d+1) b y z =
      ∑ p ∈ nextPrimes b y z, terminalRow d (!b) (y/p) p / ((p:ℝ)-1) := by
  cases b with
  | false =>
    simp only [terminalRow,terminalMass,nextPrimes,true_or,filter_true,
      Bool.not_false,←sum_sub_distrib,sub_div]
  | true =>
    simp only [terminalRow,terminalMass,nextPrimes,Bool.not_true,reduceCtorEq,false_or,sum_filter,
      ←sum_sub_distrib,sub_div]
    apply sum_congr rfl
    intro p hp
    split_ifs <;> ring

theorem terminalRow_nonneg (d : ℕ) (b : Bool) (y : ℝ) (z : ℕ) :
    0 ≤ terminalRow d b y z := by
  induction d generalizing b y z with
  | zero => simpa [terminalRow,terminalMass] using terminal_nonneg 1 b y z
  | succ d ih =>
    rw [terminalRow_succ]
    apply sum_nonneg
    intro p hp
    have h := (mem_filter.mp (mem_filter.mp hp).1).2.1.one_le
    exact div_nonneg (ih ..) (sub_nonneg.mpr (by exact_mod_cast h))

theorem euler_le_one (z : ℕ) : sieveEuler z ≤ 1 := by
  apply prod_le_one₀
  · intro p hp
    have h3 := (mem_filter.mp hp).2.2
    have h : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  · intro p hp
    have h1 := (mem_filter.mp hp).2.1.one_lt
    have hh : (1:ℝ) < p := by exact_mod_cast h1
    exact sub_le_self _ (by positivity)

theorem firstRow_weight : ∃ A : ℝ, 0 ≤ A ∧ ∀ (b : Bool) (y : ℝ) (z : ℕ),
    1 ≤ y → 2 ≤ z → terminalRow 0 b y z ≤ A * treeWeight b y z := by
  obtain ⟨c,hc,hlim⟩ := sieveEuler_limit
  obtain ⟨C,hC⟩ := hlim.bddAbove_range
  refine ⟨8*(|C|+1), by positivity,?_⟩
  intro b y z hy hz
  have hw0 := treeWeight_nonneg (b:=b) hy (show 1 ≤ z by omega)
  cases b with
  | false =>
    simpa [terminalRow,terminalMass] using
      (mul_nonneg (show (0:ℝ) ≤ 8*(|C|+1) by positivity) hw0)
  | true =>
    let w := ⌈sqrt y⌉₊
    have he : terminalRow 0 true y z = sieveEuler (min z w)-sieveEuler z := by
      change terminalMass 1 true y z - 0 = _
      simpa only [sub_zero] using first_upper_terminal y z
    by_cases h : z ≤ w
    · rw [he,min_eq_left h,sub_self]
      exact mul_nonneg (by positivity) hw0
    rw [he,min_eq_right (le_of_not_ge h)]
    let L := 1+log y
    have hy0 : 0 < y := by linarith
    have hL : 0 < L := by dsimp [L]; linarith [log_nonneg hy]
    have hs := sqrt_pos.mpr hL
    have hw : sqrt y ≤ (w:ℝ) := Nat.le_ceil _
    have hwpos := (sqrt_pos.mpr hy0).trans_le hw
    have hlogw := log_le_log (sqrt_pos.mpr hy0) hw
    rw [Real.log_sqrt hy0.le] at hlogw
    have hwz := log_le_log hwpos (show (w:ℝ) ≤ z by exact_mod_cast le_of_not_ge h)
    have hzlog : 1/2 ≤ log z := by
      have := log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤z by exact_mod_cast hz)
      linarith [Real.log_two_gt_d9]
    have hquarter : 1/4 ≤ min (1/2) (log z/L) := by
      refine le_min (by norm_num) ((le_div_iff₀ hL).mpr ?_)
      dsimp [L]; linarith
    have hE : sieveEuler w * sqrt L ≤ 2*(|C|+1) := by
      by_cases hLy : L ≤ 2
      · have hroot : sqrt L ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
        have := mul_le_mul (euler_le_one w) hroot hs.le zero_le_one
        linarith [abs_nonneg C]
      · have hr : sqrt L ≤ 2*sqrt (log w) := by
          have hh : L ≤ 4*log w := by dsimp [L] at *; linarith
          have hh' := sqrt_le_sqrt hh
          rwa [sqrt_mul (by norm_num : (0:ℝ)≤4),show sqrt (4:ℝ)=2 by norm_num] at hh'
        have hh := mul_le_mul_of_nonneg_left hr (sieveEuler_pos w).le
        have hh' := hC (Set.mem_range_self w)
        change sieveEuler w * sqrt (log w) ≤ C at hh'
        linarith [le_abs_self C]
    change _ ≤ 8*(|C|+1)*(min (1/2) (log z/L)/sqrt L)
    rw [←mul_div_assoc,le_div_iff₀ hs]
    nlinarith only [hE,mul_nonneg (sieveEuler_pos z).le hs.le,
      mul_le_mul_of_nonneg_left hquarter (show 0 ≤ 8*(|C|+1) by positivity)]

end IwaniecShift
