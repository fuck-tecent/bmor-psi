import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.ExponentialSums.VanDerCorputPart3

noncomputable section

open Complex Finset MeasureTheory Set
open scoped BigOperators Topology
open AnalyticNumberTheory.AnalyticTools.Summation

namespace AnalyticNumberTheory.ExponentialSums

section ExponentPairs

structure ExponentPair where
  
  k : ℝ
  
  l : ℝ
  
  hk0 : 0 ≤ k
  
  hk_half : k ≤ 1 / 2
  
  hl_half : 1 / 2 ≤ l
  
  hl1 : l ≤ 1

theorem ExponentPair.ext {x y : ExponentPair}
    (hk : x.k = y.k) (hl : x.l = y.l) : x = y := by
  cases x
  cases y
  simp_all

def exponentPair_zero_one : ExponentPair where
  k := 0
  l := 1
  hk0 := le_rfl
  hk_half := by norm_num
  hl_half := by norm_num
  hl1 := le_rfl

def exponentPair_half_half : ExponentPair where
  k := 1 / 2
  l := 1 / 2
  hk0 := by norm_num
  hk_half := le_rfl
  hl_half := le_rfl
  hl1 := by norm_num

def ExponentPair.processA (p : ExponentPair) : ExponentPair where
  k := p.k / (2 * p.k + 2)
  l := (p.k + p.l + 1) / (2 * p.k + 2)
  hk0 := div_nonneg p.hk0 (by linarith [p.hk0])
  hk_half := by
    rw [div_le_div_iff₀ (by linarith [p.hk0]) (by norm_num)]
    linarith
  hl_half := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith [p.hk0])]
    linarith [p.hl_half]
  hl1 := by
    rw [div_le_one (by linarith [p.hk0])]
    linarith [p.hk0, p.hl1]

def ExponentPair.processB (p : ExponentPair) : ExponentPair where
  k := p.l - 1 / 2
  l := p.k + 1 / 2
  hk0 := by linarith [p.hl_half]
  hk_half := by linarith [p.hl1]
  hl_half := by linarith [p.hk0]
  hl1 := by linarith [p.hk_half]

def ExponentPair.convexComb (p q : ExponentPair) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ExponentPair where
  k := θ * p.k + (1 - θ) * q.k
  l := θ * p.l + (1 - θ) * q.l
  hk0 := add_nonneg (mul_nonneg hθ0 p.hk0) (mul_nonneg (by linarith) q.hk0)
  hk_half := by nlinarith [p.hk_half, q.hk_half]
  hl_half := by nlinarith [p.hl_half, q.hl_half]
  hl1 := by nlinarith [p.hl1, q.hl1]

@[simp]
theorem ExponentPair.processB_processB (p : ExponentPair) :
    p.processB.processB = p := by
  apply ExponentPair.ext <;> dsimp [ExponentPair.processB] <;> ring

@[simp]
theorem exponentPair_zero_one_processB :
    exponentPair_zero_one.processB = exponentPair_half_half := by
  apply ExponentPair.ext <;> simp [exponentPair_zero_one, exponentPair_half_half, ExponentPair.processB]
  norm_num

@[simp]
theorem exponentPair_zero_one_processA :
    exponentPair_zero_one.processA = exponentPair_zero_one := by
  apply ExponentPair.ext <;> simp [exponentPair_zero_one, ExponentPair.processA]

def exponentPair_one_sixth_two_thirds : ExponentPair where
  k := 1 / 6
  l := 2 / 3
  hk0 := by norm_num
  hk_half := by norm_num
  hl_half := by norm_num
  hl1 := by norm_num

theorem exponentPair_half_half_processA :
    exponentPair_half_half.processA = exponentPair_one_sixth_two_thirds := by
  apply ExponentPair.ext <;> simp [exponentPair_half_half, exponentPair_one_sixth_two_thirds, ExponentPair.processA] <;>
    norm_num

def exponentPair_one_fourteenth_eleven_fourteenths : ExponentPair where
  k := 1 / 14
  l := 11 / 14
  hk0 := by norm_num
  hk_half := by norm_num
  hl_half := by norm_num
  hl1 := by norm_num

theorem exponentPair_one_sixth_two_thirds_processA :
    exponentPair_one_sixth_two_thirds.processA = exponentPair_one_fourteenth_eleven_fourteenths := by
  apply ExponentPair.ext <;> simp [exponentPair_one_sixth_two_thirds, exponentPair_one_fourteenth_eleven_fourteenths,
    ExponentPair.processA] <;> norm_num

def exponentPair_two_sevenths_four_sevenths : ExponentPair where
  k := 2 / 7
  l := 4 / 7
  hk0 := by norm_num
  hk_half := by norm_num
  hl_half := by norm_num
  hl1 := by norm_num

theorem exponentPair_one_fourteenth_processB :
    exponentPair_one_fourteenth_eleven_fourteenths.processB =
      exponentPair_two_sevenths_four_sevenths := by
  apply ExponentPair.ext <;> simp [exponentPair_one_fourteenth_eleven_fourteenths,
    exponentPair_two_sevenths_four_sevenths, ExponentPair.processB] <;> norm_num

def exponentPair_one_ninth_thirteen_eighteenths : ExponentPair where
  k := 1 / 9
  l := 13 / 18
  hk0 := by norm_num
  hk_half := by norm_num
  hl_half := by norm_num
  hl1 := by norm_num

theorem exponentPair_two_sevenths_processA :
    exponentPair_two_sevenths_four_sevenths.processA = exponentPair_one_ninth_thirteen_eighteenths := by
  apply ExponentPair.ext <;> simp [exponentPair_two_sevenths_four_sevenths, exponentPair_one_ninth_thirteen_eighteenths,
    ExponentPair.processA] <;> norm_num

def exponentPair_two_ninths_eleven_eighteenths : ExponentPair where
  k := 2 / 9
  l := 11 / 18
  hk0 := by norm_num
  hk_half := by norm_num
  hl_half := by norm_num
  hl1 := by norm_num

theorem exponentPair_one_ninth_processB :
    exponentPair_one_ninth_thirteen_eighteenths.processB = exponentPair_two_ninths_eleven_eighteenths := by
  apply ExponentPair.ext <;> simp [exponentPair_one_ninth_thirteen_eighteenths,
    exponentPair_two_ninths_eleven_eighteenths, ExponentPair.processB] <;> norm_num

def exponentPair_one_thirtieth_thirteen_fifteenths : ExponentPair where
  k := 1 / 30
  l := 13 / 15
  hk0 := by norm_num
  hk_half := by norm_num
  hl_half := by norm_num
  hl1 := by norm_num

theorem exponentPair_one_fourteenth_processA :
    exponentPair_one_fourteenth_eleven_fourteenths.processA =
      exponentPair_one_thirtieth_thirteen_fifteenths := by
  apply ExponentPair.ext <;> simp [exponentPair_one_fourteenth_eleven_fourteenths,
    exponentPair_one_thirtieth_thirteen_fifteenths, ExponentPair.processA] <;> norm_num

def exponentPair_eleven_thirtieths_eight_fifteenths : ExponentPair where
  k := 11 / 30
  l := 8 / 15
  hk0 := by norm_num
  hk_half := by norm_num
  hl_half := by norm_num
  hl1 := by norm_num

theorem exponentPair_one_thirtieth_processB :
    exponentPair_one_thirtieth_thirteen_fifteenths.processB =
      exponentPair_eleven_thirtieths_eight_fifteenths := by
  apply ExponentPair.ext <;> simp [exponentPair_one_thirtieth_thirteen_fifteenths,
    exponentPair_eleven_thirtieths_eight_fifteenths, ExponentPair.processB] <;> norm_num

inductive IsExponentPair : ℝ → ℝ → Prop where
  | zero_one : IsExponentPair 0 1
  | processA {k l : ℝ} (h : IsExponentPair k l) :
      IsExponentPair (k / (2 * k + 2)) ((k + l + 1) / (2 * k + 2))
  | processB {k l : ℝ} (h : IsExponentPair k l) :
      IsExponentPair (l - 1 / 2) (k + 1 / 2)
  | convexComb {k₁ l₁ k₂ l₂ θ : ℝ} (h₁ : IsExponentPair k₁ l₁) (h₂ : IsExponentPair k₂ l₂)
      (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
      IsExponentPair (θ * k₁ + (1 - θ) * k₂) (θ * l₁ + (1 - θ) * l₂)

theorem isExponentPair_bounds {k l : ℝ} (h : IsExponentPair k l) :
    0 ≤ k ∧ k ≤ 1 / 2 ∧ 1 / 2 ≤ l ∧ l ≤ 1 := by
  induction h with
  | zero_one => norm_num
  | processA _ ih =>
    rcases ih with ⟨hk0, hk1, hl0, hl1⟩
    refine ⟨div_nonneg hk0 (by linarith), ?_, ?_, ?_⟩
    · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    · rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    · rw [div_le_one (by linarith)]; linarith
  | processB _ ih =>
    rcases ih with ⟨hk0, hk1, hl0, hl1⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  | convexComb _ _ hθ0 hθ1 ih₁ ih₂ =>
    rcases ih₁ with ⟨hk10, hk11, hl10, hl11⟩
    rcases ih₂ with ⟨hk20, hk21, hl20, hl21⟩
    refine ⟨add_nonneg (mul_nonneg hθ0 hk10) (mul_nonneg (by linarith) hk20), ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith

theorem isExponentPair_half_half : IsExponentPair (1 / 2) (1 / 2) := by
  convert IsExponentPair.processB IsExponentPair.zero_one using 1 <;> norm_num

theorem isExponentPair_one_sixth_two_thirds : IsExponentPair (1 / 6) (2 / 3) := by
  convert IsExponentPair.processA isExponentPair_half_half using 1 <;> norm_num

theorem isExponentPair_one_fourteenth_eleven_fourteenths : IsExponentPair (1 / 14) (11 / 14) := by
  convert IsExponentPair.processA isExponentPair_one_sixth_two_thirds using 1 <;> norm_num

theorem isExponentPair_two_sevenths_four_sevenths : IsExponentPair (2 / 7) (4 / 7) := by
  convert IsExponentPair.processB isExponentPair_one_fourteenth_eleven_fourteenths using 1 <;> norm_num

theorem isExponentPair_one_ninth_thirteen_eighteenths : IsExponentPair (1 / 9) (13 / 18) := by
  convert IsExponentPair.processA isExponentPair_two_sevenths_four_sevenths using 1 <;> norm_num

theorem isExponentPair_two_ninths_eleven_eighteenths : IsExponentPair (2 / 9) (11 / 18) := by
  convert IsExponentPair.processB isExponentPair_one_ninth_thirteen_eighteenths using 1 <;> norm_num

theorem isExponentPair_one_thirtieth_thirteen_fifteenths : IsExponentPair (1 / 30) (13 / 15) := by
  convert IsExponentPair.processA isExponentPair_one_fourteenth_eleven_fourteenths using 1 <;> norm_num

theorem isExponentPair_eleven_thirtieths_eight_fifteenths : IsExponentPair (11 / 30) (8 / 15) := by
  convert IsExponentPair.processB isExponentPair_one_thirtieth_thirteen_fifteenths using 1 <;> norm_num

end ExponentPairs

end AnalyticNumberTheory.ExponentialSums
