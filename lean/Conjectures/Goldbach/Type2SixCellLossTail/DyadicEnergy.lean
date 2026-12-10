import Mathlib
import Conjectures.Goldbach.FrontierType2B2B4

/- Adapted from the project proof FrontierType2B3B4, including the mixed-band sieve of xuanyou-li, PR 2489 (Apache-2.0). The lower endpoint of the divisor band here is the Vaughan cutoff itself. -/

section

namespace SixCellLowDyadicCost

private theorem sqrt_prod_le_max {x y : ℝ} (xNonnegative : 0 ≤ x) :
    Real.sqrt x * Real.sqrt y ≤ max x y := by
  calc
    _ ≤ Real.sqrt (max x y) * Real.sqrt (max x y) :=
      mul_le_mul (Real.sqrt_le_sqrt (le_max_left _ _)) (Real.sqrt_le_sqrt (le_max_right _ _))
        (Real.sqrt_nonneg y) (Real.sqrt_nonneg _)
    _ = _ := by rw [← pow_two, Real.sq_sqrt (xNonnegative.trans (le_max_left _ _))]

private theorem sqrt_le_of_le_sq {x y : ℝ} (yNonnegative : 0 ≤ y) (bound : x ≤ y ^ 2) :
    Real.sqrt x ≤ y := (Real.sqrt_le_sqrt bound).trans_eq (Real.sqrt_sq yNonnegative)

theorem dyadic_cost_le (A G D Y R : ℝ) (aPositive : 0 < A) (gLower : 1 ≤ G)
    (dPositive : 0 < D) (yPositive : 0 < Y) (rPositive : 0 < R) :
    Real.sqrt ((A / G) * D * (A / G + D) * (Y + D ^ 2) * Y) / max R (G * D) ≤
      (2 * A * Y) / (G * Real.sqrt G * Real.sqrt R) +
      (2 * Real.sqrt A * Y) / (G * Real.sqrt G) +
      (2 * Real.sqrt A * Real.sqrt Y * D) / (G * Real.sqrt G) +
      (2 * A * Real.sqrt Y * Real.sqrt D) / (G * Real.sqrt G) := by
  let X := A / G
  let T := max R (G * D)
  let energy := X * D * (X + D) * (Y + D ^ 2) * Y
  let lowCost := (2 * A * Y) / (G * Real.sqrt G * Real.sqrt R)
  let midCost := (2 * Real.sqrt A * Y) / (G * Real.sqrt G)
  let highCost := (2 * Real.sqrt A * Real.sqrt Y * D) / (G * Real.sqrt G)
  have gPositive : 0 < G := zero_lt_one.trans_le gLower
  have xPositive : 0 < X := div_pos aPositive gPositive
  have tPositive : 0 < T := rPositive.trans_le (le_max_left _ _)
  have productPositive : 0 < G * D := mul_pos gPositive dPositive
  have productBound : G * D ≤ T := le_max_right _ _
  let fourthCost := (2 * A * Real.sqrt Y * Real.sqrt D) / (G * Real.sqrt G)
  have fourthNonnegative : 0 ≤ fourthCost := by dsimp [fourthCost]; positivity
  have lowNonnegative : 0 ≤ lowCost := by dsimp [lowCost]; positivity
  have midNonnegative : 0 ≤ midCost := by dsimp [midCost]; positivity
  have highNonnegative : 0 ≤ highCost := by dsimp [highCost]; positivity
  have addLow : lowCost ≤ lowCost + midCost + highCost + fourthCost := by linarith only [midNonnegative, highNonnegative, fourthNonnegative]
  have addMid : midCost ≤ lowCost + midCost + highCost + fourthCost := by linarith only [lowNonnegative, highNonnegative, fourthNonnegative]
  have addHigh : highCost ≤ lowCost + midCost + highCost + fourthCost := by linarith only [lowNonnegative, midNonnegative, fourthNonnegative]
  have addFourth : fourthCost ≤ lowCost + midCost + highCost + fourthCost := by
    linarith only [lowNonnegative, midNonnegative, highNonnegative]
  have sqrtX : Real.sqrt X = Real.sqrt A / Real.sqrt G := Real.sqrt_div aPositive.le _
  have sqrtDPositive : 0 < Real.sqrt D := Real.sqrt_pos.mpr dPositive
  have sqrtGPositive : 0 < Real.sqrt G := Real.sqrt_pos.mpr gPositive
  have sqrtRPositive : 0 < Real.sqrt R := Real.sqrt_pos.mpr rPositive
  change Real.sqrt energy / T ≤ lowCost + midCost + highCost + fourthCost
  by_cases medium : D ≤ Real.sqrt Y
  · have Dsquare : D ^ 2 ≤ Y := by
      have bound := pow_le_pow_left₀ dPositive.le medium 2
      rwa [Real.sq_sqrt yPositive.le] at bound
    by_cases narrow : D ≤ X
    · have root : Real.sqrt energy ≤ 2 * X * Real.sqrt D * Y := by
        apply sqrt_le_of_le_sq (by positivity)
        calc
          _ ≤ X * D * (2 * X) * (2 * Y) * Y := by
            unfold energy
            gcongr <;> linarith only [narrow, Dsquare]
          _ = _ := by simp only [mul_pow, Real.sq_sqrt dPositive.le]; ring
      have geometric := sqrt_prod_le_max (y := G * D) rPositive.le
      rw [Real.sqrt_mul gPositive.le] at geometric
      have geometricPositive := mul_pos sqrtRPositive (mul_pos sqrtGPositive sqrtDPositive)
      refine le_trans ?_ addLow
      calc
        _ ≤ (2 * X * Real.sqrt D * Y) / T := div_le_div_of_nonneg_right root tPositive.le
        _ ≤ (2 * X * Real.sqrt D * Y) / (Real.sqrt R * (Real.sqrt G * Real.sqrt D)) :=
          div_le_div_of_nonneg_left (by positivity) geometricPositive geometric
        _ = _ := by
          unfold lowCost X
          field_simp [gPositive.ne', sqrtDPositive.ne', sqrtGPositive.ne', sqrtRPositive.ne']
    · have root : Real.sqrt energy ≤ 2 * Real.sqrt X * D * Y := by
        apply sqrt_le_of_le_sq (by positivity)
        calc
          _ ≤ X * D * (2 * D) * (2 * Y) * Y := by
            unfold energy
            gcongr <;> linarith only [lt_of_not_ge narrow, Dsquare]
          _ = _ := by simp only [mul_pow, Real.sq_sqrt xPositive.le]; ring
      refine le_trans ?_ addMid
      calc
        _ ≤ (2 * Real.sqrt X * D * Y) / T := div_le_div_of_nonneg_right root tPositive.le
        _ ≤ (2 * Real.sqrt X * D * Y) / (G * D) :=
          div_le_div_of_nonneg_left (by positivity) productPositive productBound
        _ = _ := by
          unfold midCost
          rw [sqrtX]
          field_simp [gPositive.ne', dPositive.ne', sqrtGPositive.ne']
  · have ySquare : Y ≤ D ^ 2 := by
      have bound := pow_le_pow_left₀ (Real.sqrt_nonneg Y) (lt_of_not_ge medium).le 2
      rwa [Real.sq_sqrt yPositive.le] at bound
    by_cases wide : X ≤ D
    · have root : Real.sqrt energy ≤ 2 * Real.sqrt X * Real.sqrt Y * D ^ 2 := by
        apply sqrt_le_of_le_sq (by positivity)
        calc
          _ ≤ X * D * (2 * D) * (2 * D ^ 2) * Y := by
            unfold energy
            gcongr <;> linarith only [wide, ySquare]
          _ = _ := by simp only [mul_pow, Real.sq_sqrt xPositive.le, Real.sq_sqrt yPositive.le]; ring
      refine le_trans ?_ addHigh
      calc
        _ ≤ (2 * Real.sqrt X * Real.sqrt Y * D ^ 2) / T := div_le_div_of_nonneg_right root tPositive.le
        _ ≤ (2 * Real.sqrt X * Real.sqrt Y * D ^ 2) / (G * D) :=
          div_le_div_of_nonneg_left (by positivity) productPositive productBound
        _ = _ := by
          unfold highCost
          rw [sqrtX]
          field_simp [gPositive.ne', dPositive.ne', sqrtGPositive.ne']
    · have narrow : D ≤ X := (lt_of_not_ge wide).le
      have root : Real.sqrt energy ≤ 2 * X * Real.sqrt Y * Real.sqrt D * D := by
        apply sqrt_le_of_le_sq (by positivity)
        calc
          _ ≤ X * D * (2 * X) * (2 * D ^ 2) * Y := by
            unfold energy
            gcongr <;> linarith only [narrow, ySquare]
          _ = _ := by simp only [mul_pow, Real.sq_sqrt dPositive.le, Real.sq_sqrt yPositive.le]; ring
      have rootG : Real.sqrt G ≤ G := sqrt_le_of_le_sq gPositive.le (by
        nlinarith only [mul_nonneg gPositive.le (sub_nonneg.mpr gLower)])
      refine le_trans ?_ addFourth
      calc
        _ ≤ (2 * X * Real.sqrt Y * Real.sqrt D * D) / T := div_le_div_of_nonneg_right root tPositive.le
        _ ≤ (2 * X * Real.sqrt Y * Real.sqrt D * D) / (G * D) :=
          div_le_div_of_nonneg_left (by positivity) productPositive productBound
        _ = (2 * A * Real.sqrt Y * Real.sqrt D) / (G * G) := by
          unfold X
          field_simp
        _ ≤ fourthCost := div_le_div_of_nonneg_left (by positivity) (mul_pos gPositive sqrtGPositive)
          (mul_le_mul_of_nonneg_left rootG gPositive.le)


end SixCellLowDyadicCost

end

section

open Finset DyadicMixedB4BilinearEnergy SixCellLowDyadicCost
open DyadicMixedB4MaximalSieve DyadicMixedB4PrimitiveEnergy

namespace SixCellLowEnergyTail

noncomputable section

def logBudget (n : ℕ) : ℝ := 1 + Real.log ((n : ℝ) + 2)

theorem one_le_logBudget (n : ℕ) : 1 ≤ logBudget n :=
  le_add_of_nonneg_right (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))

def tailShape (n A M R : ℕ) : ℝ :=
  (n : ℝ) / Real.sqrt R + (n : ℝ) / Real.sqrt A + Real.sqrt n * (M : ℝ) +
    Real.sqrt n * Real.sqrt A * Real.sqrt M

theorem tailShape_nonnegative (n A M R : ℕ) : 0 ≤ tailShape n A M R := by
  unfold tailShape
  positivity

def tailWeight (R g f d : ℕ) : ℝ := 2 * (g.gcd f : ℝ) / (max R (d * g) : ℕ)

theorem tailWeight_nonnegative (R g f d : ℕ) : 0 ≤ tailWeight R g f d := by
  unfold tailWeight
  positivity

theorem blockEnergy_nonnegative (n A U g d : ℕ) : 0 ≤ blockEnergy n A U g d := Real.sqrt_nonneg _

theorem energy_tail_in_dyad_le (n A U R M g f D : ℕ) (aPos : 0 < A) (gPos : 0 < g)
    (gUpper : g ≤ 2 * A) (dPos : 0 < D) (rPos : 0 < R) (dUpper : D ≤ M)
    (aWithin : A ≤ n) :
    (∑ d ∈ Ico D (2 * D), tailWeight R g f d * blockEnergy n A U g d) ≤
      2048 * logBudget n ^ 2 * ((g.gcd f : ℝ) / ((g : ℝ) * Real.sqrt g)) * tailShape n A M R := by
  let Y := n / A
  let X := (2 * A) / g + 1
  let x := (A : ℝ) / g
  let Z := max (R : ℝ) ((g : ℝ) * D)
  let I := prefixMass Y
  let J d := integratedPrimitiveEnergy Y d (mangoldtExtension U)
  let L := Real.log ((Y : ℝ) + 2)
  let P := x * (x + D) * I
  let Q := (D : ℝ) * I * ((Y : ℝ) + (D : ℝ) ^ 2) * Y
  let V := x * D * (x + D) * ((Y : ℝ) + (D : ℝ) ^ 2) * Y
  have gReal : (0 : ℝ) < g := by exact_mod_cast gPos
  have aReal : (0 : ℝ) < A := by exact_mod_cast aPos
  have dReal : (0 : ℝ) < D := by exact_mod_cast dPos
  have rReal : (0 : ℝ) < R := by exact_mod_cast rPos
  have aSqrt : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos_of_pos aReal
  have yPos : 0 < (Y : ℝ) := by exact_mod_cast Nat.div_pos aWithin aPos
  have ZPos : 0 < Z := rReal.trans_le (le_max_left _ _)
  have xPos : 0 < x := div_pos aReal gReal
  have I0 : 0 ≤ I := prefixMass_nonnegative _
  have L0 : 0 ≤ L := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) Y])
  have P0 : 0 ≤ P := by unfold P; positivity
  have Q0 : 0 ≤ Q := by unfold Q; positivity
  have xBound : (X : ℝ) ≤ 4 * x := by
    have division : (((2 * A) / g : ℕ) : ℝ) * g ≤ 2 * (A : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (2 * A) g
    have oneBound : 1 ≤ 2 * x := by
      unfold x
      rw [← mul_div_assoc]
      exact (le_div_iff₀ gReal).mpr (by simpa using (show (g : ℝ) ≤ 2 * (A : ℝ) by exact_mod_cast gUpper))
    have half : (((2 * A) / g : ℕ) : ℝ) ≤ 2 * x := by
      unfold x
      rw [← mul_div_assoc]
      exact (le_div_iff₀ gReal).mpr division
    unfold X
    push_cast
    linarith only [oneBound, half]
  have weightBound (d : ℕ) (member : d ∈ Ico D (2 * D)) :
      tailWeight R g f d ≤ 2 * (g.gcd f : ℝ) / Z := by
    have dBound : (D : ℝ) ≤ d := by exact_mod_cast (mem_Ico.mp member).1
    unfold tailWeight
    push_cast
    apply div_le_div_of_nonneg_left (by positivity) ZPos
    unfold Z
    rw [mul_comm (d : ℝ)]
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_left dBound gReal.le)
  have energyBound (d : ℕ) (member : d ∈ Ico D (2 * D)) :
      blockEnergy n A U g d ≤ (4 * Real.sqrt P) * Real.sqrt (J d) := by
    have dBound : (d : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast (mem_Ico.mp member).2.le
    have second : (X : ℝ) + d ≤ 4 * (x + D) := by linarith only [xBound, dBound, dReal]
    have J0 : 0 ≤ J d := integratedPrimitiveEnergy_nonnegative _ _ _
    have within : (X : ℝ) * ((X : ℝ) + d) * I * J d ≤ 16 * P * J d := by
      calc
        _ ≤ ((4 * x) * (4 * (x + D))) * I * J d := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul xBound second (by positivity) (by positivity)) I0) J0
        _ = _ := by unfold P; ring
    calc
      _ ≤ Real.sqrt (16 * P * J d) := Real.sqrt_le_sqrt within
      _ = _ := by rw [Real.sqrt_mul (by positivity : 0 ≤ 16 * P), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]; norm_num
  have energySum := sum_sqrt_dyadic_energy_le Y U D dPos
  have sqrtFactor : Real.sqrt P * Real.sqrt Q = I * Real.sqrt V := by
    rw [← Real.sqrt_mul P0]
    have factor : P * Q = I ^ 2 * V := by unfold P Q V; ring
    rw [factor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq I0]
  have cost := dyadic_cost_le (A : ℝ) (g : ℝ) (D : ℝ) (Y : ℝ) (R : ℝ) aReal
    (by exact_mod_cast gPos) dReal yPos rReal
  have nBound : (A : ℝ) * (Y : ℝ) ≤ n := by
    rw [mul_comm]
    exact_mod_cast Nat.div_mul_le_self n A
  have middle : Real.sqrt (A : ℝ) * (Y : ℝ) ≤ (n : ℝ) / Real.sqrt A := by
    apply (le_div_iff₀ aSqrt).mpr
    calc
      _ = (A : ℝ) * (Y : ℝ) := by
        calc
          _ = (Real.sqrt (A : ℝ)) ^ 2 * (Y : ℝ) := by ring
          _ = _ := by rw [Real.sq_sqrt aReal.le]
      _ ≤ _ := nBound
  have endTerm : Real.sqrt (A : ℝ) * Real.sqrt (Y : ℝ) * D ≤ Real.sqrt (n : ℝ) * M := by
    rw [← Real.sqrt_mul aReal.le]
    exact mul_le_mul (Real.sqrt_le_sqrt nBound) (by exact_mod_cast dUpper)
      (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have fourthTerm : (A : ℝ) * Real.sqrt (Y : ℝ) * Real.sqrt D ≤
      Real.sqrt (n : ℝ) * Real.sqrt A * Real.sqrt M := by
    have xy : Real.sqrt (A : ℝ) * Real.sqrt (Y : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_mul aReal.le]
      exact Real.sqrt_le_sqrt nBound
    calc
      _ = (Real.sqrt (A : ℝ) * Real.sqrt Y) * Real.sqrt A * Real.sqrt D := by
        calc
          _ = (Real.sqrt (A : ℝ)) ^ 2 * Real.sqrt Y * Real.sqrt D := by rw [Real.sq_sqrt aReal.le]
          _ = _ := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right xy (Real.sqrt_nonneg _))
        (Real.sqrt_le_sqrt (by exact_mod_cast dUpper)) (Real.sqrt_nonneg _) (by positivity)
  have simplified : Real.sqrt V / Z ≤ (2 / ((g : ℝ) * Real.sqrt g)) * tailShape n A M R := by
    refine cost.trans ?_
    unfold tailShape
    have first : (A : ℝ) * (Y : ℝ) / Real.sqrt R ≤ (n : ℝ) / Real.sqrt R :=
      div_le_div_of_nonneg_right nBound (Real.sqrt_nonneg _)
    have combined := add_le_add (add_le_add (add_le_add first middle) endTerm) fourthTerm
    calc
      _ = (2 / ((g : ℝ) * Real.sqrt g)) *
          ((A : ℝ) * (Y : ℝ) / Real.sqrt R + Real.sqrt (A : ℝ) * (Y : ℝ) +
            Real.sqrt (A : ℝ) * Real.sqrt (Y : ℝ) * D + (A : ℝ) * Real.sqrt (Y : ℝ) * Real.sqrt D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left combined (by positivity)
  have logBound : L ≤ logBudget n := by
    have yBound : (Y : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n A
    exact (Real.log_le_log (by positivity) (by linarith only [yBound])).trans
      (le_add_of_nonneg_left zero_le_one)
  have massBound : I ≤ 8 * logBudget n :=
    (integral_prefixMajorant_le Y).trans (mul_le_mul_of_nonneg_left logBound (by norm_num))
  calc
    _ ≤ ∑ d ∈ Ico D (2 * D), (2 * (g.gcd f : ℝ) / Z * (4 * Real.sqrt P)) * Real.sqrt (J d) := by
      refine sum_le_sum fun d member => ?_
      rw [mul_assoc]
      exact mul_le_mul (weightBound d member) (energyBound d member)
        (blockEnergy_nonnegative n A U g d) (by positivity)
    _ ≤ (2 * (g.gcd f : ℝ) / Z * (4 * Real.sqrt P)) * (16 * L * Real.sqrt Q) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left energySum (by positivity)
    _ = 128 * L * I * (g.gcd f : ℝ) * (Real.sqrt V / Z) := by
      calc
        _ = 128 * L * (g.gcd f : ℝ) / Z * (Real.sqrt P * Real.sqrt Q) := by ring
        _ = _ := by rw [sqrtFactor]; ring
    _ ≤ 128 * logBudget n * (8 * logBudget n) * (g.gcd f : ℝ) *
        ((2 / ((g : ℝ) * Real.sqrt g)) * tailShape n A M R) := by
      have bNonnegative : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left logBound (by norm_num)) massBound I0 (by positivity))
            (Nat.cast_nonneg _))
        simplified (div_nonneg (Real.sqrt_nonneg _) ZPos.le) (by positivity)
    _ = _ := by ring


end
end SixCellLowEnergyTail

end

section

open Filter Topology DyadicMixedB4ArcGeometry

namespace SixCellLowScale

noncomputable section

def cutoffU (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
def cutoffB (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
def cutoffR (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 9 : ℝ)⌋₊
def maximumStep (n : ℕ) : ℕ := cutoffU n * cutoffB n
def cutoffH (n : ℕ) : ℕ := 256 * cutoffB n * (Nat.log 2 (n + 2)) ^ 2

theorem maximumStep_le_power (n : ℕ) (nPositive : 0 < n) :
    (maximumStep n : ℝ) ≤ (n : ℝ) ^ (19 / 48 : ℝ) := by
  have u : (cutoffU n : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := Nat.floor_le (by positivity)
  have b : (cutoffB n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  unfold maximumStep
  push_cast
  calc
    _ ≤ (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num

theorem floor_half_le {x : ℝ} (xLower : 1 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  by_cases small : x ≤ 2
  · have floorLower : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.le_floor (n := 1) (by simpa using xLower))
    linarith only [small, floorLower]
  · have floorBound := Nat.lt_floor_add_one x
    linarith only [floorBound, lt_of_not_ge small]

theorem cutoffs_ordered (n : ℕ) (nPositive : 0 < n) :
    1 ≤ cutoffR n ∧ cutoffR n ≤ cutoffB n ∧ cutoffB n ≤ maximumStep n ∧ maximumStep n ≤ n := by
  have nReal : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have Upositive : 1 ≤ cutoffU n := Nat.le_floor (Real.one_le_rpow nReal (by norm_num))
  refine ⟨Nat.le_floor (Real.one_le_rpow nReal (by norm_num)), ?_, ?_, ?_⟩
  · exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le nReal (by norm_num))
  · exact Nat.le_mul_of_pos_left (cutoffB n) Upositive
  · exact_mod_cast (maximumStep_le_power n nPositive).trans ((Real.rpow_le_rpow_of_exponent_le nReal
      (by norm_num : (19 / 48 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))

/-- The logarithm comparison adapts the corresponding estimate in
goldbach-proofs PR #2468, revision 3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0). -/
theorem log2_le_four_log (n : ℕ) (hn : 2 ≤ n) : (Nat.log 2 (n + 2) : ℝ) ≤ 4 * Real.log n := by
  have hb := Real.natLog_le_logb (n + 2) 2
  rw [Real.logb] at hb
  push_cast at hb
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have square : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) (show 0 ≤ (n : ℝ) + 1 by positivity)]
  have logarithm := Real.log_le_log (by positivity : 0 < (n : ℝ) + 2) square
  rw [Real.log_pow] at logarithm
  norm_num at logarithm
  have divided := (le_div_iff₀ (by linarith : 0 < Real.log 2)).mp hb
  have multiplied := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Nat.log 2 (n + 2)) : (0 : ℝ) ≤ _)
  linarith only [logarithm, divided, multiplied]

theorem cutoffR_covered (n : ℕ) (nPositive : 0 < n) :
    (cutoffR n : ℝ) * n * radius (maximumStep n) ≤ cutoffH n := by
  have nReal : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have nRealPositive : (0 : ℝ) < n := by exact_mod_cast nPositive
  have uLower : (n : ℝ) ^ (1 / 16 : ℝ) / 2 ≤ cutoffU n := floor_half_le (Real.one_le_rpow nReal (by norm_num))
  have bLower : (n : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ cutoffB n := floor_half_le (Real.one_le_rpow nReal (by norm_num))
  have logLower : (1 : ℝ) ≤ Nat.log 2 (n + 2) := by
    exact_mod_cast Nat.log_pos (by decide : 1 < 2) (by omega : 2 ≤ n + 2)
  have rUpper : (cutoffR n : ℝ) ≤ (n : ℝ) ^ (1 / 9 : ℝ) := Nat.floor_le (by positivity)
  have MPositive : 0 < maximumStep n := by have := cutoffs_ordered n nPositive; omega
  have coverLower : (64 : ℝ) * (n : ℝ) ^ (9 / 8 : ℝ) ≤ 8 * (maximumStep n : ℝ) ^ 2 * (cutoffH n : ℝ) := by
    have uPower : ((n : ℝ) ^ (1 / 16 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul nRealPositive.le]
      norm_num
    have bPower : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul nRealPositive.le]
      norm_num
    calc
      _ = 2048 * ((n : ℝ) ^ (1 / 16 : ℝ) / 2) ^ 2 * ((n : ℝ) ^ (1 / 3 : ℝ) / 2) ^ 3 := by
        rw [div_pow, div_pow, uPower, bPower]
        have exponent : (n : ℝ) ^ (9 / 8 : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) := by
          calc
            _ = (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add nRealPositive]; norm_num
            _ = _ := by rw [Real.rpow_one]
        rw [exponent]
        ring
      _ ≤ 2048 * (cutoffU n : ℝ) ^ 2 * (cutoffB n : ℝ) ^ 3 := by gcongr
      _ ≤ 2048 * (cutoffU n : ℝ) ^ 2 * (cutoffB n : ℝ) ^ 3 * (Nat.log 2 (n + 2) : ℝ) ^ 2 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ logLower)
      _ = _ := by unfold maximumStep cutoffH; push_cast; ring
  have coverUpper : (cutoffR n : ℝ) * n ≤ (n : ℝ) ^ (9 / 8 : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ (1 / 9 : ℝ) * n := mul_le_mul_of_nonneg_right rUpper nRealPositive.le
      _ = (n : ℝ) ^ (10 / 9 : ℝ) := by
        calc
          _ = (n : ℝ) ^ (1 / 9 : ℝ) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add nRealPositive]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le nReal (by norm_num)
  unfold radius
  rw [mul_one_div]
  apply (div_le_iff₀ (show 0 < 8 * (maximumStep n : ℝ) ^ 2 by positivity)).mpr
  exact coverUpper.trans ((le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 64)).trans
    (by simpa only [mul_comm (cutoffH n : ℝ)] using coverLower))

theorem eventually_small_width : ∀ᶠ n : ℕ in atTop, 4 * cutoffH n * maximumStep n ≤ n := by
  have limit : Tendsto (fun n : ℕ => (Real.log n) ^ 2 / (n : ℝ) ^ (13 / 48 : ℝ)) atTop (𝓝 0) := by
    have asymptotic := (isLittleO_log_rpow_rpow_atTop (2 : ℕ) (show (0 : ℝ) < 13 / 48 by norm_num)).tendsto_div_nhds_zero
    simpa only [Real.rpow_natCast, Function.comp_def] using asymptotic.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, limit.eventually_lt_const (show (0 : ℝ) < 1 / 16384 by norm_num)] with n hn small
  have nPositive : 0 < n := by omega
  have nRealPositive : (0 : ℝ) < n := by exact_mod_cast nPositive
  have bUpper : (cutoffB n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have stepUpper := maximumStep_le_power n nPositive
  have logUpper := log2_le_four_log n hn
  have asReal : (4 : ℝ) * (cutoffH n : ℝ) * maximumStep n ≤ n := by
    calc
      _ = 1024 * (cutoffB n : ℝ) * (Nat.log 2 (n + 2) : ℝ) ^ 2 * (maximumStep n : ℝ) := by
        unfold cutoffH
        push_cast
        ring
      _ ≤ 1024 * ((n : ℝ) ^ (1 / 3 : ℝ)) * (4 * Real.log n) ^ 2 * ((n : ℝ) ^ (19 / 48 : ℝ)) := by gcongr
      _ = (n : ℝ) ^ (35 / 48 : ℝ) * (16384 * (Real.log n) ^ 2) := by
        have exponent : (n : ℝ) ^ (35 / 48 : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (19 / 48 : ℝ) := by
          rw [← Real.rpow_add nRealPositive]
          norm_num
        rw [exponent]
        ring
      _ ≤ (n : ℝ) ^ (35 / 48 : ℝ) * (n : ℝ) ^ (13 / 48 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have absorbed := (div_lt_iff₀ (show 0 < (n : ℝ) ^ (13 / 48 : ℝ) by positivity)).mp small
        linarith only [absorbed]
      _ = _ := by rw [← Real.rpow_add nRealPositive]; norm_num
  exact_mod_cast asReal


end
end SixCellLowScale

end

section

open SixCellLowEnergyTail SixCellLowScale

namespace SixCellLowTailScale

noncomputable section

theorem log_le_logBudget {m n : ℕ} (mPositive : 0 < m) (upper : m ≤ n) :
    Real.log m ≤ logBudget n := by
  have mReal : (0 : ℝ) < m := by exact_mod_cast mPositive
  have mUpper : (m : ℝ) ≤ n := by exact_mod_cast upper
  exact (Real.log_le_log mReal (by linarith)).trans (le_add_of_nonneg_left zero_le_one)

theorem natLog_succ_le {m n : ℕ} (nLower : 2 ≤ n) (mBound : m ≤ n) :
    (Nat.log 2 m : ℝ) + 1 ≤ 5 * logBudget n := by
  have hlog := log2_le_four_log n nLower
  have hmono : (Nat.log 2 m : ℝ) ≤ Nat.log 2 (n + 2) := by
    exact_mod_cast Nat.log_mono_right (mBound.trans (Nat.le_add_right n 2))
  have hle := log_le_logBudget (by omega : 0 < n) (le_refl n)
  linarith only [hlog, hmono, hle, one_le_logBudget n]

theorem one_add_log_step_le (n : ℕ) (nPositive : 0 < n) :
    1 + Real.log (maximumStep n : ℝ) ≤ logBudget n := by
  obtain ⟨rPositive, rBound, bBound, mBound⟩ := cutoffs_ordered n nPositive
  have mPositive := rPositive.trans (rBound.trans bBound)
  have positive : (0 : ℝ) < maximumStep n := by exact_mod_cast mPositive
  have upper : (maximumStep n : ℝ) ≤ n := by exact_mod_cast mBound
  exact add_le_add_right (Real.log_le_log positive (by linarith only [upper])) 1

theorem maximumStep_divisor_lower (n : ℕ) (nPositive : 0 < n) :
    (n : ℝ) ^ (19 / 48 : ℝ) / 4 ≤ (maximumStep n : ℝ) := by
  have nLower : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have nReal : (0 : ℝ) < n := by exact_mod_cast nPositive
  have u : (n : ℝ) ^ (1 / 16 : ℝ) / 2 ≤ cutoffU n :=
    floor_half_le (Real.one_le_rpow nLower (by norm_num))
  have b : (n : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ cutoffB n :=
    floor_half_le (Real.one_le_rpow nLower (by norm_num))
  calc
    _ = ((n : ℝ) ^ (1 / 16 : ℝ) / 2) * ((n : ℝ) ^ (1 / 3 : ℝ) / 2) := by
      rw [div_mul_div_comm, ← Real.rpow_add nReal]; norm_num
    _ ≤ _ := by unfold maximumStep; push_cast; gcongr

theorem sqrt_mul_maximumStep_le (n : ℕ) (nPositive : 0 < n) :
    Real.sqrt (n : ℝ) * (maximumStep n : ℝ) ≤ (n : ℝ) ^ (31 / 32 : ℝ) := by
  have nLower : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have nReal : (0 : ℝ) < n := by exact_mod_cast nPositive
  calc
    _ ≤ Real.sqrt (n : ℝ) * (n : ℝ) ^ (19 / 48 : ℝ) :=
      mul_le_mul_of_nonneg_left (maximumStep_le_power n nPositive) (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add nReal]
      exact Real.rpow_le_rpow_of_exponent_le nLower (by norm_num)

private theorem div_sqrt_le_power (n b : ℕ) (nPositive : 0 < n) (bPositive : 0 < b)
    (a : ℝ) (lower : (n : ℝ) ^ (2 * a) / 4 ≤ b) :
    (n : ℝ) / Real.sqrt b ≤ 2 * (n : ℝ) ^ (1 - a) := by
  have nReal : (0 : ℝ) < n := by exact_mod_cast nPositive
  have bReal : (0 : ℝ) < b := by exact_mod_cast bPositive
  have rootLower : (n : ℝ) ^ a / 2 ≤ Real.sqrt b := by
    calc
      _ = Real.sqrt (((n : ℝ) ^ a / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := by
        apply Real.sqrt_le_sqrt
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul nReal.le, mul_comm a, show (↑(2 : ℕ) : ℝ) = 2 by norm_cast]
        norm_num
        exact lower
  apply (div_le_iff₀ (Real.sqrt_pos_of_pos bReal)).mpr
  calc
    _ = 2 * (n : ℝ) ^ (1 - a) * ((n : ℝ) ^ a / 2) := by
      have product := (Real.rpow_add nReal (1 - a) a).symm
      rw [sub_add_cancel, Real.rpow_one] at product
      calc
        _ = (n : ℝ) ^ (1 - a) * (n : ℝ) ^ a := product.symm
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left rootLower (by positivity)

theorem tailShape_scale_le {n A : ℕ} (nPositive : 0 < n) (aPositive : 0 < A)
    (aUpper : A ≤ ⌊(n : ℝ) ^ (55 / 96 : ℝ)⌋₊) (uLower : cutoffU n < 2 * A) :
    tailShape n A (maximumStep n) (cutoffR n) ≤ 6 * (n : ℝ) ^ (63 / 64 : ℝ) := by
  have nLower : (1 : ℝ) ≤ n := by exact_mod_cast nPositive
  have nReal : (0 : ℝ) < n := by exact_mod_cast nPositive
  have uReal : (cutoffU n : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast uLower.le
  have lowerU : (n : ℝ) ^ (1 / 16 : ℝ) / 2 ≤ cutoffU n :=
    floor_half_le (Real.one_le_rpow nLower (by norm_num))
  have lowerR : (n : ℝ) ^ (1 / 9 : ℝ) / 2 ≤ cutoffR n :=
    floor_half_le (Real.one_le_rpow nLower (by norm_num))
  have rPos := (cutoffs_ordered n nPositive).1
  have first : (n : ℝ) / Real.sqrt (cutoffR n) ≤ 2 * (n : ℝ) ^ (31 / 32 : ℝ) := by
    refine (div_sqrt_le_power n (cutoffR n) nPositive rPos (1 / 18) ?_).trans ?_
    · rw [show (2 : ℝ) * (1 / 18) = 1 / 9 by norm_num]
      linarith only [lowerR, Real.rpow_nonneg nReal.le (1 / 9 : ℝ)]
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le nLower (by norm_num)) (by norm_num)
  have second : (n : ℝ) / Real.sqrt (A : ℝ) ≤ 2 * (n : ℝ) ^ (31 / 32 : ℝ) := by
    simpa only [show (1 : ℝ) - 1 / 32 = 31 / 32 by norm_num] using
      (div_sqrt_le_power n A nPositive aPositive (1 / 32) (by
        rw [show (2 : ℝ) * (1 / 32) = 1 / 16 by norm_num]
        linarith only [uReal, lowerU]))
  have third : Real.sqrt (n : ℝ) * (maximumStep n : ℝ) ≤ (n : ℝ) ^ (31 / 32 : ℝ) := by
    calc
      _ ≤ Real.sqrt (n : ℝ) * (n : ℝ) ^ (19 / 48 : ℝ) :=
        mul_le_mul_of_nonneg_left (maximumStep_le_power n nPositive) (Real.sqrt_nonneg _)
      _ ≤ _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add nReal]
        exact Real.rpow_le_rpow_of_exponent_le nLower (by norm_num)
  have boundA : (A : ℝ) ≤ (n : ℝ) ^ (55 / 96 : ℝ) :=
    (show (A : ℝ) ≤ (⌊(n : ℝ) ^ (55 / 96 : ℝ)⌋₊ : ℝ) by exact_mod_cast aUpper).trans
      (Nat.floor_le (by positivity))
  have fourth : Real.sqrt (n : ℝ) * Real.sqrt A * Real.sqrt (maximumStep n) ≤
      (n : ℝ) ^ (63 / 64 : ℝ) := by
    calc
      _ ≤ Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) ^ (55 / 96 : ℝ)) *
            Real.sqrt ((n : ℝ) ^ (19 / 48 : ℝ)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt boundA) (Real.sqrt_nonneg _))
          (Real.sqrt_le_sqrt (maximumStep_le_power n nPositive)) (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul nReal.le, ← Real.rpow_mul nReal.le,
          ← Real.rpow_add nReal, ← Real.rpow_add nReal]
        norm_num
  have enlarge : (n : ℝ) ^ (31 / 32 : ℝ) ≤ (n : ℝ) ^ (63 / 64 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le nLower (by norm_num)
  unfold tailShape
  linarith only [first, second, third, fourth, enlarge]


end
end SixCellLowTailScale

end

section

open Finset

namespace SixCellLowGcdSeries

noncomputable section

def gcdSeriesConstant : ℝ := ∑' j : ℕ, (j : ℝ) ^ (-3 / 2 : ℝ)

theorem gcdSeriesConstant_nonnegative : 0 ≤ gcdSeriesConstant :=
  tsum_nonneg (fun j => Real.rpow_nonneg (Nat.cast_nonneg j) _)

theorem inverse_sqrt_product_eq_rpow {g : ℕ} (gPositive : 0 < g) :
    ((g : ℝ) * Real.sqrt g)⁻¹ = (g : ℝ) ^ (-3 / 2 : ℝ) := by
  have nonnegative : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have positive : (0 : ℝ) < g := by exact_mod_cast gPositive
  rw [Real.sqrt_eq_rpow]
  nth_rw 1 [← Real.rpow_one (g : ℝ)]
  rw [← Real.rpow_add positive, ← Real.rpow_neg nonnegative]
  norm_num

theorem sum_rpow_multiples (h G : ℕ) (hPositive : 0 < h) :
    (∑ g ∈ (Icc 1 G).filter (fun g => h ∣ g), (g : ℝ) ^ (-3 / 2 : ℝ)) =
      (h : ℝ) ^ (-3 / 2 : ℝ) * ∑ k ∈ Icc 1 (G / h), (k : ℝ) ^ (-3 / 2 : ℝ) := by
  rw [mul_sum]
  symm
  apply sum_bij (fun k _ => h * k)
  · intro k member
    obtain ⟨lower, upper⟩ := mem_Icc.mp member
    have productUpper : k * h ≤ G := (Nat.le_div_iff_mul_le hPositive).mp upper
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hPositive lower, by simpa [mul_comm] using productUpper⟩,
      dvd_mul_right h k⟩
  · intro k _ k' _ same
    exact Nat.eq_of_mul_eq_mul_left hPositive same
  · intro g member
    obtain ⟨inIcc, k, identity⟩ := mem_filter.mp member
    obtain ⟨lower, upper⟩ := mem_Icc.mp inIcc
    have productLower : 0 < h * k := identity ▸ lower
    have productUpper : k * h ≤ G := by simpa [identity, Nat.mul_comm] using upper
    exact ⟨k, mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left productLower,
      (Nat.le_div_iff_mul_le hPositive).mpr productUpper⟩, identity.symm⟩
  · intro k _
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

theorem gcd_sqrt_reciprocal_sum_le (f G : ℕ) (fPositive : 0 < f) :
    (∑ g ∈ Icc 1 G, (g.gcd f : ℝ) / ((g : ℝ) * Real.sqrt g)) ≤
      gcdSeriesConstant * (f.divisors.card : ℝ) := by
  let series (g : ℕ) := (g : ℝ) ^ (-3 / 2 : ℝ)
  have sNonnegative (g : ℕ) : 0 ≤ series g := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have summable : Summable series := Real.summable_nat_rpow.mpr (by norm_num)
  calc
    _ ≤ ∑ g ∈ Icc 1 G, ∑ h ∈ f.divisors, if h ∣ g then (h : ℝ) * series g else 0 := by
      refine sum_le_sum fun g member => ?_
      have gPositive := (mem_Icc.mp member).1
      have gcdMember : g.gcd f ∈ f.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right g f, fPositive.ne'⟩
      rw [div_eq_mul_inv, inverse_sqrt_product_eq_rpow gPositive]
      have term := single_le_sum (s := f.divisors)
        (f := fun h => if h ∣ g then (h : ℝ) * series g else 0)
        (fun h _ => by
          split_ifs
          · exact mul_nonneg (Nat.cast_nonneg _) (sNonnegative g)
          · exact le_rfl) gcdMember
      simpa only [if_pos (Nat.gcd_dvd_left g f), series] using term
    _ = ∑ h ∈ f.divisors, (h : ℝ) * ∑ g ∈ (Icc 1 G).filter (fun g => h ∣ g), series g := by
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      rw [mul_sum, sum_filter]
    _ ≤ ∑ _ ∈ f.divisors, gcdSeriesConstant := by
      refine sum_le_sum fun h member => ?_
      have hPositive := Nat.pos_of_mem_divisors member
      have hReal : (1 : ℝ) ≤ h := by exact_mod_cast hPositive
      have coeff : (h : ℝ) * (h : ℝ) ^ (-3 / 2 : ℝ) ≤ 1 := by
        have positive : (0 : ℝ) < h := by positivity
        nth_rw 1 [← Real.rpow_one (h : ℝ)]
        rw [← Real.rpow_add positive]
        exact (Real.rpow_le_rpow_of_exponent_le hReal (by norm_num : (1 + -3 / 2 : ℝ) ≤ 0)).trans_eq
          (Real.rpow_zero _)
      unfold series
      rw [sum_rpow_multiples h G hPositive, ← mul_assoc]
      exact (mul_le_of_le_one_left (sum_nonneg fun k _ => sNonnegative k) coeff).trans
        (summable.sum_le_tsum _ fun k _ => sNonnegative k)
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]


end
end SixCellLowGcdSeries

end

section

open Finset

namespace SixCellLowDyadicPartition

def dyadicIndices (N : ℕ) : Finset ℕ := range (Nat.log 2 N + 1)

def dyadicBase (k : ℕ) : ℕ := 2 ^ k

theorem dyadicBase_positive (k : ℕ) : 0 < dyadicBase k :=
  Nat.pow_pos (by decide)

theorem dyadicBase_le {k N : ℕ} (nPositive : 0 < N) (membership : k ∈ dyadicIndices N) :
    dyadicBase k ≤ N := by
  have exponent : k ≤ Nat.log 2 N := Nat.le_of_lt_succ (mem_range.mp membership)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) exponent).trans (Nat.pow_log_le_self 2 nPositive.ne')

theorem mem_dyadicInterval {a k : ℕ} (aPositive : 0 < a) (logExact : Nat.log 2 a = k) :
    a ∈ Ico (dyadicBase k) (2 * dyadicBase k) := by
  subst k
  refine mem_Ico.mpr ⟨Nat.pow_log_le_self 2 aPositive.ne', ?_⟩
  unfold dyadicBase
  rw [← Nat.pow_succ']
  exact Nat.lt_pow_succ_log_self (by decide) _

theorem dyadic_sum_partition {R : Type*} [AddCommMonoid R] (s : Finset ℕ) (N : ℕ)
    (upper : ∀ a ∈ s, a ≤ N) (term : ℕ → R) :
    (∑ a ∈ s, term a) = ∑ k ∈ dyadicIndices N, ∑ a ∈ s.filter (fun a => Nat.log 2 a = k), term a :=
  (sum_fiberwise_of_maps_to (fun a member => mem_range.mpr
    (Nat.lt_succ_of_le (Nat.log_mono_right (upper a member)))) term).symm


end SixCellLowDyadicPartition

end

section

open Finset SixCellLowScale SixCellLowEnergyTail SixCellLowTailScale
open SixCellLowDyadicPartition SixCellLowGcdSeries DyadicMixedB4BilinearEnergy

namespace SixCellLowTailAggregate

noncomputable section

theorem sum_energy_tails_le {n A : ℕ} (nLower : 2 ≤ n) (aPositive : 0 < A)
    (aUpper : A ≤ ⌊(n : ℝ) ^ (55 / 96 : ℝ)⌋₊) (uLower : cutoffU n < 2 * A)
    {T : ℝ} (TNonnegative : 0 ≤ T) (tBound : ∀ m ≤ n, (m.divisors.card : ℝ) ≤ T) :
    (∑ g ∈ Icc 1 (2 * A), ∑ d ∈ Icc 1 (maximumStep n), ∑ f ∈ n.divisors,
      tailWeight (cutoffR n) g f d * blockEnergy n A (cutoffU n) g d) ≤
      61440 * gcdSeriesConstant * T ^ 2 * logBudget n ^ 3 * (n : ℝ) ^ (63 / 64 : ℝ) := by
  let M := maximumStep n
  let R := cutoffR n
  let term (g f d : ℕ) := tailWeight R g f d * blockEnergy n A (cutoffU n) g d
  let C := 2048 * logBudget n ^ 2
  let F (g f : ℕ) := (g.gcd f : ℝ) / ((g : ℝ) * Real.sqrt g)
  let H := tailShape n A M R
  let C' := C * (5 * logBudget n) * H
  have nPositive : 0 < n := by omega
  have MBound : M ≤ n := (cutoffs_ordered n nPositive).2.2.2
  have RPositive : 0 < R := (cutoffs_ordered n nPositive).1
  have MPositive : 0 < M := RPositive.trans_le
    ((cutoffs_ordered n nPositive).2.1.trans (cutoffs_ordered n nPositive).2.2.1)
  have C0 : 0 ≤ C := by unfold C; positivity
  have B0 : 0 ≤ logBudget n := zero_le_one.trans (one_le_logBudget n)
  have H0 : 0 ≤ H := tailShape_nonnegative _ _ _ _
  have C'0 : 0 ≤ C' := by unfold C'; positivity
  have F0 (g f : ℕ) : 0 ≤ F g f := by unfold F; positivity
  have term0 (g f d : ℕ) : 0 ≤ term g f d :=
    mul_nonneg (tailWeight_nonnegative _ _ _ _) (blockEnergy_nonnegative _ _ _ _ _)
  have row (g f : ℕ) (gMem : g ∈ Icc 1 (2 * A)) :
      (∑ d ∈ Icc 1 M, term g f d) ≤ C' * F g f := by
    have each (k : ℕ) (kMem : k ∈ dyadicIndices M) :
        (∑ d ∈ (Icc 1 M).filter (fun d => Nat.log 2 d = k), term g f d) ≤ C * F g f * H := by
      let D := dyadicBase k
      have anyMem : (Icc 1 M).filter (fun d => Nat.log 2 d = k) ⊆ Ico D (2 * D) := by
        intro d member
        obtain ⟨dRange, logExact⟩ := mem_filter.mp member
        exact mem_dyadicInterval (mem_Icc.mp dRange).1 logExact
      exact (sum_le_sum_of_subset_of_nonneg anyMem (fun d _ _ => term0 g f d)).trans
        (energy_tail_in_dyad_le n A (cutoffU n) R M g f D aPositive (mem_Icc.mp gMem).1
          (mem_Icc.mp gMem).2 (dyadicBase_positive k) RPositive (dyadicBase_le MPositive kMem)
          (by
            have power : (n : ℝ) ^ (55 / 96 : ℝ) ≤ (n : ℝ) := by
              simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
                (show (1 : ℝ) ≤ n by exact_mod_cast nPositive) (show (55 / 96 : ℝ) ≤ 1 by norm_num)
            have bound := (Nat.floor_le (show 0 ≤ (n : ℝ) ^ (55 / 96 : ℝ) by positivity)).trans power
            exact aUpper.trans (by exact_mod_cast bound)))
    rw [dyadic_sum_partition _ M (fun d member => (mem_Icc.mp member).2)]
    calc
      _ ≤ ∑ _ ∈ dyadicIndices M, C * F g f * H := sum_le_sum each
      _ = ((Nat.log 2 M : ℝ) + 1) * (C * F g f * H) := by
        simp [dyadicIndices, nsmul_eq_mul]
      _ ≤ (5 * logBudget n) * (C * F g f * H) :=
        mul_le_mul_of_nonneg_right (natLog_succ_le nLower MBound) (by positivity)
      _ = _ := by unfold C'; ring
  have divSum : (∑ f ∈ n.divisors, ∑ g ∈ Icc 1 (2 * A), F g f) ≤ gcdSeriesConstant * T ^ 2 := by
    calc
      _ ≤ ∑ f ∈ n.divisors, gcdSeriesConstant * (f.divisors.card : ℝ) :=
        sum_le_sum fun f member => gcd_sqrt_reciprocal_sum_le f (2 * A) (Nat.pos_of_mem_divisors member)
      _ ≤ ∑ _ ∈ n.divisors, gcdSeriesConstant * T :=
        sum_le_sum fun f member => mul_le_mul_of_nonneg_left (tBound _ (Nat.divisor_le member))
          gcdSeriesConstant_nonnegative
      _ ≤ T * (gcdSeriesConstant * T) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (tBound n le_rfl) (mul_nonneg gcdSeriesConstant_nonnegative TNonnegative)
      _ = _ := by ring
  change (∑ g ∈ Icc 1 (2 * A), ∑ d ∈ Icc 1 M, ∑ f ∈ n.divisors, term g f d) ≤ _
  calc
    _ = ∑ g ∈ Icc 1 (2 * A), ∑ f ∈ n.divisors, ∑ d ∈ Icc 1 M, term g f d :=
      sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ g ∈ Icc 1 (2 * A), ∑ f ∈ n.divisors, C' * F g f :=
      sum_le_sum fun g member => sum_le_sum fun f _ => row g f member
    _ = C' * ∑ f ∈ n.divisors, ∑ g ∈ Icc 1 (2 * A), F g f := by
      simp only [mul_sum]
      exact sum_comm
    _ ≤ C' * (gcdSeriesConstant * T ^ 2) := mul_le_mul_of_nonneg_left divSum C'0
    _ = (C * (5 * logBudget n) * (gcdSeriesConstant * T ^ 2)) * H := by unfold C'; ring
    _ ≤ (C * (5 * logBudget n) * (gcdSeriesConstant * T ^ 2)) * (6 * (n : ℝ) ^ (63 / 64 : ℝ)) :=
      mul_le_mul_of_nonneg_left (tailShape_scale_le nPositive aPositive aUpper uLower)
        (mul_nonneg (by positivity) (mul_nonneg gcdSeriesConstant_nonnegative (sq_nonneg _)))
    _ = _ := by unfold C; ring


end
end SixCellLowTailAggregate

end

section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace SixCellLowArithmetic

theorem finite_divisor_hyperbola {R : Type*} [AddCommMonoid R] (limit : ℕ)
    (term : ℕ → ℕ → R) :
    (∑ m ∈ Icc 1 limit, ∑ a ∈ m.divisors, term a (m / a)) =
      ∑ a ∈ Icc 1 limit, ∑ b ∈ Icc 1 (limit / a), term a b := by
  classical
  have divisorFilter (m : ℕ) (membership : m ∈ Icc 1 limit) :
      m.divisors = (Icc 1 limit).filter (fun a => a ∣ m) := by
    obtain ⟨positive, bounded⟩ := mem_Icc.mp membership
    ext a
    rw [mem_filter, mem_Icc]
    constructor
    · intro divisor
      have divides := Nat.dvd_of_mem_divisors divisor
      exact ⟨⟨Nat.pos_of_mem_divisors divisor, (Nat.le_of_dvd positive divides).trans bounded⟩,
        divides⟩
    · rintro ⟨_, divides⟩
      exact Nat.mem_divisors.mpr ⟨divides, (show 0 < m from positive).ne'⟩
  calc
    _ = ∑ m ∈ Icc 1 limit, ∑ a ∈ Icc 1 limit, if a ∣ m then term a (m / a) else 0 := by
      refine sum_congr rfl fun m membership => ?_
      rw [divisorFilter m membership, sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a membership => ?_
      have aPositive : 0 < a := (mem_Icc.mp membership).1
      let multiply : ℕ ↪ ℕ := ⟨fun b => a * b,
        fun _ _ equal => mul_left_cancel₀ aPositive.ne' equal⟩
      have multiples : (Icc 1 limit).filter (fun m => a ∣ m) =
          (Icc 1 (limit / a)).map multiply := by
        ext m
        simp only [mem_filter, mem_map]
        constructor
        · rintro ⟨inInterval, divides⟩
          obtain ⟨b, rfl⟩ := divides
          obtain ⟨mPositive, mBounded⟩ := mem_Icc.mp inInterval
          have bPositive : 0 < b := by
            by_contra! bZero
            have bEqualsZero : b = 0 := Nat.eq_zero_of_le_zero bZero
            simp [bEqualsZero] at mPositive
          have bBounded : b ≤ limit / a :=
            (Nat.le_div_iff_mul_le aPositive).mpr (by simpa only [mul_comm] using mBounded)
          exact ⟨b, mem_Icc.mpr ⟨bPositive, bBounded⟩, rfl⟩
        · rintro ⟨b, bInInterval, rfl⟩
          obtain ⟨bPositive, bBounded⟩ := mem_Icc.mp bInInterval
          change a * b ∈ Icc 1 limit ∧ a ∣ a * b
          have mBounded : a * b ≤ limit := by
            simpa only [mul_comm] using (Nat.le_div_iff_mul_le aPositive).mp bBounded
          exact ⟨mem_Icc.mpr ⟨Nat.mul_pos aPositive bPositive, mBounded⟩, dvd_mul_right a b⟩
      rw [← sum_filter, multiples, sum_map]
      refine sum_congr rfl fun b _ => ?_
      change term a ((a * b) / a) = term a b
      rw [Nat.mul_div_cancel_left _ aPositive]

theorem long_moebius_eq_negative_short {a cutoff : ℕ} (nonunit : a ≠ 1) :
    (∑ d ∈ a.divisors.filter (fun d => cutoff < d), (μ d : ℝ)) =
      -(∑ d ∈ a.divisors.filter (fun d => d ≤ cutoff), (μ d : ℝ)) := by
  have integerSum : (∑ d ∈ a.divisors, μ d) = 0 := by
    rw [← coe_mul_zeta_apply (f := μ), moebius_mul_coe_zeta, one_apply_ne nonunit]
  have realSum : (∑ d ∈ a.divisors, (μ d : ℝ)) = 0 := by
    exact_mod_cast integerSum
  have partition :
      (∑ d ∈ a.divisors.filter (fun d => cutoff < d), (μ d : ℝ)) +
      (∑ d ∈ a.divisors.filter (fun d => d ≤ cutoff), (μ d : ℝ)) = 0 := by
    rw [← realSum]
    simpa only [not_lt] using
      (sum_filter_add_sum_filter_not a.divisors (fun d => cutoff < d) (fun d => (μ d : ℝ)))
  exact (eq_neg_iff_add_eq_zero).mpr partition

theorem finite_divisor_triples {R : Type*} [AddCommMonoid R]
    (limit cutoff lower cofactorCap : ℕ) (cofactorCapLe : cofactorCap ≤ limit)
    (cofactorBound : ∀ a b : ℕ, lower < a → a * b ≤ limit → b ≤ cofactorCap)
    (term : ℕ → ℕ → ℕ → R) :
    (∑ m ∈ Icc 1 limit, ∑ a ∈ m.divisors,
      if lower < a ∧ cutoff < m / a then
        ∑ d ∈ a.divisors, if d ≤ cutoff then term d (m / a) (a / d) else 0
      else 0) =
      ∑ b ∈ Ioc cutoff cofactorCap, ∑ d ∈ Icc 1 (min cutoff (limit / b)),
        ∑ k ∈ Ioc (lower / d) (limit / (d * b)), term d b k := by
  classical
  let summand (b a : ℕ) : R :=
    if lower < a ∧ cutoff < b then
      ∑ d ∈ a.divisors, if d ≤ cutoff then term d b (a / d) else 0
    else 0
  have cofactorSubset : Ioc cutoff cofactorCap ⊆ Icc 1 limit := by
    intro b member
    obtain ⟨above, bounded⟩ := mem_Ioc.mp member
    exact mem_Icc.mpr ⟨(Nat.zero_le cutoff).trans_lt above, bounded.trans cofactorCapLe⟩
  have cofactorRestrict :
      (∑ b ∈ Icc 1 limit, ∑ a ∈ Icc 1 (limit / b), summand b a) =
        ∑ b ∈ Ioc cutoff cofactorCap, ∑ a ∈ Icc 1 (limit / b), summand b a := by
    symm
    refine sum_subset cofactorSubset fun b inOriginal outside => ?_
    refine sum_eq_zero fun a inRange => ?_
    apply ite_eq_right
    rintro ⟨above, bAbove⟩
    have bPositive : 0 < b := (mem_Icc.mp inOriginal).1
    have productBound := (Nat.le_div_iff_mul_le bPositive).mp (mem_Icc.mp inRange).2
    exact outside (mem_Ioc.mpr ⟨bAbove, cofactorBound a b above productBound⟩)
  calc
    _ = ∑ m ∈ Icc 1 limit, ∑ b ∈ m.divisors, summand b (m / b) := by
      refine sum_congr rfl fun m _ => ?_
      change (∑ a ∈ m.divisors, summand (m / a) a) = _
      rw [← Nat.sum_divisorsAntidiagonal (fun a b => summand b a),
        Nat.sum_divisorsAntidiagonal' (fun a b => summand b a)]
    _ = ∑ b ∈ Icc 1 limit, ∑ a ∈ Icc 1 (limit / b), summand b a :=
      finite_divisor_hyperbola limit summand
    _ = ∑ b ∈ Ioc cutoff cofactorCap, ∑ a ∈ Icc 1 (limit / b), summand b a := cofactorRestrict
    _ = _ := by
      refine sum_congr rfl fun b bMember => ?_
      have bAbove := (mem_Ioc.mp bMember).1
      let expanded (d k : ℕ) : R :=
        if d ≤ cutoff ∧ lower < d * k then term d b k else 0
      have row (a : ℕ) : summand b a = ∑ d ∈ a.divisors, expanded d (a / d) := by
        by_cases above : lower < a
        · simp only [summand, above, bAbove, and_self, ite_true]
          refine sum_congr rfl fun d divisor => ?_
          simp [expanded, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors divisor), above]
        · simp only [summand, above, false_and, ite_false]
          symm
          refine sum_eq_zero fun d divisor => ?_
          simp [expanded, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors divisor), above]
      have dFilter : (Icc 1 (limit / b)).filter (fun d => d ≤ cutoff) =
          Icc 1 (min cutoff (limit / b)) := by
        ext d
        simp only [mem_filter, mem_Icc, le_min_iff]
        tauto
      calc
        _ = ∑ a ∈ Icc 1 (limit / b), ∑ d ∈ a.divisors, expanded d (a / d) :=
          sum_congr rfl fun a _ => row a
        _ = ∑ d ∈ Icc 1 (limit / b), ∑ k ∈ Icc 1 ((limit / b) / d), expanded d k :=
          finite_divisor_hyperbola (limit / b) expanded
        _ = ∑ d ∈ Icc 1 (min cutoff (limit / b)),
            ∑ k ∈ Icc 1 ((limit / b) / d), if lower < d * k then term d b k else 0 := by
          rw [← dFilter, sum_filter]
          refine sum_congr rfl fun d _ => ?_
          by_cases small : d ≤ cutoff <;> simp [expanded, small]
        _ = _ := by
          refine sum_congr rfl fun d dMember => ?_
          have dPositive : 0 < d := (mem_Icc.mp dMember).1
          have kFilter : (Icc 1 ((limit / b) / d)).filter (fun k => lower < d * k) =
              Ioc (lower / d) (limit / (d * b)) := by
            ext k
            simp only [mem_filter, mem_Icc, mem_Ioc]
            rw [Nat.div_div_eq_div_mul, mul_comm b d]
            have lowerIff : lower < d * k ↔ lower / d < k := by
              rw [Nat.div_lt_iff_lt_mul dPositive, mul_comm k d]
            constructor
            · rintro ⟨⟨_, upper⟩, lowerBound⟩
              exact ⟨lowerIff.mp lowerBound, upper⟩
            · rintro ⟨lowerBound, upper⟩
              exact ⟨⟨(Nat.zero_le (lower / d)).trans_lt lowerBound, upper⟩,
                lowerIff.mpr lowerBound⟩
          rw [← sum_filter, kFilter]

def upperBandWeight {R : Type*} [Ring R] (cutoff lower : ℕ)
    (divisorWeight cofactorWeight : ℕ → R) (m : ℕ) : R :=
  ∑ a ∈ m.divisors.filter (fun a => lower < a ∧ cutoff < m / a),
    (∑ d ∈ a.divisors.filter (fun d => cutoff < d), divisorWeight d) * cofactorWeight (m / a)

theorem upper_band_progressions {R : Type*} [CommRing R]
    (limit cutoff lower cofactorCap : ℕ) (cofactorCapLe : cofactorCap ≤ limit)
    (cofactorBound : ∀ a b : ℕ, lower < a → a * b ≤ limit → b ≤ cofactorCap)
    (divisorWeight cofactorWeight phase : ℕ → R)
    (cancellation : ∀ a : ℕ, lower < a → (∑ d ∈ a.divisors, divisorWeight d) = 0) :
    (∑ m ∈ range (limit + 1), upperBandWeight cutoff lower divisorWeight cofactorWeight m * phase m) =
      ∑ b ∈ Ioc cutoff cofactorCap, ∑ d ∈ Icc 1 (min cutoff (limit / b)),
        (-divisorWeight d) * cofactorWeight b *
          ∑ k ∈ Ioc (lower / d) (limit / (d * b)), phase (d * b * k) := by
  classical
  let term (d b k : ℕ) : R := (-divisorWeight d) * cofactorWeight b * phase (d * b * k)
  have removeZero :
      (∑ m ∈ range (limit + 1), upperBandWeight cutoff lower divisorWeight cofactorWeight m * phase m) =
        ∑ m ∈ Icc 1 limit, upperBandWeight cutoff lower divisorWeight cofactorWeight m * phase m := by
    symm
    refine sum_subset (fun m member => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp member).2)) ?_
    intro m member outside
    have upper := Nat.lt_succ_iff.mp (mem_range.mp member)
    have zero : m = 0 := by
      by_contra nonzero
      exact outside (mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr nonzero, upper⟩)
    simp [zero, upperBandWeight]
  calc
    _ = ∑ m ∈ Icc 1 limit, upperBandWeight cutoff lower divisorWeight cofactorWeight m * phase m :=
      removeZero
    _ = ∑ m ∈ Icc 1 limit, ∑ a ∈ m.divisors,
        if lower < a ∧ cutoff < m / a then
          ∑ d ∈ a.divisors, if d ≤ cutoff then term d (m / a) (a / d) else 0
        else 0 := by
      refine sum_congr rfl fun m _ => ?_
      rw [upperBandWeight, sum_filter, sum_mul]
      refine sum_congr rfl fun a divisor => ?_
      by_cases inBand : lower < a ∧ cutoff < m / a
      · have split :
            (∑ d ∈ a.divisors.filter (fun d => cutoff < d), divisorWeight d) =
              -(∑ d ∈ a.divisors.filter (fun d => d ≤ cutoff), divisorWeight d) := by
          apply eq_neg_iff_add_eq_zero.mpr
          rw [← cancellation a inBand.1]
          simpa only [not_lt] using
            sum_filter_add_sum_filter_not a.divisors (fun d => cutoff < d) divisorWeight
        simp only [inBand, and_self, ite_true]
        rw [split, ← sum_neg_distrib, sum_mul, sum_mul, sum_filter]
        refine sum_congr rfl fun d dDivisor => ?_
        by_cases small : d ≤ cutoff
        · have product : d * (m / a) * (a / d) = m := by
            calc
              _ = (d * (a / d)) * (m / a) := by ac_rfl
              _ = _ := by rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors dDivisor),
                Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors divisor)]
          simp only [small, ite_true, term, product]
        · simp [small]
      · simp [inBand]
    _ = ∑ b ∈ Ioc cutoff cofactorCap, ∑ d ∈ Icc 1 (min cutoff (limit / b)),
        ∑ k ∈ Ioc (lower / d) (limit / (d * b)), term d b k :=
      finite_divisor_triples limit cutoff lower cofactorCap cofactorCapLe cofactorBound term
    _ = _ := by
      refine sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
      rw [mul_sum]

theorem cube_root_cofactor_of_high_divisor {n a b : ℕ} (nPositive : 0 < n)
    (aLarge : ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊ < a) (product : a * b ≤ n) :
    b ≤ ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ := by
  have realPositive : 0 < (n : ℝ) := Nat.cast_pos.mpr nPositive
  have aAbove : (n : ℝ) ^ (2 / 3 : ℝ) < (a : ℝ) := Nat.lt_of_floor_lt aLarge
  have aPositive : 0 < (a : ℝ) := (Real.rpow_pos_of_pos realPositive _).trans aAbove
  have productLe : (a : ℝ) * (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast product
  apply Nat.le_floor
  by_contra! bAbove
  have productLt : (n : ℝ) < (a : ℝ) * (b : ℝ) := by
    calc
      (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add realPositive]
        norm_num
      _ < (a : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) :=
        mul_lt_mul_of_pos_right aAbove (Real.rpow_pos_of_pos realPositive _)
      _ < _ := mul_lt_mul_of_pos_left bAbove aPositive
  exact (not_lt_of_ge productLe) productLt

theorem vaughan_high_factor_expansion (n : ℕ) (nPositive : 0 < n) (phase : ℕ → ℂ) :
    let cutoff := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let lower := ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊
    let cofactorCap := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
    (∑ m ∈ range (n + 1),
      (upperBandWeight cutoff lower (fun d => (μ d : ℝ)) (fun b => Λ b) m : ℂ) * phase m) =
      ∑ b ∈ Ioc cutoff cofactorCap, ∑ d ∈ Icc 1 (min cutoff (n / b)),
        (-(μ d : ℂ)) * (Λ b : ℂ) *
          ∑ k ∈ Ioc (lower / d) (n / (d * b)), phase (d * b * k) := by
  dsimp only
  have oneLe : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr nPositive.ne')
  have capBound : ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊ ≤ n :=
    Nat.floor_le_of_le (Real.rpow_le_self_of_one_le oneLe (by norm_num))
  have lowerPositive : 1 ≤ ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊ := by
    apply Nat.le_floor
    simpa only [Nat.cast_one] using Real.one_le_rpow oneLe (by norm_num : 0 ≤ (2 / 3 : ℝ))
  have cancellation (a : ℕ) (large : ⌊(n : ℝ) ^ (2 / 3 : ℝ)⌋₊ < a) :
      (∑ d ∈ a.divisors, (μ d : ℂ)) = 0 := by
    have nonunit : a ≠ 1 := by omega
    have integerSum : (∑ d ∈ a.divisors, μ d) = 0 := by
      rw [← coe_mul_zeta_apply (f := μ), moebius_mul_coe_zeta, one_apply_ne nonunit]
    exact_mod_cast integerSum
  have castWeight (cutoff lower m : ℕ) :
      (upperBandWeight cutoff lower (fun d => (μ d : ℝ)) (fun b => Λ b) m : ℂ) =
        upperBandWeight cutoff lower (fun d => (μ d : ℂ)) (fun b => (Λ b : ℂ)) m := by
    unfold upperBandWeight
    push_cast
    rfl
  simp only [castWeight]
  exact upper_band_progressions n _ _ _ capBound
    (fun _ _ => cube_root_cofactor_of_high_divisor nPositive)
    (fun d => (μ d : ℂ)) (fun b => (Λ b : ℂ)) phase cancellation


end SixCellLowArithmetic

end
