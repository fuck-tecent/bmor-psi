import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleSharpRegroup
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleTDualGauge

namespace LiouvilleSharpProduct

open Polynomial Finset LiouvilleSharpKernel LiouvilleFibreQuotient LiouvilleMaskedPeriod
open LiouvilleDilatedGauge LiouvilleTDualGauge Char2Chowla.Part1 Char2Chowla.Part27a1
open Char2Chowla.Part27a3A Char2Chowla.Part27b2C Char2Chowla.Part29a Char2Chowla.Part29b
open Char2Chowla.Part30a
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def singletonMain (c : K) (base M R v : K[X]) (x : K[X] × K[X]) : ℤ :=
  ∏ P ∈ good M R, chiMultiPK M {tdualShiftK c false v} P
    (tdualAffineK (sqrtK c⁻¹) false (tdualCaffK c base false) x)

noncomputable def singletonGauge (c : K) (base M R e v : K[X]) (x : K[X] × K[X]) : ℤ :=
  ∏ P ∈ good M R, localGauge P M e (tdualShiftK c false v) (sqrtK c⁻¹) false (tdualCaffK c base false) x

private theorem merge {L : ℕ} (h : Fin L → K[X]) {u : K[X]} (hu : u ∈ uShiftsK h)
    {c : K} (hc : c ≠ 0) (base M R : K[X]) (x : K[X] × K[X]) :
    (∏ v ∈ vShiftsAtK h u, singletonMain c base M R v x) =
      ∏ P ∈ good M R, chiMultiPK_tdual (sqrtK c⁻¹) false (tdualCaffK c base false)
        M (tdualUShiftsK c false h u) P x := by
  unfold singletonMain
  rw [prod_comm]
  apply prod_congr rfl
  intro P _
  unfold chiMultiPK_tdual tdualUShiftsK
  rw [← prod_chiMultiPK_singleton _ (Finset.Nonempty.image (card_pos.mp (vShiftsAtK_card_pos hu)) _)]
  have hin : Function.Injective (tdualShiftK c false) := fun a b eq =>
    mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr (inv_ne_zero hc)) X_ne_zero) eq
  rw [Finset.prod_image (fun a _ b _ eq => hin eq)]

private theorem absolute_prod {ι : Type*} (T : Finset ι) {f : ι → ℤ}
    (hf : ∀ i ∈ T, |f i| ≤ 1) : |∏ i ∈ T, f i| ≤ 1 := by
  rw [Finset.abs_prod]
  simpa using (prod_le_prod₀ (s := T) (g := fun _ => (1:ℤ)) (fun _ _ => abs_nonneg _) hf)

set_option maxHeartbeats 1200000 in
/-- From the genuine singleton formula to the T-dual Gram subbox estimate.
The divisor e and local amplitude are specific to each side and shift. -/
theorem bound {L m j : ℕ} {h : Fin L → K[X]} {c : K} (hc : c ≠ 0)
    {F F' : K[X]} (base : K[X])
    (hlc : ∀ b : Bool, ∀ u ∈ uShiftsK h, (condPolyK F F' b u).leadingCoeff = c)
    (S : TDualAdmissibleSplitK h c F F' m j) (e : Bool × K[X] → K[X] → K[X])
    (W a : Bool × K[X] → K[X] → (K[X] × K[X]) → ℤ)
    (ha : ∀ s ∈ (univ : Finset Bool) ×ˢ uShiftsK h, ∀ v ∈ vShiftsAtK h s.2, ∀ x, |a s v x| ≤ 1)
    (hp : ∀ s ∈ (univ : Finset Bool) ×ˢ uShiftsK h, ∀ v ∈ vShiftsAtK h s.2, periodic S.R (a s v))
    (hcell : ∀ x ∈ subBoxK ((m+1)/2) (m/2) 0, ∀ s ∈ (univ : Finset Bool) ×ˢ uShiftsK h,
      ∀ v ∈ vShiftsAtK h s.2, W s v x = a s v x *
        singletonMain c base (sharpM c F F' s) S.R v x *
        singletonGauge c base (sharpM c F F' s) S.R (e s v) v x) :
    |((∑ x ∈ subBoxK ((m+1)/2) (m/2) 0,
      ∏ s ∈ (univ : Finset Bool) ×ˢ uShiftsK h, ∏ v ∈ vShiftsAtK h s.2, W s v x : ℤ) : ℝ)| ≤
      tdualSplitVdCRhsK S * (qK K : ℝ)^m := by
  classical
  let U := (univ : Finset Bool) ×ˢ uShiftsK h
  let V (s : Bool × K[X]) := vShiftsAtK h s.2
  let M := sharpM c F F'
  let small := fun x => ∏ s ∈ U, ∏ v ∈ V s, a s v x
  let phase := fun x => ∏ s ∈ U, ∏ v ∈ V s, singletonGauge c base (M s) S.R (e s v) v x
  have hsa x : |small x| ≤ 1 := absolute_prod U fun s hs => absolute_prod (V s) fun v hv => ha s hs v hv x
  have hsp : periodic S.R small := by
    intro x r t
    exact prod_congr rfl fun s hs => prod_congr rfl fun v hv => hp s hs v hv x r t
  have hpb x : |phase x| = 1 := by simp [phase,singletonGauge,localGauge,Finset.abs_prod,abs_dilQuadSign]
  have h3 (a₁ a₂ a₃ x : K[X] × K[X]) : deltaList [a₁,a₂,a₃] phase x = 1 := by
    dsimp only [phase]
    simp only [singletonGauge, deltaList_finset_prod, localGauge_three, prod_const_one]
  have hΨ := quadraticPhase_of_threeShift phase hpb h3
  have hn b u hu : condPolyK F F' b u ≠ 0 := fun hz => hc (by rw [← hlc b u hu,hz,leadingCoeff_zero])
  have hsum : (∑ x ∈ subBoxK ((m+1)/2) (m/2) 0, ∏ s ∈ U, ∏ v ∈ V s, W s v x) =
      ∑ x ∈ subBoxK ((m+1)/2) (m/2) 0, small x *
        (∏ r : Fin S.Bs.length, factor h c F F' base S.Bs[r.1] x) *
        factor h c F F' base S.Qstar x * signZ2 (signBit (phase x)) := by
    apply sum_congr rfl
    intro x hx
    have hprod : (∏ s ∈ U, ∏ v ∈ V s, W s v x) =
        (∏ s ∈ U, ∏ v ∈ V s, a s v x * singletonMain c base (M s) S.R v x *
           singletonGauge c base (M s) S.R (e s v) v x) :=
      prod_congr rfl fun s hs => prod_congr rfl fun v hv => hcell x hx s hs v hv
    rw [hprod, signZ2_signBit (hpb x)]
    simp only [prod_mul_distrib]
    have hm : (∏ s ∈ U, ∏ v ∈ V s, singletonMain c base (M s) S.R v x) = _ :=
      (prod_congr rfl fun s hs => merge h (mem_product.mp hs).2 hc base (M s) S.R x).trans
        (regroup hc base hn S x)
    rw [hm]
    dsimp only [small,phase]
    ring
  change |((_ : ℤ) : ℝ)| ≤ _
  rw [hsum]
  exact packed hc base hlc S small hsa hsp _ hΨ

end LiouvilleSharpProduct
