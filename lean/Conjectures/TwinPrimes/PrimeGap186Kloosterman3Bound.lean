import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound
import Conjectures.EmberEdisonNumberTheory.WeightedPrimeGap186.Kloosterman
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Units.Equiv

private theorem gb_sum_units_zero {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (f : F → ℂ) (h0 : f 0 = 0) :
    (∑ x : Fˣ, f (x : F)) = ∑ x : F, f x := by
  classical
  calc
    _ = ∑ x ∈ (Finset.univ : Finset F).filter (fun x => x ≠ 0), f x := by
      refine Finset.sum_bij (fun (x : Fˣ) _ => (x : F)) ?_ ?_ ?_ ?_
      · intro x _
        simp [Units.ne_zero]
      · intro a _ b _ h
        exact Units.ext h
      · intro x hx
        exact ⟨Units.mk0 x (Finset.mem_filter.mp hx).2, Finset.mem_univ _, rfl⟩
      · intro x _
        rfl
    _ = _ := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => by
        by_cases h : x = 0 <;> simp [h, h0]

open Classical in
private theorem gb_rank3_rows {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (ψ : F → ℂ) (c : F) (hc : c ≠ 0) :
    (∑ x : F, ∑ y : F, ∑ z : F, if x*y*z=c then ψ (x+y+z) else 0) =
      ∑ x : Fˣ, ∑ y : Fˣ,
        ψ ((x : F) + (y : F) + c * ((x : F)*(y : F))⁻¹) := by
  classical
  have hzero : (∑ y : F, ∑ z : F, if (0 : F)*y*z=c then ψ (0+y+z) else 0) = 0 := by
    simp [Ne.symm hc]
  rw [← gb_sum_units_zero _ hzero]
  apply Finset.sum_congr rfl
  intro x _
  have hz : (∑ z : F, if (x : F)*0*z=c then ψ ((x : F)+0+z) else 0) = 0 := by
    simp [Ne.symm hc]
  rw [← gb_sum_units_zero _ hz]
  apply Finset.sum_congr rfl
  intro y _
  let a : F := (x : F)*(y : F)
  have hane : a ≠ 0 := mul_ne_zero (Units.ne_zero x) (Units.ne_zero y)
  have ha : a * (c*a⁻¹) = c := by
    rw [mul_left_comm, mul_inv_cancel₀ hane, mul_one]
  have he (z : F) : a*z=c ↔ z=c*a⁻¹ := by
    constructor
    · intro h
      exact mul_left_cancel₀ hane (h.trans ha.symm)
    · intro h
      rw [h,ha]
  change (∑ z : F, if a*z=c then ψ ((x : F)+(y : F)+z) else 0) = _
  simp [he, a]

-- Rank-three expansion adapted from Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.
-- SPDX-License-Identifier: Apache-2.0
private theorem gb_rank3_hyper {F : Type*} [Field F] [Fintype Fˣ]
    (ψ : AddChar F ℂ) (c : Fˣ) :
    AddChar.hyperKloostermanSum ψ 3 c =
      ∑ x : Fˣ, ∑ y : Fˣ, ψ ((x : F) + (y : F) + (c : F) * ((x : F) * (y : F))⁻¹) := by
  classical
  rw [AddChar.hyperKloostermanSum_succ ψ 2 c]
  simp_rw [AddChar.hyperKloostermanSum_succ ψ 1, AddChar.hyperKloostermanSum_one, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
  congr 1
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev]
  ring

theorem Conjectures.TwinPrimes.PrimeGap186Kloosterman3Bound : (RankThreeKloostermanBound186) := by
  classical
  intro p hp c hc
  have hψ : (ZMod.stdAddChar (N := p)) ≠ 1 := by
    intro h
    have he : ZMod.stdAddChar (0 : ZMod p) = ZMod.stdAddChar (1 : ZMod p) := by rw [h]; rfl
    exact zero_ne_one (ZMod.injective_stdAddChar he)
  have h := Dwork.deligne_hyperKloosterman_bound_proof (n := 3) hψ (by decide)
    (Units.mk0 c hc)
  have hb : ‖AddChar.hyperKloostermanSum ZMod.stdAddChar 3 (Units.mk0 c hc)‖ ≤
      3 * (p : ℝ) := by
    simpa using h.trans_eq (by norm_num [ZMod.card])
  have hs : PrimeGap186.normalizedKloosterman3 p c =
      (p : ℂ)⁻¹ * AddChar.hyperKloostermanSum ZMod.stdAddChar 3 (Units.mk0 c hc) := by
    unfold PrimeGap186.normalizedKloosterman3
    rw [gb_rank3_hyper ZMod.stdAddChar (Units.mk0 c hc)]
    apply congrArg ((p : ℂ)⁻¹ * ·)
    refine Eq.trans ?_ (gb_rank3_rows (F := ZMod p) (fun t => ZMod.stdAddChar t) c hc)
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ =>
      Finset.sum_congr rfl (fun z _ => ?_)))
    by_cases hxyz : x * y * z = c <;> simp only [hxyz, ite_true, ite_false]
  rw [hs, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hp.out.pos : 0 < (p : ℝ))).mpr hb

