import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Conjectures.Goldbach.Ogp00ElliottAll.Part00
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Analysis.Complex.ExponentialBounds

-- Adapted and regrouped from OurGoldbachProofs/anon-manuscript, project 00, aeb26a667.
-- Apache-2.0. Local abbreviations expanded and dependencies renamed.

-- AllScalesEPSElliott.HighFrequency.RoughCenteringGrowingL
namespace AllScalesEPSElliott.HighFrequency

open Finset MeasureTheory
open scoped ComplexConjugate

noncomputable section

def residueCoeff {l : ℕ} [NeZero l] (b a : ZMod l) : ℂ :=
  (l : ℂ)⁻¹ * ZMod.stdAddChar (a * (-b))

theorem residue_indicator {l : ℕ} [NeZero l] (b x : ZMod l) :
    ∑ a, residueCoeff b a * ZMod.stdAddChar (a * x) = if x = b then 1 else 0 := by
  have he (a : ZMod l) : residueCoeff b a * ZMod.stdAddChar (a*x) =
      (l : ℂ)⁻¹ * ZMod.stdAddChar (a*(x-b)) := by
    rw [residueCoeff, mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [he]
  rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar l), ZMod.card]
  by_cases hx : x = b <;> simp [hx, sub_eq_zero]

theorem residue_coeff_l1 {l : ℕ} [NeZero l] (b : ZMod l) :
    ∑ a : ZMod l, ‖residueCoeff b a‖ = 1 := by
  simp [residueCoeff, ZMod.stdAddChar_apply, Circle.norm_coe, ZMod.card]

theorem split_shift_residues {l : ℕ} [NeZero l] (s : Finset ℕ) (f : ℕ → ℂ)
    (C : ℝ) (hc : ∀ r : ZMod l, ‖∑ z ∈ s.filter (fun z : ℕ => (z : ZMod l) = r), f z‖ ≤ C) :
    ‖∑ z ∈ s, f z‖ ≤ (l : ℝ) * C := by
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (ZMod l)))
    (g := fun z : ℕ => (z : ZMod l)) (fun _ _ => mem_univ _) f]
  apply (norm_sum_le _ _).trans
  simpa [ZMod.card] using (sum_le_sum (s := (univ : Finset (ZMod l))) (g := fun _ => C)
    (fun r _ => hc r))

def trigSum {I : Type*} (s : Finset I) (k : I → ℤ) (w : I → ℂ) : C((AddCircle (1 : ℝ)), ℂ) :=
  ∑ i ∈ s, w i • fourier (k i)

private theorem moment_two {I : Type*} (s : Finset I) (k : I → ℤ) (w : I → ℂ) :
    ((∫ θ, ‖trigSum s k w θ‖^2 ∂(@AddCircle.haarAddCircle 1 inferInstance) : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, if k i = k j then conj (w i) * w j else 0 := by
  let P := trigSum s k w
  have mapP : ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 inferInstance) ℂ P = ∑ i ∈ s, w i • fourierLp 2 (k i) := by
    simp [P, trigSum, fourierLp, map_sum, map_smul]
  change ((∫ θ, ‖P θ‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance) : ℝ) : ℂ) = _
  rw [← integral_complex_ofReal]
  simp_rw [Complex.sq_norm, ← Complex.mul_conj]
  rw [← MeasureTheory.ContinuousMap.inner_toLp (@AddCircle.haarAddCircle 1 inferInstance), mapP, sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum]
  apply sum_congr rfl
  intro j _
  rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp (orthonormal_fourier (T := 1))]
  split <;> simp [mul_comm]

private theorem squared_trigSum (s : Finset ℕ) (w : ℕ → ℂ) (h : ℤ) (θ : (AddCircle (1 : ℝ))) :
    (trigSum s (fun z => h*z) w θ)^2 = trigSum (s ×ˢ s)
      (fun p => h*(p.1+p.2 : ℤ)) (fun p => w p.1*w p.2) θ := by
  simp only [trigSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, sq,
    Finset.sum_product, sum_mul, mul_sum, mul_add, fourier_add]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def shiftEnergy (s : Finset ℕ) : ℕ :=
  ∑ p ∈ s ×ˢ s, ((s ×ˢ s).filter (fun q => p.1 + p.2 = q.1 + q.2)).card

theorem weighted_rough_fourth_moment (s : Finset ℕ) (a : ℕ → ℂ) (h : ℤ) (hh : h ≠ 0)
    (D : ℕ) (hD : 0 < D) (hz : ∀ z ∈ s, D ≤ z) (ha : ∀ z ∈ s, ‖a z‖ ≤ 1) :
    (∫ θ, ‖trigSum s (fun z => h*z) (fun z => a z / z) θ‖ ^ 4 ∂(@AddCircle.haarAddCircle 1 inferInstance))
      ≤ (shiftEnergy s : ℝ) * ((D : ℝ)⁻¹)^4 := by
  let w (z : ℕ) := a z / (z : ℂ)
  let t := s ×ˢ s
  let f (p : ℕ × ℕ) := h*(p.1+p.2 : ℤ)
  let b (p : ℕ × ℕ) := w p.1*w p.2
  have hw (z : ℕ) (hs : z ∈ s) : ‖w z‖ ≤ (D : ℝ)⁻¹ := by
    change ‖a z / (z : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
    exact (mul_le_of_le_one_left (by positivity) (ha z hs)).trans
      (inv_anti₀ (by exact_mod_cast hD) (by exact_mod_cast hz z hs))
  have hb (p : ℕ × ℕ) (hp : p ∈ t) : ‖b p‖ ≤ ((D : ℝ)⁻¹)^2 := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    simpa [b, sq] using mul_le_mul (hw _ h₁) (hw _ h₂) (norm_nonneg _) (by positivity)
  have hp4 (θ : (AddCircle (1 : ℝ))) : ‖trigSum s (fun z => h*z) w θ‖^4 = ‖trigSum t f b θ‖ ^ 2 := by
    rw [← squared_trigSum]
    simp [norm_pow, ← pow_mul]
  change (∫ θ, ‖trigSum s (fun z => h*z) w θ‖ ^ 4 ∂(@AddCircle.haarAddCircle 1 inferInstance)) ≤ _
  simp_rw [hp4]
  have hi : 0 ≤ (∫ θ, ‖trigSum t f b θ‖^2 ∂(@AddCircle.haarAddCircle 1 inferInstance)) := integral_nonneg fun _ => sq_nonneg _
  rw [← Complex.norm_of_nonneg hi, moment_two]
  apply (norm_sum_le _ _).trans
  simp only [shiftEnergy, Nat.cast_sum]
  refine sum_le_sum ?_ |>.trans_eq (Finset.sum_mul ..).symm
  intro p hp
  apply (norm_sum_le _ _).trans
  have hfreq (q : ℕ × ℕ) : f p = f q ↔ p.1 + p.2 = q.1 + q.2 := by
    change h * _ = h * _ ↔ _
    rw [mul_right_inj' hh]
    exact_mod_cast Iff.rfl
  calc
    _ ≤ ∑ q ∈ t, if p.1+p.2=q.1+q.2 then ((D : ℝ)⁻¹)^4 else 0 := by
      apply sum_le_sum
      intro q hq
      simp only [hfreq]
      split
      · rw [norm_mul, Complex.norm_conj]
        simpa only [← pow_add] using mul_le_mul (hb p hp) (hb q hq) (norm_nonneg _) (sq_nonneg _)
      · simp
    _ = _ := by simp [← sum_filter, t]

theorem short_sum_with_residue {l : ℕ} [NeZero l] {V M : Type*}
    (v : Finset V) (s : Finset M) (x : V → M → ZMod l) (b : ZMod l)
    (f : V → M → ℂ) (C : ℝ)
    (hz : ∀ a : ZMod l, ∑ t ∈ v, ‖∑ n ∈ s, f t n * ZMod.stdAddChar (a*x t n)‖ ≤ C) :
    ∑ t ∈ v, ‖∑ n ∈ s, (if x t n = b then f t n else 0)‖ ≤ C := by
  have he (t n) : (if x t n = b then f t n else 0) =
      ∑ a, residueCoeff b a * (f t n * ZMod.stdAddChar (a*x t n)) := by
    have h := congrArg (fun z => f t n * z) (residue_indicator b (x t n))
    simp only [mul_sum] at h
    rw [← Finset.sum_congr rfl (fun a (_ : a ∈ (univ : Finset (ZMod l))) =>
      (mul_left_comm (f t n) (residueCoeff b a) (ZMod.stdAddChar (a*x t n)))), h]
    split <;> simp_all
  simp_rw [he]
  have ht (t) : ‖∑ n ∈ s, ∑ a, residueCoeff b a * (f t n * ZMod.stdAddChar (a*x t n))‖ ≤
      ∑ a, ‖residueCoeff b a‖ * ‖∑ n ∈ s, f t n * ZMod.stdAddChar (a*x t n)‖ := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    simpa [norm_mul] using norm_sum_le univ
      (fun a => residueCoeff b a * ∑ n ∈ s, f t n * ZMod.stdAddChar (a*x t n))
  apply (sum_le_sum fun t _ => ht t).trans
  rw [sum_comm]
  simp_rw [← mul_sum]
  calc
    _ ≤ ∑ a : ZMod l, ‖residueCoeff b a‖ * C := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hz a) (norm_nonneg _)
    _ = C := by rw [← sum_mul, residue_coeff_l1, one_mul]

theorem residue_bin_sum_bound {l : ℕ} [NeZero l] {J I Q : Type*}
    (bins : Finset J) (subsets : Finset I) (factors : J → I → Finset Q)
    (weight : J → I → Q → ℝ) (shifts : J → I → Q → Finset ℕ) (f : J → I → Q → ℕ → ℂ)
    (SV C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ j ∈ bins, ∀ i ∈ subsets, ∀ q ∈ factors j i, 0 ≤ weight j i q)
    (hs : ∀ j ∈ bins, ∀ i ∈ subsets, ∑ q ∈ factors j i, weight j i q ≤ SV)
    (hf : ∀ j ∈ bins, ∀ i ∈ subsets, ∀ q ∈ factors j i, ∀ a : ZMod l,
      ‖∑ z ∈ (shifts j i q).filter (fun z : ℕ => (z : ZMod l) = a), f j i q z‖ ≤ C) :
    ‖∑ j ∈ bins, ∑ i ∈ subsets, ∑ q ∈ factors j i,
      (weight j i q : ℂ) * ∑ z ∈ shifts j i q, f j i q z‖ ≤
       bins.card * (subsets.card * (SV * ((l : ℝ)*C))) := by
  have hl : 0 ≤ (l : ℝ) * C := mul_nonneg (Nat.cast_nonneg _) hC
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ bins, ∑ _i ∈ subsets, SV * ((l : ℝ)*C) := by
      apply sum_le_sum
      intro j hj
      apply (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro i hi
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ q ∈ factors j i, weight j i q * ((l : ℝ)*C) := by
          apply sum_le_sum
          intro q hq
          rw [norm_mul, Complex.norm_of_nonneg (hw j hj i hi q hq)]
          exact mul_le_mul_of_nonneg_left
            (split_shift_residues _ _ C (hf j hj i hi q hq)) (hw j hj i hi q hq)
        _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hs j hj i hi) hl
    _ = _ := by simp

theorem centering_budget {SV L η X bins subsets pieces full remainder : ℝ} {l J : ℕ}
    (hSV : 0 ≤ SV) (hL : 0 < L) (hη : 0 < η)
    (hb : bins ≤ L / η) (hs : subsets ≤ 2^J) (hs₀ : 0 ≤ subsets)
    (hp₀ : 0 ≤ pieces) (hp : pieces ≤ L ^ (-(21:ℝ)/20))
    (hf : full ≤ SV*(η + X⁻¹ + L^(-8:ℤ)))
    (hpart : remainder ≤ bins * (subsets * (SV * ((l : ℝ)*pieces)))) :
    full + remainder ≤ SV * (η + X⁻¹ + L^(-8:ℤ) +
        (l : ℝ)*2^J*η⁻¹*L^(-(1:ℝ)/20)) := by
  have hpart' : remainder ≤ (L/η) * (2^J * (SV * ((l : ℝ)*L^(-(21:ℝ)/20)))) := by
    apply hpart.trans
    gcongr
  have he : L * L^(-(21:ℝ)/20) = L^(-(1:ℝ)/20) := by
    conv_lhs => lhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL]
    norm_num
  rw [← he]
  exact (add_le_add hf hpart').trans_eq (by ring)

end

end AllScalesEPSElliott.HighFrequency

-- AllScalesEPSElliott.HighFrequency.RoughMean
namespace AllScalesEPSElliott.HighFrequency

open Finset MeasureTheory
open scoped BigOperators

noncomputable section

def shortWindow (f : ℕ → ℂ) (α : ℝ) (D v : ℕ) : ℂ :=
  ∑ n ∈ Icc (v+1) (v+D), f n * additiveChar α n

private theorem cell_value (f : ℕ → ℂ) (α : ℝ) (D v : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (v:ℝ) (v+1)) : shortSum f α D x = shortWindow f α D v := by
  have hceil : ⌈x⌉₊ = v+1 := (Nat.ceil_eq_iff (Nat.succ_ne_zero v)).mpr
    ⟨by simpa using hx.1, by simpa only [Nat.cast_add_one] using hx.2.le⟩
  have hx0 : 0 ≤ x := (Nat.cast_nonneg v).trans hx.1.le
  have hfloor : ⌊x+(D:ℝ)⌋₊ = v+D := (Nat.floor_eq_iff (by positivity)).mpr
    ⟨by push_cast; linarith only [hx.1], by push_cast; linarith only [hx.2]⟩
  simp [shortSum,shortWindow,hceil,hfloor]

theorem short_mean_eq_integral (f : ℕ → ℂ) (α : ℝ) (D Y : ℕ) :
    ∑ v ∈ range Y, ‖shortWindow f α D v‖ = ∫ x in (0:ℝ)..Y, ‖shortSum f α D x‖ := by
  have eqn (v : ℕ) : Set.EqOn (fun x => ‖shortSum f α D x‖) (fun _ => ‖shortWindow f α D v‖)
      (Set.uIoo (v:ℝ) ((v+1:ℕ):ℝ)) := by
    rw [Set.uIoo_of_le (by exact_mod_cast Nat.le_succ v)]
    intro x hx
    exact congrArg norm (cell_value f α D v (by simpa using hx))
  have hi (v : ℕ) : IntervalIntegrable (fun x => ‖shortSum f α D x‖) volume (v:ℝ) ((v+1:ℕ):ℝ) :=
    (intervalIntegrable_congr_uIoo (eqn v)).mpr intervalIntegrable_const
  have hc (v : ℕ) : (∫ x in (v:ℝ)..((v+1:ℕ):ℝ), ‖shortSum f α D x‖) = ‖shortWindow f α D v‖ := by
    rw [intervalIntegral.integral_congr_uIoo (eqn v)]
    simp [intervalIntegral.integral_const]
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := fun v : ℕ => (v:ℝ))
    (n := Y) (fun v _ => hi v)
  simpa only [hc,Nat.cast_zero] using hs

private theorem additiveChar_add_nat (t : ℝ) (m n : ℕ) :
    additiveChar t (m+n:ℕ) = additiveChar t m * additiveChar t n := by
  simp only [additiveChar, ← Complex.exp_add, Nat.cast_add, Int.cast_add, Int.cast_natCast]
  congr 1; push_cast; ring

private theorem char_norm (t : ℝ) (n : ℕ) : ‖additiveChar t n‖ = 1 := by
  simp [additiveChar, Complex.norm_exp]

private theorem sum_shift_Icc (F : ℕ → ℂ) (v D : ℕ) :
    ∑ n ∈ Icc (v+1) (v+D), F n = ∑ m ∈ Icc 1 D, F (v+m) := by
  rw [← Ico_succ_right_eq_Icc, ← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range,
    sum_Ico_eq_sum_range]
  simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, show v+(D+1)-(v+1)=D by omega]

private theorem norm_modulated_window {l : ℕ} [NeZero l] (f : ℕ → ℂ)
    (D v : ℕ) (θ : ℝ) (a : ZMod l) :
    ‖∑ m ∈ Icc 1 D, (f (v+m) * fourier (m:ℤ) (θ:(AddCircle (1 : ℝ)))) *
      ZMod.stdAddChar (a*((v+m:ℕ):ZMod l))‖ = ‖shortWindow f (θ + a.val/l) D v‖ := by
  have he (n : ℕ) : ZMod.stdAddChar (a*(n:ZMod l)) =
      additiveChar (a.val/l) n := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul]
    rw [← Int.cast_natCast, ZMod.stdAddChar_coe]
    simp only [additiveChar]
    push_cast
    congr 1; ring
  have hfour (m : ℕ) : fourier (m:ℤ) (θ:(AddCircle (1 : ℝ))) = additiveChar θ m := by
    rw [fourier_coe_apply, additiveChar]
    push_cast
    congr 1; ring
  have hsplit (m : ℕ) : additiveChar (θ+a.val/l) (v+m:ℕ) =
      additiveChar θ v * (additiveChar θ m * additiveChar (a.val/l) (v+m:ℕ)) := by
    rw [← mul_assoc, ← additiveChar_add_nat]
    unfold additiveChar
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [shortWindow, sum_shift_Icc]
  simp_rw [he, hfour, hsplit]
  have factor : (∑ m ∈ Icc 1 D, f (v+m) * (additiveChar θ v *
      (additiveChar θ m * additiveChar (a.val/l) (v+m:ℕ)))) =
      additiveChar θ v * ∑ m ∈ Icc 1 D,
        (f (v+m)*additiveChar θ m)*additiveChar (a.val/l) (v+m:ℕ) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [factor, norm_mul, char_norm, one_mul]

theorem residue_short_polynomial_mean {l : ℕ} [NeZero l] (b : ZMod l)
    (f : ℕ → ℂ) (D Y : ℕ) (C : ℝ)
    (h : ∀ α : ℝ, (∫ x in (0:ℝ)..Y, ‖shortSum f α D x‖) ≤ C) (θ : (AddCircle (1 : ℝ))) :
    ∑ v ∈ range Y, ‖trigSum (Icc 1 D) (fun n => (n:ℤ))
      (fun m => if ((v+m:ℕ):ZMod l) = b then f (v+m) else 0) θ‖ ≤ C := by
  induction θ using QuotientAddGroup.induction_on with
  | _ θ =>
    have hres := short_sum_with_residue (range Y) (Icc 1 D) (fun v m => ((v+m:ℕ):ZMod l))
      b (fun v m => f (v+m) * fourier (m:ℤ) (θ:(AddCircle (1 : ℝ)))) C (fun a => by
        simp_rw [norm_modulated_window, short_mean_eq_integral]
        exact h _)
    simpa only [trigSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ite_mul, zero_mul] using hres

end

end AllScalesEPSElliott.HighFrequency

-- AllScalesEPSElliott.HighFrequency.RoughBoxSieve
namespace AllScalesEPSElliott.HighFrequency

open Finset
open scoped BigOperators

private noncomputable def d0 {p : ℕ} (x : ZMod p) : ℝ := if x = 0 then 1 else 0

noncomputable def roughResidue {p : ℕ} (x : ZMod p) : ℝ := 1 - d0 x

private theorem sum_zero_bit {p : ℕ} [NeZero p] : ∑ x : ZMod p, d0 x = 1 := by
  classical
  simp [d0]

private theorem sum_translate_bit {p : ℕ} [NeZero p] (a : ZMod p) :
    ∑ z : ZMod p, d0 (a-z) = 1 := by
  classical
  simp [d0, sub_eq_zero]

private theorem two_residues {p : ℕ} [NeZero p] (a : ZMod p) :
    ∑ z : ZMod p, roughResidue z * roughResidue (a-z) = (p:ℝ)-2+d0 a := by
  have e (z : ZMod p) : roughResidue z * roughResidue (a-z) =
      1 - d0 z - d0 (a-z) + (if z = 0 then d0 a else 0) := by
    by_cases hz : z = 0 <;> simp [roughResidue, d0, hz]
  simp_rw [e]
  simp [sum_sub_distrib, sum_add_distrib, sum_zero_bit, sum_translate_bit, ZMod.card]
  ring

theorem rough_four_form_local_mass {p : ℕ} [NeZero p] :
    (∑ x : ZMod p, ∑ y : ZMod p, ∑ z : ZMod p,
      roughResidue x * roughResidue y * roughResidue z * roughResidue (x+y-z)) =
        (p:ℝ)^3 - 4*p^2 + 6*p - 3 := by
  have sumR : ∑ x : ZMod p, roughResidue x = (p:ℝ)-1 := by
    simp [roughResidue, sum_sub_distrib, sum_zero_bit, ZMod.card]
  have he (x : ZMod p) :
      ∑ y : ZMod p, roughResidue y * d0 (x+y) = roughResidue (-x) := by
    classical
    simp [d0, mul_ite, add_eq_zero_iff_neg_eq]
  have minus (x : ZMod p) : roughResidue (-x) = roughResidue x := by simp [roughResidue, d0]
  have idem (x : ZMod p) : roughResidue x * roughResidue x = roughResidue x := by
    by_cases h : x = 0 <;> simp [roughResidue, d0, h]
  calc
    _ = ∑ x : ZMod p, ∑ y : ZMod p,
        (roughResidue x * roughResidue y) * ((p:ℝ)-2 + d0 (x+y)) := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      rw [← two_residues (x+y), mul_sum]
      apply sum_congr rfl
      intro z _
      ring
    _ = ((p:ℝ)-1)*((p:ℝ)-1)*((p:ℝ)-2) + ((p:ℝ)-1) := by
      simp_rw [mul_add, sum_add_distrib, ← sum_mul]
      simp_rw [mul_assoc (roughResidue _) (roughResidue _) (d0 _), ← mul_sum, he, minus,
        idem, sumR]
      rw [← sum_mul, sumR]
    _ = _ := by ring

theorem bonferroni_even_at_point (n r : ℕ) :
    (if n = 0 then (1:ℤ) else 0) ≤
      ∑ j ∈ range (2*r+1), (-1:ℤ)^j * (n.choose j : ℕ) := by
  cases n with
  | zero =>
    rw [sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
    · simp
  | succ n =>
    rw [Int.alternating_sum_range_choose_eq_choose]
    simp [pow_mul]

theorem euler_tail_bound {P : Type*} (s : Finset P) (v : P → ℝ)
    (hv : ∀ p ∈ s, 0 ≤ v p) (r : ℕ) :
    (∑ t ∈ s.powerset with r < t.card, ∏ p ∈ t, v p) ≤
      ((2:ℝ)^r)⁻¹ * ∏ p ∈ s, (1+2*v p) := by
  classical
  have hn (t : Finset P) (ht : t ∈ s.powerset) : 0 ≤ ∏ p ∈ t, v p :=
    Finset.prod_nonneg fun p hp => hv p ((mem_powerset.mp ht) hp)
  rw [prod_one_add]
  calc
    _ ≤ ∑ t ∈ s.powerset with r < t.card, ((2:ℝ)^r)⁻¹ * ∏ p ∈ t, (2*v p) := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hsub, hcard⟩ := mem_filter.mp ht
      rw [prod_mul_distrib]
      simp only [prod_const]
      rw [← mul_assoc]
      apply le_mul_of_one_le_left (hn t hsub)
      apply (le_inv_mul_iff₀ (by positivity)).mpr
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hcard.le
    _ ≤ ∑ t ∈ s.powerset, ((2:ℝ)^r)⁻¹ * ∏ p ∈ t, (2*v p) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun t ht _ =>
        mul_nonneg (by positivity) (prod_nonneg fun p hp =>
          mul_nonneg (by norm_num) (hv p (mem_powerset.mp ht hp))))
    _ = _ := (mul_sum ..).symm

theorem residue_box_crt {P V : Type*} [Fintype P] [Fintype V] [DecidableEq V] (p : P → ℕ)
    [NeZero (∏ i, p i)] [∀ i, NeZero (p i)]
    (hp : Pairwise (fun i j => (p i).Coprime (p j))) (test : ∀ i, (V → ZMod (p i)) → ℝ) :
    (∑ x : V → ZMod (∏ i, p i), ∏ i, test i (fun j =>
      ZMod.castHom (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) _ (x j))) =
      ∏ i, ∑ y, test i y := by
  classical
  let e := (Equiv.piCongrRight (fun _ : V => (ZMod.prodEquivPi p hp).toEquiv)).trans
    (Equiv.piComm (fun (_ : V) i => ZMod (p i)))
  rw [Fintype.prod_sum]
  rw [← e.sum_comp (fun y => ∏ i, test i (y i))]
  apply sum_congr rfl
  intro x _
  apply prod_congr rfl
  intro i _
  congr 1
  funext j
  exact (ZMod.prodEquivPi_apply p hp (x j) i).symm

theorem one_coord_discrepancy {r : ℕ} [NeZero r] (D : ℕ) (b : ZMod r)
    (f : ZMod r → ℝ) (hf : ∀ x, 0 ≤ f x) (hf' : ∀ x, f x ≤ 1) :
    |(∑ n ∈ range D, f (b+n)) - (D : ℝ)/r * ∑ x, f x| ≤ r := by
  have hpos : 0 < r := NeZero.pos _
  have hpr : 0 < (r : ℝ) := by exact_mod_cast hpos
  have hperiod : (∑ n ∈ range r, f (b+n)) = ∑ z, f z := by
    rw [← Fin.sum_univ_eq_sum_range]
    let e := (ZMod.finEquiv r).toEquiv.trans (Equiv.addLeft b)
    have he (i : Fin r) : ZMod.finEquiv r i = (i.val : ZMod r) := by
      cases r with
      | zero => exact Fin.elim0 i
      | succ r => exact (Fin.cast_val_eq_self i).symm
    simpa [e, he] using e.sum_comp f
  have blocks (q : ℕ) : (∑ n ∈ range (q*r), f (b+n)) = q * ∑ z, f z := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, sum_range_add, ih]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
        Nat.cast_succ, add_mul, one_mul, hperiod]
  have rn : D % r < r := Nat.mod_lt _ hpos
  have hD : D / r * r + D % r = D := Nat.div_add_mod' _ _
  have split : (∑ n ∈ range D, f (b+n)) = (D/r : ℕ) * (∑ z, f z) +
      ∑ n ∈ range (D % r), f (b+n) := by
    conv_lhs => rw [← hD, sum_range_add, blocks]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  have hcount : (∑ z, f z) ≤ (r : ℝ) := by
    simpa [ZMod.card] using (sum_le_sum (s := univ) (g := fun _ => (1:ℝ))
      (fun i _ => hf' i))
  have hrest : (∑ n ∈ range (D % r), f (b+n)) ≤ (D % r : ℕ) := by
    simpa using (sum_le_sum (s := range (D % r)) (g := fun _ => (1:ℝ))
      (fun i _ => hf' _))
  have hrs : 0 ≤ ∑ n ∈ range (D % r), f (b+n) := sum_nonneg fun _ _ => hf _
  have hnorm : 0 ≤ (∑ z, f z) / r := div_nonneg (sum_nonneg fun z _ => hf z) hpr.le
  have hnorm' := (div_le_one hpr).2 hcount
  have he : (D : ℝ)/r = ((D/r : ℕ) : ℝ) + ((D % r : ℕ) : ℝ)/r := by
    apply (div_eq_iff hpr.ne').2
    rw [add_mul, div_mul_cancel₀ _ hpr.ne']
    exact_mod_cast hD.symm
  rw [split, he]
  have hend : ((D % r : ℕ) : ℝ) ≤ (r:ℝ) := by exact_mod_cast rn.le
  have hpos' := mul_nonneg (Nat.cast_nonneg (α := ℝ) (D % r)) hnorm
  have hupper := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (D % r)) hnorm'
  rw [show ((D / r : ℕ) : ℝ) * (∑ z, f z) + (∑ n ∈ range (D % r), f (b+n)) -
      (((D/r : ℕ) : ℝ) + ((D % r : ℕ) : ℝ)/r) * ∑ z, f z =
      (∑ n ∈ range (D % r), f (b+n)) - ((D % r : ℕ) : ℝ)*((∑ z, f z)/r) by ring]
  apply abs_le.mpr
  constructor <;> linarith only [hend, hrest, hrs, hupper, hpos']

theorem three_coord_discrepancy {r D : ℕ} [NeZero r] (hD : 0 < D)
    (b : ZMod r) (f : ZMod r → ZMod r → ZMod r → ℝ)
    (hf : ∀ x y z, f x y z ∈ Set.Icc 0 1) :
    |(𝔼 x ∈ range D, 𝔼 y ∈ range D, 𝔼 z ∈ range D, f (b+x) (b+y) (b+z)) -
      (𝔼 x, 𝔼 y, 𝔼 z, f x y z)| ≤ 3 * (r : ℝ) / D := by
  let μ (g : ZMod r → ℝ) := 𝔼 k ∈ range D, g (b+k)
  let ν (g : ZMod r → ℝ) := 𝔼 z, g z
  let ε := (r : ℝ) / D
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hne : (range D).Nonempty := nonempty_range_iff.mpr hD.ne'
  have unitν (g : ZMod r → ℝ) (h : ∀ z, g z ∈ Set.Icc 0 1) : ν g ∈ Set.Icc 0 1 :=
    ⟨expect_nonneg fun z _ => (h z).1, expect_le univ_nonempty fun z _ => (h z).2⟩
  have approx (g : ZMod r → ℝ) (h : ∀ z, g z ∈ Set.Icc 0 1) : |μ g - ν g| ≤ ε := by
    have hd := one_coord_discrepancy D b g (fun z => (h z).1) (fun z => (h z).2)
    simp only [μ, ν, expect_eq_sum_div_card, card_range, card_univ, ZMod.card, ε]
    rw [show (∑ k ∈ range D, g (b+k))/(D:ℝ) - (∑ z, g z)/r =
      ((∑ k ∈ range D, g (b+k)) - (D:ℝ)/r * ∑ z, g z)/D by field_simp]
    rwa [abs_div, abs_of_pos hDr, div_le_div_iff_of_pos_right hDr]
  have contraction (g h : ZMod r → ℝ) {e : ℝ} (hd : ∀ z, |g z - h z| ≤ e) :
      |μ g - μ h| ≤ e := by
    dsimp only [μ]
    rw [← expect_sub_distrib]
    exact (abs_expect_le _ _).trans (expect_le hne fun i _ => hd _)
  let a (x : ZMod r) := μ (fun y => μ (f x y))
  let c (x : ZMod r) := ν (fun y => ν (f x y))
  have hc (x : ZMod r) : |a x - c x| ≤ 2*ε := by
    have h1 := contraction (fun y => μ (f x y)) (fun y => ν (f x y))
      (fun y => approx _ (hf x y))
    have h2 := approx (fun y => ν (f x y)) (fun y => unitν _ (hf x y))
    exact (abs_sub_le ..).trans (by dsimp [a,c]; linarith only [h1,h2])
  change |μ a - ν c| ≤ _
  have h1 := contraction a c hc
  have h2 := approx c fun x => unitν _ fun y => unitν _ (hf x y)
  calc
    _ ≤ |μ a - μ c| + |μ c - ν c| := abs_sub_le _ _ _
    _ ≤ 2*ε+ε := add_le_add h1 h2
    _ = _ := by dsimp [ε]; ring

private theorem alternating_cut {P : Type*} (s : Finset P) (r : ℕ) :
    ∑ t ∈ s.powerset with t.card ≤ r, (-1 : ℤ)^t.card =
      ∑ j ∈ range (r+1), (-1 : ℤ)^j * (s.card.choose j : ℕ) := by
  classical
  let a := s.powerset.filter (fun t => t.card ≤ r)
  have hm (t : Finset P) (ht : t ∈ a) : t.card ∈ range (r+1) :=
    mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp ht).2)
  change ∑ t ∈ a, _ = _
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro j hj
  have hset : a.filter (fun t => t.card = j) = s.powersetCard j := by
    ext t
    simp only [a, mem_filter, mem_powerset, mem_powersetCard]
    have := mem_range.mp hj
    grind
  rw [hset]
  calc
    _ = ∑ _t ∈ s.powersetCard j, (-1:ℤ)^j := sum_congr rfl fun _ ht =>
      congrArg _ (mem_powersetCard.mp ht).2
    _ = _ := by simp [card_powersetCard, mul_comm]

theorem finite_box_bonferroni {P X : Type*} [DecidableEq P] (primes : Finset P)
    (box : Finset X) (bad : X → Finset P) (hbad : ∀ x ∈ box, bad x ⊆ primes) (r : ℕ) :
    (∑ x ∈ box, if bad x = ∅ then (1:ℝ) else 0) ≤
      ∑ t ∈ primes.powerset with t.card ≤ 2*r,
        (-1:ℝ)^t.card * ((box.filter fun x => t ⊆ bad x).card : ℝ) := by
  classical
  let cut := primes.powerset.filter (fun t => t.card ≤ 2*r)
  have hpoint (x : X) (hx : x ∈ box) : (if bad x = ∅ then (1:ℝ) else 0) ≤
      ∑ t ∈ cut, if t ⊆ bad x then (-1:ℝ)^t.card else 0 := by
    have h0 := bonferroni_even_at_point (bad x).card r
    rw [← alternating_cut (bad x)] at h0
    simp only [card_eq_zero] at h0
    rw [← sum_filter]
    have hf : cut.filter (fun t => t ⊆ bad x) =
        (bad x).powerset.filter (fun t => t.card ≤ 2*r) := by
      ext t
      simp only [cut, mem_filter, mem_powerset]
      exact ⟨fun ht => ⟨ht.2, ht.1.2⟩, fun ht => ⟨⟨ht.1.trans (hbad x hx),ht.2⟩,ht.1⟩⟩
    rw [hf]
    exact_mod_cast h0
  apply (sum_le_sum hpoint).trans_eq
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← sum_filter]
  simp [mul_comm]

theorem finite_box_euler_bound {P X : Type*} [DecidableEq P] (primes : Finset P)
    (box : Finset X) (bad : X → Finset P) (hbad : ∀ x ∈ box, bad x ⊆ primes)
    (ν : P → ℝ) (hν : ∀ p ∈ primes, 0 ≤ ν p) (r : ℕ) (ε : ℝ)
    (hcrt : ∀ t ⊆ primes, t.card ≤ 2*r →
      |((box.filter fun x => t ⊆ bad x).card : ℝ) - (box.card : ℝ)*∏ p ∈ t, ν p| ≤ ε) :
    (∑ x ∈ box, if bad x = ∅ then (1:ℝ) else 0) ≤
      (box.card : ℝ) * ((∏ p ∈ primes, (1 - ν p)) +
       ((2:ℝ)^(2*r))⁻¹ * ∏ p ∈ primes, (1 + 2*ν p)) +
      ((primes.powerset.filter (fun t => t.card ≤ 2*r)).card : ℝ)*ε := by
  classical
  let cut := primes.powerset.filter (fun t => t.card ≤ 2*r)
  let sign (t : Finset P) := (-1:ℝ)^t.card
  let dens (t : Finset P) := ∏ p ∈ t, ν p
  have hn (t : Finset P) (ht : t ∈ primes.powerset) : 0 ≤ dens t :=
    prod_nonneg fun p hp => hν p (mem_powerset.mp ht hp)
  have hmain : ∑ t ∈ cut, sign t * dens t ≤ (∏ p ∈ primes, (1-ν p)) +
       ((2:ℝ)^(2*r))⁻¹ * ∏ p ∈ primes, (1 + 2*ν p) := by
    have hprod : ∑ t ∈ primes.powerset, sign t * dens t = ∏ p ∈ primes, (1-ν p) := by
      simpa [sub_eq_add_neg, sign, dens, Finset.prod_neg] using (prod_one_add (f := fun p => -ν p) primes).symm
    rw [← hprod]
    have split := sum_filter_add_sum_filter_not primes.powerset (fun t => t.card ≤ 2*r)
      (fun t => sign t * dens t)
    simp only [not_le] at split
    have htail := euler_tail_bound primes ν hν (2*r)
    have htail' : -(∑ t ∈ primes.powerset with 2*r < t.card, sign t * dens t) ≤
        ∑ t ∈ primes.powerset with 2*r < t.card, dens t := by
      rw [← sum_neg_distrib]
      apply sum_le_sum
      intro t ht
      calc
        _ ≤ |sign t * dens t| := neg_le_abs _
        _ = _ := by simp [sign, abs_mul, abs_of_nonneg (hn t (mem_filter.mp ht).1)]
    change _ ≤ _ at htail
    change (∑ t ∈ cut, sign t * dens t) + _ = _ at split
    linarith only [htail', htail, split]
  apply (finite_box_bonferroni primes box bad hbad r).trans
  calc
    _ ≤ ∑ t ∈ cut, ((box.card : ℝ)*(sign t*dens t) + ε) := by
      apply sum_le_sum
      intro t ht
      obtain ⟨hts, htc⟩ := mem_filter.mp ht
      have he := hcrt t (mem_powerset.mp hts) htc
      have herr : sign t * (((box.filter fun x => t ⊆ bad x).card : ℝ) - box.card*dens t) ≤ ε := by
        apply (le_abs_self _).trans
        simpa [sign, abs_mul] using he
      dsimp only [sign, dens] at herr ⊢
      linarith only [herr]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)) le_rfl

end AllScalesEPSElliott.HighFrequency

-- AllScalesEPSElliott.HighFrequency.RoughBoxCounts
namespace AllScalesEPSElliott.HighFrequency

open Finset
open scoped BigOperators

private theorem sum_three {R : Type*} [Fintype R] (F : (Fin 3 → R) → ℝ) :
    (∑ x, F x) = ∑ a : R, ∑ b : R, ∑ c : R, F ![a,b,c] := by
  classical
  let e : (R × R × R) ≃ (Fin 3 → R) :=
    { toFun := fun z => ![z.1,z.2.1,z.2.2]
      invFun := fun z => (z 0,z 1,z 2)
      left_inv := fun z => rfl
      right_inv := fun z => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp F, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

def fourBad {p : ℕ} (x : Fin 3 → ZMod p) : ℝ :=
  if x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0 ∨ x 0 + x 1 - x 2 = 0 then 1 else 0

noncomputable def fourDensity (p : ℕ) : ℝ := (4*(p:ℝ)^2-6*p+3)/(p:ℝ)^3

private theorem roughResidue_eq {p : ℕ} (x : ZMod p) :
    roughResidue x = if x = 0 then 0 else 1 := by
  change 1 - (if x=0 then (1:ℝ) else 0) = _
  split <;> simp_all

theorem sum_fourBad {p : ℕ} [NeZero p] :
    (∑ x : Fin 3 → ZMod p, fourBad x) = (p:ℝ)^3 * fourDensity p := by
  have e (x y z : ZMod p) : fourBad ![x,y,z] = 1 -
      roughResidue x * roughResidue y * roughResidue z * roughResidue (x+y-z) := by
    simp only [fourBad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      roughResidue_eq]
    by_cases hx : x=0 <;> by_cases hy : y=0 <;> by_cases hz : z=0 <;>
      by_cases hs : x+y-z=0 <;> simp_all
  rw [sum_three]
  simp_rw [e, sum_sub_distrib]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one, rough_four_form_local_mass]
  unfold fourDensity
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  field_simp
  ring

theorem fourBad_crt_mass {I : Type*} [Fintype I] (p : I → ℕ)
    [NeZero (∏ i, p i)] [∀ i, NeZero (p i)] (hc : Pairwise (fun i j => (p i).Coprime (p j))) :
    (∑ x : Fin 3 → ZMod (∏ i, p i), ∏ i, fourBad (fun j =>
      ZMod.castHom (dvd_prod_of_mem p (mem_univ i)) (ZMod (p i)) (x j))) =
      (((∏ i, p i : ℕ) : ℝ)^3) * ∏ i, fourDensity (p i) := by
  rw [residue_box_crt p hc]
  simp only [sum_fourBad, prod_mul_distrib, ← prod_pow, Nat.cast_prod]

theorem fourBad_box_intersection {I : Type*} [Fintype I] (p : I → ℕ)
    [NeZero (∏ i, p i)] [∀ i, NeZero (p i)] (hc : Pairwise (fun i j => (p i).Coprime (p j)))
    (b D : ℕ) (hD : 0 < D) :
    |(∑ x ∈ range D, ∑ y ∈ range D, ∑ z ∈ range D, ∏ i,
        fourBad (fun j => ((![b+x,b+y,b+z] j : ℕ) : ZMod (p i)))) -
      (D:ℝ)^3 * ∏ i, fourDensity (p i)| ≤ 3 * (D:ℝ)^2 * ((∏ i, p i : ℕ):ℝ) := by
  classical
  let R := ∏ i, p i
  let test (x : Fin 3 → ZMod R) := ∏ i, fourBad (fun j =>
      ZMod.castHom (dvd_prod_of_mem p (mem_univ i)) (ZMod (p i)) (x j))
  have hit (x) : test x ∈ Set.Icc 0 1 := by
    constructor
    · apply prod_nonneg
      intro i _
      dsimp [fourBad]; split <;> norm_num
    · apply prod_le_one₀ <;> intro i _ <;> dsimp [fourBad] <;> split <;> norm_num
  have hperiod := fourBad_crt_mass p hc
  change (∑ x : Fin 3 → ZMod R, test x) = (R:ℝ)^3 * _ at hperiod
  rw [sum_three] at hperiod
  have h := three_coord_discrepancy (r := R) hD (b : ZMod R) (fun x y z => test ![x,y,z])
    (fun x y z => hit _)
  have hRp : (R : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne R)
  have hDp : 0 < (D : ℝ) := by exact_mod_cast hD
  simp only [expect_eq_sum_div_card, card_range, card_univ, ZMod.card, div_eq_mul_inv, ← sum_mul] at h
  let U := ∑ x ∈ range D, ∑ y ∈ range D, ∑ z ∈ range D,
    test ![(b:ZMod R)+x,(b:ZMod R)+y,(b:ZMod R)+z]
  have he : |U/(D:ℝ)^3 - ∏ i, fourDensity (p i)| ≤ 3 * (R:ℝ) / D := by
    rw [hperiod] at h
    change |U*(D:ℝ)⁻¹*(D:ℝ)⁻¹*(D:ℝ)⁻¹ - (R:ℝ)^3*(∏ i, fourDensity (p i))*(R:ℝ)⁻¹*(R:ℝ)⁻¹*(R:ℝ)⁻¹| ≤ _ at h
    convert h using 1 <;> congr 1; field_simp
  have hs : |U - (D:ℝ)^3 * ∏ i, fourDensity (p i)| ≤ 3*(D:ℝ)^2*R := by
    have h' := mul_le_mul_of_nonneg_left he (pow_nonneg hDp.le 3)
    rwa [← abs_of_nonneg (pow_nonneg hDp.le 3), ← abs_mul, abs_of_nonneg (pow_nonneg hDp.le 3),
      mul_sub, show (D:ℝ)^3*(U/(D:ℝ)^3) = U by field_simp,
      show (D:ℝ)^3*(3*R/D) = 3*(D:ℝ)^2*R by field_simp] at h'
  convert hs using 1
  congr 2
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro z _
  apply prod_congr rfl
  intro i _
  congr 1
  funext j
  have castAt (a : ℕ) : ((b+a : ℕ) : ZMod (p i)) =
      ZMod.castHom (dvd_prod_of_mem p (mem_univ i)) _ ((b:ZMod R)+a) := by
    rw [Nat.cast_add, map_add, map_natCast, map_natCast]
  fin_cases j <;> first | exact castAt x | exact castAt y | exact castAt z

def cube (D : ℕ) : Finset (ℕ × ℕ × ℕ) := range D ×ˢ (range D ×ˢ range D)

noncomputable def cubeBadPrimes (P : Finset ℕ) (b : ℕ) (x : ℕ × ℕ × ℕ) : Finset ℕ :=
  P.filter fun p => fourBad (fun j => ((![b+x.1,b+x.2.1,b+x.2.2] j : ℕ) : ZMod p)) = 1

private theorem fourDensity_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ fourDensity p := by
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  apply div_nonneg _ (by positivity)
  nlinarith only [h, sq_nonneg ((p:ℝ)-1)]

theorem rough_cube_sieve (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (b D r : ℕ) (hD : 0 < D)
    (y : ℝ) (hy : 1 ≤ y) (hcap : ∀ p ∈ P, (p:ℝ) ≤ y) :
    (∑ x ∈ cube D, if cubeBadPrimes P b x = ∅ then (1:ℝ) else 0) ≤
      (D:ℝ)^3*((∏ p ∈ P, (1-fourDensity p)) +
        ((2:ℝ)^(2*r))⁻¹ * ∏ p ∈ P, (1+2*fourDensity p)) +
      ((P.powerset.filter (fun t => t.card ≤ 2*r)).card : ℝ) * (3*(D:ℝ)^2*y^(2*r)) := by
  classical
  have cardC : ((cube D).card : ℝ) = (D:ℝ)^3 := by simp [cube]; ring
  have sub (x) (_ : x ∈ cube D) : cubeBadPrimes P b x ⊆ P := filter_subset .. 
  rw [← cardC]
  apply finite_box_euler_bound P (cube D) (cubeBadPrimes P b) sub fourDensity
    (fun p hh => fourDensity_nonneg (hp p hh)) r
  intro t ht hc
  let p (i : ↥t) := i.val
  have hi (i : ↥t) : (p i).Prime := hp _ (ht i.property)
  have inst (i : ↥t) : NeZero (p i) := ⟨(hi i).ne_zero⟩
  have hp0 : NeZero (∏ i, p i) := ⟨prod_ne_zero_iff.mpr (fun i _ => (hi i).ne_zero)⟩
  have cop : Pairwise (fun i j => (p i).Coprime (p j)) :=
    fun i j hij => (Nat.coprime_primes (hi i) (hi j)).mpr (fun h => hij (Subtype.ext h))
  have hbox := fourBad_box_intersection p cop b D hD
  let bad (x : ℕ × ℕ × ℕ) (i : ↥t) :=
    fourBad (fun j => ((![b+x.1,b+x.2.1,b+x.2.2] j : ℕ) : ZMod (p i)))
  have hprod (x) : (if t ⊆ cubeBadPrimes P b x then (1:ℝ) else 0) = ∏ i, bad x i := by
    split
    next h =>
      symm
      apply prod_eq_one
      intro i _
      exact (mem_filter.mp (h i.property)).2
    next h =>
      obtain ⟨a, ha, hb⟩ := not_subset.mp h
      have hne : bad x ⟨a,ha⟩ ≠ 1 := fun h1 => hb (mem_filter.mpr ⟨ht ha,h1⟩)
      apply Eq.symm
      apply prod_eq_zero (mem_univ (⟨a,ha⟩ : ↥t))
      have dich {q : ℕ} (v : Fin 3 → ZMod q) : fourBad v = 0 ∨ fourBad v = 1 := by
        unfold fourBad
        split <;> simp
      exact (dich _).resolve_right hne
  have hcount : (((cube D).filter (fun x => t ⊆ cubeBadPrimes P b x)).card : ℝ) =
      ∑ x ∈ cube D, ∏ i, bad x i := by simp_rw [← hprod]; simp
  rw [hcount, cardC, cube, sum_product]
  simp_rw [sum_product]
  have he (F : ℕ → ℝ) : ∏ i : ↥t, F (p i) = ∏ i ∈ t, F i := prod_attach _ _
  have hpN : ((∏ i, p i : ℕ) : ℝ) ≤ y^(2*r) := by
    rw [Nat.cast_prod, he (fun n => (n:ℝ))]
    calc
      _ ≤ ∏ _i ∈ t, y := prod_le_prod₀ (fun i _ => Nat.cast_nonneg i)
        (fun i hi => hcap i (ht hi))
      _ ≤ _ := by simpa using (pow_le_pow_right₀ hy hc)
  rw [← he fourDensity]
  exact hbox.trans (mul_le_mul_of_nonneg_left hpN (by positivity))

theorem rough_energy_le_box (s P : Finset ℕ) (D : ℕ) (hs : s ⊆ Ico D (2*D))
    (hr : ∀ z ∈ s, ∀ p ∈ P, ¬p ∣ z) :
    (shiftEnergy s : ℝ) ≤ ∑ x ∈ cube D, if cubeBadPrimes P D x = ∅ then (1:ℝ) else 0 := by
  classical
  let t := s ×ˢ s
  let quad := (t ×ˢ t).filter (fun q => q.1.1+q.1.2=q.2.1+q.2.2)
  let good := (cube D).filter (fun x => cubeBadPrimes P D x = ∅)
  have hN : quad.card = shiftEnergy s := by
    simp only [quad, t, shiftEnergy, card_eq_sum_ones, sum_filter, sum_product]
  rw [← hN, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  suffices quad.card ≤ good.card by exact_mod_cast this
  apply card_le_card_of_injOn (fun q => (q.1.1-D,q.1.2-D,q.2.1-D))
  · intro q hq
    obtain ⟨hmem, hsum⟩ := mem_filter.mp hq
    obtain ⟨hab,hcd⟩ := mem_product.mp hmem
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc,hd⟩ := mem_product.mp hcd
    have ha' := mem_Ico.mp (hs ha)
    have hb' := mem_Ico.mp (hs hb)
    have hc' := mem_Ico.mp (hs hc)
    apply mem_filter.mpr
    refine ⟨by simp [cube]; omega, ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro p hm
    obtain ⟨hp,hbad⟩ := mem_filter.mp hm
    have hn (z : ℕ) (hz : z ∈ s) : (z : ZMod p) ≠ 0 :=
      fun h => hr z hz p hp ((ZMod.natCast_eq_zero_iff ..).mp h)
    have rel : (q.1.1 : ZMod p)+q.1.2-q.2.1 = q.2.2 := by
      apply sub_eq_iff_eq_add.mpr
      rw [add_comm (q.2.2 : ZMod p), ← Nat.cast_add, ← Nat.cast_add, hsum]
    simp [fourBad, Nat.add_sub_of_le ha'.1, Nat.add_sub_of_le hb'.1, Nat.add_sub_of_le hc'.1,
      hn _ ha, hn _ hb, hn _ hc, rel, hn _ hd] at hbad
  · rintro ⟨⟨a,b⟩,c,d⟩ hq ⟨⟨a',b'⟩,c',d'⟩ hq' h
    simp only [quad, t, mem_coe, mem_filter, mem_product] at hq hq'
    have hA := (mem_Ico.mp (hs hq.1.1.1)).1
    have hB := (mem_Ico.mp (hs hq.1.1.2)).1
    have hC := (mem_Ico.mp (hs hq.1.2.1)).1
    have hA' := (mem_Ico.mp (hs hq'.1.1.1)).1
    have hB' := (mem_Ico.mp (hs hq'.1.1.2)).1
    have hC' := (mem_Ico.mp (hs hq'.1.2.1)).1
    simp only [Prod.mk.injEq] at h ⊢
    omega

theorem sieve_truncation_card {P : Type*} (s : Finset P) (m : ℕ) :
    (s.powerset.filter (fun u => u.card ≤ m)).card ≤ (m+1)*(s.card+1)^m := by
  classical
  let a := s.powerset.filter (fun u => u.card ≤ m)
  have hmap (u : Finset P) (hu : u ∈ a) : u.card ∈ range (m+1) :=
    mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hu).2)
  change a.card ≤ _
  rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to hmap]
  calc
    _ ≤ ∑ _j ∈ range (m+1), (s.card+1)^m := by
      apply sum_le_sum
      intro j hj
      simp only [sum_const, nsmul_eq_mul, mul_one]
      have hsub : a.filter (fun t => t.card = j) ⊆ s.powersetCard j :=
        fun _ ht => mem_powersetCard.mpr ⟨mem_powerset.mp (mem_filter.mp (mem_filter.mp ht).1).1,
          (mem_filter.mp ht).2⟩
      apply (card_le_card hsub).trans
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) j).trans
        (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hj))))
    _ = _ := by simp

end AllScalesEPSElliott.HighFrequency

-- AllScalesEPSElliott.HighFrequency.PrimeMassScales
namespace AllScalesEPSElliott

open Filter Real Finset

noncomputable section

def epsScale (u : ℝ) : ℝ := exp (exp u)

def logPrimeBand (a b u : ℝ) : Finset ℕ :=
  primesTo (epsScale (b*u)) \ primesTo (epsScale (a*u))

theorem mem_primesTo {p : ℕ} {x : ℝ} :
    p ∈ primesTo x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  rw [primesTo, Nat.mem_primesLE]
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).mp h⟩
  · rintro ⟨hp, h⟩
    exact ⟨Nat.le_floor h, hp⟩

theorem mem_logPrimeBand {p : ℕ} {a b u : ℝ} :
    p ∈ logPrimeBand a b u ↔ p.Prime ∧ epsScale (a*u) < p ∧ (p : ℝ) ≤ epsScale (b*u) := by
  change p ∈ _ \ _ ↔ _
  rw [Finset.mem_sdiff, mem_primesTo, mem_primesTo]
  grind

theorem epsScale_mono : Monotone epsScale :=
  exp_monotone.comp exp_monotone

theorem primeMass_mono {s t : Finset ℕ} (hst : s ⊆ t) : primeMass s ≤ primeMass t :=
  sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => by positivity)

private theorem mass_at_scale (h : MertensInput) :
    ∃ M : ℝ, ∀ᶠ v : ℝ in atTop, |primeMass (primesTo (epsScale v)) - v - M| ≤ 1 := by
  obtain ⟨M, B, hB, hest⟩ := h.estimate
  refine ⟨M, ?_⟩
  filter_upwards [(tendsto_exp_atTop.comp tendsto_exp_atTop).eventually hest,
    tendsto_exp_atTop.eventually_ge_atTop B] with v hv hlarge
  change |primeMass (primesTo (epsScale v)) - log (log (epsScale v)) - M| ≤ B / log (epsScale v) at hv
  simp only [epsScale, log_exp] at hv ⊢
  exact hv.trans ((div_le_one (exp_pos _)).mpr hlarge)

theorem primeMass_logPrimeBand (h : MertensInput) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ u : ℝ in atTop, (b-a)*u - 2 ≤ primeMass (logPrimeBand a b u) := by
  obtain ⟨M, hm⟩ := mass_at_scale h
  filter_upwards [(tendsto_id.const_mul_atTop ha).eventually hm,
    (tendsto_id.const_mul_atTop (ha.trans hab)).eventually hm, eventually_ge_atTop (0 : ℝ)]
    with u hlo hhi hu
  have hsub : primesTo (epsScale (a*u)) ⊆ primesTo (epsScale (b*u)) := by
    intro p hp
    obtain ⟨hpp, hpx⟩ := mem_primesTo.mp hp
    exact mem_primesTo.mpr ⟨hpp, hpx.trans (epsScale_mono (by gcongr))⟩
  have hsum := sum_sdiff hsub (f := fun p : ℕ => (p : ℝ)⁻¹)
  change primeMass (logPrimeBand a b u) + primeMass (primesTo (epsScale (a*u))) =
    primeMass (primesTo (epsScale (b*u))) at hsum
  change |primeMass (primesTo (epsScale (a*u))) - a*u - M| ≤ 1 at hlo
  change |primeMass (primesTo (epsScale (b*u))) - b*u - M| ≤ 1 at hhi
  linarith only [hsum, (abs_le.mp hlo).2, (abs_le.mp hhi).1]

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.HighFrequency.RoughEnergyScales
namespace AllScalesEPSElliott.HighFrequency

open Finset Real Filter
open scoped BigOperators

noncomputable section

private def sqMass := ∑' n : ℕ, ((n:ℝ)⁻¹)^2

private theorem fourDensity_bounds {p : ℕ} (hp : p.Prime) :
    0 ≤ fourDensity p ∧ fourDensity p ≤ 1 ∧
    4*(p:ℝ)⁻¹-6*((p:ℝ)⁻¹)^2 ≤ fourDensity p ∧ fourDensity p ≤ 4*(p:ℝ)⁻¹ := by
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hpos : 0 < (p:ℝ) := by positivity
  have hn : 0 ≤ ((p:ℝ)-1)*(((p:ℝ)-2)^2+p-1) :=
    mul_nonneg (by linarith) (by nlinarith only [sq_nonneg ((p:ℝ)-2),h])
  unfold fourDensity
  refine ⟨div_nonneg (by nlinarith only [sq_nonneg ((p:ℝ)-1),h]) (by positivity),
    (div_le_one (by positivity)).mpr (by linarith only [hn]), ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    field_simp
    linarith only [hpos]
  · rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith only [h]

private theorem euler_products (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (1-fourDensity p)) ≤ exp (-4*primeMass P+6*sqMass) ∧
    (∏ p ∈ P, (1+2*fourDensity p)) ≤ exp (8*primeMass P) := by
  have h (p : ℕ) (h : p ∈ P) := fourDensity_bounds (hp p h)
  have hSq : (∑ p ∈ P, ((p:ℝ)⁻¹)^2) ≤ sqMass := by
    have hS : Summable (fun p : ℕ => ((p:ℝ)⁻¹)^2) := by
      simpa only [inv_pow] using (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)
    exact hS.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  constructor
  · calc
      _ ≤ ∏ p ∈ P, exp (-fourDensity p) := prod_le_prod₀ (fun p hh => sub_nonneg.mpr (h p hh).2.1)
        (fun p _ => one_sub_le_exp_neg _)
      _ ≤ _ := by
        rw [← exp_sum, exp_le_exp]
        have hh := sum_le_sum fun p (ht : p ∈ P) => (h p ht).2.2.1
        simp only [sum_neg_distrib, sum_sub_distrib, ← mul_sum] at hh ⊢
        dsimp [primeMass]
        linarith only [hh,hSq]
  · calc
      _ ≤ ∏ p ∈ P, exp (2*fourDensity p) := prod_le_prod₀ (fun p hh => by
          linarith only [(h p hh).1]) (fun p _ => by simpa [add_comm] using add_one_le_exp (2*fourDensity p))
      _ ≤ _ := by
        rw [← exp_sum, exp_le_exp, ← mul_sum]
        have hh := sum_le_sum fun p (ht : p ∈ P) => (h p ht).2.2.2
        rw [← mul_sum] at hh
        dsimp [primeMass]
        linarith only [hh]

private theorem card_primes_cap {y : ℝ} (hy : 0 ≤ y) :
    ((primesTo y).card : ℝ) ≤ y := by
  have hs : primesTo y ⊆ Icc 1 ⌊y⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨(mem_primesTo.mp hp).1.one_le, Nat.le_floor (mem_primesTo.mp hp).2⟩
  have h' : (primesTo y).card ≤ ⌊y⌋₊ := by simpa using card_le_card hs
  exact (by exact_mod_cast h' : ((primesTo y).card : ℝ) ≤ ⌊y⌋₊).trans (Nat.floor_le hy)

private theorem trunc_count_bound (P : Finset ℕ) (r : ℕ) (y : ℝ) (hy : 1 ≤ log y)
    (hP : (P.card : ℝ) ≤ y) (hyp : 0 < y) :
    ((P.powerset.filter (fun t => t.card ≤ r)).card : ℝ)*y^r ≤
      exp (4*((r:ℝ)+1)*log y) := by
  have hcard := sieve_truncation_card P r
  have hc : ((P.powerset.filter (fun t => t.card ≤ r)).card : ℝ) ≤
      ((r:ℝ)+1)*((P.card:ℝ)+1)^r := by exact_mod_cast hcard
  have hB : (P.card:ℝ)+1 ≤ exp (2*log y) := by
    rw [two_mul, exp_add, exp_log hyp]
    have : 2 ≤ y := by
      calc
        _ ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
        _ ≤ y := (exp_le_exp.mpr hy).trans_eq (exp_log hyp)
    nlinarith only [this,hP, mul_nonneg (show 0 ≤ y-2 by linarith) hyp.le]
  calc
    _ ≤ ((((r:ℝ)+1)*(exp (2*log y))^r))*y^r :=
      mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hB r) (by positivity))) (pow_nonneg hyp.le _)
    _ ≤ (exp (((r:ℝ)+1)*log y)*(exp (2*log y))^r)*y^r := by
      gcongr
      exact (show (r:ℝ)+1 ≤ exp r from add_one_le_exp _).trans (exp_le_exp.mpr
        (by nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sub_nonneg.mpr hy),hy]))
    _ = exp ((((r:ℝ)+1)*log y)+(r:ℝ)*(2*log y)+(r:ℝ)*log y) := by
      rw [exp_add, exp_add, Real.exp_nat_mul, Real.exp_nat_mul, exp_log hyp]
    _ ≤ _ := by rw [exp_le_exp]; linarith only [hy]

private theorem mass_on_rough_scale (hM : MertensInput) :
    ∃ C ≥ (0:ℝ), ∀ᶠ v : ℝ in atTop,
      |primeMass (primesTo (exp (exp ((99/100)*v)))) - (99/100)*v| ≤ C := by
  obtain ⟨M,B,_,hm⟩ := hM.estimate
  have hv := tendsto_id.const_mul_atTop (show (0:ℝ) < 99/100 by norm_num)
  have he := tendsto_exp_atTop.comp hv
  refine ⟨|M|+1, by positivity, ?_⟩
  filter_upwards [(tendsto_exp_atTop.comp he).eventually hm, he.eventually_ge_atTop B]
    with v h1 h2
  change |primeMass (primesTo (exp (exp ((99/100)*v)))) -
    log (log (exp (exp ((99/100)*v)))) - M| ≤ B / log (exp (exp ((99/100)*v))) at h1
  simp only [log_exp] at h1
  have h3 := h1.trans ((div_le_one (exp_pos _)).mpr h2)
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h3).1, neg_abs_le M],
    by linarith only [(abs_le.mp h3).2, le_abs_self M]⟩

theorem rough_energy_log_scale (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ᶠ v : ℝ in atTop, ∀ (D : ℕ) (s : Finset ℕ),
      exp (exp ((199/200)*v))/2 ≤ (D:ℝ) → s ⊆ Ico D (2*D) →
      (∀ z ∈ s, ∀ p ∈ primesTo (exp (exp ((99/100)*v))), ¬p ∣ z) →
      (shiftEnergy s : ℝ) ≤ C * (D:ℝ)^3 * exp (-(396/100)*v) := by
  obtain ⟨H,hH,hmass⟩ := mass_on_rough_scale hM
  refine ⟨exp (4*H+6*sqMass)+exp (8*H)+6, by positivity, ?_⟩
  have hg := (tendsto_exp_mul_div_rpow_atTop 1 (1/200) (by norm_num)).eventually_ge_atTop 4000
  filter_upwards [hmass, hg, eventually_ge_atTop (2:ℝ)] with v hm hg hv
  intro D s hD hs hrough
  have hvp : 0 < v := by linarith
  have hdR : 0 < (D:ℝ) := lt_of_lt_of_le (by positivity) hD
  have hd : 0 < D := by exact_mod_cast hdR
  let A := exp ((99/100)*v)
  let B := exp ((199/200)*v)
  let y := exp A
  let P := primesTo y
  let r := ⌈100*v⌉₊
  have hrlo : 100*v ≤ (r:ℝ) := Nat.le_ceil _
  have hrhi : (r:ℝ) ≤ 100*v+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 100*v)).le
  have hA : 1 ≤ A := one_le_exp (by positivity)
  have hE : 4000*v ≤ exp ((1/200)*v) := by
    simpa only [rpow_one, le_div_iff₀ hvp] using hg
  have hB : B = exp ((1/200)*v)*A := by
    dsimp [A,B]; rw [← exp_add]; congr 1; ring
  have hbig : 4*((2*r : ℕ)+1 : ℝ)*A ≤ B/2 := by
    rw [hB]
    have hb : 4*((2*r : ℕ)+1 : ℝ) ≤ exp ((1/200)*v)/2 := by
      push_cast; linarith only [hE,hrhi,hv]
    linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ A from exp_nonneg _)]
  have hdec : (396/100)*v ≤ B/2 := by
    rw [hB]
    linarith only [hE,le_mul_of_one_le_right (exp_nonneg ((1/200)*v)) hA,hv]
  have hP (p : ℕ) (hh : p ∈ P) := mem_primesTo.mp hh
  have hprod := euler_products P (fun p hh => (hP p hh).1)
  change |primeMass P - (99/100)*v| ≤ H at hm
  have hmain : (∏ p ∈ P, (1-fourDensity p)) ≤ exp (4*H+6*sqMass)*exp (-(396/100)*v) := by
    rw [← exp_add]
    exact hprod.1.trans (exp_le_exp.mpr (by linarith only [(abs_le.mp hm).1]))
  have htail : ((2:ℝ)^(2*r))⁻¹ * (∏ p ∈ P, (1+2*fourDensity p)) ≤
      exp (8*H)*exp (-(396/100)*v) := by
    calc
      _ ≤ ((2:ℝ)^(2*r))⁻¹ * exp (8*primeMass P) := by gcongr; exact hprod.2
      _ = exp (-((2*r:ℕ):ℝ)*log 2 + 8*primeMass P) := by
        rw [exp_add, neg_mul, exp_neg, exp_nat_mul, exp_log (by norm_num)]
      _ ≤ _ := by
        rw [← exp_add, exp_le_exp]
        have hlog : (1/2:ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
        have hcut := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (r:ℝ) by positivity)
        push_cast
        linarith only [hcut,hrlo,(abs_le.mp hm).2,hv]
  let N := (P.powerset.filter (fun t => t.card ≤ 2*r)).card
  have hboundary : (N:ℝ) * (3*(D:ℝ)^2*y^(2*r)) ≤ 6*(D:ℝ)^3 * exp (-(396/100)*v) := by
    have htc := trunc_count_bound P (2*r) y (by simpa [y] using hA)
      (card_primes_cap (exp_nonneg _)) (exp_pos _)
    have hne : (N:ℝ)*y^(2*r) ≤ exp (B/2) := by
      exact htc.trans (exp_le_exp.mpr (by simpa [y] using hbig))
    have hsmall : exp (B/2) ≤ (2*(D:ℝ))*exp (-(396/100)*v) := by
      calc
        _ ≤ exp (B-(396/100)*v) := exp_le_exp.mpr (by linarith only [hdec])
        _ = exp B * exp (-(396/100)*v) := by rw [← exp_add]; congr 1; ring
        _ ≤ _ := by gcongr; change exp B/2 ≤ (D:ℝ) at hD; linarith only [hD]
    linarith only [mul_le_mul_of_nonneg_left (hne.trans hsmall) (show 0 ≤ 3*(D:ℝ)^2 by positivity)]
  apply (rough_energy_le_box s P D hs hrough).trans
  apply (rough_cube_sieve P (fun p hh => (hP p hh).1) D D r hd y
    (one_le_exp (exp_nonneg _)) (fun p hh => (hP p hh).2)).trans
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hmain htail) (pow_nonneg hdR.le 3),
    hboundary]

private theorem cardinal_from_energy (s : Finset ℕ) (D : ℕ) (hs : s ⊆ Ico D (2*D)) :
    s.card^4 ≤ (4*D)*shiftEnergy s := by
  let t := s ×ˢ s
  have hh : s.addEnergy s = shiftEnergy s := by
    rw [Finset.addEnergy_eq_card_filter]
    simp only [shiftEnergy, card_eq_sum_ones, sum_filter, sum_product]
  have h := Finset.card_sq_le_card_mul_addEnergy s s (range (4*D))
  rw [filter_eq_self.mpr, card_range, card_product, hh] at h
  · simpa [pow_succ, mul_assoc] using h
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    have h₁ := (mem_Ico.mp (hs ha)).2
    have h₂ := (mem_Ico.mp (hs hb)).2
    exact mem_range.mpr (by omega)

theorem weighted_rough_fourier (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (D : ℕ) (s : Finset ℕ) (h : ℤ) (a : ℕ → ℂ),
      h ≠ 0 → exp (L^(199/200:ℝ))/2 ≤ (D:ℝ) → s ⊆ Ico D (2*D) →
      (∀ z ∈ s, ∀ p ∈ primesTo (exp (L^(99/100:ℝ))), ¬p ∣ z) → (∀ z ∈ s, ‖a z‖ ≤ 1) →
      (∀ θ : AddCircle (1:ℝ), ‖trigSum s (fun z => h*z) (fun z => a z/z) θ‖ ≤
        C * L^(-(99/100):ℝ)) ∧
      (∫ θ, ‖trigSum s (fun z => h*z) (fun z => a z/z) θ‖^4 ∂(@AddCircle.haarAddCircle 1 inferInstance))
        ≤ C / D * L ^ (-(396/100):ℝ) := by
  obtain ⟨C,hC,he⟩ := rough_energy_log_scale hM
  let K := 4*C+1
  have hK : 1 ≤ K := by dsimp [K]; linarith
  refine ⟨K,by linarith,?_⟩
  filter_upwards [tendsto_log_atTop.eventually he, eventually_ge_atTop (1:ℝ)]
    with L hE hL
  intro D s h a hh hD hs hr ha
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have ex (c:ℝ) : exp (c*log L) = L^c := by rw [mul_comm, ← rpow_def_of_pos hLp]
  simp only [ex] at hE
  have hdR : (0:ℝ) < D := lt_of_lt_of_le (by positivity) hD
  have hd : 0 < D := by exact_mod_cast hdR
  have henergy := hE D s hD hs hr
  have hl (z : ℕ) (hz : z ∈ s) : D ≤ z := (mem_Ico.mp (hs hz)).1
  have hcardN : (s.card:ℝ)^4 ≤ 4*(D:ℝ)*(shiftEnergy s : ℝ) := by
    exact_mod_cast cardinal_from_energy s D hs
  constructor
  · intro θ
    have hb (z : ℕ) (hz : z ∈ s) :
        ‖(a z/(z:ℂ))*fourier (h*(z:ℤ)) θ‖ ≤ (D:ℝ)⁻¹ := by
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, norm_div, Complex.norm_natCast, div_eq_mul_inv]
      exact (mul_le_of_le_one_left (by positivity) (ha z hz)).trans
        (inv_anti₀ hdR (by exact_mod_cast hl z hz))
    have hsup : ‖trigSum s (fun z => h*z) (fun z => a z/z) θ‖ ≤ (s.card:ℝ)/D := by
      simp only [trigSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
      apply (norm_sum_le _ _).trans
      simpa [div_eq_mul_inv] using sum_le_sum hb
    apply hsup.trans
    have hp4 : (L^(-(99/100):ℝ))^4 = L^(-(396/100):ℝ) := by
      rw [← rpow_natCast _ 4, ← rpow_mul hLp.le]
      norm_num
    have hk4 : 4*C ≤ K^4 := by
      calc
        4*C ≤ K := by dsimp [K]; linarith
        _ ≤ K^4 := le_self_pow₀ hK (by decide)
    apply (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (by linarith) (rpow_nonneg hLp.le _))
      (by decide : (4:ℕ) ≠ 0)).mp
    rw [mul_pow, hp4, div_pow, div_le_iff₀ (pow_pos hdR 4)]
    apply hcardN.trans
    calc
      _ ≤ 4*(D:ℝ)*(C*D^3*L^(-(396/100):ℝ)) := by gcongr
      _ = (4*C * L^(-(396/100):ℝ))*D^4 := by ring
      _ ≤ _ := by gcongr
  · apply (weighted_rough_fourth_moment s a h hh D hd hl ha).trans
    calc
      _ ≤ (C*(D:ℝ)^3*L^(-(396/100):ℝ))*((D:ℝ)⁻¹)^4 := by gcongr
      _ = C/D * L^(-(396/100):ℝ) := by field_simp
      _ ≤ _ := by gcongr; dsimp [K]; linarith

end

end AllScalesEPSElliott.HighFrequency

-- AllScalesEPSElliott.HighFrequency.RoughShiftCorrelation
namespace AllScalesEPSElliott.HighFrequency

open MeasureTheory ComplexConjugate
open scoped BigOperators

noncomputable section

private abbrev shortPolynomial (a : ℕ → ℂ) (D : ℕ) :=
  trigSum (Finset.Icc 1 D) (fun z => (z : ℤ)) a

private theorem shortPolynomial_parseval (a : ℕ → ℂ) (D : ℕ) :
    (∫ θ, ‖shortPolynomial a D θ‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance)) = ∑ m ∈ Finset.Icc 1 D, ‖a m‖ ^ 2 := by
  let P := shortPolynomial a D
  have ho := (orthonormal_fourier (T := 1)).comp ((↑) : ℕ → ℤ)
    Nat.cast_injective
  have hs := ho.inner_sum a a (Finset.Icc 1 D)
  have ht : ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 inferInstance) ℂ P =
      ∑ m ∈ Finset.Icc 1 D, a m • fourierLp 2 (m : ℤ) := by
    simp [P, trigSum, map_sum, map_smul, fourierLp]
  change (∫ θ, ‖P θ‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance)) = _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj]
  rw [← MeasureTheory.ContinuousMap.inner_toLp (@AddCircle.haarAddCircle 1 inferInstance), ht]
  exact hs.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

private theorem integrable_cont {f : (AddCircle (1 : ℝ)) → ℝ} (h : Continuous f) : Integrable f (@AddCircle.haarAddCircle 1 inferInstance) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem roughFourier_transfer {ι : Type*} (V : Finset ι)
    (B : C((AddCircle (1 : ℝ)), ℂ)) (F G : ι → C((AddCircle (1 : ℝ)), ℂ))
    {τ g k : ℝ} (hτ : 0 < τ) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (hG : ∀ i ∈ V, ∀ θ, ‖G i θ‖ ≤ g)
    (hF : ∀ θ, ∑ i ∈ V, ‖F i θ‖ ≤ k) :
    (∫ θ, ∑ i ∈ V, ‖B θ‖ * (‖F i θ‖ * ‖G i θ‖) ∂(@AddCircle.haarAddCircle 1 inferInstance)) ≤
      τ / 2 * (∑ i ∈ V, ((∫ θ, ‖F i θ‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance)) + ∫ θ, ‖G i θ‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance))) +
        (g * k / τ ^ 3) * (∫ θ, ‖B θ‖ ^ 4 ∂(@AddCircle.haarAddCircle 1 inferInstance)) := by
  let energy (θ : (AddCircle (1 : ℝ))) := ∑ i ∈ V, (‖F i θ‖ ^ 2 + ‖G i θ‖ ^ 2)
  have henergy (θ) : 0 ≤ energy θ :=
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he : (∫ θ, energy θ ∂(@AddCircle.haarAddCircle 1 inferInstance)) =
      ∑ i ∈ V, ((∫ θ, ‖F i θ‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance)) + ∫ θ, ‖G i θ‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance)) := by
    unfold energy
    rw [integral_finsetSum _ (fun i _ => integrable_cont (by fun_prop))]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_add <;> apply integrable_cont <;> fun_prop
  rw [← he, ← integral_const_mul, ← integral_const_mul, ← integral_add]
  · apply integral_mono
    · apply integrable_cont
      fun_prop
    · apply integrable_cont
      dsimp [energy]
      fun_prop
    intro θ
    by_cases hb : ‖B θ‖ ≤ τ
    · apply le_add_of_le_of_nonneg _ (by positivity)
      unfold energy
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ τ * (‖F i θ‖ * ‖G i θ‖) := by gcongr
        _ ≤ τ / 2 * (‖F i θ‖ ^ 2 + ‖G i θ‖ ^ 2) := by
          nlinarith only [mul_nonneg hτ.le (sq_nonneg (‖F i θ‖ - ‖G i θ‖))]
    · apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (henergy θ))
      have hsmall : ‖B θ‖ * τ ^ 3 ≤ ‖B θ‖ ^ 4 := by
        calc
          _ ≤ ‖B θ‖ * ‖B θ‖ ^ 3 := by gcongr; exact le_of_not_ge hb
          _ = _ := by ring
      calc
        _ ≤ ∑ i ∈ V, ‖B θ‖ * (‖F i θ‖ * g) := by
          apply Finset.sum_le_sum
          intro i hi
          gcongr
          exact hG i hi θ
        _ = ‖B θ‖ * (∑ i ∈ V, ‖F i θ‖) * g := by
          simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        _ ≤ ‖B θ‖ * k * g := by gcongr; apply hF
        _ = (g * k / τ ^ 3) * (‖B θ‖ * τ ^ 3) := by field_simp
        _ ≤ _ := by gcongr
  · apply integrable_cont
    dsimp [energy]
    fun_prop
  · apply integrable_cont
    fun_prop

private theorem coeff_integral (a : ℕ → ℂ) {n D : ℕ} (hn : n ∈ Finset.Icc 1 D) :
    (∫ θ : (AddCircle (1 : ℝ)), fourier (n : ℤ) θ * conj (shortPolynomial a D θ) ∂(@AddCircle.haarAddCircle 1 inferInstance)) = conj (a n) := by
  rw [← MeasureTheory.ContinuousMap.inner_toLp (@AddCircle.haarAddCircle 1 inferInstance)]
  have ho := (orthonormal_fourier (T := 1)).comp ((↑) : ℕ → ℤ) Nat.cast_injective
  simp only [shortPolynomial, trigSum, map_sum, map_smul]
  simpa [fourierLp, Function.comp_def] using ho.inner_left_sum a hn

private abbrev roughMultiplier (Z : Finset ℕ) (w : ℕ → ℂ) : C((AddCircle (1 : ℝ)), ℂ) :=
  trigSum Z (fun z => (z:ℤ)) w

private theorem roughConvolution (D : ℕ) (Z : Finset ℕ) (w f g : ℕ → ℂ)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) :
    (∫ θ, roughMultiplier Z w θ * shortPolynomial f D θ *
        conj (shortPolynomial g (3 * D) θ) ∂(@AddCircle.haarAddCircle 1 inferInstance)) =
      ∑ z ∈ Z, ∑ m ∈ Finset.Icc 1 D, w z * f m * conj (g (z + m)) := by
  let P := shortPolynomial g (3 * D)
  have he (θ : (AddCircle (1 : ℝ))) :
      roughMultiplier Z w θ * shortPolynomial f D θ * conj (P θ) =
        ∑ z ∈ Z, ∑ m ∈ Finset.Icc 1 D,
          (w z * f m) * (fourier ((z + m : ℕ) : ℤ) θ * conj (P θ)) := by
    simp only [roughMultiplier, shortPolynomial, trigSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum, Nat.cast_add, fourier_add]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro m _
    ring
  change (∫ θ, roughMultiplier Z w θ * shortPolynomial f D θ * conj (P θ) ∂(@AddCircle.haarAddCircle 1 inferInstance)) = _
  simp_rw [he]
  have hi (z m : ℕ) : Integrable (fun θ : (AddCircle (1 : ℝ)) =>
      (w z * f m) * (fourier ((z + m : ℕ) : ℤ) θ * conj (P θ))) (@AddCircle.haarAddCircle 1 inferInstance) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun z _ => integrable_finsetSum _ fun m _ => hi z m)]
  apply Finset.sum_congr rfl
  intro z hz
  rw [integral_finsetSum _ (fun m _ => hi z m)]
  apply Finset.sum_congr rfl
  intro m hm
  have hz' := hZ z hz
  have hm' := Finset.mem_Icc.mp hm
  rw [integral_const_mul, coeff_integral g (Finset.mem_Icc.mpr (by omega) : z + m ∈ Finset.Icc 1 (3 * D))]

private theorem supBound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (D : ℕ) (θ : (AddCircle (1 : ℝ))) :
    ‖shortPolynomial f D θ‖ ≤ D := by
  simp only [shortPolynomial, trigSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _m ∈ Finset.Icc 1 D, (1:ℝ) := Finset.sum_le_sum fun m _ => by
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]; exact hf m
    _ = _ := by simp

private theorem energyBound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (D : ℕ) :
    (∫ θ, ‖shortPolynomial f D θ‖^2 ∂(@AddCircle.haarAddCircle 1 inferInstance)) ≤ D := by
  rw [shortPolynomial_parseval]
  calc
    _ ≤ ∑ _m ∈ Finset.Icc 1 D, (1:ℝ) := Finset.sum_le_sum fun m _ =>
      by simpa using pow_le_pow_left₀ (norm_nonneg _) (hf m) 2
    _ = _ := by simp

private theorem roughFourier_bound (Y D : ℕ) (f g : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (hD : 0 < D)
    {L C₄ Cexp : ℝ} (hL : 1 ≤ L) (h₄ : 0 ≤ C₄) (hC : 0 ≤ Cexp)
    (B : C((AddCircle (1 : ℝ)), ℂ))
    (hmoment : (∫ θ, ‖B θ‖ ^ 4 ∂(@AddCircle.haarAddCircle 1 inferInstance)) ≤ C₄ / D * L ^ (-(396 : ℝ) / 100))
    (hshort : ∀ θ : (AddCircle (1 : ℝ)), (∑ v ∈ Finset.range Y,
        ‖shortPolynomial (fun m => f (v+m)) D θ‖) ≤
          Cexp * Y * D * L ^ (-(31 : ℝ) / 100)) :
    (∫ θ, ∑ v ∈ Finset.range Y, ‖B θ‖ *
        (‖shortPolynomial (fun m => f (v+m)) D θ‖ *
         ‖shortPolynomial (fun m => g (v+m)) (3 * D) θ‖)
        ∂(@AddCircle.haarAddCircle 1 inferInstance)) ≤ (2 + 3 * Cexp * C₄) * Y * D * L ^ (-(105 : ℝ) / 100) := by
  let F (v : ℕ) := shortPolynomial (fun m => f (v+m)) D
  let G (v : ℕ) := shortPolynomial (fun m => g (v+m)) (3*D)
  let τ := L ^ (-(105 : ℝ) / 100)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hτ : 0 < τ := Real.rpow_pos_of_pos hLpos _
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hbound := roughFourier_transfer (Finset.range Y) B F G
    (g := 3 * (D : ℝ)) hτ (by positivity) (by positivity : 0 ≤ Cexp * Y * D * L ^ (-(31 : ℝ) / 100))
    (fun i _ θ => by simpa [G] using supBound (fun m => g (i+m)) (fun m => hg (i+m)) (3 * D) θ) hshort
  have hen : (∑ i ∈ Finset.range Y, ((∫ θ, ‖F i θ‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance)) +
      ∫ θ, ‖G i θ‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance))) ≤ (Y : ℝ) * (4 * D) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range Y, ((D : ℝ) + (3 * D : ℕ)) :=
        Finset.sum_le_sum fun i _ => add_le_add (energyBound _ (fun m => hf (i+m)) D)
          (energyBound _ (fun m => hg (i+m)) (3*D))
      _ = _ := by simp; ring
  have hpow : L ^ (-(31 : ℝ) / 100) / τ ^ 3 * L ^ (-(396 : ℝ) / 100) ≤ τ := by
    dsimp [τ]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hLpos.le, ← Real.rpow_sub hLpos,
      ← Real.rpow_add hLpos]
    apply Real.rpow_le_rpow_of_exponent_le hL
    norm_num
  apply hbound.trans
  calc
    _ ≤ τ / 2 * ((Y : ℝ) * (4 * D)) +
        (3 * D * (Cexp * Y * D * L ^ (-(31 : ℝ) / 100)) / τ ^ 3) *
            (C₄ / D * L ^ (-(396 : ℝ) / 100)) := by gcongr
    _ = 2 * Y * D * τ + (3 * Cexp * C₄ * Y * D) *
        (L ^ (-(31 : ℝ) / 100) / τ ^ 3 * L ^ (-(396 : ℝ) / 100)) := by
      field_simp
      ring
    _ ≤ 2 * Y * D * τ + (3 * Cexp * C₄ * Y * D) * τ := by gcongr
    _ = _ := by dsimp [τ]; ring

private theorem prefix_difference (F : ℕ → ℂ) (W : ℝ) (hW : ∀ n, ‖F n‖ ≤ W)
    (Y t : ℕ) :
    ‖(∑ v ∈ Finset.range Y, F (v+1)) - ∑ v ∈ Finset.range Y, F (v+t+1)‖ ≤ 2*t*W := by
  let g (n : ℕ) := F (n+1)
  have hs := (Finset.sum_range_add g Y t).symm.trans
    ((congrArg (fun n => ∑ i ∈ Finset.range n, g i) (Nat.add_comm Y t)).trans
      (Finset.sum_range_add g t Y))
  have heq : (∑ v ∈ Finset.range Y, F (v+1)) - ∑ v ∈ Finset.range Y, F (v+t+1) =
      (∑ v ∈ Finset.range t, g v) - ∑ v ∈ Finset.range t, g (Y+v) := by
    simpa only [g, Nat.add_comm t] using sub_eq_sub_iff_add_eq_add.mpr hs
  have hb (q : ℕ) : ‖∑ v ∈ Finset.range t, g (q+v)‖ ≤ t * W := by
    apply (norm_sum_le _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.range t) (g := fun _ => W)
      (fun v _ => hW (q+v+1))
  rw [heq]
  exact (norm_sub_le ..).trans (by have H := hb 0; simp only [zero_add] at H; linarith only [H,hb Y])

private theorem shift_prefix (F : ℕ → ℂ) (W : ℝ) (hW0 : 0 ≤ W) (hW : ∀ n, ‖F n‖ ≤ W)
    (Y D : ℕ) :
    ‖(D:ℂ) * (∑ v ∈ Finset.range Y, F (v+1)) -
      ∑ m ∈ Finset.Icc 1 D, ∑ v ∈ Finset.range Y, F (v+m)‖ ≤ D*(2*D*W) := by
  rw [show (D:ℂ)*(∑ v ∈ Finset.range Y, F (v+1)) =
        ∑ _m ∈ Finset.Icc 1 D, ∑ v ∈ Finset.range Y, F (v+1) by simp, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _m ∈ Finset.Icc 1 D, 2*(D:ℝ)*W := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hm1,hmD⟩ := Finset.mem_Icc.mp hm
      have he := prefix_difference F W hW Y (m-1)
      simp only [Nat.add_assoc, Nat.sub_add_cancel hm1] at he
      exact he.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.sub_le m 1).trans hmD) (by norm_num)) hW0)
    _ = _ := by simp

theorem rough_progression_correlation {l : ℕ} [NeZero l] (b : ZMod l)
    (Y D : ℕ) (hY : 0 < Y) (hD : 0 < D) (s : Finset ℕ)
    (w f g : ℕ → ℂ) (hs : s ⊆ Finset.Ico D (2*D))
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    {L C₄ Cexp : ℝ} (hL : 1 ≤ L) (h₄ : 0 ≤ C₄) (hC : 0 ≤ Cexp)
    (hmom : (∫ θ, ‖trigSum s (fun z => (z:ℤ)) w θ‖^4 ∂(@AddCircle.haarAddCircle 1 inferInstance)) ≤
      C₄ / D * L^(-(396:ℝ)/100))
    (hshort : ∀ θ : ℝ, (∫ x in (0:ℝ)..Y, ‖shortSum f θ D x‖) ≤
      Cexp * Y * D * L^(-(31:ℝ)/100)) :
    ‖(∑ v ∈ Finset.Icc 1 Y, ∑ z ∈ s, w z *
      (if (v:ZMod l) = b then f v else 0) * conj (g (v+z))) / (Y:ℂ)‖ ≤
      (2+3*Cexp*C₄)*L^(-(105:ℝ)/100) + 2*D*(∑ z ∈ s, ‖w z‖)/Y := by
  let f₁ (v : ℕ) := if (v : ZMod l) = b then f v else 0
  let B := roughMultiplier s w
  let F (v) := ∑ z ∈ s, w z*f₁ v*conj (g (v+z))
  let W := ∑ z ∈ s, ‖w z‖
  have normF₁ (v) : ‖f₁ v‖ ≤ 1 := by dsimp [f₁]; split <;> simp [hf]
  have normF (v) : ‖F v‖ ≤ W := by
    apply (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro z _
    rw [norm_mul,norm_mul, Complex.norm_conj, mul_assoc]
    exact mul_le_of_le_one_right (norm_nonneg _) <|
      (mul_le_mul (normF₁ v) (hg _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  let V := Finset.range Y
  let P (v : ℕ) := shortPolynomial (fun m => f₁ (v+m)) D
  let Q (v : ℕ) := shortPolynomial (fun m => g (v+m)) (3*D)
  let integrand (v : ℕ) (θ : (AddCircle (1 : ℝ))) := B θ * P v θ * conj (Q v θ)
  have hint (v : ℕ) : (∫ θ, integrand v θ ∂(@AddCircle.haarAddCircle 1 inferInstance)) = ∑ m ∈ Finset.Icc 1 D, F (v+m) := by
    change (∫ θ, B θ * P v θ * conj (Q v θ) ∂(@AddCircle.haarAddCircle 1 inferInstance)) = _
    rw [show (∫ θ, B θ * P v θ * conj (Q v θ) ∂(@AddCircle.haarAddCircle 1 inferInstance)) = _ from
      roughConvolution D s w (fun m => f₁ (v+m)) (fun m => g (v+m))
        (fun z hz => (Finset.mem_Ico.mp (hs hz)).2.le), Finset.sum_comm]
    simp [F, Nat.add_left_comm, Nat.add_comm]
  have hb := roughFourier_bound Y D f₁ g normF₁ hg hD hL h₄ hC B hmom
    (residue_short_polynomial_mean b f D Y _ hshort)
  let T := ∑ m ∈ Finset.Icc 1 D, ∑ v ∈ V, F (v+m)
  have hT : ‖T‖ ≤ (2+3*Cexp*C₄)*Y*D*L^(-(105:ℝ)/100) := by
    calc
      _ = ‖∑ v ∈ V, ∫ θ, integrand v θ ∂(@AddCircle.haarAddCircle 1 inferInstance)‖ := by simp_rw [hint]; rw [Finset.sum_comm]
      _ ≤ ∑ v ∈ V, (∫ θ, ‖integrand v θ‖ ∂(@AddCircle.haarAddCircle 1 inferInstance)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_integral_le_integral_norm _)
      _ = (∫ θ, ∑ v ∈ V, ‖B θ‖*(‖P v θ‖*‖Q v θ‖) ∂(@AddCircle.haarAddCircle 1 inferInstance)) := by
        rw [integral_finsetSum]
        · simp [integrand, mul_assoc]
        · intro v _
          apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
          fun_prop
      _ ≤ _ := hb
  have hp := shift_prefix F W (Finset.sum_nonneg fun _ _ => norm_nonneg _) normF Y D
  have he := (norm_add_le ((D:ℂ)*(∑ v ∈ V, F (v+1)) - T) T).trans (add_le_add hp hT)
  rw [sub_add_cancel, norm_mul, Complex.norm_natCast] at he
  have hDp : 0 < (D:ℝ) := by exact_mod_cast hD
  have hYp : 0 < (Y:ℝ) := by exact_mod_cast hY
  have hS : (∑ v ∈ Finset.Icc 1 Y, F v) = ∑ v ∈ V, F (v+1) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [V, add_comm]
  change ‖(∑ v ∈ Finset.Icc 1 Y, F v)/(Y:ℂ)‖ ≤ _ + 2*D*W/Y
  rw [hS, norm_div, Complex.norm_natCast, div_le_iff₀ hYp, add_mul, div_mul_cancel₀ _ hYp.ne']
  apply le_of_mul_le_mul_left _ hDp
  linarith only [he]

private theorem reciprocal_mass (s : Finset ℕ) {D : ℕ} (hDp : (0:ℝ) < D)
    (hs : s ⊆ Finset.Ico D (2*D)) (a : ℕ → ℂ) (ha : ∀ z ∈ s, ‖a z‖ ≤ 1) :
    (∑ z ∈ s, ‖a z/(z:ℂ)‖) ≤ 1 := by
    calc
      _ ≤ ∑ _z ∈ s, (D:ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro z hz
        rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
        exact (mul_le_of_le_one_left (by positivity) (ha z hz)).trans
          (inv_anti₀ hDp (by exact_mod_cast (Finset.mem_Ico.mp (hs hz)).1))
      _ = s.card / (D:ℝ) := by simp [div_eq_mul_inv]
      _ ≤ 1 := (div_le_one hDp).mpr (by exact_mod_cast (show s.card ≤ D from
        by simpa [two_mul] using Finset.card_le_card hs))

private theorem ratio_scale {L : ℝ} (hlarge : 2 ≤ L) (hLp : 0 < L) : Real.exp (2*L-4*L) * 2 ≤ L^(-(105:ℝ)/100) := by
    rw [show Real.exp (2*L-4*L)*2 = Real.exp (2*L-4*L+Real.log 2) by rw [Real.exp_add, Real.exp_log (by norm_num)], Real.rpow_def_of_pos hLp, Real.exp_le_exp]
    linarith only [Real.log_le_sub_one_of_pos hLp, Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)), hlarge]

theorem rough_shift_saving (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in Filter.atTop, ∀ (Y D : ℕ) (s : Finset ℕ) (l : ℕ)
      [NeZero l] (b : ZMod l) (a f g : ℕ → ℂ) (Cexp : ℝ),
      0 ≤ Cexp → Real.exp (L^(199/200:ℝ))/2 ≤ (D:ℝ) → (D:ℝ) ≤ Real.exp (2*L) →
      Real.exp (4*L) ≤ (Y:ℝ) → s ⊆ Finset.Ico D (2*D) →
      (∀ z ∈ s, ∀ p ∈ primesTo (Real.exp (L^(99/100:ℝ))), ¬p ∣ z) →
      (∀ z ∈ s, ‖a z‖ ≤ 1) → (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
      (∀ θ : ℝ, (∫ x in (0:ℝ)..Y, ‖shortSum f θ D x‖) ≤ Cexp*Y*D*L^(-(31:ℝ)/100)) →
      ‖(∑ v ∈ Finset.Icc 1 Y, ∑ z ∈ s, (a z/z) *
        (if (v:ZMod l) = b then f v else 0) * conj (g (v+z)))/(Y:ℂ)‖ ≤
        (3+3*Cexp*C)*L^(-(105:ℝ)/100) := by
  obtain ⟨C,hC,hL⟩ := weighted_rough_fourier hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hL, Filter.eventually_ge_atTop (2:ℝ)] with L hfour hlarge
  intro Y D s l _ b a f g Cexp hCexp hd₀ hd₁ hy hs hr ha hf hg hshort
  have hLp : 0 < L := by linarith only [hlarge]
  have hDp : 0 < (D:ℝ) := lt_of_lt_of_le (by positivity) hd₀
  have hYp : 0 < (Y:ℝ) := (Real.exp_pos _).trans_le hy
  have hD : 0 < D := by exact_mod_cast hDp
  have hY : 0 < Y := by exact_mod_cast hYp
  have hmom := (hfour D s 1 a (by norm_num) hd₀ hs hr ha).2
  simp only [one_mul, neg_div] at hmom ⊢
  apply (rough_progression_correlation b Y D hY hD s (fun z => a z/z) f g hs hf hg
    (L := L) (C₄ := C) (Cexp := Cexp) (by linarith only [hlarge]) hC.le hCexp (by simpa only [neg_div] using hmom) hshort).trans
  have hmass := reciprocal_mass s hDp hs a ha
  have hscale := ratio_scale hlarge hLp
  have hend : 2*(D:ℝ)*(∑ z ∈ s, ‖a z/(z:ℂ)‖)/Y ≤ L^(-(105:ℝ)/100) := by
    calc
      _ ≤ 2*Real.exp (2*L)*1/Real.exp (4*L) := by gcongr
      _ = Real.exp (2*L-4*L)*2 := by rw [Real.exp_sub]; ring
      _ ≤ _ := hscale
  linarith only [hend]

end

end AllScalesEPSElliott.HighFrequency
