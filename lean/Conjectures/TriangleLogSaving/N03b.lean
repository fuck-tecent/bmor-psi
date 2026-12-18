import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem Conjectures.TriangleLogSaving.N03b : (∀ (N : ℝ) (x₀ : ℝ) (k : ℤ) (n : ℕ)
  (γ m : Fin n → ℝ) (a : ℝ),
  2 < N → 0 < x₀ → 0 < a → k ≠ 0 →
  let δgrid : ℝ := 2 * Real.pi / Real.log (N / 2)
  let saw : ℝ → ℝ := fun y => y - (⌊y + 1 / 2⌋ : ℝ)
  let cexpR : ℝ → ℝ → ℂ := fun x t =>
    Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ))
  let sRel : ℝ → Fin n → ℝ := fun c j =>
    γ j - δgrid * saw (γ j / δgrid - c)
  let νRel : ℝ → Fin n → ℝ := fun c j => sRel c j - γ j
  let delta : ℝ → ℝ := fun c =>
    if a < x₀ then 0 else
      -2 / Real.sqrt a * (∑ j : Fin n,
        m j * (cexpR a (sRel c j) - cexpR a (γ j)).re) +
      2 / a * (∑ j : Fin n,
        (m j) ^ 2 * (1 - Real.cos (νRel c j * Real.log a)))
  let deltaHat : ℂ :=
    ∫ c in (0 : ℝ)..1, (delta c : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (c : ℂ))
  let θ : ℝ := δgrid * Real.log a
  let aM : ℤ → ℝ := fun r =>
    if θ + 2 * Real.pi * (r : ℝ) = 0 then 1
    else Real.sin ((θ + 2 * Real.pi * (r : ℝ)) / 2) /
      ((θ + 2 * Real.pi * (r : ℝ)) / 2)
  let Z : ℝ → ℂ := fun y =>
    ∑ j : Fin n, (m j : ℂ) * cexpR y (γ j)
  let rhs : ℂ :=
    - (1 / Real.sqrt a) * (
      (aM (-k) : ℂ) * Z (a * Real.rpow (N / 2) (-(k : ℝ))) +
      (aM k : ℂ) * star (Z (a * Real.rpow (N / 2) (k : ℝ)))) -
    (1 / a) * ((aM (-k) + aM k : ℝ) : ℂ) *
      (∑ j : Fin n, (m j : ℂ) ^ 2 * cexpR (N / 2) (-(k : ℝ) * γ j))
  (a < x₀ → deltaHat = 0) ∧
  (x₀ ≤ a → deltaHat = rhs)) := by
  intro N x₀ k n γ m a hN _ ha hk δ saw e s ν D H θ M Z rhs
  constructor
  · intro h
    simp [H, D, h]
  intro hcut
  let E := fun t : ℝ => Complex.exp (Complex.I * t)
  let q := 2 * Real.pi * (k : ℝ)
  let χ := fun c : ℝ => E (-q*c)
  let sinc := fun t : ℝ => if t = 0 then (1 : ℝ) else Real.sin (t/2) / (t/2)
  have add (x y : ℝ) : E (x+y) = E x * E y := by
    unfold E
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  have conj (x : ℝ) : starRingEnd ℂ (E x) = E (-x) := by
    unfold E
    rw [← Complex.exp_conj]
    simp
  have period (z : ℤ) : E (q*z) = 1 := by
    unfold E q
    rw [show Complex.I * ((2*Real.pi*(k : ℝ)*z : ℝ) : ℂ) =
      ((k*z : ℤ) : ℂ)*(2*Real.pi*Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have χeq (c : ℝ) : Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (c : ℂ)) = χ c := by
    unfold χ E q
    congr 1
    push_cast
    ring
  have central (t : ℝ) :
      (∫ y in (-1/2 : ℝ)..1/2, E (t*y)) = (sinc t : ℂ) := by
    by_cases ht : t = 0
    · subst t
      norm_num [E, sinc, intervalIntegral.integral_const]
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have eq (y : ℝ) : E (t*y) = Complex.exp (Complex.I*(t : ℂ)*y) := by
      unfold E
      rw [Complex.ofReal_mul, mul_assoc]
    simp only [eq]
    rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero htc)]
    unfold sinc
    rw [if_neg ht]
    push_cast
    rw [show Complex.I*(t : ℂ)*(1/2) = (t/2 : ℂ)*Complex.I by ring,
      show Complex.I*(t : ℂ)*(-1/2) = -(t/2 : ℂ)*Complex.I by ring,
      ← Complex.cos_add_sin_I, ← Complex.cos_sub_sin_I]
    field_simp
    <;> ring
  let G := fun (t y : ℝ) => E (t * saw y)
  have per (t : ℝ) : Function.Periodic (G t) 1 := by
    intro y
    have hh : saw (y+1) = saw y := by
      unfold saw
      rw [show y+1+1/2 = y+1/2+1 by ring, Int.floor_add_one]
      push_cast
      ring
    unfold G
    rw [hh]
  have localEq (t : ℝ) : Set.EqOn (G t) (fun y => E (t*y)) (Set.Ioo (-1/2 : ℝ) (1/2)) := by
    intro y hy
    have e₀ : ⌊y+1/2⌋ = (0 : ℤ) := by
      apply Int.floor_eq_iff.mpr
      norm_num
      constructor <;> linarith [hy.1, hy.2]
    simp only [G, saw, e₀, Int.cast_zero, sub_zero]
  have ig (t a b : ℝ) : IntervalIntegrable (G t) MeasureTheory.volume a b := by
    apply (per t).intervalIntegrable (t := -1/2) one_ne_zero _ a b
    rw [show (-1/2 : ℝ)+1 = 1/2 by norm_num]
    have cont : Continuous (fun y => E (t*y)) :=
      Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
    apply (cont.intervalIntegrable _ _).congr_uIoo
    rw [Set.uIoo_of_le (by norm_num : (-1/2 : ℝ) ≤ 1/2)]
    exact (localEq t).symm
  let mode := fun (t x c : ℝ) => E (t * saw (x-c)) * χ c
  have basis (t x : ℝ) : IntervalIntegrable (mode t x) MeasureTheory.volume 0 1 ∧
      (∫ c in (0 : ℝ)..1, mode t x c) = E (-q*x) * sinc (t+q) := by
    have funEq : mode t x = fun c => E (-q*x) * G (t+q) (x-c) := by
      funext c
      unfold mode χ G
      rw [← add, ← add]
      let z : ℤ := ⌊x-c+1/2⌋
      rw [show t*saw (x-c)+ -q*c = -q*x+(t+q)*saw (x-c) + q*z by unfold saw z; ring,
        add, period, mul_one]
    rw [funEq]
    constructor
    · have h := (ig (t+q) x (x-1)).comp_sub_left x
      rw [sub_self, sub_sub_cancel] at h
      exact h.const_mul _
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left, sub_zero]
      have he := (per (t+q)).intervalIntegral_add_eq (x-1) (-1/2)
      rw [sub_add_cancel, show (-1/2 : ℝ)+1 = 1/2 by norm_num] at he
      rw [he, intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (localEq (t+q)), central]
  have vanish : IntervalIntegrable χ MeasureTheory.volume 0 1 ∧
      (∫ c in (0 : ℝ)..1, χ c) = 0 := by
    have eq : χ = mode 0 0 := by funext c; simp [mode, E, χ]
    rw [eq]
    have hq : q ≠ 0 := by unfold q; exact mul_ne_zero (by positivity) (by exact_mod_cast hk)
    refine ⟨(basis _ _).1, ?_⟩
    rw [(basis _ _).2, zero_add]
    have hs : Real.sin (q/2) = 0 := by
      rw [show q/2 = k*Real.pi by unfold q; ring, Real.sin_int_mul_pi]
    simp [sinc, hq, hs]
  have even (t : ℝ) : sinc (-t) = sinc t := by
    by_cases ht : t = 0
    · simp [ht]
    simp only [sinc, if_neg ht, if_neg (neg_ne_zero.mpr ht), neg_div, Real.sin_neg, div_neg, neg_neg]
  have mn : sinc (-θ+q) = M (-k) := by
    rw [show -θ+q = -(θ+2*Real.pi*((-k : ℤ) : ℝ)) by unfold q; push_cast; ring, even]
  have mp : sinc (θ+q) = M k := rfl
  let X := fun j => γ j / δ
  let V := fun j => e a (γ j)
  let W := fun j => E (-q*X j)
  let A := fun j => -(1 / (Real.sqrt a : ℂ)) * m j * V j - (1 / (a : ℂ)) * (m j : ℂ)^2
  let B := fun j => -(1 / (Real.sqrt a : ℂ)) * m j * starRingEnd ℂ (V j) -
    (1 / (a : ℂ)) * (m j : ℂ)^2
  let part := fun (j : Fin n) (c : ℝ) =>
    A j * (mode (-θ) (X j) c - χ c) + B j * (mode θ (X j) c - χ c)
  have intPart (j : Fin n) : IntervalIntegrable (part j) MeasureTheory.volume 0 1 :=
    (((basis (-θ) (X j)).1.sub vanish.1).const_mul (A j)).add
      (((basis θ (X j)).1.sub vanish.1).const_mul (B j))
  have evalPart (j : Fin n) : (∫ c in (0 : ℝ)..1, part j c) =
      A j * (W j * M (-k)) + B j * (W j * M k) := by
    have ha' := (basis (-θ) (X j)).1
    have hb' := (basis θ (X j)).1
    unfold part
    rw [intervalIntegral.integral_add ((ha'.sub vanish.1).const_mul _) ((hb'.sub vanish.1).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ha' vanish.1, intervalIntegral.integral_sub hb' vanish.1,
      vanish.2, sub_zero, sub_zero, (basis _ _).2, (basis _ _).2, mn, mp]
    <;> rfl
  have realpart (z : ℂ) : (z.re : ℂ) = (z + starRingEnd ℂ z) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
    apply Complex.ext <;> simp <;> ring
  have cosE (t : ℝ) : (Real.cos t : ℂ) = (E t + E (-t))/2 := by
    have hr : (E t).re = Real.cos t := by
      unfold E
      rw [Complex.exp_re]
      simp
    rw [← hr, realpart, conj]
  have eEq (y t : ℝ) : e y t = E (t * Real.log y) := by
    unfold e E
    rw [Complex.ofReal_mul, mul_assoc]
  have point (c : ℝ) : (D c : ℂ) * χ c = ∑ j : Fin n, part j c := by
    unfold D
    rw [if_neg (not_lt_of_ge hcut)]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    have es : e a (s c j) = V j * E (-θ*saw (X j-c)) := by
      unfold V
      rw [eEq, eEq, ← add]
      unfold θ s X
      congr 1
      ring
    have en : ν c j * Real.log a = -θ*saw (X j-c) := by
      unfold ν s θ X
      ring
    rw [es, ← Complex.ofReal_mul (ν c j) (Real.log a), ← Complex.ofReal_cos, en, realpart, cosE, map_sub, map_mul, conj,
      show -(-θ*saw (X j-c)) = θ*saw (X j-c) by ring]
    change _ = A j * (E (-θ*saw (X j-c)) * χ c - χ c) +
      B j * (E (θ*saw (X j-c)) * χ c - χ c)
    unfold A B V
    ring
  have main : H = ∑ j : Fin n, (A j * (W j * M (-k)) + B j * (W j * M k)) := by
    unfold H
    simp only [χeq, point]
    rw [intervalIntegral.integral_finsetSum (fun j _ => intPart j)]
    exact Finset.sum_congr rfl (fun j _ => evalPart j)
  have hN₂ : 0 < N/2 := by linarith
  have hlog : 0 < Real.log (N/2) := Real.log_pos (by linarith)
  have arg (j : Fin n) : -q * X j = -(k:ℝ) * γ j * Real.log (N/2) := by
    unfold q X δ
    have hpi := Real.pi_pos
    field_simp
    <;> ring
  have wEq (j : Fin n) : e (N/2) (-(k:ℝ)*γ j) = W j := by
    rw [eEq, ← arg]
  have minus (j : Fin n) : e (a * (N/2) ^ (-(k:ℝ))) (γ j) = V j * W j := by
    unfold V W
    rw [eEq,eEq,Real.log_mul ha.ne' (Real.rpow_pos_of_pos hN₂ _).ne',Real.log_rpow hN₂, arg, ← add]
    congr 1
    ring
  have plus (j : Fin n) : starRingEnd ℂ (e (a * (N/2) ^ (k:ℝ)) (γ j)) =
      starRingEnd ℂ (V j) * W j := by
    unfold V W
    rw [eEq,eEq,Real.log_mul ha.ne' (Real.rpow_pos_of_pos hN₂ _).ne',Real.log_rpow hN₂, arg, conj, conj, ← add]
    congr 1
    ring
  rw [main]
  unfold rhs Z
  simp only [← starRingEnd_apply, map_sum, map_mul, Complex.conj_ofReal, Complex.ofReal_add,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [← Real.rpow_eq_pow] at minus plus
  rw [minus, plus, wEq]
  unfold A B
  ring
