import Mathlib
import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.PolyaVinogradov
import Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth
import Main
import Conjectures.Goldbach.KcOmegaTargetModmV2.LogLBounds

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

private lemma periodic_mul {q : ℕ} {χ : ℕ → ℂ}
    (hper : ∀ n : ℕ, χ (n + q) = χ n) (r k : ℕ) :
    χ (r + q * k) = χ r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]

private lemma periodic_mod {q : ℕ} {χ : ℕ → ℂ}
    (hper : ∀ n : ℕ, χ (n + q) = χ n) (n : ℕ) :
    χ (Nat.mod n q) = χ n := by
  exact (periodic_mul hper (Nat.mod n q) (n / q)).symm.trans
    (congrArg χ (Nat.mod_add_div n q))

-- Adapted from the character conversion in PolyaVinogradov1918CharacterSumBound.
def toChar {q : ℕ} [NeZero q] {χ : ℕ → ℂ} (h1 : χ 1 = 1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n) : DirichletCharacter ℂ q where
  toFun a := χ a.val
  map_one' := by
    change χ (ZMod.val (1 : ZMod q)) = 1
    rw [ZMod.val_one_eq_one_mod]
    exact (periodic_mod hper 1).trans h1
  map_mul' a b := by
    change χ (a * b).val = χ a.val * χ b.val
    rw [ZMod.val_mul]
    exact (periodic_mod hper (a.val * b.val)).trans (hmul a.val b.val)
  map_nonunit' a ha := by
    apply hzero
    intro hc
    apply ha
    have hu := (ZMod.isUnit_iff_coprime a.val q).mpr hc
    rwa [ZMod.natCast_zmod_val] at hu

@[simp]
lemma toChar_apply {q : ℕ} [NeZero q] {χ : ℕ → ℂ} (h1 : χ 1 = 1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n) (n : ℕ) :
    toChar h1 hzero hmul hper (n : ZMod q) = χ n := by
  change χ (ZMod.val (n : ZMod q)) = χ n
  rw [ZMod.val_natCast]
  exact periodic_mod hper n

lemma toChar_ne_one {q : ℕ} [NeZero q] {χ : ℕ → ℂ} (h1 : χ 1 = 1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hnonprincipal : ∃ n : ℕ, Nat.Coprime n q ∧ χ n ≠ 1) :
    toChar h1 hzero hmul hper ≠ 1 := by
  obtain ⟨n, hcop, hn⟩ := hnonprincipal
  intro h
  apply hn
  rw [← toChar_apply h1 hzero hmul hper n, h,
    MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hcop)]

-- The conductor reduction also works for complex-valued characters.
lemma toChar_isPrimitive {q : ℕ} [NeZero q] {χ : ℕ → ℂ} (h1 : χ 1 = 1)
    (hzero : ∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0)
    (hmul : ∀ m n : ℕ, χ (m * n) = χ m * χ n)
    (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (hprim : ∀ d : ℕ, 1 ≤ d → d < q → d ∣ q →
      ∃ a b : ℕ, Nat.Coprime a q ∧ Nat.Coprime b q ∧
        Nat.mod a d = Nat.mod b d ∧ χ a ≠ χ b) :
    (toChar h1 hzero hmul hper).IsPrimitive := by
  let ψ := toChar h1 hzero hmul hper
  change ψ.conductor = q
  have hd := ψ.conductor_dvd_level
  have hdpos : 1 ≤ ψ.conductor := Nat.pos_of_ne_zero ψ.conductor_ne_zero
  refine le_antisymm (Nat.le_of_dvd (NeZero.pos q) hd) ?_
  by_contra! hlt
  obtain ⟨a, b, ha, hb, hmod, hne⟩ := hprim ψ.conductor hdpos hlt hd
  have hval (n : ℕ) (hn : Nat.Coprime n q) :
      ψ.primitiveCharacter (n : ZMod ψ.conductor) = χ n := by
    have h := ψ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hn)
    rw [← toChar_apply h1 hzero hmul hper n]
    simpa only [Int.cast_natCast] using h
  have hcast : (a : ZMod ψ.conductor) = (b : ZMod ψ.conductor) :=
    (ZMod.natCast_eq_natCast_iff a b ψ.conductor).mpr hmod
  exact hne ((hval a ha).symm.trans ((congrArg ψ.primitiveCharacter hcast).trans (hval b hb)))

lemma primitive_ne_one {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
    (hq : 2 ≤ q) (hprim : ψ.IsPrimitive) : ψ ≠ 1 := by
  intro h
  have hq' := (DirichletCharacter.isPrimitive_def ψ).mp hprim
  rw [h, DirichletCharacter.conductor_one] at hq'
  omega

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open scoped BigOperators

theorem burgess_r_one (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q N H : ℕ) (χ : ℕ → ℂ),
      2 ≤ q →
      χ 1 = 1 →
      (∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) →
      (∀ m n : ℕ, χ (m * n) = χ m * χ n) →
      (∀ n : ℕ, χ (n + q) = χ n) →
      (∃ n : ℕ, Nat.Coprime n q ∧ χ n ≠ 1) →
      ‖∑ n ∈ Finset.Icc (N + 1) (N + H), χ n‖ ≤
        C * (q : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  obtain ⟨P, hP, hPV⟩ :=
    Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.polya_vinogradov
  refine ⟨P * (2 : ℝ) ^ ε / ε, by positivity, ?_⟩
  intro q N H χ hq h1 hzero hmul hper hnonprincipal
  let : NeZero q := ⟨by omega⟩
  have hB := hPV q (toChar h1 hzero hmul hper)
    (toChar_ne_one h1 hzero hmul hper hnonprincipal) N H
  simp only [toChar_apply] at hB
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hx : 0 < 2 * (q : ℝ) := by positivity
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  rw [Real.log_rpow hx] at hlog
  have hlog' : Real.log (2 * (q : ℝ)) ≤ (2 * (q : ℝ)) ^ ε / ε := by
    rw [le_div_iff₀ hε, mul_comm]
    linarith
  calc
    _ ≤ P * Real.sqrt (q : ℝ) * Real.log (2 * (q : ℝ)) := hB
    _ ≤ P * Real.sqrt (q : ℝ) * ((2 * (q : ℝ)) ^ ε / ε) :=
      mul_le_mul_of_nonneg_left hlog' (by positivity)
    _ = P * (2 : ℝ) ^ ε / ε * (q : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow (by norm_num) hqpos.le,
        Real.rpow_add hqpos]
      ring

end Conjectures.Goldbach.PetrowYoungBurgessAux

open Complex Filter Set MeasureTheory Asymptotics
open scoped Topology

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

variable {q : ℕ} [NeZero q]

private lemma norm_char_partial_sum_le (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {x : ℝ} (hx : 0 ≤ x) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n‖ ≤ 2 * (q : ℝ) := by
  simpa only [New.charMean_eq_zero χ hχ, zero_mul, sub_zero] using
    New.norm_sum_char_sub_le χ hx

private lemma LFunction_eq_partial_sum_integral (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s =
      s * ∫ x in Ioi (1 : ℝ), (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n) * (x : ℂ) ^ (-(s + 1)) := by
  let S : ℝ → ℂ := fun x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n
  let F : ℂ → ℂ := fun z => z * ∫ x in Ioi (1 : ℝ), S x * (x : ℂ) ^ (-(z + 1))
  have hS_meas : Measurable S :=
    (measurable_of_countable fun M : ℕ => ∑ n ∈ Finset.Icc 1 M, χ n).comp
      Nat.measurable_floor
  have hS_le (x : ℝ) (hx : 1 < x) : ‖S x‖ ≤ 2 * (q : ℝ) :=
    norm_char_partial_sum_le χ hχ (by linarith)
  have hF_an : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) (isOpen_re_gt 0)
    exact (differentiableAt_id.mul (New.differentiableAt_integral_mul_cpow hS_meas hS_le hz)).differentiableWithinAt
  have hL_an : AnalyticOnNhd ℂ χ.LFunction {z : ℂ | 0 < z.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd
      (isOpen_re_gt 0)
  have heq : χ.LFunction =ᶠ[𝓝 (2 : ℂ)] F := by
    filter_upwards [(isOpen_re_gt 1).mem_nhds (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by simp)] with z hz
    rw [χ.LFunction_eq_LSeries hz]
    have hSum : (fun M : ℕ => ∑ n ∈ Finset.Icc 1 M, ‖χ n‖) =O[atTop]
        fun M : ℕ => (M : ℝ) ^ (1 : ℝ) := by
      refine isBigO_of_le _ fun M => ?_
      have h_le : ∑ n ∈ Finset.Icc 1 M, ‖χ n‖ ≤ (M : ℝ) := by
        simpa using (Finset.Icc 1 M).sum_le_card_nsmul _ 1 fun n _ => χ.norm_le_one n
      simpa [abs_of_nonneg, Finset.sum_nonneg] using h_le
    exact LSeries_eq_mul_integral' _ zero_le_one hz hSum
  exact hL_an.eqOn_of_preconnected_of_eventuallyEq hF_an
    (convex_halfSpace_re_gt 0).isPreconnected (by simp) heq hs

lemma norm_LFunction_le_of_re_pos (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ ‖s‖ * (2 * (q : ℝ) / s.re) := by
  rw [LFunction_eq_partial_sum_integral χ hχ hs, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (New.norm_integral_mul_cpow_le (fun x hx => norm_char_partial_sum_le χ hχ (by linarith)) hs)
    (norm_nonneg _)

lemma tendsto_char_cpow_sum (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, χ n * (n : ℂ) ^ (-s))
      atTop (𝓝 (χ.LFunction s)) := by
  let c : ℕ → ℂ := fun n => if n = 0 then 0 else χ n
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ (-s)
  have hc : c 0 = 0 := by simp [c]
  have sum_eq (N : ℕ) : ∑ n ∈ Finset.Icc 0 N, c n = ∑ n ∈ Finset.Icc 1 N, χ n := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc N.zero_le, Finset.sum_insert (by simp), hc,
      zero_add, zero_add]
    exact Finset.sum_congr rfl fun n hn => by
      have hn₀ : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp [c, hn₀]
  have hS (x : ℝ) (hx : 0 ≤ x) : ‖∑ n ∈ Finset.Icc 0 ⌊x⌋₊, c n‖ ≤ 2 * (q : ℝ) := by
    rw [sum_eq]
    exact norm_char_partial_sum_le χ hχ hx
  have h_diff (t : ℝ) (ht : t ∈ Ici 1) : DifferentiableAt ℝ f t :=
    differentiableAt_id.ofReal_cpow_const (-s) (zero_lt_one.trans_le ht).ne'
  have h_int : LocallyIntegrableOn (deriv f) (Ici 1) := by
    refine (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_Ioi_deriv_ofReal_cpow zero_lt_one ?_)).locallyIntegrableOn
    simpa using hs
  have h_tendsto : Tendsto (fun n : ℕ => f n * ∑ k ∈ Finset.Icc 0 n, c k) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hpow : Tendsto (fun n : ℕ => 2 * (q : ℝ) * (n : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_rpow_neg_atTop hs).comp hcast).const_mul (2 * (q : ℝ))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hpow
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    simpa only [Nat.floor_natCast, mul_comm] using
      (calc
        ‖f n * ∑ k ∈ Finset.Icc 0 n, c k‖ =
            (n : ℝ) ^ (-s.re) * ‖∑ k ∈ Finset.Icc 0 n, c k‖ := by
          simp only [norm_mul, f]
          rw [norm_cpow_eq_rpow_re_of_pos hnR, neg_re]
        _ ≤ (n : ℝ) ^ (-s.re) * (2 * (q : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hnR.le _)
          simpa using hS (n : ℝ) hnR.le)
  have h_dom : (fun x : ℝ => deriv f x * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k) =O[atTop]
      fun x => x ^ (-(s.re + 1)) := by
    have h_const : (fun x : ℝ => ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k) =O[atTop]
        fun _ => (1 : ℝ) := by
      refine IsBigO.of_bound (2 * (q : ℝ)) ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      simpa using hS x hx
    have h_deriv := isBigO_deriv_ofReal_cpow_const_atTop (-s)
    simpa only [neg_re, neg_add', mul_one, f] using h_deriv.mul h_const
  have h_exp : -(s.re + 1) < -1 := by linarith
  have h_lim := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ (f := f) c hc h_diff h_int
    h_tendsto h_dom (integrableAtFilter_rpow_atTop_iff.mpr h_exp)
  have h_lim_val :
      0 - ∫ x in Ioi (1 : ℝ), deriv f x * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k = χ.LFunction s := by
    rw [LFunction_eq_partial_sum_integral χ hχ hs, zero_sub, ← integral_neg, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [f]
    rw [deriv_ofReal_cpow_const (-s) (zero_lt_one.trans hx).ne', sum_eq]
    rw [show -s - 1 = -(s + 1) by ring]
    ring
  rw [h_lim_val] at h_lim
  refine h_lim.congr fun n => ?_
  rw [← Finset.insert_Icc_add_one_left_eq_Icc n.zero_le, Finset.sum_insert (by simp), hc,
    mul_zero, zero_add, zero_add]
  exact Finset.sum_congr rfl fun k hk => by
    have hk₀ : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [f, c, hk₀, mul_comm]

private lemma critical_cpow_eq (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℂ) ^ (-((1 : ℂ) / 2 + (t : ℂ) * I)) =
      (((n : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) *
        exp (-I * (((t * Real.log (n : ℝ)) : ℝ) : ℂ)) := by
  have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR : (0 : ℝ) ≤ n := by positivity
  have hπ : (n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
  rw [neg_add, cpow_add _ _ hn₀]
  congr 1
  · rw [hπ, ofReal_cpow hR]
    push_cast
    ring
  · rw [cpow_def_of_ne_zero hn₀, hπ, ← ofReal_log hR]
    congr 1
    push_cast
    ring

lemma tendsto_critical_sum (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
        χ n * (((n : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) *
          exp (-I * (((t * Real.log (n : ℝ)) : ℝ) : ℂ)))
      atTop (𝓝 (χ.LFunction ((1 : ℂ) / 2 + (t : ℂ) * I))) := by
  have hs : 0 < (((1 : ℂ) / 2) + (t : ℂ) * I).re := by norm_num
  refine (tendsto_char_cpow_sum χ hχ hs).congr fun N => Finset.sum_congr rfl fun n hn => ?_
  rw [critical_cpow_eq t (Finset.mem_Icc.mp hn).1, mul_assoc]

lemma eventually_critical_sum_le (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ)
    {B : ℝ} (hB : 0 < B) (hL : ‖χ.LFunction ((1 : ℂ) / 2 + (t : ℂ) * I)‖ ≤ B) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ‖∑ n ∈ Finset.Icc 1 N,
          χ n * (((n : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) *
            exp (-I * (((t * Real.log (n : ℝ)) : ℝ) : ℂ))‖ ≤ 2 * B := by
  have ht := (tendsto_critical_sum χ hχ t).norm
  have h_mem : Iio (2 * B) ∈ 𝓝 ‖χ.LFunction ((1 : ℂ) / 2 + (t : ℂ) * I)‖ :=
    Iio_mem_nhds (by linarith)
  exact eventually_atTop.mp ((ht.eventually h_mem).mono fun _ h => (mem_Iio.mp h).le)

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Complex Filter Metric Set
open KcOmegaTargetModmV2.LogLBounds

private lemma logL_bounded_right {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖logL χ s‖ ≤ 6 := by
  rw [logL_eq_primeLogSum χ hχ LFunction_eq_zero_re (by linarith)]
  have hb := norm_primeLogSum_le_of_one_add_le_re χ
    (show (0 : ℝ) < 1 / 2 by norm_num) (show 1 + 1 / 2 ≤ s.re by linarith)
  have hlog : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  norm_num at hb hlog
  linarith

-- The two outer disks stay in the zero-free half-plane. The inner circle
-- lies in the half-plane of absolute convergence of the Euler product.
private lemma logL_right_growth :
    ∃ A θ : ℝ, 0 < A ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
        ∀ t : ℝ, ‖logL χ ((17 / 32 : ℂ) + (t : ℂ) * I)‖ ≤
          A * (1 + Real.log (32 * (q : ℝ) * (1 + |t|))) ^ θ := by
  let R₁ : ℝ := 1 / 2
  let R₂ : ℝ := 47 / 32
  let R₃ : ℝ := 95 / 64
  let R₄ : ℝ := 191 / 128
  let θ : ℝ := Real.log (R₂ / R₁) / Real.log (R₃ / R₁)
  have hlog₂ : 0 < Real.log (R₂ / R₁) := Real.log_pos (by norm_num [R₁, R₂])
  have hlog₃ : 0 < Real.log (R₃ / R₁) := Real.log_pos (by norm_num [R₁, R₃])
  have hθ₀ : 0 < θ := div_pos hlog₂ hlog₃
  have hθ₁ : θ < 1 := (div_lt_one hlog₃).mpr
    (Real.log_lt_log (by norm_num [R₁, R₂]) (by norm_num [R₁, R₂, R₃]))
  let A := (R₃ / R₂) * (6 : ℝ) ^ (1 - θ) * (4096 : ℝ) ^ θ
  refine ⟨A, θ, by dsimp [A, R₂, R₃]; positivity, hθ₀, hθ₁, ?_⟩
  intro q _ χ hχ t
  let c : ℂ := 2 + (t : ℂ) * I
  let f : ℂ → ℂ := fun w => logL χ (c + w)
  let M : ℝ := Real.log (32 * (q : ℝ) * (1 + |t|))
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hM : 0 < M := by
    apply Real.log_pos
    nlinarith [abs_nonneg t]
  have hcre : c.re = 2 := by simp [c]
  have hcn : ‖c‖ ≤ 2 + |t| := by
    simpa only [c, norm_mul, norm_I, mul_one, norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs] using norm_add_le (2 : ℂ) ((t : ℂ) * I)
  have hre (w : ℂ) (hw : ‖w‖ ≤ R₄) : 1 / 2 < (c + w).re := by
    rw [add_re, hcre]
    have hwre := neg_le_of_abs_le ((abs_re_le_norm w).trans hw)
    dsimp [R₄] at hwre
    linarith
  have hdiff (S : Set ℂ) (hS : ∀ w ∈ S, ‖w‖ ≤ R₄) :
      DifferentiableOn ℂ f S := by
    refine (differentiableOn_logL χ hχ LFunction_eq_zero_re).comp
      ((differentiableOn_const c).add differentiableOn_id) ?_
    intro w hw
    exact hre w (hS w hw)
  have hReLog : MapsTo f (ball 0 R₄) {z | z.re ≤ M} := by
    intro w hw
    have hwn := (mem_ball_zero_iff.mp hw).le
    have hrew := hre w hwn
    have hl := norm_LFunction_le_of_re_pos χ hχ (by linarith : 0 < (c + w).re)
    have hden : 2 * (q : ℝ) / (c + w).re ≤ 6 * (q : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hnorm : ‖c + w‖ ≤ 4 * (1 + |t|) := by
      have := norm_add_le c w
      dsimp [R₄] at hwn
      linarith [abs_nonneg t]
    have hb : ‖χ.LFunction (c + w)‖ ≤ 32 * (q : ℝ) * (1 + |t|) := by
      calc
        _ ≤ ‖c + w‖ * (6 * (q : ℝ)) :=
          hl.trans (mul_le_mul_of_nonneg_left hden (norm_nonneg _))
        _ ≤ (4 * (1 + |t|)) * (6 * (q : ℝ)) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (abs_nonneg t)]
    change (logL χ (c + w)).re ≤ M
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    rw [← Complex.norm_exp, exp_logL_eq_LFunction χ hχ LFunction_eq_zero_re hrew]
    exact hb
  have hf₀ : ‖f 0‖ ≤ 6 := by
    simpa only [f, add_zero] using
      logL_bounded_right χ hχ (s := c) (by rw [hcre]; norm_num)
  have h_inner (w : ℂ) (hw : ‖w‖ = R₁) : ‖f w‖ ≤ 6 := by
    have hle := neg_le_of_abs_le ((abs_re_le_norm w).trans hw.le)
    apply logL_bounded_right χ hχ
    rw [add_re, hcre]
    dsimp [R₁] at hle
    linarith
  have h_outer (w : ℂ) (hw : ‖w‖ = R₃) : ‖f w‖ ≤ 4096 * (1 + M) := by
    have hbd := Complex.borelCaratheodory hM
      (hdiff (ball 0 R₄) (fun _ hz => (mem_ball_zero_iff.mp hz).le))
      hReLog (by norm_num [R₄]) (mem_ball_zero_iff.mpr (by rw [hw]; norm_num [R₃, R₄]))
    rw [hw] at hbd
    norm_num [R₃, R₄] at hbd
    ring_nf at hbd
    linarith only [hM, hf₀, hbd]
  have h_three := hadamard_three_circles (f := f) (R₁ := R₁) (R₂ := R₂)
    (R₃ := R₃) (M₁ := 6) (M₃ := 4096 * (1 + M))
    (by norm_num [R₁]) (by norm_num [R₁, R₂]) (by norm_num [R₂, R₃])
    (by norm_num) (by linarith)
    (hdiff (closedBall 0 R₃) (fun _ hz =>
      (mem_closedBall_zero_iff.mp hz).trans (by norm_num [R₃, R₄]))) h_inner h_outer
    (-((47 / 32 : ℝ) : ℂ)) (by norm_num [R₂, Complex.norm_real, Real.norm_eq_abs])
  change ‖f (-((47 / 32 : ℝ) : ℂ))‖ ≤ (R₃ / R₂) * 6 ^ (1 - θ) *
    (4096 * (1 + M)) ^ θ at h_three
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4096) (by positivity : 0 ≤ 1 + M),
    ← mul_assoc] at h_three
  have hc : c + -((47 / 32 : ℝ) : ℂ) = (17 / 32 : ℂ) + (t : ℂ) * I := by
    push_cast
    dsimp [c]
    ring
  simpa only [f, hc, A, M] using h_three

private lemma absorb_sublinear {A θ e : ℝ} (hA : 0 < A) (hθ₀ : 0 < θ)
    (hθ₁ : θ < 1) (he : 0 < e) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 ≤ x → A * (1 + x) ^ θ ≤ B + e * x := by
  obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp
    (tendsto_rpow_atTop (sub_pos.mpr hθ₁)) (A / e)
  let U := max 1 T
  refine ⟨A * U ^ θ + e, by dsimp [U]; positivity, ?_⟩
  intro x hx
  by_cases ht : U ≤ 1 + x
  · have hh := hT (1 + x) ((le_max_right 1 T).trans ht)
    have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hh)
      (Real.rpow_nonneg (by positivity : 0 ≤ 1 + x) θ)
    rw [mul_comm _ e, mul_assoc, ← Real.rpow_add (by positivity : 0 < 1 + x),
      sub_add_cancel, Real.rpow_one] at hm
    have hb : 0 ≤ A * U ^ θ := by dsimp [U]; positivity
    linarith
  · have hh := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + x) (le_of_not_ge ht) hθ₀.le
    have hm := mul_le_mul_of_nonneg_left hh hA.le
    linarith [mul_nonneg he.le hx]

theorem lFunction_bound_right_line {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ t : ℝ, ‖χ.LFunction ((17 / 32 : ℂ) + (t : ℂ) * I)‖ ≤
        C * ((q : ℝ) * (1 + |t|)) ^ e := by
  obtain ⟨A, θ, hA, hθ₀, hθ₁, hlog⟩ := logL_right_growth
  obtain ⟨B, _, hB⟩ := absorb_sublinear hA hθ₀ hθ₁ he
  refine ⟨Real.exp B * (32 : ℝ) ^ e, by positivity, ?_⟩
  intro q _ χ hχ t
  let Q : ℝ := (q : ℝ) * (1 + |t|)
  let s : ℂ := 17 / 32 + (t : ℂ) * I
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hq (by linarith [abs_nonneg t])
  have hs : 1 / 2 < s.re := by norm_num [s, div_re, Complex.normSq_apply]
  have heq : ‖χ.LFunction s‖ = Real.exp (logL χ s).re := by
    rw [← exp_logL_eq_LFunction χ hχ LFunction_eq_zero_re hs, Complex.norm_exp]
  have hlogQ : 0 ≤ Real.log (32 * Q) := Real.log_nonneg (by linarith)
  have h := (Complex.re_le_norm (logL χ s)).trans
    ((by simpa only [s, Q, mul_assoc] using hlog q χ hχ t :
      ‖logL χ s‖ ≤ A * (1 + Real.log (32 * Q)) ^ θ).trans (hB _ hlogQ))
  calc
    ‖χ.LFunction s‖ ≤ Real.exp (B + e * Real.log (32 * Q)) :=
      heq.trans_le (Real.exp_le_exp.mpr h)
    _ = Real.exp B * (32 * Q) ^ e := by
      rw [Real.exp_add, Real.rpow_def_of_pos (by positivity : 0 < 32 * Q), mul_comm e]
    _ = Real.exp B * (32 : ℝ) ^ e * Q ^ e := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 32) (by positivity : 0 ≤ Q), mul_assoc]

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Complex Complex.HadamardThreeLines Set

-- Apply three lines to L divided by a linear factor with its zero to
-- the left of the strip. The loss from dividing at the target point is two.
theorem lFunction_bound_critical_line :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ t : ℝ, ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
        C * ((q : ℝ) * (1 + |t|)) ^ (4 / 27 : ℝ) := by
  let e : ℝ := 1 / 24
  have he : 0 < e := by norm_num [e]
  obtain ⟨C, hC, hright⟩ := lFunction_bound_right_line he
  let K : ℝ := max 36 (C * (2 : ℝ) ^ e)
  have hK : 0 < K := (by norm_num : (0 : ℝ) < 36).trans_le (le_max_left _ _)
  refine ⟨2 * K, by positivity, ?_⟩
  intro q _ χ hχ t
  let a : ℝ := 1 / 4
  let b : ℝ := 17 / 32
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  let c : ℂ := s - 2
  let Q : ℝ := (q : ℝ) * (1 + |t|)
  let g : ℂ → ℂ := fun z => χ.LFunction z / (z - c)
  have hsre : s.re = 1 / 2 := by norm_num [s, div_re, Complex.normSq_apply]
  have hcre : c.re = -(3 / 2) := by simp [c, hsre]; norm_num
  have hcim : c.im = t := by simp [c, s]
  have hc : c = (-((3 / 2 : ℝ) : ℂ)) + (t : ℂ) * I := by
    apply Complex.ext
    · simp [hcre]
    · simp [hcim]
  have hcn : ‖c‖ ≤ 2 + |t| := by
    rw [hc]
    have h := norm_add_le (-((3 / 2 : ℝ) : ℂ)) ((t : ℂ) * I)
    norm_num [Complex.norm_real, Real.norm_eq_abs, norm_mul] at h ⊢
    linarith
  have hDen (z : ℂ) (hz : a ≤ z.re) : 1 ≤ ‖z - c‖ := by
    have hr := Complex.re_le_norm (z - c)
    rw [sub_re, hcre] at hr
    dsimp [a] at hz
    linarith
  have hGrowth (z : ℂ) (hz : a ≤ z.re) : ‖g z‖ ≤ 36 * Q := by
    have hzpos : 0 < z.re := lt_of_lt_of_le (by norm_num [a]) hz
    have hd := hDen z hz
    have hden : 2 * (q : ℝ) / z.re ≤ 12 * (q : ℝ) := by
      rw [div_le_iff₀ hzpos]
      dsimp [a] at hz
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (sub_nonneg.mpr hz)]
    have hcn' : ‖c‖ ≤ (2 + |t|) * ‖z - c‖ := hcn.trans
      (le_mul_of_one_le_right (by positivity) hd)
    have hnorm : ‖z‖ ≤ 3 * (1 + |t|) * ‖z - c‖ := by
      have htri := norm_le_norm_sub_add z c
      nlinarith [mul_nonneg (abs_nonneg t) (norm_nonneg (z - c))]
    dsimp [g]
    rw [norm_div, div_le_iff₀ (by linarith)]
    calc
      _ ≤ ‖z‖ * (12 * (q : ℝ)) := (norm_LFunction_le_of_re_pos χ hχ hzpos).trans
        (mul_le_mul_of_nonneg_left hden (norm_nonneg z))
      _ ≤ (3 * (1 + |t|) * ‖z - c‖) * (12 * (q : ℝ)) :=
        mul_le_mul_of_nonneg_right hnorm (by positivity)
      _ = _ := by dsimp [Q]; ring
  have hRight (z : ℂ) (hz : z.re = b) : ‖g z‖ ≤ K * Q ^ e := by
    have hzleft : a ≤ z.re := by rw [hz]; norm_num [a, b]
    have hd := hDen z hzleft
    have hdpos : 0 < ‖z - c‖ := zero_lt_one.trans_le hd
    have hzform : z = (17 / 32 : ℂ) + (z.im : ℂ) * I := by
      apply Complex.ext
      · rw [hz]
        norm_num [b, div_re, Complex.normSq_apply]
      · norm_num [div_im, Complex.normSq_apply]
    have him : |z.im - t| ≤ ‖z - c‖ := by
      simpa only [sub_im, hcim] using Complex.abs_im_le_norm (z - c)
    have htri : |z.im| ≤ |z.im - t| + |t| := by
      simpa only [sub_add_cancel] using abs_add_le (z.im - t) t
    have hscale : 1 + |z.im| ≤ 2 * (1 + |t|) * ‖z - c‖ := by
      have haux := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1 + |t| by positivity)
      nlinarith [mul_nonneg (abs_nonneg t) (norm_nonneg (z - c))]
    have hcomp : (q : ℝ) * (1 + |z.im|) ≤ 2 * Q * ‖z - c‖ := by
      calc
        _ ≤ (q : ℝ) * (2 * (1 + |t|) * ‖z - c‖) :=
          mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg q)
        _ = _ := by dsimp [Q]; ring
    have hL : ‖χ.LFunction z‖ ≤ C * ((q : ℝ) * (1 + |z.im|)) ^ e := by
      conv_lhs => rw [hzform]
      exact hright q χ hχ z.im
    dsimp [g]
    rw [norm_div, div_le_iff₀ hdpos]
    calc
      _ ≤ C * (2 * Q * ‖z - c‖) ^ e := hL.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hcomp he.le) hC.le)
      _ = (C * (2 : ℝ) ^ e) * Q ^ e * ‖z - c‖ ^ e := by
        rw [Real.mul_rpow (by positivity : 0 ≤ 2 * Q) (norm_nonneg _),
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ Q)]
        ring
      _ ≤ K * Q ^ e * ‖z - c‖ := by
        have hp := Real.rpow_le_self_of_one_le hd (by norm_num [e] : e ≤ 1)
        gcongr
        exact le_max_right _ _
  have hab : a < b := by norm_num [a, b]
  have hgdiff : DiffContOnCl ℂ g (verticalStrip a b) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    rw [verticalStrip, closure_preimage_re, closure_Ioo hab.ne] at hz
    obtain ⟨hzleft, _⟩ : a ≤ z.re ∧ z.re ≤ b := hz
    have hn : z - c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hDen z hzleft))
    exact ((DirichletCharacter.differentiable_LFunction hχ z).fun_div
      (differentiableAt_id.sub_const c) hn).differentiableWithinAt
  have hsstrip : s ∈ verticalClosedStrip a b := by
    change a ≤ s.re ∧ s.re ≤ b
    norm_num [a, b, hsre]
  have hgbdd : BddAbove ((norm ∘ g) '' verticalClosedStrip a b) :=
    ⟨36 * Q, forall_mem_image.mpr fun z hz => hGrowth z hz.1⟩
  have hLeft (z : ℂ) (hz : z ∈ re ⁻¹' {a}) : ‖g z‖ ≤ K * Q := by
    change z.re = a at hz
    exact (hGrowth z hz.ge).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hinterp := norm_le_interp_of_mem_verticalClosedStrip' hab hsstrip hgdiff hgbdd hLeft
    (fun z hz => hRight z hz)
  have hweights : (s.re - a) / (b - a) = 8 / 9 := by norm_num [hsre, a, b]
  rw [hweights, show (1 : ℝ) - 8 / 9 = 1 / 9 by norm_num] at hinterp
  have hQ : 0 < Q := mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) (by positivity)
  have hfactor : (K * Q) ^ (1 / 9 : ℝ) * (K * Q ^ e) ^ (8 / 9 : ℝ) =
      K * Q ^ (4 / 27 : ℝ) := by
    rw [Real.mul_rpow hK.le hQ.le,
      Real.mul_rpow hK.le (Real.rpow_nonneg hQ.le _),
      ← Real.rpow_mul hQ.le]
    calc
      _ = (K ^ (1 / 9 : ℝ) * K ^ (8 / 9 : ℝ)) *
          (Q ^ (1 / 9 : ℝ) * Q ^ (e * (8 / 9 : ℝ))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hK, ← Real.rpow_add hQ]
        norm_num [e]
  rw [hfactor] at hinterp
  have hgs : ‖g s‖ = ‖χ.LFunction s‖ / 2 := by
    simp [g, c]
  rw [hgs] at hinterp
  show ‖χ.LFunction s‖ ≤ 2 * K * Q ^ (4 / 27 : ℝ)
  linarith

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

theorem eventual_weyl_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C_py : ℝ, 0 < C_py ∧
      ∀ (q : ℕ) (χ : ℕ → ℂ) (t : ℝ),
        2 ≤ q →
        χ 1 = 1 →
        (∀ n : ℕ, ¬Nat.Coprime n q → χ n = 0) →
        (∀ m n : ℕ, χ (m * n) = χ m * χ n) →
        (∀ n : ℕ, χ (n + q) = χ n) →
        (∀ d : ℕ, 1 ≤ d → d < q → d ∣ q →
          ∃ a b : ℕ, Nat.Coprime a q ∧ Nat.Coprime b q ∧
            Nat.mod a d = Nat.mod b d ∧ χ a ≠ χ b) →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ‖∑ n ∈ Finset.Icc 1 N,
            χ n * (((n : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (((t * Real.log (n : ℝ)) : ℝ) : ℂ))‖ ≤
          C_py * (((q : ℝ) * (1 + |t|)) ^ (((1 : ℝ) / 6) + ε)) := by
  obtain ⟨C, hC, hbound⟩ := lFunction_bound_critical_line
  refine ⟨2 * C, by positivity, ?_⟩
  intro q χ t hq h1 hzero hmul hper hprim
  let _ : NeZero q := ⟨by omega⟩
  let ψ := toChar h1 hzero hmul hper
  have hψ := primitive_ne_one hq (toChar_isPrimitive h1 hzero hmul hper hprim)
  let Q : ℝ := (q : ℝ) * (1 + |t|)
  have hQ : 1 ≤ Q := by
    have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    exact one_le_mul_of_one_le_of_one_le hq₁ (by linarith [abs_nonneg t])
  have hexp : (4 / 27 : ℝ) ≤ 1 / 6 + ε := by linarith
  have hL : ‖ψ.LFunction ((1 : ℂ) / 2 + (t : ℂ) * Complex.I)‖ ≤
      C * Q ^ (1 / 6 + ε) :=
    (hbound q ψ hψ t).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ hexp) hC.le)
  have hB : 0 < C * Q ^ (1 / 6 + ε) :=
    mul_pos hC (Real.rpow_pos_of_pos (zero_lt_one.trans_le hQ) _)
  obtain ⟨N₀, hN₀⟩ := eventually_critical_sum_le ψ hψ t hB hL
  exact ⟨N₀, fun N hN => by
    simpa only [ψ, toChar_apply, Q, mul_assoc] using hN₀ N hN⟩

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace PetrowRootPacking

open Finset Polynomial

noncomputable def rescale (P : ℤ[X]) (a u : ℤ) : ℤ[X] :=
  (P.taylor a).comp (C u * X)

theorem coeff_rescale (P : ℤ[X]) (a u : ℤ) (j : ℕ) :
    (rescale P a u).coeff j = (P.taylor a).coeff j * u ^ j := by
  exact comp_C_mul_X_coeff

theorem eval_rescale (P : ℤ[X]) (a u x : ℤ) :
    (rescale P a u).eval x = P.eval (a + u * x) := by
  simp [rescale, taylor_eval, add_comm]

theorem rescale_eq_comp (P : ℤ[X]) (a u : ℤ) :
    rescale P a u = P.comp (C u * X + C a) := by
  simp [rescale, taylor_apply, comp_assoc, add_comp]

theorem rescale_rescale (P : ℤ[X]) (a u b v : ℤ) :
    rescale (rescale P a u) b v = rescale P (a + u * b) (u * v) := by
  rw [rescale_eq_comp, rescale_eq_comp, rescale_eq_comp, comp_assoc]
  congr 1
  simp only [add_comp, mul_comp, C_comp, X_comp, map_add, map_mul]
  ring

theorem rescale_C_mul (P : ℤ[X]) (a u c : ℤ) :
    rescale (C c * P) a u = C c * rescale P a u := by
  simp [rescale_eq_comp]

theorem taylor_coeff_multiplicity (P : ℤ[X]) {p : ℕ} {r : ZMod p} (a : ℤ)
    (ha : (a : ZMod p) = r) (hP : P.map (Int.castRingHom (ZMod p)) ≠ 0) :
    ¬ (p : ℤ) ∣ (P.taylor a).coeff ((P.map (Int.castRingHom (ZMod p))).rootMultiplicity r) := by
  intro hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
  have h := (taylor_eq_zero r (P.map (Int.castRingHom (ZMod p)))).not.2 hP
  have hm : (P.map (Int.castRingHom (ZMod p))).rootMultiplicity r =
      ((P.map (Int.castRingHom (ZMod p))).taylor r).natTrailingDegree := by
    rw [rootMultiplicity_eq_natTrailingDegree, taylor_apply]
  have he := coeff_natTrailingDegree_ne_zero.mpr h
  apply he
  rw [← hm, ← ha, ← show (Int.castRingHom (ZMod p)) a = (a : ZMod p) from rfl, ← map_taylor,
    coeff_map]
  simpa only [Int.coe_castRingHom, ha] using hz

set_option maxHeartbeats 1200000 in
private theorem stripContent {p : ℕ} [Fact p.Prime] (P : ℤ[X]) (a : ℤ)
    (hP : P.map (Int.castRingHom (ZMod p)) ≠ 0)
    (ha : (P.map (Int.castRingHom (ZMod p))).IsRoot (a : ZMod p)) :
    ∃ c : ℕ, ∃ Q : ℤ[X],
      0 < c ∧ c ≤ (P.map (Int.castRingHom (ZMod p))).rootMultiplicity (a : ZMod p) ∧
      rescale P a p = C ((p : ℤ) ^ c) * Q ∧
      Q.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      (Q.map (Int.castRingHom (ZMod p))).natDegree ≤
        (P.map (Int.castRingHom (ZMod p))).rootMultiplicity (a : ZMod p) := by
  classical
  let m := (P.map (Int.castRingHom (ZMod p))).rootMultiplicity (a : ZMod p)
  let A := rescale P a (p : ℤ)
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hbad : ¬ C ((p : ℤ) ^ (m + 1)) ∣ A := by
    intro hd
    have hc := (C_dvd_iff_dvd_coeff _ _).1 hd m
    change (p : ℤ) ^ (m + 1) ∣ (rescale P a (p : ℤ)).coeff m at hc
    rw [coeff_rescale, pow_succ, mul_comm ((p : ℤ) ^ m) (p : ℤ),
      mul_dvd_mul_iff_right (pow_ne_zero m hp)] at hc
    exact taylor_coeff_multiplicity P a rfl hP hc
  have hE : ∃ c : ℕ, ¬ C ((p : ℤ) ^ (c + 1)) ∣ A := ⟨m, hbad⟩
  let c := Nat.find hE
  have hcm : c ≤ m := Nat.find_min' hE hbad
  have hcBad : ¬ C ((p : ℤ) ^ (c + 1)) ∣ A := Nat.find_spec hE
  have hcGood : C ((p : ℤ) ^ c) ∣ A := by
    by_cases hz : c = 0
    · simp [hz]
    · have hh := Nat.find_min hE (show c - 1 < c by omega)
      simpa [Nat.sub_add_cancel (show 1 ≤ c by omega)] using hh
  obtain ⟨Q, hQ⟩ := hcGood
  have hpA : C (p : ℤ) ∣ A := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    rw [show A.coeff j = _ from coeff_rescale P a p j]
    rcases j with _ | j
    · rw [pow_zero, mul_one, taylor_coeff_zero]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      simpa [IsRoot] using ha
    · rw [pow_succ, ← mul_assoc]
      exact dvd_mul_left _ _
  have hc0 : 0 < c := by
    by_contra! hz
    have hz' : c = 0 := by omega
    apply hcBad
    simpa [hz'] using hpA
  have hQmod : Q.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro hzero
    have hdiv : C (p : ℤ) ∣ Q := by
      rw [C_dvd_iff_dvd_coeff]
      intro j
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      simpa only [coeff_map, coeff_zero, Int.coe_castRingHom] using
        congrArg (fun S : (ZMod p)[X] => S.coeff j) hzero
    obtain ⟨T, hT⟩ := hdiv
    exact hcBad ⟨T, by rw [hQ, hT, ← mul_assoc, ← C_mul, ← pow_succ]⟩
  refine ⟨c, Q, hc0, hcm, hQ, hQmod, natDegree_le_iff_coeff_eq_zero.mpr ?_⟩
  intro j hj
  have hd : (p : ℤ) ^ (c + 1) ∣ A.coeff j := by
    rw [show A.coeff j = _ from coeff_rescale P a p j]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  rw [hQ, coeff_C_mul, pow_succ] at hd
  rw [coeff_map]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    ((mul_dvd_mul_iff_left (pow_ne_zero c hp)).mp hd)

def discContains (p : ℕ) (d : ℤ × ℕ) (x : ℤ) : Prop :=
  (p : ℤ) ^ d.2 ∣ x - d.1

set_option maxHeartbeats 1800000 in
theorem cover_normalized {p : ℕ} [Fact p.Prime] (n : ℕ) (P : ℤ[X]) (hn : 0 < n)
    (hP : P.map (Int.castRingHom (ZMod p)) ≠ 0) :
    ∃ D : Finset (ℤ × ℕ),
      D.card ≤ (P.map (Int.castRingHom (ZMod p))).natDegree ∧
      (∀ x : ℤ, (p : ℤ) ^ n ∣ P.eval x → ∃ d ∈ D, discContains p d x) ∧
      ∀ d ∈ D, C ((p : ℤ) ^ n) ∣ rescale P d.1 ((p : ℤ) ^ d.2) := by
  classical
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    let A := P.map (Int.castRingHom (ZMod p))
    let R := A.roots.toFinset
    have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hcover (r : ZMod p) (hr : r ∈ R) :
        ∃ D : Finset (ℤ × ℕ), D.card ≤ A.rootMultiplicity r ∧
          (∀ x : ℤ, (x : ZMod p) = r → (p : ℤ) ^ n ∣ P.eval x →
            ∃ d ∈ D, discContains p d x) ∧
          ∀ d ∈ D, C ((p : ℤ) ^ n) ∣ rescale P d.1 ((p : ℤ) ^ d.2) := by
      let a : ℤ := r.val
      have ha : (a : ZMod p) = r := by simp [a]
      have hr' : A.IsRoot r := (mem_roots hP).1 (Multiset.mem_toFinset.mp hr)
      obtain ⟨c, Q, hc, hm, hQ, hQmod, hdeg⟩ := stripContent P a hP (ha ▸ hr')
      rw [ha] at hm hdeg
      by_cases hnc : n ≤ c
      · refine ⟨{(a, 1)}, ?_, ?_, ?_⟩
        · rw [Finset.card_singleton]
          exact hc.trans_le hm
        · intro x hx _
          refine ⟨(a, 1), mem_singleton_self _, ?_⟩
          simpa only [discContains, pow_one] using
            (ZMod.intCast_eq_intCast_iff_dvd_sub a x p).1 (ha.trans hx.symm)
        · intro d hd
          rw [Finset.mem_singleton] at hd
          subst d
          rw [pow_one, hQ]
          exact dvd_mul_of_dvd_left (C_dvd_iff_dvd_coeff _ _ |>.mpr (fun j => by
            rw [coeff_C]
            split_ifs
            · exact pow_dvd_pow _ hnc
            · exact dvd_zero _)) _
      · have hcn : c ≤ n := by omega
        obtain ⟨D, hcard, hroot, hcert⟩ := ih (n - c) (by omega) Q (by omega) hQmod
        let f (d : ℤ × ℕ) : ℤ × ℕ := (a + (p : ℤ) * d.1, d.2 + 1)
        refine ⟨D.image f, card_image_le.trans (hcard.trans hdeg), ?_, ?_⟩
        · intro x hx hrootx
          have hdx : (p : ℤ) ∣ x - a :=
            (ZMod.intCast_eq_intCast_iff_dvd_sub a x p).1 (ha.trans hx.symm)
          obtain ⟨y, hy⟩ := hdx
          have hxy : x = a + (p : ℤ) * y := by linarith
          have hrooty : (p : ℤ) ^ (n - c) ∣ Q.eval y := by
            rw [hxy, ← eval_rescale, hQ, eval_mul, eval_C, ← Nat.add_sub_of_le hcn,
              pow_add, mul_dvd_mul_iff_left (pow_ne_zero c hp)] at hrootx
            exact hrootx
          obtain ⟨d, hd, hdy⟩ := hroot y hrooty
          refine ⟨f d, mem_image_of_mem _ hd, ?_⟩
          obtain ⟨z, hz⟩ := hdy
          have he : y - d.1 = (p : ℤ) ^ d.2 * z := hz
          refine ⟨z, ?_⟩
          change x - (a + (p : ℤ) * d.1) = (p : ℤ) ^ (d.2 + 1) * z
          rw [hxy, pow_succ]
          linear_combination (p : ℤ) * he
        · intro d hd
          obtain ⟨b, hb, rfl⟩ := mem_image.1 hd
          have he : rescale (rescale P a p) b.1 ((p : ℤ) ^ b.2) =
              rescale P (f b).1 ((p : ℤ) ^ (f b).2) := by
            rw [rescale_rescale]
            simp only [f, pow_succ, mul_comm]
          rw [← he, hQ, rescale_C_mul]
          obtain ⟨T, hT⟩ := hcert b hb
          rw [hT, ← mul_assoc, ← C_mul, ← pow_add, Nat.add_sub_of_le hcn]
          exact dvd_mul_right _ _
    choose D hDcard hDroot hDcert using hcover
    refine ⟨R.attach.biUnion (fun r => D r.1 r.2), ?_, ?_, ?_⟩
    · refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ r ∈ R.attach, A.rootMultiplicity r.1 :=
          sum_le_sum fun r _ => hDcard r.1 r.2
        _ = ∑ r ∈ R, A.rootMultiplicity r := Finset.sum_attach R (fun r => A.rootMultiplicity r)
        _ = A.roots.card := by simp only [← count_roots, R, Multiset.toFinset_sum_count_eq]
        _ ≤ A.natDegree := A.card_roots'
    · intro x hx
      have hpn : (p : ℤ) ∣ (p : ℤ) ^ n := by
        simpa only [pow_one] using (pow_dvd_pow (p : ℤ) (show 1 ≤ n by omega))
      have hd : (p : ℤ) ∣ P.eval x := hpn.trans hx
      have hz : A.IsRoot (x : ZMod p) := by
        rw [IsRoot]
        simpa [A, ← eval₂_at_apply] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
      have hr : (x : ZMod p) ∈ R := Multiset.mem_toFinset.2 ((mem_roots hP).2 hz)
      obtain ⟨d, hd', hx'⟩ := hDroot (x : ZMod p) hr x rfl hx
      exact ⟨d, mem_biUnion.2 ⟨⟨(x : ZMod p), hr⟩, mem_attach _ _, hd'⟩, hx'⟩
    · intro d hd
      obtain ⟨r, _, hr⟩ := mem_biUnion.1 hd
      exact hDcert r.1 r.2 d hr

set_option maxHeartbeats 600000 in
theorem cover_of_not_content {p : ℕ} [Fact p.Prime] (n : ℕ) (P : ℤ[X])
    (hP : ¬ C ((p : ℤ) ^ n) ∣ P) :
    ∃ D : Finset (ℤ × ℕ), D.card ≤ P.natDegree ∧
      (∀ x : ℤ, (p : ℤ) ^ n ∣ P.eval x → ∃ d ∈ D, discContains p d x) ∧
      ∀ d ∈ D, C ((p : ℤ) ^ n) ∣ rescale P d.1 ((p : ℤ) ^ d.2) := by
  classical
  have hn : n ≠ 0 := by
    intro he
    simp [he] at hP
  have hbad : ¬ C ((p : ℤ) ^ (n - 1 + 1)) ∣ P := by rwa [Nat.sub_add_cancel (by omega)]
  have hE : ∃ k : ℕ, ¬ C ((p : ℤ) ^ (k + 1)) ∣ P := ⟨n - 1, hbad⟩
  let c := Nat.find hE
  have hcn : c < n := by
    have hc := Nat.find_min' hE hbad
    omega
  have hcBad : ¬ C ((p : ℤ) ^ (c + 1)) ∣ P := Nat.find_spec hE
  have hcGood : C ((p : ℤ) ^ c) ∣ P := by
    by_cases hz : c = 0
    · simp [hz]
    · have hh := Nat.find_min hE (show c - 1 < c by omega)
      simpa [Nat.sub_add_cancel (show 1 ≤ c by omega)] using hh
  obtain ⟨Q, hQ⟩ := hcGood
  have hQmod : Q.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro hzero
    have hdiv : C (p : ℤ) ∣ Q := by
      rw [C_dvd_iff_dvd_coeff]
      intro j
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      simpa only [coeff_map, coeff_zero, Int.coe_castRingHom] using
        congrArg (fun S : (ZMod p)[X] => S.coeff j) hzero
    obtain ⟨T, hT⟩ := hdiv
    exact hcBad ⟨T, by rw [hQ, hT, ← mul_assoc, ← C_mul, ← pow_succ]⟩
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hdeg : Q.natDegree = P.natDegree := by rw [hQ, natDegree_C_mul (pow_ne_zero _ hp)]
  obtain ⟨D, hcard, hroot, hcert⟩ := cover_normalized (n - c) Q (by omega) hQmod
  refine ⟨D, hcard.trans (natDegree_map_le.trans hdeg.le), ?_, ?_⟩
  · intro x hx
    apply hroot x
    rw [hQ, eval_mul, eval_C, ← Nat.add_sub_of_le hcn.le, pow_add,
      mul_dvd_mul_iff_left (pow_ne_zero c hp)] at hx
    exact hx
  · intro d hd
    obtain ⟨T, hT⟩ := hcert d hd
    rw [hQ, rescale_C_mul, hT, ← mul_assoc, ← C_mul, ← pow_add, Nat.add_sub_of_le hcn.le]
    exact dvd_mul_right _ _

theorem recenter_disc {p n : ℕ} (P : ℤ[X]) (d : ℤ × ℕ) {a : ℤ}
    (ha : discContains p d a)
    (h : C ((p : ℤ) ^ n) ∣ rescale P d.1 ((p : ℤ) ^ d.2)) :
    C ((p : ℤ) ^ n) ∣ rescale P a ((p : ℤ) ^ d.2) := by
  obtain ⟨b, hb⟩ := ha
  have hab : a = d.1 + (p : ℤ) ^ d.2 * b := by
    change a - d.1 = _ at hb
    linarith
  have hrescale := rescale_rescale P d.1 ((p : ℤ) ^ d.2) b 1
  rw [mul_one, ← hab] at hrescale
  obtain ⟨Q, hQ⟩ := h
  rw [← hrescale, hQ, rescale_C_mul]
  exact dvd_mul_right _ _

set_option maxHeartbeats 800000 in
theorem derivative_root_reduction {p : ℕ} [Fact p.Prime] (n e : ℕ) (he : e < n)
    (P : ℤ[X]) :
    ∃ R : Finset (ZMod (p ^ (n - e))), R.card ≤ P.natDegree ∧
      ∀ a : ℤ, (p : ℤ) ^ n ∣ P.eval a → ¬ (p : ℤ) ^ (e + 1) ∣ P.derivative.eval a →
        (a : ZMod (p ^ (n - e))) ∈ R := by
  classical
  by_cases hP : C ((p : ℤ) ^ n) ∣ P
  · refine ⟨∅, by simp, ?_⟩
    intro a _ hd
    obtain ⟨Q, hQ⟩ := hP
    rw [hQ, derivative_C_mul, eval_mul, eval_C] at hd
    exact (hd (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)).elim
  · obtain ⟨D, hcard, hcover, hcert⟩ := cover_of_not_content n P hP
    let f : ℤ × ℕ → ZMod (p ^ (n - e)) := fun d => d.1
    refine ⟨D.image f, card_image_le.trans hcard, ?_⟩
    intro a ha ha'
    obtain ⟨d, hd, had⟩ := hcover a ha
    have hdeep : n - e ≤ d.2 := by
      by_contra! hlt
      have hdn : d.2 ≤ n := by omega
      have h := (C_dvd_iff_dvd_coeff _ _).1 (recenter_disc P d had (hcert d hd)) 1
      rw [coeff_rescale, taylor_coeff_one, pow_one] at h
      have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      rw [← Nat.sub_add_cancel hdn, pow_add,
        mul_dvd_mul_iff_right (pow_ne_zero _ hp)] at h
      exact ha' ((pow_dvd_pow _ (show e + 1 ≤ n - d.2 by omega)).trans h)
    have hh : (p : ℤ) ^ (n - e) ∣ a - d.1 := (pow_dvd_pow _ hdeep).trans had
    have hf : f d = (a : ZMod (p ^ (n - e))) := by
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2
      simpa [Nat.cast_pow] using hh
    exact hf ▸ mem_image_of_mem f hd

end PetrowRootPacking

namespace GoldbachBurgessPrimePower

private theorem petrow_deep_depth_parameters {K : ℕ} (hK : 2 ≤ K) :
    let j := (K + 1) / 3
    let r := if K % 3 = 1 then 1 else 0
    0 < j ∧ j ≤ K / 2 ∧ K / 2 ≤ 2 * j ∧ K ≤ 4 * j ∧
    r ≤ 1 ∧ K ≤ 3 * j + r ∧ (r = 1 → K = 3 * j + 1) := by
  dsimp only
  split <;> omega

theorem petrow_shallow_real_exponent_budgets {k μ e β : ℕ} (hμ : μ ≤ k) (hβ : β ≤ 1)
    (he : e < (k - μ + 1) / 3) :
    let j := (k - μ - e) / 2
    let r := (k - μ - e) % 2
    let u := ((k - j : ℕ) : ℝ) - (r : ℝ) * (1 - β) / 2 + β
    u ≤ 2 * (β : ℝ) + (k : ℝ) / 2 + (μ + e : ℕ) + μ ∧
    u ≤ 2 * (β : ℝ) + (k : ℝ) * (2 / 3) + μ ∧ u ≤ 2 * (β : ℝ) + k := by
  let j := (k - μ - e) / 2
  let r := (k - μ - e) % 2
  have hjk : j ≤ k := by dsimp [j]; omega
  have hk : k = 2 * j + e + r + μ := by dsimp [j, r]; omega
  have he3 : 3 * e + μ ≤ k := by omega
  have hr : r ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hk' : (k : ℝ) = 2 * (j : ℝ) + e + r + μ := by exact_mod_cast hk
  have he3' : 3 * (e : ℝ) + μ ≤ k := by exact_mod_cast he3
  have hr' : (r : ℝ) ≤ 1 := by exact_mod_cast hr
  have hμ' : 0 ≤ (μ : ℝ) := by positivity
  have hj' : 0 ≤ (j : ℝ) := by positivity
  have he' : 0 ≤ (e : ℝ) := by positivity
  have hr0 : 0 ≤ (r : ℝ) := by positivity
  change let u := ((k - j : ℕ) : ℝ) - (r : ℝ) * (1 - β) / 2 + β
    u ≤ 2 * (β : ℝ) + (k : ℝ) / 2 + (μ + e : ℕ) + μ ∧
    u ≤ 2 * (β : ℝ) + (k : ℝ) * (2 / 3) + μ ∧ u ≤ 2 * (β : ℝ) + k
  dsimp only
  rw [Nat.cast_sub hjk, Nat.cast_add]
  interval_cases β
  · norm_num
    exact ⟨by linarith, by linarith, by linarith⟩
  · norm_num
    exact ⟨by linarith, by linarith, by linarith⟩

theorem petrow_deep_real_exponent_budgets {k μ β : ℕ} (hμ : μ ≤ k) (hβ : β ≤ 1)
    (hK : 2 ≤ k - μ) :
    let K := k - μ
    let j := (K + 1) / 3
    let r : ℕ := if K % 3 = 1 then 1 else 0
    let u := ((k - j : ℕ) : ℝ) - (r : ℝ) * (1 - β) / 3 + β
    u ≤ 2 * (β : ℝ) + (k : ℝ) / 2 + (μ + j : ℕ) + μ ∧
    u ≤ 2 * (β : ℝ) + (k : ℝ) * (2 / 3) + μ ∧ u ≤ 2 * (β : ℝ) + k := by
  let K := k - μ
  let j := (K + 1) / 3
  let r : ℕ := if K % 3 = 1 then 1 else 0
  have hd := petrow_deep_depth_parameters hK
  change _ ∧ _ ∧ _ ∧ K ≤ 4 * j ∧ r ≤ 1 ∧ K ≤ 3 * j + r ∧ _ at hd
  have hjk : j ≤ k := by dsimp [j, K]; omega
  have hk4 : k ≤ 4 * j + μ := by have := hd.2.2.2.1; dsimp [K] at this; omega
  have hk3 : k ≤ 3 * j + r + μ := by have := hd.2.2.2.2.2.1; dsimp [K] at this; omega
  have hk4' : (k : ℝ) ≤ 4 * (j : ℝ) + μ := by exact_mod_cast hk4
  have hk3' : (k : ℝ) ≤ 3 * (j : ℝ) + r + μ := by exact_mod_cast hk3
  have hr' : (r : ℝ) ≤ 1 := by exact_mod_cast hd.2.2.2.2.1
  have hμ' : 0 ≤ (μ : ℝ) := by positivity
  have hj' : 0 ≤ (j : ℝ) := by positivity
  have hr0 : 0 ≤ (r : ℝ) := by positivity
  change let u := ((k - j : ℕ) : ℝ) - (r : ℝ) * (1 - β) / 3 + β
    u ≤ 2 * (β : ℝ) + (k : ℝ) / 2 + (μ + j : ℕ) + μ ∧
    u ≤ 2 * (β : ℝ) + (k : ℝ) * (2 / 3) + μ ∧ u ≤ 2 * (β : ℝ) + k
  dsimp only
  rw [Nat.cast_sub hjk, Nat.cast_add]
  interval_cases β
  · norm_num
    exact ⟨by linarith, by linarith, by linarith⟩
  · norm_num
    exact ⟨by linarith, by linarith, by linarith⟩

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

theorem petrow_last_layer_weight {p n : ℕ} (hp : 0 < p) (hn : 1 ≤ n) (r : ℝ) :
    (p : ℝ) ^ (n - 1) * (p : ℝ) ^ r = (p : ℝ) ^ ((n : ℝ) - 1 + r) := by
  have h : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub hn (R := ℝ)
  rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity), h]

theorem petrow_power_weight_budgets {p k s m : ℕ} (hp : 1 ≤ p) (u slack : ℝ)
    (h₁ : u ≤ slack + (k : ℝ) / 2 + s + m)
    (h₂ : u ≤ slack + (k : ℝ) * (2 / 3) + m)
    (h₃ : u ≤ slack + k) :
    (p : ℝ) ^ u ≤ (p : ℝ) ^ slack * (Real.sqrt (p ^ k : ℕ) * (p ^ s : ℕ) * (p ^ m : ℕ)) ∧
    (p : ℝ) ^ u ≤ (p : ℝ) ^ slack * (((p ^ k : ℕ) : ℝ) ^ (2 / 3 : ℝ) * (p ^ m : ℕ)) ∧
    (p : ℝ) ^ u ≤ (p : ℝ) ^ slack * (p ^ k : ℕ) := by
  have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := by linarith
  push_cast
  simp only [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp₀.le, ← Real.rpow_add hp₀]
  exact ⟨Real.rpow_le_rpow_of_exponent_le hp₁ (by linarith),
    Real.rpow_le_rpow_of_exponent_le hp₁ (by linarith),
    Real.rpow_le_rpow_of_exponent_le hp₁ h₃⟩

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset
open scoped Classical

theorem petrow_sum_valuation_partition {ι : Type*} [Fintype ι]
    (p : ℤ) (t : ℕ) (P : ι → ℤ) (F : ι → ℂ) :
    (∑ x, F x) = (∑ e : Fin t, ∑ x,
      if p ^ e.val ∣ P x ∧ ¬ p ^ (e.val + 1) ∣ P x then F x else 0) +
      ∑ x, if p ^ t ∣ P x then F x else 0 := by
  classical
  rw [sum_comm, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  induction t with
  | zero => rw [Fin.sum_univ_zero]; simp
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hstep : (if p ^ t ∣ P x ∧ ¬ p ^ (t + 1) ∣ P x then F x else 0) +
        (if p ^ (t + 1) ∣ P x then F x else 0) =
        if p ^ t ∣ P x then F x else 0 := by
      by_cases ht : p ^ t ∣ P x
      · by_cases ht' : p ^ (t + 1) ∣ P x <;> simp [ht, ht']
      · have ht' : ¬ p ^ (t + 1) ∣ P x :=
          fun hh => ht ((pow_dvd_pow _ (by omega : t ≤ t + 1)).trans hh)
        simp [ht, ht']
    rw [add_assoc, hstep, ← ih]

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset Polynomial

private theorem petrow_eval_sub_dvd_of_stationary {p h j t : ℕ} (hjt : h ≤ j + t) (hjj : h ≤ 2 * j)
    (P : ℤ[X]) (x y : ℤ) (ht : (p : ℤ) ^ t ∣ P.derivative.eval x) :
    (p : ℤ) ^ h ∣ P.eval (x + (p : ℤ) ^ j * y) - P.eval x := by
  obtain ⟨c, hc⟩ := P.exists_mul_sq_add_linear_part_eq_eval_add x ((p : ℤ) ^ j * y)
  rw [← hc, add_sub_cancel_right]
  apply dvd_add
  · rw [mul_pow, ← pow_mul]
    exact (pow_dvd_pow _ (by omega : h ≤ j * 2)).trans ((dvd_mul_right _ _).trans (dvd_mul_left _ _))
  · rw [← mul_assoc, mul_comm (P.derivative.eval x) ((p : ℤ) ^ j)]
    apply (pow_dvd_pow _ hjt).trans
    rw [pow_add]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_left _ ht) _

private theorem petrow_eval_shift_dvd_iff {p h j t : ℕ} (hjt : h ≤ j + t) (hjj : h ≤ 2 * j)
    (P : ℤ[X]) (x y : ℤ) (ht : (p : ℤ) ^ t ∣ P.derivative.eval x) :
    (p : ℤ) ^ h ∣ P.eval (x + (p : ℤ) ^ j * y) ↔ (p : ℤ) ^ h ∣ P.eval x := by
  have hd := petrow_eval_sub_dvd_of_stationary hjt hjj P x y ht
  constructor
  · intro hh
    convert dvd_sub hh hd using 1
    ring
  · intro hh
    convert dvd_add hd hh using 1
    ring

theorem petrow_eval_shift_dvd_iff_of_le {p h j : ℕ} (hj : h ≤ j)
    (P : ℤ[X]) (x y : ℤ) :
    (p : ℤ) ^ h ∣ P.eval (x + (p : ℤ) ^ j * y) ↔ (p : ℤ) ^ h ∣ P.eval x :=
  petrow_eval_shift_dvd_iff (t := 0) (by omega) (by omega) P x y (by simp)

theorem petrow_exact_derivative_shift_iff {p j t : ℕ} (hj : t < j)
    (P : ℤ[X]) (x y : ℤ) :
    ((p : ℤ) ^ t ∣ P.derivative.eval (x + (p : ℤ) ^ j * y) ∧
      ¬ (p : ℤ) ^ (t + 1) ∣ P.derivative.eval (x + (p : ℤ) ^ j * y)) ↔
      ((p : ℤ) ^ t ∣ P.derivative.eval x ∧
        ¬ (p : ℤ) ^ (t + 1) ∣ P.derivative.eval x) := by
  rw [petrow_eval_shift_dvd_iff_of_le (by omega : t ≤ j),
    petrow_eval_shift_dvd_iff_of_le (by omega : t + 1 ≤ j)]

end GoldbachBurgessPrimePower
