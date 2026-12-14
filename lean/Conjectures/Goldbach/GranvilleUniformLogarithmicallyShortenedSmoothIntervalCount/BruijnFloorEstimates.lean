import Mathlib
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.BruijnPrimeAverages
import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.BruijnPrimeIntervals

-- Adapted from Conjectures.Goldbach.DeBruijn1951DickmanSmoothAsymptotic.FloorEstimates.
-- Apache-2.0. Local module and namespace names keep the Dickman proof separate
-- from the declarations used in the short-interval variance estimate.

-- Adapted from OpenAI, openai/math, revision 231fff3d84657fd4e36282e32c099d048bbe6b68, Apache-2.0.
-- Ported to the 4.36 toolchain.

-- ChebyshevDischarge
section
namespace OAI

namespace SlimDickman
open Finset Filter
open scoped Topology

theorem primeCounting_le_self (N : ℕ) : Nat.primeCounting N ≤ N := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc
    _ ≤ (Icc 1 N).card := card_le_card (fun p hp =>
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le,(Nat.mem_primesLE.mp hp).1⟩)
    _ = N := by simp

theorem chebyshevPrimeCountingInput : PublishedInputs.ChebyshevPrimeCountingInput := by
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  let C : ℝ := max (Real.log 4+1) (Real.log (max 2 x₀))
  have hC : 0 ≤ C := (by positivity : (0 : ℝ) ≤ Real.log 4+1).trans (le_max_left _ _)
  refine ⟨C,hC,fun x hx => ?_⟩
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases hxx : x₀ ≤ x
  · exact (hx₀ x hxx).trans (by
      apply div_le_div_of_nonneg_right _ hlog.le
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · have hpn : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast primeCounting_le_self ⌊x⌋₊
    have hp : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x :=
      hpn.trans (Nat.floor_le (by linarith))
    have hlC : Real.log x ≤ C :=
      (Real.log_le_log (by linarith) ((le_of_not_ge hxx).trans (le_max_right _ _))).trans
        (le_max_right _ _)
    apply (le_div_iff₀ hlog).mpr
    calc
      _ ≤ x * Real.log x := mul_le_mul_of_nonneg_right hp hlog.le
      _ ≤ x * C := mul_le_mul_of_nonneg_left hlC (by linarith)
      _ = _ := mul_comm _ _

end SlimDickman

end OAI
end

-- MarginalTupleDischarge
section
namespace OAI

namespace SlimDickman
open Finset Filter
open scoped Topology

theorem largePrimeTupleCount_tendsto_zero (h : ℕ) {c : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) :
    Tendsto (fun N : ℝ =>
      (primeTupleCount (largePrimeSet N (N^c)) (h+1) N : ℝ)/N)
      atTop (𝓝 0) :=
  largePrimeTupleCount_tendsto_of_published primeReciprocalMertensInput
    chebyshevPrimeCountingInput h hc hc1

theorem largePrimeTupleCount_scaled_tendsto_zero (h : ℕ) {A c : ℝ}
    (hA : 0 < A) (hc : 0 < c) (hc1 : c ≤ 1) :
    Tendsto (fun x : ℝ =>
      (primeTupleCount (largePrimeSet x (x^c)) (h+1) (A*x) : ℝ)/(A*x))
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hcount⟩ := chebyshevPrimeCountingInput
  have hrecip := largePrimeSet_reciprocal_tendsto primeReciprocalMertensInput hc hc1
  have hreciple := hrecip.eventually (eventually_lt_nhds (show -Real.log c < -Real.log c+1 by linarith))
  have hlog : Tendsto (fun x : ℝ => Real.log (x^c)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_rpow_atTop hc)
  have hlim : Tendsto (fun x : ℝ => C*(-Real.log c+1)^h/Real.log (x^c))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hA.le hx.le)
  · filter_upwards [hreciple,(tendsto_rpow_atTop hc).eventually (eventually_ge_atTop (2 : ℝ)),
      eventually_gt_atTop (0 : ℝ)] with x hrecipx hroot hx
    have hsum : 0 ≤ ∑ p ∈ largePrimeSet x (x^c), 1/(p : ℝ) :=
      sum_nonneg (fun _ _ => by positivity)
    have hb := primeTupleCount_bound (P := largePrimeSet x (x^c)) (y := x^c) (N := A*x) h
      (fun p hp => ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)
      hC (by linarith : 1 < x^c) (mul_nonneg hA.le hx.le)
      (fun t ht => hcount t (hroot.trans ht))
    have hpow := pow_le_pow_left₀ hsum hrecipx.le h
    have hlogpos : 0 < Real.log (x^c) := Real.log_pos (by linarith)
    have hprod := hb.trans (mul_le_mul_of_nonneg_left hpow
      (by positivity : 0 ≤ C*(A*x)/Real.log (x^c)))
    calc
      _ ≤ ((C*(A*x)/Real.log (x^c))*(-Real.log c+1)^h)/(A*x) :=
        div_le_div_of_nonneg_right hprod (mul_nonneg hA.le hx.le)
      _ = _ := by field_simp

end SlimDickman

end OAI
end

-- PublishedInputs
section
namespace OAI

namespace SlimDickman.PublishedInputs

open Filter MeasureTheory
open scoped Topology

noncomputable def realShortAverage (f : ArithmeticFunction ℝ) (H z : ℝ) : ℝ :=
  (∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊z + H⌋₊, f n) / H

noncomputable def complexShortAverage (f : ArithmeticFunction ℂ) (H z : ℝ) : ℂ :=
  (∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊z + H⌋₊, f n) / (H : ℂ)

noncomputable def realLongAverage (f : ArithmeticFunction ℝ) (X : ℝ) : ℝ :=
  realShortAverage f X X

def RealShortIntervalInput : Prop :=
  ∃ r : ℝ → ℝ,
    Tendsto r atTop (𝓝 0) ∧
    ∀ (f : ArithmeticFunction ℝ), f.IsMultiplicative →
      (∀ n : ℕ, |f n| ≤ 1) →
      ∀ H X : ℝ, 2 ≤ H → H ≤ X →
        (1 / X) * (∫ z in X..2 * X,
          |realShortAverage f H z - realLongAverage f X| ^ 2) ≤ r H

noncomputable def primeDistanceSquared (f : ArithmeticFunction ℂ) (X t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime,
    (1 - (f p * Complex.exp (-((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)).re) /
      (p : ℝ)

noncomputable def minimumDistance (f : ArithmeticFunction ℂ) (X : ℝ) : ℝ :=
  sInf ((fun t : ℝ => primeDistanceSquared f X t) '' Set.Icc (-X) X)

def ComplexShortIntervalInput : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (f : ArithmeticFunction ℂ), f.IsMultiplicative →
      (∀ n : ℕ, ‖f n‖ ≤ 1) →
      ∀ H X : ℝ, 10 ≤ H → H ≤ X →
        (1 / X) * (∫ z in X..2 * X, ‖complexShortAverage f H z‖ ^ 2) ≤
          C * ((1 + minimumDistance f X) * Real.exp (-minimumDistance f X) +
            (Real.log (Real.log H) / Real.log H) ^ 2 +
            (Real.log X) ^ (-(1 : ℝ) / 50))

end SlimDickman.PublishedInputs

end OAI
end

-- BinLabels
section
namespace OAI

namespace SlimDickman

open Finset

noncomputable def primeBin (x : ℝ) (J k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc ⌊x ^ ((k : ℝ) / J)⌋₊ ⌊x ^ (((k : ℝ) + 1) / J)⌋₊).filter Nat.Prime

def binCount (E : Finset ℕ) (n : ℕ) : ℕ := ∑ p ∈ E, n.factorization p

@[simp] theorem binCount_one (E : Finset ℕ) : binCount E 1 = 0 := by
  simp [binCount]

@[simp] theorem binCount_zero (E : Finset ℕ) : binCount E 0 = 0 := by
  simp [binCount]

theorem binCount_mul (E : Finset ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    binCount E (m * n) = binCount E m + binCount E n := by
  simp [binCount, Nat.factorization_mul hm hn, Finset.sum_add_distrib]

theorem binCount_eq_zero_of_no_factor (E : Finset ℕ) (n : ℕ)
    (h : ∀ p ∈ E, ¬p ∣ n) : binCount E n = 0 := by
  exact Finset.sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd (h p hp)

section Labels

variable {ι R : Type*} [Fintype ι] [CommMonoidWithZero R]

noncomputable def binLabel (E : ι → Finset ℕ) (z : ι → R) : ArithmeticFunction R :=
  ⟨fun n => if n = 0 then 0 else ∏ i, z i ^ binCount (E i) n, by simp⟩

@[simp] theorem binLabel_apply_zero (E : ι → Finset ℕ) (z : ι → R) :
    binLabel E z 0 = 0 := by simp [binLabel]

theorem binLabel_apply {n : ℕ} (hn : n ≠ 0) (E : ι → Finset ℕ) (z : ι → R) :
    binLabel E z n = ∏ i, z i ^ binCount (E i) n := by simp [binLabel, hn]

@[simp] theorem binLabel_apply_one (E : ι → Finset ℕ) (z : ι → R) :
    binLabel E z 1 = 1 := by simp [binLabel]

theorem binLabel_mul (E : ι → Finset ℕ) (z : ι → R) (m n : ℕ) :
    binLabel E z (m * n) = binLabel E z m * binLabel E z n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  simp only [binLabel_apply (mul_ne_zero hm hn), binLabel_apply hm,
    binLabel_apply hn, binCount_mul _ hm hn, pow_add, Finset.prod_mul_distrib]

theorem binLabel_isMultiplicative (E : ι → Finset ℕ) (z : ι → R) :
    (binLabel E z).IsMultiplicative :=
  ⟨binLabel_apply_one E z, fun {_ _} _ => binLabel_mul E z _ _⟩

theorem binLabel_eq_one_of_no_factor (E : ι → Finset ℕ) (z : ι → R)
    {u : ℕ} (hu : u ≠ 0) (h : ∀ i p, p ∈ E i → ¬p ∣ u) :
    binLabel E z u = 1 := by
  simp only [binLabel_apply hu]
  apply Finset.prod_eq_one
  intro i _
  rw [binCount_eq_zero_of_no_factor _ _ (h i), pow_zero]

theorem binLabel_mul_invariant (E : ι → Finset ℕ) (z : ι → R)
    {u : ℕ} (hu : u ≠ 0) (h : ∀ i p, p ∈ E i → ¬p ∣ u) (n : ℕ) :
    binLabel E z (u * n) = binLabel E z n := by
  rw [binLabel_mul, binLabel_eq_one_of_no_factor E z hu h, one_mul]

end Labels

section Bounds

variable {ι : Type*} [Fintype ι] (E : ι → Finset ℕ)

theorem binLabel_nonneg (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (n : ℕ) :
    0 ≤ binLabel E z n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [binLabel_apply hn]
  exact Finset.prod_nonneg fun i _ => pow_nonneg (hz i) _

theorem binLabel_le_one (z : ι → ℝ) (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    binLabel E z n ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  rw [binLabel_apply hn]
  exact Finset.prod_le_one₀ (fun i _ => pow_nonneg (hz i).1 _)
    (fun i _ => pow_le_one₀ (hz i).1 (hz i).2)

theorem abs_binLabel_le_one (z : ι → ℝ) (hz : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) : |binLabel E z n| ≤ 1 := by
  rw [abs_of_nonneg (binLabel_nonneg E z (fun i => (hz i).1) n)]
  exact binLabel_le_one E z hz n

theorem norm_binLabel_eq_one (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    {n : ℕ} (hn : n ≠ 0) : ‖binLabel E z n‖ = 1 := by
  simp [binLabel_apply hn, norm_prod, norm_pow, hz]

theorem norm_binLabel_le_one (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (n : ℕ) :
    ‖binLabel E z n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  exact (norm_binLabel_eq_one E z hz hn).le

theorem norm_centered_binLabel_le_two (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (n : ℕ) : ‖binLabel E z n - μ‖ ≤ 2 := by
  calc
    _ ≤ ‖binLabel E z n‖ + ‖μ‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add (norm_binLabel_le_one E z hz n) hμ
    _ = 2 := by norm_num

theorem centered_binLabel_mul_invariant (z : ι → ℂ) (μ : ℂ)
    {u : ℕ} (hu : u ≠ 0) (h : ∀ i p, p ∈ E i → ¬p ∣ u) (n : ℕ) :
    binLabel E z (u * n) - μ = binLabel E z n - μ := by
  rw [binLabel_mul_invariant E z hu h]

end Bounds

theorem primeBin_eventually_no_factor {ι : Type*} (J : ℕ) (hJ : 0 < J)
    (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i) {u : ℕ} (hu : u ≠ 0) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ i p, p ∈ primeBin x J (k i) → ¬p ∣ u := by
  have hJreal : (0 : ℝ) < J := by exact_mod_cast hJ
  have hlarge := (tendsto_rpow_atTop (div_pos zero_lt_one hJreal)).eventually
    (Filter.eventually_ge_atTop (u : ℝ))
  filter_upwards [hlarge, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hxone
  intro i p hp hpdiv
  have hplower : x ^ ((k i : ℝ) / J) < (p : ℝ) :=
    Nat.lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hexp : (1 : ℝ) / J ≤ (k i : ℝ) / J :=
    div_le_div_of_nonneg_right (by exact_mod_cast hk i) hJreal.le
  have hpower := Real.rpow_le_rpow_of_exponent_le hxone hexp
  have hpupper : (p : ℝ) ≤ u := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hu) hpdiv
  linarith

theorem binLabel_eventually_mul_invariant {ι R : Type*} [Fintype ι] [CommMonoidWithZero R]
    (J : ℕ) (hJ : 0 < J) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (z : ι → R) {u : ℕ} (hu : u ≠ 0) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ n : ℕ,
      binLabel (fun i => primeBin x J (k i)) z (u * n) =
        binLabel (fun i => primeBin x J (k i)) z n := by
  filter_upwards [primeBin_eventually_no_factor J hJ k hk hu] with x hx n
  exact binLabel_mul_invariant _ z hu hx n

section Interpolation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def interpolationNode {m : ℕ} (j : Fin m) : ℝ := ((j : ℝ) + 1) / ((m : ℝ) + 1)

theorem interpolationNode_pos {m : ℕ} (j : Fin m) : 0 < interpolationNode j := by
  unfold interpolationNode
  positivity

theorem interpolationNode_mem {m : ℕ} (j : Fin m) :
    interpolationNode j ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · unfold interpolationNode
    positivity
  · unfold interpolationNode
    apply (div_le_one (by positivity : 0 < (m : ℝ) + 1)).mpr
    exact_mod_cast Nat.succ_le_succ j.isLt.le

theorem interpolationNode_injective (m : ℕ) :
    Function.Injective (@interpolationNode m) := by
  intro a b h
  apply Fin.ext
  have hden : (m : ℝ) + 1 ≠ 0 := by positivity
  have heq : (a : ℝ) + 1 = (b : ℝ) + 1 := (div_left_inj₀ hden).mp h
  exact_mod_cast add_right_cancel heq

private theorem tensor_inverse_identity {m : ℕ} (v : Fin m → ℂ)
    (hv : Function.Injective v) (b t : ι → Fin m) :
    (∑ a : ι → Fin m,
      (∏ i, (Matrix.vandermonde v)⁻¹ (b i) (a i)) *
        ∏ i, v (a i) ^ ((t i : Fin m) : ℕ)) = if b = t then 1 else 0 := by
  classical
  have hinv := Matrix.nonsing_inv_mul (Matrix.vandermonde v)
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv))
  calc
    _ = ∑ a : ι → Fin m,
        ∏ i, (Matrix.vandermonde v)⁻¹ (b i) (a i) * v (a i) ^ ((t i : Fin m) : ℕ) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.prod_mul_distrib]
    _ = ∏ i, ∑ a : Fin m,
        (Matrix.vandermonde v)⁻¹ (b i) a * v a ^ ((t i : Fin m) : ℕ) :=
      (Fintype.prod_sum (fun (i : ι) (a : Fin m) =>
        (Matrix.vandermonde v)⁻¹ (b i) a * v a ^ ((t i : Fin m) : ℕ))).symm
    _ = ∏ i, if b i = t i then (1 : ℂ) else 0 := by
      apply Finset.prod_congr rfl
      intro i _
      simpa only [Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.one_apply] using
        congrArg (fun A : Matrix (Fin m) (Fin m) ℂ => A (b i) (t i)) hinv
    _ = _ := by
      by_cases h : b = t
      · simp [h]
      · rw [ite_eq_right h]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem exists_bounded_count_interpolation {m : ℕ} (v : Fin m → ℝ)
    (hv : Function.Injective v) (F : (ι → Fin m) → ℂ) :
    ∃ c : (ι → Fin m) → ℂ, ∀ t : ι → Fin m,
      F t = ∑ a : ι → Fin m, c a * ∏ i, (v (a i) : ℂ) ^ ((t i : Fin m) : ℕ) := by
  classical
  let V := Matrix.vandermonde (fun j => (v j : ℂ))
  let c : (ι → Fin m) → ℂ := fun a => ∑ b : ι → Fin m,
    F b * ∏ i, V⁻¹ (b i) (a i)
  refine ⟨c, fun t => ?_⟩
  symm
  calc
    _ = ∑ b : ι → Fin m, F b *
        ∑ a : ι → Fin m, (∏ i, V⁻¹ (b i) (a i)) *
          ∏ i, (v (a i) : ℂ) ^ ((t i : Fin m) : ℕ) := by
      simp only [c, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ∑ b : ι → Fin m, F b * (if b = t then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [show (∑ a : ι → Fin m, (∏ i, V⁻¹ (b i) (a i)) *
          ∏ i, (v (a i) : ℂ) ^ ((t i : Fin m) : ℕ)) = if b = t then 1 else 0 from
        tensor_inverse_identity (fun j => (v j : ℂ)) (Complex.ofReal_injective.comp hv) b t]
    _ = F t := by simp

theorem centered_binLabel_interpolation (ζ : ι → ℂ) (μ : ℂ) (J : ℕ) :
    ∃ c : (ι → Fin (J + 1)) → ℂ, ∀ E : ι → Finset ℕ, ∀ n : ℕ, n ≠ 0 →
      (∀ i, binCount (E i) n ≤ J) →
      binLabel E ζ n - μ = ∑ a : ι → Fin (J + 1),
        c a * (binLabel E (fun i => interpolationNode (a i)) n : ℂ) := by
  classical
  obtain ⟨c, hc⟩ := exists_bounded_count_interpolation (@interpolationNode (J + 1))
    (interpolationNode_injective _) (fun b : ι → Fin (J + 1) =>
      (∏ i, ζ i ^ ((b i : Fin (J + 1)) : ℕ)) - μ)
  refine ⟨c, fun E n hn hb => ?_⟩
  let t : ι → Fin (J + 1) := fun i => ⟨binCount (E i) n, Nat.lt_succ_of_le (hb i)⟩
  simpa only [t, binLabel_apply hn, Complex.ofReal_prod, Complex.ofReal_pow] using hc t

end Interpolation

end SlimDickman

end OAI
end

-- BinCounts
section
namespace OAI

namespace SlimDickman

open Filter Finset
open scoped Topology

theorem mem_primeBin_iff {x : ℝ} (hx : 0 ≤ x) (J k p : ℕ) :
    p ∈ primeBin x J k ↔ p.Prime ∧
      x ^ ((k : ℝ) / J) < (p : ℝ) ∧ (p : ℝ) ≤ x ^ (((k : ℝ) + 1) / J) := by
  classical
  simp only [primeBin, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hl, hu⟩, hp⟩
    exact ⟨hp, Nat.lt_of_floor_lt hl,
      (Nat.le_floor_iff (Real.rpow_nonneg hx _)).mp hu⟩
  · rintro ⟨hp, hl, hu⟩
    exact ⟨⟨(Nat.floor_lt (Real.rpow_nonneg hx _)).mpr hl,
      (Nat.le_floor_iff (Real.rpow_nonneg hx _)).mpr hu⟩, hp⟩

theorem bin_primePower_prod_dvd (E : Finset ℕ) (n : ℕ) :
    (∏ p ∈ E, p ^ n.factorization p) ∣ n := by
  classical
  let f : ℕ →₀ ℕ := n.factorization.filter (fun p => p ∈ E)
  have hf : f ≤ n.factorization := by
    intro p
    simp only [f, Finsupp.filter_apply]
    split_ifs <;> simp
  have hsupp : f.support ⊆ E := by
    intro p hp
    exact (Finset.mem_filter.mp (show p ∈ n.factorization.support.filter (fun p => p ∈ E) from hp)).2
  have heq : f.prod (fun p a => p ^ a) = ∏ p ∈ E, p ^ n.factorization p := by
    rw [Finsupp.prod_of_support_subset f hsupp _ (by simp)]
    apply Finset.prod_congr rfl
    intro p hp
    simp only [f, Finsupp.filter_apply, ite_eq_left hp]
  rw [← heq]
  exact Nat.prod_pow_dvd_of_le_factorization hf

theorem binCount_pow_le (E : Finset ℕ) {n : ℕ} (hn : n ≠ 0)
    {q : ℝ} (hq : 0 ≤ q) (hE : ∀ p ∈ E, q ≤ (p : ℝ)) :
    q ^ binCount E n ≤ (n : ℝ) := by
  calc
    q ^ binCount E n = ∏ p ∈ E, q ^ n.factorization p :=
      (Finset.prod_pow_eq_pow_sum E n.factorization q).symm
    _ ≤ ∏ p ∈ E, (p : ℝ) ^ n.factorization p :=
      Finset.prod_le_prod₀ (fun p _ => pow_nonneg hq _)
        (fun p hp => pow_le_pow_left₀ hq (hE p hp) _)
    _ = ((∏ p ∈ E, p ^ n.factorization p : ℕ) : ℝ) := by norm_cast
    _ ≤ n := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (bin_primePower_prod_dvd E n)

theorem primeBin_count_eventually_le (J : ℕ) (hJ : 0 < J) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ≤ C * x → binCount (primeBin x J k) n ≤ J := by
  have hJreal : (0 : ℝ) < J := by exact_mod_cast hJ
  have hroot := (tendsto_rpow_atTop (div_pos zero_lt_one hJreal)).eventually
    (eventually_gt_atTop C)
  filter_upwards [hroot, eventually_ge_atTop (1 : ℝ)] with x hxC hxone
  intro k hk n hn hnupper
  let q : ℝ := x ^ ((1 : ℝ) / J)
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hxone
  have hq : 1 ≤ q := Real.one_le_rpow hxone (div_nonneg zero_le_one hJreal.le)
  have hprimes : ∀ p ∈ primeBin x J k, q ≤ (p : ℝ) := by
    intro p hp
    have hl := ((mem_primeBin_iff hxpos.le J k p).mp hp).2.1
    have hexp : (1 : ℝ) / J ≤ (k : ℝ) / J :=
      div_le_div_of_nonneg_right (by exact_mod_cast hk) hJreal.le
    exact (Real.rpow_le_rpow_of_exponent_le hxone hexp).trans hl.le
  have hpow := binCount_pow_le (primeBin x J k) (by omega : n ≠ 0) (le_trans zero_le_one hq) hprimes
  have hrootpow : q ^ J = x := by
    simpa only [q, one_div] using Real.rpow_inv_natCast_pow hxpos.le (by omega : J ≠ 0)
  by_contra hcount
  have hjcount : J + 1 ≤ binCount (primeBin x J k) n := by omega
  have hmon := pow_le_pow_right₀ hq hjcount
  have hbig : C * x < q ^ (J + 1) := by
    rw [pow_succ, hrootpow]
    dsimp [q] at hxC ⊢
    nlinarith
  linarith

private theorem exists_adjacent_crossing (y : ℕ → ℝ) (a : ℝ) {d : ℕ}
    (hzero : y 0 < a) (hend : a ≤ y d) :
    ∃ k : ℕ, k < d ∧ y k < a ∧ a ≤ y (k + 1) := by
  induction d with
  | zero => exact False.elim (not_lt_of_ge hend hzero)
  | succ d ih =>
    by_cases hd : a ≤ y d
    · obtain ⟨k, hk, hl, hu⟩ := ih hd
      exact ⟨k, Nat.lt_trans hk (Nat.lt_succ_self d), hl, hu⟩
    · exact ⟨d, Nat.lt_succ_self d, lt_of_not_ge hd, hend⟩

theorem exists_higher_primeBin {x : ℝ} (hx : 0 ≤ x) {J r p : ℕ}
    (hJ : 0 < J) (hr : r ≤ J) (hp : p.Prime)
    (hlow : x ^ ((r : ℝ) / J) < (p : ℝ)) (hhigh : (p : ℝ) ≤ x) :
    ∃ k ∈ Finset.Ico r J, p ∈ primeBin x J k := by
  let y : ℕ → ℝ := fun i => x ^ (((r + i : ℕ) : ℝ) / J)
  have hzero : y 0 < (p : ℝ) := by simpa only [y, Nat.add_zero] using hlow
  have hend : (p : ℝ) ≤ y (J - r) := by
    have hindices : r + (J - r) = J := by omega
    change (p : ℝ) ≤ x ^ (((r + (J - r) : ℕ) : ℝ) / J)
    rw [hindices, div_self (by exact_mod_cast (Nat.ne_of_gt hJ) : (J : ℝ) ≠ 0),
      Real.rpow_one]
    exact hhigh
  obtain ⟨i, hi, hlo, hhi⟩ := exists_adjacent_crossing y (p : ℝ) hzero hend
  refine ⟨r + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  apply (mem_primeBin_iff hx J (r + i) p).mpr
  refine ⟨hp, hlo, ?_⟩
  simpa only [y, Nat.cast_add, Nat.cast_one, add_assoc] using hhi

theorem maxPrimeFac_le_iff_higher_counts_zero {x : ℝ} (hx : 1 ≤ x)
    {J r n : ℕ} (hJ : 0 < J) (hr : r ≤ J) (hn : 1 ≤ n) (hnx : (n : ℝ) ≤ x) :
    (n.maxPrimeFac : ℝ) ≤ x ^ ((r : ℝ) / J) ↔
      ∀ k ∈ Finset.Ico r J, binCount (primeBin x J k) n = 0 := by
  have hnzero : n ≠ 0 := by omega
  have hxzero : 0 ≤ x := le_trans zero_le_one hx
  constructor
  · intro hsmooth k hk
    apply binCount_eq_zero_of_no_factor
    intro p hp hpdiv
    obtain ⟨hpprime, hplower, _⟩ := (mem_primeBin_iff hxzero J k p).mp hp
    have hpmax : (p : ℝ) ≤ n.maxPrimeFac := by
      exact_mod_cast Nat.le_maxPrimeFac hnzero hpprime hpdiv
    have hexp : (r : ℝ) / J ≤ (k : ℝ) / J :=
      div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_Ico.mp hk).1) (Nat.cast_nonneg _)
    have hpower := Real.rpow_le_rpow_of_exponent_le hx hexp
    linarith
  · intro hcounts
    by_cases hone : n = 1
    · subst n
      simpa using Real.one_le_rpow hx (div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg J))
    by_contra hsmooth
    have hpprime := Nat.prime_maxPrimeFac_of_one_lt (show 1 < n by omega)
    have hpupper : (n.maxPrimeFac : ℝ) ≤ x := by
      have hpn : (n.maxPrimeFac : ℝ) ≤ n := by exact_mod_cast Nat.maxPrimeFac_le (n := n)
      exact hpn.trans hnx
    obtain ⟨k, hk, hpmem⟩ := exists_higher_primeBin hxzero hJ hr hpprime
      (lt_of_not_ge hsmooth) hpupper
    have hpcount : 0 < n.factorization n.maxPrimeFac :=
      hpprime.factorization_pos_of_dvd hnzero Nat.maxPrimeFac_dvd
    have hle : n.factorization n.maxPrimeFac ≤ binCount (primeBin x J k) n :=
      Finset.single_le_sum (fun p _ => Nat.zero_le (n.factorization p)) hpmem
    rw [hcounts k hk] at hle
    omega

theorem centered_binLabel_interpolation_on_window {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : ℕ) (hJ : 0 < J) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i)
    (ζ : ι → ℂ) (μ : ℂ) (C : ℝ) :
    ∃ c : (ι → Fin (J + 1)) → ℂ, ∀ᶠ x : ℝ in atTop,
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ C * x →
        binLabel (fun i => primeBin x J (k i)) ζ n - μ =
          ∑ a : ι → Fin (J + 1), c a *
            (binLabel (fun i => primeBin x J (k i))
              (fun i => interpolationNode (a i)) n : ℂ) := by
  obtain ⟨c, hc⟩ := centered_binLabel_interpolation ζ μ J
  refine ⟨c, ?_⟩
  filter_upwards [primeBin_count_eventually_le J hJ C] with x hx n hn hnupper
  exact hc _ n (by omega) (fun i => hx (k i) (hk i) n hn hnupper)

end SlimDickman

end OAI
end

-- BernoulliComparison
section
namespace OAI

namespace SlimDickman

open scoped BigOperators

noncomputable def categoricalSubsetMass {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (S : Finset α) : ℝ :=
  (if S = ∅ then 1 - ∑ i ∈ P, q i else 0) +
    ∑ i ∈ P, if S = {i} then q i else 0

private theorem sum_singleton_kernel {α : Type*} [DecidableEq α]
    (P : Finset α) (w : α → ℝ) :
    (∑ S ∈ P.powerset, ∑ i ∈ P, if S = {i} then w i else 0) = ∑ i ∈ P, w i := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_powerset, Finset.singleton_subset_iff, hi]

@[simp] theorem categoricalSubsetMass_empty {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) :
    categoricalSubsetMass P q ∅ = 1 - ∑ i ∈ P, q i := by
  simp [categoricalSubsetMass]

theorem categoricalSubsetMass_singleton {α : Type*} [DecidableEq α]
    {P : Finset α} (q : α → ℝ) {i : α} (hi : i ∈ P) :
    categoricalSubsetMass P q {i} = q i := by
  classical
  simp [categoricalSubsetMass, Finset.singleton_inj, hi]

theorem categoricalSubsetMass_sum {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) :
    ∑ S ∈ P.powerset, categoricalSubsetMass P q S = 1 := by
  classical
  unfold categoricalSubsetMass
  rw [Finset.sum_add_distrib, sum_singleton_kernel]
  simp

theorem categoricalSubsetMass_nonneg {α : Type*} [DecidableEq α]
    {P S : Finset α} {q : α → ℝ} (hq : ∀ i ∈ P, 0 ≤ q i)
    (hsum : ∑ i ∈ P, q i ≤ 1) : 0 ≤ categoricalSubsetMass P q S := by
  unfold categoricalSubsetMass
  apply add_nonneg
  · split_ifs <;> linarith
  · exact Finset.sum_nonneg (fun i hi => by split_ifs <;> simp_all)

private theorem complement_product_lower {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1) :
    1 - ∑ i ∈ P, q i ≤ ∏ i ∈ P, (1 - q i) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hqi := hq i (Finset.mem_insert_self _ _)
    have hqP : ∀ j ∈ P, 0 ≤ q j ∧ q j ≤ 1 := fun j hj => hq j (Finset.mem_insert_of_mem hj)
    have hmul := mul_le_mul_of_nonneg_left (ih hqP) (sub_nonneg.mpr hqi.2)
    have hsum0 : 0 ≤ ∑ j ∈ P, q j := Finset.sum_nonneg (fun j hj => (hqP j hj).1)
    nlinarith

private theorem bernoulli_singleton_le {α : Type*} [DecidableEq α]
    {P : Finset α} {q : α → ℝ} (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1)
    {i : α} (hi : i ∈ P) : bernoulliSubsetMass P q {i} ≤ q i := by
  have hp : (∏ j ∈ P \ {i}, (1 - q j)) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro j hj
      exact sub_nonneg.mpr (hq j (Finset.mem_sdiff.mp hj).1).2
    · intro j hj
      linarith [(hq j (Finset.mem_sdiff.mp hj).1).1]
  simpa [bernoulliSubsetMass] using mul_le_mul_of_nonneg_left hp (hq i hi).1

private theorem singleton_deficit_le {α : Type*} [DecidableEq α]
    {P : Finset α} {q : α → ℝ} (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1)
    {i : α} (hi : i ∈ P) :
    q i - bernoulliSubsetMass P q {i} ≤ q i * (∑ j ∈ P, q j) := by
  have hqsub : ∀ j ∈ P \ {i}, 0 ≤ q j ∧ q j ≤ 1 :=
    fun j hj => hq j (Finset.mem_sdiff.mp hj).1
  have hprod := complement_product_lower (P \ {i}) q hqsub
  have hsum : (∑ j ∈ P \ {i}, q j) ≤ ∑ j ∈ P, q j :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun j hj _ => (hq j hj).1)
  have hmul := mul_le_mul_of_nonneg_left hprod (hq i hi).1
  have hmul' := mul_le_mul_of_nonneg_left hsum (hq i hi).1
  simp only [bernoulliSubsetMass, Finset.prod_singleton] at *
  nlinarith

theorem categorical_bernoulli_l1_eq {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1) :
    (∑ S ∈ P.powerset, |categoricalSubsetMass P q S - bernoulliSubsetMass P q S|) =
      2 * ∑ i ∈ P, (q i - bernoulliSubsetMass P q {i}) := by
  classical
  have hpoint (S : Finset α) (hS : S ∈ P.powerset) :
      |categoricalSubsetMass P q S - bernoulliSubsetMass P q S| =
      2 * (∑ i ∈ P, if S = {i} then q i - bernoulliSubsetMass P q {i} else 0) -
        (categoricalSubsetMass P q S - bernoulliSubsetMass P q S) := by
    by_cases hS0 : S = ∅
    · subst S
      have he := complement_product_lower P q hq
      simp only [categoricalSubsetMass_empty, bernoulliSubsetMass, Finset.prod_empty,
        Finset.sdiff_empty, one_mul] at *
      rw [abs_of_nonpos (by linarith)]
      simp
    · by_cases hs : ∃ i ∈ P, S = {i}
      · obtain ⟨i, hi, rfl⟩ := hs
        rw [categoricalSubsetMass_singleton q hi,
          abs_of_nonneg (sub_nonneg.mpr (bernoulli_singleton_le hq hi))]
        simp only [Finset.singleton_inj]
        simp [hi]
        ring
      · have hne (i : α) (hi : i ∈ P) : S ≠ {i} := fun heq => hs ⟨i, hi, heq⟩
        have hcat : categoricalSubsetMass P q S = 0 := by
          simp only [categoricalSubsetMass, ite_eq_right hS0, zero_add]
          exact Finset.sum_eq_zero (fun i hi => by simp [hne i hi])
        have hd : (∑ i ∈ P, if S = {i} then q i - bernoulliSubsetMass P q {i} else 0) = 0 :=
          Finset.sum_eq_zero (fun i hi => by simp [hne i hi])
        rw [hcat, hd, zero_sub, abs_neg,
          abs_of_nonneg (bernoulliSubsetMass_nonneg (Finset.mem_powerset.mp hS) hq)]
        ring
  calc
    _ = ∑ S ∈ P.powerset,
        (2 * (∑ i ∈ P, if S = {i} then q i - bernoulliSubsetMass P q {i} else 0) -
          (categoricalSubsetMass P q S - bernoulliSubsetMass P q S)) :=
      Finset.sum_congr rfl hpoint
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_singleton_kernel]
      simp only [Finset.sum_sub_distrib, categoricalSubsetMass_sum, bernoulliSubsetMass_sum]
      ring

theorem categorical_bernoulli_l1_le {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1) :
    (∑ S ∈ P.powerset, |categoricalSubsetMass P q S - bernoulliSubsetMass P q S|) ≤
      2 * (∑ i ∈ P, q i) ^ 2 := by
  rw [categorical_bernoulli_l1_eq P q hq]
  have h := Finset.sum_le_sum (s := P) (fun i hi => singleton_deficit_le hq hi)
  rw [← Finset.sum_mul] at h
  nlinarith

theorem categorical_bernoulli_test_bound {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1)
    (F : Finset α → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hF : ∀ S ∈ P.powerset, ‖F S‖ ≤ L) :
    ‖(∑ S ∈ P.powerset, (categoricalSubsetMass P q S : ℂ) * F S) -
      (∑ S ∈ P.powerset, (bernoulliSubsetMass P q S : ℂ) * F S)‖ ≤
      2 * L * (∑ i ∈ P, q i) ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  have hnorm := norm_sum_le P.powerset
    (fun S => (categoricalSubsetMass P q S : ℂ) * F S -
      (bernoulliSubsetMass P q S : ℂ) * F S)
  refine hnorm.trans ?_
  calc
    _ ≤ ∑ S ∈ P.powerset,
        |categoricalSubsetMass P q S - bernoulliSubsetMass P q S| * L := by
      apply Finset.sum_le_sum
      intro S hS
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hF S hS) (abs_nonneg _)
    _ = (∑ S ∈ P.powerset,
        |categoricalSubsetMass P q S - bernoulliSubsetMass P q S|) * L := by
      rw [Finset.sum_mul]
    _ ≤ (2 * (∑ i ∈ P, q i) ^ 2) * L :=
      mul_le_mul_of_nonneg_right (categorical_bernoulli_l1_le P q hq) hL
    _ = _ := by ring

theorem categorical_bernoulli_uniform_l1_le {α : Type*} [DecidableEq α]
    (P : Finset α) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (∑ S ∈ P.powerset,
      |categoricalSubsetMass P (fun _ => u) S - bernoulliSubsetMass P (fun _ => u) S|) ≤
      2 * (P.card : ℝ) ^ 2 * u ^ 2 := by
  have h := categorical_bernoulli_l1_le P (fun _ => u) (fun _ _ => ⟨hu0, hu1⟩)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_pow, mul_assoc] using h

theorem categorical_bernoulli_prime_l1_le {α : Type*} [DecidableEq α]
    (P : Finset α) {p : ℕ} (hp : p.Prime) :
    (∑ S ∈ P.powerset,
      |categoricalSubsetMass P (fun _ => 1 / (p : ℝ)) S -
        bernoulliSubsetMass P (fun _ => 1 / (p : ℝ)) S|) ≤
      2 * (P.card : ℝ) ^ 2 / (p : ℝ) ^ 2 := by
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have h := categorical_bernoulli_uniform_l1_le P
    (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
    ((div_le_one (by positivity : (0 : ℝ) < p)).mpr hpR)
  simpa only [div_pow, one_pow, mul_one_div] using h

theorem categorical_prime_mass_nonneg {α : Type*} [DecidableEq α]
    (P S : Finset α) {p : ℕ} (hp : p.Prime) (hcard : P.card ≤ p) :
    0 ≤ categoricalSubsetMass P (fun _ => 1 / (p : ℝ)) S := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  apply categoricalSubsetMass_nonneg
  · intro i hi
    positivity
  · simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact (div_le_one hpR).mpr (by exact_mod_cast hcard)

end SlimDickman

end OAI
end

-- ProductComparison
section
namespace OAI

namespace SlimDickman

open scoped BigOperators

noncomputable def finiteProductMass {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    (a : ∀ i, Ω i → ℝ) (x : ∀ i, Ω i) : ℝ := ∏ i, a i (x i)

theorem finiteProductMass_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    (a : ∀ i, Ω i → ℝ) (ha : ∀ i x, 0 ≤ a i x) (x : ∀ i, Ω i) :
    0 ≤ finiteProductMass a x :=
  Finset.prod_nonneg (fun i _ => ha i (x i))

theorem finiteProductMass_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (a : ∀ i, Ω i → ℝ)
    (ha : ∀ i, ∑ x, a i x = 1) : ∑ x, finiteProductMass a x = 1 := by
  classical
  unfold finiteProductMass
  rw [← Fintype.prod_sum]
  simp only [ha, Finset.prod_const_one]

private theorem finiteProductMass_coordinate_l1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (a b : ∀ i, Ω i → ℝ) (i : ι)
    (ha : ∀ j x, 0 ≤ a j x) (ha1 : ∀ j, ∑ x, a j x = 1)
    (hab : ∀ j, j ≠ i → ∀ x, a j x = b j x) :
    (∑ x, |finiteProductMass a x - finiteProductMass b x|) =
      ∑ y, |a i y - b i y| := by
  classical
  let c : ∀ j, Ω j → ℝ := fun j y => if j = i then |a j y - b j y| else a j y
  have hp (x : ∀ j, Ω j) :
      |finiteProductMass a x - finiteProductMass b x| = finiteProductMass c x := by
    have hr : (∏ j ∈ Finset.univ.erase i, a j (x j)) =
        ∏ j ∈ Finset.univ.erase i, b j (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      exact hab j (Finset.ne_of_mem_erase hj) (x j)
    have hcr : (∏ j ∈ Finset.univ.erase i, c j (x j)) =
        ∏ j ∈ Finset.univ.erase i, a j (x j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [c, Finset.ne_of_mem_erase hj]
    unfold finiteProductMass
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => b j (x j)) (Finset.mem_univ i), ← hr,
      ← sub_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg (fun j _ => ha j (x j))),
      ← Finset.mul_prod_erase _ (fun j => c j (x j)) (Finset.mem_univ i), hcr]
    simp [c]
  simp_rw [hp]
  unfold finiteProductMass
  rw [← Fintype.prod_sum]
  have hc (j : ι) : (∑ y, c j y) = if j = i then (∑ y, |a j y - b j y|) else 1 := by
    by_cases hj : j = i
    · simp [c, hj]
    · simp [c, hj, ha1]
  simp_rw [hc]
  exact Fintype.prod_ite_eq' i (fun j => ∑ y, |a j y - b j y|)

theorem finiteProductMass_l1_le {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (a b : ∀ i, Ω i → ℝ)
    (ha : ∀ i x, 0 ≤ a i x) (hb : ∀ i x, 0 ≤ b i x)
    (ha1 : ∀ i, ∑ x, a i x = 1) (hb1 : ∀ i, ∑ x, b i x = 1) :
    (∑ x, |finiteProductMass a x - finiteProductMass b x|) ≤
      ∑ i, ∑ y, |a i y - b i y| := by
  classical
  let mix (s : Finset ι) : ∀ i, Ω i → ℝ := fun i y => if i ∈ s then a i y else b i y
  have hm (s : Finset ι) (i : ι) (y : Ω i) : 0 ≤ mix s i y := by
    dsimp [mix]
    split_ifs <;> [exact ha i y; exact hb i y]
  have hm1 (s : Finset ι) (i : ι) : ∑ y, mix s i y = 1 := by
    by_cases hi : i ∈ s <;> simp [mix, hi, ha1, hb1]
  have h (s : Finset ι) :
      (∑ x, |finiteProductMass (mix s) x - finiteProductMass b x|) ≤
        ∑ i ∈ s, ∑ y, |a i y - b i y| := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert i s hi ih =>
      have heq := finiteProductMass_coordinate_l1 (mix (insert i s)) (mix s) i
        (hm _) (hm1 _) (by
          intro j hji y
          simp [mix, hji])
      have ht : (∑ x, |finiteProductMass (mix (insert i s)) x - finiteProductMass b x|) ≤
          (∑ x, |finiteProductMass (mix (insert i s)) x - finiteProductMass (mix s) x|) +
            ∑ x, |finiteProductMass (mix s) x - finiteProductMass b x| := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro x _
        exact abs_sub_le _ _ _
      rw [heq] at ht
      simp only [mix, Finset.mem_insert_self, ↓reduceIte, hi] at ht
      rw [Finset.sum_insert hi]
      linarith
  simpa [mix] using h Finset.univ

theorem finiteProductMass_test_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (a b : ∀ i, Ω i → ℝ)
    (ha : ∀ i x, 0 ≤ a i x) (hb : ∀ i x, 0 ≤ b i x)
    (ha1 : ∀ i, ∑ x, a i x = 1) (hb1 : ∀ i, ∑ x, b i x = 1)
    (F : (∀ i, Ω i) → ℂ) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ x, ‖F x‖ ≤ L) :
    ‖(∑ x, (finiteProductMass a x : ℂ) * F x) -
      (∑ x, (finiteProductMass b x : ℂ) * F x)‖ ≤
      L * ∑ i, ∑ y, |a i y - b i y| := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, ‖(finiteProductMass a x : ℂ) * F x -
        (finiteProductMass b x : ℂ) * F x‖ := norm_sum_le _ _
    _ ≤ ∑ x, |finiteProductMass a x - finiteProductMass b x| * L := by
      apply Finset.sum_le_sum
      intro x _
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hF x) (abs_nonneg _)
    _ = L * ∑ x, |finiteProductMass a x - finiteProductMass b x| := by
      rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (finiteProductMass_l1_le a b ha hb ha1 hb1) hL

noncomputable def categoricalProductMass {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P : Finset α) (q : ι → α → ℝ) (x : ι → P.powerset) : ℝ :=
  finiteProductMass (fun i S => categoricalSubsetMass P (q i) S.val) x

noncomputable def bernoulliProductMass {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P : Finset α) (q : ι → α → ℝ) (x : ι → P.powerset) : ℝ :=
  finiteProductMass (fun i S => bernoulliSubsetMass P (q i) S.val) x

theorem categoricalProduct_l1_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P : Finset α) (q : ι → α → ℝ)
    (hq : ∀ i j, j ∈ P → 0 ≤ q i j ∧ q i j ≤ 1)
    (hsum : ∀ i, ∑ j ∈ P, q i j ≤ 1) :
    (∑ x, |categoricalProductMass P q x - bernoulliProductMass P q x|) ≤
      2 * ∑ i, (∑ j ∈ P, q i j) ^ 2 := by
  classical
  have h := finiteProductMass_l1_le
    (fun i (S : P.powerset) => categoricalSubsetMass P (q i) S.val)
    (fun i (S : P.powerset) => bernoulliSubsetMass P (q i) S.val)
    (fun i _ => categoricalSubsetMass_nonneg (fun j hj => (hq i j hj).1) (hsum i))
    (fun i S => bernoulliSubsetMass_nonneg (Finset.mem_powerset.mp S.property) (hq i))
    (fun i => by simpa only [Finset.sum_coe_sort] using categoricalSubsetMass_sum P (q i))
    (fun i => by simpa only [Finset.sum_coe_sort] using bernoulliSubsetMass_sum P (q i))
  refine h.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = ∑ S ∈ P.powerset, |categoricalSubsetMass P (q i) S -
        bernoulliSubsetMass P (q i) S| := Finset.sum_coe_sort _ _
    _ ≤ _ := categorical_bernoulli_l1_le P (q i) (hq i)

theorem categoricalProduct_test_bound {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (P : Finset α) (q : ι → α → ℝ)
    (hq : ∀ i j, j ∈ P → 0 ≤ q i j ∧ q i j ≤ 1)
    (hsum : ∀ i, ∑ j ∈ P, q i j ≤ 1)
    (F : (ι → P.powerset) → ℂ) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ x, ‖F x‖ ≤ L) :
    ‖(∑ x, (categoricalProductMass P q x : ℂ) * F x) -
      (∑ x, (bernoulliProductMass P q x : ℂ) * F x)‖ ≤
      2 * L * ∑ i, (∑ j ∈ P, q i j) ^ 2 := by
  classical
  have h := finiteProductMass_test_bound
    (fun i (S : P.powerset) => categoricalSubsetMass P (q i) S.val)
    (fun i (S : P.powerset) => bernoulliSubsetMass P (q i) S.val)
    (fun i _ => categoricalSubsetMass_nonneg (fun j hj => (hq i j hj).1) (hsum i))
    (fun i S => bernoulliSubsetMass_nonneg (Finset.mem_powerset.mp S.property) (hq i))
    (fun i => by simpa only [Finset.sum_coe_sort] using categoricalSubsetMass_sum P (q i))
    (fun i => by simpa only [Finset.sum_coe_sort] using bernoulliSubsetMass_sum P (q i))
    F hL hF
  refine h.trans ?_
  calc
    _ ≤ L * ∑ i, 2 * (∑ j ∈ P, q i j) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hL
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = ∑ S ∈ P.powerset, |categoricalSubsetMass P (q i) S -
            bernoulliSubsetMass P (q i) S| := Finset.sum_coe_sort _ _
        _ ≤ _ := categorical_bernoulli_l1_le P (q i) (hq i)
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem prime_site_probability_square_sum {α : Type*}
    (P : Finset α) (Q : Finset ℕ) :
    (∑ p : Q, (∑ _j ∈ P, 1 / (p.val : ℝ)) ^ 2) =
      (P.card : ℝ) ^ 2 * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
  classical
  rw [show (∑ p : Q, (∑ _j ∈ P, 1 / (p.val : ℝ)) ^ 2) =
    ∑ p ∈ Q, (∑ _j ∈ P, 1 / (p : ℝ)) ^ 2 from
      Finset.sum_coe_sort Q (fun p => (∑ _j ∈ P, 1 / (p : ℝ)) ^ 2), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_pow]

theorem categoricalPrimeProduct_l1_le {α : Type*} [DecidableEq α]
    (P : Finset α) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (hcard : ∀ p ∈ Q, P.card ≤ p) :
    (∑ x, |categoricalProductMass P (fun (p : Q) _ => 1 / (p.val : ℝ)) x -
      bernoulliProductMass P (fun (p : Q) _ => 1 / (p.val : ℝ)) x|) ≤
      2 * (P.card : ℝ) ^ 2 * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
  classical
  have hq (p : Q) (j : α) (_hj : j ∈ P) :
      0 ≤ 1 / (p.val : ℝ) ∧ 1 / (p.val : ℝ) ≤ 1 := by
    have hp := hQ p.val p.property
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast hp.pos
    have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast hp.one_le
    exact ⟨by positivity, (div_le_one hp0).mpr hp1⟩
  have hs (p : Q) : (∑ _j ∈ P, 1 / (p.val : ℝ)) ≤ 1 := by
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast (hQ p.val p.property).pos
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact (div_le_one hp0).mpr (by exact_mod_cast hcard p.val p.property)
  have h := categoricalProduct_l1_le P (fun (p : Q) _ => 1 / (p.val : ℝ)) hq hs
  rw [prime_site_probability_square_sum] at h
  simpa only [mul_assoc] using h

theorem categoricalPrimeProduct_test_bound {α : Type*} [DecidableEq α]
    (P : Finset α) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (hcard : ∀ p ∈ Q, P.card ≤ p)
    (F : (Q → P.powerset) → ℂ) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ x, ‖F x‖ ≤ L) :
    ‖(∑ x, (categoricalProductMass P (fun (p : Q) _ => 1 / (p.val : ℝ)) x : ℂ) * F x) -
      (∑ x, (bernoulliProductMass P (fun (p : Q) _ => 1 / (p.val : ℝ)) x : ℂ) * F x)‖ ≤
      2 * L * (P.card : ℝ) ^ 2 * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
  classical
  have hq (p : Q) (j : α) (_hj : j ∈ P) :
      0 ≤ 1 / (p.val : ℝ) ∧ 1 / (p.val : ℝ) ≤ 1 := by
    have hp := hQ p.val p.property
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast hp.pos
    have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast hp.one_le
    exact ⟨by positivity, (div_le_one hp0).mpr hp1⟩
  have hs (p : Q) : (∑ _j ∈ P, 1 / (p.val : ℝ)) ≤ 1 := by
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast (hQ p.val p.property).pos
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact (div_le_one hp0).mpr (by exact_mod_cast hcard p.val p.property)
  have h := categoricalProduct_test_bound P (fun (p : Q) _ => 1 / (p.val : ℝ)) hq hs F hL hF
  rw [prime_site_probability_square_sum] at h
  simpa only [mul_assoc] using h

noncomputable def bernoulliBitMass (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q

theorem bernoulliBitMass_sum (q : ℝ) : ∑ b, bernoulliBitMass q b = 1 := by
  simp [bernoulliBitMass]

theorem bernoulliBitMass_nonneg {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (b : Bool) :
    0 ≤ bernoulliBitMass q b := by
  cases b <;> simp only [bernoulliBitMass, Bool.false_eq_true, ↓reduceIte]
  · exact sub_nonneg.mpr hq.2
  · exact hq.1

theorem bernoulliBitMass_l1 (q r : ℝ) :
    (∑ b, |bernoulliBitMass q b - bernoulliBitMass r b|) = 2 * |q - r| := by
  simp only [Fintype.sum_bool, bernoulliBitMass, Bool.false_eq_true, ↓reduceIte]
  rw [show 1 - q - (1 - r) = -(q - r) by ring, abs_neg]
  ring

noncomputable def subsetHitEquiv {α : Type*} [DecidableEq α] (P : Finset α) :
    P.powerset ≃ (P → Bool) where
  toFun S i := decide (i.val ∈ S.val)
  invFun f := ⟨P.filter (fun i => ∃ hi : i ∈ P, f ⟨i, hi⟩ = true),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  left_inv S := by
    apply Subtype.ext
    ext i
    simp only [Finset.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, _, hi⟩
      exact hi
    · intro hi
      have hiP := Finset.mem_powerset.mp S.property hi
      exact ⟨hiP, hiP, hi⟩
  right_inv f := by
    funext i
    change decide (i.val ∈ P.filter (fun j => ∃ hj : j ∈ P, f ⟨j, hj⟩ = true)) = f i
    cases hf : f i <;> simp [Finset.mem_filter, i.property, hf]

theorem bernoulliSubsetMass_eq_product {α : Type*} [DecidableEq α]
    (P : Finset α) (q : α → ℝ) (S : P.powerset) :
    finiteProductMass (fun (i : P) => bernoulliBitMass (q i.val)) (subsetHitEquiv P S) =
      bernoulliSubsetMass P q S.val := by
  classical
  have hp : finiteProductMass (fun (i : P) => bernoulliBitMass (q i.val))
      (subsetHitEquiv P S) = ∏ i : P, if i.val ∈ S.val then q i.val else 1 - q i.val := by
    unfold finiteProductMass
    apply Finset.prod_congr rfl
    intro i _
    simp [bernoulliBitMass, subsetHitEquiv]
  rw [hp, show (∏ i : P, if i.val ∈ S.val then q i.val else 1 - q i.val) =
    ∏ i ∈ P, if i ∈ S.val then q i else 1 - q i from
      Finset.prod_coe_sort P (fun i => if i ∈ S.val then q i else 1 - q i), Finset.prod_ite]
  have hs : P.filter (fun i => i ∈ S.val) = S.val := by
    ext i
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hi => Finset.mem_powerset.mp S.property hi)
  have hc : P.filter (fun i => i ∉ S.val) = P \ S.val := by
    ext i
    simp
  rw [hs, hc]
  rfl

theorem bernoulliSubsetMass_l1_perturb {α : Type*} [DecidableEq α]
    (P : Finset α) (q r : α → ℝ)
    (hq : ∀ i ∈ P, 0 ≤ q i ∧ q i ≤ 1) (hr : ∀ i ∈ P, 0 ≤ r i ∧ r i ≤ 1) :
    (∑ S ∈ P.powerset, |bernoulliSubsetMass P q S - bernoulliSubsetMass P r S|) ≤
      2 * ∑ i ∈ P, |q i - r i| := by
  classical
  have h := finiteProductMass_l1_le
    (fun (i : P) => bernoulliBitMass (q i.val))
    (fun (i : P) => bernoulliBitMass (r i.val))
    (fun i b => bernoulliBitMass_nonneg (hq i.val i.property) b)
    (fun i b => bernoulliBitMass_nonneg (hr i.val i.property) b)
    (fun i => bernoulliBitMass_sum (q i.val)) (fun i => bernoulliBitMass_sum (r i.val))
  rw [← (subsetHitEquiv P).sum_comp
    (fun x => |finiteProductMass (fun (i : P) => bernoulliBitMass (q i.val)) x -
      finiteProductMass (fun (i : P) => bernoulliBitMass (r i.val)) x|)] at h
  simp_rw [bernoulliSubsetMass_eq_product, bernoulliBitMass_l1] at h
  have hl : (∑ S : P.powerset, |bernoulliSubsetMass P q S.val - bernoulliSubsetMass P r S.val|) =
      ∑ S ∈ P.powerset, |bernoulliSubsetMass P q S - bernoulliSubsetMass P r S| :=
    Finset.sum_coe_sort P.powerset (fun S => |bernoulliSubsetMass P q S - bernoulliSubsetMass P r S|)
  rw [hl, show (∑ i : P, 2 * |q i.val - r i.val|) = ∑ i ∈ P, 2 * |q i - r i| from
    Finset.sum_coe_sort P (fun i => 2 * |q i - r i|), ← Finset.mul_sum] at h
  exact h

theorem bernoulliProduct_l1_perturb {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (P : Finset α) (q r : ι → α → ℝ)
    (hq : ∀ i j, j ∈ P → 0 ≤ q i j ∧ q i j ≤ 1)
    (hr : ∀ i j, j ∈ P → 0 ≤ r i j ∧ r i j ≤ 1) :
    (∑ x, |bernoulliProductMass P q x - bernoulliProductMass P r x|) ≤
      2 * ∑ i, ∑ j ∈ P, |q i j - r i j| := by
  classical
  have h := finiteProductMass_l1_le
    (fun i (S : P.powerset) => bernoulliSubsetMass P (q i) S.val)
    (fun i (S : P.powerset) => bernoulliSubsetMass P (r i) S.val)
    (fun i S => bernoulliSubsetMass_nonneg (Finset.mem_powerset.mp S.property) (hq i))
    (fun i S => bernoulliSubsetMass_nonneg (Finset.mem_powerset.mp S.property) (hr i))
    (fun i => by simpa only [Finset.sum_coe_sort] using bernoulliSubsetMass_sum P (q i))
    (fun i => by simpa only [Finset.sum_coe_sort] using bernoulliSubsetMass_sum P (r i))
  refine h.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ = ∑ S ∈ P.powerset, |bernoulliSubsetMass P (q i) S -
        bernoulliSubsetMass P (r i) S| := Finset.sum_coe_sort _ _
    _ ≤ _ := bernoulliSubsetMass_l1_perturb P (q i) (r i) (hq i) (hr i)

theorem finiteMass_test_bound_of_l1 {Ω : Type*} [Fintype Ω]
    (a b : Ω → ℝ) (F : Ω → ℂ) {L ε : ℝ} (hL : 0 ≤ L)
    (hF : ∀ x, ‖F x‖ ≤ L) (hε : (∑ x, |a x - b x|) ≤ ε) :
    ‖(∑ x, (a x : ℂ) * F x) - (∑ x, (b x : ℂ) * F x)‖ ≤ L * ε := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, ‖(a x : ℂ) * F x - (b x : ℂ) * F x‖ := norm_sum_le _ _
    _ ≤ ∑ x, |a x - b x| * L := by
      apply Finset.sum_le_sum
      intro x _
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hF x) (abs_nonneg _)
    _ = L * ∑ x, |a x - b x| := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hε hL

theorem bernoulliProduct_test_perturb {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (P : Finset α) (q r : ι → α → ℝ)
    (hq : ∀ i j, j ∈ P → 0 ≤ q i j ∧ q i j ≤ 1)
    (hr : ∀ i j, j ∈ P → 0 ≤ r i j ∧ r i j ≤ 1)
    (F : (ι → P.powerset) → ℂ) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ x, ‖F x‖ ≤ L) :
    ‖(∑ x, (bernoulliProductMass P q x : ℂ) * F x) -
      (∑ x, (bernoulliProductMass P r x : ℂ) * F x)‖ ≤
      2 * L * ∑ i, ∑ j ∈ P, |q i j - r i j| := by
  have h := finiteMass_test_bound_of_l1 _ _ F hL hF (bernoulliProduct_l1_perturb P q r hq hr)
  simpa only [mul_left_comm, mul_assoc] using h

theorem categoricalProduct_l1_perturb {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (P : Finset α) (q r : ι → α → ℝ)
    (hq : ∀ i j, j ∈ P → 0 ≤ q i j ∧ q i j ≤ 1)
    (hr : ∀ i j, j ∈ P → 0 ≤ r i j ∧ r i j ≤ 1)
    (hsum : ∀ i, ∑ j ∈ P, q i j ≤ 1) :
    (∑ x, |categoricalProductMass P q x - bernoulliProductMass P r x|) ≤
      2 * (∑ i, (∑ j ∈ P, q i j) ^ 2) + 2 * ∑ i, ∑ j ∈ P, |q i j - r i j| := by
  have ht : (∑ x, |categoricalProductMass P q x - bernoulliProductMass P r x|) ≤
      (∑ x, |categoricalProductMass P q x - bernoulliProductMass P q x|) +
        ∑ x, |bernoulliProductMass P q x - bernoulliProductMass P r x| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun x _ => abs_sub_le _ _ _)
  exact ht.trans (add_le_add (categoricalProduct_l1_le P q hq hsum)
    (bernoulliProduct_l1_perturb P q r hq hr))

theorem reciprocal_exclusion_perturb {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (hMp : 2 * M ≤ p) : |1 / (p - M) - 1 / p| ≤ 2 * M / p ^ 2 := by
  have hd : 0 < p - M := by linarith
  have he : 1 / (p - M) - 1 / p = M / (p * (p - M)) := by
    field_simp
    ring
  rw [he, abs_of_nonneg (div_nonneg hM (mul_pos hp hd).le)]
  apply (div_le_div_iff₀ (mul_pos hp hd) (sq_pos_of_pos hp)).mpr
  have h := mul_nonneg (mul_nonneg hM hp.le) (sub_nonneg.mpr hMp)
  nlinarith

end SlimDickman

end OAI
end

-- TwoSplitLaw
section
namespace OAI

namespace SlimDickman

open scoped BigOperators

noncomputable def finitePushMass {A B : Type*} [Fintype A]
    (a : A → ℝ) (f : A → B) (y : B) : ℝ := by
  classical
  exact ∑ x, if f x = y then a x else 0

theorem finitePushMass_test {A B : Type*} [Fintype A] [Fintype B]
    (a : A → ℝ) (f : A → B) (F : B → ℂ) :
    (∑ y, (finitePushMass a f y : ℂ) * F y) = ∑ x, (a x : ℂ) * F (f x) := by
  classical
  calc
    _ = ∑ y, ∑ x, if f x = y then (a x : ℂ) * F y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [finitePushMass, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> simp
    _ = ∑ x, ∑ y, if f x = y then (a x : ℂ) * F y else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      simp

theorem finiteProductMass_pushforward {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (a : ∀ i, A i → ℝ) (f : ∀ i, A i → B i) (y : ∀ i, B i) :
    finiteProductMass (fun i => finitePushMass (a i) (f i)) y =
      finitePushMass (finiteProductMass a) (fun x i => f i (x i)) y := by
  classical
  unfold finiteProductMass finitePushMass
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : (fun i => f i (x i)) = y
  · rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro i _
    rw [ite_eq_left (congrFun h i)]
  · rw [ite_eq_right h]
    have hne : ∃ i, f i (x i) ≠ y i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem finiteProductMass_pushforward_test {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (a : ∀ i, A i → ℝ) (f : ∀ i, A i → B i) (F : (∀ i, B i) → ℂ) :
    (∑ y, (finiteProductMass (fun i => finitePushMass (a i) (f i)) y : ℂ) * F y) =
      ∑ x, (finiteProductMass a x : ℂ) * F (fun i => f i (x i)) := by
  simp_rw [finiteProductMass_pushforward]
  exact finitePushMass_test _ _ _

noncomputable def conditionalFairSplitMass (hit : Bool) (b : Bool × Bool) : ℝ :=
  if hit then bernoulliBitMass (1 / 2) b.1 * bernoulliBitMass (1 / 2) b.2
  else if b = (false, false) then 1 else 0

noncomputable def sameSiteTwoSplitMass (q : ℝ) (b : Bool × Bool) : ℝ :=
  ∑ hit, bernoulliBitMass q hit * conditionalFairSplitMass hit b

theorem conditionalFairSplitMass_sum (hit : Bool) : ∑ b, conditionalFairSplitMass hit b = 1 := by
  cases hit <;> norm_num [conditionalFairSplitMass, bernoulliBitMass,
    Fintype.sum_prod_type, Fintype.sum_bool]

theorem sameSiteTwoSplitMass_formula (q : ℝ) (b : Bool × Bool) :
    sameSiteTwoSplitMass q b = if b = (false, false) then 1 - 3 * q / 4 else q / 4 := by
  rcases b with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂ <;>
    simp [sameSiteTwoSplitMass, conditionalFairSplitMass, bernoulliBitMass] <;> ring

theorem sameSiteTwoSplitMass_sum (q : ℝ) : ∑ b, sameSiteTwoSplitMass q b = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, sameSiteTwoSplitMass_formula]
  norm_num
  ring

theorem sameSiteTwoSplitMass_nonneg {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (b : Bool × Bool) :
    0 ≤ sameSiteTwoSplitMass q b := by
  rw [sameSiteTwoSplitMass_formula]
  split_ifs <;> linarith [hq.1, hq.2]

abbrev SplitCategories := ((Finset.univ : Finset (Fin 3)).powerset : Type)

def splitCategory (b : Bool × Bool) : SplitCategories :=
  ⟨match b with
    | (true, true) => {0}
    | (true, false) => {1}
    | (false, true) => {2}
    | (false, false) => ∅,
    Finset.mem_powerset.mpr (Finset.subset_univ _)⟩

theorem sameSiteTwoSplitMass_categories (q : ℝ) (S : SplitCategories) :
    finitePushMass (sameSiteTwoSplitMass q) splitCategory S =
      categoricalSubsetMass Finset.univ (fun _ : Fin 3 => q / 4) S.val := by
  simp [finitePushMass, sameSiteTwoSplitMass_formula, splitCategory,
    categoricalSubsetMass, Fintype.sum_prod_type, Fin.sum_univ_succ, Subtype.ext_iff, eq_comm]
  ring_nf

theorem threeCategoryBernoulli_factor (q : ℝ) (S : SplitCategories) :
    bernoulliSubsetMass Finset.univ (fun _ : Fin 3 => q) S.val =
      bernoulliBitMass q (decide ((0 : Fin 3) ∈ S.val)) *
      bernoulliBitMass q (decide ((1 : Fin 3) ∈ S.val)) *
      bernoulliBitMass q (decide ((2 : Fin 3) ∈ S.val)) := by
  have h := bernoulliSubsetMass_eq_product (Finset.univ : Finset (Fin 3)) (fun _ => q) S
  change (∏ i : (Finset.univ : Finset (Fin 3)),
    bernoulliBitMass q (decide (i.val ∈ S.val))) = _ at h
  rw [show (∏ i : (Finset.univ : Finset (Fin 3)),
      bernoulliBitMass q (decide (i.val ∈ S.val))) =
        ∏ i : Fin 3, bernoulliBitMass q (decide (i ∈ S.val)) from
          Finset.prod_coe_sort (Finset.univ : Finset (Fin 3))
            (fun i => bernoulliBitMass q (decide (i ∈ S.val))), Fin.prod_univ_three] at h
  exact h.symm

theorem independentCategoryProductMass_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (y : ι → SplitCategories) :
    bernoulliProductMass Finset.univ (fun i (_ : Fin 3) => q i) y =
      finiteProductMass (fun i => bernoulliBitMass (q i)) (fun i => decide ((0 : Fin 3) ∈ (y i).val)) *
      finiteProductMass (fun i => bernoulliBitMass (q i)) (fun i => decide ((1 : Fin 3) ∈ (y i).val)) *
      finiteProductMass (fun i => bernoulliBitMass (q i)) (fun i => decide ((2 : Fin 3) ∈ (y i).val)) := by
  unfold bernoulliProductMass finiteProductMass
  simp_rw [threeCategoryBernoulli_factor]
  simp only [Finset.prod_mul_distrib]

noncomputable def sameSiteTwoSplitProductMass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (x : ι → Bool × Bool) : ℝ :=
  finiteProductMass (fun i => sameSiteTwoSplitMass (q i)) x

theorem sameSiteTwoSplitProductMass_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) : ∑ x, sameSiteTwoSplitProductMass q x = 1 :=
  finiteProductMass_sum _ (fun i => sameSiteTwoSplitMass_sum (q i))

theorem sameSiteTwoSplitProductMass_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (x : ι → Bool × Bool) :
    0 ≤ sameSiteTwoSplitProductMass q x :=
  finiteProductMass_nonneg _ (fun i b => sameSiteTwoSplitMass_nonneg (hq i) b) x

theorem sameSiteTwoSplitProduct_categories {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (F : (ι → SplitCategories) → ℂ) :
    (∑ x, (sameSiteTwoSplitProductMass q x : ℂ) * F (fun i => splitCategory (x i))) =
      ∑ y, (categoricalProductMass Finset.univ (fun i (_ : Fin 3) => q i / 4) y : ℂ) * F y := by
  have h := finiteProductMass_pushforward_test (fun i => sameSiteTwoSplitMass (q i))
    (fun _ => splitCategory) F
  unfold finiteProductMass at h
  simp_rw [sameSiteTwoSplitMass_categories] at h
  exact h.symm

theorem sameSiteTwoSplitProduct_test_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (F : (ι → SplitCategories) → ℂ) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ y, ‖F y‖ ≤ L) :
    ‖(∑ x, (sameSiteTwoSplitProductMass q x : ℂ) * F (fun i => splitCategory (x i))) -
      (∑ y, (bernoulliProductMass Finset.univ (fun i (_ : Fin 3) => q i / 4) y : ℂ) * F y)‖ ≤
      (9 / 8 : ℝ) * L * ∑ i, (q i) ^ 2 := by
  rw [sameSiteTwoSplitProduct_categories]
  have hq' (i : ι) (j : Fin 3) (_hj : j ∈ (Finset.univ : Finset (Fin 3))) :
      0 ≤ q i / 4 ∧ q i / 4 ≤ 1 := by
    constructor <;> linarith [(hq i).1, (hq i).2]
  have hs (i : ι) : (∑ _j ∈ (Finset.univ : Finset (Fin 3)), q i / 4) ≤ 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    linarith [(hq i).2]
  have h := categoricalProduct_test_bound Finset.univ (fun i (_ : Fin 3) => q i / 4)
    hq' hs F hL hF
  have he (i : ι) : (∑ _j ∈ (Finset.univ : Finset (Fin 3)), q i / 4) ^ 2 =
      (9 / 16 : ℝ) * (q i) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  simp_rw [he] at h
  rw [← Finset.mul_sum] at h
  convert h using 1
  ring

theorem sameSiteTwoSplitPrime_test_bound (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) (F : (Q → SplitCategories) → ℂ)
    {L : ℝ} (hL : 0 ≤ L) (hF : ∀ y, ‖F y‖ ≤ L) :
    ‖(∑ x, (sameSiteTwoSplitProductMass (fun p : Q => 1 / (p.val : ℝ)) x : ℂ) *
        F (fun p => splitCategory (x p))) -
      (∑ y, (bernoulliProductMass Finset.univ
        (fun (p : Q) (_ : Fin 3) => 1 / (4 * (p.val : ℝ))) y : ℂ) * F y)‖ ≤
      (9 / 8 : ℝ) * L * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
  have hq (p : Q) : 0 ≤ 1 / (p.val : ℝ) ∧ 1 / (p.val : ℝ) ≤ 1 := by
    have hp := hQ p.val p.property
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast hp.pos
    have hp1 : (1 : ℝ) ≤ p.val := by exact_mod_cast hp.one_le
    exact ⟨by positivity, (div_le_one hp0).mpr hp1⟩
  have h := sameSiteTwoSplitProduct_test_bound (fun p : Q => 1 / (p.val : ℝ)) hq F hL hF
  have hs : (∑ p : Q, (1 / (p.val : ℝ)) ^ 2) = ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
    simp only [div_pow, one_pow]
    exact Finset.sum_coe_sort Q (fun p => 1 / (p : ℝ) ^ 2)
  rw [hs] at h
  simpa only [div_div, mul_comm _ (4 : ℝ)] using h

noncomputable def categoryPrimeProduct (Q : Finset ℕ) (k : Fin 3)
    (y : Q → SplitCategories) : ℕ :=
  ∏ p, if k ∈ (y p).val then p.val else 1

noncomputable def independentSplitProducts (Q : Finset ℕ) (y : Q → SplitCategories) : ℕ × ℕ :=
  (categoryPrimeProduct Q 0 y * categoryPrimeProduct Q 1 y,
    categoryPrimeProduct Q 0 y * categoryPrimeProduct Q 2 y)

noncomputable def actualSplitProducts (Q : Finset ℕ) (x : Q → Bool × Bool) : ℕ × ℕ :=
  (∏ p, if (x p).1 then p.val else 1, ∏ p, if (x p).2 then p.val else 1)

theorem independentSplitProducts_of_actual (Q : Finset ℕ) (x : Q → Bool × Bool) :
    independentSplitProducts Q (fun p => splitCategory (x p)) = actualSplitProducts Q x := by
  apply Prod.ext
  · change (∏ p : Q, if (0 : Fin 3) ∈ (splitCategory (x p)).val then p.val else 1) *
        (∏ p : Q, if (1 : Fin 3) ∈ (splitCategory (x p)).val then p.val else 1) = _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rcases x p with ⟨a, b⟩
    cases a <;> cases b <;> simp [splitCategory]
  · change (∏ p : Q, if (0 : Fin 3) ∈ (splitCategory (x p)).val then p.val else 1) *
        (∏ p : Q, if (2 : Fin 3) ∈ (splitCategory (x p)).val then p.val else 1) = _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rcases x p with ⟨a, b⟩
    cases a <;> cases b <;> simp [splitCategory]

theorem twoSplitPrimeProducts_test_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (F : ℕ × ℕ → ℂ) {L : ℝ} (hL : 0 ≤ L) (hF : ∀ z, ‖F z‖ ≤ L) :
    ‖(∑ x, (sameSiteTwoSplitProductMass (fun p : Q => 1 / (p.val : ℝ)) x : ℂ) *
        F (actualSplitProducts Q x)) -
      (∑ y, (bernoulliProductMass Finset.univ
        (fun (p : Q) (_ : Fin 3) => 1 / (4 * (p.val : ℝ))) y : ℂ) *
          F (independentSplitProducts Q y))‖ ≤
      (9 / 8 : ℝ) * L * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
  have h := sameSiteTwoSplitPrime_test_bound Q hQ (fun y => F (independentSplitProducts Q y))
    hL (fun y => hF _)
  simpa only [independentSplitProducts_of_actual] using h

open Classical in

theorem twoSplitPrimeProducts_cell_bound (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (A B : Set ℕ) :
    |(∑ x, if (actualSplitProducts Q x).1 ∈ A ∧ (actualSplitProducts Q x).2 ∈ B then
        sameSiteTwoSplitProductMass (fun p : Q => 1 / (p.val : ℝ)) x else 0) -
      (∑ y, if (independentSplitProducts Q y).1 ∈ A ∧ (independentSplitProducts Q y).2 ∈ B then
        bernoulliProductMass Finset.univ
          (fun (p : Q) (_ : Fin 3) => 1 / (4 * (p.val : ℝ))) y else 0)| ≤
      (9 / 8 : ℝ) * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
  classical
  let F : ℕ × ℕ → ℂ := fun z => if z.1 ∈ A ∧ z.2 ∈ B then 1 else 0
  have hF (z : ℕ × ℕ) : ‖F z‖ ≤ (1 : ℝ) := by
    dsimp [F]
    split_ifs <;> norm_num
  have h := twoSplitPrimeProducts_test_bound Q hQ F (by norm_num : (0 : ℝ) ≤ 1) hF
  simp only [F, mul_ite, mul_one, mul_zero] at h
  have hc (P : Prop) [Decidable P] (a : ℝ) :
      (if P then (a : ℂ) else 0) = ((if P then a else 0 : ℝ) : ℂ) := by
    split_ifs <;> rfl
  simp_rw [hc] at h
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  simpa only [mul_one] using h

end SlimDickman

end OAI
end

-- ReciprocalTail
section
namespace OAI

namespace SlimDickman

open Finset

theorem sum_reciprocal_square_tail (Q : Finset ℕ) {N : ℕ} (hN : N ≠ 0)
    (hQ : ∀ q ∈ Q, N < q) : (∑ q ∈ Q, 1 / (q : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  let M := max N (Q.sup id)
  have hsub : Q ⊆ Ioc N M := by
    intro q hq
    exact mem_Ioc.mpr ⟨hQ q hq, (le_sup (f := id) hq).trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ q ∈ Ioc N M, 1 / (q : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _ ≤ 1 / (N : ℝ) - 1 / (M : ℝ) := by
      simpa only [one_div] using (sum_Ioc_inv_sq_le_sub (α := ℝ) hN (le_max_left _ _))
    _ ≤ _ := sub_le_self _ (by positivity)

open Classical in

theorem twoSplitPrimeProducts_cell_tail_bound (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime) {N : ℕ} (hN : N ≠ 0)
    (hcut : ∀ p ∈ Q, N < p) (A B : Set ℕ) :
    |(∑ x, if (actualSplitProducts Q x).1 ∈ A ∧ (actualSplitProducts Q x).2 ∈ B then
        sameSiteTwoSplitProductMass (fun p : Q => 1 / (p.val : ℝ)) x else 0) -
      (∑ y, if (independentSplitProducts Q y).1 ∈ A ∧ (independentSplitProducts Q y).2 ∈ B then
        bernoulliProductMass univ
          (fun (p : Q) (_ : Fin 3) => 1 / (4 * (p.val : ℝ))) y else 0)| ≤
      9 / (8 * N : ℝ) := by
  calc
    _ ≤ (9 / 8 : ℝ) * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 :=
      twoSplitPrimeProducts_cell_bound Q hQ A B
    _ ≤ (9 / 8 : ℝ) * (1 / N) :=
      mul_le_mul_of_nonneg_left (sum_reciprocal_square_tail Q hN hcut) (by norm_num)
    _ = _ := by ring

end SlimDickman

end OAI
end

-- RepeatedPrimeDensity
section
namespace OAI

namespace SlimDickman
open Finset Filter
open scoped Topology

noncomputable def repeatedPrimeExceptions (Q : Finset ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Ioc 0 N).filter (fun n => ∃ p ∈ Q, p^2 ∣ n)

theorem repeatedPrimeExceptions_card_le (Q : Finset ℕ) (N : ℕ) :
    (repeatedPrimeExceptions Q N).card ≤ ∑ p ∈ Q, N / p^2 := by
  classical
  have heq : repeatedPrimeExceptions Q N =
      Q.biUnion (fun p => (Ioc 0 N).filter (fun n => p^2 ∣ n)) := by
    ext n
    simp only [repeatedPrimeExceptions,mem_filter,mem_biUnion]
    aesop
  rw [heq]
  calc
    _ ≤ ∑ p ∈ Q, ((Ioc 0 N).filter (fun n => p^2 ∣ n)).card := card_biUnion_le
    _ = _ := by simp only [Nat.Ioc_filter_dvd_card_eq_div]

theorem repeatedPrimeExceptions_bound (Q : Finset ℕ) (N : ℕ)
    {K : ℕ} (hK : K ≠ 0) (hQ : ∀ p ∈ Q, K < p) :
    ((repeatedPrimeExceptions Q N).card : ℝ) ≤ (N : ℝ)/K := by
  have hcard : ((repeatedPrimeExceptions Q N).card : ℝ) ≤
      ∑ p ∈ Q, ((N / p^2 : ℕ) : ℝ) := by
    exact_mod_cast repeatedPrimeExceptions_card_le Q N
  calc
    _ ≤ ∑ p ∈ Q, ((N / p^2 : ℕ) : ℝ) := hcard
    _ ≤ ∑ p ∈ Q, (N : ℝ)/(p : ℝ)^2 := by
      apply sum_le_sum
      intro p _
      exact_mod_cast (Nat.cast_div_le (m := N) (n := p^2) :
        ((N / p^2 : ℕ) : ℝ) ≤ (N : ℝ)/(p^2 : ℕ))
    _ = (N : ℝ) * ∑ p ∈ Q, 1/(p : ℝ)^2 := by rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ (N : ℝ) * (1/K) :=
      mul_le_mul_of_nonneg_left (sum_reciprocal_square_tail Q hK hQ) (Nat.cast_nonneg N)
    _ = _ := by ring

noncomputable def distinctBinCount (E : Finset ℕ) (n : ℕ) : ℕ := by
  classical
  exact (E.filter (fun p => p ∣ n)).card

theorem binCount_eq_distinct_of_no_squares (E : Finset ℕ)
    (hE : ∀ p ∈ E, p.Prime) {n : ℕ} (hn : n ≠ 0)
    (hsq : ∀ p ∈ E, ¬p^2 ∣ n) : binCount E n = distinctBinCount E n := by
  classical
  simp only [binCount,distinctBinCount,card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd]
    have hlo := (hE p hp).factorization_pos_of_dvd hn hd
    have hhi : ¬2 ≤ n.factorization p := by
      intro h
      exact hsq p hp (((hE p hp).pow_dvd_iff_le_factorization hn).mpr h)
    omega
  · rw [ite_eq_right hd]
    exact Nat.factorization_eq_zero_of_not_dvd hd

noncomputable def allLargeBinPrimes (J : ℕ) (x : ℝ) : Finset ℕ := by
  classical
  exact (Ioc ⌊x^((1 : ℝ)/J)⌋₊ ⌊x⌋₊).filter Nat.Prime

theorem repeatedLargeBinPrimes_tendsto_zero {J : ℕ} (hJ : 0 < J)
    {A : ℝ} (hA : 0 < A) :
    Tendsto (fun x : ℝ =>
      ((repeatedPrimeExceptions (allLargeBinPrimes J x) ⌊A*x⌋₊).card : ℝ)/(A*x))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ => x^((1 : ℝ)/J)) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  have hK := tendsto_nat_floor_atTop.comp hpow
  have hKr : Tendsto (fun x : ℝ => (⌊x^((1 : ℝ)/J)⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hK
  have hlim : Tendsto (fun x : ℝ => 1/(⌊x^((1 : ℝ)/J)⌋₊ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hKr
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hA.le (by linarith))
  filter_upwards [hK.eventually (eventually_ge_atTop 1),eventually_ge_atTop (1 : ℝ)] with x hKx hx
  change 1 ≤ ⌊x^((1 : ℝ)/J)⌋₊ at hKx
  have hxA : 0 < A*x := mul_pos hA (by linarith)
  have hbound := repeatedPrimeExceptions_bound (allLargeBinPrimes J x) ⌊A*x⌋₊
    (by omega : ⌊x^((1 : ℝ)/J)⌋₊ ≠ 0)
    (fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1)
  calc
    _ ≤ ((⌊A*x⌋₊ : ℝ)/(⌊x^((1 : ℝ)/J)⌋₊ : ℝ))/(A*x) :=
      div_le_div_of_nonneg_right hbound hxA.le
    _ ≤ ((A*x)/(⌊x^((1 : ℝ)/J)⌋₊ : ℝ))/(A*x) := by
      gcongr
      exact Nat.floor_le hxA.le
    _ = _ := by field_simp

end SlimDickman

end OAI
end

-- BoundedPrimeSubsets
section
namespace OAI

namespace SlimDickman
open Finset Filter
open scoped Topology

theorem bounded_largePrimeSubsets_eventually (J : ℕ) (hJ : 0 < J) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ D ∈ boundedPrimeSubsets (allLargeBinPrimes J x) ⌊A*x⌋₊,
      D.card ≤ J := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hroot := (tendsto_rpow_atTop (div_pos zero_lt_one hJr)).eventually
    (eventually_gt_atTop A)
  filter_upwards [hroot,eventually_gt_atTop (1 : ℝ)] with x hxA hx D hD
  obtain ⟨hDP,hDN⟩ := mem_filter.mp hD
  have hDP := mem_powerset.mp hDP
  let q : ℝ := x^((1 : ℝ)/J)
  have hq : 1 ≤ q := Real.one_le_rpow hx.le (by positivity)
  have hpow : q^D.card ≤ (∏ p ∈ D, p : ℕ) := by
    rw [← prod_const]
    push_cast
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro p hp
    have hl := (mem_Ioc.mp (mem_filter.mp (hDP hp)).1).1
    exact (Nat.lt_of_floor_lt hl).le
  have hN : ((∏ p ∈ D, p : ℕ) : ℝ) ≤ A*x := by
    have hn : 0 < ⌊A*x⌋₊ := by
      have hp : 0 < ∏ p ∈ D, p := prod_pos (fun p hp =>
        (mem_filter.mp (hDP hp)).2.pos)
      omega
    exact (by exact_mod_cast hDN : ((∏ p ∈ D, p : ℕ) : ℝ) ≤ (⌊A*x⌋₊ : ℝ)).trans
      (Nat.floor_le (zero_le_one.trans (Nat.floor_pos.mp hn)))
  have hqJ : q^J = x := by
    simpa only [q,one_div] using Real.rpow_inv_natCast_pow (by linarith : 0 ≤ x) (by omega : J ≠ 0)
  by_contra hcard
  have hmon := pow_le_pow_right₀ hq (show J+1 ≤ D.card by omega)
  have hbig : A*x < q^(J+1) := by
    rw [pow_succ,hqJ]
    dsimp [q] at hxA ⊢
    nlinarith
  linarith

theorem generating_coefficient_le_one (z : ℕ → ℝ) (hz : ∀ p, 0 ≤ z p ∧ z p ≤ 1)
    (D : Finset ℕ) : |∏ p ∈ D, (z p-1)| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun p _ => by
    rw [abs_le]
    constructor <;> linarith [(hz p).1,(hz p).2])

end SlimDickman

end OAI
end

-- GeneratingFloorLimit
section
namespace OAI

namespace SlimDickman
open Finset Filter
open scoped Topology

theorem allLargeBinPrimes_eq_largePrimeSet (J : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    allLargeBinPrimes J x = largePrimeSet x (x^((1 : ℝ)/J)) := by
  ext p
  simp only [allLargeBinPrimes,largePrimeSet,mem_filter,mem_Ioc,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hl,hu⟩,hp⟩
    exact ⟨⟨hu,hp⟩,Nat.lt_of_floor_lt hl⟩
  · rintro ⟨⟨hu,hp⟩,hl⟩
    exact ⟨⟨(Nat.floor_lt (Real.rpow_nonneg hx _)).mpr hl,hu⟩,hp⟩

theorem primeTupleCount_mono_bound (P : Finset ℕ) (h : ℕ) {M N : ℝ} (hMN : M ≤ N) :
    primeTupleCount P h M ≤ primeTupleCount P h N := by
  classical
  apply card_le_card
  intro f hf
  exact mem_filter.mpr ⟨(mem_filter.mp hf).1,((mem_filter.mp hf).2).trans hMN⟩

theorem primeTupleCount_zero_le_one (P : Finset ℕ) (N : ℝ) :
    primeTupleCount P 0 N ≤ 1 := by
  classical
  exact (card_filter_le _ _).trans_eq (by simp)

theorem largePrimeTupleCount_floor_scaled_tendsto_zero (h : ℕ) {J : ℕ}
    (hJ : 0 < J) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun x : ℝ =>
      (primeTupleCount (allLargeBinPrimes J x) h (⌊A*x⌋₊ : ℝ) : ℝ)/(A*x))
      atTop (𝓝 0) := by
  cases h with
  | zero =>
    have hlim : Tendsto (fun x : ℝ => 1/(A*x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hA)
    apply squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hA.le hx.le)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      apply div_le_div_of_nonneg_right _ (mul_nonneg hA.le hx.le)
      exact_mod_cast primeTupleCount_zero_le_one (allLargeBinPrimes J x) (⌊A*x⌋₊ : ℝ)
  | succ h =>
    have hc : 0 < (1 : ℝ)/J := by positivity
    have hc1 : (1 : ℝ)/J ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hJ)
    have hlim := largePrimeTupleCount_scaled_tendsto_zero h hA hc hc1
    apply squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hA.le hx.le)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [allLargeBinPrimes_eq_largePrimeSet J hx.le]
      apply div_le_div_of_nonneg_right _ (mul_nonneg hA.le hx.le)
      exact_mod_cast primeTupleCount_mono_bound (largePrimeSet x (x^((1 : ℝ)/J))) (h+1)
        (Nat.floor_le (mul_nonneg hA.le hx.le))

theorem boundedPrimeSubsets_density_tendsto_zero {J : ℕ} (hJ : 0 < J)
    {A : ℝ} (hA : 0 < A) :
    Tendsto (fun x : ℝ =>
      ((boundedPrimeSubsets (allLargeBinPrimes J x) ⌊A*x⌋₊).card : ℝ)/(A*x))
      atTop (𝓝 0) := by
  have hlim := tendsto_finsetSum (range (J+1)) (fun h _ =>
    largePrimeTupleCount_floor_scaled_tendsto_zero h hJ hA)
  simp only [sum_const_zero] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg hA.le hx.le)
  · filter_upwards [bounded_largePrimeSubsets_eventually J hJ A,
      eventually_gt_atTop (0 : ℝ)] with x hx hx0
    have hb : ((boundedPrimeSubsets (allLargeBinPrimes J x) ⌊A*x⌋₊).card : ℝ) ≤
        ∑ h ∈ range (J+1), (primeTupleCount (allLargeBinPrimes J x) h (⌊A*x⌋₊ : ℝ) : ℝ) := by
      exact_mod_cast boundedPrimeSubsets_card_le (allLargeBinPrimes J x) ⌊A*x⌋₊ J hx
    simpa only [sum_div] using div_le_div_of_nonneg_right hb (mul_nonneg hA.le hx0.le)

theorem generating_floor_error_tendsto_zero {J : ℕ} (hJ : 0 < J)
    {A : ℝ} (hA : 0 < A) (z : ℝ → ℕ → ℝ)
    (hz : ∀ x p, 0 ≤ z x p ∧ z x p ≤ 1) :
    Tendsto (fun x : ℝ =>
      (primeGeneratingAverage (allLargeBinPrimes J x) (z x) ⌊A*x⌋₊ -
        primeGeneratingModel (allLargeBinPrimes J x) (z x) ⌊A*x⌋₊) *
          (⌊A*x⌋₊ : ℝ)/(A*x)) atTop (𝓝 0) := by
  have hN := tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop hA)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (boundedPrimeSubsets_density_tendsto_zero hJ hA)
  filter_upwards [hN.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0 : ℝ)] with x hNx hx
  change 1 ≤ ⌊A*x⌋₊ at hNx
  have hn : 0 < ⌊A*x⌋₊ := hNx
  have hnr : (0 : ℝ) < ⌊A*x⌋₊ := by exact_mod_cast hn
  have hAx : 0 < A*x := mul_pos hA hx
  have hb := primeGeneratingModel_error (allLargeBinPrimes J x)
    (fun p hp => (mem_filter.mp hp).2) (z x) hn (by norm_num : (0 : ℝ) ≤ 1)
    (fun D _ => generating_coefficient_le_one (z x) (hz x) D)
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg ⌊A*x⌋₊ : (0 : ℝ) ≤ (⌊A*x⌋₊ : ℝ)),abs_of_pos hAx]
  calc
    _ ≤ ((1*((boundedPrimeSubsets (allLargeBinPrimes J x) ⌊A*x⌋₊).card : ℝ)/⌊A*x⌋₊) *
        ⌊A*x⌋₊)/(A*x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hnr.le) hAx.le
    _ = _ := by field_simp

end SlimDickman

end OAI
end
