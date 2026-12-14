import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent.L1Interface

/-!
# Peluse Direct Fourier Exit & Zero-Log-Loss Interval/AP Adapter (`PeluseDirectExit`)

Purely finite `Finset.range R` Fourier analysis (`0` `MeasureTheory`, `0` `Main` dependency),
providing two endgame components for Track A:
1. Direct box-average-to-Fourier exit (Astra `0951Z`): for any `g : ℤ → ℂ` supported on `[1, Z]`
   with global exponential-sum bound `‖∑_{n ∈ [1, Z]} g(n) e(α n)‖ ≤ η Z`, exact Parseval on
   `R = 2(Z + qH) + 1` gives
   `(1/Z) ∑_{n ∈ [1 - qH, Z]} ‖(1/H) ∑_{h ∈ [1, H]} g(n + qh)‖² ≤ η² Z / H`,
   together with the linear-phase-shifted bound, the exact `q`-step difference average identity,
   and the constructive finite-frequency witness `∃ α : ℝ, √(c Z H) ≤ ‖∑ g(n) e(α n)‖`.
2. Zero-`log M`-loss global-Fourier to subinterval and arithmetic-progression adapter
   (Astra `0825Z`): for `1`-bounded `f` on `[1, M]` with global Fourier supremum `≤ δ M`
   (`0 ≤ δ ≤ 1`), `r`-window smoothing on `R = 2M + 1` yields
   `‖∑_{n ∈ [a, b]} f(n) e(γ n)‖ ≤ 3 M δ^(2/3) + 2` and the identical bound restricted to
   any arithmetic progression modulo `q ≥ 1` (zero `q`-loss, zero `log M`-loss).
-/

namespace Conjectures.Goldbach.Ogp07.PeluseExt

open Finset
open Conjectures.Goldbach.Ogp07.Common (eC)
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Basic Additive Character Helpers on `Common.eC` -/

lemma eC_zero : eC 0 = 1 := by
  simp [eC]

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eC_neg (x : ℝ) : eC (-x) = star (eC x) := by
  unfold eC
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma eC_int (k : ℤ) : eC (k : ℝ) = 1 := by
  unfold eC
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      (((2 * Real.pi * x : ℝ) : ℂ)) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-! ### 2. Finite Discrete Fourier Transform, Orthogonality, Inversion, Plancherel -/

/-- Finite discrete Fourier transform on `S ⊆ ℤ` at frequency `ξ / R`. -/
def dftR (R : ℕ) (S : Finset ℤ) (f : ℤ → ℂ) (ξ : ℕ) : ℂ :=
  ∑ n ∈ S, f n * eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ)))

/-- Finite character orthogonality on `Finset.range R`. -/
lemma sum_eC_div_range {R : ℕ} (hR : 1 ≤ R) (m : ℤ) :
    ∑ ξ ∈ Finset.range R, eC (((ξ : ℝ) * (m : ℝ)) / (R : ℝ)) =
      if (R : ℤ) ∣ m then (R : ℂ) else 0 := by
  have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hdvd : (R : ℤ) ∣ m
  · simp only [eq_true hdvd, ↓reduceIte]
    rcases hdvd with ⟨k, rfl⟩
    have hTerm : ∀ ξ ∈ Finset.range R,
        eC (((ξ : ℝ) * (((R : ℤ) * k : ℤ) : ℝ)) / (R : ℝ)) = 1 := by
      intro ξ _
      have hEq : ((ξ : ℝ) * (((R : ℤ) * k : ℤ) : ℝ)) / (R : ℝ) = (((ξ : ℤ) * k : ℤ) : ℝ) := by
        push_cast; field_simp [hR0]
      rw [hEq, eC_int]
    rw [Finset.sum_congr rfl hTerm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [eq_false hdvd, ↓reduceIte]
    let z : ℂ := eC ((m : ℝ) / (R : ℝ))
    have hPow : ∀ ξ : ℕ, eC (((ξ : ℝ) * (m : ℝ)) / (R : ℝ)) = z ^ ξ := by
      intro ξ
      induction ξ with
      | zero => simp [eC_zero]
      | succ ξ ih =>
        have hAdd : ((((ξ + 1 : ℕ) : ℝ) * (m : ℝ)) / (R : ℝ)) =
            (((ξ : ℝ) * (m : ℝ)) / (R : ℝ)) + ((m : ℝ) / (R : ℝ)) := by
          push_cast; ring
        rw [hAdd, eC_add, ih, pow_succ]
    simp_rw [hPow]
    have hzNe : z ≠ 1 := by
      intro hz1
      unfold z eC at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨k, hk⟩
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact_mod_cast Real.pi_ne_zero
      have hC : (((m : ℝ) / (R : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc
          (2 * (Real.pi : ℂ) * Complex.I) * (((m : ℝ) / (R : ℝ) : ℝ) : ℂ)
              = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
          _ = (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℝ) : ℂ) := by push_cast; ring
      have hReal : (m : ℝ) / (R : ℝ) = (k : ℝ) := Complex.ofReal_injective hC
      have hMulR : (m : ℝ) = (((R : ℤ) * k : ℤ) : ℝ) := by
        push_cast
        rw [mul_comm (R : ℝ) (k : ℝ)]
        exact (div_eq_iff hR0).mp hReal
      exact hdvd ⟨k, by exact_mod_cast hMulR⟩
    have hzR : z ^ R = 1 := by
      rw [← hPow R]
      have hEq : ((R : ℝ) * (m : ℝ)) / (R : ℝ) = (m : ℝ) := by field_simp [hR0]
      rw [hEq, eC_int]
    have hGeom := geom_sum_mul z R
    rw [hzR, sub_self] at hGeom
    exact (mul_eq_zero.mp hGeom).resolve_right (sub_ne_zero.mpr hzNe)

/-- No two distinct elements of a length-`R` integer interval are congruent modulo `R`. -/
lemma dvd_sub_iff_eq_of_mem_Icc {R : ℕ} {a x y : ℤ}
    (hx : x ∈ Finset.Icc a (a + (R : ℤ) - 1)) (hy : y ∈ Finset.Icc a (a + (R : ℤ) - 1)) :
    (R : ℤ) ∣ (x - y) ↔ x = y := by
  rw [Finset.mem_Icc] at hx hy
  constructor
  · rintro ⟨k, hk⟩
    have hlo : -(R : ℤ) < x - y := by omega
    have hhi : x - y < (R : ℤ) := by omega
    rw [hk] at hlo hhi
    have hk0 : k = 0 := by nlinarith
    subst hk0; omega
  · rintro rfl; simp

/-- Finite Plancherel inner-product identity on any subset `S ⊆ [a, a + R - 1]`. -/
lemma dftR_inner {R : ℕ} (hR : 1 ≤ R) {a : ℤ} {S : Finset ℤ}
    (hS : S ⊆ Finset.Icc a (a + (R : ℤ) - 1)) (f g : ℤ → ℂ) :
    ∑ ξ ∈ Finset.range R, dftR R S f ξ * star (dftR R S g ξ) =
      (R : ℂ) * ∑ n ∈ S, f n * star (g n) := by
  unfold dftR
  have hExpand : ∀ ξ ∈ Finset.range R,
      (∑ x ∈ S, f x * eC (-(((ξ : ℝ) * (x : ℝ)) / (R : ℝ)))) *
        star (∑ y ∈ S, g y * eC (-(((ξ : ℝ) * (y : ℝ)) / (R : ℝ)))) =
      ∑ x ∈ S, ∑ y ∈ S,
        f x * star (g y) * eC (((ξ : ℝ) * ((y - x : ℤ) : ℝ)) / (R : ℝ)) := by
    intro ξ _
    rw [Complex.star_def, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, ← Complex.star_def]
    have hNeg : star (eC (-(((ξ : ℝ) * (y : ℝ)) / (R : ℝ)))) =
        eC (((ξ : ℝ) * (y : ℝ)) / (R : ℝ)) := by
      rw [← eC_neg, neg_neg]
    have hArg : -(((ξ : ℝ) * (x : ℝ)) / (R : ℝ)) + (((ξ : ℝ) * (y : ℝ)) / (R : ℝ)) =
        (((ξ : ℝ) * ((y - x : ℤ) : ℝ)) / (R : ℝ)) := by push_cast; ring
    rw [hNeg]
    calc
      (f x * eC (-(((ξ : ℝ) * (x : ℝ)) / (R : ℝ)))) *
          (star (g y) * eC (((ξ : ℝ) * (y : ℝ)) / (R : ℝ)))
          = f x * star (g y) *
              (eC (-(((ξ : ℝ) * (x : ℝ)) / (R : ℝ))) * eC (((ξ : ℝ) * (y : ℝ)) / (R : ℝ))) := by
            ring
      _ = f x * star (g y) * eC (((ξ : ℝ) * ((y - x : ℤ) : ℝ)) / (R : ℝ)) := by
            rw [← eC_add, hArg]
  rw [Finset.sum_congr rfl hExpand, Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  have hInner : ∀ y ∈ S,
      ∑ ξ ∈ Finset.range R, f x * star (g y) * eC (((ξ : ℝ) * ((y - x : ℤ) : ℝ)) / (R : ℝ)) =
        if y = x then (R : ℂ) * (f x * star (g x)) else 0 := by
    intro y hy
    rw [← Finset.mul_sum, sum_eC_div_range hR (y - x)]
    have hDvd := dvd_sub_iff_eq_of_mem_Icc (hS hy) (hS hx)
    by_cases hyx : y = x
    · subst hyx
      have hd : (R : ℤ) ∣ (y - y) := hDvd.mpr rfl
      simp only [eq_true hd, ↓reduceIte, mul_comm]
    · have hnd : ¬ ((R : ℤ) ∣ (y - x)) := mt hDvd.mp hyx
      simp only [eq_false hnd, eq_false hyx, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hInner, Finset.sum_ite_eq' S x]
  simp only [eq_true hx, ↓reduceIte]

/-- Finite Parseval identity on any subset `S ⊆ [a, a + R - 1]`. -/
lemma dftR_parseval {R : ℕ} (hR : 1 ≤ R) {a : ℤ} {S : Finset ℤ}
    (hS : S ⊆ Finset.Icc a (a + (R : ℤ) - 1)) (f : ℤ → ℂ) :
    ∑ ξ ∈ Finset.range R, ‖dftR R S f ξ‖ ^ 2 = (R : ℝ) * ∑ n ∈ S, ‖f n‖ ^ 2 := by
  have hC := dftR_inner hR hS f f
  have hL : ((∑ ξ ∈ Finset.range R, ‖dftR R S f ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ ξ ∈ Finset.range R, dftR R S f ξ * star (dftR R S f ξ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hR' : (((R : ℝ) * ∑ n ∈ S, ‖f n‖ ^ 2 : ℝ) : ℂ) =
      (R : ℂ) * ∑ n ∈ S, f n * star (f n) := by
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_injective (hL.trans (hC.trans hR'.symm))

/-! ### 3. Direct Box-Average to Global Fourier Exit (Astra `0951Z`) -/

/-- `q`-step averaging operator `A_{q,H} g (n) = (1 / H) ∑_{h ∈ [1, H]} g(n + q h)`. -/
def boxAvg (q H : ℕ) (g : ℤ → ℂ) (n : ℤ) : ℂ :=
  (((H : ℝ)⁻¹ : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H, g (n + (q : ℤ) * (h : ℤ))

/-- DFT of the `q`-step uniform kernel `μ_{q,H}`. -/
def stepKernelHat (R q H : ℕ) (ξ : ℕ) : ℂ :=
  (((H : ℝ)⁻¹ : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H, eC (((ξ : ℝ) * (((q * h : ℕ) : ℝ))) / (R : ℝ))

/-- Convolution factorization: `dftR R [1 - qH, Z] (boxAvg q H g) ξ = dftR R [1, Z] g ξ * stepKernelHat R q H ξ`. -/
lemma dftR_boxAvg_eq {R Z q H : ℕ} (g : ℤ → ℂ)
    (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → g n = 0) (ξ : ℕ) :
    dftR R (Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ)) (boxAvg q H g) ξ =
      dftR R (Finset.Icc (1 : ℤ) (Z : ℤ)) g ξ * stepKernelHat R q H ξ := by
  let S_A := Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ)
  let I_Z := Finset.Icc (1 : ℤ) (Z : ℤ)
  unfold dftR boxAvg stepKernelHat
  have hSwap :
      ∑ n ∈ S_A,
          ((((H : ℝ)⁻¹ : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H, g (n + (q : ℤ) * (h : ℤ))) *
            eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) =
      (((H : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ h ∈ Finset.Icc 1 H,
          ∑ n ∈ S_A, g (n + (q : ℤ) * (h : ℤ)) * eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) := by
    calc
      ∑ n ∈ S_A,
          ((((H : ℝ)⁻¹ : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H, g (n + (q : ℤ) * (h : ℤ))) *
            eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ)))
          = ∑ n ∈ S_A, (((H : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ h ∈ Finset.Icc 1 H,
                g (n + (q : ℤ) * (h : ℤ)) * eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [mul_assoc, Finset.sum_mul]
      _ = (((H : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ n ∈ S_A, ∑ h ∈ Finset.Icc 1 H,
              g (n + (q : ℤ) * (h : ℤ)) * eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) := by
            rw [← Finset.mul_sum]
      _ = (((H : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ h ∈ Finset.Icc 1 H,
              ∑ n ∈ S_A, g (n + (q : ℤ) * (h : ℤ)) * eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) := by
            rw [Finset.sum_comm]
  rw [hSwap]
  have hInner (h : ℕ) (hh : h ∈ Finset.Icc 1 H) :
      ∑ n ∈ S_A, g (n + (q : ℤ) * (h : ℤ)) * eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) =
        (∑ m ∈ I_Z, g m * eC (-(((ξ : ℝ) * (m : ℝ)) / (R : ℝ)))) *
          eC (((ξ : ℝ) * (((q * h : ℕ) : ℝ))) / (R : ℝ)) := by
    rcases Finset.mem_Icc.mp hh with ⟨hh1, hhH⟩
    have hImgEq :
        ∑ m ∈ I_Z, g m * eC (-(((ξ : ℝ) * ((m - (q : ℤ) * (h : ℤ) : ℤ) : ℝ)) / (R : ℝ))) =
        ∑ n ∈ I_Z.image (fun m => m - (q : ℤ) * (h : ℤ)),
          g (n + (q : ℤ) * (h : ℤ)) * eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) := by
      rw [Finset.sum_image (fun a _ b _ hab => sub_left_inj.mp hab)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [sub_add_cancel]
    have hSub : I_Z.image (fun m => m - (q : ℤ) * (h : ℤ)) ⊆ S_A := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmZ⟩
      have hqh : (q : ℤ) * (h : ℤ) ≤ (q : ℤ) * (H : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hhH) (Nat.cast_nonneg q)
      have hqh0 : (0 : ℤ) ≤ (q : ℤ) * (h : ℤ) := by positivity
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hZero :
        ∑ n ∈ S_A, g (n + (q : ℤ) * (h : ℤ)) * eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) =
        ∑ n ∈ I_Z.image (fun m => m - (q : ℤ) * (h : ℤ)),
          g (n + (q : ℤ) * (h : ℤ)) * eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) := by
      refine (Finset.sum_subset hSub fun n _ hnNot => ?_).symm
      have hNotIZ : n + (q : ℤ) * (h : ℤ) ∉ I_Z := fun hMem =>
        hnNot (Finset.mem_image.mpr ⟨n + (q : ℤ) * (h : ℤ), hMem, add_sub_cancel_right _ _⟩)
      rw [hSupp _ hNotIZ, zero_mul]
    rw [hZero, ← hImgEq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc, ← eC_add]
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl hInner, ← Finset.mul_sum]
  ring

/-- Exact `L²` mass of `stepKernelHat` on `Finset.range R`: `∑_{ξ < R} ‖F_μ(ξ)‖² = R / H`. -/
lemma sum_sq_norm_stepKernelHat {R q H : ℕ} (hR : 1 ≤ R) (hq : 1 ≤ q) (hH : 1 ≤ H)
    (hqHR : q * H < R) :
    ∑ ξ ∈ Finset.range R, ‖stepKernelHat R q H ξ‖ ^ 2 = (R : ℝ) / (H : ℝ) := by
  let φ : ℕ → ℤ := fun h => -((q : ℤ) * (h : ℤ))
  have hInj : Function.Injective φ := by
    intro a b hab
    dsimp [φ] at hab
    have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have h1 : (q : ℤ) * (a : ℤ) = (q : ℤ) * (b : ℤ) := by linarith
    exact_mod_cast mul_left_cancel₀ hqZ h1
  let S_μ : Finset ℤ := (Finset.Icc 1 H).image φ
  have hSub : S_μ ⊆ Finset.Icc (-((q : ℤ) * (H : ℤ))) (-((q : ℤ) * (H : ℤ)) + (R : ℤ) - 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨h, hh, rfl⟩
    rcases Finset.mem_Icc.mp hh with ⟨hh1, hhH⟩
    have hqhLe : (q : ℤ) * (h : ℤ) ≤ (q : ℤ) * (H : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hhH) (Nat.cast_nonneg q)
    have hqhPos : (1 : ℤ) ≤ (q : ℤ) * (h : ℤ) := by
      have h1 : (1 : ℤ) * 1 ≤ (q : ℤ) * (h : ℤ) :=
        mul_le_mul (by exact_mod_cast hq) (by exact_mod_cast hh1) zero_le_one (Nat.cast_nonneg q)
      linarith
    have hRgt : (q : ℤ) * (H : ℤ) < (R : ℤ) := by exact_mod_cast hqHR
    dsimp [φ]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hHatEq : ∀ ξ : ℕ, stepKernelHat R q H ξ = dftR R S_μ (fun _ => (((H : ℝ)⁻¹ : ℝ) : ℂ)) ξ := by
    intro ξ
    unfold stepKernelHat dftR
    rw [Finset.sum_image (fun a _ b _ hab => hInj hab), Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    congr 2
    dsimp [φ]
    push_cast
    ring
  simp_rw [hHatEq]
  rw [dftR_parseval hR hSub]
  have hCard : S_μ.card = H := by
    rw [Finset.card_image_of_injective _ hInj, Nat.card_Icc]
    omega
  have hHPos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  simp only [Finset.sum_const, nsmul_eq_mul, hCard, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hHPos.le)]
  field_simp [hHPos.ne']

/-- Exact Parseval identity for `boxAvg` over `S_A = [1 - qH, Z]` with period `R = 2(Z + qH) + 1`. -/
lemma sum_sq_norm_boxAvg_eq {Z q H : ℕ} (g : ℤ → ℂ)
    (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → g n = 0) :
    let R := 2 * (Z + q * H) + 1
    let S_A := Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ)
    ∑ n ∈ S_A, ‖boxAvg q H g n‖ ^ 2 =
      (R : ℝ)⁻¹ * ∑ ξ ∈ Finset.range R,
        ‖dftR R (Finset.Icc (1 : ℤ) (Z : ℤ)) g ξ‖ ^ 2 * ‖stepKernelHat R q H ξ‖ ^ 2 := by
  intro R S_A
  have hR1 : 1 ≤ R := by dsimp [R]; omega
  have hRPos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hSub : S_A ⊆ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (1 - (q : ℤ) * (H : ℤ) + (R : ℤ) - 1) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hlo, hhi⟩
    have hEnd : (Z : ℤ) ≤ 1 - (q : ℤ) * (H : ℤ) + (R : ℤ) - 1 := by
      dsimp [R]; nlinarith
    exact Finset.mem_Icc.mpr ⟨hlo, hhi.trans hEnd⟩
  have hP := dftR_parseval hR1 hSub (boxAvg q H g)
  have hRewrite :
      ∑ ξ ∈ Finset.range R, ‖dftR R S_A (boxAvg q H g) ξ‖ ^ 2 =
        ∑ ξ ∈ Finset.range R,
          ‖dftR R (Finset.Icc (1 : ℤ) (Z : ℤ)) g ξ‖ ^ 2 * ‖stepKernelHat R q H ξ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [dftR_boxAvg_eq g hSupp ξ, norm_mul, mul_pow]
  rw [hRewrite] at hP
  calc
    ∑ n ∈ S_A, ‖boxAvg q H g n‖ ^ 2
        = (R : ℝ)⁻¹ * ((R : ℝ) * ∑ n ∈ S_A, ‖boxAvg q H g n‖ ^ 2) := by
          field_simp [hRPos.ne']
    _ = (R : ℝ)⁻¹ * ∑ ξ ∈ Finset.range R,
          ‖dftR R (Finset.Icc (1 : ℤ) (Z : ℤ)) g ξ‖ ^ 2 * ‖stepKernelHat R q H ξ‖ ^ 2 := by
          rw [hP]

/-- Direct Fourier exit (Astra `0951Z` Thm 1): global Fourier bound `≤ η Z` controls the full
`L²` average of `boxAvg q H g` by `η² Z / H`. -/
theorem boxAvg_l2_le_of_fourier_bound {Z q H : ℕ} {η : ℝ}
    (hZ : 1 ≤ Z) (hq : 1 ≤ q) (hH : 1 ≤ H)
    {g : ℤ → ℂ} (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → g n = 0)
    (hF : ∀ α : ℝ, ‖∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), g n * eC (α * (n : ℝ))‖ ≤ η * (Z : ℝ)) :
    (Z : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ), ‖boxAvg q H g n‖ ^ 2 ≤
      η ^ 2 * (Z : ℝ) / (H : ℝ) := by
  let R := 2 * (Z + q * H) + 1
  have hR1 : 1 ≤ R := by dsimp [R]; omega
  have hRPos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hZPos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have hqHR : q * H < R := by dsimp [R]; omega
  rw [sum_sq_norm_boxAvg_eq g hSupp]
  have hDftLe : ∀ ξ ∈ Finset.range R,
      ‖dftR R (Finset.Icc (1 : ℤ) (Z : ℤ)) g ξ‖ ^ 2 ≤ (η * (Z : ℝ)) ^ 2 := by
    intro ξ _
    have hEq : dftR R (Finset.Icc (1 : ℤ) (Z : ℤ)) g ξ =
        ∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), g n * eC ((-(ξ : ℝ) / (R : ℝ)) * (n : ℝ)) := by
      unfold dftR
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 2; ring
    rw [hEq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hF (-(ξ : ℝ) / (R : ℝ))) 2
  have hSumLe :
      ∑ ξ ∈ Finset.range R,
          ‖dftR R (Finset.Icc (1 : ℤ) (Z : ℤ)) g ξ‖ ^ 2 * ‖stepKernelHat R q H ξ‖ ^ 2 ≤
        (η * (Z : ℝ)) ^ 2 * ((R : ℝ) / (H : ℝ)) := by
    calc
      ∑ ξ ∈ Finset.range R,
          ‖dftR R (Finset.Icc (1 : ℤ) (Z : ℤ)) g ξ‖ ^ 2 * ‖stepKernelHat R q H ξ‖ ^ 2
          ≤ ∑ ξ ∈ Finset.range R, (η * (Z : ℝ)) ^ 2 * ‖stepKernelHat R q H ξ‖ ^ 2 :=
            Finset.sum_le_sum fun ξ hξ =>
              mul_le_mul_of_nonneg_right (hDftLe ξ hξ) (sq_nonneg _)
      _ = (η * (Z : ℝ)) ^ 2 * ∑ ξ ∈ Finset.range R, ‖stepKernelHat R q H ξ‖ ^ 2 := by
            rw [← Finset.mul_sum]
      _ = (η * (Z : ℝ)) ^ 2 * ((R : ℝ) / (H : ℝ)) := by
            rw [sum_sq_norm_stepKernelHat hR1 hq hH hqHR]
  calc
    (Z : ℝ)⁻¹ * ((R : ℝ)⁻¹ * ∑ ξ ∈ Finset.range R,
        ‖dftR R (Finset.Icc (1 : ℤ) (Z : ℤ)) g ξ‖ ^ 2 * ‖stepKernelHat R q H ξ‖ ^ 2)
        ≤ (Z : ℝ)⁻¹ * ((R : ℝ)⁻¹ * ((η * (Z : ℝ)) ^ 2 * ((R : ℝ) / (H : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hSumLe (inv_nonneg.mpr hRPos.le))
            (inv_nonneg.mpr hZPos.le)
    _ = η ^ 2 * (Z : ℝ) / (H : ℝ) := by
          field_simp [hZPos.ne', hRPos.ne']

/-- Corollary restricting the box-average `L²` bound to `n ∈ [1, Z]`. -/
theorem boxAvg_Icc_l2_le_of_fourier_bound {Z q H : ℕ} {η : ℝ}
    (hZ : 1 ≤ Z) (hq : 1 ≤ q) (hH : 1 ≤ H)
    {g : ℤ → ℂ} (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → g n = 0)
    (hF : ∀ α : ℝ, ‖∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), g n * eC (α * (n : ℝ))‖ ≤ η * (Z : ℝ)) :
    (Z : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ‖boxAvg q H g n‖ ^ 2 ≤
      η ^ 2 * (Z : ℝ) / (H : ℝ) := by
  have hSub : Finset.Icc (1 : ℤ) (Z : ℤ) ⊆ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
    have hqh0 : (0 : ℤ) ≤ (q : ℤ) * (H : ℤ) := by positivity
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  have hLe : ∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ‖boxAvg q H g n‖ ^ 2 ≤
      ∑ n ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ), ‖boxAvg q H g n‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hLe (inv_nonneg.mpr (Nat.cast_nonneg Z))).trans
    (boxAvg_l2_le_of_fourier_bound hZ hq hH hSupp hF)

/-- Linear-phase-shifted version (`g_γ(n) = g(n) e(γ n)`): uniform over all `γ : ℝ`. -/
theorem phase_shifted_boxAvg_l2_le_of_fourier_bound {Z q H : ℕ} {η : ℝ}
    (hZ : 1 ≤ Z) (hq : 1 ≤ q) (hH : 1 ≤ H) (γ : ℝ)
    {g : ℤ → ℂ} (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → g n = 0)
    (hF : ∀ α : ℝ, ‖∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), g n * eC (α * (n : ℝ))‖ ≤ η * (Z : ℝ)) :
    (Z : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ),
          ‖boxAvg q H (fun m => g m * eC (γ * (m : ℝ))) n‖ ^ 2 ≤
      η ^ 2 * (Z : ℝ) / (H : ℝ) := by
  refine boxAvg_l2_le_of_fourier_bound hZ hq hH ?_ ?_
  · intro n hn; rw [hSupp n hn, zero_mul]
  · intro α
    have hEq :
        ∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), (g n * eC (γ * (n : ℝ))) * eC (α * (n : ℝ)) =
          ∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), g n * eC ((γ + α) * (n : ℝ)) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_assoc, ← eC_add]
      congr 2; ring
    rw [hEq]
    exact hF (γ + α)

/-- Exact identity equating the `q`-step difference average (Astra `0951Z` Eq. (3)) with the
nonnegative real `L²` norm of `boxAvg q H g`. -/
lemma step_diff_avg_eq_boxAvg_l2 {Z q H : ℕ} {g : ℤ → ℂ}
    (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → g n = 0) :
    (((Z : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
          g m * ((((H : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
            ∑ h ∈ Finset.Icc 1 H, ∑ h' ∈ Finset.Icc 1 H,
              star (g (m + (q : ℤ) * ((h' : ℤ) - (h : ℤ)))) =
      (((Z : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ), ‖boxAvg q H g n‖ ^ 2 : ℝ) : ℂ) := by
  let S_A := Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ)
  let I_Z := Finset.Icc (1 : ℤ) (Z : ℤ)
  have hRHS :
      (((Z : ℝ)⁻¹ * ∑ n ∈ S_A, ‖boxAvg q H g n‖ ^ 2 : ℝ) : ℂ) =
        (((Z : ℝ)⁻¹ : ℝ) : ℂ) * ((((H : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc 1 H, ∑ h' ∈ Finset.Icc 1 H,
            ∑ n ∈ S_A, g (n + (q : ℤ) * (h : ℤ)) * star (g (n + (q : ℤ) * (h' : ℤ))) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    have hTerm : ∀ n ∈ S_A,
        ((‖boxAvg q H g n‖ ^ 2 : ℝ) : ℂ) =
          ((((H : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
            ∑ h ∈ Finset.Icc 1 H, ∑ h' ∈ Finset.Icc 1 H,
              g (n + (q : ℤ) * (h : ℤ)) * star (g (n + (q : ℤ) * (h' : ℤ))) := by
      intro n _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
      unfold boxAvg
      rw [star_mul, star_sum]
      have hInvS : star ((((H : ℝ)⁻¹ : ℝ) : ℂ)) = (((H : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      rw [hInvS]
      have hSqInv : ((((H : ℝ)⁻¹ : ℝ) : ℂ)) * ((((H : ℝ)⁻¹ : ℝ) : ℂ)) =
          ((((H : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, inv_pow]
      calc
        ((((H : ℝ)⁻¹ : ℝ) : ℂ) * ∑ h ∈ Finset.Icc 1 H, g (n + (q : ℤ) * (h : ℤ))) *
            ((∑ h' ∈ Finset.Icc 1 H, star (g (n + (q : ℤ) * (h' : ℤ)))) * (((H : ℝ)⁻¹ : ℝ) : ℂ))
            = (((((H : ℝ)⁻¹ : ℝ) : ℂ)) * ((((H : ℝ)⁻¹ : ℝ) : ℂ))) *
                ((∑ h ∈ Finset.Icc 1 H, g (n + (q : ℤ) * (h : ℤ))) *
                  (∑ h' ∈ Finset.Icc 1 H, star (g (n + (q : ℤ) * (h' : ℤ))))) := by ring
        _ = ((((H : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
              ∑ h ∈ Finset.Icc 1 H, ∑ h' ∈ Finset.Icc 1 H,
                g (n + (q : ℤ) * (h : ℤ)) * star (g (n + (q : ℤ) * (h' : ℤ))) := by
              rw [hSqInv]
              congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun h _ => ?_
              rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hTerm, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    exact Finset.sum_comm
  rw [hRHS]
  have hShift (h : ℕ) (hh : h ∈ Finset.Icc 1 H) (h' : ℕ) :
      ∑ n ∈ S_A, g (n + (q : ℤ) * (h : ℤ)) * star (g (n + (q : ℤ) * (h' : ℤ))) =
        ∑ m ∈ I_Z, g m * star (g (m + (q : ℤ) * ((h' : ℤ) - (h : ℤ)))) := by
    rcases Finset.mem_Icc.mp hh with ⟨hh1, hhH⟩
    have hImg :
        ∑ m ∈ I_Z, g m * star (g (m + (q : ℤ) * ((h' : ℤ) - (h : ℤ)))) =
        ∑ n ∈ I_Z.image (fun m => m - (q : ℤ) * (h : ℤ)),
          g (n + (q : ℤ) * (h : ℤ)) * star (g (n + (q : ℤ) * (h' : ℤ))) := by
      rw [Finset.sum_image (fun a _ b _ hab => sub_left_inj.mp hab)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [sub_add_cancel]
      congr 2; ring
    have hSub : I_Z.image (fun m => m - (q : ℤ) * (h : ℤ)) ⊆ S_A := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmZ⟩
      have hqh : (q : ℤ) * (h : ℤ) ≤ (q : ℤ) * (H : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hhH) (Nat.cast_nonneg q)
      have hqh0 : (0 : ℤ) ≤ (q : ℤ) * (h : ℤ) := by positivity
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [hImg]
    refine (Finset.sum_subset hSub fun n _ hnNot => ?_).symm
    have hNotIZ : n + (q : ℤ) * (h : ℤ) ∉ I_Z := fun hMem =>
      hnNot (Finset.mem_image.mpr ⟨n + (q : ℤ) * (h : ℤ), hMem, add_sub_cancel_right _ _⟩)
    rw [hSupp _ hNotIZ, zero_mul]
  have hInnerEq :
      ∑ h ∈ Finset.Icc 1 H, ∑ h' ∈ Finset.Icc 1 H,
          ∑ n ∈ S_A, g (n + (q : ℤ) * (h : ℤ)) * star (g (n + (q : ℤ) * (h' : ℤ))) =
      ∑ m ∈ I_Z, ∑ h ∈ Finset.Icc 1 H, ∑ h' ∈ Finset.Icc 1 H,
          g m * star (g (m + (q : ℤ) * ((h' : ℤ) - (h : ℤ)))) := by
    calc
      ∑ h ∈ Finset.Icc 1 H, ∑ h' ∈ Finset.Icc 1 H,
          ∑ n ∈ S_A, g (n + (q : ℤ) * (h : ℤ)) * star (g (n + (q : ℤ) * (h' : ℤ)))
          = ∑ h ∈ Finset.Icc 1 H, ∑ h' ∈ Finset.Icc 1 H,
              ∑ m ∈ I_Z, g m * star (g (m + (q : ℤ) * ((h' : ℤ) - (h : ℤ)))) := by
            refine Finset.sum_congr rfl fun h hh => Finset.sum_congr rfl fun h' _ => hShift h hh h'
      _ = ∑ h ∈ Finset.Icc 1 H, ∑ m ∈ I_Z, ∑ h' ∈ Finset.Icc 1 H,
            g m * star (g (m + (q : ℤ) * ((h' : ℤ) - (h : ℤ)))) := by
            refine Finset.sum_congr rfl fun h _ => Finset.sum_comm
      _ = ∑ m ∈ I_Z, ∑ h ∈ Finset.Icc 1 H, ∑ h' ∈ Finset.Icc 1 H,
            g m * star (g (m + (q : ℤ) * ((h' : ℤ) - (h : ℤ)))) := Finset.sum_comm
  rw [hInnerEq, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_assoc, mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]

/-- Norm bound for the `q`-step difference average directly from the global Fourier bound. -/
theorem step_diff_avg_le_of_fourier_bound {Z q H : ℕ} {η : ℝ}
    (hZ : 1 ≤ Z) (hq : 1 ≤ q) (hH : 1 ≤ H)
    {g : ℤ → ℂ} (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → g n = 0)
    (hF : ∀ α : ℝ, ‖∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), g n * eC (α * (n : ℝ))‖ ≤ η * (Z : ℝ)) :
    ‖(((Z : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
          g m * ((((H : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
            ∑ h ∈ Finset.Icc 1 H, ∑ h' ∈ Finset.Icc 1 H,
              star (g (m + (q : ℤ) * ((h' : ℤ) - (h : ℤ))))‖ ≤
      η ^ 2 * (Z : ℝ) / (H : ℝ) := by
  rw [step_diff_avg_eq_boxAvg_l2 hSupp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg Z))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  exact boxAvg_l2_le_of_fourier_bound hZ hq hH hSupp hF

/-- Constructive finite-frequency witness (contrapositive of `phase_shifted_boxAvg_l2_le_of_fourier_bound`,
zero constant loss): a box-average `L²` lower bound `≥ c` yields an explicit `α : ℝ` with
`‖∑_{n ∈ [1, Z]} g(n) e(α n)‖ ≥ √(c Z H)`. -/
theorem exists_large_fourier_of_boxAvg_lower {Z q H : ℕ} {c : ℝ}
    (hZ : 1 ≤ Z) (hq : 1 ≤ q) (hH : 1 ≤ H) (γ : ℝ)
    {g : ℤ → ℂ} (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → g n = 0)
    (hLo : c ≤ (Z : ℝ)⁻¹ *
      ∑ n ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ),
        ‖boxAvg q H (fun m => g m * eC (γ * (m : ℝ))) n‖ ^ 2) :
    ∃ α : ℝ, Real.sqrt (c * (Z : ℝ) * (H : ℝ)) ≤
      ‖∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), g n * eC (α * (n : ℝ))‖ := by
  let R := 2 * (Z + q * H) + 1
  have hR1 : 1 ≤ R := by dsimp [R]; omega
  have hRPos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hZPos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have hHPos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hqHR : q * H < R := by dsimp [R]; omega
  let gγ : ℤ → ℂ := fun m => g m * eC (γ * (m : ℝ))
  have hSuppγ : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → gγ n = 0 := fun n hn => by
    dsimp [gγ]; rw [hSupp n hn, zero_mul]
  have hRne : (Finset.range R).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  let Mmax : ℝ := (Finset.range R).sup' hRne
    (fun ξ => ‖dftR R (Finset.Icc (1 : ℤ) (Z : ℤ)) gγ ξ‖ ^ 2)
  obtain ⟨ξ₀, _hξ₀Mem, hξ₀Eq⟩ := Finset.exists_mem_eq_sup' hRne
    (fun ξ => ‖dftR R (Finset.Icc (1 : ℤ) (Z : ℤ)) gγ ξ‖ ^ 2)
  have hUpper :
      ∑ n ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ), ‖boxAvg q H gγ n‖ ^ 2 ≤
        Mmax / (H : ℝ) := by
    rw [sum_sq_norm_boxAvg_eq gγ hSuppγ]
    have hS :
        ∑ ξ ∈ Finset.range R,
            ‖dftR R (Finset.Icc (1 : ℤ) (Z : ℤ)) gγ ξ‖ ^ 2 * ‖stepKernelHat R q H ξ‖ ^ 2 ≤
          Mmax * ((R : ℝ) / (H : ℝ)) := by
      calc
        ∑ ξ ∈ Finset.range R,
            ‖dftR R (Finset.Icc (1 : ℤ) (Z : ℤ)) gγ ξ‖ ^ 2 * ‖stepKernelHat R q H ξ‖ ^ 2
            ≤ ∑ ξ ∈ Finset.range R, Mmax * ‖stepKernelHat R q H ξ‖ ^ 2 :=
              Finset.sum_le_sum fun ξ hξ =>
                mul_le_mul_of_nonneg_right
                  (Finset.le_sup' (f := fun ξ => ‖dftR R (Finset.Icc (1 : ℤ) (Z : ℤ)) gγ ξ‖ ^ 2) hξ)
                  (sq_nonneg _)
        _ = Mmax * ∑ ξ ∈ Finset.range R, ‖stepKernelHat R q H ξ‖ ^ 2 := by rw [← Finset.mul_sum]
        _ = Mmax * ((R : ℝ) / (H : ℝ)) := by rw [sum_sq_norm_stepKernelHat hR1 hq hH hqHR]
    calc
      (R : ℝ)⁻¹ * ∑ ξ ∈ Finset.range R,
          ‖dftR R (Finset.Icc (1 : ℤ) (Z : ℤ)) gγ ξ‖ ^ 2 * ‖stepKernelHat R q H ξ‖ ^ 2
          ≤ (R : ℝ)⁻¹ * (Mmax * ((R : ℝ) / (H : ℝ))) :=
            mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hRPos.le)
      _ = Mmax / (H : ℝ) := by field_simp [hRPos.ne']
  have hSqLo : c * (Z : ℝ) * (H : ℝ) ≤ ‖dftR R (Finset.Icc (1 : ℤ) (Z : ℤ)) gγ ξ₀‖ ^ 2 := by
    have h1 : c * (Z : ℝ) ≤ Mmax / (H : ℝ) := by
      have hMulZ := mul_le_mul_of_nonneg_right hLo hZPos.le
      have hCancel : (Z : ℝ)⁻¹ *
          (∑ n ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ), ‖boxAvg q H gγ n‖ ^ 2) * (Z : ℝ) =
          ∑ n ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ), ‖boxAvg q H gγ n‖ ^ 2 := by
        field_simp [hZPos.ne']
      rw [hCancel] at hMulZ
      exact hMulZ.trans hUpper
    have h2 := mul_le_mul_of_nonneg_right h1 hHPos.le
    rw [div_mul_cancel₀ _ hHPos.ne'] at h2
    exact h2.trans_eq hξ₀Eq
  refine ⟨γ - (ξ₀ : ℝ) / (R : ℝ), ?_⟩
  have hDftRewrite : dftR R (Finset.Icc (1 : ℤ) (Z : ℤ)) gγ ξ₀ =
      ∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), g n * eC ((γ - (ξ₀ : ℝ) / (R : ℝ)) * (n : ℝ)) := by
    unfold dftR
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [gγ]
    rw [mul_assoc, ← eC_add]
    congr 2; ring
  rw [← hDftRewrite]
  have hSqrt := Real.sqrt_le_sqrt hSqLo
  rwa [Real.sqrt_sq (norm_nonneg _)] at hSqrt

/-- Same constructive witness taking the `L²` lower bound on `[1, Z]` directly. -/
theorem exists_large_fourier_of_boxAvg_Icc_lower {Z q H : ℕ} {c : ℝ}
    (hZ : 1 ≤ Z) (hq : 1 ≤ q) (hH : 1 ≤ H) (γ : ℝ)
    {g : ℤ → ℂ} (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → g n = 0)
    (hLo : c ≤ (Z : ℝ)⁻¹ *
      ∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
        ‖boxAvg q H (fun m => g m * eC (γ * (m : ℝ))) n‖ ^ 2) :
    ∃ α : ℝ, Real.sqrt (c * (Z : ℝ) * (H : ℝ)) ≤
      ‖∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), g n * eC (α * (n : ℝ))‖ := by
  have hSub : Finset.Icc (1 : ℤ) (Z : ℤ) ⊆ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
    have hqh0 : (0 : ℤ) ≤ (q : ℤ) * (H : ℤ) := by positivity
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  have hLe : ∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ),
        ‖boxAvg q H (fun m => g m * eC (γ * (m : ℝ))) n‖ ^ 2 ≤
      ∑ n ∈ Finset.Icc (1 - (q : ℤ) * (H : ℤ)) (Z : ℤ),
        ‖boxAvg q H (fun m => g m * eC (γ * (m : ℝ))) n‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => sq_nonneg _)
  exact exists_large_fourier_of_boxAvg_lower hZ hq hH γ hSupp
    (hLo.trans (mul_le_mul_of_nonneg_left hLe (inv_nonneg.mpr (Nat.cast_nonneg Z))))

/-! ### 4. Zero-`log M`-Loss Global-Fourier to Subinterval & AP Adapter (Astra `0825Z`) -/

/-- `r`-window smoothed indicator of `[a, b]` on `ℤ`: `(1/r) ∑_{j < r} 1_{[a, b]}(n - j)`. -/
def smoothInd (a b r : ℕ) (n : ℤ) : ℝ :=
  (r : ℝ)⁻¹ * ∑ j ∈ Finset.range r,
    if (a : ℤ) ≤ n - (j : ℤ) ∧ n - (j : ℤ) ≤ (b : ℤ) then (1 : ℝ) else 0

lemma smoothInd_nonneg (a b r : ℕ) (n : ℤ) : 0 ≤ smoothInd a b r n := by
  unfold smoothInd
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg r)) (Finset.sum_nonneg fun _ _ => ?_)
  split_ifs <;> norm_num

lemma smoothInd_le_one {a b r : ℕ} (hr : 1 ≤ r) (n : ℤ) : smoothInd a b r n ≤ 1 := by
  unfold smoothInd
  have hrPos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  calc
    (r : ℝ)⁻¹ * ∑ j ∈ Finset.range r,
        (if (a : ℤ) ≤ n - (j : ℤ) ∧ n - (j : ℤ) ≤ (b : ℤ) then (1 : ℝ) else 0)
        ≤ (r : ℝ)⁻¹ * ∑ _j ∈ Finset.range r, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => ?_) (inv_nonneg.mpr hrPos.le)
          split_ifs <;> norm_num
    _ = 1 := by simp [inv_mul_cancel₀ hrPos.ne']

/-- Exact `ℓ¹` boundary discrepancy between `1_{[a,b]}` and `smoothInd a b r` on `[1, M]`. -/
lemma sum_abs_ind_sub_smoothInd_le {M a b r : ℕ} (hr : 1 ≤ r) :
    ∑ n ∈ Finset.Icc (1 : ℤ) (M : ℤ),
      |(if (a : ℤ) ≤ n ∧ n ≤ (b : ℤ) then (1 : ℝ) else 0) - smoothInd a b r n| ≤
      2 * (r : ℝ) := by
  let I_M := Finset.Icc (1 : ℤ) (M : ℤ)
  let B := I_M.filter (fun n =>
    (if (a : ℤ) ≤ n ∧ n ≤ (b : ℤ) then (1 : ℝ) else 0) ≠ smoothInd a b r n)
  let L := Finset.Icc (a : ℤ) ((a : ℤ) + (r : ℤ) - 1)
  let U := Finset.Icc ((b : ℤ) + 1) ((b : ℤ) + (r : ℤ))
  have hrPos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hSub : B ⊆ L ∪ U := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨_, hNe⟩
    rw [Finset.mem_union]
    by_cases hInL : (a : ℤ) ≤ n ∧ n ≤ (a : ℤ) + (r : ℤ) - 1
    · exact Or.inl (Finset.mem_Icc.mpr hInL)
    · by_cases hInU : (b : ℤ) + 1 ≤ n ∧ n ≤ (b : ℤ) + (r : ℤ)
      · exact Or.inr (Finset.mem_Icc.mpr hInU)
      · exfalso
        apply hNe
        by_cases hlt : n < (a : ℤ)
        · have hNot1 : ¬ ((a : ℤ) ≤ n ∧ n ≤ (b : ℤ)) := by omega
          simp only [eq_false hNot1, ↓reduceIte]
          unfold smoothInd
          have hZ : ∀ j ∈ Finset.range r,
              (if (a : ℤ) ≤ n - (j : ℤ) ∧ n - (j : ℤ) ≤ (b : ℤ) then (1 : ℝ) else 0) = 0 := by
            intro j _
            have hNotj : ¬ ((a : ℤ) ≤ n - (j : ℤ) ∧ n - (j : ℤ) ≤ (b : ℤ)) := by omega
            simp only [eq_false hNotj, ↓reduceIte]
          rw [Finset.sum_congr rfl hZ, Finset.sum_const_zero, mul_zero]
        · by_cases hgt : (b : ℤ) + (r : ℤ) < n
          · have hNot2 : ¬ ((a : ℤ) ≤ n ∧ n ≤ (b : ℤ)) := by omega
            simp only [eq_false hNot2, ↓reduceIte]
            unfold smoothInd
            have hZ : ∀ j ∈ Finset.range r,
                (if (a : ℤ) ≤ n - (j : ℤ) ∧ n - (j : ℤ) ≤ (b : ℤ) then (1 : ℝ) else 0) = 0 := by
              intro j hj
              have hjr : (j : ℤ) < (r : ℤ) := by exact_mod_cast Finset.mem_range.mp hj
              have hNotj : ¬ ((a : ℤ) ≤ n - (j : ℤ) ∧ n - (j : ℤ) ≤ (b : ℤ)) := by omega
              simp only [eq_false hNotj, ↓reduceIte]
            rw [Finset.sum_congr rfl hZ, Finset.sum_const_zero, mul_zero]
          · have hIn : (a : ℤ) ≤ n ∧ n ≤ (b : ℤ) := by omega
            have hGe : (a : ℤ) + (r : ℤ) ≤ n := by omega
            simp only [eq_true hIn, ↓reduceIte]
            unfold smoothInd
            have hOne : ∀ j ∈ Finset.range r,
                (if (a : ℤ) ≤ n - (j : ℤ) ∧ n - (j : ℤ) ≤ (b : ℤ) then (1 : ℝ) else 0) = 1 := by
              intro j hj
              have hjr : (j : ℤ) < (r : ℤ) := by exact_mod_cast Finset.mem_range.mp hj
              have hInj : (a : ℤ) ≤ n - (j : ℤ) ∧ n - (j : ℤ) ≤ (b : ℤ) := by omega
              simp only [eq_true hInj, ↓reduceIte]
            rw [Finset.sum_congr rfl hOne, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              mul_one, inv_mul_cancel₀ hrPos.ne']
  have hCardL : L.card ≤ r := by dsimp [L]; rw [Int.card_Icc]; omega
  have hCardU : U.card ≤ r := by dsimp [U]; rw [Int.card_Icc]; omega
  have hCardB : B.card ≤ 2 * r := by
    calc
      B.card ≤ (L ∪ U).card := Finset.card_le_card hSub
      _ ≤ L.card + U.card := Finset.card_union_le L U
      _ ≤ r + r := Nat.add_le_add hCardL hCardU
      _ = 2 * r := by omega
  have hEq :
      ∑ n ∈ I_M, |(if (a : ℤ) ≤ n ∧ n ≤ (b : ℤ) then (1 : ℝ) else 0) - smoothInd a b r n| =
        ∑ n ∈ B, |(if (a : ℤ) ≤ n ∧ n ≤ (b : ℤ) then (1 : ℝ) else 0) - smoothInd a b r n| := by
    dsimp [B]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : (if (a : ℤ) ≤ n ∧ n ≤ (b : ℤ) then (1 : ℝ) else 0) = smoothInd a b r n
    · simp [h]
    · simp [h]
  rw [hEq]
  calc
    ∑ n ∈ B, |(if (a : ℤ) ≤ n ∧ n ≤ (b : ℤ) then (1 : ℝ) else 0) - smoothInd a b r n|
        ≤ ∑ _n ∈ B, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hs0 := smoothInd_nonneg a b r n
          have hs1 := smoothInd_le_one (a := a) (b := b) hr n
          rw [abs_le]
          split_ifs <;> constructor <;> linarith
    _ = (B.card : ℝ) := by simp
    _ ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast hCardB
    _ = 2 * (r : ℝ) := by push_cast; ring

/-- DFT factorization of `smoothInd a b r` on `S_R = [1, 2M]` with period `R = 2M + 1`. -/
lemma dftR_smoothInd_eq {M a b r : ℕ} (ha : 1 ≤ a) (hb : b ≤ M) (hrM : r ≤ M)
    (ξ : ℕ) :
    let R := 2 * M + 1
    let S_R := Finset.Icc (1 : ℤ) ((2 * M : ℕ) : ℤ)
    dftR R S_R (fun n => (smoothInd a b r n : ℂ)) ξ =
      dftR R (Finset.Icc (a : ℤ) (b : ℤ)) (fun _ => (1 : ℂ)) ξ *
        dftR R (Finset.Icc (0 : ℤ) ((r : ℤ) - 1)) (fun _ => (((r : ℝ)⁻¹ : ℝ) : ℂ)) ξ := by
  intro R S_R
  let I_ab := Finset.Icc (a : ℤ) (b : ℤ)
  unfold dftR smoothInd
  have hLHS :
      ∑ n ∈ S_R,
          (((r : ℝ)⁻¹ * ∑ j ∈ Finset.range r,
              if (a : ℤ) ≤ n - (j : ℤ) ∧ n - (j : ℤ) ≤ (b : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ) *
            eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) =
      (((r : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ j ∈ Finset.range r,
          ∑ n ∈ S_R,
            (if (a : ℤ) ≤ n - (j : ℤ) ∧ n - (j : ℤ) ≤ (b : ℤ) then (1 : ℂ) else 0) *
              eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) := by
    calc
      ∑ n ∈ S_R,
          (((r : ℝ)⁻¹ * ∑ j ∈ Finset.range r,
              if (a : ℤ) ≤ n - (j : ℤ) ∧ n - (j : ℤ) ≤ (b : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ) *
            eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ)))
          = ∑ n ∈ S_R, (((r : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ j ∈ Finset.range r,
                (if (a : ℤ) ≤ n - (j : ℤ) ∧ n - (j : ℤ) ≤ (b : ℤ) then (1 : ℂ) else 0) *
                  eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_assoc, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp
      _ = (((r : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ n ∈ S_R, ∑ j ∈ Finset.range r,
              (if (a : ℤ) ≤ n - (j : ℤ) ∧ n - (j : ℤ) ≤ (b : ℤ) then (1 : ℂ) else 0) *
                eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) := by
            rw [← Finset.mul_sum]
      _ = (((r : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ j ∈ Finset.range r,
              ∑ n ∈ S_R,
                (if (a : ℤ) ≤ n - (j : ℤ) ∧ n - (j : ℤ) ≤ (b : ℤ) then (1 : ℂ) else 0) *
                  eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) := by
            rw [Finset.sum_comm]
  rw [hLHS]
  have hInner (j : ℕ) (hj : j ∈ Finset.range r) :
      ∑ n ∈ S_R,
          (if (a : ℤ) ≤ n - (j : ℤ) ∧ n - (j : ℤ) ≤ (b : ℤ) then (1 : ℂ) else 0) *
            eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) =
        (∑ m ∈ I_ab, (1 : ℂ) * eC (-(((ξ : ℝ) * (m : ℝ)) / (R : ℝ)))) *
          eC (-(((ξ : ℝ) * (j : ℝ)) / (R : ℝ))) := by
    have hjr : j < r := Finset.mem_range.mp hj
    have hSub : I_ab.image (fun m => m + (j : ℤ)) ⊆ S_R := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
      rcases Finset.mem_Icc.mp hm with ⟨hma, hmb⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by push_cast; omega⟩
    have hEq1 :
        ∑ n ∈ S_R,
            (if (a : ℤ) ≤ n - (j : ℤ) ∧ n - (j : ℤ) ≤ (b : ℤ) then (1 : ℂ) else 0) *
              eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) =
        ∑ n ∈ I_ab.image (fun m => m + (j : ℤ)),
            (if (a : ℤ) ≤ n - (j : ℤ) ∧ n - (j : ℤ) ≤ (b : ℤ) then (1 : ℂ) else 0) *
              eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) := by
      refine (Finset.sum_subset hSub fun n _ hnNot => ?_).symm
      have hNotIn : ¬ ((a : ℤ) ≤ n - (j : ℤ) ∧ n - (j : ℤ) ≤ (b : ℤ)) := fun hIn =>
        hnNot (Finset.mem_image.mpr ⟨n - (j : ℤ), Finset.mem_Icc.mpr hIn, sub_add_cancel _ _⟩)
      simp only [eq_false hNotIn, ↓reduceIte, zero_mul]
    rw [hEq1, Finset.sum_image (fun x _ y _ hxy => add_right_cancel hxy), Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    rcases Finset.mem_Icc.mp hm with ⟨hma, hmb⟩
    have hCond : (a : ℤ) ≤ m + (j : ℤ) - (j : ℤ) ∧ m + (j : ℤ) - (j : ℤ) ≤ (b : ℤ) := by omega
    simp only [eq_true hCond, ↓reduceIte, one_mul]
    rw [← eC_add]
    congr 1
    push_cast
    ring
  rw [Finset.sum_congr rfl hInner, ← Finset.mul_sum]
  have hRangeEq :
      ∑ j ∈ Finset.range r, eC (-(((ξ : ℝ) * (j : ℝ)) / (R : ℝ))) =
        ∑ k ∈ Finset.Icc (0 : ℤ) ((r : ℤ) - 1), eC (-(((ξ : ℝ) * (k : ℝ)) / (R : ℝ))) := by
    have hImgEq : Finset.Icc (0 : ℤ) ((r : ℤ) - 1) = (Finset.range r).image (fun j : ℕ => (j : ℤ)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hk0, hkr⟩
        refine ⟨k.toNat, by omega, by omega⟩
      · rintro ⟨j, hjr, rfl⟩
        omega
    rw [hImgEq, Finset.sum_image (fun x _ y _ hxy => by exact_mod_cast hxy)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [hRangeEq]
  have hFactor :
      ∑ k ∈ Finset.Icc (0 : ℤ) ((r : ℤ) - 1),
          (((r : ℝ)⁻¹ : ℝ) : ℂ) * eC (-(((ξ : ℝ) * (k : ℝ)) / (R : ℝ))) =
        (((r : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc (0 : ℤ) ((r : ℤ) - 1), eC (-(((ξ : ℝ) * (k : ℝ)) / (R : ℝ))) := by
    rw [← Finset.mul_sum]
  rw [hFactor]
  ring

/-- `L¹` Fourier bound for the smoothed indicator: `∑_{ξ < R} ‖dftR(smoothInd)(ξ)‖ ≤ R √(M / r)`. -/
lemma sum_norm_dftR_smoothInd_le {M a b r : ℕ} (ha : 1 ≤ a) (hb : b ≤ M) (hr : 1 ≤ r)
    (hrM : r ≤ M) :
    let R := 2 * M + 1
    let S_R := Finset.Icc (1 : ℤ) ((2 * M : ℕ) : ℤ)
    ∑ ξ ∈ Finset.range R, ‖dftR R S_R (fun n => (smoothInd a b r n : ℂ)) ξ‖ ≤
      (R : ℝ) * Real.sqrt ((M : ℝ) / (r : ℝ)) := by
  intro R S_R
  have hR1 : 1 ≤ R := by dsimp [R]; omega
  have hM1 : 1 ≤ M := by omega
  have hrPos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  let I_ab := Finset.Icc (a : ℤ) (b : ℤ)
  let J_r := Finset.Icc (0 : ℤ) ((r : ℤ) - 1)
  have hSubI : I_ab ⊆ Finset.Icc (1 : ℤ) (1 + (R : ℤ) - 1) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hma, hmb⟩
    dsimp [R]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSubJ : J_r ⊆ Finset.Icc (0 : ℤ) (0 + (R : ℤ) - 1) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨h0, h1⟩
    dsimp [R]; exact Finset.mem_Icc.mpr ⟨h0, by omega⟩
  have hP1 : ∑ ξ ∈ Finset.range R, ‖dftR R I_ab (fun _ => (1 : ℂ)) ξ‖ ^ 2 ≤
      (R : ℝ) * (M : ℝ) := by
    rw [dftR_parseval hR1 hSubI]
    simp only [norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hCardI : I_ab.card ≤ M := by
      have hSubM : I_ab ⊆ Finset.Icc (1 : ℤ) (M : ℤ) := by
        intro n hn
        rcases Finset.mem_Icc.mp hn with ⟨hma, hmb⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hMcard : (Finset.Icc (1 : ℤ) (M : ℤ)).card = M := by
        rw [Int.card_Icc]; omega
      exact (Finset.card_le_card hSubM).trans_eq hMcard
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hCardI) (Nat.cast_nonneg R)
  have hP2 : ∑ ξ ∈ Finset.range R,
      ‖dftR R J_r (fun _ => (((r : ℝ)⁻¹ : ℝ) : ℂ)) ξ‖ ^ 2 = (R : ℝ) / (r : ℝ) := by
    rw [dftR_parseval hR1 hSubJ]
    have hCardJ : J_r.card = r := by dsimp [J_r]; rw [Int.card_Icc]; omega
    simp only [Finset.sum_const, nsmul_eq_mul, hCardJ, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hrPos.le)]
    field_simp [hrPos.ne']
  have hSq :
      (∑ ξ ∈ Finset.range R, ‖dftR R S_R (fun n => (smoothInd a b r n : ℂ)) ξ‖) ^ 2 ≤
        ((R : ℝ) * Real.sqrt ((M : ℝ) / (r : ℝ))) ^ 2 := by
    have hFac :
        ∑ ξ ∈ Finset.range R, ‖dftR R S_R (fun n => (smoothInd a b r n : ℂ)) ξ‖ =
          ∑ ξ ∈ Finset.range R,
            ‖dftR R I_ab (fun _ => (1 : ℂ)) ξ‖ *
              ‖dftR R J_r (fun _ => (((r : ℝ)⁻¹ : ℝ) : ℂ)) ξ‖ := by
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [dftR_smoothInd_eq ha hb hrM ξ, norm_mul]
    rw [hFac]
    calc
      (∑ ξ ∈ Finset.range R,
          ‖dftR R I_ab (fun _ => (1 : ℂ)) ξ‖ *
            ‖dftR R J_r (fun _ => (((r : ℝ)⁻¹ : ℝ) : ℂ)) ξ‖) ^ 2
          ≤ (∑ ξ ∈ Finset.range R, ‖dftR R I_ab (fun _ => (1 : ℂ)) ξ‖ ^ 2) *
              (∑ ξ ∈ Finset.range R, ‖dftR R J_r (fun _ => (((r : ℝ)⁻¹ : ℝ) : ℂ)) ξ‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ ((R : ℝ) * (M : ℝ)) * ((R : ℝ) / (r : ℝ)) := by
            rw [hP2]
            exact mul_le_mul_of_nonneg_right hP1 (div_nonneg (Nat.cast_nonneg R) hrPos.le)
      _ = ((R : ℝ) * Real.sqrt ((M : ℝ) / (r : ℝ))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg M) hrPos.le)]
            ring
  have hNonneg : 0 ≤ (R : ℝ) * Real.sqrt ((M : ℝ) / (r : ℝ)) := by positivity
  have hRoot := Real.sqrt_le_sqrt hSq
  rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _), Real.sqrt_sq hNonneg] at hRoot

/-- Parameterized zero-`log M`-loss Fourier-sup to subinterval bound (for any smoothing width `1 ≤ r ≤ M`). -/
theorem interval_fourier_le_of_global_fourier_param {M a b r : ℕ} {δ : ℝ}
    (ha : 1 ≤ a) (hb : b ≤ M) (hr : 1 ≤ r) (hrM : r ≤ M) (hδ0 : 0 ≤ δ) (γ : ℝ)
    {f : ℕ → ℂ} (hf : ∀ n ∈ Finset.Icc 1 M, ‖f n‖ ≤ 1)
    (hF : ∀ α : ℝ, ‖∑ n ∈ Finset.Icc 1 M, f n * eC (α * (n : ℝ))‖ ≤ δ * (M : ℝ)) :
    ‖∑ n ∈ Finset.Icc a b, f n * eC (γ * (n : ℝ))‖ ≤
      2 * (r : ℝ) + δ * (M : ℝ) * Real.sqrt ((M : ℝ) / (r : ℝ)) := by
  let R := 2 * M + 1
  let S_R := Finset.Icc (1 : ℤ) ((2 * M : ℕ) : ℤ)
  let I_M := Finset.Icc (1 : ℤ) (M : ℤ)
  have hR1 : 1 ≤ R := by dsimp [R]; omega
  have hRPos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  let fZ : ℤ → ℂ := fun n => if n ∈ I_M then f n.toNat * eC (γ * (n : ℝ)) else 0
  have hOrig :
      ∑ n ∈ Finset.Icc a b, f n * eC (γ * (n : ℝ)) =
        ∑ n ∈ I_M, fZ n * ((if (a : ℤ) ≤ n ∧ n ≤ (b : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    have hImg :
        ∑ n ∈ Finset.Icc a b, f n * eC (γ * (n : ℝ)) =
          ∑ m ∈ (Finset.Icc a b).image (fun n : ℕ => (n : ℤ)),
            fZ m * ((if (a : ℤ) ≤ m ∧ m ≤ (b : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      rw [Finset.sum_image (fun x _ y _ hxy => by exact_mod_cast hxy)]
      refine Finset.sum_congr rfl fun n hn => ?_
      rcases Finset.mem_Icc.mp hn with ⟨hna, hnb⟩
      have hnIM : (n : ℤ) ∈ I_M := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hCond : (a : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ (b : ℤ) := ⟨by omega, by omega⟩
      dsimp [fZ]
      simp only [eq_true hnIM, eq_true hCond, ↓reduceIte, Complex.ofReal_one,
        mul_one, Int.cast_natCast]
    rw [hImg]
    have hSub : (Finset.Icc a b).image (fun n : ℕ => (n : ℤ)) ⊆ I_M := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      rcases Finset.mem_Icc.mp hn with ⟨hna, hnb⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine Finset.sum_subset hSub fun m hmIM hmNot => ?_
    have hNotCond : ¬ ((a : ℤ) ≤ m ∧ m ≤ (b : ℤ)) := by
      rintro ⟨hma, hmb⟩
      apply hmNot
      refine Finset.mem_image.mpr ⟨m.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    simp only [eq_false hNotCond, ↓reduceIte, Complex.ofReal_zero, mul_zero]
  have hSmoothSum :
      ∑ n ∈ I_M, fZ n * (smoothInd a b r n : ℂ) =
        ∑ n ∈ S_R, fZ n * star (smoothInd a b r n : ℂ) := by
    have hSub : I_M ⊆ S_R := by
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨h1, by push_cast; omega⟩
    have hStar : ∀ n : ℤ, star (smoothInd a b r n : ℂ) = (smoothInd a b r n : ℂ) := fun n => by
      rw [Complex.star_def, Complex.conj_ofReal]
    simp_rw [hStar]
    refine Finset.sum_subset hSub fun n _ hnNot => ?_
    dsimp [fZ]; simp only [eq_false hnNot, ↓reduceIte, zero_mul]
  have hDiffBound :
      ‖(∑ n ∈ I_M, fZ n * ((if (a : ℤ) ≤ n ∧ n ≤ (b : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ)) -
        (∑ n ∈ I_M, fZ n * (smoothInd a b r n : ℂ))‖ ≤ 2 * (r : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ n ∈ I_M,
          ‖fZ n * ((if (a : ℤ) ≤ n ∧ n ≤ (b : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ) -
            fZ n * (smoothInd a b r n : ℂ)‖
          ≤ ∑ n ∈ I_M, |(if (a : ℤ) ≤ n ∧ n ≤ (b : ℤ) then (1 : ℝ) else 0) - smoothInd a b r n| := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hfZ1 : ‖fZ n‖ ≤ 1 := by
              dsimp [fZ]
              simp only [eq_true hn, ↓reduceIte, norm_mul, norm_eC, mul_one]
              rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
              exact hf n.toNat (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            exact mul_le_of_le_one_left (abs_nonneg _) hfZ1
      _ ≤ 2 * (r : ℝ) := sum_abs_ind_sub_smoothInd_le hr
  have hMainBound :
      ‖∑ n ∈ S_R, fZ n * star (smoothInd a b r n : ℂ)‖ ≤
        δ * (M : ℝ) * Real.sqrt ((M : ℝ) / (r : ℝ)) := by
    have hSubR : S_R ⊆ Finset.Icc (1 : ℤ) (1 + (R : ℤ) - 1) := by
      intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
      dsimp [R]; exact Finset.mem_Icc.mpr ⟨h1, by push_cast at h2 ⊢; omega⟩
    have hPl := dftR_inner hR1 hSubR fZ (fun n => (smoothInd a b r n : ℂ))
    have hRNe : (R : ℂ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
    have hEqPl :
        ∑ n ∈ S_R, fZ n * star (smoothInd a b r n : ℂ) =
          (R : ℂ)⁻¹ * ∑ ξ ∈ Finset.range R,
            dftR R S_R fZ ξ * star (dftR R S_R (fun n => (smoothInd a b r n : ℂ)) ξ) := by
      rw [hPl, inv_mul_cancel_left₀ hRNe]
    rw [hEqPl, norm_mul, norm_inv, Complex.norm_natCast]
    have hDftF : ∀ ξ : ℕ, ‖dftR R S_R fZ ξ‖ ≤ δ * (M : ℝ) := by
      intro ξ
      have hSub : I_M ⊆ S_R := by
        intro n hn
        rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨h1, by push_cast; omega⟩
      have hEq1 : dftR R S_R fZ ξ =
          ∑ n ∈ Finset.Icc 1 M, f n * eC ((γ - (ξ : ℝ) / (R : ℝ)) * (n : ℝ)) := by
        unfold dftR
        have hDrop :
            ∑ n ∈ S_R, fZ n * eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) =
              ∑ n ∈ I_M, fZ n * eC (-(((ξ : ℝ) * (n : ℝ)) / (R : ℝ))) := by
          refine (Finset.sum_subset hSub fun n _ hnNot => ?_).symm
          dsimp [fZ]; simp only [eq_false hnNot, ↓reduceIte, zero_mul]
        rw [hDrop]
        have hIM : I_M = (Finset.Icc 1 M).image (fun n : ℕ => (n : ℤ)) := by
          ext k
          simp only [I_M, Finset.mem_Icc, Finset.mem_image]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨k.toNat, ⟨by omega, by omega⟩, by omega⟩
          · rintro ⟨n, ⟨h1, h2⟩, rfl⟩; omega
        rw [hIM, Finset.sum_image (fun x _ y _ hxy => by exact_mod_cast hxy)]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hnIM : (n : ℤ) ∈ I_M := by
          rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        dsimp [fZ]
        simp only [eq_true hnIM, ↓reduceIte]
        rw [mul_assoc, ← eC_add]
        congr 2; push_cast; ring
      rw [hEq1]
      exact hF (γ - (ξ : ℝ) / (R : ℝ))
    calc
      (R : ℝ)⁻¹ * ‖∑ ξ ∈ Finset.range R,
          dftR R S_R fZ ξ * star (dftR R S_R (fun n => (smoothInd a b r n : ℂ)) ξ)‖
          ≤ (R : ℝ)⁻¹ * ∑ ξ ∈ Finset.range R,
              ‖dftR R S_R fZ ξ * star (dftR R S_R (fun n => (smoothInd a b r n : ℂ)) ξ)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hRPos.le)
      _ ≤ (R : ℝ)⁻¹ * ∑ ξ ∈ Finset.range R,
            (δ * (M : ℝ)) * ‖dftR R S_R (fun n => (smoothInd a b r n : ℂ)) ξ‖ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ξ _ => ?_) (inv_nonneg.mpr hRPos.le)
            rw [norm_mul, norm_star]
            exact mul_le_mul_of_nonneg_right (hDftF ξ) (norm_nonneg _)
      _ = (R : ℝ)⁻¹ * ((δ * (M : ℝ)) *
            ∑ ξ ∈ Finset.range R, ‖dftR R S_R (fun n => (smoothInd a b r n : ℂ)) ξ‖) := by
            rw [← Finset.mul_sum]
      _ ≤ (R : ℝ)⁻¹ * ((δ * (M : ℝ)) * ((R : ℝ) * Real.sqrt ((M : ℝ) / (r : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (sum_norm_dftR_smoothInd_le ha hb hr hrM)
                (mul_nonneg hδ0 (Nat.cast_nonneg M)))
              (inv_nonneg.mpr hRPos.le)
      _ = δ * (M : ℝ) * Real.sqrt ((M : ℝ) / (r : ℝ)) := by
            field_simp [hRPos.ne']
  rw [hOrig]
  have hSplit :
      (∑ n ∈ I_M, fZ n * ((if (a : ℤ) ≤ n ∧ n ≤ (b : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ)) =
        ((∑ n ∈ I_M, fZ n * ((if (a : ℤ) ≤ n ∧ n ≤ (b : ℤ) then (1 : ℝ) else 0 : ℝ) : ℂ)) -
          (∑ n ∈ I_M, fZ n * (smoothInd a b r n : ℂ))) +
        (∑ n ∈ I_M, fZ n * (smoothInd a b r n : ℂ)) := by ring
  rw [hSplit]
  refine (norm_add_le _ _).trans ?_
  exact add_le_add hDiffBound (by rw [hSmoothSum]; exact hMainBound)

/-- Zero-`log M`-loss global-Fourier to subinterval bound (Astra `0825Z`):
for `0 ≤ δ ≤ 1`, optimal `r = max 1 ⌈M δ^(2/3)⌉₊` gives `3 M δ^(2/3) + 2`. -/
theorem interval_fourier_le_of_global_fourier {M a b : ℕ} {δ : ℝ}
    (hM : 1 ≤ M) (ha : 1 ≤ a) (hb : b ≤ M) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (γ : ℝ)
    {f : ℕ → ℂ} (hf : ∀ n ∈ Finset.Icc 1 M, ‖f n‖ ≤ 1)
    (hF : ∀ α : ℝ, ‖∑ n ∈ Finset.Icc 1 M, f n * eC (α * (n : ℝ))‖ ≤ δ * (M : ℝ)) :
    ‖∑ n ∈ Finset.Icc a b, f n * eC (γ * (n : ℝ))‖ ≤
      3 * (M : ℝ) * δ ^ (2 / 3 : ℝ) + 2 := by
  let t : ℝ := (M : ℝ) * δ ^ (2 / 3 : ℝ)
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have htM : t ≤ (M : ℝ) := by
    have hPow1 : δ ^ (2 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hδ0 hδ1 (by norm_num)
    calc
      t = (M : ℝ) * δ ^ (2 / 3 : ℝ) := rfl
      _ ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left hPow1 (Nat.cast_nonneg M)
      _ = (M : ℝ) := mul_one _
  let r : ℕ := max 1 ⌈t⌉₊
  have hr1 : 1 ≤ r := le_max_left 1 ⌈t⌉₊
  have hrM : r ≤ M := max_le hM (Nat.ceil_le.mpr htM)
  have hrLe : (r : ℝ) ≤ t + 1 := by
    dsimp [r]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one ht0).le
  have hrGe : t ≤ (r : ℝ) := by
    calc
      t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
      _ ≤ (r : ℝ) := by exact_mod_cast le_max_right 1 ⌈t⌉₊
  have hMain := interval_fourier_le_of_global_fourier_param ha hb hr1 hrM hδ0 γ hf hF
  have hTerm2 : δ * (M : ℝ) * Real.sqrt ((M : ℝ) / (r : ℝ)) ≤ t := by
    rcases eq_or_lt_of_le hδ0 with rfl | hδPos
    · simp [t]
    · have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      have htPos : 0 < t := by dsimp [t]; positivity
      have hDiv : (M : ℝ) / (r : ℝ) ≤ (M : ℝ) / t :=
        div_le_div_of_nonneg_left hMpos.le htPos hrGe
      have hDivEq : (M : ℝ) / t = δ ^ (-(2 / 3 : ℝ)) := by
        dsimp [t]
        rw [Real.rpow_neg hδ0]
        field_simp [hMpos.ne']
      have hSqrt : Real.sqrt ((M : ℝ) / (r : ℝ)) ≤ δ ^ (-(1 / 3 : ℝ)) := by
        calc
          Real.sqrt ((M : ℝ) / (r : ℝ)) ≤ Real.sqrt ((M : ℝ) / t) := Real.sqrt_le_sqrt hDiv
          _ = (δ ^ (-(2 / 3 : ℝ))) ^ (1 / 2 : ℝ) := by rw [hDivEq, Real.sqrt_eq_rpow]
          _ = δ ^ (-(1 / 3 : ℝ)) := by
                rw [← Real.rpow_mul hδ0]
                norm_num
      calc
        δ * (M : ℝ) * Real.sqrt ((M : ℝ) / (r : ℝ))
            ≤ δ * (M : ℝ) * δ ^ (-(1 / 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left hSqrt (by positivity)
        _ = (M : ℝ) * (δ ^ (1 : ℝ) * δ ^ (-(1 / 3 : ℝ))) := by
              rw [Real.rpow_one]; ring
        _ = t := by
              rw [← Real.rpow_add hδPos]
              dsimp [t]; norm_num
  linarith

/-- Zero-`log M`-loss, zero-`q`-loss global-Fourier to arithmetic-progression subinterval bound
(Astra `0825Z`, `Int.ModEq` form). -/
theorem ap_interval_fourier_le_of_global_fourier {M a b q : ℕ} {c : ℤ} {δ : ℝ}
    (hM : 1 ≤ M) (ha : 1 ≤ a) (hb : b ≤ M) (hq : 1 ≤ q) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (γ : ℝ)
    {f : ℕ → ℂ} (hf : ∀ n ∈ Finset.Icc 1 M, ‖f n‖ ≤ 1)
    (hF : ∀ α : ℝ, ‖∑ n ∈ Finset.Icc 1 M, f n * eC (α * (n : ℝ))‖ ≤ δ * (M : ℝ)) :
    ‖∑ n ∈ (Finset.Icc a b : Finset ℕ).filter (fun n : ℕ => (n : ℤ) ≡ c [ZMOD (q : ℤ)]),
        f n * eC (γ * (n : ℝ))‖ ≤
      3 * (M : ℝ) * δ ^ (2 / 3 : ℝ) + 2 := by
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqNeC : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hExpand :
      ∑ n ∈ (Finset.Icc a b : Finset ℕ).filter (fun n : ℕ => (n : ℤ) ≡ c [ZMOD (q : ℤ)]),
          f n * eC (γ * (n : ℝ)) =
        (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q,
          eC (-(((j : ℝ) * (c : ℝ)) / (q : ℝ))) *
            ∑ n ∈ Finset.Icc a b, f n * eC ((γ + (j : ℝ) / (q : ℝ)) * (n : ℝ)) := by
    rw [Finset.sum_filter]
    have hDetect : ∀ n ∈ Finset.Icc a b,
        (if (n : ℤ) ≡ c [ZMOD (q : ℤ)] then f n * eC (γ * (n : ℝ)) else 0) =
          (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q,
            eC (-(((j : ℝ) * (c : ℝ)) / (q : ℝ))) *
              (f n * eC ((γ + (j : ℝ) / (q : ℝ)) * (n : ℝ))) := by
      intro n _
      have hChar :
          ∑ j ∈ Finset.range q,
              eC (-(((j : ℝ) * (c : ℝ)) / (q : ℝ))) *
                (f n * eC ((γ + (j : ℝ) / (q : ℝ)) * (n : ℝ))) =
            (f n * eC (γ * (n : ℝ))) *
              ∑ j ∈ Finset.range q, eC (((j : ℝ) * (((n : ℤ) - c : ℤ) : ℝ)) / (q : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hArg : -(((j : ℝ) * (c : ℝ)) / (q : ℝ)) + (γ + (j : ℝ) / (q : ℝ)) * (n : ℝ) =
            γ * (n : ℝ) + (((j : ℝ) * (((n : ℤ) - c : ℤ) : ℝ)) / (q : ℝ)) := by
          push_cast; ring
        calc
          eC (-(((j : ℝ) * (c : ℝ)) / (q : ℝ))) *
              (f n * eC ((γ + (j : ℝ) / (q : ℝ)) * (n : ℝ)))
              = f n * (eC (-(((j : ℝ) * (c : ℝ)) / (q : ℝ))) *
                  eC ((γ + (j : ℝ) / (q : ℝ)) * (n : ℝ))) := by ring
          _ = f n * eC (γ * (n : ℝ) + (((j : ℝ) * (((n : ℤ) - c : ℤ) : ℝ)) / (q : ℝ))) := by
                rw [← eC_add, hArg]
          _ = (f n * eC (γ * (n : ℝ))) *
                eC (((j : ℝ) * (((n : ℤ) - c : ℤ) : ℝ)) / (q : ℝ)) := by
                rw [eC_add]; ring
      rw [hChar, sum_eC_div_range hq ((n : ℤ) - c)]
      have hModIff : (n : ℤ) ≡ c [ZMOD (q : ℤ)] ↔ (q : ℤ) ∣ ((n : ℤ) - c) := by
        rw [Int.modEq_iff_dvd, dvd_sub_comm]
      by_cases hMod : (n : ℤ) ≡ c [ZMOD (q : ℤ)]
      · simp only [eq_true hMod, eq_true (hModIff.mp hMod), ↓reduceIte]
        field_simp [hqNeC]
      · simp only [eq_false hMod, eq_false (mt hModIff.mpr hMod), ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hDetect, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]
  rw [hExpand, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (q : ℝ)⁻¹ * ‖∑ j ∈ Finset.range q,
        eC (-(((j : ℝ) * (c : ℝ)) / (q : ℝ))) *
          ∑ n ∈ Finset.Icc a b, f n * eC ((γ + (j : ℝ) / (q : ℝ)) * (n : ℝ))‖
        ≤ (q : ℝ)⁻¹ * ∑ j ∈ Finset.range q,
            ‖eC (-(((j : ℝ) * (c : ℝ)) / (q : ℝ))) *
              ∑ n ∈ Finset.Icc a b, f n * eC ((γ + (j : ℝ) / (q : ℝ)) * (n : ℝ))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hqPos.le)
    _ ≤ (q : ℝ)⁻¹ * ∑ _j ∈ Finset.range q, (3 * (M : ℝ) * δ ^ (2 / 3 : ℝ) + 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (inv_nonneg.mpr hqPos.le)
          rw [norm_mul, norm_eC, one_mul]
          exact interval_fourier_le_of_global_fourier hM ha hb hδ0 hδ1 (γ + (j : ℝ) / (q : ℝ)) hf hF
    _ = 3 * (M : ℝ) * δ ^ (2 / 3 : ℝ) + 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hqPos.ne']

/-- Natural-number `n % q = c % q` convenience corollary of `ap_interval_fourier_le_of_global_fourier`. -/
theorem ap_nat_interval_fourier_le_of_global_fourier {M a b q c : ℕ} {δ : ℝ}
    (hM : 1 ≤ M) (ha : 1 ≤ a) (hb : b ≤ M) (hq : 1 ≤ q) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (γ : ℝ)
    {f : ℕ → ℂ} (hf : ∀ n ∈ Finset.Icc 1 M, ‖f n‖ ≤ 1)
    (hF : ∀ α : ℝ, ‖∑ n ∈ Finset.Icc 1 M, f n * eC (α * (n : ℝ))‖ ≤ δ * (M : ℝ)) :
    ‖∑ n ∈ (Finset.Icc a b : Finset ℕ).filter (fun n : ℕ => n % q = c % q),
        f n * eC (γ * (n : ℝ))‖ ≤
      3 * (M : ℝ) * δ ^ (2 / 3 : ℝ) + 2 := by
  have hFilt :
      (Finset.Icc a b : Finset ℕ).filter (fun n : ℕ => n % q = c % q) =
        (Finset.Icc a b : Finset ℕ).filter (fun n : ℕ => (n : ℤ) ≡ (c : ℤ) [ZMOD (q : ℤ)]) := by
    ext n
    simp only [Finset.mem_filter, Int.natCast_modEq_iff, Nat.ModEq]
  rw [hFilt]
  exact ap_interval_fourier_le_of_global_fourier hM ha hb hq hδ0 hδ1 γ hf hF

end

end Conjectures.Goldbach.Ogp07.PeluseExt
