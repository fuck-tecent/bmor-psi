import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent.L1Interface
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseDirectExit
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseGCS

/-!
# Finite Cyclic-Group Harmonic Analysis & Box-Norm Embedding on ZMod M (PeluseZModBase)

Foundational finite harmonic analysis and zero-wraparound local box-norm embedding on ZMod M
for Astra 1038Z degree lowering (zero MeasureTheory, zero Main dependency):
1. Normalized additive characters zChar, Fourier transform zHat, Parseval (zParseval),
   inner-product identity (zInner_eq_sum_zHat), and Gowers U^s moments (gUC, gU).
2. boxPowR_le_gU_zmod: zero-wraparound embedding of local scaled integer box norms into gU M s
   on ZMod M with axis-by-axis factor (M / H)^s.
-/

namespace Conjectures.Goldbach.Ogp07.PeluseExt

open Finset
open Conjectures.Goldbach.Ogp07.Common (eC)
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Additive Characters & Normalized Fourier Analysis on `ZMod M` -/

/-- Standard additive character `x ↦ e(a.val * x.val / M)` on `ZMod M`. -/
def zChar (M : ℕ) [NeZero M] (a x : ZMod M) : ℂ :=
  eC (((a.val * x.val : ℕ) : ℝ) / (M : ℝ))

lemma norm_zChar (M : ℕ) [NeZero M] (a x : ZMod M) : ‖zChar M a x‖ = 1 :=
  norm_eC _

lemma zChar_symm (M : ℕ) [NeZero M] (a x : ZMod M) : zChar M a x = zChar M x a := by
  unfold zChar; rw [Nat.mul_comm]

lemma zChar_zero_left (M : ℕ) [NeZero M] (x : ZMod M) : zChar M 0 x = 1 := by
  unfold zChar; simp [eC_zero]

lemma zChar_zero_right (M : ℕ) [NeZero M] (a : ZMod M) : zChar M a 0 = 1 := by
  unfold zChar; simp [eC_zero]

lemma zChar_intCast_right (M : ℕ) [NeZero M] (a : ZMod M) (n : ℤ) :
    zChar M a (n : ZMod M) = eC (((a.val : ℝ) * (n : ℝ)) / (M : ℝ)) := by
  have hMpos : 0 < M := NeZero.pos M
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hModEq : ((n : ZMod M).val : ZMod M) = (n : ZMod M) := ZMod.natCast_zmod_val (n : ZMod M)
  have hDvd : (M : ℤ) ∣ n - ((n : ZMod M).val : ℤ) := by
    have hZ : (((n - ((n : ZMod M).val : ℤ) : ℤ) : ZMod M)) = 0 := by
      push_cast; rw [hModEq, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hZ
  rcases hDvd with ⟨q, hq⟩
  have hPhase :
      ((a.val : ℝ) * (n : ℝ)) / (M : ℝ) =
        (((a.val * (n : ZMod M).val : ℕ) : ℝ) / (M : ℝ)) + (((a.val : ℤ) * q : ℤ) : ℝ) := by
    have hnEq : n = (M : ℤ) * q + ((n : ZMod M).val : ℤ) := by omega
    have hnR : (n : ℝ) = (M : ℝ) * (q : ℝ) + ((n : ZMod M).val : ℝ) := by exact_mod_cast hnEq
    rw [hnR]; push_cast; field_simp [hMne]; ring
  unfold zChar
  rw [hPhase, eC_add, eC_int, mul_one]

lemma zChar_add_right (M : ℕ) [NeZero M] (a x y : ZMod M) :
    zChar M a (x + y) = zChar M a x * zChar M a y := by
  have hMpos : 0 < M := NeZero.pos M
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hVal : (x + y).val = (x.val + y.val) % M := ZMod.val_add x y
  obtain ⟨q, hDiv⟩ : ∃ q : ℕ, M * q + (x + y).val = x.val + y.val :=
    ⟨(x.val + y.val) / M, by rw [hVal]; exact Nat.div_add_mod (x.val + y.val) M⟩
  have hPhase :
      (((a.val * x.val : ℕ) : ℝ) / (M : ℝ)) + (((a.val * y.val : ℕ) : ℝ) / (M : ℝ)) =
        (((a.val * (x + y).val : ℕ) : ℝ) / (M : ℝ)) +
          ((((a.val * q : ℕ) : ℤ) : ℝ)) := by
    have hSumR : (x.val : ℝ) + (y.val : ℝ) = (M : ℝ) * (q : ℝ) + ((x + y).val : ℝ) := by
      exact_mod_cast hDiv.symm
    push_cast
    field_simp [hMne]
    rw [hSumR]; ring
  unfold zChar
  rw [← eC_add, hPhase, eC_add, eC_int, mul_one]

lemma zChar_add_left (M : ℕ) [NeZero M] (a b x : ZMod M) :
    zChar M (a + b) x = zChar M a x * zChar M b x := by
  rw [zChar_symm, zChar_add_right, zChar_symm M x a, zChar_symm M x b]

lemma zChar_neg_right (M : ℕ) [NeZero M] (a x : ZMod M) :
    zChar M a (-x) = star (zChar M a x) := by
  have hMul : zChar M a (-x) * zChar M a x = 1 := by
    rw [← zChar_add_right, neg_add_cancel, zChar_zero_right]
  have hUnit : zChar M a x * star (zChar M a x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zChar]
    simp
  calc
    zChar M a (-x) = zChar M a (-x) * (zChar M a x * star (zChar M a x)) := by rw [hUnit, mul_one]
    _ = (zChar M a (-x) * zChar M a x) * star (zChar M a x) := by ring
    _ = star (zChar M a x) := by rw [hMul, one_mul]

lemma zChar_neg_left (M : ℕ) [NeZero M] (a x : ZMod M) :
    zChar M (-a) x = star (zChar M a x) := by
  rw [zChar_symm, zChar_neg_right, zChar_symm]

lemma zChar_sub_right (M : ℕ) [NeZero M] (a x y : ZMod M) :
    zChar M a (x - y) = zChar M a x * star (zChar M a y) := by
  rw [sub_eq_add_neg, zChar_add_right, zChar_neg_right]

lemma zChar_sub_left (M : ℕ) [NeZero M] (a b x : ZMod M) :
    zChar M (a - b) x = zChar M a x * star (zChar M b x) := by
  rw [sub_eq_add_neg, zChar_add_left, zChar_neg_left]

lemma zChar_sum_right {ι : Type*} (M : ℕ) [NeZero M] (s : Finset ι) (a : ZMod M) (f : ι → ZMod M) :
    zChar M a (∑ i ∈ s, f i) = ∏ i ∈ s, zChar M a (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [zChar_zero_right]
  | @insert b t hb ih =>
    rw [Finset.sum_insert hb, Finset.prod_insert hb, zChar_add_right, ih]

lemma zChar_sum_left {ι : Type*} (M : ℕ) [NeZero M] (s : Finset ι) (f : ι → ZMod M) (x : ZMod M) :
    zChar M (∑ i ∈ s, f i) x = ∏ i ∈ s, zChar M (f i) x := by
  rw [zChar_symm, zChar_sum_right]
  exact Finset.prod_congr rfl fun i _ => zChar_symm M x (f i)

lemma zChar_conjPow (M : ℕ) [NeZero M] (n : ℕ) (a x : ZMod M) :
    Peluse.conjPow n (zChar M a x) = zChar M (if Even n then a else -a) x := by
  unfold Peluse.conjPow
  by_cases hn : Even n
  · simp only [eq_true hn, ↓reduceIte]
  · simp only [eq_false hn, ↓reduceIte, zChar_neg_left]

/-- Exact character orthogonality on `ZMod M`. -/
lemma sum_zChar (M : ℕ) [NeZero M] (a : ZMod M) :
    ∑ x : ZMod M, zChar M a x = if a = 0 then (M : ℂ) else 0 := by
  have hM1 : 1 ≤ M := NeZero.pos M
  have hBij : ∑ x : ZMod M, zChar M a x =
      ∑ ξ ∈ Finset.range M, eC (((ξ : ℝ) * ((a.val : ℤ) : ℝ)) / (M : ℝ)) := by
    refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
    · intro x₁ _ x₂ _ hEq; exact ZMod.val_injective M hEq
    · intro ξ hξ
      have hLt : ξ < M := Finset.mem_range.mp hξ
      refine ⟨(ξ : ZMod M), Finset.mem_univ _, ZMod.val_natCast_of_lt hLt⟩
    · intro x _
      unfold zChar
      congr 2; push_cast; ring
  rw [hBij, sum_eC_div_range hM1 (a.val : ℤ)]
  have hDvdIff : (M : ℤ) ∣ (a.val : ℤ) ↔ a = 0 := by
    constructor
    · intro hdvd
      have hNat : M ∣ a.val := Int.ofNat_dvd.mp hdvd
      have hLt : a.val < M := ZMod.val_lt a
      have h0 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hNat hLt
      exact (ZMod.val_eq_zero a).mp h0
    · intro h0
      subst h0; simp
  by_cases ha : a = 0
  · have hd : (M : ℤ) ∣ (a.val : ℤ) := hDvdIff.mpr ha
    simp only [eq_true ha, eq_true hd, ↓reduceIte]
  · have hd : ¬ ((M : ℤ) ∣ (a.val : ℤ)) := fun h => ha (hDvdIff.mp h)
    simp only [eq_false ha, eq_false hd, ↓reduceIte]

/-- Normalized Fourier transform on `ZMod M`: `f̂(a) = (1 / M) ∑_x f(x) χ_{-a}(x)`. -/
def zHat (M : ℕ) [NeZero M] (f : ZMod M → ℂ) (a : ZMod M) : ℂ :=
  (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, f x * zChar M (-a) x

lemma norm_zHat_le_one (M : ℕ) [NeZero M] {f : ZMod M → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (a : ZMod M) :
    ‖zHat M f a‖ ≤ 1 := by
  unfold zHat
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hMPos.le)]
  calc
    (M : ℝ)⁻¹ * ‖∑ x : ZMod M, f x * zChar M (-a) x‖
        ≤ (M : ℝ)⁻¹ * ∑ x : ZMod M, ‖f x * zChar M (-a) x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hMPos.le)
    _ ≤ (M : ℝ)⁻¹ * ∑ _x : ZMod M, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (inv_nonneg.mpr hMPos.le)
          rw [norm_mul, norm_zChar, mul_one]; exact hf x
    _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ hMPos.ne']

lemma zHat_translate (M : ℕ) [NeZero M] (f : ZMod M → ℂ) (c a : ZMod M) :
    zHat M (fun x => f (x + c)) a = zChar M a c * zHat M f a := by
  unfold zHat
  have hShift : ∑ x : ZMod M, f (x + c) * zChar M (-a) x =
      zChar M a c * ∑ y : ZMod M, f y * zChar M (-a) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => x + c) (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ h => add_right_cancel h) (fun y _ => ⟨y - c, Finset.mem_univ _, sub_add_cancel y c⟩)
      (fun x _ => ?_)
    have hChar : zChar M a c * zChar M (-a) (x + c) = zChar M (-a) x := by
      rw [zChar_add_right, mul_left_comm, ← zChar_add_left, add_neg_cancel, zChar_zero_left, mul_one]
    rw [← hChar]; ring
  rw [hShift]; ring

lemma zHat_conj (M : ℕ) [NeZero M] (f : ZMod M → ℂ) (a : ZMod M) :
    zHat M (fun x => star (f x)) a = star (zHat M f (-a)) := by
  unfold zHat
  have h1 : star ((((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, f x * zChar M (-(-a)) x) =
      star ((((M : ℝ)⁻¹ : ℝ) : ℂ)) * star (∑ x : ZMod M, f x * zChar M (-(-a)) x) :=
    star_mul' _ _
  have h2 : star ((((M : ℝ)⁻¹ : ℝ) : ℂ)) = (((M : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have h3 : star (∑ x : ZMod M, f x * zChar M (-(-a)) x) =
      ∑ x : ZMod M, star (f x) * zChar M (-a) x := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [star_mul', neg_neg, ← zChar_neg_left]
  rw [h1, h2, h3]

/-- Exact Plancherel / inner-product identity on `ZMod M`:
`(1/M) ∑_x f(x) g(x) = ∑_a f̂(a) ĝ(-a)`. -/
lemma zInner_eq_sum_zHat (M : ℕ) [NeZero M] (f g : ZMod M → ℂ) :
    (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, f x * g x =
      ∑ a : ZMod M, zHat M f a * zHat M g (-a) := by
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hExpand :
      ∑ a : ZMod M, zHat M f a * zHat M g (-a) =
        ((((M : ℝ)⁻¹ : ℝ) : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ)) *
          ∑ x : ZMod M, ∑ y : ZMod M, f x * g y * ∑ a : ZMod M, zChar M a (y - x) := by
    unfold zHat
    calc
      ∑ a : ZMod M,
          ((((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, f x * zChar M (-a) x) *
            ((((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y : ZMod M, g y * zChar M (-(-a)) y)
          = ((((M : ℝ)⁻¹ : ℝ) : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ)) *
              ∑ a : ZMod M, ∑ x : ZMod M, ∑ y : ZMod M,
                f x * g y * zChar M a (y - x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            have h1 :
                ((((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, f x * zChar M (-a) x) *
                    ((((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y : ZMod M, g y * zChar M (-(-a)) y) =
                  ((((M : ℝ)⁻¹ : ℝ) : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ)) *
                    ((∑ x : ZMod M, f x * zChar M (-a) x) *
                      (∑ y : ZMod M, g y * zChar M a y)) := by rw [neg_neg]; ring
            rw [h1]; congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [zChar_sub_right, zChar_neg_left]; ring
      _ = ((((M : ℝ)⁻¹ : ℝ) : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ)) *
            ∑ x : ZMod M, ∑ y : ZMod M, f x * g y * ∑ a : ZMod M, zChar M a (y - x) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
  rw [hExpand]
  have hOrtho : ∀ x y : ZMod M,
      ∑ a : ZMod M, zChar M a (y - x) = if y = x then (M : ℂ) else 0 := by
    intro x y
    have hS : ∑ a : ZMod M, zChar M a (y - x) = ∑ a : ZMod M, zChar M (y - x) a :=
      Finset.sum_congr rfl fun a _ => zChar_symm M a (y - x)
    rw [hS, sum_zChar]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hne : y - x ≠ 0 := sub_ne_zero.mpr hyx
      simp only [eq_false hyx, eq_false hne, ↓reduceIte]
  simp_rw [hOrtho]
  have hCollapse :
      ∑ x : ZMod M, ∑ y : ZMod M, f x * g y * (if y = x then (M : ℂ) else 0) =
        (M : ℂ) * ∑ x : ZMod M, f x * g x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp; ring
    · intro y _ hyx; simp only [eq_false hyx, ↓reduceIte, mul_zero]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hCollapse]
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
  field_simp [hMne]

/-- Exact Parseval identity on `ZMod M`: `∑_a ‖f̂(a)‖² = (1/M) ∑_x ‖f(x)‖²`. -/
lemma zParseval (M : ℕ) [NeZero M] (f : ZMod M → ℂ) :
    ∑ a : ZMod M, ‖zHat M f a‖ ^ 2 = (M : ℝ)⁻¹ * ∑ x : ZMod M, ‖f x‖ ^ 2 := by
  have hC := zInner_eq_sum_zHat M f (fun x => star (f x))
  have hLHS :
      (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, f x * star (f x) =
        (((M : ℝ)⁻¹ * ∑ x : ZMod M, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hRHS :
      ∑ a : ZMod M, zHat M f a * zHat M (fun x => star (f x)) (-a) =
        ((∑ a : ZMod M, ‖zHat M f a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [zHat_conj, neg_neg, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hLHS, hRHS] at hC
  exact (Complex.ofReal_injective hC).symm

/-! ### 2. Multiplicative Differences & Gowers `U^s` Moments on `ZMod M` -/

/-- Single multiplicative difference `(Δ_h f)(x) = f(x) * star(f(x + h))` on `ZMod M`. -/
def zDelta1 {M : ℕ} (h : ZMod M) (f : ZMod M → ℂ) (x : ZMod M) : ℂ :=
  f x * star (f (x + h))

/-- Cube multiplicative difference `(Δ_h f)(x) = ∏_{ω : Fin r → Bool} conjPow |ω| (f (x + ω · h))`. -/
def zDelta {M r : ℕ} (h : Fin r → ZMod M) (f : ZMod M → ℂ) (x : ZMod M) : ℂ :=
  ∏ ω : Fin r → Bool, Peluse.conjPow (Peluse.boolWeight ω) (f (x + ∑ i : Fin r, if ω i then h i else 0))

lemma norm_zDelta_le_one {M r : ℕ} (h : Fin r → ZMod M) {f : ZMod M → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (x : ZMod M) : ‖zDelta h f x‖ ≤ 1 := by
  unfold zDelta
  have hProd : ∀ S : Finset (Fin r → Bool),
      ‖∏ ω ∈ S, Peluse.conjPow (Peluse.boolWeight ω) (f (x + ∑ i : Fin r, if ω i then h i else 0))‖ ≤ 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, norm_mul, Peluse.norm_conjPow]
      exact (mul_le_mul (hf _) ih (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  exact hProd Finset.univ

lemma zDelta_zero {M : ℕ} (h : Fin 0 → ZMod M) (f : ZMod M → ℂ) (x : ZMod M) :
    zDelta h f x = f x := by
  unfold zDelta
  have h1 : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
    ext ω; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext i; exact Fin.elim0 i
  rw [h1, Finset.prod_singleton, Fin.sum_univ_zero, add_zero]
  have hw : Peluse.boolWeight (Fin.elim0 : Fin 0 → Bool) = 0 := by
    unfold Peluse.boolWeight; simp
  rw [hw, Peluse.conjPow_zero]

private lemma conjPow_star_comm (n : ℕ) (z : ℂ) :
    star (Peluse.conjPow n z) = Peluse.conjPow n (star z) := by
  unfold Peluse.conjPow
  split_ifs <;> rfl

lemma zDelta_cons {M r : ℕ} (t : ZMod M) (h : Fin r → ZMod M) (f : ZMod M → ℂ) (x : ZMod M) :
    zDelta (Fin.cons (α := fun _ => ZMod M) t h) f x = zDelta h (zDelta1 t f) x := by
  unfold zDelta zDelta1
  let e : (Fin (r + 1) → Bool) ≃ Bool × (Fin r → Bool) :=
    { toFun := fun ω => (ω 0, Fin.tail ω)
      invFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
      left_inv := fun ω => by ext i; cases i using Fin.cases <;> rfl
      right_inv := fun ⟨b, w⟩ => by ext <;> rfl }
  rw [← Equiv.prod_comp e.symm, Fintype.prod_prod_type, Fintype.prod_bool]
  conv_lhs => rw [mul_comm]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ => ?_
  have hwf : Peluse.boolWeight (Fin.cons (α := fun _ => Bool) false ω) = Peluse.boolWeight ω := by
    unfold Peluse.boolWeight
    refine Finset.card_bij
      (fun i (hi : i ∈ Finset.univ.filter (fun i : Fin (r + 1) => Fin.cons (α := fun _ => Bool) false ω i = true)) =>
        i.pred (fun h0 => by simp [h0] at hi))
      ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      cases i using Fin.cases with
      | zero => simp at hi
      | succ j => simpa using hi
    · intro i₁ hi₁ i₂ hi₂ hEq
      cases i₁ using Fin.cases with
      | zero => simp at hi₁
      | succ j₁ =>
        cases i₂ using Fin.cases with
        | zero => simp at hi₂
        | succ j₂ => simp only [Fin.pred_succ] at hEq; rw [hEq]
    · intro j hj
      refine ⟨j.succ, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa using hj
  have hwt : Peluse.boolWeight (Fin.cons (α := fun _ => Bool) true ω) = Peluse.boolWeight ω + 1 := by
    unfold Peluse.boolWeight
    have h0Mem : (0 : Fin (r + 1)) ∈ Finset.univ.filter (fun i : Fin (r + 1) =>
        Fin.cons (α := fun _ => Bool) true ω i = true) := by simp
    rw [← Finset.card_erase_add_one h0Mem]
    congr 1
    refine Finset.card_bij
      (fun i (hi : i ∈ (Finset.univ.filter (fun i : Fin (r + 1) =>
          Fin.cons (α := fun _ => Bool) true ω i = true)).erase 0) =>
        i.pred (Finset.mem_erase.mp hi).1)
      ?_ ?_ ?_
    · intro i hi
      have hne := (Finset.mem_erase.mp hi).1
      have hmem := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases i using Fin.cases with
      | zero => exact absurd rfl hne
      | succ j => simpa using hmem
    · intro i₁ hi₁ i₂ hi₂ hEq
      have h1 := (Finset.mem_erase.mp hi₁).1
      have h2 := (Finset.mem_erase.mp hi₂).1
      cases i₁ using Fin.cases with
      | zero => exact absurd rfl h1
      | succ j₁ =>
        cases i₂ using Fin.cases with
        | zero => exact absurd rfl h2
        | succ j₂ => simp only [Fin.pred_succ] at hEq; rw [hEq]
    · intro j hj
      refine ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, ?_⟩, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa using hj
  dsimp only [e, Equiv.coe_fn_symm_mk]
  rw [hwf, hwt, Peluse.conjPow_mul, ← Peluse.conjPow_star, conjPow_star_comm]
  congr 1
  · congr 2
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Bool.false_eq_true, ↓reduceIte, zero_add, Fin.cons_succ]
  · congr 3
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, ↓reduceIte, Fin.cons_succ]
    ring

lemma zDelta_append {M k m : ℕ} (h₁ : Fin k → ZMod M) (h₂ : Fin m → ZMod M)
    (f : ZMod M → ℂ) (x : ZMod M) :
    zDelta (Fin.append h₁ h₂) f x = zDelta h₁ (zDelta h₂ f) x := by
  induction k generalizing f x with
  | zero =>
    have hApp : zDelta (Fin.append h₁ h₂) f x = zDelta h₂ f x := by
      unfold zDelta
      let eB : (Fin (0 + m) → Bool) ≃ (Fin m → Bool) :=
        { toFun := fun ω i => ω (Fin.cast (Nat.zero_add m).symm i)
          invFun := fun ω i => ω (Fin.cast (Nat.zero_add m) i)
          left_inv := fun ω => by ext i; rfl
          right_inv := fun ω => by ext i; rfl }
      rw [← Equiv.prod_comp eB.symm]
      refine Finset.prod_congr rfl fun ω _ => ?_
      have hbw : Peluse.boolWeight (eB.symm ω) = Peluse.boolWeight ω := by
        unfold Peluse.boolWeight
        refine Finset.card_bij (fun i _ => Fin.cast (Nat.zero_add m) i)
          (fun i hi => by simpa [eB] using hi)
          (fun i₁ _ i₂ _ h => by exact Fin.cast_injective _ h)
          (fun j hj => ⟨Fin.cast (Nat.zero_add m).symm j, by simpa [eB] using hj, by ext; rfl⟩)
      have hsum : ∑ i : Fin (0 + m), (if eB.symm ω i then Fin.append h₁ h₂ i else 0) =
          ∑ i : Fin m, (if ω i then h₂ i else 0) := by
        refine Finset.sum_bij (fun i _ => Fin.cast (Nat.zero_add m) i)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.cast_injective _ h)
          (fun j _ => ⟨Fin.cast (Nat.zero_add m).symm j, Finset.mem_univ _, by ext; rfl⟩)
          (fun i _ => ?_)
        have hIdx : i = Fin.natAdd 0 (Fin.cast (Nat.zero_add m) i) := by ext; simp
        have hAppI : Fin.append h₁ h₂ i = h₂ (Fin.cast (Nat.zero_add m) i) := by
          conv_lhs => rw [hIdx]
          rw [Fin.append_right]
        dsimp only [eB, Equiv.coe_fn_symm_mk]
        rw [hAppI]
      rw [hbw, hsum]
    rw [hApp, zDelta_zero]
  | succ k ih =>
    have hSplit : Fin.append h₁ h₂ =
        (Fin.cons (α := fun _ => ZMod M) (h₁ 0) (Fin.append (Fin.tail h₁) h₂)) ∘
          Fin.cast (by omega : k + 1 + m = k + m + 1) := by
      ext i
      cases i using Fin.addCases with
      | left j =>
        cases j using Fin.cases with
        | zero =>
          simp only [Function.comp_apply, Fin.append_left]
          have hC : Fin.cast (by omega : k + 1 + m = k + m + 1) (Fin.castAdd m (0 : Fin (k + 1))) = 0 := by
            ext; simp
          rw [hC, Fin.cons_zero]
        | succ l =>
          simp only [Function.comp_apply, Fin.append_left]
          have hC : Fin.cast (by omega : k + 1 + m = k + m + 1) (Fin.castAdd m l.succ) =
              (Fin.castAdd m l).succ := by ext; simp
          rw [hC, Fin.cons_succ, Fin.append_left, Fin.tail]
      | right j =>
        simp only [Function.comp_apply, Fin.append_right]
        have hC : Fin.cast (by omega : k + 1 + m = k + m + 1) (Fin.natAdd (k + 1) j) =
            (Fin.natAdd k j).succ := by ext; simp; omega
        rw [hC, Fin.cons_succ, Fin.append_right]
    have hCast : zDelta (Fin.append h₁ h₂) f x =
        zDelta (Fin.cons (α := fun _ => ZMod M) (h₁ 0) (Fin.append (Fin.tail h₁) h₂)) f x := by
      rw [hSplit]
      unfold zDelta
      let eB : (Fin (k + 1 + m) → Bool) ≃ (Fin (k + m + 1) → Bool) :=
        { toFun := fun ω i => ω (Fin.cast (by omega) i)
          invFun := fun ω i => ω (Fin.cast (by omega) i)
          left_inv := fun ω => by ext i; rfl
          right_inv := fun ω => by ext i; rfl }
      rw [← Equiv.prod_comp eB.symm]
      refine Finset.prod_congr rfl fun ω _ => ?_
      have hbw : Peluse.boolWeight (eB.symm ω) = Peluse.boolWeight ω := by
        unfold Peluse.boolWeight
        refine Finset.card_bij (fun i _ => Fin.cast (by omega) i)
          (fun i hi => by simpa [eB] using hi)
          (fun _ _ _ _ h => Fin.cast_injective _ h)
          (fun j hj => ⟨Fin.cast (by omega) j, by simpa [eB] using hj, by ext; rfl⟩)
      have hsum :
          ∑ i : Fin (k + 1 + m), (if eB.symm ω i then
              Fin.cons (α := fun _ => ZMod M) (h₁ 0) (Fin.append (Fin.tail h₁) h₂) (Fin.cast (by omega) i)
            else 0) =
          ∑ i : Fin (k + m + 1), (if ω i then
              Fin.cons (α := fun _ => ZMod M) (h₁ 0) (Fin.append (Fin.tail h₁) h₂) i
            else 0) := by
        refine Finset.sum_bij (fun i _ => Fin.cast (by omega) i)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.cast_injective _ h)
          (fun j _ => ⟨Fin.cast (by omega) j, Finset.mem_univ _, by ext; rfl⟩)
          (fun i _ => by simp [eB])
      simp only [Function.comp_apply]
      rw [hbw, hsum]
    have hComm1 : ∀ (t : ZMod M) (g : ZMod M → ℂ) (y : ZMod M),
        zDelta h₂ (zDelta1 t g) y = zDelta1 t (zDelta h₂ g) y := by
      intro t g y
      unfold zDelta zDelta1
      rw [Complex.star_def, map_prod (starRingEnd ℂ), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ω _ => ?_
      rw [Peluse.conjPow_mul, ← Complex.star_def, conjPow_star_comm]
      congr 3; ring
    have hStep : zDelta (Fin.append h₁ h₂) f x = zDelta (Fin.tail h₁) (zDelta1 (h₁ 0) (zDelta h₂ f)) x := by
      rw [hCast, zDelta_cons, ih (Fin.tail h₁) (zDelta1 (h₁ 0) f) x]
      have hFun : zDelta h₂ (zDelta1 (h₁ 0) f) = zDelta1 (h₁ 0) (zDelta h₂ f) := by
        funext y; exact hComm1 (h₁ 0) f y
      rw [hFun]
    rw [hStep, ← zDelta_cons]
    have hCons : Fin.cons (α := fun _ => ZMod M) (h₁ 0) (Fin.tail h₁) = h₁ := by
      ext i; cases i using Fin.cases <;> rfl
    rw [hCons]

/-- Complex Gowers `U^s` moment on `ZMod M`: `E_{x, h₁, ..., h_s ∈ ZMod M} (Δ_h f)(x)`. -/
def gUC (M s : ℕ) [NeZero M] (f : ZMod M → ℂ) : ℂ :=
  ((((M : ℝ) ^ (s + 1))⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, ∑ h : Fin s → ZMod M, zDelta h f x

/-- Real Gowers `U^s` moment `‖f‖_{U^s(ZMod M)} ^ (2 ^ s)` on `ZMod M`. -/
def gU (M s : ℕ) [NeZero M] (f : ZMod M → ℂ) : ℝ :=
  (gUC M s f).re

lemma gUC_two_eq_sum_pow_four (M : ℕ) [NeZero M] (f : ZMod M → ℂ) :
    gUC M 2 f = ((∑ a : ZMod M, ‖zHat M f a‖ ^ 4 : ℝ) : ℂ) := by
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hPow4 : ∀ a : ZMod M, ((‖zHat M f a‖ ^ 4 : ℝ) : ℂ) =
      (zHat M f a * star (zHat M f a)) * (zHat M f a * star (zHat M f a)) := by
    intro a
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul]
    congr 1; ring
  rw [Complex.ofReal_sum]
  simp_rw [hPow4]
  have hExpand :
      ∑ a : ZMod M, (zHat M f a * star (zHat M f a)) * (zHat M f a * star (zHat M f a)) =
        ((((M : ℝ) ^ 4)⁻¹ : ℝ) : ℂ) *
          ∑ x₁ : ZMod M, ∑ x₂ : ZMod M, ∑ x₃ : ZMod M, ∑ x₄ : ZMod M,
            f x₁ * star (f x₂) * f x₃ * star (f x₄) *
              ∑ a : ZMod M, zChar M a ((x₂ + x₄) - (x₁ + x₃)) := by
    have hScalar : ((((M : ℝ)⁻¹ : ℝ) : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ)) *
        ((((M : ℝ)⁻¹ : ℝ) : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ)) = ((((M : ℝ) ^ 4)⁻¹ : ℝ) : ℂ) := by
      simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]; ring
    have hEachA (a : ZMod M) :
        (zHat M f a * star (zHat M f a)) * (zHat M f a * star (zHat M f a)) =
          ((((M : ℝ) ^ 4)⁻¹ : ℝ) : ℂ) *
            ∑ x₁ : ZMod M, ∑ x₂ : ZMod M, ∑ x₃ : ZMod M, ∑ x₄ : ZMod M,
              f x₁ * star (f x₂) * f x₃ * star (f x₄) * zChar M a ((x₂ + x₄) - (x₁ + x₃)) := by
      have hStar : star (zHat M f a) =
          (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, star (f x) * zChar M a x := by
        have h1 := (zHat_conj M f (-a)).symm
        rw [neg_neg] at h1
        rw [h1]
        unfold zHat; simp only [neg_neg]
      rw [hStar]
      unfold zHat
      calc
        (((((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x₁ : ZMod M, f x₁ * zChar M (-a) x₁) *
            ((((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x₂ : ZMod M, star (f x₂) * zChar M a x₂)) *
            (((((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x₃ : ZMod M, f x₃ * zChar M (-a) x₃) *
              ((((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x₄ : ZMod M, star (f x₄) * zChar M a x₄))
            = ((((M : ℝ) ^ 4)⁻¹ : ℝ) : ℂ) *
                (((∑ x₁ : ZMod M, f x₁ * zChar M (-a) x₁) *
                  (∑ x₂ : ZMod M, star (f x₂) * zChar M a x₂)) *
                  ((∑ x₃ : ZMod M, f x₃ * zChar M (-a) x₃) *
                    (∑ x₄ : ZMod M, star (f x₄) * zChar M a x₄))) := by rw [← hScalar]; ring
        _ = _ := by
              have hS2 (g₁ g₂ : ZMod M → ℂ) :
                  (∑ x, g₁ x) * (∑ y, g₂ y) = ∑ x, ∑ y, g₁ x * g₂ y := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
              congr 1
              rw [hS2 (fun x => f x * zChar M (-a) x) (fun y => star (f y) * zChar M a y),
                Finset.sum_mul]
              refine Finset.sum_congr rfl fun x₁ _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x₂ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x₃ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x₄ _ => ?_
              rw [zChar_sub_right, zChar_add_right, zChar_add_right, star_mul',
                ← zChar_neg_left, ← zChar_neg_left]
              ring
    rw [Finset.sum_congr rfl fun a _ => hEachA a, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₄ _ => ?_
    rw [Finset.mul_sum]
  rw [hExpand]
  have hCollapse :
      ∑ x₁ : ZMod M, ∑ x₂ : ZMod M, ∑ x₃ : ZMod M, ∑ x₄ : ZMod M,
          f x₁ * star (f x₂) * f x₃ * star (f x₄) *
            ∑ a : ZMod M, zChar M a ((x₂ + x₄) - (x₁ + x₃)) =
        (M : ℂ) * ∑ x : ZMod M, ∑ h₁ : ZMod M, ∑ h₂ : ZMod M,
          f x * star (f (x + h₁)) * f (x + h₁ + h₂) * star (f (x + h₂)) := by
    have hInner (x₁ x₂ x₃ : ZMod M) :
        ∑ x₄ : ZMod M, f x₁ * star (f x₂) * f x₃ * star (f x₄) *
            ∑ a : ZMod M, zChar M a ((x₂ + x₄) - (x₁ + x₃)) =
          (M : ℂ) * (f x₁ * star (f x₂) * f x₃ * star (f (x₁ + x₃ - x₂))) := by
      have hOrtho (x₄ : ZMod M) :
          ∑ a : ZMod M, zChar M a ((x₂ + x₄) - (x₁ + x₃)) =
            if x₄ = x₁ + x₃ - x₂ then (M : ℂ) else 0 := by
        have hS : ∑ a : ZMod M, zChar M a ((x₂ + x₄) - (x₁ + x₃)) =
            ∑ a : ZMod M, zChar M ((x₂ + x₄) - (x₁ + x₃)) a :=
          Finset.sum_congr rfl fun a _ => zChar_symm M a _
        rw [hS, sum_zChar]
        by_cases hEq : x₄ = x₁ + x₃ - x₂
        · subst hEq; simp
        · have hne : x₂ + x₄ - (x₁ + x₃) ≠ 0 := by
            intro h0; apply hEq
            calc x₄ = x₂ + x₄ - (x₁ + x₃) + (x₁ + x₃ - x₂) := by ring
              _ = x₁ + x₃ - x₂ := by rw [h0, zero_add]
          simp only [eq_false hEq, eq_false hne, ↓reduceIte]
      simp_rw [hOrtho]
      rw [Finset.sum_eq_single (x₁ + x₃ - x₂)]
      · simp; ring
      · intro x₄ _ hne; simp only [eq_false hne, ↓reduceIte, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hInner, ← Finset.mul_sum]
    refine congrArg ((M : ℂ) * ·) ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_bij (fun x₂ _ => x₂ - x) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => sub_left_inj.mp h) (fun h₁ _ => ⟨x + h₁, Finset.mem_univ _, by ring⟩)
      (fun x₂ _ => ?_)
    refine Finset.sum_bij (fun x₃ _ => x₃ - x₂) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => sub_left_inj.mp h) (fun h₂ _ => ⟨x₂ + h₂, Finset.mem_univ _, by ring⟩)
      (fun x₃ _ => ?_)
    have e1 : x + (x₂ - x) = x₂ := by ring
    have e2 : x₂ + (x₃ - x₂) = x₃ := by ring
    have e3 : x + x₃ - x₂ = x + (x₃ - x₂) := by ring
    rw [e1, e2, e3]
  rw [hCollapse]
  unfold gUC
  have hScalar : ((((M : ℝ) ^ 4)⁻¹ : ℝ) : ℂ) * (M : ℂ) = ((((M : ℝ) ^ (2 + 1))⁻¹ : ℝ) : ℂ) := by
    simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
    field_simp [hMne]
  rw [← mul_assoc, hScalar]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  let e2 : (Fin 2 → ZMod M) ≃ ZMod M × ZMod M :=
    { toFun := fun h => (h 0, h 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun h => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b⟩ => by ext <;> rfl }
  rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
  have hCons : e2.symm (h₁, h₂) = Fin.cons (α := fun _ => ZMod M) h₁
      (Fin.cons (α := fun _ => ZMod M) h₂ Fin.elim0) := by
    ext i; fin_cases i <;> rfl
  rw [hCons, zDelta_cons, zDelta_cons, zDelta_zero]
  unfold zDelta1
  rw [star_mul', star_star]
  have hComm : x + h₂ + h₁ = x + h₁ + h₂ := by ring
  rw [hComm]; ring

lemma gU_two_eq_sum_pow_four (M : ℕ) [NeZero M] (f : ZMod M → ℂ) :
    gU M 2 f = ∑ a : ZMod M, ‖zHat M f a‖ ^ 4 := by
  unfold gU
  rw [gUC_two_eq_sum_pow_four, Complex.ofReal_re]

lemma gUC_add_eq (M k m : ℕ) [NeZero M] (f : ZMod M → ℂ) :
    gUC M (k + m) f = ((((M : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * ∑ h : Fin k → ZMod M, gUC M m (zDelta h f) := by
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  unfold gUC
  rw [← Finset.mul_sum, ← mul_assoc]
  have hSc : ((((M : ℝ) ^ (k + m + 1))⁻¹ : ℝ) : ℂ) =
      ((((M : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * ((((M : ℝ) ^ (m + 1))⁻¹ : ℝ) : ℂ) := by
    simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
    rw [show k + m + 1 = k + (m + 1) by omega, pow_add, mul_inv]
  rw [hSc]
  congr 1
  rw [Finset.sum_comm]
  let ekm : (Fin (k + m) → ZMod M) ≃ (Fin k → ZMod M) × (Fin m → ZMod M) :=
    { toFun := fun h => (fun i => h (Fin.castAdd m i), fun j => h (Fin.natAdd k j))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun h => by
        ext i; cases i using Fin.addCases with
        | left j => simp [Fin.append_left]
        | right j => simp [Fin.append_right]
      right_inv := fun ⟨a, b⟩ => by
        ext i <;> simp [Fin.append_left, Fin.append_right] }
  have hSwapKM :
      ∑ h : Fin (k + m) → ZMod M, ∑ x : ZMod M, zDelta h f x =
        ∑ h₁ : Fin k → ZMod M, ∑ h₂ : Fin m → ZMod M, ∑ x : ZMod M, zDelta h₂ (zDelta h₁ f) x := by
    let eSw : (Fin (k + m) → ZMod M) ≃ (Fin (m + k) → ZMod M) :=
      { toFun := fun h i => h (Fin.cast (Nat.add_comm m k) i)
        invFun := fun h i => h (Fin.cast (Nat.add_comm k m) i)
        left_inv := fun h => by ext i; rfl
        right_inv := fun h => by ext i; rfl }
    have hDelSw : ∀ h x, zDelta (eSw h) f x = zDelta h f x := fun h x => by
      unfold zDelta
      let eB : (Fin (m + k) → Bool) ≃ (Fin (k + m) → Bool) :=
        { toFun := fun ω i => ω (Fin.cast (Nat.add_comm k m) i)
          invFun := fun ω i => ω (Fin.cast (Nat.add_comm m k) i)
          left_inv := fun ω => by ext i; rfl
          right_inv := fun ω => by ext i; rfl }
      rw [← Equiv.prod_comp eB.symm]
      refine Finset.prod_congr rfl fun ω _ => ?_
      have hbw : Peluse.boolWeight (eB.symm ω) = Peluse.boolWeight ω := by
        unfold Peluse.boolWeight
        refine Finset.card_bij (fun i _ => Fin.cast (Nat.add_comm m k) i)
          (fun i hi => by simpa [eB] using hi)
          (fun _ _ _ _ h => Fin.cast_injective _ h)
          (fun j hj => ⟨Fin.cast (Nat.add_comm k m) j, by simpa [eB] using hj, by ext; rfl⟩)
      have hsum : ∑ i : Fin (m + k), (if eB.symm ω i then eSw h i else 0) =
          ∑ i : Fin (k + m), (if ω i then h i else 0) :=
        Finset.sum_bij (fun i _ => Fin.cast (Nat.add_comm m k) i)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.cast_injective _ h)
          (fun j _ => ⟨Fin.cast (Nat.add_comm k m) j, Finset.mem_univ _, by ext; rfl⟩)
          (fun i _ => by simp [eB, eSw])
      rw [hbw, hsum]
    have hE1 : ∑ h : Fin (k + m) → ZMod M, ∑ x : ZMod M, zDelta h f x =
        ∑ h : Fin (m + k) → ZMod M, ∑ x : ZMod M, zDelta h f x := by
      rw [← Equiv.sum_comp eSw]
      exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun x _ => (hDelSw h x).symm
    let emk : (Fin (m + k) → ZMod M) ≃ (Fin m → ZMod M) × (Fin k → ZMod M) :=
      { toFun := fun h => (fun i => h (Fin.castAdd k i), fun j => h (Fin.natAdd m j))
        invFun := fun p => Fin.append p.1 p.2
        left_inv := fun h => by
          ext i; cases i using Fin.addCases with
          | left j => simp [Fin.append_left]
          | right j => simp [Fin.append_right]
        right_inv := fun ⟨a, b⟩ => by
          ext i <;> simp [Fin.append_left, Fin.append_right] }
    rw [hE1, ← Equiv.sum_comp emk.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ =>
      Finset.sum_congr rfl fun x _ => ?_
    dsimp only [emk, Equiv.coe_fn_symm_mk]
    exact zDelta_append h₂ h₁ f x
  rw [hSwapKM]
  refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm

lemma gUC_real_nonneg (M s : ℕ) [NeZero M] (hs : 2 ≤ s) (f : ZMod M → ℂ) :
    (gUC M s f).im = 0 ∧ 0 ≤ gU M s f := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
  rw [gUC_add_eq]
  simp_rw [gUC_two_eq_sum_pow_four]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_mul]
  refine ⟨Complex.ofReal_im _, ?_⟩
  unfold gU
  rw [gUC_add_eq]
  simp_rw [gUC_two_eq_sum_pow_four]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)

lemma gU_add_two_le_max_hat_sq (M r : ℕ) [NeZero M] {f : ZMod M → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (φ : (Fin r → ZMod M) → ZMod M)
    (hMax : ∀ (h : Fin r → ZMod M) (a : ZMod M), ‖zHat M (zDelta h f) a‖ ≤ ‖zHat M (zDelta h f) (φ h)‖) :
    gU M (r + 2) f ≤ ((M : ℝ) ^ r)⁻¹ * ∑ h : Fin r → ZMod M, ‖zHat M (zDelta h f) (φ h)‖ ^ 2 := by
  unfold gU
  rw [gUC_add_eq]
  simp_rw [gUC_two_eq_sum_pow_four]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_) (by positivity)
  have hL2 : ∑ a : ZMod M, ‖zHat M (zDelta h f) a‖ ^ 2 ≤ 1 := by
    rw [zParseval]
    have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
    calc
      (M : ℝ)⁻¹ * ∑ x : ZMod M, ‖zDelta h f x‖ ^ 2
          ≤ (M : ℝ)⁻¹ * ∑ _x : ZMod M, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (inv_nonneg.mpr hMPos.le)
            have h1 := norm_zDelta_le_one h hf x
            nlinarith [norm_nonneg (zDelta h f x)]
      _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ hMPos.ne']
  calc
    ∑ a : ZMod M, ‖zHat M (zDelta h f) a‖ ^ 4
        ≤ ∑ a : ZMod M, ‖zHat M (zDelta h f) (φ h)‖ ^ 2 * ‖zHat M (zDelta h f) a‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hSq : ‖zHat M (zDelta h f) a‖ ^ 2 ≤ ‖zHat M (zDelta h f) (φ h)‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hMax h a) 2
          calc
            ‖zHat M (zDelta h f) a‖ ^ 4 = ‖zHat M (zDelta h f) a‖ ^ 2 * ‖zHat M (zDelta h f) a‖ ^ 2 := by ring
            _ ≤ ‖zHat M (zDelta h f) (φ h)‖ ^ 2 * ‖zHat M (zDelta h f) a‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hSq (sq_nonneg _)
    _ = ‖zHat M (zDelta h f) (φ h)‖ ^ 2 * ∑ a : ZMod M, ‖zHat M (zDelta h f) a‖ ^ 2 := by
          rw [← Finset.mul_sum]
    _ ≤ ‖zHat M (zDelta h f) (φ h)‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)
    _ = ‖zHat M (zDelta h f) (φ h)‖ ^ 2 := mul_one _


/-! ### 4. Zero-Wraparound Local Box-Norm Embedding into `ZMod M` (Astra `1038Z` §3) -/

/-- Zero-extended periodization of `f : ℤ → ℂ` (supported on `[a, a + L - 1]`) onto `ZMod M`. -/
def periodizeIcc (M : ℕ) [NeZero M] (a : ℤ) (L : ℕ) (f : ℤ → ℂ) (z : ZMod M) : ℂ :=
  if z.val < L then f (a + (z.val : ℤ)) else 0

lemma norm_periodizeIcc_le_one {M L : ℕ} [NeZero M] {a : ℤ} {f : ℤ → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (z : ZMod M) : ‖periodizeIcc M a L f z‖ ≤ 1 := by
  unfold periodizeIcc
  split_ifs
  · exact hf _
  · rw [norm_zero]; exact zero_le_one

/-- Exact no-wraparound identity on `ZMod M` when `L + B < M`. -/
lemma periodizeIcc_add_int {M L B : ℕ} [NeZero M] {a : ℤ} {f : ℤ → ℂ}
    (hSupp : ∀ n : ℤ, n ∉ Finset.Icc a (a + (L : ℤ) - 1) → f n = 0)
    (hPad : L + B < M) {m : ℕ} (hm : m < L) {d : ℤ} (hd : |d| ≤ (B : ℤ)) :
    periodizeIcc M a L f ((m : ZMod M) + (d : ZMod M)) = f (a + (m : ℤ) + d) := by
  have hMpos : 0 < M := NeZero.pos M
  have hCastEq : ((m : ZMod M) + (d : ZMod M)) = (((m : ℤ) + d : ℤ) : ZMod M) := by push_cast; rfl
  rw [hCastEq]
  unfold periodizeIcc
  have hMod : ((((m : ℤ) + d : ℤ) : ZMod M).val : ℤ) = ((m : ℤ) + d) % (M : ℤ) := ZMod.val_intCast _
  have hdBounds := abs_le.mp hd
  by_cases hIn : 0 ≤ (m : ℤ) + d ∧ (m : ℤ) + d < (L : ℤ)
  · have hSmall : ((m : ℤ) + d) % (M : ℤ) = (m : ℤ) + d :=
      Int.emod_eq_of_lt hIn.1 (by omega)
    have hVal : ((((m : ℤ) + d : ℤ) : ZMod M).val : ℤ) = (m : ℤ) + d := by rw [hMod, hSmall]
    have hLtL : (((m : ℤ) + d : ℤ) : ZMod M).val < L := by omega
    simp only [eq_true hLtL, ↓reduceIte]
    rw [hVal]; congr 1; ring
  · have hNotSupp : a + (m : ℤ) + d ∉ Finset.Icc a (a + (L : ℤ) - 1) := by
      intro hMem; rcases Finset.mem_Icc.mp hMem with ⟨h1, h2⟩
      exact hIn ⟨by omega, by omega⟩
    rw [hSupp _ hNotSupp]
    have hNotLt : ¬ ((((m : ℤ) + d : ℤ) : ZMod M).val < L) := by
      by_cases hNeg : (m : ℤ) + d < 0
      · have hAdd : ((m : ℤ) + d) % (M : ℤ) = (m : ℤ) + d + (M : ℤ) := by
          rw [← Int.add_emod_right ((m : ℤ) + d) (M : ℤ)]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        omega
      · have hGeL : (L : ℤ) ≤ (m : ℤ) + d := by omega
        have hSmall : ((m : ℤ) + d) % (M : ℤ) = (m : ℤ) + d :=
          Int.emod_eq_of_lt (by omega) (by omega)
        omega
    simp only [eq_false hNotLt, ↓reduceIte]

/-- Difference distribution `ν(k) = ∑_{u : ZMod M} μ(u) * μ(u + k)` on `ZMod M`. -/
private def zDiffDist (M : ℕ) [NeZero M] (μ : ZMod M → ℝ) (k : ZMod M) : ℝ :=
  ∑ u : ZMod M, μ u * μ (u + k)

/-- Weighted box moment on `ZMod M` for axis weights `ν : Fin s → ZMod M → ℝ`. -/
private def zBoxPow (M : ℕ) [NeZero M] {s : ℕ} (ν : Fin s → ZMod M → ℝ) (g : ZMod M → ℂ) : ℂ :=
  ∑ h : Fin s → ZMod M, ((∏ i : Fin s, ν i (h i) : ℝ) : ℂ) * ∑ x : ZMod M, zDelta h g x

private lemma zBoxPow_one_nonneg (M : ℕ) [NeZero M] (μ : ZMod M → ℝ) (g : ZMod M → ℂ) :
    (zBoxPow M (fun _ : Fin 1 => zDiffDist M μ) g).im = 0 ∧
      0 ≤ (zBoxPow M (fun _ : Fin 1 => zDiffDist M μ) g).re := by
  have hEq : zBoxPow M (fun _ : Fin 1 => zDiffDist M μ) g =
      ((∑ x : ZMod M, ‖∑ u : ZMod M, ((μ u : ℝ) : ℂ) * g (x + u)‖ ^ 2 : ℝ) : ℂ) := by
    unfold zBoxPow zDiffDist
    let e1 : (Fin 1 → ZMod M) ≃ ZMod M := Equiv.funUnique (Fin 1) (ZMod M)
    rw [← Equiv.sum_comp e1.symm]
    have hDelta1 : ∀ k x : ZMod M, zDelta (e1.symm k) g x = g x * star (g (x + k)) := by
      intro k x
      have hCons : e1.symm k = Fin.cons (α := fun _ => ZMod M) k Fin.elim0 := by
        ext i; fin_cases i; rfl
      rw [hCons, zDelta_cons, zDelta_zero]; rfl
    simp_rw [Fin.prod_univ_one, hDelta1]
    have hSym : ∀ k : ZMod M, e1.symm k 0 = k := fun _ => rfl
    simp_rw [hSym, Complex.ofReal_sum]
    have hRHS :
        ∑ x : ZMod M, ((‖∑ u : ZMod M, ((μ u : ℝ) : ℂ) * g (x + u)‖ ^ 2 : ℝ) : ℂ) =
          ∑ x : ZMod M, ∑ u : ZMod M, ∑ v : ZMod M,
            ((μ u * μ v : ℝ) : ℂ) * (g (x + u) * star (g (x + v))) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum (starRingEnd ℂ), Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, Complex.ofReal_mul]; ring
    rw [hRHS]
    calc
      ∑ k : ZMod M, (∑ u : ZMod M, ((μ u * μ (u + k) : ℝ) : ℂ)) *
          ∑ x : ZMod M, g x * star (g (x + k))
          = ∑ k : ZMod M, ∑ u : ZMod M, ∑ x : ZMod M,
              ((μ u * μ (u + k) : ℝ) : ℂ) * (g x * star (g (x + k))) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ u : ZMod M, ∑ k : ZMod M, ∑ x : ZMod M,
            ((μ u * μ (u + k) : ℝ) : ℂ) * (g (x + u) * star (g (x + (u + k)))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k _ => ?_
            refine Finset.sum_bij (fun x _ => x - u) (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => sub_left_inj.mp h) (fun y _ => ⟨y + u, Finset.mem_univ _, by ring⟩)
              (fun x _ => ?_)
            have h1 : x - u + u = x := by ring
            have h2 : x - u + (u + k) = x + k := by ring
            rw [h1, h2]
      _ = ∑ u : ZMod M, ∑ v : ZMod M, ∑ x : ZMod M,
            ((μ u * μ v : ℝ) : ℂ) * (g (x + u) * star (g (x + v))) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            refine Finset.sum_bij (fun k _ => u + k) (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => add_left_cancel h) (fun v _ => ⟨v - u, Finset.mem_univ _, by ring⟩)
              (fun _ _ => rfl)
      _ = ∑ x : ZMod M, ∑ u : ZMod M, ∑ v : ZMod M,
            ((μ u * μ v : ℝ) : ℂ) * (g (x + u) * star (g (x + v))) := by
            have h1 : ∀ u : ZMod M,
                ∑ v : ZMod M, ∑ x : ZMod M, ((μ u * μ v : ℝ) : ℂ) * (g (x + u) * star (g (x + v))) =
                  ∑ x : ZMod M, ∑ v : ZMod M, ((μ u * μ v : ℝ) : ℂ) * (g (x + u) * star (g (x + v))) :=
              fun _ => Finset.sum_comm
            simp_rw [h1]; exact Finset.sum_comm
  rw [hEq]
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _⟩

private lemma zBoxPow_nonneg (M : ℕ) [NeZero M] : ∀ {s : ℕ}, 1 ≤ s →
    ∀ (μ : Fin s → ZMod M → ℝ) (g : ZMod M → ℂ),
      (∀ i k, 0 ≤ μ i k) →
      (zBoxPow M (fun i => zDiffDist M (μ i)) g).im = 0 ∧
        0 ≤ (zBoxPow M (fun i => zDiffDist M (μ i)) g).re
  | 0, hs, _, _, _ => by omega
  | 1, _, μ, g, _ => by
    have hEq : (fun i : Fin 1 => zDiffDist M (μ i)) = (fun _ : Fin 1 => zDiffDist M (μ 0)) := by
      ext i; fin_cases i; rfl
    rw [hEq]; exact zBoxPow_one_nonneg M (μ 0) g
  | s + 2, _, μ, g, hμ => by
    let eCons : (Fin (s + 2) → ZMod M) ≃ ZMod M × (Fin (s + 1) → ZMod M) :=
      { toFun := fun h => (h 0, Fin.tail h)
        invFun := fun p => Fin.cons (α := fun _ => ZMod M) p.1 p.2
        left_inv := fun h => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨a, b⟩ => by ext <;> rfl }
    have hSplit :
        zBoxPow M (fun i => zDiffDist M (μ i)) g =
          ∑ k : ZMod M, ((zDiffDist M (μ 0) k : ℝ) : ℂ) *
            zBoxPow M (fun i : Fin (s + 1) => zDiffDist M (μ i.succ)) (zDelta1 k g) := by
      unfold zBoxPow
      rw [← Equiv.sum_comp eCons.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      dsimp only [eCons, Equiv.coe_fn_symm_mk]
      rw [Fin.prod_univ_succ, Complex.ofReal_mul, mul_assoc]
      simp only [Fin.cons_zero, Fin.cons_succ]
      congr 2
      exact Finset.sum_congr rfl fun x _ => zDelta_cons k h g x
    rw [hSplit]
    have hIH : ∀ k : ZMod M,
        (zBoxPow M (fun i : Fin (s + 1) => zDiffDist M (μ i.succ)) (zDelta1 k g)).im = 0 ∧
          0 ≤ (zBoxPow M (fun i : Fin (s + 1) => zDiffDist M (μ i.succ)) (zDelta1 k g)).re :=
      fun k => zBoxPow_nonneg M (Nat.succ_pos s) (fun i => μ i.succ) (zDelta1 k g) (fun i => hμ i.succ)
    have hDnn : ∀ k : ZMod M, 0 ≤ zDiffDist M (μ 0) k := fun k =>
      Finset.sum_nonneg fun u _ => mul_nonneg (hμ 0 u) (hμ 0 (u + k))
    constructor
    · rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Complex.im_ofReal_mul, (hIH k).1, mul_zero]
    · rw [Complex.re_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      rw [Complex.re_ofReal_mul]
      exact mul_nonneg (hDnn k) (hIH k).2

/-- Axis-by-axis monotonicity for `zBoxPow` on `ZMod M` (`s ≥ 2`): if `zDiffDist M (μ₁ i) ≤ C * zDiffDist M (μ₂ i)`
pointwise for every axis `i`, then `zBoxPow(μ₁) ≤ C ^ s * zBoxPow(μ₂)`. -/
private lemma zBoxPow_mono_axes {M s : ℕ} [NeZero M] (hs : 2 ≤ s) {C : ℝ} (hC : 0 ≤ C)
    (μ₁ μ₂ : Fin s → ZMod M → ℝ) (hμ₁ : ∀ i k, 0 ≤ μ₁ i k) (hμ₂ : ∀ i k, 0 ≤ μ₂ i k)
    (hLe : ∀ i k, zDiffDist M (μ₁ i) k ≤ C * zDiffDist M (μ₂ i) k) (g : ZMod M → ℂ) :
    (zBoxPow M (fun i => zDiffDist M (μ₁ i)) g).re ≤
      C ^ s * (zBoxPow M (fun i => zDiffDist M (μ₂ i)) g).re := by
  -- Swap axis `0, 1, ..., j - 1` from `μ₁` to `μ₂` by induction on `j ≤ s`!
  let mix (j : ℕ) (i : Fin s) : ZMod M → ℝ := if i.val < j then μ₂ i else μ₁ i
  have hMixNn : ∀ j i k, 0 ≤ mix j i k := fun j i k => by
    dsimp [mix]; split_ifs
    · exact hμ₂ i k
    · exact hμ₁ i k
  have hStep : ∀ j : ℕ, j < s →
      (zBoxPow M (fun i => zDiffDist M (mix j i)) g).re ≤
        C * (zBoxPow M (fun i => zDiffDist M (mix (j + 1) i)) g).re := by
    intro j hj
    let idx : Fin s := ⟨j, hj⟩
    -- Permute `idx` to coordinate `0` via `Equiv.swap 0 idx`!
    let σ : Fin s ≃ Fin s := Equiv.swap ⟨0, by omega⟩ idx
    have hPerm (ν : Fin s → ZMod M → ℝ) :
        zBoxPow M ν g = zBoxPow M (fun i => ν (σ i)) g := by
      unfold zBoxPow
      let eH : (Fin s → ZMod M) ≃ (Fin s → ZMod M) := Equiv.piCongrLeft' (fun _ => ZMod M) σ
      rw [← Equiv.sum_comp eH]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hProd : ∏ i : Fin s, ν i (eH h i) = ∏ i : Fin s, ν (σ i) (h i) := by
        rw [← Equiv.prod_comp σ]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hApply : eH h (σ i) = h i := by simp [eH, Equiv.piCongrLeft']
        rw [hApply]
      have hDel : ∀ x : ZMod M, zDelta (eH h) g x = zDelta h g x := fun x => by
        unfold zDelta
        let eB : (Fin s → Bool) ≃ (Fin s → Bool) := Equiv.piCongrLeft' (fun _ => Bool) σ
        rw [← Equiv.prod_comp eB]
        refine Finset.prod_congr rfl fun ω _ => ?_
        have hbw : Peluse.boolWeight (eB ω) = Peluse.boolWeight ω := by
          unfold Peluse.boolWeight
          refine Finset.card_bij (fun i _ => σ.symm i)
            (fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              have hA : eB ω i = ω (σ.symm i) := by
                simp [eB]
              rwa [hA] at hi)
            (fun _ _ _ _ h => σ.symm.injective h)
            (fun i hi => ⟨σ i, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              have hA : eB ω (σ i) = ω i := by simp [eB, Equiv.piCongrLeft']
              rwa [hA], by simp⟩)
        have hSum : ∑ i : Fin s, (if eB ω i then eH h i else 0) =
            ∑ i : Fin s, (if ω i then h i else 0) := by
          rw [← Equiv.sum_comp σ]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hA1 : eB ω (σ i) = ω i := by simp [eB, Equiv.piCongrLeft']
          have hA2 : eH h (σ i) = h i := by simp [eH, Equiv.piCongrLeft']
          rw [hA1, hA2]
        rw [hbw, hSum]
      rw [hProd]
      congr 1; exact Finset.sum_congr rfl fun x _ => hDel x
    rw [hPerm (fun i => zDiffDist M (mix j i)), hPerm (fun i => zDiffDist M (mix (j + 1) i))]
    obtain ⟨m, hm⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    subst hm
    have hm1 : 1 ≤ m := by omega
    let eCons : (Fin (m + 1) → ZMod M) ≃ ZMod M × (Fin m → ZMod M) :=
      { toFun := fun h => (h 0, Fin.tail h)
        invFun := fun p => Fin.cons (α := fun _ => ZMod M) p.1 p.2
        left_inv := fun h => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨a, b⟩ => by ext <;> rfl }
    have hSplit (ν : Fin (m + 1) → ZMod M → ℝ) :
        (zBoxPow M ν g).re =
          ∑ k : ZMod M, ν 0 k * (zBoxPow M (fun i : Fin m => ν i.succ) (zDelta1 k g)).re := by
      have hC : zBoxPow M ν g =
          ∑ k : ZMod M, ((ν 0 k : ℝ) : ℂ) * zBoxPow M (fun i : Fin m => ν i.succ) (zDelta1 k g) := by
        unfold zBoxPow
        rw [← Equiv.sum_comp eCons.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        dsimp only [eCons, Equiv.coe_fn_symm_mk]
        rw [Fin.prod_univ_succ, Complex.ofReal_mul, mul_assoc]
        simp only [Fin.cons_zero, Fin.cons_succ]
        congr 2; exact Finset.sum_congr rfl fun x _ => zDelta_cons k h g x
      rw [hC, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => Complex.re_ofReal_mul _ _
    rw [hSplit, hSplit, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hTailEq : (fun i : Fin m => zDiffDist M (mix j (σ i.succ))) =
        (fun i : Fin m => zDiffDist M (mix (j + 1) (σ i.succ))) := by
      ext i z
      have hNe : σ i.succ ≠ idx := by
        intro hEq
        have h0 : σ 0 = idx := Equiv.swap_apply_left _ _
        have hInj := σ.injective (hEq.trans h0.symm)
        exact Fin.succ_ne_zero i hInj
      have hValNe : (σ i.succ).val ≠ j := fun h => hNe (Fin.ext h)
      dsimp [mix]
      by_cases hlt : (σ i.succ).val < j
      · have hlt2 : (σ i.succ).val < j + 1 := by omega
        simp only [eq_true hlt, eq_true hlt2, ↓reduceIte]
      · have hlt2 : ¬ ((σ i.succ).val < j + 1) := by omega
        simp only [eq_false hlt, eq_false hlt2, ↓reduceIte]
    rw [hTailEq]
    have hInnerNn : 0 ≤ (zBoxPow M (fun i : Fin m => zDiffDist M (mix (j + 1) (σ i.succ))) (zDelta1 k g)).re :=
      (zBoxPow_nonneg M hm1 (fun i => mix (j + 1) (σ i.succ)) (zDelta1 k g)
        (fun i => hMixNn (j + 1) (σ i.succ))).2
    have hZero0 : σ 0 = idx := Equiv.swap_apply_left _ _
    have hHead1 : mix j (σ 0) = μ₁ idx := by
      rw [hZero0]; dsimp [mix, idx]; simp
    have hHead2 : mix (j + 1) (σ 0) = μ₂ idx := by
      rw [hZero0]; dsimp [mix, idx]; simp
    rw [hHead1, hHead2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hLe idx k) hInnerNn
  have hInd : ∀ j : ℕ, j ≤ s →
      (zBoxPow M (fun i => zDiffDist M (mix 0 i)) g).re ≤
        C ^ j * (zBoxPow M (fun i => zDiffDist M (mix j i)) g).re := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj1
      have h1 := ih (by omega)
      have h2 := hStep j (by omega)
      calc
        (zBoxPow M (fun i => zDiffDist M (mix 0 i)) g).re
            ≤ C ^ j * (zBoxPow M (fun i => zDiffDist M (mix j i)) g).re := h1
        _ ≤ C ^ j * (C * (zBoxPow M (fun i => zDiffDist M (mix (j + 1) i)) g).re) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg hC j)
        _ = C ^ (j + 1) * (zBoxPow M (fun i => zDiffDist M (mix (j + 1) i)) g).re := by
            rw [pow_succ]; ring
  have h0 : mix 0 = μ₁ := by ext i z; simp [mix]
  have hsEq : mix s = μ₂ := by ext i z; simp [mix, i.isLt]
  have hFin := hInd s le_rfl
  rwa [h0, hsEq] at hFin

/-- **Zero-Wraparound Local Box-Norm Embedding into `ZMod M`** (Astra `1038Z` §3):
For `s ≥ 2`, `1 ≤ L`, `1 ≤ q₀`, `1 ≤ H`, `L + 2 * s * q₀ * H < M`, and `f : ℤ → ℂ` supported on
`[a, a + L - 1]`, the scaled local box moment embeds into `gU M s (periodizeIcc M a L f)` via
`(1 / M) * boxPowR (fun _ : Fin s => (DirWeight.unifIcc 1 H _).scale q₀) f ≤ (M / H)^s * gU M s fPer`. -/
theorem boxPowR_le_gU_zmod {M s L q₀ H : ℕ} [NeZero M] {a : ℤ}
    (hs : 2 ≤ s) (hL : 1 ≤ L) (hq₀ : 1 ≤ q₀) (hH : 1 ≤ H)
    (hPad : L + 2 * s * q₀ * H < M)
    {f : ℤ → ℂ} (hSupp : ∀ n : ℤ, n ∉ Finset.Icc a (a + (L : ℤ) - 1) → f n = 0) :
    let μZ : Peluse.DirWeight := (Peluse.DirWeight.unifIcc 1 (H : ℤ) (by omega)).scale (q₀ : ℤ)
    (M : ℝ)⁻¹ * Peluse.boxPowR (fun _ : Fin s => μZ) f ≤
      ((M : ℝ) / (H : ℝ)) ^ s * gU M s (periodizeIcc M a L f) := by
  intro μZ
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hHPos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  let fPer : ZMod M → ℂ := periodizeIcc M a L f
  -- Define pushforward measure `μ_loc` on `ZMod M` of `μZ` (`1/H` on `{q₀ * u mod M : u ∈ [1, H]}`)
  let qMod : ℤ → ZMod M := fun u => (((q₀ : ℤ) * u : ℤ) : ZMod M)
  let μ_loc : ZMod M → ℝ := fun z =>
    ∑ u ∈ Finset.Icc (1 : ℤ) (H : ℤ), if qMod u = z then (H : ℝ)⁻¹ else 0
  let μ_unif : ZMod M → ℝ := fun _ => (M : ℝ)⁻¹
  have hμLocNn : ∀ z, 0 ≤ μ_loc z := fun z =>
    Finset.sum_nonneg fun u _ => by split_ifs <;> positivity
  have hμUnifNn : ∀ z, 0 ≤ μ_unif z := fun _ => inv_nonneg.mpr hMPos.le
  -- Step 1: Pointwise bound `zDiffDist M μ_loc k ≤ (M / H) * zDiffDist M μ_unif k`!
  have hUnifDiff : ∀ k : ZMod M, zDiffDist M μ_unif k = (M : ℝ)⁻¹ := fun k => by
    unfold zDiffDist; dsimp [μ_unif]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    field_simp [hMPos.ne']
  have hLocSum : ∑ z : ZMod M, μ_loc z = 1 := by
    dsimp [μ_loc]
    rw [Finset.sum_comm]
    have hEach : ∀ u ∈ Finset.Icc (1 : ℤ) (H : ℤ),
        ∑ z : ZMod M, (if qMod u = z then (H : ℝ)⁻¹ else 0) = (H : ℝ)⁻¹ := by
      intro u _
      rw [Finset.sum_eq_single (qMod u)]
      · simp
      · intro z _ hz; simp only [eq_false hz.symm, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, Int.card_Icc]
    have hCard : ((H : ℤ) + 1 - 1).toNat = H := by omega
    rw [hCard, nsmul_eq_mul, mul_inv_cancel₀ hHPos.ne']
  have hLocLe : ∀ z : ZMod M, μ_loc z ≤ (H : ℝ)⁻¹ := by
    intro z
    have hInj : Set.InjOn qMod (Finset.Icc (1 : ℤ) (H : ℤ) : Set ℤ) := by
      intro u₁ hu₁ u₂ hu₂ hEq
      rcases Finset.mem_Icc.mp hu₁ with ⟨h1a, h1b⟩
      rcases Finset.mem_Icc.mp hu₂ with ⟨h2a, h2b⟩
      have hSub : (((q₀ : ℤ) * (u₁ - u₂) : ℤ) : ZMod M) = 0 := by
        have h1 : (q₀ : ℤ) * (u₁ - u₂) = (q₀ : ℤ) * u₁ - (q₀ : ℤ) * u₂ := by ring
        rw [h1, Int.cast_sub]; exact sub_eq_zero.mpr hEq
      have hDvd : (M : ℤ) ∣ (q₀ : ℤ) * (u₁ - u₂) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hSub
      have hAbsLt : |(q₀ : ℤ) * (u₁ - u₂)| < (M : ℤ) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) q₀)]
        have hDiffLe : |u₁ - u₂| ≤ (H : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
        have hMul : (q₀ : ℤ) * |u₁ - u₂| ≤ (q₀ : ℤ) * (H : ℤ) :=
          mul_le_mul_of_nonneg_left hDiffLe (Nat.cast_nonneg (α := ℤ) q₀)
        have hPadZ : (q₀ : ℤ) * (H : ℤ) < (M : ℤ) := by
          have : q₀ * H < M := by nlinarith
          exact_mod_cast this
        linarith
      have hZero : (q₀ : ℤ) * (u₁ - u₂) = 0 := by
        rcases hDvd with ⟨k, hk⟩
        by_contra hne
        have hk0 : k ≠ 0 := fun h0 => hne (by simp [hk, h0])
        have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
        rw [hk, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) M)] at hAbsLt
        nlinarith
      have hq₀Ne : (q₀ : ℤ) ≠ 0 := by exact_mod_cast (show q₀ ≠ 0 by omega)
      have hDiff0 : u₁ - u₂ = 0 := (mul_eq_zero.mp hZero).resolve_left hq₀Ne
      omega
    dsimp [μ_loc]
    by_cases hEx : ∃ u ∈ Finset.Icc (1 : ℤ) (H : ℤ), qMod u = z
    · rcases hEx with ⟨u₀, hu₀, hEq₀⟩
      rw [Finset.sum_eq_single u₀]
      · simp only [eq_true hEq₀, ↓reduceIte]; exact le_rfl
      · intro u hu hne
        have hNeZ : qMod u ≠ z := fun h => hne (hInj hu hu₀ (h.trans hEq₀.symm))
        simp only [eq_false hNeZ, ↓reduceIte]
      · intro h; exact absurd hu₀ h
    · have hZero : ∑ u ∈ Finset.Icc (1 : ℤ) (H : ℤ),
          (if qMod u = z then (H : ℝ)⁻¹ else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hNeZ : qMod u ≠ z := fun h => hEx ⟨u, hu, h⟩
        simp only [eq_false hNeZ, ↓reduceIte]
      rw [hZero]; positivity
  have hDiffBound : ∀ k : ZMod M, zDiffDist M μ_loc k ≤ ((M : ℝ) / (H : ℝ)) * zDiffDist M μ_unif k := by
    intro k
    rw [hUnifDiff, div_mul_eq_mul_div, mul_inv_cancel₀ hMPos.ne', one_div]
    unfold zDiffDist
    calc
      ∑ u : ZMod M, μ_loc u * μ_loc (u + k)
          ≤ ∑ u : ZMod M, μ_loc u * (H : ℝ)⁻¹ :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hLocLe _) (hμLocNn u)
      _ = (∑ u : ZMod M, μ_loc u) * (H : ℝ)⁻¹ := by rw [← Finset.sum_mul]
      _ = (H : ℝ)⁻¹ := by rw [hLocSum, one_mul]
  -- Step 2: Exact zero-wraparound identity `Peluse.boxPow (fun _ => μZ) f = zBoxPow M (fun _ => zDiffDist M μ_loc) fPer`!
  have hExactEmbed :
      Peluse.boxPow (fun _ : Fin s => μZ) f =
        zBoxPow M (fun _ : Fin s => zDiffDist M μ_loc) fPer := by
    -- Expand `Peluse.boxPow` on `Icc 1 H` via `μZ = (unifIcc 1 H).scale q₀`!
    have hSuppEq : ∀ u ∈ Finset.Icc (1 : ℤ) (H : ℤ),
        μZ.w ((q₀ : ℤ) * u) = (H : ℝ)⁻¹ := by
      intro u hu
      dsimp [μZ, Peluse.DirWeight.scale, Peluse.DirWeight.map, Peluse.DirWeight.unifIcc, Peluse.DirWeight.unif]
      have hFilt : (Finset.Icc (1 : ℤ) (H : ℤ)).filter (fun x => (q₀ : ℤ) * x = (q₀ : ℤ) * u) = {u} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hEq⟩
          have hqNe : (q₀ : ℤ) ≠ 0 := by exact_mod_cast (show q₀ ≠ 0 by omega)
          exact mul_left_cancel₀ hqNe hEq
        · rintro rfl; exact ⟨hu, rfl⟩
      rw [hFilt, Finset.sum_singleton, Int.card_Icc]
      simp [hu]
    -- Show BOTH sides equal `((H : ℝ) ^ (2 * s))⁻¹ * ∑ u, u' ∈ [1, H]^s, ∑ x ∈ [0, L-1], Δ_{q₀(u'-u)} f (a + x)`!
    let I_H : Finset ℤ := Finset.Icc (1 : ℤ) (H : ℤ)
    let U : Finset (Fin s → ℤ) := Fintype.piFinset (fun _ : Fin s => I_H)
    have hLHS_eq :
        Peluse.boxPow (fun _ : Fin s => μZ) f =
          ((((H : ℝ) ^ (2 * s))⁻¹ : ℝ) : ℂ) *
            ∑ u ∈ U, ∑ u' ∈ U, ∑ m ∈ Finset.range L,
              ∏ ω : Fin s → Bool, Peluse.conjPow (Peluse.boolWeight ω)
                (f (a + (m : ℤ) + ∑ i : Fin s, if ω i then (q₀ : ℤ) * (u' i - u i) else 0)) := by
      unfold Peluse.boxPow
      let sc : (Fin s → ℤ) → (Fin s → ℤ) := fun u i => (q₀ : ℤ) * u i
      have hScInj : Function.Injective sc := fun u₁ u₂ hEq => by
        ext i
        have hqNe : (q₀ : ℤ) ≠ 0 := by exact_mod_cast (show q₀ ≠ 0 by omega)
        exact mul_left_cancel₀ hqNe (congrFun hEq i)
      have hPiEq : Fintype.piFinset (fun _ : Fin s => μZ.supp) = U.image sc := by
        ext h
        simp only [Fintype.mem_piFinset, Finset.mem_image, U, I_H, μZ,
          Peluse.DirWeight.scale, Peluse.DirWeight.map, Peluse.DirWeight.unifIcc, Peluse.DirWeight.unif]
        constructor
        · intro hh
          choose u hu using hh
          refine ⟨u, fun i => (hu i).1, by ext i; exact (hu i).2⟩
        · rintro ⟨u, hu, rfl⟩ i
          exact ⟨u i, hu i, rfl⟩
      rw [hPiEq, Finset.sum_image (fun a _ b _ h => hScInj h)]
      simp_rw [Finset.sum_image (fun a _ b _ h => hScInj h)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u' hu' => ?_
      have hWt : (∏ i : Fin s, μZ.w (sc u i) * μZ.w (sc u' i)) = ((H : ℝ) ^ (2 * s))⁻¹ := by
        have hTerm : ∀ i : Fin s, μZ.w (sc u i) * μZ.w (sc u' i) = (H : ℝ)⁻¹ * (H : ℝ)⁻¹ := fun i => by
          rw [hSuppEq (u i) (Fintype.mem_piFinset.mp hu i),
            hSuppEq (u' i) (Fintype.mem_piFinset.mp hu' i)]
        simp_rw [hTerm]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, inv_pow, ← mul_inv,
          ← pow_add, show s + s = 2 * s by ring]
      rw [hWt]
      congr 1
      -- Reindex `tsum x` to `m ∈ range L` via `x = a + m - ∑_i q₀ u_i`!
      let shift : ℤ := ∑ i : Fin s, (q₀ : ℤ) * u i
      have hSuppD : Peluse.SupportedOn ((Finset.range L).image (fun m : ℕ => a + (m : ℤ) - shift))
          (Peluse.deltaPrimeVec (sc u) (sc u') f) := by
        intro x hx
        rw [Peluse.deltaPrimeVec_eq_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ (fun _ => false)) ?_
        have hw0 : Peluse.boolWeight (fun _ : Fin s => false) = 0 := by unfold Peluse.boolWeight; simp
        simp only [hw0, Peluse.conjPow_zero, Bool.false_eq_true, ↓reduceIte]
        apply hSupp
        intro hMem
        rcases Finset.mem_Icc.mp hMem with ⟨h1, h2⟩
        have hShiftEq : (∑ i : Fin s, sc u i) = shift := rfl
        rw [hShiftEq] at h1 h2
        apply hx
        refine Finset.mem_image.mpr ⟨(x + shift - a).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        have hGe0 : 0 ≤ x + shift - a := by omega
        have hToNat : ((x + shift - a).toNat : ℤ) = x + shift - a := Int.toNat_of_nonneg hGe0
        rw [hToNat]; ring
      rw [tsum_eq_sum hSuppD, Finset.sum_image (fun m₁ _ m₂ _ h => by omega)]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Peluse.deltaPrimeVec_eq_prod]
      refine Finset.prod_congr rfl fun ω _ => ?_
      congr 2
      have hArg : a + (m : ℤ) - shift + ∑ i : Fin s, (if ω i then sc u' i else sc u i) =
          a + (m : ℤ) + ∑ i : Fin s, (if ω i then (q₀ : ℤ) * (u' i - u i) else 0) := by
        dsimp [shift, sc]
        rw [sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        cases ω i
        · simp
        · simp; ring
      rw [hArg]
    have hRHS_eq :
        zBoxPow M (fun _ : Fin s => zDiffDist M μ_loc) fPer =
          ((((H : ℝ) ^ (2 * s))⁻¹ : ℝ) : ℂ) *
            ∑ u ∈ U, ∑ u' ∈ U, ∑ m ∈ Finset.range L,
              ∏ ω : Fin s → Bool, Peluse.conjPow (Peluse.boolWeight ω)
                (f (a + (m : ℤ) + ∑ i : Fin s, if ω i then (q₀ : ℤ) * (u' i - u i) else 0)) := by
      -- Expand `zDiffDist M μ_loc k = (H^2)⁻¹ * ∑_{u, u' ∈ [1, H]} 1_{q₀*(u' - u) ≡ k (mod M)}`!
      have hDiffFormula : ∀ k : ZMod M,
          zDiffDist M μ_loc k =
            ∑ u ∈ I_H, ∑ u' ∈ I_H,
              if (((q₀ : ℤ) * (u' - u) : ℤ) : ZMod M) = k then (H : ℝ)⁻¹ * (H : ℝ)⁻¹ else 0 := by
        intro k
        unfold zDiffDist; dsimp [μ_loc, I_H]
        have hExpand :
            ∑ z : ZMod M,
                (∑ u ∈ Finset.Icc (1 : ℤ) (H : ℤ), if qMod u = z then (H : ℝ)⁻¹ else 0) *
                  (∑ u' ∈ Finset.Icc (1 : ℤ) (H : ℤ), if qMod u' = z + k then (H : ℝ)⁻¹ else 0) =
              ∑ u ∈ Finset.Icc (1 : ℤ) (H : ℤ), ∑ u' ∈ Finset.Icc (1 : ℤ) (H : ℤ),
                ∑ z : ZMod M,
                  (if qMod u = z then (H : ℝ)⁻¹ else 0) *
                    (if qMod u' = z + k then (H : ℝ)⁻¹ else 0) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
        rw [hExpand]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
        rw [Finset.sum_eq_single (qMod u)]
        · simp only [↓reduceIte]
          have hIff : qMod u' = qMod u + k ↔
              (((q₀ : ℤ) * (u' - u) : ℤ) : ZMod M) = k := by
            have hSub : (((q₀ : ℤ) * (u' - u) : ℤ) : ZMod M) = qMod u' - qMod u := by
              dsimp [qMod]; rw [mul_sub, Int.cast_sub]
            rw [hSub, sub_eq_iff_eq_add']
          by_cases hc : (((q₀ : ℤ) * (u' - u) : ℤ) : ZMod M) = k
          · have hc' := hIff.mpr hc
            simp only [eq_true hc, eq_true hc', ↓reduceIte]
          · have hc' : qMod u' ≠ qMod u + k := fun h => hc (hIff.mp h)
            simp only [eq_false hc, eq_false hc', ↓reduceIte, mul_zero]
        · intro z _ hz; simp only [eq_false hz.symm, ↓reduceIte, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Pull the `∏ i` product of double sums out using `Fintype.piFinset`!
      unfold zBoxPow
      have hProdExp : ∀ h : Fin s → ZMod M,
          ((∏ i : Fin s, zDiffDist M μ_loc (h i) : ℝ) : ℂ) =
            ((((H : ℝ) ^ (2 * s))⁻¹ : ℝ) : ℂ) *
              ∑ u ∈ U, ∑ u' ∈ U,
                if (fun i : Fin s => (((q₀ : ℤ) * (u' i - u i) : ℤ) : ZMod M)) = h then (1 : ℂ) else 0 := by
        intro h
        have hEach : ∀ i : Fin s,
            zDiffDist M μ_loc (h i) =
              ((H : ℝ)⁻¹ * (H : ℝ)⁻¹) *
                ∑ p ∈ I_H ×ˢ I_H, if (((q₀ : ℤ) * (p.2 - p.1) : ℤ) : ZMod M) = h i then (1 : ℝ) else 0 := by
          intro i
          rw [hDiffFormula, Finset.sum_product, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u' _ => by split_ifs <;> ring
        simp_rw [hEach, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hSc : (H : ℝ)⁻¹ ^ s * (H : ℝ)⁻¹ ^ s = ((H : ℝ) ^ (2 * s))⁻¹ := by
          rw [inv_pow, ← mul_inv, ← pow_add, show s + s = 2 * s by ring]
        rw [hSc, Complex.ofReal_mul]
        congr 1
        -- Reindex `p : Fin s → I_H × I_H` to `(u, u') ∈ U ×ˢ U`
        let Pset : Finset (Fin s → ℤ × ℤ) := Fintype.piFinset (fun _ : Fin s => I_H ×ˢ I_H)
        have hSwapU :
            ∑ v ∈ Pset, (∏ i : Fin s, if (((q₀ : ℤ) * ((v i).2 - (v i).1) : ℤ) : ZMod M) = h i then (1 : ℝ) else 0) =
              ∑ u ∈ U, ∑ u' ∈ U,
                if (fun i : Fin s => (((q₀ : ℤ) * (u' i - u i) : ℤ) : ZMod M)) = h then (1 : ℝ) else 0 := by
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun v _ => (fun i => (v i).1, fun i => (v i).2)) ?_ ?_ ?_ ?_
          · intro v hv
            rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
            have hvp := Fintype.mem_piFinset.mp hv
            exact ⟨fun i => (Finset.mem_product.mp (hvp i)).1, fun i => (Finset.mem_product.mp (hvp i)).2⟩
          · intro v₁ _ v₂ _ hEq
            ext i
            · exact congrFun (congrArg Prod.fst hEq) i
            · exact congrFun (congrArg Prod.snd hEq) i
          · rintro ⟨u, u'⟩ huu
            rcases Finset.mem_product.mp huu with ⟨hu, hu'⟩
            refine ⟨fun i => (u i, u' i), Fintype.mem_piFinset.mpr fun i =>
              Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hu i, Fintype.mem_piFinset.mp hu' i⟩, rfl⟩
          · intro v _
            by_cases hEq : (fun i : Fin s => (((q₀ : ℤ) * ((v i).2 - (v i).1) : ℤ) : ZMod M)) = h
            · simp only [eq_true hEq, ↓reduceIte]
              refine Finset.prod_eq_one fun i _ => ?_
              have hi : (((q₀ : ℤ) * ((v i).2 - (v i).1) : ℤ) : ZMod M) = h i := congrFun hEq i
              simp only [eq_true hi, ↓reduceIte]
            · simp only [eq_false hEq, ↓reduceIte]
              have hEx : ∃ i : Fin s, (((q₀ : ℤ) * ((v i).2 - (v i).1) : ℤ) : ZMod M) ≠ h i := by
                by_contra hAll
                apply hEq; ext i
                by_contra hne; exact hAll ⟨i, hne⟩
              rcases hEx with ⟨i, hi⟩
              exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [eq_false hi, ↓reduceIte])
        have hFintypeProd :
            ∏ i : Fin s, ∑ p ∈ I_H ×ˢ I_H, (if (((q₀ : ℤ) * (p.2 - p.1) : ℤ) : ZMod M) = h i then (1 : ℝ) else 0) =
              ∑ v ∈ Pset, ∏ i : Fin s, if (((q₀ : ℤ) * ((v i).2 - (v i).1) : ℤ) : ZMod M) = h i then (1 : ℝ) else 0 := by
          simpa [Pset] using (Finset.prod_univ_sum (t := fun _ : Fin s => I_H ×ˢ I_H)
            (f := fun i p => if (((q₀ : ℤ) * (p.2 - p.1) : ℤ) : ZMod M) = h i then (1 : ℝ) else 0))
        rw [hFintypeProd, hSwapU, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun u' _ => by split_ifs <;> simp
      simp_rw [hProdExp]
      calc
        ∑ h : Fin s → ZMod M,
            (((((H : ℝ) ^ (2 * s))⁻¹ : ℝ) : ℂ) *
              ∑ u ∈ U, ∑ u' ∈ U,
                if (fun i : Fin s => (((q₀ : ℤ) * (u' i - u i) : ℤ) : ZMod M)) = h then (1 : ℂ) else 0) *
              ∑ x : ZMod M, zDelta h fPer x
            = ((((H : ℝ) ^ (2 * s))⁻¹ : ℝ) : ℂ) *
                ∑ u ∈ U, ∑ u' ∈ U,
                  ∑ x : ZMod M, zDelta (fun i : Fin s => (((q₀ : ℤ) * (u' i - u i) : ℤ) : ZMod M)) fPer x := by
              rw [Finset.mul_sum]
              have h1 : ∀ h : Fin s → ZMod M,
                  (((((H : ℝ) ^ (2 * s))⁻¹ : ℝ) : ℂ) *
                    ∑ u ∈ U, ∑ u' ∈ U,
                      if (fun i : Fin s => (((q₀ : ℤ) * (u' i - u i) : ℤ) : ZMod M)) = h then (1 : ℂ) else 0) *
                    ∑ x : ZMod M, zDelta h fPer x =
                  ((((H : ℝ) ^ (2 * s))⁻¹ : ℝ) : ℂ) *
                    ∑ u ∈ U, ∑ u' ∈ U,
                      if (fun i : Fin s => (((q₀ : ℤ) * (u' i - u i) : ℤ) : ZMod M)) = h then
                        ∑ x : ZMod M, zDelta h fPer x else 0 := by
                intro h
                rw [mul_assoc, Finset.sum_mul]
                congr 1; refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun u' _ => by split_ifs <;> simp
              simp_rw [h1, ← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u' _ => ?_
              rw [Finset.sum_eq_single (fun i : Fin s => (((q₀ : ℤ) * (u' i - u i) : ℤ) : ZMod M))]
              · simp
              · intro h _ hne; simp only [eq_false hne.symm, ↓reduceIte]
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = ((((H : ℝ) ^ (2 * s))⁻¹ : ℝ) : ℂ) *
              ∑ u ∈ U, ∑ u' ∈ U, ∑ m ∈ Finset.range L,
                ∏ ω : Fin s → Bool, Peluse.conjPow (Peluse.boolWeight ω)
                  (f (a + (m : ℤ) + ∑ i : Fin s, if ω i then (q₀ : ℤ) * (u' i - u i) else 0)) := by
              congr 1
              refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun u' hu' => ?_
              -- Zero terms for `x.val ≥ L`, and `periodizeIcc_add_int` for `x.val < L`!
              have hFilter :
                  ∑ x : ZMod M, zDelta (fun i : Fin s => (((q₀ : ℤ) * (u' i - u i) : ℤ) : ZMod M)) fPer x =
                    ∑ x ∈ Finset.univ.filter (fun x : ZMod M => x.val < L),
                      zDelta (fun i : Fin s => (((q₀ : ℤ) * (u' i - u i) : ℤ) : ZMod M)) fPer x := by
                refine (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hxNot => ?_).symm
                have hGeL : ¬ (x.val < L) := fun hlt => hxNot (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩)
                unfold zDelta
                refine Finset.prod_eq_zero (Finset.mem_univ (fun _ => false)) ?_
                have hw0 : Peluse.boolWeight (fun _ : Fin s => false) = 0 := by unfold Peluse.boolWeight; simp
                simp only [hw0, Peluse.conjPow_zero, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, add_zero]
                dsimp [fPer, periodizeIcc]; simp only [eq_false hGeL, ↓reduceIte]
              rw [hFilter]
              refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
              · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
              · intro x₁ _ x₂ _ h; exact ZMod.val_injective M h
              · intro m hm
                have hmLt : m < L := Finset.mem_range.mp hm
                have hmM : m < M := by omega
                refine ⟨(m : ZMod M), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  rw [ZMod.val_natCast_of_lt hmM]; exact hmLt⟩, ZMod.val_natCast_of_lt hmM⟩
              · intro x hx
                have hxLt : x.val < L := (Finset.mem_filter.mp hx).2
                unfold zDelta
                refine Finset.prod_congr rfl fun ω _ => ?_
                congr 1
                have hxEq : x = (x.val : ZMod M) := (ZMod.natCast_zmod_val x).symm
                let d : ℤ := ∑ i : Fin s, if ω i then (q₀ : ℤ) * (u' i - u i) else 0
                have hdCast : ∑ i : Fin s, (if ω i then (((q₀ : ℤ) * (u' i - u i) : ℤ) : ZMod M) else 0) =
                    (d : ZMod M) := by
                  dsimp [d]; push_cast
                  refine Finset.sum_congr rfl fun i _ => by cases ω i <;> simp
                have hdAbs : |d| ≤ ((2 * s * q₀ * H : ℕ) : ℤ) := by
                  dsimp [d]
                  calc
                    |∑ i : Fin s, if ω i then (q₀ : ℤ) * (u' i - u i) else 0|
                        ≤ ∑ i : Fin s, |if ω i then (q₀ : ℤ) * (u' i - u i) else 0| :=
                          Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ _i : Fin s, ((q₀ : ℤ) * (H : ℤ)) := by
                          refine Finset.sum_le_sum fun i _ => ?_
                          cases ω i
                          · simp; positivity
                          · simp only [↓reduceIte, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) q₀)]
                            have hu1 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu i)
                            have hu2 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu' i)
                            have hDiff : |u' i - u i| ≤ (H : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
                            exact mul_le_mul_of_nonneg_left hDiff (Nat.cast_nonneg (α := ℤ) q₀)
                    _ = (s : ℤ) * ((q₀ : ℤ) * (H : ℤ)) := by simp
                    _ ≤ ((2 * s * q₀ * H : ℕ) : ℤ) := by push_cast; nlinarith [show (0 : ℤ) ≤ (s : ℤ) * (q₀ : ℤ) * (H : ℤ) by positivity]
                rw [hdCast]
                conv_lhs => rw [hxEq]
                exact periodizeIcc_add_int hSupp hPad hxLt hdAbs
    rw [hLHS_eq, hRHS_eq]
  -- Step 3: Compare `zBoxPow(μ_loc)` to `zBoxPow(μ_unif)` = `M * gUC M s fPer` via `zBoxPow_mono_axes`!
  have hUnifEq : (zBoxPow M (fun _ : Fin s => zDiffDist M μ_unif) fPer).re = (M : ℝ) * gU M s fPer := by
    have hC : zBoxPow M (fun _ : Fin s => zDiffDist M μ_unif) fPer = (M : ℂ) * gUC M s fPer := by
      unfold zBoxPow gUC
      simp_rw [hUnifDiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
        ← Finset.mul_sum]
      rw [← mul_assoc]
      have hSc : ((((M : ℝ) ^ s)⁻¹ : ℝ) : ℂ) = (M : ℂ) * ((((M : ℝ) ^ (s + 1))⁻¹ : ℝ) : ℂ) := by
        simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast, pow_succ]
        have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
        field_simp [hMne]
      rw [hSc, Finset.sum_comm]
    rw [hC]
    unfold gU
    rw [show (M : ℂ) = ((M : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul]
  have hMono := zBoxPow_mono_axes hs (by positivity : (0 : ℝ) ≤ (M : ℝ) / (H : ℝ))
    (fun _ => μ_loc) (fun _ => μ_unif) (fun _ => hμLocNn) (fun _ => hμUnifNn)
    (fun _ => hDiffBound) fPer
  unfold Peluse.boxPowR
  rw [hExactEmbed]
  calc
    (M : ℝ)⁻¹ * (zBoxPow M (fun _ : Fin s => zDiffDist M μ_loc) fPer).re
        ≤ (M : ℝ)⁻¹ * (((M : ℝ) / (H : ℝ)) ^ s * (zBoxPow M (fun _ : Fin s => zDiffDist M μ_unif) fPer).re) :=
          mul_le_mul_of_nonneg_left hMono (inv_nonneg.mpr hMPos.le)
    _ = ((M : ℝ) / (H : ℝ)) ^ s * gU M s fPer := by
          rw [hUnifEq]; field_simp [hMPos.ne']

end

end Conjectures.Goldbach.Ogp07.PeluseExt
