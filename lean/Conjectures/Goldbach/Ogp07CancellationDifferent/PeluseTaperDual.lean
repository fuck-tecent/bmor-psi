import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent.L1Interface

/-!
# Peluse Tapered Dual Slot-Replacement Engine (`PeluseTaperDual`)

Implements the finite tapered Cauchy-Schwarz slot-replacement reduction (eliminating abstract
dual norms, Gowers decomposition, and Hahn-Banach in multi-slot inverse induction):
- Integer linear taper `linTaper Z r : ℤ → ℝ` supported on `[1, Z]`, vanishing at endpoints,
  equal to `1` outside at most `2r` boundary points, and globally `(1/r)`-Lipschitz on `ℤ`.
- Global `q`-step Lipschitz algebra (`IsStepLipschitz`), closed under conjugation, products,
  multiplication by `linTaper Z r`, and lifting to multiples / `Nat.lcm`.
- 1-Finset Cauchy-Schwarz dual lower bound: given `1`-bounded contraction `K` and test `h`
  with `|corrAvg I K h| ≥ δ`, the tapered dual `G = τ · conj(K)` satisfies
  `corrAvg I K G ≥ E_I |G|^2 ≥ δ^2 / 4` and exact conjugate restoration
  `corrAvg I K (τ · conj(ψ)) = star (corrAvg I ψ G)`.
-/

namespace Conjectures.Goldbach.Ogp07.PeluseExt

open Finset
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Integer Linear Taper `linTaper` -/

/-- Piecewise-linear real taper on `ℤ` supported on `[1, Z]` with slope `1 / r` at both ends. -/
def linTaper (Z r : ℕ) (n : ℤ) : ℝ :=
  max 0 (min 1 (min (((n - 1 : ℤ) : ℝ) / (r : ℝ)) (((Z - n : ℤ) : ℝ) / (r : ℝ))))

lemma linTaper_nonneg (Z r : ℕ) (n : ℤ) : 0 ≤ linTaper Z r n :=
  le_max_left _ _

lemma linTaper_le_one (Z r : ℕ) (n : ℤ) : linTaper Z r n ≤ 1 := by
  unfold linTaper
  exact max_le zero_le_one (min_le_left _ _)

lemma linTaper_eq_zero_of_le_one {Z r : ℕ} {n : ℤ} (hn : n ≤ 1) :
    linTaper Z r n = 0 := by
  unfold linTaper
  have h1 : (((n - 1 : ℤ) : ℝ) / (r : ℝ)) ≤ 0 := by
    have hnum : ((n - 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (show n - 1 ≤ 0 by omega)
    exact div_nonpos_of_nonpos_of_nonneg hnum (Nat.cast_nonneg r)
  have h2 : min 1 (min (((n - 1 : ℤ) : ℝ) / (r : ℝ)) (((Z - n : ℤ) : ℝ) / (r : ℝ))) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans h1)
  exact max_eq_left h2

lemma linTaper_eq_zero_of_ge_Z {Z r : ℕ} {n : ℤ} (hn : (Z : ℤ) ≤ n) :
    linTaper Z r n = 0 := by
  unfold linTaper
  have h1 : (((Z - n : ℤ) : ℝ) / (r : ℝ)) ≤ 0 := by
    have hnum : ((Z - n : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (show (Z : ℤ) - n ≤ 0 by omega)
    exact div_nonpos_of_nonpos_of_nonneg hnum (Nat.cast_nonneg r)
  have h2 : min 1 (min (((n - 1 : ℤ) : ℝ) / (r : ℝ)) (((Z - n : ℤ) : ℝ) / (r : ℝ))) ≤ 0 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans h1)
  exact max_eq_left h2

lemma linTaper_eq_zero_of_not_mem {Z r : ℕ} {n : ℤ} (hn : n ∉ Finset.Icc (1 : ℤ) (Z : ℤ)) :
    linTaper Z r n = 0 := by
  rw [Finset.mem_Icc, not_and_or] at hn
  rcases hn with hlt | hgt
  · exact linTaper_eq_zero_of_le_one (by omega)
  · exact linTaper_eq_zero_of_ge_Z (by omega)

lemma linTaper_eq_one_of_interior {Z r : ℕ} (hr : 1 ≤ r) {n : ℤ}
    (hlo : (r : ℤ) + 1 ≤ n) (hhi : n ≤ (Z : ℤ) - (r : ℤ)) :
    linTaper Z r n = 1 := by
  unfold linTaper
  have hrPos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have h1 : (1 : ℝ) ≤ ((n - 1 : ℤ) : ℝ) / (r : ℝ) := by
    rw [one_le_div hrPos]
    exact_mod_cast (show (r : ℤ) ≤ n - 1 by omega)
  have h2 : (1 : ℝ) ≤ ((Z - n : ℤ) : ℝ) / (r : ℝ) := by
    rw [one_le_div hrPos]
    exact_mod_cast (show (r : ℤ) ≤ (Z : ℤ) - n by omega)
  have hmin : min 1 (min (((n - 1 : ℤ) : ℝ) / (r : ℝ)) (((Z - n : ℤ) : ℝ) / (r : ℝ))) = 1 :=
    min_eq_left (le_min h1 h2)
  rw [hmin]
  exact max_eq_right zero_le_one

lemma card_linTaper_ne_one_le (Z r : ℕ) (hr : 1 ≤ r) :
    ((Finset.Icc (1 : ℤ) (Z : ℤ)).filter (fun n => linTaper Z r n ≠ 1)).card ≤ 2 * r := by
  let L : Finset ℤ := Finset.Icc (1 : ℤ) (r : ℤ)
  let R : Finset ℤ := Finset.Icc ((Z : ℤ) - (r : ℤ) + 1) (Z : ℤ)
  have hSub : (Finset.Icc (1 : ℤ) (Z : ℤ)).filter (fun n => linTaper Z r n ≠ 1) ⊆ L ∪ R := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hI, hNe⟩
    rcases Finset.mem_Icc.mp hI with ⟨h1, hZ⟩
    rw [Finset.mem_union]
    by_cases hlo : n ≤ (r : ℤ)
    · exact Or.inl (Finset.mem_Icc.mpr ⟨h1, hlo⟩)
    · by_cases hhi : (Z : ℤ) - (r : ℤ) + 1 ≤ n
      · exact Or.inr (Finset.mem_Icc.mpr ⟨hhi, hZ⟩)
      · exact absurd (linTaper_eq_one_of_interior hr (by omega) (by omega)) hNe
  have hCardL : L.card ≤ r := by
    dsimp [L]
    rw [Int.card_Icc]
    omega
  have hCardR : R.card ≤ r := by
    dsimp [R]
    rw [Int.card_Icc]
    omega
  calc
    ((Finset.Icc (1 : ℤ) (Z : ℤ)).filter (fun n => linTaper Z r n ≠ 1)).card
        ≤ (L ∪ R).card := Finset.card_le_card hSub
    _ ≤ L.card + R.card := Finset.card_union_le L R
    _ ≤ r + r := Nat.add_le_add hCardL hCardR
    _ = 2 * r := by omega

lemma sum_one_sub_linTaper_le (Z r : ℕ) (hr : 1 ≤ r) :
    (∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), (1 - linTaper Z r n)) ≤ 2 * (r : ℝ) := by
  let B := (Finset.Icc (1 : ℤ) (Z : ℤ)).filter (fun n => linTaper Z r n ≠ 1)
  have hEq : (∑ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), (1 - linTaper Z r n)) =
      ∑ n ∈ B, (1 - linTaper Z r n) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h1 : linTaper Z r n = 1
    · simp [h1]
    · simp [h1]
  rw [hEq]
  calc
    (∑ n ∈ B, (1 - linTaper Z r n)) ≤ ∑ _n ∈ B, (1 : ℝ) :=
      Finset.sum_le_sum fun n _ => by linarith [linTaper_nonneg Z r n]
    _ = (B.card : ℝ) := by simp
    _ ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast card_linTaper_ne_one_le Z r hr
    _ = 2 * (r : ℝ) := by push_cast; ring

private lemma abs_max_sub_max_le (a b c d : ℝ) :
    |max a b - max c d| ≤ max |a - c| |b - d| := by
  rw [abs_le]
  constructor
  · have ha : a - c ≥ -|a - c| := neg_abs_le (a - c)
    have hb : b - d ≥ -|b - d| := neg_abs_le (b - d)
    have h1 : c - max |a - c| |b - d| ≤ a := by linarith [le_max_left |a - c| |b - d|]
    have h2 : d - max |a - c| |b - d| ≤ b := by linarith [le_max_right |a - c| |b - d|]
    have h3 : max c d - max |a - c| |b - d| ≤ max a b := by
      rcases le_total c d with hcd | hdc
      · rw [max_eq_right hcd]; exact h2.trans (le_max_right a b)
      · rw [max_eq_left hdc]; exact h1.trans (le_max_left a b)
    linarith
  · have ha : a - c ≤ |a - c| := le_abs_self (a - c)
    have hb : b - d ≤ |b - d| := le_abs_self (b - d)
    have h1 : a ≤ c + max |a - c| |b - d| := by linarith [le_max_left |a - c| |b - d|]
    have h2 : b ≤ d + max |a - c| |b - d| := by linarith [le_max_right |a - c| |b - d|]
    have h3 : max a b ≤ max c d + max |a - c| |b - d| := by
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; exact h2.trans (by linarith [le_max_right c d])
      · rw [max_eq_left hba]; exact h1.trans (by linarith [le_max_left c d])
    linarith

private lemma abs_min_sub_min_le (a b c d : ℝ) :
    |min a b - min c d| ≤ max |a - c| |b - d| := by
  have hMin (x y : ℝ) : min x y = -max (-x) (-y) := by
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy, max_eq_left (neg_le_neg hxy), neg_neg]
    · rw [min_eq_right hyx, max_eq_right (neg_le_neg hyx), neg_neg]
  have h1 : min a b - min c d = -(max (-a) (-b) - max (-c) (-d)) := by
    rw [hMin a b, hMin c d]; ring
  rw [h1, abs_neg]
  have h2 := abs_max_sub_max_le (-a) (-b) (-c) (-d)
  have hac : |-a - -c| = |a - c| := by
    rw [show -a - -c = -(a - c) by ring, abs_neg]
  have hbd : |-b - -d| = |b - d| := by
    rw [show -b - -d = -(b - d) by ring, abs_neg]
  rw [hac, hbd] at h2
  exact h2

/-- Global `(1 / r)`-Lipschitz bound for `linTaper Z r` on all of `ℤ`. -/
lemma abs_linTaper_sub_le (Z r : ℕ) (m n : ℤ) :
    |linTaper Z r m - linTaper Z r n| ≤ |((m - n : ℤ) : ℝ)| / (r : ℝ) := by
  unfold linTaper
  have hrNN : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have h1 : |(((m - 1 : ℤ) : ℝ) / (r : ℝ)) - (((n - 1 : ℤ) : ℝ) / (r : ℝ))| =
      |((m - n : ℤ) : ℝ)| / (r : ℝ) := by
    rw [← sub_div, abs_div, abs_of_nonneg hrNN]
    congr 2; push_cast; ring
  have h2 : |(((Z - m : ℤ) : ℝ) / (r : ℝ)) - (((Z - n : ℤ) : ℝ) / (r : ℝ))| =
      |((m - n : ℤ) : ℝ)| / (r : ℝ) := by
    rw [← sub_div, abs_div, abs_of_nonneg hrNN]
    have hEq : ((Z - m : ℤ) : ℝ) - ((Z - n : ℤ) : ℝ) = -((m - n : ℤ) : ℝ) := by push_cast; ring
    rw [hEq, abs_neg]
  have hInner :
      |min (((m - 1 : ℤ) : ℝ) / (r : ℝ)) (((Z - m : ℤ) : ℝ) / (r : ℝ)) -
        min (((n - 1 : ℤ) : ℝ) / (r : ℝ)) (((Z - n : ℤ) : ℝ) / (r : ℝ))| ≤
      |((m - n : ℤ) : ℝ)| / (r : ℝ) := by
    calc
      _ ≤ max |(((m - 1 : ℤ) : ℝ) / (r : ℝ)) - (((n - 1 : ℤ) : ℝ) / (r : ℝ))|
              |(((Z - m : ℤ) : ℝ) / (r : ℝ)) - (((Z - n : ℤ) : ℝ) / (r : ℝ))| :=
            abs_min_sub_min_le _ _ _ _
      _ = |((m - n : ℤ) : ℝ)| / (r : ℝ) := by rw [h1, h2, max_self]
  have hMid :
      |min 1 (min (((m - 1 : ℤ) : ℝ) / (r : ℝ)) (((Z - m : ℤ) : ℝ) / (r : ℝ))) -
        min 1 (min (((n - 1 : ℤ) : ℝ) / (r : ℝ)) (((Z - n : ℤ) : ℝ) / (r : ℝ)))| ≤
      |((m - n : ℤ) : ℝ)| / (r : ℝ) := by
    calc
      _ ≤ max |(1 : ℝ) - 1|
              |min (((m - 1 : ℤ) : ℝ) / (r : ℝ)) (((Z - m : ℤ) : ℝ) / (r : ℝ)) -
                min (((n - 1 : ℤ) : ℝ) / (r : ℝ)) (((Z - n : ℤ) : ℝ) / (r : ℝ))| :=
            abs_min_sub_min_le _ _ _ _
      _ = |min (((m - 1 : ℤ) : ℝ) / (r : ℝ)) (((Z - m : ℤ) : ℝ) / (r : ℝ)) -
            min (((n - 1 : ℤ) : ℝ) / (r : ℝ)) (((Z - n : ℤ) : ℝ) / (r : ℝ))| := by
            rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      _ ≤ |((m - n : ℤ) : ℝ)| / (r : ℝ) := hInner
  calc
    _ ≤ max |(0 : ℝ) - 0|
            |min 1 (min (((m - 1 : ℤ) : ℝ) / (r : ℝ)) (((Z - m : ℤ) : ℝ) / (r : ℝ))) -
              min 1 (min (((n - 1 : ℤ) : ℝ) / (r : ℝ)) (((Z - n : ℤ) : ℝ) / (r : ℝ)))| :=
          abs_max_sub_max_le _ _ _ _
    _ = |min 1 (min (((m - 1 : ℤ) : ℝ) / (r : ℝ)) (((Z - m : ℤ) : ℝ) / (r : ℝ))) -
          min 1 (min (((n - 1 : ℤ) : ℝ) / (r : ℝ)) (((Z - n : ℤ) : ℝ) / (r : ℝ)))| := by
          rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    _ ≤ |((m - n : ℤ) : ℝ)| / (r : ℝ) := hMid

/-! ### 2. Global `q`-Step Lipschitz Algebra -/

/-- A function `ψ : ℤ → ℂ` is `(q, L)`-step-Lipschitz if `‖ψ(n + q) - ψ(n)‖ ≤ L` for all `n : ℤ`. -/
def IsStepLipschitz (q : ℕ) (L : ℝ) (ψ : ℤ → ℂ) : Prop :=
  ∀ n : ℤ, ‖ψ (n + (q : ℤ)) - ψ n‖ ≤ L

lemma isStepLipschitz_mono {q : ℕ} {L₁ L₂ : ℝ} {ψ : ℤ → ℂ} (hL : L₁ ≤ L₂)
    (h : IsStepLipschitz q L₁ ψ) : IsStepLipschitz q L₂ ψ :=
  fun n => (h n).trans hL

lemma isStepLipschitz_conj {q : ℕ} {L : ℝ} {ψ : ℤ → ℂ}
    (h : IsStepLipschitz q L ψ) : IsStepLipschitz q L (fun n => star (ψ n)) := by
  intro n
  rw [← star_sub, norm_star]
  exact h n

lemma isStepLipschitz_linTaper (Z r q : ℕ) :
    IsStepLipschitz q ((q : ℝ) / (r : ℝ)) (fun n => (linTaper Z r n : ℂ)) := by
  intro n
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h := abs_linTaper_sub_le Z r (n + (q : ℤ)) n
  have hSub : (((n + (q : ℤ) - n : ℤ) : ℝ)) = (q : ℝ) := by push_cast; ring
  have hqAbs : |(q : ℝ)| = (q : ℝ) := abs_of_nonneg (Nat.cast_nonneg q)
  rw [hSub, hqAbs] at h
  exact h

lemma isStepLipschitz_mul {q : ℕ} {L₁ L₂ M₁ M₂ : ℝ} {f g : ℤ → ℂ}
    (hfM : ∀ n : ℤ, ‖f n‖ ≤ M₁) (hgM : ∀ n : ℤ, ‖g n‖ ≤ M₂)
    (hfL : IsStepLipschitz q L₁ f) (hgL : IsStepLipschitz q L₂ g) :
    IsStepLipschitz q (M₁ * L₂ + M₂ * L₁) (fun n => f n * g n) := by
  intro n
  have hSplit : f (n + (q : ℤ)) * g (n + (q : ℤ)) - f n * g n =
      f (n + (q : ℤ)) * (g (n + (q : ℤ)) - g n) + (f (n + (q : ℤ)) - f n) * g n := by ring
  rw [hSplit]
  have hM1 : 0 ≤ M₁ := (norm_nonneg (f n)).trans (hfM n)
  have hL1 : 0 ≤ L₁ := (norm_nonneg (f (n + (q : ℤ)) - f n)).trans (hfL n)
  calc
    ‖f (n + (q : ℤ)) * (g (n + (q : ℤ)) - g n) + (f (n + (q : ℤ)) - f n) * g n‖
        ≤ ‖f (n + (q : ℤ)) * (g (n + (q : ℤ)) - g n)‖ + ‖(f (n + (q : ℤ)) - f n) * g n‖ :=
          norm_add_le _ _
    _ = ‖f (n + (q : ℤ))‖ * ‖g (n + (q : ℤ)) - g n‖ + ‖f (n + (q : ℤ)) - f n‖ * ‖g n‖ := by
          rw [norm_mul, norm_mul]
    _ ≤ M₁ * L₂ + L₁ * M₂ := by
          exact add_le_add
            (mul_le_mul (hfM (n + (q : ℤ))) (hgL n) (norm_nonneg _) hM1)
            (mul_le_mul (hfL n) (hgM n) (norm_nonneg _) hL1)
    _ = M₁ * L₂ + M₂ * L₁ := by ring

lemma isStepLipschitz_mul_nat {q m : ℕ} {L : ℝ} {ψ : ℤ → ℂ}
    (h : IsStepLipschitz q L ψ) : IsStepLipschitz (m * q) ((m : ℝ) * L) ψ := by
  induction m with
  | zero =>
    intro n; simp
  | succ m ih =>
    intro n
    have hSplit : ψ (n + (((m + 1) * q : ℕ) : ℤ)) - ψ n =
        (ψ ((n + ((m * q : ℕ) : ℤ)) + (q : ℤ)) - ψ (n + ((m * q : ℕ) : ℤ))) +
        (ψ (n + ((m * q : ℕ) : ℤ)) - ψ n) := by
      have hArg : n + (((m + 1) * q : ℕ) : ℤ) = (n + ((m * q : ℕ) : ℤ)) + (q : ℤ) := by
        push_cast; ring
      rw [hArg]; ring
    rw [hSplit]
    calc
      ‖(ψ ((n + ((m * q : ℕ) : ℤ)) + (q : ℤ)) - ψ (n + ((m * q : ℕ) : ℤ))) +
          (ψ (n + ((m * q : ℕ) : ℤ)) - ψ n)‖
          ≤ ‖ψ ((n + ((m * q : ℕ) : ℤ)) + (q : ℤ)) - ψ (n + ((m * q : ℕ) : ℤ))‖ +
            ‖ψ (n + ((m * q : ℕ) : ℤ)) - ψ n‖ := norm_add_le _ _
      _ ≤ L + (m : ℝ) * L := add_le_add (h _) (ih n)
      _ = ((m + 1 : ℕ) : ℝ) * L := by push_cast; ring

lemma isStepLipschitz_of_dvd {q Q : ℕ} {L : ℝ} {ψ : ℤ → ℂ} (hq : 1 ≤ q) (hdvd : q ∣ Q)
    (h : IsStepLipschitz q L ψ) :
    IsStepLipschitz Q (((Q : ℝ) / (q : ℝ)) * L) ψ := by
  rcases hdvd with ⟨m, rfl⟩
  have hqNe : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hEq : ((q * m : ℕ) : ℝ) / (q : ℝ) = (m : ℝ) := by push_cast; field_simp [hqNe]
  rw [hEq, Nat.mul_comm]
  exact isStepLipschitz_mul_nat h

lemma isStepLipschitz_taper_mul_conj {Z r q : ℕ} {L : ℝ} {ψ : ℤ → ℂ}
    (hψ1 : ∀ n : ℤ, ‖ψ n‖ ≤ 1) (hψL : IsStepLipschitz q L ψ) :
    IsStepLipschitz q (L + (q : ℝ) / (r : ℝ)) (fun n => (linTaper Z r n : ℂ) * star (ψ n)) := by
  have hT1 : ∀ n : ℤ, ‖(linTaper Z r n : ℂ)‖ ≤ 1 := fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (linTaper_nonneg Z r n)]
    exact linTaper_le_one Z r n
  have hS1 : ∀ n : ℤ, ‖star (ψ n)‖ ≤ 1 := fun n => by rw [norm_star]; exact hψ1 n
  have h1 := isStepLipschitz_mul hT1 hS1
    (isStepLipschitz_linTaper Z r q) (isStepLipschitz_conj hψL)
  simpa only [one_mul, add_comm] using h1

/-! ### 3. 1-Finset Cauchy-Schwarz Slot-Replacement Engine -/

/-- Normalized correlation average `(1 / |I|) ∑_{n ∈ I} h(n) K(n)` over a finite integer set `I`. -/
def corrAvg (I : Finset ℤ) (K h : ℤ → ℂ) : ℂ :=
  (((I.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ n ∈ I, h n * K n

/-- Tapered dual function `G(n) = τ(n) · conj(K(n))`. -/
def taperDual (τ : ℤ → ℝ) (K : ℤ → ℂ) (n : ℤ) : ℂ :=
  (τ n : ℂ) * star (K n)

lemma norm_taperDual_le_one {τ : ℤ → ℝ} {K : ℤ → ℂ} {n : ℤ}
    (hτ0 : 0 ≤ τ n) (hτ1 : τ n ≤ 1) (hK : ‖K n‖ ≤ 1) :
    ‖taperDual τ K n‖ ≤ 1 := by
  unfold taperDual
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ0, norm_star]
  exact (mul_le_mul hτ1 hK (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

lemma taperDual_eq_zero_of_taper_zero {τ : ℤ → ℝ} {K : ℤ → ℂ} {n : ℤ}
    (hτ : τ n = 0) : taperDual τ K n = 0 := by
  simp [taperDual, hτ]

/-- Replacing `K` by `τ · K` changes `corrAvg` by at most `(1 / |I|) ∑_{n ∈ I} (1 - τ(n))`. -/
lemma norm_corrAvg_taper_sub_le (I : Finset ℤ) (τ : ℤ → ℝ) (K h : ℤ → ℂ)
    (hτ1 : ∀ n ∈ I, τ n ≤ 1) (hK : ∀ n ∈ I, ‖K n‖ ≤ 1) (hh : ∀ n ∈ I, ‖h n‖ ≤ 1) :
    ‖corrAvg I K h - corrAvg I (fun n => (τ n : ℂ) * K n) h‖ ≤
      (I.card : ℝ)⁻¹ * ∑ n ∈ I, (1 - τ n) := by
  unfold corrAvg
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hFac : h n * K n - h n * ((τ n : ℂ) * K n) = ((1 - τ n : ℝ) : ℂ) * (h n * K n) := by
    push_cast; ring
  rw [hFac, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (hτ1 n hn)), norm_mul]
  have hProd : ‖h n‖ * ‖K n‖ ≤ 1 :=
    (mul_le_mul (hh n hn) (hK n hn) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  exact mul_le_of_le_one_right (sub_nonneg.mpr (hτ1 n hn)) hProd

/-- Exact real nonnegativity identity `corrAvg I K (taperDual τ K) = (1/|I|) ∑ τ |K|²`. -/
lemma corrAvg_taperDual_eq_real (I : Finset ℤ) (τ : ℤ → ℝ) (K : ℤ → ℂ) :
    corrAvg I K (taperDual τ K) =
      (((I.card : ℝ)⁻¹ * ∑ n ∈ I, τ n * ‖K n‖ ^ 2 : ℝ) : ℂ) := by
  unfold corrAvg taperDual
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have hStarK : star (K n) * K n = ((‖K n‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_assoc, hStarK, Complex.ofReal_mul]

/-- 1-Finset Cauchy-Schwarz: `|corrAvg I (τ·K) h|² ≤ (1/|I|) ∑ |G|² ≤ corrAvg I K G`. -/
lemma norm_corrAvg_taper_sq_le_dual (I : Finset ℤ) (hI : I.Nonempty)
    (τ : ℤ → ℝ) (K h : ℤ → ℂ)
    (hτ0 : ∀ n ∈ I, 0 ≤ τ n) (hτ1 : ∀ n ∈ I, τ n ≤ 1) (hh : ∀ n ∈ I, ‖h n‖ ≤ 1) :
    ‖corrAvg I (fun n => (τ n : ℂ) * K n) h‖ ^ 2 ≤ (I.card : ℝ)⁻¹ * ∑ n ∈ I, ‖taperDual τ K n‖ ^ 2 ∧
    (I.card : ℝ)⁻¹ * ∑ n ∈ I, ‖taperDual τ K n‖ ^ 2 ≤ ‖corrAvg I K (taperDual τ K)‖ := by
  have hCardPos : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast hI.card_pos
  have hCS : ‖∑ n ∈ I, h n * ((τ n : ℂ) * K n)‖ ^ 2 ≤
      (I.card : ℝ) * ∑ n ∈ I, ‖taperDual τ K n‖ ^ 2 := by
    have h1 : ‖∑ n ∈ I, h n * ((τ n : ℂ) * K n)‖ ≤ ∑ n ∈ I, ‖h n‖ * ‖taperDual τ K n‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      unfold taperDual
      rw [norm_mul, norm_mul, norm_star]
    have h2 : (∑ n ∈ I, ‖h n‖ * ‖taperDual τ K n‖) ^ 2 ≤
        (∑ n ∈ I, ‖h n‖ ^ 2) * (∑ n ∈ I, ‖taperDual τ K n‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq I (fun n => ‖h n‖) (fun n => ‖taperDual τ K n‖)
    have hH2 : (∑ n ∈ I, ‖h n‖ ^ 2) ≤ (I.card : ℝ) := by
      calc
        (∑ n ∈ I, ‖h n‖ ^ 2) ≤ ∑ _n ∈ I, (1 : ℝ) :=
          Finset.sum_le_sum fun n hn => by
            have := pow_le_pow_left₀ (norm_nonneg (h n)) (hh n hn) 2
            simpa using this
        _ = (I.card : ℝ) := by simp
    calc
      ‖∑ n ∈ I, h n * ((τ n : ℂ) * K n)‖ ^ 2
          ≤ (∑ n ∈ I, ‖h n‖ * ‖taperDual τ K n‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ n ∈ I, ‖h n‖ ^ 2) * (∑ n ∈ I, ‖taperDual τ K n‖ ^ 2) := h2
      _ ≤ (I.card : ℝ) * (∑ n ∈ I, ‖taperDual τ K n‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hH2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  constructor
  · unfold corrAvg
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hCardPos.le),
      mul_pow]
    calc
      ((I.card : ℝ)⁻¹) ^ 2 * ‖∑ n ∈ I, h n * ((τ n : ℂ) * K n)‖ ^ 2
          ≤ ((I.card : ℝ)⁻¹) ^ 2 * ((I.card : ℝ) * ∑ n ∈ I, ‖taperDual τ K n‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
      _ = (I.card : ℝ)⁻¹ * ∑ n ∈ I, ‖taperDual τ K n‖ ^ 2 := by
            field_simp [hCardPos.ne']
  · rw [corrAvg_taperDual_eq_real, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hCardPos.le)
        (Finset.sum_nonneg fun n hn => mul_nonneg (hτ0 n hn) (sq_nonneg _)))]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) (inv_nonneg.mpr hCardPos.le)
    unfold taperDual
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hτ0 n hn), norm_star, mul_pow]
    have hτSq : τ n ^ 2 ≤ τ n := by
      have h0 := hτ0 n hn
      have h1 := hτ1 n hn
      nlinarith only [h0, h1]
    exact mul_le_mul_of_nonneg_right hτSq (sq_nonneg _)

/-- Exact conjugate restoration identity: `corrAvg I K (τ · conj(ψ)) = star (corrAvg I ψ G)`. -/
lemma corrAvg_taper_conj_eq (I : Finset ℤ) (τ : ℤ → ℝ) (K ψ : ℤ → ℂ) :
    corrAvg I K (fun n => (τ n : ℂ) * star (ψ n)) =
      star (corrAvg I ψ (taperDual τ K)) := by
  unfold corrAvg taperDual
  rw [star_mul, star_sum]
  have hInv : star ((((I.card : ℝ)⁻¹ : ℝ) : ℂ)) = (((I.card : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [hInv, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have hTau : star (τ n : ℂ) = (τ n : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  rw [star_mul, star_mul, star_star, hTau]
  ring

lemma norm_corrAvg_taper_conj_eq (I : Finset ℤ) (τ : ℤ → ℝ) (K ψ : ℤ → ℂ) :
    ‖corrAvg I K (fun n => (τ n : ℂ) * star (ψ n))‖ =
      ‖corrAvg I ψ (taperDual τ K)‖ := by
  rw [corrAvg_taper_conj_eq, norm_star]

/-! ### 4. Packaged Multi-Slot Tapered Replacement Theorem and Polynomial-Shift Bridge -/

/-- Complete packaged single-slot replacement theorem (Astra `0950Z`):
given `|corrAvg [1,Z] K h| ≥ δ` with `δ Z ≥ 32`, produces `r = ⌊δ Z / 16⌋₊`, `τ = linTaper Z r`,
and `G = taperDual τ K` satisfying `corrAvg [1,Z] K G ≥ δ²/4`, and upgrades any `(q, L)`-Lipschitz
correlator `ψ` of `G` into a `1`-bounded supported `(q, L + 32q/(δZ))`-Lipschitz replacement `Φ`
with identical correlation `‖corrAvg [1,Z] K Φ‖ = ‖corrAvg [1,Z] ψ G‖`. -/
theorem taper_slot_replacement {Z : ℕ} {δ : ℝ} (hZ : 1 ≤ Z) (hδ : 0 < δ)
    (hScale : 32 ≤ δ * (Z : ℝ))
    {K h : ℤ → ℂ} (hK : ∀ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ‖K n‖ ≤ 1)
    (hh : ∀ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), ‖h n‖ ≤ 1)
    (hCorr : δ ≤ ‖corrAvg (Finset.Icc (1 : ℤ) (Z : ℤ)) K h‖) :
    let I := Finset.Icc (1 : ℤ) (Z : ℤ)
    let r := ⌊δ * (Z : ℝ) / 16⌋₊
    let τ := linTaper Z r
    let G := taperDual τ K
    1 ≤ r ∧
    δ * (Z : ℝ) / 32 ≤ (r : ℝ) ∧
    (∀ n : ℤ, n ∉ I → G n = 0) ∧
    (∀ n : ℤ, ‖G n‖ ≤ 1) ∧
    δ ^ 2 / 4 ≤ (I.card : ℝ)⁻¹ * ∑ n ∈ I, ‖G n‖ ^ 2 ∧
    δ ^ 2 / 4 ≤ ‖corrAvg I K G‖ ∧
    ∀ (q : ℕ) (L : ℝ) (ψ : ℤ → ℂ), 0 ≤ L → (∀ n : ℤ, ‖ψ n‖ ≤ 1) → IsStepLipschitz q L ψ →
      let Φ : ℤ → ℂ := fun n => (τ n : ℂ) * star (ψ n)
      (∀ n : ℤ, n ∉ I → Φ n = 0) ∧
      (∀ n : ℤ, ‖Φ n‖ ≤ 1) ∧
      IsStepLipschitz q (L + 32 * (q : ℝ) / (δ * (Z : ℝ))) Φ ∧
      ‖corrAvg I K Φ‖ = ‖corrAvg I ψ G‖ := by
  intro I r τ G
  have hZPos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have hICard : (I.card : ℝ) = (Z : ℝ) := by
    have h1 : I.card = Z := by
      dsimp [I]; rw [Int.card_Icc]; omega
    exact_mod_cast h1
  have hINonempty : I.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hZ⟩⟩
  have hr2 : 2 ≤ r := Nat.le_floor (by linarith)
  have hr1 : 1 ≤ r := by omega
  have hrLe : (r : ℝ) ≤ δ * (Z : ℝ) / 16 := Nat.floor_le (by positivity)
  have hrGe : δ * (Z : ℝ) / 32 ≤ (r : ℝ) := by
    have hLt : δ * (Z : ℝ) / 16 < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
    linarith
  have hGSupp : ∀ n : ℤ, n ∉ I → G n = 0 := fun n hn =>
    taperDual_eq_zero_of_taper_zero (linTaper_eq_zero_of_not_mem hn)
  have hGBound : ∀ n : ℤ, ‖G n‖ ≤ 1 := by
    intro n
    by_cases hn : n ∈ I
    · exact norm_taperDual_le_one (linTaper_nonneg Z r n) (linTaper_le_one Z r n) (hK n hn)
    · rw [hGSupp n hn, norm_zero]; exact zero_le_one
  have hTaperCorr : δ / 2 ≤ ‖corrAvg I (fun n => (τ n : ℂ) * K n) h‖ := by
    have hDiff := norm_corrAvg_taper_sub_le I τ K h (fun n _ => linTaper_le_one Z r n) hK hh
    have hSum := sum_one_sub_linTaper_le Z r hr1
    have hErrLe : (I.card : ℝ)⁻¹ * ∑ n ∈ I, (1 - τ n) ≤ δ / 8 := by
      rw [hICard]
      calc
        (Z : ℝ)⁻¹ * ∑ n ∈ I, (1 - τ n) ≤ (Z : ℝ)⁻¹ * (2 * (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hZPos.le)
        _ ≤ (Z : ℝ)⁻¹ * (2 * (δ * (Z : ℝ) / 16)) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hZPos.le)
        _ = δ / 8 := by field_simp [hZPos.ne']; ring
    have hTri : ‖corrAvg I K h‖ - ‖corrAvg I (fun n => (τ n : ℂ) * K n) h‖ ≤
        ‖corrAvg I K h - corrAvg I (fun n => (τ n : ℂ) * K n) h‖ := norm_sub_norm_le _ _
    linarith
  have hCS := norm_corrAvg_taper_sq_le_dual I hINonempty τ K h
    (fun n _ => linTaper_nonneg Z r n) (fun n _ => linTaper_le_one Z r n) hh
  have hSqLo : δ ^ 2 / 4 ≤ ‖corrAvg I (fun n => (τ n : ℂ) * K n) h‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hTaperCorr 2
    linarith [show (δ / 2) ^ 2 = δ ^ 2 / 4 by ring]
  have hG2 : δ ^ 2 / 4 ≤ (I.card : ℝ)⁻¹ * ∑ n ∈ I, ‖G n‖ ^ 2 := hSqLo.trans hCS.1
  have hGCorr : δ ^ 2 / 4 ≤ ‖corrAvg I K G‖ := hG2.trans hCS.2
  refine ⟨hr1, hrGe, hGSupp, hGBound, hG2, hGCorr, ?_⟩
  intro q L ψ _hL hψ1 hψL Φ
  have hΦSupp : ∀ n : ℤ, n ∉ I → Φ n = 0 := fun n hn => by
    change (linTaper Z r n : ℂ) * star (ψ n) = 0
    rw [linTaper_eq_zero_of_not_mem hn, Complex.ofReal_zero, zero_mul]
  have hΦ1 : ∀ n : ℤ, ‖Φ n‖ ≤ 1 := fun n => by
    change ‖(linTaper Z r n : ℂ) * star (ψ n)‖ ≤ 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (linTaper_nonneg Z r n),
      norm_star]
    exact (mul_le_mul (linTaper_le_one Z r n) (hψ1 n) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hLipBase := isStepLipschitz_taper_mul_conj (Z := Z) (r := r) hψ1 hψL
  have hLipStep : (q : ℝ) / (r : ℝ) ≤ 32 * (q : ℝ) / (δ * (Z : ℝ)) := by
    have hrPos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have h1 : (q : ℝ) / (r : ℝ) ≤ (q : ℝ) / (δ * (Z : ℝ) / 32) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg q) (by positivity) hrGe
    calc
      (q : ℝ) / (r : ℝ) ≤ (q : ℝ) / (δ * (Z : ℝ) / 32) := h1
      _ = 32 * (q : ℝ) / (δ * (Z : ℝ)) := by field_simp [hδ.ne', hZPos.ne']
  exact ⟨hΦSupp, hΦ1, isStepLipschitz_mono (by linarith) hLipBase, norm_corrAvg_taper_conj_eq I τ K ψ⟩

/-- Polynomial-shift contraction helper: rewrites a 2D shifted average
`(1/(Z·|Y|)) ∑_{x ∈ S_x, y ∈ Y} h(x + Q_j(y)) * W(x, y)` (when `h` is supported on `[1, Z]`
and `x` ranges over a box containing `[1 - Q_j(y), Z - Q_j(y)]`) as `corrAvg [1, Z] K h`
with a `1`-bounded contraction `K(n) = (1/|Y|) ∑_{y ∈ Y} W(n - Q_j(y), y)`. -/
lemma shift_avg_eq_corrAvg {Z : ℕ} {S_x Y : Finset ℤ}
    (Q_j : ℤ → ℤ) (h : ℤ → ℂ) (W : ℤ → ℤ → ℂ)
    (hSupp : ∀ n : ℤ, n ∉ Finset.Icc (1 : ℤ) (Z : ℤ) → h n = 0)
    (hCover : ∀ y ∈ Y, ∀ n ∈ Finset.Icc (1 : ℤ) (Z : ℤ), n - Q_j y ∈ S_x) :
    let I := Finset.Icc (1 : ℤ) (Z : ℤ)
    let K : ℤ → ℂ := fun n => (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, W (n - Q_j y) y
    ((((I.card : ℝ) * (Y.card : ℝ))⁻¹ : ℝ) : ℂ) *
      ∑ y ∈ Y, ∑ x ∈ S_x, h (x + Q_j y) * W x y = corrAvg I K h := by
  intro I K
  have hInner (y : ℤ) (hy : y ∈ Y) :
      (∑ x ∈ S_x, h (x + Q_j y) * W x y) =
        ∑ n ∈ I, h n * W (n - Q_j y) y := by
    have hShift :
        (∑ n ∈ I, h n * W (n - Q_j y) y) =
          ∑ x ∈ I.image (fun n => n - Q_j y), h (x + Q_j y) * W x y := by
      rw [Finset.sum_image (fun a _ b _ hab => sub_left_inj.mp hab)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [sub_add_cancel]
    rw [hShift]
    have hSub : I.image (fun n => n - Q_j y) ⊆ S_x := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
      exact hCover y hy n hn
    refine (Finset.sum_subset hSub fun x _ hxNot => ?_).symm
    have hNotI : x + Q_j y ∉ I := fun hMem =>
      hxNot (Finset.mem_image.mpr ⟨x + Q_j y, hMem, add_sub_cancel_right x (Q_j y)⟩)
    rw [hSupp _ hNotI, zero_mul]
  calc
    ((((I.card : ℝ) * (Y.card : ℝ))⁻¹ : ℝ) : ℂ) *
        ∑ y ∈ Y, ∑ x ∈ S_x, h (x + Q_j y) * W x y
        = ((((I.card : ℝ) * (Y.card : ℝ))⁻¹ : ℝ) : ℂ) *
            ∑ y ∈ Y, ∑ n ∈ I, h n * W (n - Q_j y) y := by
          congr 1; exact Finset.sum_congr rfl hInner
    _ = ((((I.card : ℝ) * (Y.card : ℝ))⁻¹ : ℝ) : ℂ) *
          ∑ n ∈ I, ∑ y ∈ Y, h n * W (n - Q_j y) y := by
          congr 1; exact Finset.sum_comm
    _ = corrAvg I K h := by
          unfold corrAvg
          dsimp only [K]
          rw [mul_inv, Complex.ofReal_mul, mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← Finset.mul_sum]
          ring

lemma norm_shift_contraction_le_one {Y : Finset ℤ} (hY : Y.Nonempty)
    (Q_j : ℤ → ℤ) (W : ℤ → ℤ → ℂ) (hW : ∀ x : ℤ, ∀ y ∈ Y, ‖W x y‖ ≤ 1) (n : ℤ) :
    ‖((((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, W (n - Q_j y) y)‖ ≤ 1 := by
  have hYPos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hY.card_pos
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hYPos.le)]
  calc
    (Y.card : ℝ)⁻¹ * ‖∑ y ∈ Y, W (n - Q_j y) y‖
        ≤ (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, ‖W (n - Q_j y) y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hYPos.le)
    _ ≤ (Y.card : ℝ)⁻¹ * ∑ _y ∈ Y, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => hW _ y hy) (inv_nonneg.mpr hYPos.le)
    _ = 1 := by simp [inv_mul_cancel₀ hYPos.ne']

end

end Conjectures.Goldbach.Ogp07.PeluseExt
