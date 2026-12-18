import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Complex Real Filter Finset Set MeasureTheory
open scoped Topology Classical ComplexConjugate

namespace Conjectures.TriangleLogSaving.SB3Aux

noncomputable section

/-! ### Definitions matching `Conjectures.TriangleLogSaving.SB3` -/

def sbD (P : ℕ → Bool) (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    ((Finset.univ : Finset (Fin (n - 1) → Fin (n + 1))).filter (fun f =>
      (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n ∧
      ∀ i, (f i).val ≠ 0 → P (i.val + 2))).card

def sbA (P : ℕ → Bool) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (sbD P n : ℝ)

def sbL (P : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc 2 n,
    if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p ^ k = n)).card > 0 then Real.log p else 0

def sbS (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 N, (f a - 1) * ∑ b ∈ Finset.Icc 1 (N - a), (f b - 1)

def sbR (P : ℕ → Bool) (N : ℕ) : ℝ :=
  |sbS (sbL P) N - sbS (fun n => ArithmeticFunction.vonMangoldt n) N| /
    ((N : ℝ) * Real.log N ^ 2)

def sbSmallF (P : ℕ → Bool) (s : ℂ) (x : ℝ) : ℂ :=
  ((sbA P x - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)

def sbF (P : ℕ → Bool) (M : ℕ) (s : ℂ) : ℂ :=
  s + s * (s - 1) * ∫ x in Set.Ici (1 : ℝ), if M = 0 ∨ x ≤ (M : ℝ) then sbSmallF P s x else 0

def sbWind (h : ℝ → ℂ) (k : ℤ) : Prop :=
  ∃ u : ℝ → ℂ, ContinuousOn u (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (u t) = h t) ∧
    u 1 - u 0 = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)

def sbZ (s : ℂ) : ℂ :=
  if s = 1 then 1 else (s - 1) * riemannZeta s

def sbPath (σ T : ℝ) (t : ℝ) : ℂ :=
  let x := σ + (2 - σ) * max 0 (min 1 (min (4 * t) (3 - 4 * t)))
  let y := -T + 2 * T * max 0 (min 1 (min (4 * t - 1) (4 - 4 * t)))
  (x : ℂ) + (y : ℂ) * Complex.I

def sbTest (P : ℕ → Bool) (M : ℕ) (θ : ℝ) (D j : ℕ) (T r b : ℝ) : Prop :=
  let σ := θ + (1 / 2 - θ) / ((j : ℝ) + 1)
  let p := sbPath σ T
  let J := Set.Icc (0 : ℝ) 1
  (∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T →
    (1 / (j : ℝ) ≤ |s.re - 1 / 2| ∨ s ∈ p '' J) → b * r ≤ ‖sbF P M s‖) ∧
  ∃ k h : ℤ, sbWind (sbF P M ∘ p) k ∧ sbWind (sbZ ∘ p) h ∧
    |(k : ℝ) - (h : ℝ)| ≤ (D : ℝ) * Real.log (2 + (j : ℝ))

def sbTail (M : ℕ) (θ : ℝ) (C j : ℕ) (T : ℝ) : ℝ :=
  let u := (1 / 2 - θ) / ((j : ℝ) + 1)
  (C : ℝ) * (2 + T) ^ 2 * (M : ℝ) ^ (-u) / u

def sbValid (θ : ℚ) (C D : ℕ) (T r : ℕ → ℚ) : Prop :=
  0 < θ ∧ θ < 1 / 4 ∧ 1 ≤ C ∧ 1 ≤ D ∧
  ∀ j : ℕ, 1 ≤ j → (j : ℚ) < T j ∧ T j < (j : ℚ) + 1 ∧ 0 < r j

def sbNum (H : ℂ → ℂ) (θ t : ℝ) (m : ℕ) : Prop :=
  ∃ B : Finset ℂ, (∀ s : ℂ, s ∈ B ↔ θ < s.re ∧ 0 < s.im ∧ s.im ≤ t ∧ H s = 0) ∧
    m = ∑ s ∈ B, analyticOrderNatAt H s

/-! ### Basic winding number algebra -/

lemma sbWind_unique {h : ℝ → ℂ} {k₁ k₂ : ℤ} (h₁ : sbWind h k₁) (h₂ : sbWind h k₂) :
    k₁ = k₂ := by
  obtain ⟨u₁, hu₁, he₁, hd₁⟩ := h₁
  obtain ⟨u₂, hu₂, he₂, hd₂⟩ := h₂
  let d : ℝ → ℂ := fun t => (u₁ t - u₂ t) / (2 * (Real.pi : ℂ) * Complex.I)
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hd_cont : ContinuousOn d (Set.Icc 0 1) :=
    (hu₁.sub hu₂).div_const _
  have hd_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ n : ℤ, d t = (n : ℂ) := by
    intro t ht
    have hexp : Complex.exp (u₁ t - u₂ t) = 1 := by
      rw [Complex.exp_sub, he₁ t ht, he₂ t ht]
      have hne : h t ≠ 0 := by
        rw [← he₁ t ht]; exact Complex.exp_ne_zero _
      exact div_self hne
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
    refine ⟨n, ?_⟩
    dsimp only [d]
    rw [hn]
    field_simp [h2pi]
  have hre_cont : ContinuousOn (fun t => (d t).re) (Set.Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn hd_cont
  have hconst : ∀ t ∈ Set.Icc (0 : ℝ) 1, d t = d 0 := by
    obtain ⟨n₀, hn₀⟩ := hd_int 0 ⟨le_rfl, zero_le_one⟩
    have hre_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, (d t).re = (n₀ : ℝ) := by
      intro t ht
      by_contra hne
      have hconn : IsPreconnected ((fun x => (d x).re) '' Set.Icc (0 : ℝ) 1) :=
        isPreconnected_Icc.image _ hre_cont
      have h0mem : (n₀ : ℝ) ∈ (fun x => (d x).re) '' Set.Icc (0 : ℝ) 1 := by
        refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        dsimp only; rw [hn₀]; simp
      have htmem : (d t).re ∈ (fun x => (d x).re) '' Set.Icc (0 : ℝ) 1 := ⟨t, ht, rfl⟩
      obtain ⟨nt, hnt⟩ := hd_int t ht
      have htre : (d t).re = (nt : ℝ) := by rw [hnt]; simp
      have hne_z : nt ≠ n₀ := by
        intro h; apply hne; rw [htre, h]
      have hmid_mem : ∃ y : ℝ, y ∈ (fun x => (d x).re) '' Set.Icc (0 : ℝ) 1 ∧ ¬ ∃ m : ℤ, y = (m : ℝ) := by
        rcases lt_or_gt_of_ne hne_z with hlt | hgt
        · refine ⟨(nt : ℝ) + 1 / 2, ?_, ?_⟩
          · have hsub := hconn.Icc_subset htmem h0mem
            apply hsub
            rw [htre]
            have hle : (nt : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
            exact ⟨by linarith, by linarith⟩
          · rintro ⟨m, hm⟩
            have h1 : (2 * nt + 1 : ℤ) = 2 * m := by
              have : ((2 * nt + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
              exact_mod_cast this
            omega
        · refine ⟨(n₀ : ℝ) + 1 / 2, ?_, ?_⟩
          · have hsub := hconn.Icc_subset h0mem htmem
            apply hsub
            rw [htre]
            have hle : (n₀ : ℝ) + 1 ≤ (nt : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
            exact ⟨by linarith, by linarith⟩
          · rintro ⟨m, hm⟩
            have h1 : (2 * n₀ + 1 : ℤ) = 2 * m := by
              have : ((2 * n₀ + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
              exact_mod_cast this
            omega
      obtain ⟨y, ⟨s, hs, rfl⟩, hnotint⟩ := hmid_mem
      obtain ⟨ms, hms⟩ := hd_int s hs
      exact hnotint ⟨ms, by dsimp only; rw [hms]; simp⟩
    intro t ht
    obtain ⟨nt, hnt⟩ := hd_int t ht
    have h1 : (nt : ℝ) = (n₀ : ℝ) := by
      have := hre_eq t ht
      rw [hnt] at this
      simpa using this
    have h2 : nt = n₀ := by exact_mod_cast h1
    rw [hnt, hn₀, h2]
  have h01 : d 1 = d 0 := hconst 1 ⟨zero_le_one, le_rfl⟩
  have hsub0 : u₁ 1 - u₂ 1 = u₁ 0 - u₂ 0 := by
    dsimp only [d] at h01
    exact (div_left_inj₀ h2pi).mp h01
  have heq : 2 * (Real.pi : ℂ) * Complex.I * (k₁ : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (k₂ : ℂ) := by
    rw [← hd₁, ← hd₂]
    linear_combination hsub0
  have hk : (k₁ : ℂ) = (k₂ : ℂ) := mul_left_cancel₀ h2pi heq
  exact_mod_cast hk

lemma sbWind_const {c : ℂ} (hc : c ≠ 0) : sbWind (fun _ => c) 0 := by
  refine ⟨fun _ => Complex.log c, continuousOn_const, fun _ _ => Complex.exp_log hc, ?_⟩
  simp

lemma sbWind_mul {h₁ h₂ : ℝ → ℂ} {k₁ k₂ : ℤ} (hw₁ : sbWind h₁ k₁) (hw₂ : sbWind h₂ k₂) :
    sbWind (fun t => h₁ t * h₂ t) (k₁ + k₂) := by
  obtain ⟨u₁, hu₁, he₁, hd₁⟩ := hw₁
  obtain ⟨u₂, hu₂, he₂, hd₂⟩ := hw₂
  refine ⟨fun t => u₁ t + u₂ t, hu₁.add hu₂, fun t ht => ?_, ?_⟩
  · rw [Complex.exp_add, he₁ t ht, he₂ t ht]
  · push_cast
    calc (u₁ 1 + u₂ 1) - (u₁ 0 + u₂ 0) = (u₁ 1 - u₁ 0) + (u₂ 1 - u₂ 0) := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I * (k₁ : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (k₂ : ℂ) := by rw [hd₁, hd₂]
      _ = 2 * (Real.pi : ℂ) * Complex.I * ((k₁ : ℂ) + (k₂ : ℂ)) := by ring

lemma sbWind_pow {h : ℝ → ℂ} {k : ℤ} (hw : sbWind h k) (n : ℕ) :
    sbWind (fun t => h t ^ n) ((n : ℤ) * k) := by
  induction n with
  | zero =>
    simpa using sbWind_const (one_ne_zero : (1 : ℂ) ≠ 0)
  | succ m ih =>
    have hmul := sbWind_mul ih hw
    convert hmul using 1
    · funext t; rw [pow_succ]
    · push_cast; ring

lemma sbWind_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ) (k : ι → ℤ)
    (hw : ∀ i ∈ S, sbWind (f i) (k i)) :
    sbWind (fun t => ∏ i ∈ S, f i t) (∑ i ∈ S, k i) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using sbWind_const (one_ne_zero : (1 : ℂ) ≠ 0)
  | @insert a s ha ih =>
    have hwa := hw a (Finset.mem_insert_self a s)
    have hws := ih fun i hi => hw i (Finset.mem_insert_of_mem hi)
    have hmul := sbWind_mul hwa hws
    convert hmul using 1
    · funext t; rw [Finset.prod_insert ha]
    · rw [Finset.sum_insert ha]

lemma sbWind_congr {h₁ h₂ : ℝ → ℂ} {k : ℤ} (heq : ∀ t ∈ Set.Icc (0 : ℝ) 1, h₁ t = h₂ t)
    (hw : sbWind h₁ k) : sbWind h₂ k := by
  obtain ⟨u, hu, he, hd⟩ := hw
  exact ⟨u, hu, fun t ht => (he t ht).trans (heq t ht), hd⟩

lemma sbWind_rouche {h₁ h₂ : ℝ → ℂ} {k : ℤ}
    (hc₁ : ContinuousOn h₁ (Set.Icc 0 1)) (hc₂ : ContinuousOn h₂ (Set.Icc 0 1))
    (hloop₁ : h₁ 0 = h₁ 1) (hloop₂ : h₂ 0 = h₂ 1)
    (hclose : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖h₂ t - h₁ t‖ < ‖h₁ t‖)
    (hw₁ : sbWind h₁ k) : sbWind h₂ k := by
  obtain ⟨u₁, hu₁, he₁, hd₁⟩ := hw₁
  let g : ℝ → ℂ := fun t => h₂ t / h₁ t
  have hne₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, h₁ t ≠ 0 := by
    intro t ht h0
    have := hclose t ht
    rw [h0, norm_zero] at this
    exact (norm_nonneg _).not_gt this
  have hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ∈ Complex.slitPlane := by
    intro t ht
    left
    have hlt : ‖g t - 1‖ < 1 := by
      have h1 : g t - 1 = (h₂ t - h₁ t) / h₁ t := by
        dsimp only [g]; field_simp [hne₁ t ht]
      rw [h1, norm_div]
      exact (div_lt_one (norm_pos_iff.mpr (hne₁ t ht))).mpr (hclose t ht)
    have hre : |(g t - 1).re| ≤ ‖g t - 1‖ := Complex.abs_re_le_norm _
    have hre' : 1 - (g t).re ≤ |(g t - 1).re| := by
      have : (g t - 1).re = (g t).re - 1 := by simp
      linarith [neg_le_abs (g t - 1).re]
    linarith
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := hc₂.div hc₁ hne₁
  have hlog_cont : ContinuousOn (fun t => Complex.log (g t)) (Set.Icc 0 1) := by
    intro t ht
    exact (continuousAt_clog (hslit t ht)).continuousWithinAt.comp (hg_cont t ht)
      (Set.mapsTo_univ _ _)
  refine ⟨fun t => u₁ t + Complex.log (g t), hu₁.add hlog_cont, fun t ht => ?_, ?_⟩
  · have hg0 : g t ≠ 0 := Complex.slitPlane_ne_zero (hslit t ht)
    rw [Complex.exp_add, he₁ t ht, Complex.exp_log hg0]
    dsimp only [g]
    exact mul_div_cancel₀ _ (hne₁ t ht)
  · have hg01 : g 1 = g 0 := by dsimp only [g]; rw [hloop₁, hloop₂]
    dsimp only
    rw [hg01]
    calc (u₁ 1 + Complex.log (g 0)) - (u₁ 0 + Complex.log (g 0)) = u₁ 1 - u₁ 0 := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := hd₁

/-! ### Rectangle boundary path `sbPath` and linear factor winding number -/

lemma sbPath_continuous (σ T : ℝ) : Continuous (sbPath σ T) := by
  unfold sbPath
  fun_prop

lemma sbPath_loop (σ T : ℝ) : sbPath σ T 0 = sbPath σ T 1 := by
  unfold sbPath
  norm_num

lemma sbPath_mem_rect {σ T : ℝ} (hσ : σ ≤ 2) (hT : 0 ≤ T) (t : ℝ) :
    σ ≤ (sbPath σ T t).re ∧ (sbPath σ T t).re ≤ 2 ∧ |(sbPath σ T t).im| ≤ T := by
  unfold sbPath
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  set α := max (0 : ℝ) (min 1 (min (4 * t) (3 - 4 * t)))
  set β := max (0 : ℝ) (min 1 (min (4 * t - 1) (4 - 4 * t)))
  have hα0 : 0 ≤ α := le_max_left _ _
  have hα1 : α ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hβ0 : 0 ≤ β := le_max_left _ _
  have hβ1 : β ≤ 1 := max_le zero_le_one (min_le_left _ _)
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  rw [abs_le]
  constructor <;> nlinarith

lemma div_mem_slitPlane_of_same_sign {a b : ℂ}
    (h : 0 < a.re * b.re ∨ 0 < a.im * b.im) : a / b ∈ Complex.slitPlane := by
  have hb0 : b ≠ 0 := by
    intro hb
    rw [hb] at h
    simp at h
  by_contra hnot
  rw [Complex.mem_slitPlane_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨hre, him⟩
  let r : ℝ := (a / b).re
  have hr : r ≤ 0 := hre
  have hab : a = (r : ℂ) * b := by
    have h1 : a / b = (r : ℂ) := Complex.ext rfl (by simp [him])
    calc a = (a / b) * b := (div_mul_cancel₀ a hb0).symm
      _ = (r : ℂ) * b := by rw [h1]
  have hare : a.re = r * b.re := by rw [hab]; simp
  have haim : a.im = r * b.im := by rw [hab]; simp
  rcases h with h1 | h2
  · rw [hare] at h1
    nlinarith [sq_nonneg b.re]
  · rw [haim] at h2
    nlinarith [sq_nonneg b.im]

lemma sbWind_linear {σ T : ℝ} {z : ℂ} (hσ : σ < z.re) (h2 : z.re < 2)
    (hTm : -T < z.im) (hTp : z.im < T) :
    sbWind (fun t => sbPath σ T t - z) 1 := by
  let c : ℝ → ℂ := fun t => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((t - 3 / 8 : ℝ) : ℂ))
  let w : ℝ → ℂ := fun t => (sbPath σ T t - z) / c t
  have hc_ne : ∀ t : ℝ, c t ≠ 0 := fun _ => Complex.exp_ne_zero _
  have hc_parts : ∀ t : ℝ,
      (c t).re = Real.cos (2 * Real.pi * (t - 3 / 8)) ∧
      (c t).im = Real.sin (2 * Real.pi * (t - 3 / 8)) := by
    intro t
    have he : 2 * (Real.pi : ℂ) * Complex.I * ((t - 3 / 8 : ℝ) : ℂ) =
        ((2 * Real.pi * (t - 3 / 8) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    dsimp only [c]
    rw [he, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact ⟨rfl, rfl⟩
  have hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t ∈ Complex.slitPlane := by
    intro t ht
    apply div_mem_slitPlane_of_same_sign
    have hpi : 0 < Real.pi := Real.pi_pos
    by_cases h1 : t ≤ 1 / 4
    · right
      have hy : (sbPath σ T t).im = -T := by
        unfold sbPath
        have hle : min 1 (min (4 * t - 1) (4 - 4 * t)) ≤ 0 :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
        simp [max_eq_left hle]
      have haim : (sbPath σ T t - z).im < 0 := by rw [Complex.sub_im, hy]; linarith
      have hθ1 : -(3 * Real.pi / 4) ≤ 2 * Real.pi * (t - 3 / 8) := by nlinarith [ht.1]
      have hθ2 : 2 * Real.pi * (t - 3 / 8) ≤ -(Real.pi / 4) := by nlinarith
      have hsin_pos : 0 < Real.sin (-(2 * Real.pi * (t - 3 / 8))) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hbim : (c t).im < 0 := by
        rw [(hc_parts t).2]
        rw [Real.sin_neg] at hsin_pos
        linarith
      nlinarith
    · by_cases h2' : t ≤ 1 / 2
      · left
        have hx : (sbPath σ T t).re = 2 := by
          unfold sbPath
          have hge : 1 ≤ min (4 * t) (3 - 4 * t) := le_min (by linarith) (by linarith)
          simp [min_eq_left hge]
        have hare : 0 < (sbPath σ T t - z).re := by rw [Complex.sub_re, hx]; linarith
        have hbre : 0 < (c t).re := by
          rw [(hc_parts t).1]
          exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
        nlinarith
      · by_cases h3 : t ≤ 3 / 4
        · right
          have hy : (sbPath σ T t).im = T := by
            unfold sbPath
            have hge : 1 ≤ min (4 * t - 1) (4 - 4 * t) := le_min (by linarith) (by linarith)
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
            rw [min_eq_left hge, max_eq_right zero_le_one]
            ring
          have haim : 0 < (sbPath σ T t - z).im := by rw [Complex.sub_im, hy]; linarith
          have hbim : 0 < (c t).im := by
            rw [(hc_parts t).2]
            exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
          nlinarith
        · left
          have hx : (sbPath σ T t).re = σ := by
            unfold sbPath
            have hle : min 1 (min (4 * t) (3 - 4 * t)) ≤ 0 :=
              (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
            simp [max_eq_left hle]
          have hare : (sbPath σ T t - z).re < 0 := by rw [Complex.sub_re, hx]; linarith
          have hcos_pos : 0 < Real.cos (2 * Real.pi * (t - 3 / 8) - Real.pi) :=
            Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith [ht.2]⟩
          have hbre : (c t).re < 0 := by
            rw [(hc_parts t).1]
            have hsub := Real.cos_sub_pi (2 * Real.pi * (t - 3 / 8))
            linarith
          nlinarith
  have hw_cont : ContinuousOn w (Set.Icc 0 1) := by
    refine (((sbPath_continuous σ T).sub continuous_const).continuousOn).div ?_ (fun t _ => hc_ne t)
    dsimp only [c]
    fun_prop
  have hlog_cont : ContinuousOn (fun t => Complex.log (w t)) (Set.Icc 0 1) := by
    intro t ht
    exact (continuousAt_clog (hslit t ht)).continuousWithinAt.comp (hw_cont t ht)
      (Set.mapsTo_univ _ _)
  let u : ℝ → ℂ := fun t =>
    2 * (Real.pi : ℂ) * Complex.I * ((t - 3 / 8 : ℝ) : ℂ) + Complex.log (w t)
  have hu_cont : ContinuousOn u (Set.Icc 0 1) := by
    refine ContinuousOn.add ?_ hlog_cont
    fun_prop
  have hc01 : c 1 = c 0 := by
    dsimp only [c]
    have he : 2 * (Real.pi : ℂ) * Complex.I * (((1 : ℝ) - 3 / 8 : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (((0 : ℝ) - 3 / 8 : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [he, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hw01 : w 1 = w 0 := by
    dsimp only [w]
    rw [sbPath_loop, hc01]
  refine ⟨u, hu_cont, fun t ht => ?_, ?_⟩
  · dsimp only [u]
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit t ht))]
    dsimp only [w, c]
    exact mul_div_cancel₀ _ (hc_ne t)
  · dsimp only [u]
    rw [hw01]
    push_cast
    ring

/-! ### Argument principle on a rectangle via zero factoring and `BranchLogRoot` -/

lemma sbWind_of_nonzero_rect {U : Set ℂ} {H : ℂ → ℂ} {σ T : ℝ}
    (hUo : IsOpen U) (hH : ContinuousOn H U) (hσ : σ < 2) (hT : 0 < T)
    (hRU : {s : ℂ | σ ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ T} ⊆ U)
    (hne : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → H s ≠ 0) :
    sbWind (H ∘ sbPath σ T) 0 := by
  let R : Set ℂ := {s : ℂ | σ ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ T}
  let V : Set ℂ := {s ∈ U | H s ≠ 0}
  have hVo : IsOpen V := by
    have hcont : ContinuousOn H U := hH
    have hpre : IsOpen (U ∩ H ⁻¹' {0}ᶜ) := hcont.isOpen_inter_preimage hUo isOpen_compl_singleton
    convert hpre using 1
    ext s; rfl
  have hRV : R ⊆ V := fun s hs => ⟨hRU hs, hne s hs.1 hs.2.1 hs.2.2⟩
  have hR_comp : IsCompact R := by
    have h1 : R = Complex.equivRealProdCLM.symm '' (Set.Icc σ 2 ×ˢ Set.Icc (-T) T) := by
      ext s
      simp only [R, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc, abs_le]
      constructor
      · intro hs
        refine ⟨(s.re, s.im), ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩, ?_⟩
        apply Complex.ext <;> simp
      · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, rfl⟩
        exact ⟨by simpa using hx1, by simpa using hx2, ⟨by simpa using hy1, by simpa using hy2⟩⟩
    rw [h1]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hex : ∃ δ : ℝ, 0 < δ ∧
      {s : ℂ | σ - δ < s.re ∧ s.re < 2 + δ ∧ -T - δ < s.im ∧ s.im < T + δ} ⊆ V := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ s : ℂ,
        σ - (1 / ((n : ℝ) + 1)) < s.re ∧ s.re < 2 + (1 / ((n : ℝ) + 1)) ∧
        -T - (1 / ((n : ℝ) + 1)) < s.im ∧ s.im < T + (1 / ((n : ℝ) + 1)) ∧ s ∉ V := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨s, hs1, hs2⟩ := Set.not_subset.mp (hno (1 / ((n : ℝ) + 1)) hpos)
      exact ⟨s, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2, hs2⟩
    choose seq hseq using hseq
    let R1 : Set ℂ := {s : ℂ | σ - 1 ≤ s.re ∧ s.re ≤ 2 + 1 ∧ |s.im| ≤ T + 1}
    have hR1_comp : IsCompact R1 := by
      have h1 : R1 = Complex.equivRealProdCLM.symm '' (Set.Icc (σ - 1) (2 + 1) ×ˢ Set.Icc (-(T + 1)) (T + 1)) := by
        ext s
        simp only [R1, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc, abs_le]
        constructor
        · intro hs
          refine ⟨(s.re, s.im), ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩, by apply Complex.ext <;> simp⟩
        · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, rfl⟩
          exact ⟨by simpa using hx1, by simpa using hx2, ⟨by simpa using hy1, by simpa using hy2⟩⟩
      rw [h1]
      exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    have hmem_R1 : ∀ n : ℕ, seq n ∈ R1 := by
      intro n
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      have hs := hseq n
      refine ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    obtain ⟨s₀, _, φ, hφ_mono, hφ_tend⟩ := hR1_comp.tendsto_subseq hmem_R1
    have hinv_tend : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h1.comp hφ_mono.tendsto_atTop
    have hs₀_R : s₀ ∈ R := by
      have hre_t := (Complex.continuous_re.tendsto s₀).comp hφ_tend
      have him_t := (Complex.continuous_im.tendsto s₀).comp hφ_tend
      have hre1 : σ ≤ s₀.re := le_of_tendsto_of_tendsto
        (by simpa using tendsto_const_nhds.sub hinv_tend) hre_t
        (Eventually.of_forall fun k => (hseq (φ k)).1.le)
      have hre2 : s₀.re ≤ 2 := le_of_tendsto_of_tendsto hre_t
        (by simpa using tendsto_const_nhds.add hinv_tend)
        (Eventually.of_forall fun k => (hseq (φ k)).2.1.le)
      have him1 : -T ≤ s₀.im := le_of_tendsto_of_tendsto
        (by simpa using tendsto_const_nhds.sub hinv_tend) him_t
        (Eventually.of_forall fun k => (hseq (φ k)).2.2.1.le)
      have him2 : s₀.im ≤ T := le_of_tendsto_of_tendsto him_t
        (by simpa using tendsto_const_nhds.add hinv_tend)
        (Eventually.of_forall fun k => (hseq (φ k)).2.2.2.1.le)
      exact ⟨hre1, hre2, abs_le.mpr ⟨him1, him2⟩⟩
    have hV_mem : V ∈ 𝓝 s₀ := hVo.mem_nhds (hRV hs₀_R)
    obtain ⟨k, hk⟩ := (hφ_tend.eventually hV_mem).exists
    exact (hseq (φ k)).2.2.2.2 hk
  obtain ⟨δ, hδ, hWsub⟩ := hex
  let W : Set ℂ := {s : ℂ | σ - δ < s.re ∧ s.re < 2 + δ ∧ -T - δ < s.im ∧ s.im < T + δ}
  have hWo : IsOpen W := by
    have h1 : IsOpen {s : ℂ | σ - δ < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {s : ℂ | s.re < 2 + δ} := isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {s : ℂ | -T - δ < s.im} := isOpen_lt continuous_const Complex.continuous_im
    have h4 : IsOpen {s : ℂ | s.im < T + δ} := isOpen_lt Complex.continuous_im continuous_const
    have heq : W = {s : ℂ | σ - δ < s.re} ∩ {s : ℂ | s.re < 2 + δ} ∩ {s : ℂ | -T - δ < s.im} ∩ {s : ℂ | s.im < T + δ} := by
      ext s; simp only [W, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [heq]
    exact ((h1.inter h2).inter h3).inter h4
  have hW_conv : Convex ℝ W := by
    intro x hx y hy a b ha hb hab
    simp only [W, Set.mem_ofPred_eq] at hx hy ⊢
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
    have him : (a • x + b • y).im = a * x.im + b * y.im := by simp
    rw [hre, him]
    have hlt_comb : ∀ {u v c : ℝ}, c < u → c < v → c < a * u + b * v := fun {u v c} hu hv => by
      have hc : a * c + b * c = c := by linear_combination c * hab
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this; linarith
      · nlinarith
    have hgt_comb : ∀ {u v c : ℝ}, u < c → v < c → a * u + b * v < c := fun {u v c} hu hv => by
      have hc : a * c + b * c = c := by linear_combination c * hab
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        subst this; linarith
      · nlinarith
    exact ⟨hlt_comb hx.1 hy.1, hgt_comb hx.2.1 hy.2.1, hlt_comb hx.2.2.1 hy.2.2.1, hgt_comb hx.2.2.2 hy.2.2.2⟩
  have hW_ne : W.Nonempty := ⟨(((σ + 2) / 2 : ℝ) : ℂ), by
    simp only [W, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  have hW_sc : IsSimplyConnected W := by
    change SimplyConnectedSpace W
    exact @SimplyConnectedSpace.ofContractible _ _ (hW_conv.contractibleSpace hW_ne)
  have hH_W : ContinuousOn H W := hH.mono (hWsub.trans fun _ h => h.1)
  have hH_ne0 : (0 : ℂ) ∉ H '' W := by
    rintro ⟨s, hsW, hs0⟩
    exact (hWsub hsW).2 hs0
  obtain ⟨L, hL_cont, hL_eq⟩ := Complex.exists_continuousOn_eqOn_exp_comp hW_sc hWo hH_W hH_ne0
  have hpW : Set.MapsTo (sbPath σ T) (Set.Icc 0 1) W := by
    intro t _
    have hm := sbPath_mem_rect hσ.le hT.le t
    have habs := abs_le.mp hm.2.2
    exact ⟨by linarith [hm.1], by linarith [hm.2.1], by linarith [habs.1], by linarith [habs.2]⟩
  refine ⟨L ∘ sbPath σ T, hL_cont.comp (sbPath_continuous σ T).continuousOn hpW,
    fun t ht => hL_eq (hpW ht), ?_⟩
  simp only [Function.comp_apply, sbPath_loop σ T, sub_self, Int.cast_zero, mul_zero]

lemma finite_zeros_on_compact {U K : Set ℂ} {H : ℂ → ℂ}
    (_hUo : IsOpen U) (hUc : IsPreconnected U) (hH : AnalyticOnNhd ℂ H U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hne : ∃ w ∈ U, H w ≠ 0) :
    {z ∈ K | H z = 0}.Finite := by
  by_contra hinf
  have hinf' : Set.Infinite {z ∈ K | H z = 0} := hinf
  obtain ⟨z₀, hz₀K, hz₀_acc⟩ := hK.isCountablyCompact.exists_accPt_of_infinite (Set.sep_subset K _) hinf'
  have hz₀U : z₀ ∈ U := hKU hz₀K
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, H z = 0 := by
    rw [accPt_iff_frequently_nhdsNE] at hz₀_acc
    exact hz₀_acc.mono fun _ h => h.2
  have hzero := hH.eqOn_zero_of_preconnected_of_frequently_eq_zero hUc hz₀U hfreq
  obtain ⟨w, hwU, hw_ne⟩ := hne
  exact hw_ne (hzero hwU)

lemma analyticOrderAt_ne_top_of_ne_zero {U : Set ℂ} {H : ℂ → ℂ}
    (hUc : IsPreconnected U) (hH : AnalyticOnNhd ℂ H U)
    (hne : ∃ w ∈ U, H w ≠ 0) {z : ℂ} (hz : z ∈ U) :
    analyticOrderAt H z ≠ ⊤ := by
  intro htop
  have hev : ∀ᶠ s in 𝓝 z, H s = 0 := analyticOrderAt_eq_top.mp htop
  have hzero := hH.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz hev
  obtain ⟨w, hwU, hw_ne⟩ := hne
  exact hw_ne (hzero hwU)

lemma factor_out_zeros {U : Set ℂ} {H : ℂ → ℂ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hH : AnalyticOnNhd ℂ H U)
    (hne : ∃ w ∈ U, H w ≠ 0) (S : Finset ℂ) (hSU : ∀ z ∈ S, z ∈ U) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G U ∧
      (∀ s ∈ U, H s = G s * ∏ z ∈ S, (s - z) ^ analyticOrderNatAt H z) ∧
      (∀ s ∈ U, s ∉ S → (G s = 0 ↔ H s = 0)) ∧
      (∀ z ∈ S, G z ≠ 0) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨H, hH, fun s _ => by simp, fun _ _ _ => Iff.rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert z₀ s hz₀ ih =>
    have hz₀U : z₀ ∈ U := hSU z₀ (Finset.mem_insert_self z₀ s)
    have hsU : ∀ z ∈ s, z ∈ U := fun z hz => hSU z (Finset.mem_insert_of_mem hz)
    obtain ⟨G, hG_an, hG_eq, hG_zero, hG_nz⟩ := ih hsU
    let P : ℂ → ℂ := fun w => ∏ z ∈ s, (w - z) ^ analyticOrderNatAt H z
    have hP_an : AnalyticAt ℂ P z₀ := by
      unfold P
      have hprod : ∀ t : Finset ℂ, AnalyticAt ℂ (fun w => ∏ z ∈ t, (w - z) ^ analyticOrderNatAt H z) z₀ := by
        intro t
        induction t using Finset.induction_on with
        | empty => simpa using (analyticAt_const (v := (1 : ℂ)))
        | @insert a t ha iht =>
          have heq : (fun w => ∏ z ∈ insert a t, (w - z) ^ analyticOrderNatAt H z) =
              fun w => (w - a) ^ analyticOrderNatAt H a * ∏ z ∈ t, (w - z) ^ analyticOrderNatAt H z := by
            funext w; exact Finset.prod_insert ha
          rw [heq]
          exact ((analyticAt_id.sub analyticAt_const).pow _).mul iht
      exact hprod s
    have hPz₀ : P z₀ ≠ 0 := by
      unfold P
      rw [Finset.prod_ne_zero_iff]
      intro z hz
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => hz₀ (h ▸ hz))
    have hH_ntop : analyticOrderAt H z₀ ≠ ⊤ :=
      analyticOrderAt_ne_top_of_ne_zero hUc hH hne hz₀U
    have hG_ntop : analyticOrderAt G z₀ ≠ ⊤ := by
      intro htop
      have hevG : ∀ᶠ w in 𝓝 z₀, G w = 0 := analyticOrderAt_eq_top.mp htop
      have hevH : ∀ᶠ w in 𝓝 z₀, H w = 0 := by
        filter_upwards [hevG, hUo.mem_nhds hz₀U] with w hwG hwU
        rw [hG_eq w hwU, hwG, zero_mul]
      exact hH_ntop (analyticOrderAt_eq_top.mpr hevH)
    have hord_eq : analyticOrderNatAt G z₀ = analyticOrderNatAt H z₀ := by
      have hev : H =ᶠ[𝓝 z₀] (G * P) := by
        filter_upwards [hUo.mem_nhds hz₀U] with w hwU
        exact hG_eq w hwU
      have h1 : analyticOrderNatAt H z₀ = analyticOrderNatAt (G * P) z₀ := by
        unfold analyticOrderNatAt
        rw [analyticOrderAt_congr hev]
      have hP0 : analyticOrderNatAt P z₀ = 0 := by
        unfold analyticOrderNatAt
        rw [hP_an.analyticOrderAt_eq_zero.mpr hPz₀]
        rfl
      have hP_ntop : analyticOrderAt P z₀ ≠ ⊤ := by
        rw [hP_an.analyticOrderAt_eq_zero.mpr hPz₀]; simp
      rw [h1, analyticOrderNatAt_mul (hG_an z₀ hz₀U) hP_an hG_ntop hP_ntop, hP0, add_zero]
    obtain ⟨g, hg_an, hgz₀, hG_loc⟩ := (hG_an z₀ hz₀U).analyticOrderAt_ne_top.mp hG_ntop
    rw [hord_eq] at hG_loc
    let n₀ : ℕ := analyticOrderNatAt H z₀
    let G' : ℂ → ℂ := fun w => if w = z₀ then g z₀ else G w / (w - z₀) ^ n₀
    have hG'_loc : G' =ᶠ[𝓝 z₀] g := by
      filter_upwards [hG_loc] with w hw
      dsimp only [G']
      by_cases h : w = z₀
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]
        rw [hw, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h))]
    have hG'_an : AnalyticOnNhd ℂ G' U := by
      intro w hwU
      by_cases h : w = z₀
      · subst h
        exact hg_an.congr hG'_loc.symm
      · have hev : G' =ᶠ[𝓝 w] fun y => G y / (y - z₀) ^ n₀ := by
          filter_upwards [isOpen_ne.mem_nhds h] with y hy
          simp [G', hy]
        have hdiv : AnalyticAt ℂ (fun y => G y / (y - z₀) ^ n₀) w :=
          (hG_an w hwU).div ((analyticAt_id.sub analyticAt_const).pow n₀)
            (pow_ne_zero _ (sub_ne_zero.mpr h))
        exact hdiv.congr hev.symm
    refine ⟨G', hG'_an, ?_, ?_, ?_⟩
    · intro w hwU
      rw [hG_eq w hwU, Finset.prod_insert hz₀]
      by_cases h : w = z₀
      · subst h
        have hG0 : G w = (w - w) ^ n₀ * G' w := by
          have := hG_loc.self_of_nhds
          dsimp only at this
          rw [this, smul_eq_mul]
          simp [G', n₀]
        rw [hG0]
        ring
      · dsimp only [G', n₀]
        simp only [h, ↓reduceIte]
        have hpow : (w - z₀) ^ analyticOrderNatAt H z₀ ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr h)
        field_simp [hpow]
    · intro w hwU hw_not
      have hne0 : w ≠ z₀ := fun h => hw_not (h ▸ Finset.mem_insert_self z₀ s)
      have hw_nots : w ∉ s := fun h => hw_not (Finset.mem_insert_of_mem h)
      dsimp only [G']
      simp only [hne0, ↓reduceIte, div_eq_zero_iff]
      simp only [pow_eq_zero_iff', sub_eq_zero, hne0, false_and, or_false]
      exact hG_zero w hwU hw_nots
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzs
      · simpa [G'] using hgz₀
      · have hne0 : z ≠ z₀ := fun h => hz₀ (h ▸ hzs)
        dsimp only [G']
        simp only [hne0, ↓reduceIte]
        exact div_ne_zero (hG_nz z hzs) (pow_ne_zero _ (sub_ne_zero.mpr hne0))

theorem argument_principle_rect {U : Set ℂ} {H : ℂ → ℂ} {σ T : ℝ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hH : AnalyticOnNhd ℂ H U)
    (hne : ∃ w ∈ U, H w ≠ 0) (hσ : σ < 2) (hT : 0 < T)
    (hRU : {s : ℂ | σ ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ T} ⊆ U)
    (hbdry : ∀ t ∈ Set.Icc (0 : ℝ) 1, H (sbPath σ T t) ≠ 0) :
    ∃ Z_R : Finset ℂ,
      (∀ z : ℂ, z ∈ Z_R ↔ σ < z.re ∧ z.re < 2 ∧ |z.im| < T ∧ H z = 0) ∧
      sbWind (H ∘ sbPath σ T) (∑ z ∈ Z_R, (analyticOrderNatAt H z : ℤ)) := by
  let R : Set ℂ := {s : ℂ | σ ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ T}
  have hR_comp : IsCompact R := by
    have h1 : R = Complex.equivRealProdCLM.symm '' (Set.Icc σ 2 ×ˢ Set.Icc (-T) T) := by
      ext s
      simp only [R, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc, abs_le]
      constructor
      · intro hs
        refine ⟨(s.re, s.im), ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩, by apply Complex.ext <;> simp⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, rfl⟩
        exact ⟨by simpa using hx1, by simpa using hx2, ⟨by simpa using hy1, by simpa using hy2⟩⟩
    rw [h1]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hfin := finite_zeros_on_compact hUo hUc hH hR_comp hRU hne
  let Z_R : Finset ℂ := hfin.toFinset
  have hmem_ZR : ∀ z : ℂ, z ∈ Z_R ↔ σ < z.re ∧ z.re < 2 ∧ |z.im| < T ∧ H z = 0 := by
    intro z
    simp only [Z_R, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, R]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hz0⟩
      have hnot_bdry : z ∉ sbPath σ T '' Set.Icc (0 : ℝ) 1 := by
        rintro ⟨t, ht, rfl⟩
        exact hbdry t ht hz0
      have hre1 : σ < z.re := by
        refine lt_of_le_of_ne h1 ?_
        intro heq
        apply hnot_bdry
        let t : ℝ := 1 - (z.im + T) / (8 * T)
        have habs := abs_le.mp h3
        have ht0 : 3 / 4 ≤ t := by
          have hdiv : (z.im + T) / (8 * T) ≤ 1 / 4 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          dsimp only [t]
          linarith
        have ht1 : t ≤ 1 := by dsimp only [t]; linarith [div_nonneg (show 0 ≤ z.im + T by linarith) (by positivity : 0 ≤ 8 * T)]
        refine ⟨t, ⟨by linarith, ht1⟩, ?_⟩
        apply Complex.ext
        · unfold sbPath
          have hle : min 1 (min (4 * t) (3 - 4 * t)) ≤ 0 :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
          simp [max_eq_left hle, heq]
        · unfold sbPath
          have h4t : 4 - 4 * t = (z.im + T) / (2 * T) := by dsimp only [t]; field_simp [hT.ne']; ring
          have h4t_nn : 0 ≤ 4 - 4 * t := by rw [h4t]; exact div_nonneg (by linarith) (by positivity)
          have h4t_le1 : 4 - 4 * t ≤ 1 := by rw [h4t, div_le_one (by positivity)]; linarith
          have hm1 : min (4 * t - 1) (4 - 4 * t) = 4 - 4 * t := min_eq_right (by linarith)
          have hm2 : min 1 (min (4 * t - 1) (4 - 4 * t)) = 4 - 4 * t := by rw [hm1, min_eq_right h4t_le1]
          have hm3 : max 0 (min 1 (min (4 * t - 1) (4 - 4 * t))) = 4 - 4 * t := by rw [hm2, max_eq_right h4t_nn]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          rw [hm3, h4t]
          field_simp [hT.ne']
          ring
      have hre2 : z.re < 2 := by
        refine lt_of_le_of_ne h2 ?_
        intro heq
        apply hnot_bdry
        let t : ℝ := 1 / 4 + (z.im + T) / (8 * T)
        have habs := abs_le.mp h3
        have ht0 : 1 / 4 ≤ t := by dsimp only [t]; linarith [div_nonneg (show 0 ≤ z.im + T by linarith) (by positivity : 0 ≤ 8 * T)]
        have ht1 : t ≤ 1 / 2 := by
          dsimp only [t]
          have : (z.im + T) / (8 * T) ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
          linarith
        refine ⟨t, ⟨by linarith, by linarith⟩, ?_⟩
        apply Complex.ext
        · unfold sbPath
          have hge : 1 ≤ min (4 * t) (3 - 4 * t) := le_min (by linarith) (by linarith)
          simp [min_eq_left hge, heq]
        · unfold sbPath
          have h4t : 4 * t - 1 = (z.im + T) / (2 * T) := by dsimp only [t]; field_simp [hT.ne']; ring
          have h4t_nn : 0 ≤ 4 * t - 1 := by rw [h4t]; exact div_nonneg (by linarith) (by positivity)
          have h4t_le1 : 4 * t - 1 ≤ 1 := by rw [h4t, div_le_one (by positivity)]; linarith
          have hm1 : min (4 * t - 1) (4 - 4 * t) = 4 * t - 1 := min_eq_left (by linarith)
          have hm2 : min 1 (min (4 * t - 1) (4 - 4 * t)) = 4 * t - 1 := by rw [hm1, min_eq_right h4t_le1]
          have hm3 : max 0 (min 1 (min (4 * t - 1) (4 - 4 * t))) = 4 * t - 1 := by rw [hm2, max_eq_right h4t_nn]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
          rw [hm3, h4t]
          field_simp [hT.ne']
          ring
      have him_lt : |z.im| < T := by
        refine lt_of_le_of_ne h3 ?_
        intro heq
        apply hnot_bdry
        rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
        · let t : ℝ := 3 / 4 - (z.re - σ) / (4 * (2 - σ))
          have h2σ : 0 < 2 - σ := by linarith
          have ht0 : 1 / 2 ≤ t := by
            dsimp only [t]
            have : (z.re - σ) / (4 * (2 - σ)) ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
            linarith
          have ht1 : t ≤ 3 / 4 := by
            dsimp only [t]; linarith [div_nonneg (show 0 ≤ z.re - σ by linarith) (by positivity : 0 ≤ 4 * (2 - σ))]
          refine ⟨t, ⟨by linarith, by linarith⟩, ?_⟩
          apply Complex.ext
          · unfold sbPath
            have h3t : 3 - 4 * t = (z.re - σ) / (2 - σ) := by dsimp only [t]; field_simp [h2σ.ne']; ring
            have h3t_nn : 0 ≤ 3 - 4 * t := by rw [h3t]; exact div_nonneg (by linarith) h2σ.le
            have h3t_le1 : 3 - 4 * t ≤ 1 := by rw [h3t, div_le_one h2σ]; linarith
            have hm1 : min (4 * t) (3 - 4 * t) = 3 - 4 * t := min_eq_right (by linarith)
            have hm2 : min 1 (min (4 * t) (3 - 4 * t)) = 3 - 4 * t := by rw [hm1, min_eq_right h3t_le1]
            have hm3 : max 0 (min 1 (min (4 * t) (3 - 4 * t))) = 3 - 4 * t := by rw [hm2, max_eq_right h3t_nn]
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
            rw [hm3, h3t]
            field_simp [h2σ.ne']
            ring
          · unfold sbPath
            have hge : 1 ≤ min (4 * t - 1) (4 - 4 * t) := le_min (by linarith) (by linarith)
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
            rw [min_eq_left hge, max_eq_right zero_le_one, hpos]
            ring
        · let t : ℝ := (z.re - σ) / (4 * (2 - σ))
          have h2σ : 0 < 2 - σ := by linarith
          have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
          have ht1 : t ≤ 1 / 4 := by dsimp only [t]; rw [div_le_iff₀ (by positivity)]; linarith
          refine ⟨t, ⟨ht0, by linarith⟩, ?_⟩
          apply Complex.ext
          · unfold sbPath
            have h4t : 4 * t = (z.re - σ) / (2 - σ) := by dsimp only [t]; field_simp [h2σ.ne']
            have h4t_nn : 0 ≤ 4 * t := by rw [h4t]; exact div_nonneg (by linarith) h2σ.le
            have h4t_le1 : 4 * t ≤ 1 := by rw [h4t, div_le_one h2σ]; linarith
            have hm1 : min (4 * t) (3 - 4 * t) = 4 * t := min_eq_left (by linarith)
            have hm2 : min 1 (min (4 * t) (3 - 4 * t)) = 4 * t := by rw [hm1, min_eq_right h4t_le1]
            have hm3 : max 0 (min 1 (min (4 * t) (3 - 4 * t))) = 4 * t := by rw [hm2, max_eq_right h4t_nn]
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
            rw [hm3, h4t]
            field_simp [h2σ.ne']
            ring
          · unfold sbPath
            have hle : min 1 (min (4 * t - 1) (4 - 4 * t)) ≤ 0 :=
              (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
            simp [max_eq_left hle, hneg]
      exact ⟨hre1, hre2, him_lt, hz0⟩
    · rintro ⟨h1, h2, h3, hz0⟩
      exact ⟨⟨h1.le, h2.le, h3.le⟩, hz0⟩
  have hZR_U : ∀ z ∈ Z_R, z ∈ U := fun z hz =>
    hRU ((Set.Finite.mem_toFinset hfin).mp hz).1
  obtain ⟨G, hG_an, hG_eq, hG_zero, hG_nz⟩ := factor_out_zeros hUo hUc hH hne Z_R hZR_U
  have hG_rect_nz : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → G s ≠ 0 := by
    intro s h1 h2 h3
    by_cases hs : s ∈ Z_R
    · exact hG_nz s hs
    · intro hG0
      have hH0 : H s = 0 := (hG_zero s (hRU ⟨h1, h2, h3⟩) hs).mp hG0
      exact hs ((Set.Finite.mem_toFinset hfin).mpr ⟨⟨h1, h2, h3⟩, hH0⟩)
  have hwG : sbWind (G ∘ sbPath σ T) 0 :=
    sbWind_of_nonzero_rect hUo hG_an.continuousOn hσ hT hRU hG_rect_nz
  have hwP : sbWind (fun t => ∏ z ∈ Z_R, (sbPath σ T t - z) ^ analyticOrderNatAt H z)
      (∑ z ∈ Z_R, (analyticOrderNatAt H z : ℤ)) := by
    have h1 := sbWind_finset_prod Z_R
      (fun z t => (sbPath σ T t - z) ^ analyticOrderNatAt H z)
      (fun z => (analyticOrderNatAt H z : ℤ)) (fun z hz => by
        obtain ⟨h1, h2, h3, _⟩ := (hmem_ZR z).mp hz
        have habs := abs_lt.mp h3
        simpa using sbWind_pow (sbWind_linear h1 h2 habs.1 habs.2) (analyticOrderNatAt H z))
    exact h1
  have hw_tot := sbWind_mul hwG hwP
  rw [zero_add] at hw_tot
  refine ⟨Z_R, hmem_ZR, sbWind_congr (fun t _ => ?_) hw_tot⟩
  have hm := sbPath_mem_rect hσ.le hT.le t
  exact (hG_eq (sbPath σ T t) (hRU hm)).symm

lemma analyticOrderNatAt_conj_symm {U : Set ℂ} {H : ℂ → ℂ} {z : ℂ}
    (hUo : IsOpen U) (hUconj : ∀ s ∈ U, conj s ∈ U)
    (hH : AnalyticOnNhd ℂ H U) (hHconj : ∀ s ∈ U, H (conj s) = conj (H s))
    (hntop : analyticOrderAt H z ≠ ⊤) (hz : z ∈ U) :
    analyticOrderNatAt H (conj z) = analyticOrderNatAt H z := by
  obtain ⟨g, hg_an, hgz, hloc⟩ := (hH z hz).analyticOrderAt_ne_top.mp hntop
  let n : ℕ := analyticOrderNatAt H z
  let gc : ℂ → ℂ := fun w => conj (g (conj w))
  have hgc_an : AnalyticAt ℂ gc (conj z) := by
    have hball : ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.ball z r, DifferentiableAt ℂ g w := by
      have hev := hg_an.eventually_analyticAt
      obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.mp hev
      exact ⟨r, hr, fun w hw => (hsub hw).differentiableAt⟩
    obtain ⟨r, hr, hdiff⟩ := hball
    have hdiff_c : DifferentiableOn ℂ gc (Metric.ball (conj z) r) := by
      intro w hw
      have hcw : conj w ∈ Metric.ball z r := by
        rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
        calc ‖conj w - z‖ = ‖conj (w - conj z)‖ := by rw [map_sub, Complex.conj_conj]
          _ = ‖w - conj z‖ := RCLike.norm_conj _
          _ < r := hw
      have hgw := (hdiff (conj w) hcw).hasDerivAt
      have hgc_hd : HasDerivAt gc (conj (deriv g (conj w))) w := by
        rw [hasDerivAt_iff_tendsto_slope_zero] at hgw ⊢
        have hcomp : Tendsto (fun t : ℂ => conj ((conj t)⁻¹ • (g (conj w + conj t) - g (conj w))))
            (𝓝[≠] 0) (𝓝 (conj (deriv g (conj w)))) := by
          have hconj_tend : Tendsto (fun t : ℂ => conj t) (𝓝[≠] 0) (𝓝[≠] 0) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
            · simpa using (Complex.continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with t ht
              exact (map_ne_zero (starRingEnd ℂ)).mpr ht
          exact (Complex.continuous_conj.tendsto _).comp (hgw.comp hconj_tend)
        refine hcomp.congr fun t => ?_
        dsimp only [gc]
        simp only [smul_eq_mul, map_mul, map_inv₀, Complex.conj_conj, map_sub, map_add]
      exact hgc_hd.differentiableAt.differentiableWithinAt
    exact (hdiff_c.analyticOnNhd Metric.isOpen_ball) (conj z) (Metric.mem_ball_self hr)
  have hgcz : gc (conj z) ≠ 0 := by
    dsimp only [gc]
    rw [Complex.conj_conj]
    exact (map_ne_zero (starRingEnd ℂ)).mpr hgz
  have hloc_c : ∀ᶠ w in 𝓝 (conj z), H w = (w - conj z) ^ n • gc w := by
    have hconj_nhds : Tendsto (fun w : ℂ => conj w) (𝓝 (conj z)) (𝓝 z) := by
      simpa using Complex.continuous_conj.tendsto (conj z)
    have h1 := hconj_nhds.eventually hloc
    have h2 := hUo.mem_nhds (hUconj z hz)
    filter_upwards [h1, h2] with w hw hwU
    have hcwU : conj w ∈ U := hUconj w hwU
    have hHw : H w = conj (H (conj w)) := by
      have := hHconj (conj w) hcwU
      rw [Complex.conj_conj] at this
      exact this
    rw [hHw, hw]
    dsimp only [gc, n]
    simp only [smul_eq_mul, map_mul, map_pow, map_sub, Complex.conj_conj]
  have hH_c := hH (conj z) (hUconj z hz)
  have hord := hH_c.analyticOrderAt_eq_natCast.mpr ⟨gc, hgc_an, hgcz, hloc_c⟩
  unfold analyticOrderNatAt
  rw [hord]
  rfl

theorem argument_principle_rect_symm {U : Set ℂ} {H : ℂ → ℂ} {θ σ T : ℝ}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hUconj : ∀ s ∈ U, conj s ∈ U)
    (hH : AnalyticOnNhd ℂ H U) (hHconj : ∀ s ∈ U, H (conj s) = conj (H s))
    (hne : ∃ w ∈ U, H w ≠ 0) (hθσ : θ < σ) (hσhalf : σ < 1 / 2) (hT : 0 < T)
    (hRU : {s : ℂ | σ ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ T} ⊆ U)
    (hcrit : ∀ s : ℂ, θ < s.re → H s = 0 → s.re = 1 / 2)
    (hbdry : ∀ t ∈ Set.Icc (0 : ℝ) 1, H (sbPath σ T t) ≠ 0) :
    ∃ m : ℕ, sbNum H θ T m ∧
      sbWind (H ∘ sbPath σ T) (2 * (m : ℤ) + (analyticOrderNatAt H (1 / 2 : ℂ) : ℤ)) := by
  have hσ2 : σ < 2 := by linarith
  obtain ⟨Z_R, hZR, hw⟩ := argument_principle_rect hUo hUc hH hne hσ2 hT hRU hbdry
  let B : Finset ℂ := Z_R.filter (fun z => 0 < z.im)
  let Bneg : Finset ℂ := Z_R.filter (fun z => z.im < 0)
  let B0 : Finset ℂ := Z_R.filter (fun z => z.im = 0)
  have hB_iff : ∀ s : ℂ, s ∈ B ↔ θ < s.re ∧ 0 < s.im ∧ s.im ≤ T ∧ H s = 0 := by
    intro s
    simp only [B, Finset.mem_filter, hZR]
    constructor
    · rintro ⟨⟨h1, _, h3, h4⟩, him⟩
      exact ⟨hθσ.trans h1, him, (le_abs_self s.im).trans h3.le, h4⟩
    · rintro ⟨h1, him, hle, h4⟩
      have hre : s.re = 1 / 2 := hcrit s h1 h4
      have hne_T : s.im ≠ T := by
        intro hT_eq
        have hmem_bdry : s ∈ sbPath σ T '' Set.Icc (0 : ℝ) 1 := by
          let t : ℝ := 3 / 4 - (1 / 2 - σ) / (4 * (2 - σ))
          have h2σ : 0 < 2 - σ := by linarith
          have ht0 : 1 / 2 ≤ t := by
            dsimp only [t]
            have : (1 / 2 - σ) / (4 * (2 - σ)) ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
            linarith
          have ht1 : t ≤ 3 / 4 := by
            dsimp only [t]; linarith [div_nonneg (show 0 ≤ 1 / 2 - σ by linarith) (by positivity : 0 ≤ 4 * (2 - σ))]
          refine ⟨t, ⟨by linarith, by linarith⟩, ?_⟩
          apply Complex.ext
          · unfold sbPath
            have h3t : 3 - 4 * t = (1 / 2 - σ) / (2 - σ) := by dsimp only [t]; field_simp [h2σ.ne']; ring
            have h3t_nn : 0 ≤ 3 - 4 * t := by rw [h3t]; exact div_nonneg (by linarith) h2σ.le
            have h3t_le1 : 3 - 4 * t ≤ 1 := by rw [h3t, div_le_one h2σ]; linarith
            have hm1 : min (4 * t) (3 - 4 * t) = 3 - 4 * t := min_eq_right (by linarith)
            have hm2 : min 1 (min (4 * t) (3 - 4 * t)) = 3 - 4 * t := by rw [hm1, min_eq_right h3t_le1]
            have hm3 : max 0 (min 1 (min (4 * t) (3 - 4 * t))) = 3 - 4 * t := by rw [hm2, max_eq_right h3t_nn]
            simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
            rw [hm3, h3t, hre]
            field_simp [h2σ.ne']
            ring
          · unfold sbPath
            have hge : 1 ≤ min (4 * t - 1) (4 - 4 * t) := le_min (by linarith) (by linarith)
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
            rw [min_eq_left hge, max_eq_right zero_le_one, hT_eq]
            ring
        obtain ⟨t, ht, hpt⟩ := hmem_bdry
        exact hbdry t ht (hpt.symm ▸ h4)
      have hlt_T : |s.im| < T := by
        rw [abs_of_pos him]
        exact lt_of_le_of_ne hle hne_T
      exact ⟨⟨by linarith, by linarith, hlt_T, h4⟩, him⟩
  have hsum_neg : (∑ z ∈ Bneg, (analyticOrderNatAt H z : ℤ)) =
      ∑ z ∈ B, (analyticOrderNatAt H z : ℤ) := by
    refine Finset.sum_bij' (fun z _ => conj z) (fun z _ => conj z) ?_ ?_
      (fun _ _ => Complex.conj_conj _) (fun _ _ => Complex.conj_conj _) ?_
    · intro z hz
      simp only [Bneg, B, Finset.mem_filter, hZR] at hz ⊢
      have hzU : z ∈ U := hRU ⟨hz.1.1.le, hz.1.2.1.le, hz.1.2.2.1.le⟩
      have hHz : H (conj z) = 0 := by rw [hHconj z hzU, hz.1.2.2.2, map_zero]
      exact ⟨⟨by simpa using hz.1.1, by simpa using hz.1.2.1, by simpa using hz.1.2.2.1, hHz⟩,
        by simp [hz.2]⟩
    · intro z hz
      simp only [Bneg, B, Finset.mem_filter, hZR] at hz ⊢
      have hzU : z ∈ U := hRU ⟨hz.1.1.le, hz.1.2.1.le, hz.1.2.2.1.le⟩
      have hHz : H (conj z) = 0 := by rw [hHconj z hzU, hz.1.2.2.2, map_zero]
      exact ⟨⟨by simpa using hz.1.1, by simpa using hz.1.2.1, by simpa using hz.1.2.2.1, hHz⟩,
        by simp [hz.2]⟩
    · intro z hz
      simp only [Bneg, Finset.mem_filter, hZR] at hz
      have hzU : z ∈ U := hRU ⟨hz.1.1.le, hz.1.2.1.le, hz.1.2.2.1.le⟩
      have hntop := analyticOrderAt_ne_top_of_ne_zero hUc hH hne hzU
      have h1 := analyticOrderNatAt_conj_symm hUo hUconj hH hHconj hntop hzU
      exact_mod_cast h1.symm
  have hsum_0 : (∑ z ∈ B0, (analyticOrderNatAt H z : ℤ)) =
      (analyticOrderNatAt H (1 / 2 : ℂ) : ℤ) := by
    have hsub : B0 ⊆ {(1 / 2 : ℂ)} := by
      intro z hz
      simp only [B0, Finset.mem_filter, hZR] at hz
      rw [Finset.mem_singleton]
      have hre := hcrit z (hθσ.trans hz.1.1) hz.1.2.2.2
      exact Complex.ext (by simp [hre]) (by simp [hz.2])
    by_cases h0 : H (1 / 2 : ℂ) = 0
    · have hmem : (1 / 2 : ℂ) ∈ B0 := by
        simp only [B0, Finset.mem_filter, hZR]
        refine ⟨⟨by norm_num; linarith, by norm_num, by simpa using hT, h0⟩, by simp⟩
      have heq : B0 = {(1 / 2 : ℂ)} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
      rw [heq, Finset.sum_singleton]
    · have hemp : B0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        have hzeq := Finset.mem_singleton.mp (hsub hz)
        simp only [B0, Finset.mem_filter, hZR] at hz
        exact h0 (hzeq ▸ hz.1.2.2.2)
      rw [hemp, Finset.sum_empty]
      have hhalfU : (1 / 2 : ℂ) ∈ U := hRU ⟨by norm_num; linarith, by norm_num, by simpa using hT.le⟩
      have hord0 : analyticOrderNatAt H (1 / 2 : ℂ) = 0 := by
        unfold analyticOrderNatAt
        rw [(hH (1 / 2 : ℂ) hhalfU).analyticOrderAt_eq_zero.mpr h0]
        rfl
      rw [hord0]; rfl
  have hpart : (∑ z ∈ Z_R, (analyticOrderNatAt H z : ℤ)) =
      (∑ z ∈ B0, (analyticOrderNatAt H z : ℤ)) +
      (∑ z ∈ Bneg, (analyticOrderNatAt H z : ℤ)) +
      (∑ z ∈ B, (analyticOrderNatAt H z : ℤ)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Z_R (fun z : ℂ => z.im = 0)
      (fun z => (analyticOrderNatAt H z : ℤ))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (Z_R.filter (fun z : ℂ => ¬ z.im = 0))
      (fun z : ℂ => z.im < 0) (fun z => (analyticOrderNatAt H z : ℤ))).symm
    have hf1 : (Z_R.filter (fun z : ℂ => ¬ z.im = 0)).filter (fun z : ℂ => z.im < 0) = Bneg := by
      ext z; simp only [Bneg, Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.ne⟩, h.2⟩⟩
    have hf2 : (Z_R.filter (fun z : ℂ => ¬ z.im = 0)).filter (fun z : ℂ => ¬ z.im < 0) = B := by
      ext z; simp only [B, Finset.mem_filter]
      constructor
      · intro h; exact ⟨h.1.1, lt_of_le_of_ne (not_lt.mp h.2) (Ne.symm h.1.2)⟩
      · intro h; exact ⟨⟨h.1, h.2.ne'⟩, not_lt.mpr h.2.le⟩
    rw [hf1, hf2] at h2
    rw [h1, h2, add_assoc]
  refine ⟨∑ z ∈ B, analyticOrderNatAt H z, ⟨B, hB_iff, rfl⟩, ?_⟩
  rw [hpart, hsum_0, hsum_neg] at hw
  have hcast : ((∑ z ∈ B, analyticOrderNatAt H z : ℕ) : ℤ) =
      ∑ z ∈ B, (analyticOrderNatAt H z : ℤ) := by push_cast; rfl
  convert hw using 1
  rw [hcast]
  ring

end

end Conjectures.TriangleLogSaving.SB3Aux
