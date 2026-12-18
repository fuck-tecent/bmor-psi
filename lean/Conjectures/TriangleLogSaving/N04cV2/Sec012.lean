import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset
noncomputable section
open Filter MeasureTheory
namespace TriangleLogSavingN04cV2

/-! Section 0: Zero-counting and block-selection infrastructure -/

def ynI (N : ℕ) (X η : ℝ) :=
  (Icc 1 N).filter (fun n : ℕ => X * (1 - η) ≤ (n : ℝ) ∧ (n : ℝ) ≤ X * (1 + η))

def znM (y : ℝ) := analyticOrderNatAt riemannZeta ((1/2 : ℂ) + (y : ℂ) * Complex.I)
def znMain (T : ℝ) :=
  T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8
def znD (y : ℝ) := Real.log (y / (2 * Real.pi)) / (2 * Real.pi)
def znZ : Prop := ∀ T : ℝ, 3 ≤ T → ∃ Z : Finset ℂ,
  (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0) ∧
  |((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) - znMain T| ≤
    0.2 * Real.log T + 5
def znJ (Γ : Finset ℝ) (a b : ℝ) := Γ.filter (fun y => a < y ∧ y ≤ b)
def znCnt (Γ : Finset ℝ) (a b : ℝ) := ∑ y ∈ znJ Γ a b, (znM y : ℝ)

set_option maxHeartbeats 900000 in
lemma znDisc (Z : znZ) (rh : RiemannHypothesis) {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b)
    (Γ : Finset ℝ) (hΓ : ∀ y : ℝ, a < y → y ≤ b → (y ∈ Γ ↔ 0 < znM y)) :
    |znCnt Γ a b - (znMain b - znMain a)| ≤ 0.2 * Real.log a + 0.2 * Real.log b + 10 := by
  obtain ⟨S, hS, h1⟩ := Z a ha
  obtain ⟨T, hT, h2⟩ := Z b (ha.trans hab)
  let L (y : ℝ) := (1/2 : ℂ) + (y : ℂ) * Complex.I
  have hi (y : ℝ) : (L y).im = y := by simp [L]
  have hr (y : ℝ) : (L y).re = 1/2 := by norm_num [L]
  have hsub : S ⊆ T := by
    intro z hz
    obtain ⟨h, h', hx, hy, he⟩ := (hS z).mp hz
    exact (hT z).mpr ⟨h, h', hx, hy.trans hab, he⟩
  have himg : (znJ Γ a b).image L ⊆ T \ S := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hg, hy1, hy2⟩ := mem_filter.mp hy
    have he : riemannZeta (L y) = 0 :=
      apply_eq_zero_of_analyticOrderNatAt_ne_zero ((hΓ y hy1 hy2).mp hg).ne'
    apply Finset.mem_sdiff.mpr
    rw [hT, hS, hr, hi]
    exact ⟨⟨by norm_num, by norm_num, by linarith, hy2, he⟩, fun h => hy1.not_ge h.2.2.2.1⟩
  let f (z : ℂ) := analyticOrderNatAt riemannZeta z
  have he : (∑ z ∈ (znJ Γ a b).image L, f z) = ∑ z ∈ T \ S, f z := by
    apply sum_subset himg
    intro z hz hn
    by_contra h0
    obtain ⟨hzt, hzs⟩ := mem_sdiff.mp hz
    obtain ⟨hu, hv, hw, hx, hz0⟩ := (hT z).mp hzt
    have hl : a < z.im := lt_of_not_ge fun h =>
      hzs ((hS z).mpr ⟨hu, hv, hw, h, hz0⟩)
    have htr : ¬ ∃ n : ℕ, z = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      simp at hw
    have hn1 : z ≠ 1 := by intro h; subst z; simp at hw
    have hline : L z.im = z := Complex.ext ((hr _).trans (rh z hz0 htr hn1).symm) (hi _)
    have hm : 0 < znM z.im := by
      change 0 < f (L z.im)
      rw [hline]; exact Nat.pos_of_ne_zero h0
    exact hn (mem_image.mpr ⟨z.im, mem_filter.mpr ⟨(hΓ _ hl hx).mpr hm, hl, hx⟩, hline⟩)
  rw [sum_image (show Set.InjOn L (znJ Γ a b) from fun x _ y _ h =>
    (hi x).symm.trans ((congrArg Complex.im h).trans (hi y)))] at he
  have hh := sum_sdiff (f := f) hsub
  rw [← he] at hh
  have heq : (∑ z ∈ T, (f z : ℝ)) = znCnt Γ a b + ∑ z ∈ S, (f z : ℝ) := by
    unfold znCnt znM
    have ht := congrArg (fun n : ℕ => (n : ℝ)) hh.symm
    push_cast at ht
    exact ht
  push_cast at h1 h2
  unfold f at heq
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

lemma ynMain {a b : ℝ} (ha : 10 ≤ a) (hab : a ≤ b)
    (hla : 12 ≤ Real.log a) :
    b - a ≤ znMain b - znMain a ∧ znMain b - znMain a ≤ (b - a) * Real.log b := by
  have ha0 : 0 < a := by linarith
  have hp : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have h1 := Real.log_le_log ha0 hab
  have h2 := Real.log_nonneg hp
  have h3 : Real.log (2 * Real.pi) ≤ 3 := by
    have h := Real.log_le_log (by positivity : 0 < 2 * Real.pi)
      (show 2 * Real.pi ≤ 2^3 by linarith [Real.pi_le_four])
    rw [Real.log_pow] at h
    norm_num at h; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h4 : a * (Real.log b - Real.log a) ≤ b - a := by
    rw [← Real.log_div (ha0.trans_le hab).ne' ha0.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos (ha0.trans_le hab) ha0)
    rw [div_sub_one ha0.ne', le_div_iff₀ ha0] at h
    rwa [mul_comm]
  have he : znMain b - znMain a = ((b - a) * (Real.log b - Real.log (2 * Real.pi) - 1) +
      a * (Real.log b - Real.log a)) / (2 * Real.pi) := by
    rw [znMain, znMain, Real.log_div (ha0.trans_le hab).ne' (by positivity),
      Real.log_div ha0.ne' (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_exp]
    ring
  rw [he, le_div_iff₀ (by positivity)]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left
      (show 2 * Real.pi ≤ Real.log b - Real.log (2 * Real.pi) - 1 by linarith [Real.pi_le_four])
      (sub_nonneg.mpr hab), mul_nonneg ha0.le (sub_nonneg.mpr h1)]
  refine le_trans (b := (b - a) * Real.log b / (2 * Real.pi)) ?_
    (div_le_self (mul_nonneg (sub_nonneg.mpr hab) (by linarith)) hp)
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hab) h2]) (by positivity)

lemma ynCap (Z : znZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {A B N : ℝ} (ha : 10 ≤ A) (hla : 12 ≤ Real.log A) (hab : A ≤ B)
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y)
    (hc : ((∑ y ∈ Γ, znM y : ℕ) : ℝ) ≤ Real.sqrt N / 4)
    (he : A + 10 ≤ Real.sqrt N / 4) : B ≤ Real.sqrt N := by
  have h := znDisc Z rh (by linarith : 3 ≤ A) hab Γ (fun y hy hy' =>
    (hg y).trans ⟨fun hh => hh.2.2, fun hh => ⟨hy, hy', hh⟩⟩)
  have heq : znJ Γ A B = Γ := filter_eq_self.mpr fun y hy =>
    ⟨((hg y).mp hy).1, ((hg y).mp hy).2.1⟩
  rw [znCnt, heq] at h
  rw [Nat.cast_sum] at hc
  linarith [(abs_le.mp h).1, (ynMain ha hab hla).1, Real.log_le_log (by linarith) hab,
    Real.log_le_sub_one_of_pos (show 0 < B by linarith)]

def vOk (A : ℝ) (c : ℕ) (B : ℝ) : Prop :=
  ∃ S : Finset ℝ, (∀ y, y ∈ S ↔ y ∈ Set.Ioc A B ∧ 0 < znM y) ∧ B ∈ S ∧
    (∑ y ∈ S, znM y) ≤ c ∧ ∃ d, B < d ∧ 0 < znM d ∧
      (∀ y, B < y → y < d → znM y = 0) ∧ c < (∑ y ∈ S, znM y) + znM d

lemma vCut {A N x : ℝ} {c : ℕ} (G : Finset ℝ)
    (hg : ∀ y, y ∈ G ↔ A < y ∧ y ≤ N ∧ 0 < znM y)
    (ht : c < ∑ y ∈ G, znM y) (hx : x ∈ G)
    (hl : (∑ y ∈ G.filter (· ≤ x), znM y) ≤ c) :
    ∃ B, vOk A c B ∧ x ≤ B := by
  let S (z : ℝ) := G.filter (· ≤ z)
  let H := G.filter (fun z => (∑ y ∈ S z, znM y) ≤ c)
  have hn : H.Nonempty := ⟨x, mem_filter.mpr ⟨hx, hl⟩⟩
  let B := H.max' hn
  obtain ⟨hb, hm⟩ := mem_filter.mp (H.max'_mem hn)
  change (∑ y ∈ S B, znM y) ≤ c at hm
  have hb' := (hg B).mp hb
  let D := G.filter (B < ·)
  have hd : D.Nonempty := by
    by_contra h
    have he : S B = G := filter_eq_self.mpr fun y hy =>
      le_of_not_gt fun h' => h ⟨y, mem_filter.mpr ⟨hy, h'⟩⟩
    rw [he] at hm
    exact ht.not_ge hm
  let d := D.min' hd
  obtain ⟨hm', hbd⟩ := mem_filter.mp (D.min'_mem hd)
  have hd' := (hg d).mp hm'
  have gap (y : ℝ) (hy : y ∈ G) (h : B < y) : d ≤ y :=
    D.min'_le _ (mem_filter.mpr ⟨hy, h⟩)
  refine ⟨B, ⟨S B, ?_, mem_filter.mpr ⟨hb, le_rfl⟩, hm, d, hbd, hd'.2.2, ?_, ?_⟩,
    H.le_max' _ (mem_filter.mpr ⟨hx, hl⟩)⟩
  · intro y
    simp only [S, mem_filter, hg, Set.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.2⟩, fun h => ⟨⟨h.1.1, h.1.2.trans hb'.2.1, h.2⟩, h.1.2⟩⟩
  · intro y hy hy'
    by_contra h
    exact hy'.not_ge (gap y ((hg y).mpr ⟨hb'.1.trans hy, hy'.le.trans hd'.2.1, Nat.pos_of_ne_zero h⟩) hy)
  · have he : S d = insert d (S B) := by
      ext y
      simp only [S, mem_filter, mem_insert]
      constructor
      · rintro ⟨hy, h⟩
        rcases le_or_gt y B with h' | h'
        · exact Or.inr ⟨hy, h'⟩
        exact Or.inl (le_antisymm h (gap y hy h'))
      · rintro (rfl | ⟨hy, h⟩)
        · exact ⟨hm', le_rfl⟩
        exact ⟨hy, h.trans (le_of_lt hbd)⟩
    have hh : c < ∑ y ∈ S d, znM y := lt_of_not_ge fun h =>
      hbd.not_ge (H.le_max' _ (mem_filter.mpr ⟨hm', h⟩))
    rw [he, sum_insert (show d ∉ S B from fun h => hbd.not_ge (mem_filter.mp h).2), add_comm] at hh
    exact hh

lemma vCount (Z : znZ) (rh : RiemannHypothesis) (N : ℕ) (A : ℝ) (c : ℕ)
    (ha : 100 ≤ A) (hal : 12 ≤ Real.log A) (hL : 1000 * Real.log N ≤ A)
    (hN : 8 * A ≤ N) (hs : A^2 = Real.sqrt N)
    (hc : (c : ℝ) ≤ Real.sqrt N / 4) (hc' : A^2 / 8 < (c : ℝ) + 1) :
    ∃ B, vOk A c B ∧ A < B := by
  obtain ⟨S, hS, _⟩ := Z N (by linarith)
  let G := (S.image Complex.im).filter (fun y => A < y ∧ y ≤ N ∧ 0 < znM y)
  have hg (y : ℝ) : y ∈ G ↔ A < y ∧ y ≤ N ∧ 0 < znM y := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_, h⟩⟩
    let z := (1/2 : ℂ) + (y : ℂ) * Complex.I
    have hi : z.im = y := by simp [z]
    have hr : z.re = 1/2 := by norm_num [z]
    refine mem_image.mpr ⟨z, (hS z).mpr ?_, hi⟩
    rw [hi, hr]
    exact ⟨by norm_num, by norm_num, by linarith [h.1], h.2.1,
      apply_eq_zero_of_analyticOrderNatAt_ne_zero h.2.2.ne'⟩
  have ht : c < ∑ y ∈ G, znM y := by
    by_contra! h
    have hh := ynCap Z rh G (by linarith : 10 ≤ A) hal (by linarith : A ≤ (N : ℝ)) hg
      ((Nat.cast_le.mpr h).trans hc) (by nlinarith)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)]
  have bounds (a b : ℝ) (h : A ≤ a) (h' : a ≤ b) (hn : b ≤ N) :
      b - a - Real.log N - 10 ≤ znCnt G a b ∧ znCnt G a b ≤ (b - a) * Real.log N + Real.log N + 10 := by
    have hd := znDisc Z rh (by linarith : 3 ≤ a) h' G (fun y hy hy' =>
      (hg y).trans ⟨fun u => u.2.2, fun u => ⟨h.trans_lt hy, hy'.trans hn, u⟩⟩)
    have h1 := Real.log_le_log (by linarith) h
    have h2 := Real.log_le_log (by linarith) h'
    have h3 := Real.log_le_log (by linarith) hn
    have hm := ynMain (by linarith : 10 ≤ a) h' (by linarith)
    constructor
    · linarith [hm.1, (abs_le.mp hd).1]
    · linarith [hm.2, (abs_le.mp hd).2, mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h')]
  have hit (a : ℝ) (h : A ≤ a) (h' : a ≤ 4 * A) :
      ∃ y ∈ G, y ∈ Set.Ioc a (2 * a) := by
    have hp : 0 < znCnt G a (2 * a) := by
      linarith [(bounds a (2 * a) h (by linarith) (by linarith)).1]
    obtain ⟨y, hy, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ y ∈ znJ G a (2 * a), (znM y : ℝ)) ≠ 0 from hp.ne')
    exact ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩
  obtain ⟨x, hx, hx1, hx2⟩ := hit (4 * A) (by linarith) le_rfl
  have hl : (∑ z ∈ G.filter (· ≤ x), znM z) ≤ c := by
    have he : znJ G A x = G.filter (· ≤ x) := by
      ext z
      simp only [znJ, mem_filter]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ((hg _).mp h.1).1, h.2⟩⟩
    have h := (bounds A x le_rfl (by linarith) (by linarith)).2
    rw [znCnt, he] at h
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_sum]
    have hn := Real.log_nonneg (by linarith : (1 : ℝ) ≤ N)
    nlinarith only [h, hc', mul_le_mul_of_nonneg_right hx2 hn,
      mul_le_mul_of_nonneg_left hL (by linarith : 0 ≤ A), hL, ha, mul_self_le_mul_self (by norm_num) ha]
  obtain ⟨B, hb, hxb⟩ := vCut G hg ht hx hl
  exact ⟨B, hb, by linarith⟩

def wTri (N : ℕ) (I : Finset ℕ) (h : ℕ → ℕ → ℂ) :=
  ∑ a ∈ I, ∑ b ∈ I, if a + b ≤ N then h a b else 0
def wWide (N : ℕ) (X η : ℝ) := (Icc 1 N).filter (fun a : ℕ => X * (1 - η) ≤ (a : ℝ))
lemma wNarrow {N : ℕ} {X η : ℝ} (hn : (N : ℝ) = 2 * X) (h : ℕ → ℕ → ℂ) :
    wTri N (wWide N X η) h = wTri N (ynI N X η) h := by
  have sub : ynI N X η ⊆ wWide N X η := fun n h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
  have hi (a b : ℕ) (ha : a ∈ wWide N X η) (hb : b ∈ wWide N X η) (hab : a + b ≤ N) :
      a ∈ ynI N X η := by
    have h' : (a : ℝ) + b ≤ N := by exact_mod_cast hab
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2, by linarith [(mem_filter.mp hb).2]⟩
  unfold wTri
  symm
  trans ∑ a ∈ ynI N X η, ∑ b ∈ wWide N X η, if a + b ≤ N then h a b else 0
  · refine sum_congr rfl fun a ha => sum_subset sub fun b hb hnb => ?_
    exact by split_ifs with h; exact False.elim (hnb (hi b a hb (sub ha) (by omega))); rfl
  exact sum_subset sub fun a ha hna => sum_eq_zero fun b hb => by
    split_ifs with h
    · exact False.elim (hna (hi a b ha hb h))
    · rfl

lemma interval_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → E)
    (hi : Integrable (Function.uncurry f) ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d)))) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  exact MeasureTheory.integral_integral_swap hi

lemma integrable_prod_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} (f : ℝ → ℝ → E)
    (hm : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))))
    (M : ℝ) (hM : ∀ x ∈ Set.Ioc a b, ∀ y ∈ Set.Ioc c d, ‖f x y‖ ≤ M) :
    Integrable (Function.uncurry f) ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (Set.Ioc c d)) := ⟨by simp⟩
  have hae : ∀ᵐ p ∂((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))),
      ‖Function.uncurry f p‖ ≤ M := by
    rw [Measure.prod_restrict]
    refine (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono ?_
    intro ⟨x, y⟩ ⟨hx, hy⟩
    exact hM x hx y hy
  exact ⟨hm, HasFiniteIntegral.of_bounded hae⟩

/-! Section 1: Abel summation identity and Dirichlet integral bound -/

def errE (Γ : Finset ℝ) (A t : ℝ) : ℝ :=
  (∑ y ∈ Γ.filter (· ≤ t), (znM y : ℝ)) - (znMain t - znMain A)

lemma errE_eq_cnt {Γ : Finset ℝ} {A B t : ℝ} (hΓ : ∀ y ∈ Γ, A < y ∧ y ≤ B) (_ht : A ≤ t) :
    errE Γ A t = znCnt Γ A t - (znMain t - znMain A) := by
  unfold errE znCnt znJ
  have heq : Γ.filter (· ≤ t) = Γ.filter (fun y => A < y ∧ y ≤ t) := by
    ext y
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1, (hΓ y h.1).1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [heq]

lemma errE_bound (Z : znZ) (rh : RiemannHypothesis) {Γ : Finset ℝ} {A B : ℝ}
    {N : ℕ} (ha : 3 ≤ A) (hbn : B ≤ N) (hΓ : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y) :
    ∀ t ∈ Set.Icc A B, |errE Γ A t| ≤ 30 * Real.log N := by
  intro t ht
  rw [errE_eq_cnt (fun y hy => ⟨((hΓ y).mp hy).1, ((hΓ y).mp hy).2.1⟩) ht.1]
  have hd := znDisc Z rh ha ht.1 Γ (fun y hy1 hy2 =>
    (hΓ y).trans ⟨fun u => u.2.2, fun u => ⟨hy1, hy2.trans ht.2, u⟩⟩)
  have ht0 : 0 < t := by linarith [ht.1]
  have hl1 := Real.log_le_log (by linarith) (ht.1.trans (ht.2.trans hbn))
  have hl2 := Real.log_le_log ht0 (ht.2.trans hbn)
  have hl0 : 1 ≤ Real.log N := by
    have : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (by positivity) (this.trans (ha.trans (ht.1.trans (ht.2.trans hbn))))
  linarith [hd]

lemma errE_aestronglyMeasurable (Γ : Finset ℝ) {A B : ℝ} (_hA : 0 < A) :
    AEStronglyMeasurable (errE Γ A) (volume.restrict (Set.Ioc A B)) := by
  have hm1 : Measurable (fun t : ℝ => ∑ y ∈ Γ.filter (· ≤ t), (znM y : ℝ)) := by
    have heq : (fun t : ℝ => ∑ y ∈ Γ.filter (· ≤ t), (znM y : ℝ)) =
        fun t => ∑ y ∈ Γ, if y ≤ t then (znM y : ℝ) else 0 := by
      ext t; rw [Finset.sum_filter]
    rw [heq]
    refine Finset.measurable_sum Γ fun y _ => ?_
    exact Measurable.ite (measurableSet_Ici (a := y)) measurable_const measurable_const
  have hm2 : Measurable (fun t : ℝ => znMain t - znMain A) := by
    refine Measurable.sub ?_ measurable_const
    refine Measurable.add ?_ measurable_const
    exact (measurable_id.div_const _).mul ((measurable_id.div_const _).log)
  exact (hm1.sub hm2).aestronglyMeasurable

lemma hasDerivAt_znMain {t : ℝ} (ht : 0 < t) : HasDerivAt znMain (znD t) t := by
  unfold znMain znD
  have hc : (t / (2 * Real.pi * Real.exp 1)) ≠ 0 := by positivity
  have hlog := ((hasDerivAt_id t).div_const (2 * Real.pi * Real.exp 1)).log hc
  have hmul := ((hasDerivAt_id t).div_const (2 * Real.pi)).mul hlog
  have hadd := hmul.add (hasDerivAt_const t (7 / 8 : ℝ))
  refine hadd.congr_deriv ?_
  have heq1 : Real.log (t / (2 * Real.pi * Real.exp 1)) =
      Real.log (t / (2 * Real.pi)) - 1 := by
    rw [show t / (2 * Real.pi * Real.exp 1) = (t / (2 * Real.pi)) / Real.exp 1 by ring,
      Real.log_div (by positivity) (by positivity), Real.log_exp]
  simp only [id_eq]
  rw [heq1]
  field_simp [ht.ne', Real.pi_ne_zero, Real.exp_ne_zero 1]
  ring

lemma abel_sum_eq {Γ : Finset ℝ} {A B : ℝ} (hA : 0 < A) (hab : A ≤ B)
    (hΓ : ∀ y ∈ Γ, A < y ∧ y ≤ B) {g g' : ℝ → ℂ}
    (hg : ∀ t ∈ Set.uIcc A B, HasDerivAt g (g' t) t) (hg' : ContinuousOn g' (Set.uIcc A B)) :
    (∑ y ∈ Γ, (znM y : ℂ) * g y) - ∫ t in A..B, g t * (znD t : ℂ) =
      (errE Γ A B : ℂ) * g B - ∫ t in A..B, (errE Γ A t : ℂ) * g' t := by
  have hgi : IntervalIntegrable g' volume A B := hg'.intervalIntegrable
  have hstep : ∀ y ∈ Γ, (znM y : ℂ) * g y =
      (znM y : ℂ) * g B - ∫ t in A..B, (if y ≤ t then (znM y : ℂ) else 0) * g' t := by
    intro y hy
    obtain ⟨hya, hyb⟩ := hΓ y hy
    have hftc : ∫ t in y..B, g' t = g B - g y := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_
        (hgi.mono_set (Set.uIcc_subset_uIcc (by simp [hab, hya.le, hyb]) (by simp [hab])))
      intro t ht
      exact hg t (Set.uIcc_subset_uIcc (by simp [hab, hya.le, hyb]) (by simp [hab]) ht)
    have hiAy : IntervalIntegrable (fun t => if y ≤ t then g' t else 0) volume A y := by
      refine (intervalIntegrable_const (c := (0 : ℂ))).congr_uIoo ?_
      intro t ht
      rw [Set.uIoo_of_le hya.le] at ht
      simp [ht.2.not_ge]
    have hiyB : IntervalIntegrable (fun t => if y ≤ t then g' t else 0) volume y B := by
      refine (hgi.mono_set (Set.uIcc_subset_uIcc (by simp [hab, hya.le, hyb]) (by simp [hab]))).congr_uIoo ?_
      intro t ht
      rw [Set.uIoo_of_le hyb] at ht
      simp [ht.1.le]
    have hAy : (∫ t in A..y, if y ≤ t then g' t else 0) = 0 := by
      rw [← intervalIntegral.integral_zero (a := A) (b := y) (μ := volume)]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ t ∂volume, t ≠ y := ae_iff.mpr (by simp)
      filter_upwards [hne] with t hne' ht
      rw [Set.uIoc_of_le hya.le] at ht
      simp [lt_of_le_of_ne ht.2 hne' |>.not_ge]
    have hyB : (∫ t in y..B, if y ≤ t then g' t else 0) = ∫ t in y..B, g' t := by
      refine intervalIntegral.integral_congr ?_
      intro t ht
      rw [Set.uIcc_of_le hyb] at ht
      simp [ht.1]
    have hind : (∫ t in A..B, (if y ≤ t then (znM y : ℂ) else 0) * g' t) =
        (znM y : ℂ) * (g B - g y) := by
      have heq1 : (fun t => (if y ≤ t then (znM y : ℂ) else 0) * g' t) =
          (fun t => (znM y : ℂ) * (if y ≤ t then g' t else 0)) := by
        ext t; split_ifs <;> ring
      rw [heq1, intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add_adjacent_intervals hiAy hiyB,
        hAy, zero_add, hyB, hftc]
    rw [hind]; ring
  have hsum : (∑ y ∈ Γ, (znM y : ℂ) * g y) = (∑ y ∈ Γ, (znM y : ℂ)) * g B -
      ∫ t in A..B, (∑ y ∈ Γ.filter (· ≤ t), (znM y : ℂ)) * g' t := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1
    rw [← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Finset.sum_mul, Finset.sum_filter]
      simp only [ite_mul, zero_mul]
    · intro y hy
      obtain ⟨hya, hyb⟩ := hΓ y hy
      have hiAy : IntervalIntegrable (fun t => if y ≤ t then (znM y : ℂ) * g' t else 0) volume A y := by
        refine (intervalIntegrable_const (c := (0 : ℂ))).congr_uIoo ?_
        intro t ht
        rw [Set.uIoo_of_le hya.le] at ht
        simp [ht.2.not_ge]
      have hiyB : IntervalIntegrable (fun t => if y ≤ t then (znM y : ℂ) * g' t else 0) volume y B := by
        refine ((hgi.mono_set (Set.uIcc_subset_uIcc (by simp [hab, hya.le, hyb]) (by simp [hab]))).const_mul
          (znM y : ℂ)).congr_uIoo ?_
        intro t ht
        rw [Set.uIoo_of_le hyb] at ht
        simp [ht.1.le]
      refine (hiAy.trans hiyB).congr fun t _ => ?_
      split_ifs <;> ring
  have hM : IntervalIntegrable (fun t => ((znMain t - znMain A : ℝ) : ℂ) * g' t) volume A B := by
    have hc : ContinuousOn (fun t : ℝ => ((znMain t - znMain A : ℝ) : ℂ)) (Set.uIcc A B) := by
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine ContinuousOn.sub ?_ continuousOn_const
      refine ContinuousOn.add (ContinuousOn.mul ((continuous_id : Continuous fun t : ℝ => t).div_const _).continuousOn ?_)
        continuousOn_const
      exact ContinuousOn.log (((continuous_id : Continuous fun t : ℝ => t).div_const _).continuousOn) fun t ht => by
        rw [Set.uIcc_of_le hab] at ht
        have := hA.trans_le ht.1
        have hne : 2 * Real.pi * Real.exp 1 ≠ 0 := by positivity
        exact div_ne_zero this.ne' hne
    exact hgi.continuousOn_mul hc
  have hD : IntervalIntegrable (fun t => (znD t : ℂ)) volume A B := by
    refine ContinuousOn.intervalIntegrable ?_
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact (ContinuousOn.log (((continuous_id : Continuous fun t : ℝ => t).div_const _).continuousOn) fun t ht => by
      rw [Set.uIcc_of_le hab] at ht
      have := hA.trans_le ht.1
      have hne : 2 * Real.pi ≠ 0 := by positivity
      exact div_ne_zero this.ne' hne).div_const _
  have hibp : ∫ t in A..B, g t * (znD t : ℂ) =
      ((znMain B - znMain A : ℝ) : ℂ) * g B - ∫ t in A..B, ((znMain t - znMain A : ℝ) : ℂ) * g' t := by
    have hder : ∀ t ∈ Set.uIcc A B,
        HasDerivAt (fun x => ((znMain x - znMain A : ℝ) : ℂ)) (znD t : ℂ) t := by
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have hd := (hasDerivAt_znMain (hA.trans_le ht.1)).sub_const (znMain A)
      exact hd.ofReal_comp
    have heq := intervalIntegral.integral_mul_deriv_eq_deriv_mul hder hg hD hgi
    simp only [sub_self, Complex.ofReal_zero, zero_mul, sub_zero] at heq
    have hc2 : (∫ t in A..B, g t * (znD t : ℂ)) = ∫ t in A..B, (znD t : ℂ) * g t :=
      intervalIntegral.integral_congr fun t _ => mul_comm _ _
    rw [hc2, heq]; ring
  rw [hsum, hibp]
  have hsub : (∫ t in A..B, (∑ y ∈ Γ.filter (· ≤ t), (znM y : ℂ)) * g' t) -
      ∫ t in A..B, ((znMain t - znMain A : ℝ) : ℂ) * g' t =
      ∫ t in A..B, (errE Γ A t : ℂ) * g' t := by
    rw [← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun t _ => ?_
      unfold errE
      push_cast
      ring
    · have hsum_int : IntervalIntegrable (∑ y ∈ Γ, fun t => (if y ≤ t then (znM y : ℂ) else 0) * g' t) volume A B := by
        refine IntervalIntegrable.sum Γ fun y hy => ?_
        obtain ⟨hya, hyb⟩ := hΓ y hy
        have hiAy : IntervalIntegrable (fun t => (if y ≤ t then (znM y : ℂ) else 0) * g' t) volume A y := by
          refine (intervalIntegrable_const (c := (0 : ℂ))).congr_uIoo ?_
          intro t ht
          rw [Set.uIoo_of_le hya.le] at ht
          simp [ht.2.not_ge]
        have hiyB : IntervalIntegrable (fun t => (if y ≤ t then (znM y : ℂ) else 0) * g' t) volume y B := by
          refine ((hgi.mono_set (Set.uIcc_subset_uIcc (by simp [hab, hya.le, hyb]) (by simp [hab]))).const_mul
            (znM y : ℂ)).congr_uIoo ?_
          intro t ht
          rw [Set.uIoo_of_le hyb] at ht
          simp [ht.1.le]
        exact hiAy.trans hiyB
      refine hsum_int.congr fun t _ => ?_
      simp only [Finset.sum_apply, ← Finset.sum_mul, Finset.sum_filter]
    · exact hM
  have heqB : Γ.filter (· ≤ B) = Γ := Finset.filter_eq_self.mpr fun y hy => (hΓ y hy).2
  have hdiff : ((∑ y ∈ Γ, (znM y : ℂ)) * g B - ((znMain B - znMain A : ℝ) : ℂ) * g B) =
      (errE Γ A B : ℂ) * g B := by
    unfold errE
    rw [heqB]
    push_cast
    ring
  rw [← hdiff, ← hsub]
  ring

lemma dirichlet_sinc_bound {R : ℝ} (hR : 0 ≤ R) :
    |(∫ x in (0 : ℝ)..R, Real.sinc x) - Real.pi / 2| ≤ 8 / (1 + R) := by
  rcases le_or_gt R 1 with hR1 | hR1
  · have hb : |∫ x in (0 : ℝ)..R, Real.sinc x| ≤ R := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := R) (C := 1)
        (f := Real.sinc) (fun x _ => by simpa [Real.norm_eq_abs] using Real.abs_sinc_le_one x)
      simpa [Real.norm_eq_abs, abs_of_nonneg hR] using h1
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hd : (3 : ℝ) ≤ 8 / (1 + R) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have htri := abs_sub (∫ x in (0 : ℝ)..R, Real.sinc x) (Real.pi / 2)
    rw [abs_of_pos (by positivity : 0 < Real.pi / 2)] at htri
    linarith
  · have hRp : 0 < R := by linarith
    have hf_cont : Continuous (fun p : ℝ × ℝ => Real.exp (-p.1 * p.2) * Real.sin p.2) :=
      (Real.continuous_exp.comp ((continuous_fst.neg).mul continuous_snd)).mul
        (Real.continuous_sin.comp continuous_snd)
    have hf_int : Integrable (Function.uncurry fun t x : ℝ => Real.exp (-t * x) * Real.sin x)
        ((volume.restrict (Set.Ioc 0 R)).prod (volume.restrict (Set.Ioc 0 R))) := by
      refine integrable_prod_of_bound _ (hf_cont.aestronglyMeasurable) 1 fun t ht x hx => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-t * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1, hx.1])
      exact (mul_le_mul hexp (Real.abs_sin_le_one x) (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hswap := interval_swap hR hR (fun t x => Real.exp (-t * x) * Real.sin x) hf_int
    have hx_int (t : ℝ) :
        (∫ x in (0 : ℝ)..R, Real.exp (-t * x) * Real.sin x) =
          (1 - Real.exp (-t * R) * (t * Real.sin R + Real.cos R)) / (1 + t ^ 2) := by
      let F (x : ℝ) := -(Real.exp (-t * x) * (t * Real.sin x + Real.cos x)) / (1 + t ^ 2)
      have hder : ∀ x ∈ Set.uIcc 0 R, HasDerivAt F (Real.exp (-t * x) * Real.sin x) x := by
        intro x _
        have h1 := ((hasDerivAt_id x).const_mul (-t)).exp
        have h2 := ((Real.hasDerivAt_sin x).const_mul t).add (Real.hasDerivAt_cos x)
        have h3 := (h1.mul h2).neg.div_const (1 + t ^ 2)
        refine h3.congr_deriv ?_
        have hnz : 1 + t ^ 2 ≠ 0 := by positivity
        simp only [Pi.add_apply, id_eq]
        field_simp [hnz]
        ring
      have hcc : ContinuousOn (fun x => Real.exp (-t * x) * Real.sin x) (Set.uIcc 0 R) :=
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_id : Continuous fun x : ℝ => x))).mul
          Real.continuous_sin).continuousOn
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcc.intervalIntegrable]
      simp only [F, mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero]
      ring
    have ht_int_ae : ∀ᵐ x ∂volume.restrict (Set.Ioc 0 R),
        (∫ t in (0 : ℝ)..R, Real.exp (-t * x) * Real.sin x) =
          Real.sinc x - Real.sinc x * Real.exp (-R * x) := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
      have hx0 : 0 < x := hx.1
      have heq1 : (fun t => Real.exp (-t * x) * Real.sin x) = fun t => Real.sin x * Real.exp ((-x) * t) := by
        ext t; ring_nf
      rw [heq1, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (f := Real.exp) (neg_ne_zero.mpr hx0.ne'),
        integral_exp, mul_zero, smul_eq_mul, Real.sinc_of_ne_zero hx0.ne']
      field_simp [hx0.ne']
      rw [Real.exp_zero]
      ring
    have hL : (∫ t in (0 : ℝ)..R, ∫ x in (0 : ℝ)..R, Real.exp (-t * x) * Real.sin x) =
        Real.arctan R - ∫ t in (0 : ℝ)..R, Real.exp (-t * R) * (t * Real.sin R + Real.cos R) / (1 + t ^ 2) := by
      simp_rw [hx_int, sub_div]
      rw [intervalIntegral.integral_sub]
      · simp_rw [one_div]
        rw [integral_inv_one_add_sq, Real.arctan_zero, sub_zero]
      · have hden : Continuous (fun t : ℝ => 1 + t ^ 2) := continuous_const.add (continuous_pow 2)
        exact (continuous_const.div hden (fun t => by positivity)).continuousOn.intervalIntegrable
      · have hden : Continuous (fun t : ℝ => 1 + t ^ 2) := continuous_const.add (continuous_pow 2)
        have hnum : Continuous (fun t : ℝ => Real.exp (-t * R) * (t * Real.sin R + Real.cos R)) :=
          (Real.continuous_exp.comp ((continuous_id : Continuous fun t : ℝ => t).neg.mul continuous_const)).mul
            (((continuous_id : Continuous fun t : ℝ => t).mul continuous_const).add continuous_const)
        exact (hnum.div hden (fun t => by positivity)).continuousOn.intervalIntegrable
    have hR_eq : (∫ x in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R, Real.exp (-t * x) * Real.sin x) =
        (∫ x in (0 : ℝ)..R, Real.sinc x) - ∫ x in (0 : ℝ)..R, Real.sinc x * Real.exp (-R * x) := by
      have heq : (∫ x in (0 : ℝ)..R, ∫ t in (0 : ℝ)..R, Real.exp (-t * x) * Real.sin x) =
          ∫ x in (0 : ℝ)..R, Real.sinc x - Real.sinc x * Real.exp (-R * x) := by
        rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
        exact MeasureTheory.integral_congr_ae ht_int_ae
      rw [heq, intervalIntegral.integral_sub]
      · exact Real.continuous_sinc.continuousOn.intervalIntegrable
      · exact (Real.continuous_sinc.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id : Continuous fun x : ℝ => x)))).continuousOn.intervalIntegrable
    have htail1 : |∫ t in (0 : ℝ)..R, Real.exp (-t * R) * (t * Real.sin R + Real.cos R) / (1 + t ^ 2)| ≤ 2 / R := by
      have hint_exp : (∫ t in (0 : ℝ)..R, 2 * Real.exp (-R * t)) ≤ 2 / R := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_mul_left (f := Real.exp) (neg_ne_zero.mpr hRp.ne'),
          integral_exp, mul_zero, smul_eq_mul]
        have he1 : 0 ≤ Real.exp (-R * R) := (Real.exp_pos _).le
        rw [show 2 * ((-R)⁻¹ * (Real.exp (-R * R) - Real.exp 0)) = 2 * (1 - Real.exp (-R * R)) / R by
          rw [Real.exp_zero]; ring]
        exact div_le_div_of_nonneg_right (by linarith) hRp.le
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le hR ?_ ?_).trans hint_exp
      · refine ae_of_all _ fun t ht => ?_
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < 1 + t ^ 2)]
        have hb1 : |t * Real.sin R + Real.cos R| ≤ 2 * (1 + t ^ 2) := by
          have hs := Real.abs_sin_le_one R
          have hc := Real.abs_cos_le_one R
          have ht0 : 0 ≤ t := ht.1.le
          have htri : |t * Real.sin R + Real.cos R| ≤ t + 1 := by
            calc |t * Real.sin R + Real.cos R| ≤ |t * Real.sin R| + |Real.cos R| := abs_add_le _ _
              _ = t * |Real.sin R| + |Real.cos R| := by rw [abs_mul, abs_of_nonneg ht0]
              _ ≤ t * 1 + 1 := by linarith [mul_le_mul_of_nonneg_left hs ht0]
              _ = t + 1 := by ring
          nlinarith [sq_nonneg (t - 1)]
        calc Real.exp (-t * R) * |t * Real.sin R + Real.cos R| / (1 + t ^ 2)
            ≤ Real.exp (-t * R) * (2 * (1 + t ^ 2)) / (1 + t ^ 2) := by gcongr
          _ = 2 * Real.exp (-R * t) := by
              have : (1 + t ^ 2) ≠ 0 := by positivity
              field_simp [this]
      · exact ContinuousOn.intervalIntegrable (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id : Continuous fun t : ℝ => t)))).continuousOn
    have htail2 : |∫ x in (0 : ℝ)..R, Real.sinc x * Real.exp (-R * x)| ≤ 1 / R := by
      have hint_exp : (∫ x in (0 : ℝ)..R, Real.exp (-R * x)) ≤ 1 / R := by
        rw [intervalIntegral.integral_comp_mul_left (f := Real.exp) (neg_ne_zero.mpr hRp.ne'),
          integral_exp, mul_zero, smul_eq_mul, Real.exp_zero]
        have he1 : 0 ≤ Real.exp (-R * R) := (Real.exp_pos _).le
        rw [show (-R)⁻¹ * (Real.exp (-R * R) - 1) = (1 - Real.exp (-R * R)) / R by ring]
        exact div_le_div_of_nonneg_right (by linarith) hRp.le
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le hR ?_ ?_).trans hint_exp
      · refine ae_of_all _ fun x _ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        simpa using mul_le_mul_of_nonneg_right (Real.abs_sinc_le_one x) (Real.exp_pos _).le
      · exact ContinuousOn.intervalIntegrable (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id : Continuous fun x : ℝ => x))).continuousOn
    have harc : |Real.arctan R - Real.pi / 2| ≤ 1 / R := by
      have h1 : Real.arctan R - Real.pi / 2 = -Real.arctan R⁻¹ := by
        have := Real.arctan_inv_of_pos hRp
        linarith
      rw [h1, abs_neg, abs_of_nonneg (Real.arctan_nonneg.mpr (inv_nonneg.mpr hR))]
      simpa [one_div] using Real.arctan_le_self (inv_nonneg.mpr hR)
    have hcomb : |(∫ x in (0 : ℝ)..R, Real.sinc x) - Real.pi / 2| ≤ 4 / R := by
      have hmain : (∫ x in (0 : ℝ)..R, Real.sinc x) - Real.pi / 2 =
          (Real.arctan R - Real.pi / 2) -
            (∫ t in (0 : ℝ)..R, Real.exp (-t * R) * (t * Real.sin R + Real.cos R) / (1 + t ^ 2)) +
            (∫ x in (0 : ℝ)..R, Real.sinc x * Real.exp (-R * x)) := by
        linarith [hswap, hL, hR_eq]
      rw [hmain]
      have htri1 := abs_add_le
        ((Real.arctan R - Real.pi / 2) -
          ∫ t in (0 : ℝ)..R, Real.exp (-t * R) * (t * Real.sin R + Real.cos R) / (1 + t ^ 2))
        (∫ x in (0 : ℝ)..R, Real.sinc x * Real.exp (-R * x))
      have htri2 := abs_sub (Real.arctan R - Real.pi / 2)
        (∫ t in (0 : ℝ)..R, Real.exp (-t * R) * (t * Real.sin R + Real.cos R) / (1 + t ^ 2))
      have hsum4 : 1 / R + 2 / R + 1 / R = 4 / R := by ring
      linarith [htri1, htri2, harc, htail1, htail2, hsum4]
    refine hcomb.trans ?_
    rw [div_le_div_iff₀ hRp (by positivity)]
    linarith

/-! Section 2: Elementary Fejer L2 bound -/

lemma abs_le_one_sq {x : ℝ} (h : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  have hx := abs_nonneg x
  nlinarith [sq_abs x]

lemma one_lt_sq_of_one_lt_abs {x : ℝ} (h : 1 < |x|) : 1 < x ^ 2 := by
  have hx := abs_nonneg x
  nlinarith [sq_abs x]

lemma sinc_sq_le (v : ℝ) : (Real.sinc v) ^ 2 ≤ 2 / (1 + v ^ 2) := by
  rcases le_or_gt |v| 1 with hv | hv
  · have h1 : (Real.sinc v) ^ 2 ≤ 1 := abs_le_one_sq (Real.abs_sinc_le_one v)
    have hv2 : v ^ 2 ≤ 1 := abs_le_one_sq hv
    refine h1.trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  · have hv0 : v ≠ 0 := by intro h; subst h; simp at hv; linarith
    have hv2 : 1 < v ^ 2 := one_lt_sq_of_one_lt_abs hv
    rw [Real.sinc_of_ne_zero hv0, div_pow]
    have hs : (Real.sin v) ^ 2 ≤ 1 := abs_le_one_sq (Real.abs_sin_le_one v)
    have h1 : (Real.sin v) ^ 2 / v ^ 2 ≤ 1 / v ^ 2 :=
      div_le_div_of_nonneg_right hs (sq_nonneg v)
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

lemma fejer_kernel_integral {δ : ℝ} (hδ : 0 < δ) {p q : ℝ} (hpq : p ≤ q) :
    ∫ u in p..q, 4 * δ * (Real.sinc (δ * u)) ^ 2 ≤ 8 * Real.pi := by
  have hi1 : IntervalIntegrable (fun u => 4 * δ * (Real.sinc (δ * u)) ^ 2) volume p q :=
    (continuous_const.mul ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)).continuousOn.intervalIntegrable
  have hden : Continuous (fun u : ℝ => 1 + (δ * u) ^ 2) :=
    continuous_const.add ((continuous_const.mul continuous_id).pow 2)
  have hi2 : IntervalIntegrable (fun u => 8 * δ * (1 + (δ * u) ^ 2)⁻¹) volume p q :=
    (continuous_const.mul (hden.inv₀ (fun u => by positivity))).continuousOn.intervalIntegrable
  have hle : ∫ u in p..q, 4 * δ * (Real.sinc (δ * u)) ^ 2 ≤ ∫ u in p..q, 8 * δ * (1 + (δ * u) ^ 2)⁻¹ := by
    refine intervalIntegral.integral_mono_on hpq hi1 hi2 fun u _ => ?_
    have hss := sinc_sq_le (δ * u)
    have h4 : 0 ≤ 4 * δ := by positivity
    calc 4 * δ * (Real.sinc (δ * u)) ^ 2 ≤ 4 * δ * (2 / (1 + (δ * u) ^ 2)) := mul_le_mul_of_nonneg_left hss h4
      _ = 8 * δ * (1 + (δ * u) ^ 2)⁻¹ := by ring
  refine hle.trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := fun v => (1 + v ^ 2)⁻¹) hδ.ne',
    smul_eq_mul, integral_inv_one_add_sq]
  have heq : 8 * δ * (δ⁻¹ * (Real.arctan (δ * q) - Real.arctan (δ * p))) =
      8 * (Real.arctan (δ * q) - Real.arctan (δ * p)) := by field_simp [hδ.ne']
  rw [heq]
  linarith [Real.arctan_lt_pi_div_two (δ * q), Real.neg_pi_div_two_lt_arctan (δ * p)]

lemma fejer_cos_int {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    ∫ s in (-2 * δ)..(2 * δ), (2 - |s| / δ) * Real.cos (s * u) = 4 * δ * (Real.sinc (δ * u)) ^ 2 := by
  have hc : Continuous (fun s : ℝ => (2 - |s| / δ) * Real.cos (s * u)) :=
    (continuous_const.sub (continuous_abs.div_const δ)).mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const))
  have h1 : (∫ s in (-2 * δ)..0, (2 - |s| / δ) * Real.cos (s * u)) =
      ∫ s in (0 : ℝ)..(2 * δ), (2 - |s| / δ) * Real.cos (s * u) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun s => (2 - |s| / δ) * Real.cos (s * u)) (a := (0 : ℝ)) (b := 2 * δ)
    simp only [abs_neg, neg_mul, Real.cos_neg, neg_zero] at hcomp
    rw [show -2 * δ = -(2 * δ) by ring]
    exact hcomp.symm
  have h2 : (∫ s in (-2 * δ)..(2 * δ), (2 - |s| / δ) * Real.cos (s * u)) =
      2 * ∫ s in (0 : ℝ)..(2 * δ), (2 - s / δ) * Real.cos (s * u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.continuousOn.intervalIntegrable) (hc.continuousOn.intervalIntegrable), h1, two_mul]
    rw [← two_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by linarith)] at hs
    rw [abs_of_nonneg hs.1]
  rw [h2]
  by_cases hu : u = 0
  · subst u
    simp only [mul_zero, Real.cos_zero, mul_one, Real.sinc_zero, one_pow]
    let F (s : ℝ) := 2 * s - s ^ 2 / (2 * δ)
    have hder : ∀ s ∈ Set.uIcc 0 (2 * δ), HasDerivAt F (2 - s / δ) s := by
      intro s _
      have hd := ((hasDerivAt_id s).const_mul 2).sub (((hasDerivAt_pow 2 s).div_const (2 * δ)))
      refine hd.congr_deriv ?_
      norm_num
      field_simp [hδ.ne']
    have hev : (∫ s in (0 : ℝ)..(2 * δ), 2 - s / δ) = F (2 * δ) - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((continuous_const.sub (continuous_id.div_const δ)).continuousOn.intervalIntegrable)
    rw [hev]
    dsimp [F]
    field_simp [hδ.ne']
    ring
  · let F (s : ℝ) := (2 - s / δ) * Real.sin (s * u) / u - Real.cos (s * u) / (δ * u ^ 2)
    have hder : ∀ s ∈ Set.uIcc 0 (2 * δ), HasDerivAt F ((2 - s / δ) * Real.cos (s * u)) s := by
      intro s _
      have hs1 : HasDerivAt (fun s : ℝ => 2 - s / δ) (-1 / δ) s := by
        refine ((hasDerivAt_const s (2 : ℝ)).sub ((hasDerivAt_id s).div_const δ)).congr_deriv ?_
        ring
      have hs2 : HasDerivAt (fun s : ℝ => Real.sin (s * u)) (Real.cos (s * u) * u) s := by
        simpa using ((hasDerivAt_id s).mul_const u).sin
      have hs3 : HasDerivAt (fun s : ℝ => Real.cos (s * u)) (-Real.sin (s * u) * u) s := by
        simpa using ((hasDerivAt_id s).mul_const u).cos
      have hd := ((hs1.mul hs2).div_const u).sub (hs3.div_const (δ * u ^ 2))
      refine hd.congr_deriv ?_
      field_simp [hδ.ne', hu]
      ring
    have hev : (∫ s in (0 : ℝ)..(2 * δ), (2 - s / δ) * Real.cos (s * u)) = F (2 * δ) - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (((continuous_const.sub (continuous_id.div_const δ)).mul
          (Real.continuous_cos.comp (continuous_id.mul continuous_const))).continuousOn.intervalIntegrable)
    rw [hev]
    simp only [F, zero_div, sub_zero, zero_mul, Real.sin_zero, Real.cos_zero, mul_zero]
    rw [show 2 * δ / δ = 2 by field_simp [hδ.ne'], sub_self, zero_mul, zero_div, zero_sub]
    have hcos : 1 - Real.cos (2 * δ * u) = 2 * (Real.sin (δ * u)) ^ 2 := by
      have h2 := Real.cos_two_mul (δ * u)
      have hsq := Real.sin_sq_add_cos_sq (δ * u)
      rw [show 2 * δ * u = 2 * (δ * u) by ring]
      linarith
    have hdu : δ * u ≠ 0 := mul_ne_zero hδ.ne' hu
    rw [Real.sinc_of_ne_zero hdu]
    calc 2 * (- (Real.cos (2 * δ * u) / (δ * u ^ 2)) - (0 - 1 / (δ * u ^ 2)))
        = 2 * (1 - Real.cos (2 * δ * u)) / (δ * u ^ 2) := by ring
      _ = 2 * (2 * (Real.sin (δ * u)) ^ 2) / (δ * u ^ 2) := by rw [hcos]
      _ = 4 * δ * (Real.sin (δ * u) / (δ * u)) ^ 2 := by field_simp [hδ.ne', hu]; ring

lemma intervalIntegrable_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b M : ℝ} (hab : a ≤ b) {f : ℝ → E}
    (hm : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
    (hb : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ M) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := ⟨by simp⟩
  exact ⟨hm, HasFiniteIntegral.of_bounded ((ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
    hb x ⟨hx.1.le, hx.2⟩)⟩

lemma fejer_L2_real {A B δ M : ℝ} (hab : A ≤ B) (hδ : 0 < δ) (_hM : 0 ≤ M)
    {h : ℝ → ℝ} (hm : AEStronglyMeasurable h (volume.restrict (Set.Ioc A B)))
    (hb : ∀ y ∈ Set.Icc A B, |h y| ≤ M) :
    ∫ s in (-δ)..δ, ‖∫ y in A..B, (h y : ℂ) * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))‖ ^ 2 ≤
      8 * Real.pi * ∫ y in A..B, (h y) ^ 2 := by
  let Fc (s : ℝ) := ∫ y in A..B, h y * Real.cos (s * y)
  let Fs (s : ℝ) := ∫ y in A..B, h y * Real.sin (s * y)
  let w (s : ℝ) := 2 - |s| / δ
  have hih : IntervalIntegrable h volume A B := intervalIntegrable_of_bound hab hm (fun y hy => hb y hy)
  have hih2 : IntervalIntegrable (fun y => (h y) ^ 2) volume A B :=
    intervalIntegrable_of_bound hab (hm.pow 2) fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [abs_le.mp (hb y hy)]) (abs_le.mp (hb y hy)).2
  have hnorm (s : ℝ) : ‖∫ y in A..B, (h y : ℂ) * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))‖ ^ 2 =
      Fc s ^ 2 + Fs s ^ 2 := by
    have hic : IntervalIntegrable (fun y => ((h y * Real.cos (s * y) : ℝ) : ℂ)) volume A B :=
      intervalIntegrable_of_bound hab
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hm.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable))
        fun y hy => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hb y hy) (Real.abs_cos_le_one _) (abs_nonneg _)
            ((abs_nonneg _).trans (hb y hy))).trans_eq (mul_one M)
    have his : IntervalIntegrable (fun y => ((h y * Real.sin (s * y) : ℝ) : ℂ) * Complex.I) volume A B :=
      intervalIntegrable_of_bound hab
        (((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hm.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable))).mul
          aestronglyMeasurable_const)
        fun y hy => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, abs_mul]
          exact (mul_le_mul (hb y hy) (Real.abs_sin_le_one _) (abs_nonneg _) (abs_nonneg (h y) |>.trans (hb y hy))).trans_eq (mul_one M)
    have heq : (fun y => (h y : ℂ) * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))) =
        fun y => ((h y * Real.cos (s * y) : ℝ) : ℂ) + ((h y * Real.sin (s * y) : ℝ) : ℂ) * Complex.I := by
      ext y
      rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I]
      push_cast; ring
    rw [heq, intervalIntegral.integral_add hic his, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hcos_exp (s : ℝ) : Fc s ^ 2 + Fs s ^ 2 =
      ∫ y in A..B, ∫ z in A..B, h y * h z * Real.cos (s * (y - z)) := by
    have hc1 : IntervalIntegrable (fun y => h y * Real.cos (s * y)) volume A B :=
      hih.mul_continuousOn (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
    have hs1 : IntervalIntegrable (fun y => h y * Real.sin (s * y)) volume A B :=
      hih.mul_continuousOn (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    have hFc2 : Fc s ^ 2 = ∫ y in A..B, (h y * Real.cos (s * y)) * Fc s := by
      rw [sq, ← intervalIntegral.integral_mul_const]
    have hFs2 : Fs s ^ 2 = ∫ y in A..B, (h y * Real.sin (s * y)) * Fs s := by
      rw [sq, ← intervalIntegral.integral_mul_const]
    rw [hFc2, hFs2, ← intervalIntegral.integral_add (hc1.mul_const _) (hs1.mul_const _)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [← intervalIntegral.integral_const_mul (h y * Real.cos (s * y)) (fun z => h z * Real.cos (s * z)),
      ← intervalIntegral.integral_const_mul (h y * Real.sin (s * y)) (fun z => h z * Real.sin (s * z)),
      ← intervalIntegral.integral_add (hc1.const_mul _) (hs1.const_mul _)]
    refine intervalIntegral.integral_congr fun z _ => ?_
    rw [show s * (y - z) = s * y - s * z by ring, Real.cos_sub]
    ring
  have hFcs_cont : Continuous (fun s => Fc s ^ 2 + Fs s ^ 2) := by
    have hcc : Continuous Fc := by
      have h1 : Fc = fun s => ∫ y in Set.Ioc A B, h y * Real.cos (s * y) := by
        ext s; exact intervalIntegral.integral_of_le hab
      rw [h1]
      refine continuous_of_dominated (bound := fun _ => M)
        (fun s => hm.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
        (fun s => (ae_restrict_mem measurableSet_Ioc).mono fun y hy => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hb y ⟨hy.1.le, hy.2⟩) (Real.abs_cos_le_one _) (abs_nonneg _)
            ((abs_nonneg _).trans (hb y ⟨hy.1.le, hy.2⟩))).trans_eq (mul_one M))
        (by simp) (ae_of_all _ fun y => continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const)))
    have hcs : Continuous Fs := by
      have h1 : Fs = fun s => ∫ y in Set.Ioc A B, h y * Real.sin (s * y) := by
        ext s; exact intervalIntegral.integral_of_le hab
      rw [h1]
      refine continuous_of_dominated (bound := fun _ => M)
        (fun s => hm.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
        (fun s => (ae_restrict_mem measurableSet_Ioc).mono fun y hy => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hb y ⟨hy.1.le, hy.2⟩) (Real.abs_sin_le_one _) (abs_nonneg _)
            ((abs_nonneg _).trans (hb y ⟨hy.1.le, hy.2⟩))).trans_eq (mul_one M))
        (by simp) (ae_of_all _ fun y => continuous_const.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const)))
    exact (hcc.pow 2).add (hcs.pow 2)
  have hw_cont : Continuous w := continuous_const.sub (continuous_abs.div_const δ)
  have hstep1 : ∫ s in (-δ)..δ, (Fc s ^ 2 + Fs s ^ 2) ≤ ∫ s in (-δ)..δ, w s * (Fc s ^ 2 + Fs s ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith) hFcs_cont.continuousOn.intervalIntegrable
      (hw_cont.mul hFcs_cont).continuousOn.intervalIntegrable fun s hs => ?_
    have hw1 : 1 ≤ w s := by
      have habs : |s| ≤ δ := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hdiv : |s| / δ ≤ 1 := (div_le_one hδ).mpr habs
      unfold w; linarith
    exact le_mul_of_one_le_left (by positivity) hw1
  have hstep2 : ∫ s in (-δ)..δ, w s * (Fc s ^ 2 + Fs s ^ 2) ≤
      ∫ s in (-2 * δ)..(2 * δ), w s * (Fc s ^ 2 + Fs s ^ 2) :=
    intervalIntegral.integral_mono_interval (μ := volume) (a := -δ) (b := δ) (c := -2 * δ) (d := 2 * δ)
      (by linarith) (by linarith) (by linarith)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => by
        have habs : |s| ≤ 2 * δ := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
        have hdiv : |s| / δ ≤ 2 := (div_le_iff₀ hδ).mpr (by linarith)
        exact mul_nonneg (by unfold w; linarith) (by positivity))
      (hw_cont.mul hFcs_cont).continuousOn.intervalIntegrable
  have hw_bd (s : ℝ) (hs : s ∈ Set.Ioc (-2 * δ) (2 * δ)) : |w s| ≤ 2 := by
    have habs : |s| ≤ 2 * δ := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    have hdiv : |s| / δ ≤ 2 := (div_le_iff₀ hδ).mpr (by linarith)
    unfold w
    rw [abs_of_nonneg (by linarith)]
    linarith [div_nonneg (abs_nonneg s) hδ.le]
  have hexp : ∫ s in (-2 * δ)..(2 * δ), w s * (Fc s ^ 2 + Fs s ^ 2) =
      ∫ y in A..B, ∫ z in A..B, h y * h z * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2) := by
    have hmul (s : ℝ) : w s * (Fc s ^ 2 + Fs s ^ 2) =
        ∫ y in A..B, ∫ z in A..B, w s * h y * h z * Real.cos (s * (y - z)) := by
      rw [hcos_exp, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ => by ring
    simp_rw [hmul]
    have hg_int : Integrable (Function.uncurry fun s y : ℝ =>
        ∫ z in A..B, w s * h y * h z * Real.cos (s * (y - z)))
        ((volume.restrict (Set.Ioc (-2 * δ) (2 * δ))).prod (volume.restrict (Set.Ioc A B))) := by
      refine integrable_prod_of_bound _ ?_ (2 * M ^ 2 * (B - A)) fun s hs y hy => ?_
      · have hw1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => w p.1.1)
            (((volume.restrict (Set.Ioc (-2 * δ) (2 * δ))).prod (volume.restrict (Set.Ioc A B))).prod
              (volume.restrict (Set.Ioc A B))) := (hw_cont.aestronglyMeasurable.comp_fst).comp_fst
        have hy1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => h p.1.2)
            (((volume.restrict (Set.Ioc (-2 * δ) (2 * δ))).prod (volume.restrict (Set.Ioc A B))).prod
              (volume.restrict (Set.Ioc A B))) := (hm.comp_snd).comp_fst
        have hz1 : AEStronglyMeasurable (fun p : (ℝ × ℝ) × ℝ => h p.2)
            (((volume.restrict (Set.Ioc (-2 * δ) (2 * δ))).prod (volume.restrict (Set.Ioc A B))).prod
              (volume.restrict (Set.Ioc A B))) := hm.comp_snd
        have hc1 : Continuous (fun p : (ℝ × ℝ) × ℝ => Real.cos (p.1.1 * (p.1.2 - p.2))) :=
          Real.continuous_cos.comp ((continuous_fst.comp continuous_fst).mul
            ((continuous_snd.comp continuous_fst).sub continuous_snd))
        have hmi := (((hw1.mul hy1).mul hz1).mul hc1.aestronglyMeasurable).integral_prod_right'
        have heq_f : (Function.uncurry fun s y : ℝ => ∫ z in A..B, w s * h y * h z * Real.cos (s * (y - z))) =
            fun x : ℝ × ℝ => ∫ z in Set.Ioc A B, w x.1 * h x.2 * h z * Real.cos (x.1 * (x.2 - z)) := by
          ext x; exact intervalIntegral.integral_of_le hab
        rwa [heq_f]
      · have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := A) (b := B) (C := 2 * M ^ 2)
          (f := fun z => w s * h y * h z * Real.cos (s * (y - z))) fun z hz => ?_
        · rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at h1
        · rw [Set.uIoc_of_le hab] at hz
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          calc |w s| * |h y| * |h z| * |Real.cos (s * (y - z))|
              ≤ 2 * M * M * 1 :=
                mul_le_mul (mul_le_mul (mul_le_mul (hw_bd s hs) (hb y ⟨hy.1.le, hy.2⟩) (abs_nonneg _) (by positivity))
                  (hb z ⟨hz.1.le, hz.2⟩) (abs_nonneg _) (by positivity))
                  (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
            _ = 2 * M ^ 2 := by ring
    rw [interval_swap (by linarith : -2 * δ ≤ 2 * δ) hab _ hg_int]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hab] at hy
    have hk_int : Integrable (Function.uncurry fun s z : ℝ => w s * h y * h z * Real.cos (s * (y - z)))
        ((volume.restrict (Set.Ioc (-2 * δ) (2 * δ))).prod (volume.restrict (Set.Ioc A B))) := by
      refine integrable_prod_of_bound _ ?_ (2 * M ^ 2) fun s hs z hz => ?_
      · have hw1 : AEStronglyMeasurable (fun p : ℝ × ℝ => w p.1)
            ((volume.restrict (Set.Ioc (-2 * δ) (2 * δ))).prod (volume.restrict (Set.Ioc A B))) :=
          hw_cont.aestronglyMeasurable.comp_fst
        have hc1 : Continuous (fun p : ℝ × ℝ => Real.cos (p.1 * (y - p.2))) :=
          Real.continuous_cos.comp (continuous_fst.mul (continuous_const.sub continuous_snd))
        exact (((hw1.mul aestronglyMeasurable_const).mul hm.comp_snd).mul hc1.aestronglyMeasurable)
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        calc |w s| * |h y| * |h z| * |Real.cos (s * (y - z))|
            ≤ 2 * M * M * 1 :=
              mul_le_mul (mul_le_mul (mul_le_mul (hw_bd s hs) (hb y hy) (abs_nonneg _) (by positivity))
                (hb z ⟨hz.1.le, hz.2⟩) (abs_nonneg _) (by positivity))
                (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
          _ = 2 * M ^ 2 := by ring
    rw [interval_swap (by linarith : -2 * δ ≤ 2 * δ) hab _ hk_int]
    refine intervalIntegral.integral_congr fun z _ => ?_
    have heq2 : (fun s => w s * h y * h z * Real.cos (s * (y - z))) =
        fun s => (h y * h z) * (w s * Real.cos (s * (y - z))) := by ext s; ring
    rw [heq2, intervalIntegral.integral_const_mul, fejer_cos_int hδ (y - z)]
  have hkern_nn (y z : ℝ) : 0 ≤ 4 * δ * (Real.sinc (δ * (y - z))) ^ 2 := by positivity
  have hkern_le (y z : ℝ) : 4 * δ * (Real.sinc (δ * (y - z))) ^ 2 ≤ 4 * δ := by
    have := abs_le_one_sq (Real.abs_sinc_le_one (δ * (y - z)))
    nlinarith
  have hf_A : Integrable (Function.uncurry fun y z : ℝ =>
      h y ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2))
      ((volume.restrict (Set.Ioc A B)).prod (volume.restrict (Set.Ioc A B))) := by
    refine integrable_prod_of_bound _ ?_ (4 * δ * M ^ 2) fun y hy z hz => ?_
    · have hs1 : Continuous (fun p : ℝ × ℝ => 4 * δ * (Real.sinc (δ * (p.1 - p.2))) ^ 2) :=
        continuous_const.mul ((Real.continuous_sinc.comp (continuous_const.mul (continuous_fst.sub continuous_snd))).pow 2)
      exact (hm.pow 2).comp_fst.mul hs1.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hkern_nn y z))]
      have hsq : h y ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [abs_le.mp (hb y ⟨hy.1.le, hy.2⟩)])
        (abs_le.mp (hb y ⟨hy.1.le, hy.2⟩)).2
      exact (mul_le_mul hsq (hkern_le y z) (hkern_nn y z) (by positivity)).trans_eq (by ring)
  have hf_B : Integrable (Function.uncurry fun y z : ℝ =>
      h z ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2))
      ((volume.restrict (Set.Ioc A B)).prod (volume.restrict (Set.Ioc A B))) := by
    refine integrable_prod_of_bound _ ?_ (4 * δ * M ^ 2) fun y hy z hz => ?_
    · have hs1 : Continuous (fun p : ℝ × ℝ => 4 * δ * (Real.sinc (δ * (p.1 - p.2))) ^ 2) :=
        continuous_const.mul ((Real.continuous_sinc.comp (continuous_const.mul (continuous_fst.sub continuous_snd))).pow 2)
      exact (hm.pow 2).comp_snd.mul hs1.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hkern_nn y z))]
      have hsq : h z ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [abs_le.mp (hb z ⟨hz.1.le, hz.2⟩)])
        (abs_le.mp (hb z ⟨hz.1.le, hz.2⟩)).2
      exact (mul_le_mul hsq (hkern_le y z) (hkern_nn y z) (by positivity)).trans_eq (by ring)
  have hf_prod : Integrable (Function.uncurry fun y z : ℝ =>
      h y * h z * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2))
      ((volume.restrict (Set.Ioc A B)).prod (volume.restrict (Set.Ioc A B))) := by
    refine integrable_prod_of_bound _ ?_ (4 * δ * M ^ 2) fun y hy z hz => ?_
    · have hs1 : Continuous (fun p : ℝ × ℝ => 4 * δ * (Real.sinc (δ * (p.1 - p.2))) ^ 2) :=
        continuous_const.mul ((Real.continuous_sinc.comp (continuous_const.mul (continuous_fst.sub continuous_snd))).pow 2)
      exact ((hm.comp_fst).mul (hm.comp_snd)).mul hs1.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkern_nn y z)]
      have hpr : |h y * h z| ≤ M ^ 2 := by
        rw [abs_mul]; exact (mul_le_mul (hb y ⟨hy.1.le, hy.2⟩) (hb z ⟨hz.1.le, hz.2⟩)
          (abs_nonneg _) ((abs_nonneg _).trans (hb y ⟨hy.1.le, hy.2⟩))).trans_eq (by ring)
      exact (mul_le_mul hpr (hkern_le y z) (hkern_nn y z) (by positivity)).trans_eq (by ring)
  have hi_prod : IntervalIntegrable (fun y => ∫ z in A..B, h y * h z * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2)) volume A B := by
    have heq : (fun y => ∫ z in A..B, h y * h z * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2)) =
        fun y => ∫ z in Set.Ioc A B, h y * h z * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2) := by
      ext y; exact intervalIntegral.integral_of_le hab
    rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hf_prod.integral_prod_left
  have hi_Ay : IntervalIntegrable (fun y => ∫ z in A..B, h y ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2)) volume A B := by
    have heq : (fun y => ∫ z in A..B, h y ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2)) =
        fun y => ∫ z in Set.Ioc A B, h y ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2) := by
      ext y; exact intervalIntegral.integral_of_le hab
    rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hf_A.integral_prod_left
  have hi_By : IntervalIntegrable (fun y => ∫ z in A..B, h z ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2)) volume A B := by
    have heq : (fun y => ∫ z in A..B, h z ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2)) =
        fun y => ∫ z in Set.Ioc A B, h z ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2) := by
      ext y; exact intervalIntegral.integral_of_le hab
    rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hf_B.integral_prod_left
  have hi_Bz : IntervalIntegrable (fun z => ∫ y in A..B, h z ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2)) volume A B := by
    have heq : (fun z => ∫ y in A..B, h z ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2)) =
        fun z => ∫ y in Set.Ioc A B, h z ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2) := by
      ext z; exact intervalIntegral.integral_of_le hab
    rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hf_B.integral_prod_right
  have hstep3 : ∫ y in A..B, ∫ z in A..B, h y * h z * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2) ≤
      ((∫ y in A..B, ∫ z in A..B, h y ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2)) +
        ∫ y in A..B, ∫ z in A..B, h z ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2)) / 2 := by
    rw [← intervalIntegral.integral_add hi_Ay hi_By, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_mono_on hab hi_prod ((hi_Ay.add hi_By).div_const 2) fun y _ => ?_
    have hs1 : Continuous (fun z : ℝ => 4 * δ * (Real.sinc (δ * (y - z))) ^ 2) :=
      continuous_const.mul ((Real.continuous_sinc.comp (continuous_const.mul (continuous_const.sub continuous_id))).pow 2)
    have hiz1 := (hih.const_mul (h y)).mul_continuousOn hs1.continuousOn
    have hiz2 := (intervalIntegrable_const (μ := volume) (a := A) (b := B) (c := h y ^ 2)).mul_continuousOn hs1.continuousOn
    have hiz3 := hih2.mul_continuousOn hs1.continuousOn
    rw [← intervalIntegral.integral_add hiz2 hiz3, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_mono_on hab hiz1 ((hiz2.add hiz3).div_const 2) fun z _ => ?_
    have hm1 : h y * h z ≤ (h y ^ 2 + h z ^ 2) / 2 := by nlinarith [sq_nonneg (h y - h z)]
    have hm2 := mul_le_mul_of_nonneg_right hm1 (hkern_nn y z)
    linarith [show (h y ^ 2 + h z ^ 2) / 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2) =
      (h y ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2) +
        h z ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2)) / 2 by ring]
  have hkern_I (a₁ b₁ : ℝ) (hsub : a₁ ≤ b₁) :
      ∫ u in a₁..b₁, 4 * δ * (Real.sinc (δ * u)) ^ 2 ≤ 8 * Real.pi := by
    let R := max |a₁| |b₁|
    have hR : 0 ≤ R := le_max_of_le_left (abs_nonneg a₁)
    have hca : -R ≤ a₁ := (neg_le_neg (le_max_left |a₁| |b₁|)).trans (neg_abs_le a₁)
    have hbd : b₁ ≤ R := (le_abs_self b₁).trans (le_max_right |a₁| |b₁|)
    have hi : IntervalIntegrable (fun u => 4 * δ * (Real.sinc (δ * u)) ^ 2) volume (-R) R :=
      (continuous_const.mul ((Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2)).continuousOn.intervalIntegrable
    refine (intervalIntegral.integral_mono_interval hca hsub hbd (ae_restrict_of_forall_mem measurableSet_Ioc
      fun u _ => mul_nonneg (mul_nonneg (by norm_num) hδ.le) (sq_nonneg _)) hi).trans
      (fejer_kernel_integral hδ (by linarith))
  have hA_int : (∫ y in A..B, ∫ z in A..B, h y ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2)) ≤
      8 * Real.pi * ∫ y in A..B, h y ^ 2 := by
    have hm1 := intervalIntegral.integral_mono_on hab hi_Ay (hih2.const_mul (8 * Real.pi)) fun y _ => by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
        (fun u => 4 * δ * (Real.sinc (δ * u)) ^ 2) y]
      exact (mul_le_mul_of_nonneg_left (hkern_I (y - B) (y - A) (by linarith)) (sq_nonneg _)).trans_eq
        (mul_comm _ _)
    rwa [intervalIntegral.integral_const_mul] at hm1
  have hB_int : (∫ y in A..B, ∫ z in A..B, h z ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2)) ≤
      8 * Real.pi * ∫ z in A..B, h z ^ 2 := by
    rw [interval_swap hab hab _ hf_B]
    have hm2 := intervalIntegral.integral_mono_on hab hi_Bz (hih2.const_mul (8 * Real.pi)) fun z _ => by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
        (fun u => 4 * δ * (Real.sinc (δ * u)) ^ 2) z]
      exact (mul_le_mul_of_nonneg_left (hkern_I (A - z) (B - z) (by linarith)) (sq_nonneg _)).trans_eq
        (mul_comm _ _)
    rwa [intervalIntegral.integral_const_mul] at hm2
  simp_rw [hnorm]
  have hfin : ((∫ y in A..B, ∫ z in A..B, h y ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2)) +
      ∫ y in A..B, ∫ z in A..B, h z ^ 2 * (4 * δ * (Real.sinc (δ * (y - z))) ^ 2)) / 2 ≤
      8 * Real.pi * ∫ y in A..B, h y ^ 2 := by
    have heq_int : (∫ z in A..B, h z ^ 2) = ∫ y in A..B, h y ^ 2 := rfl
    linarith [hA_int, hB_int]
  exact hstep1.trans (hstep2.trans (hexp.le.trans (hstep3.trans hfin)))

lemma fejer_L2_bound {A B δ M : ℝ} (hab : A ≤ B) (hδ : 0 < δ) (hM : 0 ≤ M)
    {h : ℝ → ℂ} (hm : AEStronglyMeasurable h (volume.restrict (Set.Ioc A B)))
    (hb : ∀ y ∈ Set.Icc A B, ‖h y‖ ≤ M) :
    ∫ s in (-δ)..δ, ‖∫ y in A..B, h y * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))‖ ^ 2 ≤
      16 * Real.pi * ∫ y in A..B, ‖h y‖ ^ 2 := by
  let F (s : ℝ) := ∫ y in A..B, h y * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))
  let Fre (s : ℝ) := ∫ y in A..B, ((h y).re : ℂ) * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))
  let Fim (s : ℝ) := ∫ y in A..B, ((h y).im : ℂ) * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))
  have hm_re : AEStronglyMeasurable (fun y => (h y).re) (volume.restrict (Set.Ioc A B)) :=
    Complex.continuous_re.comp_aestronglyMeasurable hm
  have hm_im : AEStronglyMeasurable (fun y => (h y).im) (volume.restrict (Set.Ioc A B)) :=
    Complex.continuous_im.comp_aestronglyMeasurable hm
  have hb_re : ∀ y ∈ Set.Icc A B, |(h y).re| ≤ M := fun y hy =>
    (Complex.abs_re_le_norm (h y)).trans (hb y hy)
  have hb_im : ∀ y ∈ Set.Icc A B, |(h y).im| ≤ M := fun y hy =>
    (Complex.abs_im_le_norm (h y)).trans (hb y hy)
  have hsplit (s : ℝ) : F s = Fre s + Complex.I * Fim s := by
    have heq : (fun y => h y * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))) =
        fun y => ((h y).re : ℂ) * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ)) +
          Complex.I * (((h y).im : ℂ) * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))) := by
      ext y
      calc h y * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))
          = ((h y).re + (h y).im * Complex.I) * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ)) := by
            rw [Complex.re_add_im]
        _ = _ := by ring
    have hi1 : IntervalIntegrable (fun y => ((h y).re : ℂ) * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))) volume A B :=
      intervalIntegrable_of_bound hab ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm_re).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)))).aestronglyMeasurable) fun y hy => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I _,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hb_re y hy
    have hi2_base : IntervalIntegrable (fun y => ((h y).im : ℂ) * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))) volume A B :=
      intervalIntegrable_of_bound hab ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm_im).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)))).aestronglyMeasurable) fun y hy => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I _,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hb_im y hy
    have hi2 := hi2_base.const_mul Complex.I
    change ∫ y in A..B, h y * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ)) = _
    rw [heq, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  have hcont_fn {g : ℝ → ℂ} (hmg : AEStronglyMeasurable g (volume.restrict (Set.Ioc A B)))
      (hbg : ∀ y ∈ Set.Icc A B, ‖g y‖ ≤ M) :
      Continuous (fun s : ℝ => ‖∫ y in A..B, g y * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))‖ ^ 2) := by
    refine Continuous.pow (Continuous.norm ?_) 2
    have h1 : (fun s => ∫ y in A..B, g y * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))) =
        fun s => ∫ y in Set.Ioc A B, g y * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ)) := by
      ext s; exact intervalIntegral.integral_of_le hab
    rw [h1]
    refine continuous_of_dominated (bound := fun _ => M)
      (fun s => hmg.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable)
      (fun s => (ae_restrict_mem measurableSet_Ioc).mono fun y hy => by
        rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hbg y ⟨hy.1.le, hy.2⟩)
      (by simp) (ae_of_all _ fun y => continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))))
  have hcF := hcont_fn hm hb
  have hcFre := hcont_fn (Complex.continuous_ofReal.comp_aestronglyMeasurable hm_re) fun y hy => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hb_re y hy
  have hcFim := hcont_fn (Complex.continuous_ofReal.comp_aestronglyMeasurable hm_im) fun y hy => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hb_im y hy
  have hmono : ∫ s in (-δ)..δ, ‖F s‖ ^ 2 ≤
      2 * (∫ s in (-δ)..δ, ‖Fre s‖ ^ 2) + 2 * (∫ s in (-δ)..δ, ‖Fim s‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hcFre.continuousOn.intervalIntegrable.const_mul 2)
        (hcFim.continuousOn.intervalIntegrable.const_mul 2)]
    refine intervalIntegral.integral_mono_on (by linarith) hcF.continuousOn.intervalIntegrable
      ((hcFre.continuousOn.intervalIntegrable.const_mul 2).add
        (hcFim.continuousOn.intervalIntegrable.const_mul 2)) fun s _ => ?_
    rw [hsplit s]
    have htri : ‖Fre s + Complex.I * Fim s‖ ≤ ‖Fre s‖ + ‖Fim s‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, Complex.norm_I, one_mul]
    have hsq1 : (‖Fre s‖ + ‖Fim s‖) ^ 2 ≤ 2 * ‖Fre s‖ ^ 2 + 2 * ‖Fim s‖ ^ 2 := by
      nlinarith [sq_nonneg (‖Fre s‖ - ‖Fim s‖)]
    exact (sq_le_sq' (by linarith [norm_nonneg (Fre s + Complex.I * Fim s)]) htri).trans hsq1
  have hre_bd := fejer_L2_real hab hδ hM hm_re hb_re
  have him_bd := fejer_L2_real hab hδ hM hm_im hb_im
  have hire : IntervalIntegrable (fun y => (h y).re ^ 2) volume A B :=
    intervalIntegrable_of_bound hab (hm_re.pow 2) fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [abs_le.mp (hb_re y hy)]) (abs_le.mp (hb_re y hy)).2
  have hiim : IntervalIntegrable (fun y => (h y).im ^ 2) volume A B :=
    intervalIntegrable_of_bound hab (hm_im.pow 2) fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [abs_le.mp (hb_im y hy)]) (abs_le.mp (hb_im y hy)).2
  have hsum_y : (∫ y in A..B, (h y).re ^ 2) + ∫ y in A..B, (h y).im ^ 2 = ∫ y in A..B, ‖h y‖ ^ 2 := by
    rw [← intervalIntegral.integral_add hire hiim]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  calc ∫ s in (-δ)..δ, ‖F s‖ ^ 2
      ≤ 2 * (∫ s in (-δ)..δ, ‖Fre s‖ ^ 2) + 2 * (∫ s in (-δ)..δ, ‖Fim s‖ ^ 2) := hmono
    _ ≤ 2 * (8 * Real.pi * ∫ y in A..B, (h y).re ^ 2) +
          2 * (8 * Real.pi * ∫ y in A..B, (h y).im ^ 2) := by gcongr
    _ = 16 * Real.pi * ((∫ y in A..B, (h y).re ^ 2) + ∫ y in A..B, (h y).im ^ 2) := by ring
    _ = 16 * Real.pi * ∫ y in A..B, ‖h y‖ ^ 2 := by rw [hsum_y]


lemma interval_swap_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (f : ℝ → ℝ → E)
    (hc : ContinuousOn (Function.uncurry f) (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine interval_swap hab hcd f (integrable_prod_of_bound f ?_ M fun x hx y hy =>
    hM (x, y) ⟨⟨hx.1.le, hx.2⟩, ⟨hy.1.le, hy.2⟩⟩)
  rw [Measure.prod_restrict]
  exact (hc.mono (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)).aestronglyMeasurable
    (measurableSet_Ioc.prod measurableSet_Ioc)


end TriangleLogSavingN04cV2
