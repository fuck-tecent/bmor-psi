import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- FiberFourier
section
open scoped BigOperators ComplexConjugate

namespace Seven

noncomputable section

variable {Γ ι : Type*} [AddCommGroup Γ] [Fintype Γ] [Fintype ι]

/-- Counting measure on the original group and probability measure on its dual. -/
def fiberFourier (f : Γ → ℂ) (χ : AddChar Γ ℂ) : ℂ :=
  ∑ x, f x * χ x

/-- Fourier transform of the distribution of the labels, allowing repetitions. -/
def fiberMultiplier (u : ι → Γ) (χ : AddChar Γ ℂ) : ℂ :=
  𝔼 i, χ (u i)

/-- Averaging translations with the phases belonging to a fixed center. -/
def fiberTwist (u : ι → Γ) (η : AddChar Γ ℂ) (f : Γ → ℂ) (x : Γ) : ℂ :=
  𝔼 i, η (-u i) * f (x - u i)

theorem fiber_fourier_parseval (f : Γ → ℂ) :
    (𝔼 χ : AddChar Γ ℂ, ‖fiberFourier f χ‖ ^ 2) = ∑ x, ‖f x‖ ^ 2 := by
  classical
  have hc (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hpair (χ : AddChar Γ ℂ) (x y : Γ) :
      f x * χ x * conj (f y * χ y) = f x * conj (f y) * χ (x - y) := by
    rw [map_mul, AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj]
    ac_rfl
  apply Complex.ofReal_injective
  rw [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_sum, ← Fintype.expect_eq_sum_div_card, Complex.ofReal_sum]
  simp_rw [hc, fiberFourier, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.expect_sum_comm]
  simp_rw [hpair, ← Finset.mul_expect, AddChar.expect_apply_eq_ite, sub_eq_zero]
  simp

theorem fiber_fourier_twist (u : ι → Γ) (η : AddChar Γ ℂ) (f : Γ → ℂ)
    (χ : AddChar Γ ℂ) :
    fiberFourier (fiberTwist u η f) χ = fiberMultiplier u (χ - η) * fiberFourier f χ := by
  unfold fiberFourier fiberTwist fiberMultiplier
  simp_rw [Finset.expect_mul]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.addRight (u i))
  intro y
  rw [Equiv.coe_addRight, add_sub_cancel_right, AddChar.sub_apply, AddChar.map_add_eq_mul]
  simp only [mul_comm, mul_left_comm]

variable [DecidableEq Γ]

/-- Conditional probability of remaining in the allowed classes after a label difference. -/
def fiberReturn (u : ι → Γ) (C : Finset Γ) (y : Γ) : ℝ :=
  𝔼 i, 𝔼 j, if y + (u i - u j) ∈ C then (1 : ℝ) else 0

theorem fiber_twist_pointwise (u : ι → Γ) (η : AddChar Γ ℂ)
    (f : Γ → ℂ) (C : Finset Γ) (hf : ∀ y ∉ C, f y = 0) (x : Γ) :
    ‖fiberTwist u η f x‖ ^ 2 ≤
      (𝔼 i, ‖f (x - u i)‖ ^ 2) * (𝔼 j, if x - u j ∈ C then (1 : ℝ) else 0) := by
  let c : ι → ℝ := fun i => if x - u i ∈ C then 1 else 0
  have h (i : ι) : ‖η (-u i) * f (x - u i)‖ = ‖f (x - u i)‖ * c i := by
    by_cases hi : x - u i ∈ C
    · simp [AddChar.norm_apply, c, hi]
    · simp [hf _ hi]
  have hc (i : ι) : c i ^ 2 = c i := by
    by_cases hi : x - u i ∈ C <;> simp [c, hi]
  have hle : ‖fiberTwist u η f x‖ ≤ 𝔼 i, ‖f (x - u i)‖ * c i := by
    unfold fiberTwist
    simp_rw [← h]
    exact RCLike.norm_expect_le (K := ℂ)
  have hsq := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖f (x - u i)‖) c
  simp_rw [hc] at hsq
  exact ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hle)).mpr hle).trans hsq

/-- The integral of the squared twisted multiplier is bounded by the
    return probability weighted by the squared physical amplitudes. -/
theorem fiber_fourier_schur (u : ι → Γ) (η : AddChar Γ ℂ)
    (f : Γ → ℂ) (C : Finset Γ) (hf : ∀ y ∉ C, f y = 0) :
    (𝔼 χ, ‖fiberMultiplier u (χ - η) * fiberFourier f χ‖ ^ 2) ≤
      ∑ y ∈ C, ‖f y‖ ^ 2 * fiberReturn u C y := by
  simp_rw [← fiber_fourier_twist, fiber_fourier_parseval]
  calc
    _ ≤ ∑ x, (𝔼 i, ‖f (x - u i)‖ ^ 2) *
        (𝔼 j, if x - u j ∈ C then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun x _ => fiber_twist_pointwise u η f C hf x
    _ = ∑ y, ‖f y‖ ^ 2 * fiberReturn u C y := by
      simp_rw [Finset.expect_mul_expect, fiberReturn, Finset.mul_expect,
        ← Finset.expect_sum_comm]
      refine Finset.expect_congr rfl fun i _ => Finset.expect_congr rfl fun j _ => ?_
      symm
      apply Fintype.sum_equiv (Equiv.addRight (u i))
      intro y
      rw [Equiv.coe_addRight, add_sub_cancel_right, add_sub_assoc]
    _ = _ := by
      symm
      exact Finset.sum_subset (Finset.subset_univ C) fun y _ hy => by simp [hf y hy]

/-- Several translates of the same frequency cluster may cover the tested set.
    The estimate pays once per center and has no dependence on the size of the dual. -/
theorem fiber_fourier_cover (u : ι → Γ) (f : Γ → ℂ) (C : Finset Γ)
    (hf : ∀ y ∉ C, f y = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (E centers : Finset (AddChar Γ ℂ))
    (hcover : ∀ χ ∈ E, ∃ η ∈ centers, ρ ≤ ‖fiberMultiplier u (χ - η)‖) :
    ρ ^ 2 * (𝔼 χ, if χ ∈ E then ‖fiberFourier f χ‖ ^ 2 else 0) ≤
      (centers.card : ℝ) * ∑ y ∈ C, ‖f y‖ ^ 2 * fiberReturn u C y := by
  calc
    _ ≤ ∑ η ∈ centers, 𝔼 χ, ‖fiberMultiplier u (χ - η) * fiberFourier f χ‖ ^ 2 := by
      rw [Finset.mul_expect, ← Finset.expect_sum_comm]
      refine Finset.expect_le_expect fun χ _ => ?_
      by_cases hχ : χ ∈ E
      · rw [ite_eq_left hχ]
        obtain ⟨η, hη, hχ'⟩ := hcover χ hχ
        refine le_trans ?_ (Finset.single_le_sum (f := fun θ =>
          ‖fiberMultiplier u (χ - θ) * fiberFourier f χ‖ ^ 2)
          (fun _ _ => sq_nonneg _) hη)
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hρ (norm_nonneg _)).mpr hχ')
          (sq_nonneg _)
      · rw [ite_eq_right hχ, mul_zero]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ ≤ ∑ _η ∈ centers, ∑ y ∈ C, ‖f y‖ ^ 2 * fiberReturn u C y :=
      Finset.sum_le_sum fun η _ => fiber_fourier_schur u η f C hf
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A single translated frequency cluster, with the threshold squared on the left. -/
theorem fiber_fourier_cluster (u : ι → Γ) (η : AddChar Γ ℂ)
    (f : Γ → ℂ) (C : Finset Γ) (hf : ∀ y ∉ C, f y = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (E : Finset (AddChar Γ ℂ))
    (hE : ∀ χ ∈ E, ρ ≤ ‖fiberMultiplier u (χ - η)‖) :
    ρ ^ 2 * (𝔼 χ, if χ ∈ E then ‖fiberFourier f χ‖ ^ 2 else 0) ≤
      ∑ y ∈ C, ‖f y‖ ^ 2 * fiberReturn u C y := by
  simpa only [Finset.card_singleton, Nat.cast_one, one_mul] using
    fiber_fourier_cover u f C hf hρ E {η} (fun χ hχ => ⟨η, by simp, hE χ hχ⟩)

/-- A packing has small multiplier on differences of distinct frequencies. -/
def fiberSeparated (u : ι → Γ) (ρ : ℝ) (F : Finset (AddChar Γ ℂ)) : Prop :=
  ∀ χ ∈ F, ∀ η ∈ F, χ ≠ η → ‖fiberMultiplier u (χ - η)‖ ≤ ρ

omit [DecidableEq Γ] in
theorem fiber_multiplier_swap (u : ι → Γ) (χ η : AddChar Γ ℂ) :
    ‖fiberMultiplier u (χ - η)‖ = ‖fiberMultiplier u (η - χ)‖ := by
  have h (θ : AddChar Γ ℂ) : fiberMultiplier u (-θ) = conj (fiberMultiplier u θ) := by
    simp only [fiberMultiplier, Fintype.expect_eq_sum_div_card, map_div₀, map_natCast,
      map_sum, AddChar.neg_apply', AddChar.inv_apply_eq_conj]
  rw [← neg_sub η χ, h, Complex.norm_conj]

omit [DecidableEq Γ] in
theorem fiber_maximal_cover [Nonempty ι] (u : ι → Γ) {ρ : ℝ} (hρ : ρ ≤ 1)
    (E : Finset (AddChar Γ ℂ)) :
    ∃ F ⊆ E, fiberSeparated u ρ F ∧
      ∀ χ ∈ E, ∃ η ∈ F, ρ ≤ ‖fiberMultiplier u (χ - η)‖ := by
  classical
  let s := E.powerset.filter (fiberSeparated u ρ)
  have hs : s.Nonempty := ⟨∅, by simp [s, fiberSeparated]⟩
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image s Finset.card hs
  obtain ⟨hsub, hsep⟩ := Finset.mem_filter.mp hF
  have hFE := Finset.mem_powerset.mp hsub
  refine ⟨F, hFE, hsep, ?_⟩
  intro χ hχ
  by_cases hm : χ ∈ F
  · exact ⟨χ, hm, by simpa [fiberMultiplier, Fintype.expect_const] using hρ⟩
  by_contra! hn
  have hi : fiberSeparated u ρ (insert χ F) := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · exact (hn _ hb').le
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · rw [fiber_multiplier_swap]
        exact (hn _ ha').le
      · exact hsep a ha' b hb' hab
  have hcard := hmax (insert χ F)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hχ hFE), hi⟩)
  rw [Finset.card_insert_of_notMem hm] at hcard
  exact (Nat.not_succ_le_self _) hcard

/-- If there is no large packing, the restriction estimate applies to the entire set. -/
theorem fiber_fourier_of_packing_bound [Nonempty ι] (u : ι → Γ)
    (f : Γ → ℂ) (C : Finset Γ) (hf : ∀ y ∉ C, f y = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (E : Finset (AddChar Γ ℂ)) (M : ℕ)
    (hpack : ∀ F ⊆ E, fiberSeparated u ρ F → F.card ≤ M) :
    ρ ^ 2 * (𝔼 χ, if χ ∈ E then ‖fiberFourier f χ‖ ^ 2 else 0) ≤
      (M : ℝ) * ∑ y ∈ C, ‖f y‖ ^ 2 * fiberReturn u C y := by
  obtain ⟨F, hFE, hsep, hc⟩ := fiber_maximal_cover u hρ' E
  refine (fiber_fourier_cover u f C hf hρ E F hc).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact Nat.cast_le.mpr (hpack F hFE hsep)
  · refine Finset.sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) ?_
    refine Finset.expect_nonneg fun i _ => Finset.expect_nonneg fun j _ => ?_
    split
    · exact zero_le_one
    · exact le_rfl

/-- The four choices of phase suffice for a fixed finite family of tests. -/
def fiberPhases : Finset ℂ := by
  classical
  exact {1, -1, Complex.I, -Complex.I}

theorem fiber_phase_norm {ω : ℂ} (hω : ω ∈ fiberPhases) : ‖ω‖ = 1 := by
  classical
  simp only [fiberPhases, Finset.mem_insert, Finset.mem_singleton] at hω
  rcases hω with rfl | rfl | rfl | rfl <;> simp

theorem fiber_choose_phase (z : ℂ) : ∃ ω ∈ fiberPhases, ‖z‖ ≤ 2 * (ω * z).re := by
  classical
  have h := Complex.norm_le_abs_re_add_abs_im z
  rcases le_total |z.im| |z.re| with hr | hi
  · have hr' : ‖z‖ ≤ 2 * |z.re| := by
      rw [two_mul]
      exact h.trans (add_le_add_right hr _)
    rcases le_total 0 z.re with hp | hn
    · exact ⟨1, by simp [fiberPhases], by simpa [abs_of_nonneg hp] using hr'⟩
    · exact ⟨-1, by simp [fiberPhases], by simpa [abs_of_nonpos hn] using hr'⟩
  · have hi' : ‖z‖ ≤ 2 * |z.im| := by
      rw [two_mul]
      exact h.trans (add_le_add_left hi _)
    rcases le_total 0 z.im with hp | hn
    · exact ⟨-Complex.I, by simp [fiberPhases], by
        simpa [abs_of_nonneg hp, Complex.I_mul_re] using hi'⟩
    · exact ⟨Complex.I, by simp [fiberPhases], by
        simpa [abs_of_nonpos hn, Complex.I_mul_re] using hi'⟩

theorem fiber_phase_sum {τ : Type*} (T : Finset τ) (A : τ → ℂ)
    {a : ℝ} (ha : ∀ x ∈ T, a ≤ ‖A x‖) :
    ∃ ω : τ → ℂ, (∀ x, ω x ∈ fiberPhases) ∧
      (T.card : ℝ) * a ≤ 2 * ‖∑ x ∈ T, ω x * A x‖ := by
  let ω := fun x => Classical.choose (fiber_choose_phase (A x))
  have hω (x : τ) : ω x ∈ fiberPhases ∧ ‖A x‖ ≤ 2 * (ω x * A x).re :=
    Classical.choose_spec (fiber_choose_phase (A x))
  refine ⟨ω, fun x => (hω x).1, ?_⟩
  calc
    _ = ∑ _x ∈ T, a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ T, 2 * (ω x * A x).re :=
      Finset.sum_le_sum fun x hx => (ha x hx).trans (hω x).2
    _ = 2 * (∑ x ∈ T, ω x * A x).re := by rw [← Finset.mul_sum, Complex.re_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Complex.re_le_norm _) zero_le_two

/-- Either the tested frequencies give an amplified sum on exactly M separated
    points, or their entire Fourier mass obeys the return bound. -/
theorem fiber_fourier_dichotomy [Nonempty ι] (u : ι → Γ)
    (f : Γ → ℂ) (C : Finset Γ) (hf : ∀ y ∉ C, f y = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (E : Finset (AddChar Γ ℂ)) (M : ℕ)
    (A : AddChar Γ ℂ → ℂ) {a : ℝ} (ha : ∀ χ ∈ E, a ≤ ‖A χ‖) :
    (∃ T ⊆ E, T.card = M ∧ fiberSeparated u ρ T ∧
      ∃ ω : AddChar Γ ℂ → ℂ, (∀ χ, ω χ ∈ fiberPhases) ∧
        (M : ℝ) * a ≤ 2 * ‖∑ χ ∈ T, ω χ * A χ‖) ∨
    ρ ^ 2 * (𝔼 χ, if χ ∈ E then ‖fiberFourier f χ‖ ^ 2 else 0) ≤
      ((M - 1 : ℕ) : ℝ) * ∑ y ∈ C, ‖f y‖ ^ 2 * fiberReturn u C y := by
  by_cases h : ∃ F ⊆ E, fiberSeparated u ρ F ∧ M ≤ F.card
  · obtain ⟨F, hFE, hsep, hM⟩ := h
    obtain ⟨T, hTF, hcard⟩ := Finset.exists_subset_card_eq hM
    have hTE := Finset.Subset.trans hTF hFE
    refine Or.inl ⟨T, hTE, hcard, ?_, ?_⟩
    · exact fun χ hχ η hη => hsep χ (hTF hχ) η (hTF hη)
    · rw [← hcard]
      exact fiber_phase_sum T A fun χ hχ => ha χ (hTE hχ)
  · refine Or.inr (fiber_fourier_of_packing_bound u f C hf hρ hρ' E (M - 1) ?_)
    intro F hFE hsep
    have hlt : F.card < M := lt_of_not_ge fun hge => h ⟨F, hFE, hsep, hge⟩
    exact Nat.le_sub_one_of_lt hlt

/-- The physical coefficients of a sum of translated Fourier tests. -/
def fiberCombo (T : Finset (AddChar Γ ℂ)) (ω : AddChar Γ ℂ → ℂ) (x : Γ) : ℂ :=
  ∑ χ ∈ T, ω χ * χ x

omit [DecidableEq Γ] in
theorem fiber_combo_error [Nonempty ι] (u : ι → Γ) (T : Finset (AddChar Γ ℂ))
    (ω : AddChar Γ ℂ → ℂ) (hω : ∀ χ ∈ T, ‖ω χ‖ = 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hsep : fiberSeparated u ρ T) :
    |(𝔼 i, ‖fiberCombo T ω (u i)‖ ^ 2) - (T.card : ℝ)| ≤
      (T.card : ℝ) ^ 2 * ρ := by
  have hc (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hpair (i : ι) (χ η : AddChar Γ ℂ) :
      ω χ * χ (u i) * conj (ω η * η (u i)) =
        ω χ * conj (ω η) * (χ - η) (u i) := by
    rw [map_mul, AddChar.sub_apply', div_eq_mul_inv, AddChar.inv_apply_eq_conj]
    ac_rfl
  let K (χ η : AddChar Γ ℂ) := ω χ * conj (ω η) * fiberMultiplier u (χ - η)
  have heq : ((𝔼 i, ‖fiberCombo T ω (u i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ χ ∈ T, ∑ η ∈ T, K χ η := by
    rw [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_sum, ← Fintype.expect_eq_sum_div_card]
    simp_rw [hc, fiberCombo, map_sum, Finset.sum_mul, Finset.mul_sum, hpair,
      Finset.expect_sum_comm, ← Finset.mul_expect]
    rfl
  let D := fun χ η : AddChar Γ ℂ => if χ = η then (1 : ℂ) else 0
  have hdiag : ((T.card : ℝ) : ℂ) = ∑ χ ∈ T, ∑ η ∈ T, D χ η := by
    symm
    calc
      _ = ∑ _χ ∈ T, (1 : ℂ) := by
        refine Finset.sum_congr rfl fun χ hχ => ?_
        simp [D, hχ]
      _ = _ := by simp
  have hdiff (χ : AddChar Γ ℂ) (hχ : χ ∈ T) (η : AddChar Γ ℂ) (hη : η ∈ T) :
      ‖K χ η - D χ η‖ ≤ ρ := by
    by_cases he : χ = η
    · subst η
      simpa [K, D, fiberMultiplier, Fintype.expect_const, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hω χ hχ] using hρ
    · simpa [K, D, he, norm_mul, hω χ hχ, hω η hη] using hsep χ hχ η hη he
  calc
    _ = ‖((𝔼 i, ‖fiberCombo T ω (u i)‖ ^ 2 : ℝ) : ℂ) - ((T.card : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∑ χ ∈ T, ∑ η ∈ T, (K χ η - D χ η)‖ := by
      simp_rw [heq, hdiag, Finset.sum_sub_distrib]
    _ ≤ ∑ _χ ∈ T, ∑ _η ∈ T, ρ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ hχ => ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (hdiff χ hχ))
    _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]

omit [DecidableEq Γ] in
theorem fiber_combo_variance [Nonempty ι] (u : ι → Γ) (T : Finset (AddChar Γ ℂ))
    (ω : AddChar Γ ℂ → ℂ) (hω : ∀ χ ∈ T, ‖ω χ‖ = 1) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hsmall : (T.card : ℝ) * ρ ≤ 1 / 2) (hsep : fiberSeparated u ρ T) :
    (T.card : ℝ) / 2 ≤ (𝔼 i, ‖fiberCombo T ω (u i)‖ ^ 2) ∧
      (𝔼 i, ‖fiberCombo T ω (u i)‖ ^ 2) ≤ 3 * (T.card : ℝ) / 2 := by
  have h := fiber_combo_error u T ω hω hρ hsep
  rw [pow_two, mul_assoc] at h
  obtain ⟨h₁, h₂⟩ := abs_le.mp (h.trans
    (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)))
  constructor <;> linarith

omit [Fintype Γ] [DecidableEq Γ] in
theorem fiber_combo_translate (u : ι → Γ) (z : ι → ℂ) (T : Finset (AddChar Γ ℂ))
    (ω : AddChar Γ ℂ → ℂ) :
    (∑ χ ∈ T, ω χ * (𝔼 i, z i * χ (u i))) = 𝔼 i, z i * fiberCombo T ω (u i) := by
  simp_rw [Finset.mul_expect, ← Finset.expect_sum_comm, fiberCombo, Finset.mul_sum]
  exact Finset.expect_congr rfl fun i _ =>
    Finset.sum_congr rfl fun χ _ => mul_left_comm _ _ _

/-- The label distribution used for the physical return and the one sampled
    by the Fourier tests may differ. The comparison is needed only on the
    moduli of their finite Fourier coefficients. -/
theorem fiber_fourier_amplify [Nonempty ι] {κ : Type*} [Fintype κ] [Nonempty κ]
    (u : ι → Γ) (v : κ → Γ) (z : κ → ℂ)
    (f : Γ → ℂ) (C : Finset Γ) (hf : ∀ y ∉ C, f y = 0)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hδ : 0 ≤ δ)
    (hcompare : ∀ χ, ‖fiberMultiplier v χ‖ ≤ ‖fiberMultiplier u χ‖ + δ)
    (E : Finset (AddChar Γ ℂ)) (M : ℕ) (hsmall : (M : ℝ) * (ρ + δ) ≤ 1 / 2)
    {a : ℝ} (ha : ∀ χ ∈ E, a ≤ ‖𝔼 i, z i * χ (v i)‖) :
    (∃ T ⊆ E, T.card = M ∧ fiberSeparated u ρ T ∧
      ∃ ω : AddChar Γ ℂ → ℂ, (∀ χ, ω χ ∈ fiberPhases) ∧
        (M : ℝ) * a ≤ 2 * ‖𝔼 i, z i * fiberCombo T ω (v i)‖ ∧
        (M : ℝ) / 2 ≤ (𝔼 i, ‖fiberCombo T ω (v i)‖ ^ 2) ∧
        (𝔼 i, ‖fiberCombo T ω (v i)‖ ^ 2) ≤ 3 * (M : ℝ) / 2) ∨
    ρ ^ 2 * (𝔼 χ, if χ ∈ E then ‖fiberFourier f χ‖ ^ 2 else 0) ≤
      ((M - 1 : ℕ) : ℝ) * ∑ y ∈ C, ‖f y‖ ^ 2 * fiberReturn u C y := by
  rcases fiber_fourier_dichotomy u f C hf hρ hρ' E M
      (fun χ => 𝔼 i, z i * χ (v i)) ha with h | h
  · obtain ⟨T, hTE, hcard, hsep, ω, hω, hsignal⟩ := h
    rw [fiber_combo_translate] at hsignal
    refine Or.inl ⟨T, hTE, hcard, hsep, ω, hω, hsignal, ?_⟩
    have hsep' : fiberSeparated v (ρ + δ) T := by
      intro χ hχ η hη hne
      exact (hcompare _).trans (add_le_add_left (hsep χ hχ η hη hne) _)
    rw [← hcard] at hsmall ⊢
    exact fiber_combo_variance v T ω (fun χ _ => fiber_phase_norm (hω χ))
      (add_nonneg hρ hδ) hsmall hsep'
  · exact Or.inr h

end

end Seven
end

-- SparseMoment
section
open scoped BigOperators ComplexConjugate

namespace Seven

noncomputable section

variable {ι Γ : Type*} [AddCommGroup Γ]

/-- A finite frequency set has no nonempty vanishing signed sum. -/
def sparseFree [DecidableEq ι] (s : Finset ι) (x : ι → Γ) : Prop :=
  ∀ t ⊆ s, t.Nonempty → ∀ p ⊆ t, (∑ i ∈ p, x i) ≠ ∑ i ∈ t \ p, x i

def sparseRe (s : Finset ι) (x : ι → Γ) (a : ι → ℂ) (χ : AddChar Γ ℂ) : ℝ :=
  ∑ i ∈ s, (a i * χ (x i)).re

theorem sparse_char_sum (s : Finset ι) (x : ι → Γ) (χ : AddChar Γ ℂ) :
    (∏ i ∈ s, χ (x i)) = χ (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, AddChar.map_add_eq_mul, ih]

section Orthogonality

variable [Fintype Γ] [DecidableEq ι]

omit [DecidableEq ι] in
theorem sparse_signed_zero (p n : Finset ι) (x : ι → Γ) (a : ι → ℂ)
    (hne : (∑ i ∈ p, x i) ≠ ∑ i ∈ n, x i) :
    (𝔼 χ : AddChar Γ ℂ,
      (∏ i ∈ p, a i * χ (x i)) * ∏ i ∈ n, conj (a i) * χ (-x i)) = 0 := by
  have h (χ : AddChar Γ ℂ) :
      (∏ i ∈ p, a i * χ (x i)) * (∏ i ∈ n, conj (a i) * χ (-x i)) =
      ((∏ i ∈ p, a i) * ∏ i ∈ n, conj (a i)) *
        χ ((∑ i ∈ p, x i) - ∑ i ∈ n, x i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, sparse_char_sum,
      sparse_char_sum n (fun i => -x i), Finset.sum_neg_distrib, sub_eq_add_neg,
      AddChar.map_add_eq_mul, mul_mul_mul_comm]
  simp_rw [h]
  rw [← Finset.mul_expect, AddChar.expect_apply_eq_zero_iff_ne_zero.mpr
    (sub_ne_zero.mpr hne), mul_zero]

theorem sparse_re_prod_zero (s : Finset ι) (x : ι → Γ) (a : ι → ℂ)
    (hx : sparseFree s x) (t : Finset ι) (ht : t ⊆ s) (hne : t.Nonempty) :
    (𝔼 χ : AddChar Γ ℂ, ∏ i ∈ t, (a i * χ (x i)).re) = 0 := by
  have hsplit (z : ℂ) : (z.re : ℂ) = (1 / 2 : ℂ) * (z + conj z) := by
    rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  apply Complex.ofReal_injective
  rw [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_sum, ← Fintype.expect_eq_sum_div_card, Complex.ofReal_zero]
  simp_rw [Complex.ofReal_prod, hsplit, map_mul, ← AddChar.inv_apply_eq_conj,
    ← AddChar.map_neg_eq_inv, Finset.prod_mul_distrib, Finset.prod_add]
  rw [← Finset.mul_expect, Finset.expect_sum_comm]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp => ?_)
  exact sparse_signed_zero p (t \ p) x a (hx t ht hne p (Finset.mem_powerset.mp hp))

theorem sparse_riesz_mean (s : Finset ι) (x : ι → Γ) (a : ι → ℂ)
    (hx : sparseFree s x) (w : ι → ℝ) :
    (𝔼 χ : AddChar Γ ℂ, ∏ i ∈ s, (1 + w i * (a i * χ (x i)).re)) = 1 := by
  simp_rw [Finset.prod_one_add, Finset.prod_mul_distrib]
  rw [Finset.expect_sum_comm]
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset s)]
  · simp
  · intro t ht hne
    rw [← Finset.mul_expect, sparse_re_prod_zero s x a hx t (Finset.mem_powerset.mp ht)
      (Finset.nonempty_iff_ne_empty.mpr hne), mul_zero]

end Orthogonality

/-- Keeping the linear factor only at small amplitudes preserves positivity. -/
def sparseCut (t : ℝ) (a : ℂ) : ℝ := if |t| * ‖a‖ ≤ 1 / 2 then t else 0

theorem sparse_exp_linear (z : ℝ) (hz : -(1 / 2) ≤ z) :
    Real.exp z ≤ (1 + z) * Real.exp (2 * z ^ 2) := by
  have h : 1 ≤ (1 + z) * Real.exp (2 * z ^ 2 - z) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (2 * z ^ 2 - z)) (by linarith : 0 ≤ 1 + z))
    nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 2 * z + 1 by linarith)]
  calc
    _ ≤ ((1 + z) * Real.exp (2 * z ^ 2 - z)) * Real.exp z :=
      le_mul_of_one_le_left (Real.exp_pos _).le h
    _ = _ := by rw [mul_assoc, ← Real.exp_add, sub_add_cancel]

theorem sparse_exp_one (t : ℝ) (a v : ℂ) (hv : ‖v‖ = 1) :
    Real.exp (t * (a * v).re) ≤
      (1 + sparseCut t a * (a * v).re) * Real.exp (2 * t ^ 2 * ‖a‖ ^ 2) := by
  let z := t * (a * v).re
  have hz : |z| ≤ |t| * ‖a‖ := by
    unfold z
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans (by rw [norm_mul, hv, mul_one])) (abs_nonneg _)
  unfold sparseCut
  split
  next h =>
    have h₀ := (abs_le.mp (hz.trans h)).1
    refine (sparse_exp_linear z h₀).trans (mul_le_mul_of_nonneg_left ?_ (by
      change 0 ≤ 1 + z
      linarith))
    rw [Real.exp_le_exp, mul_assoc]
    have hsq := (sq_le_sq₀ (abs_nonneg z) ((abs_nonneg z).trans hz)).mpr hz
    rw [sq_abs, mul_pow |t| ‖a‖, sq_abs] at hsq
    exact mul_le_mul_of_nonneg_left hsq zero_le_two
  next h =>
    rw [zero_mul, add_zero, one_mul, Real.exp_le_exp]
    refine (le_abs_self _).trans (hz.trans ?_)
    have ht : 1 / 2 < |t| * ‖a‖ := lt_of_not_ge h
    have h' : |t| * ‖a‖ ≤ 2 * (|t| * ‖a‖) ^ 2 :=
      by nlinarith [sq_nonneg (|t| * ‖a‖ - 1 / 2)]
    rwa [mul_pow, sq_abs, ← mul_assoc] at h'

theorem sparse_mgf [Fintype Γ] [DecidableEq ι] (s : Finset ι) (x : ι → Γ)
    (a : ι → ℂ) (hx : sparseFree s x) (t : ℝ) :
    (𝔼 χ : AddChar Γ ℂ, Real.exp (t * sparseRe s x a χ)) ≤
      Real.exp (2 * t ^ 2 * ∑ i ∈ s, ‖a i‖ ^ 2) := by
  calc
    _ ≤ 𝔼 χ : AddChar Γ ℂ, (∏ i ∈ s,
        (1 + sparseCut t (a i) * (a i * χ (x i)).re)) *
        Real.exp (2 * t ^ 2 * ∑ i ∈ s, ‖a i‖ ^ 2) := by
      refine Finset.expect_le_expect fun χ _ => ?_
      rw [sparseRe, Finset.mul_sum, Real.exp_sum, Finset.mul_sum, Real.exp_sum,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
        (fun i _ => sparse_exp_one t (a i) _ (χ.norm_apply _))
    _ = _ := by
      rw [← Finset.expect_mul, sparse_riesz_mean s x a hx (fun i => sparseCut t (a i)), one_mul]

theorem sparse_pow_exp (z : ℝ) (k : ℕ) (hk : 0 < k) :
    z ^ (2 * k) ≤ (2 * (k : ℝ)) ^ (2 * k) * (Real.exp z + Real.exp (-z)) := by
  have hpos : 0 < 2 * (k : ℝ) := by positivity
  have hnonneg (x : ℝ) (hx : 0 ≤ x) :
      x ^ (2 * k) ≤ (2 * (k : ℝ)) ^ (2 * k) * Real.exp x := by
    have h : x ≤ 2 * (k : ℝ) * Real.exp (x / (2 * (k : ℝ))) := by
      rw [← div_le_iff₀' hpos]
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have h' := pow_le_pow_left₀ hx h (2 * k)
    have he : ((2 * k : ℕ) : ℝ) * (x / (2 * (k : ℝ))) = x := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      field_simp
    rwa [mul_pow, ← Real.exp_nat_mul, he] at h'
  rcases le_total 0 z with hz | hz
  · exact (hnonneg z hz).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.exp_pos _).le) (by positivity))
  · have h := hnonneg (-z) (neg_nonneg.mpr hz)
    rw [Even.neg_pow (even_two_mul k)] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.exp_pos _).le) (by positivity))

/-- An exponential estimate yields an even moment without an integration step. -/
theorem sparse_moment_of_mgf {α : Type*} [Fintype α] (f : α → ℝ)
    {V : ℝ} (hV : 0 < V)
    (hm : ∀ t : ℝ, (𝔼 i, Real.exp (t * f i)) ≤ Real.exp (2 * t ^ 2 * V))
    (k : ℕ) (hk : 0 < k) :
    (𝔼 i, f i ^ (2 * k)) ≤ (48 * (k : ℝ) * V) ^ k := by
  let t := Real.sqrt ((k : ℝ) / (2 * V))
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2 : t ^ 2 = (k : ℝ) / (2 * V) := Real.sq_sqrt (by positivity)
  have he : 2 * t ^ 2 * V = (k : ℝ) := by rw [ht2]; field_simp
  have hplus := hm t
  have hminus := hm (-t)
  rw [he] at hplus
  simp_rw [neg_mul, neg_sq, he] at hminus
  have he' : Real.exp (k : ℝ) + Real.exp (k : ℝ) ≤ (6 : ℝ) ^ k := by
    have hexp : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp, ← two_mul]
    refine (mul_le_mul (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) hk.ne')
      (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le k)
      (by positivity) (by positivity)).trans ?_
    rw [← mul_pow]
    norm_num
  apply le_of_mul_le_mul_left _ (pow_pos ht (2 * k))
  calc
    _ = 𝔼 i, (t * f i) ^ (2 * k) := by
      rw [Finset.mul_expect]
      simp only [mul_pow]
    _ ≤ 𝔼 i, (2 * (k : ℝ)) ^ (2 * k) *
        (Real.exp (t * f i) + Real.exp (-(t * f i))) :=
      Finset.expect_le_expect fun i _ => sparse_pow_exp _ k hk
    _ ≤ (2 * (k : ℝ)) ^ (2 * k) * (6 : ℝ) ^ k := by
      rw [← Finset.mul_expect, Finset.expect_add_distrib]
      exact mul_le_mul_of_nonneg_left ((add_le_add hplus hminus).trans he') (by positivity)
    _ = _ := by
      rw [pow_mul, pow_mul t, ht2, ← mul_pow, ← mul_pow]
      congr 1
      field_simp
      ring

/-- A uniform estimate for real parts of complex sums on dissociated frequencies. -/
theorem sparse_moment [Fintype Γ] [DecidableEq ι] (s : Finset ι) (x : ι → Γ)
    (a : ι → ℂ) (hx : sparseFree s x) (k : ℕ) :
    (𝔼 χ : AddChar Γ ℂ, sparseRe s x a χ ^ (2 * k)) ≤
      (48 * (k : ℝ) * ∑ i ∈ s, ‖a i‖ ^ 2) ^ k := by
  by_cases hk : k = 0
  · simp [hk]
  have hV : 0 ≤ ∑ i ∈ s, ‖a i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hV.eq_or_lt with he | hp
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ s) => sq_nonneg ‖a i‖)).mp he.symm
    have hzero (χ : AddChar Γ ℂ) : sparseRe s x a χ = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have ha : a i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hz i hi))
      simp [ha]
    simp_rw [hzero, ← he]
    simp [hk]
  · exact sparse_moment_of_mgf _ hp (sparse_mgf s x a hx) k (Nat.pos_of_ne_zero hk)

section Grouped

variable {J : Type*} [Fintype J] [Nonempty J]

theorem sparse_exp_mean (f : J → ℝ) : Real.exp (𝔼 j, f j) ≤ 𝔼 j, Real.exp (f j) := by
  let m := 𝔼 j, f j
  have h (j : J) : (f j - m + 1) * Real.exp m ≤ Real.exp (f j) := by
    refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, sub_add_cancel]
  have he := Finset.expect_le_expect (s := Finset.univ) fun j _ => h j
  rw [← Finset.expect_mul, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Fintype.expect_const, Fintype.expect_const] at he
  simpa only [m, sub_self, zero_add, one_mul] using he

variable [DecidableEq J] [DecidableEq ι] [Fintype Γ]

/-- An arbitrary partition into dissociated classes. The different classes
    are allowed to have strongly dependent Fourier sums. -/
theorem sparse_group_mgf (s : Finset ι) (x : ι → Γ) (a : ι → ℂ) (c : ι → J)
    (hx : ∀ j, sparseFree (s.filter fun i => c i = j) x) (t : ℝ) :
    (𝔼 χ : AddChar Γ ℂ, Real.exp (t * sparseRe s x a χ)) ≤
      Real.exp (2 * t ^ 2 * (Fintype.card J * ∑ i ∈ s, ‖a i‖ ^ 2)) := by
  let n : ℝ := Fintype.card J
  have hn : 0 < n := by unfold n; positivity
  let D (j : J) := s.filter fun i => c i = j
  let S (j : J) := sparseRe (D j) x a
  let V (j : J) := ∑ i ∈ D j, ‖a i‖ ^ 2
  let L (j : J) (χ : AddChar Γ ℂ) := n * t * S j χ - 2 * (n * t) ^ 2 * V j
  have hp (f : ι → ℝ) : (∑ j, ∑ i ∈ D j, f i) = ∑ i ∈ s, f i := by
    simp_rw [D, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  have hL (χ : AddChar Γ ℂ) : (𝔼 j, L j χ) =
      t * sparseRe s x a χ - 2 * t ^ 2 * (n * ∑ i ∈ s, ‖a i‖ ^ 2) := by
    have hS : (∑ j, S j χ) = sparseRe s x a χ := hp (fun i => (a i * χ (x i)).re)
    have hV : (∑ j, V j) = ∑ i ∈ s, ‖a i‖ ^ 2 := hp _
    rw [Fintype.expect_eq_sum_div_card]
    unfold L
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hS, hV]
    change _ / n = _
    field_simp
  have hmg (j : J) : (𝔼 χ, Real.exp (L j χ)) ≤ 1 := by
    simp_rw [L, Real.exp_sub]
    rw [← Finset.expect_div, div_le_iff₀ (Real.exp_pos _), one_mul]
    exact sparse_mgf (D j) x a (hx j) (n * t)
  have h : (𝔼 χ, Real.exp (𝔼 j, L j χ)) ≤ 1 := by
    refine (Finset.expect_le_expect fun χ _ => sparse_exp_mean (fun j => L j χ)).trans ?_
    rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun j _ => hmg j
  simp_rw [hL, Real.exp_sub] at h
  rw [← Finset.expect_div, div_le_iff₀ (Real.exp_pos _), one_mul] at h
  exact h

theorem sparse_group_moment (s : Finset ι) (x : ι → Γ) (a : ι → ℂ) (c : ι → J)
    (hx : ∀ j, sparseFree (s.filter fun i => c i = j) x) (k : ℕ) :
    (𝔼 χ : AddChar Γ ℂ, sparseRe s x a χ ^ (2 * k)) ≤
      (48 * (k : ℝ) * (Fintype.card J * ∑ i ∈ s, ‖a i‖ ^ 2)) ^ k := by
  by_cases hk : k = 0
  · simp [hk]
  have hV : 0 ≤ ∑ i ∈ s, ‖a i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hV.eq_or_lt with he | hp
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ s) => sq_nonneg ‖a i‖)).mp he.symm
    have hzero (χ : AddChar Γ ℂ) : sparseRe s x a χ = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have ha : a i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (hz i hi))
      simp [ha]
    simp_rw [hzero, ← he]
    simp [hk]
  · exact sparse_moment_of_mgf _ (mul_pos (by positivity) hp)
      (sparse_group_mgf s x a c hx) k (Nat.pos_of_ne_zero hk)

theorem sparse_layer_moment (s : Finset ι) (x : ι → Γ) (a : ι → ℂ) (c : ι → J)
    (hx : ∀ j, sparseFree (s.filter fun i => c i = j) x) {A : ℝ}
    (ha : ∀ i ∈ s, ‖a i‖ ≤ A) (k : ℕ) :
    (𝔼 χ : AddChar Γ ℂ, sparseRe s x a χ ^ (2 * k)) ≤
      (48 * (k : ℝ) * (Fintype.card J * ((s.card : ℝ) * A ^ 2))) ^ k := by
  have hV : (∑ i ∈ s, ‖a i‖ ^ 2) ≤ (s.card : ℝ) * A ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (ha i hi) 2
  exact (sparse_group_moment s x a c hx k).trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _))
      (by positivity)) k)

end Grouped

end

end Seven
end

-- MixedOrthogonality
section
open scoped BigOperators ComplexConjugate
namespace Seven
noncomputable section

variable {ι Γ : Type*} [AddCommGroup Γ]

/-- No signed sum of at most d low frequencies can cancel g. Repetitions
are allowed, as required by powers of a trigonometric polynomial. -/
def lowFree (t : Finset ι) (x : ι → Γ) (d : ℕ) (g : Γ) : Prop :=
  ∀ p n : Multiset ι, (∀ i ∈ p, i ∈ t) → (∀ i ∈ n, i ∈ t) →
    p.card + n.card ≤ d → g + (p.map x).sum ≠ (n.map x).sum

variable {t : Finset ι} {x : ι → Γ} {d : ℕ} {g : Γ}

lemma lowFree.mono (h : lowFree t x d g) {e : ℕ} (he : e ≤ d) : lowFree t x e g :=
  fun p n hp hn hpn => h p n hp hn (hpn.trans he)

lemma lowFree.ne_zero (h : lowFree t x d g) : g ≠ 0 := by
  simpa using h 0 0 (by simp) (by simp) (by simp)

lemma lowFree.add (h : lowFree t x (d + 1) g) {i : ι} (hi : i ∈ t) :
    lowFree t x d (g + x i) := by
  intro p n hp hn hd
  have hp' : ∀ j ∈ i ::ₘ p, j ∈ t := by
    intro j hj
    rcases Multiset.mem_cons.mp hj with rfl | hj
    · exact hi
    · exact hp _ hj
  simpa only [Multiset.map_cons, Multiset.sum_cons, add_assoc] using
    h (i ::ₘ p) n hp' hn (by rw [Multiset.card_cons]; omega)

lemma lowFree.sub (h : lowFree t x (d + 1) g) {i : ι} (hi : i ∈ t) :
    lowFree t x d (g - x i) := by
  intro p n hp hn hd he
  have hn' : ∀ j ∈ i ::ₘ n, j ∈ t := by
    intro j hj
    rcases Multiset.mem_cons.mp hj with rfl | hj
    · exact hi
    · exact hn _ hj
  apply h p (i ::ₘ n) hp hn' (by rw [Multiset.card_cons]; omega)
  rw [Multiset.map_cons, Multiset.sum_cons, add_comm (x i), ← sub_eq_iff_eq_add]
  rw [sub_add_eq_add_sub] at he
  exact he

section Orthogonality
variable [Fintype Γ]

private lemma real_product (a b : ℂ) :
    a.re * b.re = 1 / 2 * ((a * b).re + (a * conj b).re) := by
  rw [Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma mixed_product (a b : ℂ) (g h : Γ) (χ : AddChar Γ ℂ) (c : ℝ) :
    (a * χ g).re * ((b * χ h).re * c) =
      1 / 2 * (((a * b) * χ (g + h)).re * c +
        ((a * conj b) * χ (g - h)).re * c) := by
  rw [← mul_assoc, real_product, AddChar.map_add_eq_mul, AddChar.map_sub_eq_div, div_eq_mul_inv (χ g) (χ h),
    AddChar.inv_apply_eq_conj, map_mul, mul_mul_mul_comm a (χ g) b (χ h),
    mul_mul_mul_comm a (χ g) (conj b) (conj (χ h))]
  ring

theorem lowFree_vanish (h : lowFree t x d g) (a : ℂ) (b : ι → ℂ) :
    (𝔼 χ : AddChar Γ ℂ, (a * χ g).re * sparseRe t x b χ ^ d) = 0 := by
  induction d generalizing a g with
  | zero =>
    have ha : (𝔼 χ : AddChar Γ ℂ, a * χ g) = 0 := by
      rw [← Finset.mul_expect, AddChar.expect_apply_eq_zero_iff_ne_zero.mpr h.ne_zero, mul_zero]
    have ha' := congrArg Complex.re ha
    rw [Fintype.expect_eq_sum_div_card, ← Complex.ofReal_natCast,
      Complex.div_ofReal_re, Complex.re_sum, Complex.zero_re] at ha'
    simpa only [pow_zero, mul_one, Fintype.expect_eq_sum_div_card] using ha'
  | succ k ih =>
    have he (χ : AddChar Γ ℂ) :
        (a * χ g).re * sparseRe t x b χ ^ (k + 1) =
        ∑ i ∈ t, (a * χ g).re * ((b i * χ (x i)).re * sparseRe t x b χ ^ k) := by
      rw [pow_succ', ← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    simp_rw [he, mixed_product]
    rw [Finset.expect_sum_comm]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← Finset.mul_expect, Finset.expect_add_distrib, ih (h.add hi), ih (h.sub hi), add_zero, mul_zero]

theorem sparse_linear_vanish (s t : Finset ι) (x : ι → Γ) (a b : ι → ℂ) (d : ℕ)
    (h : ∀ i ∈ s, lowFree t x d (x i)) :
    (𝔼 χ : AddChar Γ ℂ, sparseRe s x a χ * sparseRe t x b χ ^ d) = 0 := by
  have he (χ : AddChar Γ ℂ) :
      sparseRe s x a χ * sparseRe t x b χ ^ d =
        ∑ i ∈ s, (a i * χ (x i)).re * sparseRe t x b χ ^ d :=
    Finset.sum_mul _ _ _
  simp_rw [he]
  rw [Finset.expect_sum_comm]
  exact Finset.sum_eq_zero fun i hi => lowFree_vanish (h i hi) (a i) b

/-- All sum frequencies vanish. Of the ordered difference frequencies
only the given set R can remain, including its diagonal. -/
theorem sparse_quadratic_reduce (s t : Finset ι) (x : ι → Γ) (a b : ι → ℂ) (d : ℕ)
    (R : Finset (ι × ι)) (hR : R ⊆ s ×ˢ s)
    (hadd : ∀ i ∈ s, ∀ j ∈ s, lowFree t x d (x i + x j))
    (hsub : ∀ i ∈ s, ∀ j ∈ s, (i,j) ∉ R → lowFree t x d (x i - x j)) :
    (𝔼 χ : AddChar Γ ℂ, sparseRe s x a χ ^ 2 * sparseRe t x b χ ^ d) =
      1 / 2 * ∑ p ∈ R, 𝔼 χ : AddChar Γ ℂ,
        ((a p.1 * χ (x p.1)) * conj (a p.2 * χ (x p.2))).re * sparseRe t x b χ ^ d := by
  have he (χ : AddChar Γ ℂ) :
      sparseRe s x a χ ^ 2 * sparseRe t x b χ ^ d =
        ∑ p ∈ s ×ˢ s, (a p.1 * χ (x p.1)).re *
          ((a p.2 * χ (x p.2)).re * sparseRe t x b χ ^ d) := by
    rw [sq, Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [← mul_assoc]
    rfl
  have hpair (i j : ι) (χ : AddChar Γ ℂ) :
      (a i * χ (x i)) * conj (a j * χ (x j)) =
        (a i * conj (a j)) * χ (x i - x j) := by
    rw [AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj, map_mul]
    ac_rfl
  simp_rw [he, mixed_product, hpair]
  rw [Finset.expect_sum_comm, Finset.mul_sum]
  calc
    _ = ∑ p ∈ s ×ˢ s, 1 / 2 * 𝔼 χ : AddChar Γ ℂ,
        ((a p.1 * conj (a p.2)) * χ (x p.1 - x p.2)).re * sparseRe t x b χ ^ d := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
      rw [← Finset.mul_expect, Finset.expect_add_distrib,
        lowFree_vanish (hadd _ hi _ hj), zero_add]
    _ = _ := by
      symm
      refine Finset.sum_subset hR fun p hp hn => ?_
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
      rw [lowFree_vanish (hsub _ hi _ hj hn), mul_zero]

end Orthogonality

end
end Seven
end

-- Cyclo
section
/- Identification with the ring of integers and the real cubic period. -/
open NumberField Polynomial IsCyclotomicExtension

namespace Seven
noncomputable section

abbrev K := CyclotomicField 7 ℚ
abbrev O := 𝓞 K

local instance : IsCyclotomicExtension {7} ℚ K :=
  CyclotomicField.isCyclotomicExtension 7 ℚ

def seventh : ℤ[X] := X^6 + X^5 + X^4 + X^3 + X^2 + X + 1

theorem seventh_eq : seventh = cyclotomic 7 ℤ := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [cyclotomic_prime]
  simp only [seventh, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

def root7 : O := (zeta_spec 7 ℚ K).toInteger

lemma primitive : IsPrimitiveRoot root7 7 :=
  (zeta_spec 7 ℚ K).toInteger_isPrimitiveRoot

set_option maxHeartbeats 800000 in
lemma root_minpoly : minpoly ℤ root7 = seventh := by
  rw [seventh_eq, ← RingOfIntegers.minpoly_coe root7]
  change minpoly ℤ (zeta 7 ℚ K) = cyclotomic 7 ℤ
  exact (cyclotomic_eq_minpoly (zeta_spec 7 ℚ K) (by decide)).symm

lemma root_prime : Prime (root7 - 1) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (zeta_spec 7 ℚ K).zeta_sub_one_prime'

lemma root_equation : root7^6 + root7^5 + root7^4 + root7^3 + root7^2 + root7 + 1 = 0 := by
  have h := minpoly.aeval ℤ root7
  rw [root_minpoly] at h
  simpa only [seventh, map_add, map_pow, aeval_X, map_one] using h

def realPeriod : O := root7 + root7^6

theorem period_equation :
    realPeriod^3 + realPeriod^2 - 2 * realPeriod - 1 = 0 := by
  unfold realPeriod
  linear_combination
    (root7^12 - root7^11 + 3*root7^7 - 2*root7^6 - root7^4 + 3*root7^2 - root7 - 1)
      * root_equation

def quotientEquiv : (ℤ[X] ⧸ Ideal.span ({seventh} : Set ℤ[X])) ≃+* O := by
  let pb : PowerBasis ℤ O := (zeta_spec 7 ℚ K).integralPowerBasis
  have h : minpoly ℤ pb.gen = seventh := by
    rw [show pb.gen = root7 from (zeta_spec 7 ℚ K).integralPowerBasis_gen]
    exact root_minpoly
  exact (AdjoinRoot.equiv' seventh pb
    (by rw [h, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (by rw [← h]; exact minpoly.aeval ℤ pb.gen)).toRingEquiv

end
end Seven
end

-- RealUnits
section
open scoped ComplexConjugate
open NumberField IsCyclotomicExtension
namespace Seven
noncomputable section

local instance : IsCyclotomicExtension {7} ℚ K :=
  CyclotomicField.isCyclotomicExtension 7 ℚ

/-- The distinguished embedding and two rotates will be used on the real period. -/
def embedO : O →+* ℂ :=
  (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom.comp (algebraMap O K)

theorem embedO_injective : Function.Injective embedO :=
  (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).injective.comp
    RingOfIntegers.coe_injective

private def periodBasis : PowerBasis ℤ O := (zeta_spec 7 ℚ K).integralPowerBasis

private lemma periodBasis_gen : periodBasis.gen = root7 :=
  (zeta_spec 7 ℚ K).integralPowerBasis_gen

private lemma square_ann : Polynomial.aeval (root7 ^ 2) (minpoly ℤ periodBasis.gen) = 0 := by
  rw [periodBasis_gen, root_minpoly]
  simp only [seventh, map_add, map_pow, Polynomial.aeval_X, map_one]
  linear_combination
    (root7^6 - root7^5 + root7^4 - root7^3 + root7^2 - root7 + 1) * root_equation

/-- Rotation of the three real embeddings, induced by squaring a seventh root. -/
def periodRotate : O →+* O :=
  (periodBasis.lift (root7 ^ 2) square_ann).toRingHom

lemma periodRotate_root : periodRotate root7 = root7 ^ 2 := by
  have h := periodBasis.lift_gen (root7 ^ 2) square_ann
  rw [periodBasis_gen] at h
  exact h

lemma periodRotate_period : periodRotate realPeriod = realPeriod ^ 2 - 2 := by
  unfold realPeriod
  rw [map_add, map_pow, periodRotate_root]
  linear_combination -2 * primitive.pow_eq_one

def periodB := realPeriod ^ 2 - 2
def periodC := periodB ^ 2 - 2

theorem periods_product : realPeriod * periodB * periodC = 1 := by
  unfold periodC periodB
  linear_combination
    (realPeriod ^ 4 - realPeriod ^ 3 - 3 * realPeriod ^ 2 + 2 * realPeriod + 1)
      * period_equation

private def squaredUnit (x y : O) (h : x * y = 1) : Oˣ :=
  ⟨x ^ 2, y ^ 2, by rw [← mul_pow, h, one_pow],
    by rw [mul_comm, ← mul_pow, h, one_pow]⟩

def realUnit₁ : Oˣ :=
  squaredUnit realPeriod (periodB * periodC) (by rw [← mul_assoc, periods_product])

def realUnit₂ : Oˣ :=
  squaredUnit periodB (realPeriod * periodC) (by rw [← mul_assoc, mul_comm periodB, periods_product])

def realUnit₃ : Oˣ :=
  squaredUnit periodC (realPeriod * periodB) (by rw [mul_comm, periods_product])

lemma realUnit₁_val : (realUnit₁ : O) = realPeriod ^ 2 := rfl
lemma realUnit₂_val : (realUnit₂ : O) = periodB ^ 2 := rfl
lemma realUnit₃_val : (realUnit₃ : O) = periodC ^ 2 := rfl

lemma realUnits_product : realUnit₁ * realUnit₂ * realUnit₃ = 1 := by
  apply Units.ext
  simp only [Units.val_mul, Units.val_one, realUnit₁_val, realUnit₂_val, realUnit₃_val,
    ← mul_pow, periods_product, one_pow]

lemma periodRotate_unit₁ :
    Units.map periodRotate.toMonoidHom realUnit₁ = realUnit₂ := by
  apply Units.ext
  change periodRotate (realPeriod ^ 2) = (realPeriod ^ 2 - 2) ^ 2
  rw [map_pow, periodRotate_period]

lemma periodRotate_unit₂ :
    Units.map periodRotate.toMonoidHom realUnit₂ = realUnit₃ := by
  apply Units.ext
  change periodRotate ((realPeriod ^ 2 - 2) ^ 2) = ((realPeriod ^ 2 - 2) ^ 2 - 2) ^ 2
  rw [map_pow, map_sub, map_pow, periodRotate_period, map_ofNat]

lemma periodRotate_unit₃ :
    Units.map periodRotate.toMonoidHom realUnit₃ = realUnit₁ := by
  have h := congrArg (Units.map periodRotate.toMonoidHom) realUnits_product
  rw [map_mul, map_mul, map_one, periodRotate_unit₁, periodRotate_unit₂] at h
  apply mul_left_cancel (a := realUnit₂ * realUnit₃)
  rw [h, mul_comm _ realUnit₁, ← mul_assoc, realUnits_product]

def unitPair (j n : ℤ) := realUnit₁ ^ j * realUnit₂ ^ n

def unitLog (σ : O →+* ℂ) (u : Oˣ) := Real.log ‖σ (u : O)‖

lemma unitLog_mul (σ : O →+* ℂ) (u v : Oˣ) :
    unitLog σ (u * v) = unitLog σ u + unitLog σ v := by
  unfold unitLog
  rw [Units.val_mul, map_mul, norm_mul, Real.log_mul
    (norm_ne_zero_iff.mpr (u.isUnit.map σ).ne_zero)
    (norm_ne_zero_iff.mpr (v.isUnit.map σ).ne_zero)]

lemma unitLog_zpow (σ : O →+* ℂ) (u : Oˣ) (j : ℤ) :
    unitLog σ (u ^ j) = (j : ℝ) * unitLog σ u := by
  have h : σ (↑(u ^ j) : O) = σ (u : O) ^ j := by
    change (↑(Units.map σ.toMonoidHom (u ^ j)) : ℂ) = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  unfold unitLog
  rw [h, norm_zpow, Real.log_zpow]

lemma unitLog_rotate (σ : O →+* ℂ) (u : Oˣ) :
    unitLog (σ.comp periodRotate) u = unitLog σ (Units.map periodRotate.toMonoidHom u) := rfl

def logAlpha := unitLog embedO realUnit₁
def logBeta := unitLog embedO realUnit₂

lemma logGamma_eq : unitLog embedO realUnit₃ = -logAlpha - logBeta := by
  have h := unitLog_mul embedO (realUnit₁ * realUnit₂) realUnit₃
  rw [realUnits_product, unitLog_mul] at h
  have h0 : unitLog embedO 1 = 0 := by simp [unitLog]
  unfold logAlpha logBeta
  linarith

lemma unitPair_log₁ (j n : ℤ) :
    unitLog embedO (unitPair j n) = (j : ℝ) * logAlpha + (n : ℝ) * logBeta := by
  rw [unitPair, unitLog_mul, unitLog_zpow, unitLog_zpow]
  rfl

lemma unitPair_log₂ (j n : ℤ) :
    unitLog (embedO.comp periodRotate) (unitPair j n) =
      (j : ℝ) * logBeta + (n : ℝ) * (-logAlpha - logBeta) := by
  rw [unitPair, unitLog_mul, unitLog_zpow, unitLog_zpow, unitLog_rotate, unitLog_rotate,
    periodRotate_unit₁, periodRotate_unit₂, logGamma_eq]
  rfl

lemma unitPair_log₃ (j n : ℤ) :
    unitLog ((embedO.comp periodRotate).comp periodRotate) (unitPair j n) =
      (j : ℝ) * (-logAlpha - logBeta) + (n : ℝ) * logAlpha := by
  rw [unitPair, unitLog_mul, unitLog_zpow, unitLog_zpow,
    unitLog_rotate (embedO.comp periodRotate), unitLog_rotate (embedO.comp periodRotate),
    unitLog_rotate embedO, unitLog_rotate embedO, periodRotate_unit₁, periodRotate_unit₂,
    periodRotate_unit₃, logGamma_eq]
  rfl

/-- The chosen period maps into the real line at the distinguished place. -/
lemma embedO_period_real : conj (embedO realPeriod) = embedO realPeriod := by
  have hr := primitive.map_of_injective embedO_injective
  have hn := hr.norm'_eq_one (by decide)
  have hi : conj (embedO root7) = embedO root7 ^ 6 := by
    rw [← Complex.inv_eq_conj hn]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hr.pow_eq_one])
  unfold realPeriod
  rw [map_add, map_pow, ← hi, map_add, starRingEnd_self_apply, add_comm]

lemma norm_real_square {x : ℂ} (hx : conj x = x) :
    x ^ 2 = (↑‖x ^ 2‖ : ℂ) := by
  rw [norm_pow, Complex.sq_norm, ← Complex.mul_conj, hx, sq]

lemma unitPair_real (j n : ℤ) : embedO (unitPair j n : O) = (↑‖embedO (unitPair j n : O)‖ : ℂ) := by
  have hpow (u : Oˣ) (k : ℤ) :
      embedO (↑(u ^ k) : O) = embedO (u : O) ^ k := by
    change (↑(Units.map embedO.toMonoidHom (u ^ k)) : ℂ) = _
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  have hb : conj (embedO periodB) = embedO periodB := by
    rw [periodB, map_sub, map_pow, map_ofNat, map_sub, map_pow, embedO_period_real, map_ofNat]
  have h₁ : embedO (realUnit₁ : O) = (↑‖embedO (realUnit₁ : O)‖ : ℂ) := by
    rw [realUnit₁_val, map_pow]
    exact norm_real_square embedO_period_real
  have h₂ : embedO (realUnit₂ : O) = (↑‖embedO (realUnit₂ : O)‖ : ℂ) := by
    rw [realUnit₂_val, map_pow]
    exact norm_real_square hb
  rw [unitPair, Units.val_mul, map_mul, hpow, hpow, norm_mul, norm_zpow, norm_zpow,
    Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_zpow]
  exact congrArg₂ (· * ·) (congrArg (· ^ j) h₁) (congrArg (· ^ n) h₂)

theorem unitPair_embedded (j n : ℤ) :
    embedO (unitPair j n : O) =
      (↑(Real.exp ((j : ℝ) * logAlpha + (n : ℝ) * logBeta)) : ℂ) := by
  rw [← unitPair_log₁, unitLog, Real.exp_log
    (norm_pos_iff.mpr ((unitPair j n).isUnit.map embedO).ne_zero)]
  exact unitPair_real j n

theorem unitPair_eq_one_of_log_eq_zero (j n : ℤ)
    (h : (j : ℝ) * logAlpha + (n : ℝ) * logBeta = 0) : unitPair j n = 1 := by
  apply Units.ext
  apply embedO_injective
  rw [unitPair_embedded, h, Real.exp_zero, Complex.ofReal_one, Units.val_one, map_one]

theorem logAlpha_ne_zero : logAlpha ≠ 0 := by
  intro h
  have hu := unitPair_eq_one_of_log_eq_zero 1 0 (by simp [h])
  simp only [unitPair, zpow_one, zpow_zero, mul_one] at hu
  have hx : realPeriod ^ 2 = 1 := by rw [← realUnit₁_val, hu, Units.val_one]
  have hc : realPeriod = 0 := by
    linear_combination (realPeriod + 1) * hx - period_equation
  rw [hc] at hx
  simp at hx

theorem log_det_pos : 0 < logAlpha ^ 2 + logAlpha * logBeta + logBeta ^ 2 := by
  nlinarith [sq_pos_of_ne_zero logAlpha_ne_zero, sq_nonneg (logAlpha + 2 * logBeta)]

theorem log_relation (j n : ℤ) (h : (j : ℝ) * logAlpha + (n : ℝ) * logBeta = 0) :
    j = 0 ∧ n = 0 := by
  have h₂ := unitPair_log₂ j n
  rw [unitPair_eq_one_of_log_eq_zero j n h] at h₂
  have h0 : unitLog (embedO.comp periodRotate) 1 = 0 := by simp [unitLog]
  rw [h0] at h₂
  have hj : (j : ℝ) * (logAlpha ^ 2 + logAlpha * logBeta + logBeta ^ 2) = 0 := by
    linear_combination (logAlpha + logBeta) * h - logBeta * h₂
  have hn : (n : ℝ) * (logAlpha ^ 2 + logAlpha * logBeta + logBeta ^ 2) = 0 := by
    linear_combination logBeta * h + logAlpha * h₂
  exact ⟨Int.cast_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right log_det_pos.ne'),
    Int.cast_eq_zero.mp ((mul_eq_zero.mp hn).resolve_right log_det_pos.ne')⟩

theorem logRatio_irrational : Irrational (logBeta / logAlpha) := by
  rw [irrational_iff_ne_rational]
  intro a b hb hab
  have hc := (div_eq_div_iff logAlpha_ne_zero (by exact_mod_cast hb : (b : ℝ) ≠ 0)).mp hab
  exact hb (log_relation (-a) b (by rw [Int.cast_neg]; linarith)).2

theorem unitPair_injective : Function.Injective (fun x : ℤ × ℤ => unitPair x.1 x.2) := by
  rintro ⟨j,n⟩ ⟨k,m⟩ h
  have hl := congrArg (unitLog embedO) h
  change unitLog embedO (unitPair j n) = unitLog embedO (unitPair k m) at hl
  rw [unitPair_log₁, unitPair_log₁] at hl
  obtain ⟨hj, hn⟩ := log_relation (j - k) (n - m) (by rw [Int.cast_sub, Int.cast_sub]; linarith)
  exact Prod.ext (sub_eq_zero.mp hj) (sub_eq_zero.mp hn)

theorem unitPair_add (j n k m : ℤ) :
    unitPair (j + k) (n + m) = unitPair j n * unitPair k m := by
  rw [unitPair, unitPair, unitPair, zpow_add, zpow_add]
  ac_rfl

theorem unitPair_zpow (j n k : ℤ) :
    unitPair j n ^ k = unitPair (j * k) (n * k) := by
  rw [unitPair, unitPair, mul_zpow, zpow_mul, zpow_mul]

lemma unitPair_zero : unitPair 0 0 = 1 := by simp [unitPair]

/-- The integer lattice acts by a faithful multiplicative group of units. -/
def unitLattice : Multiplicative (ℤ × ℤ) →* Oˣ where
  toFun a := unitPair a.toAdd.1 a.toAdd.2
  map_one' := unitPair_zero
  map_mul' _ _ := unitPair_add _ _ _ _

theorem unitLattice_injective : Function.Injective unitLattice := by
  intro a b h
  have ha : a.toAdd = b.toAdd := unitPair_injective h
  exact congrArg Multiplicative.ofAdd ha

theorem unitPair_nonTorsion {j n : ℤ} (h : (j,n) ≠ (0,0)) :
    ¬ IsOfFinOrder (unitPair j n) := by
  intro hf
  obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have hk'' : unitPair (j * k) (n * k) = unitPair 0 0 := by
    rw [← unitPair_zpow, zpow_natCast, he, unitPair_zero]
  have hprod : (j * (k : ℤ), n * (k : ℤ)) = (0,0) := unitPair_injective hk''
  obtain ⟨hj, hn⟩ := Prod.mk.inj hprod
  exact h (Prod.ext ((mul_eq_zero.mp hj).resolve_right hk')
    ((mul_eq_zero.mp hn).resolve_right hk'))

theorem realUnit₁_nonTorsion : ¬ IsOfFinOrder realUnit₁ := by
  simpa only [unitPair, zpow_one, zpow_zero, mul_one] using
    unitPair_nonTorsion (j := 1) (n := 0) (by decide)

theorem realUnit₂_nonTorsion : ¬ IsOfFinOrder realUnit₂ := by
  simpa only [unitPair, zpow_one, zpow_zero, one_mul] using
    unitPair_nonTorsion (j := 0) (n := 1) (by decide)

lemma periodRotate_unitPair (j n : ℤ) :
    Units.map periodRotate.toMonoidHom (unitPair j n) = unitPair (-n) (j - n) := by
  have h : realUnit₃ = (realUnit₁ * realUnit₂)⁻¹ :=
    (inv_eq_of_mul_eq_one_right realUnits_product).symm
  rw [unitPair, map_mul, map_zpow, map_zpow, periodRotate_unit₁, periodRotate_unit₂, h,
    inv_zpow, mul_zpow, unitPair, zpow_neg, zpow_sub, mul_inv]
  ac_rfl

theorem unitPair_embedded₂ (j n : ℤ) :
    (embedO.comp periodRotate) (unitPair j n : O) =
      (↑(Real.exp ((j : ℝ) * logBeta + (n : ℝ) * (-logAlpha - logBeta))) : ℂ) := by
  change embedO (↑(Units.map periodRotate.toMonoidHom (unitPair j n)) : O) = _
  rw [periodRotate_unitPair, unitPair_embedded, Int.cast_neg, Int.cast_sub]
  congr 2
  ring

theorem unitPair_embedded₃ (j n : ℤ) :
    ((embedO.comp periodRotate).comp periodRotate) (unitPair j n : O) =
      (↑(Real.exp ((j : ℝ) * (-logAlpha - logBeta) + (n : ℝ) * logAlpha)) : ℂ) := by
  change (embedO.comp periodRotate) (↑(Units.map periodRotate.toMonoidHom (unitPair j n)) : O) = _
  rw [periodRotate_unitPair, unitPair_embedded₂, Int.cast_neg, Int.cast_sub]
  congr 2
  ring

end
end Seven
end

-- Scales
section
/- A sequence of scales for logarithmic projections of the unit lattice. -/
namespace Seven
noncomputable section

open Set

theorem large_den {θ : ℝ} (hθ : Irrational θ) (N : ℕ) :
    ∃ r : ℚ, N < r.den ∧ |θ - r| < 1 / (r.den : ℝ)^2 := by
  by_contra! h
  apply Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hθ
  let vals (d : ℕ) := Icc (⌊θ * d⌋ - 1) (⌈θ * d⌉ + 1)
  have hf : (⋃ d ∈ Ioc 0 N, (fun a : ℤ => (a : ℚ) / d) '' vals d).Finite :=
    (finite_Ioc _ _).biUnion fun d _ => (finite_Icc _ _).image _
  apply hf.subset
  intro r hr
  change |θ - (r : ℝ)| < 1 / (r.den : ℝ)^2 at hr
  have hd : r.den ≤ N := le_of_not_gt fun hn => (h r hn).not_gt hr
  have hd1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hd0 : (0 : ℝ) < r.den := by linarith
  have he : |θ * r.den - r.num| < 1 := by
    have hm : (r : ℝ) * r.den = r.num := by
      exact_mod_cast r.mul_den_eq_num
    rw [← hm, ← sub_mul, abs_mul, abs_of_pos hd0]
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hr hd0)
    rw [sq, div_mul, mul_div_cancel_left₀ _ hd0.ne']
    exact (div_le_one hd0).mpr hd1
  simp only [mem_iUnion, mem_image]
  refine ⟨r.den, mem_Ioc.mpr ⟨r.pos, hd⟩, r.num, ?_, r.num_div_den⟩
  have hu := Int.le_ceil (θ * (r.den : ℝ))
  have hl := Int.floor_le (θ * (r.den : ℝ))
  obtain ⟨ha,hb⟩ := abs_lt.mp he
  apply mem_Icc.mpr
  constructor
  · exact_mod_cast (show (⌊θ * r.den⌋ : ℝ) - 1 ≤ r.num by linarith)
  · exact_mod_cast (show (r.num : ℝ) ≤ (⌈θ * r.den⌉ : ℝ) + 1 by linarith)

lemma det_ne_zero (r : ℚ) {j n : ℤ} (hn : 2 * n.natAbs ≤ r.den)
    (hjn : j ≠ 0 ∨ n ≠ 0) : j * (r.den : ℤ) + n * r.num ≠ 0 := by
  intro h
  have hd : (r.den : ℤ) ∣ n * r.num :=
    ⟨-j, by rw [mul_neg, mul_comm (r.den : ℤ) j]; exact eq_neg_of_add_eq_zero_right h⟩
  have ha : r.den ∣ n.natAbs * r.num.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  have hb : r.den ∣ n.natAbs := r.reduced.symm.dvd_of_dvd_mul_right ha
  have h0 : n = 0 := by
    by_contra hn0
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) hb
    omega
  rw [h0, zero_mul, add_zero] at h
  exact (hjn.resolve_right (not_not.mpr h0)) ((mul_eq_zero.mp h).resolve_right
    (by exact_mod_cast r.pos.ne'))

theorem projected_separation {θ : ℝ} {r : ℚ}
    (hr : |θ - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {j n : ℤ} (hn : 2 * n.natAbs ≤ r.den) (hjn : j ≠ 0 ∨ n ≠ 0) :
    1 / (2 * r.den : ℝ) ≤ |(j : ℝ) + n * θ| := by
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hn' : 2 * |(n : ℝ)| ≤ r.den := by
    simpa only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_mul, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr hn
  have h1 : (1 : ℝ) ≤ |(j : ℝ) * r.den + n * r.num| := by
    exact_mod_cast Int.one_le_abs (det_ne_zero r hn hjn)
  have hm : (r : ℝ) * r.den = r.num := by exact_mod_cast r.mul_den_eq_num
  have h2 : (1 : ℝ) ≤ |(j : ℝ) + n * r| * r.den := by
    rw [← abs_of_pos hd, ← abs_mul, add_mul, mul_assoc, hm]
    exact h1
  have h3 : |(n : ℝ) * (θ - r)| ≤ 1 / (2 * r.den : ℝ) := by
    rw [abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left hr.le (abs_nonneg _))
    field_simp
    linarith
  have h4 := abs_sub ((j : ℝ) + n * θ) (n * (θ - r : ℝ))
  rw [show (j : ℝ) + n * θ - n * (θ - r) = j + n * r by ring] at h4
  have h5 := (div_le_iff₀ hd).mpr h2
  rw [show (1 : ℝ) / r.den = 2 * (1 / (2 * r.den : ℝ)) by ring] at h5
  linarith

def proj (θ : ℝ) (u : ℤ × ℤ) : ℝ := u.1 + u.2 * θ

private lemma cell_close {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : |x - y| < 1 := by
  have h1 := Int.floor_le x
  have h2 := Int.floor_le y
  have h3 := Int.lt_floor_add_one x
  have h4 := Int.lt_floor_add_one y
  rw [h] at h1 h3
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

def cells (θ a b : ℝ) (q : ℕ) (u : ℤ × ℤ) : ℤ × ℤ :=
  (⌊(proj θ u - a) * (2 * q)⌋, ⌊((u.2 : ℝ) - b) * 2 / q⌋)

theorem cells_injective {θ : ℝ} {r : ℚ}
    (hr : |θ - (r : ℝ)| < 1 / (r.den : ℝ)^2) (a b : ℝ) :
    Function.Injective (cells θ a b r.den) := by
  intro u v h
  simp only [cells, Prod.mk.injEq] at h
  have hp := cell_close h.1
  have hn := cell_close h.2
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  rw [← sub_div, ← sub_mul, sub_sub_sub_cancel_right, abs_div, abs_mul,
    abs_of_pos hd, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_lt_iff₀ hd, one_mul] at hn
  have hn' : 2 * (u.2 - v.2).natAbs ≤ r.den := by
    rw [← Nat.cast_le (α := ℝ)]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    linarith
  by_contra huv
  have hnz : u.1 - v.1 ≠ 0 ∨ u.2 - v.2 ≠ 0 := by
    by_contra! h0
    exact huv (Prod.ext (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2))
  have hs := projected_separation hr hn' hnz
  rw [← sub_mul, sub_sub_sub_cancel_right, abs_mul, abs_of_pos (by positivity :
    (0 : ℝ) < 2 * r.den)] at hp
  have hP : proj θ u - proj θ v = ((u.1 - v.1 : ℤ) : ℝ) + (u.2 - v.2 : ℤ) * θ := by
    simp only [proj, Int.cast_sub]
    ring
  rw [hP] at hp
  exact hp.not_ge ((div_le_iff₀ (by positivity)).mp hs)

private lemma strip_card (x : ℝ) (hx : 0 ≤ x) :
    ((Finset.Icc (0 : ℤ) ⌊x⌋).card : ℝ) ≤ x + 1 := by
  have h : (0 : ℤ) ≤ ⌊x⌋ + 1 := by
    have ht := Int.floor_nonneg.mpr hx
    omega
  rw [← Int.cast_natCast, Int.card_Icc_of_le _ _ h]
  push_cast
  linarith [Int.floor_le x]

theorem projection_count {θ : ℝ} {r : ℚ}
    (hr : |θ - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    (s : Finset (ℤ × ℤ)) (a b w N : ℝ) (hw : 0 ≤ w) (hN : 0 ≤ N)
    (hx : ∀ u ∈ s, proj θ u ∈ Icc a (a + w))
    (hy : ∀ u ∈ s, (u.2 : ℝ) ∈ Icc b (b + N)) :
    (s.card : ℝ) ≤ (w * (2 * r.den) + 1) * (N * 2 / r.den + 1) := by
  let p := Finset.Icc (0 : ℤ) ⌊w * (2 * r.den)⌋
  let q := Finset.Icc (0 : ℤ) ⌊N * 2 / r.den⌋
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hs : s.card ≤ (p ×ˢ q).card := by
    apply Finset.card_le_card_of_injOn (cells θ a b r.den) _ (cells_injective hr a b).injOn
    intro u hu
    obtain ⟨hx1,hx2⟩ := hx u hu
    obtain ⟨hy1,hy2⟩ := hy u hu
    have h1 := sub_nonneg.mpr hx1
    have h2 := sub_nonneg.mpr hy1
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, cells, p, q]
    refine ⟨⟨Int.floor_nonneg.mpr (by positivity), Int.floor_mono ?_⟩,
      ⟨Int.floor_nonneg.mpr (by positivity), Int.floor_mono ?_⟩⟩
    · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · gcongr
      linarith
  rw [Finset.card_product] at hs
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr hs)
  rw [Nat.cast_mul]
  exact mul_le_mul (strip_card _ (by positivity)) (strip_card _ (by positivity))
    (by positivity) (by positivity)

end
end Seven
end

-- UnitStrip
section
namespace Seven
noncomputable section

def unitScale (m : ℕ) (u : ℤ × ℤ) := unitPair u.1 u.2 ^ m

lemma unitScale_mul (m : ℕ) (u v : ℤ × ℤ) :
    unitScale m (u + v) = unitScale m u * unitScale m v := by
  simp only [unitScale, Prod.fst_add, Prod.snd_add, unitPair_add, mul_pow]

lemma unitScale_zero (m : ℕ) : unitScale m 0 = 1 := by
  change unitPair 0 0 ^ m = 1
  rw [unitPair_zero, one_pow]

lemma unitScale_div (m : ℕ) (u v : ℤ × ℤ) :
    unitScale m (u - v) = unitScale m u / unitScale m v := by
  rw [eq_div_iff_mul_eq', ← unitScale_mul, sub_add_cancel]

def unitScaleHom (m : ℕ) : Multiplicative (ℤ × ℤ) →* Oˣ where
  toFun a := unitScale m a.toAdd
  map_one' := unitScale_zero m
  map_mul' _ _ := unitScale_mul m _ _

lemma unitScale_injective {m : ℕ} (hm : 0 < m) : Function.Injective (unitScale m) := by
  intro u v h
  have h₀ : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold unitScale at h
  rw [← zpow_natCast, ← zpow_natCast, unitPair_zpow, unitPair_zpow] at h
  have hp : (u.1 * (m : ℤ), u.2 * m) = (v.1 * (m : ℤ), v.2 * m) := unitPair_injective h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hp
  exact Prod.ext (mul_right_cancel₀ h₀ h₁) (mul_right_cancel₀ h₀ h₂)

def uLog₁ (m : ℕ) (u : ℤ × ℤ) := unitLog embedO (unitScale m u)
def uLog₂ (m : ℕ) (u : ℤ × ℤ) := unitLog (embedO.comp periodRotate) (unitScale m u)
def uLog₃ (m : ℕ) (u : ℤ × ℤ) :=
  unitLog ((embedO.comp periodRotate).comp periodRotate) (unitScale m u)

lemma uLog₁_eq (m : ℕ) (u : ℤ × ℤ) :
    uLog₁ m u = (m : ℝ) * (u.1 * logAlpha + u.2 * logBeta) := by
  rw [uLog₁, unitScale, ← zpow_natCast, unitLog_zpow, Int.cast_natCast, unitPair_log₁]

lemma uLog₂_eq (m : ℕ) (u : ℤ × ℤ) :
    uLog₂ m u = (m : ℝ) * (u.1 * logBeta + u.2 * (-logAlpha - logBeta)) := by
  rw [uLog₂, unitScale, ← zpow_natCast, unitLog_zpow, Int.cast_natCast, unitPair_log₂]

lemma uLog₃_eq (m : ℕ) (u : ℤ × ℤ) :
    uLog₃ m u = -uLog₁ m u - uLog₂ m u := by
  rw [uLog₃, unitScale, ← zpow_natCast, unitLog_zpow, Int.cast_natCast, unitPair_log₃,
    uLog₁_eq, uLog₂_eq]
  ring

lemma uLog₁_sub (m : ℕ) (u v : ℤ × ℤ) :
    uLog₁ m (u - v) = uLog₁ m u - uLog₁ m v := by
  simp only [uLog₁_eq, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

lemma uLog₂_sub (m : ℕ) (u v : ℤ × ℤ) :
    uLog₂ m (u - v) = uLog₂ m u - uLog₂ m v := by
  simp only [uLog₂_eq, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

def unitTurn (u : ℤ × ℤ) : ℤ × ℤ := (-u.2, u.1 - u.2)

lemma unitTurn_injective : Function.Injective unitTurn := by
  intro u v h
  simp only [unitTurn, Prod.mk.injEq, neg_inj] at h
  exact Prod.ext (by omega) h.1

lemma uLog₁_turn (m : ℕ) (u : ℤ × ℤ) : uLog₁ m (unitTurn u) = uLog₂ m u := by
  simp only [uLog₁_eq, unitTurn, Int.cast_neg, Int.cast_sub, uLog₂_eq]
  ring

lemma uLog₂_turn (m : ℕ) (u : ℤ × ℤ) : uLog₂ m (unitTurn u) = uLog₃ m u := by
  rw [uLog₃_eq]
  simp only [uLog₁_eq, unitTurn, Int.cast_neg, Int.cast_sub, uLog₂_eq]
  ring

def logDet := logAlpha ^ 2 + logAlpha * logBeta + logBeta ^ 2

def unitStripC : ℝ := (1 + 4 / |logAlpha|) * (1 + 8 * (|logAlpha| + |logBeta|) / logDet)

lemma unitStripC_pos : 0 < unitStripC := by
  have hd : 0 < logDet := log_det_pos
  unfold unitStripC
  positivity

lemma uLog₁_proj (m : ℕ) (u : ℤ × ℤ) :
    uLog₁ m u = m * logAlpha * proj (logBeta / logAlpha) u := by
  rw [uLog₁_eq, proj]
  have h := logAlpha_ne_zero
  field_simp

lemma unit_second_coord (m : ℕ) (u : ℤ × ℤ) :
    (m : ℝ) * u.2 * logDet = logBeta * uLog₁ m u - logAlpha * uLog₂ m u := by
  rw [uLog₁_eq, uLog₂_eq, logDet]
  ring

private lemma unit_second_bound {m : ℕ} (hm : 0 < m) {H : ℝ} {u v : ℤ × ℤ}
    (h₁ : |uLog₁ m u - uLog₁ m v| ≤ 2 * H) (h₂ : |uLog₂ m u - uLog₂ m v| ≤ 2 * H) :
    |(u.2 : ℝ) - v.2| ≤ 2 * (|logAlpha| + |logBeta|) * H / (m * logDet) := by
  have hd : 0 < logDet := log_det_pos
  have he := unit_second_coord m (u - v)
  rw [Prod.snd_sub, Int.cast_sub, uLog₁_sub, uLog₂_sub] at he
  rw [le_div_iff₀ (by positivity), show |(u.2 : ℝ) - v.2| * (m * logDet) =
    |m * ((u.2 : ℝ) - v.2) * logDet| by
      rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_pos (by positivity : 0 < (m : ℝ))]
      ring, he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg logBeta),
    mul_le_mul_of_nonneg_left h₂ (abs_nonneg logAlpha)]

private lemma unit_proj_bound {m : ℕ} (hm : 0 < m) {w : ℝ} {u v : ℤ × ℤ}
    (h₁ : |uLog₁ m u - uLog₁ m v| ≤ w) :
    |proj (logBeta / logAlpha) u - proj (logBeta / logAlpha) v| ≤ w / (m * |logAlpha|) := by
  have ha := abs_pos.mpr logAlpha_ne_zero
  rw [uLog₁_proj, uLog₁_proj, ← mul_sub, abs_mul, abs_mul, abs_of_pos
    (by positivity : 0 < (m : ℝ)), mul_comm] at h₁
  exact (le_div_iff₀ (by positivity)).mpr h₁

private lemma mem_strip {x a w : ℝ} (h : |x - a| ≤ w) :
    x ∈ Set.Icc (a - w) (a - w + 2 * w) := by
  obtain ⟨ha, hb⟩ := abs_le.mp h
  exact ⟨by linarith, by linarith⟩

private lemma strip_factor {x k : ℝ} (hx : 0 ≤ x) (hk : 0 ≤ k) :
    k * x + 1 ≤ (1 + k) * (1 + x) := by linarith

def unitStripBound (m q : ℕ) (w H : ℝ) :=
  unitStripC * (1 + q * w / m) * (1 + H / (m * q))

lemma unitStripBound_nonneg {m q : ℕ} {w H : ℝ} (hw : 0 ≤ w) (hH : 0 ≤ H) :
    0 ≤ unitStripBound m q w H := by
  have := unitStripC_pos
  unfold unitStripBound
  positivity

/-- The first projection is short. Pairwise bounds suffice and allow arbitrary
offsets in both logarithmic coordinates. -/
theorem unitStrip_count_diffs {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {w H : ℝ}
    (hw : 0 ≤ w) (hH : 0 ≤ H)
    (hw₁ : ∀ u ∈ s, ∀ v ∈ s, |uLog₁ m u - uLog₁ m v| ≤ w)
    (h₁ : ∀ u ∈ s, ∀ v ∈ s, |uLog₁ m u - uLog₁ m v| ≤ 2 * H)
    (h₂ : ∀ u ∈ s, ∀ v ∈ s, |uLog₂ m u - uLog₂ m v| ≤ 2 * H) :
    (s.card : ℝ) ≤ unitStripBound m r.den w H := by
  rcases s.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · rw [he, Finset.card_empty, Nat.cast_zero]
    exact unitStripBound_nonneg hw hH
  have ha := abs_pos.mpr logAlpha_ne_zero
  have hd : 0 < logDet := log_det_pos
  have hq : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  let W := w / (m * |logAlpha|)
  let N := 2 * (|logAlpha| + |logBeta|) * H / (m * logDet)
  have hW : 0 ≤ W := by unfold W; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  have hc := projection_count hr s (proj (logBeta / logAlpha) v - W) (v.2 - N)
    (2 * W) (2 * N) (by positivity) (by positivity)
    (fun u hu => mem_strip (unit_proj_bound hm (hw₁ u hu v hv)))
    (fun u hu => mem_strip (unit_second_bound hm (h₁ u hu v hv) (h₂ u hu v hv)))
  apply hc.trans
  have he₁ : 2 * W * (2 * r.den) = 4 / |logAlpha| * (r.den * w / m) := by
    unfold W
    ring
  have he₂ : 2 * N * 2 / r.den =
      8 * (|logAlpha| + |logBeta|) / logDet * (H / (m * r.den)) := by
    unfold N
    ring
  rw [he₁, he₂]
  unfold unitStripBound unitStripC
  rw [mul_assoc (1 + 4 / |logAlpha|), mul_comm (1 + 8 * (|logAlpha| + |logBeta|) / logDet),
    ← mul_assoc (1 + 4 / |logAlpha|), mul_assoc
      ((1 + 4 / |logAlpha|) * (1 + r.den * w / m))]
  exact mul_le_mul (strip_factor (by positivity) (by positivity))
    (strip_factor (by positivity) (by positivity)) (by positivity) (by positivity)

lemma unitStrip_count_diffs₂ {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {w H : ℝ}
    (hw : 0 ≤ w) (hH : 0 ≤ H)
    (hw₂ : ∀ u ∈ s, ∀ v ∈ s, |uLog₂ m u - uLog₂ m v| ≤ w)
    (h₂ : ∀ u ∈ s, ∀ v ∈ s, |uLog₂ m u - uLog₂ m v| ≤ 2 * H)
    (h₃ : ∀ u ∈ s, ∀ v ∈ s, |uLog₃ m u - uLog₃ m v| ≤ 2 * H) :
    (s.card : ℝ) ≤ unitStripBound m r.den w H := by
  rw [← Finset.card_image_of_injective s unitTurn_injective]
  apply unitStrip_count_diffs hr hm _ hw hH
  · simpa only [Finset.forall_mem_image, uLog₁_turn] using hw₂
  · simpa only [Finset.forall_mem_image, uLog₁_turn] using h₂
  · simpa only [Finset.forall_mem_image, uLog₂_turn] using h₃

private lemma strip_gap {x y a w : ℝ} (hx : x ∈ Set.Icc a (a + w))
    (hy : y ∈ Set.Icc a (a + w)) : |x - y| ≤ w := by
  obtain ⟨h₁,h₂⟩ := hx
  obtain ⟨h₃,h₄⟩ := hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem unitStrip_count₁ {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {a b w H : ℝ}
    (hw : 0 ≤ w) (hwH : w ≤ H)
    (h₁ : ∀ u ∈ s, uLog₁ m u ∈ Set.Icc a (a + w))
    (h₂ : ∀ u ∈ s, uLog₂ m u ∈ Set.Icc b (b + H)) :
    (s.card : ℝ) ≤ unitStripBound m r.den w H := by
  refine unitStrip_count_diffs hr hm s hw (hw.trans hwH) ?_ ?_ ?_
  · exact fun u hu v hv => strip_gap (h₁ u hu) (h₁ v hv)
  · exact fun u hu v hv => (strip_gap (h₁ u hu) (h₁ v hv)).trans (by linarith)
  · exact fun u hu v hv => (strip_gap (h₂ u hu) (h₂ v hv)).trans (by linarith)

theorem unitStrip_count₂ {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {a b w H : ℝ}
    (hw : 0 ≤ w) (hwH : w ≤ H)
    (h₁ : ∀ u ∈ s, uLog₁ m u ∈ Set.Icc a (a + H))
    (h₂ : ∀ u ∈ s, uLog₂ m u ∈ Set.Icc b (b + w)) :
    (s.card : ℝ) ≤ unitStripBound m r.den w H := by
  refine unitStrip_count_diffs₂ hr hm s hw (hw.trans hwH) ?_ ?_ ?_
  · exact fun u hu v hv => strip_gap (h₂ u hu) (h₂ v hv)
  · exact fun u hu v hv => (strip_gap (h₂ u hu) (h₂ v hv)).trans (by linarith)
  · intro u hu v hv
    rw [uLog₃_eq, uLog₃_eq]
    obtain ⟨a₁,a₂⟩ := abs_le.mp (strip_gap (h₁ u hu) (h₁ v hv))
    obtain ⟨b₁,b₂⟩ := abs_le.mp (strip_gap (h₂ u hu) (h₂ v hv))
    exact abs_le.mpr ⟨by linarith, by linarith⟩

open scoped Classical in
def unitNearPairs (m : ℕ) (s : Finset (ℤ × ℤ)) (w : ℝ) :=
  (s ×ˢ s).filter fun p => |uLog₁ m p.1 - uLog₁ m p.2| ≤ w

def unitNearDiffs (m : ℕ) (s : Finset (ℤ × ℤ)) (w : ℝ) :=
  (unitNearPairs m s w).image (fun p => p.1 - p.2)

open scoped Classical in
def unitNearRatios (m : ℕ) (s : Finset (ℤ × ℤ)) (w : ℝ) :=
  (unitNearDiffs m s w).image (unitScale m)

theorem mem_unitNearRatios {m : ℕ} {s : Finset (ℤ × ℤ)} {w : ℝ} {a : Oˣ} :
    a ∈ unitNearRatios m s w ↔
    ∃ u ∈ s, ∃ v ∈ s, |uLog₁ m u - uLog₁ m v| ≤ w ∧ unitScale m u / unitScale m v = a := by
  classical
  rw [unitNearRatios, unitNearDiffs, Finset.image_image]
  simp only [Finset.mem_image, unitNearPairs, Finset.mem_filter, Finset.mem_product,
    Function.comp_apply, unitScale_div]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hw⟩, ha⟩
    exact ⟨u, hu, v, hv, hw, ha⟩
  · rintro ⟨u, hu, v, hv, hw, ha⟩
    exact ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hw⟩, ha⟩

/-- Count distinct ratios, without charging for the number of pairs that
produce the same ratio. The diagonal ratio is allowed. -/
theorem unitNearRatios_count {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {w H : ℝ}
    (hw : 0 ≤ w) (hwH : w ≤ H)
    (h₂ : ∀ u ∈ s, ∀ v ∈ s, |uLog₂ m u - uLog₂ m v| ≤ H) :
    ((unitNearRatios m s w).card : ℝ) ≤ unitStripBound m r.den (2 * w) (2 * H) := by
  classical
  rw [unitNearRatios, Finset.card_image_of_injective _ (unitScale_injective hm)]
  apply unitStrip_count₁ (a := -w) (b := -H) hr hm _ (by positivity) (by linarith)
  · intro x hx
    obtain ⟨⟨u,v⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    have h : |uLog₁ m u - uLog₁ m v| ≤ w := (Finset.mem_filter.mp hp).2
    rw [uLog₁_sub]
    obtain ⟨hl, hu⟩ := abs_le.mp h
    exact ⟨hl, by linarith⟩
  · intro x hx
    obtain ⟨⟨u,v⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    rw [uLog₂_sub]
    obtain ⟨hl, hh⟩ := abs_le.mp (h₂ u hu v hv)
    exact ⟨hl, by linarith⟩

lemma unitStripBound_dense {m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    {w H : ℝ} (hw : (m : ℝ) ≤ q * w) (hH : (m : ℝ) * q ≤ H) :
    unitStripBound m q w H ≤ 4 * unitStripC * w * H / (m : ℝ) ^ 2 := by
  have hc := unitStripC_pos
  have hw' : 1 ≤ q * w / m := (one_le_div (by positivity)).mpr hw
  have hH' : 1 ≤ H / (m * q) := (one_le_div (by positivity)).mpr hH
  unfold unitStripBound
  calc
    _ ≤ unitStripC * (2 * (q * w / m)) * (2 * (H / (m * q))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hc.le)
        (by linarith) (by linarith) (mul_nonneg hc.le (by linarith))
    _ = _ := by field_simp; ring

/-- Fixed width one, with one starting length for each lattice step.
The leading constant is the same at every step. -/
theorem unitStrip_long {m : ℕ} (hm : 0 < m) :
    ∃ H₀ : ℝ, ∀ H ≥ H₀, ∀ (s : Finset (ℤ × ℤ)) (a b : ℝ),
      ((∀ u ∈ s, uLog₁ m u ∈ Set.Icc a (a + 1)) ∧
       (∀ u ∈ s, uLog₂ m u ∈ Set.Icc b (b + H))) ∨
      ((∀ u ∈ s, uLog₁ m u ∈ Set.Icc a (a + H)) ∧
       (∀ u ∈ s, uLog₂ m u ∈ Set.Icc b (b + 1))) →
      (s.card : ℝ) ≤ 4 * unitStripC * H / (m : ℝ) ^ 2 := by
  obtain ⟨r, hq, hr⟩ := large_den logRatio_irrational m
  refine ⟨max 1 ((m : ℝ) * r.den), ?_⟩
  intro H hH s a b hs
  obtain ⟨h₀, h₁⟩ := max_le_iff.mp hH
  have h₂ : (m : ℝ) ≤ r.den * (1 : ℝ) := by rw [mul_one]; exact_mod_cast hq.le
  have ht := unitStripBound_dense hm r.pos h₂ h₁
  rw [mul_one] at ht
  apply le_trans _ ht
  rcases hs with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact unitStrip_count₁ hr hm s zero_le_one h₀ hA hB
  · exact unitStrip_count₂ hr hm s zero_le_one h₀ hA hB

/-- Multiplicative height measured at the three real places. -/
def cubicHeight (u : Oˣ) :=
  max ‖embedO (u : O)‖ (max ‖(embedO.comp periodRotate) (u : O)‖
    ‖((embedO.comp periodRotate).comp periodRotate) (u : O)‖)

lemma cubicHeight_mul (u v : Oˣ) :
    cubicHeight (u * v) ≤ cubicHeight u * cubicHeight v := by
  have h : ∀ (w : Oˣ), 0 ≤ cubicHeight w := by
    intro w
    exact (norm_nonneg _).trans (le_max_left _ _)
  unfold cubicHeight at *
  simp only [Units.val_mul, map_mul, norm_mul, max_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) (h u)
  · exact mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _) (h u)
  · exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _) (h u)

lemma cubicHeight_le {m : ℕ} {u : ℤ × ℤ} {H : ℝ} :
    cubicHeight (unitScale m u) ≤ Real.exp H ↔
      uLog₁ m u ≤ H ∧ uLog₂ m u ≤ H ∧ uLog₃ m u ≤ H := by
  have he (σ : O →+* ℂ) : ‖σ (unitScale m u : O)‖ ≤ Real.exp H ↔
      unitLog σ (unitScale m u) ≤ H :=
    (Real.log_le_iff_le_exp (norm_pos_iff.mpr ((unitScale m u).isUnit.map σ).ne_zero)).symm
  rw [cubicHeight, max_le_iff, max_le_iff, he, he, he]
  rfl

lemma cubicHeight_box {m : ℕ} {u : ℤ × ℤ} {H : ℝ}
    (hu : cubicHeight (unitScale m u) ≤ Real.exp H) :
    uLog₁ m u ∈ Set.Icc (-2 * H) H ∧ uLog₂ m u ∈ Set.Icc (-2 * H) H := by
  obtain ⟨h₁,h₂,h₃⟩ := cubicHeight_le.mp hu
  rw [uLog₃_eq] at h₃
  exact ⟨⟨by linarith, h₁⟩, ⟨by linarith, h₂⟩⟩

lemma cubicHeight_of_box (m : ℕ) (u : ℤ × ℤ) {V : ℝ}
    (hj : |(u.1 : ℝ)| ≤ V) (hn : |(u.2 : ℝ)| ≤ V) :
    cubicHeight (unitScale m u) ≤ Real.exp (2 * m * V * (|logAlpha| + |logBeta|)) := by
  have hV : 0 ≤ V := (abs_nonneg _).trans hj
  have h : |-logAlpha - logBeta| ≤ |logAlpha| + |logBeta| := by
    simpa only [abs_neg] using abs_sub (-logAlpha) logBeta
  have hp : 0 ≤ V * |logAlpha| := by positivity
  have hq : 0 ≤ V * |logBeta| := by positivity
  have hj' (x : ℝ) : (u.1 : ℝ) * x ≤ V * |x| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hj (abs_nonneg x)
  have hn' (x : ℝ) : (u.2 : ℝ) * x ≤ V * |x| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hn (abs_nonneg x)
  have hw := mul_le_mul_of_nonneg_left h hV
  rw [cubicHeight_le, uLog₁_eq, uLog₂_eq, uLog₃, unitScale, ← zpow_natCast,
    unitLog_zpow, Int.cast_natCast, unitPair_log₃]
  rw [show 2 * m * V * (|logAlpha| + |logBeta|) =
    (m : ℝ) * (2 * V * (|logAlpha| + |logBeta|)) by ring]
  refine ⟨mul_le_mul_of_nonneg_left ?_ (by positivity), mul_le_mul_of_nonneg_left ?_
    (by positivity), mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  · linarith only [hj' logAlpha, hn' logBeta, hp, hq]
  · linarith only [hj' logBeta, hn' (-logAlpha - logBeta), hw, hp]
  · linarith only [hj' (-logAlpha - logBeta), hn' logAlpha, hw, hq]

theorem unitNearRatios_of_height {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {w H : ℝ}
    (hw : 0 ≤ w) (hwH : w ≤ 3 * H)
    (hH : ∀ u ∈ s, cubicHeight (unitScale m u) ≤ Real.exp H) :
    ((unitNearRatios m s w).card : ℝ) ≤ unitStripBound m r.den (2 * w) (6 * H) := by
  rw [show 6 * H = 2 * (3 * H) by ring]
  apply unitNearRatios_count hr hm s hw hwH
  intro u hu v hv
  obtain ⟨hl, hh⟩ := (cubicHeight_box (hH u hu)).2
  obtain ⟨hl', hh'⟩ := (cubicHeight_box (hH v hv)).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def scaleLength (q : ℕ) := (q : ℝ) ^ ((50 : ℝ) / 49)

lemma scaleLength_ge {q : ℕ} (hq : 0 < q) : (q : ℝ) ≤ scaleLength q := by
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  exact Real.self_le_rpow_of_one_le hq' (by norm_num)

lemma scaleLength_div {q : ℕ} (hq : 0 < q) :
    scaleLength q / q = scaleLength q ^ ((1 : ℝ) / 50) := by
  have hq' : 0 < (q : ℝ) := by positivity
  unfold scaleLength
  rw [← Real.rpow_mul hq'.le, show (50 : ℝ) / 49 * (1 / 50) = 50 / 49 - 1 by norm_num,
    Real.rpow_sub hq', Real.rpow_one]

/-- At L = q^(50/49), width L^(-3) gives only O(L^(1/50)) distinct ratios.
The step m stays out of the constant. -/
theorem unitNearRatios_scale {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {C : ℝ} (hC : 1 ≤ C)
    (hH : ∀ u ∈ s, cubicHeight (unitScale m u) ≤ Real.exp (C * scaleLength r.den)) :
    ((unitNearRatios m s (1 / (scaleLength r.den) ^ 3)).card : ℝ) ≤
      3 * unitStripC * (1 + 6 * C) * (scaleLength r.den) ^ ((1 : ℝ) / 50) := by
  let L := scaleLength r.den
  have hq : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  have hq₁ : 1 ≤ (r.den : ℝ) := by exact_mod_cast r.pos
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hL : (r.den : ℝ) ≤ L := scaleLength_ge r.pos
  have hL₁ := hq₁.trans hL
  have hL₀ := hq.trans_le hL
  have hC₀ : 0 < C := by linarith
  have h₃ : L ≤ L ^ 3 := by simpa using pow_le_pow_right₀ hL₁ (show 1 ≤ 3 by decide)
  have hw : 1 / L ^ 3 ≤ 3 * (C * L) := by
    have hc := mul_le_mul_of_nonneg_right hC hL₀.le
    have hd := (div_le_one (by positivity : 0 < L ^ 3)).mpr (hL₁.trans h₃)
    linarith
  apply le_trans (unitNearRatios_of_height hr hm s (by positivity) hw hH)
  have ha : 1 + r.den * (2 * (1 / L ^ 3)) / m ≤ (3 : ℝ) := by
    have hb : (r.den : ℝ) * (1 / L ^ 3) ≤ 1 := by
      rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
      exact hL.trans h₃
    have ht : (r.den : ℝ) * (2 * (1 / L ^ 3)) / m ≤ 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hb : 1 + 6 * (C * L) / (m * r.den) ≤ (1 + 6 * C) * (L / r.den) := by
    have ht : 6 * (C * L) / (m * r.den) ≤ 6 * (C * L) / r.den := by
      apply div_le_div_of_nonneg_left (by positivity) hq
      simpa using mul_le_mul_of_nonneg_right hm₁ hq.le
    have h₁ := (one_le_div hq).mpr hL
    calc
      _ ≤ L / r.den + 6 * (C * L) / r.den := add_le_add h₁ ht
      _ = _ := by ring
  rw [← scaleLength_div r.pos, unitStripBound, mul_comm 3 unitStripC,
    mul_assoc (unitStripC * 3)]
  have hpos := unitStripC_pos
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha hpos.le) hb
    (by positivity) (by positivity)

end
end Seven
end

