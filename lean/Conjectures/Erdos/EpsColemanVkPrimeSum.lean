import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

-- The twisted prime-sum bounds in namespace CvkAux are adapted from the verified library module
-- Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk4G3 (private lemmas made local).
namespace CvkAux
noncomputable section
abbrev GRH : Prop := DirichletLZerosOnLine
def primePoly (f : ℕ → ℂ) (y y' t : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Ioc ⌊y⌋₊ ⌊y'⌋₊).filter Nat.Prime, f p * (p : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
end
end CvkAux

namespace CvkAux
noncomputable section
open Real Finset
open Filter Topology MeasureTheory

/-! Block `blk4_g3`.  The contour argument of `Goldbach.uniform_smoothed_dirichlet_estimate`
(module `GrhProgressionError`) is repeated with the Mellin kernel shifted by `-iτ`, which is the
Mellin transform of the cutoff twisted by `n^(-iτ)`.  The zero buckets are centred at height `τ`
and the logarithmic factor becomes `log(2 q (2 + |τ|) x)`.  Then the cutoff is removed, prime
powers are discarded (Chebyshev `ψ - θ`), and Abel summation over `(y, y']` gives the bound. -/

/-- The von Mangoldt coefficient twisted by `χ(n) n^(-iτ)`. -/
def blk4_coef {q : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) : ℂ :=
  GoldbachSmoothing.twistedCoefficient χ n * (n : ℂ) ^ (-((τ : ℂ) * Complex.I))

theorem blk4_coef_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    blk4_coef χ τ 0 = 0 := by
  simp [blk4_coef, GoldbachSmoothing.twistedCoefficient_zero]

theorem blk4_norm_twist {n : ℕ} (hn : 0 < n) (τ : ℝ) :
    ‖(n : ℂ) ^ (-((τ : ℂ) * Complex.I))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp

theorem blk4_norm_coef_le {q : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) :
    ‖blk4_coef χ τ n‖ ≤ ArithmeticFunction.vonMangoldt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [blk4_coef_zero, norm_zero]
    exact ArithmeticFunction.vonMangoldt_nonneg
  rw [blk4_coef, norm_mul, blk4_norm_twist hn, mul_one]
  change ‖χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc _ ≤ 1 * ArithmeticFunction.vonMangoldt n :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := one_mul _

theorem blk4_term_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (blk4_coef χ τ) s n =
      LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (s + (τ : ℂ) * Complex.I) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [LSeries.term_zero]
  have hn0 : n ≠ 0 := hn.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, blk4_coef,
    Complex.cpow_add _ _ hnC, Complex.cpow_neg]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem blk4_LSeries_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (blk4_coef χ τ) s =
      -logDeriv (DirichletCharacter.LFunction χ) (s + (τ : ℂ) * Complex.I) := by
  have he : LSeries (blk4_coef χ τ) s =
      LSeries (GoldbachSmoothing.twistedCoefficient χ) (s + (τ : ℂ) * Complex.I) := by
    simp only [LSeries, blk4_term_eq]
  rw [he]
  exact GoldbachSmoothing.LSeries_twistedCoefficient_eq χ (by simpa using hs)

theorem blk4_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    Summable fun n => ‖LSeries.term (blk4_coef χ τ) ((2 : ℝ) : ℂ) n‖ := by
  have h : LSeriesSummable (GoldbachSmoothing.twistedCoefficient χ)
      (((2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) :=
    χ.LSeriesSummable_twist_vonMangoldt (by norm_num)
  refine summable_norm_iff.mpr ?_
  have he : LSeries.term (blk4_coef χ τ) ((2 : ℝ) : ℂ) =
      LSeries.term (GoldbachSmoothing.twistedCoefficient χ)
        (((2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) :=
    funext (blk4_term_eq χ τ _)
  rw [he]
  exact h

/-- Mellin inversion for the twisted cutoff sum, written with the shifted kernel. -/
theorem blk4_vertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ)
    {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    (∑' n, blk4_coef χ τ n * GoldbachSmoothing.cutoff x h n) =
        (1 / (2 * Real.pi)) • (∫ t : ℝ,
          (-logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * Complex.I)) *
            GoldbachSmoothing.kernel x h (2 + (t : ℂ) * Complex.I - (τ : ℂ) * Complex.I)) ∧
      Integrable (fun t : ℝ =>
          (-logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * Complex.I)) *
            GoldbachSmoothing.kernel x h (2 + (t : ℂ) * Complex.I - (τ : ℂ) * Complex.I)) := by
  have hAbs := blk4_summable χ τ
  have hshift (t : ℝ) : LSeries (blk4_coef χ τ) (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      GoldbachSmoothing.kernel x h (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        (-logDeriv (DirichletCharacter.LFunction χ) (2 + ((t + τ : ℝ) : ℂ) * Complex.I)) *
          GoldbachSmoothing.kernel x h
            (2 + ((t + τ : ℝ) : ℂ) * Complex.I - (τ : ℂ) * Complex.I) := by
    rw [blk4_LSeries_eq χ τ (s := ((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) (by norm_num)]
    have e1 : ((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (τ : ℂ) * Complex.I =
        2 + ((t + τ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have e2 : ((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I =
        2 + ((t + τ : ℝ) : ℂ) * Complex.I - (τ : ℂ) * Complex.I := by push_cast; ring
    rw [e1, e2]
  have hInv := GoldbachSmoothing.cutoff_tsum_eq_vertical (blk4_coef χ τ) (blk4_coef_zero χ τ)
    hx hh (σ := 2) (by norm_num) hAbs
  have hInt := GoldbachSmoothing.integrable_LSeries_mul_kernel (blk4_coef χ τ) hx hh
    (σ := 2) (by norm_num) hAbs
  simp only [hshift] at hInv hInt
  constructor
  · rw [hInv, integral_add_right_eq_self (fun t : ℝ =>
      (-logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * Complex.I)) *
        GoldbachSmoothing.kernel x h (2 + (t : ℂ) * Complex.I - (τ : ℂ) * Complex.I)) τ]
  · have := hInt.comp_sub_right τ
    simpa only [sub_add_cancel] using this

/-- The zero sum with the shifted kernel: zero buckets centred at height `τ`. -/
theorem blk4_zero_sum (hGRH : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ x : ℝ)
      (S : Finset ℂ), 2 ≤ x →
      (∀ ρ ∈ S, 0 < ρ.re ∧ Goldbach.regularizedL χ ρ = 0) →
      ‖∑ ρ ∈ S, (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℂ) *
          GoldbachSmoothing.kernel x (Real.sqrt x) (ρ - (τ : ℂ) * Complex.I)‖ ≤
        D * Real.sqrt x * Real.log (2 * ((q : ℝ) * (2 + |τ|)) * x) ^ 2 := by
  classical
  obtain ⟨K, hK, hCount⟩ := Goldbach.uniform_dirichlet_zero_slice hGRH
  refine ⟨512 * K, by positivity, ?_⟩
  intro q _ χ τ x S hx hS
  let F := Goldbach.regularizedL χ
  let m (z : ℂ) : ℝ := analyticOrderNatAt F z
  let Q : ℝ := (q : ℝ) * (2 + |τ|)
  have hm (z : ℂ) : 0 ≤ m z := by dsimp [m]; positivity
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith [abs_nonneg τ]
  have hLine : ∀ ρ ∈ S, ρ.re = 1 / 2 := fun ρ hρ =>
    Goldbach.regularizedL_zero_line χ hGRH (hS ρ hρ).1 (hS ρ hρ).2
  have hCount' (t : ℝ) :
      (∑ ρ ∈ S.filter (fun ρ => ρ ∈ Goldbach.criticalZeroSlice F t), m ρ) ≤
        K * Real.log (2 * (q : ℝ) * (2 + |t|)) := by
    obtain ⟨hfin, hbound⟩ := hCount q χ t
    let zeros := hfin.toFinset
    have hSub : S.filter (fun ρ => ρ ∈ Goldbach.criticalZeroSlice F t) ⊆ zeros := by
      intro ρ hρ
      exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp hρ).2
    have hSupp : Function.support ((Goldbach.criticalZeroSlice F t).indicator m) ⊆
        (zeros : Set ℂ) := by
      intro ρ hρ
      apply hfin.mem_toFinset.mpr
      by_contra hn
      exact hρ (Set.indicator_of_notMem hn _)
    have hEq : (∑ᶠ ρ : ℂ, (Goldbach.criticalZeroSlice F t).indicator m ρ) =
        ∑ ρ ∈ zeros, m ρ := by
      rw [finsum_eq_sum_of_support_subset _ hSupp]
      exact Finset.sum_congr rfl fun ρ hρ => Set.indicator_of_mem (hfin.mem_toFinset.mp hρ) _
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun ρ _ _ => hm ρ)).trans
      (hEq.symm.le.trans hbound)
  let e : ℂ ↪ ℂ := ⟨fun ρ => ρ - (τ : ℂ) * Complex.I, sub_left_injective⟩
  let S' := S.map e
  let m' (s : ℂ) : ℝ := m (s + (τ : ℂ) * Complex.I)
  have hre' : ∀ s ∈ S', s.re = 1 / 2 := by
    intro s hs
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_map.mp hs
    have := hLine ρ hρ
    simp [e, this]
  have hBucket (k : ℕ) : (∑ s ∈ S'.filter (fun s => Nat.floor |s.im| = k), m' s) ≤
      (2 * K) * Real.log (2 * Q * ((k : ℝ) + 2)) := by
    let t : ℝ := (k : ℝ) + 1 / 2
    have ht : 0 ≤ t := by positivity
    have hEq : (∑ s ∈ S'.filter (fun s => Nat.floor |s.im| = k), m' s) =
        ∑ ρ ∈ S.filter (fun ρ => Nat.floor |ρ.im - τ| = k), m ρ := by
      rw [Finset.sum_filter, Finset.sum_map, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      simp [e, m']
    rw [hEq]
    have hincl (ρ : ℂ) (hρ : ρ ∈ S) (hk : Nat.floor |ρ.im - τ| = k) :
        ρ ∈ Goldbach.criticalZeroSlice F (τ + t) ∨
          ρ ∈ Goldbach.criticalZeroSlice F (τ - t) := by
      have hlo := Nat.floor_le (abs_nonneg (ρ.im - τ))
      have hhi := Nat.lt_floor_add_one |ρ.im - τ|
      rw [hk] at hlo hhi
      have hre := hLine ρ hρ
      have hpos := (hS ρ hρ).1
      have hlt : ρ.re < 1 := by linarith
      have hz := (hS ρ hρ).2
      by_cases hsign : 0 ≤ ρ.im - τ
      · left
        rw [abs_of_nonneg hsign] at hlo hhi
        exact ⟨hpos, hlt, abs_le.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, hz⟩
      · right
        rw [abs_of_neg (lt_of_not_ge hsign)] at hlo hhi
        exact ⟨hpos, hlt, abs_le.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, hz⟩
    have hsplit : (∑ ρ ∈ S.filter (fun ρ => Nat.floor |ρ.im - τ| = k), m ρ) ≤
        (∑ ρ ∈ S.filter (fun ρ => ρ ∈ Goldbach.criticalZeroSlice F (τ + t)), m ρ) +
        (∑ ρ ∈ S.filter (fun ρ => ρ ∈ Goldbach.criticalZeroSlice F (τ - t)), m ρ) := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have hnneg (p : Prop) [Decidable p] : 0 ≤ (if p then m ρ else 0) := by
        split
        · exact hm ρ
        · exact le_rfl
      by_cases hk : Nat.floor |ρ.im - τ| = k
      · rcases hincl ρ hρ hk with hp | hn
        · simp only [hk, ite_true, hp]
          exact le_add_of_nonneg_right (hnneg _)
        · simp only [hk, ite_true, hn]
          exact le_add_of_nonneg_left (hnneg _)
      · simp only [hk, ite_false]
        exact add_nonneg (hnneg _) (hnneg _)
    have hlog (u : ℝ) (hu : |u| ≤ |τ| + t) :
        Real.log (2 * (q : ℝ) * (2 + |u|)) ≤ Real.log (2 * Q * ((k : ℝ) + 2)) := by
      apply Real.log_le_log (by positivity)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : 2 + |u| ≤ (2 + |τ|) * ((k : ℝ) + 2) := by
        dsimp [t] at hu
        nlinarith [abs_nonneg τ, mul_nonneg (abs_nonneg τ) hk0]
      calc 2 * (q : ℝ) * (2 + |u|) ≤ 2 * (q : ℝ) * ((2 + |τ|) * ((k : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * Q * ((k : ℝ) + 2) := by dsimp [Q]; ring
    have h1 := hlog (τ + t) (abs_le.mpr
      ⟨by linarith [neg_abs_le τ], by linarith [le_abs_self τ]⟩)
    have h2 := hlog (τ - t) (abs_le.mpr
      ⟨by linarith [neg_abs_le τ], by linarith [le_abs_self τ]⟩)
    calc _ ≤ _ := hsplit
      _ ≤ K * Real.log (2 * (q : ℝ) * (2 + |τ + t|)) +
          K * Real.log (2 * (q : ℝ) * (2 + |τ - t|)) := add_le_add (hCount' _) (hCount' _)
      _ ≤ K * Real.log (2 * Q * ((k : ℝ) + 2)) + K * Real.log (2 * Q * ((k : ℝ) + 2)) := by
          exact add_le_add (mul_le_mul_of_nonneg_left h1 hK.le) (mul_le_mul_of_nonneg_left h2 hK.le)
      _ = _ := by ring
  have hmain := Goldbach.smoothed_zero_sum_le hQ hx (by positivity) S' m'
    (fun s _ => hm _) hre' hBucket
  calc _ ≤ ∑ ρ ∈ S, ‖(analyticOrderNatAt F ρ : ℂ) *
          GoldbachSmoothing.kernel x (Real.sqrt x) (ρ - (τ : ℂ) * Complex.I)‖ :=
        norm_sum_le _ _
    _ = ∑ s ∈ S', m' s * ‖GoldbachSmoothing.kernel x (Real.sqrt x) s‖ := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        simp [m', m, e]
    _ ≤ 256 * (2 * K) * Real.sqrt x * Real.log (2 * Q * x) ^ 2 := hmain
    _ = _ := by dsimp [Q]; ring

/-- The smoothed prime sum twisted by `χ(n) n^(-iτ)`, with its principal pole term separated. -/
theorem blk4_twisted_estimate (hGRH : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ), 2 ≤ X →
      ‖(∑' n, blk4_coef χ τ n * GoldbachSmoothing.cutoff (X : ℝ) (Real.sqrt X) n) -
        Goldbach.principalFlag χ *
          GoldbachSmoothing.kernel (X : ℝ) (Real.sqrt X) (1 - (τ : ℂ) * Complex.I)‖ ≤
        D * Real.sqrt (X : ℝ) * Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (X : ℝ)) ^ 2 := by
  classical
  obtain ⟨A, B, hA, hB, hBounds⟩ :=
    Goldbach.dirichlet_contour_bounds hGRH Goldbach.uniform_dirichlet_log_control
  obtain ⟨L, hL, hVertical⟩ := GoldbachSmoothing.norm_left_vertical_integral_le
  obtain ⟨Z, hZ, hResidues⟩ := blk4_zero_sum hGRH
  let c : ℝ := 1 / (2 * Real.pi)
  refine ⟨c * (L * A) + Z, by dsimp [c]; positivity, ?_⟩
  intro q _ χ τ X hX
  let x : ℝ := X
  let h : ℝ := Real.sqrt x
  let Q : ℝ := (q : ℝ) * (2 + |τ|)
  let K : ℂ → ℂ := fun z => GoldbachSmoothing.kernel x h (z - (τ : ℂ) * Complex.I)
  let F := Goldbach.regularizedL χ
  let δ := Goldbach.principalFlag χ
  let G (z : ℂ) : ℂ := Goldbach.contourLog χ z * K z
  let right (t : ℝ) : ℂ :=
    (-logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * Complex.I)) *
      K (2 + (t : ℂ) * Complex.I)
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx0 : 0 < x := by linarith
  have hh : 0 < h := Real.sqrt_pos.2 hx0
  have hq : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hQ : 1 ≤ Q := by
    dsimp [Q]; nlinarith [abs_nonneg τ]
  have hlogShift (u : ℝ) : Goldbach.logHeight q u ≤ Real.log (2 * Q * (2 + |u - τ|)) := by
    unfold Goldbach.logHeight
    have h1 : |u| ≤ |u - τ| + |τ| := abs_le.mpr
      ⟨by linarith [neg_abs_le (u - τ), neg_abs_le τ],
        by linarith [le_abs_self (u - τ), le_abs_self τ]⟩
    have h2 : 2 + |u| ≤ (2 + |τ|) * (2 + |u - τ|) := by
      nlinarith [abs_nonneg τ, abs_nonneg (u - τ), mul_nonneg (abs_nonneg τ) (abs_nonneg (u - τ))]
    have h3 : 2 * (q : ℝ) * (2 + |u|) ≤ 2 * Q * (2 + |u - τ|) := by
      calc 2 * (q : ℝ) * (2 + |u|) ≤ 2 * (q : ℝ) * ((2 + |τ|) * (2 + |u - τ|)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * Q * (2 + |u - τ|) := by dsimp [Q]; ring
    exact Real.log_le_log (by positivity) h3
  obtain ⟨hbLeft, hbGood⟩ := hBounds q χ
  let good (u : ℝ) : Prop :=
    (∀ ρ : ℂ, 0 < ρ.re → F ρ = 0 → ρ.im ≠ u) ∧
      ∀ σ ∈ Set.Icc (9 / 20 : ℝ) 2,
        ‖Goldbach.contourLog χ ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          B * Goldbach.logHeight q u ^ 2
  obtain ⟨lo, up, _, hSign, hGood, hLoLimit, hUpLimit, hLoAbs, hUpAbs⟩ :=
    Goldbach.exists_height_sequences good hbGood
  choose S hZeros hInside hReal using
    fun n : ℕ => Goldbach.exists_regularizedL_contourZeros χ hGRH (lo n) (up n)
      (hGood n).1.1 (hGood n).2.1
  let zeros (n : ℕ) : ℂ := ∑ ρ ∈ S n, (analyticOrderNatAt F ρ : ℂ) * K ρ
  let leftInt (n : ℕ) :=
    ∫ t : ℝ in lo n..up n, G (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  let horizontal (u : ℝ) :=
    ∫ σ : ℝ in (9 / 20 : ℝ)..2, G ((σ : ℂ) + (u : ℂ) * Complex.I)
  let err (n : ℕ) := Complex.I * (horizontal (lo n) - horizontal (up n))
  have hRight (t : ℝ) : G (2 + (t : ℂ) * Complex.I) = right t := by
    let s : ℂ := 2 + (t : ℂ) * Complex.I
    have hsr : s.re = 2 := by simp [s]
    have hne : s ≠ 1 := by
      intro hs
      have e := congrArg Complex.re hs
      rw [hsr, Complex.one_re] at e
      norm_num at e
    have hLne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne)
      (by rw [hsr]; norm_num)
    change (-logDeriv F s + δ / (s - 1)) * K s =
      (-logDeriv (DirichletCharacter.LFunction χ) s) * K s
    rw [Goldbach.logDeriv_regularizedL_eq χ hne hLne]
    ring
  have hRint : Integrable right := (blk4_vertical χ τ hx0 hh).2
  have hLeftBound (n : ℕ) : ‖leftInt n‖ ≤ L * A * Real.sqrt x * Real.log (2 * Q * x) ^ 2 := by
    let g : ℝ → ℂ := fun s =>
      Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + ((s + τ : ℝ) : ℂ) * Complex.I)
    have hgc : Continuous g :=
      (Goldbach.contourLog_continuous_left χ hGRH).comp (continuous_id.add continuous_const)
    have hgb (s : ℝ) : ‖g s‖ ≤ A * Real.log (2 * Q * (2 + |s|)) := by
      have h1 := hbLeft (s + τ)
      have h2 := hlogShift (s + τ)
      rw [add_sub_cancel_right] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hA.le)
    have hsub : leftInt n = ∫ s : ℝ in (lo n - τ)..(up n - τ),
        g s * GoldbachSmoothing.kernel x (Real.sqrt x)
          (((9 / 20 : ℝ) : ℂ) + (s : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_comp_sub_right (fun s => g s *
        GoldbachSmoothing.kernel x (Real.sqrt x) (((9 / 20 : ℝ) : ℂ) + (s : ℂ) * Complex.I)) τ]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have e1 : ((t - τ + τ : ℝ) : ℂ) = (t : ℂ) := by rw [sub_add_cancel]
      have e2 : ((9 / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I - (τ : ℂ) * Complex.I =
          ((9 / 20 : ℝ) : ℂ) + ((t - τ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      dsimp only [G, K, g, h]
      rw [e1, e2]
    rw [hsub]
    exact hVertical g x Q A _ _ hx hQ hA.le hgc hgb
  have hZeroBound (n : ℕ) : ‖zeros n‖ ≤ Z * Real.sqrt x * Real.log (2 * Q * x) ^ 2 :=
    hResidues q χ τ x (S n) hx (hReal n)
  have hHoriz (u : ℕ → ℝ) (hu : Tendsto (fun n => |u n|) atTop atTop)
      (hgood : ∀ n, ∀ σ ∈ Set.Icc (9 / 20 : ℝ) 2,
        ‖Goldbach.contourLog χ ((σ : ℂ) + (u n : ℂ) * Complex.I)‖ ≤
          B * Goldbach.logHeight q (u n) ^ 2) :
      Tendsto (fun n => horizontal (u n)) atTop (𝓝 0) := by
    have hu' : Tendsto (fun n => |u n - τ|) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) (tendsto_atTop_add_const_right _ (-|τ|) hu)
      have : |u n| ≤ |u n - τ| + |τ| := abs_le.mpr
        ⟨by linarith [neg_abs_le (u n - τ), neg_abs_le τ],
          by linarith [le_abs_self (u n - τ), le_abs_self τ]⟩
      linarith
    have hbound : ∀ᶠ n in atTop, ∀ σ ∈ Set.Icc (9 / 20 : ℝ) 2,
        ‖Goldbach.contourLog χ ((σ : ℂ) + ((u n - τ : ℝ) : ℂ) * Complex.I +
          (τ : ℂ) * Complex.I)‖ ≤ B * Real.log (2 * Q * (2 + |u n - τ|)) ^ 2 := by
      refine Eventually.of_forall fun n σ hσ => ?_
      have e1 : (σ : ℂ) + ((u n - τ : ℝ) : ℂ) * Complex.I + (τ : ℂ) * Complex.I =
          (σ : ℂ) + (u n : ℂ) * Complex.I := by push_cast; ring
      rw [e1]
      refine (hgood n σ hσ).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
      exact pow_le_pow_left₀ (zero_le_one.trans (Goldbach.logHeight_ge_one q (u n)))
        (hlogShift (u n)) 2
    have key := Goldbach.tendsto_horizontal_kernel_integral_zero (a := 9 / 20) hx hh
      (by norm_num) hQ hB.le
      (fun z => Goldbach.contourLog χ (z + (τ : ℂ) * Complex.I)) (fun n => u n - τ) hu' hbound
    have hfun : ∀ n : ℕ, (∫ σ : ℝ in (9 / 20 : ℝ)..2,
        Goldbach.contourLog χ ((σ : ℂ) + ((u n - τ : ℝ) : ℂ) * Complex.I + (τ : ℂ) * Complex.I) *
          GoldbachSmoothing.kernel x h ((σ : ℂ) + ((u n - τ : ℝ) : ℂ) * Complex.I)) =
        horizontal (u n) := by
      intro n
      refine intervalIntegral.integral_congr fun σ _ => ?_
      have e1 : (σ : ℂ) + ((u n - τ : ℝ) : ℂ) * Complex.I + (τ : ℂ) * Complex.I =
          (σ : ℂ) + (u n : ℂ) * Complex.I := by push_cast; ring
      have e2 : (σ : ℂ) + ((u n - τ : ℝ) : ℂ) * Complex.I =
          (σ : ℂ) + (u n : ℂ) * Complex.I - (τ : ℂ) * Complex.I := by push_cast; ring
      dsimp only [G, K]
      rw [e1, e2]
    exact Filter.Tendsto.congr hfun key
  have hHorizLo : Tendsto (fun n => horizontal (lo n)) atTop (𝓝 0) :=
    hHoriz lo hLoAbs fun n => (hGood n).1.2
  have hHorizUp : Tendsto (fun n => horizontal (up n)) atTop (𝓝 0) :=
    hHoriz up hUpAbs fun n => (hGood n).2.2
  have hErr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, sub_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => Complex.I) atTop (𝓝 Complex.I)).mul
        (hHorizLo.sub hHorizUp)
  have hRect (n : ℕ) : (∫ t : ℝ in lo n..up n, right t) =
      leftInt n + (2 * Real.pi) • (δ * K 1 - zeros n) + err n := by
    have hFanalytic : AnalyticOnNhd ℂ F (Set.Icc (9 / 20 : ℝ) 2 ×ℂ Set.Icc (lo n) (up n)) :=
      (Goldbach.analytic_regularizedL χ).mono (Set.subset_univ _)
    have hKanalytic : AnalyticOnNhd ℂ K (Set.Icc (9 / 20 : ℝ) 2 ×ℂ Set.Icc (lo n) (up n)) := by
      intro z hz
      have hzre : 0 < (z - (τ : ℂ) * Complex.I).re := by
        have hre : (z - (τ : ℂ) * Complex.I).re = z.re := by simp
        rw [hre]
        exact (by norm_num : (0 : ℝ) < 9 / 20).trans_le hz.1.1
      exact (GoldbachSmoothing.kernel_analytic hx0 hh _ hzre).comp
        (by fun_prop : AnalyticAt ℂ (fun w : ℂ => w - (τ : ℂ) * Complex.I) z)
    have hr := Goldbach.rectBoundaryIntegral_neg_logDeriv_add_pole_mul F K (S n) δ
      (by norm_num) (by norm_num) (hSign n).1 (hSign n).2 hFanalytic hKanalytic
      (fun z hz => ⟨fun h => (hZeros n z).2 ⟨hz, h⟩, fun h => ((hZeros n z).1 h).2⟩)
      (fun z hz => ⟨(hInside n z hz).1.1, (hInside n z hz).1.2,
        (hInside n z hz).2.1, (hInside n z hz).2.2⟩)
      (fun z _ => Goldbach.regularizedL_analyticOrder_ne_top χ z)
      (Goldbach.regularizedL_ne_zero_at_one χ)
    have hr' := Goldbach.right_vertical_integral_of_rect hr
    change (∫ t : ℝ in lo n..up n, G (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) = _ at hr'
    have hIntegral : (∫ t : ℝ in lo n..up n, G (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t : ℝ in lo n..up n, right t := by
      simp only [Complex.ofReal_ofNat, hRight]
    rw [hIntegral] at hr'
    simpa only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, leftInt,
      horizontal, err, zeros, G, Goldbach.contourLog] using hr'
  have hf := Goldbach.vertical_contour_error_le hRint hLoLimit hUpLimit hErr
    (Eventually.of_forall hRect) (Eventually.of_forall hLeftBound)
    (Eventually.of_forall hZeroBound)
  rw [(blk4_vertical χ τ hx0 hh).1]
  change ‖c • (∫ t : ℝ, right t) - δ * K 1‖ ≤ _
  exact hf.trans_eq (by dsimp [c, x, Q]; ring)

theorem blk4_one_le_log {z : ℝ} (hz : 3 ≤ z) : 1 ≤ Real.log z := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

/-- Removing the cutoff: the sharp twisted sum `Σ_{n ≤ X} Λ(n) χ(n) n^(-iτ)`. -/
theorem blk4_psi_bound (hGRH : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ),
      2 ≤ X → 1 ≤ |τ| →
      ‖∑ n ∈ Finset.range (X + 1), blk4_coef χ τ n‖ ≤
        2 * (X : ℝ) / |τ| +
          D * Real.sqrt (X : ℝ) * Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (X : ℝ)) ^ 2 := by
  obtain ⟨D, hD, hEst⟩ := blk4_twisted_estimate hGRH
  refine ⟨D + 1, by linarith, ?_⟩
  intro q _ χ τ X hX hτ
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hτ0 : 0 < |τ| := by linarith
  have hsq : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.2 hX0
  have hsqle : Real.sqrt (X : ℝ) ≤ X := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith
  have hArg : 2 * (X : ℝ) ≤ 2 * ((q : ℝ) * (2 + |τ|)) * (X : ℝ) := by
    have : (1 : ℝ) ≤ (q : ℝ) * (2 + |τ|) := by nlinarith [abs_nonneg τ]
    nlinarith
  have hL1 : 1 ≤ Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (X : ℝ)) :=
    blk4_one_le_log (by linarith)
  have hlog2X : Real.log (2 * (X : ℝ)) ≤ Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (X : ℝ)) ^ 2 := by
    have h1 := Real.log_le_log (by linarith) hArg
    nlinarith
  have ha : ∀ n : ℕ, (n : ℝ) ≤ (X : ℝ) + Real.sqrt X →
      ‖blk4_coef χ τ n‖ ≤ Real.log (2 * (X : ℝ)) := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · rw [blk4_coef_zero, norm_zero]
      exact Real.log_nonneg (by linarith)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    calc _ ≤ ArithmeticFunction.vonMangoldt n := blk4_norm_coef_le χ τ n
      _ ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ _ := Real.log_le_log hnR (by linarith)
  have hsharp := GoldbachSmoothing.norm_cutoff_sub_sharp (blk4_coef χ τ) X hsq
    (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * X)) ha
  have hest := hEst q χ τ X hX
  have hker : ‖GoldbachSmoothing.kernel (X : ℝ) (Real.sqrt X) (1 - (τ : ℂ) * Complex.I)‖ ≤
      2 * X / |τ| := by
    have hre : (1 - (τ : ℂ) * Complex.I).re = 1 := by simp
    have hnorm : |τ| ≤ ‖(1 : ℂ) - (τ : ℂ) * Complex.I‖ := by
      have := Complex.abs_im_le_norm ((1 : ℂ) - (τ : ℂ) * Complex.I)
      simpa using this
    have hk := GoldbachSmoothing.norm_kernel_le hX0 hsq (s := 1 - (τ : ℂ) * Complex.I)
      (by rw [hre]; norm_num)
    rw [hre, Real.rpow_one] at hk
    calc _ ≤ ((X : ℝ) + Real.sqrt X) / ‖(1 : ℂ) - (τ : ℂ) * Complex.I‖ := hk
      _ ≤ ((X : ℝ) + Real.sqrt X) / |τ| :=
          div_le_div_of_nonneg_left (by positivity) hτ0 hnorm
      _ ≤ 2 * X / |τ| := div_le_div_of_nonneg_right (by linarith) hτ0.le
  have hflag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hδK : ‖Goldbach.principalFlag χ *
      GoldbachSmoothing.kernel (X : ℝ) (Real.sqrt X) (1 - (τ : ℂ) * Complex.I)‖ ≤
        2 * X / |τ| := by
    rw [norm_mul]
    calc _ ≤ 1 * (2 * X / |τ|) := mul_le_mul hflag hker (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have htri (A S M : ℂ) : ‖S‖ ≤ ‖A - S‖ + ‖A - M‖ + ‖M‖ := by
    calc ‖S‖ = ‖-(A - S) + (A - M) + M‖ := by congr 1; ring
      _ ≤ ‖-(A - S) + (A - M)‖ + ‖M‖ := norm_add_le _ _
      _ ≤ ‖-(A - S)‖ + ‖A - M‖ + ‖M‖ := by gcongr; exact norm_add_le _ _
      _ = _ := by rw [norm_neg]
  have h3 := htri
    (∑' n, blk4_coef χ τ n * GoldbachSmoothing.cutoff (X : ℝ) (Real.sqrt X) n)
    (∑ n ∈ Finset.range (X + 1), blk4_coef χ τ n)
    (Goldbach.principalFlag χ *
      GoldbachSmoothing.kernel (X : ℝ) (Real.sqrt X) (1 - (τ : ℂ) * Complex.I))
  have hsqL := mul_le_mul_of_nonneg_left hlog2X hsq.le
  linarith [h3, hsharp, hest, hδK, hsqL]

/-- The prime part `θ`: coefficient `χ(p) log p p^(-iτ)` on primes. -/
def blk4_th {q : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) : ℂ :=
  if n.Prime then (Real.log n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-((τ : ℂ) * Complex.I)) else 0

theorem blk4_coef_split {q : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) :
    blk4_coef χ τ n = blk4_th χ τ n + (if n.Prime then 0 else blk4_coef χ τ n) := by
  by_cases hp : n.Prime
  · simp only [blk4_th, hp, ↓reduceIte, add_zero, blk4_coef]
    change χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * _ = _
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    ring
  · simp [blk4_th, hp]

theorem blk4_theta_bound (hGRH : GRH) :
    ∃ E : ℝ, 0 < E ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ u : ℝ),
      2 ≤ u → 1 ≤ |τ| →
      ‖∑ k ∈ Finset.Icc 0 ⌊u⌋₊, blk4_th χ τ k‖ ≤
        2 * u / |τ| + E * Real.sqrt u * Real.log (2 * ((q : ℝ) * (2 + |τ|)) * u) ^ 2 := by
  obtain ⟨D, hD, hψ⟩ := blk4_psi_bound hGRH
  refine ⟨D + 2, by linarith, ?_⟩
  intro q _ χ τ u hu hτ
  have hu0 : 0 < u := by linarith
  have hN2 : 2 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu)
  have hNR : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0.le
  have hN2R : (2 : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hN2
  have hτ0 : 0 < |τ| := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hQ1 : (1 : ℝ) ≤ (q : ℝ) * (2 + |τ|) := by nlinarith [abs_nonneg τ]
  have hsplit : ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, blk4_th χ τ k =
      ∑ k ∈ Finset.range (⌊u⌋₊ + 1), blk4_coef χ τ k -
        ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, (if k.Prime then 0 else blk4_coef χ τ k) := by
    rw [Nat.range_succ_eq_Icc_zero, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => (blk4_coef_split χ τ k).symm
  have hpp : ‖∑ k ∈ Finset.Icc 0 ⌊u⌋₊, (if k.Prime then 0 else blk4_coef χ τ k)‖ ≤
      2 * Real.sqrt (⌊u⌋₊ : ℝ) * Real.log (⌊u⌋₊ : ℝ) := by
    calc _ ≤ ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, ‖(if k.Prime then 0 else blk4_coef χ τ k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 0 ⌊u⌋₊,
            (if k.Prime then 0 else ArithmeticFunction.vonMangoldt k) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases hk : k.Prime
          · simp [hk]
          · simp only [hk, ↓reduceIte]
            exact blk4_norm_coef_le χ τ k
      _ = Chebyshev.psi (⌊u⌋₊ : ℝ) - Chebyshev.theta (⌊u⌋₊ : ℝ) := by
          rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
            Finset.sum_filter, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k.Prime
          · simp [hk, ArithmeticFunction.vonMangoldt_apply_prime hk]
          · simp [hk]
      _ ≤ |Chebyshev.psi (⌊u⌋₊ : ℝ) - Chebyshev.theta (⌊u⌋₊ : ℝ)| := le_abs_self _
      _ ≤ _ := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith)
  have hψN := hψ q χ τ ⌊u⌋₊ hN2 hτ
  have hQpos : 0 < 2 * ((q : ℝ) * (2 + |τ|)) := by positivity
  set Lu := Real.log (2 * ((q : ℝ) * (2 + |τ|)) * u) with hLu
  have hLu1 : 1 ≤ Lu := blk4_one_le_log (by nlinarith)
  have hLN : Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (⌊u⌋₊ : ℝ)) ≤ Lu :=
    Real.log_le_log (mul_pos hQpos (by linarith)) (mul_le_mul_of_nonneg_left hNR hQpos.le)
  have hLN0 : 0 ≤ Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (⌊u⌋₊ : ℝ)) :=
    Real.log_nonneg (by nlinarith)
  have hLNsq : Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (⌊u⌋₊ : ℝ)) ^ 2 ≤ Lu ^ 2 :=
    pow_le_pow_left₀ hLN0 hLN 2
  have hsqN : Real.sqrt (⌊u⌋₊ : ℝ) ≤ Real.sqrt u := Real.sqrt_le_sqrt hNR
  have hlogN : Real.log (⌊u⌋₊ : ℝ) ≤ Lu ^ 2 := by
    have h1 : Real.log (⌊u⌋₊ : ℝ) ≤ Lu :=
      Real.log_le_log (by linarith) (by nlinarith)
    nlinarith
  have hlogN0 : 0 ≤ Real.log (⌊u⌋₊ : ℝ) := Real.log_nonneg (by linarith)
  have hfrac : 2 * (⌊u⌋₊ : ℝ) / |τ| ≤ 2 * u / |τ| :=
    div_le_div_of_nonneg_right (by linarith) hτ0.le
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have hsq0 : 0 ≤ Real.sqrt (⌊u⌋₊ : ℝ) := Real.sqrt_nonneg _
  have hA1 : D * Real.sqrt (⌊u⌋₊ : ℝ) *
      Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (⌊u⌋₊ : ℝ)) ^ 2 ≤ D * Real.sqrt u * Lu ^ 2 := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul hsqN hLNsq (sq_nonneg _) (Real.sqrt_nonneg _)) hD.le
    simpa only [mul_assoc] using this
  have hA2 : 2 * Real.sqrt (⌊u⌋₊ : ℝ) * Real.log (⌊u⌋₊ : ℝ) ≤ 2 * Real.sqrt u * Lu ^ 2 := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul hsqN hlogN hlogN0 (Real.sqrt_nonneg _)) (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [mul_assoc] using this
  linarith

/-- The Abel weight `1 / (u log u)`. -/
def blk4_wt (u : ℝ) : ℂ := (((u * Real.log u)⁻¹ : ℝ) : ℂ)

theorem blk4_wt_hasDerivAt {u : ℝ} (hu : 1 < u) :
    HasDerivAt blk4_wt (((-(Real.log u + 1) / (u * Real.log u) ^ 2 : ℝ)) : ℂ) u := by
  have hu0 : u ≠ 0 := (by linarith : (0 : ℝ) < u).ne'
  have hlog : Real.log u ≠ 0 := (Real.log_pos hu).ne'
  have h1 : HasDerivAt (fun v => v * Real.log v) (1 * Real.log u + u * u⁻¹) u :=
    (hasDerivAt_id' u).mul (Real.hasDerivAt_log hu0)
  have h1' : HasDerivAt (fun v => v * Real.log v) (Real.log u + 1) u := by
    convert h1 using 1
    rw [one_mul, mul_inv_cancel₀ hu0]
  have h2 := h1'.inv (mul_ne_zero hu0 hlog)
  exact h2.ofReal_comp

theorem blk4_deriv_wt {u : ℝ} (hu : 1 < u) :
    deriv blk4_wt u = (((-(Real.log u + 1) / (u * Real.log u) ^ 2 : ℝ)) : ℂ) :=
  (blk4_wt_hasDerivAt hu).deriv

theorem blk4_cont_deriv {y y' : ℝ} (hy : 1 < y) :
    ContinuousOn (deriv blk4_wt) (Set.Icc y y') := by
  have hEq : Set.EqOn (deriv blk4_wt)
      (fun u => (((-(Real.log u + 1) / (u * Real.log u) ^ 2 : ℝ)) : ℂ)) (Set.Icc y y') :=
    fun u hu => blk4_deriv_wt (by linarith [hu.1])
  refine ContinuousOn.congr ?_ hEq
  intro u hu
  have hu1 : 1 < u := by linarith [hu.1]
  have hu0 : u ≠ 0 := (by linarith : (0 : ℝ) < u).ne'
  have hl : Real.log u ≠ 0 := (Real.log_pos hu1).ne'
  apply ContinuousAt.continuousWithinAt
  apply Complex.continuous_ofReal.continuousAt.comp
  apply ContinuousAt.div
  · exact ((Real.continuousAt_log hu0).add continuousAt_const).neg
  · exact (continuousAt_id.mul (Real.continuousAt_log hu0)).pow 2
  · exact pow_ne_zero 2 (mul_ne_zero hu0 hl)

/-- Abel summation over the primes of `(y, y']`, given a uniform bound for `θ`. -/
theorem blk4_abel {q : ℕ} (χ : DirichletCharacter ℂ q) (τ y y' B : ℝ)
    (hy : 3 ≤ y) (hyy : y ≤ y') (hy2 : y' ≤ 2 * y)
    (hB : ∀ u : ℝ, y ≤ u → u ≤ y' → ‖∑ k ∈ Finset.Icc 0 ⌊u⌋₊, blk4_th χ τ k‖ ≤ B) :
    ‖primePoly (fun n => χ (n : ZMod q)) y y' τ‖ ≤ 4 * B / (y * Real.log y) := by
  have hy0 : 0 < y := by linarith
  have hy1 : 1 < y := by linarith
  have hlogy : 1 ≤ Real.log y := blk4_one_le_log hy
  have hlogy0 : 0 < Real.log y := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y le_rfl hyy)
  have hsum : primePoly (fun n => χ (n : ZMod q)) y y' τ =
      ∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊y'⌋₊, blk4_wt k * blk4_th χ τ k := by
    unfold primePoly
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hp : k.Prime
    · simp only [hp, ↓reduceIte, blk4_th, blk4_wt]
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hl : (Real.log k : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      rw [neg_add, Complex.cpow_add _ _ hk0, Complex.cpow_neg_one, Complex.ofReal_inv,
        Complex.ofReal_mul, Complex.ofReal_natCast]
      have h1 : (Real.log k : ℂ)⁻¹ * (Real.log k : ℂ) = 1 := inv_mul_cancel₀ hl
      linear_combination
        (-(χ (k : ZMod q) * (k : ℂ)⁻¹ * (k : ℂ) ^ (-((τ : ℂ) * Complex.I)))) * h1
    · simp only [hp, ↓reduceIte, blk4_th, mul_zero]
  have hdiff : ∀ t ∈ Set.Icc y y', DifferentiableAt ℝ blk4_wt t := fun t ht =>
    (blk4_wt_hasDerivAt (by linarith [ht.1])).differentiableAt
  have hint : IntegrableOn (deriv blk4_wt) (Set.Icc y y') :=
    (blk4_cont_deriv hy1).integrableOn_Icc
  rw [hsum, sum_mul_eq_sub_sub_integral_mul (blk4_th χ τ) hy0.le hyy hdiff hint]
  have hwt (u : ℝ) (hu : y ≤ u) : ‖blk4_wt u‖ ≤ (y * Real.log y)⁻¹ := by
    have hu1 : 1 < u := by linarith
    have hpos : 0 < u * Real.log u := mul_pos (by linarith) (Real.log_pos hu1)
    rw [blk4_wt, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    apply inv_anti₀ (mul_pos hy0 hlogy0)
    exact mul_le_mul hu (Real.log_le_log hy0 hu) hlogy0.le (by linarith)
  have hder (u : ℝ) (hu : y ≤ u) : ‖deriv blk4_wt u‖ ≤ 2 / (y ^ 2 * Real.log y) := by
    have hu1 : 1 < u := by linarith
    have hu0 : 0 < u := by linarith
    rw [blk4_deriv_wt hu1, Complex.norm_real, Real.norm_eq_abs]
    have hlu : Real.log y ≤ Real.log u := Real.log_le_log hy0 hu
    have hlu1 : 1 ≤ Real.log u := hlogy.trans hlu
    have hpos : 0 < (u * Real.log u) ^ 2 := by
      have := Real.log_pos hu1
      positivity
    rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < Real.log u + 1), abs_of_pos hpos,
      div_le_div_iff₀ hpos (mul_pos (pow_pos hy0 2) hlogy0)]
    have hyu : y ^ 2 * Real.log y ≤ u ^ 2 * Real.log u :=
      mul_le_mul (pow_le_pow_left₀ hy0.le hu 2) hlu hlogy0.le (by positivity)
    have hstep : (Real.log u + 1) * (y ^ 2 * Real.log y) ≤
        (2 * Real.log u) * (u ^ 2 * Real.log u) :=
      mul_le_mul (by linarith) hyu (mul_nonneg (sq_nonneg y) hlogy0.le) (by linarith)
    calc (Real.log u + 1) * (y ^ 2 * Real.log y) ≤ (2 * Real.log u) * (u ^ 2 * Real.log u) :=
          hstep
      _ = 2 * (u * Real.log u) ^ 2 := by ring
  have hInt : ‖∫ t in Set.Ioc y y', deriv blk4_wt t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, blk4_th χ τ k‖ ≤
      (2 / (y ^ 2 * Real.log y) * B) * (y' - y) := by
    have hpt : ∀ t ∈ Set.Ioc y y',
        ‖deriv blk4_wt t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, blk4_th χ τ k‖ ≤
          2 / (y ^ 2 * Real.log y) * B := by
      intro t ht
      rw [norm_mul]
      exact mul_le_mul (hder t ht.1.le) (hB t ht.1.le ht.2) (norm_nonneg _) (by positivity)
    have h : ‖∫ t in Set.Ioc y y', deriv blk4_wt t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, blk4_th χ τ k‖ ≤
        2 / (y ^ 2 * Real.log y) * B * volume.real (Set.Ioc y y') :=
      norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top hpt
    rwa [Real.volume_real_Ioc_of_le hyy] at h
  have hw1 := hwt y' hyy
  have hw2 := hwt y le_rfl
  have hB1 := hB y' hyy le_rfl
  have hB2 := hB y le_rfl hyy
  have hP : 0 < y * Real.log y := mul_pos hy0 hlogy0
  have hlast : 2 / (y ^ 2 * Real.log y) * B * (y' - y) ≤ 2 * B / (y * Real.log y) := by
    rw [show y ^ 2 * Real.log y = y * (y * Real.log y) by ring]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hP]
    have : 0 ≤ y - (y' - y) := by linarith
    nlinarith [mul_nonneg (mul_nonneg hB0 hP.le) this]
  calc _ ≤ ‖blk4_wt y' * ∑ k ∈ Finset.Icc 0 ⌊y'⌋₊, blk4_th χ τ k‖ +
        ‖blk4_wt y * ∑ k ∈ Finset.Icc 0 ⌊y⌋₊, blk4_th χ τ k‖ +
        ‖∫ t in Set.Ioc y y', deriv blk4_wt t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, blk4_th χ τ k‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ (y * Real.log y)⁻¹ * B + (y * Real.log y)⁻¹ * B + 2 * B / (y * Real.log y) := by
        rw [norm_mul, norm_mul]
        exact add_le_add (add_le_add (mul_le_mul hw1 hB1 (norm_nonneg _) (by positivity))
          (mul_le_mul hw2 hB2 (norm_nonneg _) (by positivity))) (hInt.trans hlast)
    _ = 4 * B / (y * Real.log y) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring


/-- Non-principal version of `blk4_psi_bound`: the principal flag vanishes, so there is no
main term and no restriction on `τ`. -/
theorem cvk_psi_bound_np (hGRH : GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ),
      2 ≤ X → χ ≠ 1 →
      ‖∑ n ∈ Finset.range (X + 1), blk4_coef χ τ n‖ ≤
          D * Real.sqrt (X : ℝ) * Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (X : ℝ)) ^ 2 := by
  obtain ⟨D, hD, hEst⟩ := blk4_twisted_estimate hGRH
  refine ⟨D + 1, by linarith, ?_⟩
  intro q _ χ τ X hX hχ
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hsq : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.2 hX0
  have hsqle : Real.sqrt (X : ℝ) ≤ X := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith
  have hArg : 2 * (X : ℝ) ≤ 2 * ((q : ℝ) * (2 + |τ|)) * (X : ℝ) := by
    have : (1 : ℝ) ≤ (q : ℝ) * (2 + |τ|) := by nlinarith [abs_nonneg τ]
    nlinarith
  have hL1 : 1 ≤ Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (X : ℝ)) :=
    blk4_one_le_log (by linarith)
  have hlog2X : Real.log (2 * (X : ℝ)) ≤ Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (X : ℝ)) ^ 2 := by
    have h1 := Real.log_le_log (by linarith) hArg
    nlinarith
  have ha : ∀ n : ℕ, (n : ℝ) ≤ (X : ℝ) + Real.sqrt X →
      ‖blk4_coef χ τ n‖ ≤ Real.log (2 * (X : ℝ)) := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · rw [blk4_coef_zero, norm_zero]
      exact Real.log_nonneg (by linarith)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    calc _ ≤ ArithmeticFunction.vonMangoldt n := blk4_norm_coef_le χ τ n
      _ ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ _ := Real.log_le_log hnR (by linarith)
  have hsharp := GoldbachSmoothing.norm_cutoff_sub_sharp (blk4_coef χ τ) X hsq
    (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * X)) ha
  have hest := hEst q χ τ X hX
  have hflag : Goldbach.principalFlag χ = 0 := by simp [Goldbach.principalFlag, hχ]
  rw [hflag, zero_mul, sub_zero] at hest
  have htri (A S : ℂ) : ‖S‖ ≤ ‖A - S‖ + ‖A‖ := by
    calc ‖S‖ = ‖-(A - S) + A‖ := by congr 1; ring
      _ ≤ ‖-(A - S)‖ + ‖A‖ := norm_add_le _ _
      _ = _ := by rw [norm_neg]
  have h3 := htri
    (∑' n, blk4_coef χ τ n * GoldbachSmoothing.cutoff (X : ℝ) (Real.sqrt X) n)
    (∑ n ∈ Finset.range (X + 1), blk4_coef χ τ n)
  have hsqL := mul_le_mul_of_nonneg_left hlog2X hsq.le
  linarith [h3, hsharp, hest, hsqL]

/-- Non-principal version of `blk4_theta_bound`. -/
theorem cvk_theta_bound_np (hGRH : GRH) :
    ∃ E : ℝ, 0 < E ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ u : ℝ),
      2 ≤ u → χ ≠ 1 →
      ‖∑ k ∈ Finset.Icc 0 ⌊u⌋₊, blk4_th χ τ k‖ ≤
        E * Real.sqrt u * Real.log (2 * ((q : ℝ) * (2 + |τ|)) * u) ^ 2 := by
  obtain ⟨D, hD, hψ⟩ := cvk_psi_bound_np hGRH
  refine ⟨D + 2, by linarith, ?_⟩
  intro q _ χ τ u hu hχ
  have hu0 : 0 < u := by linarith
  have hN2 : 2 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu)
  have hNR : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0.le
  have hN2R : (2 : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hN2
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hQ1 : (1 : ℝ) ≤ (q : ℝ) * (2 + |τ|) := by nlinarith [abs_nonneg τ]
  have hsplit : ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, blk4_th χ τ k =
      ∑ k ∈ Finset.range (⌊u⌋₊ + 1), blk4_coef χ τ k -
        ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, (if k.Prime then 0 else blk4_coef χ τ k) := by
    rw [Nat.range_succ_eq_Icc_zero, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => (blk4_coef_split χ τ k).symm
  have hpp : ‖∑ k ∈ Finset.Icc 0 ⌊u⌋₊, (if k.Prime then 0 else blk4_coef χ τ k)‖ ≤
      2 * Real.sqrt (⌊u⌋₊ : ℝ) * Real.log (⌊u⌋₊ : ℝ) := by
    calc _ ≤ ∑ k ∈ Finset.Icc 0 ⌊u⌋₊, ‖(if k.Prime then 0 else blk4_coef χ τ k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 0 ⌊u⌋₊,
            (if k.Prime then 0 else ArithmeticFunction.vonMangoldt k) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases hk : k.Prime
          · simp [hk]
          · simp only [hk, ↓reduceIte]
            exact blk4_norm_coef_le χ τ k
      _ = Chebyshev.psi (⌊u⌋₊ : ℝ) - Chebyshev.theta (⌊u⌋₊ : ℝ) := by
          rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
            Finset.sum_filter, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k.Prime
          · simp [hk, ArithmeticFunction.vonMangoldt_apply_prime hk]
          · simp [hk]
      _ ≤ |Chebyshev.psi (⌊u⌋₊ : ℝ) - Chebyshev.theta (⌊u⌋₊ : ℝ)| := le_abs_self _
      _ ≤ _ := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith)
  have hψN := hψ q χ τ ⌊u⌋₊ hN2 hχ
  have hQpos : 0 < 2 * ((q : ℝ) * (2 + |τ|)) := by positivity
  obtain ⟨Lu, hLu⟩ : ∃ Lu : ℝ, Lu = Real.log (2 * ((q : ℝ) * (2 + |τ|)) * u) := ⟨_, rfl⟩
  have hLu1 : 1 ≤ Lu := hLu ▸ blk4_one_le_log (by nlinarith)
  have hLN : Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (⌊u⌋₊ : ℝ)) ≤ Lu := hLu ▸
    Real.log_le_log (mul_pos hQpos (by linarith)) (mul_le_mul_of_nonneg_left hNR hQpos.le)
  have hLN0 : 0 ≤ Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (⌊u⌋₊ : ℝ)) :=
    Real.log_nonneg (by nlinarith)
  have hLNsq : Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (⌊u⌋₊ : ℝ)) ^ 2 ≤ Lu ^ 2 :=
    pow_le_pow_left₀ hLN0 hLN 2
  have hsqN : Real.sqrt (⌊u⌋₊ : ℝ) ≤ Real.sqrt u := Real.sqrt_le_sqrt hNR
  have hlogN : Real.log (⌊u⌋₊ : ℝ) ≤ Lu ^ 2 := by
    have h1 : Real.log (⌊u⌋₊ : ℝ) ≤ Lu := hLu ▸
      Real.log_le_log (by linarith) (by nlinarith)
    nlinarith
  have hlogN0 : 0 ≤ Real.log (⌊u⌋₊ : ℝ) := Real.log_nonneg (by linarith)
  rw [hsplit, ← hLu]
  refine (norm_sub_le _ _).trans ?_
  have hA1 : D * Real.sqrt (⌊u⌋₊ : ℝ) *
      Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (⌊u⌋₊ : ℝ)) ^ 2 ≤ D * Real.sqrt u * Lu ^ 2 := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul hsqN hLNsq (sq_nonneg _) (Real.sqrt_nonneg _)) hD.le
    simpa only [mul_assoc] using this
  have hA2 : 2 * Real.sqrt (⌊u⌋₊ : ℝ) * Real.log (⌊u⌋₊ : ℝ) ≤ 2 * Real.sqrt u * Lu ^ 2 := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul hsqN hlogN hlogN0 (Real.sqrt_nonneg _)) (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [mul_assoc] using this
  linarith

theorem cvk_pt {t M N : ℝ} (ht : 3 ≤ t) (hN : 0 ≤ N) :
    2 / (t ^ 2 * Real.log t) * (M * t + N * Real.sqrt t) ≤
      2 * M / (t * Real.log t) + 2 * N / (t * Real.sqrt t) := by
  have ht0 : 0 < t := by linarith
  have hl1 : 1 ≤ Real.log t := blk4_one_le_log ht
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  generalize Real.log t = l at hl1 ⊢
  generalize Real.sqrt t = s at hs0 hss ⊢
  subst hss
  have hl0 : 0 < l := by linarith
  have key : 2 * M / (s * s * l) + 2 * N / (s * s * s) -
      2 / ((s * s) ^ 2 * l) * (M * (s * s) + N * s) = 2 * N * (l - 1) / (s * s * s * l) := by
    field_simp
    ring
  have hnn : 0 ≤ 2 * N * (l - 1) / (s * s * s * l) := by
    apply div_nonneg
    · nlinarith
    · positivity
  linarith

theorem cvk_bdry {u y M N : ℝ} (hy : 3 ≤ y) (hu : y ≤ u) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    (u * Real.log u)⁻¹ * (M * u + N * Real.sqrt u) ≤ M + N / Real.sqrt y := by
  have hu0 : 0 < u := by linarith
  have hl1 : 1 ≤ Real.log u := blk4_one_le_log (by linarith)
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 (by linarith)
  have hsyu : Real.sqrt y ≤ Real.sqrt u := Real.sqrt_le_sqrt hu
  have hss : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0.le
  generalize Real.log u = l at hl1 ⊢
  generalize Real.sqrt u = s at hsyu hss ⊢
  generalize Real.sqrt y = r at hsy hsyu ⊢
  subst hss
  have hs0 : 0 < s := by linarith
  have hl0 : 0 < l := by linarith
  have e : (s * s * l)⁻¹ * (M * (s * s) + N * s) = M / l + N / (s * l) := by
    field_simp
  rw [e]
  have h1 : M / l ≤ M := div_le_self hM hl1
  have h2 : N / (s * l) ≤ N / r := by
    apply div_le_div_of_nonneg_left hN hsy
    nlinarith
  linarith

/-- Abel summation over the primes of `(y, y']` with a bound `M u + N √u` for `θ`. -/
theorem cvk_abel_long {q : ℕ} (χ : DirichletCharacter ℂ q) (τ y y' M N : ℝ)
    (hy : 3 ≤ y) (hyy : y ≤ y') (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hB : ∀ u : ℝ, y ≤ u → u ≤ y' →
      ‖∑ k ∈ Finset.Icc 0 ⌊u⌋₊, blk4_th χ τ k‖ ≤ M * u + N * Real.sqrt u) :
    ‖primePoly (fun n => χ (n : ZMod q)) y y' τ‖ ≤
      2 * M + 2 * M * (Real.log (Real.log y') - Real.log (Real.log y)) +
        6 * N / Real.sqrt y := by
  have hy0 : 0 < y := by linarith
  have hy1 : 1 < y := by linarith
  have hsum : primePoly (fun n => χ (n : ZMod q)) y y' τ =
      ∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊y'⌋₊, blk4_wt k * blk4_th χ τ k := by
    unfold primePoly
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hp : k.Prime
    · simp only [hp, ↓reduceIte, blk4_th, blk4_wt]
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hl : (Real.log k : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      rw [neg_add, Complex.cpow_add _ _ hk0, Complex.cpow_neg_one, Complex.ofReal_inv,
        Complex.ofReal_mul, Complex.ofReal_natCast]
      have h1 : (Real.log k : ℂ)⁻¹ * (Real.log k : ℂ) = 1 := inv_mul_cancel₀ hl
      linear_combination
        (-(χ (k : ZMod q) * (k : ℂ)⁻¹ * (k : ℂ) ^ (-((τ : ℂ) * Complex.I)))) * h1
    · simp only [hp, ↓reduceIte, blk4_th, mul_zero]
  have hdiff : ∀ t ∈ Set.Icc y y', DifferentiableAt ℝ blk4_wt t := fun t ht =>
    (blk4_wt_hasDerivAt (by linarith [ht.1])).differentiableAt
  have hint : IntegrableOn (deriv blk4_wt) (Set.Icc y y') :=
    (blk4_cont_deriv hy1).integrableOn_Icc
  rw [hsum, sum_mul_eq_sub_sub_integral_mul (blk4_th χ τ) hy0.le hyy hdiff hint]
  have hwn (u : ℝ) (hu : 1 < u) : ‖blk4_wt u‖ = (u * Real.log u)⁻¹ := by
    have hpos : 0 < u * Real.log u := mul_pos (by linarith) (Real.log_pos hu)
    rw [blk4_wt, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  have hder (u : ℝ) (hu3 : 3 ≤ u) : ‖deriv blk4_wt u‖ ≤ 2 / (u ^ 2 * Real.log u) := by
    have hu1 : 1 < u := by linarith
    have hu0 : 0 < u := by linarith
    rw [blk4_deriv_wt hu1, Complex.norm_real, Real.norm_eq_abs]
    have hlu1 : 1 ≤ Real.log u := blk4_one_le_log hu3
    have hlu0 : 0 < Real.log u := by linarith
    have hpos : 0 < (u * Real.log u) ^ 2 := by positivity
    rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < Real.log u + 1), abs_of_pos hpos,
      div_le_div_iff₀ hpos (mul_pos (pow_pos hu0 2) hlu0)]
    have hstep : (Real.log u + 1) * (u ^ 2 * Real.log u) ≤
        (2 * Real.log u) * (u ^ 2 * Real.log u) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (Real.log u + 1) * (u ^ 2 * Real.log u) ≤ (2 * Real.log u) * (u ^ 2 * Real.log u) :=
          hstep
      _ = 2 * (u * Real.log u) ^ 2 := by ring
  have hG : ∀ u ∈ Set.uIcc y y', HasDerivAt
      (fun v => 2 * M * Real.log (Real.log v) - 4 * N * (Real.sqrt v)⁻¹)
      (2 * M / (u * Real.log u) + 2 * N / (u * Real.sqrt u)) u := by
    intro u hu
    rw [Set.uIcc_of_le hyy] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hl : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
    have hs : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
    have hss : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
    have d1 := ((Real.hasDerivAt_log hu0.ne').log hl.ne').const_mul (2 * M)
    have d2 := ((Real.hasDerivAt_sqrt hu0.ne').inv hs.ne').const_mul (4 * N)
    convert d1.sub d2 using 1
    rw [hss]
    field_simp
    ring
  have hgc : ContinuousOn (fun u => 2 * M / (u * Real.log u) + 2 * N / (u * Real.sqrt u))
      (Set.uIcc y y') := by
    intro u hu
    rw [Set.uIcc_of_le hyy] at hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hl : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
    have hs : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
    apply ContinuousAt.continuousWithinAt
    have h1 : ContinuousAt (fun v => v * Real.log v) u :=
      continuousAt_id.mul (Real.continuousAt_log hu0.ne')
    have h2 : ContinuousAt (fun v => v * Real.sqrt v) u :=
      continuousAt_id.mul Real.continuous_sqrt.continuousAt
    exact (continuousAt_const.div h1 (mul_pos hu0 hl).ne').add
      (continuousAt_const.div h2 (mul_pos hu0 hs).ne')
  have hgi := hgc.intervalIntegrable (μ := MeasureTheory.volume)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hgi
  have hle : ‖∫ t in Set.Ioc y y', deriv blk4_wt t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, blk4_th χ τ k‖ ≤
      ∫ t in Set.Ioc y y', (2 * M / (t * Real.log t) + 2 * N / (t * Real.sqrt t)) := by
    apply MeasureTheory.norm_integral_le_of_norm_le
    · exact hgi.1
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
      rw [norm_mul]
      have ht3 : 3 ≤ t := by linarith [ht.1]
      have hlt : 0 < Real.log t := by linarith [blk4_one_le_log ht3]
      calc _ ≤ 2 / (t ^ 2 * Real.log t) * (M * t + N * Real.sqrt t) :=
            mul_le_mul (hder t ht3) (hB t ht.1.le ht.2) (norm_nonneg _) (by positivity)
        _ ≤ _ := cvk_pt ht3 hN
  have hFTC' : ∫ t in Set.Ioc y y', (2 * M / (t * Real.log t) + 2 * N / (t * Real.sqrt t)) =
      2 * M * Real.log (Real.log y') - 4 * N * (Real.sqrt y')⁻¹ -
        (2 * M * Real.log (Real.log y) - 4 * N * (Real.sqrt y)⁻¹) := by
    rw [← intervalIntegral.integral_of_le hyy]
    exact hFTC
  rw [hFTC'] at hle
  have hsy' : 0 ≤ 4 * N * (Real.sqrt y')⁻¹ := by positivity
  have hInt : ‖∫ t in Set.Ioc y y', deriv blk4_wt t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, blk4_th χ τ k‖ ≤
      2 * M * (Real.log (Real.log y') - Real.log (Real.log y)) + 4 * N / Real.sqrt y := by
    rw [div_eq_mul_inv]
    linarith
  have hb1 : ‖blk4_wt y'‖ * ‖∑ k ∈ Finset.Icc 0 ⌊y'⌋₊, blk4_th χ τ k‖ ≤ M + N / Real.sqrt y := by
    rw [hwn y' (by linarith)]
    have hp : 0 ≤ (y' * Real.log y')⁻¹ := by
      have := Real.log_pos (by linarith : (1 : ℝ) < y')
      have : 0 < y' := by linarith
      positivity
    exact (mul_le_mul_of_nonneg_left (hB y' hyy le_rfl) hp).trans (cvk_bdry hy hyy hM hN)
  have hb2 : ‖blk4_wt y‖ * ‖∑ k ∈ Finset.Icc 0 ⌊y⌋₊, blk4_th χ τ k‖ ≤ M + N / Real.sqrt y := by
    rw [hwn y hy1]
    have hp : 0 ≤ (y * Real.log y)⁻¹ := by
      have := Real.log_pos hy1
      positivity
    exact (mul_le_mul_of_nonneg_left (hB y le_rfl hyy) hp).trans (cvk_bdry hy le_rfl hM hN)
  calc _ ≤ ‖blk4_wt y' * ∑ k ∈ Finset.Icc 0 ⌊y'⌋₊, blk4_th χ τ k‖ +
        ‖blk4_wt y * ∑ k ∈ Finset.Icc 0 ⌊y⌋₊, blk4_th χ τ k‖ +
        ‖∫ t in Set.Ioc y y', deriv blk4_wt t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, blk4_th χ τ k‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ (M + N / Real.sqrt y) + (M + N / Real.sqrt y) +
        (2 * M * (Real.log (Real.log y') - Real.log (Real.log y)) + 4 * N / Real.sqrt y) := by
        rw [norm_mul, norm_mul]
        linarith
    _ = _ := by ring

theorem cvk_qX {q : ℕ} {X : ℝ} (hX4 : 4 ≤ X)
    (hqX : (q : ℝ) ≤ (Real.log (2 * X ^ 2)) ^ (1 / 125 : ℝ)) : (q : ℝ) ≤ 2 * X ^ 2 := by
  have hX2 : 16 ≤ X ^ 2 := by nlinarith
  have h1 : 1 ≤ Real.log (2 * X ^ 2) := blk4_one_le_log (by linarith)
  have h2 : Real.log (2 * X ^ 2) ^ (1 / 125 : ℝ) ≤ Real.log (2 * X ^ 2) := by
    have := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 125 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have h3 : Real.log (2 * X ^ 2) ≤ 2 * X ^ 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  linarith

theorem cvk_logsq {q : ℕ} {X t u L : ℝ} (hL : L = Real.log X) (hX4 : 4 ≤ X) (hq1 : (1 : ℝ) ≤ q)
    (hqX2 : (q : ℝ) ≤ 2 * X ^ 2) (htX : |t| ≤ X ^ 2) (hu3 : 3 ≤ u) (hu2 : u ≤ X / 2) :
    Real.log (2 * ((q : ℝ) * (2 + |t|)) * u) ^ 2 ≤ 36 * L ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hX2 : 16 ≤ X ^ 2 := by nlinarith
  have ht2 : 2 + |t| ≤ 2 * X ^ 2 := by linarith
  have hup : 2 * ((q : ℝ) * (2 + |t|)) * u ≤ X ^ 6 := by
    calc 2 * ((q : ℝ) * (2 + |t|)) * u ≤ 2 * ((2 * X ^ 2) * (2 * X ^ 2)) * (X / 2) := by
          gcongr
      _ = 4 * X ^ 5 := by ring
      _ ≤ X * X ^ 5 := by gcongr
      _ = X ^ 6 := by ring
  have hlo : 1 ≤ 2 * ((q : ℝ) * (2 + |t|)) * u := by
    have hA : 2 ≤ 2 + |t| := by linarith [abs_nonneg t]
    have hB : 2 ≤ (q : ℝ) * (2 + |t|) := by nlinarith
    nlinarith
  have h1 : Real.log (2 * ((q : ℝ) * (2 + |t|)) * u) ≤ 6 * L := by
    calc _ ≤ Real.log (X ^ 6) := Real.log_le_log (by linarith) hup
      _ = 6 * L := by rw [Real.log_pow, hL]; norm_num
  have h0 : 0 ≤ Real.log (2 * ((q : ℝ) * (2 + |t|)) * u) := Real.log_nonneg hlo
  calc Real.log (2 * ((q : ℝ) * (2 + |t|)) * u) ^ 2 ≤ (6 * L) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 36 * L ^ 2 := by ring

theorem cvk_xfacts {L K0 x : ℝ} (hL : 16 + K0 ^ 2 ≤ L)
    (hx : x = L ^ (3 / 4 : ℝ)) :
    0 ≤ x ∧ x ≤ L / 2 ∧ L ≤ x ^ 2 ∧ K0 ≤ x ∧ Real.log x = 3 / 4 * Real.log L := by
  have hK2 : 0 ≤ K0 ^ 2 := sq_nonneg K0
  have hL16 : 16 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hx0 : 0 ≤ x := hx ▸ Real.rpow_nonneg hL0.le _
  have hx4 : x ^ 4 = L ^ 3 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have hxL : x ≤ L / 2 := by
    by_contra h
    rw [not_le] at h
    have h1 : (L / 2) ^ 4 < x ^ 4 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    rw [hx4] at h1
    have : L ^ 3 * 16 ≤ L ^ 3 * L := mul_le_mul_of_nonneg_left hL16 (by positivity)
    nlinarith
  have hLx : L ≤ x ^ 2 := by
    by_contra h
    rw [not_le] at h
    have h1 : (x ^ 2) ^ 2 < L ^ 2 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    have : L ^ 2 * 1 ≤ L ^ 2 * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hxK : K0 ≤ x := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_self_lt_mul_self hx0 h]
  exact ⟨hx0, hxL, hLx, hxK, by rw [hx, Real.log_rpow hL0]⟩

theorem cvk_sqrt {Et L x a y0 : ℝ} (hEt0 : 0 < Et) (hL0 : 0 < L) (hx0 : 0 ≤ x)
    (hLx : L ≤ x ^ 2) (hk : 725760 * 46656 * Et ^ 2 ≤ x) (ha : a = Real.exp x)
    (hy0a2 : a / 2 ≤ y0) :
    6 * (36 * Et * L ^ 2) / Real.sqrt y0 ≤ 1 := by
  have hexp9 : x ^ 9 / 362880 ≤ a := by
    have h := Real.pow_div_factorial_le_exp x hx0 9
    have hf : ((Nat.factorial 9 : ℕ) : ℝ) = 362880 := by norm_num [Nat.factorial]
    rw [hf] at h
    rw [ha]
    exact h
  have hapos : 0 < a := by rw [ha]; exact Real.exp_pos x
  have hy0pos : 0 < y0 := by linarith
  have hL4 : L ^ 4 ≤ x ^ 8 := by
    have := pow_le_pow_left₀ hL0.le hLx 4
    calc L ^ 4 ≤ (x ^ 2) ^ 4 := this
      _ = x ^ 8 := by ring
  have hsq0 : 216 * Et * L ^ 2 ≤ Real.sqrt y0 := by
    have h1 : (216 * Et * L ^ 2) ^ 2 ≤ y0 := by
      have hx8 : 0 ≤ x ^ 8 := by positivity
      have h2 : (216 * Et * L ^ 2) ^ 2 = 46656 * Et ^ 2 * L ^ 4 := by ring
      have h3 : 46656 * Et ^ 2 * L ^ 4 ≤ 46656 * Et ^ 2 * x ^ 8 :=
        mul_le_mul_of_nonneg_left hL4 (by positivity)
      have h4 : (725760 * 46656 * Et ^ 2) * x ^ 8 ≤ x * x ^ 8 :=
        mul_le_mul_of_nonneg_right hk hx8
      have h5 : x * x ^ 8 = x ^ 9 := by ring
      have h6 : (725760 * 46656 * Et ^ 2) * x ^ 8 = 725760 * (46656 * Et ^ 2 * x ^ 8) := by ring
      linarith
    calc 216 * Et * L ^ 2 = Real.sqrt ((216 * Et * L ^ 2) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt y0 := Real.sqrt_le_sqrt h1
  have hsy0pos : 0 < Real.sqrt y0 := Real.sqrt_pos.2 hy0pos
  rw [div_le_one hsy0pos]
  linarith

theorem cvk_delta {X y0 x a L : ℝ} (hL : L = Real.log X) (hy03 : 3 ≤ y0) (hy0X : y0 ≤ X / 2)
    (hx3 : 3 ≤ x) (ha : a = Real.exp x) (hy0a2 : a / 2 ≤ y0)
    (hlogx : Real.log x = 3 / 4 * Real.log L) :
    Real.log (Real.log (X / 2)) - Real.log (Real.log y0) ≤ Real.log L / 4 + 1 := by
  have hl2 := Real.log_two_lt_d9
  have hapos : 0 < a := by rw [ha]; exact Real.exp_pos x
  have hlogb : Real.log (Real.log (X / 2)) ≤ Real.log L := by
    apply Real.log_le_log (Real.log_pos (by linarith))
    rw [hL]
    exact Real.log_le_log (by linarith) (by linarith)
  have hlogy0 : Real.log x - Real.log 2 ≤ Real.log (Real.log y0) := by
    have h1 : x / 2 ≤ Real.log y0 := by
      have h' : Real.log (a / 2) ≤ Real.log y0 := Real.log_le_log (by linarith) hy0a2
      rw [Real.log_div hapos.ne' (by norm_num), ha, Real.log_exp] at h'
      linarith
    have h2 := Real.log_le_log (by linarith) h1
    rw [Real.log_div (by linarith : (0 : ℝ) < x).ne' (by norm_num)] at h2
    exact h2
  linarith

theorem cvk_princ_num {T Δ ℓ R : ℝ} (hT2 : 2 ≤ T) (hTℓ : 2 * ℓ ≤ T) (hΔ : Δ ≤ ℓ / 4 + 1)
    (hR : R ≤ 1) : 2 * (2 / T) + 2 * (2 / T) * Δ + R ≤ 6 := by
  have hT0 : 0 < T := by linarith
  have h1 : 2 * (2 / T) * Δ ≤ 2 * (2 / T) * (ℓ / 4 + 1) :=
    mul_le_mul_of_nonneg_left hΔ (by positivity)
  have h2 : 2 * (2 / T) * (ℓ / 4 + 1) ≤ 5 / 2 := by
    rw [show 2 * (2 / T) * (ℓ / 4 + 1) = (ℓ + 4) / T by field_simp; ring]
    rw [div_le_iff₀ hT0]
    linarith
  have h3 : 2 * (2 / T) ≤ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hT0]
    linarith
  linarith

theorem cvk_comb {S u m E1 Et Λ L : ℝ} (hE : E1 ≤ Et) (hΛ0 : 0 ≤ Λ) (hl : Λ ≤ 36 * L ^ 2)
    (hEt : 0 ≤ Et) (h0 : S ≤ m + E1 * Real.sqrt u * Λ) :
    S ≤ m + 36 * Et * L ^ 2 * Real.sqrt u := by
  have h1 : E1 * Λ ≤ Et * (36 * L ^ 2) := mul_le_mul hE hl hΛ0 hEt
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg u)
  have e1 : E1 * Real.sqrt u * Λ = Real.sqrt u * (E1 * Λ) := by ring
  have e2 : 36 * Et * L ^ 2 * Real.sqrt u = Real.sqrt u * (Et * (36 * L ^ 2)) := by ring
  rw [e2]
  rw [e1] at h0
  linarith

theorem cvk_ceil {a : ℝ} (ha4 : 4 ≤ a) :
    3 ≤ (((⌈a⌉₊ - 1 : ℕ)) : ℝ) ∧ a / 2 ≤ (((⌈a⌉₊ - 1 : ℕ)) : ℝ) ∧
      (((⌈a⌉₊ - 1 : ℕ)) : ℝ) ≤ a := by
  have hceil1 : 1 ≤ ⌈a⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hy0a : (((⌈a⌉₊ - 1 : ℕ)) : ℝ) + 1 = (⌈a⌉₊ : ℝ) := by
    rw [Nat.cast_sub hceil1, Nat.cast_one]
    ring
  have hale : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
  have hcl : (⌈a⌉₊ : ℝ) < a + 1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨by linarith, by linarith, by linarith⟩

theorem cvk_aX {L x X : ℝ} (hXL : Real.exp L = X) (hxL : x ≤ L / 2) (hx3 : 3 ≤ x) :
    2 * Real.exp x ≤ X := by
  have h1 : 2 ≤ Real.exp (L - x) := by have := Real.add_one_le_exp (L - x); linarith
  have h2 : Real.exp (L - x) * Real.exp x = X := by
    rw [← Real.exp_add, ← hXL]
    congr 1
    ring
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  linarith

/-- The assembled estimate, with the lower cut written as a natural number. -/
theorem cvk_main (hGRH : GRH) : Filter.Eventually (fun X : ℝ =>
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log (2 * X ^ 2)) ^ (1 / 125 : ℝ) →
    ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 →
    χ ≠ 1 ∨ 2 * Real.log (Real.log X) ≤ |t| →
    ‖primePoly (fun n => χ (n : ZMod q))
      (((⌈Real.exp ((Real.log X) ^ (3 / 4 : ℝ))⌉₊ - 1 : ℕ) : ℝ)) (X / 2) (-t)‖ ≤ 6)
    Filter.atTop := by
  obtain ⟨E1, hE1, hθ1⟩ := blk4_theta_bound hGRH
  obtain ⟨E2, hE2, hθ2⟩ := cvk_theta_bound_np hGRH
  obtain ⟨Et, hEt⟩ : ∃ Et : ℝ, Et = E1 + E2 := ⟨_, rfl⟩
  have hEt0 : 0 < Et := by rw [hEt]; linarith
  have hE1t : E1 ≤ Et := by rw [hEt]; linarith
  have hE2t : E2 ≤ Et := by rw [hEt]; linarith
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = 725760 * 46656 * Et ^ 2 + 3 := ⟨_, rfl⟩
  have hK03 : 3 ≤ K0 := by have := sq_nonneg Et; rw [hK0]; linarith
  filter_upwards [Filter.eventually_ge_atTop (Real.exp (16 + K0 ^ 2))] with X hX
  intro q hq hqX χ t htX hcase
  have : NeZero q := ⟨hq.ne'⟩
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log X := ⟨_, rfl⟩
  have hXL : Real.exp L = X := by rw [hL, Real.exp_log hX0]
  have hL16 : 16 + K0 ^ 2 ≤ L := by
    rw [hL, ← Real.log_exp (16 + K0 ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hX
  have hL0 : 0 < L := by have := sq_nonneg K0; linarith
  have hL16' : 16 ≤ L := by have := sq_nonneg K0; linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = L ^ (3 / 4 : ℝ) := ⟨_, rfl⟩
  obtain ⟨hx0, hxL, hLx, hxK, hlogx⟩ := cvk_xfacts hL16 hx
  have hx3 : 3 ≤ x := by linarith
  have hk : 725760 * 46656 * Et ^ 2 ≤ x := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.exp x := ⟨_, rfl⟩
  have ha4 : 4 ≤ a := by have := Real.add_one_le_exp x; rw [ha]; linarith
  have haX : 2 * a ≤ X := by rw [ha]; exact cvk_aX hXL hxL hx3
  obtain ⟨y0, hy0⟩ : ∃ y0 : ℝ, y0 = (((⌈a⌉₊ - 1 : ℕ)) : ℝ) := ⟨_, rfl⟩
  obtain ⟨hy03, hy0a2, hy0a⟩ := cvk_ceil ha4
  rw [← hy0] at hy03 hy0a2 hy0a
  have hy0X : y0 ≤ X / 2 := by linarith
  have hX4 : 4 ≤ X := by linarith
  have hy0' : (((⌈Real.exp (Real.log X ^ (3 / 4 : ℝ))⌉₊ - 1 : ℕ)) : ℝ) = y0 := by
    rw [hy0, ha, hx, hL]
  rw [hy0']
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqX2 : (q : ℝ) ≤ 2 * X ^ 2 := cvk_qX hX4 hqX
  have htX' : |-t| ≤ X ^ 2 := by rw [abs_neg]; exact htX
  have hNt : 6 * (36 * Et * L ^ 2) / Real.sqrt y0 ≤ 1 :=
    cvk_sqrt hEt0 hL0 hx0 hLx hk ha hy0a2
  have hN0 : 0 ≤ 36 * Et * L ^ 2 := by positivity
  by_cases hχ : χ = 1
  · have hcase' : 2 * Real.log L ≤ |t| := by
      rcases hcase with h | h
      · exact absurd hχ h
      · rw [hL]
        exact h
    have hlogL : 1 ≤ Real.log L := blk4_one_le_log (by linarith)
    have ht2 : 2 ≤ |t| := by linarith
    have ht1 : 1 ≤ |-t| := by rw [abs_neg]; linarith
    have hM0 : 0 ≤ 2 / |t| := by positivity
    have hab := cvk_abel_long χ (-t) y0 (X / 2) (2 / |t|) (36 * Et * L ^ 2) hy03 hy0X hM0 hN0
      (fun u hu1 hu2 => by
        have h0 := hθ1 q χ (-t) u (by linarith) ht1
        have hl := cvk_logsq hL hX4 hq1 hqX2 htX' (by linarith) hu2
        rw [abs_neg] at h0 hl
        have he : 2 * u / |t| = 2 / |t| * u := by ring
        rw [he] at h0
        exact cvk_comb hE1t (sq_nonneg _) hl hEt0.le h0)
    refine hab.trans ?_
    exact cvk_princ_num ht2 hcase' (cvk_delta hL hy03 hy0X hx3 ha hy0a2 hlogx) hNt
  · have hab := cvk_abel_long χ (-t) y0 (X / 2) 0 (36 * Et * L ^ 2) hy03 hy0X le_rfl hN0
      (fun u hu1 hu2 => by
        have h0 := hθ2 q χ (-t) u (by linarith) hχ
        have hl := cvk_logsq hL hX4 hq1 hqX2 htX' (by linarith) hu2
        have h0' : ‖∑ k ∈ Finset.Icc 0 ⌊u⌋₊, blk4_th χ (-t) k‖ ≤ 0 * u +
            E2 * Real.sqrt u * Real.log (2 * ((q : ℝ) * (2 + |-t|)) * u) ^ 2 := by
          rw [zero_mul, zero_add]
          exact h0
        exact cvk_comb hE2t (sq_nonneg _) hl hEt0.le h0')
    refine hab.trans ?_
    have e : 2 * (0 : ℝ) + 2 * 0 * (Real.log (Real.log (X / 2)) - Real.log (Real.log y0)) +
        6 * (36 * Et * L ^ 2) / Real.sqrt y0 = 6 * (36 * Et * L ^ 2) / Real.sqrt y0 := by ring
    rw [e]
    linarith

end
end CvkAux

theorem Conjectures.Erdos.EpsColemanVkPrimeSum : (
letI := Classical.propDecidable;
∃ B : ℝ, 0 < B ∧ Filter.Eventually (fun X : ℝ =>
  ∀ q : ℕ, 0 < q → (q : ℝ) ≤ (Real.log (2 * X ^ 2)) ^ (1 / 125 : ℝ) →
  ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ X ^ 2 →
  χ ≠ 1 ∨ 2 * Real.log (Real.log X) ≤ |t| →
  ‖Finset.sum ((Nat.primesLE ⌊X / 2⌋₊).filter
      (fun p : ℕ => Real.exp ((Real.log X) ^ (3 / 4 : ℝ)) ≤ (p : ℝ)))
    (fun p : ℕ => (χ (p : ZMod q) *
      Complex.exp (((t * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I)) / (p : ℂ))‖ ≤ B)
  Filter.atTop
) := by
  refine ⟨6, by norm_num, ?_⟩
  filter_upwards [CvkAux.cvk_main LFunction_eq_zero_re] with X hX
  intro q hq hqX χ t htX hcase
  refine le_trans (le_of_eq ?_) (hX q hq hqX χ t htX hcase)
  congr 1
  unfold CvkAux.primePoly
  refine Finset.sum_congr ?_ ?_
  · ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc, Nat.floor_natCast]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hp3⟩
      have h := Nat.ceil_le.mpr hp3
      have h2 := hp2.two_le
      exact ⟨⟨by omega, hp1⟩, hp2⟩
    · rintro ⟨⟨hp1, hp2⟩, hp3⟩
      have h2 := hp3.two_le
      exact ⟨⟨hp2, hp3⟩, Nat.ceil_le.mp (by omega)⟩
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp'.ne_zero
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    have hlog : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_log hpR.le, Complex.ofReal_natCast]
    have hexp : Complex.exp ((Real.log (p : ℝ) : ℝ) : ℂ) = (p : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hpR, Complex.ofReal_natCast]
    show _ = χ (p : ZMod q) * (p : ℂ) ^ (-(1 + ((-t : ℝ) : ℂ) * Complex.I))
    rw [Complex.cpow_def_of_ne_zero hp0, hlog, mul_div_assoc]
    congr 1
    rw [eq_comm, eq_div_iff hp0]
    conv_lhs => rw [← hexp]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
