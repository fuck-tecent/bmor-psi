import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Base

namespace Mr2016
noncomputable section
open Real Finset
open Filter Topology MeasureTheory

/-! Block `blk4_g3`.  The contour argument of `Goldbach.uniform_smoothed_dirichlet_estimate`
(module `GrhProgressionError`) is repeated with the Mellin kernel shifted by `-iτ`, which is the
Mellin transform of the cutoff twisted by `n^(-iτ)`.  The zero buckets are centred at height `τ`
and the logarithmic factor becomes `log(2 q (2 + |τ|) x)`.  Then the cutoff is removed, prime
powers are discarded (Chebyshev `ψ - θ`), and Abel summation over `(y, y']` gives the bound. -/

/-- The von Mangoldt coefficient twisted by `χ(n) n^(-iτ)`. -/
private def blk4_coef {q : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) : ℂ :=
  GoldbachSmoothing.twistedCoefficient χ n * (n : ℂ) ^ (-((τ : ℂ) * Complex.I))

private theorem blk4_coef_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    blk4_coef χ τ 0 = 0 := by
  simp [blk4_coef, GoldbachSmoothing.twistedCoefficient_zero]

private theorem blk4_norm_twist {n : ℕ} (hn : 0 < n) (τ : ℝ) :
    ‖(n : ℂ) ^ (-((τ : ℂ) * Complex.I))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp

private theorem blk4_norm_coef_le {q : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) :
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

private theorem blk4_term_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ) (s : ℂ) (n : ℕ) :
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

private theorem blk4_LSeries_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (blk4_coef χ τ) s =
      -logDeriv (DirichletCharacter.LFunction χ) (s + (τ : ℂ) * Complex.I) := by
  have he : LSeries (blk4_coef χ τ) s =
      LSeries (GoldbachSmoothing.twistedCoefficient χ) (s + (τ : ℂ) * Complex.I) := by
    simp only [LSeries, blk4_term_eq]
  rw [he]
  exact GoldbachSmoothing.LSeries_twistedCoefficient_eq χ (by simpa using hs)

private theorem blk4_summable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) :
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
private theorem blk4_vertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ)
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
private theorem blk4_zero_sum (hGRH : GRH) :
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

set_option maxHeartbeats 4000000 in
/-- The smoothed prime sum twisted by `χ(n) n^(-iτ)`, with its principal pole term separated. -/
private theorem blk4_twisted_estimate (hGRH : GRH) :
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

private theorem blk4_one_le_log {z : ℝ} (hz : 3 ≤ z) : 1 ≤ Real.log z := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])

/-- Removing the cutoff: the sharp twisted sum `Σ_{n ≤ X} Λ(n) χ(n) n^(-iτ)`. -/
private theorem blk4_psi_bound (hGRH : GRH) :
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
private def blk4_th {q : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) : ℂ :=
  if n.Prime then (Real.log n : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-((τ : ℂ) * Complex.I)) else 0

private theorem blk4_coef_split {q : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) :
    blk4_coef χ τ n = blk4_th χ τ n + (if n.Prime then 0 else blk4_coef χ τ n) := by
  by_cases hp : n.Prime
  · simp only [blk4_th, hp, ↓reduceIte, add_zero, blk4_coef]
    change χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) * _ = _
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    ring
  · simp [blk4_th, hp]

private theorem blk4_theta_bound (hGRH : GRH) :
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
private def blk4_wt (u : ℝ) : ℂ := (((u * Real.log u)⁻¹ : ℝ) : ℂ)

private theorem blk4_wt_hasDerivAt {u : ℝ} (hu : 1 < u) :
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

private theorem blk4_deriv_wt {u : ℝ} (hu : 1 < u) :
    deriv blk4_wt u = (((-(Real.log u + 1) / (u * Real.log u) ^ 2 : ℝ)) : ℂ) :=
  (blk4_wt_hasDerivAt hu).deriv

private theorem blk4_cont_deriv {y y' : ℝ} (hy : 1 < y) :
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
private theorem blk4_abel {q : ℕ} (χ : DirichletCharacter ℂ q) (τ y y' B : ℝ)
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

/-- GRH: prime polynomials twisted by a character and by `p^(-it)` are pointwise small. -/
theorem grh_prime_poly (hGRH : GRH) :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      (q : ℝ) ≤ Real.log Y ^ 100 →
      ∀ y y' t : ℝ, Real.log Y ^ 20 ≤ y → y ≤ Y → y ≤ y' → y' ≤ 2 * y →
        Real.sqrt y ≤ |t| → |t| ≤ 10 * Y →
        ‖primePoly (fun n => χ (n : ZMod q)) y y' t‖ ≤ y ^ (-(1 / 4 : ℝ)) / 2 := by
  obtain ⟨E, hE, hθ⟩ := blk4_theta_bound hGRH
  refine ⟨Real.exp (34 + 179776 * E), Real.one_le_exp (by positivity), ?_⟩
  intro Y hY q _ χ hq y y' t hy hyY hyy hy2 ht htY
  have hℓ : 34 + 179776 * E ≤ Real.log Y := by
    rw [← Real.log_exp (34 + 179776 * E)]
    exact Real.log_le_log (Real.exp_pos _) hY
  have hℓ1 : 1 ≤ Real.log Y := by linarith
  have hY35 : 35 ≤ Y := by
    have := Real.add_one_le_exp (34 + 179776 * E)
    linarith
  have hY0 : 0 < Y := by linarith
  have hℓY : Real.log Y ≤ Y := by
    have := Real.log_le_sub_one_of_pos hY0
    linarith
  have hℓ20 : Real.log Y ≤ Real.log Y ^ 20 := le_self_pow₀ hℓ1 (by norm_num)
  have hy3 : 3 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hsqy1 : 1 ≤ Real.sqrt y := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hτ1 : 1 ≤ |t| := hsqy1.trans ht
  have ht0 : 0 < |t| := by linarith
  have hsqy0 : 0 < Real.sqrt y := by linarith
  have hsqsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0.le
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 4 + 22472 * E * Real.log Y ^ 2 := ⟨_, rfl⟩
  have hθb : ∀ u : ℝ, y ≤ u → u ≤ y' →
      ‖∑ k ∈ Finset.Icc 0 ⌊u⌋₊, blk4_th χ t k‖ ≤ Real.sqrt y * M := by
    intro u hu hu'
    have hu2 : 2 ≤ u := by linarith
    have hu0 : 0 < u := by linarith
    have h0 := hθ q χ t u hu2 hτ1
    have hfrac : 2 * u / |t| ≤ 4 * Real.sqrt y := by
      rw [div_le_iff₀ ht0]
      nlinarith [mul_le_mul_of_nonneg_left ht hsqy0.le]
    have hsqu : Real.sqrt u ≤ 2 * Real.sqrt y := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt hy0.le]
    have hqY : (q : ℝ) ≤ Y ^ 100 :=
      hq.trans (pow_le_pow_left₀ (by linarith) hℓY 100)
    have hargY : 2 * ((q : ℝ) * (2 + |t|)) * u ≤ Y ^ 106 := by
      have h1 : 2 + |t| ≤ 12 * Y := by linarith
      have h2 : u ≤ 2 * Y := by linarith
      have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      have h3 : 2 * ((q : ℝ) * (2 + |t|)) * u ≤ 2 * (Y ^ 100 * (12 * Y)) * (2 * Y) := by
        gcongr
      have h4 : (48 : ℝ) ≤ Y ^ 4 := by
        have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 35) hY35 4
        norm_num at h5
        linarith
      calc 2 * ((q : ℝ) * (2 + |t|)) * u ≤ 2 * (Y ^ 100 * (12 * Y)) * (2 * Y) := h3
        _ = 48 * Y ^ 102 := by ring
        _ ≤ Y ^ 4 * Y ^ 102 := by gcongr
        _ = Y ^ 106 := by ring
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
    have hQ1 : (1 : ℝ) ≤ (q : ℝ) * (2 + |t|) :=
      one_le_mul_of_one_le_of_one_le hq1 (by linarith [abs_nonneg t])
    have harg1 : 1 ≤ 2 * ((q : ℝ) * (2 + |t|)) * u := by
      calc (1 : ℝ) ≤ 2 * 1 * 2 := by norm_num
        _ ≤ 2 * ((q : ℝ) * (2 + |t|)) * u := by gcongr
    have hlogarg : Real.log (2 * ((q : ℝ) * (2 + |t|)) * u) ≤ 106 * Real.log Y := by
      calc _ ≤ Real.log (Y ^ 106) := Real.log_le_log (by linarith) hargY
        _ = 106 * Real.log Y := by rw [Real.log_pow]; norm_num
    have hlog0 : 0 ≤ Real.log (2 * ((q : ℝ) * (2 + |t|)) * u) := Real.log_nonneg harg1
    have hlogsq : Real.log (2 * ((q : ℝ) * (2 + |t|)) * u) ^ 2 ≤ 11236 * Real.log Y ^ 2 := by
      have := pow_le_pow_left₀ hlog0 hlogarg 2
      nlinarith
    calc _ ≤ 2 * u / |t| + E * Real.sqrt u * Real.log (2 * ((q : ℝ) * (2 + |t|)) * u) ^ 2 := h0
      _ ≤ 4 * Real.sqrt y + E * (2 * Real.sqrt y) * (11236 * Real.log Y ^ 2) := by
          have hmul : E * Real.sqrt u * Real.log (2 * ((q : ℝ) * (2 + |t|)) * u) ^ 2 ≤
              E * (2 * Real.sqrt y) * (11236 * Real.log Y ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsqu hE.le) hlogsq (sq_nonneg _) (by positivity)
          linarith
      _ = Real.sqrt y * M := by rw [hM]; ring
  have hab := blk4_abel χ t y y' (Real.sqrt y * M) hy3 hyy hy2 hθb
  refine hab.trans ?_
  have hlogy : 1 ≤ Real.log y := blk4_one_le_log hy3
  have hlogy0 : 0 < Real.log y := by linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = y ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have hw0 : 0 < w := by
    rw [hw]
    exact Real.rpow_pos_of_pos hy0 _
  have hw4 : w ^ 4 = y := by
    rw [hw, show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hy0.le (by norm_num)
  have hsqw : Real.sqrt y = w ^ 2 := by
    rw [← hw4, show w ^ 4 = (w ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hneg : y ^ (-(1 / 4 : ℝ)) = w⁻¹ := by
    rw [hw, Real.rpow_neg hy0.le]
  have hwℓ : Real.log Y ^ 5 ≤ w := by
    have h1 : (Real.log Y ^ 20) ^ (1 / 4 : ℝ) = Real.log Y ^ 5 := by
      rw [show Real.log Y ^ 20 = (Real.log Y ^ 5) ^ 4 by ring,
        show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rw [← h1, hw]
    exact Real.rpow_le_rpow (by positivity) hy (by norm_num)
  have hMℓ : 8 * M ≤ Real.log Y ^ 5 := by
    have hl2 : 1 ≤ Real.log Y ^ 2 := one_le_pow₀ hℓ1
    have h35 : Real.log Y ^ 3 ≤ Real.log Y ^ 5 := pow_le_pow_right₀ hℓ1 (by norm_num)
    have hstep : (32 + 179776 * E) * Real.log Y ^ 2 ≤ Real.log Y * Real.log Y ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hcube : Real.log Y * Real.log Y ^ 2 = Real.log Y ^ 3 := by ring
    rw [hM]
    nlinarith
  have key : 8 * M ≤ w * Real.log y := by
    have : w ≤ w * Real.log y := le_mul_of_one_le_right hw0.le hlogy
    linarith
  rw [hneg, hsqw, div_le_div_iff₀ (mul_pos hy0 hlogy0) (by norm_num : (0 : ℝ) < 2)]
  have hinv : w⁻¹ * (y * Real.log y) = w ^ 3 * Real.log y := by
    have h1 : w⁻¹ * w = 1 := inv_mul_cancel₀ hw0.ne'
    calc w⁻¹ * (y * Real.log y) = w⁻¹ * (w ^ 4 * Real.log y) := by rw [hw4]
      _ = (w⁻¹ * w) * (w ^ 3 * Real.log y) := by ring
      _ = w ^ 3 * Real.log y := by rw [h1, one_mul]
  rw [hinv]
  calc 4 * (w ^ 2 * M) * 2 = w ^ 2 * (8 * M) := by ring
    _ ≤ w ^ 2 * (w * Real.log y) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = w ^ 3 * Real.log y := by ring

end
end Mr2016
