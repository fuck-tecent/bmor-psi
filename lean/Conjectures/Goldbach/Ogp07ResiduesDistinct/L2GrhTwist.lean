import Mathlib
import Conjectures.Goldbach.FrontierGrhMediumZones

/-!
# PROB-L2 Archimedean-Twisted GRH Explicit Formula (`L2GrhTwist`)

Proves the uniform GRH explicit formula for Archimedean-twisted von Mangoldt and prime sums
for arbitrary frequency `τ : ℝ` by shifting the Mellin kernel `z ↦ kernel x (√x) (z - τ I)`
and invoking the prebuilt contour bounds, left-vertical envelope, horizontal decay, and
critical-line zero-bucket bounds of `Conjectures.Goldbach.FrontierGrhMediumZones`.
-/

namespace Conjectures.Goldbach.Ogp07.L2

open Complex Filter MeasureTheory Set Finset
open scoped BigOperators Interval Topology Classical

noncomputable section

/-! ### 1. Archimedean-Twisted Coefficients and Log-Height Shift Helpers -/

/-- Von Mangoldt function twisted by a Dirichlet character `χ` and Archimedean phase `n^(-iτ)`. -/
def archTwistedCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else GoldbachSmoothing.twistedCoefficient χ n * (n : ℂ) ^ (-(τ : ℂ) * I)

lemma archTwistedCoeff_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    archTwistedCoeff χ τ 0 = 0 := by
  simp [archTwistedCoeff]

lemma natCast_cpow_neg_I_mul_eq_exp {n : ℕ} (hn : 0 < n) (τ : ℝ) :
    (n : ℂ) ^ (-(τ : ℂ) * I) = Complex.exp (-I * (τ : ℂ) * (Real.log (n : ℝ) : ℂ)) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnR : (0 : ℝ) ≤ (n : ℝ) := by positivity
  rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.ofReal_natCast, ← Complex.ofReal_log hnR]
  congr 1
  ring

lemma norm_natCast_cpow_neg_I_mul {n : ℕ} (hn : 0 < n) (τ : ℝ) :
    ‖(n : ℂ) ^ (-(τ : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp [Real.rpow_zero]

lemma norm_archTwistedCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) :
    ‖archTwistedCoeff χ τ n‖ = ‖GoldbachSmoothing.twistedCoefficient χ n‖ := by
  by_cases hn : n = 0
  · subst hn; simp [archTwistedCoeff, GoldbachSmoothing.twistedCoefficient_zero]
  · simp only [archTwistedCoeff, hn, ↓reduceIte, norm_mul,
      norm_natCast_cpow_neg_I_mul (Nat.pos_of_ne_zero hn), mul_one]

lemma LSeries_term_archTwistedCoeff_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ)
    (s : ℂ) (n : ℕ) :
    LSeries.term (archTwistedCoeff χ τ) s n =
      LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (s + (τ : ℂ) * I) n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [LSeries.term_of_ne_zero hn, archTwistedCoeff, hn, ↓reduceIte]
    rw [Complex.cpow_add _ _ hnC, show -(τ : ℂ) * I = -((τ : ℂ) * I) by ring, Complex.cpow_neg]
    field_simp [hnC, Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)]

lemma LSeries_archTwistedCoeff_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (archTwistedCoeff χ τ) s =
      -logDeriv (DirichletCharacter.LFunction χ) (s + (τ : ℂ) * I) := by
  have hSeries : LSeries (archTwistedCoeff χ τ) s =
      LSeries (GoldbachSmoothing.twistedCoefficient χ) (s + (τ : ℂ) * I) := by
    unfold LSeries
    exact tsum_congr (LSeries_term_archTwistedCoeff_eq χ τ s)
  rw [hSeries]
  exact GoldbachSmoothing.LSeries_twistedCoefficient_eq χ (by simpa using hs)

lemma summable_norm_LSeries_term_archTwistedCoeff {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    Summable fun n => ‖LSeries.term (archTwistedCoeff χ τ) (2 : ℂ) n‖ := by
  have hBase : Summable fun n => ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (2 : ℂ) n‖ :=
    summable_norm_iff.mpr (χ.LSeriesSummable_twist_vonMangoldt (by norm_num))
  refine hBase.congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [LSeries.term_of_ne_zero hn, norm_div, norm_archTwistedCoeff]

lemma log_height_shift_le {q : ℕ} (hq : 1 ≤ (q : ℝ)) (t τ : ℝ) :
    Real.log (2 * (q : ℝ) * (2 + |t|)) ≤
      Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (2 + |t - τ|)) := by
  have hTri : |t| ≤ |t - τ| + |τ| := by
    have := abs_add_le (t - τ) τ
    simpa [sub_add_cancel] using this
  have hAdd : 2 + |t| ≤ (2 + |τ|) * (2 + |t - τ|) := by
    nlinarith [abs_nonneg τ, abs_nonneg (t - τ)]
  have hPos : 0 < 2 * (q : ℝ) * (2 + |t|) := by positivity
  refine Real.log_le_log hPos ?_
  calc
    2 * (q : ℝ) * (2 + |t|) ≤ 2 * (q : ℝ) * ((2 + |τ|) * (2 + |t - τ|)) :=
      mul_le_mul_of_nonneg_left hAdd (by positivity)
    _ = 2 * ((q : ℝ) * (2 + |τ|)) * (2 + |t - τ|) := by ring

lemma log_height_shift_add_le {q : ℕ} (hq : 1 ≤ (q : ℝ)) (v τ : ℝ) :
    Real.log (2 * (q : ℝ) * (2 + |v + τ|)) ≤
      Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (2 + |v|)) := by
  simpa [add_sub_cancel_right] using log_height_shift_le hq (v + τ) τ

lemma log_height_nonneg {q : ℕ} (hq : 1 ≤ (q : ℝ)) (t : ℝ) :
    0 ≤ Real.log (2 * (q : ℝ) * (2 + |t|)) := by
  apply Real.log_nonneg
  nlinarith [abs_nonneg t]

/-! ### 2. Shifted Kernel Vertical Identity, Residue Bound, and Pole Approximation -/

lemma smoothed_archTwist_eq_vertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ)
    {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    (∑' n, archTwistedCoeff χ τ n * GoldbachSmoothing.cutoff x h n) =
      (1 / (2 * Real.pi)) • (∫ u : ℝ,
        (-logDeriv (DirichletCharacter.LFunction χ) (2 + (u : ℂ) * I)) *
          GoldbachSmoothing.kernel x h ((2 + (u : ℂ) * I) - (τ : ℂ) * I)) := by
  have hAbs := summable_norm_LSeries_term_archTwistedCoeff χ τ
  have hEq (t : ℝ) :
      LSeries (archTwistedCoeff χ τ) (2 + (t : ℂ) * I) =
        -logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * I + (τ : ℂ) * I) :=
    LSeries_archTwistedCoeff_eq χ τ (by norm_num)
  have hVert := GoldbachSmoothing.cutoff_tsum_eq_vertical (archTwistedCoeff χ τ)
    (archTwistedCoeff_zero χ τ) hx hh (σ := 2) (by norm_num) hAbs
  have hVert' :
      (∑' n, archTwistedCoeff χ τ n * GoldbachSmoothing.cutoff x h n) =
        (1 / (2 * Real.pi)) • (∫ t : ℝ,
          (-logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * I + (τ : ℂ) * I)) *
            GoldbachSmoothing.kernel x h (2 + (t : ℂ) * I)) := by
    simpa only [ofReal_ofNat, hEq] using hVert
  let F : ℝ → ℂ := fun t =>
    (-logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * I + (τ : ℂ) * I)) *
      GoldbachSmoothing.kernel x h (2 + (t : ℂ) * I)
  have hShift : (∫ t : ℝ, F t) = ∫ u : ℝ, F (u - τ) :=
    (MeasureTheory.integral_sub_right_eq_self (μ := volume) F τ).symm
  have hCongr : (∫ u : ℝ, F (u - τ)) = ∫ u : ℝ,
      (-logDeriv (DirichletCharacter.LFunction χ) (2 + (u : ℂ) * I)) *
        GoldbachSmoothing.kernel x h ((2 + (u : ℂ) * I) - (τ : ℂ) * I) := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [F]
    have h1 : (2 : ℂ) + ((u - τ : ℝ) : ℂ) * I + (τ : ℂ) * I = 2 + (u : ℂ) * I := by
      push_cast; ring
    have h2 : (2 : ℂ) + ((u - τ : ℝ) : ℂ) * I = (2 + (u : ℂ) * I) - (τ : ℂ) * I := by
      push_cast; ring
    rw [h1, h2]
  exact hVert'.trans (congrArg ((1 / (2 * Real.pi)) • ·) (hShift.trans hCongr))

lemma integrable_archTwist_vertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ)
    {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    Integrable (fun u : ℝ =>
      (-logDeriv (DirichletCharacter.LFunction χ) (2 + (u : ℂ) * I)) *
        GoldbachSmoothing.kernel x h ((2 + (u : ℂ) * I) - (τ : ℂ) * I)) := by
  have hAbs := summable_norm_LSeries_term_archTwistedCoeff χ τ
  have hEq (t : ℝ) :
      LSeries (archTwistedCoeff χ τ) (2 + (t : ℂ) * I) =
        -logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * I + (τ : ℂ) * I) :=
    LSeries_archTwistedCoeff_eq χ τ (by norm_num)
  have hInt := GoldbachSmoothing.integrable_LSeries_mul_kernel (archTwistedCoeff χ τ)
    hx hh (σ := 2) (by norm_num) hAbs
  have hInt' : Integrable (fun t : ℝ =>
      (-logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * I + (τ : ℂ) * I)) *
        GoldbachSmoothing.kernel x h (2 + (t : ℂ) * I)) := by
    simpa only [ofReal_ofNat, hEq] using hInt
  have hShift := hInt'.comp_sub_right τ
  refine hShift.congr (Eventually.of_forall fun u => ?_)
  dsimp only
  have h1 : (2 : ℂ) + ((u - τ : ℝ) : ℂ) * I + (τ : ℂ) * I = 2 + (u : ℂ) * I := by
    push_cast; ring
  have h2 : (2 : ℂ) + ((u - τ : ℝ) : ℂ) * I = (2 + (u : ℂ) * I) - (τ : ℂ) * I := by
    push_cast; ring
  rw [h1, h2]

/-- Uniform shifted-kernel residue bound across all critical-line zeros under GRH. -/
theorem uniform_smoothed_archTwist_residues (hGRH : Goldbach.GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (τ x : ℝ) (S : Finset ℂ), 2 ≤ x →
      (∀ ρ ∈ S, 0 < ρ.re ∧ Goldbach.regularizedL χ ρ = 0) →
      ‖∑ ρ ∈ S, (analyticOrderNatAt (Goldbach.regularizedL χ) ρ : ℂ) *
          GoldbachSmoothing.kernel x (Real.sqrt x) (ρ - (τ : ℂ) * I)‖ ≤
        D * Real.sqrt x * Real.log (2 * ((q : ℝ) * (2 + |τ|)) * x) ^ 2 := by
  obtain ⟨K, hK, hCount⟩ := Goldbach.uniform_dirichlet_zero_slice hGRH
  refine ⟨512 * K, by positivity, ?_⟩
  intro q _ χ τ x S hx hS
  let F := Goldbach.regularizedL χ
  let m : ℂ → ℝ := fun z => (analyticOrderNatAt F z : ℝ)
  let qEff : ℝ := (q : ℝ) * (2 + |τ|)
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqEff : 1 ≤ qEff := by
    dsimp [qEff]; nlinarith [abs_nonneg τ]
  have hLine : ∀ ρ ∈ S, ρ.re = 1 / 2 := fun ρ hρ =>
    Goldbach.regularizedL_zero_line χ hGRH (hS ρ hρ).1 (hS ρ hρ).2
  let shift : ℂ → ℂ := fun ρ => ρ - (τ : ℂ) * I
  have hShiftInj : Function.Injective shift := fun a b hab => by
    dsimp [shift] at hab; exact sub_left_inj.mp hab
  let S' : Finset ℂ := S.image shift
  let m' : ℂ → ℝ := fun w => m (w + (τ : ℂ) * I)
  have hm' : ∀ w ∈ S', 0 ≤ m' w := fun _ _ => Nat.cast_nonneg _
  have hRe' : ∀ w ∈ S', w.re = 1 / 2 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨ρ, hρ, rfl⟩
    simpa [shift] using hLine ρ hρ
  have hCount' (t : ℝ) :
      (∑ ρ ∈ S.filter (fun ρ => ρ ∈ Goldbach.criticalZeroSlice F t), m ρ) ≤
        K * Real.log (2 * (q : ℝ) * (2 + |t|)) := by
    obtain ⟨hfin, hbound⟩ := hCount q χ t
    let zeros := hfin.toFinset
    have hSub : S.filter (fun ρ => ρ ∈ Goldbach.criticalZeroSlice F t) ⊆ zeros := by
      intro ρ hρ
      exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp hρ).2
    have hSupp : Function.support ((Goldbach.criticalZeroSlice F t).indicator m) ⊆ (zeros : Set ℂ) := by
      intro ρ hρ
      apply hfin.mem_toFinset.mpr
      by_contra hn
      exact hρ (Set.indicator_of_notMem hn _)
    have hEq : (∑ᶠ ρ : ℂ, (Goldbach.criticalZeroSlice F t).indicator m ρ) =
        ∑ ρ ∈ zeros, m ρ := by
      rw [finsum_eq_sum_of_support_subset _ hSupp]
      exact Finset.sum_congr rfl fun ρ hρ => Set.indicator_of_mem (hfin.mem_toFinset.mp hρ) _
    exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.cast_nonneg _)).trans
      (hEq.symm.le.trans hbound)
  have hBucket (k : ℕ) :
      (∑ w ∈ S'.filter (fun w => Nat.floor |w.im| = k), m' w) ≤
        (2 * K) * Real.log (2 * qEff * ((k : ℝ) + 2)) := by
    have hFiltEq : S'.filter (fun w => Nat.floor |w.im| = k) =
        (S.filter (fun ρ => Nat.floor |(shift ρ).im| = k)).image shift := by
      ext w
      simp only [S', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨ρ, hρ, rfl⟩, hk⟩
        exact ⟨ρ, ⟨hρ, hk⟩, rfl⟩
      · rintro ⟨ρ, ⟨hρ, hk⟩, rfl⟩
        exact ⟨⟨ρ, hρ, rfl⟩, hk⟩
    rw [hFiltEq, Finset.sum_image (fun a _ b _ h => hShiftInj h)]
    have hTermEq :
        (∑ ρ ∈ S.filter (fun ρ => Nat.floor |(shift ρ).im| = k), m' (shift ρ)) =
          ∑ ρ ∈ S.filter (fun ρ => Nat.floor |ρ.im - τ| = k), m ρ := by
      refine Finset.sum_congr ?_ fun ρ _ => ?_
      · ext ρ; simp [shift]
      · dsimp [m', shift]; rw [sub_add_cancel]
    rw [hTermEq]
    let t₁ : ℝ := τ + ((k : ℝ) + 1 / 2)
    let t₂ : ℝ := τ - ((k : ℝ) + 1 / 2)
    have hIncl (ρ : ℂ) (hρ : ρ ∈ S) (hk : Nat.floor |ρ.im - τ| = k) :
        ρ ∈ Goldbach.criticalZeroSlice F t₁ ∨ ρ ∈ Goldbach.criticalZeroSlice F t₂ := by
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
        exact ⟨hpos, hlt, abs_le.mpr ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩, hz⟩
      · right
        rw [abs_of_neg (lt_of_not_ge hsign)] at hlo hhi
        exact ⟨hpos, hlt, abs_le.mpr ⟨by dsimp [t₂]; linarith, by dsimp [t₂]; linarith⟩, hz⟩
    have hSplit :
        (∑ ρ ∈ S.filter (fun ρ => Nat.floor |ρ.im - τ| = k), m ρ) ≤
          (∑ ρ ∈ S.filter (fun ρ => ρ ∈ Goldbach.criticalZeroSlice F t₁), m ρ) +
          (∑ ρ ∈ S.filter (fun ρ => ρ ∈ Goldbach.criticalZeroSlice F t₂), m ρ) := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have hnneg (p : Prop) : 0 ≤ (if p then m ρ else 0) := by
        split_ifs
        · exact Nat.cast_nonneg _
        · exact le_rfl
      by_cases hk : Nat.floor |ρ.im - τ| = k
      · rcases hIncl ρ hρ hk with hp | hn
        · simp only [hk, ite_true, hp]
          exact le_add_of_nonneg_right (hnneg _)
        · simp only [hk, ite_true, hn]
          exact le_add_of_nonneg_left (hnneg _)
      · simp only [hk, ite_false]
        exact add_nonneg (hnneg _) (hnneg _)
    have hLogBound (s : ℝ) (hs : |s| ≤ |τ| + ((k : ℝ) + 1 / 2)) :
        Real.log (2 * (q : ℝ) * (2 + |s|)) ≤ Real.log (2 * qEff * ((k : ℝ) + 2)) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hArg : 2 + |s| ≤ (2 + |τ|) * ((k : ℝ) + 2) := by
        nlinarith [abs_nonneg τ]
      refine Real.log_le_log (by positivity) ?_
      dsimp [qEff]
      calc
        2 * (q : ℝ) * (2 + |s|) ≤ 2 * (q : ℝ) * ((2 + |τ|) * ((k : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hArg (by positivity)
        _ = 2 * ((q : ℝ) * (2 + |τ|)) * ((k : ℝ) + 2) := by ring
    have ht₁ : |t₁| ≤ |τ| + ((k : ℝ) + 1 / 2) := by
      have h1 := abs_add_le τ ((k : ℝ) + 1 / 2)
      have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 / 2 := by positivity
      rw [abs_of_nonneg hk0] at h1
      exact h1
    have ht₂ : |t₂| ≤ |τ| + ((k : ℝ) + 1 / 2) := by
      have h1 := abs_sub τ ((k : ℝ) + 1 / 2)
      have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 / 2 := by positivity
      rw [abs_of_nonneg hk0] at h1
      exact h1
    have hb1 := (hCount' t₁).trans (mul_le_mul_of_nonneg_left (hLogBound t₁ ht₁) hK.le)
    have hb2 := (hCount' t₂).trans (mul_le_mul_of_nonneg_left (hLogBound t₂ ht₂) hK.le)
    exact hSplit.trans ((add_le_add hb1 hb2).trans_eq (by ring))
  calc
    ‖∑ ρ ∈ S, (analyticOrderNatAt F ρ : ℂ) *
        GoldbachSmoothing.kernel x (Real.sqrt x) (shift ρ)‖
        ≤ ∑ ρ ∈ S, ‖(analyticOrderNatAt F ρ : ℂ) *
            GoldbachSmoothing.kernel x (Real.sqrt x) (shift ρ)‖ := norm_sum_le _ _
    _ = ∑ ρ ∈ S, m' (shift ρ) * ‖GoldbachSmoothing.kernel x (Real.sqrt x) (shift ρ)‖ := by
          refine Finset.sum_congr rfl fun ρ _ => ?_
          simp [m', m, shift]
    _ = ∑ w ∈ S', m' w * ‖GoldbachSmoothing.kernel x (Real.sqrt x) w‖ :=
          (Finset.sum_image (f := fun w => m' w * ‖GoldbachSmoothing.kernel x (Real.sqrt x) w‖)
            (fun a _ b _ h => hShiftInj h)).symm
    _ ≤ 256 * (2 * K) * Real.sqrt x * Real.log (2 * qEff * x) ^ 2 :=
          Goldbach.smoothed_zero_sum_le hqEff hx (by positivity) S' m' hm' hRe' hBucket
    _ = 512 * K * Real.sqrt x * Real.log (2 * ((q : ℝ) * (2 + |τ|)) * x) ^ 2 := by
          dsimp [qEff]; ring

/-- Uniform pole-term approximation `kernel x h (1 - iτ) = x^(1 - iτ)/(1 - iτ) + O(h)`,
with NO dependence on `τ`. -/
lemma norm_kernel_at_one_sub_I_mul_sub_main {x h : ℝ} (hx : 0 < x) (hh : 0 < h) (τ : ℝ) :
    ‖GoldbachSmoothing.kernel x h ((1 : ℂ) - (τ : ℂ) * I) -
        ((x : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I)) / ((1 : ℂ) - (τ : ℂ) * I)‖ ≤ h := by
  let s : ℂ := (1 : ℂ) - (τ : ℂ) * I
  have hsRe : s.re = 1 := by simp [s]
  have hsPos : 0 < s.re := by rw [hsRe]; norm_num
  have hsNe : s ≠ 0 := fun h0 => by simp [h0] at hsPos
  have hhC : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hDiff : ∀ y ∈ Set.uIoc x (x + h),
      ‖(y : ℂ) ^ s - (x : ℂ) ^ s‖ ≤ ‖s‖ * h := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hxy : x ≤ y := hy.1.le
    have hF : ∀ v ∈ Set.uIcc x y,
        HasDerivAt (fun t : ℝ => Complex.exp (s * (Real.log t : ℂ)))
          (Complex.exp (s * (Real.log v : ℂ)) * (s * ((v⁻¹ : ℝ) : ℂ))) v := by
      intro v hv
      rw [Set.uIcc_of_le hxy] at hv
      have hvPos : 0 < v := hx.trans_le hv.1
      have hLog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((v⁻¹ : ℝ) : ℂ) v :=
        (Real.hasDerivAt_log hvPos.ne').ofReal_comp
      have hMul : HasDerivAt (fun t : ℝ => s * (Real.log t : ℂ)) (s * ((v⁻¹ : ℝ) : ℂ)) v :=
        hLog.const_mul s
      exact hMul.cexp
    have hCont : ContinuousOn (fun v : ℝ => Complex.exp (s * (Real.log v : ℂ)) * (s * ((v⁻¹ : ℝ) : ℂ)))
        (Set.uIcc x y) := by
      rw [Set.uIcc_of_le hxy]
      have hPos : ∀ v ∈ Set.Icc x y, v ≠ 0 := fun v hv => (hx.trans_le hv.1).ne'
      refine ContinuousOn.mul ?_ (continuousOn_const.mul ?_)
      · exact Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
            (Real.continuousOn_log.mono fun v hv => hPos v hv)))
      · exact Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_inv₀.mono fun v hv => hPos v hv)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hCont.intervalIntegrable
    have hCpow (t : ℝ) (ht : 0 < t) : (t : ℂ) ^ s = Complex.exp (s * (Real.log t : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht.ne'), ← Complex.ofReal_log ht.le, mul_comm]
    rw [hCpow y (hx.trans hy.1), hCpow x hx, ← hFTC]
    have hDerNorm : ∀ v ∈ Set.uIoc x y,
        ‖Complex.exp (s * (Real.log v : ℂ)) * (s * ((v⁻¹ : ℝ) : ℂ))‖ ≤ ‖s‖ := by
      intro v hv
      rw [Set.uIoc_of_le hxy] at hv
      have hvPos : 0 < v := hx.trans hv.1
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hvPos)]
      have hRe : (s * (Real.log v : ℂ)).re = Real.log v := by
        simp [hsRe]
      rw [hRe, Real.exp_log hvPos]
      have : v * (‖s‖ * v⁻¹) = ‖s‖ := by field_simp [hvPos.ne']
      exact le_of_eq this
    calc
      ‖∫ v in x..y, Complex.exp (s * (Real.log v : ℂ)) * (s * ((v⁻¹ : ℝ) : ℂ))‖
          ≤ ‖s‖ * |y - x| := intervalIntegral.norm_integral_le_of_norm_le_const hDerNorm
      _ = ‖s‖ * (y - x) := by rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      _ ≤ ‖s‖ * h := mul_le_mul_of_nonneg_left (by linarith [hy.2]) (norm_nonneg s)
  have hConstInt : (x : ℂ) ^ s / s = (∫ _y : ℝ in x..x + h, (x : ℂ) ^ s) / ((h : ℂ) * s) := by
    rw [intervalIntegral.integral_const, show x + h - x = h by ring, Complex.real_smul]
    field_simp [hhC, hsNe]
  have hContCpow : ContinuousOn (fun y : ℝ => (y : ℂ) ^ s) (Set.uIcc x (x + h)) := by
    rw [Set.uIcc_of_le (by linarith)]
    have hEqOn : Set.EqOn (fun y : ℝ => Complex.exp (s * (Real.log y : ℂ)))
        (fun y : ℝ => (y : ℂ) ^ s) (Set.Icc x (x + h)) := by
      intro y hy
      dsimp only
      have hyPos : 0 < y := hx.trans_le hy.1
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hyPos.ne'),
        ← Complex.ofReal_log hyPos.le, mul_comm]
    have hLogCont : ContinuousOn Real.log (Set.Icc x (x + h)) :=
      Real.continuousOn_log.mono fun y hy => (hx.trans_le hy.1).ne'
    have hExpCont : ContinuousOn (fun y : ℝ => Complex.exp (s * (Real.log y : ℂ)))
        (Set.Icc x (x + h)) :=
      Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hLogCont))
    exact hExpCont.congr fun y hy => (hEqOn hy).symm
  have hSubEq :
      GoldbachSmoothing.kernel x h s - (x : ℂ) ^ s / s =
        (∫ y in x..x + h, ((y : ℂ) ^ s - (x : ℂ) ^ s)) / ((h : ℂ) * s) := by
    rw [GoldbachSmoothing.kernel_eq_interval hsPos, hConstInt, ← sub_div,
      ← intervalIntegral.integral_sub hContCpow.intervalIntegrable intervalIntegrable_const]
  rw [hSubEq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have hIntBound : ‖∫ y in x..x + h, ((y : ℂ) ^ s - (x : ℂ) ^ s)‖ ≤ (‖s‖ * h) * h := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hDiff
    simpa only [show x + h - x = h by ring, abs_of_pos hh] using h1
  calc
    ‖∫ y in x..x + h, ((y : ℂ) ^ s - (x : ℂ) ^ s)‖ / (h * ‖s‖)
        ≤ ((‖s‖ * h) * h) / (h * ‖s‖) :=
          div_le_div_of_nonneg_right hIntBound (by positivity)
    _ = h := by field_simp [hh.ne', norm_ne_zero_iff.mpr hsNe]

/-! ### 3. Modular Contour Helpers and Main Archimedean-Twisted GRH Theorems -/

private lemma shifted_kernel_analytic {x h : ℝ} (hx0 : 0 < x) (hh : 0 < h) (τ : ℝ)
    (lo up : ℝ) :
    AnalyticOnNhd ℂ (fun z => GoldbachSmoothing.kernel x h (z - (τ : ℂ) * I))
      (Icc (9 / 20 : ℝ) 2 ×ℂ Icc lo up) := by
  intro z hz
  have hzRe : (0 : ℝ) < (z - (τ : ℂ) * I).re := by
    have h1 : (9 / 20 : ℝ) ≤ z.re := hz.1.1
    simp only [sub_re, mul_I_re, ofReal_im, neg_zero, sub_zero]
    linarith
  have hSub0 : z - (τ : ℂ) * I ≠ 0 := fun h0 => by simp [h0] at hzRe
  have hShift0 : z - (τ : ℂ) * I + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hre
    linarith
  have hSub : AnalyticAt ℂ (fun w : ℂ => w - (τ : ℂ) * I) z :=
    analyticAt_id.sub analyticAt_const
  have hShift : AnalyticAt ℂ (fun w : ℂ => w - (τ : ℂ) * I + 1) z :=
    hSub.add analyticAt_const
  have hp (a : ℝ) (ha : 0 < a) : AnalyticAt ℂ (fun w : ℂ => (a : ℂ) ^ (w - (τ : ℂ) * I + 1)) z := by
    simp_rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne')]
    exact (analyticAt_const.mul hShift).cexp'
  unfold GoldbachSmoothing.kernel
  exact ((hp (x + h) (add_pos hx0 hh)).sub (hp x hx0)).div
    ((analyticAt_const.mul hSub).mul hShift)
    (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hh.ne') hSub0) hShift0)

private lemma left_vertical_shifted_bound (hGRH : Goldbach.GRH)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ x A L lo up : ℝ)
    (hx : 2 ≤ x) (hA : 0 ≤ A)
    (hbLeft : ∀ t : ℝ, ‖Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      A * Goldbach.logHeight q t)
    (hVertical : ∀ (g : ℝ → ℂ) (x q' A' a b : ℝ), 2 ≤ x → 1 ≤ q' → 0 ≤ A' → Continuous g →
      (∀ t, ‖g t‖ ≤ A' * Real.log (2 * q' * (2 + |t|))) →
      ‖∫ t : ℝ in a..b, g t * GoldbachSmoothing.kernel x (Real.sqrt x) (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        L * A' * Real.sqrt x * Real.log (2 * q' * x) ^ 2) :
    ‖∫ t : ℝ in lo..up,
        Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I) *
          GoldbachSmoothing.kernel x (Real.sqrt x) ((((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I) - (τ : ℂ) * I)‖ ≤
      L * A * Real.sqrt x * Real.log (2 * ((q : ℝ) * (2 + |τ|)) * x) ^ 2 := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqEff : 1 ≤ (q : ℝ) * (2 + |τ|) := by nlinarith [abs_nonneg τ]
  let g : ℝ → ℂ := fun v => Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + ((v + τ : ℝ) : ℂ) * I)
  have hgCont : Continuous g :=
    (Goldbach.contourLog_continuous_left χ hGRH).comp (continuous_id.add continuous_const)
  have hgBound (v : ℝ) : ‖g v‖ ≤ A * Real.log (2 * ((q : ℝ) * (2 + |τ|)) * (2 + |v|)) :=
    (hbLeft (v + τ)).trans (mul_le_mul_of_nonneg_left (log_height_shift_add_le hq v τ) hA)
  have hSub :
      (∫ t : ℝ in lo..up,
        Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I) *
          GoldbachSmoothing.kernel x (Real.sqrt x) ((((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I) - (τ : ℂ) * I)) =
      ∫ v : ℝ in (lo - τ)..(up - τ),
        g v * GoldbachSmoothing.kernel x (Real.sqrt x) (((9 / 20 : ℝ) : ℂ) + (v : ℂ) * I) := by
    rw [← intervalIntegral.integral_comp_sub_right
      (f := fun v => g v * GoldbachSmoothing.kernel x (Real.sqrt x) (((9 / 20 : ℝ) : ℂ) + (v : ℂ) * I))]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [g]
    have h1 : ((t - τ + τ : ℝ) : ℂ) = (t : ℂ) := by ring_nf
    have h2 : ((9 / 20 : ℝ) : ℂ) + ((t - τ : ℝ) : ℂ) * I =
        (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I) - (τ : ℂ) * I := by push_cast; ring
    rw [h1, h2]
  rw [hSub]
  exact hVertical g x ((q : ℝ) * (2 + |τ|)) A (lo - τ) (up - τ) hx hqEff hA hgCont hgBound

private lemma horizontal_shifted_tendsto_zero
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ x B : ℝ) (u : ℕ → ℝ)
    (hx : 2 ≤ x) (hB : 0 ≤ B)
    (huAbs : Tendsto (fun n => |u n|) atTop atTop)
    (huGood : ∀ n, ∀ σ ∈ Icc (9 / 20 : ℝ) 2,
      ‖Goldbach.contourLog χ ((σ : ℂ) + (u n : ℂ) * I)‖ ≤ B * Goldbach.logHeight q (u n) ^ 2) :
    Tendsto (fun n =>
      ∫ σ : ℝ in (9 / 20 : ℝ)..2,
        Goldbach.contourLog χ ((σ : ℂ) + (u n : ℂ) * I) *
          GoldbachSmoothing.kernel x (Real.sqrt x) (((σ : ℂ) + (u n : ℂ) * I) - (τ : ℂ) * I))
      atTop (𝓝 0) := by
  have hx0 : 0 < x := by linarith
  have hh : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  let qEff : ℝ := (q : ℝ) * (2 + |τ|)
  have hqEff : 1 ≤ qEff := by dsimp [qEff]; nlinarith [abs_nonneg τ]
  let fShift : ℂ → ℂ := fun z => Goldbach.contourLog χ (z + (τ : ℂ) * I)
  have hShiftAbs : Tendsto (fun n => |u n - τ|) atTop atTop := by
    have hSub : Tendsto (fun n => |u n| - |τ|) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop (-|τ|) huAbs
    refine Filter.tendsto_atTop_mono (fun n => ?_) hSub
    have := abs_sub_abs_le_abs_sub (u n) τ
    linarith
  have hFShift : ∀ᶠ n in atTop, ∀ σ ∈ Icc (9 / 20 : ℝ) 2,
      ‖fShift ((σ : ℂ) + ((u n - τ : ℝ) : ℂ) * I)‖ ≤
        B * Real.log (2 * qEff * (2 + |u n - τ|)) ^ 2 := by
    refine Eventually.of_forall fun n σ hσ => ?_
    have hEqZ : ((σ : ℂ) + ((u n - τ : ℝ) : ℂ) * I) + (τ : ℂ) * I =
        (σ : ℂ) + (u n : ℂ) * I := by push_cast; ring
    dsimp only [fShift]
    rw [hEqZ]
    have hLog := log_height_shift_le hq (u n) τ
    have hLogSq : Goldbach.logHeight q (u n) ^ 2 ≤ Real.log (2 * qEff * (2 + |u n - τ|)) ^ 2 :=
      pow_le_pow_left₀ (log_height_nonneg hq (u n)) hLog 2
    exact (huGood n σ hσ).trans (mul_le_mul_of_nonneg_left hLogSq hB)
  have hTend := Goldbach.tendsto_horizontal_kernel_integral_zero hx hh (by norm_num) hqEff hB
    fShift (fun n => u n - τ) hShiftAbs hFShift
  refine hTend.congr fun n => ?_
  refine intervalIntegral.integral_congr fun σ _ => ?_
  dsimp only [fShift]
  have h1 : ((σ : ℂ) + ((u n - τ : ℝ) : ℂ) * I) + (τ : ℂ) * I = (σ : ℂ) + (u n : ℂ) * I := by
    push_cast; ring
  have h2 : (σ : ℂ) + ((u n - τ : ℝ) : ℂ) * I = ((σ : ℂ) + (u n : ℂ) * I) - (τ : ℂ) * I := by
    push_cast; ring
  rw [h1, h2]

/-- Smoothed Archimedean-twisted GRH explicit formula, uniform in `q`, `χ`, `τ`, and `X`. -/
theorem uniform_smoothed_archTwist_estimate (hGRH : Goldbach.GRH) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ), 2 ≤ X →
      ‖(∑' n, archTwistedCoeff χ τ n * GoldbachSmoothing.cutoff (X : ℝ) (Real.sqrt X) n) -
        Goldbach.principalFlag χ *
          GoldbachSmoothing.kernel (X : ℝ) (Real.sqrt X) ((1 : ℂ) - (τ : ℂ) * I)‖ ≤
        D * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (2 + |τ|) * (X : ℝ)) ^ 2 := by
  obtain ⟨A, B, hA, hB, hBounds⟩ :=
    Goldbach.dirichlet_contour_bounds hGRH Goldbach.uniform_dirichlet_log_control
  obtain ⟨L, hL, hVertical⟩ := GoldbachSmoothing.norm_left_vertical_integral_le
  obtain ⟨Z, hZ, hResidues⟩ := uniform_smoothed_archTwist_residues hGRH
  let c : ℝ := 1 / (2 * Real.pi)
  refine ⟨c * (L * A) + Z, by dsimp [c]; positivity, ?_⟩
  intro q _ χ τ X hX
  let x : ℝ := X
  let h : ℝ := Real.sqrt x
  let K : ℂ → ℂ := fun z => GoldbachSmoothing.kernel x h (z - (τ : ℂ) * I)
  let F := Goldbach.regularizedL χ
  let δ := Goldbach.principalFlag χ
  let G : ℂ → ℂ := fun z => Goldbach.contourLog χ z * K z
  let right : ℝ → ℂ := fun u =>
    (-logDeriv (DirichletCharacter.LFunction χ) (2 + (u : ℂ) * I)) * K (2 + (u : ℂ) * I)
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx0 : 0 < x := by linarith
  have hh : 0 < h := Real.sqrt_pos.2 hx0
  obtain ⟨hbLeft, hbGood⟩ := hBounds q χ
  let good : ℝ → Prop := fun u =>
    (∀ ρ : ℂ, 0 < ρ.re → F ρ = 0 → ρ.im ≠ u) ∧
      ∀ σ ∈ Icc (9 / 20 : ℝ) 2,
        ‖Goldbach.contourLog χ ((σ : ℂ) + (u : ℂ) * I)‖ ≤ B * Goldbach.logHeight q u ^ 2
  obtain ⟨lo, up, _, hSign, hGood, hLoLimit, hUpLimit, hLoAbs, hUpAbs⟩ :=
    Goldbach.exists_height_sequences good hbGood
  choose S hZeros hInside hReal using
    fun n : ℕ => Goldbach.exists_regularizedL_contourZeros χ hGRH (lo n) (up n)
      (hGood n).1.1 (hGood n).2.1
  let zeros (n : ℕ) : ℂ := ∑ ρ ∈ S n, (analyticOrderNatAt F ρ : ℂ) * K ρ
  let leftInt (n : ℕ) : ℂ :=
    ∫ t : ℝ in lo n..up n, G (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)
  let horizontal (u : ℝ) : ℂ :=
    ∫ σ : ℝ in (9 / 20 : ℝ)..2, G ((σ : ℂ) + (u : ℂ) * I)
  let err (n : ℕ) : ℂ := I * (horizontal (lo n) - horizontal (up n))
  have hRight (u : ℝ) : G (2 + (u : ℂ) * I) = right u := by
    let s : ℂ := 2 + (u : ℂ) * I
    have hsr : s.re = 2 := by simp [s]
    have hne : s ≠ 1 := by
      intro hs
      have e := congrArg Complex.re hs
      rw [hsr, one_re] at e
      norm_num at e
    have hLne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne)
      (by rw [hsr]; norm_num)
    change (-logDeriv F s + δ / (s - 1)) * K s =
      (-logDeriv (DirichletCharacter.LFunction χ) s) * K s
    rw [Goldbach.logDeriv_regularizedL_eq χ hne hLne]
    ring
  have hRint : Integrable right := integrable_archTwist_vertical χ τ hx0 hh
  have hLeftBound (n : ℕ) :
      ‖leftInt n‖ ≤ L * A * Real.sqrt x * Real.log (2 * ((q : ℝ) * (2 + |τ|)) * x) ^ 2 :=
    left_vertical_shifted_bound hGRH χ τ x A L (lo n) (up n) hx hA.le hbLeft hVertical
  have hZeroBound (n : ℕ) :
      ‖zeros n‖ ≤ Z * Real.sqrt x * Real.log (2 * ((q : ℝ) * (2 + |τ|)) * x) ^ 2 :=
    hResidues q χ τ x (S n) hx (hReal n)
  have hHorizLo : Tendsto (fun n => horizontal (lo n)) atTop (𝓝 0) :=
    horizontal_shifted_tendsto_zero χ τ x B lo hx hB.le hLoAbs (fun n => (hGood n).1.2)
  have hHorizUp : Tendsto (fun n => horizontal (up n)) atTop (𝓝 0) :=
    horizontal_shifted_tendsto_zero χ τ x B up hx hB.le hUpAbs (fun n => (hGood n).2.2)
  have hErr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, sub_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => I) atTop (𝓝 I)).mul (hHorizLo.sub hHorizUp)
  have hRect (n : ℕ) : (∫ u : ℝ in lo n..up n, right u) =
      leftInt n + (2 * Real.pi) • (δ * K 1 - zeros n) + err n := by
    have hFanalytic : AnalyticOnNhd ℂ F (Icc (9 / 20 : ℝ) 2 ×ℂ Icc (lo n) (up n)) :=
      (Goldbach.analytic_regularizedL χ).mono (subset_univ _)
    have hKanalytic : AnalyticOnNhd ℂ K (Icc (9 / 20 : ℝ) 2 ×ℂ Icc (lo n) (up n)) :=
      shifted_kernel_analytic hx0 hh τ (lo n) (up n)
    have hr := Goldbach.rectBoundaryIntegral_neg_logDeriv_add_pole_mul F K (S n) δ
      (by norm_num) (by norm_num) (hSign n).1 (hSign n).2 hFanalytic hKanalytic
      (fun z hz => ⟨fun h => (hZeros n z).2 ⟨hz, h⟩, fun h => ((hZeros n z).1 h).2⟩)
      (fun z hz => ⟨(hInside n z hz).1.1, (hInside n z hz).1.2,
        (hInside n z hz).2.1, (hInside n z hz).2.2⟩)
      (fun z _ => Goldbach.regularizedL_analyticOrder_ne_top χ z)
      (Goldbach.regularizedL_ne_zero_at_one χ)
    have hr' := Goldbach.right_vertical_integral_of_rect hr
    change (∫ u : ℝ in lo n..up n, G (((2 : ℝ) : ℂ) + (u : ℂ) * I)) = _ at hr'
    have hIntegral : (∫ u : ℝ in lo n..up n, G (((2 : ℝ) : ℂ) + (u : ℂ) * I)) =
        ∫ u : ℝ in lo n..up n, right u := by
      simp only [ofReal_ofNat, hRight]
    rw [hIntegral] at hr'
    simpa only [Complex.real_smul, ofReal_mul, ofReal_ofNat, leftInt, horizontal, err, zeros,
      G, Goldbach.contourLog] using hr'
  have hf := Goldbach.vertical_contour_error_le hRint hLoLimit hUpLimit hErr
    (Eventually.of_forall hRect) (Eventually.of_forall hLeftBound) (Eventually.of_forall hZeroBound)
  rw [smoothed_archTwist_eq_vertical χ τ hx0 hh]
  change ‖c • (∫ u : ℝ, right u) - δ * K 1‖ ≤ _
  have hQEq : 2 * ((q : ℝ) * (2 + |τ|)) * x = 2 * (q : ℝ) * (2 + |τ|) * (X : ℝ) := by dsimp [x]; ring
  rw [hQEq] at hf
  exact hf.trans_eq (by dsimp [c, x]; ring)

/-- Sharp Archimedean-twisted von Mangoldt truncated sum under GRH. -/
theorem twistedArchMangoldtPrefix (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ), 2 ≤ X →
      ‖(∑ k ∈ Finset.range (X + 1),
          (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q) *
            Complex.exp (-I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ))) -
        (if χ = 1 then
          ((X : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I)) / ((1 : ℂ) - (τ : ℂ) * I) else 0)‖ ≤
      C * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (2 + |τ|) * (X : ℝ)) ^ 2 := by
  obtain ⟨D, hD, hEst⟩ := uniform_smoothed_archTwist_estimate hGRH
  refine ⟨D + 2, by linarith, ?_⟩
  intro q _ χ τ X hX
  let x : ℝ := X
  let h : ℝ := Real.sqrt x
  let L : ℝ := Real.log (2 * (q : ℝ) * (2 + |τ|) * x)
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx0 : 0 < x := by linarith
  have hh : 0 < h := Real.sqrt_pos.2 hx0
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hArg2X : 2 * x ≤ 2 * (q : ℝ) * (2 + |τ|) * x := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) * (2 + |τ|) := by nlinarith [abs_nonneg τ]
    nlinarith
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num) (by linarith))
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hSumEq :
      (∑ k ∈ Finset.range (X + 1),
          (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q) *
            Complex.exp (-I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ))) =
        ∑ k ∈ Finset.range (X + 1), archTwistedCoeff χ τ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = 0
    · subst hk; simp [archTwistedCoeff]
    · simp only [archTwistedCoeff, hk, ↓reduceIte, GoldbachSmoothing.twistedCoefficient,
        Pi.mul_apply, natCast_cpow_neg_I_mul_eq_exp (Nat.pos_of_ne_zero hk) τ]
      ring
  rw [hSumEq]
  let A : ℂ := ∑' n, archTwistedCoeff χ τ n * GoldbachSmoothing.cutoff x h n
  let M : ℂ := Goldbach.principalFlag χ * GoldbachSmoothing.kernel x h ((1 : ℂ) - (τ : ℂ) * I)
  let S : ℂ := ∑ k ∈ Finset.range (X + 1), archTwistedCoeff χ τ k
  let P : ℂ := if χ = 1 then
      ((X : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I)) / ((1 : ℂ) - (τ : ℂ) * I) else 0
  have hXS : ‖S - A‖ ≤ h * L ^ 2 := by
    have hSqrtLe : h ≤ x := by
      calc
        h ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = x := Real.sqrt_sq hx0.le
    have hSharp : ‖A - S‖ ≤ h * Real.log (2 * x) := by
      refine GoldbachSmoothing.norm_cutoff_sub_sharp (archTwistedCoeff χ τ) X hh
        (Real.log_nonneg (by linarith)) fun n hn => ?_
      rw [norm_archTwistedCoeff]
      by_cases hn0 : n = 0
      · subst hn0
        rw [GoldbachSmoothing.twistedCoefficient_zero, norm_zero]
        exact Real.log_nonneg (by linarith)
      · have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        change ‖χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        calc
          ‖χ (n : ZMod q)‖ * ArithmeticFunction.vonMangoldt n
              ≤ 1 * ArithmeticFunction.vonMangoldt n :=
                mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
          _ ≤ Real.log (n : ℝ) := by simpa only [one_mul] using ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log (2 * x) := Real.log_le_log hnR (by linarith)
    calc
      ‖S - A‖ = ‖A - S‖ := norm_sub_rev _ _
      _ ≤ h * Real.log (2 * x) := hSharp
      _ ≤ h * L ^ 2 :=
        mul_le_mul_of_nonneg_left ((Real.log_le_log (by linarith) hArg2X).trans hLsq) hh.le
  have hAM : ‖A - M‖ ≤ D * h * L ^ 2 := hEst q χ τ X hX
  have hMP : ‖M - P‖ ≤ h * L ^ 2 := by
    have hP : P = Goldbach.principalFlag χ *
        (((x : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I)) / ((1 : ℂ) - (τ : ℂ) * I)) := by
      by_cases hχ : χ = 1 <;> simp [P, Goldbach.principalFlag, x, hχ]
    have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
      by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
    rw [hP]
    change ‖Goldbach.principalFlag χ * GoldbachSmoothing.kernel x h ((1 : ℂ) - (τ : ℂ) * I) -
      Goldbach.principalFlag χ * (((x : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I)) / ((1 : ℂ) - (τ : ℂ) * I))‖ ≤ _
    rw [← mul_sub, norm_mul]
    calc
      ‖Goldbach.principalFlag χ‖ *
          ‖GoldbachSmoothing.kernel x h ((1 : ℂ) - (τ : ℂ) * I) -
            ((x : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I)) / ((1 : ℂ) - (τ : ℂ) * I)‖
          ≤ 1 * h := mul_le_mul hFlag (norm_kernel_at_one_sub_I_mul_sub_main hx0 hh τ)
            (norm_nonneg _) zero_le_one
      _ = h * 1 := by ring
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left (hL.trans hLsq) hh.le
  calc
    ‖S - P‖ ≤ ‖S - A‖ + ‖A - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖S - A‖ + (‖A - M‖ + ‖M - P‖) := by
      exact add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
    _ ≤ h * L ^ 2 + (D * h * L ^ 2 + h * L ^ 2) := add_le_add hXS (add_le_add hAM hMP)
    _ = (D + 2) * h * L ^ 2 := by ring

private lemma conj_exp_neg_I_mul_neg (τ r : ℝ) :
    (starRingEnd ℂ) (Complex.exp (-I * ((-τ : ℝ) : ℂ) * (r : ℂ))) =
      Complex.exp (-I * (τ : ℂ) * (r : ℂ)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg,
    neg_neg, neg_mul, mul_neg]

private lemma conj_main_term_neg (τ : ℝ) (X : ℕ) (hX : 2 ≤ X) :
    (starRingEnd ℂ) (((X : ℂ) ^ ((1 : ℂ) - ((-τ : ℝ) : ℂ) * I)) / ((1 : ℂ) - ((-τ : ℝ) : ℂ) * I)) =
      ((X : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I)) / ((1 : ℂ) - (τ : ℂ) * I) := by
  have hx0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXC : (X : ℂ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  rw [map_div₀]
  have hDen : (starRingEnd ℂ) ((1 : ℂ) - ((-τ : ℝ) : ℂ) * I) = (1 : ℂ) - (τ : ℂ) * I := by
    rw [map_sub, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  have hNum : (starRingEnd ℂ) ((X : ℂ) ^ ((1 : ℂ) - ((-τ : ℝ) : ℂ) * I)) =
      (X : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hXC, Complex.cpow_def_of_ne_zero hXC,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hx0.le, ← Complex.exp_conj]
    congr 1
    rw [map_mul, Complex.conj_ofReal, hDen]
  rw [hNum, hDen]

private lemma star_archMangoldt_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ)
    (X : ℕ) (hX : 2 ≤ X) :
    (starRingEnd ℂ) ((∑ k ∈ Finset.range (X + 1),
      (ArithmeticFunction.vonMangoldt k : ℂ) * χ (k : ZMod q) *
        Complex.exp (-I * ((-τ : ℝ) : ℂ) * (Real.log (k : ℝ) : ℂ))) -
      (if χ = 1 then
        ((X : ℂ) ^ ((1 : ℂ) - ((-τ : ℝ) : ℂ) * I)) / ((1 : ℂ) - ((-τ : ℝ) : ℂ) * I) else 0)) =
    (∑ k ∈ Finset.range (X + 1),
      (ArithmeticFunction.vonMangoldt k : ℂ) * star (χ (k : ZMod q)) *
        Complex.exp (-I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ))) -
      (if χ = 1 then
        ((X : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I)) / ((1 : ℂ) - (τ : ℂ) * I) else 0) := by
  rw [map_sub, map_sum]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_mul, Complex.conj_ofReal, conj_exp_neg_I_mul_neg]
    rfl
  · by_cases hχ : χ = 1
    · simp only [hχ, ↓reduceIte]
      exact conj_main_term_neg τ X hX
    · simp only [hχ, ↓reduceIte, map_zero]

private lemma mangoldt_sub_primeWeight_arch_le {q : ℕ} (χ : DirichletCharacter ℂ q) (τ : ℝ)
    (X : ℕ) (hX : 2 ≤ X) :
    ‖(∑ k ∈ Finset.range (X + 1),
        (ArithmeticFunction.vonMangoldt k : ℂ) * star (χ (k : ZMod q)) *
          Complex.exp (-I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ))) -
      (∑ k ∈ Finset.range (X + 1),
        (GoldbachFourthMoment.primeWeight k : ℂ) * star (χ (k : ZMod q)) *
          Complex.exp (-I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ)))‖ ≤
    2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hx : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  rw [← Finset.sum_sub_distrib]
  have hNonneg (k : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt k - GoldbachFourthMoment.primeWeight k := by
    by_cases hk : k.Prime
    · simp [GoldbachFourthMoment.primeWeight, hk, ArithmeticFunction.vonMangoldt_apply_prime hk]
    · simp [GoldbachFourthMoment.primeWeight, hk]
  have hTermLe (k : ℕ) :
      ‖(ArithmeticFunction.vonMangoldt k : ℂ) * star (χ (k : ZMod q)) *
          Complex.exp (-I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ)) -
        (GoldbachFourthMoment.primeWeight k : ℂ) * star (χ (k : ZMod q)) *
          Complex.exp (-I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ))‖ ≤
      ArithmeticFunction.vonMangoldt k - GoldbachFourthMoment.primeWeight k := by
    rw [show (ArithmeticFunction.vonMangoldt k : ℂ) * star (χ (k : ZMod q)) *
          Complex.exp (-I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ)) -
        (GoldbachFourthMoment.primeWeight k : ℂ) * star (χ (k : ZMod q)) *
          Complex.exp (-I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ)) =
        ((ArithmeticFunction.vonMangoldt k - GoldbachFourthMoment.primeWeight k : ℝ) : ℂ) *
          (star (χ (k : ZMod q)) * Complex.exp (-I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ))) by
          push_cast; ring]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hNonneg k),
      norm_star]
    have hExpNorm : ‖Complex.exp (-I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ))‖ = 1 := by
      rw [show -I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ) =
        ((-(τ * Real.log (k : ℝ)) : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hExpNorm, mul_one]
    exact mul_le_of_le_one_right (hNonneg k) (χ.norm_le_one _)
  have hp : Chebyshev.psi (X : ℝ) = ∑ k ∈ Finset.range (X + 1), ArithmeticFunction.vonMangoldt k := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.range_succ_eq_Icc_zero]
  have ht : Chebyshev.theta (X : ℝ) = ∑ k ∈ Finset.range (X + 1), GoldbachFourthMoment.primeWeight k :=
    GoldbachFourthMoment.theta_eq_prime_log_sum X
  calc
    ‖∑ k ∈ Finset.range (X + 1), _‖
        ≤ ∑ k ∈ Finset.range (X + 1),
            (ArithmeticFunction.vonMangoldt k - GoldbachFourthMoment.primeWeight k) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hTermLe k)
    _ = Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ) := by
          rw [Finset.sum_sub_distrib, hp, ht]
    _ ≤ 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := Chebyshev.psi_sub_theta_le (by linarith)

/-- Prime-only Archimedean-twisted Chebyshev truncated sum with `star (χ p) * exp (-I * τ * log p)`,
directly matching the pretentious distance summand. -/
theorem twistedArchPrimeLogPrefix (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ : ℝ) (X : ℕ), 2 ≤ X →
      ‖(∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
          (Real.log (p : ℝ) : ℂ) * star (χ (p : ZMod q)) *
            Complex.exp (-I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))) -
        (if χ = 1 then
          ((X : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I)) / ((1 : ℂ) - (τ : ℂ) * I) else 0)‖ ≤
      C * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (2 + |τ|) * (X : ℝ)) ^ 2 := by
  obtain ⟨C₀, hC₀, hMang⟩ := twistedArchMangoldtPrefix hGRH
  refine ⟨C₀ + 2, by linarith, ?_⟩
  intro q _ χ τ X hX
  let x : ℝ := X
  let L : ℝ := Real.log (2 * (q : ℝ) * (2 + |τ|) * x)
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx0 : 0 < x := by linarith
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hFactor : (2 : ℝ) ≤ 2 * (q : ℝ) * (2 + |τ|) := by nlinarith [abs_nonneg τ]
  have hArg4 : (4 : ℝ) ≤ 2 * (q : ℝ) * (2 + |τ|) * x := by nlinarith
  have hArgX : x ≤ 2 * (q : ℝ) * (2 + |τ|) * x := by nlinarith
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num) hArg4)
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hBase := hMang q χ (-τ) X hX
  rw [abs_neg] at hBase
  have hConjBase :
      ‖(∑ k ∈ Finset.range (X + 1),
          (ArithmeticFunction.vonMangoldt k : ℂ) * star (χ (k : ZMod q)) *
            Complex.exp (-I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ))) -
        (if χ = 1 then
          ((X : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I)) / ((1 : ℂ) - (τ : ℂ) * I) else 0)‖ ≤
      C₀ * Real.sqrt x * L ^ 2 := by
    rw [← star_archMangoldt_eq χ τ X hX, Complex.norm_conj]
    exact hBase
  have hPrimeSumEq :
      (∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
          (Real.log (p : ℝ) : ℂ) * star (χ (p : ZMod q)) *
            Complex.exp (-I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))) =
        ∑ k ∈ Finset.range (X + 1),
          (GoldbachFourthMoment.primeWeight k : ℂ) * star (χ (k : ZMod q)) *
            Complex.exp (-I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ)) := by
    have hFilt : (Finset.Icc 2 X).filter Nat.Prime = (Finset.range (X + 1)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, hp⟩
      · rintro ⟨h1, hp⟩; exact ⟨⟨hp.two_le, by omega⟩, hp⟩
    rw [hFilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.Prime
    · simp [GoldbachFourthMoment.primeWeight, hk]
    · simp [GoldbachFourthMoment.primeWeight, hk]
  have hGapBound :
      ‖(∑ k ∈ Finset.range (X + 1),
          (ArithmeticFunction.vonMangoldt k : ℂ) * star (χ (k : ZMod q)) *
            Complex.exp (-I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ))) -
        (∑ k ∈ Finset.range (X + 1),
          (GoldbachFourthMoment.primeWeight k : ℂ) * star (χ (k : ZMod q)) *
            Complex.exp (-I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ)))‖ ≤
      2 * Real.sqrt x * L ^ 2 :=
    (mangoldt_sub_primeWeight_arch_le χ τ X hX).trans
      (mul_le_mul_of_nonneg_left ((Real.log_le_log hx0 hArgX).trans hLsq) (by positivity))
  rw [hPrimeSumEq]
  let P : ℂ := if χ = 1 then
      ((X : ℂ) ^ ((1 : ℂ) - (τ : ℂ) * I)) / ((1 : ℂ) - (τ : ℂ) * I) else 0
  let S₁ : ℂ := ∑ k ∈ Finset.range (X + 1),
      (ArithmeticFunction.vonMangoldt k : ℂ) * star (χ (k : ZMod q)) *
        Complex.exp (-I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ))
  let S₂ : ℂ := ∑ k ∈ Finset.range (X + 1),
      (GoldbachFourthMoment.primeWeight k : ℂ) * star (χ (k : ZMod q)) *
        Complex.exp (-I * (τ : ℂ) * (Real.log (k : ℝ) : ℂ))
  calc
    ‖S₂ - P‖ ≤ ‖S₂ - S₁‖ + ‖S₁ - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖S₁ - S₂‖ + ‖S₁ - P‖ := by rw [norm_sub_rev]
    _ ≤ 2 * Real.sqrt x * L ^ 2 + C₀ * Real.sqrt x * L ^ 2 := add_le_add hGapBound hConjBase
    _ = (C₀ + 2) * Real.sqrt x * L ^ 2 := by ring

end

end Conjectures.Goldbach.Ogp07.L2
