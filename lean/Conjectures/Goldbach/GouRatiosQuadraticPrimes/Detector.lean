import Mathlib
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.GaussianArith
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.GaussianConv
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.AngularWindow
import Conjectures.Goldbach.GouRatiosQuadraticPrimes.FourierMellin

/-!
# Smooth radial cutoff and exact angular-radial detector

Constructs:
1. Smooth compactly supported radial cutoff `smoothBump a b v` on `(a, b) ⊂ (0, ∞)`
   with transition width `v`, and `radialWeight a b v u := (u : ℂ) * smoothBump a b v u`.
2. Uniform Mellin vertical decay bounds for `mellin (radialWeight a b v)` via
   iterated logarithmic IBP (`FourierMellin.norm_mellin_le_of_compact_pos`), including
   `O((1 + |t|)^(-1))`, `O_N((1 + |t|)^(-1) * (v * |t|)^(-N))`, and `L^1` integral bound
   `O(log(2 / v))`.
3. Exact detector identity (`leqc:detector`) and approximation (`eqc:detector-approx`)
   linking `I_X` to `∑_{n ≥ 1} Λ(n^2 + 1) * smoothBump a b v (n / X)`.
-/

open Complex Real Set Filter Topology MeasureTheory
open scoped FourierTransform SchwartzMap BigOperators

namespace GouQuadPrimes

/-- Smooth bump on `(a, b)` with transition width `v > 0`, taking values in `[0, 1]`,
equal to `0` outside `(a, b)`, and equal to `1` on `[a + v, b - v]`. -/
noncomputable def smoothBump (a b v : ℝ) (u : ℝ) : ℝ :=
  Real.smoothTransition ((u - a) / v) * Real.smoothTransition ((b - u) / v)

/-- Radial weight `W_v(u) = u * Φ_v(u)` (complex-valued). Note that because our
angular window `H` equals `1` identically on `[1 - r₀, 1 + r₀]`, for `[a, b]`
inside `(1 - r₀/4, 1 + r₀/4)` we have `H(1/u) = 1` on `supp Φ_v`, so no division
by `H(1/u)` is needed! -/
noncomputable def radialWeight (a b v : ℝ) (u : ℝ) : ℂ :=
  (u : ℂ) * ((smoothBump a b v u : ℝ) : ℂ)

lemma smoothBump_contDiff (a b v : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothBump a b v) := by
  unfold smoothBump
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (u - a) / v) :=
    (contDiff_id.sub contDiff_const).div_const v
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => (b - u) / v) :=
    (contDiff_const.sub contDiff_id).div_const v
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

lemma radialWeight_contDiff (a b v : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radialWeight a b v) :=
  (Complex.ofRealCLM.contDiff.of_le le_top).mul
    ((Complex.ofRealCLM.contDiff.of_le le_top).comp (smoothBump_contDiff a b v))

lemma smoothBump_nonneg (a b v u : ℝ) : 0 ≤ smoothBump a b v u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma smoothBump_le_one (a b v u : ℝ) : smoothBump a b v u ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg ((u - a) / v)
  have h1 := Real.smoothTransition.le_one ((u - a) / v)
  have h2 := Real.smoothTransition.le_one ((b - u) / v)
  have h3 := Real.smoothTransition.nonneg ((b - u) / v)
  exact mul_le_one₀ h1 h3 h2

lemma smoothBump_eq_zero_of_not_mem {a b v : ℝ} (hv : 0 < v) {u : ℝ}
    (hu : u ∉ Set.Ioo a b) : smoothBump a b v u = 0 := by
  unfold smoothBump
  by_cases h1 : u ≤ a
  · have : (u - a) / v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hv.le
    rw [Real.smoothTransition.zero_of_nonpos this, zero_mul]
  · have h2 : b ≤ u := by
      push Not at h1
      by_contra hlt; push Not at hlt; exact hu ⟨h1, hlt⟩
    have : (b - u) / v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hv.le
    rw [Real.smoothTransition.zero_of_nonpos this, mul_zero]

lemma radialWeight_eq_zero_of_not_mem {a b v : ℝ} (hv : 0 < v) {u : ℝ}
    (hu : u ∉ Set.Ioo a b) : radialWeight a b v u = 0 := by
  simp [radialWeight, smoothBump_eq_zero_of_not_mem hv hu]

lemma smoothBump_eq_one_of_mem {a b v : ℝ} (hv : 0 < v) {u : ℝ}
    (h1 : a + v ≤ u) (h2 : u ≤ b - v) : smoothBump a b v u = 1 := by
  unfold smoothBump
  have ha : 1 ≤ (u - a) / v := by rw [one_le_div hv]; linarith
  have hb : 1 ≤ (b - u) / v := by rw [one_le_div hv]; linarith
  rw [Real.smoothTransition.one_of_one_le ha, Real.smoothTransition.one_of_one_le hb, mul_one]

/-- On `Ioo (a + v) (b - v)`, `smoothBump a b v` is locally constant `1`, so every
derivative of order `k ≥ 1` vanishes there! -/
lemma iteratedDeriv_smoothBump_eq_zero_inner {a b v : ℝ} (hv : 0 < v) {k : ℕ} (hk : 1 ≤ k)
    {u : ℝ} (h1 : a + v < u) (h2 : u < b - v) :
    iteratedDeriv k (smoothBump a b v) u = 0 := by
  have hloc : smoothBump a b v =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨h1, h2⟩] with x hx
    exact smoothBump_eq_one_of_mem hv hx.1.le hx.2.le
  rw [hloc.iteratedDeriv_eq]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  simp [iteratedDeriv_succ', deriv_const]

/-- Uniform bound on `iteratedDeriv k Real.smoothTransition` on `ℝ` (compactly supported derivative!). -/
lemma exists_bound_iteratedDeriv_smoothTransition (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, ‖iteratedDeriv k Real.smoothTransition x‖ ≤ B := by
  rcases k with _ | m
  · refine ⟨2, by norm_num, fun x => ?_⟩
    simp only [iteratedDeriv_zero, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg x)]
    linarith [Real.smoothTransition.le_one x]
  · have hcont : Continuous (iteratedDeriv (m + 1) Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedDeriv (m + 1) (by simp)
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max B 0 + 1, by linarith [le_max_right B 0], fun x => ?_⟩
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · exact (hB x hx).trans (by linarith [le_max_left B 0])
    · have h0 : iteratedDeriv (m + 1) Real.smoothTransition x = 0 := by
        by_cases hneg : x < 0
        · have hloc : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [isOpen_Iio.mem_nhds hneg] with y (hy : y < 0)
            exact Real.smoothTransition.zero_of_nonpos hy.le
          rw [hloc.iteratedDeriv_eq]; simp [iteratedDeriv_succ', deriv_const]
        · push Not at hneg
          have hgt : 1 < x := by
            by_contra hle; push Not at hle; exact hx ⟨hneg, hle⟩
          have hloc : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
            filter_upwards [(isOpen_Ioi (a := (1 : ℝ))).mem_nhds hgt] with y (hy : 1 < y)
            exact Real.smoothTransition.one_of_one_le hy.le
          rw [hloc.iteratedDeriv_eq]; simp [iteratedDeriv_succ', deriv_const]
      rw [h0, norm_zero]; linarith [le_max_right B 0]

/-- Scaling rule for `iteratedDeriv k` of `u ↦ f ((u - a) / v)` and `u ↦ f ((b - u) / v)`. -/
lemma iteratedDeriv_comp_affine_pos {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (a v : ℝ) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun x : ℝ => f ((x - a) / v)) u =
      v⁻¹ ^ k * iteratedDeriv k f ((u - a) / v) := by
  induction k generalizing u with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfn : iteratedDeriv m (fun x : ℝ => f ((x - a) / v)) =
        fun x => v⁻¹ ^ m * iteratedDeriv m f ((x - a) / v) := funext ih
    rw [hfn, deriv_const_mul]
    · have hlin : HasDerivAt (fun x : ℝ => (x - a) / v) v⁻¹ u := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id u).sub_const a).mul_const v⁻¹
      have hd : HasDerivAt (iteratedDeriv m f) (deriv (iteratedDeriv m f) ((u - a) / v)) ((u - a) / v) :=
        (hf.differentiable_iteratedDeriv m (by rw [← WithTop.coe_natCast]; exact WithTop.coe_lt_coe.mpr (ENat.coe_lt_top m)) _).hasDerivAt
      have hcomp := hd.comp u hlin
      have heq : (fun x : ℝ => iteratedDeriv m f ((x - a) / v)) =
          iteratedDeriv m f ∘ fun x : ℝ => (x - a) / v := rfl
      rw [heq, hcomp.deriv, pow_succ']; ring
    · exact ((hf.differentiable_iteratedDeriv m (by rw [← WithTop.coe_natCast]; exact WithTop.coe_lt_coe.mpr (ENat.coe_lt_top m))).comp
        (((differentiable_id.sub_const a).div_const v))) u

lemma iteratedDeriv_comp_affine_neg {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (b v : ℝ) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun x : ℝ => f ((b - x) / v)) u =
      (-v⁻¹) ^ k * iteratedDeriv k f ((b - u) / v) := by
  induction k generalizing u with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfn : iteratedDeriv m (fun x : ℝ => f ((b - x) / v)) =
        fun x => (-v⁻¹) ^ m * iteratedDeriv m f ((b - x) / v) := funext ih
    rw [hfn, deriv_const_mul]
    · have hlin : HasDerivAt (fun x : ℝ => (b - x) / v) (-v⁻¹) u := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_const u b).sub (hasDerivAt_id u)).mul_const v⁻¹
      have hd : HasDerivAt (iteratedDeriv m f) (deriv (iteratedDeriv m f) ((b - u) / v)) ((b - u) / v) :=
        (hf.differentiable_iteratedDeriv m (by rw [← WithTop.coe_natCast]; exact WithTop.coe_lt_coe.mpr (ENat.coe_lt_top m)) _).hasDerivAt
      have hcomp := hd.comp u hlin
      have heq : (fun x : ℝ => iteratedDeriv m f ((b - x) / v)) =
          iteratedDeriv m f ∘ fun x : ℝ => (b - x) / v := rfl
      rw [heq, hcomp.deriv, pow_succ']; ring
    · exact ((hf.differentiable_iteratedDeriv m (by rw [← WithTop.coe_natCast]; exact WithTop.coe_lt_coe.mpr (ENat.coe_lt_top m))).comp
        (((differentiable_const b).sub differentiable_id).div_const v)) u

/-- Uniform derivative bound `‖iteratedDeriv k (smoothBump a b v) u‖ ≤ C_k * v^(-k)` for
`0 < v ≤ (b - a) / 4` (independent of `a, b, v, u`!). -/
lemma norm_iteratedDeriv_smoothBump_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b v u : ℝ), 0 < v → 4 * v ≤ b - a →
      ‖iteratedDeriv k (smoothBump a b v) u‖ ≤ C * v⁻¹ ^ k := by
  obtain ⟨B, hB_pos, hB⟩ := exists_bound_iteratedDeriv_smoothTransition k
  refine ⟨B, hB_pos, fun a b v u hv hgap => ?_⟩
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [iteratedDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (smoothBump_nonneg a b v u)]
    have h0 := hB 0
    -- Wait: `B` could be < 1 if k=0? No, `exists_bound_iteratedDeriv_smoothTransition 0` returned `2`!
    -- Even better: for `u ∈ [a, a + v]`, `b - u ≥ b - a - v ≥ 3v > v`, so factor 2 is identically `1`!
    have h1 := smoothBump_le_one a b v u
    have hB1 : 1 ≤ B := by
      have := hB 1
      simp only [iteratedDeriv_zero, Real.smoothTransition.one_of_one_le le_rfl,
        Real.norm_eq_abs, abs_one] at this
      exact this
    linarith
  · -- Because `4v ≤ b - a`, the transition zones `[a, a+v]` and `[b-v, b]` are disjoint!
    by_cases hleft : u < a + 2 * v
    · -- On `Iio (a + 2v)`, `(b - x) / v ≥ (b - a - 2v) / v ≥ 2 > 1`, so factor 2 is locally `1`!
      have hloc : smoothBump a b v =ᶠ[𝓝 u] fun x => Real.smoothTransition ((x - a) / v) := by
        filter_upwards [isOpen_Iio.mem_nhds hleft] with x (hx : x < a + 2 * v)
        have h1 : 1 ≤ (b - x) / v := by rw [one_le_div hv]; linarith
        simp [smoothBump, Real.smoothTransition.one_of_one_le h1]
      rw [hloc.iteratedDeriv_eq, iteratedDeriv_comp_affine_pos Real.smoothTransition.contDiff a v k u,
        norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv)]
      calc
        v⁻¹ ^ k * ‖iteratedDeriv k Real.smoothTransition ((u - a) / v)‖
          ≤ v⁻¹ ^ k * B := mul_le_mul_of_nonneg_left (hB _) (by positivity)
        _ = B * v⁻¹ ^ k := mul_comm _ _
    · push Not at hleft
      -- On `Ioi (a + v)`, `(x - a) / v ≥ 1`, so factor 1 is locally `1`!
      have hgt : a + v < u := by linarith
      have hloc : smoothBump a b v =ᶠ[𝓝 u] fun x => Real.smoothTransition ((b - x) / v) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with x (hx : a + v < x)
        have h1 : 1 ≤ (x - a) / v := by rw [one_le_div hv]; linarith
        simp [smoothBump, Real.smoothTransition.one_of_one_le h1]
      rw [hloc.iteratedDeriv_eq, iteratedDeriv_comp_affine_neg Real.smoothTransition.contDiff b v k u,
        norm_mul, norm_pow, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv)]
      calc
        v⁻¹ ^ k * ‖iteratedDeriv k Real.smoothTransition ((b - u) / v)‖
          ≤ v⁻¹ ^ k * B := mul_le_mul_of_nonneg_left (hB _) (by positivity)
        _ = B * v⁻¹ ^ k := mul_comm _ _

/-- `L^1` bound for `iteratedDeriv k (smoothBump a b v)` (`k ≥ 1`): supported on two
intervals of length `v`, giving `≤ 2 * C_k * v^(1 - k)`! -/
lemma l1_iteratedDeriv_smoothBump_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b v : ℝ), 0 < v → 4 * v ≤ b - a →
      ∫ u in Set.Ioc a b, ‖iteratedDeriv k (smoothBump a b v) u‖ ≤ C * v⁻¹ ^ (k - 1) := by
  obtain ⟨B, hB_pos, hB⟩ := norm_iteratedDeriv_smoothBump_le k
  refine ⟨2 * B, by positivity, fun a b v hv hgap => ?_⟩
  have hcont : Continuous (fun u : ℝ => ‖iteratedDeriv k (smoothBump a b v) u‖) :=
    ((smoothBump_contDiff a b v).continuous_iteratedDeriv k (by simp)).norm
  have hint_all : IntegrableOn (fun u : ℝ => ‖iteratedDeriv k (smoothBump a b v) u‖)
      (Set.Ioc a b) volume :=
    hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  -- Split `Ioc a b` into `Ioc a (a + v) ∪ Ioc (a + v) (b - v) ∪ Ioc (b - v) b`
  have h1 : a ≤ a + v := by linarith
  have h2 : a + v ≤ b - v := by linarith
  have h3 : b - v ≤ b := by linarith
  have hunion1 : Set.Ioc a b = Set.Ioc a (a + v) ∪ Set.Ioc (a + v) b :=
    (Set.Ioc_union_Ioc_eq_Ioc h1 (by linarith)).symm
  have hunion2 : Set.Ioc (a + v) b = Set.Ioc (a + v) (b - v) ∪ Set.Ioc (b - v) b :=
    (Set.Ioc_union_Ioc_eq_Ioc h2 h3).symm
  rw [hunion1, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hint_all.mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
    (hint_all.mono_set (Set.Ioc_subset_Ioc_left h1))]
  rw [hunion2, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hint_all.mono_set (Set.Ioc_subset_Ioc h1 h3))
    (hint_all.mono_set (Set.Ioc_subset_Ioc_left (by linarith)))]
  have hmid : ∫ u in Set.Ioc (a + v) (b - v), ‖iteratedDeriv k (smoothBump a b v) u‖ = 0 := by
    have hae : ∀ᵐ u ∂(volume.restrict (Set.Ioc (a + v) (b - v))),
        ‖iteratedDeriv k (smoothBump a b v) u‖ = 0 := by
      have hne : ∀ᵐ u ∂(volume.restrict (Set.Ioc (a + v) (b - v))), u ≠ b - v := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hsing : ({b - v} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]; exact volume_singleton
        filter_upwards [hsing] with u hu _; exact hu
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with u hu hne_u
      have hlt : u < b - v := lt_of_le_of_ne hu.2 hne_u
      rw [iteratedDeriv_smoothBump_eq_zero_inner hv hk hu.1 hlt, norm_zero]
    rw [integral_congr_ae hae, integral_zero]
  have hbd_seg : ∀ (c d : ℝ), c ≤ d → d - c = v →
      ∫ u in Set.Ioc c d, ‖iteratedDeriv k (smoothBump a b v) u‖ ≤ B * v⁻¹ ^ (k - 1) := by
    intro c d hcd hlen
    calc
      ∫ u in Set.Ioc c d, ‖iteratedDeriv k (smoothBump a b v) u‖
        ≤ ∫ _ in Set.Ioc c d, B * v⁻¹ ^ k := by
          refine setIntegral_mono_on (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u _ =>
              hB a b v u hv hgap
      _ = v * (B * v⁻¹ ^ k) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, hlen, ENNReal.toReal_ofReal hv.le,
            smul_eq_mul]
      _ = B * v⁻¹ ^ (k - 1) := by
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
          simp only [Nat.succ_sub_one, pow_succ']
          rw [show v * (B * (v⁻¹ * v⁻¹ ^ m)) = (v * v⁻¹) * (B * v⁻¹ ^ m) by ring,
            mul_inv_cancel₀ hv.ne', one_mul]
  have hl := hbd_seg a (a + v) h1 (by ring)
  have hr := hbd_seg (b - v) b h3 (by ring)
  linarith

/-- Structure formula for `eulerDeriv^[N] (radialWeight a b v)`: expressible as a linear
combination of `u^m * iteratedDeriv j (smoothBump a b v) u` (`j ≤ N`), yielding an explicit
`L^1` bound `O_N(v^(-(N-1)))` for `N ≥ 1` and `0 < v ≤ min 1 ((b - a) / 4)`. -/
lemma l1_eulerDeriv_radialWeight_le {a b : ℝ} (ha : 0 < a) (hab : a < b) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v → v ≤ 1 → 4 * v ≤ b - a →
      ∫ u in Set.Ioc a b, ‖eulerDeriv^[N] (radialWeight a b v) u‖ ≤ C * v⁻¹ ^ (N - 1) := by
  -- Prove by induction on `N` the stronger statement: for EVERY `N`, there exist coefficients
  -- `c : Fin (N + 1) → ℝ` (independent of `a, b, v`!) such that
  -- `eulerDeriv^[N] (radialWeight a b v) u = ∑ j : Fin (N + 1), (c j : ℂ) * (u : ℂ) ^ ((j : ℕ) + 1) * (iteratedDeriv j (smoothBump a b v) u : ℂ)`.
  have hpoly : ∀ n : ℕ, ∃ c : Fin (n + 1) → ℕ, ∀ (v u : ℝ),
      eulerDeriv^[n] (radialWeight a b v) u =
        ∑ j : Fin (n + 1), ((c j : ℕ) : ℂ) * (u : ℂ) ^ ((j : ℕ) + 1) *
          ((iteratedDeriv (j : ℕ) (smoothBump a b v) u : ℝ) : ℂ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => 1, fun v u => ?_⟩
      simp [radialWeight]
    | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      -- Applying `u * d/du` to `u^(j+1) * φ^(j)(u)` gives `(j+1) * u^(j+1) * φ^(j)(u) + u^(j+2) * φ^(j+1)(u)`!
      let c' : Fin (m + 2) → ℕ := fun j =>
        (if h : (j : ℕ) < m + 1 then ((j : ℕ) + 1) * c ⟨j, h⟩ else 0) +
        (if h : 0 < (j : ℕ) then c ⟨(j : ℕ) - 1, by omega⟩ else 0)
      refine ⟨c', fun v u => ?_⟩
      rw [Function.iterate_succ_apply', eulerDeriv]
      have hfn : eulerDeriv^[m] (radialWeight a b v) = fun x : ℝ =>
          ∑ j : Fin (m + 1), ((c j : ℕ) : ℂ) * (x : ℂ) ^ ((j : ℕ) + 1) *
            ((iteratedDeriv (j : ℕ) (smoothBump a b v) x : ℝ) : ℂ) := funext (hc v)
      rw [hfn]
      have hderiv_term : ∀ j : Fin (m + 1),
          HasDerivAt (fun x : ℝ => ((c j : ℕ) : ℂ) * (x : ℂ) ^ ((j : ℕ) + 1) *
              ((iteratedDeriv (j : ℕ) (smoothBump a b v) x : ℝ) : ℂ))
            (((c j : ℕ) : ℂ) * ((((j : ℕ) + 1 : ℕ) : ℂ) * (u : ℂ) ^ (j : ℕ) *
                ((iteratedDeriv (j : ℕ) (smoothBump a b v) u : ℝ) : ℂ) +
              (u : ℂ) ^ ((j : ℕ) + 1) *
                ((iteratedDeriv ((j : ℕ) + 1) (smoothBump a b v) u : ℝ) : ℂ))) u := by
        intro j
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ ((j : ℕ) + 1))
            ((((j : ℕ) + 1 : ℕ) : ℂ) * (u : ℂ) ^ (j : ℕ)) u := by
          have := (hasDerivAt_pow ((j : ℕ) + 1) (u : ℂ)).comp_ofReal
          simpa using this
        have h2 : HasDerivAt (fun x : ℝ => ((iteratedDeriv (j : ℕ) (smoothBump a b v) x : ℝ) : ℂ))
            ((iteratedDeriv ((j : ℕ) + 1) (smoothBump a b v) u : ℝ) : ℂ) u := by
          have hd_real : HasDerivAt (iteratedDeriv (j : ℕ) (smoothBump a b v))
              (iteratedDeriv ((j : ℕ) + 1) (smoothBump a b v) u) u := by
            rw [iteratedDeriv_succ]
            exact ((smoothBump_contDiff a b v).differentiable_iteratedDeriv (j : ℕ)
              (by rw [← WithTop.coe_natCast]; exact WithTop.coe_lt_coe.mpr (ENat.coe_lt_top _)) u).hasDerivAt
          exact hd_real.ofReal_comp
        have hmul := (h1.const_mul ((c j : ℕ) : ℂ)).mul h2
        exact hmul.congr_deriv (by ring)
      have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hderiv_term j)
      rw [hsum_d.deriv, Finset.mul_sum]
      -- Split into two sums and reindex the second sum
      have hsplit : ∑ j : Fin (m + 1), (u : ℂ) *
          (((c j : ℕ) : ℂ) * ((((j : ℕ) + 1 : ℕ) : ℂ) * (u : ℂ) ^ (j : ℕ) *
              ((iteratedDeriv (j : ℕ) (smoothBump a b v) u : ℝ) : ℂ) +
            (u : ℂ) ^ ((j : ℕ) + 1) *
              ((iteratedDeriv ((j : ℕ) + 1) (smoothBump a b v) u : ℝ) : ℂ))) =
          (∑ j : Fin (m + 1), ((((j : ℕ) + 1) * c j : ℕ) : ℂ) * (u : ℂ) ^ ((j : ℕ) + 1) *
            ((iteratedDeriv (j : ℕ) (smoothBump a b v) u : ℝ) : ℂ)) +
          (∑ j : Fin (m + 1), ((c j : ℕ) : ℂ) * (u : ℂ) ^ (((j : ℕ) + 1) + 1) *
            ((iteratedDeriv ((j : ℕ) + 1) (smoothBump a b v) u : ℝ) : ℂ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast; rw [pow_succ, pow_succ]; ring
      rw [hsplit]
      have hrhs : ∑ j : Fin (m + 2), ((c' j : ℕ) : ℂ) * (u : ℂ) ^ ((j : ℕ) + 1) *
          ((iteratedDeriv (j : ℕ) (smoothBump a b v) u : ℝ) : ℂ) =
          (∑ j : Fin (m + 2),
            ((if h : (j : ℕ) < m + 1 then ((j : ℕ) + 1) * c ⟨j, h⟩ else 0 : ℕ) : ℂ) *
              (u : ℂ) ^ ((j : ℕ) + 1) * ((iteratedDeriv (j : ℕ) (smoothBump a b v) u : ℝ) : ℂ)) +
          (∑ j : Fin (m + 2),
            ((if h : 0 < (j : ℕ) then c ⟨(j : ℕ) - 1, by omega⟩ else 0 : ℕ) : ℂ) *
              (u : ℂ) ^ ((j : ℕ) + 1) * ((iteratedDeriv (j : ℕ) (smoothBump a b v) u : ℝ) : ℂ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [c']; push_cast; ring
      rw [hrhs]
      congr 1
      · symm; rw [Fin.sum_univ_castSucc]
        simp only [Fin.coe_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
          Nat.cast_zero, zero_mul, add_zero]
      · symm; rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Nat.cast_zero, zero_mul, zero_add,
          Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel]
  obtain ⟨c, hc⟩ := hpoly N
  have hb_pos : 0 < b := lt_trans ha hab
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hterm_bd : ∀ j : Fin (N + 1), ∃ Cj : ℝ, 0 < Cj ∧ ∀ v : ℝ, 0 < v → v ≤ 1 → 4 * v ≤ b - a →
      ∫ u in Set.Ioc a b, ‖((c j : ℕ) : ℂ) * (u : ℂ) ^ ((j : ℕ) + 1) *
        ((iteratedDeriv (j : ℕ) (smoothBump a b v) u : ℝ) : ℂ)‖ ≤ Cj * v⁻¹ ^ (N - 1) := by
    intro j
    rcases eq_or_ne (j : ℕ) 0 with hj0 | hjpos
    · refine ⟨((c j : ℕ) : ℝ) * b ^ ((j : ℕ) + 1) * (b - a) + 1, by positivity, fun v hv hv1 _ => ?_⟩
      have hv_ge : (1 : ℝ) ≤ v⁻¹ := (one_le_inv₀ hv).mpr hv1
      have hpow_ge : (1 : ℝ) ≤ v⁻¹ ^ (N - 1) := one_le_pow₀ hv_ge
      calc
        ∫ u in Set.Ioc a b, ‖((c j : ℕ) : ℂ) * (u : ℂ) ^ ((j : ℕ) + 1) *
            ((iteratedDeriv (j : ℕ) (smoothBump a b v) u : ℝ) : ℂ)‖
          ≤ ∫ _ in Set.Ioc a b, ((c j : ℕ) : ℝ) * b ^ ((j : ℕ) + 1) := by
            refine setIntegral_mono_on
              ((((by fun_prop : Continuous _).mul
                (Complex.continuous_ofReal.comp ((smoothBump_contDiff a b v).continuous_iteratedDeriv _ (by simp)))).norm).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu => ?_
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
              Complex.norm_real, Real.norm_of_nonneg (lt_trans ha hu.1).le, hj0, iteratedDeriv_zero,
              Real.norm_eq_abs, abs_of_nonneg (smoothBump_nonneg a b v u)]
            have hu_pow : u ^ (0 + 1) ≤ b ^ (0 + 1) := pow_le_pow_left₀ (lt_trans ha hu.1).le hu.2 _
            calc
              ((c j : ℕ) : ℝ) * u ^ (0 + 1) * smoothBump a b v u
                ≤ ((c j : ℕ) : ℝ) * b ^ (0 + 1) * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hu_pow (Nat.cast_nonneg _))
                    (smoothBump_le_one a b v u) (smoothBump_nonneg a b v u) (by positivity)
              _ = ((c j : ℕ) : ℝ) * b ^ (0 + 1) := mul_one _
        _ = ((c j : ℕ) : ℝ) * b ^ ((j : ℕ) + 1) * (b - a) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
              smul_eq_mul, mul_comm]
        _ ≤ (((c j : ℕ) : ℝ) * b ^ ((j : ℕ) + 1) * (b - a) + 1) * v⁻¹ ^ (N - 1) := by
            nlinarith [show 0 ≤ ((c j : ℕ) : ℝ) * b ^ ((j : ℕ) + 1) * (b - a) by positivity]
    · obtain ⟨Dj, hDj_pos, hDj⟩ := l1_iteratedDeriv_smoothBump_le (k := (j : ℕ)) (by omega)
      refine ⟨((c j : ℕ) : ℝ) * b ^ ((j : ℕ) + 1) * Dj + 1, by positivity, fun v hv hv1 hgap => ?_⟩
      have hv_ge : (1 : ℝ) ≤ v⁻¹ := (one_le_inv₀ hv).mpr hv1
      have hpow_le : v⁻¹ ^ ((j : ℕ) - 1) ≤ v⁻¹ ^ (N - 1) :=
        pow_le_pow_right₀ hv_ge (by omega)
      calc
        ∫ u in Set.Ioc a b, ‖((c j : ℕ) : ℂ) * (u : ℂ) ^ ((j : ℕ) + 1) *
            ((iteratedDeriv (j : ℕ) (smoothBump a b v) u : ℝ) : ℂ)‖
          ≤ ∫ u in Set.Ioc a b, (((c j : ℕ) : ℝ) * b ^ ((j : ℕ) + 1)) *
              ‖iteratedDeriv (j : ℕ) (smoothBump a b v) u‖ := by
            refine setIntegral_mono_on
              ((((by fun_prop : Continuous _).mul
                (Complex.continuous_ofReal.comp ((smoothBump_contDiff a b v).continuous_iteratedDeriv _ (by simp)))).norm).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
              ((((smoothBump_contDiff a b v).continuous_iteratedDeriv _ (by simp)).norm.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _)
              measurableSet_Ioc fun u hu => ?_
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
              Complex.norm_real, Real.norm_of_nonneg (lt_trans ha hu.1).le]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (lt_trans ha hu.1).le hu.2 _) (Nat.cast_nonneg _))
              (norm_nonneg _)
        _ = (((c j : ℕ) : ℝ) * b ^ ((j : ℕ) + 1)) *
              ∫ u in Set.Ioc a b, ‖iteratedDeriv (j : ℕ) (smoothBump a b v) u‖ := integral_const_mul _ _
        _ ≤ (((c j : ℕ) : ℝ) * b ^ ((j : ℕ) + 1)) * (Dj * v⁻¹ ^ ((j : ℕ) - 1)) :=
            mul_le_mul_of_nonneg_left (hDj a b v hv hgap) (by positivity)
        _ ≤ (((c j : ℕ) : ℝ) * b ^ ((j : ℕ) + 1)) * (Dj * v⁻¹ ^ (N - 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hDj_pos.le) (by positivity)
        _ ≤ (((c j : ℕ) : ℝ) * b ^ ((j : ℕ) + 1) * Dj + 1) * v⁻¹ ^ (N - 1) := by
            have h1 : (1 : ℝ) ≤ v⁻¹ ^ (N - 1) := one_le_pow₀ hv_ge
            nlinarith
  choose Cj hCj_pos hCj using hterm_bd
  refine ⟨(∑ j : Fin (N + 1), Cj j) + 1, by
    have : 0 ≤ ∑ j : Fin (N + 1), Cj j := Finset.sum_nonneg fun j _ => (hCj_pos j).le
    linarith, fun v hv hv1 hgap => ?_⟩
  have hpt : ∀ u ∈ Set.Ioc a b,
      ‖eulerDeriv^[N] (radialWeight a b v) u‖ ≤
        ∑ j : Fin (N + 1), ‖((c j : ℕ) : ℂ) * (u : ℂ) ^ ((j : ℕ) + 1) *
          ((iteratedDeriv (j : ℕ) (smoothBump a b v) u : ℝ) : ℂ)‖ := by
    intro u _
    rw [hc v u]
    exact norm_sum_le _ _
  have hint_j : ∀ j : Fin (N + 1), IntegrableOn (fun u : ℝ =>
      ‖((c j : ℕ) : ℂ) * (u : ℂ) ^ ((j : ℕ) + 1) *
        ((iteratedDeriv (j : ℕ) (smoothBump a b v) u : ℝ) : ℂ)‖) (Set.Ioc a b) volume := fun j =>
    ((((by fun_prop : Continuous _).mul
      (Complex.continuous_ofReal.comp ((smoothBump_contDiff a b v).continuous_iteratedDeriv _ (by simp)))).norm).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hint_lhs : IntegrableOn (fun u : ℝ => ‖eulerDeriv^[N] (radialWeight a b v) u‖)
      (Set.Ioc a b) volume := by
    have hcontN : Continuous (eulerDeriv^[N] (radialWeight a b v)) := by
      have hfn : eulerDeriv^[N] (radialWeight a b v) = fun u : ℝ =>
          ∑ j : Fin (N + 1), ((c j : ℕ) : ℂ) * (u : ℂ) ^ ((j : ℕ) + 1) *
            ((iteratedDeriv (j : ℕ) (smoothBump a b v) u : ℝ) : ℂ) := funext (hc v)
      rw [hfn]
      have hterm_cont : ∀ j : Fin (N + 1), Continuous (fun u : ℝ => ((c j : ℕ) : ℂ) * (u : ℂ) ^ ((j : ℕ) + 1) *
          ((iteratedDeriv (j : ℕ) (smoothBump a b v) u : ℝ) : ℂ)) := fun j =>
        (by fun_prop : Continuous _).mul
          (Complex.continuous_ofReal.comp ((smoothBump_contDiff a b v).continuous_iteratedDeriv _ (by simp)))
      exact (Finset.univ : Finset (Fin (N + 1))).induction_on continuous_const fun a s ha ih => by
        simp only [Finset.sum_insert ha]
        exact (hterm_cont a).add ih
    exact hcontN.norm.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  calc
    ∫ u in Set.Ioc a b, ‖eulerDeriv^[N] (radialWeight a b v) u‖
      ≤ ∫ u in Set.Ioc a b, ∑ j : Fin (N + 1), ‖((c j : ℕ) : ℂ) * (u : ℂ) ^ ((j : ℕ) + 1) *
          ((iteratedDeriv (j : ℕ) (smoothBump a b v) u : ℝ) : ℂ)‖ :=
        setIntegral_mono_on hint_lhs (integrable_finsetSum _ fun j _ => hint_j j) measurableSet_Ioc hpt
    _ = ∑ j : Fin (N + 1), ∫ u in Set.Ioc a b, ‖((c j : ℕ) : ℂ) * (u : ℂ) ^ ((j : ℕ) + 1) *
          ((iteratedDeriv (j : ℕ) (smoothBump a b v) u : ℝ) : ℂ)‖ :=
        integral_finsetSum _ fun j _ => hint_j j
    _ ≤ ∑ j : Fin (N + 1), Cj j * v⁻¹ ^ (N - 1) :=
        Finset.sum_le_sum fun j _ => hCj j v hv hv1 hgap
    _ = (∑ j : Fin (N + 1), Cj j) * v⁻¹ ^ (N - 1) := (Finset.sum_mul _ _ _).symm
    _ ≤ ((∑ j : Fin (N + 1), Cj j) + 1) * v⁻¹ ^ (N - 1) := by
        have : 0 ≤ v⁻¹ ^ (N - 1) := by positivity
        nlinarith

/-- Uniform vertical decay of `mellin (radialWeight a b v)` on any strip `σ₁ ≤ Re s ≤ σ₂`. -/
theorem norm_mellin_radialWeight_le {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (σ₁ σ₂ : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℝ), 0 < v → v ≤ 1 → 4 * v ≤ b - a →
      ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
        ‖mellin (radialWeight a b v) s‖ ≤ C * v⁻¹ ^ (N - 1) / (1 + |s.im|) ^ N := by
  obtain ⟨C0, hC0_pos, hC0⟩ := l1_eulerDeriv_radialWeight_le ha hab 0
  obtain ⟨CN, hCN_pos, hCN⟩ := l1_eulerDeriv_radialWeight_le ha hab N
  let Mpow : ℝ := max (a ^ (σ₁ - 1)) (max (a ^ (σ₂ - 1)) (max (b ^ (σ₁ - 1)) (b ^ (σ₂ - 1))))
  have hMpow_pos : 0 < Mpow := lt_of_lt_of_le (Real.rpow_pos_of_pos ha _) (le_max_left _ _)
  have hpow_le : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
      max (a ^ (s.re - 1)) (b ^ (s.re - 1)) ≤ Mpow := by
    intro s hs1 hs2
    refine max_le ?_ ?_
    · by_cases ha1 : a ≤ 1
      · exact (Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith)).trans (le_max_left _ _)
      · push Not at ha1
        exact (Real.rpow_le_rpow_of_exponent_le ha1.le (by linarith)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
    · by_cases hb1 : b ≤ 1
      · exact (Real.rpow_le_rpow_of_exponent_ge (lt_trans ha hab) hb1 (by linarith)).trans
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      · push Not at hb1
        exact (Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith)).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨2 ^ N * Mpow * (C0 + CN + 1), by positivity, fun v hv hv1 hgap s hs1 hs2 => ?_⟩
  have hv_ge : (1 : ℝ) ≤ v⁻¹ := (one_le_inv₀ hv).mpr hv1
  have hvpow_ge : (1 : ℝ) ≤ v⁻¹ ^ (N - 1) := one_le_pow₀ hv_ge
  by_cases him : |s.im| ≤ 1
  · have h1im : (1 + |s.im|) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
    have hbd0 : ‖mellin (radialWeight a b v) s‖ ≤ Mpow * C0 := by
      have hm_eq : mellin (radialWeight a b v) s =
          ∫ u in Set.Ioc a b, (u : ℂ) ^ (s - 1) * radialWeight a b v u := by
        simp only [mellin, smul_eq_mul]
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
        congr 1; ext u
        by_cases hmem : u ∈ Set.Ioo a b
        · simp [Set.mem_Ioi.mpr (lt_trans ha hmem.1), Set.mem_Ioc.mpr ⟨hmem.1, hmem.2.le⟩]
        · simp [Set.indicator, radialWeight_eq_zero_of_not_mem hv hmem]
      rw [hm_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hcd := (radialWeight_contDiff a b v).continuous
      have hint_rhs : IntegrableOn (fun u : ℝ => Mpow * ‖radialWeight a b v u‖) (Set.Ioc a b) volume :=
        (hcd.norm.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul Mpow
      have hint_lhs : IntegrableOn (fun u : ℝ => ‖(u : ℂ) ^ (s - 1) * radialWeight a b v u‖)
          (Set.Ioc a b) volume := by
        have hc1 : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (s - 1)) (Set.Icc a b) := fun u hu =>
          (ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
            (Or.inl (by simp [lt_of_lt_of_le ha hu.1]))).continuousWithinAt
        have hcont_l : ContinuousOn (fun u : ℝ => ‖(u : ℂ) ^ (s - 1) * radialWeight a b v u‖) (Set.Icc a b) :=
          (hc1.mul hcd.continuousOn).norm
        exact hcont_l.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun u hu => by
        have hu_pos : 0 < u := lt_trans ha hu.1
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]
        have hre : (s - 1).re = s.re - 1 := by simp
        rw [hre]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine le_trans ?_ (hpow_le s hs1 hs2)
        by_cases hsign : 0 ≤ s.re - 1
        · exact (Real.rpow_le_rpow hu_pos.le hu.2 hsign).trans (le_max_right _ _)
        · push Not at hsign
          exact (Real.rpow_le_rpow_of_nonpos ha hu.1.le hsign.le).trans (le_max_left _ _)
      rw [integral_const_mul] at hmono
      have hC0' := hC0 v hv hv1 hgap
      simp only [Function.iterate_zero, id_eq, Nat.zero_sub, pow_zero, mul_one] at hC0'
      exact hmono.trans (mul_le_mul_of_nonneg_left hC0' hMpow_pos.le)
    rw [le_div_iff₀ (by positivity)]
    calc
      ‖mellin (radialWeight a b v) s‖ * (1 + |s.im|) ^ N
        ≤ (Mpow * C0) * 2 ^ N := mul_le_mul hbd0 h1im (by positivity) (by positivity)
      _ = 2 ^ N * Mpow * C0 * 1 := by ring
      _ ≤ (2 ^ N * Mpow * (C0 + CN + 1)) * v⁻¹ ^ (N - 1) := by
          refine mul_le_mul ?_ hvpow_ge zero_le_one (by positivity)
          have : 0 ≤ 2 ^ N * Mpow := by positivity
          nlinarith
  · push Not at him
    have hs_ne : s ≠ 0 := fun h => by rw [h] at him; simp at him; linarith
    have hinv_le : ‖s‖⁻¹ ≤ 2 / (1 + |s.im|) := by
      have h1 := Complex.abs_im_le_norm s
      rw [inv_eq_one_div, div_le_div_iff₀ (norm_pos_iff.mpr hs_ne) (by positivity)]
      linarith
    have hbd := norm_mellin_le_of_compact_pos ha hab (radialWeight_contDiff a b v)
      (fun u hu => radialWeight_eq_zero_of_not_mem hv hu) N hs_ne
    have hpow_inv : ‖s‖⁻¹ ^ N ≤ 2 ^ N / (1 + |s.im|) ^ N := by
      rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hinv_le N
    have hI := hCN v hv hv1 hgap
    calc
      ‖mellin (radialWeight a b v) s‖
        ≤ ‖s‖⁻¹ ^ N * max (a ^ (s.re - 1)) (b ^ (s.re - 1)) *
            ∫ u in Set.Ioc a b, ‖eulerDeriv^[N] (radialWeight a b v) u‖ := hbd
      _ ≤ (2 ^ N / (1 + |s.im|) ^ N) * Mpow * (CN * v⁻¹ ^ (N - 1)) := by
          refine mul_le_mul (mul_le_mul hpow_inv (hpow_le s hs1 hs2) (by positivity) (by positivity))
            hI (setIntegral_nonneg measurableSet_Ioc fun _ _ => norm_nonneg _) (by positivity)
      _ = (2 ^ N * Mpow * CN) * v⁻¹ ^ (N - 1) / (1 + |s.im|) ^ N := by ring
      _ ≤ (2 ^ N * Mpow * (C0 + CN + 1)) * v⁻¹ ^ (N - 1) / (1 + |s.im|) ^ N := by
          gcongr; nlinarith

/-- `L^1` vertical line bound `∫_ℝ ‖mellin (radialWeight a b v) (σ + i t)‖ dt ≤ C * log(2 / v)`. -/
theorem integral_norm_mellin_radialWeight_le {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (σ₁ σ₂ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℝ), 0 < v → v ≤ 1 / 2 → 4 * v ≤ b - a →
      ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ σ₂ →
        Integrable (fun t : ℝ => ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ∧
        (∫ t : ℝ, ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖) ≤
          C * Real.log (2 / v) := by
  obtain ⟨C1, hC1_pos, hC1⟩ := norm_mellin_radialWeight_le ha hab σ₁ σ₂ 1
  obtain ⟨C2, hC2_pos, hC2⟩ := norm_mellin_radialWeight_le ha hab σ₁ σ₂ 2
  refine ⟨4 * C1 + 4 * C2 + 1, by positivity, fun v hv hv2 hgap σ hσ1 hσ2 => ?_⟩
  have hv1 : v ≤ 1 := by linarith
  have hcont : Continuous (fun t : ℝ => ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
    have hdiff := mellin_differentiable_of_compact_pos ha hab (radialWeight_contDiff a b v).continuous
      (fun u hu => radialWeight_eq_zero_of_not_mem hv hu)
    exact (hdiff.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm
  have hbd1 : ∀ t : ℝ, ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C1 / (1 + |t|) := by
    intro t
    have h := hC1 v hv hv1 hgap ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp [hσ1]) (by simp [hσ2])
    simpa using h
  have hbd2 : ∀ t : ℝ, ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      C2 * v⁻¹ / (1 + |t|) ^ 2 := by
    intro t
    have h := hC2 v hv hv1 hgap ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp [hσ1]) (by simp [hσ2])
    simpa using h
  have hint_sq : Integrable (fun t : ℝ => (1 + |t|)⁻¹ ^ 2) := by
    have hcont_sq : Continuous (fun t : ℝ => (1 + |t|)⁻¹ ^ 2) :=
      ((continuous_const.add continuous_abs).inv₀ fun t => (show (0 : ℝ) < 1 + |t| by linarith [abs_nonneg t]).ne').pow 2
    refine integrable_inv_one_add_sq.mono' hcont_sq.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity), inv_pow]
    refine inv_anti₀ (by positivity) ?_
    have : 0 ≤ |t| := abs_nonneg t
    have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
    nlinarith
  have hint_f : Integrable (fun t : ℝ => ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖) := by
    refine (hint_sq.const_mul (C2 * v⁻¹)).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), inv_pow, ← div_eq_mul_inv]
    exact hbd2 t
  refine ⟨hint_f, ?_⟩
  set R : ℝ := v⁻¹
  have hR_ge2 : 2 ≤ R := by
    dsimp [R]; rw [le_inv_comm₀ zero_lt_two hv]; linarith
  have hR_pos : 0 < R := by linarith
  have hlog_ge1 : 1 ≤ Real.log (2 / v) := by
    have h4 : (4 : ℝ) ≤ 2 / v := by rw [le_div_iff₀ hv]; linarith
    have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 / v) := Real.log_le_log (Real.exp_pos 1) (he.trans h4)
  -- Split `ℝ` into `Icc (-R) R`, `Ioi R`, `Iio (-R)`
  have hsplit_all : ∫ t : ℝ, ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ =
      (∫ t in Set.Icc (-R) R, ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖) +
      (∫ t in (Set.Icc (-R) R)ᶜ, ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖) :=
    (integral_add_compl (s := Set.Icc (-R) R) measurableSet_Icc hint_f).symm
  have hcompl_eq : (Set.Icc (-R) R)ᶜ = Set.Iio (-R) ∪ Set.Ioi R := by
    ext t; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    push Not
    constructor
    · intro h; by_cases h1 : t < -R; exact Or.inl h1; exact Or.inr (h (le_of_not_gt h1))
    · rintro (h | h) h1; linarith; exact h
  -- Inner part `[-R, R]`: bounded by `2 * C1 * log(1 + R) ≤ 2 * C1 * log(2 / v)`
  have hinner : ∫ t in Set.Icc (-R) R, ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2 * C1 * Real.log (2 / v) := by
    have hcont1 : Continuous (fun t : ℝ => C1 / (1 + |t|)) :=
      continuous_const.div (continuous_const.add continuous_abs) fun t =>
        (show (0 : ℝ) < 1 + |t| by linarith [abs_nonneg t]).ne'
    have hle1 : ∫ t in Set.Icc (-R) R, ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ∫ t in Set.Icc (-R) R, C1 / (1 + |t|) :=
      setIntegral_mono_on hint_f.integrableOn hcont1.continuousOn.integrableOn_Icc measurableSet_Icc
        fun t _ => hbd1 t
    have heval : ∫ t in Set.Icc (-R) R, C1 / (1 + |t|) = 2 * C1 * Real.log (1 + R) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (b := 0) (hcont1.intervalIntegrable (-R) 0) (hcont1.intervalIntegrable 0 R)]
      have hpos_int : ∫ t in (0 : ℝ)..R, C1 / (1 + |t|) = C1 * Real.log (1 + R) := by
        have heq : Set.EqOn (fun t : ℝ => C1 / (1 + |t|)) (fun t => C1 * (1 + t)⁻¹) (Set.uIcc 0 R) := by
          intro t ht; rw [Set.uIcc_of_le hR_pos.le] at ht
          simp [abs_of_nonneg ht.1, div_eq_mul_inv]
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
        have hftc : ∫ t in (0 : ℝ)..R, (1 + t)⁻¹ = Real.log (1 + R) - Real.log (1 + 0) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (1 + t)) ?_ ?_
          · intro t ht; rw [Set.uIcc_of_le hR_pos.le] at ht
            have hd := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log
              (show (0 : ℝ) < 1 + t by linarith [ht.1]).ne'
            simpa using hd
          · exact (continuousOn_const.add continuousOn_id).inv₀ (fun t ht => by
              rw [Set.uIcc_of_le hR_pos.le] at ht; exact (show (0 : ℝ) < 1 + t by linarith [ht.1]).ne') |>.intervalIntegrable
        rw [hftc]; simp
      have hneg_int : ∫ t in (-R)..(0 : ℝ), C1 / (1 + |t|) = C1 * Real.log (1 + R) := by
        have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) (f := fun t => C1 / (1 + |t|))
        simp only [neg_zero, abs_neg] at hcomp
        rw [← hcomp, hpos_int]
      rw [hneg_int, hpos_int]; ring
    have hlog_le : Real.log (1 + R) ≤ Real.log (2 / v) := by
      refine Real.log_le_log (by positivity) ?_
      have : 2 / v = 2 * R := by dsimp [R]; rw [div_eq_mul_inv]
      rw [this]; linarith
    calc
      ∫ t in Set.Icc (-R) R, ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ 2 * C1 * Real.log (1 + R) := by linarith [hle1, heval]
      _ ≤ 2 * C1 * Real.log (2 / v) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
  -- Outer part `(-R, R)ᶜ`: bounded by `2 * C2 * v⁻¹ * (1 / R) = 2 * C2 ≤ 2 * C2 * log(2 / v)`
  have houter : ∫ t in (Set.Icc (-R) R)ᶜ, ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2 * C2 * Real.log (2 / v) := by
    rw [hcompl_eq, setIntegral_union (Set.disjoint_left.mpr fun t ht1 ht2 => by
        simp only [Set.mem_Iio, Set.mem_Ioi] at ht1 ht2; linarith) measurableSet_Ioi
      hint_f.integrableOn hint_f.integrableOn]
    have htail_pos : ∀ sgn : ℝ, |sgn| = 1 →
        ∫ t in Set.Ioi R, ‖mellin (radialWeight a b v) ((σ : ℂ) + ((sgn * t : ℝ) : ℂ) * Complex.I)‖ ≤ C2 := by
      intro sgn hsgn
      have hint_pow : IntegrableOn (fun t : ℝ => C2 * R * t ^ (-2 : ℝ)) (Set.Ioi R) volume :=
        (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hR_pos).const_mul (C2 * R)
      have hmono : ∫ t in Set.Ioi R, ‖mellin (radialWeight a b v) ((σ : ℂ) + ((sgn * t : ℝ) : ℂ) * Complex.I)‖ ≤
          ∫ t in Set.Ioi R, C2 * R * t ^ (-2 : ℝ) := by
        refine setIntegral_mono_on ?_ hint_pow measurableSet_Ioi fun t (ht : R < t) => ?_
        · have hsgn_ne : sgn ≠ 0 := fun h => by rw [h, abs_zero] at hsgn; norm_num at hsgn
          exact (hint_f.comp_mul_left' hsgn_ne).integrableOn
        · have ht_pos : 0 < t := lt_trans hR_pos ht
          have h1 := hbd2 (sgn * t)
          rw [abs_mul, hsgn, one_mul, abs_of_pos ht_pos] at h1
          refine h1.trans ?_
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast,
            div_eq_mul_inv, show C2 * R * (t ^ 2)⁻¹ = C2 * v⁻¹ * (t ^ 2)⁻¹ from rfl]
          gcongr; linarith
      have heval_rpow : ∫ t in Set.Ioi R, C2 * R * t ^ (-2 : ℝ) = C2 := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hR_pos]
        have h1 : (-2 : ℝ) + 1 = -1 := by norm_num
        rw [h1, Real.rpow_neg_one]
        field_simp [hR_pos.ne']
      linarith
    have hpos_part : ∫ t in Set.Ioi R, ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C2 := by
      simpa using htail_pos 1 (by norm_num)
    have hneg_part : ∫ t in Set.Iio (-R), ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C2 := by
      rw [← MeasureTheory.integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
      have h := htail_pos (-1) (by norm_num)
      simpa using h
    have h2C2 : 2 * C2 ≤ 2 * C2 * Real.log (2 / v) := by nlinarith
    linarith
  rw [hsplit_all]
  nlinarith

/-- High-frequency vertical tail bound for `mellin (radialWeight a b v)` weighted by `(1 + |t|)^A`. -/
theorem tail_integral_mellin_radialWeight_le {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (σ₁ σ₂ : ℝ) (A M : ℕ) (hAM : A + 2 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : ℝ), 0 < v → v ≤ 1 → 4 * v ≤ b - a →
      ∀ σ : ℝ, σ₁ ≤ σ → σ ≤ σ₂ → ∀ T : ℝ, 1 ≤ T →
        IntegrableOn (fun t : ℝ => ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|) ^ A)
          (Set.Icc (-T) T)ᶜ volume ∧
        (∫ t in (Set.Icc (-T) T)ᶜ,
            ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|) ^ A) ≤
          C * v⁻¹ ^ (M - 1) * T ^ ((A : ℝ) + 1 - (M : ℝ)) := by
  obtain ⟨CM, hCM_pos, hCM⟩ := norm_mellin_radialWeight_le ha hab σ₁ σ₂ M
  refine ⟨2 * CM + 1, by positivity, fun v hv hv1 hgap σ hσ1 hσ2 T hT => ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hexp_lt : ((A : ℝ) - (M : ℝ)) < -1 := by
    have : (A : ℝ) + 2 ≤ (M : ℝ) := by exact_mod_cast hAM
    linarith
  have hpt : ∀ t : ℝ, T < |t| →
      ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|) ^ A ≤
        CM * v⁻¹ ^ (M - 1) * |t| ^ ((A : ℝ) - (M : ℝ)) := by
    intro t ht
    have ht_pos : 0 < |t| := lt_trans hT_pos ht
    have h1 := hCM v hv hv1 hgap ((σ : ℂ) + (t : ℂ) * Complex.I) (by simp [hσ1]) (by simp [hσ2])
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at h1
    have hdiv : (1 + |t|) ^ A / (1 + |t|) ^ M = (1 + |t|) ^ ((A : ℝ) - (M : ℝ)) := by
      rw [← Real.rpow_natCast (1 + |t|) A, ← Real.rpow_natCast (1 + |t|) M, ← Real.rpow_sub (by positivity)]
    have hle_pow : (1 + |t|) ^ ((A : ℝ) - (M : ℝ)) ≤ |t| ^ ((A : ℝ) - (M : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) (by linarith)
    calc
      ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|) ^ A
        ≤ (CM * v⁻¹ ^ (M - 1) / (1 + |t|) ^ M) * (1 + |t|) ^ A :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = CM * v⁻¹ ^ (M - 1) * ((1 + |t|) ^ A / (1 + |t|) ^ M) := by ring
      _ = CM * v⁻¹ ^ (M - 1) * (1 + |t|) ^ ((A : ℝ) - (M : ℝ)) := by rw [hdiv]
      _ ≤ CM * v⁻¹ ^ (M - 1) * |t| ^ ((A : ℝ) - (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hle_pow (by positivity)
  have hcont : Continuous (fun t : ℝ =>
      ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|) ^ A) := by
    have hdiff := mellin_differentiable_of_compact_pos ha hab (radialWeight_contDiff a b v).continuous
      (fun u hu => radialWeight_eq_zero_of_not_mem hv hu)
    exact ((hdiff.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).norm).mul
      ((continuous_const.add continuous_abs).pow A)
  have hint_pos_side : IntegrableOn (fun t : ℝ =>
      ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|) ^ A) (Set.Ioi T) volume := by
    have hdom := (integrableOn_Ioi_rpow_of_lt hexp_lt hT_pos).const_mul (CM * v⁻¹ ^ (M - 1))
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T < t)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
    have habs : |t| = t := abs_of_pos (lt_trans hT_pos ht)
    simpa [habs] using hpt t (by rwa [habs])
  have hint_neg_side : IntegrableOn (fun t : ℝ =>
      ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|) ^ A) (Set.Iio (-T)) volume := by
    have hdom_pos : IntegrableOn (fun t : ℝ => CM * v⁻¹ ^ (M - 1) * t ^ ((A : ℝ) - (M : ℝ)))
        (Set.Ioi T) volume :=
      (integrableOn_Ioi_rpow_of_lt hexp_lt hT_pos).const_mul (CM * v⁻¹ ^ (M - 1))
    have hdom_neg : IntegrableOn (fun t : ℝ => CM * v⁻¹ ^ (M - 1) * |t| ^ ((A : ℝ) - (M : ℝ)))
        (Set.Iio (-T)) volume := by
      have hmap : IntegrableOn (fun t : ℝ => CM * v⁻¹ ^ (M - 1) * |t| ^ ((A : ℝ) - (M : ℝ)))
          (Set.Ioi T) volume :=
        hdom_pos.congr_fun (fun t (ht : T < t) => by rw [abs_of_pos (lt_trans hT_pos ht)]) measurableSet_Ioi
      have hneg := (hmap.integrable_indicator measurableSet_Ioi).comp_neg
      have heq : (fun t : ℝ => Set.indicator (Set.Ioi T)
          (fun x : ℝ => CM * v⁻¹ ^ (M - 1) * |x| ^ ((A : ℝ) - (M : ℝ))) (-t)) =
          Set.indicator (Set.Iio (-T)) (fun t : ℝ => CM * v⁻¹ ^ (M - 1) * |t| ^ ((A : ℝ) - (M : ℝ))) := by
        ext t
        by_cases ht : t < -T
        · have h1 : -t ∈ Set.Ioi T := by simp [Set.mem_Ioi]; linarith
          simp [Set.indicator_of_mem h1, Set.indicator_of_mem (Set.mem_Iio.mpr ht)]
        · have h1 : -t ∉ Set.Ioi T := by simp [Set.mem_Ioi]; linarith
          simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show t ∉ Set.Iio (-T) from ht)]
      rw [heq] at hneg
      exact (MeasureTheory.integrable_indicator_iff measurableSet_Iio).mp hneg
    refine hdom_neg.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t (ht : t < -T)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
    have habs : T < |t| := by rw [abs_of_neg (by linarith)]; linarith
    exact hpt t habs
  have hcompl : (Set.Icc (-T) T)ᶜ = Set.Iio (-T) ∪ Set.Ioi T := by
    ext t; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    push Not
    constructor
    · intro h; by_cases h1 : t < -T; exact Or.inl h1; exact Or.inr (h (le_of_not_gt h1))
    · rintro (h | h) h1; linarith; exact h
  have hint_compl : IntegrableOn (fun t : ℝ =>
      ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|) ^ A)
      (Set.Icc (-T) T)ᶜ volume := by
    rw [hcompl]; exact hint_neg_side.union hint_pos_side
  refine ⟨hint_compl, ?_⟩
  rw [hcompl, setIntegral_union (Set.disjoint_left.mpr fun t ht1 ht2 => by
      simp only [Set.mem_Iio, Set.mem_Ioi] at ht1 ht2; linarith) measurableSet_Ioi
    hint_neg_side hint_pos_side]
  have heval_rpow : ∫ t in Set.Ioi T, CM * v⁻¹ ^ (M - 1) * t ^ ((A : ℝ) - (M : ℝ)) ≤
      CM * v⁻¹ ^ (M - 1) * T ^ ((A : ℝ) + 1 - (M : ℝ)) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp_lt hT_pos]
    have hden_ge : 1 ≤ -((A : ℝ) + 1 - (M : ℝ)) := by
      have : (A : ℝ) + 2 ≤ (M : ℝ) := by exact_mod_cast hAM
      linarith
    have hexp_eq : ((A : ℝ) - (M : ℝ)) + 1 = (A : ℝ) + 1 - (M : ℝ) := by ring
    have hrw : -T ^ ((A : ℝ) + 1 - (M : ℝ)) / ((A : ℝ) + 1 - (M : ℝ)) =
        T ^ ((A : ℝ) + 1 - (M : ℝ)) / (-((A : ℝ) + 1 - (M : ℝ))) := by
      have hne : (A : ℝ) + 1 - (M : ℝ) ≠ 0 := by linarith
      field_simp [hne]
    rw [hexp_eq, hrw]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_self (Real.rpow_nonneg hT_pos.le _) hden_ge
  have hpos_le : ∫ t in Set.Ioi T,
      ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|) ^ A ≤
      CM * v⁻¹ ^ (M - 1) * T ^ ((A : ℝ) + 1 - (M : ℝ)) := by
    refine le_trans (setIntegral_mono_on hint_pos_side
      ((integrableOn_Ioi_rpow_of_lt hexp_lt hT_pos).const_mul (CM * v⁻¹ ^ (M - 1))) measurableSet_Ioi
      fun t (ht : T < t) => ?_) heval_rpow
    have habs : |t| = t := abs_of_pos (lt_trans hT_pos ht)
    simpa [habs] using hpt t (by rwa [habs])
  have hneg_le : ∫ t in Set.Iio (-T),
      ‖mellin (radialWeight a b v) ((σ : ℂ) + (t : ℂ) * Complex.I)‖ * (1 + |t|) ^ A ≤
      CM * v⁻¹ ^ (M - 1) * T ^ ((A : ℝ) + 1 - (M : ℝ)) := by
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    refine le_trans (setIntegral_mono_on ?_
      ((integrableOn_Ioi_rpow_of_lt hexp_lt hT_pos).const_mul (CM * v⁻¹ ^ (M - 1))) measurableSet_Ioi
      fun t (ht : T < t) => ?_) heval_rpow
    · have hneg := (hint_neg_side.integrable_indicator measurableSet_Iio).comp_neg
      have heq : (fun t : ℝ => Set.indicator (Set.Iio (-T))
          (fun x : ℝ => ‖mellin (radialWeight a b v) ((σ : ℂ) + (x : ℂ) * Complex.I)‖ * (1 + |x|) ^ A) (-t)) =
          Set.indicator (Set.Ioi T) (fun t : ℝ =>
            ‖mellin (radialWeight a b v) ((σ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ * (1 + |-t|) ^ A) := by
        ext t
        by_cases ht : T < t
        · have h1 : -t ∈ Set.Iio (-T) := by simp [Set.mem_Iio]; linarith
          simp [Set.indicator_of_mem h1, Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
        · have h1 : -t ∉ Set.Iio (-T) := by simp [Set.mem_Iio]; linarith
          simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show t ∉ Set.Ioi T from ht)]
      rw [heq] at hneg
      exact (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mp hneg
    · have habs : |-t| = t := by rw [abs_neg, abs_of_pos (lt_trans hT_pos ht)]
      simpa [habs] using hpt (-t) (by rwa [habs])
  have hnn : 0 ≤ v⁻¹ ^ (M - 1) * T ^ ((A : ℝ) + 1 - (M : ℝ)) := by positivity
  nlinarith

/-- Angle `θ(z) = arctan(im z / re z) ∈ [0, π / 2)` for `z ∈ Q1`. -/
noncomputable def angleQ1 (z : Q1) : ℝ :=
  Real.arctan ((z.1.im : ℝ) / (z.1.re : ℝ))

lemma angleQ1_nonneg (z : Q1) : 0 ≤ angleQ1 z := by
  unfold angleQ1
  refine Real.arctan_nonneg.mpr (div_nonneg ?_ ?_)
  · exact_mod_cast z.2.2
  · exact_mod_cast (show (0 : ℤ) ≤ z.1.re by linarith [z.2.1])

lemma angleQ1_lt_pi_div_two (z : Q1) : angleQ1 z < Real.pi / 2 :=
  Real.arctan_lt_pi_div_two _

lemma xiCharZ_eq_cexp_angleQ1 (k : ℤ) (z : Q1) :
    xiCharZ k z.1 = Complex.exp (((4 * (k : ℝ) * angleQ1 z : ℝ) : ℂ) * Complex.I) := by
  have hx : (0 : ℝ) < (z.1.re : ℝ) := by exact_mod_cast (show (0 : ℤ) < z.1.re by linarith [z.2.1])
  set r : ℝ := Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ)
  have hr2 : r ^ 2 = (z.1.re : ℝ) ^ 2 + (z.1.im : ℝ) ^ 2 := by
    dsimp [r]
    rw [Real.sq_sqrt (Nat.cast_nonneg _), ← Int.cast_natCast (R := ℝ),
      GaussianInt.abs_natCast_norm, norm_gaussian_eq]
    push_cast; ring
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast isQ1_natAbs_norm_pos z.2)
  have h1sq : 1 + ((z.1.im : ℝ) / (z.1.re : ℝ)) ^ 2 = (r / (z.1.re : ℝ)) ^ 2 := by
    field_simp [hx.ne']; linarith
  have hsqrt : Real.sqrt (1 + ((z.1.im : ℝ) / (z.1.re : ℝ)) ^ 2) = r / (z.1.re : ℝ) := by
    rw [h1sq, Real.sqrt_sq (div_nonneg hr_pos.le hx.le)]
  have hcos : r * Real.cos (angleQ1 z) = (z.1.re : ℝ) := by
    unfold angleQ1; rw [Real.cos_arctan, hsqrt]; field_simp [hx.ne', hr_pos.ne']
  have hsin : r * Real.sin (angleQ1 z) = (z.1.im : ℝ) := by
    unfold angleQ1; rw [Real.sin_arctan, hsqrt]; field_simp [hx.ne', hr_pos.ne']
  have hlat : lat (z.1.re, z.1.im) = (r : ℂ) * Complex.exp ((angleQ1 z : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp only [lat, Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact hcos.symm
    · simp only [lat, Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero]
      simpa using hsin.symm
  have hstar : star (lat (z.1.re, z.1.im)) = (r : ℂ) * Complex.exp (-((angleQ1 z : ℂ) * Complex.I)) := by
    rw [hlat, Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp
  have hdiv : lat (z.1.re, z.1.im) / star (lat (z.1.re, z.1.im)) =
      Complex.exp (((2 * angleQ1 z : ℝ) : ℂ) * Complex.I) := by
    rw [hstar, hlat, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
      ← Complex.exp_sub]
    congr 1; push_cast; ring
  have hlat_eq : GaussianInt.toComplex z.1 = lat (z.1.re, z.1.im) := by
    simp [GaussianInt.toComplex, lat]
  have hxi : xiCharZ k z.1 = (lat (z.1.re, z.1.im) / star (lat (z.1.re, z.1.im))) ^ (2 * k) := by
    unfold xiCharZ
    rw [if_neg (isQ1_ne_zero z.2), hlat_eq]
  rw [hxi, hdiv, ← Complex.exp_int_mul]
  congr 1; push_cast; ring

/-- Angular Poisson summation for any `w : AngularWindowData J δ`, `K > 0`, and `θ : ℝ`. -/
lemma poisson_angular {J : ℕ} {δ : ℝ} (w : AngularWindowData J δ) {K : ℝ} (hK : 0 < K) (θ : ℝ) :
    (∑' k : ℤ, w.g ((k : ℝ) / K) * Complex.exp (((4 * (k : ℝ) * θ : ℝ) : ℂ) * Complex.I)) =
      (K : ℂ) * ∑' j : ℤ, (w.H (K * ((j : ℝ) - 2 * θ / Real.pi)) : ℂ) := by
  let f : ℝ → ℂ := fun u => w.g (u / K) * Complex.exp (((4 * u * θ : ℝ) : ℂ) * Complex.I)
  have hf_cont : Continuous f :=
    (w.g.continuous.comp (continuous_id.div_const K)).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const))
  have hf_decay : f =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
    have hg_dec := w.g.isBigO_cocompact_rpow (-2 : ℝ)
    have hcomp : (fun x : ℝ => w.g (x / K)) =O[cocompact ℝ] fun x : ℝ => |x / K| ^ (-2 : ℝ) := by
      refine hg_dec.comp_tendsto ?_
      have hne : K⁻¹ ≠ 0 := inv_ne_zero hK.ne'
      have hcc : Tendsto (Homeomorph.mulRight₀ K⁻¹ hne) (cocompact ℝ) (cocompact ℝ) :=
        (Homeomorph.mulRight₀ K⁻¹ hne).map_cocompact.le
      have heq : (Homeomorph.mulRight₀ K⁻¹ hne : ℝ → ℝ) = fun x => x / K := by
        ext x; change x * K⁻¹ = x / K; rw [div_eq_mul_inv]
      rwa [heq] at hcc
    have hpow_eq : (fun x : ℝ => |x / K| ^ (-2 : ℝ)) =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound (K ^ (2 : ℝ)) (Filter.Eventually.of_forall fun x => ?_)
      rw [abs_div, abs_of_pos hK, Real.div_rpow (abs_nonneg x) hK.le, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), div_eq_mul_inv, Real.rpow_neg hK.le, inv_inv, mul_comm]
    refine Asymptotics.IsBigO.trans ?_ (hcomp.trans hpow_eq)
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp, show (((4 * x * θ : ℝ) : ℂ) * Complex.I).re = 0 by simp,
      Real.exp_zero, mul_one, one_mul]
  have hFf_eval : ∀ j : ℝ, 𝓕 f j = (K : ℂ) * (w.H (K * (j - 2 * θ / Real.pi)) : ℂ) := by
    intro j
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hrew : ∀ u : ℝ, Complex.exp (((-2 * Real.pi * u * j : ℝ) : ℂ) * Complex.I) • f u =
        (fun y : ℝ => Complex.exp (((-2 * Real.pi * y * (K * (j - 2 * θ / Real.pi)) : ℝ) : ℂ) * Complex.I) • w.g y) (u / K) := by
      intro u
      dsimp only [f]
      simp only [smul_eq_mul]
      rw [mul_comm (w.g (u / K)), ← mul_assoc, ← Complex.exp_add]
      congr 2
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hK0 : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK.ne'
      push_cast
      field_simp [hpi, hK0]
      ring
    simp_rw [hrew]
    have hsub := Measure.integral_comp_div (fun y : ℝ =>
      Complex.exp (((-2 * Real.pi * y * (K * (j - 2 * θ / Real.pi)) : ℝ) : ℂ) * Complex.I) • w.g y) K
    rw [hsub, abs_of_pos hK, Complex.real_smul]
    have hfour : ∫ y : ℝ, Complex.exp (((-2 * Real.pi * y * (K * (j - 2 * θ / Real.pi)) : ℝ) : ℂ) * Complex.I) • w.g y =
        (w.H (K * (j - 2 * θ / Real.pi)) : ℂ) := by
      rw [← Real.fourier_real_eq_integral_exp_smul]
      have h1 := congrFun (SchwartzMap.fourier_coe w.g) (K * (j - 2 * θ / Real.pi))
      rw [← h1, w.fourier_g, w.Hs_eq]
    rw [hfour]
  have hFf_summ : Summable (fun j : ℤ => 𝓕 f j) := by
    obtain ⟨M, hM⟩ := w.H_compact.isBounded.subset_closedBall (0 : ℝ)
    let R : ℕ := Nat.ceil ((max M 0) / K + |2 * θ / Real.pi|) + 1
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(R : ℤ)) (R : ℤ)) fun j hj => ?_
    rw [hFf_eval j, mul_eq_zero]; right; simp only [Complex.ofReal_eq_zero]
    by_contra hne
    have hmem : K * ((j : ℝ) - 2 * θ / Real.pi) ∈ Metric.closedBall (0 : ℝ) M := hM (subset_tsupport _ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hK] at hmem
    have h1 : |(j : ℝ) - 2 * θ / Real.pi| ≤ max M 0 / K := by
      rw [le_div_iff₀ hK]; linarith [le_max_left M 0]
    have h2 : |(j : ℝ)| ≤ max M 0 / K + |2 * θ / Real.pi| := by
      have := abs_sub_abs_le_abs_sub (j : ℝ) (2 * θ / Real.pi)
      linarith
    have h3 : |(j : ℝ)| < (R : ℝ) := by
      have := Nat.le_ceil ((max M 0) / K + |2 * θ / Real.pi|)
      dsimp only [R]; push_cast; linarith
    have hj_mem : j ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
      rw [Finset.mem_Icc]
      have hlt := abs_lt.mp h3
      constructor
      · exact_mod_cast (by push_cast; linarith : ((-(R : ℤ) : ℤ) : ℝ) ≤ (j : ℝ))
      · exact_mod_cast (by push_cast; linarith : (j : ℝ) ≤ ((R : ℤ) : ℝ))
    exact hj hj_mem
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hf_cont one_lt_two hf_decay hFf_summ 0
  simp only [zero_add] at hpois
  have hLHS : (∑' k : ℤ, f (k : ℝ)) =
      ∑' k : ℤ, w.g ((k : ℝ) / K) * Complex.exp (((4 * (k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := rfl
  rw [← hLHS, hpois]
  have hf0 : ∀ n : ℤ, 𝓕 f (n : ℝ) * fourier n (0 : AddCircle (1 : ℝ)) =
      (K : ℂ) * (w.H (K * ((n : ℝ) - 2 * θ / Real.pi)) : ℂ) := by
    intro n; rw [hFf_eval n]; simp [fourier_apply]
  simp_rw [AddCircle.coe_zero, hf0]
  exact tsum_mul_left (a := (K : ℂ))
    (f := fun j : ℤ => (w.H (K * ((j : ℝ) - 2 * θ / Real.pi)) : ℂ))

/-- Prime-power sum `P_X(k)` for radial weight `radialWeight a b v` at scale `X`. -/
noncomputable def P_X (a b v X : ℝ) (k : ℤ) : ℂ :=
  ∑' z : Q1, ((lambdaQ1 z : ℝ) : ℂ) / ((Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) : ℝ) : ℂ) *
    xiCharZ k z.1 * radialWeight a b v (Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) / X)

/-- Weighted angular sum `I_X = ∑_{k ≥ 1} g(k / K) * P_X(k)` with `K = π X / 2`. -/
noncomputable def I_X {J : ℕ} {δ : ℝ} (w : AngularWindowData J δ) (a b v X : ℝ) : ℂ :=
  ∑' k : ℕ, if k = 0 then (0 : ℂ) else w.g ((k : ℝ) / (Real.pi * X / 2)) * P_X a b v X k

/-- Conjugation involution on `Q1`: maps `z` to `normQ1 (star z)`, preserving norm and `lambdaQ1`
while negating `k` in `xiCharZ k`. -/
noncomputable def conjQ1 (z : Q1) : Q1 :=
  ⟨normQ1 (star z.1), normQ1_isQ1 (by
    intro h0; apply isQ1_ne_zero z.2
    have := congrArg star h0; simpa using this)⟩

lemma conjQ1_norm (z : Q1) : (conjQ1 z).1.norm = z.1.norm := by
  obtain ⟨u, hu⟩ := normQ1_associated (by
    intro h0; apply isQ1_ne_zero z.2
    have := congrArg star h0; simpa using this : star z.1 ≠ 0)
  have h1 := congrArg Zsqrtd.norm hu
  rw [Zsqrtd.norm_mul, (isUnit_iff_norm_eq_one _).mp u.isUnit, mul_one] at h1
  change (normQ1 (star z.1)).norm = z.1.norm
  rw [h1, Zsqrtd.norm_conj]

lemma conjQ1_involutive : Function.Involutive conjQ1 := by
  intro z
  apply Subtype.ext
  have hass1 : Associated (conjQ1 z).1 (star z.1) := normQ1_associated (by
    intro h0; apply isQ1_ne_zero z.2
    have := congrArg star h0; simpa using this)
  obtain ⟨u, hu⟩ := hass1
  have hst : star (conjQ1 z).1 * star (u : GaussianInt) = z.1 := by
    have := congrArg star hu
    simpa [mul_comm] using this
  have hass2 : Associated (conjQ1 (conjQ1 z)).1 (star (conjQ1 z).1) := normQ1_associated (by
    intro h0; apply isQ1_ne_zero (conjQ1 z).2
    have := congrArg star h0; simpa using this)
  have hass3 : Associated (star (conjQ1 z).1) z.1 :=
    ⟨star u, hst⟩
  exact isQ1_eq_of_associated (conjQ1 (conjQ1 z)).2 z.2 (hass2.trans hass3)

lemma xiCharZ_conjQ1 (k : ℤ) (z : Q1) : xiCharZ k (conjQ1 z).1 = xiCharZ (-k) z.1 := by
  obtain ⟨u, hu⟩ := normQ1_associated (by
    intro h0; apply isQ1_ne_zero z.2
    have := congrArg star h0; simpa using this : star z.1 ≠ 0)
  have h1 : (conjQ1 z).1 = star z.1 * (u⁻¹ : GaussianIntˣ).1 := by
    have h2 : (conjQ1 z).1 * (u : GaussianInt) * (u⁻¹ : GaussianIntˣ).1 = star z.1 * (u⁻¹ : GaussianIntˣ).1 :=
      congrArg (· * (u⁻¹ : GaussianIntˣ).1) hu
    rw [mul_assoc, show (u : GaussianInt) * (u⁻¹ : GaussianIntˣ).1 = 1 from u.mul_inv, mul_one] at h2
    exact h2
  rw [h1, mul_comm, xiCharZ_unit_mul k (u⁻¹).isUnit, xiCharZ_star]

lemma lambdaQ1_conjQ1 (z : Q1) : lambdaQ1 (conjQ1 z) = lambdaQ1 z := by
  have hirr_star : ∀ q : Q1, Irreducible q.1 → Irreducible (conjQ1 q).1 := by
    intro q hq
    obtain ⟨u, hu⟩ := normQ1_associated (by
      intro h0; apply isQ1_ne_zero q.2
      have := congrArg star h0; simpa using this : star q.1 ≠ 0)
    have hst_irr : Irreducible (star q.1) := by
      refine ⟨fun hu' => hq.not_isUnit ?_, fun a b hab => ?_⟩
      · rw [isUnit_iff_norm_eq_one, ← Zsqrtd.norm_conj]; exact (isUnit_iff_norm_eq_one _).mp hu'
      · have hqeq : q.1 = star b * star a := by
          have := congrArg star hab; simpa [star_mul] using this
        rcases hq.isUnit_or_isUnit hqeq with hbu | hau
        · right; rw [isUnit_iff_norm_eq_one, ← Zsqrtd.norm_conj]; exact (isUnit_iff_norm_eq_one _).mp hbu
        · left; rw [isUnit_iff_norm_eq_one, ← Zsqrtd.norm_conj]; exact (isUnit_iff_norm_eq_one _).mp hau
    exact (show Associated (conjQ1 q).1 (star q.1) from ⟨u, hu⟩).symm.irreducible hst_irr
  have hpf : pfacQ1 (conjQ1 z) = (pfacQ1 z).map conjQ1 := by
    have hprod_eq : prodQ1 ((pfacQ1 z).map conjQ1) = conjQ1 z := by
      apply Subtype.ext
      have hmul_prod : ∀ s : Multiset Q1,
          Associated (((s.map conjQ1).map Subtype.val).prod) (star ((s.map Subtype.val).prod)) := by
        intro s
        refine Multiset.induction_on s ?_ ?_
        · simp
        · intro q t ih
          rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
            Multiset.prod_cons, star_mul, mul_comm (star ((t.map Subtype.val).prod))]
          have hq : Associated (conjQ1 q).1 (star q.1) := normQ1_associated (by
            intro h0; apply isQ1_ne_zero q.2; have := congrArg star h0; simpa using this)
          exact hq.mul_mul ih
      have hprod_ne : ∀ s : Multiset Q1, (s.map Subtype.val).prod ≠ 0 := fun s =>
        Multiset.prod_ne_zero fun h0 => by
          obtain ⟨w, _, hw⟩ := Multiset.mem_map.mp h0; exact isQ1_ne_zero w.2 hw
      have ha1 := (normQ1_associated (hprod_ne ((pfacQ1 z).map conjQ1))).trans
        (hmul_prod (pfacQ1 z))
      have ha_z : Associated (prodQ1 (pfacQ1 z)).1 ((pfacQ1 z).map Subtype.val).prod :=
        normQ1_associated (hprod_ne (pfacQ1 z))
      rw [prodQ1_pfacQ1 z] at ha_z
      obtain ⟨v, hv⟩ := ha_z
      have ha_star : Associated (star ((pfacQ1 z).map Subtype.val).prod) (star z.1) := by
        have hst : star z.1 * star (v : GaussianInt) = star ((pfacQ1 z).map Subtype.val).prod := by
          have := congrArg star hv; simpa [star_mul, mul_comm] using this
        exact (show Associated (star z.1) (star ((pfacQ1 z).map Subtype.val).prod) from ⟨star v, hst⟩).symm
      have ha2 : Associated (conjQ1 z).1 (star z.1) := normQ1_associated (by
        intro h0; apply isQ1_ne_zero z.2
        have := congrArg star h0; simpa using this)
      exact isQ1_eq_of_associated (prodQ1 ((pfacQ1 z).map conjQ1)).2 (conjQ1 z).2
        ((ha1.trans ha_star).trans ha2.symm)
    rw [← hprod_eq]
    exact pfacQ1_prodQ1 fun q hq => by
      obtain ⟨q', hq', rfl⟩ := Multiset.mem_map.mp hq
      exact hirr_star q' (pfacQ1_irreducible hq')
  unfold lambdaQ1
  have htf : ((pfacQ1 z).map conjQ1).toFinset = (pfacQ1 z).toFinset.image conjQ1 := by
    ext q; simp
  rw [hpf, htf, Finset.card_image_of_injective _ conjQ1_involutive.injective]
  split_ifs
  · rw [Finset.sum_image (fun a _ b _ h => conjQ1_involutive.injective h)]
    refine Finset.sum_congr rfl fun q _ => by rw [conjQ1_norm]
  · rfl

lemma P_X_neg (a b v X : ℝ) (k : ℤ) : P_X a b v X (-k) = P_X a b v X k := by
  unfold P_X
  rw [← Equiv.tsum_eq conjQ1_involutive.toPerm]
  refine tsum_congr fun z => ?_
  simp only [Function.Involutive.coe_toPerm, lambdaQ1_conjQ1, conjQ1_norm, xiCharZ_conjQ1, neg_neg]

/-- Elementary sine lower bound `θ * (1 - θ ^ 2 / 2) ≤ Real.sin θ` for `0 ≤ θ ≤ 1`,
proved directly via MVT without any extra Taylor library. -/
lemma sin_ge_sub_cube {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    θ - θ ^ 3 / 2 ≤ Real.sin θ := by
  let f : ℝ → ℝ := fun t => Real.sin t - t + t ^ 3 / 2
  have hf_mono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      ((Real.continuous_sin.sub continuous_id).add ((continuous_pow 3).div_const 2)).continuousOn
      ((Real.differentiable_sin.sub differentiable_id).add ((differentiable_pow 3).div_const 2)).differentiableOn ?_
    intro t _
    have hd : HasDerivAt f (Real.cos t - 1 + 3 * t ^ 2 / 2) t := by
      have h1' := (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)
      have h2' := ((hasDerivAt_pow 3 t).div_const 2)
      exact (h1'.add h2').congr_deriv (by norm_num)
    rw [hd.deriv]
    have hcos : 1 - Real.cos t ≤ t ^ 2 / 2 := by
      have h2 : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have := Real.cos_two_mul (t / 2)
        have hsin2 := Real.sin_sq_add_cos_sq (t / 2)
        rw [show 2 * (t / 2) = t by ring] at this
        linarith
      have hs : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
      have hs2 : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
        rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) hs 2
      have hsq4 : (t / 2) ^ 2 = t ^ 2 / 4 := by ring
      linarith
    nlinarith [sq_nonneg t]
  have hge := hf_mono ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
  dsimp [f] at hge
  norm_num at hge
  linarith

/-- Elementary arctan error bound `|arctan x - x| ≤ x^2` for `0 ≤ x ≤ 1`. -/
lemma abs_arctan_sub_le_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |Real.arctan x - x| ≤ x ^ 2 := by
  have hdiff_atan : Differentiable ℝ Real.arctan := fun t => (Real.hasDerivAt_arctan t).differentiableAt
  have hle : Real.arctan x ≤ x := by
    let f : ℝ → ℝ := fun t => t - Real.arctan t
    have hm : MonotoneOn f (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (continuous_id.sub Real.continuous_arctan).continuousOn
        (differentiable_id.sub hdiff_atan).differentiableOn ?_
      intro t _
      have hd : HasDerivAt f (1 - 1 / (1 + t ^ 2)) t := (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
      rw [hd.deriv]
      have h1sq : 1 ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
      have hinv : 1 / (1 + t ^ 2) ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ h1sq
      linarith
    have := hm ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
    dsimp [f] at this; simp at this; linarith
  have hge : x - x ^ 2 ≤ Real.arctan x := by
    let g : ℝ → ℝ := fun t => Real.arctan t - t + t ^ 2
    have hm : MonotoneOn g (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        ((Real.continuous_arctan.sub continuous_id).add (continuous_pow 2)).continuousOn
        ((hdiff_atan.sub differentiable_id).add (differentiable_pow 2)).differentiableOn ?_
      intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt g (1 / (1 + t ^ 2) - 1 + 2 * t) t := by
        have h1' := (Real.hasDerivAt_arctan t).sub (hasDerivAt_id t)
        have h2' := hasDerivAt_pow 2 t
        exact (h1'.add h2').congr_deriv (by norm_num)
      rw [hd.deriv]
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t ≤ 1 := ht.2.le
      have hpos : 0 < 1 + t ^ 2 := by positivity
      have hsub : 1 - 1 / (1 + t ^ 2) = t ^ 2 / (1 + t ^ 2) := by field_simp [hpos.ne']; ring
      have hle2 : t ^ 2 / (1 + t ^ 2) ≤ t ^ 2 := div_le_self (sq_nonneg t) (by nlinarith)
      nlinarith
    have := hm ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
    dsimp [g] at this; simp at this; linarith
  rw [abs_le]; constructor <;> linarith

private def sumNatEquivInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun s := match s with
    | Sum.inl n => (n : ℤ)
    | Sum.inr n => -((n + 1 : ℕ) : ℤ)
  invFun z := if 0 ≤ z then Sum.inl z.toNat else Sum.inr ((-z - 1).toNat)
  left_inv := by
    rintro (n | n)
    · simp
    · have hneg : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
      simp only [hneg, ↓reduceIte]; congr 1; omega
  right_inv := by
    intro z
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte]; omega
    · simp only [hz, ↓reduceIte]; omega

private lemma tsum_int_eq_tsum_nat_add {f : ℤ → ℂ} (hf : Summable f) :
    (∑' k : ℤ, f k) = (∑' k : ℕ, f (k : ℤ)) + ∑' k : ℕ, f (-((k + 1 : ℕ) : ℤ)) := by
  let i1 : ℕ → ℤ := fun n => (n : ℤ)
  let i2 : ℕ → ℤ := fun n => -((n + 1 : ℕ) : ℤ)
  have hi1 : Function.Injective i1 := fun a b h => by dsimp [i1] at h; omega
  have hi2 : Function.Injective i2 := fun a b h => by dsimp [i2] at h; omega
  let f1 : ℤ → ℂ := fun k => if 0 ≤ k then f k else 0
  let f2 : ℤ → ℂ := fun k => if 0 ≤ k then 0 else f k
  have h1 : HasSum f1 (∑' k : ℕ, f (i1 k)) := by
    rw [← hi1.hasSum_iff (fun k hk => by
      dsimp [f1]; split_ifs with h0
      · exfalso; exact hk ⟨k.toNat, by dsimp [i1]; omega⟩
      · rfl)]
    have hcomp : f1 ∘ i1 = fun k : ℕ => f (i1 k) := by
      ext k; simp [f1, i1]
    rw [hcomp]
    exact (hf.comp_injective hi1).hasSum
  have h2 : HasSum f2 (∑' k : ℕ, f (i2 k)) := by
    rw [← hi2.hasSum_iff (fun k hk => by
      dsimp [f2]; split_ifs with h0
      · rfl
      · exfalso; exact hk ⟨(-k - 1).toNat, by dsimp [i2]; omega⟩)]
    have hcomp : f2 ∘ i2 = fun k : ℕ => f (i2 k) := by
      ext k; dsimp [f2, i2]; rw [if_neg (by omega)]
    rw [hcomp]
    exact (hf.comp_injective hi2).hasSum
  have hadd := h1.add h2
  have heq : (fun k => f1 k + f2 k) = f := by
    ext k; dsimp [f1, f2]; split_ifs <;> simp
  rw [heq] at hadd
  exact hadd.tsum_eq

private lemma exact_detector_poisson {J : ℕ} {δ : ℝ} (w : AngularWindowData J δ)
    {a b v X : ℝ} (hX_pos : 0 < X)
    {M : ℕ} (hbox_supp : ∀ z : Q1, z ∉ boxQ1 M →
      radialWeight a b v (Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) / X) = 0) :
    I_X w a b v X =
      (((Real.pi * X / 2 : ℝ) : ℂ) / 2) * ∑ z ∈ boxQ1 M,
        (((lambdaQ1 z : ℝ) : ℂ) / ((Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) : ℝ) : ℂ) *
          radialWeight a b v (Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) / X)) *
          ∑' j : ℤ, (w.H ((Real.pi * X / 2) * ((j : ℝ) - 2 * angleQ1 z / Real.pi)) : ℂ) := by
  set K : ℝ := Real.pi * X / 2
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hPX_fin : ∀ k : ℤ, P_X a b v X k =
      ∑ z ∈ boxQ1 M, ((lambdaQ1 z : ℝ) : ℂ) / ((Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) : ℝ) : ℂ) *
        xiCharZ k z.1 * radialWeight a b v (Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) / X) := by
    intro k; unfold P_X
    exact tsum_eq_sum fun z hz => by rw [hbox_supp z hz, mul_zero]
  have hg_summ_Z : Summable (fun k : ℤ => ‖w.g ((k : ℝ) / K)‖) := by
    have hdec := w.g.isBigO_cocompact_rpow (-2 : ℝ)
    have hcomp : (fun x : ℝ => w.g (x / K)) =O[cocompact ℝ] fun x : ℝ => |x / K| ^ (-2 : ℝ) := by
      refine hdec.comp_tendsto ?_
      have hne : K⁻¹ ≠ 0 := inv_ne_zero hK_pos.ne'
      have hcc : Tendsto (Homeomorph.mulRight₀ K⁻¹ hne) (cocompact ℝ) (cocompact ℝ) :=
        (Homeomorph.mulRight₀ K⁻¹ hne).map_cocompact.le
      have heq : (Homeomorph.mulRight₀ K⁻¹ hne : ℝ → ℝ) = fun x => x / K := by
        ext x; change x * K⁻¹ = x / K; rw [div_eq_mul_inv]
      rwa [heq] at hcc
    have hpow : (fun x : ℝ => |x / K| ^ (-2 : ℝ)) =O[cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound (K ^ (2 : ℝ)) (Filter.Eventually.of_forall fun x => ?_)
      rw [abs_div, abs_of_pos hK_pos, Real.div_rpow (abs_nonneg x) hK_pos.le,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        div_eq_mul_inv, Real.rpow_neg hK_pos.le, inv_inv, mul_comm]
    have hbig := (hcomp.trans hpow).norm_left.comp_tendsto Int.tendsto_coe_cofinite
    exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) hbig
  have hIX_half : I_X w a b v X =
      (1 / 2 : ℂ) * ∑' k : ℤ, w.g ((k : ℝ) / K) * P_X a b v X k := by
    have hPX_bd : ∃ B : ℝ, ∀ k : ℤ, ‖P_X a b v X k‖ ≤ B := by
      refine ⟨∑ z ∈ boxQ1 M, ‖((lambdaQ1 z : ℝ) : ℂ) / ((Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) : ℝ) : ℂ) *
          radialWeight a b v (Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) / X)‖, fun k => ?_⟩
      rw [hPX_fin k]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_xiCharZ (isQ1_ne_zero z.2), mul_one]
    obtain ⟨B, hB⟩ := hPX_bd
    have hsumm_Z : Summable (fun k : ℤ => w.g ((k : ℝ) / K) * P_X a b v X k) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hg_summ_Z.mul_right B)
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB k) (norm_nonneg _)
    have hsumm_N : Summable (fun k : ℕ => w.g ((k : ℝ) / K) * P_X a b v X k) :=
      hsumm_Z.comp_injective Int.ofNat_injective
    have hsplit_Z := tsum_int_eq_tsum_nat_add hsumm_Z
    have hpart1 : (∑' k : ℕ, w.g ((k : ℝ) / K) * P_X a b v X k) = I_X w a b v X := by
      unfold I_X; refine tsum_congr fun k => ?_
      by_cases hk0 : k = 0
      · subst hk0; simp [w.g_zero]
      · simp [hk0, K]
    have hpart2 : (∑' k : ℕ, w.g (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) / K) * P_X a b v X (-((k + 1 : ℕ) : ℤ))) =
        I_X w a b v X := by
      have hrew : ∀ k : ℕ,
          w.g (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) / K) * P_X a b v X (-((k + 1 : ℕ) : ℤ)) =
          w.g (((k + 1 : ℕ) : ℝ) / K) * P_X a b v X ((k + 1 : ℕ) : ℤ) := by
        intro k
        rw [P_X_neg]
        have : (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) / K) = -(((k + 1 : ℕ) : ℝ) / K) := by push_cast; ring
        rw [this, w.g_even]
      simp_rw [hrew]
      rw [← hpart1, hsumm_N.tsum_eq_zero_add]
      simp [w.g_zero]
    simp only [Int.cast_natCast] at hsplit_Z
    rw [hsplit_Z, hpart1, hpart2]; ring
  rw [hIX_half]
  have hswap : (∑' k : ℤ, w.g ((k : ℝ) / K) * P_X a b v X k) =
      ∑ z ∈ boxQ1 M,
        (((lambdaQ1 z : ℝ) : ℂ) / ((Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) : ℝ) : ℂ) *
          radialWeight a b v (Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) / X)) *
          ∑' k : ℤ, w.g ((k : ℝ) / K) * xiCharZ k z.1 := by
    have hterm_eq : ∀ k : ℤ, w.g ((k : ℝ) / K) * P_X a b v X k =
        ∑ z ∈ boxQ1 M,
          (((lambdaQ1 z : ℝ) : ℂ) / ((Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) : ℝ) : ℂ) *
            radialWeight a b v (Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) / X)) *
            (w.g ((k : ℝ) / K) * xiCharZ k z.1) := by
      intro k; rw [hPX_fin k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by ring
    simp_rw [hterm_eq]
    rw [Summable.tsum_finsetSum (fun z _ => by
      refine Summable.mul_left _ (Summable.of_norm ?_)
      refine hg_summ_Z.congr fun k => ?_
      rw [norm_mul, norm_xiCharZ (isQ1_ne_zero z.2), mul_one])]
    refine Finset.sum_congr rfl fun z _ => tsum_mul_left
  rw [hswap]
  have hpois_each : ∀ z ∈ boxQ1 M,
      (∑' k : ℤ, w.g ((k : ℝ) / K) * xiCharZ k z.1) =
        (K : ℂ) * ∑' j : ℤ, (w.H (K * ((j : ℝ) - 2 * angleQ1 z / Real.pi)) : ℂ) := by
    intro z _
    simp_rw [xiCharZ_eq_cexp_angleQ1]
    exact poisson_angular w hK_pos (angleQ1 z)
  rw [Finset.sum_congr rfl fun z hz => by rw [hpois_each z hz]]
  rw [Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => by ring

private lemma exact_detector_H_val_one {J : ℕ} {δ : ℝ} (hδ_le : δ ≤ 1 / 16)
    (w : AngularWindowData J δ) {a b X u_big : ℝ}
    (ha : 1 - w.r₀ / 4 ≤ a) (hb : b ≤ 1 + w.r₀ / 4)
    (hX : max 64 (64 / w.r₀) ≤ X)
    (hlo : a * X < Real.sqrt (u_big ^ 2 + 1))
    (hhi : Real.sqrt (u_big ^ 2 + 1) < b * X)
    (hu_pos : 0 < u_big) :
    w.H (X * Real.arctan (1 / u_big)) = 1 ∧
      w.H (X * (Real.pi / 2 - Real.arctan (1 / u_big))) = 0 := by
  have hr0_pos : 0 < w.r₀ := w.hr₀_pos
  have hr0_le : w.r₀ ≤ 1 / 64 := by linarith [w.hr₀_le]
  have ha_ge : 7 / 8 ≤ a := by linarith
  have hb_le : b ≤ 9 / 8 := by linarith
  have hX64 : 64 ≤ X := (le_max_left _ _).trans hX
  have hXr0 : 64 / w.r₀ ≤ X := (le_max_right _ _).trans hX
  have hX_pos : 0 < X := by linarith
  have hu_ge : X / 2 ≤ u_big := by
    have h1 : (a * X) ^ 2 < u_big ^ 2 + 1 := by
      have := pow_lt_pow_left₀ hlo (by positivity) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at this
    have haX : 7 / 8 * X ≤ a * X := mul_le_mul_of_nonneg_right ha_ge hX_pos.le
    have hsq1 : (7 / 8 * X) ^ 2 ≤ (a * X) ^ 2 := pow_le_pow_left₀ (by positivity) haX 2
    have hX2_ge : (64 : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by norm_num) hX64 2
    have hsq2 : (X / 2) ^ 2 + 1 ≤ (7 / 8 * X) ^ 2 := by
      have hdiff : (7 / 8 * X) ^ 2 - (X / 2) ^ 2 = 33 / 64 * X ^ 2 := by ring
      linarith
    have hu2 : (X / 2) ^ 2 < u_big ^ 2 := by linarith
    by_contra hlt
    push Not at hlt
    have : u_big ^ 2 ≤ (X / 2) ^ 2 := pow_le_pow_left₀ hu_pos.le hlt.le 2
    linarith
  have hinv_le1 : 1 / u_big ≤ 1 := by rw [div_le_one hu_pos]; linarith
  have harctan := abs_arctan_sub_le_sq (by positivity : 0 ≤ 1 / u_big) hinv_le1
  have hdiff_rad : |Real.sqrt (u_big ^ 2 + 1) - u_big| ≤ 1 / u_big := by
    have hge_u : u_big ≤ Real.sqrt (u_big ^ 2 + 1) := by
      calc
        u_big = Real.sqrt (u_big ^ 2) := (Real.sqrt_sq hu_pos.le).symm
        _ ≤ Real.sqrt (u_big ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hge_u)]
    have hsq : Real.sqrt (u_big ^ 2 + 1) ^ 2 = u_big ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hmul : (Real.sqrt (u_big ^ 2 + 1) - u_big) * (Real.sqrt (u_big ^ 2 + 1) + u_big) = 1 := by
      calc
        (Real.sqrt (u_big ^ 2 + 1) - u_big) * (Real.sqrt (u_big ^ 2 + 1) + u_big)
          = Real.sqrt (u_big ^ 2 + 1) ^ 2 - u_big ^ 2 := by ring
        _ = 1 := by linarith
    rw [le_div_iff₀ hu_pos]
    have hsum_ge : u_big ≤ Real.sqrt (u_big ^ 2 + 1) + u_big := by linarith
    have hsub_nn : 0 ≤ Real.sqrt (u_big ^ 2 + 1) - u_big := sub_nonneg.mpr hge_u
    calc
      (Real.sqrt (u_big ^ 2 + 1) - u_big) * u_big
        ≤ (Real.sqrt (u_big ^ 2 + 1) - u_big) * (Real.sqrt (u_big ^ 2 + 1) + u_big) :=
          mul_le_mul_of_nonneg_left hsum_ge hsub_nn
      _ = 1 := hmul
  have hX_div_u : |X / u_big - 1| ≤ w.r₀ / 2 + 4 / X := by
    have h1 : |Real.sqrt (u_big ^ 2 + 1) / X - 1| ≤ w.r₀ / 4 := by
      rw [abs_le]; constructor
      · have : a < Real.sqrt (u_big ^ 2 + 1) / X := by rw [lt_div_iff₀ hX_pos]; exact hlo
        linarith
      · have : Real.sqrt (u_big ^ 2 + 1) / X < b := by rw [div_lt_iff₀ hX_pos]; exact hhi
        linarith
    have h2 : |u_big / X - 1| ≤ w.r₀ / 4 + 2 / X ^ 2 := by
      have hsub : |u_big / X - Real.sqrt (u_big ^ 2 + 1) / X| ≤ 2 / X ^ 2 := by
        rw [← sub_div, abs_div, abs_of_pos hX_pos, abs_sub_comm]
        calc
          |Real.sqrt (u_big ^ 2 + 1) - u_big| / X ≤ (1 / u_big) / X :=
            div_le_div_of_nonneg_right hdiff_rad hX_pos.le
          _ = 1 / (u_big * X) := by ring
          _ ≤ 1 / ((X / 2) * X) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity)
                (mul_le_mul_of_nonneg_right hu_ge hX_pos.le)
          _ = 2 / X ^ 2 := by ring
      calc
        |u_big / X - 1| = |(u_big / X - Real.sqrt (u_big ^ 2 + 1) / X) + (Real.sqrt (u_big ^ 2 + 1) / X - 1)| := by ring_nf
        _ ≤ |u_big / X - Real.sqrt (u_big ^ 2 + 1) / X| + |Real.sqrt (u_big ^ 2 + 1) / X - 1| := abs_add_le _ _
        _ ≤ 2 / X ^ 2 + w.r₀ / 4 := add_le_add hsub h1
        _ = w.r₀ / 4 + 2 / X ^ 2 := add_comm _ _
    have heq : X / u_big - 1 = (1 - u_big / X) / (u_big / X) := by
      field_simp [hu_pos.ne', hX_pos.ne']
    rw [heq, abs_div, abs_sub_comm, abs_of_pos (div_pos hu_pos hX_pos)]
    have hden_ge : 1 / 2 ≤ u_big / X := by rw [le_div_iff₀ hX_pos]; linarith
    calc
      |u_big / X - 1| / (u_big / X) ≤ (w.r₀ / 4 + 2 / X ^ 2) / (1 / 2) :=
        div_le_div₀ (by positivity) h2 (by norm_num) hden_ge
      _ = w.r₀ / 2 + 4 / X ^ 2 := by ring
      _ ≤ w.r₀ / 2 + 4 / X := by
          have hXleX2 : X ≤ X ^ 2 := by
            have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ X by linarith) hX_pos.le
            simpa [sq] using this
          have : 4 / X ^ 2 ≤ 4 / X := div_le_div_of_nonneg_left (by norm_num) hX_pos hXleX2
          linarith
  have hnear : |X * Real.arctan (1 / u_big) - 1| ≤ w.r₀ := by
    have hstep : |X * Real.arctan (1 / u_big) - X / u_big| ≤ 4 / X := by
      rw [show X * Real.arctan (1 / u_big) - X / u_big = X * (Real.arctan (1 / u_big) - 1 / u_big) by ring,
        abs_mul, abs_of_pos hX_pos]
      calc
        X * |Real.arctan (1 / u_big) - 1 / u_big| ≤ X * (1 / u_big) ^ 2 :=
          mul_le_mul_of_nonneg_left harctan hX_pos.le
        _ = X / u_big ^ 2 := by ring
        _ ≤ X / (X / 2) ^ 2 :=
            div_le_div_of_nonneg_left hX_pos.le (by positivity)
              (pow_le_pow_left₀ (by positivity) hu_ge 2)
        _ = 4 / X := by field_simp [hX_pos.ne']; ring
    have h8 : 8 / X ≤ w.r₀ / 2 := by
      rw [div_le_iff₀ hX_pos]
      have h64 : 64 ≤ X * w.r₀ := (div_le_iff₀ hr0_pos).mp hXr0
      linarith
    calc
      |X * Real.arctan (1 / u_big) - 1|
        = |(X * Real.arctan (1 / u_big) - X / u_big) + (X / u_big - 1)| := by ring_nf
      _ ≤ |X * Real.arctan (1 / u_big) - X / u_big| + |X / u_big - 1| := abs_add_le _ _
      _ ≤ 4 / X + (w.r₀ / 2 + 4 / X) := add_le_add hstep hX_div_u
      _ = w.r₀ / 2 + 8 / X := by ring
      _ ≤ w.r₀ := by linarith
  refine ⟨w.H_one_near_one _ hnear, ?_⟩
  by_contra hne
  have hmem := w.H_supp _ hne
  have harc_lt : Real.arctan (1 / u_big) < 1 / 16 := by
    have hbd := (abs_le.mp harctan).2
    have h1 : 1 / u_big ≤ 1 / 32 := by
      rw [div_le_div_iff₀ hu_pos (by norm_num)]; linarith
    have h2 : (1 / u_big) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith
  have hpi := Real.pi_gt_three
  have h1_big : (64 : ℝ) * (3 / 2 - 1 / 16) ≤ X * (Real.pi / 2 - Real.arctan (1 / u_big)) :=
    mul_le_mul hX64 (by linarith) (by norm_num) hX_pos.le
  have hbig : 1 + δ < X * (Real.pi / 2 - Real.arctan (1 / u_big)) := by linarith
  rw [abs_of_pos (by linarith)] at hmem
  linarith [hmem.2]

private lemma exact_detector_j_eval {J : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 16)
    (w : AngularWindowData J δ)
    {a b v X : ℝ} (ha : 1 - w.r₀ / 4 ≤ a) (hab : a < b) (hb : b ≤ 1 + w.r₀ / 4)
    (hv : 0 < v) (hX : max 64 (64 / w.r₀) ≤ X) (z : Q1)
    (hWne : radialWeight a b v (Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) / X) ≠ 0) :
    (∑' j : ℤ, (w.H ((Real.pi * X / 2) * ((j : ℝ) - 2 * angleQ1 z / Real.pi)) : ℂ)) =
      if z.1.im = 1 ∨ z.1.re = 1 then (1 : ℂ) else (0 : ℂ) := by
  have hr0_pos : 0 < w.r₀ := w.hr₀_pos
  have hr0_le : w.r₀ ≤ 1 / 64 := by linarith [w.hr₀_le]
  have ha_ge : 7 / 8 ≤ a := by linarith
  have hb_le : b ≤ 9 / 8 := by linarith
  have hX64 : 64 ≤ X := (le_max_left _ _).trans hX
  have hXr0 : 64 / w.r₀ ≤ X := (le_max_right _ _).trans hX
  have hX_pos : 0 < X := by linarith
  set K : ℝ := Real.pi * X / 2
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hK_ge : 96 ≤ K := by dsimp [K]; nlinarith [Real.pi_gt_three]
  have hrad : Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) / X ∈ Set.Ioo a b := by
    by_contra hnot; exact hWne (radialWeight_eq_zero_of_not_mem hv hnot)
  set r : ℝ := Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ)
  have hr_lo : a * X < r := by have := hrad.1; rwa [lt_div_iff₀ hX_pos] at this
  have hr_hi : r < b * X := by have := hrad.2; rwa [div_lt_iff₀ hX_pos] at this
  have hr_pos : 0 < r := lt_trans (by positivity) hr_lo
  set θ : ℝ := angleQ1 z
  have hθ0 : 0 ≤ θ := angleQ1_nonneg z
  have hθpi : θ < Real.pi / 2 := angleQ1_lt_pi_div_two z
  have h2θ : 0 ≤ 2 * θ / Real.pi ∧ 2 * θ / Real.pi < 1 := by
    constructor
    · positivity
    · rw [div_lt_one Real.pi_pos]; linarith
  have hj_only : ∀ j : ℤ, j ∉ ({0, 1} : Finset ℤ) →
      w.H (K * ((j : ℝ) - 2 * θ / Real.pi)) = 0 := by
    intro j hj
    by_contra hne
    have hmem := w.H_supp _ hne
    rw [abs_mul, abs_of_pos hK_pos] at hmem
    have hdist : |(j : ℝ) - 2 * θ / Real.pi| < 1 / 16 := by
      have h1 : K * |(j : ℝ) - 2 * θ / Real.pi| < 2 := by linarith [hmem.2]
      have h2 : 96 * |(j : ℝ) - 2 * θ / Real.pi| ≤ K * |(j : ℝ) - 2 * θ / Real.pi| :=
        mul_le_mul_of_nonneg_right hK_ge (abs_nonneg _)
      linarith
    have hnot0 : j ≠ 0 := fun h => hj (by simp [h])
    have hnot1 : j ≠ 1 := fun h => hj (by simp [h])
    have hcases : j ≤ -1 ∨ 2 ≤ j := by omega
    rcases hcases with hle | hge
    · have hjr : (j : ℝ) ≤ -1 := by exact_mod_cast hle
      have := (abs_lt.mp hdist).1; linarith
    · have hjr : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hge
      have := (abs_lt.mp hdist).2; linarith
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ)) (fun j hj => by simp [hj_only j hj])]
  rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
  have hK0 : K * ((0 : ℝ) - 2 * θ / Real.pi) = -(X * θ) := by
    dsimp only [K]; field_simp [Real.pi_pos.ne']; ring
  have hK1 : K * ((1 : ℝ) - 2 * θ / Real.pi) = X * (Real.pi / 2 - θ) := by
    dsimp only [K]; field_simp [Real.pi_pos.ne']
  simp only [Int.cast_zero, Int.cast_one]
  rw [hK0, hK1, w.H_even]
  have hx : (0 : ℝ) < (z.1.re : ℝ) := by exact_mod_cast (show (0 : ℤ) < z.1.re by linarith [z.2.1])
  have hr2 : r ^ 2 = (z.1.re : ℝ) ^ 2 + (z.1.im : ℝ) ^ 2 := by
    dsimp [r]
    rw [Real.sq_sqrt (Nat.cast_nonneg _), ← Int.cast_natCast (R := ℝ),
      GaussianInt.abs_natCast_norm, norm_gaussian_eq]
    push_cast; ring
  have hsqrt : Real.sqrt (1 + ((z.1.im : ℝ) / (z.1.re : ℝ)) ^ 2) = r / (z.1.re : ℝ) := by
    have h1sq : 1 + ((z.1.im : ℝ) / (z.1.re : ℝ)) ^ 2 = (r / (z.1.re : ℝ)) ^ 2 := by
      field_simp [hx.ne']; linarith [hr2]
    rw [h1sq, Real.sqrt_sq (div_nonneg hr_pos.le hx.le)]
  have hcos : r * Real.cos θ = (z.1.re : ℝ) := by
    dsimp [θ]; unfold angleQ1; rw [Real.cos_arctan, hsqrt]; field_simp [hx.ne', hr_pos.ne']
  have hsin : r * Real.sin θ = (z.1.im : ℝ) := by
    dsimp [θ]; unfold angleQ1; rw [Real.sin_arctan, hsqrt]; field_simp [hx.ne', hr_pos.ne']
  have him_of_H0 : w.H (X * θ) ≠ 0 → z.1.im = 1 := by
    intro hne
    have hmem := w.H_supp _ hne
    rw [abs_of_nonneg (mul_nonneg hX_pos.le hθ0)] at hmem
    have hθ_le : θ ≤ 1 / 32 := by
      have h1 : 64 * θ ≤ X * θ := mul_le_mul_of_nonneg_right hX64 hθ0
      linarith [hmem.2, hδ_le]
    have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ0
    have hsin_ge : θ - θ ^ 3 / 2 ≤ Real.sin θ := sin_ge_sub_cube hθ0 (by linarith)
    have hy_hi : (z.1.im : ℝ) < 3 / 2 := by
      rw [← hsin]
      have h1 : r * Real.sin θ ≤ r * θ := mul_le_mul_of_nonneg_left hsin_le hr_pos.le
      have hθ_lt : θ < (1 + δ) / X := by rw [lt_div_iff₀ hX_pos]; linarith [hmem.2]
      have h2 : r * θ < (b * X) * ((1 + δ) / X) := mul_lt_mul'' hr_hi hθ_lt hr_pos.le hθ0
      have h3 : (b * X) * ((1 + δ) / X) = b * (1 + δ) := by field_simp [hX_pos.ne']
      have h4 : b * (1 + δ) ≤ (9 / 8) * (17 / 16) :=
        mul_le_mul hb_le (by linarith) (by linarith) (by norm_num)
      linarith
    have hy_lo : (1 / 2 : ℝ) < (z.1.im : ℝ) := by
      rw [← hsin]
      have h1 : r * (θ - θ ^ 3 / 2) ≤ r * Real.sin θ := mul_le_mul_of_nonneg_left hsin_ge hr_pos.le
      have hθ_ge : (1 - δ) / X < θ := by rw [div_lt_iff₀ hX_pos]; linarith [hmem.1]
      have hθ2_le : θ ^ 2 / 2 ≤ 1 / 2048 := by
        have : θ ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := pow_le_pow_left₀ hθ0 hθ_le 2
        linarith
      have hθ_fac : (1 - 1 / 2048 : ℝ) * θ ≤ θ - θ ^ 3 / 2 := by
        have : θ * (θ ^ 2 / 2) ≤ θ * (1 / 2048) := mul_le_mul_of_nonneg_left hθ2_le hθ0
        have heq : θ * (θ ^ 2 / 2) = θ ^ 3 / 2 := by ring
        linarith
      have h1δ : 0 < 1 - δ := by linarith
      have h2 : (a * X) * ((1 - 1 / 2048) * ((1 - δ) / X)) < r * ((1 - 1 / 2048) * θ) :=
        mul_lt_mul'' hr_lo (mul_lt_mul_of_pos_left hθ_ge (by norm_num))
          (by positivity) (by positivity)
      have hsimp : (a * X) * ((1 - 1 / 2048) * ((1 - δ) / X)) = a * (1 - δ) * (1 - 1 / 2048) := by
        field_simp [hX_pos.ne']
      have h3 : (7 / 8 : ℝ) * (15 / 16) ≤ a * (1 - δ) :=
        mul_le_mul ha_ge (by linarith) (by norm_num) (by linarith)
      have h4 : (1 / 2 : ℝ) < a * (1 - δ) * (1 - 1 / 2048) := by linarith
      have h5 : r * ((1 - 1 / 2048) * θ) ≤ r * (θ - θ ^ 3 / 2) :=
        mul_le_mul_of_nonneg_left hθ_fac hr_pos.le
      linarith
    have hlt2 : z.1.im < 2 := by exact_mod_cast (show (z.1.im : ℝ) < (2 : ℤ) by push_cast; linarith)
    have hgt0 : 0 < z.1.im := by exact_mod_cast (show ((0 : ℤ) : ℝ) < (z.1.im : ℝ) by push_cast; linarith)
    omega
  have hre_of_H1 : w.H (X * (Real.pi / 2 - θ)) ≠ 0 → z.1.re = 1 := by
    intro hne
    have hmem := w.H_supp _ hne
    set φ : ℝ := Real.pi / 2 - θ
    have hφ0 : 0 ≤ φ := by dsimp [φ]; linarith
    rw [abs_of_nonneg (mul_nonneg hX_pos.le hφ0)] at hmem
    have hsin_φ : r * Real.sin φ = (z.1.re : ℝ) := by
      dsimp [φ]; rw [Real.sin_pi_div_two_sub]; exact hcos
    have hsin_le : Real.sin φ ≤ φ := Real.sin_le hφ0
    have hx_hi : (z.1.re : ℝ) < 3 / 2 := by
      rw [← hsin_φ]
      have h1 : r * Real.sin φ ≤ r * φ := mul_le_mul_of_nonneg_left hsin_le hr_pos.le
      have hφ_lt : φ < (1 + δ) / X := by rw [lt_div_iff₀ hX_pos]; linarith [hmem.2]
      have h2 : r * φ < (b * X) * ((1 + δ) / X) := mul_lt_mul'' hr_hi hφ_lt hr_pos.le hφ0
      have h3 : (b * X) * ((1 + δ) / X) = b * (1 + δ) := by field_simp [hX_pos.ne']
      have h4 : b * (1 + δ) ≤ (9 / 8) * (17 / 16) :=
        mul_le_mul hb_le (by linarith) (by linarith) (by norm_num)
      linarith
    have hlt2 : z.1.re < 2 := by exact_mod_cast (show (z.1.re : ℝ) < (2 : ℤ) by push_cast; linarith)
    have hge1 : 1 ≤ z.1.re := z.2.1
    omega
  split_ifs with hcond
  · rcases hcond with him1 | hre1
    · have hr_eq : r = Real.sqrt ((z.1.re : ℝ) ^ 2 + 1) := by
        rw [← Real.sqrt_sq hr_pos.le, hr2, him1]; norm_num
      have hθ_eq : θ = Real.arctan (1 / (z.1.re : ℝ)) := by
        dsimp [θ]; unfold angleQ1; rw [him1]; simp
      rw [hθ_eq]
      have ⟨h1, h2⟩ := exact_detector_H_val_one hδ_le w ha hb hX
        (u_big := (z.1.re : ℝ)) (by rwa [← hr_eq]) (by rwa [← hr_eq]) hx
      rw [h1, h2]; simp
    · have hy : (0 : ℝ) < (z.1.im : ℝ) := by
        have : z.1.im ≠ 0 := by
          intro h0
          have hr2_1 : r ^ 2 = 1 := by rw [hr2, hre1, h0]; norm_num
          have hr_gt1 : 1 < r := by
            have h56 : (56 : ℝ) ≤ a * X := by
              have := mul_le_mul ha_ge hX64 (by norm_num) (by linarith)
              linarith
            linarith
          have hr2_gt1 : 1 < r ^ 2 := by nlinarith
          linarith
        have : 0 ≤ z.1.im := z.2.2
        exact_mod_cast (show (0 : ℤ) < z.1.im by omega)
      have hr_eq : r = Real.sqrt ((z.1.im : ℝ) ^ 2 + 1) := by
        rw [← Real.sqrt_sq hr_pos.le, hr2, hre1]; norm_num; ring_nf
      have hφ_eq : Real.pi / 2 - θ = Real.arctan (1 / (z.1.im : ℝ)) := by
        dsimp [θ]; unfold angleQ1; rw [hre1]; simp only [Int.cast_one, div_one]
        rw [one_div, Real.arctan_inv_of_pos hy]
      have hθ_eq : θ = Real.pi / 2 - Real.arctan (1 / (z.1.im : ℝ)) := by linarith
      rw [hφ_eq, hθ_eq]
      have ⟨h1, h2⟩ := exact_detector_H_val_one hδ_le w ha hb hX
        (u_big := (z.1.im : ℝ)) (by rwa [← hr_eq]) (by rwa [← hr_eq]) hy
      rw [h1, h2]; simp
  · push Not at hcond
    have h0 : w.H (X * θ) = 0 := by
      by_contra hne; exact hcond.1 (him_of_H0 hne)
    have h1 : w.H (X * (Real.pi / 2 - θ)) = 0 := by
      by_contra hne; exact hcond.2 (hre_of_H1 hne)
    rw [h0, h1]; simp

private lemma lambdaQ1_one_add_I :
    lambdaQ1 ⟨⟨1, 1⟩, ⟨by decide, by decide⟩⟩ = ArithmeticFunction.vonMangoldt 2 := by
  have h11 : (⟨⟨1, 1⟩, ⟨by decide, by decide⟩⟩ : Q1).1.norm.natAbs = 2 := by decide
  have hirr : Irreducible (⟨1, 1⟩ : GaussianInt) := by
    have h2 : Nat.Prime 2 := Nat.prime_two
    rw [irreducible_iff]
    refine ⟨fun hu => by have := (isUnit_iff_norm_eq_one _).mp hu; norm_num [Zsqrtd.norm] at this,
      fun a b hab => ?_⟩
    have hnrm : (a.norm.natAbs) * (b.norm.natAbs) = 2 := by
      have := congrArg (fun x : GaussianInt => x.norm.natAbs) hab
      rw [Zsqrtd.norm_mul, Int.natAbs_mul] at this; simpa [h11] using this.symm
    rcases (Nat.Prime.eq_one_or_self_of_dvd h2 a.norm.natAbs ⟨b.norm.natAbs, hnrm.symm⟩) with ha1 | ha2
    · left; rw [isUnit_iff_norm_eq_one]; have := GaussianInt.abs_natCast_norm a; omega
    · right; rw [isUnit_iff_norm_eq_one]
      have hb1 : b.norm.natAbs = 1 := by nlinarith
      have := GaussianInt.abs_natCast_norm b; omega
  have hpf1 : pfacQ1 ⟨⟨1, 1⟩, ⟨by decide, by decide⟩⟩ = {⟨⟨1, 1⟩, ⟨by decide, by decide⟩⟩} := by
    have h := pfacQ1_prodQ1 (M := {⟨⟨1, 1⟩, ⟨by decide, by decide⟩⟩}) (by simp [hirr])
    have hp : prodQ1 {⟨⟨1, 1⟩, ⟨by decide, by decide⟩⟩} = ⟨⟨1, 1⟩, ⟨by decide, by decide⟩⟩ := by
      apply Subtype.ext; apply isQ1_eq_of_associated (prodQ1 _).2 ⟨by decide, by decide⟩
      simpa [prodQ1] using normQ1_associated (by decide : (⟨1, 1⟩ : GaussianInt) ≠ 0)
    rwa [hp] at h
  unfold lambdaQ1
  rw [hpf1, Multiset.toFinset_singleton, Finset.card_singleton, if_pos rfl, Finset.sum_singleton, h11]
  norm_num [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]

private lemma sum_Icc_two_eq_one {f : ℕ → ℂ} {N : ℕ} (hN : 2 ≤ N) (h1 : f 1 = 0) :
    (∑ n ∈ Finset.Icc 2 N, f n) = ∑ n ∈ Finset.Icc 1 N, f n := by
  have hsplit : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), h1, zero_add]

private lemma sum_eq_sum_of_zero_outside {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℂ}
    (hs : ∀ x ∈ s, x ∉ t → f x = 0) (ht : ∀ x ∈ t, x ∉ s → f x = 0) :
    ∑ x ∈ s, f x = ∑ x ∈ t, f x := by
  have h1 : ∑ x ∈ s, f x = ∑ x ∈ s ∪ t, f x :=
    Finset.sum_subset Finset.subset_union_left fun x hx hnot =>
      ht x ((Finset.mem_union.mp hx).resolve_left hnot) hnot
  have h2 : ∑ x ∈ t, f x = ∑ x ∈ s ∪ t, f x :=
    Finset.sum_subset Finset.subset_union_right fun x hx hnot =>
      hs x ((Finset.mem_union.mp hx).resolve_right hnot) hnot
  exact h1.trans h2.symm

set_option maxHeartbeats 400000 in
/-- Exact angular-radial detector identity (`leqc:detector` with `H(X arctan(1/n)) = 1`
identically on the support of `radialWeight a b v`). -/
theorem exact_detector {J : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 16)
    (w : AngularWindowData J δ)
    {a b v X : ℝ} (ha : 1 - w.r₀ / 4 ≤ a) (hab : a < b) (hb : b ≤ 1 + w.r₀ / 4)
    (hv : 0 < v) (hX : max 64 (64 / w.r₀) ≤ X) :
    I_X w a b v X =
      (((Real.pi * X / 2 : ℝ) : ℂ) / (X : ℂ)) *
        ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * X)),
          ((ArithmeticFunction.vonMangoldt (n ^ 2 + 1) : ℝ) : ℂ) *
            ((smoothBump a b v (Real.sqrt ((n ^ 2 + 1 : ℕ) : ℝ) / X) : ℝ) : ℂ) := by
  have hr0_pos : 0 < w.r₀ := w.hr₀_pos
  have hr0_le : w.r₀ ≤ 1 / 64 := by linarith [w.hr₀_le]
  have ha_ge : 7 / 8 ≤ a := by linarith
  have hb_le : b ≤ 9 / 8 := by linarith
  have hX64 : 64 ≤ X := (le_max_left _ _).trans hX
  have hX_pos : 0 < X := by linarith
  set K : ℝ := Real.pi * X / 2
  set M : ℕ := Nat.ceil ((b * X) ^ 2) + 1
  have hbox_supp : ∀ z : Q1, z ∉ boxQ1 M →
      radialWeight a b v (Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) / X) = 0 := by
    intro z hz
    refine radialWeight_eq_zero_of_not_mem hv ?_
    intro hmem
    apply hz
    apply mem_boxQ1_of_norm_le
    have hlt : Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) < b * X := by
      have := hmem.2; rwa [div_lt_iff₀ hX_pos] at this
    have hsq : ((z.1.norm.natAbs : ℕ) : ℝ) ≤ (b * X) ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlt.le 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at this
    have hle_M : ((z.1.norm.natAbs : ℕ) : ℝ) ≤ (M : ℝ) := by
      have := Nat.le_ceil ((b * X) ^ 2)
      dsimp only [M]; push_cast; linarith
    have hnat : z.1.norm.natAbs ≤ M := by exact_mod_cast hle_M
    rw [← GaussianInt.abs_natCast_norm]
    exact_mod_cast hnat
  have hIX_pois := exact_detector_poisson w hX_pos hbox_supp
  have hj_eval := fun z hWne => exact_detector_j_eval hδ0 hδ_le w ha hab hb hv hX z hWne
  -- Step 5: Restrict sum over `boxQ1 M` to `z.1.im = 1` and `z.1.re = 1`, pair them, cancel `1/2`!
  rw [hIX_pois]
  let term : Q1 → ℂ := fun z =>
    ((lambdaQ1 z : ℝ) : ℂ) / ((Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) : ℝ) : ℂ) *
      radialWeight a b v (Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) / X)
  have hsum_simp : ∑ z ∈ boxQ1 M, term z * ∑' j : ℤ, (w.H (K * ((j : ℝ) - 2 * angleQ1 z / Real.pi)) : ℂ) =
      ∑ z ∈ (boxQ1 M).filter (fun z => z.1.im = 1 ∨ z.1.re = 1), term z := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hW0 : radialWeight a b v (Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) / X) = 0
    · dsimp only [term]; rw [hW0, mul_zero, zero_mul]; split_ifs <;> rfl
    · rw [hj_eval z hW0]; split_ifs <;> simp
  change ((K : ℂ) / 2) * ∑ z ∈ boxQ1 M, term z *
      ∑' j : ℤ, (w.H (K * ((j : ℝ) - 2 * angleQ1 z / Real.pi)) : ℂ) = _
  rw [hsum_simp]
  let ptA : ℕ → Q1 := fun n => ⟨⟨((max n 1 : ℕ) : ℤ), 1⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩
  let ptB : ℕ → Q1 := fun n => ⟨⟨1, ((max n 1 : ℕ) : ℤ)⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩
  have hterm_eq_pair : ∀ n : ℕ, 1 ≤ n →
      term (ptA n) = ((ArithmeticFunction.vonMangoldt (n ^ 2 + 1) : ℝ) : ℂ) *
        ((smoothBump a b v (Real.sqrt ((n ^ 2 + 1 : ℕ) : ℝ) / X) : ℝ) : ℂ) / (X : ℂ) ∧
      term (ptB n) = term (ptA n) := by
    intro n hn
    have hmax : max n 1 = n := max_eq_left hn
    have hnormA : (ptA n).1.norm.natAbs = n ^ 2 + 1 := by
      have h1 : (ptA n).1.norm = ((n ^ 2 + 1 : ℕ) : ℤ) := by
        change (⟨((max n 1 : ℕ) : ℤ), 1⟩ : GaussianInt).norm = _
        rw [norm_gaussian_eq, hmax]; push_cast; ring
      have h2 : ((ptA n).1.norm.natAbs : ℤ) = ((n ^ 2 + 1 : ℕ) : ℤ) := by
        rw [GaussianInt.abs_natCast_norm, h1]
      exact_mod_cast h2
    have hconj : conjQ1 (ptA n) = ptB n := by
      apply Subtype.ext
      have hst : star (ptA n).1 = ⟨((max n 1 : ℕ) : ℤ), -1⟩ := by
        ext <;> simp [ptA]
      have hass : Associated (ptB n).1 (star (ptA n).1) := by
        refine ⟨⟨⟨0, -1⟩, ⟨0, 1⟩, by ext <;> decide, by ext <;> decide⟩, ?_⟩
        ext <;> simp [ptB, hst]
      have hass2 : Associated (conjQ1 (ptA n)).1 (star (ptA n).1) := normQ1_associated (by
        intro h0; apply isQ1_ne_zero (ptA n).2; have := congrArg star h0; simpa using this)
      exact isQ1_eq_of_associated (conjQ1 (ptA n)).2 (ptB n).2 (hass2.trans hass.symm)
    have hlamA : lambdaQ1 (ptA n) = ArithmeticFunction.vonMangoldt (n ^ 2 + 1) := by
      have hpt : ptA n = ⟨⟨(n : ℤ), 1⟩, ⟨by dsimp; omega, by dsimp; omega⟩⟩ := by
        apply Subtype.ext; ext <;> simp [ptA, hmax]
      rw [hpt]
      by_cases hn2 : 2 ≤ n
      · exact lambdaQ1_sq_add_one n hn2
      · have hn1 : n = 1 := by omega
        subst hn1
        simp only [Nat.cast_one, one_pow, Nat.reduceAdd]
        exact lambdaQ1_one_add_I
    constructor
    · dsimp only [term, radialWeight]
      rw [hlamA, hnormA, Complex.ofReal_div]
      have hsq_pos : (0 : ℝ) < Real.sqrt ((n ^ 2 + 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by positivity)
      have hsq_ne : ((Real.sqrt ((n ^ 2 + 1 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hsq_pos.ne'
      have hX_ne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
      field_simp [hsq_ne, hX_ne]
    · dsimp only [term]
      rw [← hconj, lambdaQ1_conjQ1, conjQ1_norm]
  have h1_zero : term (ptA 1) = 0 := by
    rw [(hterm_eq_pair 1 le_rfl).1]
    have hnot : Real.sqrt ((1 ^ 2 + 1 : ℕ) : ℝ) / X ∉ Set.Ioo a b := by
      intro hmem
      have h1 : a * X < Real.sqrt 2 := by
        have := hmem.1; norm_num at this; rwa [lt_div_iff₀ hX_pos] at this
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h3 : (56 : ℝ) ≤ a * X := by nlinarith
      have h4 : (56 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by nlinarith
      linarith
    rw [smoothBump_eq_zero_of_not_mem hv hnot]; simp
  let S_im : Finset Q1 := (Finset.Icc 2 (Nat.floor (2 * X))).image ptA
  let S_re : Finset Q1 := (Finset.Icc 2 (Nat.floor (2 * X))).image ptB
  have hdisj : Disjoint S_im S_re := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨m, hm, heq⟩ := Finset.mem_image.mp hz2
    have hre := congrArg (fun w : Q1 => w.1.re) heq
    dsimp [ptA, ptB] at hre
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    omega
  have hsum_filt_eq : ∑ z ∈ (boxQ1 M).filter (fun z => z.1.im = 1 ∨ z.1.re = 1), term z =
      ∑ z ∈ S_im ∪ S_re, term z := by
    refine sum_eq_sum_of_zero_outside ?_ ?_
    · intro z hz hnot
      by_contra hne
      have hWne : radialWeight a b v (Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) / X) ≠ 0 := by
        intro h0; apply hne; dsimp only [term]; rw [h0, mul_zero]
      have hrad : Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) / X ∈ Set.Ioo a b := by
        by_contra hno; exact hWne (radialWeight_eq_zero_of_not_mem hv hno)
      have hcond := (Finset.mem_filter.mp hz).2
      have hnorm_lt : ((z.1.norm.natAbs : ℕ) : ℝ) < (b * X) ^ 2 := by
        have h1 : Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) < b * X := by
          have := hrad.2; rwa [div_lt_iff₀ hX_pos] at this
        have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at h2
      have hnorm_gt : (a * X) ^ 2 < ((z.1.norm.natAbs : ℕ) : ℝ) := by
        have h1 : a * X < Real.sqrt ((z.1.norm.natAbs : ℕ) : ℝ) := by
          have := hrad.1; rwa [lt_div_iff₀ hX_pos] at this
        have h2 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at h2
      have hnorm_eq : ((z.1.norm.natAbs : ℕ) : ℝ) = (z.1.re : ℝ) ^ 2 + (z.1.im : ℝ) ^ 2 := by
        rw [← Int.cast_natCast (R := ℝ), GaussianInt.abs_natCast_norm, norm_gaussian_eq]; push_cast; ring
      rw [hnorm_eq] at hnorm_lt hnorm_gt
      have haX : (56 : ℝ) ≤ a * X := by nlinarith
      have hb_pos : 0 < b := by linarith
      have hbX : b * X ≤ 2 * X := by nlinarith
      have haX2 : (56 : ℝ) ^ 2 ≤ (a * X) ^ 2 := pow_le_pow_left₀ (by norm_num) haX 2
      have hbX2 : (b * X) ^ 2 ≤ (2 * X) ^ 2 := pow_le_pow_left₀ (by positivity) hbX 2
      rcases hcond with him1 | hre1
      · have hn_pos : 0 ≤ z.1.re := by linarith [z.2.1]
        have hre_nn : (0 : ℝ) ≤ (z.1.re : ℝ) := by exact_mod_cast hn_pos
        set n : ℕ := z.1.re.toNat
        have hn_cast : (n : ℤ) = z.1.re := Int.toNat_of_nonneg hn_pos
        have hn_ge2 : 2 ≤ n := by
          have h1 : (56 : ℝ) ^ 2 < (z.1.re : ℝ) ^ 2 + 1 := by
            simp only [him1, Int.cast_one, one_pow] at hnorm_gt; linarith
          have : (2 : ℝ) ≤ (z.1.re : ℝ) := by nlinarith
          have : (2 : ℤ) ≤ (n : ℤ) := by rw [hn_cast]; exact_mod_cast this
          omega
        have hn_le : n ≤ Nat.floor (2 * X) := by
          apply Nat.le_floor
          have h1 : (z.1.re : ℝ) ^ 2 < (2 * X) ^ 2 := by
            simp only [him1, Int.cast_one, one_pow] at hnorm_lt; linarith
          have h2 : (z.1.re : ℝ) ≤ 2 * X := by nlinarith
          have h3 : (n : ℝ) = (z.1.re : ℝ) := by exact_mod_cast hn_cast
          linarith
        apply hnot; refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn_ge2, hn_le⟩, ?_⟩)
        apply Subtype.ext; ext <;> simp [ptA, max_eq_left (show 1 ≤ n by omega), hn_cast, him1]
      · have hn_pos : 0 ≤ z.1.im := z.2.2
        have him_nn : (0 : ℝ) ≤ (z.1.im : ℝ) := by exact_mod_cast hn_pos
        set n : ℕ := z.1.im.toNat
        have hn_cast : (n : ℤ) = z.1.im := Int.toNat_of_nonneg hn_pos
        have hn_ge2 : 2 ≤ n := by
          have h1 : (56 : ℝ) ^ 2 < 1 + (z.1.im : ℝ) ^ 2 := by
            simp only [hre1, Int.cast_one, one_pow] at hnorm_gt; linarith
          have : (2 : ℝ) ≤ (z.1.im : ℝ) := by nlinarith
          have : (2 : ℤ) ≤ (n : ℤ) := by rw [hn_cast]; exact_mod_cast this
          omega
        have hn_le : n ≤ Nat.floor (2 * X) := by
          apply Nat.le_floor
          have h1 : (z.1.im : ℝ) ^ 2 < (2 * X) ^ 2 := by
            simp only [hre1, Int.cast_one, one_pow] at hnorm_lt; linarith
          have h2 : (z.1.im : ℝ) ≤ 2 * X := by nlinarith
          have h3 : (n : ℝ) = (z.1.im : ℝ) := by exact_mod_cast hn_cast
          linarith
        apply hnot; refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn_ge2, hn_le⟩, ?_⟩)
        apply Subtype.ext; ext <;> simp [ptB, max_eq_left (show 1 ≤ n by omega), hn_cast, hre1]
    · intro z hz hnot
      have hcond : z.1.im = 1 ∨ z.1.re = 1 := by
        rcases Finset.mem_union.mp hz with h1 | h2
        · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp h1; exact Or.inl rfl
        · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp h2; exact Or.inr rfl
      have hnot_box : z ∉ boxQ1 M := fun hbox => hnot (Finset.mem_filter.mpr ⟨hbox, hcond⟩)
      dsimp only [term]; rw [hbox_supp z hnot_box, mul_zero]
  rw [hsum_filt_eq, Finset.sum_union hdisj]
  have hinjA : Set.InjOn ptA (Finset.Icc 2 (Nat.floor (2 * X)) : Set ℕ) := by
    intro m hm n hn heq
    have hre := congrArg (fun w : Q1 => w.1.re) heq
    dsimp [ptA] at hre
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [max_eq_left hm1, max_eq_left hn1] at hre
    exact_mod_cast hre
  have hinjB : Set.InjOn ptB (Finset.Icc 2 (Nat.floor (2 * X)) : Set ℕ) := by
    intro m hm n hn heq
    have him := congrArg (fun w : Q1 => w.1.im) heq
    dsimp [ptB] at him
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [max_eq_left hm1, max_eq_left hn1] at him
    exact_mod_cast him
  rw [Finset.sum_image hinjA, Finset.sum_image hinjB]
  have hsumB_eq : ∑ n ∈ Finset.Icc 2 (Nat.floor (2 * X)), term (ptB n) =
      ∑ n ∈ Finset.Icc 2 (Nat.floor (2 * X)), term (ptA n) :=
    Finset.sum_congr rfl fun n hn => (hterm_eq_pair n (by have := (Finset.mem_Icc.mp hn).1; omega)).2
  rw [hsumB_eq]
  have hsum_add1 : ∑ n ∈ Finset.Icc 2 (Nat.floor (2 * X)), term (ptA n) =
      ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * X)), term (ptA n) :=
    sum_Icc_two_eq_one (f := fun n => term (ptA n))
      (Nat.le_floor (by norm_num; linarith)) h1_zero
  rw [hsum_add1]
  have hterm_all : ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * X)), term (ptA n) =
      (∑ n ∈ Finset.Icc 1 (Nat.floor (2 * X)),
        ((ArithmeticFunction.vonMangoldt (n ^ 2 + 1) : ℝ) : ℂ) *
          ((smoothBump a b v (Real.sqrt ((n ^ 2 + 1 : ℕ) : ℝ) / X) : ℝ) : ℂ)) / (X : ℂ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun n hn => (hterm_eq_pair n (Finset.mem_Icc.mp hn).1).1
  rw [hterm_all]
  dsimp only [K]; ring

/-- Approximation `eqc:detector-approx`: replacing `√(n^2 + 1) / X` with `n / X` inside
`smoothBump a b v` incurs an error of at most `C * v⁻¹ * log X / X`! -/
theorem detector_approx {J : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ 1 / 16)
    (w : AngularWindowData J δ) {a b : ℝ} (ha : 1 - w.r₀ / 4 ≤ a) (hab : a < b)
    (hb : b ≤ 1 + w.r₀ / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v X : ℝ), 0 < v → 4 * v ≤ b - a → max 64 (64 / w.r₀) ≤ X →
      ‖I_X w a b v X -
        ((Real.pi / 2 : ℝ) : ℂ) *
          ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * X)),
            ((ArithmeticFunction.vonMangoldt (n ^ 2 + 1) : ℝ) : ℂ) *
              ((smoothBump a b v ((n : ℝ) / X) : ℝ) : ℂ)‖ ≤
        C * v⁻¹ * Real.log X / X := by
  obtain ⟨B1, hB1_pos, hB1⟩ := norm_iteratedDeriv_smoothBump_le 1
  refine ⟨32 * Real.pi * B1 + 1, by positivity, fun v X hv hgap hX => ?_⟩
  have hX64 : 64 ≤ X := (le_max_left _ _).trans hX
  have hX_pos : 0 < X := by linarith
  have hX_ne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX_pos.ne'
  have hr0_le : w.r₀ ≤ 1 / 64 := by linarith [w.hr₀_le]
  have ha_ge : 7 / 8 ≤ a := by linarith
  have hb_le : b ≤ 9 / 8 := by linarith
  rw [exact_detector hδ0 hδ_le w ha hab hb hv hX]
  have hpref : (((Real.pi * X / 2 : ℝ) : ℂ) / (X : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) := by
    push_cast; field_simp [hX_ne]
  rw [hpref, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hterm_le : ∀ n ∈ Finset.Icc 1 (Nat.floor (2 * X)),
      ‖((ArithmeticFunction.vonMangoldt (n ^ 2 + 1) : ℝ) : ℂ) *
          ((smoothBump a b v (Real.sqrt ((n ^ 2 + 1 : ℕ) : ℝ) / X) : ℝ) : ℂ) -
        ((ArithmeticFunction.vonMangoldt (n ^ 2 + 1) : ℝ) : ℂ) *
          ((smoothBump a b v ((n : ℝ) / X) : ℝ) : ℂ)‖ ≤
        (16 * B1 * v⁻¹ * Real.log X) / X ^ 2 := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_le : (n : ℝ) ≤ 2 * X := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Real.norm_eq_abs]
    by_cases hsmall : (n : ℝ) < X / 2
    · -- Both `n / X` and `√(n^2 + 1) / X` are `< 3 / 4 < a`, so both bumps vanish!
      have h1 : (n : ℝ) / X < a := by rw [div_lt_iff₀ hX_pos]; nlinarith
      have h2 : Real.sqrt ((n ^ 2 + 1 : ℕ) : ℝ) / X < a := by
        rw [div_lt_iff₀ hX_pos]
        have hsq : ((n ^ 2 + 1 : ℕ) : ℝ) < (a * X) ^ 2 := by
          push_cast
          have h1' : (n : ℝ) ^ 2 < (X / 2) ^ 2 := by nlinarith
          have h2' : (7 / 8 * X) ^ 2 ≤ (a * X) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ha_ge hX_pos.le) 2
          nlinarith
        have := Real.sqrt_lt_sqrt (by positivity) hsq
        rwa [Real.sqrt_sq (by positivity)] at this
      rw [smoothBump_eq_zero_of_not_mem hv (fun h => not_lt_of_gt h1 h.1),
        smoothBump_eq_zero_of_not_mem hv (fun h => not_lt_of_gt h2 h.1), sub_self, abs_zero, mul_zero]
      have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
      positivity
    · push Not at hsmall
      have hlam : ArithmeticFunction.vonMangoldt (n ^ 2 + 1) ≤ Real.log ((n ^ 2 + 1 : ℕ) : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      have hlog_bd : Real.log ((n ^ 2 + 1 : ℕ) : ℝ) ≤ 4 * Real.log X := by
        have h1 : ((n ^ 2 + 1 : ℕ) : ℝ) ≤ X ^ 4 := by
          push_cast
          have hsq1 : (n : ℝ) ^ 2 ≤ (2 * X) ^ 2 := by nlinarith
          have hsq2 : (2 * X) ^ 2 + 1 ≤ X ^ 4 := by
            have h1' : (64 : ℝ) ≤ X ^ 2 := by nlinarith
            have hX2 : 64 * X ^ 2 ≤ X ^ 4 := by
              have h2' := mul_le_mul_of_nonneg_right h1' (sq_nonneg X)
              have h4 : X ^ 2 * X ^ 2 = X ^ 4 := by ring
              linarith
            nlinarith
          linarith
        calc
          Real.log ((n ^ 2 + 1 : ℕ) : ℝ) ≤ Real.log (X ^ 4) := Real.log_le_log (by positivity) h1
          _ = 4 * Real.log X := by rw [Real.log_pow]; norm_num
      have hdiff_arg : |Real.sqrt ((n ^ 2 + 1 : ℕ) : ℝ) / X - (n : ℝ) / X| ≤ 2 / X ^ 2 := by
        rw [← sub_div, abs_div, abs_of_pos hX_pos]
        have hge : (n : ℝ) ≤ Real.sqrt ((n ^ 2 + 1 : ℕ) : ℝ) := by
          rw [← Real.sqrt_sq hn_pos.le]; exact Real.sqrt_le_sqrt (by push_cast; linarith)
        rw [abs_of_nonneg (by linarith)]
        have hmul : (Real.sqrt ((n ^ 2 + 1 : ℕ) : ℝ) - (n : ℝ)) *
            (Real.sqrt ((n ^ 2 + 1 : ℕ) : ℝ) + (n : ℝ)) = 1 := by
          have hsq : Real.sqrt ((n ^ 2 + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) ^ 2 + 1 := by
            rw [Real.sq_sqrt (by positivity)]; push_cast; ring
          nlinarith
        have hsub_le : Real.sqrt ((n ^ 2 + 1 : ℕ) : ℝ) - (n : ℝ) ≤ 2 / X := by
          rw [le_div_iff₀ hX_pos]; nlinarith
        calc
          (Real.sqrt ((n ^ 2 + 1 : ℕ) : ℝ) - (n : ℝ)) / X ≤ (2 / X) / X :=
            div_le_div_of_nonneg_right hsub_le hX_pos.le
          _ = 2 / X ^ 2 := by ring
      have hmvt : |smoothBump a b v (Real.sqrt ((n ^ 2 + 1 : ℕ) : ℝ) / X) -
          smoothBump a b v ((n : ℝ) / X)| ≤ (B1 * v⁻¹) * (2 / X ^ 2) := by
        have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.univ)
          (x := (n : ℝ) / X) (y := Real.sqrt ((n ^ 2 + 1 : ℕ) : ℝ) / X)
          (fun x _ => (smoothBump_contDiff a b v).differentiable (by simp) x)
          (fun x _ => by
            have := hB1 a b v x hv hgap
            simpa [iteratedDeriv_one, pow_one] using this)
          convex_univ (Set.mem_univ _) (Set.mem_univ _)
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hdiff_arg (by positivity))
      have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
      calc
        ArithmeticFunction.vonMangoldt (n ^ 2 + 1) *
            |smoothBump a b v (Real.sqrt ((n ^ 2 + 1 : ℕ) : ℝ) / X) - smoothBump a b v ((n : ℝ) / X)|
          ≤ (4 * Real.log X) * ((B1 * v⁻¹) * (2 / X ^ 2)) :=
            mul_le_mul (hlam.trans hlog_bd) hmvt (abs_nonneg _) (by positivity)
        _ = (8 * B1 * v⁻¹ * Real.log X) / X ^ 2 := by ring
        _ ≤ (16 * B1 * v⁻¹ * Real.log X) / X ^ 2 := by
            gcongr; nlinarith [show 0 ≤ B1 * v⁻¹ * Real.log X by positivity]
  have hsum_le : ‖∑ n ∈ Finset.Icc 1 (Nat.floor (2 * X)),
      (((ArithmeticFunction.vonMangoldt (n ^ 2 + 1) : ℝ) : ℂ) *
          ((smoothBump a b v (Real.sqrt ((n ^ 2 + 1 : ℕ) : ℝ) / X) : ℝ) : ℂ) -
        ((ArithmeticFunction.vonMangoldt (n ^ 2 + 1) : ℝ) : ℂ) *
          ((smoothBump a b v ((n : ℝ) / X) : ℝ) : ℂ))‖ ≤
      (32 * B1 * v⁻¹ * Real.log X) / X := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((Nat.floor (2 * X) + 1 - 1 : ℕ) : ℝ) ≤ 2 * X := by
      simp only [Nat.add_sub_cancel]
      exact Nat.floor_le (by positivity)
    have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
    calc
      ((Nat.floor (2 * X) + 1 - 1 : ℕ) : ℝ) * ((16 * B1 * v⁻¹ * Real.log X) / X ^ 2)
        ≤ (2 * X) * ((16 * B1 * v⁻¹ * Real.log X) / X ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (32 * B1 * v⁻¹ * Real.log X) / X := by field_simp [hX_pos.ne']; ring
  have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  calc
    Real.pi / 2 * ‖∑ n ∈ Finset.Icc 1 (Nat.floor (2 * X)), _‖
      ≤ Real.pi / 2 * ((32 * B1 * v⁻¹ * Real.log X) / X) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (16 * Real.pi * B1) * v⁻¹ * Real.log X / X := by ring
    _ ≤ (32 * Real.pi * B1 + 1) * v⁻¹ * Real.log X / X := by
        have h1 : 0 ≤ v⁻¹ * Real.log X / X := by positivity
        have h2 : 16 * Real.pi * B1 ≤ 32 * Real.pi * B1 + 1 := by
          have : 0 ≤ Real.pi * B1 := by positivity
          linarith
        have hr1 : (16 * Real.pi * B1) * v⁻¹ * Real.log X / X =
            (16 * Real.pi * B1) * (v⁻¹ * Real.log X / X) := by ring
        have hr2 : (32 * Real.pi * B1 + 1) * v⁻¹ * Real.log X / X =
            (32 * Real.pi * B1 + 1) * (v⁻¹ * Real.log X / X) := by ring
        rw [hr1, hr2]
        exact mul_le_mul_of_nonneg_right h2 h1

end GouQuadPrimes
