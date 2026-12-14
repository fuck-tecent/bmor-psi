import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev006
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev017
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev019
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev020
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.SmallKernel -/
section
open MeasureTheory Module Set
open scoped Pointwise

namespace Matveev.SmallKernel

section Count

lemma card_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {δ ρ : ℝ}
    (hδ : 0 < δ) (hρ : 0 ≤ ρ) (s : Finset F) (hs : ∀ x ∈ s, ‖x‖ ≤ ρ)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ ‖x - y‖) : (s.card : ℝ) ≤ (1 + 2 * ρ / δ) ^ finrank ℝ F := by
  borelize F
  let μ : Measure F := Measure.addHaar
  have hdisj : Set.Pairwise (s : Set F) (Function.onFun Disjoint fun c ↦ Metric.ball c (δ / 2)) := by
    rintro c hc d hd hcd
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    linarith [hsep c hc d hd hcd]
  have hsub : (⋃ c ∈ s, Metric.ball (c : F) (δ / 2)) ⊆ Metric.ball 0 (ρ + δ / 2) := by
    refine iUnion₂_subset fun x hx ↦ ?_
    apply Metric.ball_subset_ball'
    rw [dist_zero_right]
    linarith [hs x hx]
  have hδ2 : 0 < δ / 2 := by linarith
  have hR : 0 < ρ + δ / 2 := by linarith
  have h1 : (s.card : ENNReal) * ENNReal.ofReal ((δ / 2) ^ finrank ℝ F) * μ (Metric.ball 0 1) ≤
      ENNReal.ofReal ((ρ + δ / 2) ^ finrank ℝ F) * μ (Metric.ball 0 1) := by
    calc (s.card : ENNReal) * ENNReal.ofReal ((δ / 2) ^ finrank ℝ F) * μ (Metric.ball 0 1)
        = μ (⋃ c ∈ s, Metric.ball (c : F) (δ / 2)) := by
          rw [measure_biUnion_finset hdisj fun c _ ↦ measurableSet_ball]
          simp only [μ.addHaar_ball_of_pos _ hδ2]
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (Metric.ball (0 : F) (ρ + δ / 2)) := measure_mono hsub
      _ = _ := μ.addHaar_ball_of_pos _ hR
  have h2 : (s.card : ENNReal) * ENNReal.ofReal ((δ / 2) ^ finrank ℝ F) ≤
      ENNReal.ofReal ((ρ + δ / 2) ^ finrank ℝ F) :=
    (ENNReal.mul_le_mul_iff_left (Metric.measure_ball_pos _ _ zero_lt_one).ne'
      measure_ball_lt_top.ne).1 h1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have e : 1 + 2 * ρ / δ = (ρ + δ / 2) / (δ / 2) := by
    field_simp
    ring
  rw [e, div_pow, le_div_iff₀ (by positivity)]
  exact h2

end Count

section Box

variable {ι : Type*} [Fintype ι]

lemma setIntegral_Ioo {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) :
    ∫ x in Ioo (-h) h, f x = ∫ x in (-h)..h, f x := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

def box (h : ι → ℝ) : Set (ι → ℝ) := Set.univ.pi fun l ↦ Ioo (-h l) (h l)

lemma box_measurable (h : ι → ℝ) : MeasurableSet (box h) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

lemma integrableOn_box (h : ι → ℝ) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f (box h) := by
  refine IntegrableOn.mono_set (t := Set.univ.pi fun l ↦ Icc (-h l) (h l)) ?_
    (Set.pi_mono fun l _ ↦ Ioo_subset_Icc_self)
  exact hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)

lemma moment (h : ι → ℝ) (hh : ∀ l, 0 < h l) (i j : ι) [DecidableEq ι] :
    ∫ y in box h, y i * y j = if i = j then (∏ l, 2 * h l) * (h i ^ 2 / 3) else 0 := by
  have e1 : ∀ y : ι → ℝ, y i * y j =
      ∏ l, (if l = i then y l else 1) * (if l = j then y l else 1) := by
    intro y
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp
  simp only [e1]
  rw [box, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun l x ↦ (if l = i then x else 1) * (if l = j then x else 1))]
  simp only [setIntegral_Ioo (hh _)]
  split_ifs with hij
  · subst hij
    have e2 : ∀ l, (∫ x in (-h l)..(h l), (if l = i then x else 1) * (if l = i then x else 1)) =
        2 * h l * (if l = i then h i ^ 2 / 3 else 1) := by
      intro l
      split_ifs with hl
      · subst hl
        have : ∀ x : ℝ, x * x = x ^ 2 := fun x ↦ (sq x).symm
        simp only [this, integral_pow]
        push_cast
        ring
      · simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul]
        ring
    simp only [e2]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hij]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def comb (u : ι → F) : (ι → ℝ) →ₗ[ℝ] F where
  toFun y := ∑ j, y j • u j
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

lemma comb_apply (u : ι → F) (y : ι → ℝ) : comb u y = ∑ j, y j • u j := rfl

lemma comb_continuous (u : ι → F) : Continuous (comb u) := by
  have : Continuous fun y : ι → ℝ ↦ ∑ j, y j • u j := by fun_prop
  exact this

lemma integral_sq (h : ι → ℝ) (hh : ∀ l, 0 < h l) (u : ι → F) :
    ∫ y in box h, ‖comb u y‖ ^ 2 = (∏ l, 2 * h l) * ∑ j, h j ^ 2 / 3 * ‖u j‖ ^ 2 := by
  classical
  have e1 : ∀ y : ι → ℝ, ‖comb u y‖ ^ 2 = ∑ i, ∑ j, y i * y j * inner ℝ (u i) (u j) := by
    intro y
    rw [← real_inner_self_eq_norm_sq, comb_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  simp only [e1]
  have hint : ∀ i j, IntegrableOn (fun y : ι → ℝ ↦ y i * y j * inner ℝ (u i) (u j)) (box h) :=
    fun i j ↦ integrableOn_box h (by fun_prop)
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp only [integral_finsetSum _ fun j _ ↦ hint _ j, integral_mul_const, moment h hh, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, real_inner_self_eq_norm_sq]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

lemma volume_box_eq (h : ι → ℝ) (hh : ∀ l, 0 < h l) :
    volume (box h) = ENNReal.ofReal (∏ l, 2 * h l) := by
  rw [box, volume_pi_pi]
  simp only [Real.volume_Ioo]
  rw [ENNReal.ofReal_prod_of_nonneg fun l _ ↦ by have := hh l; positivity]
  exact Finset.prod_congr rfl fun l _ ↦ by congr 1; ring

lemma volume_box (A : ι → ℝ) (hA : ∀ j, 0 < A j) (u : ι → F) {b ε : ℝ}
    (hu : ∀ j, ‖u j‖ ^ 2 ≤ b * A j ^ 2) (hε : 0 < ε) :
    ENNReal.ofReal ((1 - b * Fintype.card ι / (12 * ε ^ 2)) / ∏ j, A j) ≤
      volume {y : ι → ℝ | (∀ j, |y j| < 1 / (2 * A j)) ∧ ‖comb u y‖ < ε} := by
  set h : ι → ℝ := fun j ↦ 1 / (2 * A j) with hh
  have hh0 : ∀ j, 0 < h j := fun j ↦ by have := hA j; simp only [hh]; positivity
  have hprod : ∏ l, 2 * h l = (∏ j, A j)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have := (hA j).ne'
    simp only [hh]
    field_simp
  have hΩ : 0 < ∏ j, A j := Finset.prod_pos fun j _ ↦ hA j
  set G : Set (ι → ℝ) := {y | (∀ j, |y j| < h j) ∧ ‖comb u y‖ < ε} with hG
  set Bd : Set (ι → ℝ) := {y | ε ^ 2 ≤ ‖comb u y‖ ^ 2} with hBd
  have hBdm : MeasurableSet Bd :=
    measurableSet_le measurable_const ((comb_continuous u).norm.pow 2).measurable
  have hcover : box h ⊆ G ∪ (box h ∩ Bd) := by
    intro y hy
    rcases lt_or_ge ‖comb u y‖ ε with hlt | hge
    · exact Or.inl ⟨fun j ↦ abs_lt.mpr (hy j (Set.mem_univ j)), hlt⟩
    · exact Or.inr ⟨hy, pow_le_pow_left₀ hε.le hge 2⟩
  have hcheb : volume (box h ∩ Bd) ≤
      ENNReal.ofReal (b * Fintype.card ι / (12 * ε ^ 2) / ∏ j, A j) := by
    have hfin : volume (box h ∩ Bd) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_left)
      rw [volume_box_eq h hh0]
      exact ENNReal.ofReal_ne_top
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (box h))
      (f := fun y ↦ ‖comb u y‖ ^ 2) (Filter.Eventually.of_forall fun y ↦ by positivity)
      (integrableOn_box h ((comb_continuous u).norm.pow 2)) (ε ^ 2)
    rw [integral_sq h hh0 u, hprod] at h1
    have h2 : (volume.restrict (box h)).real Bd = (volume (box h ∩ Bd)).toReal := by
      rw [Measure.real, Measure.restrict_apply hBdm, inter_comm]
    change ε ^ 2 * (volume.restrict (box h)).real Bd ≤ _ at h1
    rw [h2] at h1
    have h3 : ∑ j, h j ^ 2 / 3 * ‖u j‖ ^ 2 ≤ b * Fintype.card ι / 12 := by
      calc ∑ j, h j ^ 2 / 3 * ‖u j‖ ^ 2 ≤ ∑ _j : ι, b / 12 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hj := hA j
            calc h j ^ 2 / 3 * ‖u j‖ ^ 2 ≤ h j ^ 2 / 3 * (b * A j ^ 2) :=
                  mul_le_mul_of_nonneg_left (hu j) (by positivity)
              _ = b / 12 := by
                  simp only [hh]
                  field_simp
                  ring
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : ε ^ 2 * (volume (box h ∩ Bd)).toReal ≤
        (∏ j, A j)⁻¹ * (b * Fintype.card ι / 12) :=
      h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    have e : b * Fintype.card ι / (12 * ε ^ 2) / ∏ j, A j =
        (∏ j, A j)⁻¹ * (b * Fintype.card ι / 12) / ε ^ 2 := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have h5 : volume (box h) ≤ volume G +
      ENNReal.ofReal (b * Fintype.card ι / (12 * ε ^ 2) / ∏ j, A j) :=
    (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add_right hcheb _))
  rw [volume_box_eq h hh0, hprod] at h5
  have hb : 0 ≤ b * Fintype.card ι / (12 * ε ^ 2) / ∏ j, A j := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
    · simp
    · have : 0 ≤ b := by
        have h1 := (sq_nonneg _).trans (hu j)
        have h2 : 0 < A j ^ 2 := pow_pos (hA j) 2
        exact nonneg_of_mul_nonneg_left h1 h2
      positivity
  have e2 : (1 - b * Fintype.card ι / (12 * ε ^ 2)) / ∏ j, A j =
      (∏ j, A j)⁻¹ - b * Fintype.card ι / (12 * ε ^ 2) / ∏ j, A j := by
    rw [sub_div, one_div]
  rw [e2, ENNReal.ofReal_sub _ hb]
  exact tsub_le_iff_right.mpr h5

end Box

theorem small_kernel {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : ι → ℝ) (hA : ∀ j, 0 < A j) (u : ι → F) {b δ : ℝ}
    (hu : ∀ j, ‖u j‖ ^ 2 ≤ b * A j ^ 2) (hδ : 0 < δ) (Γ : AddSubgroup (ι → ℝ))
    (hΓ : Γ ≤ intLattice ι) (hΓ0 : ∀ γ ∈ Γ, comb u γ = 0)
    (hsep : ∀ x ∈ intLattice ι, x ∉ Γ → δ ≤ ‖comb u x‖) {k : ℕ}
    (hk : finrank ℝ (Submodule.span ℝ (Γ : Set (ι → ℝ))) = k) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : Fin k → ι → ℝ, LinearIndependent ℝ m ∧ (∀ i, m i ∈ Γ) ∧
      (1 - b * Fintype.card ι / (12 * ε ^ 2)) * ∏ i, ‖fun j ↦ m i j * A j‖ ≤
        (2 * ε / δ) ^ (Fintype.card ι - k) * ∏ j, A j := by
  classical
  set B : Set (ι → ℝ) := {y | (∀ j, |y j| < 1 / (2 * A j)) ∧ ‖comb u y‖ < ε} with hB
  have hBo : IsOpen B := by
    have h1 : IsOpen {y : ι → ℝ | ∀ j, |y j| < 1 / (2 * A j)} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_lt (by fun_prop) continuous_const
    exact h1.inter (isOpen_lt (comb_continuous u).norm continuous_const)
  have hBc : Convex ℝ B := by
    intro x hx y hy a c ha hc hac
    have hlt : ∀ p q r : ℝ, p < r → q < r → a * p + c * q < r := by
      intro p q r hp hq
      rcases ha.eq_or_lt with h0 | h0
      · have : c = 1 := by linarith
        rw [← h0, this]; linarith
      · have h1 : a * p < a * r := mul_lt_mul_of_pos_left hp h0
        have h2 : c * q ≤ c * r := mul_le_mul_of_nonneg_left hq.le hc
        have h3 : a * r + c * r = r := by rw [← add_mul, hac, one_mul]
        linarith
    refine ⟨fun j ↦ ?_, ?_⟩
    · refine lt_of_le_of_lt ?_ (hlt _ _ _ (hx.1 j) (hy.1 j))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]
    · refine lt_of_le_of_lt ?_ (hlt _ _ _ hx.2 hy.2)
      rw [map_add, map_smul, map_smul]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
  set g : (ι → ℝ) → ℝ := fun y ↦ ‖fun j ↦ y j * A j‖ with hg
  have hgB : ∀ t : ℝ, 0 < t → ∀ x ∈ t • B, ∀ y ∈ t • B, x - y ∈ Γ → g (x - y) < t := by
    rintro t ht _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
    rw [hg]
    refine (pi_norm_lt_iff ht).mpr fun j ↦ ?_
    have h1 := hx.1 j
    have h2 := hy.1 j
    have hj := hA j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    have e : (t * x j - t * y j) * A j = t * ((x j - y j) * A j) := by ring
    rw [e, abs_mul, abs_of_pos ht, abs_mul, abs_of_pos hj]
    have h3 : |x j - y j| * A j < 1 := by
      have h4 : |x j - y j| ≤ |x j| + |y j| := abs_sub _ _
      have h5 : |x j - y j| < 1 / A j := by
        have e2 : 1 / A j = 1 / (2 * A j) + 1 / (2 * A j) := by field_simp; norm_num
        rw [e2]
        linarith
      rwa [lt_div_iff₀ hj] at h5
    calc t * (|x j - y j| * A j) < t * 1 := mul_lt_mul_of_pos_left h3 ht
      _ = t := mul_one t
  have hgpos : ∀ γ ∈ Γ, γ ≠ 0 → 0 < g γ := by
    intro γ _ hne
    rw [hg]
    refine norm_pos_iff.mpr fun h0 ↦ hne (funext fun j ↦ ?_)
    have := congrFun h0 j
    exact (mul_eq_zero.mp this).resolve_right (hA j).ne'
  have hgfin : ∀ R : ℝ, {γ | γ ∈ Γ ∧ g γ ≤ R}.Finite := by
    intro R
    have hf : (Set.univ.pi fun j : ι ↦
        ((fun z : ℤ ↦ (z : ℝ)) '' Icc (-⌈R / A j⌉) ⌈R / A j⌉)).Finite :=
      Set.Finite.pi fun j ↦ (Set.finite_Icc _ _).image _
    refine hf.subset ?_
    rintro γ ⟨hγ, hR⟩ j -
    obtain ⟨z, hz⟩ := hΓ hγ j
    refine ⟨z, ?_, hz.symm⟩
    have h1 : |γ j * A j| ≤ R := (norm_le_pi_norm (fun j ↦ γ j * A j) j).trans hR
    rw [abs_mul, abs_of_pos (hA j), hz, ← le_div_iff₀ (hA j)] at h1
    obtain ⟨h2, h3⟩ := abs_le.mp (h1.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩
  obtain ⟨m, hm, hmΓ, t₀, ht₀⟩ := SuccMinima.exists_minima volume hBo hBc Γ g hgB hgpos hgfin hk
  refine ⟨m, hm, hmΓ, ?_⟩
  have hfr : finrank ℝ (ι → ℝ) = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℝ
  rw [hfr] at ht₀
  set n := Fintype.card ι with hn
  set Ω := ∏ j, A j with hΩdef
  have hΩ : 0 < Ω := Finset.prod_pos fun j _ ↦ hA j
  set p := 1 - b * n / (12 * ε ^ 2) with hp
  set G := ∏ i, g (m i) with hG
  have hG0 : 0 ≤ G := Finset.prod_nonneg fun i _ ↦ norm_nonneg _
  
  have hrank : finrank ℝ (LinearMap.range (comb u)) ≤ n - k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (comb u)
    rw [hfr] at h1
    have h2 : Submodule.span ℝ (Γ : Set (ι → ℝ)) ≤ LinearMap.ker (comb u) :=
      Submodule.span_le.mpr fun γ hγ ↦ LinearMap.mem_ker.mpr (hΓ0 γ hγ)
    have h3 := Submodule.finrank_mono h2
    omega
  have key : ∀ t ≥ max t₀ 1, G * p / Ω ≤ (1 / t + 2 * ε / δ) ^ (n - k) := by
    intro t ht
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
    have htp : 0 < t := by linarith
    obtain ⟨S, hSm, hSB, hSp, hSv⟩ := ht₀ t ((le_max_left _ _).trans ht)
    have hSb : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨∑ j, t * (1 / (2 * A j)), fun x hx ↦ ?_⟩
      obtain ⟨y, hy, rfl⟩ := hSB hx
      have hnn : ∀ j, 0 ≤ t * (1 / (2 * A j)) := fun j ↦ by have := hA j; positivity
      rw [Metric.mem_closedBall, dist_zero_right,
        pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ ↦ hnn j)]
      intro j
      simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos htp]
      exact (mul_le_mul_of_nonneg_left (hy.1 j).le htp.le).trans
        (Finset.single_le_sum (f := fun j ↦ t * (1 / (2 * A j))) (fun i _ ↦ hnn i)
          (Finset.mem_univ j))
    obtain ⟨v₀, Q, hQS, hQΛ, hQ⟩ := blichfeldt_count (intLattice ι) le_rfl
      (by rw [AddSubgroup.relIndex_self]; exact one_ne_zero) S hSm hSb
    rw [AddSubgroup.relIndex_self, Nat.cast_one, one_mul] at hQ
    
    have hsepQ : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ ‖comb u x - comb u y‖ := by
      intro x hx y hy hne
      have h1 : x - y ∈ intLattice ι := by
        have := (intLattice ι).sub_mem (hQΛ x hx) (hQΛ y hy)
        simpa using this
      rw [← map_sub]
      exact hsep _ h1 fun h2 ↦ hne (hSp x (hQS hx) y (hQS hy) h2)
    set f : (ι → ℝ) → LinearMap.range (comb u) := fun y ↦ (comb u).rangeRestrict y with hf
    have hnorm : ∀ x y, ‖f x - f y‖ = ‖comb u x - comb u y‖ := fun x y ↦ rfl
    have hinj : Set.InjOn f Q := by
      intro x hx y hy hxy
      by_contra hne
      have h1 := hsepQ x hx y hy hne
      rw [← hnorm, hxy, sub_self, norm_zero] at h1
      linarith
    have hcount : (Q.card : ℝ) ≤ (1 + 2 * (t * ε) / δ) ^ (n - k) := by
      have h1 := card_le hδ (by positivity : 0 ≤ t * ε) (Q.image f) (fun x hx ↦ by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨z, hz, rfl⟩ := hSB (hQS hy)
          change ‖comb u (t • z)‖ ≤ t * ε
          rw [map_smul, norm_smul, Real.norm_of_nonneg htp.le]
          exact mul_le_mul_of_nonneg_left hz.2.le htp.le) (fun x hx y hy hxy ↦ by
          obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy
          rw [hnorm]
          exact hsepQ x hx' y hy' fun h ↦ hxy (by rw [h]))
      rw [Finset.card_image_of_injOn hinj] at h1
      refine h1.trans (pow_le_pow_right₀ ?_ hrank)
      have : 0 ≤ 2 * (t * ε) / δ := by positivity
      linarith
    have hvol : ENNReal.ofReal (G * t ^ (n - k)) * ENNReal.ofReal (p / Ω) ≤
        ENNReal.ofReal ((1 + 2 * (t * ε) / δ) ^ (n - k)) := by
      calc ENNReal.ofReal (G * t ^ (n - k)) * ENNReal.ofReal (p / Ω)
          ≤ ENNReal.ofReal (G * t ^ (n - k)) * volume B := by
            gcongr
            exact volume_box A hA u hu hε
        _ ≤ volume S := hSv
        _ ≤ Q.card := hQ
        _ = ENNReal.ofReal Q.card := (ENNReal.ofReal_natCast _).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal hcount
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol
    have e1 : (1 + 2 * (t * ε) / δ) ^ (n - k) = t ^ (n - k) * (1 / t + 2 * ε / δ) ^ (n - k) := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [e1] at hvol
    have e2 : G * t ^ (n - k) * (p / Ω) = t ^ (n - k) * (G * p / Ω) := by ring
    rw [e2] at hvol
    exact le_of_mul_le_mul_left hvol (pow_pos htp _)
  have hlim : Filter.Tendsto (fun t : ℝ ↦ (1 / t + 2 * ε / δ) ^ (n - k)) Filter.atTop
      (nhds ((0 + 2 * ε / δ) ^ (n - k))) := by
    refine Filter.Tendsto.pow (Filter.Tendsto.add ?_ tendsto_const_nhds) _
    exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).congr fun t ↦ (one_div t).symm
  have hfin := ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨_, key⟩)
  rw [zero_add, div_le_iff₀ hΩ] at hfin
  linarith

end Matveev.SmallKernel
end

/- Matveev.W0Numerics -/
section
open Real

namespace Matveev

noncomputable def w0L (n κ : ℕ) : ℝ :=
  exp (2.25 * n + 13) * n * √(n : ℝ) * ((n : ℝ) + 3) * n * xi0 (n - 1) κ

noncomputable def w0R (n κ : ℕ) : ℝ :=
  1.5 * exp 1 * 0.99 * (4.4 * n + 7) * (2.25 * n + 13) * Cn n κ

lemma rat_step (m : ℕ) (κ : ℕ) (hκ : κ = 1 ∨ κ = 2) {n : ℝ} (hn : n = (m : ℝ) + 9) :
    (64 / 63 : ℝ) ^ 16 * 3.1 * (n + 1) ^ 2 * (2 * n + 1) * (n + 4) * n ^ κ *
        ((2 * n + 3) * (2 * n + 1 + 2 * κ) * (n + 2) * n ^ κ * ((4.4 * n + 7) * (2.25 * n + 13))) ≤
      4 * (2 * n + 4) * (4.4 * n + 11.4) * (2.25 * n + 15.25) * (2 * n + 3 + 2 * κ) * (n + 3) *
        (n + 1) ^ κ * (n ^ 2 * (n + 3) * (2 * n * (n - 1) ^ κ)) := by
  subst hn
  rw [← sub_nonneg]
  rcases hκ with rfl | rfl
  · push_cast; ring_nf; positivity
  · push_cast; ring_nf; positivity

lemma exp_quarter_le : exp 0.25 ≤ (64 / 63 : ℝ) ^ 16 := by
  have h := exp_bound_div_one_sub_of_interval (x := 1 / 64) (by norm_num) (by norm_num)
  have e : exp 0.25 = exp (1 / 64) ^ 16 := by rw [← exp_nat_mul]; norm_num
  rw [e]
  calc exp (1 / 64) ^ 16 ≤ (1 / (1 - 1 / 64)) ^ 16 := by gcongr
    _ = (64 / 63 : ℝ) ^ 16 := by norm_num

lemma exp_w0 (n : ℕ) : exp (2.25 * n + 13) = exp 1 ^ (2 * n + 13) * exp 0.25 ^ n := by
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  congr 1; push_cast; ring

lemma sqrt_succ_le (n : ℝ) (hn : 0 ≤ n) : √(n + 1) * (2 * n) ≤ √n * (2 * n + 1) := by
  have h1 : √(n + 1) * (2 * n) = √((n + 1) * (2 * n) ^ 2) := by
    rw [Real.sqrt_mul (by linarith), Real.sqrt_sq (by linarith)]
  have h2 : √n * (2 * n + 1) = √(n * (2 * n + 1) ^ 2) := by
    rw [Real.sqrt_mul hn, Real.sqrt_sq (by linarith)]
  rw [h1, h2]
  exact Real.sqrt_le_sqrt (by nlinarith)

lemma xi0_succ_eq (n κ : ℕ) (hn : 3 ≤ n) :
    xi0 n κ * ((n : ℝ) - 1) ^ κ = 3.1 * (n : ℝ) ^ κ * xi0 (n - 1) κ := by
  have h1 : n - 1 ≠ 0 := by omega
  have h2 : n - 1 ≠ 1 := by omega
  have h3 : n ≠ 0 := by omega
  have h4 : n ≠ 1 := by omega
  have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  unfold xi0
  rw [if_neg h3, if_neg h4, if_neg h1, if_neg h2, hc]
  have : 3.1 ^ n = 3.1 * (3.1 : ℝ) ^ (n - 1) := by
    rw [← pow_succ', show n - 1 + 1 = n by omega]
  rw [this]; ring

lemma Cn_succ_eq (n κ : ℕ) (hn : 1 ≤ n) (hκ : 0 < κ) :
    Cn (n + 1) κ * ((2 * n + 1 + 2 * κ) * (n + 2) * (n : ℝ) ^ κ) =
      Cn n κ * (4 * exp 1 * (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 2) *
        (2 * n + 3 + 2 * κ) * (n + 3) * ((n : ℝ) + 1) ^ κ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have h4 : (4 * (((n + 1 : ℕ) : ℝ) + 1)) ^ (n + 1 + 1) =
      4 * ((n : ℝ) + 1) * (4 * ((n : ℝ) + 1)) ^ (n + 1) * (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 2) := by
    push_cast; rw [div_pow, mul_pow, mul_pow]; field_simp; ring
  have hκ0 : (κ : ℝ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  unfold Cn
  rw [h4, Nat.factorial_succ]
  push_cast
  simp only [div_pow, mul_pow]
  generalize (2 : ℝ) ^ κ = T
  generalize exp 1 ^ κ = Eκ
  generalize ((n : ℝ) + 1) ^ κ = N1
  generalize (n : ℝ) ^ κ = N0
  generalize (4 * ((n : ℝ) + 1)) ^ (n + 1) = F
  generalize (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 2) = Q
  field_simp
  ring

lemma pow_succ_div_ge (n : ℕ) :
    exp 1 * (2 * n + 4) ≤ (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 2) * (2 * n + 3) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hq : (0 : ℝ) < ((n : ℝ) + 2) / ((n : ℝ) + 1) := by positivity
  have hx : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hlog := le_log_one_add_of_nonneg hx
  have e1 : 1 + 1 / ((n : ℝ) + 1) = ((n : ℝ) + 2) / ((n : ℝ) + 1) := by field_simp; ring
  have e2 : 2 * (1 / ((n : ℝ) + 1)) / (1 / ((n : ℝ) + 1) + 2) = 2 / (2 * n + 3) := by
    field_simp; ring
  rw [e1, e2] at hlog
  have h3 : (0 : ℝ) < 2 * n + 3 := by positivity
  
  have hpow : exp (((n : ℝ) + 2) * (2 / (2 * n + 3))) ≤ (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 2) := by
    rw [← exp_log (pow_pos hq (n + 2)), log_pow]
    apply exp_le_exp.mpr
    push_cast
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  have e3 : ((n : ℝ) + 2) * (2 / (2 * n + 3)) = 1 + 1 / (2 * n + 3) := by field_simp; ring
  rw [e3, exp_add] at hpow
  have h5 : 1 + 1 / (2 * (n : ℝ) + 3) ≤ exp (1 / (2 * n + 3)) := by
    have := add_one_le_exp (1 / (2 * (n : ℝ) + 3)); linarith
  have h6 : exp 1 * (1 + 1 / (2 * (n : ℝ) + 3)) ≤
      (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 2) :=
    (mul_le_mul_of_nonneg_left h5 (exp_pos 1).le).trans hpow
  have e4 : exp 1 * (2 * n + 4) = exp 1 * (1 + 1 / (2 * (n : ℝ) + 3)) * (2 * n + 3) := by
    field_simp; ring
  rw [e4]
  exact mul_le_mul_of_nonneg_right h6 h3.le

lemma w0_step (n κ : ℕ) (hκ : κ = 1 ∨ κ = 2) (hn : 9 ≤ n) (ih : w0L n κ ≤ w0R n κ) :
    w0L (n + 1) κ ≤ w0R (n + 1) κ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  set r : ℝ := ((m + 9 : ℕ) : ℝ) with hr
  have hr9 : r = (m : ℝ) + 9 := by rw [hr]; push_cast; ring
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hr0 : 0 < r := by rw [hr9]; linarith
  have hr1 : 0 < r - 1 := by rw [hr9]; linarith
  have hc1 : ((m + 9 + 1 : ℕ) : ℝ) = r + 1 := by rw [hr]; push_cast; ring
  have hsub : m + 9 + 1 - 1 = m + 9 := by omega
  have hκ0 : 0 < κ := by rcases hκ with h | h <;> omega
  
  set X := exp (2.25 * r + 13) * √r * xi0 (m + 9 - 1) κ with hX
  set Y := 1.5 * exp 1 * 0.99 * Cn (m + 9) κ with hY
  have hX0 : 0 ≤ X := by
    have := xi0_pos (m + 9 - 1) κ hκ; positivity
  have hCn0 : 0 ≤ Cn (m + 9) κ := Cn_nonneg _ _
  have hY0 : 0 ≤ Y := by positivity
  set a := 2 * r * (r - 1) ^ κ with ha
  set b := (2 * r + 3) * (2 * r + 1 + 2 * κ) * (r + 2) * r ^ κ with hb
  set c := r ^ 2 * (r + 3) with hc
  set u := (4.4 * r + 7) * (2.25 * r + 13) with hu
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have hc0 : 0 < c := by positivity
  set LN := (64 / 63 : ℝ) ^ 16 * 3.1 * (r + 1) ^ 2 * (2 * r + 1) * (r + 4) * r ^ κ with hLN
  set RN := 4 * (2 * r + 4) * (4.4 * r + 11.4) * (2.25 * r + 15.25) * (2 * r + 3 + 2 * κ) *
    (r + 3) * (r + 1) ^ κ with hRN
  have hrat : LN * (b * u) ≤ RN * (c * a) := by
    have := rat_step m κ hκ hr9
    rw [hLN, hb, hu, hRN, hc, ha]
    linarith
  
  have hih : X * c ≤ Y * u := by
    have e1 : w0L (m + 9) κ = X * c := by rw [w0L, hX, hc, ← hr]; ring
    have e2 : w0R (m + 9) κ = Y * u := by rw [w0R, hY, hu, ← hr]; ring
    rw [← e1, ← e2]; exact ih
  
  have hA : w0L (m + 9 + 1) κ * a ≤ exp 1 ^ 2 * X * LN := by
    have hE : exp (2.25 * (r + 1) + 13) ≤ exp (2.25 * r + 13) * (exp 1 ^ 2 * (64 / 63 : ℝ) ^ 16) := by
      have : exp (2.25 * (r + 1) + 13) = exp (2.25 * r + 13) * (exp 1 ^ 2 * exp 0.25) := by
        rw [← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; push_cast; ring
      rw [this]
      gcongr
      exact exp_quarter_le
    have hs := sqrt_succ_le r hr0.le
    have hxi := xi0_succ_eq (m + 9) κ (by omega)
    rw [← hr] at hxi
    unfold w0L
    rw [hc1, hsub]
    
    have hxi0 : 0 ≤ xi0 (m + 9 - 1) κ := (xi0_pos _ κ hκ).le
    have hxin : 0 ≤ xi0 (m + 9) κ := (xi0_pos _ κ hκ).le
    calc exp (2.25 * (r + 1) + 13) * (r + 1) * √(r + 1) * (r + 1 + 3) * (r + 1) * xi0 (m + 9) κ *
          (2 * r * (r - 1) ^ κ)
        = exp (2.25 * (r + 1) + 13) * (r + 1) * (r + 1 + 3) * (r + 1) *
            (√(r + 1) * (2 * r)) * (xi0 (m + 9) κ * (r - 1) ^ κ) := by ring
      _ ≤ exp (2.25 * r + 13) * (exp 1 ^ 2 * (64 / 63 : ℝ) ^ 16) * (r + 1) * (r + 1 + 3) *
            (r + 1) * (√r * (2 * r + 1)) * (3.1 * r ^ κ * xi0 (m + 9 - 1) κ) := by
          rw [hxi]
          gcongr
      _ = exp 1 ^ 2 * X * LN := by rw [hX, hLN]; ring
  
  have hB : exp 1 ^ 2 * Y * RN ≤ w0R (m + 9 + 1) κ * b := by
    have hC := Cn_succ_eq (m + 9) κ (by omega) hκ0
    have hq := pow_succ_div_ge (m + 9)
    rw [← hr] at hC hq
    unfold w0R
    rw [hc1]
    calc exp 1 ^ 2 * Y * RN
        = 1.5 * exp 1 * 0.99 * (4.4 * (r + 1) + 7) * (2.25 * (r + 1) + 13) * Cn (m + 9) κ *
            (4 * exp 1 * (2 * r + 3 + 2 * κ) * (r + 3) * (r + 1) ^ κ) * (exp 1 * (2 * r + 4)) := by
          rw [hY, hRN]; ring
      _ ≤ 1.5 * exp 1 * 0.99 * (4.4 * (r + 1) + 7) * (2.25 * (r + 1) + 13) * Cn (m + 9) κ *
            (4 * exp 1 * (2 * r + 3 + 2 * κ) * (r + 3) * (r + 1) ^ κ) *
            (((r + 2) / (r + 1)) ^ (m + 9 + 2) * (2 * r + 3)) := by
          gcongr
      _ = 1.5 * exp 1 * 0.99 * (4.4 * (r + 1) + 7) * (2.25 * (r + 1) + 13) *
            (Cn (m + 9) κ * (4 * exp 1 * ((r + 2) / (r + 1)) ^ (m + 9 + 2) *
              (2 * r + 3 + 2 * κ) * (r + 3) * (r + 1) ^ κ)) * (2 * r + 3) := by ring
      _ = 1.5 * exp 1 * 0.99 * (4.4 * (r + 1) + 7) * (2.25 * (r + 1) + 13) *
            (Cn (m + 9 + 1) κ * ((2 * r + 1 + 2 * κ) * (r + 2) * r ^ κ)) * (2 * r + 3) := by
          rw [hC]
      _ = 1.5 * exp 1 * 0.99 * (4.4 * (r + 1) + 7) * (2.25 * (r + 1) + 13) *
            Cn (m + 9 + 1) κ * b := by rw [hb]; ring
  have hLN0 : 0 ≤ LN := by positivity
  have key : w0L (m + 9 + 1) κ * (a * b * c) ≤ w0R (m + 9 + 1) κ * (a * b * c) := by
    calc w0L (m + 9 + 1) κ * (a * b * c) = (w0L (m + 9 + 1) κ * a) * (b * c) := by ring
      _ ≤ (exp 1 ^ 2 * X * LN) * (b * c) := mul_le_mul_of_nonneg_right hA (by positivity)
      _ = exp 1 ^ 2 * LN * b * (X * c) := by ring
      _ ≤ exp 1 ^ 2 * LN * b * (Y * u) := mul_le_mul_of_nonneg_left hih (by positivity)
      _ = exp 1 ^ 2 * Y * (LN * (b * u)) := by ring
      _ ≤ exp 1 ^ 2 * Y * (RN * (c * a)) := mul_le_mul_of_nonneg_left hrat (by positivity)
      _ = (exp 1 ^ 2 * Y * RN) * (c * a) := by ring
      _ ≤ (w0R (m + 9 + 1) κ * b) * (c * a) := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = w0R (m + 9 + 1) κ * (a * b * c) := by ring
  exact le_of_mul_le_mul_right key (by positivity)

lemma sqrt_le_of_le_sq {x s : ℝ} (hs : 0 ≤ s) (h : x ≤ s ^ 2) : √x ≤ s :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hs)

lemma w0_of_bounds (n κ : ℕ) (hκ : κ = 1 ∨ κ = 2) {s : ℝ} (hs : √(n : ℝ) ≤ s)
    (hnum : (2.7182818286 : ℝ) ^ (2 * n + 13) * ((64 / 63 : ℝ) ^ 16) ^ n * n * s * ((n : ℝ) + 3) *
        n * xi0 (n - 1) κ ≤
      1.5 * 2.7182818283 * 0.99 * (4.4 * n + 7) * (2.25 * n + 13) *
        (16 / ((n.factorial : ℝ) * κ) * (2.7182818283 : ℝ) ^ n * (2 * n + 1 + 2 * κ) * (n + 2) *
          (4 * ((n : ℝ) + 1)) ^ (n + 1) * (2.7182818283 * n / 2) ^ κ)) :
    w0L n κ ≤ w0R n κ := by
  have he_u := exp_one_lt_d9
  have he_l := exp_one_gt_d9
  have hq := exp_quarter_le
  have hxi := (xi0_pos (n - 1) κ hκ).le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hL : w0L n κ ≤ (2.7182818286 : ℝ) ^ (2 * n + 13) * ((64 / 63 : ℝ) ^ 16) ^ n * n * s *
      ((n : ℝ) + 3) * n * xi0 (n - 1) κ := by
    unfold w0L
    rw [exp_w0]
    gcongr
  have hR : 1.5 * 2.7182818283 * 0.99 * (4.4 * n + 7) * (2.25 * n + 13) *
      (16 / ((n.factorial : ℝ) * κ) * (2.7182818283 : ℝ) ^ n * (2 * n + 1 + 2 * κ) * (n + 2) *
        (4 * ((n : ℝ) + 1)) ^ (n + 1) * (2.7182818283 * n / 2) ^ κ) ≤ w0R n κ := by
    unfold w0R Cn
    gcongr
  linarith

lemma w0_base (n κ : ℕ) (hκ : κ = 1 ∨ κ = 2) (h2 : 2 ≤ n) (h9 : n ≤ 9) : w0L n κ ≤ w0R n κ := by
  interval_cases n
  · refine w0_of_bounds 2 κ hκ (s := 1.4143) (sqrt_le_of_le_sq (by norm_num) (by norm_num)) ?_
    rcases hκ with rfl | rfl <;> norm_num [xi0, Nat.factorial]
  · refine w0_of_bounds 3 κ hκ (s := 1.7321) (sqrt_le_of_le_sq (by norm_num) (by norm_num)) ?_
    rcases hκ with rfl | rfl <;> norm_num [xi0, Nat.factorial]
  · refine w0_of_bounds 4 κ hκ (s := 2) (sqrt_le_of_le_sq (by norm_num) (by norm_num)) ?_
    rcases hκ with rfl | rfl <;> norm_num [xi0, Nat.factorial]
  · refine w0_of_bounds 5 κ hκ (s := 2.2361) (sqrt_le_of_le_sq (by norm_num) (by norm_num)) ?_
    rcases hκ with rfl | rfl <;> norm_num [xi0, Nat.factorial]
  · refine w0_of_bounds 6 κ hκ (s := 2.4495) (sqrt_le_of_le_sq (by norm_num) (by norm_num)) ?_
    rcases hκ with rfl | rfl <;> norm_num [xi0, Nat.factorial]
  · refine w0_of_bounds 7 κ hκ (s := 2.6458) (sqrt_le_of_le_sq (by norm_num) (by norm_num)) ?_
    rcases hκ with rfl | rfl <;> norm_num [xi0, Nat.factorial]
  · refine w0_of_bounds 8 κ hκ (s := 2.8285) (sqrt_le_of_le_sq (by norm_num) (by norm_num)) ?_
    rcases hκ with rfl | rfl <;> norm_num [xi0, Nat.factorial]
  · refine w0_of_bounds 9 κ hκ (s := 3) (sqrt_le_of_le_sq (by norm_num) (by norm_num)) ?_
    rcases hκ with rfl | rfl <;> norm_num [xi0, Nat.factorial]

lemma w0_ge_nine (κ : ℕ) (hκ : κ = 1 ∨ κ = 2) : ∀ n, 9 ≤ n → w0L n κ ≤ w0R n κ := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact w0_base 9 κ hκ (by norm_num) le_rfl
  | succ k hk ih => exact w0_step k κ hκ hk ih

theorem w0_core (n κ : ℕ) (hκ : κ = 1 ∨ κ = 2) (hn : 2 ≤ n) : w0L n κ ≤ w0R n κ := by
  rcases le_or_gt n 9 with h | h
  · exact w0_base n κ hκ hn h
  · exact w0_ge_nine κ hκ n h.le

end Matveev
end

/- Matveev.ZeroCount -/
section
open MvPolynomial Finset Module

namespace Matveev.Zero

variable {ι : Type*}

noncomputable def box (T : Option ι → ℕ) : Submodule ℂ (R ι) := restrictSupport ℂ {m | ∀ i, m i ≤ T i}

lemma mem_box {T : Option ι → ℕ} {f : R ι} : f ∈ box T ↔ ∀ m ∈ f.support, ∀ i, m i ≤ T i :=
  mem_restrictSupport_iff ℂ

lemma box_mono {T T' : Option ι → ℕ} (h : T ≤ T') : box T ≤ box T' :=
  restrictSupport_mono ℂ fun _ hm i ↦ (hm i).trans (h i)

lemma mul_mem_box {T T' : Option ι → ℕ} {f g : R ι} (hf : f ∈ box T) (hg : g ∈ box T') :
    f * g ∈ box (T + T') := by
  classical
  rw [mem_box] at *
  intro m hm i
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul f g hm)
  exact Nat.add_le_add (hf a ha i) (hg b hb i)

lemma exists_mem_box [Fintype ι] (f : R ι) : ∃ T : Option ι → ℕ, f ∈ box T :=
  ⟨fun i ↦ f.degreeOf i, mem_box.mpr fun _ hm i ↦ monomial_le_degreeOf i hm⟩

lemma exists_mem_box_of_finset [Fintype ι] {κ : Type*} (s : Finset κ) (f : κ → R ι) :
    ∃ T : Option ι → ℕ, ∀ k ∈ s, f k ∈ box T := by
  choose T hT using fun k ↦ exists_mem_box (f k)
  refine ⟨fun i ↦ ∑ k ∈ s, T k i, fun k hk ↦ box_mono (fun i ↦ ?_) (hT k)⟩
  exact single_le_sum (f := fun k ↦ T k i) (fun _ _ ↦ Nat.zero_le _) hk

section Finite

variable [Fintype ι]

lemma box_le_span (T : Option ι → ℕ) : ∃ s : Finset (R ι), box T ≤ Submodule.span ℂ (s : Set (R ι)) ∧
    s.card ≤ ∏ i, (T i + 1) := by
  classical
  set s : Finset (R ι) := (Fintype.piFinset fun i ↦ range (T i + 1)).image
    fun m ↦ monomial (Finsupp.equivFunOnFinite.symm m) (1 : ℂ) with hs
  refine ⟨s, ?_, ?_⟩
  · rw [box, restrictSupport_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    refine Submodule.subset_span ?_
    rw [hs, coe_image]
    refine ⟨fun i ↦ m i, ?_, ?_⟩
    · rw [mem_coe, Fintype.mem_piFinset]
      intro i
      rw [mem_range]
      have := hm i
      omega
    · refine congrArg (fun m ↦ monomial m (1 : ℂ)) ?_
      ext i
      simp
  · refine card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    simp

instance (T : Option ι → ℕ) : FiniteDimensional ℂ (box (ι := ι) T) := by
  obtain ⟨s, hs, -⟩ := box_le_span T
  have : FiniteDimensional ℂ (Submodule.span ℂ (s : Set (R ι))) := FiniteDimensional.span_finset ℂ s
  exact Submodule.finiteDimensional_of_le hs

lemma finrank_box_le (T : Option ι → ℕ) : finrank ℂ (box (ι := ι) T) ≤ ∏ i, (T i + 1) := by
  obtain ⟨s, hs, hcard⟩ := box_le_span T
  have : FiniteDimensional ℂ (Submodule.span ℂ (s : Set (R ι))) := FiniteDimensional.span_finset ℂ s
  exact (Submodule.finrank_mono hs).trans ((finrank_span_finset_le_card s).trans hcard)

end Finite

noncomputable def red (J : Ideal (R ι)) : R ι →ₗ[ℂ] (R ι ⧸ J) := (Ideal.Quotient.mkₐ ℂ J).toLinearMap

lemma red_eq_zero {J : Ideal (R ι)} {f : R ι} : red J f = 0 ↔ f ∈ J := Ideal.Quotient.eq_zero_iff_mem

noncomputable def hd (J : Ideal (R ι)) (U : Submodule ℂ (R ι)) : ℕ := finrank ℂ (U.map (red J))

lemma hd_mono (J : Ideal (R ι)) {U U' : Submodule ℂ (R ι)} [FiniteDimensional ℂ U'] (h : U ≤ U') :
    hd J U ≤ hd J U' := Submodule.finrank_mono (Submodule.map_mono h)

lemma hd_le (J : Ideal (R ι)) (U : Submodule ℂ (R ι)) [FiniteDimensional ℂ U] : hd J U ≤ finrank ℂ U :=
  Submodule.finrank_map_le _ _

lemma hd_anti {J J' : Ideal (R ι)} (h : J ≤ J') (U : Submodule ℂ (R ι)) [FiniteDimensional ℂ U] :
    hd J' U ≤ hd J U := by
  have h1 : U.map (red J') = (U.map (red J)).map (Ideal.Quotient.factorₐ ℂ h).toLinearMap := by
    rw [← Submodule.map_comp]
    rfl
  rw [hd, h1]
  exact Submodule.finrank_map_le _ _

lemma hd_step {J J' : Ideal (R ι)} (hJ : J ≤ J') {f : R ι} (hf : f ∈ J') (hreg : ∀ g, f * g ∈ J → g ∈ J)
    {U U' : Submodule ℂ (R ι)} [FiniteDimensional ℂ U] (hU : ∀ g ∈ U', f * g ∈ U) :
    hd J' U + hd J U' ≤ hd J U := by
  set V := U.map (red J) with hV
  set φ : V →ₗ[ℂ] (R ι ⧸ J') := (Ideal.Quotient.factorₐ ℂ hJ).toLinearMap.domRestrict V with hφ
  have hrange : LinearMap.range φ = U.map (red J') := by
    rw [hφ, LinearMap.range_domRestrict, hV, ← Submodule.map_comp]
    rfl
  
  set μ : (R ι ⧸ J) →ₗ[ℂ] (R ι ⧸ J) := LinearMap.mulLeft ℂ (red J f) with hμ
  have hμinj : Function.Injective μ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : red J (f * g) = 0 := hx
    exact red_eq_zero.mpr (hreg g (red_eq_zero.mp h1))
  have hsub : (U'.map (red J)).map μ ≤ V := by
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨f * g, hU g hg, rfl⟩
  have hker : ((U'.map (red J)).map μ).comap V.subtype ≤ LinearMap.ker φ := by
    rintro ⟨x, hx⟩ hmem
    obtain ⟨_, ⟨g, hg, rfl⟩, hgx⟩ := hmem
    rw [LinearMap.mem_ker]
    have h1 : φ ⟨x, hx⟩ = red J' (f * g) := by
      show Ideal.Quotient.factorₐ ℂ hJ x = _
      have h2 : x = red J (f * g) := hgx.symm
      rw [h2]
      rfl
    rw [h1, red_eq_zero]
    exact J'.mul_mem_right _ hf
  have h1 : finrank ℂ (((U'.map (red J)).map μ).comap V.subtype) = hd J U' := by
    rw [(Submodule.comapSubtypeEquivOfLe hsub).finrank_eq]
    exact (Submodule.equivMapOfInjective μ hμinj _).finrank_eq.symm
  have h2 := Submodule.finrank_mono hker
  have h3 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange] at h3
  rw [h1] at h2
  show finrank ℂ (U.map (red J')) + hd J U' ≤ finrank ℂ V
  omega

def locIdeal (P : Set (Ideal (R ι))) (hP : ∀ p ∈ P, p.IsPrime) (fs : List (R ι)) : Ideal (R ι) :=
  { add_mem' := by
      intro a b ha hb p hp
      obtain ⟨s, hs, hsa⟩ := ha p hp
      obtain ⟨u, hu, hub⟩ := hb p hp
      refine ⟨s * u, fun h ↦ ((hP p hp).mem_or_mem h).elim hs hu, ?_⟩
      have e : s * u * (a + b) = u * (s * a) + s * (u * b) := by ring
      rw [e]
      exact add_mem (Ideal.mul_mem_left _ _ hsa) (Ideal.mul_mem_left _ _ hub)
    carrier := {g | ∀ p ∈ P, ∃ s ∉ p, s * g ∈ Ideal.ofList fs}
    zero_mem' := fun p hp ↦ ⟨1, fun h ↦ (hP p hp).ne_top ((Ideal.eq_top_iff_one _).mpr h), by
      rw [mul_zero]; exact zero_mem _⟩
    smul_mem' := by
      intro c a ha p hp
      obtain ⟨s, hs, hsa⟩ := ha p hp
      refine ⟨s, hs, ?_⟩
      rw [smul_eq_mul, mul_left_comm]
      exact Ideal.mul_mem_left _ _ hsa }

lemma sum_choose (c : ℕ) (a b : ℕ → ℕ) (k : ℕ) (hb : ∀ τ, c * (τ + k).choose k ≤ b τ) (h0 : b 0 ≤ a 0)
    (hs : ∀ τ, b (τ + 1) + a τ ≤ a (τ + 1)) (τ : ℕ) : c * (τ + (k + 1)).choose (k + 1) ≤ a τ := by
  induction τ with
  | zero =>
    have h1 := (hb 0).trans h0
    simpa using h1
  | succ τ ih =>
    have h1 := hb (τ + 1)
    have h2 := hs τ
    have h3 : (τ + 1 + (k + 1)).choose (k + 1) = (τ + 1 + k).choose k + (τ + (k + 1)).choose (k + 1) := by
      have e1 : τ + 1 + (k + 1) = (τ + 1 + k) + 1 := by ring
      have e2 : τ + (k + 1) = τ + 1 + k := by ring
      rw [e1, e2, Nat.choose_succ_succ]
    rw [h3, mul_add]
    omega

theorem count [Fintype ι] (P : Set (Ideal (R ι))) (hP : ∀ p ∈ P, p.IsPrime)
    (L : Option ι → ℕ) (fs : List (R ι)) (hL : ∀ f ∈ fs, f ∈ box L)
    (hreg : ∀ p ∈ P, ∀ (i : ℕ) (hi : i < fs.length) (g : R ι),
      (∃ s ∉ p, s * (fs[i] * g) ∈ Ideal.ofList (fs.take i)) → ∃ s ∉ p, s * g ∈ Ideal.ofList (fs.take i))
    (T : Option ι → ℕ) (c : ℕ) (hc : c ≤ hd (locIdeal P hP fs) (box T)) (τ : ℕ) :
    c * (τ + fs.length).choose fs.length ≤ ∏ i, (T i + τ * L i + 1) := by
  set J : ℕ → Ideal (R ι) := fun i ↦ locIdeal P hP (fs.take i) with hJ
  set a : ℕ → ℕ → ℕ := fun i τ ↦ hd (J i) (box (T + τ • L)) with ha
  
  have key : ∀ k ≤ fs.length, ∀ τ, c * (τ + k).choose k ≤ a (fs.length - k) τ := by
    intro k
    induction k with
    | zero =>
      intro _ τ
      rw [Nat.choose_zero_right, mul_one, Nat.sub_zero]
      refine hc.trans ?_
      rw [ha]
      simp only [hJ, List.take_length]
      exact hd_mono _ (box_mono (by intro i; simp))
    | succ k ih =>
      intro hk τ
      set i := fs.length - (k + 1) with hi
      have hil : i < fs.length := by omega
      have hi1 : fs.length - k = i + 1 := by omega
      have hb := ih (by omega)
      rw [hi1] at hb
      have htake : fs.take (i + 1) = fs.take i ++ [fs[i]] := List.take_succ_eq_append_getElem hil
      have hofle : Ideal.ofList (fs.take i) ≤ Ideal.ofList (fs.take (i + 1)) := by
        rw [htake, Ideal.ofList_append]
        exact le_sup_left
      have hle : J i ≤ J (i + 1) := by
        intro g hg p hp
        obtain ⟨s, hs, hsg⟩ := hg p hp
        exact ⟨s, hs, hofle hsg⟩
      have hmem : fs[i] ∈ J (i + 1) := by
        intro p hp
        refine ⟨1, fun h ↦ (hP p hp).ne_top ((Ideal.eq_top_iff_one _).mpr h), ?_⟩
        rw [one_mul, htake]
        exact Ideal.subset_span (List.mem_append_right _ (List.mem_singleton_self _))
      have hinj : ∀ g, fs[i] * g ∈ J i → g ∈ J i := fun g hg p hp ↦ hreg p hp i hil g (hg p hp)
      refine sum_choose c (a i) (a (i + 1)) k hb (hd_anti hle _) (fun τ ↦ ?_) τ
      refine hd_step hle hmem hinj fun g hg ↦ ?_
      have h1 := mul_mem_box (hL _ (List.getElem_mem hil)) hg
      refine box_mono ?_ h1
      intro j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact le_of_eq (by ring)
  have h1 := key fs.length le_rfl τ
  rw [Nat.sub_self] at h1
  refine h1.trans ((hd_le _ _).trans ((finrank_box_le _).trans (le_of_eq ?_)))
  simp

end Matveev.Zero
end
