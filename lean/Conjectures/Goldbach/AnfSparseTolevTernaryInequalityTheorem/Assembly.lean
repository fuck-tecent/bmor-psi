import Conjectures.Goldbach.AnfSparseTolevTernaryInequalityTheorem.KernelMajor
import Conjectures.Goldbach.AnfSparseTolevTernaryInequalityTheorem.MinorArcsVaughan
import Mathlib.Data.Nat.Totient

namespace TolevTernary.Assembly

open scoped BigOperators Pointwise
open Filter MeasureTheory Set Real TolevTernary TolevTernary.VdC TolevTernary.Minor

lemma continuous_I_main (X : ℕ) (c : ℝ) : Continuous (fun α => I_main X c α) := by
  unfold I_main
  have hab : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_le_self X 2
  simp_rw [intervalIntegral.integral_of_le hab]
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
  · intro α; unfold eChar; fun_prop
  · intro α; exact Filter.Eventually.of_forall fun t => by rw [norm_eChar]
  · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · exact Filter.Eventually.of_forall fun t => by unfold eChar; fun_prop

lemma integrable_S_P_cube {X : ℕ} (hX : 2 ≤ X) {c η δ : ℝ} (hδ : 0 < δ) {r : ℕ} (hr : 1 ≤ r) :
    Integrable (fun α : ℝ => S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)) := by
  have hcont : Continuous (fun α : ℝ => S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)) := by
    unfold S_P K_r eChar; fun_prop
  refine ((integrable_K_r hδ hr).const_mul (((X : ℝ) * Real.log (X : ℝ)) ^ 3)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun α => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_eChar, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (K_r_nonneg δ r α)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_S_P_le hX c α) 3) (K_r_nonneg δ r α)

lemma integrable_I_main_cube {X : ℕ} {c η δ : ℝ} (hδ : 0 < δ) {r : ℕ} (hr : 1 ≤ r) :
    Integrable (fun α : ℝ => I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)) := by
  have hcont : Continuous (fun α : ℝ => I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)) := by
    have h1 := continuous_I_main X c
    have h2 : Continuous (fun α : ℝ => eChar (-η * α)) := by unfold eChar; fun_prop
    have h3 : Continuous (fun α : ℝ => (K_r δ r α : ℂ)) := by unfold K_r; fun_prop
    fun_prop
  refine ((integrable_K_r hδ hr).const_mul ((X : ℝ) ^ 3)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun α => ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_eChar, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (K_r_nonneg δ r α)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_I_main_le_len c α) 3) (K_r_nonneg δ r α)

lemma prime_triple_fourier_eq {X : ℕ} {c η δ : ℝ} (hδ : 0 < δ) {r : ℕ} (hr : 1 ≤ r) :
    (∫ α : ℝ, S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)).re =
      ∑ p₁ ∈ (Finset.Ioc (X / 2) X).filter Nat.Prime,
        ∑ p₂ ∈ (Finset.Ioc (X / 2) X).filter Nat.Prime,
          ∑ p₃ ∈ (Finset.Ioc (X / 2) X).filter Nat.Prime,
            Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * Real.log (p₃ : ℝ) *
              iterBox δ (2 * r - 1) ((p₁ : ℝ) ^ c + (p₂ : ℝ) ^ c + (p₃ : ℝ) ^ c - η) := by
  set P := (Finset.Ioc (X / 2) X).filter Nat.Prime
  have hexpand : ∀ α : ℝ, S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ) =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P,
        ((Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * Real.log (p₃ : ℝ) : ℝ) : ℂ) *
          (((Real.sinc (2 * Real.pi * δ * α) : ℝ) ^ (2 * r) : ℂ) *
            eChar (((p₁ : ℝ) ^ c + (p₂ : ℝ) ^ c + (p₃ : ℝ) ^ c - η) * α)) := by
    intro α
    rw [pow_three]
    unfold S_P K_r
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₃ _ => ?_
    have hexp : eChar (α * (p₁ : ℝ) ^ c) * eChar (α * (p₂ : ℝ) ^ c) * eChar (α * (p₃ : ℝ) ^ c) * eChar (-η * α) =
        eChar (((p₁ : ℝ) ^ c + (p₂ : ℝ) ^ c + (p₃ : ℝ) ^ c - η) * α) := by
      rw [← eChar_add, ← eChar_add, ← eChar_add]
      congr 1; ring
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow]
    calc (Real.log (p₁ : ℝ) : ℂ) * eChar (α * (p₁ : ℝ) ^ c) *
            ((Real.log (p₂ : ℝ) : ℂ) * eChar (α * (p₂ : ℝ) ^ c) *
              ((Real.log (p₃ : ℝ) : ℂ) * eChar (α * (p₃ : ℝ) ^ c))) *
            eChar (-η * α) * (Real.sinc (2 * Real.pi * δ * α) : ℂ) ^ (2 * r)
        = (Real.log (p₁ : ℝ) : ℂ) * (Real.log (p₂ : ℝ) : ℂ) * (Real.log (p₃ : ℝ) : ℂ) *
            ((Real.sinc (2 * Real.pi * δ * α) : ℂ) ^ (2 * r) *
              (eChar (α * (p₁ : ℝ) ^ c) * eChar (α * (p₂ : ℝ) ^ c) * eChar (α * (p₃ : ℝ) ^ c) * eChar (-η * α))) := by
            ring
      _ = _ := by rw [hexp]
  have hint_term : ∀ p₁ ∈ P, ∀ p₂ ∈ P, ∀ p₃ ∈ P,
      Integrable (fun α : ℝ =>
        ((Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * Real.log (p₃ : ℝ) : ℝ) : ℂ) *
          (((Real.sinc (2 * Real.pi * δ * α) : ℝ) ^ (2 * r) : ℂ) *
            eChar (((p₁ : ℝ) ^ c + (p₂ : ℝ) ^ c + (p₃ : ℝ) ^ c - η) * α))) := by
    intro p₁ _ p₂ _ p₃ _
    apply Integrable.const_mul
    have h0 := integrable_sinc_pow hδ (m := 2 * r) (by omega)
    refine h0.norm.mono' (by unfold eChar; fun_prop) (Filter.Eventually.of_forall fun α => ?_)
    rw [norm_mul, norm_eChar, mul_one]
  have hcomplex : ∫ α : ℝ, S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ) =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P,
        ((Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * Real.log (p₃ : ℝ) *
          iterBox δ (2 * r - 1) ((p₁ : ℝ) ^ c + (p₂ : ℝ) ^ c + (p₃ : ℝ) ^ c - η) : ℝ) : ℂ) := by
    simp_rw [hexpand]
    rw [integral_finsetSum P (fun p₁ hp₁ =>
      integrable_finsetSum P (fun p₂ hp₂ =>
        integrable_finsetSum P (fun p₃ hp₃ => hint_term p₁ hp₁ p₂ hp₂ p₃ hp₃)))]
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    rw [integral_finsetSum P (fun p₂ hp₂ =>
      integrable_finsetSum P (fun p₃ hp₃ => hint_term p₁ hp₁ p₂ hp₂ p₃ hp₃))]
    refine Finset.sum_congr rfl fun p₂ hp₂ => ?_
    rw [integral_finsetSum P (fun p₃ hp₃ => hint_term p₁ hp₁ p₂ hp₂ p₃ hp₃)]
    refine Finset.sum_congr rfl fun p₃ _ => ?_
    rw [integral_const_mul, fourierInv_sinc_pow hδ hr]
    push_cast; ring
  rw [hcomplex]
  simp only [Complex.re_sum, Complex.ofReal_re]

lemma norm_cube_sub_cube (u v : ℂ) :
    ‖u ^ 3 - v ^ 3‖ ≤ ‖u - v‖ * (‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2) := by
  have hfac : u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) := by ring
  rw [hfac, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ‖u ^ 2 + u * v + v ^ 2‖ ≤ ‖u ^ 2 + u * v‖ + ‖v ^ 2‖ := norm_add_le _ _
    _ ≤ ‖u ^ 2‖ + ‖u * v‖ + ‖v ^ 2‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = ‖u‖ ^ 2 + ‖u‖ * ‖v‖ + ‖v‖ ^ 2 := by rw [norm_pow, norm_pow, norm_mul]

lemma integral_abs_gt_inv_cube {τ₀ : ℝ} (hτ : 0 < τ₀) :
    ∫ α in {x : ℝ | τ₀ < |x|}, (1 / |α|) ^ 3 = 1 / τ₀ ^ 2 := by
  have hset : {x : ℝ | τ₀ < |x|} = Set.Ioi τ₀ ∪ Set.Iio (-τ₀) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have hdisj : Disjoint (Set.Ioi τ₀) (Set.Iio (-τ₀)) :=
    Set.disjoint_left.mpr fun x h1 h2 => by
      simp only [Set.mem_Ioi, Set.mem_Iio] at h1 h2; linarith
  have hpos_int : IntegrableOn (fun α : ℝ => (1 / |α|) ^ 3) (Set.Ioi τ₀) := by
    have h1 : IntegrableOn (fun α : ℝ => α ^ (-3 : ℝ)) (Set.Ioi τ₀) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hτ
    refine h1.congr_fun (fun α hα => ?_) measurableSet_Ioi
    simp only [Set.mem_Ioi] at hα
    have hαpos : 0 < α := lt_trans hτ hα
    rw [abs_of_pos hαpos, one_div, inv_pow, ← Real.rpow_natCast α 3, ← Real.rpow_neg hαpos.le]
    norm_num
  have hpos_val : ∫ α in Set.Ioi τ₀, (1 / |α|) ^ 3 = 1 / (2 * τ₀ ^ 2) := by
    have heq : ∫ α in Set.Ioi τ₀, (1 / |α|) ^ 3 = ∫ α in Set.Ioi τ₀, α ^ (-3 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun α hα => ?_
      simp only [Set.mem_Ioi] at hα
      have hαpos : 0 < α := lt_trans hτ hα
      rw [abs_of_pos hαpos, one_div, inv_pow, ← Real.rpow_natCast α 3, ← Real.rpow_neg hαpos.le]
      norm_num
    rw [heq, integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hτ]
    have hpow : τ₀ ^ ((-3 : ℝ) + 1) = (τ₀ ^ 2)⁻¹ := by
      rw [show (-3 : ℝ) + 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hτ.le, Real.rpow_two]
    rw [hpow]
    field_simp
    ring
  have hneg_eq : ∫ α in Set.Iio (-τ₀), (1 / |α|) ^ 3 = ∫ α in Set.Ioi τ₀, (1 / |α|) ^ 3 := by
    have h1 := integral_comp_neg_Ioi (f := fun α : ℝ => (1 / |α|) ^ 3) τ₀
    rw [MeasureTheory.integral_Iic_eq_integral_Iio] at h1
    simpa [abs_neg] using h1.symm
  have hneg_int : IntegrableOn (fun α : ℝ => (1 / |α|) ^ 3) (Set.Iio (-τ₀)) := by
    have h1 := hpos_int.comp_neg
    have hpre : -Set.Ioi τ₀ = Set.Iio (-τ₀) := by
      ext x; simp only [Set.mem_neg, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
    rw [hpre] at h1
    refine h1.congr_fun (fun α _ => by simp [abs_neg]) measurableSet_Iio
  rw [hset, setIntegral_union hdisj measurableSet_Iio hpos_int hneg_int, hneg_eq, hpos_val]
  ring

lemma integral_I_main_tail {X : ℕ} (hX : 10 ≤ X) {c η δ τ₀ : ℝ}
    (hc1 : 1 < c) (hc2 : c < 2) (hδ : 0 < δ) {r : ℕ} (hr : 1 ≤ r) (hτ : 0 < τ₀) :
    ‖∫ α in {x : ℝ | τ₀ < |x|}, I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)‖ ≤
      64 / ((X : ℝ) ^ (3 * (c - 1)) * τ₀ ^ 2) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hmeas : MeasurableSet {x : ℝ | τ₀ < |x|} := measurableSet_lt measurable_const continuous_abs.measurable
  have hbd : ∀ α ∈ {x : ℝ | τ₀ < |x|},
      ‖I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)‖ ≤
        (64 / (X : ℝ) ^ (3 * (c - 1))) * (1 / |α|) ^ 3 := by
    intro α hα
    simp only [Set.mem_ofPred_eq] at hα
    have hα_ne : α ≠ 0 := by intro h0; rw [h0, abs_zero] at hα; linarith
    have hI := norm_I_main_le_osc (by omega : 4 ≤ X) hc1 hα_ne
    have hX2_ge : (X : ℝ) / 4 ≤ ((X / 2 : ℕ) : ℝ) := by
      have h1 : X ≤ 4 * (X / 2) := by omega
      have h1r : (X : ℝ) ≤ 4 * ((X / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hpow_ge : (1 / 4 : ℝ) * (X : ℝ) ^ (c - 1) ≤ ((X / 2 : ℕ) : ℝ) ^ (c - 1) := by
      have h4 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (c - 1) := by
        calc (1 / 4 : ℝ) = (1 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 4 : ℝ) ^ (c - 1) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      calc (1 / 4 : ℝ) * (X : ℝ) ^ (c - 1)
          ≤ (1 / 4 : ℝ) ^ (c - 1) * (X : ℝ) ^ (c - 1) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = ((1 / 4 : ℝ) * (X : ℝ)) ^ (c - 1) := (Real.mul_rpow (by norm_num) hXpos.le).symm
        _ ≤ ((X / 2 : ℕ) : ℝ) ^ (c - 1) := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have hI4 : ‖I_main X c α‖ ≤ (4 / (X : ℝ) ^ (c - 1)) * (1 / |α|) := by
      have hpos1 : 0 < |α| * ((1 / 4 : ℝ) * (X : ℝ) ^ (c - 1)) := by positivity
      calc ‖I_main X c α‖ ≤ 1 / (|α| * ((X / 2 : ℕ) : ℝ) ^ (c - 1)) := hI
        _ ≤ 1 / (|α| * ((1 / 4 : ℝ) * (X : ℝ) ^ (c - 1))) := by gcongr
        _ = (4 / (X : ℝ) ^ (c - 1)) * (1 / |α|) := by field_simp
    rw [norm_mul, norm_mul, norm_pow, norm_eChar, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (K_r_nonneg δ r α)]
    have hpow3 : ‖I_main X c α‖ ^ 3 ≤ (64 / (X : ℝ) ^ (3 * (c - 1))) * (1 / |α|) ^ 3 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hI4 3
      rw [mul_pow, div_pow, ← Real.rpow_natCast ((X : ℝ) ^ (c - 1)) 3, ← Real.rpow_mul hXpos.le,
        show (4 : ℝ) ^ 3 = 64 by norm_num, show (c - 1) * ((3 : ℕ) : ℝ) = 3 * (c - 1) by push_cast; ring] at h
      exact h
    calc ‖I_main X c α‖ ^ 3 * K_r δ r α ≤ ‖I_main X c α‖ ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left (K_r_le_one δ r α) (pow_nonneg (norm_nonneg _) 3)
      _ = ‖I_main X c α‖ ^ 3 := mul_one _
      _ ≤ (64 / (X : ℝ) ^ (3 * (c - 1))) * (1 / |α|) ^ 3 := hpow3
  have hint_dom : IntegrableOn (fun α : ℝ => (64 / (X : ℝ) ^ (3 * (c - 1))) * (1 / |α|) ^ 3) {x : ℝ | τ₀ < |x|} := by
    have hset : {x : ℝ | τ₀ < |x|} = Set.Ioi τ₀ ∪ Set.Iio (-τ₀) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by linarith)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (by linarith)
    have hpos_int : IntegrableOn (fun α : ℝ => (1 / |α|) ^ 3) (Set.Ioi τ₀) := by
      have h1 : IntegrableOn (fun α : ℝ => α ^ (-3 : ℝ)) (Set.Ioi τ₀) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hτ
      refine h1.congr_fun (fun α hα => ?_) measurableSet_Ioi
      simp only [Set.mem_Ioi] at hα
      have hαpos : 0 < α := lt_trans hτ hα
      rw [abs_of_pos hαpos, one_div, inv_pow, ← Real.rpow_natCast α 3, ← Real.rpow_neg hαpos.le]
      norm_num
    have hneg_int : IntegrableOn (fun α : ℝ => (1 / |α|) ^ 3) (Set.Iio (-τ₀)) := by
      have h1 := hpos_int.comp_neg
      have hpre : -Set.Ioi τ₀ = Set.Iio (-τ₀) := by
        ext x; simp only [Set.mem_neg, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
      rw [hpre] at h1
      refine h1.congr_fun (fun α _ => by simp [abs_neg]) measurableSet_Iio
    rw [hset]
    exact (hpos_int.union hneg_int).const_mul _
  have hnorm_int : IntegrableOn (fun α : ℝ => ‖I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)‖) {x : ℝ | τ₀ < |x|} :=
    (integrable_I_main_cube hδ hr).norm.integrableOn
  calc ‖∫ α in {x : ℝ | τ₀ < |x|}, I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)‖
      ≤ ∫ α in {x : ℝ | τ₀ < |x|}, ‖I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ α in {x : ℝ | τ₀ < |x|}, (64 / (X : ℝ) ^ (3 * (c - 1))) * (1 / |α|) ^ 3 :=
        setIntegral_mono_on hnorm_int hint_dom hmeas hbd
    _ = (64 / (X : ℝ) ^ (3 * (c - 1))) * ∫ α in {x : ℝ | τ₀ < |x|}, (1 / |α|) ^ 3 :=
        integral_const_mul _ _
    _ = 64 / ((X : ℝ) ^ (3 * (c - 1)) * τ₀ ^ 2) := by
        rw [integral_abs_gt_inv_cube hτ]; ring

lemma integral_split_three {f : ℝ → ℂ} (hf : Integrable f) {τ₀ T : ℝ} (hτT : τ₀ < T) :
    ∫ α : ℝ, f α =
      (∫ α in {x : ℝ | |x| ≤ τ₀}, f α) +
      (∫ α in {x : ℝ | τ₀ < |x| ∧ |x| ≤ T}, f α) +
      (∫ α in {x : ℝ | T < |x|}, f α) := by
  have hm2 : MeasurableSet {x : ℝ | τ₀ < |x| ∧ |x| ≤ T} :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hm3 : MeasurableSet {x : ℝ | T < |x|} := measurableSet_lt measurable_const continuous_abs.measurable
  have h12 : {x : ℝ | |x| ≤ T} = {x : ℝ | |x| ≤ τ₀} ∪ {x : ℝ | τ₀ < |x| ∧ |x| ≤ T} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union]; constructor
    · intro h
      by_cases h1 : |x| ≤ τ₀
      · exact Or.inl h1
      · exact Or.inr ⟨not_le.mp h1, h⟩
    · rintro (h | ⟨_, h⟩)
      · linarith
      · exact h
  have hd12 : Disjoint {x : ℝ | |x| ≤ τ₀} {x : ℝ | τ₀ < |x| ∧ |x| ≤ T} :=
    Set.disjoint_left.mpr fun x h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; linarith
  have hall : (Set.univ : Set ℝ) = {x : ℝ | |x| ≤ T} ∪ {x : ℝ | T < |x|} := by
    ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]; exact le_or_gt |x| T
  have hd_all : Disjoint {x : ℝ | |x| ≤ T} {x : ℝ | T < |x|} :=
    Set.disjoint_left.mpr fun x h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; linarith
  rw [← setIntegral_univ, hall, setIntegral_union hd_all hm3 hf.integrableOn hf.integrableOn,
    h12, setIntegral_union hd12 hm2 hf.integrableOn hf.integrableOn]

lemma integral_split_two {f : ℝ → ℂ} (hf : Integrable f) (τ₀ : ℝ) :
    ∫ α : ℝ, f α = (∫ α in {x : ℝ | |x| ≤ τ₀}, f α) + (∫ α in {x : ℝ | τ₀ < |x|}, f α) := by
  have hm2 : MeasurableSet {x : ℝ | τ₀ < |x|} := measurableSet_lt measurable_const continuous_abs.measurable
  have hall : (Set.univ : Set ℝ) = {x : ℝ | |x| ≤ τ₀} ∪ {x : ℝ | τ₀ < |x|} := by
    ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]; exact le_or_gt |x| τ₀
  have hd : Disjoint {x : ℝ | |x| ≤ τ₀} {x : ℝ | τ₀ < |x|} :=
    Set.disjoint_left.mpr fun x h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; linarith
  rw [← setIntegral_univ, hall, setIntegral_union hd hm2 hf.integrableOn hf.integrableOn]

/-! ### Modular region bounds for `tolev_of_rh` -/

private lemma tolev_major_diff_bound
    {C : ℝ} (hC : 0 < C)
    (hRH_bd : ∀ n : ℕ, 2 ≤ n →
      |(∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k) - (n : ℝ)| ≤
        C * Real.sqrt (n : ℝ) * (Real.log (2 * (n : ℝ))) ^ 2)
    {X r : ℕ} (hX10000 : 10000 ≤ X) (hr1 : 1 ≤ r)
    {c η δ K_maj : ℝ} (hc1 : 1 < c) (hc2 : c < (15 : ℝ) / 14) (hδ_ker_pos : 0 < δ)
    (hKmaj_le : K_maj ≤ (X : ℝ) ^ (((1 / 10 : ℝ) * (1 / 14 - (c - 1))) / 4))
    (h800_le : 800 * c * (800 * max C 1 * (20 : ℝ) ^ 4) ≤ K_maj) :
    let τ₀ : ℝ := (X : ℝ) ^ ((1 : ℝ) / 10 - c)
    ‖∫ α in {x : ℝ | |x| ≤ τ₀},
      (S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ) -
        I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ))‖ ≤
      (1 / (800 * c)) * (X : ℝ) ^ (3 - c) := by
  intro τ₀
  set δ_gap : ℝ := (1 / 10 : ℝ) * (1 / 14 - (c - 1))
  set M_C : ℝ := max C 1
  have hMC_ge1 : 1 ≤ M_C := le_max_right C 1
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hτ0_pos : 0 < τ₀ := Real.rpow_pos_of_pos hXpos _
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 1 ≤ (X : ℝ) := by
      have := Real.exp_one_lt_d9
      have hX' : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX10000
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlog2X_le : Real.log (2 * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
    rw [Real.log_mul (by norm_num) hXpos.ne']
    have h1 : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ X))
    linarith
  have hR1_eq : {x : ℝ | |x| ≤ τ₀} = Set.Icc (-τ₀) τ₀ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  have hpt : ∀ α ∈ {x : ℝ | |x| ≤ τ₀},
      ‖S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ) -
        I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)‖ ≤
        400 * M_C * (X : ℝ) ^ ((13 : ℝ) / 5) * (Real.log (X : ℝ)) ^ 4 := by
    intro α hα
    simp only [Set.mem_ofPred_eq] at hα
    have hfg : S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ) -
        I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ) =
        (S_P X c α ^ 3 - I_main X c α ^ 3) * eChar (-η * α) * (K_r δ r α : ℂ) := by ring
    rw [hfg, norm_mul, norm_mul, norm_eChar, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (K_r_nonneg δ r α)]
    have hdiff1 := norm_S_P_sub_S_Λ (by omega : 4 ≤ X) c α
    have hdiff2 := rh_S_Λ_sub_I_main hC hRH_bd (by omega : 4 ≤ X) hc1 (α := α)
    have hαXc : |α| * (X : ℝ) ^ c ≤ (X : ℝ) ^ ((1 : ℝ) / 10) := by
      calc |α| * (X : ℝ) ^ c ≤ τ₀ * (X : ℝ) ^ c := mul_le_mul_of_nonneg_right hα (by positivity)
        _ = (X : ℝ) ^ ((1 : ℝ) / 10) := by dsimp only [τ₀]; rw [← Real.rpow_add hXpos]; congr 1; ring
    have hX10_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10) := Real.one_le_rpow hX1 (by norm_num)
    have hsqrt_eq : Real.sqrt (X : ℝ) = (X : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (X : ℝ)
    have hdiff_tot : ‖S_P X c α - I_main X c α‖ ≤ 100 * M_C * (X : ℝ) ^ ((3 : ℝ) / 5) * (Real.log (X : ℝ)) ^ 2 := by
      have htri : ‖S_P X c α - I_main X c α‖ ≤ ‖S_P X c α - S_Λ X c α‖ + ‖S_Λ X c α - I_main X c α‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h4pc : 2 + 4 * Real.pi * c * |α| * (X : ℝ) ^ c ≤ 24 * (X : ℝ) ^ ((1 : ℝ) / 10) := by
        have hpi : Real.pi ≤ 4 := Real.pi_le_four
        have h1 : 4 * Real.pi * c ≤ 22 := by nlinarith
        have h2 : 4 * Real.pi * c * (|α| * (X : ℝ) ^ c) ≤ 22 * (X : ℝ) ^ ((1 : ℝ) / 10) :=
          mul_le_mul h1 hαXc (by positivity) (by positivity)
        linarith
      have hlog2_sq : (Real.log (2 * (X : ℝ))) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2X_le 2
        linarith [show (2 * Real.log (X : ℝ)) ^ 2 = 4 * (Real.log (X : ℝ)) ^ 2 by ring]
      have hprod_pow : (X : ℝ) ^ ((1 : ℝ) / 10) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) ^ ((3 : ℝ) / 5) := by
        rw [← Real.rpow_add hXpos]; norm_num
      have h2' : ‖S_Λ X c α - I_main X c α‖ ≤ 96 * M_C * (X : ℝ) ^ ((3 : ℝ) / 5) * (Real.log (X : ℝ)) ^ 2 := by
        have hstep1 : (2 + 4 * Real.pi * c * |α| * (X : ℝ) ^ c) * M_C * Real.sqrt (X : ℝ) *
            (Real.log (2 * (X : ℝ))) ^ 2 ≤
            (24 * (X : ℝ) ^ ((1 : ℝ) / 10)) * M_C * (X : ℝ) ^ ((1 : ℝ) / 2) * (4 * (Real.log (X : ℝ)) ^ 2) := by
          rw [hsqrt_eq]; gcongr
        have hstep2 : (24 * (X : ℝ) ^ ((1 : ℝ) / 10)) * M_C * (X : ℝ) ^ ((1 : ℝ) / 2) * (4 * (Real.log (X : ℝ)) ^ 2) =
            96 * M_C * (X : ℝ) ^ ((3 : ℝ) / 5) * (Real.log (X : ℝ)) ^ 2 := by
          rw [← hprod_pow]; ring
        linarith
      have h1' : ‖S_P X c α - S_Λ X c α‖ ≤ 4 * M_C * (X : ℝ) ^ ((3 : ℝ) / 5) * (Real.log (X : ℝ)) ^ 2 := by
        have hpow : Real.sqrt (X : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 5) := by
          rw [hsqrt_eq]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        have hmul : 4 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤
            4 * M_C * (X : ℝ) ^ ((3 : ℝ) / 5) * (Real.log (X : ℝ)) ^ 2 := by
          have h11 : 4 * Real.sqrt (X : ℝ) ≤ 4 * M_C * (X : ℝ) ^ ((3 : ℝ) / 5) := by
            have : 1 * Real.sqrt (X : ℝ) ≤ M_C * (X : ℝ) ^ ((3 : ℝ) / 5) :=
              mul_le_mul hMC_ge1 hpow (Real.sqrt_nonneg _) (by positivity)
            linarith
          exact mul_le_mul_of_nonneg_right h11 (sq_nonneg _)
        exact le_trans hdiff1 hmul
      linarith
    have hquad : ‖S_P X c α‖ ^ 2 + ‖S_P X c α‖ * ‖I_main X c α‖ + ‖I_main X c α‖ ^ 2 ≤
        3 * ((X : ℝ) * Real.log (X : ℝ)) ^ 2 := by
      have hSP := norm_S_P_le (by omega : 2 ≤ X) c α
      have hIM : ‖I_main X c α‖ ≤ (X : ℝ) * Real.log (X : ℝ) :=
        le_trans (norm_I_main_le_len c α) (by nlinarith)
      have h1 : ‖S_P X c α‖ ^ 2 ≤ ((X : ℝ) * Real.log (X : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hSP 2
      have h2 : ‖S_P X c α‖ * ‖I_main X c α‖ ≤ ((X : ℝ) * Real.log (X : ℝ)) ^ 2 := by
        rw [sq]; exact mul_le_mul hSP hIM (norm_nonneg _) (by positivity)
      have h3 : ‖I_main X c α‖ ^ 2 ≤ ((X : ℝ) * Real.log (X : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hIM 2
      linarith
    have hcube : ‖S_P X c α ^ 3 - I_main X c α ^ 3‖ ≤
        400 * M_C * (X : ℝ) ^ ((13 : ℝ) / 5) * (Real.log (X : ℝ)) ^ 4 := by
      have h1 := norm_cube_sub_cube (S_P X c α) (I_main X c α)
      have h2 := mul_le_mul hdiff_tot hquad (by positivity) (by positivity)
      have hpowX : (X : ℝ) ^ ((3 : ℝ) / 5) * (X : ℝ) ^ 2 = (X : ℝ) ^ ((13 : ℝ) / 5) := by
        rw [← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_add hXpos]; norm_num
      have h3 : (100 * M_C * (X : ℝ) ^ ((3 : ℝ) / 5) * (Real.log (X : ℝ)) ^ 2) *
          (3 * ((X : ℝ) * Real.log (X : ℝ)) ^ 2) =
          300 * M_C * (X : ℝ) ^ ((13 : ℝ) / 5) * (Real.log (X : ℝ)) ^ 4 := by
        rw [mul_pow, ← hpowX]; ring
      have hnn : 0 ≤ M_C * (X : ℝ) ^ ((13 : ℝ) / 5) * (Real.log (X : ℝ)) ^ 4 := by positivity
      linarith
    calc ‖S_P X c α ^ 3 - I_main X c α ^ 3‖ * K_r δ r α
        ≤ ‖S_P X c α ^ 3 - I_main X c α ^ 3‖ * 1 :=
          mul_le_mul_of_nonneg_left (K_r_le_one δ r α) (norm_nonneg _)
      _ = ‖S_P X c α ^ 3 - I_main X c α ^ 3‖ := mul_one _
      _ ≤ 400 * M_C * (X : ℝ) ^ ((13 : ℝ) / 5) * (Real.log (X : ℝ)) ^ 4 := hcube
  have hvol : volume.real {x : ℝ | |x| ≤ τ₀} = 2 * τ₀ := by
    rw [hR1_eq, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hmeas1 : MeasurableSet {x : ℝ | |x| ≤ τ₀} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hint1 : IntegrableOn (fun α => ‖S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ) -
      I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)‖) {x : ℝ | |x| ≤ τ₀} :=
    ((integrable_S_P_cube (by omega) hδ_ker_pos hr1).sub (integrable_I_main_cube hδ_ker_pos hr1)).norm.integrableOn
  have hint_c : IntegrableOn (fun _ : ℝ => 400 * M_C * (X : ℝ) ^ ((13 : ℝ) / 5) * (Real.log (X : ℝ)) ^ 4)
      {x : ℝ | |x| ≤ τ₀} := by
    rw [hR1_eq]; exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hint_bd : ‖∫ α in {x : ℝ | |x| ≤ τ₀},
      (S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ) -
        I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ))‖ ≤
      800 * M_C * (Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ (3 - c - 3 / 10) := by
    have hpow : (2 * τ₀) * (400 * M_C * (X : ℝ) ^ ((13 : ℝ) / 5) * (Real.log (X : ℝ)) ^ 4) =
        800 * M_C * (Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ (3 - c - 3 / 10) := by
      dsimp only [τ₀]
      have h1 : (X : ℝ) ^ ((1 : ℝ) / 10 - c) * (X : ℝ) ^ ((13 : ℝ) / 5) = (X : ℝ) ^ (3 - c - 3 / 10) := by
        rw [← Real.rpow_add hXpos]; congr 1; ring
      rw [← h1]; ring
    calc _ ≤ ∫ α in {x : ℝ | |x| ≤ τ₀}, ‖S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ) -
              I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _α in {x : ℝ | |x| ≤ τ₀}, 400 * M_C * (X : ℝ) ^ ((13 : ℝ) / 5) * (Real.log (X : ℝ)) ^ 4 :=
          setIntegral_mono_on hint1 hint_c hmeas1 hpt
      _ = (2 * τ₀) * (400 * M_C * (X : ℝ) ^ ((13 : ℝ) / 5) * (Real.log (X : ℝ)) ^ 4) := by
          rw [setIntegral_const, smul_eq_mul, hvol]
      _ = 800 * M_C * (Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ (3 - c - 3 / 10) := hpow
  have hlog4 : (Real.log (X : ℝ)) ^ 4 ≤ (20 : ℝ) ^ 4 * (X : ℝ) ^ ((1 : ℝ) / 5) := by
    have h1 := log_pow_le_rpow hX1 (by norm_num : (0 : ℝ) < 1 / 20) 4
    norm_num at h1
    have h20 : (160000 : ℝ) = (20 : ℝ) ^ 4 := by norm_num
    linarith
  have hKmaj_nn : 0 ≤ K_maj := le_trans (by positivity) h800_le
  have hX_dec : (X : ℝ) ^ (-(1 : ℝ) / 10) ≤ (X : ℝ) ^ (-(δ_gap / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [δ_gap]; linarith)
  have hstep : 800 * c * (800 * M_C * (Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ (3 - c - 3 / 10)) ≤
      (X : ℝ) ^ (3 - c) := by
    calc 800 * c * (800 * M_C * (Real.log (X : ℝ)) ^ 4 * (X : ℝ) ^ (3 - c - 3 / 10))
        ≤ 800 * c * (800 * M_C * ((20 : ℝ) ^ 4 * (X : ℝ) ^ ((1 : ℝ) / 5)) * (X : ℝ) ^ (3 - c - 3 / 10)) := by
          gcongr
      _ = (800 * c * (800 * M_C * (20 : ℝ) ^ 4)) * (X : ℝ) ^ (-(1 : ℝ) / 10) * (X : ℝ) ^ (3 - c) := by
          have h1 : (X : ℝ) ^ ((1 : ℝ) / 5) * (X : ℝ) ^ (3 - c - 3 / 10) =
              (X : ℝ) ^ (-(1 : ℝ) / 10) * (X : ℝ) ^ (3 - c) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; ring
          calc 800 * c * (800 * M_C * ((20 : ℝ) ^ 4 * (X : ℝ) ^ ((1 : ℝ) / 5)) * (X : ℝ) ^ (3 - c - 3 / 10))
              = (800 * c * (800 * M_C * (20 : ℝ) ^ 4)) * ((X : ℝ) ^ ((1 : ℝ) / 5) * (X : ℝ) ^ (3 - c - 3 / 10)) := by ring
            _ = _ := by rw [h1]; ring
      _ ≤ K_maj * (X : ℝ) ^ (-(δ_gap / 4)) * (X : ℝ) ^ (3 - c) := by gcongr
      _ ≤ (X : ℝ) ^ (δ_gap / 4) * (X : ℝ) ^ (-(δ_gap / 4)) * (X : ℝ) ^ (3 - c) := by gcongr
      _ = (X : ℝ) ^ (3 - c) := by rw [← Real.rpow_add hXpos]; norm_num
  have h800 : (0 : ℝ) < 800 * c := by positivity
  refine le_trans hint_bd ?_
  rw [show (1 / (800 * c)) * (X : ℝ) ^ (3 - c) = (X : ℝ) ^ (3 - c) / (800 * c) by ring,
    le_div_iff₀ h800]
  linarith

private lemma tolev_minor_bound
    {C : ℝ} (hC : 0 < C)
    (hRH_bd : ∀ n : ℕ, 2 ≤ n →
      |(∑ k ∈ Finset.range (n + 1), ArithmeticFunction.vonMangoldt k) - (n : ℝ)| ≤
        C * Real.sqrt (n : ℝ) * (Real.log (2 * (n : ℝ))) ^ 2)
    {X r : ℕ} (hX10000 : 10000 ≤ X) (hr1 : 1 ≤ r)
    {c η δ K_maj : ℝ} (hc1 : 1 < c) (hc2 : c < (15 : ℝ) / 14)
    (hδ_ker_pos : 0 < δ) (hsupp_half : (2 * r : ℝ) * δ ≤ 1 / 2)
    (hKmaj_le : K_maj ≤ (X : ℝ) ^ (((1 / 10 : ℝ) * (1 / 14 - (c - 1))) / 4))
    (hinv_δ : 1 / δ ≤ 4 * (r : ℝ) * (X : ℝ) ^ (((1 / 10 : ℝ) * (1 / 14 - (c - 1))) / 2))
    (hK_8 : 8 ≤ K_maj)
    (hK_4 : 4 * (16 / ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))) ^ 2 ≤ K_maj)
    (hK_192 : 192 * max C 1 * (16 / ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))) ^ 2 ≤ K_maj)
    (hK_800 : 800 * c * (4 * (r : ℝ) * (16 / ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))) ^ 2) ≤ K_maj)
    (hvaugh_X : ∀ α : ℝ,
      (X : ℝ) ^ ((3 : ℝ) / 2 - 2 * c - 2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))) ≤ |α| →
      |α| ≤ (X : ℝ) ^ (2 * ((1 / 10 : ℝ) * (1 / 14 - (c - 1)))) →
      ‖∑ n ∈ Finset.Ioc (X / 2) X, (ArithmeticFunction.vonMangoldt n : ℂ) * e (α * (n : ℝ) ^ c)‖ ≤
        (X : ℝ) ^ (2 - c - ((1 / 10 : ℝ) * (1 / 14 - (c - 1))))) :
    let δ_gap : ℝ := (1 / 10 : ℝ) * (1 / 14 - (c - 1))
    let τ₀ : ℝ := (X : ℝ) ^ ((1 : ℝ) / 10 - c)
    let T : ℝ := (X : ℝ) ^ (2 * δ_gap)
    ‖∫ α in {x : ℝ | τ₀ < |x| ∧ |x| ≤ T}, S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)‖ ≤
      (1 / (800 * c)) * (X : ℝ) ^ (3 - c) := by
  intro δ_gap τ₀ T
  set M_C : ℝ := max C 1
  set τ : ℝ := (X : ℝ) ^ ((3 : ℝ) / 2 - 2 * c - 2 * δ_gap)
  have hδ_pos : 0 < δ_gap := by dsimp only [δ_gap]; linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hτ0_pos : 0 < τ₀ := Real.rpow_pos_of_pos hXpos _
  have hlog2X_le : Real.log (2 * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
    rw [Real.log_mul (by norm_num) hXpos.ne']
    have h1 : Real.log 2 ≤ Real.log (X : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ X))
    linarith
  have hlog2 : (Real.log (X : ℝ)) ^ 2 ≤ (16 / δ_gap) ^ 2 * (X : ℝ) ^ (δ_gap / 8) := by
    have h1 := log_pow_le_rpow hX1 (by positivity : 0 < δ_gap / 16) 2
    have h2 : (1 / (δ_gap / 16)) ^ 2 = (16 / δ_gap) ^ 2 := by field_simp
    have h3 : ((2 : ℕ) : ℝ) * (δ_gap / 16) = δ_gap / 8 := by push_cast; ring
    rwa [h2, h3] at h1
  have hsup : ∀ α ∈ {x : ℝ | τ₀ < |x| ∧ |x| ≤ T}, ‖S_P X c α‖ ≤ 2 * (X : ℝ) ^ (2 - c - δ_gap) := by
    intro α hα
    simp only [Set.mem_ofPred_eq] at hα
    have hSP_SΛ := norm_S_P_sub_S_Λ (by omega : 4 ≤ X) c α
    have hdiff_small : 4 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) ^ (2 - c - δ_gap) := by
      calc 4 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2
          ≤ 4 * (X : ℝ) ^ ((1 : ℝ) / 2) * ((16 / δ_gap) ^ 2 * (X : ℝ) ^ (δ_gap / 8)) := by
            rw [Real.sqrt_eq_rpow]; gcongr
        _ = (4 * (16 / δ_gap) ^ 2) * (X : ℝ) ^ ((1 : ℝ) / 2 + δ_gap / 8) := by
            rw [show 4 * (X : ℝ) ^ ((1 : ℝ) / 2) * ((16 / δ_gap) ^ 2 * (X : ℝ) ^ (δ_gap / 8)) =
              4 * (16 / δ_gap) ^ 2 * ((X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ (δ_gap / 8)) by ring,
              ← Real.rpow_add hXpos]
        _ ≤ K_maj * (X : ℝ) ^ ((1 : ℝ) / 2 + δ_gap / 8) := mul_le_mul_of_nonneg_right hK_4 (by positivity)
        _ ≤ (X : ℝ) ^ (δ_gap / 4) * (X : ℝ) ^ ((1 : ℝ) / 2 + δ_gap / 8) :=
            mul_le_mul_of_nonneg_right hKmaj_le (by positivity)
        _ = (X : ℝ) ^ ((1 : ℝ) / 2 + 3 * δ_gap / 8) := by rw [← Real.rpow_add hXpos]; congr 1; ring
        _ ≤ (X : ℝ) ^ (2 - c - δ_gap) := Real.rpow_le_rpow_of_exponent_le hX1 (by dsimp only [δ_gap]; linarith)
    by_cases hle : |α| ≤ τ
    · have hα_ne : α ≠ 0 := by intro h0; rw [h0, abs_zero] at hα; linarith
      have hI := norm_I_main_le_osc (by omega : 4 ≤ X) hc1 hα_ne
      have hRH_diff := rh_S_Λ_sub_I_main hC hRH_bd (by omega : 4 ≤ X) hc1 (α := α)
      have hI_bd : ‖I_main X c α‖ ≤ 4 * (X : ℝ) ^ ((9 : ℝ) / 10) := by
        have hX2_ge : (X : ℝ) / 4 ≤ ((X / 2 : ℕ) : ℝ) := by
          have h1 : X ≤ 4 * (X / 2) := by omega
          have h1r : (X : ℝ) ≤ 4 * ((X / 2 : ℕ) : ℝ) := by exact_mod_cast h1
          linarith
        have hpow_ge : (1 / 4 : ℝ) * (X : ℝ) ^ (c - 1) ≤ ((X / 2 : ℕ) : ℝ) ^ (c - 1) := by
          have h4 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (c - 1) := by
            calc (1 / 4 : ℝ) = (1 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (1 / 4 : ℝ) ^ (c - 1) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          calc (1 / 4 : ℝ) * (X : ℝ) ^ (c - 1)
              ≤ (1 / 4 : ℝ) ^ (c - 1) * (X : ℝ) ^ (c - 1) := mul_le_mul_of_nonneg_right h4 (by positivity)
            _ = ((1 / 4 : ℝ) * (X : ℝ)) ^ (c - 1) := (Real.mul_rpow (by norm_num) hXpos.le).symm
            _ ≤ ((X / 2 : ℕ) : ℝ) ^ (c - 1) := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        have hpos_d : 0 < τ₀ * ((1 / 4 : ℝ) * (X : ℝ) ^ (c - 1)) := by positivity
        calc ‖I_main X c α‖ ≤ 1 / (|α| * ((X / 2 : ℕ) : ℝ) ^ (c - 1)) := hI
          _ ≤ 1 / (τ₀ * ((1 / 4 : ℝ) * (X : ℝ) ^ (c - 1))) := by gcongr; exact hα.1.le
          _ = 4 * (τ₀ * (X : ℝ) ^ (c - 1))⁻¹ := by field_simp
          _ = 4 * (X : ℝ) ^ ((9 : ℝ) / 10) := by
              dsimp only [τ₀]; rw [← Real.rpow_add hXpos, ← Real.rpow_neg hXpos.le]; congr 2; ring
      have hI_le : ‖I_main X c α‖ ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (2 - c - δ_gap) := by
        have h8_le : 8 ≤ (X : ℝ) ^ (δ_gap / 4) := le_trans hK_8 hKmaj_le
        have hexp : (9 : ℝ) / 10 + δ_gap / 4 ≤ 2 - c - δ_gap := by dsimp only [δ_gap]; linarith
        calc ‖I_main X c α‖ ≤ 4 * (X : ℝ) ^ ((9 : ℝ) / 10) := hI_bd
          _ = (1 / 2 : ℝ) * (8 * (X : ℝ) ^ ((9 : ℝ) / 10)) := by ring
          _ ≤ (1 / 2 : ℝ) * ((X : ℝ) ^ (δ_gap / 4) * (X : ℝ) ^ ((9 : ℝ) / 10)) := by gcongr
          _ = (1 / 2 : ℝ) * (X : ℝ) ^ ((9 : ℝ) / 10 + δ_gap / 4) := by rw [← Real.rpow_add hXpos]; congr 2; ring
          _ ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (2 - c - δ_gap) := by gcongr
      have hRH_le : ‖S_Λ X c α - I_main X c α‖ ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (2 - c - δ_gap) := by
        have hαXc : |α| * (X : ℝ) ^ c ≤ (X : ℝ) ^ ((3 : ℝ) / 2 - c - 2 * δ_gap) := by
          calc |α| * (X : ℝ) ^ c ≤ τ * (X : ℝ) ^ c := mul_le_mul_of_nonneg_right hle (by positivity)
            _ = (X : ℝ) ^ ((3 : ℝ) / 2 - c - 2 * δ_gap) := by
                dsimp only [τ]; rw [← Real.rpow_add hXpos]; congr 1; ring
        have hge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 2 - c - 2 * δ_gap) :=
          Real.one_le_rpow hX1 (by dsimp only [δ_gap]; linarith)
        have h4pc : 2 + 4 * Real.pi * c * |α| * (X : ℝ) ^ c ≤ 24 * (X : ℝ) ^ ((3 : ℝ) / 2 - c - 2 * δ_gap) := by
          have hpi : Real.pi ≤ 4 := Real.pi_le_four
          have h1 : 4 * Real.pi * c ≤ 22 := by nlinarith
          have h2 := mul_le_mul h1 hαXc (by positivity) (by positivity)
          linarith
        have hlog2_sq : (Real.log (2 * (X : ℝ))) ^ 2 ≤ 4 * (Real.log (X : ℝ)) ^ 2 := by
          have := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2X_le 2
          linarith [show (2 * Real.log (X : ℝ)) ^ 2 = 4 * (Real.log (X : ℝ)) ^ 2 by ring]
        have hstep1 : ‖S_Λ X c α - I_main X c α‖ ≤
            96 * M_C * (16 / δ_gap) ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ_gap + δ_gap / 8) := by
          have hpow : (X : ℝ) ^ ((3 : ℝ) / 2 - c - 2 * δ_gap) * (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ (δ_gap / 8) =
              (X : ℝ) ^ (2 - c - 2 * δ_gap + δ_gap / 8) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; ring
          calc ‖S_Λ X c α - I_main X c α‖
              ≤ (2 + 4 * Real.pi * c * |α| * (X : ℝ) ^ c) * M_C * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 :=
                hRH_diff
            _ ≤ (24 * (X : ℝ) ^ ((3 : ℝ) / 2 - c - 2 * δ_gap)) * M_C * (X : ℝ) ^ ((1 : ℝ) / 2) *
                  (4 * ((16 / δ_gap) ^ 2 * (X : ℝ) ^ (δ_gap / 8))) := by
                rw [Real.sqrt_eq_rpow]
                have h4log : (Real.log (2 * (X : ℝ))) ^ 2 ≤ 4 * ((16 / δ_gap) ^ 2 * (X : ℝ) ^ (δ_gap / 8)) := by
                  linarith
                gcongr
            _ = 96 * M_C * (16 / δ_gap) ^ 2 * (X : ℝ) ^ (2 - c - 2 * δ_gap + δ_gap / 8) := by
                rw [← hpow]; ring
        calc ‖S_Λ X c α - I_main X c α‖
            ≤ (1 / 2 : ℝ) * (192 * M_C * (16 / δ_gap) ^ 2) * (X : ℝ) ^ (2 - c - 2 * δ_gap + δ_gap / 8) := by linarith
          _ ≤ (1 / 2 : ℝ) * K_maj * (X : ℝ) ^ (2 - c - 2 * δ_gap + δ_gap / 8) := by gcongr
          _ ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (δ_gap / 4) * (X : ℝ) ^ (2 - c - 2 * δ_gap + δ_gap / 8) := by gcongr
          _ = (1 / 2 : ℝ) * (X : ℝ) ^ (2 - c - 2 * δ_gap + 3 * δ_gap / 8) := by
              rw [mul_assoc, ← Real.rpow_add hXpos]; congr 2; ring
          _ ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (2 - c - δ_gap) := by gcongr; linarith
      have htri : ‖S_P X c α‖ ≤ ‖S_P X c α - S_Λ X c α‖ + ‖S_Λ X c α - I_main X c α‖ + ‖I_main X c α‖ := by
        calc ‖S_P X c α‖ = ‖(S_P X c α - S_Λ X c α) + (S_Λ X c α - I_main X c α) + I_main X c α‖ := by congr 1; ring
          _ ≤ ‖(S_P X c α - S_Λ X c α) + (S_Λ X c α - I_main X c α)‖ + ‖I_main X c α‖ := norm_add_le _ _
          _ ≤ ‖S_P X c α - S_Λ X c α‖ + ‖S_Λ X c α - I_main X c α‖ + ‖I_main X c α‖ := by
              linarith [norm_add_le (S_P X c α - S_Λ X c α) (S_Λ X c α - I_main X c α)]
      linarith
    · have hgt : τ ≤ |α| := (not_le.mp hle).le
      have hSΛ := hvaugh_X α hgt hα.2
      have hSΛ_eq : S_Λ X c α = ∑ n ∈ Finset.Ioc (X / 2) X, (ArithmeticFunction.vonMangoldt n : ℂ) * e (α * (n : ℝ) ^ c) := rfl
      rw [← hSΛ_eq] at hSΛ
      have htri : ‖S_P X c α‖ ≤ ‖S_P X c α - S_Λ X c α‖ + ‖S_Λ X c α‖ := by
        calc ‖S_P X c α‖ = ‖(S_P X c α - S_Λ X c α) + S_Λ X c α‖ := by congr 1; ring
          _ ≤ ‖S_P X c α - S_Λ X c α‖ + ‖S_Λ X c α‖ := norm_add_le _ _
      linarith
  have hmeas2 : MeasurableSet {x : ℝ | τ₀ < |x| ∧ |x| ≤ T} :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hparseval := parseval_S_P_sq (by omega : 4 ≤ X) hc1 hδ_ker_pos hr1 hsupp_half
  have hint_sq : Integrable (fun α : ℝ => ‖S_P X c α‖ ^ 2 * K_r δ r α) := by
    have hcont : Continuous (fun α : ℝ => ‖S_P X c α‖ ^ 2 * K_r δ r α) := by
      unfold S_P K_r eChar; fun_prop
    refine ((integrable_K_r hδ_ker_pos hr1).const_mul (((X : ℝ) * Real.log (X : ℝ)) ^ 2)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun α => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (K_r_nonneg δ r α))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_S_P_le (by omega) c α) 2)
      (K_r_nonneg δ r α)
  have hint_R2 : ‖∫ α in {x : ℝ | τ₀ < |x| ∧ |x| ≤ T}, S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)‖ ≤
      (1 / δ) * (X : ℝ) ^ (3 - c - δ_gap) * (Real.log (X : ℝ)) ^ 2 := by
    have hpt2 : ∀ α ∈ {x : ℝ | τ₀ < |x| ∧ |x| ≤ T},
        ‖S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)‖ ≤
          (2 * (X : ℝ) ^ (2 - c - δ_gap)) * (‖S_P X c α‖ ^ 2 * K_r δ r α) := by
      intro α hα
      rw [norm_mul, norm_mul, norm_pow, norm_eChar, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (K_r_nonneg δ r α), pow_succ']
      have h1 := hsup α hα
      have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg ‖S_P X c α‖) (K_r_nonneg δ r α))
      linarith
    calc _ ≤ ∫ α in {x : ℝ | τ₀ < |x| ∧ |x| ≤ T}, ‖S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ α in {x : ℝ | τ₀ < |x| ∧ |x| ≤ T}, (2 * (X : ℝ) ^ (2 - c - δ_gap)) * (‖S_P X c α‖ ^ 2 * K_r δ r α) :=
          setIntegral_mono_on (integrable_S_P_cube (by omega) hδ_ker_pos hr1).norm.integrableOn
            (hint_sq.const_mul _).integrableOn hmeas2 hpt2
      _ = (2 * (X : ℝ) ^ (2 - c - δ_gap)) * ∫ α in {x : ℝ | τ₀ < |x| ∧ |x| ≤ T}, ‖S_P X c α‖ ^ 2 * K_r δ r α :=
          integral_const_mul _ _
      _ ≤ (2 * (X : ℝ) ^ (2 - c - δ_gap)) * ∫ α : ℝ, ‖S_P X c α‖ ^ 2 * K_r δ r α :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hint_sq (Filter.Eventually.of_forall fun α =>
              mul_nonneg (sq_nonneg _) (K_r_nonneg δ r α))) (by positivity)
      _ ≤ (2 * (X : ℝ) ^ (2 - c - δ_gap)) * ((1 / (2 * δ)) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by gcongr
      _ = (1 / δ) * (X : ℝ) ^ (3 - c - δ_gap) * (Real.log (X : ℝ)) ^ 2 := by
          have hpow : (X : ℝ) ^ (2 - c - δ_gap) * (X : ℝ) = (X : ℝ) ^ (3 - c - δ_gap) := by
            rw [← Real.rpow_add_one hXpos.ne']; congr 1; ring
          field_simp [hδ_ker_pos.ne']
          rw [← hpow]; ring
  have hstep : 800 * c * ((1 / δ) * (X : ℝ) ^ (3 - c - δ_gap) * (Real.log (X : ℝ)) ^ 2) ≤ (X : ℝ) ^ (3 - c) := by
    calc 800 * c * ((1 / δ) * (X : ℝ) ^ (3 - c - δ_gap) * (Real.log (X : ℝ)) ^ 2)
        ≤ 800 * c * ((4 * (r : ℝ) * (X : ℝ) ^ (δ_gap / 2)) * (X : ℝ) ^ (3 - c - δ_gap) *
            ((16 / δ_gap) ^ 2 * (X : ℝ) ^ (δ_gap / 8))) := by gcongr
      _ = (800 * c * (4 * (r : ℝ) * (16 / δ_gap) ^ 2)) * (X : ℝ) ^ (-(3 * δ_gap / 8)) * (X : ℝ) ^ (3 - c) := by
          have h1 : (X : ℝ) ^ (δ_gap / 2) * (X : ℝ) ^ (3 - c - δ_gap) * (X : ℝ) ^ (δ_gap / 8) =
              (X : ℝ) ^ (-(3 * δ_gap / 8)) * (X : ℝ) ^ (3 - c) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; ring
          calc 800 * c * ((4 * (r : ℝ) * (X : ℝ) ^ (δ_gap / 2)) * (X : ℝ) ^ (3 - c - δ_gap) *
                  ((16 / δ_gap) ^ 2 * (X : ℝ) ^ (δ_gap / 8)))
              = (800 * c * (4 * (r : ℝ) * (16 / δ_gap) ^ 2)) *
                  ((X : ℝ) ^ (δ_gap / 2) * (X : ℝ) ^ (3 - c - δ_gap) * (X : ℝ) ^ (δ_gap / 8)) := by ring
            _ = _ := by rw [h1]; ring
      _ ≤ K_maj * (X : ℝ) ^ (-(δ_gap / 4)) * (X : ℝ) ^ (3 - c) := by
          have hdec : (X : ℝ) ^ (-(3 * δ_gap / 8)) ≤ (X : ℝ) ^ (-(δ_gap / 4)) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
          gcongr
      _ ≤ (X : ℝ) ^ (δ_gap / 4) * (X : ℝ) ^ (-(δ_gap / 4)) * (X : ℝ) ^ (3 - c) := by gcongr
      _ = (X : ℝ) ^ (3 - c) := by rw [← Real.rpow_add hXpos]; norm_num
  have h800 : (0 : ℝ) < 800 * c := by positivity
  refine le_trans hint_R2 ?_
  rw [show (1 / (800 * c)) * (X : ℝ) ^ (3 - c) = (X : ℝ) ^ (3 - c) / (800 * c) by ring,
    le_div_iff₀ h800]
  linarith

private lemma tolev_tail_bound
    {X r : ℕ} (hX10000 : 10000 ≤ X) (hr1 : 1 ≤ r)
    {c η δ K_maj : ℝ} (hc1 : 1 < c) (hc2 : c < (15 : ℝ) / 14) (hδ_ker_pos : 0 < δ)
    (hr_mul : (8 : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) * ((1 / 10 : ℝ) * (1 / 14 - (c - 1))))
    (h1_div_δ : 1 / δ ≤ (X : ℝ) ^ ((1 / 10 : ℝ) * (1 / 14 - (c - 1))))
    (hKmaj_le : K_maj ≤ (X : ℝ) ^ (((1 / 10 : ℝ) * (1 / 14 - (c - 1))) / 4))
    (h1600 : 800 * c * 2 ≤ K_maj) :
    let δ_gap : ℝ := (1 / 10 : ℝ) * (1 / 14 - (c - 1))
    let T : ℝ := (X : ℝ) ^ (2 * δ_gap)
    ‖∫ α in {x : ℝ | T < |x|}, S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)‖ ≤
      (1 / (800 * c)) * (X : ℝ) ^ (3 - c) := by
  intro δ_gap T
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hXpos _
  have hδ_lt : δ_gap < 1 / 100 := by dsimp only [δ_gap]; linarith
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 1 ≤ (X : ℝ) := by
      have := Real.exp_one_lt_d9
      have hX' : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX10000
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hmeas3 : MeasurableSet {x : ℝ | T < |x|} := measurableSet_lt measurable_const continuous_abs.measurable
  have hpt3 : ∀ α ∈ {x : ℝ | T < |x|},
      ‖S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)‖ ≤ ((X : ℝ) * Real.log (X : ℝ)) ^ 3 * K_r δ r α := by
    intro α _
    rw [norm_mul, norm_mul, norm_pow, norm_eChar, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (K_r_nonneg δ r α)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (norm_S_P_le (by omega) c α) 3)
      (K_r_nonneg δ r α)
  have hKtail := integral_K_r_tail hδ_ker_pos hT_pos hr1
  have h2pid_ge : (X : ℝ) ^ (-δ_gap) ≤ 2 * Real.pi * δ := by
    have h2 : (X : ℝ) ^ (-δ_gap) ≤ δ := by
      rw [Real.rpow_neg hXpos.le, ← one_div]
      exact (one_div_le hδ_ker_pos (by positivity)).mp h1_div_δ
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    nlinarith
  have h2pidT_ge : (X : ℝ) ^ δ_gap ≤ 2 * Real.pi * δ * T := by
    calc (X : ℝ) ^ δ_gap = (X : ℝ) ^ (-δ_gap) * (X : ℝ) ^ (2 * δ_gap) := by
          rw [← Real.rpow_add hXpos]; congr 1; ring
      _ ≤ (2 * Real.pi * δ) * T := mul_le_mul_of_nonneg_right h2pid_ge hT_pos.le
  have hdenom_ge : (X : ℝ) ^ (7 : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) * (2 * Real.pi * δ) ^ (2 * r) * T ^ (2 * r - 1) := by
    have h2r_eq : (2 * Real.pi * δ) ^ (2 * r) * T ^ (2 * r - 1) =
        (2 * Real.pi * δ) * (2 * Real.pi * δ * T) ^ (2 * r - 1) := by
      set m := 2 * r - 1
      have hm : 2 * r = m + 1 := by omega
      rw [hm, pow_succ, mul_pow]
      ring
    have hpow_ge : (X : ℝ) ^ (8 : ℝ) ≤ (2 * Real.pi * δ * T) ^ (2 * r - 1) := by
      calc (X : ℝ) ^ (8 : ℝ) ≤ (X : ℝ) ^ (((2 * r - 1 : ℕ) : ℝ) * δ_gap) :=
            Real.rpow_le_rpow_of_exponent_le hX1 hr_mul
        _ = ((X : ℝ) ^ δ_gap) ^ (2 * r - 1) := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ δ_gap) (2 * r - 1), ← Real.rpow_mul hXpos.le, mul_comm]
        _ ≤ (2 * Real.pi * δ * T) ^ (2 * r - 1) := pow_le_pow_left₀ (by positivity) h2pidT_ge (2 * r - 1)
    have h2r1 : (1 : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * r - 1)
    calc (X : ℝ) ^ (7 : ℝ) ≤ (X : ℝ) ^ (8 - δ_gap) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = (X : ℝ) ^ (-δ_gap) * (X : ℝ) ^ (8 : ℝ) := by rw [← Real.rpow_add hXpos]; congr 1; ring
      _ ≤ (2 * Real.pi * δ) * (2 * Real.pi * δ * T) ^ (2 * r - 1) :=
          mul_le_mul h2pid_ge hpow_ge (by positivity) (by positivity)
      _ = 1 * ((2 * Real.pi * δ) ^ (2 * r) * T ^ (2 * r - 1)) := by rw [one_mul, h2r_eq]
      _ ≤ ((2 * r - 1 : ℕ) : ℝ) * ((2 * Real.pi * δ) ^ (2 * r) * T ^ (2 * r - 1)) :=
          mul_le_mul_of_nonneg_right h2r1 (by positivity)
      _ = ((2 * r - 1 : ℕ) : ℝ) * (2 * Real.pi * δ) ^ (2 * r) * T ^ (2 * r - 1) := by ring
  have hint_R3 : ‖∫ α in {x : ℝ | T < |x|}, S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)‖ ≤
      2 * (Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (-4 : ℝ) := by
    have h1 : ‖∫ α in {x : ℝ | T < |x|}, S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)‖ ≤
        ((X : ℝ) * Real.log (X : ℝ)) ^ 3 * (2 / (X : ℝ) ^ (7 : ℝ)) := by
      calc _ ≤ ∫ α in {x : ℝ | T < |x|}, ‖S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)‖ :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ α in {x : ℝ | T < |x|}, ((X : ℝ) * Real.log (X : ℝ)) ^ 3 * K_r δ r α :=
            setIntegral_mono_on (integrable_S_P_cube (by omega) hδ_ker_pos hr1).norm.integrableOn
              ((integrable_K_r hδ_ker_pos hr1).const_mul _).integrableOn hmeas3 hpt3
        _ = ((X : ℝ) * Real.log (X : ℝ)) ^ 3 * ∫ α in {x : ℝ | T < |x|}, K_r δ r α :=
            integral_const_mul _ _
        _ ≤ ((X : ℝ) * Real.log (X : ℝ)) ^ 3 *
              (2 / (((2 * r - 1 : ℕ) : ℝ) * (2 * Real.pi * δ) ^ (2 * r) * T ^ (2 * r - 1))) := by gcongr
        _ ≤ ((X : ℝ) * Real.log (X : ℝ)) ^ 3 * (2 / (X : ℝ) ^ (7 : ℝ)) := by gcongr
    have heq : ((X : ℝ) * Real.log (X : ℝ)) ^ 3 * (2 / (X : ℝ) ^ (7 : ℝ)) =
        2 * (Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (-4 : ℝ) := by
      rw [mul_pow, show (X : ℝ) ^ 3 = (X : ℝ) ^ (3 : ℝ) by exact (Real.rpow_natCast _ 3).symm]
      have hsub : (X : ℝ) ^ (3 : ℝ) / (X : ℝ) ^ (7 : ℝ) = (X : ℝ) ^ (-4 : ℝ) := by
        rw [← Real.rpow_sub hXpos]; norm_num
      rw [← hsub]; ring
    linarith
  have hlog3 : (Real.log (X : ℝ)) ^ 3 ≤ (X : ℝ) ^ (3 : ℝ) := by
    have h1 : Real.log (X : ℝ) ≤ (X : ℝ) := by linarith [Real.log_le_sub_one_of_pos hXpos]
    have h2 := pow_le_pow_left₀ (by linarith) h1 3
    rwa [← Real.rpow_natCast (X : ℝ) 3] at h2
  have hKmaj_nn : 0 ≤ K_maj := le_trans (by positivity) h1600
  have hstep : 800 * c * (2 * (Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (-4 : ℝ)) ≤ (X : ℝ) ^ (3 - c) := by
    calc 800 * c * (2 * (Real.log (X : ℝ)) ^ 3 * (X : ℝ) ^ (-4 : ℝ))
        ≤ 800 * c * (2 * (X : ℝ) ^ (3 : ℝ) * (X : ℝ) ^ (-4 : ℝ)) := by gcongr
      _ = (800 * c * 2) * (X : ℝ) ^ (-1 : ℝ) := by
          have h1 : (X : ℝ) ^ (3 : ℝ) * (X : ℝ) ^ (-4 : ℝ) = (X : ℝ) ^ (-1 : ℝ) := by
            rw [← Real.rpow_add hXpos]; norm_num
          calc 800 * c * (2 * (X : ℝ) ^ (3 : ℝ) * (X : ℝ) ^ (-4 : ℝ))
              = (800 * c * 2) * ((X : ℝ) ^ (3 : ℝ) * (X : ℝ) ^ (-4 : ℝ)) := by ring
            _ = _ := by rw [h1]
      _ ≤ K_maj * (X : ℝ) ^ (-(δ_gap / 4)) := by
          exact mul_le_mul h1600 (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (by positivity) (by positivity)
      _ ≤ (X : ℝ) ^ (δ_gap / 4) * (X : ℝ) ^ (-(δ_gap / 4)) := mul_le_mul_of_nonneg_right hKmaj_le (by positivity)
      _ = 1 := by rw [← Real.rpow_add hXpos]; norm_num
      _ ≤ (X : ℝ) ^ (3 - c) := Real.one_le_rpow hX1 (by linarith)
  have h800 : (0 : ℝ) < 800 * c := by positivity
  refine le_trans hint_R3 ?_
  rw [show (1 / (800 * c)) * (X : ℝ) ^ (3 - c) = (X : ℝ) ^ (3 - c) / (800 * c) by ring,
    le_div_iff₀ h800]
  linarith

theorem tolev_of_rh
    (hRH : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      |(∑ k ∈ Finset.range (X + 1), ArithmeticFunction.vonMangoldt k) - (X : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2) :
    ∀ c : ℝ, 1 < c → c < (15 : ℝ) / 14 →
      ∀ E : ℝ, 0 < E →
        ∃ η₀ : ℝ, 3 ≤ η₀ ∧
          ∀ η : ℝ, η₀ ≤ η →
            ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
              |(p₁ : ℝ) ^ c + (p₂ : ℝ) ^ c + (p₃ : ℝ) ^ c - η| < (Real.log η) ^ (-E) := by
  obtain ⟨C, hC, hRH_bd⟩ := hRH
  intro c hc1 hc2 E hE
  have hc2' : c < 2 := by linarith
  set δ_gap : ℝ := (1 / 10 : ℝ) * (1 / 14 - (c - 1))
  have hδ_pos : 0 < δ_gap := by dsimp only [δ_gap]; linarith
  have hδ_lt : δ_gap < 1 / 100 := by dsimp only [δ_gap]; linarith
  set r : ℕ := Nat.ceil (4 / δ_gap) + 2
  have hr1 : 1 ≤ r := by omega
  have hr_mul : (8 : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) * δ_gap := by
    have h1 : 4 / δ_gap ≤ (Nat.ceil (4 / δ_gap) : ℝ) := Nat.le_ceil _
    have h2 : (8 / δ_gap : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) := by
      have : 2 * Nat.ceil (4 / δ_gap) ≤ 2 * r - 1 := by omega
      have hr' : (2 * (Nat.ceil (4 / δ_gap) : ℝ)) ≤ ((2 * r - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith [show 2 * (4 / δ_gap) = 8 / δ_gap by ring]
    have := mul_le_mul_of_nonneg_right h2 hδ_pos.le
    rw [div_mul_cancel₀ 8 hδ_pos.ne'] at this
    exact this
  obtain ⟨X₀_vaugh, hX0_ge, hvaugh⟩ := vaughan_minor_bound hc1 hc2
  set M_C : ℝ := max C 1
  have hMC_ge1 : 1 ≤ M_C := le_max_right C 1
  set K_maj : ℝ := 800 * c * (1000 * M_C * (1 + 20 / (1 : ℝ)) ^ 4 + 1000 * (r : ℝ) * M_C * (1 + 16 / δ_gap) ^ 2 + 10000)
  have hKM_pos : 0 < K_maj := by positivity
  set X_t1 : ℝ := (1 + 2 * (4 * (E / (δ_gap / 4))) ^ E) ^ (4 / δ_gap)
  set X_t2 : ℝ := (4 * (r : ℝ) + 1) ^ (2 / δ_gap)
  set X_t3 : ℝ := (K_maj + 1) ^ (4 / δ_gap)
  set X_thresh : ℕ := max (max 10000 X₀_vaugh) (max (Nat.ceil X_t1) (max (Nat.ceil X_t2) (Nat.ceil X_t3)))
  refine ⟨max 100 (2 * ((X_thresh + 1 : ℕ) : ℝ) ^ c), by linarith [le_max_left 100 (2 * ((X_thresh + 1 : ℕ) : ℝ) ^ c)],
    fun η hη => ?_⟩
  have hη_ge100 : 100 ≤ η := le_trans (le_max_left _ _) hη
  have hη_pos : 0 < η := by linarith
  set X : ℕ := Nat.floor ((η / 2) ^ (1 / c))
  have hX_ge_thresh : X_thresh ≤ X := by
    apply Nat.le_floor
    have h1 : 2 * ((X_thresh + 1 : ℕ) : ℝ) ^ c ≤ η := le_trans (le_max_right _ _) hη
    have h2 : ((X_thresh : ℕ) : ℝ) ^ c ≤ η / 2 := by
      have : ((X_thresh : ℕ) : ℝ) ^ c ≤ ((X_thresh + 1 : ℕ) : ℝ) ^ c :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ X_thresh) (by linarith)
      linarith
    have h3 := Real.rpow_le_rpow (by positivity) h2 (by positivity : 0 ≤ 1 / c)
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel (by linarith : c ≠ 0), Real.rpow_one] at h3
    exact h3
  have hX10000 : 10000 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_ge_thresh
  have hX_vaugh : X₀_vaugh ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge_thresh
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hη1 : 2 * (X : ℝ) ^ c ≤ η := by
    have h1 : (X : ℝ) ≤ (η / 2) ^ (1 / c) := Nat.floor_le (by positivity)
    have h2 := Real.rpow_le_rpow (Nat.cast_nonneg X) h1 (by linarith : 0 ≤ c)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : c ≠ 0), Real.rpow_one] at h2
    linarith
  have hη2 : η ≤ 2 * ((X + 1 : ℕ) : ℝ) ^ c := by
    have h1 : (η / 2) ^ (1 / c) < ((X + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one ((η / 2) ^ (1 / c)); push_cast; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1.le (by linarith : 0 ≤ c)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : c ≠ 0), Real.rpow_one] at h2
    linarith
  have hlogη_ge1 : 1 ≤ Real.log η := by
    have h1 : Real.exp 1 ≤ η := by have := Real.exp_one_lt_d9; linarith
    have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
  set ε : ℝ := (Real.log η) ^ (-E)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by linarith) (-E)
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]; rw [Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlogη_ge1 hE.le)
  set δ : ℝ := ε / (4 * (r : ℝ))
  have hδ_ker_pos : 0 < δ := by positivity
  have hsupp_half : (2 * r : ℝ) * δ ≤ 1 / 2 := by
    dsimp only [δ]; have hr0 : (r : ℝ) ≠ 0 := by positivity
    have h1 : (2 * r : ℝ) * (ε / (4 * (r : ℝ))) = ε / 2 := by field_simp; ring
    rw [h1]; linarith
  have hsupp_X : (2 * r : ℝ) * δ ≤ (X : ℝ) ^ c / 20 := by
    have hXc_ge : (100 : ℝ) ≤ (X : ℝ) ^ c := by
      have h1 : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 100 ≤ X)
      exact le_trans h1 (by simpa using Real.rpow_le_rpow_of_exponent_le hX1 hc1.le)
    linarith
  have hη_le_X2 : η ≤ (X : ℝ) ^ 2 := by
    have h1 : ((X + 1 : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by push_cast; linarith
    have h2' : ((X + 1 : ℕ) : ℝ) ^ c ≤ (2 * (X : ℝ)) ^ ((3 : ℝ) / 2) := by
      calc ((X + 1 : ℕ) : ℝ) ^ c ≤ (2 * (X : ℝ)) ^ c := Real.rpow_le_rpow (by positivity) h1 (by linarith)
        _ ≤ (2 * (X : ℝ)) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h3' : (2 * (X : ℝ)) ^ ((3 : ℝ) / 2) ≤ 4 * (X : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.mul_rpow (by norm_num) hXpos.le]
      have h23 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 := by
        calc (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by rw [Real.rpow_two]; norm_num
      exact mul_le_mul_of_nonneg_right h23 (by positivity)
    have hX' : (10000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX10000
    have h8 : 8 * (X : ℝ) ^ ((3 : ℝ) / 2) ≤ (X : ℝ) ^ 2 := by
      have hsq : (8 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_mul hXpos.le]
        norm_num; linarith
      calc 8 * (X : ℝ) ^ ((3 : ℝ) / 2) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((3 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = (X : ℝ) ^ (2 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
        _ = (X : ℝ) ^ 2 := Real.rpow_two (X : ℝ)
    linarith
  have hlogη_E_le : (Real.log η) ^ E ≤ (X : ℝ) ^ (δ_gap / 2) := by
    have hlogη_le : Real.log η ≤ 2 * Real.log (X : ℝ) := by
      calc Real.log η ≤ Real.log ((X : ℝ) ^ 2) := Real.log_le_log hη_pos hη_le_X2
        _ = 2 * Real.log (X : ℝ) := by rw [Real.log_pow]; norm_num
    set a_exp : ℝ := δ_gap / (4 * E)
    have ha_pos : 0 < a_exp := by positivity
    have hlogX_a : Real.log (X : ℝ) ≤ (X : ℝ) ^ a_exp / a_exp := Real.log_le_rpow_div hXpos.le ha_pos
    have h1 : (Real.log η) ^ E ≤ (2 / a_exp) ^ E * (X : ℝ) ^ (δ_gap / 4) := by
      have h2 : Real.log η ≤ (2 / a_exp) * (X : ℝ) ^ a_exp := by
        have := mul_le_mul_of_nonneg_left hlogX_a (by norm_num : (0 : ℝ) ≤ 2)
        linarith [show 2 * ((X : ℝ) ^ a_exp / a_exp) = (2 / a_exp) * (X : ℝ) ^ a_exp by ring]
      calc (Real.log η) ^ E ≤ ((2 / a_exp) * (X : ℝ) ^ a_exp) ^ E := Real.rpow_le_rpow (by linarith) h2 hE.le
        _ = (2 / a_exp) ^ E * ((X : ℝ) ^ a_exp) ^ E := Real.mul_rpow (by positivity) (by positivity)
        _ = (2 / a_exp) ^ E * (X : ℝ) ^ (δ_gap / 4) := by
            rw [← Real.rpow_mul hXpos.le]; congr 2; dsimp only [a_exp]; field_simp
    have hX_ge_t1 : X_t1 ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil X_t1) (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX_ge_thresh))
    have hconst_le : (2 / a_exp) ^ E ≤ (X : ℝ) ^ (δ_gap / 4) := by
      have hle_t1 : (2 / a_exp) ^ E ≤ 1 + 2 * (4 * (E / (δ_gap / 4))) ^ E := by
        have hbase : 2 / a_exp ≤ 4 * (E / (δ_gap / 4)) := by
          dsimp only [a_exp]; field_simp; ring_nf; linarith [mul_pos hE hδ_pos]
        have hpow := Real.rpow_le_rpow (by positivity) hbase hE.le
        have hnn : 0 ≤ (4 * (E / (δ_gap / 4))) ^ E := by positivity
        linarith
      have hpow_X : 1 + 2 * (4 * (E / (δ_gap / 4))) ^ E ≤ (X : ℝ) ^ (δ_gap / 4) := by
        have h := Real.rpow_le_rpow (by positivity) hX_ge_t1 (by positivity : 0 ≤ δ_gap / 4)
        dsimp only [X_t1] at h
        rw [← Real.rpow_mul (by positivity)] at h
        have h1' : (4 / δ_gap) * (δ_gap / 4) = 1 := by field_simp
        rw [h1', Real.rpow_one] at h; exact h
      exact le_trans hle_t1 hpow_X
    calc (Real.log η) ^ E ≤ (2 / a_exp) ^ E * (X : ℝ) ^ (δ_gap / 4) := h1
      _ ≤ (X : ℝ) ^ (δ_gap / 4) * (X : ℝ) ^ (δ_gap / 4) := mul_le_mul_of_nonneg_right hconst_le (by positivity)
      _ = (X : ℝ) ^ (δ_gap / 2) := by rw [← Real.rpow_add hXpos]; congr 1; ring
  have h4r_le : 4 * (r : ℝ) ≤ (X : ℝ) ^ (δ_gap / 2) := by
    have hX_ge_t2 : X_t2 ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil X_t2) (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX_ge_thresh)))
    have h := Real.rpow_le_rpow (by positivity) hX_ge_t2 (by positivity : 0 ≤ δ_gap / 2)
    dsimp only [X_t2] at h
    rw [← Real.rpow_mul (by positivity)] at h
    have h1' : (2 / δ_gap) * (δ_gap / 2) = 1 := by field_simp
    rw [h1', Real.rpow_one] at h; linarith
  have hKmaj_le : K_maj ≤ (X : ℝ) ^ (δ_gap / 4) := by
    have hX_ge_t3 : X_t3 ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil X_t3) (by exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX_ge_thresh)))
    have h := Real.rpow_le_rpow (by positivity) hX_ge_t3 (by positivity : 0 ≤ δ_gap / 4)
    dsimp only [X_t3] at h
    rw [← Real.rpow_mul (by positivity)] at h
    have h1' : (4 / δ_gap) * (δ_gap / 4) = 1 := by field_simp
    rw [h1', Real.rpow_one] at h; linarith
  have hinv_δ : 1 / δ ≤ 4 * (r : ℝ) * (X : ℝ) ^ (δ_gap / 2) := by
    dsimp only [δ, ε]
    rw [one_div, inv_div, Real.rpow_neg (by linarith), div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_left hlogη_E_le (by positivity)
  have h1_div_δ : 1 / δ ≤ (X : ℝ) ^ δ_gap := by
    calc 1 / δ ≤ 4 * (r : ℝ) * (X : ℝ) ^ (δ_gap / 2) := hinv_δ
      _ ≤ (X : ℝ) ^ (δ_gap / 2) * (X : ℝ) ^ (δ_gap / 2) := mul_le_mul_of_nonneg_right h4r_le (by positivity)
      _ = (X : ℝ) ^ δ_gap := by rw [← Real.rpow_add hXpos]; congr 1; ring
  -- Simple constant inequalities for K_maj
  have hpos_K1 : 0 ≤ 1000 * M_C * (1 + 20 / (1 : ℝ)) ^ 4 := by positivity
  have hpos_K2 : 0 ≤ 1000 * (r : ℝ) * M_C * (1 + 16 / δ_gap) ^ 2 := by positivity
  have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have h16_sq : (16 / δ_gap) ^ 2 ≤ (1 + 16 / δ_gap) ^ 2 := by gcongr; linarith
  have hK_64 : 64 * (800 * c) ≤ K_maj := by
    dsimp only [K_maj]; nlinarith only [hc1, hpos_K1, hpos_K2]
  have hK_800m : 800 * c * (800 * M_C * (20 : ℝ) ^ 4) ≤ K_maj := by
    dsimp only [K_maj]
    have h20 : (20 : ℝ) ^ 4 ≤ (1 + 20 / (1 : ℝ)) ^ 4 := by norm_num
    have h1 : 800 * M_C * (20 : ℝ) ^ 4 ≤ 1000 * M_C * (1 + 20 / (1 : ℝ)) ^ 4 := by nlinarith only [hMC_ge1, h20]
    nlinarith only [hc1, h1, hpos_K2]
  have hK_8 : 8 ≤ K_maj := by
    dsimp only [K_maj]; nlinarith only [hc1, hpos_K1, hpos_K2]
  have hK_4 : 4 * (16 / δ_gap) ^ 2 ≤ K_maj := by
    dsimp only [K_maj]
    have h1 : (16 / δ_gap) ^ 2 ≤ (r : ℝ) * M_C * (1 + 16 / δ_gap) ^ 2 := by
      calc (16 / δ_gap) ^ 2 = 1 * 1 * (16 / δ_gap) ^ 2 := by ring
        _ ≤ (r : ℝ) * M_C * (1 + 16 / δ_gap) ^ 2 := by gcongr
    nlinarith only [hc1, h1, hpos_K1, hpos_K2]
  have hK_192 : 192 * M_C * (16 / δ_gap) ^ 2 ≤ K_maj := by
    dsimp only [K_maj]
    have h1 : M_C * (16 / δ_gap) ^ 2 ≤ (r : ℝ) * M_C * (1 + 16 / δ_gap) ^ 2 := by
      calc M_C * (16 / δ_gap) ^ 2 = 1 * M_C * (16 / δ_gap) ^ 2 := by ring
        _ ≤ (r : ℝ) * M_C * (1 + 16 / δ_gap) ^ 2 := by gcongr
    nlinarith only [hc1, h1, hpos_K1, hpos_K2]
  have hK_800 : 800 * c * (4 * (r : ℝ) * (16 / δ_gap) ^ 2) ≤ K_maj := by
    dsimp only [K_maj]
    have h1 : (r : ℝ) * (16 / δ_gap) ^ 2 ≤ (r : ℝ) * M_C * (1 + 16 / δ_gap) ^ 2 := by
      calc (r : ℝ) * (16 / δ_gap) ^ 2 = (r : ℝ) * 1 * (16 / δ_gap) ^ 2 := by ring
        _ ≤ (r : ℝ) * M_C * (1 + 16 / δ_gap) ^ 2 := by gcongr
    nlinarith only [hc1, h1, hpos_K1, hpos_K2]
  have hK_1600 : 800 * c * 2 ≤ K_maj := by
    dsimp only [K_maj]; nlinarith only [hc1, hpos_K1, hpos_K2]
  -- Assemble the 5 bounds
  set τ₀ : ℝ := (X : ℝ) ^ ((1 : ℝ) / 10 - c)
  set T : ℝ := (X : ℝ) ^ (2 * δ_gap)
  have hτ0_pos : 0 < τ₀ := Real.rpow_pos_of_pos hXpos _
  have hτ0_lt_T : τ₀ < T :=
    Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < X)) (by dsimp only [δ_gap]; linarith)
  let f : ℝ → ℂ := fun α => S_P X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)
  let g : ℝ → ℂ := fun α => I_main X c α ^ 3 * eChar (-η * α) * (K_r δ r α : ℂ)
  have hf_int : Integrable f := integrable_S_P_cube (by omega) hδ_ker_pos hr1
  have hg_int : Integrable g := integrable_I_main_cube hδ_ker_pos hr1
  have hMain : (1 / (100 * c)) * (X : ℝ) ^ (3 - c) ≤ (∫ α : ℝ, g α).re :=
    main_triple_integral_lower (by omega : 100 ≤ X) hc1 hc2 hη1 hη2 hδ_ker_pos hr1 hsupp_X
  have hTail_I : ‖∫ α in {x : ℝ | τ₀ < |x|}, g α‖ ≤ (1 / (800 * c)) * (X : ℝ) ^ (3 - c) := by
    have h1 := integral_I_main_tail (by omega : 10 ≤ X) (η := η) hc1 hc2' hδ_ker_pos hr1 hτ0_pos
    have hpow : 64 / ((X : ℝ) ^ (3 * (c - 1)) * τ₀ ^ 2) = 64 * (X : ℝ) ^ (3 - c - 1 / 5) := by
      dsimp only [τ₀]
      rw [← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 10 - c)) 2, ← Real.rpow_mul hXpos.le,
        ← Real.rpow_add hXpos, div_eq_mul_inv, ← Real.rpow_neg hXpos.le]
      congr 2; push_cast; ring
    rw [hpow] at h1
    have hX_dec : (X : ℝ) ^ (-(1 : ℝ) / 5) ≤ (X : ℝ) ^ (-(δ_gap / 4)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hsplit : (X : ℝ) ^ (3 - c - 1 / 5) = (X : ℝ) ^ (-(1 : ℝ) / 5) * (X : ℝ) ^ (3 - c) := by
      rw [← Real.rpow_add hXpos]; congr 1; ring
    have hstep : 64 * (800 * c) * (X : ℝ) ^ (-(1 : ℝ) / 5) ≤ 1 := by
      calc 64 * (800 * c) * (X : ℝ) ^ (-(1 : ℝ) / 5)
          ≤ K_maj * (X : ℝ) ^ (-(δ_gap / 4)) := mul_le_mul hK_64 hX_dec (by positivity) (by positivity)
        _ ≤ (X : ℝ) ^ (δ_gap / 4) * (X : ℝ) ^ (-(δ_gap / 4)) := mul_le_mul_of_nonneg_right hKmaj_le (by positivity)
        _ = 1 := by rw [← Real.rpow_add hXpos]; norm_num
    have h800 : (0 : ℝ) < 800 * c := by positivity
    have hmul := mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hXpos.le (3 - c))
    rw [one_mul] at hmul
    refine le_trans h1 ?_
    rw [hsplit, show (1 / (800 * c)) * (X : ℝ) ^ (3 - c) = (X : ℝ) ^ (3 - c) / (800 * c) by ring, le_div_iff₀ h800]
    linarith
  have hMaj_diff : ‖∫ α in {x : ℝ | |x| ≤ τ₀}, (f α - g α)‖ ≤ (1 / (800 * c)) * (X : ℝ) ^ (3 - c) :=
    tolev_major_diff_bound hC hRH_bd hX10000 hr1 hc1 hc2 hδ_ker_pos hKmaj_le hK_800m
  have hMinor : ‖∫ α in {x : ℝ | τ₀ < |x| ∧ |x| ≤ T}, f α‖ ≤ (1 / (800 * c)) * (X : ℝ) ^ (3 - c) :=
    tolev_minor_bound hC hRH_bd hX10000 hr1 hc1 hc2 hδ_ker_pos hsupp_half hKmaj_le hinv_δ
      hK_8 hK_4 hK_192 hK_800 (hvaugh X hX_vaugh)
  have hTail : ‖∫ α in {x : ℝ | T < |x|}, f α‖ ≤ (1 / (800 * c)) * (X : ℝ) ^ (3 - c) :=
    tolev_tail_bound hX10000 hr1 hc1 hc2 hδ_ker_pos hr_mul h1_div_δ hKmaj_le hK_1600
  have hpos_int : 0 < (∫ α : ℝ, f α).re := by
    have hsplit_f := integral_split_three hf_int hτ0_lt_T
    have hsplit_g := integral_split_two hg_int τ₀
    have hR1_sub : ∫ α in {x : ℝ | |x| ≤ τ₀}, f α =
        (∫ α in {x : ℝ | |x| ≤ τ₀}, g α) + ∫ α in {x : ℝ | |x| ≤ τ₀}, (f α - g α) := by
      have h := integral_sub (μ := volume.restrict {x : ℝ | |x| ≤ τ₀})
        hf_int.integrableOn hg_int.integrableOn
      rw [h]; ring
    have hcomb : (∫ α : ℝ, f α).re =
        (∫ α : ℝ, g α).re - (∫ α in {x : ℝ | τ₀ < |x|}, g α).re +
        (∫ α in {x : ℝ | |x| ≤ τ₀}, (f α - g α)).re +
        (∫ α in {x : ℝ | τ₀ < |x| ∧ |x| ≤ T}, f α).re +
        (∫ α in {x : ℝ | T < |x|}, f α).re := by
      have h1 : (∫ α : ℝ, f α) =
          (∫ α : ℝ, g α) - (∫ α in {x : ℝ | τ₀ < |x|}, g α) +
          (∫ α in {x : ℝ | |x| ≤ τ₀}, (f α - g α)) +
          (∫ α in {x : ℝ | τ₀ < |x| ∧ |x| ≤ T}, f α) +
          (∫ α in {x : ℝ | T < |x|}, f α) := by
        rw [hsplit_f, hsplit_g, hR1_sub]; ring
      rw [h1]
      simp only [Complex.add_re, Complex.sub_re]
    have hre1 : -(∫ α in {x : ℝ | τ₀ < |x|}, g α).re ≥ -‖∫ α in {x : ℝ | τ₀ < |x|}, g α‖ :=
      neg_le_neg (Complex.re_le_norm _)
    have hre2 : (∫ α in {x : ℝ | |x| ≤ τ₀}, (f α - g α)).re ≥ -‖∫ α in {x : ℝ | |x| ≤ τ₀}, (f α - g α)‖ := by
      have := Complex.abs_re_le_norm (∫ α in {x : ℝ | |x| ≤ τ₀}, (f α - g α))
      linarith [neg_abs_le (∫ α in {x : ℝ | |x| ≤ τ₀}, (f α - g α)).re]
    have hre3 : (∫ α in {x : ℝ | τ₀ < |x| ∧ |x| ≤ T}, f α).re ≥ -‖∫ α in {x : ℝ | τ₀ < |x| ∧ |x| ≤ T}, f α‖ := by
      have := Complex.abs_re_le_norm (∫ α in {x : ℝ | τ₀ < |x| ∧ |x| ≤ T}, f α)
      linarith [neg_abs_le (∫ α in {x : ℝ | τ₀ < |x| ∧ |x| ≤ T}, f α).re]
    have hre4 : (∫ α in {x : ℝ | T < |x|}, f α).re ≥ -‖∫ α in {x : ℝ | T < |x|}, f α‖ := by
      have := Complex.abs_re_le_norm (∫ α in {x : ℝ | T < |x|}, f α)
      linarith [neg_abs_le (∫ α in {x : ℝ | T < |x|}, f α).re]
    have hpos_X : 0 < (1 / (200 * c)) * (X : ℝ) ^ (3 - c) := by positivity
    have h800_eq : (1 / (100 * c)) * (X : ℝ) ^ (3 - c) - 4 * ((1 / (800 * c)) * (X : ℝ) ^ (3 - c)) =
        (1 / (200 * c)) * (X : ℝ) ^ (3 - c) := by ring
    linarith only [hcomb, hMain, hTail_I, hMaj_diff, hMinor, hTail, hre1, hre2, hre3, hre4, hpos_X, h800_eq]
  rw [prime_triple_fourier_eq hδ_ker_pos hr1] at hpos_int
  set P := (Finset.Ioc (X / 2) X).filter Nat.Prime
  have hex : ∃ p₁ ∈ P, ∃ p₂ ∈ P, ∃ p₃ ∈ P,
      0 < Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * Real.log (p₃ : ℝ) *
        iterBox δ (2 * r - 1) ((p₁ : ℝ) ^ c + (p₂ : ℝ) ^ c + (p₃ : ℝ) ^ c - η) := by
    by_contra hnot
    push Not at hnot
    have hle0 : ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ p₃ ∈ P,
        Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * Real.log (p₃ : ℝ) *
          iterBox δ (2 * r - 1) ((p₁ : ℝ) ^ c + (p₂ : ℝ) ^ c + (p₃ : ℝ) ^ c - η) ≤ 0 :=
      Finset.sum_nonpos fun p₁ hp₁ => Finset.sum_nonpos fun p₂ hp₂ => Finset.sum_nonpos fun p₃ hp₃ =>
        hnot p₁ hp₁ p₂ hp₂ p₃ hp₃
    linarith
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, hterm_pos⟩ := hex
  have hpr1 : p₁.Prime := (Finset.mem_filter.mp hp₁).2
  have hpr2 : p₂.Prime := (Finset.mem_filter.mp hp₂).2
  have hpr3 : p₃.Prime := (Finset.mem_filter.mp hp₃).2
  have hlog_pos : 0 < Real.log (p₁ : ℝ) * Real.log (p₂ : ℝ) * Real.log (p₃ : ℝ) := by
    have h1 : 0 < Real.log (p₁ : ℝ) := Real.log_pos (by exact_mod_cast hpr1.one_lt)
    have h2 : 0 < Real.log (p₂ : ℝ) := Real.log_pos (by exact_mod_cast hpr2.one_lt)
    have h3 : 0 < Real.log (p₃ : ℝ) := Real.log_pos (by exact_mod_cast hpr3.one_lt)
    positivity
  have hw_pos : 0 < iterBox δ (2 * r - 1) ((p₁ : ℝ) ^ c + (p₂ : ℝ) ^ c + (p₃ : ℝ) ^ c - η) :=
    pos_of_mul_pos_right hterm_pos hlog_pos.le
  have hdist_le : |(p₁ : ℝ) ^ c + (p₂ : ℝ) ^ c + (p₃ : ℝ) ^ c - η| ≤ (2 * r : ℝ) * δ := by
    by_contra hgt
    push Not at hgt
    have h2r : (((2 * r - 1 : ℕ) : ℝ) + 1) = (2 * r : ℝ) := by
      have hle : 1 ≤ 2 * r := by omega
      rw [Nat.cast_sub hle]; push_cast; ring
    have h0 := (iterBox_props hδ_ker_pos (2 * r - 1)).2.2.2 _ (by rw [h2r]; exact hgt)
    linarith
  have h2rδ : (2 * r : ℝ) * δ = ε / 2 := by
    dsimp only [δ]
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨p₁, p₂, p₃, hpr1, hpr2, hpr3, ?_⟩
  linarith

theorem tolev_of_grh_progression
    (hGRH : ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) :
    ∀ c : ℝ, 1 < c → c < (15 : ℝ) / 14 →
      ∀ E : ℝ, 0 < E →
        ∃ η₀ : ℝ, 3 ≤ η₀ ∧
          ∀ η : ℝ, η₀ ≤ η →
            ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
              |(p₁ : ℝ) ^ c + (p₂ : ℝ) ^ c + (p₃ : ℝ) ^ c - η| < (Real.log η) ^ (-E) := by
  apply tolev_of_rh
  obtain ⟨C, hC, hprog⟩ := hGRH
  refine ⟨C, hC, fun X hX => ?_⟩
  have h1 := hprog 1 1 X Nat.one_pos (Nat.coprime_one_left 1) hX
  simpa [Nat.totient_one, Nat.mod_one] using h1

end TolevTernary.Assembly
