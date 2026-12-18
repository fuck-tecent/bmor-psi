import Conjectures.QuantumProblems.SicAllDimensions.P008
import Conjectures.QuantumProblems.SicAllDimensions.P015
import Conjectures.QuantumProblems.SicAllDimensions.P022
import Conjectures.QuantumProblems.SicAllDimensions.P024
import Conjectures.QuantumProblems.SicAllDimensions.P028
import Conjectures.QuantumProblems.SicAllDimensions.P033

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
structure PseudolatticeBasis (F : RealQuadraticFieldData K) where
  tau : K
  scale : K
  other_lt : realEmbeddingAt K F.otherPlace tau < realEmbeddingAt K F.place tau
  scale_pos : F.IsTotallyPositive scale
namespace PseudolatticeBasis
variable {F : RealQuadraticFieldData K} (B : PseudolatticeBasis F)
def submodule : Submodule ℤ K :=
  Submodule.span ℤ {B.scale * B.tau, B.scale}
def beta : ℝ := realEmbeddingAt K F.place B.tau
theorem scale_ne_zero : B.scale ≠ 0 := by
  exact B.scale_pos.ne_zero
theorem beta_irrational : Irrational B.beta := by
  exact irrational_realEmbeddingAt_of_ne B.other_lt.ne'
theorem mem_submodule_iff (x : K) :
    x ∈ B.submodule ↔
      ∃ v : Fin 2 → ℚ, IsIntegralIndex v ∧ x = B.scale * fracSymplecticFormRat v B.tau := by
  exact mem_span_pair_iff_exists_fracSymplecticFormRat B.scale B.tau x
def characteristic (x : K) : Fin 2 → ℚ :=
  Classical.choose
    (exists_fracSymplecticFormRat_eq F.finrank_eq_two B.beta_irrational (x / B.scale))
theorem fracSymplecticFormRat_characteristic (x : K) :
    fracSymplecticFormRat (B.characteristic x) B.tau = x / B.scale := by
  exact (Classical.choose_spec
    (exists_fracSymplecticFormRat_eq F.finrank_eq_two B.beta_irrational
      (x / B.scale))).symm
theorem characteristic_eq_of_eq {x : K} {r : Fin 2 → ℚ}
    (hr : fracSymplecticFormRat r B.tau = x / B.scale) : B.characteristic x = r := by
  have hpair := (B.fracSymplecticFormRat_characteristic x).trans hr.symm
  have hreal := congrArg (realEmbeddingAt K F.place) hpair
  simp only [map_fracSymplecticFormRat] at hreal
  have hrel :
      (((B.characteristic x 1 - r 1) : ℚ) : ℝ) * B.beta =
        (((B.characteristic x 0 - r 0) : ℚ) : ℝ) := by
    simp only [fracSymplecticFormRat, beta] at hreal ⊢
    push_cast
    linarith
  obtain ⟨h1, h0⟩ := ratCast_eq_zero_of_irrational_mul B.beta_irrational hrel
  funext i
  fin_cases i
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1
theorem characteristic_scale_fracSymplecticFormRat (s : Fin 2 → ℚ) :
    B.characteristic (B.scale * fracSymplecticFormRat s B.tau) = s := by
  apply B.characteristic_eq_of_eq
  simp [B.scale_ne_zero]
@[simp]
theorem characteristic_zero : B.characteristic 0 = 0 :=
  B.characteristic_eq_of_eq (by simp [fracSymplecticFormRat])
theorem characteristic_neg (x : K) : B.characteristic (-x) = -B.characteristic x := by
  apply B.characteristic_eq_of_eq
  rw [fracSymplecticFormRat_neg, B.fracSymplecticFormRat_characteristic, neg_div]
theorem characteristic_sub (x y : K) :
    B.characteristic (x - y) = B.characteristic x - B.characteristic y := by
  apply B.characteristic_eq_of_eq
  rw [fracSymplecticFormRat_sub, B.fracSymplecticFormRat_characteristic,
    B.fracSymplecticFormRat_characteristic, sub_div]
theorem characteristic_add (x y : K) :
    B.characteristic (x + y) = B.characteristic x + B.characteristic y := by
  apply B.characteristic_eq_of_eq
  rw [fracSymplecticFormRat_add, B.fracSymplecticFormRat_characteristic,
    B.fracSymplecticFormRat_characteristic, add_div]
theorem isIntegralIndex_characteristic_iff (x : K) :
    IsIntegralIndex (B.characteristic x) ↔ x ∈ B.submodule := by
  rw [B.mem_submodule_iff]
  constructor
  · intro hx
    exact ⟨B.characteristic x, hx, by
      rw [B.fracSymplecticFormRat_characteristic, mul_div_cancel₀ x B.scale_ne_zero]⟩
  · rintro ⟨v, hv, hval⟩
    convert hv using 1
    apply B.characteristic_eq_of_eq
    rw [hval, mul_div_cancel_left₀ _ B.scale_ne_zero]
structure IsPeriod (ε : K) : Prop where
  mul_tau_mem : ε * B.tau ∈ Submodule.span ℤ {B.tau, 1}
  mem : ε ∈ Submodule.span ℤ {B.tau, 1}
  norm_one : Algebra.norm ℚ ε = 1
  one_lt : 1 < realEmbeddingAt K F.place ε
namespace IsPeriod
variable {B} {ε : K} (h : B.IsPeriod ε)
include h
theorem ne_zero : ε ≠ 0 := by
  intro he
  have := h.one_lt
  simp [he] at this
  linarith
theorem other_eq_inv :
    realEmbeddingAt K F.otherPlace ε = (realEmbeddingAt K F.place ε)⁻¹ := by
  have hf : realEmbeddingAt K F.place ε ≠ 0 := ne_of_gt (zero_lt_one.trans h.one_lt)
  apply mul_left_cancel₀ hf
  rw [mul_inv_cancel₀ hf]
  simpa [h.norm_one] using F.mul_realEmbeddingAt_otherPlace_eq_norm ε
theorem mul_mem {x : K} (hx : x ∈ B.submodule) : ε * x ∈ B.submodule := by
  have hx' : x / B.scale ∈ Submodule.span ℤ {B.tau, 1} :=
    (mul_mem_span_pair_iff B.scale_ne_zero B.tau (x / B.scale)).mp
      (by simpa [PseudolatticeBasis.submodule, mul_div_cancel₀ x B.scale_ne_zero] using hx)
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hx'
  have hprod : ε * (x / B.scale) ∈ Submodule.span ℤ {B.tau, 1} := by
    rw [← hab]
    convert (Submodule.span ℤ {B.tau, 1}).add_mem
      ((Submodule.span ℤ {B.tau, 1}).smul_mem a h.mul_tau_mem)
      ((Submodule.span ℤ {B.tau, 1}).smul_mem b h.mem) using 1;
      simp [zsmul_eq_mul]; ring
  have := (mul_mem_span_pair_iff B.scale_ne_zero B.tau (ε * (x / B.scale))).mpr hprod
  convert this using 1
  · simp [PseudolatticeBasis.submodule]
  · field_simp [B.scale_ne_zero]
theorem of_mul_mem {B' : PseudolatticeBasis F}
    (hB' : ∀ y ∈ B'.submodule, ε * y ∈ B'.submodule) : B'.IsPeriod ε := by
  refine ⟨?_, ?_, h.norm_one, h.one_lt⟩
  · apply (mul_mem_span_pair_iff B'.scale_ne_zero B'.tau (ε * B'.tau)).mp
    simpa only [PseudolatticeBasis.submodule, mul_left_comm, mul_comm, mul_assoc] using
      hB' (B'.scale * B'.tau)
        (Submodule.subset_span (by simp : B'.scale * B'.tau ∈ {B'.scale * B'.tau, B'.scale}))
  · apply (mul_mem_span_pair_iff B'.scale_ne_zero B'.tau ε).mp
    simpa only [PseudolatticeBasis.submodule, mul_comm] using
      hB' B'.scale
        (Submodule.subset_span (by simp : B'.scale ∈ {B'.scale * B'.tau, B'.scale}))
theorem exists_matrix : ∃ M : SL(2, ℤ), IsPairMap (M : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau ε B.tau := by
  obtain ⟨M, hden, hfirst⟩ := exists_matrix_of_mul_mem_span h.mul_tau_mem h.mem
  have hdetR : (M.det : ℝ) = 1 := by
    rw [det_eq_mul_of_fltDenominator_eq B.other_lt.ne' hden hfirst,
      F.mul_realEmbeddingAt_otherPlace_eq_norm, h.norm_one]
    norm_num
  have hdet : M.det = 1 := by exact_mod_cast hdetR
  exact ⟨⟨M, hdet⟩, IsPairMap.intro hfirst.symm hden.symm⟩
def matrix : SL(2, ℤ) := Classical.choose h.exists_matrix
theorem isPairMap_matrix : IsPairMap (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau ε B.tau :=
  Classical.choose_spec h.exists_matrix
theorem matrix_eq_of_isPairMap {M : SL(2, ℤ)} (hM : IsPairMap (M : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau ε B.tau) :
    M = h.matrix := by
  apply Subtype.ext
  exact IsPairMap.unique B.beta_irrational hM h.isPairMap_matrix
theorem fltDenominator_matrix :
    fltDenominator (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta = realEmbeddingAt K F.place ε := by
  rw [beta, ← map_fltDenominator, h.isPairMap_matrix.denominator_eq]
theorem flt_matrix : flt (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta = B.beta := by
  rw [beta, ← map_flt, h.isPairMap_matrix.flt_eq h.ne_zero]
theorem lowerLeft_pos : 0 < (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0 := by
  have hfirst :
      ((h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0 : ℝ) * B.beta +
        ((h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℝ) = realEmbeddingAt K F.place ε := by
    simpa [fltDenominator] using h.fltDenominator_matrix
  have hsecond :
      ((h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0 : ℝ) * realEmbeddingAt K F.otherPlace B.tau +
        ((h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℝ) = realEmbeddingAt K F.otherPlace ε := by
    have hmap := congrArg (realEmbeddingAt K F.otherPlace)
      h.isPairMap_matrix.denominator_eq
    simpa [map_fltDenominator, fltDenominator] using hmap
  have hother : realEmbeddingAt K F.otherPlace ε < 1 := by
    rw [h.other_eq_inv]
    exact (inv_lt_one₀ (zero_lt_one.trans h.one_lt)).mpr h.one_lt
  have hdiff : 0 < ((h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0 : ℝ) *
      (B.beta - realEmbeddingAt K F.otherPlace B.tau) := by
    nlinarith [h.one_lt]
  have hc : 0 < ((h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0 : ℝ) :=
    (mul_pos_iff_of_pos_right (sub_pos.mpr B.other_lt)).mp hdiff
  exact_mod_cast hc
theorem isAttractiveFixedPoint : IsAttractiveFixedPoint h.matrix B.beta := by
  exact ⟨B.beta_irrational, h.flt_matrix,
    h.fltDenominator_matrix.symm ▸ h.one_lt, h.lowerLeft_pos⟩
theorem exists_letterWord_conj :
    ∃ (R : SL(2, ℤ)) (bs : List ℤ), bs ≠ [] ∧ (∀ b ∈ bs, 2 ≤ b) ∧
      0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta ∧
      R * h.matrix * R⁻¹ = letterWord bs ∧
      IsAttractiveFixedPoint (letterWord bs) (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta) := by
  have hjA : 1 < fltDenominator (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta := by
    rw [h.fltDenominator_matrix]
    exact h.one_lt
  obtain ⟨R, N, hNpos, hjR, hx1, hperiod, hconj⟩ :=
    exists_hjCycleMatrix_conj B.other_lt.ne h.flt_matrix hjA
  let x := flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta
  change 0 < fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta at hjR
  change 1 < x at hx1
  change hjPeriod x N = x at hperiod
  change R * h.matrix * R⁻¹ = hjCycleMatrix x N at hconj
  have hirr : Irrational x := Irrational.flt B.beta_irrational R
  have hNne : N ≠ 0 := Nat.ne_of_gt hNpos
  have hne : hjLetters x N ≠ [] := by
    intro hempty
    have hlen := hjLetters_length x N
    rw [hempty] at hlen
    simp at hlen
    exact hNne hlen.symm
  have hden : 1 < fltDenominator (hjCycleMatrix x N : (Matrix (Fin 2) (Fin 2) ℤ)) x := by
    rw [← hconj]
    change 1 < fltDenominator ((R * h.matrix * R⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
      (flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta)
    rw [fltDenominator_mul_mul_inv_of_flt_eq_self R hjR.ne'
      (zero_lt_one.trans hjA).ne' h.flt_matrix]
    exact hjA
  refine ⟨R, hjLetters x N, hne, ?_, hjR, ?_, ?_⟩
  · intro b hb
    exact two_le_of_mem_hjLetters hirr hx1 N b hb
  · simpa only [hjCycleMatrix_eq_letterWord] using hconj
  · rw [← hjCycleMatrix_eq_letterWord]
    exact ⟨hirr, flt_hjCycleMatrix_of_hjPeriod_eq hirr hperiod, hden,
      lowerLeft_hjCycleMatrix_pos hirr hNne⟩
private theorem inv_eq_matrix_trace :
    ε⁻¹ = (((h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 + (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℤ) : K) - ε := by
  let M : (Matrix (Fin 2) (Fin 2) ℤ) := h.matrix
  have hden : ε = (M 1 0 : K) * B.tau + (M 1 1 : K) := by
    simpa [M, fltDenominator] using h.isPairMap_matrix.denominator_eq.symm
  have hfirst : (M 0 0 : K) * B.tau + (M 0 1 : K) = ε * B.tau :=
    h.isPairMap_matrix.first_row
  have hdet : (M 0 0 : K) * (M 1 1 : K) - (M 0 1 : K) * (M 1 0 : K) = 1 := by
    have hd : M.det = 1 := h.matrix.det_coe
    rw [Matrix.det_fin_two] at hd
    exact_mod_cast hd
  have hquad : ε ^ 2 - ((M 0 0 + M 1 1 : ℤ) : K) * ε + 1 = 0 := by
    push_cast
    linear_combination (ε - (M 0 0 : K)) * hden - (M 1 0 : K) * hfirst - hdet
  change ε⁻¹ = ((M 0 0 + M 1 1 : ℤ) : K) - ε
  apply mul_left_cancel₀ h.ne_zero
  rw [mul_inv_cancel₀ h.ne_zero]
  linear_combination hquad
theorem inv_mul_mem {x : K} (hx : x ∈ B.submodule) : ε⁻¹ * x ∈ B.submodule := by
  have hmul := h.mul_mem hx
  have htrace := B.submodule.smul_mem
    ((h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 + (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1) hx
  convert B.submodule.sub_mem htrace hmul using 1
  simp [h.inv_eq_matrix_trace, zsmul_eq_mul, sub_mul]
theorem characteristic_inv_mul (x : K) :
    B.characteristic (ε⁻¹ * x) = ratVecAction (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) (B.characteristic x) := by
  have htrans := fracSymplecticFormRat_ratVecAction (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ))
    (B.characteristic x) B.tau (by
      rw [h.isPairMap_matrix.denominator_eq]
      exact h.ne_zero)
  rw [h.isPairMap_matrix.flt_eq h.ne_zero, h.isPairMap_matrix.denominator_eq,
    h.matrix.det_coe, Int.cast_one, one_mul,
    B.fracSymplecticFormRat_characteristic] at htrans
  apply B.characteristic_eq_of_eq
  rw [htrans]
  field_simp [h.ne_zero, B.scale_ne_zero]
theorem mem_gammaSubgroup_characteristic_iff (x : K) :
    h.matrix ∈ gammaSubgroup (B.characteristic x) ↔ (ε - 1) * x ∈ B.submodule := by
  have hchar : B.characteristic ((ε⁻¹ - 1) * x) =
      ratVecAction (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) (B.characteristic x) - B.characteristic x := by
    rw [sub_mul, one_mul, B.characteristic_sub, h.characteristic_inv_mul]
  have hgroup : h.matrix ∈ gammaSubgroup (B.characteristic x) ↔
      (ε⁻¹ - 1) * x ∈ B.submodule := by
    rw [← B.isIntegralIndex_characteristic_iff, hchar]
    constructor
    · intro hm i
      obtain ⟨m, hi⟩ := ratVecAction_sub_intVec_of_mem_gammaSubgroup hm i
      exact ⟨m, by simpa using hi⟩
    · exact mem_gammaSubgroup_of_isIntegralIndex
  rw [hgroup]
  constructor
  · intro hx
    have hm := h.mul_mem hx
    have heq : ε * ((ε⁻¹ - 1) * x) = -((ε - 1) * x) := by
      field_simp [h.ne_zero]
      ring
    rw [heq] at hm
    exact B.submodule.neg_mem_iff.mp hm
  · intro hx
    have hm := h.inv_mul_mem hx
    have heq : ε⁻¹ * ((ε - 1) * x) = -((ε⁻¹ - 1) * x) := by
      field_simp [h.ne_zero]
      ring
    rw [heq] at hm
    exact B.submodule.neg_mem_iff.mp hm
end IsPeriod
variable {A : SL(2, ℤ)} {τ : K}
private theorem isPairMap_of_isAttractiveFixedPoint
    (hA : IsAttractiveFixedPoint A (realEmbeddingAt K F.place τ)) :
    IsPairMap (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ (fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ) τ := by
  have hfix : flt (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ :=
    (realEmbeddingAt K F.place).injective (by
      rw [map_flt]
      exact hA.flt_eq)
  have hden : fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 := by
    intro hz
    have hr := hA.one_lt_fltDenominator
    rw [← map_fltDenominator, hz, map_zero] at hr
    norm_num at hr
  apply IsPairMap.intro
  · have := (div_eq_iff hden).mp hfix
    simpa [flt, fltDenominator, mul_comm] using this
  · rfl
private theorem realEmbeddingAt_ne_other_of_isAttractiveFixedPoint
    (hA : IsAttractiveFixedPoint A (realEmbeddingAt K F.place τ)) :
    realEmbeddingAt K F.place τ ≠ realEmbeddingAt K F.otherPlace τ := by
  intro heq
  have htrace := F.add_realEmbeddingAt_otherPlace_eq_trace τ
  rw [← heq] at htrace
  have hrat : realEmbeddingAt K F.place τ = ((Algebra.trace ℚ K τ / 2 : ℚ) : ℝ) := by
    push_cast
    linarith
  exact hA.irrational ⟨_, hrat.symm⟩
def ofAttractiveFixedPoint (hA : IsAttractiveFixedPoint A (realEmbeddingAt K F.place τ)) :
    PseudolatticeBasis F where
  tau := τ
  scale := 1
  other_lt := by
    let ε : K := fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ
    have hpair : IsPairMap (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ ε τ :=
      isPairMap_of_isAttractiveFixedPoint hA
    have hprod : realEmbeddingAt K F.place ε * realEmbeddingAt K F.otherPlace ε = 1 := by
      have hdet := det_eq_mul_of_fltDenominator_eq
        (realEmbeddingAt_ne_other_of_isAttractiveFixedPoint hA)
        hpair.denominator_eq.symm hpair.first_row.symm
      rw [Matrix.SpecialLinearGroup.det_coe] at hdet
      norm_num at hdet
      exact hdet.symm
    have hfirst : 1 < realEmbeddingAt K F.place ε := by
      simpa [ε, map_fltDenominator] using hA.one_lt_fltDenominator
    have hother : realEmbeddingAt K F.otherPlace ε =
        (realEmbeddingAt K F.place ε)⁻¹ := by
      apply mul_left_cancel₀ (ne_of_gt (zero_lt_one.trans hfirst))
      rw [mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans hfirst))]
      exact hprod
    have hsecond_lt : realEmbeddingAt K F.otherPlace ε < 1 := by
      rw [hother]
      exact (inv_lt_one₀ (zero_lt_one.trans hfirst)).mpr hfirst
    have hfirst_eq : realEmbeddingAt K F.place ε =
        (A 1 0 : ℝ) * realEmbeddingAt K F.place τ + A 1 1 := by
      simp [ε, fltDenominator]
    have hsecond_eq : realEmbeddingAt K F.otherPlace ε =
        (A 1 0 : ℝ) * realEmbeddingAt K F.otherPlace τ + A 1 1 := by
      simp [ε, fltDenominator]
    have hc : (0 : ℝ) < A 1 0 := by exact_mod_cast hA.lowerLeft_pos
    have hdiff : 0 < (A 1 0 : ℝ) *
        (realEmbeddingAt K F.place τ - realEmbeddingAt K F.otherPlace τ) := by
      nlinarith
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hc).mp hdiff)
  scale_pos := by
    exact ⟨by simp, by simp⟩
theorem isPeriod_ofAttractiveFixedPoint
    (hA : IsAttractiveFixedPoint A (realEmbeddingAt K F.place τ)) :
    (ofAttractiveFixedPoint hA).IsPeriod ((A 1 0 : K) * τ + (A 1 1 : K)) := by
  let ε : K := fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  have hpair : IsPairMap (A : (Matrix (Fin 2) (Fin 2) ℤ)) τ ε τ :=
    isPairMap_of_isAttractiveFixedPoint hA
  have hmem : ε ∈ Submodule.span ℤ {τ, 1} := by
    apply Submodule.mem_span_pair.mpr
    exact ⟨A 1 0, A 1 1, by simp [ε, fltDenominator, zsmul_eq_mul]⟩
  have hmul : ε * τ ∈ Submodule.span ℤ {τ, 1} := by
    apply Submodule.mem_span_pair.mpr
    exact ⟨A 0 0, A 0 1, by simpa [zsmul_eq_mul] using hpair.first_row⟩
  have hdet := det_eq_mul_of_fltDenominator_eq
    (realEmbeddingAt_ne_other_of_isAttractiveFixedPoint hA)
    hpair.denominator_eq.symm hpair.first_row.symm
  rw [Matrix.SpecialLinearGroup.det_coe,
    F.mul_realEmbeddingAt_otherPlace_eq_norm] at hdet
  have hnorm : Algebra.norm ℚ ε = 1 := by
    exact_mod_cast hdet.symm
  exact ⟨by simpa [ofAttractiveFixedPoint, ε, fltDenominator] using hmul,
    by simpa [ofAttractiveFixedPoint, ε, fltDenominator] using hmem,
    by simpa [ε, fltDenominator] using hnorm,
    by simpa [ε, map_fltDenominator, fltDenominator] using
      hA.one_lt_fltDenominator⟩
theorem matrix_isPeriod_ofAttractiveFixedPoint
    (hA : IsAttractiveFixedPoint A (realEmbeddingAt K F.place τ)) :
    (isPeriod_ofAttractiveFixedPoint hA).matrix = A := by
  exact ((isPeriod_ofAttractiveFixedPoint hA).matrix_eq_of_isPairMap
    (by simpa [ofAttractiveFixedPoint, fltDenominator] using
      isPairMap_of_isAttractiveFixedPoint hA)).symm
end PseudolatticeBasis
variable {F : RealQuadraticFieldData K} {B : PseudolatticeBasis F} {ε : K}
def pseudolatticeDilog (h : B.IsPeriod ε) (x : K) : ℂ :=
  finiteDilogValue h.matrix B.beta (B.characteristic x)
theorem pseudolatticeDilog_of_mem (h : B.IsPeriod ε) {x : K} (hx : x ∈ B.submodule) :
    pseudolatticeDilog h x = ((Real.sqrt (realEmbeddingAt K F.place ε) : ℝ) : ℂ) := by
  unfold pseudolatticeDilog
  rw [finiteDilogValue_of_isIntegralIndex h.matrix B.beta
    ((B.isIntegralIndex_characteristic_iff x).mpr hx), h.fltDenominator_matrix]
theorem pseudolatticeDilog_congr (h : B.IsPeriod ε) {x y : K} (hx : (ε - 1) * x ∈ B.submodule)
    (hxy : x - y ∈ B.submodule) : pseudolatticeDilog h y = pseudolatticeDilog h x := by
  have hdiff : IsIntegralIndex (B.characteristic y - B.characteristic x) := by
    have hxy' : IsIntegralIndex (B.characteristic x - B.characteristic y) := by
      rw [← B.characteristic_sub]
      exact (B.isIntegralIndex_characteristic_iff (x - y)).mpr hxy
    simpa [neg_sub] using
      (isIntegralIndex_neg_iff (B.characteristic x - B.characteristic y)).mpr hxy'
  exact finiteDilogValue_congr h.isAttractiveFixedPoint
    ((h.mem_gammaSubgroup_characteristic_iff x).mpr hx) hdiff
theorem pseudolatticeDilog_ne_zero (h : B.IsPeriod ε) {x : K} (hx : (ε - 1) * x ∈ B.submodule) :
    pseudolatticeDilog h x ≠ 0 := by
  exact finiteDilogValue_ne_zero h.isAttractiveFixedPoint
    ((h.mem_gammaSubgroup_characteristic_iff x).mpr hx)
def pseudolatticeGaussian (h : B.IsPeriod ε) (x : K) : ℂ :=
  thetaCharacter (B.characteristic x) (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ))
theorem pseudolatticeDilog_mul_neg (h : B.IsPeriod ε) {x : K} (hx : (ε - 1) * x ∈ B.submodule)
    (hx0 : x ∉ B.submodule) :
    pseudolatticeDilog h x * pseudolatticeDilog h (-x) = (pseudolatticeGaussian h x)⁻¹ := by
  have hr := (h.mem_gammaSubgroup_characteristic_iff x).mpr hx
  have hnot : ¬ IsIntegralIndex (B.characteristic x) := by
    intro hi
    exact hx0 ((B.isIntegralIndex_characteristic_iff x).mp hi)
  have hnotneg : ¬ IsIntegralIndex (-B.characteristic x) := by
    simpa only [isIntegralIndex_neg_iff] using hnot
  have hrefl := finiteDilogValue_mul_valueMinus_neg h.isAttractiveFixedPoint hr
  rw [finiteDilogValueMinus_of_not_isIntegralIndex h.matrix B.beta hnotneg] at hrefl
  simpa only [pseudolatticeDilog, pseudolatticeGaussian, B.characteristic_neg] using hrefl
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K}
namespace PseudolatticeBasis
variable (B : PseudolatticeBasis F)
def smul (c : K) (hc : F.IsTotallyPositive c) : PseudolatticeBasis F where
  tau := B.tau
  scale := c * B.scale
  other_lt := B.other_lt
  scale_pos := hc.mul B.scale_pos
variable {B}
theorem mem_smul_submodule_iff {c : K} (hc : F.IsTotallyPositive c) (y : K) :
    y ∈ (B.smul c hc).submodule ↔ ∃ x ∈ B.submodule, y = c * x := by
  constructor
  · intro hy
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hy
    refine ⟨a • (B.scale * B.tau) + b • B.scale,
      Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩, ?_⟩
    rw [← hab]
    simp only [PseudolatticeBasis.submodule, PseudolatticeBasis.smul, zsmul_eq_mul] at *
    ring
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hx
    apply Submodule.mem_span_pair.mpr
    refine ⟨a, b, ?_⟩
    rw [← hab]
    simp only [PseudolatticeBasis.submodule, PseudolatticeBasis.smul, zsmul_eq_mul] at *
    ring
theorem characteristic_smul {c : K} (hc : F.IsTotallyPositive c) (x : K) :
    (B.smul c hc).characteristic (c * x) = B.characteristic x := by
  apply (B.smul c hc).characteristic_eq_of_eq
  change fracSymplecticFormRat (B.characteristic x) B.tau = c * x / (c * B.scale)
  rw [B.fracSymplecticFormRat_characteristic]
  have hc0 : c ≠ 0 := hc.ne_zero
  change x / B.scale = c * x / (c * B.scale)
  field_simp
theorem IsPeriod.smul {ε : K} (h : B.IsPeriod ε) (c : K) (hc : F.IsTotallyPositive c) :
    (B.smul c hc).IsPeriod ε :=
  ⟨h.mul_tau_mem, h.mem, h.norm_one, h.one_lt⟩
theorem IsPeriod.matrix_smul {ε : K} (h : B.IsPeriod ε) {c : K}
    (hc : F.IsTotallyPositive c) :
    (h.smul c hc).matrix = h.matrix := by
  apply (h.smul c hc).matrix_eq_of_isPairMap
  exact h.isPairMap_matrix
end PseudolatticeBasis
theorem pseudolatticeDilog_smul {B : PseudolatticeBasis F} {ε : K} (h : B.IsPeriod ε) {c : K}
    (hc : F.IsTotallyPositive c) (x : K) :
    pseudolatticeDilog (h.smul c hc) (c * x) = pseudolatticeDilog h x := by
  simp only [pseudolatticeDilog, h.matrix_smul hc,
    B.characteristic_smul hc]
  rfl
omit [NumberField K] [NumberField.IsTotallyReal K] in
theorem exists_pairMap_of_mem_span {τ τ' b b' : K} (hb : b ≠ 0)
    (h1 : b' * τ' ∈ Submodule.span ℤ {b * τ, b}) (h2 : b' ∈ Submodule.span ℤ {b * τ, b}) :
    ∃ M : (Matrix (Fin 2) (Fin 2) ℤ), IsPairMap M τ (b' / b) τ' := by
  obtain ⟨a, c, hac⟩ := Submodule.mem_span_pair.mp h1
  obtain ⟨d, e, hde⟩ := Submodule.mem_span_pair.mp h2
  have hrow0 : (a : K) * τ + c = (b' / b) * τ' := by
    apply mul_left_cancel₀ hb
    calc
      b * ((a : K) * τ + c) = a • (b * τ) + c • b := by
        simp [zsmul_eq_mul]; ring
      _ = b' * τ' := hac
      _ = b * ((b' / b) * τ') := by field_simp [hb]
  have hrow1 : (d : K) * τ + e = b' / b := by
    apply mul_left_cancel₀ hb
    calc
      b * ((d : K) * τ + e) = d • (b * τ) + e • b := by
        simp [zsmul_eq_mul]; ring
      _ = b' := hde
      _ = b * (b' / b) := by field_simp [hb]
  exact ⟨!![a, c; d, e], IsPairMap.intro (by simpa using hrow0)
    (by simpa [fltDenominator] using hrow1)⟩
theorem IsPairMap.det_mul_sub_eq (F : RealQuadraticFieldData K) {τ τ' j : K} {M : (Matrix (Fin 2) (Fin 2) ℤ)}
    (h : IsPairMap M τ j τ') :
    (M.det : ℝ) * (realEmbeddingAt K F.place τ - realEmbeddingAt K F.otherPlace τ) =
      realEmbeddingAt K F.place j * realEmbeddingAt K F.otherPlace j *
        (realEmbeddingAt K F.place τ' - realEmbeddingAt K F.otherPlace τ') := by
  let f := realEmbeddingAt K F.place
  let g := realEmbeddingAt K F.otherPlace
  have hf0 : (M 0 0 : ℝ) * f τ + M 0 1 = f j * f τ' := by
    simpa [f] using congrArg f h.first_row
  have hg0 : (M 0 0 : ℝ) * g τ + M 0 1 = g j * g τ' := by
    simpa [g] using congrArg g h.first_row
  have hf1 : (M 1 0 : ℝ) * f τ + M 1 1 = f j := by
    simpa [f, fltDenominator] using congrArg f h.denominator_eq
  have hg1 : (M 1 0 : ℝ) * g τ + M 1 1 = g j := by
    simpa [g, fltDenominator] using congrArg g h.denominator_eq
  calc
    _ = ((M 0 0 : ℝ) * f τ + M 0 1) * ((M 1 0 : ℝ) * g τ + M 1 1) -
          ((M 0 0 : ℝ) * g τ + M 0 1) * ((M 1 0 : ℝ) * f τ + M 1 1) := by
            rw [Matrix.det_fin_two]
            push_cast
            ring
    _ = _ := by rw [hf0, hg1, hg0, hf1]; ring
theorem exists_sl2_pairMap_of_span_eq (F : RealQuadraticFieldData K) {τ τ' b b' : K}
    (hb : b ≠ 0) (hb' : b' ≠ 0)
    (hτ : Irrational (realEmbeddingAt K F.place τ))
    (hforward : Submodule.span ℤ {b' * τ', b'} ≤ Submodule.span ℤ {b * τ, b})
    (hback : Submodule.span ℤ {b * τ, b} ≤ Submodule.span ℤ {b' * τ', b'})
    (hsign : 0 < realEmbeddingAt K F.place (b' / b) *
      realEmbeddingAt K F.otherPlace (b' / b) *
      (realEmbeddingAt K F.place τ' - realEmbeddingAt K F.otherPlace τ') *
      (realEmbeddingAt K F.place τ - realEmbeddingAt K F.otherPlace τ)) :
    ∃ U : SL(2, ℤ), IsPairMap (U : (Matrix (Fin 2) (Fin 2) ℤ)) τ (b' / b) τ' := by
  have hfirst := hforward (Submodule.subset_span (by simp : b' * τ' ∈ {b' * τ', b'}))
  have hsecond := hforward (Submodule.subset_span (by simp : b' ∈ {b' * τ', b'}))
  obtain ⟨M, hM⟩ := exists_pairMap_of_mem_span hb hfirst hsecond
  have hbackfirst := hback (Submodule.subset_span (by simp : b * τ ∈ {b * τ, b}))
  have hbacksecond := hback (Submodule.subset_span (by simp : b ∈ {b * τ, b}))
  obtain ⟨M', hM'⟩ := exists_pairMap_of_mem_span hb' hbackfirst hbacksecond
  have hj : b' / b ≠ 0 := div_ne_zero hb' hb
  have hpm : M.det = 1 ∨ M.det = -1 :=
    IsPairMap.det_eq_one_or_neg_one hτ hj hM (by simpa [inv_div] using hM')
  have hdet := IsPairMap.det_mul_sub_eq F hM
  have hdiff : realEmbeddingAt K F.place τ - realEmbeddingAt K F.otherPlace τ ≠ 0 := by
    intro he
    simp [he] at hsign
  have hone : M.det = 1 := by
    rcases hpm with hp | hn
    · exact hp
    · have hcast : (M.det : ℝ) = -1 := by exact_mod_cast hn
      rw [hcast] at hdet
      have hmul := congrArg (fun z : ℝ => z *
        (realEmbeddingAt K F.place τ - realEmbeddingAt K F.otherPlace τ)) hdet
      nlinarith [sq_pos_of_ne_zero hdiff]
  exact ⟨⟨M, hone⟩, hM⟩
namespace PseudolatticeBasis
theorem exists_changeOfBasis {B B' : PseudolatticeBasis F} (hI : B.submodule = B'.submodule) :
    ∃ U : SL(2, ℤ), IsPairMap (U : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau (B'.scale / B.scale) B'.tau := by
  apply exists_sl2_pairMap_of_span_eq F B.scale_ne_zero B'.scale_ne_zero
    B.beta_irrational (le_of_eq hI.symm) (le_of_eq hI)
  have hjf : 0 < realEmbeddingAt K F.place (B'.scale / B.scale) := by
    rw [map_div₀]
    exact div_pos B'.scale_pos.1 B.scale_pos.1
  have hjg : 0 < realEmbeddingAt K F.otherPlace (B'.scale / B.scale) := by
    rw [map_div₀]
    exact div_pos B'.scale_pos.2 B.scale_pos.2
  exact mul_pos (mul_pos (mul_pos hjf hjg) (sub_pos.mpr B'.other_lt))
    (sub_pos.mpr B.other_lt)
theorem IsPeriod.matrix_congr_basis {B B' : PseudolatticeBasis F} {ε : K}
    (h : B.IsPeriod ε) (h' : B'.IsPeriod ε) {U : SL(2, ℤ)}
    (hU : IsPairMap (U : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau (B'.scale / B.scale) B'.tau) :
    h'.matrix = U * h.matrix * U⁻¹ := by
  have hmat : (h'.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) * U = U * (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) :=
    IsPairMap.conj B.beta_irrational hU h.isPairMap_matrix h'.isPairMap_matrix
  have hprod : h'.matrix * U = U * h.matrix := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    simpa only [Matrix.SpecialLinearGroup.coe_mul] using congrArg (fun M => M i j) hmat
  calc
    h'.matrix = h'.matrix * U * U⁻¹ := by simp [mul_assoc]
    _ = U * h.matrix * U⁻¹ := by rw [hprod]
theorem beta_eq_flt_of_isPairMap {B B' : PseudolatticeBasis F} {U : SL(2, ℤ)}
    (hU : IsPairMap (U : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau (B'.scale / B.scale) B'.tau) :
    B'.beta = flt (U : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta := by
  have hj : B'.scale / B.scale ≠ 0 := div_ne_zero B'.scale_ne_zero B.scale_ne_zero
  have hflt := IsPairMap.flt_eq hU hj
  have hf := congrArg (realEmbeddingAt K F.place) hflt
  simpa only [PseudolatticeBasis.beta, map_flt] using hf.symm
theorem characteristic_eq_ratVecAction_of_isPairMap {B B' : PseudolatticeBasis F}
    {U : SL(2, ℤ)}
    (hU : IsPairMap (U : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau (B'.scale / B.scale) B'.tau) (x : K) :
    B'.characteristic x = ratVecAction (U : (Matrix (Fin 2) (Fin 2) ℤ)) (B.characteristic x) := by
  apply B'.characteristic_eq_of_eq
  have hj : fltDenominator (U : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau ≠ 0 := by
    rw [hU.denominator_eq]
    exact div_ne_zero B'.scale_ne_zero B.scale_ne_zero
  have hcov := fracSymplecticFormRat_ratVecAction (U : (Matrix (Fin 2) (Fin 2) ℤ))
    (B.characteristic x) B.tau hj
  rw [hU.flt_eq (div_ne_zero B'.scale_ne_zero B.scale_ne_zero),
    Matrix.SpecialLinearGroup.det_coe] at hcov
  simp only [Int.cast_one, one_mul, hU.denominator_eq,
    B.fracSymplecticFormRat_characteristic] at hcov
  calc
    _ = (x / B.scale) / (B'.scale / B.scale) := hcov
    _ = x / B'.scale := by field_simp [B.scale_ne_zero, B'.scale_ne_zero]
end PseudolatticeBasis
private theorem cocycle_congr_basis {B B' : PseudolatticeBasis F} {ε : K}
    (h : B.IsPeriod ε) (h' : B'.IsPeriod ε) {U : SL(2, ℤ)}
    (hU : IsPairMap (U : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau (B'.scale / B.scale) B'.tau) (x : K)
    (hG : (ε - 1) * x ∈ B.submodule) (hr : ¬ IsIntegralIndex (B.characteristic x)) :
    sfModularCocycleReal' (B'.characteristic x) h'.matrix B'.beta =
      sfModularCocycleReal' (B.characteristic x) h.matrix B.beta := by
  have hA : h.matrix ∈ gammaSubgroup (B.characteristic x) :=
    (h.mem_gammaSubgroup_characteristic_iff x).mpr hG
  have hAct : U * h.matrix * U⁻¹ ∈
      gammaSubgroup (ratVecAction (U : (Matrix (Fin 2) (Fin 2) ℤ)) (B.characteristic x)) :=
    mul_mul_inv_mem_gammaSubgroup_ratVecAction hA U
  have hjU : 0 < fltDenominator (U : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta := by
    change 0 < fltDenominator (U : (Matrix (Fin 2) (Fin 2) ℤ))
      (realEmbeddingAt K F.place B.tau)
    rw [← map_fltDenominator (realEmbeddingAt K F.place) (U : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau,
      hU.denominator_eq, map_div₀]
    exact div_pos B'.scale_pos.1 B.scale_pos.1
  have hjA : 0 < fltDenominator (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta := by
    rw [h.fltDenominator_matrix]
    exact lt_trans zero_lt_one h.one_lt
  rw [PseudolatticeBasis.characteristic_eq_ratVecAction_of_isPairMap hU x,
    PseudolatticeBasis.IsPeriod.matrix_congr_basis h h' hU,
    PseudolatticeBasis.beta_eq_flt_of_isPairMap hU,
    sfModularCocycleReal'_of_mem hAct, sfModularCocycleReal'_of_mem hA]
  exact sfModularCocycleRealTotal_mul_mul_inv hA U B.beta_irrational hr
    h.flt_matrix hjA hjU
theorem pseudolatticeDilog_congr_basis {B B' : PseudolatticeBasis F}
    (hI : B.submodule = B'.submodule) {ε : K} (h : B.IsPeriod ε) (h' : B'.IsPeriod ε) (x : K) :
    pseudolatticeDilog h' x = pseudolatticeDilog h x := by
  obtain ⟨U, hU⟩ := PseudolatticeBasis.exists_changeOfBasis hI
  have hmat := PseudolatticeBasis.IsPeriod.matrix_congr_basis h h' hU
  by_cases hx : x ∈ B.submodule
  · have hx' : x ∈ B'.submodule := by rw [← hI]; exact hx
    rw [pseudolatticeDilog_of_mem h' hx', pseudolatticeDilog_of_mem h hx]
  · have hx' : x ∉ B'.submodule := by rw [← hI]; exact hx
    have hr : ¬ IsIntegralIndex (B.characteristic x) := by
      intro hi
      exact hx ((B.isIntegralIndex_characteristic_iff x).mp hi)
    have hr' : ¬ IsIntegralIndex (B'.characteristic x) := by
      intro hi
      exact hx' ((B'.isIntegralIndex_characteristic_iff x).mp hi)
    rw [pseudolatticeDilog, pseudolatticeDilog,
      finiteDilogValue_of_not_isIntegralIndex h'.matrix B'.beta hr',
      finiteDilogValue_of_not_isIntegralIndex h.matrix B.beta hr]
    by_cases hG : (ε - 1) * x ∈ B.submodule
    · rw [cocycle_congr_basis h h' hU x hG hr, hmat, etaMultiplier_conj]
    · have hA : h.matrix ∉ gammaSubgroup (B.characteristic x) := by
        intro hm
        exact hG ((h.mem_gammaSubgroup_characteristic_iff x).mp hm)
      have hG' : (ε - 1) * x ∉ B'.submodule := by rw [← hI]; exact hG
      have hA' : h'.matrix ∉ gammaSubgroup (B'.characteristic x) := by
        intro hm
        exact hG' ((h'.mem_gammaSubgroup_characteristic_iff x).mp hm)
      simp [sfModularCocycleReal', hA, hA']
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K} {B : PseudolatticeBasis F} {ε : K}
theorem pseudolatticeDilog_conj (h : B.IsPeriod ε) {x : K} (hx : (ε - 1) * x ∈ B.submodule) :
    starRingEnd ℂ (pseudolatticeDilog h x) =
      pseudolatticeGaussian h x * pseudolatticeDilog h x := by
  by_cases hx0 : x ∈ B.submodule
  · rw [pseudolatticeDilog_of_mem h hx0]
    have hG : pseudolatticeGaussian h x = 1 :=
      thetaCharacter_of_isIntegralIndex h.matrix
        ((B.isIntegralIndex_characteristic_iff x).mpr hx0)
    rw [hG, one_mul]
    simp
  · let r := B.characteristic x
    let A := h.matrix
    have hA : A ∈ gammaSubgroup r := (h.mem_gammaSubgroup_characteristic_iff x).mpr hx
    have hr : ¬ IsIntegralIndex r := by
      intro hi
      exact hx0 ((B.isIntegralIndex_characteristic_iff x).mp hi)
    have hjA : 0 < fltDenominator (A : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta := by
      rw [h.fltDenominator_matrix]
      exact zero_lt_one.trans h.one_lt
    have hc : sfModularCocycleRealTotal r A hA B.beta ≠ 0 :=
      sfModularCocycleRealTotal_ne_zero_of_flt_eq_self hA B.beta_irrational hr hjA
        h.flt_matrix
    have hconj := sfModularCocycleRealTotal_conj_mul_neg (F := F) B.other_lt.ne
      hA hr h.flt_matrix (h.fltDenominator_matrix.symm ▸ h.one_lt)
    change starRingEnd ℂ (sfModularCocycleRealTotal r A hA B.beta) *
      sfModularCocycleRealTotal (-r) A (neg_mem_gammaSubgroup hA) B.beta = 1 at hconj
    have hprod := sfModularCocycleRealTotal_mul_neg_eq_character
      B.beta_irrational hr hA h.lowerLeft_pos.le hjA h.flt_matrix
    have hμ : etaMultiplier A ≠ 0 := etaMultiplier_ne_zero A
    have hμsq : etaMultiplier A ^ 2 = etaMultiplierSq A :=
      etaMultiplier_sq_of_trace_pos h.isAttractiveFixedPoint.trace_pos
    have hval : sfModularCocycleRealTotal (-r) A (neg_mem_gammaSubgroup hA) B.beta =
        etaMultiplier A ^ 2 * thetaCharacter r (A : (Matrix (Fin 2) (Fin 2) ℤ)) /
          sfModularCocycleRealTotal r A hA B.beta := by
      apply (eq_div_iff hc).mpr
      rw [mul_comm, hμsq]
      exact hprod
    rw [pseudolatticeDilog, finiteDilogValue_of_not_isIntegralIndex A B.beta hr,
      sfModularCocycleReal'_of_mem hA]
    change starRingEnd ℂ
        (etaMultiplier A / sfModularCocycleRealTotal r A hA B.beta) =
      thetaCharacter r (A : (Matrix (Fin 2) (Fin 2) ℤ)) *
        (etaMultiplier A / sfModularCocycleRealTotal r A hA B.beta)
    rw [map_div₀, starRingEnd_etaMultiplier, div_eq_mul_inv,
      inv_eq_of_mul_eq_one_right hconj, hval]
    field_simp [hμ, hc]
private theorem exists_mixedSignPairMap (B : PseudolatticeBasis F) {α : K}
    (hα : 0 < realEmbeddingAt K F.place α) (hα' : realEmbeddingAt K F.otherPlace α < 0)
    {B' : PseudolatticeBasis F}
    (hI : ∀ y, y ∈ B'.submodule ↔ ∃ z ∈ B.submodule, y = α * z) :
    ∃ U : SL(2, ℤ), IsPairMap (U : (Matrix (Fin 2) (Fin 2) ℤ)) (-B.tau)
      (B'.scale / (α * B.scale)) B'.tau := by
  have hα0 : α ≠ 0 := by
    intro he
    simp [he] at hα
  have hb : α * B.scale ≠ 0 := mul_ne_zero hα0 B.scale_ne_zero
  have hforward : B'.submodule ≤
      Submodule.span ℤ {(α * B.scale) * (-B.tau), α * B.scale} := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := (hI y).mp hy
    obtain ⟨m, n, hmn⟩ := Submodule.mem_span_pair.mp hz
    apply Submodule.mem_span_pair.mpr
    refine ⟨-m, n, ?_⟩
    rw [← hmn]
    simp [zsmul_eq_mul]
    ring
  have hback : Submodule.span ℤ {(α * B.scale) * (-B.tau), α * B.scale} ≤
      B'.submodule := by
    apply Submodule.span_le.mpr
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · apply (hI _).mpr
      refine ⟨-(B.scale * B.tau), B.submodule.neg_mem
        (Submodule.subset_span (by simp)), ?_⟩
      ring
    · apply (hI _).mpr
      exact ⟨B.scale, Submodule.subset_span (by simp), rfl⟩
  have hirr : Irrational (realEmbeddingAt K F.place (-B.tau)) := by
    simpa [PseudolatticeBasis.beta] using B.beta_irrational.neg
  apply exists_sl2_pairMap_of_span_eq F hb B'.scale_ne_zero hirr hforward hback
  have hjf : 0 < realEmbeddingAt K F.place (B'.scale / (α * B.scale)) := by
    rw [map_div₀, map_mul]
    exact div_pos B'.scale_pos.1 (mul_pos hα B.scale_pos.1)
  have hjg : realEmbeddingAt K F.otherPlace (B'.scale / (α * B.scale)) < 0 := by
    rw [map_div₀, map_mul]
    exact div_neg_of_pos_of_neg B'.scale_pos.2
      (mul_neg_of_neg_of_pos hα' B.scale_pos.2)
  have hdiff : realEmbeddingAt K F.place (-B.tau) -
      realEmbeddingAt K F.otherPlace (-B.tau) < 0 := by
    simp only [map_neg]
    linarith [B.other_lt]
  exact mul_pos_of_neg_of_neg
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hjf hjg) (sub_pos.mpr B'.other_lt))
    hdiff
private theorem exists_reflectedPeriodMatrix (h : B.IsPeriod ε) :
    ∃ A₀ : SL(2, ℤ), IsPairMap (A₀ : (Matrix (Fin 2) (Fin 2) ℤ)) (-B.tau) ε (-B.tau) ∧
      (A₀ : (Matrix (Fin 2) (Fin 2) ℤ)) * reflectionMatrix =
        reflectionMatrix * (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  let M : (Matrix (Fin 2) (Fin 2) ℤ) := reflectionMatrix * (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) * reflectionMatrix
  have hdet : M.det = 1 := by
    simp [M, Matrix.det_mul, det_reflectionMatrix, Matrix.SpecialLinearGroup.det_coe]
  let A₀ : SL(2, ℤ) := ⟨M, hdet⟩
  have hR (t : K) : IsPairMap reflectionMatrix t 1 (-t) := by
    simp [IsPairMap, reflectionMatrix, fltDenominator]
  have hpair : IsPairMap (A₀ : (Matrix (Fin 2) (Fin 2) ℤ)) (-B.tau) ε (-B.tau) := by
    have hRm : IsPairMap reflectionMatrix (-B.tau) 1 B.tau := by
      simpa only [neg_neg] using hR (-B.tau)
    have hcomp := (hRm.mul h.isPairMap_matrix).mul (hR B.tau)
    simpa only [A₀, M, mul_assoc, one_mul, mul_one, neg_neg] using hcomp
  have hcomm : (A₀ : (Matrix (Fin 2) (Fin 2) ℤ)) * reflectionMatrix =
      reflectionMatrix * (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) := by
    change M * reflectionMatrix = reflectionMatrix * (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ))
    simp [M, mul_assoc, reflectionMatrix_mul_self]
  exact ⟨A₀, hpair, hcomm⟩
private theorem mixedSign_matrix_congr {B' : PseudolatticeBasis F}
    (h' : B'.IsPeriod ε) {α : K} {U A₀ : SL(2, ℤ)}
    (hU : IsPairMap (U : (Matrix (Fin 2) (Fin 2) ℤ)) (-B.tau)
      (B'.scale / (α * B.scale)) B'.tau)
    (hA₀ : IsPairMap (A₀ : (Matrix (Fin 2) (Fin 2) ℤ)) (-B.tau) ε (-B.tau)) :
    h'.matrix = U * A₀ * U⁻¹ := by
  have hirr : Irrational (realEmbeddingAt K F.place (-B.tau)) := by
    simpa [PseudolatticeBasis.beta, map_neg] using B.beta_irrational.neg
  have hconj : (h'.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) * U = U * (A₀ : (Matrix (Fin 2) (Fin 2) ℤ)) :=
    IsPairMap.conj hirr hU hA₀ h'.isPairMap_matrix
  have hprod : h'.matrix * U = U * A₀ := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    simpa only [Matrix.SpecialLinearGroup.coe_mul] using
      congrArg (fun M : (Matrix (Fin 2) (Fin 2) ℤ) => M i j) hconj
  calc
    h'.matrix = h'.matrix * U * U⁻¹ := by simp [mul_assoc]
    _ = U * A₀ * U⁻¹ := by rw [hprod]
private theorem mixedSign_characteristic (B B' : PseudolatticeBasis F) {α : K}
    (hα0 : α ≠ 0) {U : SL(2, ℤ)}
    (hU : IsPairMap (U : (Matrix (Fin 2) (Fin 2) ℤ)) (-B.tau)
      (B'.scale / (α * B.scale)) B'.tau) (x : K) :
    B'.characteristic (α * x) = ratVecAction (U : (Matrix (Fin 2) (Fin 2) ℤ))
      (ratVecAction reflectionMatrix (B.characteristic (-x))) := by
  have hj : B'.scale / (α * B.scale) ≠ 0 :=
    div_ne_zero B'.scale_ne_zero (mul_ne_zero hα0 B.scale_ne_zero)
  have hRchar : fracSymplecticFormRat
      (ratVecAction reflectionMatrix (B.characteristic (-x))) (-B.tau) = x / B.scale := by
    have hcov := fracSymplecticFormRat_ratVecAction reflectionMatrix
      (B.characteristic (-x)) B.tau
      (by rw [fltDenominator_reflectionMatrix]; exact one_ne_zero)
    simp only [flt_reflectionMatrix, det_reflectionMatrix, Int.cast_neg,
      Int.cast_one, neg_one_mul, fltDenominator_reflectionMatrix, div_one] at hcov
    simpa [B.fracSymplecticFormRat_characteristic, neg_div] using hcov
  apply B'.characteristic_eq_of_eq
  have hcov := fracSymplecticFormRat_ratVecAction (U : (Matrix (Fin 2) (Fin 2) ℤ))
    (ratVecAction reflectionMatrix (B.characteristic (-x))) (-B.tau)
    (by rw [hU.denominator_eq]; exact hj)
  rw [hU.flt_eq hj, Matrix.SpecialLinearGroup.det_coe] at hcov
  simp only [Int.cast_one, one_mul, hU.denominator_eq, hRchar] at hcov
  rw [hcov]
  field_simp [hα0, B.scale_ne_zero, B'.scale_ne_zero]
private theorem mixedSign_basis_flt (B B' : PseudolatticeBasis F) {α : K}
    (hα : 0 < realEmbeddingAt K F.place α) {U : SL(2, ℤ)}
    (hU : IsPairMap (U : (Matrix (Fin 2) (Fin 2) ℤ)) (-B.tau)
      (B'.scale / (α * B.scale)) B'.tau) :
    B'.beta = flt (U : (Matrix (Fin 2) (Fin 2) ℤ)) (-B.beta) ∧
      0 < fltDenominator (U : (Matrix (Fin 2) (Fin 2) ℤ)) (-B.beta) := by
  have hα0 : α ≠ 0 := by
    intro he
    simp [he] at hα
  have hj : B'.scale / (α * B.scale) ≠ 0 :=
    div_ne_zero B'.scale_ne_zero (mul_ne_zero hα0 B.scale_ne_zero)
  constructor
  · have hf := congrArg (realEmbeddingAt K F.place) (hU.flt_eq hj)
    simpa only [PseudolatticeBasis.beta, map_flt, map_neg] using hf.symm
  · have hden := congrArg (realEmbeddingAt K F.place) hU.denominator_eq
    simp only [map_fltDenominator, map_neg, map_div₀, map_mul] at hden
    change fltDenominator (U : (Matrix (Fin 2) (Fin 2) ℤ)) (-B.beta) = _ at hden
    rw [hden]
    exact div_pos B'.scale_pos.1 (mul_pos hα B.scale_pos.1)
private theorem reflectedPeriod_flt (h : B.IsPeriod ε) {A₀ : SL(2, ℤ)}
    (hA₀pair : IsPairMap (A₀ : (Matrix (Fin 2) (Fin 2) ℤ)) (-B.tau) ε (-B.tau)) :
    flt (A₀ : (Matrix (Fin 2) (Fin 2) ℤ)) (-B.beta) = -B.beta ∧
      0 < fltDenominator (A₀ : (Matrix (Fin 2) (Fin 2) ℤ)) (-B.beta) := by
  constructor
  · have hf := congrArg (realEmbeddingAt K F.place) (hA₀pair.flt_eq h.ne_zero)
    simpa only [PseudolatticeBasis.beta, map_flt, map_neg] using hf
  · have hden := congrArg (realEmbeddingAt K F.place) hA₀pair.denominator_eq
    simp only [map_fltDenominator, map_neg] at hden
    change fltDenominator (A₀ : (Matrix (Fin 2) (Fin 2) ℤ)) (-B.beta) = _ at hden
    rw [hden]
    exact zero_lt_one.trans h.one_lt
private theorem cocycle_mixedSign (h : B.IsPeriod ε) {α : K}
    (hα : 0 < realEmbeddingAt K F.place α) {B' : PseudolatticeBasis F}
    (h' : B'.IsPeriod ε) {U A₀ : SL(2, ℤ)}
    (hU : IsPairMap (U : (Matrix (Fin 2) (Fin 2) ℤ)) (-B.tau)
      (B'.scale / (α * B.scale)) B'.tau)
    (hA₀pair : IsPairMap (A₀ : (Matrix (Fin 2) (Fin 2) ℤ)) (-B.tau) ε (-B.tau))
    (hRcomm : (A₀ : (Matrix (Fin 2) (Fin 2) ℤ)) * reflectionMatrix = reflectionMatrix * (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)))
    {x : K}
    (hxneg : (ε - 1) * (-x) ∈ B.submodule)
    (hr : ¬ IsIntegralIndex (B.characteristic (-x)))
    (hchar : B'.characteristic (α * x) = ratVecAction (U : (Matrix (Fin 2) (Fin 2) ℤ))
      (ratVecAction reflectionMatrix (B.characteristic (-x))))
    (hmat : h'.matrix = U * A₀ * U⁻¹) :
    sfModularCocycleReal' (B'.characteristic (α * x)) h'.matrix B'.beta =
      starRingEnd ℂ (sfModularCocycleReal' (B.characteristic (-x)) h.matrix B.beta) := by
  have hA : h.matrix ∈ gammaSubgroup (B.characteristic (-x)) :=
    (h.mem_gammaSubgroup_characteristic_iff (-x)).mpr hxneg
  have hA₀ : A₀ ∈ gammaSubgroup
      (ratVecAction reflectionMatrix (B.characteristic (-x))) :=
    mem_gammaSubgroup_ratVecAction_of_mul_eq hA hRcomm
  have hr₀ : ¬ IsIntegralIndex
      (ratVecAction reflectionMatrix (B.characteristic (-x))) := by
    intro hi
    exact hr ((isIntegralIndex_ratVecAction_iff_of_det
      (Or.inr det_reflectionMatrix) _).mp hi)
  obtain ⟨hβ, hjU⟩ := mixedSign_basis_flt B B' hα hU
  have hjA : 0 < fltDenominator (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta := by
    rw [h.fltDenominator_matrix]
    exact zero_lt_one.trans h.one_lt
  obtain ⟨hfix₀, hjA₀⟩ := reflectedPeriod_flt h hA₀pair
  have hA' : h'.matrix ∈ gammaSubgroup (B'.characteristic (α * x)) := by
    rw [hmat, hchar]
    exact mul_mul_inv_mem_gammaSubgroup_ratVecAction hA₀ U
  have htrans := sfModularCocycleRealTotal_mul_mul_inv hA₀ U B.beta_irrational.neg
    hr₀ hfix₀ hjA₀ hjU
  have href := sfModularCocycleRealTotal_conj_of_det_neg_one
    det_reflectionMatrix hA hA₀ hRcomm B.beta_irrational hr h.flt_matrix hjA
    (by rw [fltDenominator_reflectionMatrix]; exact zero_lt_one)
  rw [sfModularCocycleReal'_of_mem hA', sfModularCocycleReal'_of_mem hA]
  simpa only [hchar, hmat, hβ] using
    htrans.trans (by simpa only [flt_reflectionMatrix] using href)
theorem pseudolatticeDilog_smul_of_pos_of_neg (h : B.IsPeriod ε) {α : K}
    (hα : 0 < realEmbeddingAt K F.place α) (hα' : realEmbeddingAt K F.otherPlace α < 0)
    {B' : PseudolatticeBasis F} (hI : ∀ y, y ∈ B'.submodule ↔ ∃ z ∈ B.submodule, y = α * z)
    (h' : B'.IsPeriod ε) {x : K} (hx : (ε - 1) * x ∈ B.submodule) :
    pseudolatticeDilog h' (α * x) = starRingEnd ℂ (pseudolatticeDilog h (-x)) := by
  have hα0 : α ≠ 0 := by
    intro he
    simp [he] at hα
  by_cases hx0 : x ∈ B.submodule
  · have hy0 : α * x ∈ B'.submodule := (hI _).mpr ⟨x, hx0, rfl⟩
    have hneg : -x ∈ B.submodule := B.submodule.neg_mem hx0
    rw [pseudolatticeDilog_of_mem h' hy0, pseudolatticeDilog_of_mem h hneg]
    simp
  · obtain ⟨U, hU⟩ := exists_mixedSignPairMap B hα hα' hI
    obtain ⟨A₀, hA₀pair, hRcomm⟩ := exists_reflectedPeriodMatrix h
    have hxneg : (ε - 1) * (-x) ∈ B.submodule := by
      simpa only [mul_neg] using B.submodule.neg_mem hx
    have hx0neg : -x ∉ B.submodule := by simpa using hx0
    have hr : ¬ IsIntegralIndex (B.characteristic (-x)) := by
      intro hi
      exact hx0neg ((B.isIntegralIndex_characteristic_iff (-x)).mp hi)
    have hchar : B'.characteristic (α * x) = ratVecAction (U : (Matrix (Fin 2) (Fin 2) ℤ))
        (ratVecAction reflectionMatrix (B.characteristic (-x))) :=
      mixedSign_characteristic B B' hα0 hU x
    have hr' : ¬ IsIntegralIndex (B'.characteristic (α * x)) := by
      rw [hchar, isIntegralIndex_ratVecAction_iff]
      intro hi
      exact hr ((isIntegralIndex_ratVecAction_iff_of_det
        (Or.inr det_reflectionMatrix) _).mp hi)
    have hmat : h'.matrix = U * A₀ * U⁻¹ :=
      mixedSign_matrix_congr h' hU hA₀pair
    have hC := cocycle_mixedSign h hα h' hU hA₀pair hRcomm hxneg hr hchar hmat
    have hη : etaMultiplier h'.matrix = starRingEnd ℂ (etaMultiplier h.matrix) := by
      rw [hmat, etaMultiplier_conj,
        etaMultiplier_eq_inv_of_mul_reflectionMatrix hRcomm,
        starRingEnd_etaMultiplier]
    rw [pseudolatticeDilog, finiteDilogValue_of_not_isIntegralIndex h'.matrix B'.beta hr',
      hη, hC]
    rw [pseudolatticeDilog, finiteDilogValue_of_not_isIntegralIndex h.matrix B.beta hr]
    rw [map_div₀]
theorem pseudolatticeDilog_smul_of_pos_of_neg_eq_inv (h : B.IsPeriod ε) {α : K}
    (hα : 0 < realEmbeddingAt K F.place α) (hα' : realEmbeddingAt K F.otherPlace α < 0)
    {B' : PseudolatticeBasis F} (hI : ∀ y, y ∈ B'.submodule ↔ ∃ z ∈ B.submodule, y = α * z)
    (h' : B'.IsPeriod ε) {x : K} (hx : (ε - 1) * x ∈ B.submodule) (hx0 : x ∉ B.submodule) :
    pseudolatticeDilog h' (α * x) = (pseudolatticeDilog h x)⁻¹ := by
  have hxneg : (ε - 1) * (-x) ∈ B.submodule := by
    simpa only [mul_neg] using B.submodule.neg_mem hx
  have hA : h.matrix ∈ gammaSubgroup (B.characteristic x) :=
    (h.mem_gammaSubgroup_characteristic_iff x).mpr hx
  have hgauss : pseudolatticeGaussian h (-x) = pseudolatticeGaussian h x := by
    simp only [pseudolatticeGaussian, B.characteristic_neg, thetaCharacter_neg h.matrix hA]
  have hrefl := pseudolatticeDilog_mul_neg h hx hx0
  have hG : pseudolatticeGaussian h x ≠ 0 :=
    thetaCharacter_ne_zero _ _
  rw [pseudolatticeDilog_smul_of_pos_of_neg h hα hα' hI h' hx,
    pseudolatticeDilog_conj h hxneg, hgauss]
  apply eq_inv_of_mul_eq_one_left
  calc
    (pseudolatticeGaussian h x * pseudolatticeDilog h (-x)) *
        pseudolatticeDilog h x =
        pseudolatticeGaussian h x *
          (pseudolatticeDilog h x * pseudolatticeDilog h (-x)) := by ring
    _ = pseudolatticeGaussian h x * (pseudolatticeGaussian h x)⁻¹ := by rw [hrefl]
    _ = 1 := mul_inv_cancel₀ hG
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
theorem wordSigmaSVisits_letterWord {bs : List ℤ} (hne : bs ≠ [])
    (hbs : ∀ b ∈ bs.tail, 2 ≤ b) :
    ∀ w ∈ bs.tail.tails, WordSigmaSVisits (letterWord bs) (letterWord w) := by
  induction bs with
  | nil => exact (hne rfl).elim
  | cons a bs ih =>
      intro w hw
      simp only [List.tail_cons] at hw hbs
      have hstep : WordSigmaSVisits (letterWord (a :: bs)) (letterWord bs) := by
        have hz := (letterWord_lowerLeft_pos a hbs).ne'
        simpa only [hjStep_letterWord_cons a hbs] using WordSigmaSVisits.base hz
      cases bs with
      | nil =>
          have hweq : w = [] := by simpa [List.tails] using hw
          subst w
          exact hstep
      | cons b cs =>
          rw [List.tails_cons] at hw
          rcases List.mem_cons.mp hw with hw | hw
          · subst w
            exact hstep
          · have htail : ∀ x ∈ (b :: cs).tail, 2 ≤ x :=
              fun x hx => hbs x (List.mem_cons_of_mem _ hx)
            exact hstep.trans (ih (by simp) htail w hw)
theorem flt_letterWord_pos_of_mem_tails {bs : List ℤ} (hne : bs ≠ [])
    (hbs : ∀ b ∈ bs.tail, 2 ≤ b) {τ : ℝ} (hτ : Irrational τ)
    (hjac : 0 < fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    ∀ w ∈ bs.tail.tails, 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  intro w hw
  exact (WordSigmaSVisits.period_pos τ hτ (letterWord_lowerLeft_nonneg hbs) hjac
    (wordSigmaSVisits_letterWord hne hbs w hw)).1
theorem wordSigmaS_letterWord_cons (z τ : ℝ) (a : ℤ) {bs : List ℤ} (hbs : ∀ b ∈ bs, 2 ≤ b)
    (h0 : 0 ≤ letterWord (a :: bs) 1 0) (h0' : 0 ≤ letterWord bs 1 0) :
    wordSigmaS z τ (letterWord (a :: bs)) h0 =
      sigmaSHonest (z / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
        wordSigmaS z τ (letterWord bs) h0' := by
  exact wordSigmaS_step z τ h0 (letterWord_lowerLeft_pos a hbs).ne'
    (congrArg Prod.snd (hjStep_letterWord_cons a hbs)) h0'
private lemma faddeevWord_zeroIndex_of_factors (bs : List ℤ) (hne : bs ≠ [])
    (hbs : ∀ b ∈ bs.tail, 2 ≤ b) {z τ : ℝ}
    (hfactors : ∀ w ∈ bs.tail.tails,
      faddeevS ((z : ℂ) / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))
        (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)) =
        (sigmaSHonest (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ))⁻¹)
    (h0 : 0 ≤ letterWord bs 1 0) :
    faddeevWord bs 0 0 z τ = (wordSigmaS z τ (letterWord bs) h0)⁻¹ := by
  induction bs with
  | nil => exact (hne rfl).elim
  | cons a bs ih =>
      cases bs with
      | nil =>
          have hS := hfactors [] (by simp [List.tails])
          have h0' : 0 ≤ letterWord [] 1 0 := by simp [letterWord_nil]
          have hword : wordSigmaS z τ (letterWord [a]) h0 = sigmaSHonest z τ := by
            rw [wordSigmaS_letterWord_cons z τ a (by simp) h0 h0',
              wordSigmaS_of_lowerLeft_eq_zero z τ (letterWord []) h0'
                (by simp [letterWord_nil])]
            simp [letterWord_nil, flt_one, fltDenominator_one]
          rw [hword]
          simpa [faddeevWord_singleton, letterWord_nil, flt_one, fltDenominator_one]
            using hS
      | cons b cs =>
          have hbs' : ∀ x ∈ (b :: cs).tail, 2 ≤ x :=
            fun x hx => hbs x (by simp only [List.tail_cons]; exact List.mem_cons_of_mem _ hx)
          have h0' : 0 ≤ letterWord (b :: cs) 1 0 := letterWord_lowerLeft_nonneg hbs'
          have hS := hfactors (b :: cs) (by simp [List.tails])
          have hfactor' : ∀ w ∈ (b :: cs).tail.tails,
              faddeevS ((z : ℂ) / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))
                (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)) =
                (sigmaSHonest (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
                  (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ))⁻¹ :=
            forall_tail_tails_of_cons a (b :: cs) hfactors
          rw [faddeevWord_cons_cons,
            wordSigmaS_letterWord_cons z τ a (by
              intro x hx
              exact hbs x (by simpa using hx)) h0 h0',
            Int.cast_zero, sub_zero, hS, ih (by simp) hbs' hfactor' h0']
          simp only [mul_inv_rev]
          ring
private lemma faddeevWord_zeroIndex_eq_inv_wordSigmaS (bs : List ℤ) (hne : bs ≠ [])
    (hbs : ∀ b ∈ bs.tail, 2 ≤ b) {z τ : ℝ}
    (hpos : ∀ w ∈ bs.tail.tails, 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hlat : ∀ w ∈ bs.tail.tails, SigmaSLatticeFree (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ))
    (h0 : 0 ≤ letterWord bs 1 0) :
    faddeevWord bs 0 0 z τ = (wordSigmaS z τ (letterWord bs) h0)⁻¹ := by
  apply faddeevWord_zeroIndex_of_factors bs hne hbs (h0 := h0)
  intro w hw
  simpa only [Complex.ofReal_div, ofReal_flt, ofReal_fltDenominator] using
    (faddeevS_eq_inv_sigmaSHonest
      (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (hpos w hw) (hlat w hw))
private lemma faddeevS_sub_int (w ν : ℝ) (n : ℤ) (hν : 0 < ν)
    (hlat : SigmaSLatticeFree ν w) :
    faddeevS ((w : ℂ) - n) ν =
      qPochhammerFin n ((w : ℂ) / (ν : ℂ)) (-1 / (ν : ℂ)) * faddeevS w ν := by
  have hlat' : SigmaSLatticeFree ν (w - n) := by
    simpa [sub_eq_add_neg] using hlat.add 0 (-n)
  have hF := faddeevS_eq_inv_sigmaSHonest w ν hν hlat
  have hF' := faddeevS_eq_inv_sigmaSHonest (w - n) ν hν hlat'
  have hq : qPochhammerFin n ((w : ℂ) / (ν : ℂ)) (-1 / (ν : ℂ)) ≠ 0 :=
    qPochhammerFin_ne_zero_of_forall_factor_ne_zero _ _ _
      (one_sub_exp_dual_ne_zero hν hlat)
  have hshift : sigmaSHonest (w - n) ν *
      qPochhammerFin n ((w : ℂ) / (ν : ℂ)) (-1 / (ν : ℂ)) =
        sigmaSHonest w ν := by
    simpa [qPochhammerFin, sub_eq_add_neg] using
      (sigmaSHonest_lattice_shift w ν 0 (-n) hν hlat)
  calc
    faddeevS ((w : ℂ) - n) ν = (sigmaSHonest (w - n) ν)⁻¹ := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_intCast] using hF'
    _ = qPochhammerFin n ((w : ℂ) / (ν : ℂ)) (-1 / (ν : ℂ)) *
          (sigmaSHonest w ν)⁻¹ := by
      rw [← hshift, mul_inv_rev]
      simp [hq]
    _ = _ := by rw [hF]
private lemma qPochhammerFin_letterWord_period (a : ℤ) (bs : List ℤ)
    (n : ℤ) (z τ : ℝ)
    (hν : 0 < flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    qPochhammerFin n
        (((z / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) /
          (flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ))
        (-1 / (flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ)) =
      qPochhammerFin n
        ((z : ℂ) / (fltDenominator (letterWord (a :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ))
        (flt (letterWord (a :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ) := by
  let ν := flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let J := fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  change 0 < ν at hν
  have hJ : J ≠ 0 := by
    intro hz
    have hflt : ν = ((letterWord bs 0 0 : ℝ) * τ + (letterWord bs 0 1 : ℝ)) / J := rfl
    rw [hflt, hz] at hν
    simp at hν
  have hνC : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hJC : (J : ℂ) ≠ 0 := by exact_mod_cast hJ
  have hper := flt_letterWord_cons a bs hJ hν.ne'
  have hjac := fltDenominator_letterWord_cons a bs hJ
  have hperC : (flt (letterWord (a :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ) =
      (a : ℂ) - 1 / (ν : ℂ) := by
    rw [← ofReal_flt]
    exact_mod_cast hper
  have hjacC : (fltDenominator (letterWord (a :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ) =
      (ν : ℂ) * (J : ℂ) := by
    rw [← ofReal_fltDenominator]
    exact_mod_cast hjac
  have harg : (((z / J : ℝ) : ℂ) / (ν : ℂ)) =
      (z : ℂ) / (fltDenominator (letterWord (a :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ) := by
    rw [Complex.ofReal_div, hjacC]
    field_simp
  have hperiod : (-1 / (ν : ℂ)) =
      (flt (letterWord (a :: bs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ) + ((-a : ℤ) : ℂ) := by
    rw [hperC]
    push_cast
    ring
  simp only [← ofReal_flt, ← ofReal_fltDenominator] at harg hperiod ⊢
  rw [harg, hperiod]
  exact qPochhammerFin_tau_add_intCast n _ _ (-a)
private lemma faddeevWord_outer_index (bs : List ℤ) (hne : bs ≠ []) (n : ℤ)
    {z τ : ℝ}
    (hpos : ∀ w ∈ bs.tail.tails, 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hlat : ∀ w ∈ bs.tail.tails, SigmaSLatticeFree (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) :
    faddeevWord bs 0 n z τ =
      qPochhammerFin n ((z : ℂ) /
        (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ))
        (flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ) *
        faddeevWord bs 0 0 z τ := by
  cases bs with
  | nil => exact (hne rfl).elim
  | cons a bs =>
      cases bs with
      | nil =>
          have hν : 0 < flt (letterWord [] : (Matrix (Fin 2) (Fin 2) ℤ)) τ :=
            hpos [] (by simp [List.tails])
          have hlat0 : SigmaSLatticeFree
              (flt (letterWord [] : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
              (z / fltDenominator (letterWord [] : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :=
            hlat [] (by simp [List.tails])
          have hshift := faddeevS_sub_int z τ n
            (by simpa [letterWord_nil, flt_one] using hν)
            (by simpa [letterWord_nil, flt_one, fltDenominator_one] using hlat0)
          have hq := qPochhammerFin_letterWord_period a [] n z τ hν
          rw [faddeevWord_singleton, faddeevWord_singleton]
          simp only [Int.cast_zero, zero_mul, add_zero, sub_zero]
          rw [hshift]
          simpa [letterWord_nil, flt_one, fltDenominator_one] using
            congrArg (fun q : ℂ => q * faddeevS z τ) hq
      | cons b cs =>
          let w := z / fltDenominator (letterWord (b :: cs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ
          let ν := flt (letterWord (b :: cs) : (Matrix (Fin 2) (Fin 2) ℤ)) τ
          have hν : 0 < ν := hpos (b :: cs) (by simp [List.tails])
          have hlat0 : SigmaSLatticeFree ν w :=
            hlat (b :: cs) (by simp [List.tails])
          have hshift := faddeevS_sub_int w ν n hν hlat0
          have hq := qPochhammerFin_letterWord_period a (b :: cs) n z τ hν
          rw [faddeevWord_cons_cons, faddeevWord_cons_cons]
          simp only [Int.cast_zero, sub_zero]
          dsimp [w, ν] at hshift
          simp only [Complex.ofReal_div] at hshift
          simp only [← ofReal_flt, ← ofReal_fltDenominator] at hshift hq ⊢
          simp only [Complex.ofReal_div] at hq
          rw [hshift, hq]
          ring
theorem faddeevWord_ofReal_eq_inv_wordSigmaS (bs : List ℤ) (hne : bs ≠ [])
    (hbs : ∀ b ∈ bs.tail, 2 ≤ b) (n : ℤ) {z τ : ℝ}
    (hpos : ∀ w ∈ bs.tail.tails, 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hlat : ∀ w ∈ bs.tail.tails, SigmaSLatticeFree (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (z / fltDenominator (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ))
    (h0 : 0 ≤ letterWord bs 1 0) :
    faddeevWord bs 0 n z τ =
      (wordSigmaS z τ (letterWord bs) h0 /
        qPochhammerFin n ((z : ℂ) / (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ))
          (flt (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ))⁻¹ := by
  rw [faddeevWord_outer_index bs hne n hpos hlat,
    faddeevWord_zeroIndex_eq_inv_wordSigmaS bs hne hbs hpos hlat h0]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
theorem faddeevWord_zero_eq_inv_wordSigmaS (bs : List ℤ) (hne : bs ≠ [])
    (hbs : ∀ b ∈ bs.tail, 2 ≤ b) {τ : ℝ}
    (hpos : ∀ w ∈ bs.tail.tails, 0 < flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (h0 : 0 ≤ letterWord bs 1 0) :
    faddeevWord bs 0 0 0 τ = (wordSigmaS 0 τ (letterWord bs) h0)⁻¹ := by
  apply faddeevWord_zeroIndex_of_factors bs hne hbs (h0 := h0)
  intro w hw
  have hν := hpos w hw
  have hS := faddeevS_eq_inv_sigmaSBase 0
    (flt (letterWord w : (Matrix (Fin 2) (Fin 2) ℤ)) τ) hν (by norm_num) hν
  simpa only [zero_div, Complex.ofReal_zero, ofReal_flt, sigmaSHonest_zero] using hS
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
private def PseudolatticeBasis.IsPeriod.periodForm {F : RealQuadraticFieldData K}
    {B : PseudolatticeBasis F} {ε : K} (h : B.IsPeriod ε) : BinaryQF :=
  ⟨(h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0,
    (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 - (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0,
    -(h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 0 1⟩
private theorem PseudolatticeBasis.IsPeriod.periodForm_disc {F : RealQuadraticFieldData K}
    {B : PseudolatticeBasis F} {ε : K} (h : B.IsPeriod ε) :
    h.periodForm.disc =
      ((h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 + (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1) ^ 2 - 4 := by
  have hdet := Matrix.SpecialLinearGroup.det_coe h.matrix
  rw [Matrix.det_fin_two] at hdet
  rw [BinaryQF.disc_eq_coefficients]
  dsimp [periodForm]
  nlinarith
private theorem PseudolatticeBasis.IsPeriod.periodForm_roots {F : RealQuadraticFieldData K}
    {B : PseudolatticeBasis F} {ε : K} (h : B.IsPeriod ε) :
    h.periodForm.rootPlus = B.beta ∧
      h.periodForm.rootMinus = realEmbeddingAt K F.otherPlace B.tau := by
  let e := realEmbeddingAt K F.place ε
  let c := ((h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0 : ℝ)
  let a := ((h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 : ℝ)
  let d := ((h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℝ)
  have he : 1 < e := h.one_lt
  have he0 : e ≠ 0 := ne_of_gt (zero_lt_one.trans he)
  have hc : 0 < c := by
    change (0 : ℝ) < ((h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0 : ℝ)
    exact_mod_cast h.lowerLeft_pos
  have htr : a + d = e + e⁻¹ := by
    simpa [a, d, e, h.fltDenominator_matrix] using h.isAttractiveFixedPoint.trace_eq
  have hd1 : c * B.beta + d = e := by
    simpa [c, d, e, fltDenominator] using h.fltDenominator_matrix
  have hd2 : c * realEmbeddingAt K F.otherPlace B.tau + d = e⁻¹ := by
    have hden := congrArg (realEmbeddingAt K F.otherPlace)
      h.isPairMap_matrix.denominator_eq
    simpa [c, d, e, map_fltDenominator, fltDenominator, h.other_eq_inv] using hden
  have hdisc : (h.periodForm.disc : ℝ) = (e - e⁻¹) ^ 2 := by
    have hdisc0 : (h.periodForm.disc : ℝ) = (a + d) ^ 2 - 4 := by
      change (h.periodForm.disc : ℝ) =
        (((h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 : ℝ) +
          ((h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℝ)) ^ 2 - 4
      exact_mod_cast h.periodForm_disc
    rw [hdisc0, htr]
    nlinarith [mul_inv_cancel₀ he0]
  have hnonneg : 0 ≤ e - e⁻¹ := by
    have hi : e⁻¹ < 1 := (inv_lt_one₀ (zero_lt_one.trans he)).mpr he
    linarith
  have hsqrt : Real.sqrt (h.periodForm.disc : ℝ) = e - e⁻¹ := by
    rw [hdisc, Real.sqrt_sq hnonneg]
  constructor
  · rw [BinaryQF.rootPlus, hsqrt]
    simp only [periodForm, Int.cast_sub]
    change (-((d - a : ℝ)) + (e - e⁻¹)) / (2 * c) = B.beta
    apply (div_eq_iff (by positivity : (2 * c) ≠ 0)).2
    nlinarith [htr, hd1]
  · rw [BinaryQF.rootMinus, hsqrt]
    simp only [periodForm, Int.cast_sub]
    change (-((d - a : ℝ)) - (e - e⁻¹)) / (2 * c) =
      realEmbeddingAt K F.otherPlace B.tau
    apply (div_eq_iff (by positivity : (2 * c) ≠ 0)).2
    nlinarith [htr, hd2]
private theorem PseudolatticeBasis.IsPeriod.periodForm_reduced {F : RealQuadraticFieldData K}
    {B : PseudolatticeBasis F} {ε : K} (h : B.IsPeriod ε)
    (hplace : 1 < B.beta)
    (hother : realEmbeddingAt K F.otherPlace B.tau ∈ Set.Ioo 0 1) :
    h.periodForm.IsHJReduced := by
  apply (BinaryQF.isHJReduced_iff_roots h.lowerLeft_pos).2
  rw [h.periodForm_roots.1, h.periodForm_roots.2]
  exact ⟨hother.1, hother.2, hplace⟩
private theorem PseudolatticeBasis.IsPeriod.periodForm_disc_eq {F : RealQuadraticFieldData K}
    {B B' : PseudolatticeBasis F} {ε : K} (h : B.IsPeriod ε) (h' : B'.IsPeriod ε) :
    h.periodForm.disc = h'.periodForm.disc := by
  have ht := h.isAttractiveFixedPoint.trace_eq
  have ht' := h'.isAttractiveFixedPoint.trace_eq
  rw [h.fltDenominator_matrix] at ht
  rw [h'.fltDenominator_matrix] at ht'
  have htr : ((h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 + (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 : ℤ) =
      (h'.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 + (h'.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) 1 1 := by
    exact_mod_cast ht.trans ht'.symm
  rw [h.periodForm_disc, h'.periodForm_disc, htr]
private theorem PseudolatticeBasis.IsPeriod.flt {F : RealQuadraticFieldData K}
    {B B₀ : PseudolatticeBasis F} {ε : K} (h : B.IsPeriod ε) (R : SL(2, ℤ))
    (hj : fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau ≠ 0)
    (hτ : B₀.tau = flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau) : B₀.IsPeriod ε := by
  let j := fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau
  let τ₀ := SIC.flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau
  have hmul : ∀ x : K, x ∈ Submodule.span ℤ {B.tau, 1} →
      ε * x ∈ Submodule.span ℤ {B.tau, 1} := by
    intro x hx
    obtain ⟨u, v, rfl⟩ := Submodule.mem_span_pair.mp hx
    simpa [zsmul_eq_mul, mul_add, mul_left_comm, mul_comm, mul_assoc] using
      ((Submodule.span ℤ ({B.tau, 1} : Set K)).add_mem
        ((Submodule.span ℤ ({B.tau, 1} : Set K)).smul_mem u h.mul_tau_mem)
        ((Submodule.span ℤ ({B.tau, 1} : Set K)).smul_mem v h.mem))
  have hjtau : j * τ₀ ∈ Submodule.span ℤ {B.tau, 1} :=
    (mem_span_pair_flt_iff R hj τ₀).mp
      (Submodule.subset_span (by simp [τ₀]))
  have hjone : j ∈ Submodule.span ℤ {B.tau, 1} := by
    simpa only [mul_one] using
      (mem_span_pair_flt_iff R hj (1 : K)).mp
        (Submodule.subset_span (by simp))
  refine ⟨?_, ?_, h.norm_one, h.one_lt⟩
  · rw [hτ]
    apply (mem_span_pair_flt_iff R hj (ε * τ₀)).mpr
    simpa only [mul_left_comm, mul_assoc] using hmul (j * τ₀) hjtau
  · rw [hτ]
    apply (mem_span_pair_flt_iff R hj ε).mpr
    simpa only [mul_comm] using hmul j hjone
private theorem PseudolatticeBasis.submodule_flt {F : RealQuadraticFieldData K}
    (B : PseudolatticeBasis F) (R : SL(2, ℤ))
    (hj : fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau ≠ 0) (y : K) :
    y ∈ B.submodule ↔
      ∃ z ∈ Submodule.span ℤ {flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau, 1},
        y = (B.scale * fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau) * z := by
  let j := fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau
  let α := B.scale * j
  have hα : α ≠ 0 := mul_ne_zero B.scale_ne_zero hj
  constructor
  · intro hy
    have hynorm : y / B.scale ∈ Submodule.span ℤ {B.tau, 1} := by
      have hm := (mul_mem_span_pair_iff B.scale_ne_zero B.tau (y / B.scale)).mp
      apply hm
      rw [mul_div_cancel₀ y B.scale_ne_zero]
      exact hy
    let z := y / α
    refine ⟨z, ?_, ?_⟩
    · apply (mem_span_pair_flt_iff R hj z).mpr
      have hz : j * z = y / B.scale := by
        dsimp [z, α]
        field_simp [hj, B.scale_ne_zero]
        exact mul_div_cancel_left₀ y hj
      rw [hz]
      exact hynorm
    · exact (mul_div_cancel₀ y hα).symm
  · rintro ⟨z, hz, rfl⟩
    have hznorm : j * z ∈ Submodule.span ℤ {B.tau, 1} :=
      (mem_span_pair_flt_iff R hj z).mp hz
    have hscaled := (mul_mem_span_pair_iff B.scale_ne_zero B.tau (j * z)).mpr hznorm
    convert hscaled using 1
    · simp only [PseudolatticeBasis.submodule]
    · ring
private theorem PseudolatticeBasis.exists_reduced_homothety
    (F : RealQuadraticFieldData K) {ε : K} (B : PseudolatticeBasis F) (h : B.IsPeriod ε) :
    ∃ B₀ : PseudolatticeBasis F, B₀.IsPeriod ε ∧ B₀.scale = 1 ∧
      1 < B₀.beta ∧ realEmbeddingAt K F.otherPlace B₀.tau ∈ Set.Ioo 0 1 ∧
        ∃ α : K, 0 < realEmbeddingAt K F.place α ∧
          ∀ y, y ∈ B.submodule ↔ ∃ z ∈ B₀.submodule, y = α * z := by
  obtain ⟨R, hplace, hother, hjreal⟩ := F.exists_flt_reduced B.other_lt.ne
  let τ₀ := flt (R : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau
  let j := fltDenominator (R : (Matrix (Fin 2) (Fin 2) ℤ)) B.tau
  have hjpos : 0 < realEmbeddingAt K F.place j := by
    simpa only [j, map_fltDenominator, PseudolatticeBasis.beta] using hjreal
  have hj : j ≠ 0 := by
    intro hz
    have := hjpos
    simp [hz] at this
  let B₀ : PseudolatticeBasis F :=
    ⟨τ₀, 1, lt_trans hother.2 hplace, ⟨by simp, by simp⟩⟩
  have h₀ : B₀.IsPeriod ε := h.flt R hj rfl
  let α := B.scale * j
  have hαpos : 0 < realEmbeddingAt K F.place α := by
    change 0 < realEmbeddingAt K F.place (B.scale * j)
    rw [map_mul]
    exact mul_pos B.scale_pos.1 hjpos
  refine ⟨B₀, h₀, rfl, hplace, hother, α, hαpos, ?_⟩
  intro y
  simpa only [B₀, PseudolatticeBasis.submodule, one_mul, α, j, τ₀] using
    B.submodule_flt R hj y
private theorem PseudolatticeBasis.periodForm_injective {F : RealQuadraticFieldData K}
    {B B' : PseudolatticeBasis F} {ε : K} (h : B.IsPeriod ε) (h' : B'.IsPeriod ε)
    (hs : B.scale = 1) (hs' : B'.scale = 1) (hQ : h.periodForm = h'.periodForm) :
    B = B' := by
  have hβ : B.beta = B'.beta := by
    rw [← h.periodForm_roots.1, ← h'.periodForm_roots.1, hQ]
  have hτ : B.tau = B'.tau := (realEmbeddingAt K F.place).injective hβ
  have hscale : B.scale = B'.scale := hs.trans hs'.symm
  cases B
  cases B'
  cases hτ
  cases hscale
  rfl
private theorem PseudolatticeBasis.finite_reduced_bases
    (F : RealQuadraticFieldData K) (ε : K) :
    {B : PseudolatticeBasis F | B.IsPeriod ε ∧ B.scale = 1 ∧
      1 < B.beta ∧ realEmbeddingAt K F.otherPlace B.tau ∈ Set.Ioo 0 1}.Finite := by
  classical
  let S : Set (PseudolatticeBasis F) :=
    {B | B.IsPeriod ε ∧ B.scale = 1 ∧
      1 < B.beta ∧ realEmbeddingAt K F.otherPlace B.tau ∈ Set.Ioo 0 1}
  change S.Finite
  by_cases hS : ∃ B : PseudolatticeBasis F, B ∈ S
  · obtain ⟨B₀, hB₀⟩ := hS
    have hfinQ := BinaryQF.finite_setOf_isHJReduced (hB₀.1.periodForm.disc)
    let f : S → {Q : BinaryQF | Q.disc = hB₀.1.periodForm.disc ∧ Q.IsHJReduced} :=
      fun B => ⟨B.property.1.periodForm,
        ⟨B.property.1.periodForm_disc_eq hB₀.1,
          B.property.1.periodForm_reduced B.property.2.2.1 B.property.2.2.2⟩⟩
    apply Set.finite_coe_iff.mp
    apply @Finite.of_injective S _ (Set.finite_coe_iff.mpr hfinQ) f
    rintro ⟨B, hB⟩ ⟨B', hB'⟩ heq
    exact Subtype.ext (PseudolatticeBasis.periodForm_injective hB.1 hB'.1 hB.2.1 hB'.2.1
      (congrArg Subtype.val heq))
  · have hempty : S = ∅ := by
      ext B
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hB
      exact hS ⟨B, hB⟩
    simpa only [hempty] using Set.finite_empty
theorem PseudolatticeBasis.exists_finite_homothety (F : RealQuadraticFieldData K) (ε : K) :
    ∃ S : Set (PseudolatticeBasis F), S.Finite ∧ (∀ B₀ ∈ S, B₀.IsPeriod ε) ∧
      ∀ B : PseudolatticeBasis F, B.IsPeriod ε → ∃ B₀ ∈ S, ∃ α : K,
        0 < realEmbeddingAt K F.place α ∧
          ∀ y, y ∈ B.submodule ↔ ∃ z ∈ B₀.submodule, y = α * z := by
  let S : Set (PseudolatticeBasis F) :=
    {B | B.IsPeriod ε ∧ B.scale = 1 ∧
      1 < B.beta ∧ realEmbeddingAt K F.otherPlace B.tau ∈ Set.Ioo 0 1}
  refine ⟨S, PseudolatticeBasis.finite_reduced_bases F ε, ?_, ?_⟩
  · intro B₀ hB₀
    exact hB₀.1
  · intro B h
    obtain ⟨B₀, h₀, hs, hplace, hother, α, hαpos, hiff⟩ :=
      PseudolatticeBasis.exists_reduced_homothety F B h
    exact ⟨B₀, ⟨h₀, hs, hplace, hother⟩, α, hαpos, hiff⟩
end SIC
end
end
