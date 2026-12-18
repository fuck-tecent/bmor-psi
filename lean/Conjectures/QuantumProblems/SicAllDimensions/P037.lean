import Conjectures.QuantumProblems.SicAllDimensions.P028
import Conjectures.QuantumProblems.SicAllDimensions.P036

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex
open scoped MatrixGroups
namespace SIC
structure IsLetterWordFixedPoint (bs : List ℤ) (τ : ℝ) : Prop where
  ne_nil : bs ≠ []
  two_le : ∀ b ∈ bs.tail, 2 ≤ b
  fixedPoint : IsAttractiveFixedPoint (letterWord bs) τ
theorem IsLetterWordFixedPoint.periodsPos {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) : FaddeevWordPeriodsPos bs τ := by
  intro w hw
  have hpos := WordSigmaSVisits.period_pos τ h.fixedPoint.irrational
    (letterWord_lowerLeft_nonneg h.two_le) h.fixedPoint.fltDenominator_pos
    (wordSigmaSVisits_letterWord h.ne_nil h.two_le w hw)
  exact ⟨hpos.2, hpos.1⟩
def fiveTermLatticeArgument (γ : SL(2, ℤ)) (τ : ℝ) (u₁ u₂ : ℤ) : ℝ :=
  ((u₁ : ℝ) * τ + u₂) / ((fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ - 1)
def fiveTermLatticeIndex (γ : SL(2, ℤ)) (u₁ u₂ : ℤ) : ℤ :=
  (1 - γ 1 1) * u₁ + γ 1 0 * u₂
abbrev fiveTermCharacteristicResidue (γ : SL(2, ℤ)) (u₁ u₂ : ℤ) :
    Fin 2 → ZMod (finiteDilogOrder γ) :=
  latticeCharacteristic γ (finiteDilogOrder γ) ![-u₂, u₁]
def fiveTermRationalCharacteristic (γ : SL(2, ℤ)) (u₁ u₂ : ℤ) : Fin 2 → ℚ :=
  latticeCharacteristicLift γ (finiteDilogOrder γ) ![-u₂, u₁]
private theorem fiveTermRationalCharacteristic_snd (γ : SL(2, ℤ)) (u₁ u₂ : ℤ) :
    fiveTermRationalCharacteristic γ u₁ u₂ 1 =
      (↑(-γ 1 0 * u₂ - (γ 0 0 - 1) * u₁) : ℚ) /
        (finiteDilogOrder γ : ℚ) := by
  simp [fiveTermRationalCharacteristic, latticeCharacteristicLift,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  ring
theorem fiveTermLatticeArgument_add (γ : SL(2, ℤ)) (τ : ℝ) (u₁ u₂ v₁ v₂ : ℤ) :
    fiveTermLatticeArgument γ τ (u₁ + v₁) (u₂ + v₂) =
      fiveTermLatticeArgument γ τ u₁ u₂ + fiveTermLatticeArgument γ τ v₁ v₂ := by
  unfold fiveTermLatticeArgument
  push_cast
  ring
theorem fiveTermLatticeIndex_add (γ : SL(2, ℤ)) (u₁ u₂ v₁ v₂ : ℤ) :
    fiveTermLatticeIndex γ (u₁ + v₁) (u₂ + v₂) =
      fiveTermLatticeIndex γ u₁ u₂ + fiveTermLatticeIndex γ v₁ v₂ := by
  unfold fiveTermLatticeIndex
  ring
theorem fiveTermCharacteristicResidue_add (γ : SL(2, ℤ)) (u₁ u₂ v₁ v₂ : ℤ) :
    fiveTermCharacteristicResidue γ (u₁ + v₁) (u₂ + v₂) =
      fiveTermCharacteristicResidue γ u₁ u₂ + fiveTermCharacteristicResidue γ v₁ v₂ := by
  funext i
  fin_cases i <;>
    simp [fiveTermCharacteristicResidue, latticeCharacteristic, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  all_goals ring
private theorem fiveTermResidue_liftData {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ : ℤ) :
    fiveTermCharacteristicResidue γ u₁ u₂ ∈ finiteDilogGroup γ ∧
      IsIntegralIndex
        (zmodCharacteristic (finiteDilogOrder γ) (fiveTermCharacteristicResidue γ u₁ u₂) -
          fiveTermRationalCharacteristic γ u₁ u₂) := by
  let _ : NeZero (finiteDilogOrder γ) := finiteDilogOrder_neZero h
  exact ⟨latticeCharacteristic_mem γ (finiteDilogOrder γ) ![-u₂, u₁]
      (det_sub_one_eq_neg_finiteDilogOrder h),
    isIntegralIndex_latticeCharacteristic_sub_lift γ (finiteDilogOrder γ) ![-u₂, u₁]⟩
theorem fiveTermCharacteristicResidue_mem {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ : ℤ) :
    fiveTermCharacteristicResidue γ u₁ u₂ ∈ finiteDilogGroup γ := by
  exact (fiveTermResidue_liftData h u₁ u₂).1
theorem exists_fiveTermCharacteristicResidue_eq {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) {x : Fin 2 → ZMod (finiteDilogOrder γ)}
    (hx : x ∈ finiteDilogGroup γ) :
    ∃ u₁ u₂ : ℤ, fiveTermCharacteristicResidue γ u₁ u₂ = x := by
  obtain ⟨k, hk⟩ := exists_latticeCharacteristic_eq_of_mem h hx
  refine ⟨k 1, -k 0, ?_⟩
  simpa only [fiveTermCharacteristicResidue, neg_neg,
    show ![k 0, k 1] = k by funext i; fin_cases i <;> simp] using hk
theorem fiveTermCharacteristicResidue_eq_zero_iff {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ : ℤ) :
    fiveTermCharacteristicResidue γ u₁ u₂ = 0 ↔
      ∃ s t : ℤ, u₁ = s * (γ 0 0 - 1) + t * γ 1 0 ∧ u₂ = s * γ 0 1 + t * (γ 1 1 - 1) := by
  let _ : NeZero (finiteDilogOrder γ) := finiteDilogOrder_neZero h
  exact (latticeCharacteristic_eq_zero_iff γ (finiteDilogOrder γ)
    (det_sub_one_eq_neg_finiteDilogOrder h) ![-u₂, u₁]).trans
      (sourcePair_mem_rowLattice_iff γ u₁ u₂)
theorem fiveTermLatticeIndex_firstRow {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) :
    fiveTermLatticeIndex γ (γ 0 0 - 1) (γ 0 1) = finiteDilogOrder γ := by
  have hdet : (γ : (Matrix (Fin 2) (Fin 2) ℤ)).det = 1 := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at hdet
  rw [fiveTermLatticeIndex, cast_finiteDilogOrder h]
  nlinarith
private theorem fiveTermLatticeIndex_secondRow (γ : SL(2, ℤ)) :
    fiveTermLatticeIndex γ (γ 1 0) (γ 1 1 - 1) = 0 := by
  simp only [fiveTermLatticeIndex]
  ring
theorem fiveTermLatticeIndex_rows {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (s t : ℤ) :
    fiveTermLatticeIndex γ (s * (γ 0 0 - 1) + t * γ 1 0)
      (s * γ 0 1 + t * (γ 1 1 - 1)) = s * finiteDilogOrder γ := by
  calc
    _ = s * fiveTermLatticeIndex γ (γ 0 0 - 1) (γ 0 1) +
        t * fiveTermLatticeIndex γ (γ 1 0) (γ 1 1 - 1) := by
          simp only [fiveTermLatticeIndex]
          ring
    _ = _ := by rw [fiveTermLatticeIndex_firstRow h, fiveTermLatticeIndex_secondRow]; ring
theorem fiveTermLatticeIndex_dvd_of_residue_zero {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ : ℤ)
    (hz : fiveTermCharacteristicResidue γ u₁ u₂ = 0) :
    (finiteDilogOrder γ : ℤ) ∣ fiveTermLatticeIndex γ u₁ u₂ := by
  obtain ⟨s, t, rfl, rfl⟩ :=
    (fiveTermCharacteristicResidue_eq_zero_iff h u₁ u₂).1 hz
  exact ⟨s, by simpa only [mul_comm] using fiveTermLatticeIndex_rows h s t⟩
theorem fiveTermLatticeArgument_div_sub_self {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ : ℤ) :
    fiveTermLatticeArgument γ τ u₁ u₂ / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ -
        fiveTermLatticeArgument γ τ u₁ u₂ = u₁ * τ + u₂ := by
  have hε : 1 < fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ := h.one_lt_fltDenominator
  have hε0 : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 := ne_of_gt (by linarith)
  have hden : (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ - 1 ≠ 0 := by
    have : (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ < 1 :=
      (inv_lt_one₀ (by linarith)).2 hε
    linarith
  unfold fiveTermLatticeArgument
  field_simp
  have : 1 - fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 := by linarith
  field_simp
theorem fiveTermLatticeArgument_exp_div {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ : ℤ) :
    Complex.exp (2 * Real.pi * I *
        ((fiveTermLatticeArgument γ τ u₁ u₂ : ℂ) /
          fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) =
      Complex.exp (2 * Real.pi * I *
        ((fiveTermLatticeArgument γ τ u₁ u₂ : ℂ) + u₁ * (τ : ℂ))) := by
  have hz := fiveTermLatticeArgument_div_sub_self h u₁ u₂
  have hzC : (fiveTermLatticeArgument γ τ u₁ u₂ : ℂ) /
        fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) -
      (fiveTermLatticeArgument γ τ u₁ u₂ : ℂ) =
        (u₁ : ℂ) * (τ : ℂ) + u₂ := by
    rw [← ofReal_fltDenominator]
    exact_mod_cast hz
  apply exp_two_pi_I_eq_of_sub_intCast _ _ u₂
  linear_combination hzC
theorem fiveTermLatticeArgument_eq {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ : ℤ) :
    fiveTermLatticeArgument γ τ u₁ u₂ =
      -(fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * ((u₁ : ℝ) * τ + u₂)) /
        (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) := by
  have hε : 1 < fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ := h.one_lt_fltDenominator
  have hε0 : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 := ne_of_gt (by linarith)
  have hε1 : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1 ≠ 0 := ne_of_gt (by linarith)
  have hinv : (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ - 1 =
      -(fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) /
        fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
    field_simp
    ring
  rw [fiveTermLatticeArgument, hinv]
  field_simp
private theorem fiveTermLatticeArgument_baseRate {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ : ℤ) :
    (γ 1 0 : ℝ) * fiveTermLatticeArgument γ τ u₁ u₂ /
        fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + u₁ =
      -(fiveTermLatticeIndex γ u₁ u₂ : ℝ) /
        (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) := by
  have hε : 1 < fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ := h.one_lt_fltDenominator
  have hε0 : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 := ne_of_gt (by linarith)
  have hε1 : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1 ≠ 0 := ne_of_gt (by linarith)
  have hlin : (γ 1 0 : ℝ) * τ + γ 1 1 =
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ := rfl
  rw [fiveTermLatticeArgument_eq h]
  simp only [fiveTermLatticeIndex]
  push_cast
  field_simp [hε0, hε1]
  linear_combination -(u₁ : ℝ) * hlin
theorem fiveTermUpperRate_latticeArgument {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ : ℤ) :
    fiveTermUpperRate γ (u₁ + 1) (fiveTermLatticeArgument γ τ u₁ u₂) τ =
      1 - fiveTermLatticeIndex γ u₁ u₂ / (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) := by
  have hbase := fiveTermLatticeArgument_baseRate h u₁ u₂
  calc
    fiveTermUpperRate γ (u₁ + 1) (fiveTermLatticeArgument γ τ u₁ u₂) τ =
        ((γ 1 0 : ℝ) * fiveTermLatticeArgument γ τ u₁ u₂ /
          fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + u₁) + 1 := by
          simp only [fiveTermUpperRate, Int.cast_add, Int.cast_one]
          ring
    _ = _ := by rw [hbase]; ring
private theorem fiveTermLowerRate_latticeArgument {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ v₁ v₂ : ℤ) :
    fiveTermLowerRate γ (u₁ + 1) v₁ (fiveTermLatticeArgument γ τ u₁ u₂)
        (fiveTermLatticeArgument γ τ v₁ v₂) τ =
      -((fiveTermLatticeIndex γ u₁ u₂ + fiveTermLatticeIndex γ v₁ v₂ : ℤ) : ℝ) /
        (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) := by
  have hu := fiveTermLatticeArgument_baseRate h u₁ u₂
  have hv := fiveTermLatticeArgument_baseRate h v₁ v₂
  simp only [fiveTermLowerRate]
  push_cast
  ring_nf at hu hv ⊢
  linarith
theorem fiveTermLowerRate_latticeArgument_neg_iff {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ v₁ v₂ : ℤ) :
    fiveTermLowerRate γ (u₁ + 1) v₁ (fiveTermLatticeArgument γ τ u₁ u₂)
        (fiveTermLatticeArgument γ τ v₁ v₂) τ < 0 ↔
      0 < fiveTermLatticeIndex γ u₁ u₂ + fiveTermLatticeIndex γ v₁ v₂ := by
  rw [fiveTermLowerRate_latticeArgument h, neg_div]
  have hden : 0 < fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1 := by
    linarith [h.one_lt_fltDenominator]
  constructor
  · intro hr
    have hdiv : 0 <
        ((fiveTermLatticeIndex γ u₁ u₂ + fiveTermLatticeIndex γ v₁ v₂ : ℤ) : ℝ) /
          (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) := by linarith
    have hs : 0 <
        ((fiveTermLatticeIndex γ u₁ u₂ + fiveTermLatticeIndex γ v₁ v₂ : ℤ) : ℝ) := by
      have := (lt_div_iff₀ hden).mp hdiv
      nlinarith
    exact_mod_cast hs
  · intro hs
    have hs' : 0 <
        ((fiveTermLatticeIndex γ u₁ u₂ + fiveTermLatticeIndex γ v₁ v₂ : ℤ) : ℝ) := by
      exact_mod_cast hs
    have hdiv : 0 <
        ((fiveTermLatticeIndex γ u₁ u₂ + fiveTermLatticeIndex γ v₁ v₂ : ℤ) : ℝ) /
          (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) :=
      (lt_div_iff₀ hden).mpr (by nlinarith)
    linarith
theorem fiveTermLatticeArgument_beta_eq {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (v₁ v₂ : ℤ) :
    -((v₁ : ℝ) * fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ /
        (γ 1 0 : ℝ) + fiveTermLatticeArgument (γ) τ v₁ v₂) =
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) *
        (fiveTermLatticeIndex (γ) v₁ v₂ : ℝ) /
          ((γ 1 0 : ℝ) * (finiteDilogOrder (γ) : ℝ)) := by
  let ε : ℝ := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let c : ℝ := γ 1 0
  let N : ℝ := finiteDilogOrder (γ)
  let S : ℤ := fiveTermLatticeIndex (γ) v₁ v₂
  let y := fiveTermLatticeArgument (γ) τ v₁ v₂
  have hc : 0 < c := by dsimp [c]; exact_mod_cast h.lowerLeft_pos
  have hN : 0 < N := by dsimp [N]; exact_mod_cast finiteDilogOrder_pos h
  have hε : 0 < ε - 1 := sub_pos.mpr h.one_lt_fltDenominator
  have hε0 : ε ≠ 0 := h.fltDenominator_pos.ne'
  have he : ε - 1 ≠ 0 := hε.ne'
  have hq : (ε - 1) ^ 2 = N * ε := by
    have hcast := cast_finiteDilogOrder_eq h
    have hinv := mul_inv_cancel₀ hε0
    dsimp [N, ε] at *
    rw [hcast]
    nlinarith
  have harg : y = -(ε * ((v₁ : ℝ) * τ + v₂)) / (ε - 1) :=
    fiveTermLatticeArgument_eq h v₁ v₂
  have hεdef : ε = c * τ + (γ 1 1 : ℝ) := rfl
  have hSdef : (S : ℝ) =
      (1 - (γ 1 1 : ℝ)) * v₁ + c * v₂ := by
    dsimp [S, c, fiveTermLatticeIndex]
    push_cast
    ring
  have hβ' : -((v₁ : ℝ) * ε / c + y) = ε * (S : ℝ) / (c * (ε - 1)) := by
    rw [harg, hSdef]
    field_simp [hc.ne', he]
    linear_combination -(v₁ : ℝ) * hεdef
  change -((v₁ : ℝ) * ε / c + y) = (ε - 1) * (S : ℝ) / (c * N)
  rw [hβ']
  apply (div_eq_div_iff (mul_ne_zero hc.ne' he) (mul_ne_zero hc.ne' hN.ne')).2
  nlinarith [congrArg (fun t : ℝ => t * (S : ℝ)) hq]
theorem fiveTermLatticeArgument_source_rates {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ v₁ v₂ : ℤ)
    (hu : fiveTermLatticeIndex (γ) u₁ u₂ < finiteDilogOrder (γ))
    (huv : 0 < fiveTermLatticeIndex (γ) u₁ u₂ +
      fiveTermLatticeIndex (γ) v₁ v₂) :
    (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ <
      fiveTermUpperRate (γ) (u₁ + 1)
        (fiveTermLatticeArgument (γ) τ u₁ u₂) τ ∧
    fiveTermLowerRate (γ) (u₁ + 1) v₁
      (fiveTermLatticeArgument (γ) τ u₁ u₂)
      (fiveTermLatticeArgument (γ) τ v₁ v₂) τ < 0 := by
  let ε := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let N : ℝ := finiteDilogOrder (γ)
  let S : ℤ := fiveTermLatticeIndex (γ) u₁ u₂
  have hεpos : 0 < ε := h.fltDenominator_pos
  have hepos : 0 < ε - 1 := sub_pos.mpr h.one_lt_fltDenominator
  have hS : (S : ℝ) < N := by
    dsimp [S, N]
    exact_mod_cast hu
  have hq : (ε - 1) ^ 2 = N * ε := by
    have hcast := cast_finiteDilogOrder_eq h
    have hinv := mul_inv_cancel₀ hεpos.ne'
    dsimp [N, ε] at *
    rw [hcast]
    nlinarith
  have hfrac : (S : ℝ) / (ε - 1) < (ε - 1) / ε := by
    apply (div_lt_div_iff₀ hepos hεpos).2
    nlinarith [mul_lt_mul_of_pos_right hS hεpos]
  have hinv : ε⁻¹ = 1 - (ε - 1) / ε := by
    field_simp
    ring
  constructor
  · rw [fiveTermUpperRate_latticeArgument h]
    change ε⁻¹ < 1 - (S : ℝ) / (ε - 1)
    linarith
  · exact (fiveTermLowerRate_latticeArgument_neg_iff h u₁ u₂ v₁ v₂).2 huv
private theorem ratVecAction_fiveTermRationalCharacteristic_sub {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ : ℤ) :
    ratVecAction (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (fiveTermRationalCharacteristic γ u₁ u₂) -
      fiveTermRationalCharacteristic γ u₁ u₂ = fun i => (![(-u₂ : ℤ), u₁] i : ℚ) := by
  exact @ratVecAction_latticeCharacteristicLift_sub γ (finiteDilogOrder γ)
    (finiteDilogOrder_neZero h) (det_sub_one_eq_neg_finiteDilogOrder h) ![-u₂, u₁]
theorem fiveTermRationalCharacteristic_second {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ : ℤ) :
    (u₁ : ℂ) = (γ 1 0 : ℂ) *
        (fiveTermRationalCharacteristic γ u₁ u₂ 0 : ℂ) +
      ((γ 1 1 : ℂ) - 1) *
        (fiveTermRationalCharacteristic γ u₁ u₂ 1 : ℂ) := by
  have hrow := ratVecAction_fiveTermRationalCharacteristic_sub h u₁ u₂
  have heq := congrFun hrow 1
  simp only [Pi.sub_apply, ratVecAction, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.map_apply] at heq
  have hq : (u₁ : ℚ) = (γ 1 0 : ℚ) *
      fiveTermRationalCharacteristic γ u₁ u₂ 0 +
      ((γ 1 1 : ℚ) - 1) * fiveTermRationalCharacteristic γ u₁ u₂ 1 := by
    linear_combination -heq
  exact_mod_cast hq
theorem fiveTermRationalCharacteristic_snd_eq {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (v₁ v₂ : ℤ) :
    fiveTermRationalCharacteristic γ v₁ v₂ 1 =
      -(v₁ : ℚ) - (fiveTermLatticeIndex γ v₁ v₂ : ℚ) /
        (finiteDilogOrder γ : ℚ) := by
  have hN : (finiteDilogOrder γ : ℚ) =
      (γ 0 0 : ℚ) + γ 1 1 - 2 := by
    exact_mod_cast cast_finiteDilogOrder h
  have hN0 : (finiteDilogOrder γ : ℚ) ≠ 0 := by
    exact_mod_cast (finiteDilogOrder_pos h).ne'
  rw [fiveTermRationalCharacteristic_snd]
  simp only [fiveTermLatticeIndex]
  push_cast
  field_simp [hN0]
  linear_combination (v₁ : ℚ) * hN
theorem fiveTermRationalCharacteristic_row_eq {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (v₁ v₂ : ℤ) :
    -(γ 1 0 : ℚ) * fiveTermRationalCharacteristic γ v₁ v₂ 0 -
      (γ 1 1 : ℚ) * fiveTermRationalCharacteristic γ v₁ v₂ 1 =
        (fiveTermLatticeIndex γ v₁ v₂ : ℚ) / (finiteDilogOrder γ : ℚ) := by
  have hrow := fiveTermRationalCharacteristic_second h v₁ v₂
  have hrowQ : (v₁ : ℚ) = (γ 1 0 : ℚ) *
      fiveTermRationalCharacteristic γ v₁ v₂ 0 +
        ((γ 1 1 : ℚ) - 1) * fiveTermRationalCharacteristic γ v₁ v₂ 1 := by
    exact_mod_cast hrow
  rw [fiveTermRationalCharacteristic_snd_eq h v₁ v₂] at hrowQ ⊢
  linear_combination hrowQ
private theorem isIntegralIndex_fiveTermCharacteristicResidue_sub_lift {γ : SL(2, ℤ)}
    {τ : ℝ} (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ : ℤ) :
    IsIntegralIndex
      (zmodCharacteristic (finiteDilogOrder γ) (fiveTermCharacteristicResidue γ u₁ u₂) -
        fiveTermRationalCharacteristic γ u₁ u₂) := by
  exact (fiveTermResidue_liftData h u₁ u₂).2
theorem fracSymplecticFormRat_fiveTermRationalCharacteristic {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ : ℤ) :
    fracSymplecticFormRat (fiveTermRationalCharacteristic γ u₁ u₂) τ =
      fiveTermLatticeArgument γ τ u₁ u₂ := by
  have hscale := fracSymplecticFormRat_ratVecAction_of_flt_eq_self
    h.fltDenominator_pos.ne' h.flt_eq (fiveTermRationalCharacteristic γ u₁ u₂)
  have hpair := congrArg
    (fun r : Fin 2 → ℚ => fracSymplecticFormRat r τ)
    (ratVecAction_fiveTermRationalCharacteristic_sub h u₁ u₂)
  rw [fracSymplecticFormRat_sub, hscale] at hpair
  simp only [fracSymplecticFormRat, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val_zero] at hpair
  norm_num at hpair
  have hε : 1 < fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ := h.one_lt_fltDenominator
  have hne : (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ - 1 ≠ 0 := by
    have hlt : (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ < 1 :=
      (inv_lt_one₀ (by linarith)).2 hε
    linarith
  rw [fiveTermLatticeArgument, eq_div_iff hne]
  unfold fracSymplecticFormRat
  rw [mul_sub, mul_one, ← div_eq_mul_inv]
  exact hpair
theorem mem_gammaSubgroup_fiveTermRationalCharacteristic {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ : ℤ) :
    γ ∈ gammaSubgroup (fiveTermRationalCharacteristic γ u₁ u₂) := by
  apply mem_gammaSubgroup_of_isIntegralIndex
  rw [ratVecAction_fiveTermRationalCharacteristic_sub h]
  intro i
  exact ⟨![-u₂, u₁] i, rfl⟩
theorem nQPInt_fiveTermRationalCharacteristic {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ : ℤ) :
    nQPInt (fiveTermRationalCharacteristic γ u₁ u₂) (γ : (Matrix (Fin 2) (Fin 2) ℤ)) = -u₁ := by
  have hcast := nQPInt_cast_of_mem
    (mem_gammaSubgroup_fiveTermRationalCharacteristic h u₁ u₂)
  have hcoord := congrFun (ratVecAction_fiveTermRationalCharacteristic_sub h u₁ u₂) 1
  simp only [Pi.sub_apply] at hcoord
  have hnq : nQP (fiveTermRationalCharacteristic γ u₁ u₂) (γ : (Matrix (Fin 2) (Fin 2) ℤ)) =
      -(ratVecAction (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (fiveTermRationalCharacteristic γ u₁ u₂) 1 -
        fiveTermRationalCharacteristic γ u₁ u₂ 1) := by
    simp [nQP, ratVecAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [hnq, hcoord] at hcast
  have hcast' : ((nQPInt (fiveTermRationalCharacteristic γ u₁ u₂)
      (γ : (Matrix (Fin 2) (Fin 2) ℤ)) : ℤ) : ℚ) = ((-u₁ : ℤ) : ℚ) := by
    simpa only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_neg] using hcast
  exact (Int.cast_injective : Function.Injective (fun z : ℤ => (z : ℚ))) hcast'
theorem not_isPeriodLatticePoint_fiveTermLatticeArgument_iff {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ : ℤ) :
    ¬ IsPeriodLatticePoint (τ : ℂ) (fiveTermLatticeArgument γ τ u₁ u₂ : ℂ) ↔
      fiveTermCharacteristicResidue γ u₁ u₂ ≠ 0 := by
  let _ : NeZero (finiteDilogOrder γ) := finiteDilogOrder_neZero h
  have harg := congrArg (fun z : ℝ => (z : ℂ))
    (fracSymplecticFormRat_fiveTermRationalCharacteristic h u₁ u₂)
  rw [ofReal_fracSymplecticFormRat] at harg
  have hsub := isIntegralIndex_fiveTermCharacteristicResidue_sub_lift h u₁ u₂
  rw [← harg, isPeriodLatticePoint_fracSymplecticFormRat_iff h.irrational,
    (isIntegralIndex_iff_of_isIntegralIndex_sub hsub).symm,
    isIntegralIndex_zmodCharacteristic_iff]
private theorem fiveTermZeroClassType_iff {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (u₁ u₂ : ℤ)
    (hz : fiveTermCharacteristicResidue γ u₁ u₂ = 0) :
    1 ≤ (fiveTermRationalCharacteristic γ u₁ u₂ 1).num -
      nQPInt (fiveTermRationalCharacteristic γ u₁ u₂) (γ : (Matrix (Fin 2) (Fin 2) ℤ)) ↔
      fiveTermLatticeIndex γ u₁ u₂ < 0 := by
  let _ : NeZero (finiteDilogOrder γ) := finiteDilogOrder_neZero h
  have hsub := isIntegralIndex_fiveTermCharacteristicResidue_sub_lift h u₁ u₂
  have hr : IsIntegralIndex (fiveTermRationalCharacteristic γ u₁ u₂) := by
    apply (isIntegralIndex_iff_of_isIntegralIndex_sub hsub).mp
    simpa [hz] using (show IsIntegralIndex (0 : Fin 2 → ℚ) from by
      intro i
      exact ⟨0, by simp⟩)
  obtain ⟨q, hq⟩ := hr 1
  have hnum : (fiveTermRationalCharacteristic γ u₁ u₂ 1).num = q := by
    rw [hq, Rat.num_intCast]
  have hcoord := fiveTermRationalCharacteristic_snd γ u₁ u₂
  have hN : (finiteDilogOrder γ : ℚ) = (γ 0 0 : ℚ) + γ 1 1 - 2 := by
    exact_mod_cast cast_finiteDilogOrder h
  have hn : (finiteDilogOrder γ : ℚ) ≠ 0 := by
    exact_mod_cast (NeZero.ne (finiteDilogOrder γ))
  have hfrac : (q : ℚ) + u₁ =
      -(fiveTermLatticeIndex γ u₁ u₂ : ℚ) / (finiteDilogOrder γ : ℚ) := by
    rw [← hq, hcoord]
    simp only [fiveTermLatticeIndex]
    push_cast
    field_simp [hn]
    linear_combination (u₁ : ℚ) * hN
  rw [hnum, nQPInt_fiveTermRationalCharacteristic h]
  have hnpos : (0 : ℚ) < finiteDilogOrder γ := by
    exact_mod_cast finiteDilogOrder_pos h
  constructor
  · intro htype
    have hqpos : (0 : ℚ) < (q : ℚ) + u₁ := by exact_mod_cast (by omega : 0 < q + u₁)
    have hs : (fiveTermLatticeIndex γ u₁ u₂ : ℚ) < 0 := by
      have : 0 < -(fiveTermLatticeIndex γ u₁ u₂ : ℚ) /
          (finiteDilogOrder γ : ℚ) := by rw [← hfrac]; exact hqpos
      have := (lt_div_iff₀ hnpos).mp this
      nlinarith
    exact_mod_cast hs
  · intro hs
    have hs' : (fiveTermLatticeIndex γ u₁ u₂ : ℚ) < 0 := by exact_mod_cast hs
    have hqpos : (0 : ℚ) < (q : ℚ) + u₁ := by
      rw [hfrac]
      exact div_pos (by linarith) hnpos
    have hqint : 0 < q + u₁ := by exact_mod_cast hqpos
    omega
private lemma value_by_index (S q : ℤ) (V E M E' M' : ℂ)
    (hword : V = if 1 ≤ q then M else E) (htype : 1 ≤ q ↔ S < 0)
    (hE : E = E') (hM : M = M') :
    V = if 0 ≤ S then E' else M' := by
  by_cases hs : 0 ≤ S
  · have ht : ¬ 1 ≤ q := fun hi => (not_lt_of_ge hs) (htype.mp hi)
    simpa [hs, ht, hE] using hword
  · have ht : 1 ≤ q := htype.mpr (lt_of_not_ge hs)
    simpa [hs, ht, hM] using hword
private theorem fiveTermContinuedValue_zeroClass {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (u₁ u₂ : ℤ)
    (hx : fiveTermCharacteristicResidue (letterWord bs) u₁ u₂ = 0) :
    etaMultiplier (letterWord bs) *
        faddeevWordContinued bs u₁ 0 (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂) τ =
      if 0 ≤ fiveTermLatticeIndex (letterWord bs) u₁ u₂ then
        finiteDilogE (letterWord bs) τ (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂)
      else
        finiteDilogEMinus (letterWord bs) τ
          (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) := by
  let γ := letterWord bs
  let r := fiveTermRationalCharacteristic γ u₁ u₂
  let x := fiveTermCharacteristicResidue γ u₁ u₂
  change x = 0 at hx
  let _ : NeZero (finiteDilogOrder γ) := finiteDilogOrder_neZero h.fixedPoint
  have hA : γ ∈ gammaSubgroup r :=
    mem_gammaSubgroup_fiveTermRationalCharacteristic h.fixedPoint u₁ u₂
  have hsub : IsIntegralIndex (zmodCharacteristic (finiteDilogOrder γ) x - r) :=
    isIntegralIndex_fiveTermCharacteristicResidue_sub_lift h.fixedPoint u₁ u₂
  have hnq : nQPInt r (γ : (Matrix (Fin 2) (Fin 2) ℤ)) = -u₁ :=
    nQPInt_fiveTermRationalCharacteristic h.fixedPoint u₁ u₂
  have hnq' : nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) = -u₁ := hnq
  have harg : (fracSymplecticFormRat r τ : ℂ) =
      (fiveTermLatticeArgument γ τ u₁ u₂ : ℂ) := by
    rw [← ofReal_fracSymplecticFormRat]
    exact congrArg (fun x : ℝ => (x : ℂ)) (fracSymplecticFormRat_fiveTermRationalCharacteristic h.fixedPoint u₁ u₂)
  have hE : finiteDilogValue γ τ r = finiteDilogE γ τ x :=
    (finiteDilogValue_congr h.fixedPoint hA hsub).symm
  change etaMultiplier γ *
      faddeevWordContinued bs u₁ 0 (fiveTermLatticeArgument γ τ u₁ u₂) τ =
    if 0 ≤ fiveTermLatticeIndex γ u₁ u₂ then finiteDilogE γ τ x
    else finiteDilogEMinus γ τ x
  have hr : IsIntegralIndex r := by
    apply (isIntegralIndex_iff_of_isIntegralIndex_sub hsub).mp
    simpa [hx] using (show IsIntegralIndex (0 : Fin 2 → ℚ) from by
      intro i
      exact ⟨0, by simp⟩)
  have hword := etaMultiplier_mul_faddeevWordContinued_zeroClass
    h.ne_nil h.two_le h.fixedPoint hr 0
  rw [hnq', harg] at hword
  simp only [neg_neg, add_zero] at hword
  have hM : finiteDilogValueMinus γ τ r = finiteDilogEMinus γ τ x :=
    (finiteDilogValueMinus_congr h.fixedPoint hA hsub).symm
  have htype := fiveTermZeroClassType_iff h.fixedPoint u₁ u₂ hx
  have htype' : 1 ≤ (r 1).num + u₁ ↔ fiveTermLatticeIndex γ u₁ u₂ < 0 := by
    change 1 ≤ (r 1).num - nQPInt r (γ : (Matrix (Fin 2) (Fin 2) ℤ)) ↔
      fiveTermLatticeIndex γ u₁ u₂ < 0 at htype
    rw [hnq] at htype
    simpa only [sub_neg_eq_add] using htype
  exact value_by_index (fiveTermLatticeIndex γ u₁ u₂) ((r 1).num + u₁) _ _ _ _ _
    (by simpa using hword) htype' hE hM
private theorem fiveTermContinuedValue_nonzeroClass {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (u₁ u₂ : ℤ)
    (hx : fiveTermCharacteristicResidue (letterWord bs) u₁ u₂ ≠ 0) :
    etaMultiplier (letterWord bs) *
        faddeevWordContinued bs u₁ 0 (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂) τ =
      if 0 ≤ fiveTermLatticeIndex (letterWord bs) u₁ u₂ then
        finiteDilogE (letterWord bs) τ (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂)
      else
        finiteDilogEMinus (letterWord bs) τ
          (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) := by
  let γ := letterWord bs
  let r := fiveTermRationalCharacteristic γ u₁ u₂
  let x := fiveTermCharacteristicResidue γ u₁ u₂
  change x ≠ 0 at hx
  let _ : NeZero (finiteDilogOrder γ) := finiteDilogOrder_neZero h.fixedPoint
  have hA : γ ∈ gammaSubgroup r :=
    mem_gammaSubgroup_fiveTermRationalCharacteristic h.fixedPoint u₁ u₂
  have hsub : IsIntegralIndex (zmodCharacteristic (finiteDilogOrder γ) x - r) :=
    isIntegralIndex_fiveTermCharacteristicResidue_sub_lift h.fixedPoint u₁ u₂
  have hnq : nQPInt r (γ : (Matrix (Fin 2) (Fin 2) ℤ)) = -u₁ :=
    nQPInt_fiveTermRationalCharacteristic h.fixedPoint u₁ u₂
  have hnq' : nQPInt r (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) = -u₁ := hnq
  have harg : (fracSymplecticFormRat r τ : ℂ) =
      (fiveTermLatticeArgument γ τ u₁ u₂ : ℂ) := by
    rw [← ofReal_fracSymplecticFormRat]
    exact congrArg (fun x : ℝ => (x : ℂ)) (fracSymplecticFormRat_fiveTermRationalCharacteristic h.fixedPoint u₁ u₂)
  have hE : finiteDilogValue γ τ r = finiteDilogE γ τ x :=
    (finiteDilogValue_congr h.fixedPoint hA hsub).symm
  change etaMultiplier γ *
      faddeevWordContinued bs u₁ 0 (fiveTermLatticeArgument γ τ u₁ u₂) τ =
    if 0 ≤ fiveTermLatticeIndex γ u₁ u₂ then finiteDilogE γ τ x
    else finiteDilogEMinus γ τ x
  have hr : ¬ IsIntegralIndex r := by
    intro hr
    apply hx
    exact (isIntegralIndex_zmodCharacteristic_iff _ _).mp
      ((isIntegralIndex_iff_of_isIntegralIndex_sub hsub).mpr hr)
  have hword := etaMultiplier_mul_faddeevWordContinued
    h.ne_nil h.two_le h.fixedPoint hr hA 0
  rw [hnq', harg] at hword
  simp only [neg_neg, add_zero] at hword
  rw [hE] at hword
  have hminus := finiteDilogEMinus_of_ne_zero h.fixedPoint hx
  by_cases hs : 0 ≤ fiveTermLatticeIndex γ u₁ u₂
  · simpa [hs] using hword
  · simpa [hs] using hword.trans hminus.symm
theorem etaMultiplier_mul_faddeevWordContinued_latticeArgument {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (u₁ u₂ : ℤ) :
    etaMultiplier (letterWord bs) *
        faddeevWordContinued bs u₁ 0 (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂) τ =
      if 0 ≤ fiveTermLatticeIndex (letterWord bs) u₁ u₂ then
        finiteDilogE (letterWord bs) τ (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂)
      else
        finiteDilogEMinus (letterWord bs) τ
          (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) := by
  by_cases hx : fiveTermCharacteristicResidue (letterWord bs) u₁ u₂ = 0
  · exact fiveTermContinuedValue_zeroClass h u₁ u₂ hx
  · exact fiveTermContinuedValue_nonzeroClass h u₁ u₂ hx
theorem etaMultiplier_mul_faddeevWord_latticeArgument {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (u₁ u₂ : ℤ)
    (hu : fiveTermCharacteristicResidue (letterWord bs) u₁ u₂ ≠ 0) :
    etaMultiplier (letterWord bs) *
      faddeevWord bs u₁ 0 (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂) τ =
        finiteDilogE (letterWord bs) τ
          (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) := by
  have hvalue := etaMultiplier_mul_faddeevWordContinued_latticeArgument h u₁ u₂
  rw [faddeevWordContinued_eq_of_notMem bs u₁ 0 h.periodsPos.slitPlane
    ((not_isPeriodLatticePoint_fiveTermLatticeArgument_iff h.fixedPoint u₁ u₂).2 hu)]
    at hvalue
  simpa only [finiteDilogEMinus_of_ne_zero h.fixedPoint hu, ite_self] using hvalue
end SIC
end
end

section
noncomputable section
open Complex Filter
open scoped Topology MatrixGroups
namespace SIC
private theorem fiveTermPoleDenom_ne_zero {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) :
    (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))⁻¹ - 1 ≠ 0 := by
  have hi : (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ < 1 :=
    (inv_lt_one₀ h.fltDenominator_pos).2 h.one_lt_fltDenominator
  have hne : (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)⁻¹ - 1 ≠ 0 :=
    ne_of_lt (sub_neg.mpr hi)
  rw [← ofReal_fltDenominator]
  exact_mod_cast hne
def fiveTermPoleFactor (γ : SL(2, ℤ)) (τ : ℝ) (m : ℤ) (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * I * (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) -
    Complex.exp (2 * Real.pi * I * (z + m * (τ : ℂ)))
theorem fiveTermPoleFactor_eq_zero_iff {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (m : ℤ) (z : ℂ) :
    fiveTermPoleFactor γ τ m z = 0 ↔ ∃ k : ℤ, z = (fiveTermLatticeArgument γ τ m k : ℂ) := by
  have hc : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp
  have hden := fiveTermPoleDenom_ne_zero h
  constructor
  · intro hz
    rw [fiveTermPoleFactor, sub_eq_zero, Complex.exp_eq_exp_iff_exists_int] at hz
    obtain ⟨k, hk⟩ := hz
    have heq : z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) =
        z + m * (τ : ℂ) + k := by
      apply mul_left_cancel₀ hc
      calc
        (2 * Real.pi * I) *
            (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)) =
          (2 * Real.pi * I) * (z + m * (τ : ℂ)) + (k : ℂ) * (2 * Real.pi * I) := hk
        _ = _ := by ring
    refine ⟨k, ?_⟩
    have hcast : (fiveTermLatticeArgument γ τ m k : ℂ) =
        ((m : ℂ) * (τ : ℂ) + k) /
          ((fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))⁻¹ - 1) := by
      simp [fiveTermLatticeArgument]
    rw [hcast, eq_div_iff hden]
    rw [div_eq_mul_inv] at heq
    linear_combination heq
  · rintro ⟨k, rfl⟩
    unfold fiveTermPoleFactor
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨k, ?_⟩
    have harg := congrArg (fun x : ℝ => (x : ℂ))
      (fiveTermLatticeArgument_div_sub_self h m k)
    simp only [Complex.ofReal_div, Complex.ofReal_sub,
      ofReal_fltDenominator] at harg
    calc
      (2 * Real.pi * I) *
          ((fiveTermLatticeArgument γ τ m k : ℂ) /
            fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)) =
        (2 * Real.pi * I) *
          ((fiveTermLatticeArgument γ τ m k : ℂ) + m * (τ : ℂ) + k) := by
            rw [sub_eq_iff_eq_add] at harg
            rw [harg]
            push_cast
            ring
      _ = _ := by ring
private theorem hasDerivAt_fiveTermPoleFactor (γ : SL(2, ℤ)) (τ : ℝ) (m : ℤ) (z : ℂ) :
    HasDerivAt (fiveTermPoleFactor γ τ m)
      (2 * Real.pi * I *
        (Complex.exp (2 * Real.pi * I *
            (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) /
          fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) -
          Complex.exp (2 * Real.pi * I * (z + m * (τ : ℂ))))) z := by
  unfold fiveTermPoleFactor
  have h₁ := ((hasDerivAt_id z).div_const
    (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)) |>.const_mul
      (2 * Real.pi * I) |>.cexp)
  have h₂ := ((hasDerivAt_id z).add_const (m * (τ : ℂ)) |>.const_mul
    (2 * Real.pi * I) |>.cexp)
  convert h₁.sub h₂ using 1
  · funext x
    rfl
  · simp only [id_eq, mul_one]
    ring
private theorem deriv_fiveTermPoleFactor_latticeArgument {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (m k : ℤ) :
    deriv (fiveTermPoleFactor γ τ m) (fiveTermLatticeArgument γ τ m k) =
      2 * Real.pi * I *
        Complex.exp (2 * Real.pi * I *
          ((fiveTermLatticeArgument γ τ m k : ℂ) /
            fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) *
        ((fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))⁻¹ - 1) := by
  rw [(hasDerivAt_fiveTermPoleFactor γ τ m _).deriv]
  have hzero : fiveTermPoleFactor γ τ m (fiveTermLatticeArgument γ τ m k) = 0 :=
    (fiveTermPoleFactor_eq_zero_iff h m _).2 ⟨k, rfl⟩
  have he := sub_eq_zero.mp hzero
  rw [← he]
  ring
private theorem tendsto_sub_div_fiveTermPoleFactor {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (m k : ℤ) :
    Tendsto (fun z : ℂ => (z - fiveTermLatticeArgument γ τ m k) / fiveTermPoleFactor γ τ m z)
      (𝓝[≠] (fiveTermLatticeArgument γ τ m k : ℂ))
      (𝓝 (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) *
        Complex.exp (2 * Real.pi * I *
          (-(fiveTermLatticeArgument γ τ m k : ℂ) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) /
        (2 * Real.pi * I * (1 - fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))))) := by
  let z₀ : ℂ := fiveTermLatticeArgument γ τ m k
  let ε : ℂ := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)
  let e : ℂ := Complex.exp (2 * Real.pi * I * (z₀ / ε))
  have hε : ε ≠ 0 := by
    dsimp [ε]
    rw [← ofReal_fltDenominator]
    exact_mod_cast h.fltDenominator_pos.ne'
  have hden : ε⁻¹ - 1 ≠ 0 := fiveTermPoleDenom_ne_zero h
  have hcoef : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp
  have he : e ≠ 0 := Complex.exp_ne_zero _
  have hzero : fiveTermPoleFactor γ τ m z₀ = 0 :=
    (fiveTermPoleFactor_eq_zero_iff h m z₀).2 ⟨k, rfl⟩
  have hslope := (hasDerivAt_fiveTermPoleFactor γ τ m z₀).tendsto_slope
  rw [slope_fun_def_field, hzero] at hslope
  have hderiv := deriv_fiveTermPoleFactor_latticeArgument h m k
  rw [← (hasDerivAt_fiveTermPoleFactor γ τ m z₀).deriv, hderiv] at hslope
  have hinv := hslope.inv₀ (mul_ne_zero (mul_ne_zero hcoef he) hden)
  have hvalue : (2 * Real.pi * I * e * (ε⁻¹ - 1))⁻¹ =
      ε * Complex.exp (2 * Real.pi * I * (-z₀ / ε)) /
        (2 * Real.pi * I * (1 - ε)) := by
    have hexp : Complex.exp (2 * Real.pi * I * (-z₀ / ε)) = e⁻¹ := by
      rw [← Complex.exp_neg]
      congr 1
      ring
    rw [hexp]
    field_simp
  rw [hvalue] at hinv
  convert hinv using 1
  funext z
  simp only [inv_div, sub_zero, z₀]
def fiveTermWordResidueKernel (bs : List ℤ) (ℓ p : ℤ) (w y : ℂ) (τ : ℝ) (m : ℤ) (z : ℂ) : ℂ :=
  fiveTermWordKernel bs ℓ p w y τ m z *
    (1 - Complex.exp (2 * Real.pi * I * (z + m * (τ : ℂ)))) /
      fiveTermPoleFactor (letterWord bs) τ m z
def fiveTermWordKernelResidue (bs : List ℤ) (ℓ p : ℤ) (w y : ℂ) (τ : ℝ) (m : ℤ) (z : ℂ) : ℂ :=
  fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
      (2 * Real.pi * I * (1 - fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) *
    Complex.exp (2 * Real.pi * I *
      (-z / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) +
        ((((letterWord bs 1 0 : ℤ) : ℂ) * z +
            fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) * m) * w /
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) + ℓ * (z + m * (τ : ℂ))))) *
    (faddeevWordContinued bs m 0 z τ / faddeevWordContinued bs (m + p) 0 (z + y) τ)
theorem fiveTermWordResidueKernel_eventuallyEq {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ p : ℤ) (w y : ℂ) (m : ℤ) (z : ℂ) :
    fiveTermWordResidueKernel bs ℓ p w y τ m =ᶠ[𝓝[≠] z]
      (fun ζ => faddeevWord bs m 0 ζ τ / faddeevWord bs (m + p) 0 (ζ + y) τ *
        Complex.exp (2 * Real.pi * I *
          ((((letterWord bs 1 0 : ℤ) : ℂ) * ζ +
              fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) * m) * w /
            fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) + ℓ * (ζ + m * (τ : ℂ)))) /
        fiveTermPoleFactor (letterWord bs) τ m ζ) := by
  filter_upwards [faddeevWord_index_add_one_left_eventuallyEq bs h.ne_nil m 0
    h.periodsPos.slitPlane z] with ζ hζ
  unfold fiveTermWordResidueKernel fiveTermWordKernel
  calc
    _ = (faddeevWord bs (m + 1) 0 ζ τ *
          (1 - Complex.exp (2 * Real.pi * I * (ζ + m * (τ : ℂ))))) /
        faddeevWord bs (m + p) 0 (ζ + y) τ *
          Complex.exp (2 * Real.pi * I *
            ((((letterWord bs 1 0 : ℤ) : ℂ) * ζ +
                fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) * m) * w /
              fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) +
              ℓ * (ζ + m * (τ : ℂ)))) /
        fiveTermPoleFactor (letterWord bs) τ m ζ := by ring
    _ = _ := by rw [hζ]
private lemma fiveTermWord_characteristic_data {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m k : ℤ) :
    (fracSymplecticFormRat (fiveTermRationalCharacteristic (letterWord bs) m k) τ : ℂ) =
        (fiveTermLatticeArgument (letterWord bs) τ m k : ℂ) ∧
      nQPInt (fiveTermRationalCharacteristic (letterWord bs) m k)
        (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) = -m := by
  constructor
  · rw [← ofReal_fracSymplecticFormRat]
    exact congrArg (fun x : ℝ => (x : ℂ)) (fracSymplecticFormRat_fiveTermRationalCharacteristic h.fixedPoint m k)
  · exact nQPInt_fiveTermRationalCharacteristic h.fixedPoint m k
private theorem tendsto_faddeevWord_latticeArgument {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m k : ℤ) :
    Tendsto (faddeevWord bs m 0 · τ)
      (𝓝[≠] (fiveTermLatticeArgument (letterWord bs) τ m k : ℂ))
      (𝓝 (faddeevWordContinued bs m 0
        (fiveTermLatticeArgument (letterWord bs) τ m k) τ)) := by
  obtain ⟨harg, hnq⟩ := fiveTermWord_characteristic_data h m k
  have ht := tendsto_faddeevWord_continued_characteristic bs h.ne_nil
    h.fixedPoint.irrational (fun w hw => (h.periodsPos w hw).2)
    (fiveTermRationalCharacteristic (letterWord bs) m k) 0
  rw [hnq, neg_neg, add_zero, harg] at ht
  exact ht
private theorem tendsto_add_fiveTermLatticeArgument (γ : SL(2, ℤ)) (τ : ℝ)
    (m k v₁ v₂ : ℤ) :
    Tendsto (fun z : ℂ => z + (fiveTermLatticeArgument γ τ v₁ v₂ : ℂ))
      (𝓝[≠] (fiveTermLatticeArgument γ τ m k : ℂ))
      (𝓝[≠] (fiveTermLatticeArgument γ τ (m + v₁) (k + v₂) : ℂ)) := by
  have hadd : (fiveTermLatticeArgument γ τ m k : ℂ) +
      (fiveTermLatticeArgument γ τ v₁ v₂ : ℂ) =
      (fiveTermLatticeArgument γ τ (m + v₁) (k + v₂) : ℂ) := by
    exact_mod_cast (fiveTermLatticeArgument_add γ τ m k v₁ v₂).symm
  simpa only [hadd] using
    tendsto_add_const_nhdsNE (fiveTermLatticeArgument γ τ v₁ v₂ : ℂ)
      (fiveTermLatticeArgument γ τ m k : ℂ)
private theorem continued_ne_zero_fiveTermArgument {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m k : ℤ) :
    faddeevWordContinued bs m 0
      (fiveTermLatticeArgument (letterWord bs) τ m k) τ ≠ 0 := by
  obtain ⟨harg, hnq⟩ := fiveTermWord_characteristic_data h m k
  have hn := faddeevWordContinued_characteristic_ne_zero bs h.ne_nil
    h.fixedPoint.irrational (fun w hw => (h.periodsPos w hw).2)
    (fiveTermRationalCharacteristic (letterWord bs) m k) 0
  rw [hnq, neg_neg, add_zero, harg] at hn
  exact hn
private theorem tendsto_faddeevWord_div_latticeArgument {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m k v₁ v₂ : ℤ) :
    Tendsto (fun z : ℂ => faddeevWord bs m 0 z τ /
        faddeevWord bs (m + v₁) 0
          (z + fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)
      (𝓝[≠] (fiveTermLatticeArgument (letterWord bs) τ m k : ℂ))
      (𝓝 (faddeevWordContinued bs m 0
          (fiveTermLatticeArgument (letterWord bs) τ m k) τ /
        faddeevWordContinued bs (m + v₁) 0
          (fiveTermLatticeArgument (letterWord bs) τ m k +
            fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ)) := by
  have hadd : (fiveTermLatticeArgument (letterWord bs) τ m k : ℂ) +
      (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂ : ℂ) =
      (fiveTermLatticeArgument (letterWord bs) τ (m + v₁) (k + v₂) : ℂ) := by
    exact_mod_cast (fiveTermLatticeArgument_add (letterWord bs) τ m k v₁ v₂).symm
  have hn := tendsto_faddeevWord_latticeArgument h m k
  have hs := tendsto_add_fiveTermLatticeArgument (letterWord bs) τ m k v₁ v₂
  have hd₀ := (tendsto_faddeevWord_latticeArgument h
    (m + v₁) (k + v₂)).comp hs
  have hd₁ := hd₀
  rw [Function.comp_def, ← hadd] at hd₁
  have hdn := continued_ne_zero_fiveTermArgument h (m + v₁) (k + v₂)
  rw [← hadd] at hdn
  exact hn.div hd₁ hdn
set_option maxHeartbeats 400000 in
theorem tendsto_sub_mul_fiveTermWordResidueKernel {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (ℓ : ℤ) (w : ℂ) (m k v₁ v₂ : ℤ) :
    Tendsto (fun z : ℂ => (z - fiveTermLatticeArgument (letterWord bs) τ m k) *
        fiveTermWordResidueKernel bs ℓ v₁ w (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂)
          τ m z)
      (𝓝[≠] (fiveTermLatticeArgument (letterWord bs) τ m k : ℂ))
      (𝓝 (fiveTermWordKernelResidue bs ℓ v₁ w
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ m
        (fiveTermLatticeArgument (letterWord bs) τ m k))) := by
  let z₀ : ℂ := fiveTermLatticeArgument (letterWord bs) τ m k
  let y : ℂ := fiveTermLatticeArgument (letterWord bs) τ v₁ v₂
  have hq := tendsto_faddeevWord_div_latticeArgument h m k v₁ v₂
  have hp : Tendsto (fun z : ℂ => Complex.exp (2 * Real.pi * I *
      ((((letterWord bs 1 0 : ℤ) : ℂ) * z +
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) * m) * w /
        fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) +
        ℓ * (z + m * (τ : ℂ))))) (𝓝[≠] z₀)
      (𝓝 (Complex.exp (2 * Real.pi * I *
        ((((letterWord bs 1 0 : ℤ) : ℂ) * z₀ +
            fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) * m) * w /
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) +
          ℓ * (z₀ + m * (τ : ℂ)))))) := by
    have hc : ContinuousAt (fun z : ℂ => Complex.exp (2 * Real.pi * I *
        ((((letterWord bs 1 0 : ℤ) : ℂ) * z +
            fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) * m) * w /
          fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) +
          ℓ * (z + m * (τ : ℂ))))) z₀ := by fun_prop
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hr := tendsto_sub_div_fiveTermPoleFactor h.fixedPoint m k
  have ht := (hq.mul hp).mul hr
  have heq := fiveTermWordResidueKernel_eventuallyEq h ℓ v₁ w y m z₀
  have hevent : (fun z : ℂ => (z - z₀) *
      fiveTermWordResidueKernel bs ℓ v₁ w y τ m z) =ᶠ[𝓝[≠] z₀]
      (fun z => (faddeevWord bs m 0 z τ /
          faddeevWord bs (m + v₁) 0 (z + y) τ *
            Complex.exp (2 * Real.pi * I *
              ((((letterWord bs 1 0 : ℤ) : ℂ) * z +
                  fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) * m) * w /
                fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) +
                ℓ * (z + m * (τ : ℂ))))) *
          ((z - z₀) / fiveTermPoleFactor (letterWord bs) τ m z)) := by
    filter_upwards [heq] with z hz
    rw [hz]
    ring
  have hvalue :
      (faddeevWordContinued bs m 0 z₀ τ /
        faddeevWordContinued bs (m + v₁) 0 (z₀ + y) τ *
        Complex.exp (2 * Real.pi * I *
          ((((letterWord bs 1 0 : ℤ) : ℂ) * z₀ +
            fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) * m) * w /
            fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) +
            ℓ * (z₀ + m * (τ : ℂ))))) *
        (fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) *
          Complex.exp (2 * Real.pi * I *
            (-z₀ / fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) /
          (2 * Real.pi * I *
            (1 - fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)))) =
      fiveTermWordKernelResidue bs ℓ v₁ w y τ m z₀ := by
    unfold fiveTermWordKernelResidue
    conv_rhs => rw [mul_add, Complex.exp_add]
    ring
  rw [hvalue] at ht
  exact ht.congr' hevent.symm
private theorem fiveTermBicharacter_eq_theta_rational {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (m k u₁ u₂ : ℤ) :
    fixedBicharacter γ (finiteDilogOrder γ) (fiveTermCharacteristicResidue γ m k)
        (fiveTermCharacteristicResidue γ u₁ u₂) =
      thetaBicharacter (fiveTermRationalCharacteristic γ m k)
        (fiveTermRationalCharacteristic γ u₁ u₂) (γ : (Matrix (Fin 2) (Fin 2) ℤ)) := by
  let r := fiveTermRationalCharacteristic γ m k
  let s := fiveTermRationalCharacteristic γ u₁ u₂
  let r' := zmodCharacteristic (finiteDilogOrder γ)
    (fiveTermCharacteristicResidue γ m k)
  let s' := zmodCharacteristic (finiteDilogOrder γ)
    (fiveTermCharacteristicResidue γ u₁ u₂)
  let _ : NeZero (finiteDilogOrder γ) := finiteDilogOrder_neZero h
  have hr := mem_gammaSubgroup_fiveTermRationalCharacteristic h m k
  have hs := mem_gammaSubgroup_fiveTermRationalCharacteristic h u₁ u₂
  have her := isIntegralIndex_latticeCharacteristic_sub_lift γ
    (finiteDilogOrder γ) ![-k, m]
  have hes := isIntegralIndex_latticeCharacteristic_sub_lift γ
    (finiteDilogOrder γ) ![-u₂, u₁]
  change IsIntegralIndex (r' - r) at her
  change IsIntegralIndex (s' - s) at hes
  have hr' : r + (r' - r) = r' := by abel
  have hs' : s + (s' - s) = s' := by abel
  have hgs' : γ ∈ gammaSubgroup s' :=
    mem_gammaSubgroup_of_isIntegralIndex_sub hes hs
  have hfirst := thetaBicharacter_add_of_isIntegralIndex_left γ hr hgs' her
  change thetaBicharacter (r + (r' - r)) s' (γ : (Matrix (Fin 2) (Fin 2) ℤ)) =
    thetaBicharacter r s' (γ : (Matrix (Fin 2) (Fin 2) ℤ)) at hfirst
  rw [hr'] at hfirst
  have hsecond := thetaBicharacter_add_of_isIntegralIndex_left γ hs hr hes
  change thetaBicharacter (s + (s' - s)) r (γ : (Matrix (Fin 2) (Fin 2) ℤ)) =
    thetaBicharacter s r (γ : (Matrix (Fin 2) (Fin 2) ℤ)) at hsecond
  rw [hs'] at hsecond
  change thetaBicharacter r' s' (γ : (Matrix (Fin 2) (Fin 2) ℤ)) = _
  calc
    _ = thetaBicharacter r s' (γ : (Matrix (Fin 2) (Fin 2) ℤ)) := hfirst
    _ = thetaBicharacter s' r (γ : (Matrix (Fin 2) (Fin 2) ℤ)) := thetaBicharacter_comm _ _ _
    _ = thetaBicharacter s r (γ : (Matrix (Fin 2) (Fin 2) ℤ)) := hsecond
    _ = _ := thetaBicharacter_comm _ _ _
private theorem fiveTermBicharacter_eq_exp_rational {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (m k u₁ u₂ : ℤ) :
    fixedBicharacter γ (finiteDilogOrder γ) (fiveTermCharacteristicResidue γ m k)
        (fiveTermCharacteristicResidue γ u₁ u₂) =
      Complex.exp (2 * Real.pi * I *
        (((-(k : ℚ)) * (fiveTermRationalCharacteristic γ u₁ u₂) 1 -
          (m : ℚ) * (fiveTermRationalCharacteristic γ u₁ u₂) 0 : ℚ) : ℂ)) := by
  let _ : NeZero (finiteDilogOrder γ) := finiteDilogOrder_neZero h
  let r := fiveTermRationalCharacteristic γ m k
  let s := fiveTermRationalCharacteristic γ u₁ u₂
  have hrow := ratVecAction_latticeCharacteristicLift_sub γ (finiteDilogOrder γ)
    (det_sub_one_eq_neg_finiteDilogOrder h) ![-k, m]
  change ratVecAction (γ : (Matrix (Fin 2) (Fin 2) ℤ)) r - r =
    (fun i => (![-k, m] i : ℚ)) at hrow
  have hk₁ : ((γ 0 0 : ℚ) - 1) * r 0 + (γ 0 1 : ℚ) * r 1 = (-k : ℤ) := by
    have heq := congrFun hrow 0
    simp only [Pi.sub_apply, ratVecAction, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.map_apply] at heq
    linear_combination heq
  have hk₂ : (γ 1 0 : ℚ) * r 0 + ((γ 1 1 : ℚ) - 1) * r 1 = m := by
    have heq := congrFun hrow 1
    simp only [Pi.sub_apply, ratVecAction, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.map_apply] at heq
    linear_combination heq
  rw [fiveTermBicharacter_eq_theta_rational h m k u₁ u₂,
    thetaBicharacter_eq_exp γ hk₁ hk₂
      (mem_gammaSubgroup_fiveTermRationalCharacteristic h u₁ u₂)]
  rfl
private theorem fiveTermResiduePhase_eq_bicharacter {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (m k u₁ u₂ : ℤ) :
    Complex.exp (2 * Real.pi * I *
        (-(fiveTermLatticeArgument γ τ m k : ℂ) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) +
          ((((γ 1 0 : ℤ) : ℂ) * fiveTermLatticeArgument γ τ m k +
              fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) * m) * fiveTermLatticeArgument γ τ u₁ u₂ /
            fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) +
            ((u₁ + 1 : ℤ) : ℂ) * (fiveTermLatticeArgument γ τ m k + m * (τ : ℂ))))) =
      fixedBicharacter γ (finiteDilogOrder γ) (fiveTermCharacteristicResidue γ m k)
        (fiveTermCharacteristicResidue γ u₁ u₂) := by
  let ρ : ℂ := τ
  let ε : ℂ := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ)
  let c : ℂ := γ 1 0
  let d : ℂ := γ 1 1
  let z : ℂ := fiveTermLatticeArgument γ τ m k
  let w : ℂ := fiveTermLatticeArgument γ τ u₁ u₂
  let s := fiveTermRationalCharacteristic γ u₁ u₂
  have hε : ε ≠ 0 := by
    dsimp [ε]
    rw [← ofReal_fltDenominator]
    exact_mod_cast h.fltDenominator_pos.ne'
  have hz : z / ε - z = (m : ℂ) * ρ + k := by
    dsimp [z, ε, ρ]
    rw [← ofReal_fltDenominator]
    exact_mod_cast fiveTermLatticeArgument_div_sub_self h m k
  have hw : w = (s 1 : ℂ) * ρ - (s 0 : ℂ) := by
    have heq := (fracSymplecticFormRat_fiveTermRationalCharacteristic
      h u₁ u₂).symm
    simp only [fracSymplecticFormRat] at heq
    dsimp [w, s, ρ]
    exact_mod_cast heq
  have halg := FiniteFiveTerm.residuePhase_algebra ρ ε c d z w
    (s 0 : ℂ) (s 1 : ℂ) m k u₁ hε hz
    hw
    (fiveTermRationalCharacteristic_second h u₁ u₂)
    (by simp [ε, c, d, ρ, fltDenominator])
  have hphase : -z / ε +
      (((c * z + ε * m) * w) / ε + (u₁ + 1 : ℤ) * (z + m * ρ)) =
      (-(k : ℂ) * (s 1 : ℂ) - (m : ℂ) * (s 0 : ℂ)) -
        (k : ℂ) * ((u₁ : ℂ) + 1) := by
    simpa [z, w, ε, c, ρ, add_assoc] using halg
  rw [fiveTermBicharacter_eq_exp_rational h m k u₁ u₂]
  apply exp_two_pi_I_eq_of_sub_intCast _ _ (-(k * (u₁ + 1)))
  change (-z / ε + (((c * z + ε * m) * w) / ε +
    (u₁ + 1 : ℤ) * (z + m * ρ))) -
      (((-(k : ℚ)) * s 1 - (m : ℚ) * s 0 : ℚ) : ℂ) = _
  rw [hphase]
  push_cast
  ring
theorem fiveTermWordKernelResidue_eq_of_types {bs : List ℤ} {τ : ℝ}
    (h : IsLetterWordFixedPoint bs τ) (m k u₁ u₂ v₁ v₂ : ℤ) :
    fiveTermWordKernelResidue bs (u₁ + 1) v₁ (fiveTermLatticeArgument (letterWord bs) τ u₁ u₂)
        (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂) τ m
        (fiveTermLatticeArgument (letterWord bs) τ m k) =
      fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ) /
          (2 * Real.pi * I * (1 - fltDenominator (letterWord bs : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℂ))) *
        fixedBicharacter (letterWord bs) (finiteDilogOrder (letterWord bs))
          (fiveTermCharacteristicResidue (letterWord bs) m k)
          (fiveTermCharacteristicResidue (letterWord bs) u₁ u₂) *
        ((if 0 ≤ fiveTermLatticeIndex (letterWord bs) m k then
            finiteDilogE (letterWord bs) τ (fiveTermCharacteristicResidue (letterWord bs) m k)
          else finiteDilogEMinus (letterWord bs) τ
            (fiveTermCharacteristicResidue (letterWord bs) m k)) /
          (if 0 ≤ fiveTermLatticeIndex (letterWord bs) (m + v₁) (k + v₂) then
            finiteDilogE (letterWord bs) τ
              (fiveTermCharacteristicResidue (letterWord bs) (m + v₁) (k + v₂))
          else finiteDilogEMinus (letterWord bs) τ
            (fiveTermCharacteristicResidue (letterWord bs) (m + v₁) (k + v₂)))) := by
  have hadd : (fiveTermLatticeArgument (letterWord bs) τ m k : ℂ) +
      (fiveTermLatticeArgument (letterWord bs) τ v₁ v₂ : ℂ) =
      (fiveTermLatticeArgument (letterWord bs) τ (m + v₁) (k + v₂) : ℂ) := by
    exact_mod_cast (fiveTermLatticeArgument_add (letterWord bs) τ m k v₁ v₂).symm
  have hnum := etaMultiplier_mul_faddeevWordContinued_latticeArgument h m k
  have hden := etaMultiplier_mul_faddeevWordContinued_latticeArgument h
    (m + v₁) (k + v₂)
  have hq : faddeevWordContinued bs m 0
        (fiveTermLatticeArgument (letterWord bs) τ m k) τ /
      faddeevWordContinued bs (m + v₁) 0
        (fiveTermLatticeArgument (letterWord bs) τ (m + v₁) (k + v₂)) τ =
      (if 0 ≤ fiveTermLatticeIndex (letterWord bs) m k then
          finiteDilogE (letterWord bs) τ
            (fiveTermCharacteristicResidue (letterWord bs) m k)
        else finiteDilogEMinus (letterWord bs) τ
          (fiveTermCharacteristicResidue (letterWord bs) m k)) /
      (if 0 ≤ fiveTermLatticeIndex (letterWord bs) (m + v₁) (k + v₂) then
          finiteDilogE (letterWord bs) τ
            (fiveTermCharacteristicResidue (letterWord bs) (m + v₁) (k + v₂))
        else finiteDilogEMinus (letterWord bs) τ
          (fiveTermCharacteristicResidue (letterWord bs) (m + v₁) (k + v₂))) := by
    calc
      _ = (etaMultiplier (letterWord bs) * _ : ℂ) /
          (etaMultiplier (letterWord bs) * _) :=
        (mul_div_mul_left _ _ (etaMultiplier_ne_zero (letterWord bs))).symm
      _ = _ := by rw [hnum, hden]
  unfold fiveTermWordKernelResidue
  rw [hadd, fiveTermResiduePhase_eq_bicharacter h.fixedPoint m k u₁ u₂, hq]
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
def fiveTermWindow (γ : SL(2, ℤ)) (a : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Ico (0 : ℤ) (γ 1 0)) ×ˢ
      (Finset.Icc (-(|a| + |1 - γ 1 1| * γ 1 0 + finiteDilogOrder γ))
        (|a| + |1 - γ 1 1| * γ 1 0 + finiteDilogOrder γ))).filter
    (fun x => a ≤ fiveTermLatticeIndex γ x.1 x.2 ∧
      fiveTermLatticeIndex γ x.1 x.2 < a + finiteDilogOrder γ)
theorem mem_fiveTermWindow {γ : SL(2, ℤ)} {τ : ℝ} (h : IsAttractiveFixedPoint γ τ)
    (a : ℤ) (x : ℤ × ℤ) :
    x ∈ fiveTermWindow γ a ↔
      0 ≤ x.1 ∧ x.1 < γ 1 0 ∧ a ≤ fiveTermLatticeIndex γ x.1 x.2 ∧
        fiveTermLatticeIndex γ x.1 x.2 < a + finiteDilogOrder γ := by
  have hc : 1 ≤ γ 1 0 := by have := h.lowerLeft_pos; omega
  simp only [fiveTermWindow, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx0, hxc⟩, _⟩, hlo, hhi⟩
    exact ⟨hx0, hxc, hlo, hhi⟩
  · rintro ⟨hx0, hxc, hlo, hhi⟩
    let q : ℤ := 1 - γ 1 1
    let c : ℤ := γ 1 0
    let N : ℤ := finiteDilogOrder γ
    let B : ℤ := |a| + |q| * c + N
    have habs : -|q| ≤ q ∧ q ≤ |q| := abs_le.mp le_rfl
    have hqlo : -(|q| * c) ≤ q * x.1 := by
      have h₁ := mul_nonneg (abs_nonneg q) (show 0 ≤ c - x.1 by omega)
      have h₂ := mul_nonneg (show 0 ≤ |q| + q by omega) hx0
      nlinarith
    have hqhi : q * x.1 ≤ |q| * c := by
      have h₁ := mul_nonneg (abs_nonneg q) (show 0 ≤ c - x.1 by omega)
      have h₂ := mul_nonneg (show 0 ≤ |q| - q by omega) hx0
      nlinarith
    have hS : fiveTermLatticeIndex γ x.1 x.2 = q * x.1 + c * x.2 := rfl
    have hB : -B ≤ c * x.2 ∧ c * x.2 ≤ B := by
      rw [hS] at hlo hhi
      have ha₁ := le_abs_self a
      have ha₂ := neg_abs_le a
      constructor <;> dsimp [B] <;> omega
    have hk : -B ≤ x.2 ∧ x.2 ≤ B := by
      have hc' : 0 ≤ c - 1 := by omega
      constructor
      · by_cases hx2 : x.2 ≤ 0
        · nlinarith [mul_nonneg hc' (show 0 ≤ -x.2 by omega)]
        · have hB0 : 0 ≤ B := by dsimp [B]; positivity
          omega
      · by_cases hx2 : 0 ≤ x.2
        · nlinarith [mul_nonneg hc' hx2]
        · have hB0 : 0 ≤ B := by dsimp [B]; positivity
          omega
    exact ⟨⟨⟨hx0, hxc⟩, by simpa [q, c, N, B] using hk⟩, hlo, hhi⟩
private theorem fiveTermCharacteristicResidue_rows_zero {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (s t : ℤ) :
    fiveTermCharacteristicResidue γ (s * (γ 0 0 - 1) + t * γ 1 0)
      (s * γ 0 1 + t * (γ 1 1 - 1)) = 0 :=
  (fiveTermCharacteristicResidue_eq_zero_iff h _ _).2 ⟨s, t, rfl, rfl⟩
private theorem fiveTerm_rows_shift {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (m k s t : ℤ) :
    fiveTermLatticeIndex γ (m + s * (γ 0 0 - 1) + t * γ 1 0)
        (k + s * γ 0 1 + t * (γ 1 1 - 1)) =
        fiveTermLatticeIndex γ m k + s * finiteDilogOrder γ ∧
      fiveTermCharacteristicResidue γ (m + s * (γ 0 0 - 1) + t * γ 1 0)
        (k + s * γ 0 1 + t * (γ 1 1 - 1)) =
        fiveTermCharacteristicResidue γ m k := by
  have hI := fiveTermLatticeIndex_add γ m k
    (s * (γ 0 0 - 1) + t * γ 1 0) (s * γ 0 1 + t * (γ 1 1 - 1))
  have hR := fiveTermCharacteristicResidue_add γ m k
    (s * (γ 0 0 - 1) + t * γ 1 0) (s * γ 0 1 + t * (γ 1 1 - 1))
  constructor
  · rw [fiveTermLatticeIndex_rows h] at hI
    simpa only [add_assoc] using hI
  · rw [fiveTermCharacteristicResidue_rows_zero h, add_zero] at hR
    simpa only [add_assoc] using hR
theorem fiveTermCharacteristicResidue_injOn {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (a : ℤ) :
    Set.InjOn (fun x : ℤ × ℤ => fiveTermCharacteristicResidue γ x.1 x.2)
      (fiveTermWindow γ a : Set (ℤ × ℤ)) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hxc, hxlo, hxhi⟩ := (mem_fiveTermWindow h a x).1 hx
  obtain ⟨hy0, hyc, hylo, hyhi⟩ := (mem_fiveTermWindow h a y).1 hy
  have hc : 0 < γ 1 0 := h.lowerLeft_pos
  have hN : 0 < (finiteDilogOrder γ : ℤ) := by exact_mod_cast finiteDilogOrder_pos h
  change fiveTermCharacteristicResidue γ x.1 x.2 =
    fiveTermCharacteristicResidue γ y.1 y.2 at hxy
  have hz : fiveTermCharacteristicResidue γ (x.1 - y.1) (x.2 - y.2) = 0 := by
    have hadd := fiveTermCharacteristicResidue_add γ (x.1 - y.1) (x.2 - y.2) y.1 y.2
    simp only [sub_add_cancel] at hadd
    rw [hxy] at hadd
    apply add_right_cancel (b := fiveTermCharacteristicResidue γ y.1 y.2)
    simpa only [zero_add] using hadd.symm
  obtain ⟨s, t, hfirst, hsecond⟩ :=
    (fiveTermCharacteristicResidue_eq_zero_iff h _ _).1 hz
  have hS : fiveTermLatticeIndex γ x.1 x.2 - fiveTermLatticeIndex γ y.1 y.2 =
      s * finiteDilogOrder γ := by
    have hsub : fiveTermLatticeIndex γ (x.1 - y.1) (x.2 - y.2) =
        fiveTermLatticeIndex γ x.1 x.2 - fiveTermLatticeIndex γ y.1 y.2 := by
      simp only [fiveTermLatticeIndex]
      ring
    rw [← hsub, hfirst, hsecond, fiveTermLatticeIndex_rows h]
  have hs : s = 0 := by
    by_contra hs0
    rcases lt_or_gt_of_ne hs0 with hsneg | hspos
    · have hsle : s ≤ -1 := by omega
      nlinarith [mul_nonneg (show 0 ≤ -s - 1 by omega) hN.le]
    · have hsge : 1 ≤ s := by omega
      nlinarith [mul_nonneg (show 0 ≤ s - 1 by omega) hN.le]
  have hdiff : x.1 - y.1 = t * γ 1 0 := by simpa [hs] using hfirst
  have hxdiff : x.1 - y.1 = 0 := by
    have hdvd : γ 1 0 ∣ x.1 - y.1 := ⟨t, by simpa [mul_comm] using hdiff⟩
    by_cases hpos : 0 ≤ x.1 - y.1
    · exact Int.eq_zero_of_dvd_of_nonneg_of_lt hpos (by omega) hdvd
    · have hneg : -(x.1 - y.1) = 0 :=
        Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (by omega) (dvd_neg.mpr hdvd)
      omega
  have ht : t = 0 := by
    have : t * γ 1 0 = 0 := by omega
    exact (mul_eq_zero.mp this).resolve_right hc.ne'
  apply Prod.ext
  · omega
  · exact sub_eq_zero.mp (by simpa [hs, ht] using hsecond)
private theorem fiveTermWindow_of_index_interval {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (a m k : ℤ)
    (hlo : a ≤ fiveTermLatticeIndex γ m k)
    (hhi : fiveTermLatticeIndex γ m k < a + finiteDilogOrder γ) :
    ∃ x ∈ fiveTermWindow γ a,
      fiveTermLatticeIndex γ x.1 x.2 = fiveTermLatticeIndex γ m k ∧
      fiveTermCharacteristicResidue γ x.1 x.2 =
        fiveTermCharacteristicResidue γ m k := by
  let c : ℤ := γ 1 0
  let t : ℤ := m / c
  have hc : 0 < c := h.lowerLeft_pos
  have hm : m - t * c = m % c := by
    have := Int.emod_add_mul_ediv m c
    calc
      m - t * c = m - c * (m / c) := by dsimp [t]; ring
      _ = m % c := by omega
  have hshift := fiveTerm_rows_shift h m k 0 (-t)
  have hI : fiveTermLatticeIndex γ (m - t * c) (k - t * (γ 1 1 - 1)) =
      fiveTermLatticeIndex γ m k := by
    simpa [c, sub_eq_add_neg] using hshift.1
  have hR : fiveTermCharacteristicResidue γ (m - t * c) (k - t * (γ 1 1 - 1)) =
      fiveTermCharacteristicResidue γ m k := by
    simpa [c, sub_eq_add_neg] using hshift.2
  refine ⟨(m - t * c, k - t * (γ 1 1 - 1)), ?_, hI, hR⟩
  apply (mem_fiveTermWindow h a _).2
  rw [hI, hm]
  exact ⟨Int.emod_nonneg _ hc.ne', Int.emod_lt_of_pos _ hc, hlo, hhi⟩
private theorem exists_mem_fiveTermWindow_residue_eq {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (a : ℤ) {g : Fin 2 → ZMod (finiteDilogOrder γ)}
    (hg : g ∈ finiteDilogGroup γ) :
    ∃ x ∈ fiveTermWindow γ a, fiveTermCharacteristicResidue γ x.1 x.2 = g := by
  obtain ⟨m, k, hr⟩ := exists_fiveTermCharacteristicResidue_eq h hg
  let N : ℤ := finiteDilogOrder γ
  have hN : 0 < N := by dsimp [N]; exact_mod_cast finiteDilogOrder_pos h
  let q : ℤ := -((fiveTermLatticeIndex γ m k - a) / N)
  let m' : ℤ := m + q * (γ 0 0 - 1)
  let k' : ℤ := k + q * γ 0 1
  have hshift := fiveTerm_rows_shift h m k q 0
  have hI : fiveTermLatticeIndex γ m' k' =
      (fiveTermLatticeIndex γ m k - a) % N + a := by
    calc
      _ = fiveTermLatticeIndex γ m k + q * N := by simpa [m', k', N] using hshift.1
      _ = _ := by
        have := Int.emod_add_mul_ediv (fiveTermLatticeIndex γ m k - a) N
        calc
          fiveTermLatticeIndex γ m k + q * N =
              fiveTermLatticeIndex γ m k -
                N * ((fiveTermLatticeIndex γ m k - a) / N) := by dsimp [q]; ring
          _ = _ := by omega
  have hR : fiveTermCharacteristicResidue γ m' k' = g := by
    simpa [m', k'] using hshift.2.trans hr
  have hlo : a ≤ fiveTermLatticeIndex γ m' k' := by
    rw [hI]
    have := Int.emod_nonneg (fiveTermLatticeIndex γ m k - a) hN.ne'
    omega
  have hhi : fiveTermLatticeIndex γ m' k' < a + finiteDilogOrder γ := by
    rw [hI]
    have := Int.emod_lt_of_pos (fiveTermLatticeIndex γ m k - a) hN
    omega
  obtain ⟨x, hx, _, hxR⟩ := fiveTermWindow_of_index_interval h a m' k' hlo hhi
  exact ⟨x, hx, hxR.trans hR⟩
theorem sum_fiveTermWindow {γ : SL(2, ℤ)} {τ : ℝ} (h : IsAttractiveFixedPoint γ τ)
    [NeZero (finiteDilogOrder γ)] (a : ℤ) (f : (Fin 2 → ZMod (finiteDilogOrder γ)) → ℂ) :
    (∑ x ∈ fiveTermWindow γ a, f (fiveTermCharacteristicResidue γ x.1 x.2)) =
      ∑ g : finiteDilogGroup γ, f g := by
  let F : ℤ × ℤ → finiteDilogGroup γ := fun x =>
    ⟨fiveTermCharacteristicResidue γ x.1 x.2,
      fiveTermCharacteristicResidue_mem h x.1 x.2⟩
  change (∑ x ∈ fiveTermWindow γ a, f (F x).1) =
    ∑ g ∈ (Finset.univ : Finset (finiteDilogGroup γ)), f g.1
  apply Finset.sum_bij (fun x _ => F x)
  · intro x hx
    exact Finset.mem_univ _
  · intro x hx y hy hxy
    apply fiveTermCharacteristicResidue_injOn h a hx hy
    exact congrArg Subtype.val hxy
  · intro g _
    obtain ⟨x, hx, hr⟩ := exists_mem_fiveTermWindow_residue_eq h a g.2
    exact ⟨x, hx, Subtype.ext hr⟩
  · intro x hx
    rfl
private theorem fiveTermWindow_index_transport {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (m k s q : ℤ)
    (hS : fiveTermLatticeIndex γ m k = s) :
    ∃ x ∈ fiveTermWindow γ (s + q * finiteDilogOrder γ),
      fiveTermLatticeIndex γ x.1 x.2 = s + q * finiteDilogOrder γ ∧
      fiveTermCharacteristicResidue γ x.1 x.2 =
        fiveTermCharacteristicResidue γ m k := by
  let m' : ℤ := m + q * (γ 0 0 - 1)
  let k' : ℤ := k + q * γ 0 1
  have hshift := fiveTerm_rows_shift h m k q 0
  have hI : fiveTermLatticeIndex γ m' k' = s + q * finiteDilogOrder γ := by
    simpa [m', k', hS] using hshift.1
  have hR : fiveTermCharacteristicResidue γ m' k' =
      fiveTermCharacteristicResidue γ m k := by
    simpa [m', k'] using hshift.2
  have hN : 0 < (finiteDilogOrder γ : ℤ) := by exact_mod_cast finiteDilogOrder_pos h
  obtain ⟨x, hx, hxI, hxR⟩ := fiveTermWindow_of_index_interval h
    (s + q * finiteDilogOrder γ) m' k' (by omega) (by omega)
  exact ⟨x, hx, hxI.trans hI, hxR.trans hR⟩
private theorem fiveTermWindow_index_fiber_image {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (s : ℤ) :
    ((fiveTermWindow γ s).filter
      (fun x => fiveTermLatticeIndex γ x.1 x.2 = s)).image
        (fun x => fiveTermCharacteristicResidue γ x.1 x.2) =
      ((fiveTermWindow γ (s - finiteDilogOrder γ)).filter
        (fun x => fiveTermLatticeIndex γ x.1 x.2 = s - finiteDilogOrder γ)).image
          (fun x => fiveTermCharacteristicResidue γ x.1 x.2) := by
  ext r
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyS, hyR⟩ := fiveTermWindow_index_transport h x.1 x.2 s (-1)
      (Finset.mem_filter.mp hx).2
    refine ⟨y, Finset.mem_filter.mpr ⟨?_, ?_⟩, hyR⟩
    · simpa only [neg_one_mul, sub_eq_add_neg] using hy
    · simpa only [neg_one_mul, sub_eq_add_neg] using hyS
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxS, hxR⟩ := fiveTermWindow_index_transport h y.1 y.2
      (s - finiteDilogOrder γ) 1 (Finset.mem_filter.mp hy).2
    refine ⟨x, Finset.mem_filter.mpr ⟨?_, ?_⟩, hxR⟩
    · simpa using hx
    · simpa using hxS
theorem sum_fiveTermWindow_index_sub {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) (s : ℤ) (f : (Fin 2 → ZMod (finiteDilogOrder γ)) → ℂ) :
    (∑ x ∈ fiveTermWindow γ s with fiveTermLatticeIndex γ x.1 x.2 = s,
        f (fiveTermCharacteristicResidue γ x.1 x.2)) =
      ∑ x ∈ fiveTermWindow γ (s - finiteDilogOrder γ) with
          fiveTermLatticeIndex γ x.1 x.2 = s - finiteDilogOrder γ,
        f (fiveTermCharacteristicResidue γ x.1 x.2) := by
  let R : ℤ × ℤ → Fin 2 → ZMod (finiteDilogOrder γ) :=
    fun x => fiveTermCharacteristicResidue γ x.1 x.2
  let A := (fiveTermWindow γ s).filter
    (fun x => fiveTermLatticeIndex γ x.1 x.2 = s)
  let B := (fiveTermWindow γ (s - finiteDilogOrder γ)).filter
    (fun x => fiveTermLatticeIndex γ x.1 x.2 = s - finiteDilogOrder γ)
  have himage : A.image R = B.image R := fiveTermWindow_index_fiber_image h s
  change (∑ x ∈ A, f (R x)) = ∑ x ∈ B, f (R x)
  calc
    _ = ∑ r ∈ A.image R, f r := (Finset.sum_image (by
      intro x hx y hy hxy
      exact fiveTermCharacteristicResidue_injOn h s
        (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy)).symm
    _ = ∑ r ∈ B.image R, f r := by rw [himage]
    _ = _ := Finset.sum_image (by
      intro x hx y hy hxy
      exact fiveTermCharacteristicResidue_injOn h (s - finiteDilogOrder γ)
        (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy)
private theorem fiveTerm_positive_complement {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) {u v : Fin 2 → ZMod (finiteDilogOrder γ)}
    (huv : u + v = 0) (v₁ v₂ : ℤ)
    (hvRes : fiveTermCharacteristicResidue γ v₁ v₂ = v)
    (hvBound : 1 ≤ fiveTermLatticeIndex γ v₁ v₂ ∧
      fiveTermLatticeIndex γ v₁ v₂ ≤ finiteDilogOrder γ) :
    ∃ u₁ u₂ : ℤ, fiveTermCharacteristicResidue γ u₁ u₂ = u ∧
      (0 ≤ fiveTermLatticeIndex γ u₁ u₂ ∧
        fiveTermLatticeIndex γ u₁ u₂ < finiteDilogOrder γ) ∧
      u₁ + v₁ = γ 0 0 - 1 ∧ u₂ + v₂ = γ 0 1 := by
  let a : ℤ := γ 0 0 - 1
  let b : ℤ := γ 0 1
  have hrow : fiveTermCharacteristicResidue γ a b = 0 := by
    simpa [a, b] using fiveTermCharacteristicResidue_rows_zero h 1 0
  have hresComp : fiveTermCharacteristicResidue γ (a - v₁) (b - v₂) = -v := by
    have hadd := fiveTermCharacteristicResidue_add γ (a - v₁) (b - v₂) v₁ v₂
    simp only [sub_add_cancel] at hadd
    rw [hrow, hvRes] at hadd
    exact eq_neg_of_add_eq_zero_left hadd.symm
  have hindexComp : fiveTermLatticeIndex γ (a - v₁) (b - v₂) =
      finiteDilogOrder γ - fiveTermLatticeIndex γ v₁ v₂ := by
    have hadd := fiveTermLatticeIndex_add γ (a - v₁) (b - v₂) v₁ v₂
    simp only [sub_add_cancel] at hadd
    rw [show fiveTermLatticeIndex γ a b = finiteDilogOrder γ by
      simpa [a, b] using fiveTermLatticeIndex_firstRow h] at hadd
    omega
  refine ⟨a - v₁, b - v₂, ?_, ?_, ?_, ?_⟩
  · rw [hresComp]
    simpa only [zero_sub] using (eq_neg_of_add_eq_zero_left huv).symm
  · rw [hindexComp]
    constructor <;> omega
  · dsimp [a]
    omega
  · dsimp [b]
    omega
theorem exists_fiveTerm_positive_representatives {γ : SL(2, ℤ)} {τ : ℝ}
    (h : IsAttractiveFixedPoint γ τ) {u v : Fin 2 → ZMod (finiteDilogOrder γ)}
    (hu : u ∈ finiteDilogGroup γ) (hv : v ∈ finiteDilogGroup γ) (hv0 : v ≠ 0) :
    ∃ u₁ u₂ v₁ v₂ : ℤ,
      fiveTermCharacteristicResidue γ u₁ u₂ = u ∧
      fiveTermCharacteristicResidue γ v₁ v₂ = v ∧
      (0 ≤ fiveTermLatticeIndex γ u₁ u₂ ∧ fiveTermLatticeIndex γ u₁ u₂ < finiteDilogOrder γ) ∧
      (1 ≤ fiveTermLatticeIndex γ v₁ v₂ ∧ fiveTermLatticeIndex γ v₁ v₂ ≤ finiteDilogOrder γ) ∧
      (u = 0 → u₁ = 0 ∧ u₂ = 0) ∧
      (u + v = 0 → u₁ + v₁ = γ 0 0 - 1 ∧ u₂ + v₂ = γ 0 1) := by
  obtain ⟨⟨v₁, v₂⟩, hvWindow, hvRes⟩ :=
    exists_mem_fiveTermWindow_residue_eq h 1 hv
  obtain ⟨_, _, hvLo, hvHi⟩ := (mem_fiveTermWindow h 1 (v₁, v₂)).1 hvWindow
  simp only at hvLo hvHi
  have hN := finiteDilogOrder_pos h
  have hvBound : 1 ≤ fiveTermLatticeIndex γ v₁ v₂ ∧
      fiveTermLatticeIndex γ v₁ v₂ ≤ finiteDilogOrder γ := by omega
  by_cases hu0 : u = 0
  · refine ⟨0, 0, v₁, v₂, ?_, hvRes, ?_, hvBound, ?_, ?_⟩
    · simpa [hu0] using fiveTermCharacteristicResidue_rows_zero h 0 0
    · simp only [fiveTermLatticeIndex, zero_add, mul_zero]
      exact ⟨le_refl 0, by exact_mod_cast hN⟩
    · exact fun _ => ⟨rfl, rfl⟩
    · intro huv0
      exact (hv0 (by simpa [hu0] using huv0)).elim
  · by_cases huv0 : u + v = 0
    · obtain ⟨u₁, u₂, huRes, huBound, huSum1, huSum2⟩ :=
        fiveTerm_positive_complement h huv0 v₁ v₂ hvRes hvBound
      refine ⟨u₁, u₂, v₁, v₂, huRes, hvRes, huBound, hvBound, ?_, ?_⟩
      · exact fun hu => (hu0 hu).elim
      · exact fun _ => ⟨huSum1, huSum2⟩
    · obtain ⟨⟨u₁, u₂⟩, huWindow, huRes⟩ :=
        exists_mem_fiveTermWindow_residue_eq h 0 hu
      obtain ⟨_, _, huLo, huHi⟩ := (mem_fiveTermWindow h 0 (u₁, u₂)).1 huWindow
      simp only at huLo huHi
      refine ⟨u₁, u₂, v₁, v₂, huRes, hvRes, ?_, hvBound, ?_, ?_⟩
      · exact ⟨huLo, by simpa only [zero_add] using huHi⟩
      · exact fun hu => (hu0 hu).elim
      · exact fun huv => (huv0 huv).elim
end SIC
end
end
