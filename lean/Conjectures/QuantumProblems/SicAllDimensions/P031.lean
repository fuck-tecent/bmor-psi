import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Conjectures.QuantumProblems.SicAllDimensions.P018
import Conjectures.QuantumProblems.SicAllDimensions.P028
import Conjectures.QuantumProblems.SicAllDimensions.P030

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology MatrixGroups
namespace SIC
def fiveTermResidueUHP (γ : SL(2, ℤ)) (ℓ p : ℤ) (w y τ : ℂ) (N : ℤ) (j : ℕ) : ℂ :=
  fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
      (qPochhammer (((N : ℂ) + 1) * τ) τ / qPochhammer ((p : ℂ) * τ + y + N * τ) τ) *
      (qPochhammer (y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - j * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) /
        (qPochhammerFin (j : ℤ) (-(j : ℂ) * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
          qPochhammer (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ))) *
      Complex.exp (2 * π * I *
        ((N : ℂ) * ((ℓ : ℂ) * τ + w) + (j : ℂ) * (w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ))) /
    (-2 * π * I)
private lemma fiveTermPole_qPochhammer_denominator (γ : SL(2, ℤ)) (p m k : ℤ)
    (y τ : ℂ) (j : ℕ) (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    qPochhammer (faddeevModularUHPPole γ τ k j + y + ((m : ℂ) + p) * τ) τ =
      qPochhammer ((p : ℂ) * τ + y + (faddeevModularUHPIndex γ m k j : ℂ) * τ) τ := by
  have hs := faddeevModularUHPPole_add_index γ τ hε m k j
  calc
    _ = qPochhammer (((p : ℂ) * τ + y +
        (faddeevModularUHPIndex γ m k j : ℂ) * τ) +
        ((k * γ 1 1 - (j : ℤ) * γ 0 1 : ℤ) : ℂ)) τ := by
          congr 1; linear_combination hs
    _ = _ := qPochhammer_add_intCast _ τ _
private lemma fiveTermPole_qPochhammer_numerator (γ : SL(2, ℤ)) (m k : ℤ)
    (τ : ℂ) (j : ℕ) (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    qPochhammer (faddeevModularUHPPole γ τ k j + ((m : ℂ) + 1) * τ) τ =
      qPochhammer (((faddeevModularUHPIndex γ m k j : ℂ) + 1) * τ) τ := by
  convert fiveTermPole_qPochhammer_denominator γ 1 m k 0 τ j hε using 1 <;> ring_nf
private lemma fiveTermPole_exp (γ : SL(2, ℤ)) (ℓ m k : ℤ)
    (w τ : ℂ) (j : ℕ) (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    Complex.exp (2 * π * I *
      (((((γ 1 0 : ℤ) : ℂ) * faddeevModularUHPPole γ τ k j +
          fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) * w /
          fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) +
        ℓ * (faddeevModularUHPPole γ τ k j + m * τ))) =
      Complex.exp (2 * π * I *
        ((faddeevModularUHPIndex γ m k j : ℂ) * ((ℓ : ℂ) * τ + w) +
          (j : ℂ) * (w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ))) := by
  apply exp_two_pi_I_eq_of_sub_intCast _ _
    (ℓ * (k * γ 1 1 - (j : ℤ) * γ 0 1))
  rw [faddeevModularUHPPole_linear γ τ hε m k j,
    faddeevModularUHPPole_add_index γ τ hε m k j]
  field_simp [hε]
  push_cast
  ring
set_option maxHeartbeats 600000 in
private lemma fiveTerm_regular_continuous (γ : SL(2, ℤ)) (ℓ p m k : ℤ)
    (w y τ : ℂ) (j : ℕ) (hτ : 0 < τ.im)
    (hden : qPochhammer ((p : ℂ) * τ + y +
      (faddeevModularUHPIndex γ m k j : ℂ) * τ) τ ≠ 0) :
    ContinuousAt (fun z =>
      qPochhammer (z + ((m : ℂ) + 1) * τ) τ /
        qPochhammer (z + y + ((m : ℂ) + p) * τ) τ *
        Complex.exp (2 * π * I *
          ((((γ 1 0 : ℤ) : ℂ) * z + fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) * w /
              fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ * (z + m * τ))))
      (faddeevModularUHPPole γ τ k j) := by
  have hε := fltDenominator_ne_zero_of_im_ne_zero γ (ne_of_gt hτ)
  have hden' := fiveTermPole_qPochhammer_denominator γ p m k y τ j hε
  have hn : ContinuousAt (fun z => qPochhammer (z + ((m : ℂ) + 1) * τ) τ)
      (faddeevModularUHPPole γ τ k j) :=
    (qPochhammer_continuous τ hτ).continuousAt.comp (by fun_prop)
  have hd : ContinuousAt (fun z => qPochhammer (z + y + ((m : ℂ) + p) * τ) τ)
      (faddeevModularUHPPole γ τ k j) :=
    (qPochhammer_continuous τ hτ).continuousAt.comp (by fun_prop)
  have he : ContinuousAt (fun z => Complex.exp (2 * π * I *
      ((((γ 1 0 : ℤ) : ℂ) * z + fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) * w /
          fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ * (z + m * τ))))
      (faddeevModularUHPPole γ τ k j) := by fun_prop
  exact (hn.div hd (ne_of_eq_of_ne hden' hden)).mul he
private lemma fiveTerm_regular_residue_value (γ : SL(2, ℤ)) (ℓ p m k : ℤ)
    (w y τ : ℂ) (j : ℕ) (hτ : 0 < τ.im) :
    (qPochhammer (faddeevModularUHPPole γ τ k j + ((m : ℂ) + 1) * τ) τ /
        qPochhammer (faddeevModularUHPPole γ τ k j + y + ((m : ℂ) + p) * τ) τ *
        Complex.exp (2 * π * I *
          ((((γ 1 0 : ℤ) : ℂ) * faddeevModularUHPPole γ τ k j +
              fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) * w /
              fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
            ℓ * (faddeevModularUHPPole γ τ k j + m * τ)))) *
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
      (qPochhammer (y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) /
          (-2 * π * I * qPochhammer (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
            (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) *
        (qPochhammerFin (j : ℤ)
            (y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ -
              (j : ℂ) * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) /
          qPochhammerFin (j : ℤ) (-(j : ℂ) * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
            (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ))) =
      fiveTermResidueUHP γ ℓ p w y τ (faddeevModularUHPIndex γ m k j) j := by
  have hε := fltDenominator_ne_zero_of_im_ne_zero γ (ne_of_gt hτ)
  have hnum := fiveTermPole_qPochhammer_numerator γ m k τ j hε
  have hden := fiveTermPole_qPochhammer_denominator γ p m k y τ j hε
  rw [hnum, hden, fiveTermPole_exp γ ℓ m k w τ j hε]
  have hfin := qPochhammerFin_natCast_mul_qPochhammer_add j
    (y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ -
      (j : ℂ) * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (flt_im_pos γ hτ)
  have harg : y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ -
      (j : ℂ) * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
      (j : ℂ) * flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by ring
  rw [harg] at hfin
  unfold fiveTermResidueUHP
  rw [← hfin]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring
theorem tendsto_fiveTermKernelUHP_residue (γ : SL(2, ℤ)) (ℓ p : ℤ) (w y τ : ℂ)
    (hτ : 0 < τ.im) (m k : ℤ) (j : ℕ)
    (hden : qPochhammer ((p : ℂ) * τ + y + (faddeevModularUHPIndex γ m k j : ℂ) * τ) τ ≠ 0) :
    Tendsto (fun z => (z - faddeevModularUHPPole γ τ k j) *
      fiveTermKernelUHP γ ℓ p w y τ m z)
      (𝓝[≠] (faddeevModularUHPPole γ τ k j))
      (𝓝 (fiveTermResidueUHP γ ℓ p w y τ (faddeevModularUHPIndex γ m k j) j)) := by
  let g : ℂ → ℂ := fun z =>
    qPochhammer (z + ((m : ℂ) + 1) * τ) τ /
      qPochhammer (z + y + ((m : ℂ) + p) * τ) τ *
      Complex.exp (2 * π * I *
        ((((γ 1 0 : ℤ) : ℂ) * z + fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ * m) * w /
          fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ * (z + m * τ)))
  have hε := fltDenominator_ne_zero_of_im_ne_zero γ (ne_of_gt hτ)
  have hg : ContinuousAt g (faddeevModularUHPPole γ τ k j) :=
    fiveTerm_regular_continuous γ ℓ p m k w y τ j hτ hden
  have hres := tendsto_mul_qPochhammer_quotient_residue_div g y
    (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (flt_im_pos γ hτ) hε j k hg
  convert hres using 1
  · ext z
    rw [fiveTermKernelUHP_eq]
    rfl
  · rfl
  · exact congrArg nhds (fiveTerm_regular_residue_value γ ℓ p m k w y τ j hτ).symm
def fiveTermPoles (γ : SL(2, ℤ)) (m : ℤ) : Set (ℤ × ℕ) :=
  {kj | 0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2}
private lemma fiveTermIndex_division (γ : SL(2, ℤ)) (hc : 0 < γ 1 0)
    (N j : ℕ) :
    faddeevModularUHPIndex γ
      (((((N : ℤ) + (j : ℤ) * γ 0 0) % γ 1 0).toNat : ℕ) : ℤ)
      (((N : ℤ) + (j : ℤ) * γ 0 0) / γ 1 0) j = N := by
  have hrem : 0 ≤ ((N : ℤ) + (j : ℤ) * γ 0 0) % γ 1 0 :=
    Int.emod_nonneg _ (ne_of_gt hc)
  have hdiv := Int.emod_add_mul_ediv ((N : ℤ) + (j : ℤ) * γ 0 0) (γ 1 0)
  dsimp [faddeevModularUHPIndex]
  rw [Int.toNat_of_nonneg hrem]
  linear_combination hdiv
private lemma fiveTermIndex_inverse (γ : SL(2, ℤ)) (hc : 0 < γ 1 0)
    (m : Fin (γ 1 0).toNat) (k : ℤ) (j : ℕ)
    (hN : 0 ≤ faddeevModularUHPIndex γ ((m : ℕ) : ℤ) k j) :
    (((faddeevModularUHPIndex γ ((m : ℕ) : ℤ) k j).toNat : ℤ) +
      (j : ℤ) * γ 0 0) / γ 1 0 = k ∧
    (((faddeevModularUHPIndex γ ((m : ℕ) : ℤ) k j).toNat : ℤ) +
      (j : ℤ) * γ 0 0) % γ 1 0 = m := by
  apply (Int.ediv_emod_unique hc).2
  refine ⟨?_, by exact_mod_cast Nat.zero_le m.val, ?_⟩
  · rw [Int.toNat_of_nonneg hN]
    dsimp [faddeevModularUHPIndex]
    ring
  · have hcNat : ((γ 1 0).toNat : ℤ) = γ 1 0 :=
      Int.toNat_of_nonneg (le_of_lt hc)
    have hmLt : ((m : ℕ) : ℤ) < ((γ 1 0).toNat : ℤ) := by
      exact_mod_cast m.isLt
    exact lt_of_lt_of_eq hmLt hcNat
def fiveTermPoleEquiv (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) :
    (Σ m : Fin (γ 1 0).toNat, fiveTermPoles γ ((m : ℕ) : ℤ)) ≃ ℕ × ℕ where
  toFun x := ((faddeevModularUHPIndex γ ((x.1 : ℕ) : ℤ) x.2.1.1 x.2.1.2).toNat, x.2.1.2)
  invFun Nj :=
    ⟨⟨((Nj.1 + (Nj.2 : ℤ) * γ 0 0) % γ 1 0).toNat, by
        exact (Int.toNat_lt_toNat hc).2 (Int.emod_lt_of_pos _ hc)⟩,
      ⟨((Nj.1 + (Nj.2 : ℤ) * γ 0 0) / γ 1 0, Nj.2), by
        change 0 ≤ faddeevModularUHPIndex γ
          (((((Nj.1 : ℤ) + (Nj.2 : ℤ) * γ 0 0) % γ 1 0).toNat : ℕ) : ℤ)
          (((Nj.1 : ℤ) + (Nj.2 : ℤ) * γ 0 0) / γ 1 0) Nj.2
        rw [fiveTermIndex_division γ hc]
        exact_mod_cast Nat.zero_le Nj.1⟩⟩
  left_inv := by
    intro x
    rcases x with ⟨m, ⟨⟨k, j⟩, hN⟩⟩
    obtain ⟨hk, hm⟩ := fiveTermIndex_inverse γ hc m k j hN
    apply Sigma.subtype_ext
    · apply Fin.ext
      simpa only [Int.toNat_natCast] using congrArg Int.toNat hm
    · simp only [hk]
  right_inv := by
    intro Nj
    rcases Nj with ⟨N, j⟩
    simp only [fiveTermIndex_division γ hc, Int.toNat_natCast]
theorem hasSum_fiveTermResidueUHP (γ : SL(2, ℤ)) (ℓ p : ℤ) (w y τ : ℂ)
    (hτ : 0 < τ.im) (hu : 0 < ((ℓ : ℂ) * τ + w).im)
    (hv : 0 < ((y + w) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im)
    (ha : qPochhammer ((p : ℂ) * τ + y) τ ≠ 0) :
    HasSum (fun Nj : ℕ × ℕ => fiveTermResidueUHP γ ℓ p w y τ Nj.1 Nj.2)
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
          (qPochhammer τ τ / qPochhammer (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) *
          (faddeevModularUHP γ (p + ℓ) 0 (w + y) τ /
            (faddeevModularUHP γ p 0 y τ * faddeevModularUHP γ ℓ 1 w τ)) /
        (-2 * π * I)) := by
  have hσ := flt_im_pos γ hτ
  have hbv : 0 < (y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
      w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im := by
    simpa only [add_div] using hv
  have hs := (hasSum_qPochhammer_residue_series
    ((p : ℂ) * τ + y) (y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    ((ℓ : ℂ) * τ + w) (w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    τ (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    hτ hσ hu hbv ha).div_const (-2 * π * I)
  convert hs using 1
  · funext Nj
    simp only [fiveTermResidueUHP, Int.cast_natCast]
  · unfold faddeevModularUHP
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_add, Int.cast_one, one_mul]
    have hA : w + y + ((p : ℂ) + (ℓ : ℂ)) * τ =
        (p : ℂ) * τ + y + ((ℓ : ℂ) * τ + w) := by ring
    have hB : y + (p : ℂ) * τ = (p : ℂ) * τ + y := by ring
    have hC : w + (ℓ : ℂ) * τ = (ℓ : ℂ) * τ + w := by ring
    have hD : (w + y) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
        y / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
          w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by ring
    rw [hA, hB, hC, hD]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring_nf
theorem hasSum_fiveTermResidueUHP_poles (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (ℓ p : ℤ)
    (w y τ : ℂ) (hτ : 0 < τ.im) (hu : 0 < ((ℓ : ℂ) * τ + w).im)
    (hv : 0 < ((y + w) / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).im)
    (ha : qPochhammer ((p : ℂ) * τ + y) τ ≠ 0) :
    HasSum (fun x : Σ m : Fin (γ 1 0).toNat, fiveTermPoles γ ((m : ℕ) : ℤ) =>
        fiveTermResidueUHP γ ℓ p w y τ
          (faddeevModularUHPIndex γ ((x.1 : ℕ) : ℤ) x.2.1.1 x.2.1.2) x.2.1.2)
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
          (qPochhammer τ τ / qPochhammer (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) *
          (faddeevModularUHP γ (p + ℓ) 0 (w + y) τ /
            (faddeevModularUHP γ p 0 y τ * faddeevModularUHP γ ℓ 1 w τ)) /
        (-2 * π * I)) := by
  have hs := (fiveTermPoleEquiv γ hc).hasSum_iff.mpr
    (hasSum_fiveTermResidueUHP γ ℓ p w y τ hτ hu hv ha)
  convert hs using 1
  funext x
  have hN : 0 ≤ faddeevModularUHPIndex γ ((x.1 : ℕ) : ℤ) x.2.1.1 x.2.1.2 := x.2.2
  change fiveTermResidueUHP γ ℓ p w y τ
      (faddeevModularUHPIndex γ ((x.1 : ℕ) : ℤ) x.2.1.1 x.2.1.2) x.2.1.2 =
    fiveTermResidueUHP γ ℓ p w y τ
      (((faddeevModularUHPIndex γ ((x.1 : ℕ) : ℤ) x.2.1.1 x.2.1.2).toNat : ℕ) : ℤ) x.2.1.2
  rw [Int.toNat_of_nonneg hN]
def fiveTermResidueSumUHP (γ : SL(2, ℤ)) (ℓ p : ℤ) (w y τ : ℂ)
    (F : FiveTermIndex γ → Finset (ℤ × ℕ)) : ℂ :=
  ∑ m : FiveTermIndex γ, ∑ kj ∈ F m,
    fiveTermResidueUHP γ ℓ p w y τ
      (faddeevModularUHPIndex γ ((m : ℕ) : ℤ) kj.1 kj.2) kj.2
theorem differentiable_fiveTermResidueSumUHP (γ : SL(2, ℤ)) (ℓ p : ℤ) (y τ : ℂ)
    (F : FiveTermIndex γ → Finset (ℤ × ℕ)) :
    Differentiable ℂ (fun w => fiveTermResidueSumUHP γ ℓ p w y τ F) := by
  unfold fiveTermResidueSumUHP
  apply Differentiable.fun_sum
  intro m _
  apply Differentiable.fun_sum
  intro kj _
  unfold fiveTermResidueUHP
  fun_prop
end SIC
end
end

section
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology MatrixGroups
namespace SIC
private lemma fiveTerm_closedRectangle_isCompact (x X a b : ℝ) :
    IsCompact (Icc x X ×ℂ Icc a b) := isCompact_Icc.reProdIm isCompact_Icc
theorem exists_finset_fiveTermPoles_in_rectangle
    (γ : SL(2, ℤ)) (m : ℤ) (τ : ℂ) (hτ : 0 < τ.im)
    (x X a b : ℝ) :
    ∃ S : Finset (ℤ × ℕ), ∀ kj : ℤ × ℕ,
      kj ∈ S ↔ 0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 ∧
        x < (faddeevModularUHPPole γ τ kj.1 kj.2).re ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).re < X ∧
        a < (faddeevModularUHPPole γ τ kj.1 kj.2).im ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).im < b := by
  let A : Set ℂ := Icc x X ×ℂ Icc a b
  let D : Set ℂ := {z | qPochhammer
    (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) = 0}
  let pole : ℤ × ℕ → ℂ := fun kj => faddeevModularUHPPole γ τ kj.1 kj.2
  let T : Set (ℤ × ℕ) := {kj | 0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 ∧
    x < (pole kj).re ∧ (pole kj).re < X ∧ a < (pole kj).im ∧ (pole kj).im < b}
  have hAD : (A ∩ D).Finite :=
    finite_qPochhammer_div_zeros_inter_compact γ τ hτ
      (fiveTerm_closedRectangle_isCompact x X a b)
  have hpre : (pole ⁻¹' (A ∩ D)).Finite :=
    hAD.preimage (fun _ _ _ _ h => faddeevModularUHPPole_injective γ τ hτ h)
  have hsub : T ⊆ pole ⁻¹' (A ∩ D) := by
    intro kj hkj
    rcases hkj with ⟨_, hx, hX, ha, hb⟩
    refine ⟨⟨⟨hx.le, hX.le⟩, ⟨ha.le, hb.le⟩⟩, ?_⟩
    exact (qPochhammer_div_fltDenominator_eq_zero_iff γ τ hτ (pole kj)).mpr
      ⟨kj.1, kj.2, rfl⟩
  refine ⟨(hpre.subset hsub).toFinset, ?_⟩
  intro kj
  simp only [Set.Finite.mem_toFinset, T, Set.mem_ofPred_eq, pole]
private lemma finite_fiveTerm_denominatorZeros_in_rectangle
    (γ : SL(2, ℤ)) (m p : ℤ) (y τ : ℂ) (hτ : 0 < τ.im)
    (x X a b : ℝ) :
    ((Icc x X ×ℂ Icc a b) ∩
      ({z | qPochhammer (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) = 0} ∪
       {z | qPochhammer (z + y + ((m + p : ℤ) : ℂ) * τ) τ = 0})).Finite := by
  have hR := finite_qPochhammer_div_zeros_inter_compact γ τ hτ
    (fiveTerm_closedRectangle_isCompact x X a b)
  have hL := finite_qPochhammer_add_int_mul_zeros_inter_compact τ y hτ (m + p)
    (fiveTerm_closedRectangle_isCompact x X a b)
  rw [inter_union_distrib_left]
  exact hR.union hL
private lemma fiveTerm_no_genuine_pole_off_image
    (γ : SL(2, ℤ)) (p m : ℤ) (y τ : ℂ) (hτ : 0 < τ.im)
    (x X a b : ℝ)
    (hP : ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, u ∈ Icc x X ×ℂ Icc a b →
      x < u.re ∧ u.re < X ∧ a < u.im ∧ u.im < b)
    (hL : ∀ z ∈ Icc x X ×ℂ Icc a b, z + y ∉ faddeevModularUHPZeros γ (m + p) τ)
    (S : Finset (ℤ × ℕ))
    (hS : ∀ kj : ℤ × ℕ,
      kj ∈ S ↔ 0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 ∧
        x < (faddeevModularUHPPole γ τ kj.1 kj.2).re ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).re < X ∧
        a < (faddeevModularUHPPole γ τ kj.1 kj.2).im ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).im < b)
    (z : ℂ) (hz : z ∈ Icc x X ×ℂ Icc a b)
    (hnot : z ∉ S.image (fun kj => faddeevModularUHPPole γ τ kj.1 kj.2)) :
    z ∉ faddeevModularUHPPoles γ (m + 1) τ ∧
      z + y ∉ faddeevModularUHPZeros γ (m + p) τ := by
  constructor
  · intro hp
    obtain ⟨k, j, hpole, hN⟩ := (mem_faddeevModularUHPPoles_iff γ m hτ).mp hp
    obtain ⟨hxr, hzr, hza, hzb⟩ := hP z hp hz
    have hkj : (k, j) ∈ S := by
      apply (hS (k, j)).mpr
      simpa [hpole] using (show 0 ≤ faddeevModularUHPIndex γ m k j ∧
        x < z.re ∧ z.re < X ∧ a < z.im ∧ z.im < b from
          ⟨hN, hxr, hzr, hza, hzb⟩)
    exact hnot (Finset.mem_image.mpr ⟨(k, j), hkj, hpole.symm⟩)
  · exact hL z hz
private lemma eventually_differentiableAt_kernelUHP
    (γ : SL(2, ℤ)) (ℓ p m : ℤ) (w y τ e : ℂ) (hτ : 0 < τ.im) :
    ∀ᶠ z in 𝓝[≠] e, DifferentiableAt ℂ
      (fiveTermKernelUHP γ ℓ p w y τ m) z := by
  filter_upwards [eventually_qPochhammer_div_fltDenominator_ne_zero γ τ hτ e,
    eventually_qPochhammer_add_int_mul_ne_zero τ y hτ (m + p) e]
    with z hR hL
  apply differentiableAt_fiveTermKernelUHP γ ℓ p w y τ hτ m z hR
  convert hL using 1; push_cast; ring
private lemma fiveTerm_differentiableOn_off_denominators
    (γ : SL(2, ℤ)) (ℓ p m : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im) :
    DifferentiableOn ℂ (fiveTermKernelUHP γ ℓ p w y τ m)
      {z | qPochhammer (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) ≠ 0 ∧
        qPochhammer (z + y + ((m + p : ℤ) : ℂ) * τ) τ ≠ 0} := by
  intro z hz
  apply (differentiableAt_fiveTermKernelUHP γ ℓ p w y τ hτ m z hz.1
    (by convert hz.2 using 1; push_cast; ring)).differentiableWithinAt
private lemma fiveTerm_finite_exception_cover {A D : Set ℂ} (hF : (A ∩ D).Finite)
    (P : Finset ℂ) :
    A ∩ D ⊆ (P : Set ℂ) ∪ ((hF.toFinset \ P : Finset ℂ) : Set ℂ) := by
  intro z hz
  by_cases hp : z ∈ P
  · exact Or.inl hp
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨hF.mem_toFinset.mpr hz, hp⟩)
private lemma exists_fiveTerm_rectangle_removable_set
    (γ : SL(2, ℤ)) (ℓ p m : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im)
    (x X a b : ℝ)
    (hP : ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, u ∈ Icc x X ×ℂ Icc a b →
      x < u.re ∧ u.re < X ∧ a < u.im ∧ u.im < b)
    (hL : ∀ z ∈ Icc x X ×ℂ Icc a b, z + y ∉ faddeevModularUHPZeros γ (m + p) τ)
    (S : Finset (ℤ × ℕ))
    (hS : ∀ kj : ℤ × ℕ,
      kj ∈ S ↔ 0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 ∧
        x < (faddeevModularUHPPole γ τ kj.1 kj.2).re ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).re < X ∧
        a < (faddeevModularUHPPole γ τ kj.1 kj.2).im ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).im < b) :
    ∃ E : Finset ℂ,
      Disjoint (S.image (fun kj => faddeevModularUHPPole γ τ kj.1 kj.2)) E ∧
      DifferentiableOn ℂ (fiveTermKernelUHP γ ℓ p w y τ m)
        ((Icc x X ×ℂ Icc a b) \
          (((S.image (fun kj => faddeevModularUHPPole γ τ kj.1 kj.2) : Finset ℂ) : Set ℂ) ∪ E)) ∧
      (∀ e ∈ E, ∀ᶠ z in 𝓝[≠] e,
        DifferentiableAt ℂ (fiveTermKernelUHP γ ℓ p w y τ m) z) ∧
      (∀ e ∈ E, IsBoundedUnder (· ≤ ·) (𝓝[≠] e)
        (fun z => ‖fiveTermKernelUHP γ ℓ p w y τ m z‖)) := by
  let A : Set ℂ := Icc x X ×ℂ Icc a b
  let D : Set ℂ :=
    {z | qPochhammer (z / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ) = 0} ∪
    {z | qPochhammer (z + y + ((m + p : ℤ) : ℂ) * τ) τ = 0}
  let pole : ℤ × ℕ → ℂ := fun kj => faddeevModularUHPPole γ τ kj.1 kj.2
  have hF : (A ∩ D).Finite :=
    finite_fiveTerm_denominatorZeros_in_rectangle γ m p y τ hτ x X a b
  let E : Finset ℂ := hF.toFinset \ S.image pole
  have hcover : A ∩ D ⊆ (S.image pole : Set ℂ) ∪ E :=
    fiveTerm_finite_exception_cover hF (S.image pole)
  have hEmem (e : ℂ) (heE : e ∈ E) : e ∈ A ∧ e ∉ S.image pole := by
    have h := Finset.mem_sdiff.mp heE
    exact ⟨(hF.mem_toFinset.mp h.1).1, h.2⟩
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro e heS heE
    exact (hEmem e heE).2 heS
  · apply (fiveTerm_differentiableOn_off_denominators γ ℓ p m w y τ hτ).mono
    intro z hz
    have hnotD : z ∉ D := fun hD => hz.2 (hcover ⟨hz.1, hD⟩)
    exact ⟨fun h => hnotD (Or.inl h), fun h => hnotD (Or.inr h)⟩
  · intro e heE
    exact eventually_differentiableAt_kernelUHP γ ℓ p m w y τ e hτ
  · intro e heE
    obtain ⟨heA, henot⟩ := hEmem e heE
    obtain ⟨heR, heL⟩ := fiveTerm_no_genuine_pole_off_image
      γ p m y τ hτ x X a b hP hL S hS e heA henot
    exact isBoundedUnder_fiveTermKernelUHP_punctured
      γ ℓ p m w y τ e hτ heR heL
private lemma fiveTerm_residue_limit_on_pole_image
    (γ : SL(2, ℤ)) (ℓ p m : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im)
    (hden : qPochhammer ((p : ℂ) * τ + y) τ ≠ 0)
    (S : Finset (ℤ × ℕ))
    (hS : ∀ kj ∈ S, 0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2) :
    ∀ z ∈ S.image (fun kj => faddeevModularUHPPole γ τ kj.1 kj.2),
      Tendsto (fun ζ => (ζ - z) * fiveTermKernelUHP γ ℓ p w y τ m ζ)
        (𝓝[≠] z) (𝓝 (fiveTermResidueUHP γ ℓ p w y τ
          (faddeevModularUHPIndex γ m
            (Function.invFun (fun kj : ℤ × ℕ =>
              faddeevModularUHPPole γ τ kj.1 kj.2) z).1
            (Function.invFun (fun kj : ℤ × ℕ =>
              faddeevModularUHPPole γ τ kj.1 kj.2) z).2)
          (Function.invFun (fun kj : ℤ × ℕ =>
            faddeevModularUHPPole γ τ kj.1 kj.2) z).2)) := by
  have hleft := Function.leftInverse_invFun (faddeevModularUHPPole_injective γ τ hτ)
  intro z hz
  obtain ⟨⟨k, j⟩, hkj, rfl⟩ := Finset.mem_image.mp hz
  have hN := hS (k, j) hkj
  have hden' := qPochhammer_add_intCast_mul_ne_zero
    (faddeevModularUHPIndex γ m k j) ((p : ℂ) * τ + y) τ hN hτ hden
  simp only [hleft (k, j)]
  exact tendsto_fiveTermKernelUHP_residue γ ℓ p w y τ hτ m k j hden'
private lemma fiveTerm_pole_image_inside_rectangle (γ : SL(2, ℤ)) (τ : ℂ)
    (S : Finset (ℤ × ℕ)) (x X a b : ℝ)
    (hS : ∀ kj ∈ S,
      x < (faddeevModularUHPPole γ τ kj.1 kj.2).re ∧
      (faddeevModularUHPPole γ τ kj.1 kj.2).re < X ∧
      a < (faddeevModularUHPPole γ τ kj.1 kj.2).im ∧
      (faddeevModularUHPPole γ τ kj.1 kj.2).im < b) :
    ∀ z ∈ S.image (fun kj => faddeevModularUHPPole γ τ kj.1 kj.2),
      ((x : ℂ) + a * I).re < z.re ∧ z.re < ((X : ℂ) + b * I).re ∧
      ((x : ℂ) + a * I).im < z.im ∧ z.im < ((X : ℂ) + b * I).im := by
  intro z hz
  obtain ⟨kj, hkj, rfl⟩ := Finset.mem_image.mp hz
  simpa using hS kj hkj
private lemma fiveTerm_sum_residue_image (γ : SL(2, ℤ)) (τ : ℂ) (hτ : 0 < τ.im)
    (S : Finset (ℤ × ℕ)) (coeff : ℤ × ℕ → ℂ) :
    (∑ z ∈ S.image (fun kj => faddeevModularUHPPole γ τ kj.1 kj.2),
      coeff (Function.invFun (fun kj : ℤ × ℕ =>
        faddeevModularUHPPole γ τ kj.1 kj.2) z)) = ∑ kj ∈ S, coeff kj := by
  have hinj := faddeevModularUHPPole_injective γ τ hτ
  have hleft := Function.leftInverse_invFun hinj
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
  apply Finset.sum_congr rfl
  intro kj _
  rw [hleft kj]
theorem integral_boundary_rect_fiveTermKernelUHP_of_local
    (γ : SL(2, ℤ)) (ℓ p m : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im)
    (x X a b : ℝ) (hxX : x < X) (hab : a < b)
    (hP : ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, u ∈ Icc x X ×ℂ Icc a b →
      x < u.re ∧ u.re < X ∧ a < u.im ∧ u.im < b)
    (hL : ∀ z ∈ Icc x X ×ℂ Icc a b, z + y ∉ faddeevModularUHPZeros γ (m + p) τ)
    (hden : qPochhammer ((p : ℂ) * τ + y) τ ≠ 0) :
    ∃ S : Finset (ℤ × ℕ),
      (∀ kj : ℤ × ℕ, kj ∈ S ↔
        0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 ∧
          x < (faddeevModularUHPPole γ τ kj.1 kj.2).re ∧
          (faddeevModularUHPPole γ τ kj.1 kj.2).re < X ∧
          a < (faddeevModularUHPPole γ τ kj.1 kj.2).im ∧
          (faddeevModularUHPPole γ τ kj.1 kj.2).im < b) ∧
      (∫ s : ℝ in x..X, fiveTermKernelUHP γ ℓ p w y τ m (s + a * I)) -
        (∫ s : ℝ in x..X, fiveTermKernelUHP γ ℓ p w y τ m (s + b * I)) +
        I * (∫ t : ℝ in a..b, fiveTermKernelUHP γ ℓ p w y τ m (X + t * I)) -
        I * (∫ t : ℝ in a..b, fiveTermKernelUHP γ ℓ p w y τ m (x + t * I)) =
      2 * π * I * ∑ kj ∈ S, fiveTermResidueUHP γ ℓ p w y τ
        (faddeevModularUHPIndex γ m kj.1 kj.2) kj.2 := by
  obtain ⟨S, hS⟩ :=
    exists_finset_fiveTermPoles_in_rectangle γ m τ hτ x X a b
  obtain ⟨E, hSE, hdiff, hEd, hEb⟩ :=
    exists_fiveTerm_rectangle_removable_set
      γ ℓ p m w y τ hτ x X a b hP hL S hS
  let pole : ℤ × ℕ → ℂ := fun kj => faddeevModularUHPPole γ τ kj.1 kj.2
  let coeff : ℤ × ℕ → ℂ := fun kj => fiveTermResidueUHP γ ℓ p w y τ
    (faddeevModularUHPIndex γ m kj.1 kj.2) kj.2
  let R : ℂ → ℂ := fun z => coeff (Function.invFun pole z)
  have hres : ∀ z ∈ S.image pole,
      Tendsto (fun ζ => (ζ - z) * fiveTermKernelUHP γ ℓ p w y τ m ζ)
        (𝓝[≠] z) (𝓝 (R z)) :=
    fiveTerm_residue_limit_on_pole_image γ ℓ p m w y τ hτ hden S
      (fun kj hkj => ((hS kj).mp hkj).1)
  have hinside : ∀ z ∈ S.image pole,
      ((x : ℂ) + a * I).re < z.re ∧ z.re < ((X : ℂ) + b * I).re ∧
      ((x : ℂ) + a * I).im < z.im ∧ z.im < ((X : ℂ) + b * I).im :=
    fiveTerm_pole_image_inside_rectangle γ τ S x X a b
      (fun kj hkj => ((hS kj).mp hkj).2)
  have hsum : (∑ z ∈ S.image pole, R z) = ∑ kj ∈ S, coeff kj := by
    exact fiveTerm_sum_residue_image γ τ hτ S coeff
  have hrect := integral_boundary_rect_eq_sum_residues_of_bounded
    (fiveTermKernelUHP γ ℓ p w y τ m)
    ((x : ℂ) + a * I) ((X : ℂ) + b * I) (S.image pole) E R
    hSE hinside (by simpa [hxX.le, hab.le] using hdiff) hres hEd hEb
  refine ⟨S, hS, ?_⟩
  rw [hsum] at hrect
  simpa [coeff, Complex.add_re, Complex.add_im, Complex.mul_I_re,
    Complex.mul_I_im, smul_eq_mul] using hrect
theorem integral_boundary_rect_fiveTermKernelUHP_of_regular
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (ℓ p m : ℤ) (w y τ : ℂ)
    (hτ : 0 < τ.im) (he : 0 ≤ (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)
    (x X a b : ℝ) (hxX : x < X) (hab : a < b)
    (hxP : ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, u.re ≠ x)
    (hxL : (-((m + p : ℤ) : ℝ) * (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re - 1) /
      (γ 1 0 : ℝ) - y.re < x)
    (hden : qPochhammer ((p : ℂ) * τ + y) τ ≠ 0)
    (ha : ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, u.im ≠ a)
    (hb : ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, u.im ≠ b)
    (hX : ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, u.re ≠ X) :
    ∃ S : Finset (ℤ × ℕ),
      (∀ kj : ℤ × ℕ, kj ∈ S ↔
        0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 ∧
          x < (faddeevModularUHPPole γ τ kj.1 kj.2).re ∧
          (faddeevModularUHPPole γ τ kj.1 kj.2).re < X ∧
          a < (faddeevModularUHPPole γ τ kj.1 kj.2).im ∧
          (faddeevModularUHPPole γ τ kj.1 kj.2).im < b) ∧
      (∫ s : ℝ in x..X, fiveTermKernelUHP γ ℓ p w y τ m (s + a * I)) -
        (∫ s : ℝ in x..X, fiveTermKernelUHP γ ℓ p w y τ m (s + b * I)) +
        I * (∫ t : ℝ in a..b, fiveTermKernelUHP γ ℓ p w y τ m (X + t * I)) -
        I * (∫ t : ℝ in a..b, fiveTermKernelUHP γ ℓ p w y τ m (x + t * I)) =
      2 * π * I * ∑ kj ∈ S, fiveTermResidueUHP γ ℓ p w y τ
        (faddeevModularUHPIndex γ m kj.1 kj.2) kj.2 := by
  apply integral_boundary_rect_fiveTermKernelUHP_of_local
    γ ℓ p m w y τ hτ x X a b hxX hab
  · intro u hu hrect
    exact ⟨lt_of_le_of_ne hrect.1.1 (Ne.symm (hxP u hu)),
      lt_of_le_of_ne hrect.1.2 (hX u hu),
      lt_of_le_of_ne hrect.2.1 (Ne.symm (ha u hu)),
      lt_of_le_of_ne hrect.2.2 (hb u hu)⟩
  · intro z hz hp
    have hbound := re_upperBound_of_mem_faddeevModularUHPZeros
      γ hc (m + p) hτ he hp
    have hreal : (z + y).re = z.re + y.re := by simp
    rw [hreal] at hbound
    have hx := hz.1.1
    linarith
  · exact hden
end SIC
end
end

section
noncomputable section
open Complex Real Filter Set
open scoped Topology MatrixGroups
namespace SIC
theorem faddeevCrossedDenominatorIndex_neg
    (ρ ε : ℝ) (d c H V m p j k l : ℤ)
    (hρ : Irrational ρ) (hc : 0 < c) (hH : 0 < H) (hV : 0 < V) (hj : 0 ≤ j)
    (hε : ε = (c : ℝ) * ρ + 1 - d)
    (harg : (j : ℝ) / c - ((m + p : ℤ) : ℝ) * ε / c -
      (ε - 1) * V / (c * H) = (k : ℝ) * ρ + l) :
    (1 - d) * k - c * l < 0 := by
  let A : ℤ := c * (H * (m + p + k) + V)
  let B : ℤ := H * j - (H * (m + p) + V) * (1 - d) + V - c * H * l
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hc)
  have hHR : (H : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hH)
  have hlinear : (A : ℝ) * ρ = B := by
    dsimp [A, B]
    push_cast
    have harg' := harg
    field_simp [hcR, hHR] at harg'
    push_cast at harg'
    linear_combination -harg' - (H * (m + p) + V : ℝ) * hε
  have hrat : (((A : ℤ) : ℚ) : ℝ) * ρ = (((B : ℤ) : ℚ) : ℝ) := by
    simpa using hlinear
  obtain ⟨hAq, hBq⟩ := ratCast_eq_zero_of_irrational_mul hρ hrat
  have hA : A = 0 := by exact_mod_cast hAq
  have hB : B = 0 := by exact_mod_cast hBq
  have hA' : H * (m + p + k) + V = 0 := by
    dsimp [A] at hA
    have hc0 : c ≠ 0 := by omega
    exact (mul_eq_zero.mp hA).resolve_left hc0
  have hB' : H * j - (H * (m + p) + V) * (1 - d) + V - c * H * l = 0 := hB
  have hident : H * ((1 - d) * k - c * l) = -H * j - V := by
    linear_combination (1 - d) * hA' + hB'
  have hHRpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hJRnonneg : (0 : ℝ) ≤ j := by exact_mod_cast hj
  have hVRpos : (0 : ℝ) < V := by exact_mod_cast hV
  have hidentR : (H : ℝ) * (((1 - d) * k - c * l : ℤ) : ℝ) =
      -(H : ℝ) * j - V := by exact_mod_cast hident
  have hqR : ((((1 - d) * k - c * l : ℤ) : ℝ)) < 0 := by
    nlinarith [mul_nonneg hHRpos.le hJRnonneg]
  exact_mod_cast hqR
theorem isPeriodLatticePoint_faddeevModularUHPPole (γ : SL(2, ℤ)) (τ : ℂ)
    (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) (k : ℤ) (j : ℕ) :
    IsPeriodLatticePoint τ (faddeevModularUHPPole γ τ k j) := by
  refine ⟨k * γ 1 1 - (j : ℤ) * γ 0 1,
    k * γ 1 0 - (j : ℤ) * γ 0 0, ?_⟩
  rw [faddeevModularUHPPole_eq γ τ hε]
  ring
theorem im_faddeevModularUHPPole_ofReal (γ : SL(2, ℤ)) (τ₀ : ℝ) (k : ℤ) (j : ℕ) :
    (faddeevModularUHPPole γ (τ₀ : ℂ) k j).im = 0 := by
  by_cases hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ) = 0
  · simp [faddeevModularUHPPole, hε]
  · rw [faddeevModularUHPPole_eq γ _ hε]
    simp
theorem re_faddeevModularUHPPole_ofReal_ne (γ : SL(2, ℤ)) (τ₀ : ℝ)
    (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ) ≠ 0) (x : ℝ)
    (hx : ¬ IsPeriodLatticePoint τ₀ (x : ℂ)) (k : ℤ) (j : ℕ) :
    (faddeevModularUHPPole γ (τ₀ : ℂ) k j).re ≠ x := by
  intro hEq
  apply hx
  have hp : faddeevModularUHPPole γ (τ₀ : ℂ) k j = (x : ℂ) := by
    apply Complex.ext
    · simpa using hEq
    · simpa using im_faddeevModularUHPPole_ofReal γ τ₀ k j
  rw [← hp]
  exact isPeriodLatticePoint_faddeevModularUHPPole γ (τ₀ : ℂ) hε k j
theorem faddeevModularUHPPole_ofReal_injective (γ : SL(2, ℤ)) (τ₀ : ℝ) (hτ₀ : Irrational τ₀)
    (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ) ≠ 0) :
    Function.Injective (fun kj : ℤ × ℕ => faddeevModularUHPPole γ (τ₀ : ℂ) kj.1 kj.2) := by
  rintro ⟨k, j⟩ ⟨k', j'⟩ h
  dsimp at h
  rw [faddeevModularUHPPole_eq γ _ hε,
    faddeevModularUHPPole_eq γ _ hε] at h
  have hcoord := (intCast_add_intCast_mul_eq_iff_of_irrational τ₀ hτ₀
    (k * γ 1 1 - (j : ℤ) * γ 0 1)
    (k * γ 1 0 - (j : ℤ) * γ 0 0)
    (k' * γ 1 1 - (j' : ℤ) * γ 0 1)
    (k' * γ 1 0 - (j' : ℤ) * γ 0 0)).mp (by simpa only [add_comm] using h)
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = (1 : ℤ) :=
    det_fin_two_cast_eq_one γ
  have hk : k = k' := by
    apply sub_eq_zero.mp
    calc
      k - k' = (k - k') * (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) := by rw [hdet]; ring
      _ = 0 := by
        linear_combination (γ 0 0) * hcoord.1 - (γ 0 1) * hcoord.2
  have hj : j = j' := by
    have hj' : (j : ℤ) = j' := by
      apply sub_eq_zero.mp
      calc
        (j : ℤ) - j' = ((j : ℤ) - j') *
            (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) := by rw [hdet]; ring
        _ = 0 := by
          linear_combination (γ 1 0) * hcoord.1 - (γ 1 1) * hcoord.2
    exact_mod_cast hj'
  exact Prod.ext hk hj
private lemma eventually_re_fltDenominator_between (γ : SL(2, ℤ)) (τ₀ : ℂ)
    (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀).re) :
    ∀ᶠ τ : ℂ in 𝓝 τ₀,
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀).re / 2 <
        (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re ∧
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re <
        2 * (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀).re := by
  have hcont : ContinuousAt
      (fun τ : ℂ => (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re) τ₀ := by
    unfold fltDenominator
    fun_prop
  have hlo := hcont.eventually
    (isOpen_Ioi.mem_nhds (show
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀).re / 2 <
        (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀).re by linarith))
  have hhi := hcont.eventually
    (isOpen_Iio.mem_nhds (show
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀).re <
        2 * (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀).re by linarith))
  exact hlo.and hhi
private lemma mul_le_two_abs_mul (a e E : ℝ) (hlo : e / 2 < E) (hhi : E < 2 * e) :
    a * E ≤ 2 * |a| * e := by
  calc
    a * E ≤ |a| * E :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    _ ≤ |a| * (2 * e) :=
      mul_le_mul_of_nonneg_left hhi.le (abs_nonneg _)
    _ = 2 * |a| * e := by ring
theorem exists_finset_fiveTermPoles_re_lt_nhds (γ : SL(2, ℤ)) (hc : 0 < γ 1 0)
    (m : ℤ) (τ₀ : ℂ) (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀).re) (B : ℝ) :
    ∃ G : Finset (ℤ × ℕ), ∀ᶠ τ : ℂ in 𝓝 τ₀, ∀ kj : ℤ × ℕ,
      0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 →
        (faddeevModularUHPPole γ τ kj.1 kj.2).re < B → kj ∈ G := by
  let e := (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀).re
  let C := (γ 1 0 : ℝ) * B + 2 * |(m : ℝ)| * e
  have he' : 0 < e / 2 := by dsimp [e]; linarith
  let hfin := finite_fiveTermPoleIndices_lt γ hc m he' C
  refine ⟨hfin.toFinset, ?_⟩
  filter_upwards [eventually_re_fltDenominator_between γ τ₀ he] with τ hτ
  intro kj hN hreal
  have hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 :=
    Complex.ne_zero_of_re_pos (by linarith [hτ.1])
  have hc' : (0 : ℝ) < (γ 1 0 : ℝ) := by exact_mod_cast hc
  have hNr : (0 : ℝ) ≤ faddeevModularUHPIndex γ m kj.1 kj.2 := by
    exact_mod_cast hN
  have hsum : (faddeevModularUHPIndex γ m kj.1 kj.2 : ℝ) *
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re + kj.2 <
      (γ 1 0 : ℝ) * B + (m : ℝ) *
        (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re := by
    rw [re_faddeevModularUHPPole γ hc τ hε m kj.1 kj.2] at hreal
    apply (div_lt_iff₀ hc').mp at hreal
    nlinarith
  have hm := mul_le_two_abs_mul (m : ℝ) e
    (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re hτ.1 hτ.2
  have hlow : (faddeevModularUHPIndex γ m kj.1 kj.2 : ℝ) * (e / 2) ≤
      (faddeevModularUHPIndex γ m kj.1 kj.2 : ℝ) *
        (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re :=
    mul_le_mul_of_nonneg_left hτ.1.le hNr
  exact hfin.mem_toFinset.mpr ⟨hN, by dsimp [C]; linarith⟩
private lemma faddeevModularUHPZero_index_pair_injective (γ : SL(2, ℤ))
    (hc : 0 < γ 1 0) (n : ℤ) :
    Function.Injective (fun kj : ℤ × ℕ =>
      (-(kj.1 * γ 1 0 + (n + (kj.2 : ℤ)) * γ 1 1), kj.2)) := by
  rintro ⟨k, j⟩ ⟨k', j'⟩ heq
  have hj : j = j' := congrArg Prod.snd heq
  subst j'
  have hN := congrArg Prod.fst heq
  have hkc : k * γ 1 0 = k' * γ 1 0 := by
    dsimp at hN
    omega
  exact Prod.ext (mul_right_cancel₀ hc.ne' hkc) rfl
private lemma finite_faddeevModularUHPZeroIndices_lt (γ : SL(2, ℤ))
    (hc : 0 < γ 1 0) (n : ℤ) {e : ℝ} (he : 0 < e) (C : ℝ) :
    {kj : ℤ × ℕ |
      0 < -(kj.1 * γ 1 0 + (n + (kj.2 : ℤ)) * γ 1 1) ∧
      ((-(kj.1 * γ 1 0 + (n + (kj.2 : ℤ)) * γ 1 1) : ℤ) : ℝ) +
        kj.2 * e < C}.Finite := by
  let index : ℤ × ℕ → ℤ := fun kj =>
    -(kj.1 * γ 1 0 + (n + (kj.2 : ℤ)) * γ 1 1)
  let f : ℤ × ℕ → ℤ × ℕ := fun kj => (index kj, kj.2)
  let T : Set (ℤ × ℕ) :=
    {kj | 0 < index kj ∧ (index kj : ℝ) + kj.2 * e < C}
  have himage : (f '' T).Finite :=
    ((Set.finite_Icc (1 : ℤ) ⌈C⌉).prod
      (Set.finite_Icc (0 : ℕ) ⌈C / e⌉₊)).subset (by
      rintro _ ⟨kj, ⟨hN, hsum⟩, rfl⟩
      have hNr : (0 : ℝ) ≤ index kj := by exact_mod_cast hN.le
      have hjr : (0 : ℝ) ≤ kj.2 := Nat.cast_nonneg _
      have hNbound : index kj ≤ ⌈C⌉ := by
        have : (index kj : ℝ) ≤ C := by nlinarith [mul_nonneg hjr he.le]
        exact_mod_cast this.trans (Int.le_ceil C)
      have hjbound : kj.2 ≤ ⌈C / e⌉₊ := by
        have : (kj.2 : ℝ) ≤ C / e := (le_div_iff₀ he).mpr (by nlinarith)
        exact_mod_cast this.trans (Nat.le_ceil _)
      change (1 ≤ index kj ∧ index kj ≤ ⌈C⌉) ∧
        (0 ≤ kj.2 ∧ kj.2 ≤ ⌈C / e⌉₊)
      exact ⟨⟨by omega, hNbound⟩, ⟨Nat.zero_le _, hjbound⟩⟩)
  have hinj : Set.InjOn f T := fun _ _ _ _ heq =>
    faddeevModularUHPZero_index_pair_injective γ hc n heq
  exact Set.Finite.of_finite_image himage hinj
private lemma re_faddeevModularUHPZero_coordinate (γ : SL(2, ℤ)) (n k N : ℤ)
    (j : ℕ) (τ : ℂ)
    (hN : N = -(k * γ 1 0 + (n + (j : ℤ)) * γ 1 1)) :
    (γ 1 0 : ℝ) * ((k : ℝ) - ((n : ℝ) + j) * τ.re) =
      -((n : ℝ) + j) * (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re - N := by
  have hlin : ((γ 1 0 : ℤ) : ℂ) *
      ((k : ℂ) - ((n + (j : ℤ) : ℤ) : ℂ) * τ) =
      -((n + (j : ℤ) : ℤ) : ℂ) *
        fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ - N := by
    rw [hN]
    unfold fltDenominator
    push_cast
    ring
  simpa [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.add_im] using
    congrArg Complex.re hlin
theorem exists_finset_faddeevModularUHPZeros_le_re_nhds (γ : SL(2, ℤ))
    (hc : 0 < γ 1 0) (n : ℤ) (τ₀ : ℂ) (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀).re)
    (A : ℝ) :
    ∃ G : Finset (ℤ × ℕ), ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] τ₀,
      ∀ u ∈ faddeevModularUHPZeros γ n τ, A ≤ u.re →
        ∃ kj ∈ G, u = (kj.1 : ℂ) - ((n + (kj.2 : ℤ) : ℤ) : ℂ) * τ := by
  let e := (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀).re
  let C := -(γ 1 0 : ℝ) * A + 2 * |(n : ℝ)| * e + 1
  have he' : 0 < e / 2 := by dsimp [e]; linarith
  let hfin := finite_faddeevModularUHPZeroIndices_lt γ hc n he' C
  refine ⟨hfin.toFinset, ?_⟩
  filter_upwards [
    (eventually_re_fltDenominator_between γ τ₀ he).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with τ hτ hUHP
  intro u hu hAu
  obtain ⟨k, j, N, hN, rfl, hNeq, _⟩ :=
    faddeevModularUHPZero_coordinates γ n hUHP hu
  have hre := re_faddeevModularUHPZero_coordinate γ n k N j τ hNeq
  have hAu' : A ≤ (k : ℝ) - ((n : ℝ) + j) * τ.re := by
    simpa [Complex.sub_re, Complex.mul_re] using hAu
  have hc' : (0 : ℝ) < (γ 1 0 : ℝ) := by exact_mod_cast hc
  have hAprod := mul_le_mul_of_nonneg_left hAu' hc'.le
  have hNr : (0 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hjr : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hlow : (j : ℝ) * (e / 2) ≤
      (j : ℝ) * (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re :=
    mul_le_mul_of_nonneg_left hτ.1.le hjr
  have hn : -(n : ℝ) * (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re ≤
      2 * |(n : ℝ)| * e := by
    simpa only [abs_neg] using mul_le_two_abs_mul (-(n : ℝ)) e
      (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re hτ.1 hτ.2
  have hsum : (N : ℝ) + (j : ℝ) * (e / 2) < C := by
    dsimp [C]; nlinarith
  refine ⟨(k, j), ?_, rfl⟩
  exact hfin.mem_toFinset.mpr ⟨by simpa [hNeq] using hN, by simpa [hNeq] using hsum⟩
private lemma continuousAt_faddeevModularUHPPole (γ : SL(2, ℤ)) (τ₀ : ℂ)
    (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀ ≠ 0) (k : ℤ) (j : ℕ) :
    ContinuousAt (fun τ : ℂ => faddeevModularUHPPole γ τ k j) τ₀ := by
  unfold faddeevModularUHPPole fltDenominator flt
  fun_prop (disch := assumption)
private lemma eventually_faddeevModularUHPPole_re_lt_iff (γ : SL(2, ℤ)) (τ₀ : ℂ)
    (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀ ≠ 0) (k : ℤ) (j : ℕ) (x : ℝ)
    (hx : (faddeevModularUHPPole γ τ₀ k j).re ≠ x) :
    ∀ᶠ τ : ℂ in 𝓝 τ₀,
      (faddeevModularUHPPole γ τ k j).re ≠ x ∧
        ((faddeevModularUHPPole γ τ k j).re < x ↔
          (faddeevModularUHPPole γ τ₀ k j).re < x) := by
  have hcont : ContinuousAt
      (fun τ : ℂ => (faddeevModularUHPPole γ τ k j).re) τ₀ :=
    Complex.continuous_re.continuousAt.comp
      (continuousAt_faddeevModularUHPPole γ τ₀ hε k j)
  by_cases hlt : (faddeevModularUHPPole γ τ₀ k j).re < x
  · filter_upwards [hcont.eventually (isOpen_Iio.mem_nhds hlt)] with τ hτ
    exact ⟨ne_of_lt hτ, by simp [hτ, hlt]⟩
  · have hgt : x < (faddeevModularUHPPole γ τ₀ k j).re :=
      lt_of_le_of_ne (le_of_not_gt hlt) hx.symm
    filter_upwards [hcont.eventually (isOpen_Ioi.mem_nhds hgt)] with τ hτ
    exact ⟨ne_of_gt hτ, by simp [not_lt.mpr hτ.le, hlt]⟩
private lemma eventually_finset_faddeevModularUHPPole_re_lt_iff (γ : SL(2, ℤ))
    (m : ℤ) (τ₀ : ℂ) (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀ ≠ 0)
    (x : ℝ) (G : Finset (ℤ × ℕ))
    (hx : ∀ kj : ℤ × ℕ, 0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 →
      (faddeevModularUHPPole γ τ₀ kj.1 kj.2).re ≠ x) :
    ∀ᶠ τ : ℂ in 𝓝 τ₀, ∀ kj ∈ G,
      0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 →
        (faddeevModularUHPPole γ τ kj.1 kj.2).re ≠ x ∧
          ((faddeevModularUHPPole γ τ kj.1 kj.2).re < x ↔
            (faddeevModularUHPPole γ τ₀ kj.1 kj.2).re < x) := by
  apply (Finset.eventually_all G).mpr
  intro kj _
  by_cases hN : 0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2
  · filter_upwards [eventually_faddeevModularUHPPole_re_lt_iff
      γ τ₀ hε kj.1 kj.2 x (hx kj hN)] with τ hτ _
    exact hτ
  · exact Filter.Eventually.of_forall (fun _ h => (hN h).elim)
theorem eventually_fiveTermPoles_re_lt_iff (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (m : ℤ)
    (τ₀ : ℂ) (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ₀).re) (x : ℝ)
    (hx : ∀ kj : ℤ × ℕ, 0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 →
      (faddeevModularUHPPole γ τ₀ kj.1 kj.2).re ≠ x) :
    ∀ᶠ τ : ℂ in 𝓝 τ₀, ∀ kj : ℤ × ℕ, 0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 →
      (faddeevModularUHPPole γ τ kj.1 kj.2).re ≠ x ∧
        ((faddeevModularUHPPole γ τ kj.1 kj.2).re < x ↔
          (faddeevModularUHPPole γ τ₀ kj.1 kj.2).re < x) := by
  obtain ⟨G, hG⟩ :=
    exists_finset_fiveTermPoles_re_lt_nhds γ hc m τ₀ he (x + 1)
  have hG₀ := Filter.Eventually.self_of_nhds hG
  have hfinite := eventually_finset_faddeevModularUHPPole_re_lt_iff γ m τ₀
    (Complex.ne_zero_of_re_pos he) x G hx
  filter_upwards [hG, hfinite] with τ hτ hF
  intro kj hN
  by_cases hmem : kj ∈ G
  · exact hF kj hmem hN
  · have hτge : x + 1 ≤ (faddeevModularUHPPole γ τ kj.1 kj.2).re := by
      by_contra h
      exact hmem (hτ kj hN (lt_of_not_ge h))
    have h₀ge : x + 1 ≤ (faddeevModularUHPPole γ τ₀ kj.1 kj.2).re := by
      by_contra h
      exact hmem (hG₀ kj hN (lt_of_not_ge h))
    constructor
    · linarith
    · constructor <;> intro h <;> linarith
private lemma re_faddeevModularUHPPole_ne_of_ne (γ : SL(2, ℤ)) (τ₀ : ℝ)
    (hτ₀ : Irrational τ₀) (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ) ≠ 0)
    (kj base : ℤ × ℕ) (hne : kj ≠ base) :
    (faddeevModularUHPPole γ (τ₀ : ℂ) kj.1 kj.2).re ≠
      (faddeevModularUHPPole γ (τ₀ : ℂ) base.1 base.2).re := by
  intro hre
  apply hne
  apply faddeevModularUHPPole_ofReal_injective γ τ₀ hτ₀ hε
  apply Complex.ext hre
  simp [im_faddeevModularUHPPole_ofReal]
private lemma re_shifted_lattice_ne (τ₀ y : ℝ)
    (hy : ¬ IsPeriodLatticePoint τ₀ (y : ℂ)) (P : ℂ)
    (hP : IsPeriodLatticePoint τ₀ P) (hPim : P.im = 0) (a b : ℤ) :
    ((a : ℂ) + (b : ℂ) * (τ₀ : ℂ) - y).re ≠ P.re := by
  intro hre
  have heq : (a : ℂ) + (b : ℂ) * (τ₀ : ℂ) - y = P := by
    apply Complex.ext hre
    simp [hPim]
  obtain ⟨m, n, hm⟩ := hP
  apply hy
  refine ⟨a - m, b - n, ?_⟩
  rw [Int.cast_sub, Int.cast_sub]
  linear_combination -heq - hm
private lemma re_shifted_zero_ne_pole (γ : SL(2, ℤ)) (τ₀ y : ℝ)
    (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ)).re)
    (hy : ¬ IsPeriodLatticePoint τ₀ (y : ℂ))
    (k : ℤ) (j : ℕ) (n : ℤ) (kj : ℤ × ℕ) :
    ((kj.1 : ℂ) - ((n + (kj.2 : ℤ) : ℤ) : ℂ) * (τ₀ : ℂ) - y).re ≠
      (faddeevModularUHPPole γ (τ₀ : ℂ) k j).re := by
  have hε := Complex.ne_zero_of_re_pos he
  have hx := re_shifted_lattice_ne τ₀ y hy
    (faddeevModularUHPPole γ (τ₀ : ℂ) k j)
    (isPeriodLatticePoint_faddeevModularUHPPole γ (τ₀ : ℂ) hε k j)
    (im_faddeevModularUHPPole_ofReal γ τ₀ k j)
    kj.1 (-(n + (kj.2 : ℤ)))
  convert hx using 1
  push_cast
  ring_nf
private lemma eventually_finset_real_away {α : Type*} (F : Finset α)
    (f : α → ℂ → ℝ) (τ₀ : ℂ) (x : ℝ)
    (hcont : ∀ a ∈ F, ContinuousAt (f a) τ₀)
    (hx : ∀ a ∈ F, f a τ₀ ≠ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
      ∀ᶠ τ : ℂ in 𝓝 τ₀, ∀ a ∈ F, r < |f a τ - x| := by
  obtain ⟨δ, hδ, hgap⟩ := exists_pos_le_abs_sub_of_finset F (fun a => f a τ₀) x hx
  refine ⟨δ, hδ, ?_⟩
  intro r _ hr
  apply (Finset.eventually_all F).mpr
  intro a ha
  have hopen : IsOpen {v : ℝ | r < |v - x|} :=
    isOpen_Ioi.preimage (by fun_prop : Continuous (fun v : ℝ => |v - x|))
  exact (hcont a ha).eventually
    (hopen.mem_nhds (lt_of_lt_of_le hr (hgap a ha)))
private lemma eventually_real_close (f : ℂ → ℝ) (τ₀ : ℂ)
    (hcont : ContinuousAt f τ₀) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ τ : ℂ in 𝓝 τ₀, |f τ - f τ₀| < r := by
  have hopen : IsOpen {v : ℝ | |v - f τ₀| < r} :=
    isOpen_Iio.preimage (by fun_prop : Continuous (fun v : ℝ => |v - f τ₀|))
  exact hcont.eventually (hopen.mem_nhds (by simpa using hr))
private lemma eventually_radius_lt_gap_one (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < δ ∧ r < 1 := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds
      (show (0 : ℝ) < min δ 1 by simp [hδ]))] with r hr hr'
  exact ⟨hr, hr'.trans_le (min_le_left _ _), hr'.trans_le (min_le_right _ _)⟩
private lemma eventually_pole_inside_square (γ : SL(2, ℤ)) (τ₀ : ℝ)
    (hε : fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ) ≠ 0)
    (k : ℤ) (j : ℕ) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ τ : ℂ in 𝓝 (τ₀ : ℂ),
      (faddeevModularUHPPole γ τ k j).re ∈
        Ioo ((faddeevModularUHPPole γ (τ₀ : ℂ) k j).re - r)
          ((faddeevModularUHPPole γ (τ₀ : ℂ) k j).re + r) ∧
      (faddeevModularUHPPole γ τ k j).im ∈ Ioo (-r) r := by
  have hre := eventually_real_close
    (fun τ : ℂ => (faddeevModularUHPPole γ τ k j).re) (τ₀ : ℂ)
    (Complex.continuous_re.continuousAt.comp
      (continuousAt_faddeevModularUHPPole γ _ hε k j)) r hr
  have hcontIm := Complex.continuous_im.continuousAt.comp
    (continuousAt_faddeevModularUHPPole γ _ hε k j)
  have him := eventually_real_close
    (fun τ : ℂ => (faddeevModularUHPPole γ τ k j).im) (τ₀ : ℂ)
    hcontIm r hr
  filter_upwards [hre, him] with τ hrt hit
  rw [im_faddeevModularUHPPole_ofReal] at hit
  constructor
  · rcases abs_lt.mp hrt with ⟨hl, hu⟩
    exact ⟨by linarith, by linarith⟩
  · simpa using (abs_lt.mp hit)
private lemma eventually_right_poles_isolated_in_square
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (m : ℤ) (τ₀ : ℝ)
    (hτ₀ : Irrational τ₀)
    (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ)).re)
    (k : ℤ) (j : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ),
      (faddeevModularUHPPole γ τ k j).re ∈
        Ioo ((faddeevModularUHPPole γ (τ₀ : ℂ) k j).re - r)
          ((faddeevModularUHPPole γ (τ₀ : ℂ) k j).re + r) ∧
      (faddeevModularUHPPole γ τ k j).im ∈ Ioo (-r) r ∧
      (∀ kj : ℤ × ℕ, 0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 →
        faddeevModularUHPPole γ τ kj.1 kj.2 ∈
          Icc ((faddeevModularUHPPole γ (τ₀ : ℂ) k j).re - r)
            ((faddeevModularUHPPole γ (τ₀ : ℂ) k j).re + r) ×ℂ Icc (-r) r →
        kj = (k, j)) := by
  let P := faddeevModularUHPPole γ (τ₀ : ℂ) k j
  obtain ⟨G, hG⟩ := exists_finset_fiveTermPoles_re_lt_nhds
    γ hc m (τ₀ : ℂ) he (P.re + 1)
  have hε := Complex.ne_zero_of_re_pos he
  obtain ⟨δ, hδ, hfar⟩ := eventually_finset_real_away (G.erase (k, j))
    (fun kj τ => (faddeevModularUHPPole γ τ kj.1 kj.2).re)
    (τ₀ : ℂ) P.re
    (by
      intro kj _
      exact Complex.continuous_re.continuousAt.comp
        (continuousAt_faddeevModularUHPPole γ _ hε _ _))
    (by
      intro kj hkj
      exact re_faddeevModularUHPPole_ne_of_ne γ τ₀ hτ₀ hε kj (k, j)
        (Finset.ne_of_mem_erase hkj))
  filter_upwards [eventually_radius_lt_gap_one δ hδ] with r ⟨hr, hrδ, hr1⟩
  filter_upwards [
    (eventually_pole_inside_square γ τ₀ hε k j r hr).filter_mono nhdsWithin_le_nhds,
    (hfar r hr hrδ).filter_mono nhdsWithin_le_nhds,
    hG.filter_mono nhdsWithin_le_nhds] with τ hinside hfarτ hGτ
  refine ⟨hinside.1, hinside.2, ?_⟩
  intro kj hN hclosed
  have hmem : kj ∈ G := hGτ kj hN
    (lt_of_le_of_lt hclosed.1.2 (by dsimp [P]; linarith))
  by_contra hne
  have haway := hfarτ kj (Finset.mem_erase.mpr ⟨hne, hmem⟩)
  have hle : |(faddeevModularUHPPole γ τ kj.1 kj.2).re - P.re| ≤ r :=
    abs_le.mpr ⟨by linarith [hclosed.1.1], by linarith [hclosed.1.2]⟩
  exact (not_lt_of_ge hle) haway
private lemma eventually_shifted_zeros_avoid_square
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (n : ℤ) (y τ₀ : ℝ)
    (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ)).re)
    (hy : ¬ IsPeriodLatticePoint τ₀ (y : ℂ)) (k : ℤ) (j : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ),
      ∀ u ∈ faddeevModularUHPZeros γ n τ,
        u - y ∉
          Icc ((faddeevModularUHPPole γ (τ₀ : ℂ) k j).re - r)
            ((faddeevModularUHPPole γ (τ₀ : ℂ) k j).re + r) ×ℂ Icc (-r) r := by
  let P := faddeevModularUHPPole γ (τ₀ : ℂ) k j
  obtain ⟨H, hH⟩ := exists_finset_faddeevModularUHPZeros_le_re_nhds
    γ hc n (τ₀ : ℂ) he (P.re + y - 1)
  obtain ⟨δ, hδ, hfar⟩ := eventually_finset_real_away H
    (fun kj τ => ((kj.1 : ℂ) - ((n + (kj.2 : ℤ) : ℤ) : ℂ) * τ - y).re)
    (τ₀ : ℂ) P.re
    (by intro kj _; fun_prop)
    (by intro kj _; exact re_shifted_zero_ne_pole γ τ₀ y he hy k j n kj)
  filter_upwards [eventually_radius_lt_gap_one δ hδ] with r ⟨hr, hrδ, hr1⟩
  filter_upwards [(hfar r hr hrδ).filter_mono nhdsWithin_le_nhds,
    hH] with τ hfarτ hHτ
  intro u hu hclosed
  have hA : P.re + y - 1 ≤ u.re := by
    have hre := hclosed.1.1
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    linarith
  obtain ⟨kj, hkj, huEq⟩ := hHτ u hu hA
  have haway := hfarτ kj hkj
  rw [huEq] at hclosed
  have hle : |((kj.1 : ℂ) - ((n + (kj.2 : ℤ) : ℤ) : ℂ) * τ - y).re - P.re| ≤
      r := abs_le.mpr ⟨by linarith [hclosed.1.1], by linarith [hclosed.1.2]⟩
  exact (not_lt_of_ge hle) haway
private lemma rectBoundaryIntegral_square_eq_four (f : ℂ → ℂ) (P : ℂ)
    (hPim : P.im = 0) (r : ℝ) :
    rectBoundaryIntegral f (P - (r + r * I)) (P + (r + r * I)) =
      (∫ s : ℝ in (P.re - r)..(P.re + r), f (s + (-r) * I)) -
        (∫ s : ℝ in (P.re - r)..(P.re + r), f (s + r * I)) +
        I * (∫ t : ℝ in (-r)..r, f ((P.re + r) + t * I)) -
        I * (∫ t : ℝ in (-r)..r, f ((P.re - r) + t * I)) := by
  unfold rectBoundaryIntegral
  simp [smul_eq_mul, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, hPim]
private lemma fiveTerm_square_index_set_eq_singleton (γ : SL(2, ℤ))
    (m : ℤ) (τ P : ℂ) (r : ℝ) (k : ℤ) (j : ℕ)
    (hN : 0 ≤ faddeevModularUHPIndex γ m k j)
    (hinside : P.re - r < (faddeevModularUHPPole γ τ k j).re ∧
      (faddeevModularUHPPole γ τ k j).re < P.re + r ∧
      -r < (faddeevModularUHPPole γ τ k j).im ∧
      (faddeevModularUHPPole γ τ k j).im < r)
    (hunique : ∀ kj : ℤ × ℕ,
      0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 →
      faddeevModularUHPPole γ τ kj.1 kj.2 ∈
        Icc (P.re - r) (P.re + r) ×ℂ Icc (-r) r → kj = (k, j))
    (S : Finset (ℤ × ℕ))
    (hS : ∀ kj : ℤ × ℕ, kj ∈ S ↔
      0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 ∧
        P.re - r < (faddeevModularUHPPole γ τ kj.1 kj.2).re ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).re < P.re + r ∧
        -r < (faddeevModularUHPPole γ τ kj.1 kj.2).im ∧
        (faddeevModularUHPPole γ τ kj.1 kj.2).im < r) :
    S = {(k, j)} := by
  ext kj
  rw [hS kj]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨hN', hlo, hhi, hilo, hihi⟩
    exact hunique kj hN' ⟨⟨hlo.le, hhi.le⟩, ⟨hilo.le, hihi.le⟩⟩
  · intro hkj
    subst kj
    exact ⟨hN, hinside⟩
private lemma right_poles_in_square_are_interior (γ : SL(2, ℤ)) (m : ℤ)
    (τ P : ℂ) (hτ : 0 < τ.im) (r : ℝ) (k : ℤ) (j : ℕ)
    (hinside : P.re - r < (faddeevModularUHPPole γ τ k j).re ∧
      (faddeevModularUHPPole γ τ k j).re < P.re + r ∧
      -r < (faddeevModularUHPPole γ τ k j).im ∧
      (faddeevModularUHPPole γ τ k j).im < r)
    (hunique : ∀ kj : ℤ × ℕ,
      0 ≤ faddeevModularUHPIndex γ m kj.1 kj.2 →
      faddeevModularUHPPole γ τ kj.1 kj.2 ∈
        Icc (P.re - r) (P.re + r) ×ℂ Icc (-r) r → kj = (k, j)) :
    ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ,
      u ∈ Icc (P.re - r) (P.re + r) ×ℂ Icc (-r) r →
      P.re - r < u.re ∧ u.re < P.re + r ∧ -r < u.im ∧ u.im < r := by
  intro u hu hclosed
  obtain ⟨k', j', rfl, hN'⟩ := (mem_faddeevModularUHPPoles_iff γ m hτ).mp hu
  have heq := hunique (k', j') hN' hclosed
  have hk : k' = k := congrArg Prod.fst heq
  have hj : j' = j := congrArg Prod.snd heq
  subst k'
  subst j'
  exact hinside
theorem eventually_rectBoundaryIntegral_fiveTermKernelUHP
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (ℓ p m : ℤ) (w : ℂ) (y τ₀ : ℝ)
    (hτ₀ : Irrational τ₀) (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) (τ₀ : ℂ)).re)
    (hy : ¬ IsPeriodLatticePoint τ₀ (y : ℂ)) (k : ℤ) (j : ℕ)
    (hN : 0 ≤ faddeevModularUHPIndex γ m k j) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ τ : ℂ in 𝓝[{τ : ℂ | 0 < τ.im}] (τ₀ : ℂ),
      rectBoundaryIntegral (fiveTermKernelUHP γ ℓ p w y τ m)
          (faddeevModularUHPPole γ (τ₀ : ℂ) k j - (r + r * I))
          (faddeevModularUHPPole γ (τ₀ : ℂ) k j + (r + r * I)) =
        2 * π * I * fiveTermResidueUHP γ ℓ p w y τ
          (faddeevModularUHPIndex γ m k j) j := by
  let P := faddeevModularUHPPole γ (τ₀ : ℂ) k j
  have hright := eventually_right_poles_isolated_in_square γ hc m τ₀ hτ₀ he k j
  have hleft := eventually_shifted_zeros_avoid_square γ hc (m + p) y τ₀ he hy k j
  filter_upwards [hright, hleft, self_mem_nhdsWithin] with r hRr hLr hr
  change 0 < r at hr
  filter_upwards [hRr, hLr, self_mem_nhdsWithin] with τ hR hL hτ
  have hP := right_poles_in_square_are_interior γ m τ P hτ r k j
    ⟨hR.1.1, hR.1.2, hR.2.1.1, hR.2.1.2⟩ hR.2.2
  have hL : ∀ z ∈ Icc (P.re - r) (P.re + r) ×ℂ Icc (-r) r,
      z + (y : ℂ) ∉ faddeevModularUHPZeros γ (m + p) τ := by
    intro z hz hzero
    exact hL (z + y) hzero (by simpa using hz)
  have hden : qPochhammer ((p : ℂ) * τ + y) τ ≠ 0 :=
    qPochhammer_intCast_mul_add_ofReal_ne_zero τ hτ p y
      ((sigmaSLatticeFree_iff_not_isPeriodLatticePoint τ₀ y).mpr hy).ne_intCast
  obtain ⟨S, hS, hInt⟩ := integral_boundary_rect_fiveTermKernelUHP_of_local
    γ ℓ p m w (y : ℂ) τ hτ (P.re - r) (P.re + r) (-r) r
    (by linarith) (by linarith) hP hL hden
  have hSingleton := fiveTerm_square_index_set_eq_singleton γ m τ P r k j
    hN ⟨hR.1.1, hR.1.2, hR.2.1.1, hR.2.1.2⟩ hR.2.2 S hS
  rw [rectBoundaryIntegral_square_eq_four _ P
    (im_faddeevModularUHPPole_ofReal γ τ₀ k j) r]
  simpa [hSingleton] using hInt
end SIC
end
end

section
noncomputable section
open Filter Topology MeasureTheory Set
namespace SIC
lemma eventually_tail_bound_of_uniform {τ₀ : ℝ} {ε : ℝ}
    (hε : 0 < ε) (f : ℂ → ℝ → ℂ) (P : ℝ → Prop) (M : ℝ → ℝ)
    (hbound : ∀ τ, ‖τ - (τ₀ : ℂ)‖ ≤ ε → ∀ t, P t → ‖f τ t‖ ≤ M t) :
    ∀ᶠ τ in 𝓝[{q : ℂ | 0 < q.im}] (τ₀ : ℂ), ∀ t, P t → ‖f τ t‖ ≤ M t := by
  have hball : ∀ᶠ τ in 𝓝[{q : ℂ | 0 < q.im}] (τ₀ : ℂ),
      τ ∈ Metric.closedBall (τ₀ : ℂ) ε :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Metric.closedBall_mem_nhds (τ₀ : ℂ) hε)
  filter_upwards [hball] with τ hτ
  exact hbound τ (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hτ)
private def twoSidedExponentialMajorant
    (A Cneg κneg Rneg Cpos κpos Rpos : ℝ) (t : ℝ) : ℝ :=
  if t ≤ -Rneg then max Cneg 0 * Real.exp (κneg * t)
  else if Rpos < t then max Cpos 0 * Real.exp (-κpos * t)
  else A
private lemma integrable_twoSidedExponentialMajorant
    (A Cneg κneg Rneg Cpos κpos Rpos : ℝ) (hκneg : 0 < κneg) (hRneg : 0 ≤ Rneg)
    (hκpos : 0 < κpos) (hRpos : 0 ≤ Rpos) :
    Integrable (twoSidedExponentialMajorant A Cneg κneg Rneg Cpos κpos Rpos) := by
  have hleft : IntegrableOn
      (twoSidedExponentialMajorant A Cneg κneg Rneg Cpos κpos Rpos) (Iic (-Rneg)) :=
    ((integrableOn_exp_mul_Iic hκneg (-Rneg)).const_mul (max Cneg 0)).congr
      (ae_restrict_of_forall_mem measurableSet_Iic fun t ht => by
        simp [twoSidedExponentialMajorant, show t ≤ -Rneg from ht])
  have hmid : IntegrableOn
      (twoSidedExponentialMajorant A Cneg κneg Rneg Cpos κpos Rpos) (Ioc (-Rneg) Rpos) :=
    (integrableOn_const (measure_Ioc_lt_top.ne)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
        simp [twoSidedExponentialMajorant, not_le.mpr ht.1, not_lt.mpr ht.2])
  have hright : IntegrableOn
      (twoSidedExponentialMajorant A Cneg κneg Rneg Cpos κpos Rpos) (Ioi Rpos) :=
    ((integrableOn_exp_mul_Ioi (by linarith : -κpos < 0) Rpos).const_mul (max Cpos 0)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        have ht' : Rpos < t := ht
        have hnot : ¬t ≤ -Rneg := not_le.mpr (by linarith)
        simp [twoSidedExponentialMajorant, hnot, ht'])
  have hcover : Iic (-Rneg) ∪ Ioc (-Rneg) Rpos ∪ Ioi Rpos = univ := by
    rw [Iic_union_Ioc_eq_Iic (by linarith), Iic_union_Ioi]
  simpa [hcover] using (hleft.union hmid).union hright
theorem exists_integrable_bound_of_exp_tails
    {α E : Type*} [PseudoMetricSpace α] [NormedAddCommGroup E] {l : Filter α}
    {f : ℝ × α → E} {y₀ : α} (hl : l ≤ 𝓝 y₀)
    (hf : ∀ t : ℝ, ContinuousAt f (t, y₀))
    (hpos : ∃ C κ T : ℝ, 0 < κ ∧ ∀ᶠ y in l, ∀ t : ℝ, T ≤ t →
      ‖f (t, y)‖ ≤ C * Real.exp (-κ * t))
    (hneg : ∃ C κ T : ℝ, 0 < κ ∧ ∀ᶠ y in l, ∀ t : ℝ, t ≤ -T →
      ‖f (t, y)‖ ≤ C * Real.exp (κ * t)) :
    ∃ g : ℝ → ℝ, Integrable g ∧ ∀ᶠ y in l, ∀ t : ℝ, ‖f (t, y)‖ ≤ g t := by
  obtain ⟨Cpos, κpos, Tpos, hκpos, hpos⟩ := hpos
  obtain ⟨Cneg, κneg, Tneg, hκneg, hneg⟩ := hneg
  let Rpos := max 0 Tpos
  let Rneg := max 0 Tneg
  obtain ⟨A, _, hA⟩ := exists_eventually_norm_le_of_continuousAt_prod
    (isCompact_Icc : IsCompact (Icc (-Rneg) Rpos)) y₀ (fun t _ => hf t)
  let g := twoSidedExponentialMajorant A Cneg κneg Rneg Cpos κpos Rpos
  refine ⟨g, integrable_twoSidedExponentialMajorant A Cneg κneg Rneg Cpos κpos Rpos
    hκneg (by simp [Rneg]) hκpos (by simp [Rpos]), ?_⟩
  filter_upwards [hA.filter_mono hl, hpos, hneg] with y hAy hposy hnegy t
  by_cases hleft : t ≤ -Rneg
  · change ‖f (t, y)‖ ≤ twoSidedExponentialMajorant A Cneg κneg Rneg Cpos κpos Rpos t
    rw [twoSidedExponentialMajorant, ite_eq_left hleft]
    refine (hnegy t (hleft.trans ?_)).trans
      (mul_le_mul_of_nonneg_right (le_max_left Cneg 0) (Real.exp_nonneg (κneg * t)))
    exact neg_le_neg (le_max_right 0 Tneg)
  by_cases hright : Rpos < t
  · change ‖f (t, y)‖ ≤ twoSidedExponentialMajorant A Cneg κneg Rneg Cpos κpos Rpos t
    rw [twoSidedExponentialMajorant, ite_eq_right hleft, ite_eq_left hright]
    have hp := hposy t ((le_max_right 0 Tpos).trans hright.le)
    exact hp.trans (mul_le_mul_of_nonneg_right (le_max_left Cpos 0)
      (Real.exp_nonneg (-κpos * t)))
  · change ‖f (t, y)‖ ≤ twoSidedExponentialMajorant A Cneg κneg Rneg Cpos κpos Rpos t
    rw [twoSidedExponentialMajorant, ite_eq_right hleft, ite_eq_right hright]
    exact hAy t ⟨le_of_not_ge hleft, le_of_not_gt hright⟩
theorem tendsto_integral_of_exp_tails
    {α E : Type*} [PseudoMetricSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter α} [l.IsCountablyGenerated] {f : ℝ × α → E} {y₀ : α}
    (hl : l ≤ 𝓝 y₀) (hf : ∀ t : ℝ, ContinuousAt f (t, y₀))
    (hmeas : ∀ᶠ y in l, AEStronglyMeasurable (fun t : ℝ => f (t, y)))
    (hpos : ∃ C κ T : ℝ, 0 < κ ∧ ∀ᶠ y in l, ∀ t : ℝ, T ≤ t →
      ‖f (t, y)‖ ≤ C * Real.exp (-κ * t))
    (hneg : ∃ C κ T : ℝ, 0 < κ ∧ ∀ᶠ y in l, ∀ t : ℝ, t ≤ -T →
      ‖f (t, y)‖ ≤ C * Real.exp (κ * t)) :
    Tendsto (fun y => ∫ t : ℝ, f (t, y)) l (𝓝 (∫ t : ℝ, f (t, y₀))) := by
  obtain ⟨g, hg, hbound⟩ :=
    exists_integrable_bound_of_exp_tails
      hl hf hpos hneg
  apply tendsto_integral_filter_of_dominated_convergence g hmeas
    (hbound.mono fun _ hy => .of_forall hy) hg
  exact .of_forall fun t =>
    ((hf t).comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl).mono_left hl
end SIC
end
end

section
noncomputable section
open Complex Real Filter MeasureTheory Set
open scoped Topology MatrixGroups
namespace SIC
private lemma fiveTerm_vertical_div_im (e : ℂ) (x t : ℝ) :
    (((x : ℂ) + (t : ℂ) * I) / e).im =
      (t * e.re - x * e.im) / Complex.normSq e := by
  rw [Complex.div_im]
  simp only [Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re,
    Complex.mul_I_im, Complex.mul_I_re, zero_add]
  ring_nf
private lemma fiveTerm_vertical_upper_region (e : ℂ) (he : 0 < e.re) (x T : ℝ) :
    ∃ U : ℝ, ∀ t : ℝ, U ≤ t → T ≤ t ∧ T ≤ (((x : ℂ) + (t : ℂ) * I) / e).im := by
  have hen : 0 < Complex.normSq e := Complex.normSq_pos.mpr (by
    intro h; simp [h] at he)
  refine ⟨max T ((T * Complex.normSq e + x * e.im) / e.re), ?_⟩
  intro t ht
  constructor
  · exact (le_max_left _ _).trans ht
  rw [fiveTerm_vertical_div_im]
  apply (le_div_iff₀ hen).2
  have hmul := (div_le_iff₀ he).1 ((le_max_right _ _).trans ht)
  nlinarith
private lemma fiveTerm_vertical_lower_region (e : ℂ) (he : 0 < e.re) (x T : ℝ) :
    ∃ U : ℝ, ∀ t : ℝ, t ≤ -U → t ≤ -T ∧
      (((x : ℂ) + (t : ℂ) * I) / e).im ≤ -T := by
  have hen : 0 < Complex.normSq e := Complex.normSq_pos.mpr (by
    intro h; simp [h] at he)
  refine ⟨max T ((T * Complex.normSq e - x * e.im) / e.re), ?_⟩
  intro t ht
  constructor
  · exact ht.trans (neg_le_neg (le_max_left _ _))
  rw [fiveTerm_vertical_div_im]
  apply (div_le_iff₀ hen).2
  have hmax : max T ((T * Complex.normSq e - x * e.im) / e.re) ≤ -t := by
    linarith
  have hmul := (div_le_iff₀ he).1 ((le_max_right _ _).trans hmax)
  nlinarith
private lemma fiveTerm_vertical_phase (v : ℂ) (x t : ℝ) :
    (v * ((x : ℂ) + (t : ℂ) * I)).im = (v * (x : ℂ)).im + v.re * t := by
  simp only [mul_add, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_I_re, Complex.I_im]
  ring_nf
theorem exists_norm_fiveTermKernelUHP_vertical_Ici (γ : SL(2, ℤ)) (ℓ p : ℤ)
    (w y τ : ℂ) (hτ : 0 < τ.im) (m : ℤ)
    (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re) (x : ℝ) :
    ∃ C T : ℝ, ∀ t : ℝ, T ≤ t →
      ‖fiveTermKernelUHP γ ℓ p w y τ m ((x : ℂ) + (t : ℂ) * I)‖ ≤
        C * Real.exp ((-2 * π *
          ((((γ 1 0 : ℤ) : ℂ) * w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ)).re) * t) := by
  let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let lam : ℂ := ((γ 1 0 : ℤ) : ℂ) * w / e + ℓ
  obtain ⟨C, T, hbound⟩ := exists_norm_fiveTermKernelUHP_le_upper γ ℓ p w y τ hτ m
  obtain ⟨U, hregion⟩ := fiveTerm_vertical_upper_region e he x T
  refine ⟨C * Real.exp (-2 * π * (lam * (x : ℂ)).im), U, ?_⟩
  intro t ht
  obtain ⟨ht, hte⟩ := hregion t ht
  have h := hbound ((x : ℂ) + (t : ℂ) * I) (by simpa using ht) hte
  change ‖fiveTermKernelUHP γ ℓ p w y τ m ((x : ℂ) + (t : ℂ) * I)‖ ≤
    C * Real.exp (-2 * π * (lam * ((x : ℂ) + (t : ℂ) * I)).im) at h
  rw [fiveTerm_vertical_phase] at h
  change ‖fiveTermKernelUHP γ ℓ p w y τ m ((x : ℂ) + (t : ℂ) * I)‖ ≤
    (C * Real.exp (-2 * π * (lam * (x : ℂ)).im)) *
      Real.exp ((-2 * π * lam.re) * t)
  calc
    _ ≤ C * Real.exp (-2 * π * ((lam * (x : ℂ)).im + lam.re * t)) := h
    _ = _ := by rw [mul_add, Real.exp_add]; ring_nf
theorem exists_norm_fiveTermKernelUHP_vertical_Iic (γ : SL(2, ℤ)) (ℓ p : ℤ)
    (w y τ : ℂ) (hτ : 0 < τ.im) (m : ℤ)
    (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re) (x : ℝ) :
    ∃ C T : ℝ, ∀ t : ℝ, t ≤ -T →
      ‖fiveTermKernelUHP γ ℓ p w y τ m ((x : ℂ) + (t : ℂ) * I)‖ ≤
        C * Real.exp ((-2 * π *
          ((((γ 1 0 : ℤ) : ℂ) * (w + y) /
            fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1)).re) * t) := by
  let e := fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ
  let mu : ℂ := ((γ 1 0 : ℤ) : ℂ) * (w + y) / e + ℓ + p - 1
  obtain ⟨C, T, hbound⟩ := exists_norm_fiveTermKernelUHP_le_lower γ ℓ p w y τ hτ m
  obtain ⟨U, hregion⟩ := fiveTerm_vertical_lower_region e he x T
  refine ⟨C * Real.exp (-2 * π * (mu * (x : ℂ)).im), U, ?_⟩
  intro t ht
  obtain ⟨ht, hte⟩ := hregion t ht
  have h := hbound ((x : ℂ) + (t : ℂ) * I) (by simpa using ht) hte
  change ‖fiveTermKernelUHP γ ℓ p w y τ m ((x : ℂ) + (t : ℂ) * I)‖ ≤
    C * Real.exp (-2 * π * (mu * ((x : ℂ) + (t : ℂ) * I)).im) at h
  rw [fiveTerm_vertical_phase] at h
  change ‖fiveTermKernelUHP γ ℓ p w y τ m ((x : ℂ) + (t : ℂ) * I)‖ ≤
    (C * Real.exp (-2 * π * (mu * (x : ℂ)).im)) *
      Real.exp ((-2 * π * mu.re) * t)
  calc
    _ ≤ C * Real.exp (-2 * π * ((mu * (x : ℂ)).im + mu.re * t)) := h
    _ = _ := by rw [mul_add, Real.exp_add]; ring_nf
private lemma fiveTerm_integrableOn_of_bound {f : ℝ → ℂ} (hf : Measurable f)
    {s : Set ℝ} (hs : MeasurableSet s) {g : ℝ → ℝ} (hg : IntegrableOn g s)
    (hfg : ∀ t ∈ s, ‖f t‖ ≤ g t) : IntegrableOn f s :=
  Integrable.mono' hg hf.aestronglyMeasurable ((ae_restrict_mem hs).mono hfg)
private theorem integrableOn_kernelUHP_vertical_Icc
    (γ : SL(2, ℤ)) (ℓ p : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im) (m : ℤ)
    (x δ : ℝ) (hδ : 0 < δ)
    (hR : ∀ t : ℝ, ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ,
      δ ≤ ‖((x : ℂ) + t * I) - u‖)
    (hL : ∀ t : ℝ, ∀ u ∈ faddeevModularUHPZeros γ (m + p) τ,
      δ ≤ ‖((x : ℂ) + t * I) + y - u‖) (a b : ℝ) :
    IntegrableOn (fun t : ℝ => fiveTermKernelUHP γ ℓ p w y τ m
      ((x : ℂ) + t * I)) (Icc a b) := by
  let z : ℝ → ℂ := fun t => (x : ℂ) + t * I
  let E : ℂ → ℝ := fiveTermGrowthExponent γ ℓ p m w y τ
  obtain ⟨C, hC⟩ := exists_norm_fiveTermKernelUHP_le γ ℓ p w y τ hτ m δ hδ
  have hz : Continuous z := by fun_prop
  have hE : Continuous E :=
    continuous_fiveTermKernelUHP_growthExponent γ ℓ p m w y τ
  have hdom : IntegrableOn (fun t : ℝ => C * Real.exp (E (z t))) (Icc a b) :=
    (continuous_const.mul (Real.continuous_exp.comp (hE.comp hz))).integrableOn_Icc
  apply fiveTerm_integrableOn_of_bound
    ((measurable_fiveTermKernelUHP γ ℓ p w y τ hτ m).comp hz.measurable)
    measurableSet_Icc hdom
  intro t _
  exact hC (z t) (hR t) (hL t)
private lemma fiveTerm_integrable_of_three_regions {f : ℝ → ℂ} {T : ℝ}
    (hlower : IntegrableOn f (Iic (-T))) (hmiddle : IntegrableOn f (Icc (-T) T))
    (hupper : IntegrableOn f (Ioi T)) : Integrable f := by
  have hcover : (Iic (-T) ∪ (Icc (-T) T ∪ Ioi T) : Set ℝ) = univ := by
    ext t
    simp only [mem_union, mem_Iic, mem_Icc, mem_Ioi, mem_univ, iff_true]
    by_cases ht : t ≤ -T
    · exact Or.inl ht
    · by_cases hT : t ≤ T
      · exact Or.inr (Or.inl ⟨(lt_of_not_ge ht).le, hT⟩)
      · exact Or.inr (Or.inr (lt_of_not_ge hT))
  rw [← integrableOn_univ, ← hcover, integrableOn_union, integrableOn_union]
  exact ⟨hlower, hmiddle, hupper⟩
private lemma fiveTerm_integrableOn_upper_of_exponential_bound {f : ℝ → ℂ}
    (hf : Measurable f) {C a T₀ T : ℝ} (ha : a < 0) (hT : T₀ ≤ T)
    (hbound : ∀ t, T₀ ≤ t → ‖f t‖ ≤ C * Real.exp (a * t)) :
    IntegrableOn f (Ioi T) := by
  apply fiveTerm_integrableOn_of_bound hf measurableSet_Ioi
    ((integrableOn_exp_mul_Ioi ha T).const_mul C)
  intro t ht
  exact hbound t (hT.trans ht.le)
private lemma fiveTerm_integrableOn_lower_of_exponential_bound {f : ℝ → ℂ}
    (hf : Measurable f) {C a T₀ T : ℝ} (ha : 0 < a) (hT : T₀ ≤ T)
    (hbound : ∀ t, t ≤ -T₀ → ‖f t‖ ≤ C * Real.exp (a * t)) :
    IntegrableOn f (Iic (-T)) := by
  apply fiveTerm_integrableOn_of_bound hf measurableSet_Iic
    ((integrableOn_exp_mul_Iic ha (-T)).const_mul C)
  intro t ht
  exact hbound t (ht.trans (neg_le_neg hT))
theorem integrable_fiveTermKernelUHP_of_separated
    (γ : SL(2, ℤ)) (ℓ p : ℤ) (w y τ : ℂ) (hτ : 0 < τ.im) (m : ℤ)
    (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)
    (hLam : 0 < ((((γ 1 0 : ℤ) : ℂ) * w /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ)).re)
    (hMu : ((((γ 1 0 : ℤ) : ℂ) * (w + y) /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1)).re < 0)
    (x δ : ℝ) (hδ : 0 < δ)
    (hR : ∀ t : ℝ, ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ,
      δ ≤ ‖((x : ℂ) + t * I) - u‖)
    (hL : ∀ t : ℝ, ∀ u ∈ faddeevModularUHPZeros γ (m + p) τ,
      δ ≤ ‖((x : ℂ) + t * I) + y - u‖) :
    Integrable (fun t : ℝ => fiveTermKernelUHP γ ℓ p w y τ m
      ((x : ℂ) + t * I)) := by
  let f : ℝ → ℂ := fun t => fiveTermKernelUHP γ ℓ p w y τ m ((x : ℂ) + t * I)
  have hf : Measurable f :=
    (measurable_fiveTermKernelUHP γ ℓ p w y τ hτ m).comp (by fun_prop)
  obtain ⟨Cu, Tu, hu⟩ :=
    exists_norm_fiveTermKernelUHP_vertical_Ici γ ℓ p w y τ hτ m he x
  obtain ⟨Cl, Tl, hl⟩ :=
    exists_norm_fiveTermKernelUHP_vertical_Iic γ ℓ p w y τ hτ m he x
  let T := max Tu Tl
  have hau : -2 * π *
      ((((γ 1 0 : ℤ) : ℂ) * w / fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ)).re < 0 := by
    nlinarith [Real.pi_pos, hLam]
  have hal : 0 < -2 * π *
      ((((γ 1 0 : ℤ) : ℂ) * (w + y) /
        fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1)).re := by
    nlinarith [Real.pi_pos, hMu]
  have hupper : IntegrableOn f (Ioi T) :=
    fiveTerm_integrableOn_upper_of_exponential_bound hf hau (le_max_left _ _) hu
  have hlower : IntegrableOn f (Iic (-T)) :=
    fiveTerm_integrableOn_lower_of_exponential_bound hf hal (le_max_right _ _) hl
  have hmiddle : IntegrableOn f (Icc (-T) T) :=
    integrableOn_kernelUHP_vertical_Icc
      γ ℓ p w y τ hτ m x δ hδ hR hL (-T) T
  exact fiveTerm_integrable_of_three_regions hlower hmiddle hupper
theorem integrable_fiveTermKernelUHP_of_regular
    (γ : SL(2, ℤ)) (hc : 0 < γ 1 0) (ℓ p m : ℤ) (w y τ : ℂ)
    (hτ : 0 < τ.im) (he : 0 < (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re)
    (hLam : 0 < ((((γ 1 0 : ℤ) : ℂ) * w /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ)).re)
    (hMu : ((((γ 1 0 : ℤ) : ℂ) * (w + y) /
      fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ + ℓ + p - 1)).re < 0)
    (x : ℝ)
    (hxP : ∀ u ∈ faddeevModularUHPPoles γ (m + 1) τ, u.re ≠ x)
    (hxL : (-((m + p : ℤ) : ℝ) * (fltDenominator (γ : (Matrix (Fin 2) (Fin 2) ℤ)) τ).re - 1) /
      (γ 1 0 : ℝ) - y.re < x) :
    Integrable (fun t : ℝ => fiveTermKernelUHP γ ℓ p w y τ m
      ((x : ℂ) + t * I)) := by
  obtain ⟨δ, hδ, hsep⟩ :=
    exists_pos_dist_fiveTerm_of_regular γ hc m p y τ hτ he x hxP hxL
  exact integrable_fiveTermKernelUHP_of_separated
    γ ℓ p w y τ hτ m he hLam hMu x δ hδ
    (fun t u hu => (hsep t).1 u hu) (fun t u hu => (hsep t).2 u hu)
end SIC
end
end
