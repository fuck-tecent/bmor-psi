import Conjectures.QuantumProblems.SicAllDimensions.P003
import Conjectures.QuantumProblems.SicAllDimensions.P007
import Conjectures.QuantumProblems.SicAllDimensions.P009
import Conjectures.QuantumProblems.SicAllDimensions.P013

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
open scoped MatrixGroups
namespace SIC
noncomputable def wordSigmaS (z τ : ℝ) : (M : SL(2, ℤ)) → 0 ≤ M 1 0 → ℂ
  | M, h0 =>
    if hz : M 1 0 = 0 then
      1
    else
      have hpos : 0 < M 1 0 := h0.lt_of_ne (Ne.symm hz)
      have h0' : 0 ≤ (hjStep M).2 1 0 := by
        rw [hjStep_snd_lowerLeft]; exact Int.emod_nonneg _ hpos.ne'
      have hlt : (hjStep M).2 1 0 < M 1 0 := by
        rw [hjStep_snd_lowerLeft]; exact Int.emod_lt_of_pos _ hpos
      sigmaSHonest (z / fltDenominator ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        * wordSigmaS z τ (hjStep M).2 h0'
termination_by M _ => M 1 0 |>.toNat
decreasing_by omega
theorem wordSigmaS_of_lowerLeft_eq_zero (z τ : ℝ) (M : SL(2, ℤ)) (h0 : 0 ≤ M 1 0)
    (hz : M 1 0 = 0) : wordSigmaS z τ M h0 = 1 := by
  rw [wordSigmaS, dite_eq_left hz]
theorem wordSigmaS_of_lowerLeft_ne_zero (z τ : ℝ) (M : SL(2, ℤ)) (h0 : 0 ≤ M 1 0)
    (hz : M 1 0 ≠ 0) (h0' : 0 ≤ (hjStep M).2 1 0) :
    wordSigmaS z τ M h0 =
      sigmaSHonest (z / fltDenominator ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        * wordSigmaS z τ (hjStep M).2 h0' := by
  rw [wordSigmaS, dite_eq_right hz]
theorem wordSigmaS_step (z τ : ℝ) {M N : SL(2, ℤ)} (h0 : 0 ≤ M 1 0) (hz : M 1 0 ≠ 0)
    (hN : (hjStep M).2 = N) (h0N : 0 ≤ N 1 0) :
    wordSigmaS z τ M h0 =
      sigmaSHonest (z / fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        * wordSigmaS z τ N h0N := by
  subst hN
  exact wordSigmaS_of_lowerLeft_ne_zero z τ M h0 hz h0N
inductive WordSigmaSVisits : SL(2, ℤ) → SL(2, ℤ) → Prop where
  | base {X : SL(2, ℤ)} (hz : X 1 0 ≠ 0) : WordSigmaSVisits X (hjStep X).2
  | tail {X Y : SL(2, ℤ)} (h : WordSigmaSVisits X Y) (hz : Y 1 0 ≠ 0) :
      WordSigmaSVisits X (hjStep Y).2
theorem WordSigmaSVisits.lowerLeft_nonneg {M N : SL(2, ℤ)} (h : WordSigmaSVisits M N) :
    0 ≤ N 1 0 := by
  induction h with
  | base hz => rw [hjStep_snd_lowerLeft]; exact Int.emod_nonneg _ hz
  | tail _ hz _ => rw [hjStep_snd_lowerLeft]; exact Int.emod_nonneg _ hz
theorem WordSigmaSVisits.trans {M N P : SL(2, ℤ)} (h₁ : WordSigmaSVisits M N)
    (h₂ : WordSigmaSVisits N P) : WordSigmaSVisits M P := by
  induction h₂ with
  | base hz => exact h₁.tail hz
  | tail _ hz ih => exact ih.tail hz
theorem WordSigmaSVisits.period_pos (τ : ℝ) (hτ : Irrational τ) {M N : SL(2, ℤ)}
    (h0 : 0 ≤ M 1 0) (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (h : WordSigmaSVisits M N) :
    0 < flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ ∧
      0 < fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
  induction h with
  | base hz =>
      exact flt_and_fltDenominator_pos_of_hjStep M τ hτ (h0.lt_of_ne (Ne.symm hz)) hjac
  | tail h hz ih =>
      obtain ⟨-, hjacY⟩ := ih
      have hYpos := (h.lowerLeft_nonneg).lt_of_ne (Ne.symm hz)
      exact flt_and_fltDenominator_pos_of_hjStep _ τ hτ hYpos hjacY
end SIC
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
def sfIntegralCorrection (k : ℤ) (τ τ' j : ℝ) : ℂ :=
  if τ' = τ then (if 0 < k then (j : ℂ) else 1)
  else if 0 < k then
    (j : ℂ) * qPochhammerFin (k - 1) τ τ / qPochhammerFin (k - 1) τ' τ'
  else
    qPochhammerFin (-k) ((k : ℂ) * τ') τ' /
      qPochhammerFin (-k) ((k : ℂ) * τ) τ
@[simp] theorem sfIntegralCorrection_zero (τ τ' j : ℝ) :
    sfIntegralCorrection 0 τ τ' j = 1 := by
  simp [sfIntegralCorrection, qPochhammerFin]
@[simp] theorem sfIntegralCorrection_self (k : ℤ) (τ j : ℝ) :
    sfIntegralCorrection k τ τ j = if 0 < k then (j : ℂ) else 1 := by
  simp [sfIntegralCorrection]
open scoped Classical in
def sfModularCocycleReal (r : Fin 2 → ℚ) (M : SL(2, ℤ))
    (_hM : M ∈ gammaSubgroup r) (h0 : 0 ≤ M 1 0) (τ : ℝ) : ℂ :=
  if IsIntegralIndex r then
    wordSigmaS 0 τ M h0 * sfIntegralCorrection (r 1).num τ
      (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
  else
    wordSigmaS (fracSymplecticFormRat r τ) τ M h0 /
      qPochhammerFin (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)))
        (((fracSymplecticFormRat r τ : ℝ) : ℂ) /
          ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))
        (((flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))
theorem sfModularCocycleReal_eq_of_not_isIntegralIndex {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hr : ¬ IsIntegralIndex r)
    (hM : M ∈ gammaSubgroup r) (h0 : 0 ≤ M 1 0) (τ : ℝ) :
    sfModularCocycleReal r M hM h0 τ =
      wordSigmaS (fracSymplecticFormRat r τ) τ M h0 /
        qPochhammerFin (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)))
          (((fracSymplecticFormRat r τ : ℝ) : ℂ) /
            ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))
          (((flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ)) := by
  rw [sfModularCocycleReal, ite_eq_right hr]
theorem sfModularCocycleReal_of_isIntegralIndex {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hr : IsIntegralIndex r)
    (hM : M ∈ gammaSubgroup r) (h0 : 0 ≤ M 1 0) (τ : ℝ) :
    sfModularCocycleReal r M hM h0 τ = wordSigmaS 0 τ M h0 *
      sfIntegralCorrection (r 1).num τ (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
  rw [sfModularCocycleReal, ite_eq_left hr]
@[simp] theorem sfModularCocycleReal_zero {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup 0) (h0 : 0 ≤ M 1 0) (τ : ℝ) :
    sfModularCocycleReal 0 M hM h0 τ = wordSigmaS 0 τ M h0 := by
  have hr : IsIntegralIndex 0 := fun _ => ⟨0, rfl⟩
  simp [sfModularCocycleReal_of_isIntegralIndex hr]
theorem sfModularCocycleReal_integral_of_flt_eq_self
    {r : Fin 2 → ℚ} {M : SL(2, ℤ)} (hr : IsIntegralIndex r)
    (hM : M ∈ gammaSubgroup r) (h0 : 0 ≤ M 1 0) {τ : ℝ}
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    sfModularCocycleReal r M hM h0 τ = wordSigmaS 0 τ M h0 *
      (if 0 < r 1 then (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℂ) else 1) := by
  simp [sfModularCocycleReal_of_isIntegralIndex hr, hfix, Rat.num_pos]
@[simp] theorem sfModularCocycleReal_one (r : Fin 2 → ℚ)
    (hM : (1 : SL(2, ℤ)) ∈ gammaSubgroup r)
    (h0 : 0 ≤ (1 : SL(2, ℤ)) 1 0) (τ : ℝ) :
    sfModularCocycleReal r 1 hM h0 τ = 1 := by
  have hz : (1 : SL(2, ℤ)) 1 0 = 0 := by simp
  simp [sfModularCocycleReal, wordSigmaS_of_lowerLeft_eq_zero _ _ _ _ hz,
    flt_one, fltDenominator_one, nQPInt, nQP, qPochhammerFin]
theorem sfModularCocycleReal_eq_of_nQP {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hr : ¬ IsIntegralIndex r)
    (hM : M ∈ gammaSubgroup r) (h0 : 0 ≤ M 1 0) (τ : ℝ) {n : ℤ}
    (hn : (n : ℚ) = nQP r (M : (Matrix (Fin 2) (Fin 2) ℤ))) :
    sfModularCocycleReal r M hM h0 τ =
      wordSigmaS (fracSymplecticFormRat r τ) τ M h0 /
        qPochhammerFin n
          (((fracSymplecticFormRat r τ : ℝ) : ℂ) /
            ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))
          (((flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ)) := by
  have : nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) = n := by
    rw [nQPInt, ← hn, Rat.num_intCast]
  rw [sfModularCocycleReal_eq_of_not_isIntegralIndex hr, this]
def sfModularCocycleRealInv (r : Fin 2 → ℚ) (M : SL(2, ℤ))
    (hM : M ∈ gammaSubgroup r) (h0 : 0 ≤ M 1 0) (τ : ℝ) : ℂ :=
  (sfModularCocycleReal r M hM h0
    (flt ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ))⁻¹
theorem sfModularCocycleRealInv_of_flt_eq_self {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) (h0 : 0 ≤ M 1 0) {τ : ℝ}
    (hτ : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    sfModularCocycleRealInv r M hM h0 τ = (sfModularCocycleReal r M hM h0 τ)⁻¹ := by
  rw [sfModularCocycleRealInv, flt_inv_of_flt_eq_self hτ hfix]
lemma sfModularCocycleReal_congr {r : Fin 2 → ℚ} {M N : SL(2, ℤ)} (hMN : M = N)
    (hM : M ∈ gammaSubgroup r) (h0 : 0 ≤ M 1 0)
    (hN : N ∈ gammaSubgroup r) (h0' : 0 ≤ N 1 0) (τ : ℝ) :
    sfModularCocycleReal r M hM h0 τ = sfModularCocycleReal r N hN h0' τ := by
  subst hMN; rfl
def sfModularCocycleRealTotal (r : Fin 2 → ℚ) (M : SL(2, ℤ))
    (hM : M ∈ gammaSubgroup r) (τ : ℝ) : ℂ :=
  if h : 0 ≤ M 1 0 then
    sfModularCocycleReal r M hM h τ
  else
    (sfModularCocycleReal r M⁻¹ (inv_mem_gammaSubgroup hM)
      (by rw [SL2Z.lowerLeft_inv]; omega) (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ))⁻¹
theorem sfModularCocycleRealTotal_of_nonneg {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) (h0 : 0 ≤ M 1 0) (τ : ℝ) :
    sfModularCocycleRealTotal r M hM τ = sfModularCocycleReal r M hM h0 τ :=
  dite_eq_left h0
theorem sfModularCocycleRealTotal_inv {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) (h0 : 0 < M 1 0) (τ : ℝ) :
    sfModularCocycleRealTotal r M⁻¹ (inv_mem_gammaSubgroup hM) τ =
      sfModularCocycleRealInv r M hM h0.le τ := by
  rw [sfModularCocycleRealTotal, dite_eq_right (by rw [SL2Z.lowerLeft_inv]; omega),
    sfModularCocycleRealInv]
  congr 1
  exact sfModularCocycleReal_congr (inv_inv M) _ _ _ _ _
theorem sfModularCocycleRealTotal_inv_of_flt_eq_self {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) (h0 : 0 < M 1 0) {τ : ℝ}
    (hden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    sfModularCocycleRealTotal r M⁻¹ (inv_mem_gammaSubgroup hM) τ =
      (sfModularCocycleRealTotal r M hM τ)⁻¹ := by
  rw [sfModularCocycleRealTotal_inv hM h0,
    sfModularCocycleRealInv_of_flt_eq_self hM h0.le hden hfix,
    sfModularCocycleRealTotal_of_nonneg hM h0.le]
lemma sfModularCocycleRealTotal_congr {r : Fin 2 → ℚ} {M N : SL(2, ℤ)} (hMN : M = N)
    (hM : M ∈ gammaSubgroup r)
    (hN : N ∈ gammaSubgroup r) (τ : ℝ) :
    sfModularCocycleRealTotal r M hM τ = sfModularCocycleRealTotal r N hN τ := by
  subst hMN; rfl
lemma sfModularCocycleRealTotal_congr_index {r s : Fin 2 → ℚ} (hrs : r = s)
    {M : SL(2, ℤ)} (hM : M ∈ gammaSubgroup r)
    (hM' : M ∈ gammaSubgroup s) (τ : ℝ) :
    sfModularCocycleRealTotal r M hM τ = sfModularCocycleRealTotal s M hM' τ := by
  subst s; rfl
theorem sfModularCocycleRealTotal_inv_of_lowerLeft_ne_zero {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r)
    (h0 : (M : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0 ≠ 0) {τ : ℝ}
    (hden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    sfModularCocycleRealTotal r M⁻¹ (inv_mem_gammaSubgroup hM) τ =
      (sfModularCocycleRealTotal r M hM τ)⁻¹ := by
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hinvpos : 0 < ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) 1 0 := by
      rw [SL2Z.lowerLeft_inv]; omega
    have hfix' : flt ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ :=
      flt_inv_of_flt_eq_self hden hfix
    have hden' : fltDenominator ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 := by
      intro h
      have hmul := fltDenominator_inv_mul_self_of_flt_eq_self hden hfix
      rw [h, zero_mul] at hmul
      exact zero_ne_one hmul
    have h := sfModularCocycleRealTotal_inv_of_flt_eq_self (inv_mem_gammaSubgroup hM)
      hinvpos hden' hfix'
    rw [sfModularCocycleRealTotal_congr (inv_inv M) _ hM] at h
    rw [h, inv_inv]
  · exact sfModularCocycleRealTotal_inv_of_flt_eq_self hM hpos hden hfix
open scoped Classical in
noncomputable def sfModularCocycleReal' (r : Fin 2 → ℚ) (M : SL(2, ℤ)) (τ : ℝ) : ℂ :=
  if h : M ∈ gammaSubgroup r then
    sfModularCocycleRealTotal r M h τ
  else 0
theorem sfModularCocycleReal'_of_mem {r : Fin 2 → ℚ} {M : SL(2, ℤ)}
    (hM : M ∈ gammaSubgroup r) (τ : ℝ) :
    sfModularCocycleReal' r M τ = sfModularCocycleRealTotal r M hM τ :=
  dite_eq_left hM
theorem qPochhammerFin_nQPInt_ne_zero_of_irrational {r : Fin 2 → ℚ} (hr : ¬ IsIntegralIndex r)
    (M : (Matrix (Fin 2) (Fin 2) ℤ)) {τ : ℝ} (hτ : Irrational τ)
    (hden : fltDenominator M τ ≠ 0) :
    qPochhammerFin (nQPInt r M)
        (((fracSymplecticFormRat r τ : ℝ) : ℂ) / ((fltDenominator M τ : ℝ) : ℂ))
        (((flt M τ : ℝ) : ℂ)) ≠ 0 := by
  have hlat := sigmaSLatticeFree_fracSymplecticFormRat_div hτ hr M hden
  rw [← Complex.ofReal_div]
  refine qPochhammerFin_ne_zero_of_forall_ne_int _ _ _ fun k _ m hkm => ?_
  exact hlat (-k) m (by push_cast; linarith)
end SIC
end
end

section
open ModularGroup MatrixGroups
open scoped MatrixGroups
namespace SIC
private lemma flt_mul_fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) (τ : ℝ)
    (hden : fltDenominator N τ ≠ 0) :
    flt N τ * fltDenominator N τ = (N 0 0 : ℝ) * τ + (N 0 1 : ℝ) := by
  have hden' : (N 1 0 : ℝ) * τ + (N 1 1 : ℝ) ≠ 0 := hden
  unfold flt fltDenominator
  exact div_mul_cancel₀ _ hden'
theorem SigmaSLatticeFree.div_fltDenominator {τ z : ℝ} (h : SigmaSLatticeFree τ z)
    {N : (Matrix (Fin 2) (Fin 2) ℤ)} (hden : fltDenominator N τ ≠ 0) :
    SigmaSLatticeFree (flt N τ) (z / fltDenominator N τ) := by
  have hJval : fltDenominator N τ = (N 1 0 : ℝ) * τ + (N 1 1 : ℝ) := rfl
  have hnum := flt_mul_fltDenominator N τ hden
  intro a b hab
  refine h (a * N 0 0 + b * N 1 0) (a * N 0 1 + b * N 1 1) ?_
  rw [div_eq_iff hden] at hab
  rw [hab, add_mul, mul_assoc, hnum, hJval]
  push_cast
  ring
theorem div_fltDenominator_add_lattice (M : SL(2, ℤ))
    (τ z : ℝ) (a b : ℤ)
    (hden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0) :
    (z + (a : ℝ) * τ + (b : ℝ)) /
        fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      z / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
        ((a * M 1 1 - b * M 1 0 : ℤ) : ℝ) *
          flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ
        + ((-(a * M 0 1) + b * M 0 0 : ℤ) : ℝ) := by
  have hJval : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      (M 1 0 : ℝ) * τ + (M 1 1 : ℝ) := rfl
  have hnum := flt_mul_fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ hden
  have hdetR : (M 0 0 : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ) = 1 := by
    exact det_fin_two_cast_eq_one M
  rw [div_eq_iff hden, add_mul, add_mul, div_mul_cancel₀ _ hden, mul_assoc, hnum, hJval]
  push_cast
  linear_combination (-((a : ℝ) * τ + (b : ℝ))) * hdetR
private lemma wordSigmaS_lattice_shift_base {τ : ℝ} (z : ℝ) (a b : ℤ) (M : SL(2, ℤ))
    (h0 : 0 ≤ M 1 0) (hz : M 1 0 = 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    wordSigmaS (z + a * τ + b) τ M h0 *
        qPochhammerFin (a * M 1 1 - b * M 1 0)
          ((z : ℂ) / ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))
          ((flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) =
      wordSigmaS z τ M h0 * qPochhammerFin a (z : ℂ) (τ : ℂ) := by
  have hindex : a * M 1 1 - b * M 1 0 = a := by
    rw [(diag_eq_one_of_lowerLeft_eq_zero hz hjac).2, hz]; ring
  rw [wordSigmaS_of_lowerLeft_eq_zero _ _ _ _ hz, wordSigmaS_of_lowerLeft_eq_zero _ _ _ _ hz,
    hindex, fltDenominator_eq_one_of_lowerLeft_eq_zero hz hjac,
    flt_eq_add_of_lowerLeft_eq_zero hz hjac, one_mul, one_mul, Complex.ofReal_one, div_one,
    show ((τ + (M 0 1 : ℝ) : ℝ) : ℂ) = ((τ : ℝ) : ℂ) + ((M 0 1 : ℤ) : ℂ) from by push_cast; ring]
  exact qPochhammerFin_tau_add_intCast a (z : ℂ) τ (M 0 1)
private lemma qPochhammerFin_lattice_hjStep {τ : ℝ} (hτ : Irrational τ)
    (z : ℝ) (a b : ℤ) {M N : SL(2, ℤ)} (hN : (hjStep M).2 = N) :
    qPochhammerFin (a * M 1 1 - b * M 1 0)
            ((z : ℂ) / ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))
            ((flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) =
          qPochhammerFin (-(-(a * N 0 1) + b * N 0 0))
            ((z : ℂ) / ((fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) /
              ((flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))
            (-1 / ((flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ)) := by
  have hN00 : N 0 0 = M 1 0 := by rw [← hN]; exact (hjStep_snd_entries M).1
  have hN01 : N 0 1 = M 1 1 := by rw [← hN]; exact hjStep_snd_topRight M
  have hMden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
        fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
    rw [← hN]; exact fltDenominator_hjStep M τ hτ
  have hMflt : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      ((hjStep M).1 : ℝ) - 1 / flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
    rw [← hN]; exact flt_hjStep M τ hτ
  rw [show a * M 1 1 - b * M 1 0 = -(-(a * N 0 1) + b * N 0 0) from by
        rw [hN00, hN01]; ring,
    hMden, hMflt,
    show ((((hjStep M).1 : ℝ) - 1 / flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) =
        (((-1 / flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ)) : ℂ) + ((hjStep M).1 : ℂ)
      from by push_cast; ring,
    qPochhammerFin_tau_add_intCast _ _
      ((-1 / flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ)
      (hjStep M).1]
  congr 1
  · push_cast; ring
  · push_cast; ring
private lemma wordSigmaS_lattice_shift_step {τ : ℝ} (hτ : Irrational τ)
    (z : ℝ) (a b : ℤ) (hlat : SigmaSLatticeFree τ z) {M N : SL(2, ℤ)}
    (h0 : 0 ≤ M 1 0) (hz : M 1 0 ≠ 0) (hN : (hjStep M).2 = N) (h0N : 0 ≤ N 1 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hih :
    wordSigmaS (z + a * τ + b) τ N h0N *
        qPochhammerFin (a * N 1 1 - b * N 1 0)
          ((z : ℂ) / ((fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))
          ((flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) =
      wordSigmaS z τ N h0N * qPochhammerFin a (z : ℂ) (τ : ℂ)) :
    wordSigmaS (z + a * τ + b) τ M h0 *
        qPochhammerFin (a * M 1 1 - b * M 1 0)
          ((z : ℂ) / ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))
          ((flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) =
      wordSigmaS z τ M h0 * qPochhammerFin a (z : ℂ) (τ : ℂ) := by
  have hpos : 0 < M 1 0 := h0.lt_of_ne (Ne.symm hz)
  obtain ⟨hνpos, hJpos⟩ := flt_and_fltDenominator_pos_of_hjStep M τ hτ hpos hjac
  rw [hN] at hνpos hJpos
  have hJ0 := hJpos.ne'
  have harg := div_fltDenominator_add_lattice N τ z a b hJ0
  have hss := sigmaSHonest_lattice_shift
    (z / fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ) (a * N 1 1 - b * N 1 0)
    (-(a * N 0 1) + b * N 0 0) hνpos (hlat.div_fltDenominator hJ0)
  rw [show ((z / fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) =
      (z : ℂ) / ((fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) from by
    push_cast; ring] at hss
  rw [wordSigmaS_step (z + a * τ + b) τ h0 hz hN h0N, wordSigmaS_step z τ h0 hz hN h0N,
    qPochhammerFin_lattice_hjStep hτ z a b hN, harg]
  linear_combination (wordSigmaS (z + a * τ + b) τ N h0N) * hss +
    (sigmaSHonest (z / fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) * hih
theorem wordSigmaS_lattice_shift {τ : ℝ} (hτ : Irrational τ) (z : ℝ) (a b : ℤ)
    (hlat : SigmaSLatticeFree τ z) (M : SL(2, ℤ)) (h0 : 0 ≤ M 1 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    wordSigmaS (z + a * τ + b) τ M h0 *
        qPochhammerFin (a * M 1 1 - b * M 1 0)
          ((z : ℂ) / ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))
          ((flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) =
      wordSigmaS z τ M h0 * qPochhammerFin a (z : ℂ) (τ : ℂ) := by
  induction M, h0 using wordSigmaS.induct with
  | case1 M h0 hz _ => exact wordSigmaS_lattice_shift_base z a b M h0 hz hjac
  | case2 M h0 hz hpos h0N _ _ ih =>
      have hJpos := (flt_and_fltDenominator_pos_of_hjStep M τ hτ hpos hjac).2
      exact wordSigmaS_lattice_shift_step hτ z a b hlat h0 hz rfl h0N hjac (ih hJpos)
end SIC
end

section
noncomputable section
open ModularGroup MatrixGroups
open scoped MatrixGroups
namespace SIC
private lemma div_eq_div_of_mul_eq_mul {P Q G H K L : ℂ} (hG : G ≠ 0) (hL : L ≠ 0)
    (h1 : P * G = Q * L) (h2 : G * H = K * L) : P / H = Q / K := by
  rcases eq_or_ne H 0 with hH | hH
  · have hK : K = 0 := by
      have hKL : K * L = 0 := by rw [← h2, hH, mul_zero]
      exact (mul_eq_zero.mp hKL).resolve_right hL
    rw [hH, hK, div_zero, div_zero]
  · have hK : K ≠ 0 := fun hK => hH (by
      have hGH : G * H = 0 := by rw [h2, hK, zero_mul]
      exact (mul_eq_zero.mp hGH).resolve_left hG)
    rw [div_eq_div_iff hH hK]
    refine mul_right_cancel₀ (mul_ne_zero hG hL) ?_
    linear_combination (K * L) * h1 - (Q * L) * h2
theorem sfModularCocycleReal_add_intVec (r : Fin 2 → ℚ) (s : Fin 2 → ℤ) (M : SL(2, ℤ))
    (hM : M ∈ gammaSubgroup r) (h0 : 0 ≤ M 1 0) {τ : ℝ}
    (hτ : Irrational τ) (hr : ¬ IsIntegralIndex r)
    (hdom : ((τ : ℝ) : ℂ) ∈ sfDomain (M : (Matrix (Fin 2) (Fin 2) ℤ)))
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    sfModularCocycleReal (r + fun i => (s i : ℚ)) M (add_intVec_mem_gammaSubgroup hM s) h0 τ =
      sfModularCocycleReal r M hM h0 τ := by
  have hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ :=
    (mem_sfDomain_ofReal_iff M τ).mp hdom
  have hJ0 : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 := hjac.ne'
  have hlat : SigmaSLatticeFree τ (fracSymplecticFormRat r τ) :=
    sigmaSLatticeFree_fracSymplecticFormRat hτ hr
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = s 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = -(s 0) := ⟨_, rfl⟩
  have hn' : nQPInt (r + fun i => (s i : ℚ)) (M : (Matrix (Fin 2) (Fin 2) ℤ)) =
      nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) +
        (-(M 1 0) * s 0 + (1 - M 1 1) * s 1) := nQPInt_add_intVec hM s
  have hcancel : (a * M 1 1 - b * M 1 0) +
      (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) + (-(M 1 0) * s 0 + (1 - M 1 1) * s 1)) =
      nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) + a := by
    rw [ha, hb]; ring
  have hz' : fracSymplecticFormRat (r + fun i => (s i : ℚ)) τ =
      fracSymplecticFormRat r τ + (a : ℝ) * τ + (b : ℝ) := by
    simp only [fracSymplecticFormRat, Pi.add_apply]
    rw [ha, hb]
    push_cast
    ring
  have hlatx : SigmaSLatticeFree τ
      (fracSymplecticFormRat r τ /
        fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
    have h := hlat.div_fltDenominator (N := (M : (Matrix (Fin 2) (Fin 2) ℤ))) hJ0
    rwa [hfix] at h
  have hlatx' : SigmaSLatticeFree τ
      ((fracSymplecticFormRat r τ + (a : ℝ) * τ + (b : ℝ)) /
        fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
    have h := (hlat.add a b).div_fltDenominator (N := (M : (Matrix (Fin 2) (Fin 2) ℤ))) hJ0
    rwa [hfix] at h
  have hfacx : ∀ j : ℤ, (1 : ℂ) - Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((fracSymplecticFormRat r τ : ℝ) : ℂ) /
        ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) +
          (j : ℂ) * (τ : ℂ))) ≠ 0 := by
    intro j
    have h := hlatx.one_sub_exp_ne_zero j
    rwa [show ((fracSymplecticFormRat r τ /
        fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) =
      ((fracSymplecticFormRat r τ : ℝ) : ℂ) /
        ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) from by
      push_cast; ring] at h
  have hfacx' : ∀ j : ℤ, (1 : ℂ) - Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((fracSymplecticFormRat r τ + (a : ℝ) * τ + (b : ℝ) : ℝ) : ℂ) /
        ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) +
          (j : ℂ) * (τ : ℂ))) ≠ 0 := by
    intro j
    have h := hlatx'.one_sub_exp_ne_zero j
    rwa [show (((fracSymplecticFormRat r τ + (a : ℝ) * τ + (b : ℝ)) /
        fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) =
      ((fracSymplecticFormRat r τ + (a : ℝ) * τ + (b : ℝ) : ℝ) : ℂ) /
        ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) from by
      push_cast; ring] at h
  have hshift := wordSigmaS_lattice_shift hτ (fracSymplecticFormRat r τ) a b hlat M h0 hjac
  rw [hfix] at hshift
  obtain ⟨c, hc⟩ := exists_fracSymplecticFormRat_div_fltDenominator hM hJ0 hfix
  have hcC : ((fracSymplecticFormRat r τ : ℝ) : ℂ) /
        ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) +
        ((nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) : ℤ) : ℂ) * (τ : ℂ) =
      ((fracSymplecticFormRat r τ : ℝ) : ℂ) + (c : ℂ) := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) hc
    push_cast at h ⊢
    linear_combination h
  have hargC : ((fracSymplecticFormRat r τ + (a : ℝ) * τ + (b : ℝ) : ℝ) : ℂ) /
        ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) =
      ((fracSymplecticFormRat r τ : ℝ) : ℂ) /
          ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) +
        ((a * M 1 1 - b * M 1 0 : ℤ) : ℂ) * (τ : ℂ) +
        ((-(a * M 0 1) + b * M 0 0 : ℤ) : ℂ) := by
    have h := div_fltDenominator_add_lattice M τ
      (fracSymplecticFormRat r τ) a b hJ0
    rw [hfix] at h
    have h' := congrArg (fun x : ℝ => (x : ℂ)) h
    push_cast at h' ⊢
    linear_combination h'
  have hdenrel :
      qPochhammerFin (a * M 1 1 - b * M 1 0)
          (((fracSymplecticFormRat r τ : ℝ) : ℂ) /
            ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ)) (τ : ℂ) *
        qPochhammerFin (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)) +
            (-(M 1 0) * s 0 + (1 - M 1 1) * s 1))
          (((fracSymplecticFormRat r τ + (a : ℝ) * τ + (b : ℝ) : ℝ) : ℂ) /
            ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ)) (τ : ℂ) =
      qPochhammerFin (nQPInt r (M : (Matrix (Fin 2) (Fin 2) ℤ)))
          (((fracSymplecticFormRat r τ : ℝ) : ℂ) /
            ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ)) (τ : ℂ) *
        qPochhammerFin a ((fracSymplecticFormRat r τ : ℝ) : ℂ) (τ : ℂ) := by
    rw [hargC, qPochhammerFin_add_intCast, ← qPochhammerFin_add _ _ _ _ hfacx, hcancel,
      qPochhammerFin_add _ _ _ _ hfacx, hcC, qPochhammerFin_add_intCast]
  have hr' : ¬ IsIntegralIndex (r + fun i => (s i : ℚ)) := by
    intro h
    apply hr
    simpa only [add_sub_cancel_right] using
      isIntegralIndex_sub h (show IsIntegralIndex (fun i => (s i : ℚ)) from fun i => ⟨s i, rfl⟩)
  rw [sfModularCocycleReal_eq_of_not_isIntegralIndex hr',
    sfModularCocycleReal_eq_of_not_isIntegralIndex hr]
  rw [hz', hn', hfix]
  exact div_eq_div_of_mul_eq_mul
    (qPochhammerFin_ne_zero_of_forall_factor_ne_zero _ _ _ hfacx)
    (qPochhammerFin_ne_zero_of_forall_factor_ne_zero _ _ _ hlat.one_sub_exp_ne_zero)
    hshift hdenrel
theorem sfModularCocycleReal_congr_of_sub_intVec (r r' : Fin 2 → ℚ) (M : SL(2, ℤ))
    (hM : M ∈ gammaSubgroup r)
    (hM' : M ∈ gammaSubgroup r') (h0 : 0 ≤ M 1 0) {τ : ℝ}
    (hτ : Irrational τ) (hr : ¬ IsIntegralIndex r)
    (hdom : ((τ : ℝ) : ℂ) ∈ sfDomain (M : (Matrix (Fin 2) (Fin 2) ℤ)))
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ)
    (hdiff : ∀ i, ∃ m : ℤ, r' i - r i = (m : ℚ)) :
    sfModularCocycleReal r' M hM' h0 τ = sfModularCocycleReal r M hM h0 τ := by
  choose s hs using hdiff
  have hs' : r' = r + fun i => (s i : ℚ) := by
    funext i
    have h := hs i
    simp only [Pi.add_apply]
    linarith
  subst hs'
  exact sfModularCocycleReal_add_intVec r s M hM h0 hτ hr hdom hfix
theorem sfModularCocycleRealTotal_congr_of_sub_intVec
    (r r' : Fin 2 → ℚ) (M : SL(2, ℤ))
    (hM : M ∈ gammaSubgroup r)
    (hM' : M ∈ gammaSubgroup r') {τ : ℝ}
    (hτ : Irrational τ) (hr : ¬ IsIntegralIndex r)
    (hdom : ((τ : ℝ) : ℂ) ∈ sfDomain (M : (Matrix (Fin 2) (Fin 2) ℤ)))
    (hdomInv : ((τ : ℝ) : ℂ) ∈
      sfDomain ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)))
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ)
    (hlower : M 1 0 ≠ 0)
    (hdiff : ∀ i, ∃ m : ℤ, r' i - r i = (m : ℚ)) :
    sfModularCocycleRealTotal r' M hM' τ =
      sfModularCocycleRealTotal r M hM τ := by
  rcases lt_or_gt_of_ne hlower with hneg | hpos
  · have hposInv : 0 ≤ (M⁻¹ : SL(2, ℤ)) 1 0 := by
      rw [SL2Z.lowerLeft_inv]
      omega
    have hfixInv :
        flt ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ :=
      flt_inv_of_flt_eq_self
        ((mem_sfDomain_ofReal_iff M τ).mp hdom).ne' hfix
    have hword := sfModularCocycleReal_congr_of_sub_intVec r r' M⁻¹
      (inv_mem_gammaSubgroup hM) (inv_mem_gammaSubgroup hM') hposInv hτ hr
      hdomInv hfixInv hdiff
    rw [sfModularCocycleRealTotal, dite_eq_right (by omega),
      sfModularCocycleRealTotal, dite_eq_right (by omega), hfix]
    exact congrArg Inv.inv hword
  · rw [sfModularCocycleRealTotal_of_nonneg hM' hpos.le,
      sfModularCocycleRealTotal_of_nonneg hM hpos.le]
    exact sfModularCocycleReal_congr_of_sub_intVec r r' M hM hM' hpos.le hτ hr
      hdom hfix hdiff
end SIC
end
end

section
namespace SIC
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {k : Type*} [Field k]
structure FiniteQuantumDilog (M : MetricGroup G k) where
  toFun : G → k
  reflection (x : G) :
    toFun x * toFun (-x) = (M.gaussian x)⁻¹ + M.sqrtCard * toFun 0 * (if x = 0 then 1 else 0)
  product (x y : G) :
    M.sqrtCard⁻¹ * ∑ t, toFun t * M.gaussian t * toFun (x - t) * M.bichar t y =
      M.gaussian (x + y) * toFun (-x - y) * toFun x * toFun y -
        (Fintype.card G : k) * toFun 0 * ((if x = 0 then 1 else 0) * (if y = 0 then 1 else 0))
private theorem reflection_sum (M : MetricGroup G k) (E : G → k)
    (hrefl : ∀ x, E x * E (-x) = (M.gaussian x)⁻¹ +
      M.sqrtCard * E 0 * (if x = 0 then 1 else 0)) :
    (∑ t, E t * M.gaussian t * E (-t)) =
      (Fintype.card G : k) + M.sqrtCard * E 0 := by
  have hsummand (t : G) : E t * M.gaussian t * E (-t) =
      1 + M.sqrtCard * E 0 * (if t = 0 then 1 else 0) := by
    calc
      _ = M.gaussian t * (E t * E (-t)) := by ring
      _ = M.gaussian t * ((M.gaussian t)⁻¹ +
          M.sqrtCard * E 0 * (if t = 0 then 1 else 0)) := by rw [hrefl]
      _ = _ := by
        by_cases ht : t = 0
        · subst t
          simp [M.gaussian_zero]
        · simp [ht, M.gaussian_ne_zero t]
  simp_rw [hsummand]
  rw [Finset.sum_add_distrib]
  simp
namespace FiniteQuantumDilog
variable {M : MetricGroup G k}
instance : CoeFun (FiniteQuantumDilog M) (fun _ => G → k) :=
  ⟨toFun⟩
variable (E : FiniteQuantumDilog M)
theorem zero_sq : E 0 ^ 2 = M.sqrtCard * E 0 + 1 := by
  simpa only [neg_zero, M.gaussian_zero, inv_one, ite_true, mul_one, pow_two,
    mul_comm (1 : k) (M.sqrtCard * E 0), add_comm] using E.reflection 0
theorem mul_neg_of_ne_zero {x : G} (hx : x ≠ 0) : E x * E (-x) = (M.gaussian x)⁻¹ := by
  simpa [hx] using E.reflection x
theorem ne_zero (x : G) : E x ≠ 0 := by
  by_cases hx : x = 0
  · subst x
    intro h
    have hsq := E.zero_sq
    simp [h] at hsq
  · intro h
    have hr := E.mul_neg_of_ne_zero hx
    rw [h, zero_mul] at hr
    exact (inv_ne_zero (M.gaussian_ne_zero x)) hr.symm
theorem inv_eq (x : G) :
    (E x)⁻¹ = M.gaussian x * E (-x) - M.sqrtCard * (if x = 0 then 1 else 0) := by
  by_cases hx : x = 0
  · subst x
    simp only [M.gaussian_zero, one_mul, neg_zero, ite_true, mul_one]
    have h := E.zero_sq
    have he : E 0 * (E 0 - M.sqrtCard) = 1 := by
      calc
        _ = E 0 ^ 2 - M.sqrtCard * E 0 := by ring
        _ = 1 := by rw [h]; ring
    rw [(eq_inv_of_mul_eq_one_right he).symm]
  · have hr := E.mul_neg_of_ne_zero hx
    simp only [ite_eq_right hx, mul_zero, sub_zero]
    apply inv_eq_of_mul_eq_one_right
    calc
      E x * (M.gaussian x * E (-x)) = M.gaussian x * (E x * E (-x)) := by ring
      _ = 1 := by rw [hr, mul_inv_cancel₀ (M.gaussian_ne_zero x)]
def multiplier : k :=
  M.fourier E 0 / E 0
private theorem product_sum_left (E : FiniteQuantumDilog M) (y : G) :
    (∑ x, M.sqrtCard⁻¹ *
      ∑ t, E t * M.gaussian t * E (x - t) * M.bichar t y) =
      M.sqrtCard * M.fourier E 0 *
        M.fourier (fun t => M.gaussian t * E t) (-y) := by
  have hinner (t : G) :
      (∑ x, E t * M.gaussian t * E (x - t) * M.bichar t y) =
        (∑ x, E x) * (M.gaussian t * E t * M.bichar t y) := by
    calc
      _ = (M.gaussian t * E t * M.bichar t y) * ∑ x, E (x - t) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by
        rw [show (∑ x, E (x - t)) = ∑ x, E x from by
          apply Fintype.sum_equiv (Equiv.subRight t)
          intro x
          rfl]
        ring
  calc
    _ = M.sqrtCard⁻¹ *
        ∑ x, ∑ t, E t * M.gaussian t * E (x - t) * M.bichar t y := by
          rw [Finset.mul_sum]
    _ = M.sqrtCard⁻¹ *
        ∑ t, ∑ x, E t * M.gaussian t * E (x - t) * M.bichar t y := by
          rw [Finset.sum_comm]
    _ = M.sqrtCard⁻¹ * ((∑ x, E x) *
        ∑ t, M.gaussian t * E t * M.bichar t y) := by
          congr 1
          simp_rw [hinner]
          rw [Finset.mul_sum]
    _ = _ := by
      simp only [MetricGroup.fourier, neg_zero, neg_neg, M.bichar_zero_right, mul_one]
      field_simp [M.sqrtCard_ne_zero]
private theorem product_sum_reflected (E : FiniteQuantumDilog M) {y : G} (hy : y ≠ 0) :
    (∑ x, M.gaussian (x + y) * E (-x - y) * E x) = M.sqrtCard * E 0 := by
  have hreindex : (∑ x, M.gaussian (x + y) * E (-x - y) * E x) =
      ∑ t, E t * M.gaussian t * E (-y - t) := by
    apply Fintype.sum_equiv ((Equiv.neg G).trans (Equiv.subRight y))
    intro x
    simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
    rw [show -y - (-x - y) = x by abel,
      show -x - y = -(x + y) by abel, M.gaussian_neg]
    ring
  have hprod : M.sqrtCard⁻¹ *
      ∑ t, E t * M.gaussian t * E (-y - t) = E 0 := by
    have hp := E.product (-y) 0
    have hny : -y ≠ 0 := neg_ne_zero.mpr hy
    simp only [add_zero, sub_zero, M.bichar_zero_right, mul_one,
      ite_true, ite_eq_right hny, mul_zero, sub_zero, M.gaussian_neg] at hp
    calc
      _ = M.gaussian y * E y * E (-y) * E 0 := by simpa only [neg_neg] using hp
      _ = E 0 := by
        rw [show M.gaussian y * E y * E (-y) * E 0 =
          M.gaussian y * (E y * E (-y)) * E 0 by ring,
          E.mul_neg_of_ne_zero hy, mul_inv_cancel₀ (M.gaussian_ne_zero y), one_mul]
  calc
    _ = M.sqrtCard * (M.sqrtCard⁻¹ *
        ∑ x, M.gaussian (x + y) * E (-x - y) * E x) := by
          field_simp [M.sqrtCard_ne_zero]
    _ = M.sqrtCard * E 0 := by rw [hreindex, hprod]
private theorem product_sum_reflected_zero (E : FiniteQuantumDilog M) :
    (∑ x, M.gaussian x * E (-x) * E x) =
      (Fintype.card G : k) + M.sqrtCard * E 0 := by
  calc
    _ = ∑ x, E x * M.gaussian x * E (-x) := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := reflection_sum M E E.reflection
private theorem product_sum_right (E : FiniteQuantumDilog M) (y : G) :
    (∑ x, (M.gaussian (x + y) * E (-x - y) * E x * E y -
      (Fintype.card G : k) * E 0 *
        ((if x = 0 then 1 else 0) * (if y = 0 then 1 else 0)))) =
      M.sqrtCard * E 0 * E y := by
  have hdelta : (∑ x : G, (Fintype.card G : k) * E 0 *
      ((if x = 0 then 1 else 0) * (if y = 0 then 1 else 0))) =
      (Fintype.card G : k) * E 0 * (if y = 0 then 1 else 0) := by
    by_cases hy : y = 0 <;> simp [hy]
  have hsum : (∑ x, (M.gaussian (x + y) * E (-x - y) * E x * E y -
      (Fintype.card G : k) * E 0 *
        ((if x = 0 then 1 else 0) * (if y = 0 then 1 else 0)))) =
      (∑ x, M.gaussian (x + y) * E (-x - y) * E x) * E y -
        (Fintype.card G : k) * E 0 * (if y = 0 then 1 else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_mul, hdelta]
  by_cases hy : y = 0
  · subst y
    simp only [add_zero, sub_zero, ite_true, mul_one] at hsum ⊢
    rw [hsum, product_sum_reflected_zero E]
    ring
  · rw [hsum, ite_eq_right hy, mul_zero, sub_zero, product_sum_reflected E hy]
private theorem product_fourier_pair (E : FiniteQuantumDilog M) (z : G) :
    M.fourier E 0 * M.fourier (fun t => M.gaussian t * E t) z =
      E 0 * E (-z) := by
  have hsum (y : G) :
      M.sqrtCard * M.fourier E 0 *
          M.fourier (fun t => M.gaussian t * E t) (-y) =
        M.sqrtCard * E 0 * E y := by
    calc
      _ = ∑ x, M.sqrtCard⁻¹ *
          ∑ t, E t * M.gaussian t * E (x - t) * M.bichar t y :=
        (product_sum_left E y).symm
      _ = ∑ x, (M.gaussian (x + y) * E (-x - y) * E x * E y -
          (Fintype.card G : k) * E 0 *
            ((if x = 0 then 1 else 0) * (if y = 0 then 1 else 0))) := by
        apply Finset.sum_congr rfl
        intro x _
        exact E.product x y
      _ = _ := product_sum_right E y
  have hc := mul_left_cancel₀ M.sqrtCard_ne_zero (show
      M.sqrtCard * (M.fourier E 0 *
        M.fourier (fun t => M.gaussian t * E t) z) =
      M.sqrtCard * (E 0 * E (-z)) from by
        simpa only [neg_neg, mul_assoc] using hsum (-z))
  exact hc
theorem fourier_eq (x : G) : M.fourier E x = E.multiplier * M.gaussian x * E x := by
  let F : G → k := fun t => M.gaussian t * E t
  have hpair : (fun z => M.fourier E 0 * M.fourier F z) =
      (fun z => E 0 * E (-z)) := by
    funext z
    exact E.product_fourier_pair z
  have htransform (z : G) :
      M.fourier E 0 * F z = E 0 * M.fourier E z := by
    have h := congrArg (fun f : G → k => M.fourier f (-z)) hpair
    rw [M.fourier_const_mul, M.fourier_const_mul,
      M.fourier_fourier, M.fourier_comp_neg] at h
    simpa only [neg_neg] using h
  apply mul_left_cancel₀ (E.ne_zero 0)
  calc
    E 0 * M.fourier E x = M.fourier E 0 * F x := (htransform x).symm
    _ = E 0 * (E.multiplier * M.gaussian x * E x) := by
      simp only [multiplier, F]
      field_simp [E.ne_zero 0]
theorem multiplier_pow_three : E.multiplier ^ 3 = M.gaussSum := by
  have hW1 : M.weil E = fun x => E.multiplier * E x := by
    funext x
    rw [MetricGroup.weil, E.fourier_eq x]
    field_simp [M.gaussian_ne_zero x]
  have hW2 : M.weil (M.weil E) = fun x => E.multiplier ^ 2 * E x := by
    funext x
    rw [hW1, M.weil_const_mul, hW1]
    ring
  have hW3 : M.weil (M.weil (M.weil E)) 0 = E.multiplier ^ 3 * E 0 := by
    rw [hW2, M.weil_const_mul, hW1]
    ring
  apply mul_right_cancel₀ (E.ne_zero 0)
  calc
    E.multiplier ^ 3 * E 0 = M.weil (M.weil (M.weil E)) 0 := hW3.symm
    _ = M.gaussSum * E 0 := M.weil_weil_weil E 0
end FiniteQuantumDilog
omit [DecidableEq G] in
private theorem fiveTerm_E_ne_zero (M : MetricGroup G k) {E Fm : G → k}
    (hrefl : ∀ x, E x * Fm (-x) = (M.gaussian x)⁻¹) (x : G) : E x ≠ 0 := by
  intro h
  have hr := hrefl x
  rw [h, zero_mul] at hr
  exact (inv_ne_zero (M.gaussian_ne_zero x)) hr.symm
omit [DecidableEq G] in
private theorem fiveTerm_inv_Fm_neg (M : MetricGroup G k) {E Fm : G → k}
    (hrefl : ∀ x, E x * Fm (-x) = (M.gaussian x)⁻¹) (x : G) :
    (Fm (-x))⁻¹ = M.gaussian x * E x := by
  apply inv_eq_of_mul_eq_one_right
  calc
    Fm (-x) * (M.gaussian x * E x) = M.gaussian x * (E x * Fm (-x)) := by ring
    _ = 1 := by rw [hrefl, mul_inv_cancel₀ (M.gaussian_ne_zero x)]
private theorem fiveTerm_ratio (M : MetricGroup G k) {E Fm : G → k}
    (hrefl : ∀ x, E x * Fm (-x) = (M.gaussian x)⁻¹)
    (hFm : ∀ x, x ≠ 0 → Fm x = E x) (x : G) :
    E x / Fm x = if x = 0 then E 0 ^ 2 else 1 := by
  by_cases hx : x = 0
  · subst x
    simp only [ite_true]
    have hi := fiveTerm_inv_Fm_neg M hrefl (0 : G)
    simp only [neg_zero, M.gaussian_zero, one_mul] at hi
    rw [div_eq_mul_inv, hi]
    ring
  · rw [ite_eq_right hx, hFm x hx, div_self (fiveTerm_E_ne_zero M hrefl x)]
omit [DecidableEq G] in
theorem MetricGroup.fiveTerm_zero_right (M : MetricGroup G k) {E Fm : G → k}
    (hrefl : ∀ x, E x * Fm (-x) = (M.gaussian x)⁻¹) (hFm : ∀ x, x ≠ 0 → Fm x = E x)
    (hzero : E 0 ^ 2 = M.sqrtCard * E 0 + 1) {u : G} (hu : u ≠ 0) :
    M.sqrtCard⁻¹ * ∑ x, M.bichar x u * (E x / Fm x) = E u / (Fm u * Fm 0) := by
  classical
  have hsum : (∑ x, M.bichar x u * (E x / Fm x)) = E 0 ^ 2 - 1 := by
    calc
      _ = ∑ x : G, (M.bichar x u + if x = 0 then E 0 ^ 2 - 1 else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [fiveTerm_ratio M hrefl hFm x]
        by_cases hx : x = 0
        · subst x
          simp [M.bichar_zero_left]
        · simp [hx]
      _ = (∑ x : G, M.bichar x u) + (E 0 ^ 2 - 1) := by
        rw [Finset.sum_add_distrib]
        simp
      _ = _ := by
        have hchar := M.sum_bichar u
        rw [ite_eq_right hu] at hchar
        have hcomm : (∑ x : G, M.bichar x u) = ∑ x : G, M.bichar u x := by
          apply Finset.sum_congr rfl
          intro x _
          exact M.bichar_comm x u
        rw [hcomm, hchar]
        simp
  have hi := fiveTerm_inv_Fm_neg M hrefl (0 : G)
  simp only [neg_zero, M.gaussian_zero, one_mul] at hi
  calc
    _ = E 0 := by
      rw [hsum, hzero]
      field_simp [M.sqrtCard_ne_zero]
      ring
    _ = E u / (Fm u * Fm 0) := by
      rw [hFm u hu, div_mul_eq_div_mul_one_div,
        div_self (fiveTerm_E_ne_zero M hrefl u), one_mul]
      simpa only [one_div] using hi.symm
private theorem fiveTerm_reflection (M : MetricGroup G k) {E Fm : G → k}
    (hrefl : ∀ x, E x * Fm (-x) = (M.gaussian x)⁻¹)
    (hFm : ∀ x, x ≠ 0 → Fm x = E x)
    (hzero : E 0 ^ 2 = M.sqrtCard * E 0 + 1) (x : G) :
    E x * E (-x) = (M.gaussian x)⁻¹ +
      M.sqrtCard * E 0 * (if x = 0 then 1 else 0) := by
  by_cases hx : x = 0
  · subst x
    simpa [M.gaussian_zero, pow_two, add_comm] using hzero
  · have hneg : -x ≠ 0 := neg_ne_zero.mpr hx
    simpa [hx, hFm (-x) hneg] using hrefl x
omit [DecidableEq G] in
private theorem fiveTerm_product_summand (M : MetricGroup G k) {E Fm : G → k}
    (hrefl : ∀ x, E x * Fm (-x) = (M.gaussian x)⁻¹)
    (x y t : G) :
    M.bichar t (x + y) * (E t / Fm (t + -y)) =
      M.gaussian y * (E t * M.gaussian t * E (y - t) * M.bichar t x) := by
  have ht : t + -y = -(y - t) := by abel
  have hg : M.gaussian (y - t) =
      M.gaussian y * M.gaussian t * (M.bichar t y)⁻¹ := by
    rw [show y - t = y + -t by abel, M.gaussian_add y (-t),
      M.gaussian_neg t, M.bichar_neg_right y t, M.bichar_comm y t]
  rw [ht, div_eq_mul_inv, fiveTerm_inv_Fm_neg M hrefl (y - t), hg,
    M.bichar_add_right t x y]
  field_simp [M.bichar_ne_zero t y]
omit [DecidableEq G] in
private theorem fiveTerm_product_quotient (M : MetricGroup G k) {E Fm : G → k}
    (hrefl : ∀ x, E x * Fm (-x) = (M.gaussian x)⁻¹)
    (x y : G) :
    E x / (Fm (x + y) * Fm (-y)) =
      M.gaussian y * (M.gaussian (x + y) * E (-x - y) * E x * E y) := by
  have hsum : (Fm (x + y))⁻¹ = M.gaussian (x + y) * E (-x - y) := by
    have h := fiveTerm_inv_Fm_neg M hrefl (-(x + y))
    simp only [neg_neg, M.gaussian_neg] at h
    convert h using 1
    abel_nf
  have hy := fiveTerm_inv_Fm_neg M hrefl y
  rw [div_eq_mul_inv, mul_inv_rev, hsum, hy]
  ring
omit [DecidableEq G] in
private theorem fiveTerm_nonzero_pair (M : MetricGroup G k) {E Fm : G → k}
    (hrefl : ∀ x, E x * Fm (-x) = (M.gaussian x)⁻¹)
    (hFm : ∀ x, x ≠ 0 → Fm x = E x)
    (hzero : E 0 ^ 2 = M.sqrtCard * E 0 + 1)
    (hfive : ∀ u v, v ≠ 0 →
      M.sqrtCard⁻¹ * ∑ x, M.bichar x u * (E x / Fm (x + v)) = E (u + v) / (Fm u * Fm v))
    {u v : G} (hpair : (u, v) ≠ (0, 0)) :
    M.sqrtCard⁻¹ * ∑ x, M.bichar x u * (E x / Fm (x + v)) =
      E (u + v) / (Fm u * Fm v) := by
  by_cases hv : v = 0
  · subst v
    have hu : u ≠ 0 := by
      intro h
      exact hpair (by simp [h])
    simpa using M.fiveTerm_zero_right hrefl hFm hzero hu
  · exact hfive u v hv
omit [DecidableEq G] in
private theorem fiveTerm_product_nonzero (M : MetricGroup G k) {E Fm : G → k}
    (hrefl : ∀ x, E x * Fm (-x) = (M.gaussian x)⁻¹)
    (hFm : ∀ x, x ≠ 0 → Fm x = E x)
    (hzero : E 0 ^ 2 = M.sqrtCard * E 0 + 1)
    (hfive : ∀ u v, v ≠ 0 →
      M.sqrtCard⁻¹ * ∑ x, M.bichar x u * (E x / Fm (x + v)) = E (u + v) / (Fm u * Fm v))
    {x y : G} (hpair : (x, y) ≠ (0, 0)) :
    M.sqrtCard⁻¹ * ∑ t, E t * M.gaussian t * E (x - t) * M.bichar t y =
      M.gaussian (x + y) * E (-x - y) * E x * E y := by
  have hpair' : (x + y, -x) ≠ (0, 0) := by
    intro h
    have hx : x = 0 := neg_eq_zero.mp (congrArg Prod.snd h)
    have hy : y = 0 := by simpa [hx] using congrArg Prod.fst h
    exact hpair (by simp [hx, hy])
  have h := fiveTerm_nonzero_pair M hrefl hFm hzero hfive hpair'
  have hsum : (∑ t, M.bichar t (x + y) * (E t / Fm (t + -x))) =
      M.gaussian x * ∑ t, E t * M.gaussian t * E (x - t) * M.bichar t y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => by
      simpa only [add_comm y x] using fiveTerm_product_summand M hrefl y x t)
  have hq : E y / (Fm (x + y) * Fm (-x)) =
      M.gaussian x * (M.gaussian (x + y) * E (-x - y) * E x * E y) := by
    calc
      _ = E y / (Fm (y + x) * Fm (-x)) := by rw [add_comm x y]
      _ = M.gaussian x * (M.gaussian (y + x) * E (-y - x) * E y * E x) :=
        fiveTerm_product_quotient M hrefl y x
      _ = _ := by
        rw [add_comm y x, show -y - x = -x - y by abel]
        ring
  rw [show x + y + -x = y by abel, hsum, hq] at h
  apply mul_left_cancel₀ (M.gaussian_ne_zero x)
  calc
    M.gaussian x * (M.sqrtCard⁻¹ *
        ∑ t, E t * M.gaussian t * E (x - t) * M.bichar t y) =
      M.sqrtCard⁻¹ * (M.gaussian x *
        ∑ t, E t * M.gaussian t * E (x - t) * M.bichar t y) := by ring
    _ = _ := h
omit [DecidableEq G] in
private theorem fiveTerm_product_zero (M : MetricGroup G k) {E Fm : G → k}
    (hrefl : ∀ x, E x * Fm (-x) = (M.gaussian x)⁻¹)
    (hFm : ∀ x, x ≠ 0 → Fm x = E x)
    (hzero : E 0 ^ 2 = M.sqrtCard * E 0 + 1) :
    M.sqrtCard⁻¹ * ∑ t, E t * M.gaussian t * E (-t) * M.bichar t 0 =
      E 0 ^ 3 - (Fintype.card G : k) * E 0 := by
  classical
  have hsum : (∑ t, E t * M.gaussian t * E (-t) * M.bichar t 0) =
      (Fintype.card G : k) + M.sqrtCard * E 0 := by
    simp only [M.bichar_zero_right, mul_one]
    exact reflection_sum M E (fiveTerm_reflection M hrefl hFm hzero)
  have hright : E 0 ^ 3 - (Fintype.card G : k) * E 0 = E 0 + M.sqrtCard := by
    rw [← M.sqrtCard_sq]
    calc
      E 0 ^ 3 - M.sqrtCard ^ 2 * E 0 =
          (E 0 + M.sqrtCard) * (E 0 ^ 2 - M.sqrtCard * E 0 - 1) +
            E 0 + M.sqrtCard := by ring
      _ = _ := by rw [hzero]; ring
  rw [hsum, hright, ← M.sqrtCard_sq]
  field_simp [M.sqrtCard_ne_zero]
  ring
def FiniteQuantumDilog.ofFiveTerm (M : MetricGroup G k) (E Fm : G → k)
    (hrefl : ∀ x, E x * Fm (-x) = (M.gaussian x)⁻¹) (hFm : ∀ x, x ≠ 0 → Fm x = E x)
    (hzero : E 0 ^ 2 = M.sqrtCard * E 0 + 1)
    (hfive : ∀ u v, v ≠ 0 →
      M.sqrtCard⁻¹ * ∑ x, M.bichar x u * (E x / Fm (x + v)) = E (u + v) / (Fm u * Fm v)) :
    FiniteQuantumDilog M where
  toFun := E
  reflection := fiveTerm_reflection M hrefl hFm hzero
  product := by
    intro x y
    by_cases hpair : (x, y) = (0, 0)
    · have hx : x = 0 := congrArg Prod.fst hpair
      have hy : y = 0 := congrArg Prod.snd hpair
      subst x
      subst y
      simpa only [zero_add, zero_sub, neg_zero, M.gaussian_zero, one_mul,
        ite_true, mul_one, pow_three'] using fiveTerm_product_zero M hrefl hFm hzero
    · have hdelta : (if x = 0 then (1 : k) else 0) *
          (if y = 0 then 1 else 0) = 0 := by
        by_cases hx : x = 0
        · have hy : y ≠ 0 := by
            intro hy
            exact hpair (by simp [hx, hy])
          simp [hx, hy]
        · simp [hx]
      simpa only [hdelta, mul_zero, sub_zero] using
        fiveTerm_product_nonzero M hrefl hFm hzero hfive hpair
end SIC
end

section
noncomputable section
open Complex Real
namespace SIC
theorem sigmaSHonest_mul_neg (w z ν : ℝ) (m₁ m₂ : ℤ) (hν : 0 < ν)
    (hz : -1 < z) (hzu : z < ν) (hlat : SigmaSLatticeFree ν z)
    (heq : z + m₁ * ν + m₂ = w) :
    sigmaSHonest w ν * sigmaSHonest (-w) ν =
      qPochhammerFin m₁ (z : ℂ) (ν : ℂ) /
          qPochhammerFin (-m₂) ((z : ℂ) / (ν : ℂ)) (-1 / (ν : ℂ)) *
        (qPochhammerFin (-1 - m₁) ((ν - 1 - z : ℝ) : ℂ) (ν : ℂ) /
          qPochhammerFin (m₂ - 1) (((ν - 1 - z : ℝ) : ℂ) / (ν : ℂ)) (-1 / (ν : ℂ))) *
        Complex.exp (2 * sfExpArg z ν) := by
  have harg : -z + (1 : ℤ) * ν + ((-1 : ℤ) : ℝ) = ν - 1 - z := by push_cast; ring
  have hlat' : SigmaSLatticeFree ν (ν - 1 - z) := harg ▸ hlat.neg.add 1 (-1)
  have heq' : (ν - 1 - z) + ((-1 - m₁ : ℤ) : ℝ) * ν + ((1 - m₂ : ℤ) : ℝ) = -w := by
    push_cast
    linarith
  have h1 : sigmaSHonest w ν = sigmaS z ν m₁ m₂ :=
    sigmaSHonest_eq_sigmaS w z ν m₁ m₂ hν hz hzu hlat heq
  have h2 : sigmaSHonest (-w) ν = sigmaS (ν - 1 - z) ν (-1 - m₁) (1 - m₂) :=
    sigmaSHonest_eq_sigmaS _ _ ν _ _ hν (by linarith) (by linarith) hlat' heq'
  rw [h1, h2, sigmaS, sigmaS, show (-(1 - m₂) : ℤ) = m₂ - 1 from by ring, mul_mul_mul_comm,
    sigmaSBase_mul_reflect]
theorem sigmaSHonest_mul_neg_of_mem (w ν : ℝ) (hν : 0 < ν) (hw : -1 < w) (hwu : w < ν)
    (hlat : SigmaSLatticeFree ν w) :
    sigmaSHonest w ν * sigmaSHonest (-w) ν =
      (1 - Complex.exp (-(2 * π * I * (w / ν)))) / (1 - Complex.exp (-(2 * π * I * w))) *
        Complex.exp (2 * sfExpArg w ν) := by
  have hν0 : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hmain := sigmaSHonest_mul_neg w w ν 0 0 hν hw hwu hlat (by push_cast; ring)
  rw [hmain, show ((-1 : ℤ) - 0) = -1 from by ring, show ((0 : ℤ) - 1) = -1 from by ring,
    show (-(0 : ℤ)) = 0 from by ring, qPochhammerFin_neg_one, qPochhammerFin_neg_one]
  have h1 : ((ν - 1 - w : ℝ) : ℂ) - (ν : ℂ) = -1 - (w : ℂ) := by push_cast; ring
  have h2 : ((ν - 1 - w : ℝ) : ℂ) / (ν : ℂ) - (-1 / (ν : ℂ)) = 1 - (w : ℂ) / (ν : ℂ) := by
    push_cast
    field_simp
    ring
  have hexp1 : Complex.exp (2 * π * I * (-1 - (w : ℂ))) = Complex.exp (-(2 * π * I * w)) := by
    rw [show (2 * (π : ℂ) * I * (-1 - (w : ℂ))) = (-1 : ℤ) * (2 * π * I) + -(2 * π * I * w) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hexp2 : Complex.exp (2 * π * I * (1 - (w : ℂ) / (ν : ℂ))) =
      Complex.exp (-(2 * π * I * (w / ν))) := by
    rw [show (2 * (π : ℂ) * I * (1 - (w : ℂ) / (ν : ℂ))) =
      (1 : ℤ) * (2 * π * I) + -(2 * π * I * ((w : ℂ) / (ν : ℂ))) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [h1, h2, hexp1, hexp2, qPochhammerFin, ite_eq_left rfl, qPochhammerFin, ite_eq_left rfl]
  field_simp
private noncomputable def reflectValue (w ν : ℝ) : ℂ :=
  (1 - Complex.exp (-(2 * π * I * (w / ν)))) / (1 - Complex.exp (-(2 * π * I * w))) *
    Complex.exp (2 * sfExpArg w ν)
private lemma sigmaSHonest_neg_add_one (w ν : ℝ) (hν : 0 < ν) (hlat : SigmaSLatticeFree ν w) :
    sigmaSHonest (-(w + 1)) ν * (1 - Complex.exp (-(2 * π * I * (w / ν)))) =
      sigmaSHonest (-w) ν := by
  have h := sigmaSHonest_lattice_shift (-w) ν 0 (-1) hν hlat.neg
  rw [show -w + ((0 : ℤ) : ℝ) * ν + ((-1 : ℤ) : ℝ) = -(w + 1) by push_cast; ring,
    show (-(-1 : ℤ)) = 1 from rfl, qPochhammerFin_one,
    show qPochhammerFin (0 : ℤ) ((-w : ℝ) : ℂ) (ν : ℂ) = 1 by simp [qPochhammerFin], mul_one,
    show 2 * (π : ℂ) * I * (((-w : ℝ) : ℂ) / (ν : ℂ)) = -(2 * π * I * ((w : ℂ) / (ν : ℂ))) by
      push_cast; ring] at h
  exact h
private lemma reflectValue_add_one (w ν : ℝ) (hν : 0 < ν) :
    reflectValue (w + 1) ν * (1 - Complex.exp (-(2 * π * I * (w / ν)))) =
      reflectValue w ν * (1 - Complex.exp (2 * π * I * ((w + 1) / ν))) := by
  have hνC : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have hper : Complex.exp (-(2 * π * I * ((w : ℂ) + 1))) =
      Complex.exp (-(2 * π * I * (w : ℂ))) := by
    rw [show -(2 * (π : ℂ) * I * ((w : ℂ) + 1)) =
      (-1 : ℤ) * (2 * π * I) + -(2 * π * I * (w : ℂ)) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hquad : Complex.exp (2 * sfExpArg (w + 1) ν) =
      -(Complex.exp (2 * sfExpArg w ν) * Complex.exp (2 * π * I * (((w : ℂ) + 1) / (ν : ℂ)))) := by
    rw [show 2 * sfExpArg (w + 1) ν =
      2 * sfExpArg w ν + 2 * π * I * (((w : ℂ) + 1) / (ν : ℂ)) + -(π * I) by
        unfold sfExpArg faddeevSExpArg; push_cast; field_simp; ring]
    simp [Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  have hE : Complex.exp (-(2 * π * I * (((w : ℂ) + 1) / (ν : ℂ)))) =
      (Complex.exp (2 * π * I * (((w : ℂ) + 1) / (ν : ℂ))))⁻¹ := Complex.exp_neg _
  have hEne : Complex.exp (2 * π * I * (((w : ℂ) + 1) / (ν : ℂ))) ≠ 0 := Complex.exp_ne_zero _
  unfold reflectValue
  rw [show ((w + 1 : ℝ) : ℂ) = (w : ℂ) + 1 by push_cast; ring, hper, hquad, hE]
  field_simp
  ring
private lemma sigmaSHonest_mul_neg_add_one_iff (w ν : ℝ) (hν : 0 < ν)
    (hlat : SigmaSLatticeFree ν w) :
    (sigmaSHonest (w + 1) ν * sigmaSHonest (-(w + 1)) ν = reflectValue (w + 1) ν) ↔
      sigmaSHonest w ν * sigmaSHonest (-w) ν = reflectValue w ν := by
  have hνC : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have ha : (1 : ℂ) - Complex.exp (-(2 * π * I * ((w : ℂ) / (ν : ℂ)))) ≠ 0 := by
    have h := one_sub_exp_dual_ne_zero hν hlat 0
    rw [show (w : ℂ) / (ν : ℂ) + ((0 : ℤ) : ℂ) * (-1 / (ν : ℂ)) = (w : ℂ) / (ν : ℂ) by
      push_cast; ring] at h
    intro hz
    exact h (by rw [Complex.exp_neg] at hz; field_simp at hz ⊢; linear_combination -hz)
  have hb : (1 : ℂ) - Complex.exp (2 * π * I * (((w : ℂ) + 1) / (ν : ℂ))) ≠ 0 := by
    have h := one_sub_exp_dual_ne_zero hν hlat (-1)
    have harg' : (w : ℂ) / (ν : ℂ) + ((-1 : ℤ) : ℂ) * (-1 / (ν : ℂ)) =
        ((w : ℂ) + 1) / (ν : ℂ) := by push_cast; field_simp
    rwa [harg'] at h
  have hstep := reflectValue_add_one w ν hν
  have hA := sigmaSHonest_add_one w ν hν hlat
  have hB := sigmaSHonest_neg_add_one w ν hν hlat
  constructor
  · intro h
    refine mul_right_cancel₀ hb ?_
    calc sigmaSHonest w ν * sigmaSHonest (-w) ν *
          (1 - Complex.exp (2 * π * I * (((w : ℂ) + 1) / (ν : ℂ))))
        = sigmaSHonest (w + 1) ν * sigmaSHonest (-(w + 1)) ν *
            (1 - Complex.exp (-(2 * π * I * ((w : ℂ) / (ν : ℂ))))) := by
          rw [hA, ← hB]; ring
      _ = reflectValue w ν * (1 - Complex.exp (2 * π * I * (((w : ℂ) + 1) / (ν : ℂ)))) := by
          rw [h, hstep]
  · intro h
    refine mul_right_cancel₀ ha ?_
    calc sigmaSHonest (w + 1) ν * sigmaSHonest (-(w + 1)) ν *
          (1 - Complex.exp (-(2 * π * I * ((w : ℂ) / (ν : ℂ)))))
        = sigmaSHonest w ν * sigmaSHonest (-w) ν *
            (1 - Complex.exp (2 * π * I * (((w : ℂ) + 1) / (ν : ℂ)))) := by
          rw [hA, ← hB]; ring
      _ = reflectValue (w + 1) ν * (1 - Complex.exp (-(2 * π * I * ((w : ℂ) / (ν : ℂ))))) := by
          rw [h, ← hstep]
private lemma sigmaSHonest_mul_neg_intCast_add (w ν : ℝ) (hν : 0 < ν)
    (hlat : SigmaSLatticeFree ν w)
    (h : sigmaSHonest w ν * sigmaSHonest (-w) ν = reflectValue w ν) (n : ℤ) :
    sigmaSHonest (w + n) ν * sigmaSHonest (-(w + n)) ν = reflectValue (w + n) ν := by
  exact SigmaSLatticeFree.add_intCast_of_add_one_iff
    (P := fun u => sigmaSHonest u ν * sigmaSHonest (-u) ν = reflectValue u ν)
    (by
      intro u hu
      exact (sigmaSHonest_mul_neg_add_one_iff u ν hν hu).symm) hlat h n
theorem sigmaSHonest_mul_neg_closed (w ν : ℝ) (hν : 0 < ν) (hlat : SigmaSLatticeFree ν w) :
    sigmaSHonest w ν * sigmaSHonest (-w) ν =
      (1 - Complex.exp (-(2 * π * I * (w / ν)))) / (1 - Complex.exp (-(2 * π * I * w))) *
        Complex.exp (2 * sfExpArg w ν) := by
  set z : ℝ := w - (sfShift w : ℝ) with hz
  have hlat₀ : SigmaSLatticeFree ν z := by
    have h := hlat.add 0 (-(sfShift w))
    push_cast at h
    simpa [hz, sub_eq_add_neg] using h
  have hbase : sigmaSHonest z ν * sigmaSHonest (-z) ν = reflectValue z ν :=
    sigmaSHonest_mul_neg_of_mem z ν hν (neg_one_lt_sub_sfShift w) (sub_sfShift_lt w ν hν) hlat₀
  have h := sigmaSHonest_mul_neg_intCast_add z ν hν hlat₀ hbase (sfShift w)
  rwa [show z + ((sfShift w : ℤ) : ℝ) = w by rw [hz]; ring] at h
end SIC
end
end

section
open ModularGroup MatrixGroups
open scoped MatrixGroups
namespace SIC
noncomputable def wordSfExpArg (z τ : ℝ) : (M : SL(2, ℤ)) → 0 ≤ M 1 0 → ℂ
  | M, h0 =>
    if hz : M 1 0 = 0 then
      0
    else
      have hpos : 0 < M 1 0 := h0.lt_of_ne (Ne.symm hz)
      have h0' : 0 ≤ (hjStep M).2 1 0 := by
        rw [hjStep_snd_lowerLeft]; exact Int.emod_nonneg _ hpos.ne'
      have hlt : (hjStep M).2 1 0 < M 1 0 := by
        rw [hjStep_snd_lowerLeft]; exact Int.emod_lt_of_pos _ hpos
      sfExpArg (z / fltDenominator ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        + wordSfExpArg z τ (hjStep M).2 h0'
termination_by M _ => M 1 0 |>.toNat
decreasing_by omega
theorem wordSfExpArg_of_lowerLeft_eq_zero (z τ : ℝ) (M : SL(2, ℤ)) (h0 : 0 ≤ M 1 0)
    (hz : M 1 0 = 0) : wordSfExpArg z τ M h0 = 0 := by
  rw [wordSfExpArg, dite_eq_left hz]
theorem wordSfExpArg_step (z τ : ℝ) {M N : SL(2, ℤ)} (h0 : 0 ≤ M 1 0) (hz : M 1 0 ≠ 0)
    (hN : (hjStep M).2 = N) (h0N : 0 ≤ N 1 0) :
    wordSfExpArg z τ M h0 =
      sfExpArg (z / fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
          (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
        + wordSfExpArg z τ N h0N := by
  subst hN
  rw [wordSfExpArg, dite_eq_right hz]
private lemma wordSigmaS_mul_neg_base {τ : ℝ} (z : ℝ) (M : SL(2, ℤ)) (h0 : 0 ≤ M 1 0)
    (hz : M 1 0 = 0) (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    wordSigmaS z τ M h0 * wordSigmaS (-z) τ M h0 *
        (1 - Complex.exp (-(2 * Real.pi * Complex.I * (z : ℂ)))) =
      (1 - Complex.exp (-(2 * Real.pi * Complex.I *
          ((z : ℂ) / ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))))) *
        Complex.exp (2 * wordSfExpArg z τ M h0) := by
  rw [wordSigmaS_of_lowerLeft_eq_zero _ _ _ _ hz, wordSigmaS_of_lowerLeft_eq_zero _ _ _ _ hz,
    wordSfExpArg_of_lowerLeft_eq_zero _ _ _ _ hz,
    fltDenominator_eq_one_of_lowerLeft_eq_zero hz hjac]
  simp
private lemma wordSigmaS_mul_neg_letter {τ : ℝ} (hτ : Irrational τ) (z : ℝ)
    (hlat : SigmaSLatticeFree τ z) {M N : SL(2, ℤ)} (hN : (hjStep M).2 = N)
    (hpos : 0 < M 1 0) (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    let w := z / fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ
    let ν := flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ
    sigmaSHonest w ν * sigmaSHonest (-w) ν *
        (1 - Complex.exp (-(2 * Real.pi * Complex.I * (w : ℂ)))) =
      (1 - Complex.exp (-(2 * Real.pi * Complex.I *
        ((z : ℂ) / ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))))) *
        Complex.exp (2 * sfExpArg w ν) := by
  obtain ⟨hνpos, hJpos⟩ := flt_and_fltDenominator_pos_of_hjStep M τ hτ hpos hjac
  rw [hN] at hνpos hJpos
  have hJ0 : fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 := hJpos.ne'
  have hMden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
        fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
    rw [← hN]; exact fltDenominator_hjStep M τ hτ
  set w : ℝ := z / fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ with hw
  set ν : ℝ := flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ with hν
  have hlatw : SigmaSLatticeFree ν w := hlat.div_fltDenominator hJ0
  have hne : (1 : ℂ) - Complex.exp (-(2 * Real.pi * Complex.I * (w : ℂ))) ≠ 0 := by
    have h := one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int (-w) fun m hm =>
      hlatw.ne_intCast (-m) (by push_cast; linarith)
    rw [show (2 : ℂ) * Real.pi * Complex.I * ((-w : ℝ) : ℂ) =
        -(2 * Real.pi * Complex.I * (w : ℂ)) from by push_cast; ring] at h
    exact h
  have hstep := sigmaSHonest_mul_neg_closed w ν hνpos hlatw
  rw [div_mul_eq_mul_div, eq_div_iff hne] at hstep
  have hquot : ((w : ℝ) : ℂ) / ((ν : ℝ) : ℂ) =
      (z : ℂ) / ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) := by
    simp [hw, hMden, div_div, mul_comm]
  rw [hquot] at hstep
  exact hstep
private lemma wordSigmaS_mul_neg_step {τ : ℝ} (hτ : Irrational τ) (z : ℝ)
    (hlat : SigmaSLatticeFree τ z) {M N : SL(2, ℤ)} (h0 : 0 ≤ M 1 0)
    (hz : M 1 0 ≠ 0) (hN : (hjStep M).2 = N) (h0N : 0 ≤ N 1 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hih :
    wordSigmaS z τ N h0N * wordSigmaS (-z) τ N h0N *
        (1 - Complex.exp (-(2 * Real.pi * Complex.I * (z : ℂ)))) =
      (1 - Complex.exp (-(2 * Real.pi * Complex.I *
          ((z : ℂ) / ((fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))))) *
        Complex.exp (2 * wordSfExpArg z τ N h0N)) :
    wordSigmaS z τ M h0 * wordSigmaS (-z) τ M h0 *
        (1 - Complex.exp (-(2 * Real.pi * Complex.I * (z : ℂ)))) =
      (1 - Complex.exp (-(2 * Real.pi * Complex.I *
          ((z : ℂ) / ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))))) *
        Complex.exp (2 * wordSfExpArg z τ M h0) := by
  have hstep := wordSigmaS_mul_neg_letter hτ z hlat hN (h0.lt_of_ne (Ne.symm hz)) hjac
  dsimp only at hstep
  rw [wordSigmaS_step z τ h0 hz hN h0N, wordSigmaS_step (-z) τ h0 hz hN h0N,
    wordSfExpArg_step z τ h0 hz hN h0N, neg_div, mul_add, Complex.exp_add]
  simp only [Complex.ofReal_div] at hstep
  linear_combination
    (sigmaSHonest (z / fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
      (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
    sigmaSHonest (-(z / fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ))
      (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) * hih +
    Complex.exp (2 * wordSfExpArg z τ N h0N) * hstep
theorem wordSigmaS_mul_neg {τ : ℝ} (hτ : Irrational τ) (z : ℝ)
    (hlat : SigmaSLatticeFree τ z) (M : SL(2, ℤ)) (h0 : 0 ≤ M 1 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    wordSigmaS z τ M h0 * wordSigmaS (-z) τ M h0 *
        (1 - Complex.exp (-(2 * Real.pi * Complex.I * (z : ℂ)))) =
      (1 - Complex.exp (-(2 * Real.pi * Complex.I *
          ((z : ℂ) / ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))))) *
        Complex.exp (2 * wordSfExpArg z τ M h0) := by
  induction M, h0 using wordSigmaS.induct with
  | case1 M h0 hz _ => exact wordSigmaS_mul_neg_base z M h0 hz hjac
  | case2 M h0 hz hpos h0N _ _ ih =>
      have hJpos := (flt_and_fltDenominator_pos_of_hjStep M τ hτ hpos hjac).2
      exact wordSigmaS_mul_neg_step hτ z hlat h0 hz rfl h0N hjac (ih hJpos)
private lemma wordSfExpArg_eq_base {τ : ℝ} (z : ℝ) (M : SL(2, ℤ)) (h0 : 0 ≤ M 1 0)
    (hz : M 1 0 = 0) (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    2 * wordSfExpArg z τ M h0 =
      Real.pi * Complex.I * ((M 1 0 : ℤ) : ℂ) * (z : ℂ) ^ 2 /
          ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) +
        Real.pi * Complex.I * (z : ℂ) *
          (1 / ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) - 1) +
        Real.pi * Complex.I / 6 *
          ((τ : ℂ) - ((flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) +
            ((wordRademacher M h0 : ℤ) : ℂ)) := by
  rw [wordSfExpArg_of_lowerLeft_eq_zero _ _ _ _ hz,
    wordRademacher_of_lowerLeft_eq_zero _ _ hz, fltDenominator_eq_one_of_lowerLeft_eq_zero hz hjac,
    flt_eq_add_of_lowerLeft_eq_zero hz hjac, hz]
  push_cast
  ring
private lemma wordSfExpArg_quadratic_coefficient {τ : ℝ} {M N : SL(2, ℤ)}
    (hNe : (hjStep M).2 = N)
    (hMden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
        fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hJNC : ((fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) ≠ 0) :
    ((N 0 0 : ℤ) : ℂ) =
          (1 + ((N 1 0 : ℤ) : ℂ) *
              (((flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) *
                ((fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))) /
            ((fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) := by
  have hN00 : N 0 0 = M 1 0 := by rw [← hNe]; exact (hjStep_snd_entries M).1
  have hN01 : N 0 1 = M 1 1 := by rw [← hNe]; exact hjStep_snd_topRight M
  have hdetN : (N 0 0 : ℝ) * (N 1 1 : ℝ) - (N 0 1 : ℝ) * (N 1 0 : ℝ) = 1 := by
    have h : (N : (Matrix (Fin 2) (Fin 2) ℤ)).det = 1 := N.2
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have hkey : 1 + (N 1 0 : ℝ) * fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      (N 0 0 : ℝ) * fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
    have hJM : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
        (N 0 0 : ℝ) * τ + (N 0 1 : ℝ) := by
      change (M 1 0 : ℝ) * τ + (M 1 1 : ℝ) = _
      rw [hN00, hN01]
    have hJN : fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
        (N 1 0 : ℝ) * τ + (N 1 1 : ℝ) := rfl
    rw [hJM, hJN]
    linear_combination -hdetN
  have h := congrArg (fun t : ℝ => (t : ℂ)) hkey
  simp only [hMden, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one,
    Complex.ofReal_intCast] at h
  field_simp
  linear_combination -h
private lemma wordSfExpArg_eq_step {τ : ℝ} (hτ : Irrational τ) (z : ℝ)
    {M N : SL(2, ℤ)} (h0 : 0 ≤ M 1 0) (hz : M 1 0 ≠ 0)
    (hNe : (hjStep M).2 = N) (h0N : 0 ≤ N 1 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hihN :
    2 * wordSfExpArg z τ N h0N =
      Real.pi * Complex.I * ((N 1 0 : ℤ) : ℂ) * (z : ℂ) ^ 2 /
          ((fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) +
        Real.pi * Complex.I * (z : ℂ) *
          (1 / ((fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) - 1) +
        Real.pi * Complex.I / 6 *
          ((τ : ℂ) - ((flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) +
            ((wordRademacher N h0N : ℤ) : ℂ))) :
    2 * wordSfExpArg z τ M h0 =
      Real.pi * Complex.I * ((M 1 0 : ℤ) : ℂ) * (z : ℂ) ^ 2 /
          ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) +
        Real.pi * Complex.I * (z : ℂ) *
          (1 / ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) - 1) +
        Real.pi * Complex.I / 6 *
          ((τ : ℂ) - ((flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) +
            ((wordRademacher M h0 : ℤ) : ℂ)) := by
  have hpos := h0.lt_of_ne (Ne.symm hz)
  obtain ⟨hνpos, hJpos⟩ := flt_and_fltDenominator_pos_of_hjStep M τ hτ hpos hjac
  rw [hNe] at hνpos hJpos
  have hN00 : N 0 0 = M 1 0 := by rw [← hNe]; exact (hjStep_snd_entries M).1
  have hMden : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ *
        fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
    rw [← hNe]; exact fltDenominator_hjStep M τ hτ
  have hMflt : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      ((hjStep M).1 : ℝ) - 1 / flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ := by
    rw [← hNe]; exact flt_hjStep M τ hτ
  have hνC : ((flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hνpos.ne'
  have hJNC : ((fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hJpos.ne'
  have hc00 := wordSfExpArg_quadratic_coefficient hNe hMden hJNC
  rw [wordSfExpArg_step z τ h0 hz hNe h0N, wordRademacher_step h0 hz hNe h0N, mul_add, hihN,
    ← hN00, sfExpArg, faddeevSExpArg, hMflt, hMden]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_intCast, Int.cast_add, Int.cast_sub, Int.cast_ofNat]
  rw [hc00]
  field_simp
  ring
theorem wordSfExpArg_eq {τ : ℝ} (hτ : Irrational τ) (z : ℝ) (M : SL(2, ℤ)) (h0 : 0 ≤ M 1 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) :
    2 * wordSfExpArg z τ M h0 =
      Real.pi * Complex.I * ((M 1 0 : ℤ) : ℂ) * (z : ℂ) ^ 2 /
          ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) +
        Real.pi * Complex.I * (z : ℂ) *
          (1 / ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) - 1) +
        Real.pi * Complex.I / 6 *
          ((τ : ℂ) - ((flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ) +
            ((wordRademacher M h0 : ℤ) : ℂ)) := by
  induction M, h0 using wordSfExpArg.induct with
  | case1 M h0 hz _ => exact wordSfExpArg_eq_base z M h0 hz hjac
  | case2 M h0 hz hpos h0N _ _ ih =>
      have hJpos := (flt_and_fltDenominator_pos_of_hjStep M τ hτ hpos hjac).2
      exact wordSfExpArg_eq_step hτ z h0 hz rfl h0N hjac (ih hJpos)
theorem norm_exp_two_wordSfExpArg_of_flt_eq_self {τ : ℝ} (hτ : Irrational τ) (z : ℝ)
    (M : SL(2, ℤ)) (h0 : 0 ≤ M 1 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ = τ) :
    ‖Complex.exp (2 * wordSfExpArg z τ M h0)‖ = 1 := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, 2 * wordSfExpArg z τ M h0 = Real.pi * Complex.I * (x : ℂ) := by
    refine ⟨(M 1 0 : ℤ) * z ^ 2 / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ +
      z * (1 / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ - 1) +
      (wordRademacher M h0 : ℤ) / 6, ?_⟩
    rw [wordSfExpArg_eq hτ z M h0 hjac, hfix]
    push_cast
    ring
  rw [hx, Complex.norm_exp]
  simp
theorem wordSigmaS_ne_zero {τ : ℝ} (hτ : Irrational τ) (z : ℝ)
    (hlat : SigmaSLatticeFree τ z) (M : SL(2, ℤ)) (h0 : 0 ≤ M 1 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)
    (hdiv : ∀ b : ℤ, z / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ (b : ℝ)) :
    wordSigmaS z τ M h0 ≠ 0 := by
  have hfactor : (1 : ℂ) - Complex.exp (-(2 * Real.pi * Complex.I *
      ((z : ℂ) / ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ)))) ≠ 0 := by
    have h := one_sub_exp_two_pi_I_ne_zero_of_forall_ne_int
      (-(z / fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ)) fun b hb =>
        hdiv (-b) (by push_cast at hb ⊢; linarith)
    simpa only [Complex.ofReal_neg, Complex.ofReal_div, mul_neg] using h
  have hrhs : (1 - Complex.exp (-(2 * Real.pi * Complex.I *
      ((z : ℂ) / ((fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ : ℝ) : ℂ))))) *
      Complex.exp (2 * wordSfExpArg z τ M h0) ≠ 0 :=
    mul_ne_zero hfactor (Complex.exp_ne_zero _)
  intro hz
  have hlhs : wordSigmaS z τ M h0 * wordSigmaS (-z) τ M h0 *
      (1 - Complex.exp (-(2 * Real.pi * Complex.I * (z : ℂ)))) = 0 :=
    mul_eq_zero.mpr (.inl (mul_eq_zero.mpr (.inl hz)))
  have href := wordSigmaS_mul_neg hτ z hlat M h0 hjac
  rw [hlhs] at href
  exact hrhs href.symm
end SIC
end
