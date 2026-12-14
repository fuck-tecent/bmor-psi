import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart6
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart4

/-
Adapted from Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.RealArch
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/

/-! Totally-real archimedean analysis for any `[Field K] [NumberField K] [IsTotallyReal K]`:
- `ArchR K = InfinitePlace K → ℝ`, `archFwR / archInvR : (Idx K → ℝ) ≃L[ℝ] ArchR K`
- `posUnit j = (fundSystem K j)^2` (totally positive, period 1 in `posLogCoord`)
- `sgnChar e x = ∏ v, if e v then circleE (unitPhase (x v)) else 1`
- `modeR χ (m, e) x = sgnChar e x * fourierWave m (posLogCoord x) * circleE (-posCharLin χ (posLogCoord x))`
- `modeR` satisfies `CMGold.GoodMode`, and Fourier+Walsh approximation with projection over `(𝓞 K)ˣ ⧸ U0`
  gives `exists_modeR_approx`, plus density `exists_nontrivial_emb_real`. -/

open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem CMGold
open scoped Classical

noncomputable section

namespace Shanks7

abbrev ArchR (K : Type) [Field K] [NumberField K] := InfinitePlace K → ℝ

abbrev RIdx (K : Type) [Field K] [NumberField K] :=
  (Fin (NumberField.Units.rank K) → ℤ) × (InfinitePlace K → Bool)

variable {K : Type} [Field K] [NumberField K]

def ofRealArch (x : ArchR K) : Arch K := fun v => (x v : ℂ)

def embR' (x : 𝓞 K) : ArchR K := fun v => (emb x v).re

@[simp] lemma ofRealArch_apply (x : ArchR K) (v : InfinitePlace K) :
    ofRealArch x v = (x v : ℂ) := rfl

lemma ofRealArch_add (x y : ArchR K) : ofRealArch (x + y) = ofRealArch x + ofRealArch y := by
  funext v; simp [ofRealArch]

lemma ofRealArch_sub (x y : ArchR K) : ofRealArch (x - y) = ofRealArch x - ofRealArch y := by
  funext v; simp [ofRealArch]

lemma ofRealArch_mul (x y : ArchR K) : ofRealArch (x * y) = ofRealArch x * ofRealArch y := by
  funext v; simp [ofRealArch]

lemma ofRealArch_smul (r : ℝ) (x : ArchR K) : ofRealArch (r • x) = r • ofRealArch x := by
  funext v; simp [ofRealArch, Complex.real_smul]

lemma norm_ofRealArch (x : ArchR K) : ‖ofRealArch x‖ = ‖x‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro v
    rw [ofRealArch_apply, Complex.norm_real]
    exact norm_le_pi_norm x v
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro v
    have h := norm_le_pi_norm (ofRealArch x) v
    simpa [ofRealArch_apply, Complex.norm_real] using h

lemma ofRealArch_ne_zero_iff {x : ArchR K} {v : InfinitePlace K} :
    ofRealArch x v ≠ 0 ↔ x v ≠ 0 := by
  simp [ofRealArch]

section TotallyReal

variable [IsTotallyReal K]

lemma emb_im_eq_zero (x : 𝓞 K) (v : InfinitePlace K) : (emb x v).im = 0 := by
  have hr : NumberField.ComplexEmbedding.IsReal v.embedding :=
    IsTotallyReal.complexEmbedding_isReal v.embedding
  have hc := congrFun (congrArg DFunLike.coe (NumberField.ComplexEmbedding.isReal_iff.mp hr)) (x : K)
  change (starRingEnd ℂ) (emb x v) = emb x v at hc
  have him := congrArg Complex.im hc
  simp at him
  linarith

lemma ofRealArch_embR' (x : 𝓞 K) : ofRealArch (embR' x) = emb x := by
  funext v
  apply Complex.ext
  · rfl
  · simp [ofRealArch, emb_im_eq_zero]

omit [IsTotallyReal K] in
lemma embR'_add (x y : 𝓞 K) : embR' (x + y) = embR' x + embR' y := by
  funext v; simp [embR', emb_add]

omit [IsTotallyReal K] in
lemma embR'_sub (x y : 𝓞 K) : embR' (x - y) = embR' x - embR' y := by
  funext v; simp [embR', emb_sub]

lemma embR'_mul (x y : 𝓞 K) : embR' (x * y) = embR' x * embR' y := by
  funext v
  have h1 := emb_im_eq_zero x v
  have h2 := emb_im_eq_zero y v
  simp [embR', emb_mul, Complex.mul_re, h1, h2]

omit [IsTotallyReal K] in
lemma embR'_one : embR' (1 : 𝓞 K) = 1 := by
  funext v; simp [embR', emb_one]

omit [IsTotallyReal K] in
lemma embR'_zero : embR' (0 : 𝓞 K) = 0 := by
  funext v; simp [embR', emb_zero]

lemma embR'_ne_zero {x : 𝓞 K} (hx : x ≠ 0) (v : InfinitePlace K) : embR' x v ≠ 0 := by
  rw [← ofRealArch_ne_zero_iff, ofRealArch_embR']
  exact emb_ne_zero hx v

lemma card_inf_eq_deg (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    Fintype.card (InfinitePlace K) = deg K := by
  rw [deg_eq, ← InfinitePlace.sum_mult_eq]
  simp_rw [IsTotallyReal.mult_eq]
  simp

lemma prod_norm_emb_real (x : 𝓞 K) : ∏ v, ‖emb x v‖ = (nrm x : ℝ) := by
  rw [← prod_norm_emb]
  exact Finset.prod_congr rfl fun v _ => by rw [IsTotallyReal.mult_eq, pow_one]

private def mixedArchR (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    mixedEmbedding.mixedSpace K ≃ₗ[ℝ] ArchR K where
  toFun x := fun v => x.1 ⟨v, IsTotallyReal.isReal v⟩
  invFun f := (fun v => f v.val, 0)
  left_inv x := by
    apply Prod.ext
    · rfl
    · funext v
      exact ((InfinitePlace.not_isComplex_iff_isReal.mpr (IsTotallyReal.isReal v.val)) v.property).elim
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def archFwR (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    (Idx K → ℝ) ≃L[ℝ] ArchR K :=
  (mixedCoord K).symm.trans (mixedArchR K).toContinuousLinearEquiv

def archInvR (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    ArchR K ≃L[ℝ] (Idx K → ℝ) := (archFwR K).symm

lemma archFwR_coord (x : 𝓞 K) : archFwR K (fun i => (coord x i : ℝ)) = embR' x := by
  rw [← mixedCoord_apply]
  change mixedArchR K ((mixedCoord K).symm (mixedCoord K (mixedEmbedding K (x : K)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  funext v
  change (mixedEmbedding K (x : K)).1 ⟨v, IsTotallyReal.isReal v⟩ = (v.embedding (x : K)).re
  rfl

lemma archInvR_embR' (x : 𝓞 K) : archInvR K (embR' x) = fun i => (coord x i : ℝ) := by
  rw [← archFwR_coord, archInvR, ContinuousLinearEquiv.symm_apply_apply]

lemma archFwR_archInvR (x : ArchR K) : archFwR K (archInvR K x) = x :=
  (archFwR K).apply_symm_apply _

lemma archInvR_archFwR (x : Idx K → ℝ) : archInvR K (archFwR K x) = x :=
  (archFwR K).symm_apply_apply _

lemma arch_sum_log_unit_real (u : (𝓞 K)ˣ) :
    ∑ v, Real.log ‖emb (u : 𝓞 K) v‖ = 0 := by
  have h := sum_mult_mul_log u
  simp only [IsTotallyReal.mult_eq, Nat.cast_one, one_mul, emb, InfinitePlace.norm_embedding_eq] at h ⊢
  exact h

lemma meanLog_unit_real (u : (𝓞 K)ˣ) : meanLog (emb (u : 𝓞 K)) = 0 := by
  rw [meanLog, arch_sum_log_unit_real, zero_div]

lemma archRadius_unit_mul_real (u : (𝓞 K)ˣ) (x : Arch K) :
    archRadius (emb (u : 𝓞 K) * x) = archRadius x := by
  by_cases hx : ∀ v, x v ≠ 0
  · rw [archRadius, archRadius, ite_eq_left hx,
      ite_eq_left (arch_mul_ne_zero (arch_emb_unit_ne_zero u) hx),
      meanLog_mul (arch_emb_unit_ne_zero u) hx, meanLog_unit_real, zero_add]
  · have hn : ¬ ∀ v, (emb (u : 𝓞 K) * x) v ≠ 0 := fun h =>
      hx fun v hv => h v (by rw [Pi.mul_apply, hv, mul_zero])
    rw [archRadius, archRadius, ite_eq_right hx, ite_eq_right hn]

lemma archRadius_emb_real (x : 𝓞 K) :
    archRadius (emb x) = (nrm x : ℝ) ^ (1 / (deg K : ℝ)) := by
  have hd : 0 < (deg K : ℝ) := by exact_mod_cast deg_pos K
  by_cases hx : x = 0
  · subst x
    have h : ¬ ∀ v, emb (0 : 𝓞 K) v ≠ 0 := fun hn => hn w₀ (by simp [emb])
    rw [archRadius, ite_eq_right h, nrm_eq_zero.mpr rfl, Nat.cast_zero,
      Real.zero_rpow (by positivity : (1 : ℝ) / (deg K : ℝ) ≠ 0)]
  have hn : 0 < (nrm x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hx))
  rw [archRadius, ite_eq_left (arch_emb_ne_zero hx), Real.rpow_def_of_pos hn, ← prod_norm_emb_real,
    Real.log_prod (fun w _ => norm_ne_zero_iff.mpr (arch_emb_ne_zero hx w)), meanLog, card_inf_eq_deg]
  congr 1
  ring

/-- Totally positive fundamental units `posUnit j = (fundSystem K j) ^ 2`. -/
def posUnit (j : Fin (NumberField.Units.rank K)) : (𝓞 K)ˣ :=
  (fundSystem K j) ^ 2

lemma embR'_posUnit_pos (j : Fin (NumberField.Units.rank K)) (v : InfinitePlace K) :
    0 < embR' (posUnit j : 𝓞 K) v := by
  have h : embR' (posUnit j : 𝓞 K) v = (embR' (fundSystem K j : 𝓞 K) v) ^ 2 := by
    rw [posUnit, Units.val_pow_eq_pow_val, sq, embR'_mul, Pi.mul_apply, sq]
  rw [h]
  exact sq_pos_of_ne_zero (embR'_ne_zero (fundSystem K j).ne_zero v)

/-- Logarithmic coordinates adapted to `posUnit`: `posLogCoord x = (1/4) • CMGold.logCoord x`. -/
def posLogCoord (x : Arch K) : Fin (NumberField.Units.rank K) → ℝ :=
  (1 / 4 : ℝ) • logCoord x

omit [IsTotallyReal K] in
lemma posLogCoord_mul {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0) :
    posLogCoord (x * y) = posLogCoord x + posLogCoord y := by
  simp only [posLogCoord, logCoord_mul hx hy, smul_add]

omit [IsTotallyReal K] in
lemma posLogCoord_smul {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    posLogCoord (r • x) = posLogCoord x := by
  simp only [posLogCoord, logCoord_smul hx hr]

lemma posLogCoord_unit (u : (𝓞 K)ˣ) :
    posLogCoord (emb (u : 𝓞 K)) =
      (1 / 2 : ℝ) • (logBasis K).equivFun (logEmbedding K (Additive.ofMul u)) := by
  rw [posLogCoord, logCoord, meanLog_unit_real]
  have hvec : (fun w : {v : InfinitePlace K // v ≠ w₀} => 2 * (Real.log ‖emb (u : 𝓞 K) w.val‖ - 0)) =
      (2 : ℝ) • logEmbedding K (Additive.ofMul u) := by
    funext w
    simp [emb, InfinitePlace.norm_embedding_eq, logEmbedding_component, IsTotallyReal.mult_eq]
  rw [hvec, map_smul, smul_smul]
  norm_num

lemma posLogCoord_posUnit (i j : Fin (NumberField.Units.rank K)) :
    posLogCoord (emb (posUnit i : 𝓞 K)) j = if i = j then 1 else 0 := by
  rw [posLogCoord_unit, posUnit]
  have hadd : Additive.ofMul ((fundSystem K i) ^ 2) =
      (2 : ℕ) • Additive.ofMul (fundSystem K i) := by
    change Additive.ofMul ((fundSystem K i) ^ 2) = Additive.ofMul ((fundSystem K i) ^ 2)
    rfl
  rw [hadd, map_nsmul, map_nsmul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul,
    logBasis, ← basisOfIsMaxRank_apply (isMaxRank_fundSystem K), Module.Basis.equivFun_self]
  split_ifs <;> norm_num

lemma posLogCoord_lipschitz (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y : Arch K) (r : ℝ), 0 < r →
      (∀ v, r ≤ ‖x v‖) → (∀ v, r ≤ ‖y v‖) →
      ‖posLogCoord x - posLogCoord y‖ ≤ C * (‖x - y‖ / r) := by
  obtain ⟨C, hC, hc⟩ := logCoord_lipschitz K
  refine ⟨C, hC, fun x y r hr hx hy => ?_⟩
  rw [posLogCoord, posLogCoord, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hc x y r hr hx hy)

def posLogLin (s : Fin (NumberField.Units.rank K) → ℝ) (v : InfinitePlace K) : ℝ :=
  ∑ i, s i * Real.log ‖emb (posUnit i : 𝓞 K) v‖

omit [IsTotallyReal K] in
lemma posLogLin_add (s t : Fin (NumberField.Units.rank K) → ℝ) (v : InfinitePlace K) :
    posLogLin (s + t) v = posLogLin s v + posLogLin t v := by
  simp only [posLogLin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma sum_posLogLin (s : Fin (NumberField.Units.rank K) → ℝ) :
    ∑ v, posLogLin s v = 0 := by
  unfold posLogLin
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, arch_sum_log_unit_real, mul_zero, Finset.sum_const_zero]

lemma posLogLin_posLogCoord (x : Arch K) (v : InfinitePlace K) :
    posLogLin (posLogCoord x) v = Real.log ‖x v‖ - meanLog x := by
  have happly : ∀ (t : Fin (NumberField.Units.rank K) → ℝ) (w : {v : InfinitePlace K // v ≠ w₀}),
      (logBasis K).equivFun.symm t w = (1 / 2 : ℝ) * posLogLin t w.val := by
    intro t w
    rw [Module.Basis.equivFun_symm_apply, Finset.sum_apply, posLogLin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : ‖emb (posUnit i : 𝓞 K) w.val‖ = ‖emb (fundSystem K i : 𝓞 K) w.val‖ ^ 2 := by
      rw [posUnit, Units.val_pow_eq_pow_val, sq, emb_mul, Pi.mul_apply, norm_mul, sq]
    rw [hp, Real.log_pow, Nat.cast_ofNat, Pi.smul_apply, smul_eq_mul, logBasis,
      basisOfIsMaxRank_apply, logEmbedding_component, IsTotallyReal.mult_eq, Nat.cast_one,
      one_mul, emb, InfinitePlace.norm_embedding_eq]
    ring
  have hother : ∀ w : InfinitePlace K, w ≠ w₀ →
      posLogLin (posLogCoord x) w = Real.log ‖x w‖ - meanLog x := by
    intro w hw
    have h := happly (posLogCoord x) ⟨w, hw⟩
    conv_lhs at h =>
      rw [posLogCoord, map_smul, logCoord, LinearEquiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
    dsimp only at h
    linarith
  by_cases hv : v = w₀
  · subst v
    let f : InfinitePlace K → ℝ := fun w => Real.log ‖x w‖ - meanLog x
    have hf : ∑ w, f w = 0 := by
      have hn : (Fintype.card (InfinitePlace K) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, meanLog, mul_div_cancel₀ _ hn, sub_self]
    have he : (∑ w, posLogLin (posLogCoord x) w) = ∑ w, f w := (sum_posLogLin _).trans hf.symm
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, Fintype.sum_eq_add_sum_subtype_ne f w₀] at he
    have he' : ∑ w : {v : InfinitePlace K // v ≠ w₀}, posLogLin (posLogCoord x) w.val =
        ∑ w : {v : InfinitePlace K // v ≠ w₀}, f w.val :=
      Finset.sum_congr rfl fun w _ => hother w.val w.prop
    rw [he'] at he
    exact add_right_cancel he
  · exact hother _ hv

/-- Point in `ArchR K` with sign pattern `σ` and log-coordinates `s`. -/
def archPointR (σ : InfinitePlace K → Bool) (s : Fin (NumberField.Units.rank K) → ℝ) : ArchR K :=
  fun v => (if σ v then (-1 : ℝ) else 1) * Real.exp (posLogLin s v)

omit [IsTotallyReal K] in
lemma archPointR_ne_zero (σ : InfinitePlace K → Bool) (s : Fin (NumberField.Units.rank K) → ℝ)
    (v : InfinitePlace K) : archPointR σ s v ≠ 0 := by
  unfold archPointR
  refine mul_ne_zero ?_ (Real.exp_pos _).ne'
  split_ifs <;> norm_num

omit [IsTotallyReal K] in
lemma abs_archPointR (σ : InfinitePlace K → Bool) (s : Fin (NumberField.Units.rank K) → ℝ)
    (v : InfinitePlace K) : |archPointR σ s v| = Real.exp (posLogLin s v) := by
  unfold archPointR
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  split_ifs <;> simp

lemma archPointR_shift_posUnit (σ : InfinitePlace K → Bool)
    (s : Fin (NumberField.Units.rank K) → ℝ) (j : Fin (NumberField.Units.rank K)) :
    archPointR σ (s + Pi.single j 1) = embR' (posUnit j : 𝓞 K) * archPointR σ s := by
  funext v
  simp only [archPointR, Pi.mul_apply, posLogLin_add, Real.exp_add]
  have h1 : posLogLin (Pi.single j 1) v = Real.log ‖emb (posUnit j : 𝓞 K) v‖ := by
    simp [posLogLin, Pi.single_apply, ite_mul]
  have hpos := embR'_posUnit_pos j v
  have hnorm : ‖emb (posUnit j : 𝓞 K) v‖ = embR' (posUnit j : 𝓞 K) v := by
    rw [← ofRealArch_embR', ofRealArch_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos]
  rw [h1, hnorm, Real.exp_log hpos]
  ring

def signOfR (x : ArchR K) : InfinitePlace K → Bool :=
  fun v => decide (x v < 0)

lemma archPointR_posLogCoord {x : ArchR K} (hx : ∀ v, x v ≠ 0) :
    archPointR (signOfR x) (posLogCoord (ofRealArch x)) =
      Real.exp (-meanLog (ofRealArch x)) • x := by
  funext v
  simp only [archPointR, signOfR, posLogLin_posLogCoord, Pi.smul_apply, smul_eq_mul,
    ofRealArch_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (abs_pos.mpr (hx v))]
  by_cases hneg : x v < 0
  · simp [hneg, abs_of_neg hneg]; ring
  · have hpos : 0 < x v := lt_of_le_of_ne (not_lt.mp hneg) (hx v).symm
    simp [hneg, abs_of_pos hpos]; ring

/-- Sign character on `Arch K` agreeing with `∏_v sign(y v)^{e v}` on real vectors. -/
def sgnChar (e : InfinitePlace K → Bool) (x : Arch K) : ℂ :=
  ∏ v, if e v then circleE (unitPhase (x v)) else 1

omit [IsTotallyReal K] in
lemma sgnChar_norm (e : InfinitePlace K → Bool) (x : Arch K) :
    ‖sgnChar e x‖ = 1 := by
  rw [sgnChar, norm_prod]
  refine Finset.prod_eq_one fun v _ => ?_
  split_ifs <;> simp [norm_circleE]

omit [IsTotallyReal K] in
lemma sgnChar_mul (e : InfinitePlace K → Bool) {x y : Arch K}
    (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0) :
    sgnChar e (x * y) = sgnChar e x * sgnChar e y := by
  simp only [sgnChar, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs
  · exact dirE_unitPhase_mul (hx v) (hy v)
  · simp

omit [IsTotallyReal K] in
lemma sgnChar_scale (e : InfinitePlace K → Bool) {x : Arch K}
    (_hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    sgnChar e (r • x) = sgnChar e x := by
  simp only [sgnChar]
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs
  · simp [Pi.smul_apply, Complex.real_smul, unitPhase, Complex.arg_real_mul _ hr]
  · rfl

lemma circleE_unitPhase_ofReal {y : ℝ} (hy : y ≠ 0) :
    circleE (unitPhase (y : ℂ)) = if y < 0 then (-1 : ℂ) else 1 := by
  have h := dirE_unitPhase (y : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  have habs : ((|y| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hy)
  apply mul_left_cancel₀ habs
  rw [h]
  split_ifs with hneg
  · rw [abs_of_neg hneg]; simp
  · rw [abs_of_nonneg (not_lt.mp hneg)]; simp

omit [IsTotallyReal K] in
lemma sgnChar_ofRealArch (e : InfinitePlace K → Bool) {y : ArchR K} (hy : ∀ v, y v ≠ 0) :
    sgnChar e (ofRealArch y) = ∏ v, if e v && signOfR y v then (-1 : ℂ) else 1 := by
  simp only [sgnChar, ofRealArch_apply, signOfR]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [circleE_unitPhase_ofReal (hy v)]
  cases e v <;> by_cases h : y v < 0 <;> simp [h]

omit [IsTotallyReal K] in
lemma sgnChar_ofRealArch_sq (e : InfinitePlace K → Bool) {y : ArchR K} (hy : ∀ v, y v ≠ 0) :
    sgnChar e (ofRealArch y) ^ 2 = 1 := by
  rw [sgnChar_ofRealArch e hy, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun v _ => ?_
  split_ifs <;> norm_num

lemma sgnChar_emb_sq (e : InfinitePlace K → Bool) {x : 𝓞 K} (hx : x ≠ 0) :
    sgnChar e (emb x) ^ 2 = 1 := by
  rw [← ofRealArch_embR']
  exact sgnChar_ofRealArch_sq e (embR'_ne_zero hx)

lemma sgnChar_emb_im (e : InfinitePlace K → Bool) {x : 𝓞 K} (hx : x ≠ 0) :
    (sgnChar e (emb x)).im = 0 := by
  rw [← ofRealArch_embR', sgnChar_ofRealArch e (embR'_ne_zero hx)]
  have hreal : ∀ S : Finset (InfinitePlace K),
      (∏ v ∈ S, if e v && signOfR (embR' x) v then (-1 : ℂ) else 1).im = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih =>
      rw [Finset.prod_insert hv, Complex.mul_im, ih]
      split_ifs <;> simp
  exact hreal Finset.univ

lemma sgnChar_emb_values (e : InfinitePlace K → Bool) {x : 𝓞 K} (hx : x ≠ 0) :
    sgnChar e (emb x) = 1 ∨ sgnChar e (emb x) = -1 :=
  sq_eq_one_iff.mp (sgnChar_emb_sq e hx)

omit [IsTotallyReal K] in
lemma sgnChar_false (x : Arch K) : sgnChar (fun _ => false) x = 1 := by
  simp [sgnChar]

/-- Linear phase shift for `posUnit`. -/
def posCharLin {d : 𝓞 K} (χ : QChar d) (s : Fin (NumberField.Units.rank K) → ℝ) : ℝ :=
  ∑ i, s i * unitPhase (qCharEval χ (posUnit i : 𝓞 K))

omit [IsTotallyReal K] in
lemma posCharLin_add {d : 𝓞 K} (χ : QChar d) (s t : Fin (NumberField.Units.rank K) → ℝ) :
    posCharLin χ (s + t) = posCharLin χ s + posCharLin χ t := by
  simp only [posCharLin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

omit [IsTotallyReal K] in
lemma posCharLin_basis {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d)
    (j : Fin (NumberField.Units.rank K)) :
    circleE (posCharLin χ (Pi.single j 1)) = qCharEval χ (posUnit j : 𝓞 K) := by
  have h := dirE_unitPhase (qCharEval χ (posUnit j : 𝓞 K))
  rw [norm_qCharEval_unit hd, Complex.ofReal_one, one_mul] at h
  simpa [posCharLin, Pi.single_apply, ite_mul] using h

omit [IsTotallyReal K] in
lemma posCharLin_lipschitz {d : 𝓞 K} (χ : QChar d)
    (s t : Fin (NumberField.Units.rank K) → ℝ) :
    |posCharLin χ s - posCharLin χ t| ≤ (NumberField.Units.rank K : ℝ) * ‖s - t‖ := by
  rw [posCharLin, posCharLin, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (NumberField.Units.rank K), ‖s - t‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (unitPhase_abs_le _)).trans
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (s - t) i)
    _ = _ := by simp

/-- Pure radial part of a totally-real mode (depends only on `‖x v‖`). -/
def radModeR {d : 𝓞 K} (χ : QChar d) (m : Fin (NumberField.Units.rank K) → ℤ) (x : Arch K) : ℂ :=
  fourierWave m (posLogCoord x) * circleE (-posCharLin χ (posLogCoord x))

/-- Full totally-real archimedean mode indexed by `(m, e) : RIdx K`. -/
def modeR {d : 𝓞 K} (χ : QChar d) (me : RIdx K) (x : Arch K) : ℂ :=
  sgnChar me.2 x * radModeR χ me.1 x

def ModeCompatR {d : 𝓞 K} (χ : QChar d) (me : RIdx K) : Prop :=
  ∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * modeR χ me (emb (u : 𝓞 K)) = 1

omit [IsTotallyReal K] in
lemma radModeR_norm {d : 𝓞 K} (χ : QChar d) (m : Fin (NumberField.Units.rank K) → ℤ) (x : Arch K) :
    ‖radModeR χ m x‖ = 1 := by
  rw [radModeR, norm_mul, norm_fourierWave, norm_circleE, mul_one]

omit [IsTotallyReal K] in
lemma modeR_norm {d : 𝓞 K} (χ : QChar d) (me : RIdx K) (x : Arch K) :
    ‖modeR χ me x‖ = 1 := by
  rw [modeR, norm_mul, sgnChar_norm, radModeR_norm, mul_one]

omit [IsTotallyReal K] in
lemma radModeR_mul {d : 𝓞 K} (χ : QChar d) (m : Fin (NumberField.Units.rank K) → ℤ)
    {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0) :
    radModeR χ m (x * y) = radModeR χ m x * radModeR χ m y := by
  have hfw : fourierWave m (posLogCoord (x * y)) =
      fourierWave m (posLogCoord x) * fourierWave m (posLogCoord y) := by
    simp only [fourierWave, posLogCoord_mul hx hy, Pi.add_apply, mul_add,
      Finset.sum_add_distrib, circleE_add]
  rw [radModeR, radModeR, radModeR, hfw, posLogCoord_mul hx hy, posCharLin_add, neg_add,
    circleE_add, mul_mul_mul_comm]

omit [IsTotallyReal K] in
lemma modeR_mul {d : 𝓞 K} (χ : QChar d) (me : RIdx K)
    {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0) :
    modeR χ me (x * y) = modeR χ me x * modeR χ me y := by
  rw [modeR, modeR, modeR, sgnChar_mul _ hx hy, radModeR_mul χ _ hx hy, mul_mul_mul_comm]

omit [IsTotallyReal K] in
lemma radModeR_scale {d : 𝓞 K} (χ : QChar d) (m : Fin (NumberField.Units.rank K) → ℤ)
    {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    radModeR χ m (r • x) = radModeR χ m x := by
  rw [radModeR, radModeR, posLogCoord_smul hx hr]

omit [IsTotallyReal K] in
lemma modeR_scale {d : 𝓞 K} (χ : QChar d) (me : RIdx K)
    {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    modeR χ me (r • x) = modeR χ me x := by
  rw [modeR, modeR, sgnChar_scale _ hx hr, radModeR_scale χ _ hx hr]

omit [IsTotallyReal K] in
lemma radModeR_apply_one {d : 𝓞 K} (χ : QChar d) (m : Fin (NumberField.Units.rank K) → ℤ) :
    radModeR χ m 1 = 1 := by
  have h1 : ∀ v, (1 : Arch K) v ≠ 0 := fun _ => one_ne_zero
  have hne : radModeR χ m 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [radModeR_norm]; norm_num)
  apply mul_left_cancel₀ hne
  rw [← radModeR_mul χ m h1 h1, mul_one, mul_one]

omit [IsTotallyReal K] in
lemma modeR_apply_one {d : 𝓞 K} (χ : QChar d) (me : RIdx K) :
    modeR χ me 1 = 1 := by
  have h1 : ∀ v, (1 : Arch K) v ≠ 0 := fun _ => one_ne_zero
  have hne : modeR χ me 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [modeR_norm]; norm_num)
  apply mul_left_cancel₀ hne
  rw [← modeR_mul χ me h1 h1, mul_one, mul_one]

omit [IsTotallyReal K] in
lemma modeR_one_zero (d : 𝓞 K) (x : Arch K) :
    modeR (1 : QChar d) (0, fun _ => false) x = 1 := by
  have hcl : posCharLin (1 : QChar d) (posLogCoord x) = 0 := by
    unfold posCharLin
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [qCharEval_one_apply, ite_eq_left (qIsCoprime_unit d (posUnit i))]
    simp [unitPhase]
  simp [modeR, sgnChar_false, radModeR, hcl, fourierWave, circleE_zero]

omit [IsTotallyReal K] in
lemma radModeR_only_norm {d : 𝓞 K} (χ : QChar d) (m : Fin (NumberField.Units.rank K) → ℤ)
    {x y : Arch K} (h : ∀ v, ‖x v‖ = ‖y v‖) :
    radModeR χ m x = radModeR χ m y := by
  have hmean : meanLog x = meanLog y := by
    simp only [meanLog, h]
  have hlog : logCoord x = logCoord y := by
    simp only [logCoord, h, hmean]
  simp only [radModeR, posLogCoord, hlog]

private lemma prod_diff_unit {ι : Type} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i, ‖f i‖ = 1) (hg : ∀ i, ‖g i‖ = 1) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hp : ‖∏ j ∈ t, g j‖ = 1 := by rw [norm_prod]; exact Finset.prod_eq_one fun j _ => hg j
    rw [show f i * ∏ j ∈ t, f j - g i * ∏ j ∈ t, g j =
        (f i - g i) * ∏ j ∈ t, g j + f i * (∏ j ∈ t, f j - ∏ j ∈ t, g j) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hf i, hp, mul_one, one_mul]
    exact add_le_add le_rfl ih

private lemma zpow_diff_unit {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (m : ℤ) :
    ‖a ^ m - b ^ m‖ ≤ |(m : ℝ)| * ‖a - b‖ := by
  have hnat : ∀ n : ℕ, ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul,
        show a ^ n * a - b ^ n * b = (a ^ n - b ^ n) * b + a ^ n * (a - b) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, ha, hb, one_pow, mul_one, one_mul]
      exact add_le_add ih le_rfl
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa using hnat n
  · have ha' : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
    have hb' : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; norm_num)
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      inv_sub_inv (pow_ne_zero _ ha') (pow_ne_zero _ hb'), norm_div, norm_mul, norm_pow, norm_pow,
      ha, hb, one_pow, mul_one, div_one, norm_sub_rev]
    simpa using hnat n

/-- Uniform `CMGold.GoodMode` for BOTH `radModeR` and `modeR`, with linear Lipschitz growth in `‖m‖`. -/
theorem modeR_goodMode (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {d : 𝓞 K} (χ : QChar d) (me : RIdx K),
        GoodMode (modeR χ me) (C * (‖fun i => (me.1 i : ℝ)‖ + 1)) ∧
        GoodMode (radModeR χ me.1) (C * (‖fun i => (me.1 i : ℝ)‖ + 1)) := by
  obtain ⟨A, hA, hlog⟩ := posLogCoord_lipschitz K
  let R : ℝ := NumberField.Units.rank K
  let D : ℝ := Fintype.card (InfinitePlace K)
  let Q : ℝ := 2 * D + 2 * Real.pi * ((R + 1) * A) + 1
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    have hnn : 0 ≤ 2 * D + 2 * Real.pi * ((R + 1) * A) := by positivity
    linarith
  refine ⟨(R + 1) * Q, one_le_mul_of_one_le_of_one_le (by dsimp [R]; linarith) hQ,
    fun {d} χ me => ?_⟩
  let M : ℝ := ‖fun i => (me.1 i : ℝ)‖
  have hM : 0 ≤ M := norm_nonneg _
  have hL1 : 1 ≤ (R + 1) * Q * (M + 1) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by dsimp [R]; linarith) hQ) (by linarith)
  have hrad_lip : ∀ (x y : Arch K) (r : ℝ), 0 < r →
      (∀ v, r ≤ ‖x v‖) → (∀ v, r ≤ ‖y v‖) →
      ‖radModeR χ me.1 x - radModeR χ me.1 y‖ ≤
        (R * M * (2 * Real.pi * A) + 2 * Real.pi * R * A) * (‖x - y‖ / r) := by
    intro x y r hr hx hy
    have hlc := hlog x y r hr hx hy
    have hfw : ‖fourierWave me.1 (posLogCoord x) - fourierWave me.1 (posLogCoord y)‖ ≤
        R * (M * (2 * Real.pi * (A * (‖x - y‖ / r)))) := by
      simp only [fourierWave, dirE_sum, dirE_int_mul]
      refine (prod_diff_unit Finset.univ _ _ (fun i => by simp [norm_zpow, norm_circleE])
        (fun i => by simp [norm_zpow, norm_circleE])).trans ?_
      calc
        _ ≤ ∑ _i : Fin (NumberField.Units.rank K), M * (2 * Real.pi * (A * (‖x - y‖ / r))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (zpow_diff_unit (norm_circleE _) (norm_circleE _) _).trans ?_
          have hmi : |(me.1 i : ℝ)| ≤ M := by
            simpa [M, Real.norm_eq_abs] using norm_le_pi_norm (fun j => (me.1 j : ℝ)) i
          have hce : ‖circleE (posLogCoord x i) - circleE (posLogCoord y i)‖ ≤
              2 * Real.pi * (A * (‖x - y‖ / r)) := by
            refine (dirE_lipschitz _ _).trans (mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le)
            have hpi : |posLogCoord x i - posLogCoord y i| ≤ ‖posLogCoord x - posLogCoord y‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (posLogCoord x - posLogCoord y) i
            exact hpi.trans hlc
          exact mul_le_mul hmi hce (norm_nonneg _) hM
        _ = _ := by simp [R]
    have htw : ‖circleE (-posCharLin χ (posLogCoord x)) - circleE (-posCharLin χ (posLogCoord y))‖ ≤
        2 * Real.pi * (R * (A * (‖x - y‖ / r))) := by
      refine (dirE_lipschitz _ _).trans (mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le)
      rw [neg_sub_neg, abs_sub_comm]
      exact (posCharLin_lipschitz χ _ _).trans (mul_le_mul_of_nonneg_left hlc (by positivity))
    rw [radModeR, radModeR,
      show fourierWave me.1 (posLogCoord x) * circleE (-posCharLin χ (posLogCoord x)) -
        fourierWave me.1 (posLogCoord y) * circleE (-posCharLin χ (posLogCoord y)) =
        (fourierWave me.1 (posLogCoord x) - fourierWave me.1 (posLogCoord y)) *
          circleE (-posCharLin χ (posLogCoord y)) +
        fourierWave me.1 (posLogCoord x) *
          (circleE (-posCharLin χ (posLogCoord x)) - circleE (-posCharLin χ (posLogCoord y))) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_circleE, norm_fourierWave, mul_one, one_mul]
    exact (add_le_add hfw htw).trans_eq (by ring)
  have hsgn_lip : ∀ (x y : Arch K) (r : ℝ), 0 < r →
      (∀ v, r ≤ ‖x v‖) → ‖sgnChar me.2 x - sgnChar me.2 y‖ ≤ 2 * D * (‖x - y‖ / r) := by
    intro x y r hr hx
    rw [sgnChar, sgnChar]
    refine (prod_diff_unit Finset.univ _ _ (fun v => by split_ifs <;> simp [norm_circleE])
      (fun v => by split_ifs <;> simp [norm_circleE])).trans ?_
    calc
      _ ≤ ∑ _v : InfinitePlace K, 2 * (‖x - y‖ / r) := by
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs
        · exact (dirE_unitPhase_lipschitz hr (hx v)).trans
            (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (norm_le_pi_norm (x - y) v) hr.le) (by norm_num))
        · simp; positivity
      _ = _ := by simp [D]; ring
  have hcoef : 2 * D + (R * M * (2 * Real.pi * A) + 2 * Real.pi * R * A) ≤
      (R + 1) * Q * (M + 1) := by
    have hD : 0 ≤ D := Nat.cast_nonneg _
    have hR : 0 ≤ R := Nat.cast_nonneg _
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    dsimp only [Q]
    nlinarith [mul_nonneg hR hA, mul_nonneg hM (mul_nonneg hR hA), mul_nonneg hpi hA,
      mul_nonneg hD hR, mul_nonneg hD hM]
  constructor
  · exact
      { one_le := hL1
        norm := fun x _ => modeR_norm χ me x
        mul := fun hx hy => modeR_mul χ me hx hy
        scale := fun x hx r hr => modeR_scale χ me hx hr
        lip := fun x y r hr hx hy => by
          rw [modeR, modeR,
            show sgnChar me.2 x * radModeR χ me.1 x - sgnChar me.2 y * radModeR χ me.1 y =
              (sgnChar me.2 x - sgnChar me.2 y) * radModeR χ me.1 y +
              sgnChar me.2 x * (radModeR χ me.1 x - radModeR χ me.1 y) by ring]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, radModeR_norm, sgnChar_norm, mul_one, one_mul]
          refine (add_le_add (hsgn_lip x y r hr hx) (hrad_lip x y r hr hx hy)).trans ?_
          rw [← add_mul, mul_div_assoc]
          exact mul_le_mul_of_nonneg_right hcoef (div_nonneg (norm_nonneg _) hr.le) }
  · exact
      { one_le := hL1
        norm := fun x _ => radModeR_norm χ me.1 x
        mul := fun hx hy => radModeR_mul χ me.1 hx hy
        scale := fun x hx r hr => radModeR_scale χ me.1 hx hr
        lip := fun x y r hr hx hy => by
          refine (hrad_lip x y r hr hx hy).trans ?_
          rw [mul_div_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (norm_nonneg _) hr.le)
          have hD : 0 ≤ D := Nat.cast_nonneg _
          linarith }

/-- Unit homomorphism for `modeR`, trivial on `U0 = ⟨posUnit j⟩`. -/
def modeUnitR {d : 𝓞 K} (χ : QChar d) (me : RIdx K) : (𝓞 K)ˣ →* ℂ where
  toFun u := qCharEval χ (u : 𝓞 K) * modeR χ me (emb (u : 𝓞 K))
  map_one' := by rw [Units.val_one, qCharEval_one, arch_emb_one, modeR_apply_one, one_mul]
  map_mul' u v := by
    rw [Units.val_mul, qCharEval_mul, arch_emb_mul,
      modeR_mul χ me (arch_emb_unit_ne_zero u) (arch_emb_unit_ne_zero v), mul_mul_mul_comm]

lemma modeUnitR_posUnit {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) (me : RIdx K)
    (j : Fin (NumberField.Units.rank K)) :
    modeUnitR χ me (posUnit j) = 1 := by
  change qCharEval χ (posUnit j : 𝓞 K) * modeR χ me (emb (posUnit j : 𝓞 K)) = 1
  have hsgn : sgnChar me.2 (emb (posUnit j : 𝓞 K)) = 1 := by
    rw [← ofRealArch_embR', sgnChar_ofRealArch _ (embR'_ne_zero (posUnit j).ne_zero)]
    refine Finset.prod_eq_one fun v _ => ?_
    have hp := embR'_posUnit_pos j v
    simp [signOfR, not_lt.mpr hp.le]
  have hlog : posLogCoord (emb (posUnit j : 𝓞 K)) = Pi.single j 1 := by
    funext i
    simp [posLogCoord_posUnit, Pi.single_apply, eq_comm]
  have hfw : fourierWave me.1 (Pi.single j 1) = 1 := by
    have hi (n : ℤ) : circleE (n : ℝ) = 1 := by simpa [dirE_one] using dirE_int_mul n 1
    simp [fourierWave, Pi.single_apply, mul_ite, hi]
  rw [modeR, hsgn, one_mul, radModeR, hlog, hfw, one_mul, dirE_neg, posCharLin_basis hd,
    mul_inv_cancel₀ ((qCharEval_ne_zero_iff χ _).mpr (qIsCoprime_unit d (posUnit j)))]

/-- Subgroup generated by `posUnit j = (fundSystem K j)^2`. -/
def posUnitSubgroup (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    Subgroup (𝓞 K)ˣ :=
  Subgroup.closure (Set.range (posUnit (K := K)))

/-- Quotient `(𝓞 K)ˣ ⧸ posUnitSubgroup K` is finite (order `≤ 2^{rank+1}`). -/
lemma finite_unitQuot (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    Finite ((𝓞 K)ˣ ⧸ posUnitSubgroup K) := by
  let S : Type := torsion K × (Fin (NumberField.Units.rank K) → Bool)
  let rep : S → (𝓞 K)ˣ ⧸ posUnitSubgroup K := fun p =>
    QuotientGroup.mk (p.1.val * ∏ j, if p.2 j then fundSystem K j else 1)
  have hsurj : Function.Surjective rep := by
    intro g
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
    let H : Subgroup ((𝓞 K)ˣ ⧸ posUnitSubgroup K) :=
      { carrier := Set.range rep
        mul_mem' := by
          rintro _ _ ⟨⟨ζ₁, b₁⟩, rfl⟩ ⟨⟨ζ₂, b₂⟩, rfl⟩
          refine ⟨⟨ζ₁ * ζ₂, fun j => xor (b₁ j) (b₂ j)⟩, ?_⟩
          dsimp only [rep]
          rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
          have hratio : ((↑(ζ₁ * ζ₂) : (𝓞 K)ˣ) * ∏ j, if xor (b₁ j) (b₂ j) then fundSystem K j else 1)⁻¹ *
              ((↑ζ₁ : (𝓞 K)ˣ) * (∏ j, if b₁ j then fundSystem K j else 1) *
               ((↑ζ₂ : (𝓞 K)ˣ) * ∏ j, if b₂ j then fundSystem K j else 1)) =
              ∏ j, if b₁ j && b₂ j then posUnit j else 1 := by
            simp only [Subgroup.coe_mul, mul_inv_rev]
            simp only [← Finset.prod_inv_distrib]
            have hl : (∏ j, (if xor (b₁ j) (b₂ j) then fundSystem K j else 1)⁻¹) *
                ((↑ζ₂ : (𝓞 K)ˣ)⁻¹ * (↑ζ₁ : (𝓞 K)ˣ)⁻¹) *
                ((↑ζ₁ : (𝓞 K)ˣ) * (∏ j, if b₁ j then fundSystem K j else 1) *
                 ((↑ζ₂ : (𝓞 K)ˣ) * ∏ j, if b₂ j then fundSystem K j else 1)) =
                (∏ j, (if xor (b₁ j) (b₂ j) then fundSystem K j else 1)⁻¹) *
                  (∏ j, if b₁ j then fundSystem K j else 1) *
                  (∏ j, if b₂ j then fundSystem K j else 1) := by
              calc _ = ((↑ζ₁ : (𝓞 K)ˣ)⁻¹ * (↑ζ₁ : (𝓞 K)ˣ)) * ((↑ζ₂ : (𝓞 K)ˣ)⁻¹ * (↑ζ₂ : (𝓞 K)ˣ)) *
                    ((∏ j, (if xor (b₁ j) (b₂ j) then fundSystem K j else 1)⁻¹) *
                     (∏ j, if b₁ j then fundSystem K j else 1) *
                     (∏ j, if b₂ j then fundSystem K j else 1)) := by ac_rfl
                _ = _ := by simp
            rw [hl, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            cases b₁ j <;> cases b₂ j <;> simp [posUnit, sq]
          rw [hratio]
          refine Subgroup.prod_mem _ fun j _ => ?_
          split_ifs
          · exact Subgroup.subset_closure ⟨j, rfl⟩
          · exact Subgroup.one_mem _
        one_mem' := ⟨⟨1, fun _ => false⟩, by simp [rep]⟩
        inv_mem' := by
          rintro _ ⟨⟨ζ, b⟩, rfl⟩
          refine ⟨⟨ζ⁻¹, b⟩, ?_⟩
          dsimp only [rep]
          rw [← QuotientGroup.mk_inv, QuotientGroup.eq]
          have hratio : ((↑ζ⁻¹ : (𝓞 K)ˣ) * ∏ j, if b j then fundSystem K j else 1)⁻¹ *
              ((↑ζ : (𝓞 K)ˣ) * ∏ j, if b j then fundSystem K j else 1)⁻¹ =
              ∏ j, if b j then (posUnit j)⁻¹ else 1 := by
            simp only [Subgroup.coe_inv, mul_inv_rev, inv_inv]
            simp only [← Finset.prod_inv_distrib]
            have hl : (∏ j, (if b j then fundSystem K j else 1)⁻¹) * (↑ζ : (𝓞 K)ˣ) *
                ((∏ j, (if b j then fundSystem K j else 1)⁻¹) * (↑ζ : (𝓞 K)ˣ)⁻¹) =
                (∏ j, (if b j then fundSystem K j else 1)⁻¹) *
                  (∏ j, (if b j then fundSystem K j else 1)⁻¹) := by
              calc _ = ((↑ζ : (𝓞 K)ˣ) * (↑ζ : (𝓞 K)ˣ)⁻¹) *
                    ((∏ j, (if b j then fundSystem K j else 1)⁻¹) *
                     (∏ j, (if b j then fundSystem K j else 1)⁻¹)) := by ac_rfl
                _ = _ := by simp
            rw [hl, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            cases b j <;> simp [posUnit, sq, mul_inv_rev]
          rw [hratio]
          refine Subgroup.prod_mem _ fun j _ => ?_
          split_ifs
          · exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨j, rfl⟩)
          · exact Subgroup.one_mem _ }
    have htop : (⊤ : Subgroup (𝓞 K)ˣ) ≤ Subgroup.comap (QuotientGroup.mk' (posUnitSubgroup K)) H := by
      rw [← closure_fundSystem_sup_torsion_eq_top K, sup_le_iff, Subgroup.closure_le]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨j, rfl⟩
        refine ⟨⟨1, fun i => decide (i = j)⟩, ?_⟩
        simp only [rep, OneMemClass.coe_one, one_mul, QuotientGroup.mk'_apply]
        congr 1
        rw [Finset.prod_eq_single j]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact (h (Finset.mem_univ j)).elim
      · intro ζ hζ
        exact ⟨⟨⟨ζ, hζ⟩, fun _ => false⟩, by simp [rep]⟩
    exact htop (Subgroup.mem_top u)
  exact Finite.of_surjective rep hsurj

private lemma modeCompatR_iff_quot {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) (me : RIdx K) :
    ModeCompatR χ me ↔ ∀ g : (𝓞 K)ˣ ⧸ posUnitSubgroup K, modeUnitR χ me g.out = 1 := by
  have hker : posUnitSubgroup K ≤ (modeUnitR χ me).ker := by
    rw [posUnitSubgroup, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    exact MonoidHom.mem_ker.mpr (modeUnitR_posUnit hd χ me j)
  constructor
  · intro h g; exact h g.out
  · intro h u
    have hrel : u * (QuotientGroup.mk (s := posUnitSubgroup K) u).out⁻¹ ∈ posUnitSubgroup K := by
      have hq : QuotientGroup.mk (s := posUnitSubgroup K)
          ((QuotientGroup.mk (s := posUnitSubgroup K) u).out) = QuotientGroup.mk u :=
        QuotientGroup.out_eq' _
      have hdiv : ((QuotientGroup.mk (s := posUnitSubgroup K) u).out)⁻¹ * u ∈ posUnitSubgroup K :=
        QuotientGroup.eq.mp hq
      rwa [mul_comm] at hdiv
    have hm1 : modeUnitR χ me (u * (QuotientGroup.mk (s := posUnitSubgroup K) u).out⁻¹) = 1 :=
      MonoidHom.mem_ker.mp (hker hrel)
    rw [map_mul, map_inv, h (QuotientGroup.mk u), inv_one, mul_one] at hm1
    exact hm1

private lemma sum_modeUnitR_quot [Fintype ((𝓞 K)ˣ ⧸ posUnitSubgroup K)]
    {d : 𝓞 K} (hd : d ≠ 0) (χ : QChar d) (me : RIdx K) :
    ∑ g : (𝓞 K)ˣ ⧸ posUnitSubgroup K, modeUnitR χ me g.out =
      if ModeCompatR χ me then (Fintype.card ((𝓞 K)ˣ ⧸ posUnitSubgroup K) : ℂ) else 0 := by
  have hker : posUnitSubgroup K ≤ (modeUnitR χ me).ker := by
    rw [posUnitSubgroup, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    exact MonoidHom.mem_ker.mpr (modeUnitR_posUnit hd χ me j)
  let φ : ((𝓞 K)ˣ ⧸ posUnitSubgroup K) →* ℂ := QuotientGroup.lift (posUnitSubgroup K) (modeUnitR χ me) hker
  have hφ : ∀ g : (𝓞 K)ˣ ⧸ posUnitSubgroup K, φ g = modeUnitR χ me g.out := by
    intro g
    conv_lhs => rw [← QuotientGroup.out_eq' g]
    rfl
  simp_rw [← hφ]
  by_cases h : ModeCompatR χ me
  · rw [ite_eq_left h]
    have hall : ∀ g, φ g = 1 := fun g => (hφ g).trans ((modeCompatR_iff_quot hd χ me).mp h g)
    simp [hall]
  · rw [ite_eq_right h]
    obtain ⟨g0, hg0⟩ := not_forall.mp (mt (modeCompatR_iff_quot hd χ me).mpr h)
    have hne : φ g0 ≠ 1 := by rwa [hφ]
    have hm : φ g0 * ∑ w, φ w = ∑ w, φ w := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft g0) _ _ fun w => (map_mul φ g0 w).symm
    exact (mul_eq_zero.mp (show (φ g0 - 1) * (∑ w, φ w) = 0 by
      rw [sub_mul, hm, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hne)

omit [IsTotallyReal K] in
/-- Walsh-Fourier orthogonality on `{±1}^{Inf}`: indicator of sign pattern `σ` as average of `sgnChar`. -/
private lemma walsh_indicator (σ : InfinitePlace K → Bool) {y : ArchR K} (hy : ∀ v, y v ≠ 0) :
    (∑ e : InfinitePlace K → Bool,
      (∏ v, if e v && σ v then (-1 : ℂ) else 1) * sgnChar e (ofRealArch y)) =
      if signOfR y = σ then (Fintype.card (InfinitePlace K → Bool) : ℂ) else 0 := by
  have hprod : ∀ e : InfinitePlace K → Bool,
      (∏ v, if e v && σ v then (-1 : ℂ) else 1) * sgnChar e (ofRealArch y) =
      ∏ v, if e v then (if σ v = signOfR y v then (1 : ℂ) else -1) else 1 := by
    intro e
    rw [sgnChar_ofRealArch e hy, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    cases e v <;> cases σ v <;> cases signOfR y v <;> norm_num
  simp_rw [hprod]
  -- Factor sum over `e : Inf → Bool` into product over `v : Inf` of `1 + (±1)`!
  have hfac : (∑ e : InfinitePlace K → Bool,
      ∏ v : InfinitePlace K, if e v then (if σ v = signOfR y v then (1 : ℂ) else -1) else 1) =
      ∏ v : InfinitePlace K, ((1 : ℂ) + if σ v = signOfR y v then (1 : ℂ) else -1) := by
    have := (Fintype.prod_sum (fun (v : InfinitePlace K) (b : Bool) =>
      if b then (if σ v = signOfR y v then (1 : ℂ) else -1) else 1)).symm
    convert this using 2 with v
    simp [add_comm]
  rw [hfac]
  by_cases h : signOfR y = σ
  · rw [ite_eq_left h]
    have hterm : ∀ v : InfinitePlace K, ((1 : ℂ) + if σ v = signOfR y v then (1 : ℂ) else -1) = 2 := by
      intro v; rw [h]; norm_num
    rw [Finset.prod_congr rfl (fun v _ => hterm v), Finset.prod_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  · rw [ite_eq_right h]
    have hex : ∃ v, σ v ≠ signOfR y v := by
      by_contra! hall
      exact h (funext fun v => (hall v).symm)
    obtain ⟨v0, hv0⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ v0) ?_
    simp [hv0]

/-- Approximation of any unit-equivariant scale-invariant function `F : Arch K → ℂ`
on real nonzero vectors `ArchR K` by compatible modes `modeR χ (m, e)`! -/
theorem exists_modeR_approx (K : Type) [Field K] [NumberField K] [IsTotallyReal K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {d : 𝓞 K}, d ≠ 0 → ∀ (χ : QChar d) (F : Arch K → ℂ)
      (B L : ℝ), 0 ≤ B → 0 ≤ L →
      (∀ σ (s : Fin (NumberField.Units.rank K) → ℝ), ‖s‖ ≤ 2 →
        ‖F (ofRealArch (archPointR σ s))‖ ≤ B) →
      (∀ x : ArchR K, (∀ v, x v ≠ 0) → ∀ r : ℝ, 0 < r →
        F (r • ofRealArch x) = F (ofRealArch x)) →
      (∀ x : ArchR K, (∀ v, x v ≠ 0) → ∀ u : (𝓞 K)ˣ,
        qCharEval χ (u : 𝓞 K) * F (emb (u : 𝓞 K) * ofRealArch x) = F (ofRealArch x)) →
      (∀ σ (s t : Fin (NumberField.Units.rank K) → ℝ), ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
        ‖F (ofRealArch (archPointR σ s)) - F (ofRealArch (archPointR σ t))‖ ≤ L * ‖s - t‖) →
      ∀ M : ℕ, 1 ≤ M → ∃ c : RIdx K → ℂ,
        (∀ me, ‖c me‖ ≤ B) ∧ (∀ me, ¬ ModeCompatR χ me → c me = 0) ∧
        ∀ x : ArchR K, (∀ v, x v ≠ 0) →
          ‖F (ofRealArch x) - ∑ m ∈ freqBox (Fin (NumberField.Units.rank K)) M,
            ∑ e : InfinitePlace K → Bool, c (m, e) * modeR χ (m, e) (ofRealArch x)‖ ≤
              C * (L + B) / Real.sqrt M := by
  let H : ℝ := 2 * Real.pi * (NumberField.Units.rank K : ℝ)
  let N : ℝ := (NumberField.Units.rank K : ℝ)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨(H + 1) * (N + 1), one_le_mul_of_one_le_of_one_le
    (by linarith only [hH]) (by linarith only [hN]), ?_⟩
  intro d hd χ F B L hB hL hb hs hu hl M hM
  -- For each sign pattern `σ`, build the 1-periodic lifted function on `ℝ^{rank K}`
  let lift (σ : InfinitePlace K → Bool) (s : Fin (NumberField.Units.rank K) → ℝ) : ℂ :=
    circleE (posCharLin χ s) * F (ofRealArch (archPointR σ s))
  have hper : ∀ σ, ∀ (s : Fin (NumberField.Units.rank K) → ℝ)
      (n : Fin (NumberField.Units.rank K) → ℤ),
      lift σ (s + fun i => (n i : ℝ)) = lift σ s := by
    intro σ s n
    have hbasis : ∀ j : Fin (NumberField.Units.rank K),
        Function.Periodic (lift σ) (Pi.single j 1) := by
      intro j t
      simp only [lift, posCharLin_add, circleE_add, posCharLin_basis hd,
        archPointR_shift_posUnit, ofRealArch_mul, ofRealArch_embR', mul_assoc]
      rw [hu (archPointR σ t) (archPointR_ne_zero σ t) (posUnit j)]
    have hsum : ∀ (T : Finset (Fin (NumberField.Units.rank K))),
        Function.Periodic (lift σ) (∑ j ∈ T, n j • Pi.single j (1 : ℝ)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [Function.Periodic]
      | @insert j T hj ih =>
        rw [Finset.sum_insert hj]
        exact ((hbasis j).zsmul (n j)).add_period ih
    have heq : (∑ j : Fin (NumberField.Units.rank K), n j • Pi.single j (1 : ℝ)) =
        fun j => (n j : ℝ) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    exact heq ▸ hsum Finset.univ s
  have hlip : ∀ σ (s t : Fin (NumberField.Units.rank K) → ℝ), ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
      ‖lift σ s - lift σ t‖ ≤ (L + H * B) * ‖s - t‖ := by
    intro σ s t hs' ht'
    let P (w : Fin (NumberField.Units.rank K) → ℝ) := circleE (posCharLin χ w)
    have hP : ‖P s - P t‖ ≤ H * ‖s - t‖ := by
      dsimp only [P, H]
      rw [mul_assoc]
      exact (dirE_lipschitz _ _).trans
        (mul_le_mul_of_nonneg_left (posCharLin_lipschitz χ s t) Real.two_pi_pos.le)
    rw [show lift σ s - lift σ t =
        P s * (F (ofRealArch (archPointR σ s)) - F (ofRealArch (archPointR σ t))) +
        (P s - P t) * F (ofRealArch (archPointR σ t)) by dsimp only [lift, P]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, show ‖P s‖ = 1 from norm_circleE _, one_mul]
    exact (add_le_add (hl σ s t hs' ht')
      (mul_le_mul hP (hb σ t ht') (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hfejer : ∀ σ, ∃ cσ : (Fin (NumberField.Units.rank K) → ℤ) → ℂ,
      (∀ m ∈ freqBox (Fin (NumberField.Units.rank K)) M, ‖cσ m‖ ≤ B) ∧
      ∀ s, ‖lift σ s - ∑ m ∈ freqBox (Fin (NumberField.Units.rank K)) M,
        cσ m * fourierWave m s‖ ≤ (L + H * B) * N / Real.sqrt M := by
    intro σ
    have hbound : ∀ s, ‖s‖ ≤ 2 → ‖lift σ s‖ ≤ B := fun s hs' => by
      rw [show ‖lift σ s‖ = ‖F (ofRealArch (archPointR σ s))‖ by
        simp [lift, norm_circleE]]
      exact hb σ s hs'
    simpa only [Fintype.card_fin] using fejer_approx (lift σ) hB (by positivity) hbound
      (hlip σ) (hper σ) M hM
  choose cσ hcσ_norm hcσ_approx using hfejer
  let S := freqBox (Fin (NumberField.Units.rank K)) M
  let cardE : ℝ := Fintype.card (InfinitePlace K → Bool)
  have hcardE : 0 < cardE := Nat.cast_pos.mpr Fintype.card_pos
  -- Combine via Walsh transform on `e : Inf → Bool`
  let rawC : RIdx K → ℂ := fun me =>
    (cardE : ℂ)⁻¹ * ∑ σ : InfinitePlace K → Bool,
      (∏ v, if me.2 v && σ v then (-1 : ℂ) else 1) * cσ σ me.1
  let g : RIdx K → ℂ := fun me =>
    if me.1 ∈ S then (if ModeCompatR χ me then rawC me else 0) else 0
  have hraw_norm : ∀ me, me.1 ∈ S → ‖rawC me‖ ≤ B := by
    intro me hme
    dsimp only [rawC]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hcardE.le]
    rw [inv_mul_le_iff₀ hcardE]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _σ : InfinitePlace K → Bool, B := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [norm_mul]
        have h1 : ‖∏ v, if me.2 v && σ v then (-1 : ℂ) else 1‖ = 1 := by
          rw [norm_prod]
          exact Finset.prod_eq_one fun v _ => by split_ifs <;> simp
        rw [h1, one_mul]
        exact hcσ_norm σ me.1 hme
      _ = cardE * B := by simp [cardE]
  -- Unprojected error bound
  have hunproj : ∀ x : ArchR K, (∀ v, x v ≠ 0) →
      ‖F (ofRealArch x) - ∑ m ∈ S, ∑ e : InfinitePlace K → Bool,
        rawC (m, e) * modeR χ (m, e) (ofRealArch x)‖ ≤
      (L + H * B) * N / Real.sqrt M := by
    intro x hx
    set σ := signOfR x
    have hsum_eq : (∑ m ∈ S, ∑ e : InfinitePlace K → Bool,
        rawC (m, e) * modeR χ (m, e) (ofRealArch x)) =
        ∑ m ∈ S, cσ σ m * radModeR χ m (ofRealArch x) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have he1 : (∑ e : InfinitePlace K → Bool, rawC (m, e) * modeR χ (m, e) (ofRealArch x)) =
          (cardE : ℂ)⁻¹ * (∑ σ' : InfinitePlace K → Bool,
            cσ σ' m * (∑ e : InfinitePlace K → Bool,
              (∏ v, if e v && σ' v then (-1 : ℂ) else 1) * sgnChar e (ofRealArch x))) *
          radModeR χ m (ofRealArch x) := by
        simp only [rawC, modeR, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ' _ => Finset.sum_congr rfl fun e _ => by ring
      rw [he1]
      simp_rw [walsh_indicator _ hx]
      have hsingle : (∑ σ' : InfinitePlace K → Bool,
          cσ σ' m * (if σ = σ' then (Fintype.card (InfinitePlace K → Bool) : ℂ) else 0)) =
          cσ σ m * (cardE : ℂ) := by
        rw [Finset.sum_eq_single σ]
        · simp [cardE]
        · intro σ' _ hne; simp [hne.symm]
        · intro h; exact (h (Finset.mem_univ σ)).elim
      rw [hsingle]
      have hcE : (cardE : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcardE.ne'
      field_simp
    rw [hsum_eq]
    have ha := hcσ_approx σ (posLogCoord (ofRealArch x))
    have hlift : lift σ (posLogCoord (ofRealArch x)) =
        circleE (posCharLin χ (posLogCoord (ofRealArch x))) * F (ofRealArch x) := by
      dsimp only [lift]
      rw [archPointR_posLogCoord hx, ofRealArch_smul, hs x hx _ (Real.exp_pos _)]
    rw [hlift] at ha
    let p := circleE (posCharLin χ (posLogCoord (ofRealArch x)))
    have hp : ‖p‖ = 1 := norm_circleE _
    have hpn : p ≠ 0 := dirE_ne_zero _
    have hterm : ∀ m, p * (cσ σ m * radModeR χ m (ofRealArch x)) =
        cσ σ m * fourierWave m (posLogCoord (ofRealArch x)) := by
      intro m
      rw [radModeR, dirE_neg]
      change p * (cσ σ m * (fourierWave m (posLogCoord (ofRealArch x)) * p⁻¹)) = _
      field_simp
    rw [← one_mul ‖F (ofRealArch x) - _‖, ← hp, ← norm_mul, mul_sub, Finset.mul_sum]
    simp_rw [hterm]
    exact ha
  -- Project onto `ModeCompatR` by averaging over the finite quotient `(𝓞 K)ˣ ⧸ posUnitSubgroup K`
  let : Finite ((𝓞 K)ˣ ⧸ posUnitSubgroup K) := finite_unitQuot K
  let : Fintype ((𝓞 K)ˣ ⧸ posUnitSubgroup K) := Fintype.ofFinite _
  refine ⟨g, ?_, ?_, ?_⟩
  · intro me
    dsimp only [g]
    split_ifs with hm hcomp
    · exact hraw_norm me hm
    · simpa using hB
    · simpa using hB
  · intro me hm
    simp [g, hm]
  · intro x hx
    have hGpos : (0 : ℝ) < Fintype.card ((𝓞 K)ˣ ⧸ posUnitSubgroup K) :=
      Nat.cast_pos.mpr Fintype.card_pos
    let Rfun (y : ArchR K) : ℂ :=
      F (ofRealArch y) - ∑ m ∈ S, ∑ e : InfinitePlace K → Bool,
        rawC (m, e) * modeR χ (m, e) (ofRealArch y)
    have hsum_proj : (∑ q : (𝓞 K)ˣ ⧸ posUnitSubgroup K,
        qCharEval χ (q.out : 𝓞 K) *
          ∑ m ∈ S, ∑ e : InfinitePlace K → Bool,
            rawC (m, e) * modeR χ (m, e) (emb (q.out : 𝓞 K) * ofRealArch x)) =
        (Fintype.card ((𝓞 K)ˣ ⧸ posUnitSubgroup K) : ℂ) *
          ∑ m ∈ S, ∑ e : InfinitePlace K → Bool,
            g (m, e) * modeR χ (m, e) (ofRealArch x) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hterm : ∀ q : (𝓞 K)ˣ ⧸ posUnitSubgroup K,
          qCharEval χ (q.out : 𝓞 K) *
            (rawC (m, e) * modeR χ (m, e) (emb (q.out : 𝓞 K) * ofRealArch x)) =
          modeUnitR χ (m, e) q.out * (rawC (m, e) * modeR χ (m, e) (ofRealArch x)) := by
        intro q
        rw [modeR_mul χ (m, e) (arch_emb_unit_ne_zero q.out)
          (fun v => ofRealArch_ne_zero_iff.mpr (hx v))]
        change qCharEval χ (q.out : 𝓞 K) * _ =
          (qCharEval χ (q.out : 𝓞 K) * modeR χ (m, e) (emb (q.out : 𝓞 K))) * _
        ring
      simp_rw [hterm, ← Finset.sum_mul, sum_modeUnitR_quot hd]
      simp only [g, ite_eq_left hm]
      split_ifs <;> ring
    have heq : (Fintype.card ((𝓞 K)ˣ ⧸ posUnitSubgroup K) : ℂ) *
        (F (ofRealArch x) - ∑ m ∈ S, ∑ e : InfinitePlace K → Bool,
          g (m, e) * modeR χ (m, e) (ofRealArch x)) =
        ∑ q : (𝓞 K)ˣ ⧸ posUnitSubgroup K,
          qCharEval χ (q.out : 𝓞 K) * Rfun (embR' (q.out : 𝓞 K) * x) := by
      have hR : ∀ q : (𝓞 K)ˣ ⧸ posUnitSubgroup K,
          qCharEval χ (q.out : 𝓞 K) * Rfun (embR' (q.out : 𝓞 K) * x) =
          F (ofRealArch x) - qCharEval χ (q.out : 𝓞 K) *
            ∑ m ∈ S, ∑ e : InfinitePlace K → Bool,
              rawC (m, e) * modeR χ (m, e) (emb (q.out : 𝓞 K) * ofRealArch x) := by
        intro q
        dsimp only [Rfun]
        rw [ofRealArch_mul, ofRealArch_embR', mul_sub, hu x hx q.out]
      simp_rw [hR, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hsum_proj, mul_sub]
    have hbd : ‖F (ofRealArch x) - ∑ m ∈ S, ∑ e : InfinitePlace K → Bool,
        g (m, e) * modeR χ (m, e) (ofRealArch x)‖ ≤ (L + H * B) * N / Real.sqrt M := by
      apply (mul_le_mul_iff_right₀ hGpos).mp
      rw [← Complex.norm_natCast, ← norm_mul, heq]
      refine (norm_sum_le _ _).trans ?_
      rw [Complex.norm_natCast]
      calc
        _ ≤ ∑ _q : (𝓞 K)ˣ ⧸ posUnitSubgroup K, (L + H * B) * N / Real.sqrt M := by
          refine Finset.sum_le_sum fun q _ => ?_
          rw [norm_mul, norm_qCharEval_unit hd, one_mul]
          exact hunproj (embR' (q.out : 𝓞 K) * x)
            (fun v => mul_ne_zero (embR'_ne_zero q.out.ne_zero v) (hx v))
        _ = _ := by simp
    refine hbd.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    calc (L + H * B) * N ≤ ((H + 1) * (L + B)) * (N + 1) :=
          mul_le_mul (by nlinarith only [hB, mul_nonneg hH hL]) (by linarith only)
            hN (by positivity)
      _ = _ := by ring

/-- Density of `ℝ_{>0} · emb(𝓞 K)` inside `ArchR K` (mirroring `ArchDensity.lean`). -/
lemma round_archR_bound (x : ArchR K) :
    ∃ z : 𝓞 K, ‖embR' z - x‖ ≤ ‖(archFwR K).toContinuousLinearMap‖ := by
  let v := archInvR K x
  let y (i : Idx K) := ⌊v i⌋
  let z := (RingOfIntegers.basis K).equivFun.symm y
  have hcoord (i : Idx K) : coord z i = y i := by
    change (RingOfIntegers.basis K).equivFun ((RingOfIntegers.basis K).equivFun.symm y) i = _
    rw [LinearEquiv.apply_symm_apply]
  have he : embR' z - x = archFwR K ((fun i => (y i : ℝ)) - v) := by
    rw [map_sub, show archFwR K v = x from archFwR_archInvR x, ← archFwR_coord z]
    simp only [hcoord]
  have hnorm : ‖(fun i => (y i : ℝ)) - v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    change -1 ≤ (⌊v i⌋ : ℝ) - v i ∧ (⌊v i⌋ : ℝ) - v i ≤ 1
    exact ⟨by linarith [Int.lt_floor_add_one (v i)], by linarith [Int.floor_le (v i)]⟩
  refine ⟨z, ?_⟩
  rw [he]
  exact ((archFwR K).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hnorm)

lemma archR_approx_scale (x : ArchR K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : 𝓞 K) (r : ℝ), 0 < r ∧ ‖r • embR' z - x‖ < ε := by
  let t := (‖(archFwR K).toContinuousLinearMap‖ + 1) / ε
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨z, hz⟩ := round_archR_bound (t • x)
  refine ⟨z, t⁻¹, inv_pos.mpr ht, ?_⟩
  rw [show t⁻¹ • embR' z - x = t⁻¹ • (embR' z - t • x) by
    rw [smul_sub, inv_smul_smul₀ ht.ne'], norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
    inv_mul_lt_iff₀ ht]
  unfold t
  rw [div_mul_cancel₀ _ hε.ne']
  linarith

/-- If a scale-invariant continuous mode `ψ : Arch K → ℂ` is nontrivial on `(ℝˣ)^{Inf}`,
there is a nonzero `β : 𝓞 K` with `ψ (emb β) ≠ 1`. -/
lemma exists_nontrivial_emb_real {ψ : Arch K → ℂ}
    (hscale : ∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ r : ℝ, 0 < r → ψ (r • x) = ψ x)
    (hcont : ∀ x : Arch K, (∀ v, x v ≠ 0) → ContinuousAt ψ x)
    (hnt : ∃ x : ArchR K, (∀ v, x v ≠ 0) ∧ ψ (ofRealArch x) ≠ 1) :
    ∃ β : 𝓞 K, β ≠ 0 ∧ ψ (emb β) ≠ 1 := by
  obtain ⟨x, hx, hψ⟩ := hnt
  have hne : x ≠ 0 := by
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
    intro h
    exact hx v (congrFun h v)
  have hxC : ∀ v, ofRealArch x v ≠ 0 := fun v => ofRealArch_ne_zero_iff.mpr (hx v)
  obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousAt_iff.mp (hcont (ofRealArch x) hxC))
    (dist 1 (ψ (ofRealArch x))) (dist_pos.mpr hψ.symm)
  obtain ⟨β, r, hr, hb⟩ := archR_approx_scale x (lt_min hδ (norm_pos_iff.mpr hne))
  obtain ⟨hb₁, hb₂⟩ := lt_min_iff.mp hb
  have hβ : β ≠ 0 := by
    rintro rfl
    simp [embR'_zero] at hb₂
  refine ⟨β, hβ, ?_⟩
  intro h
  have hd : dist (r • emb β) (ofRealArch x) < δ := by
    rw [dist_eq_norm, ← ofRealArch_embR', ← ofRealArch_smul, ← ofRealArch_sub, norm_ofRealArch]
    exact hb₁
  have hc := hclose hd
  rw [hscale (emb β) (emb_ne_zero hβ) r hr, h] at hc
  exact lt_irrefl _ hc

omit [IsTotallyReal K] in
/-- For any `modeR χ (m, e)`, triviality on `ArchR K` is equivalent to triviality on `Arch K`! -/
lemma modeR_trivial_iff_real {d : 𝓞 K} (χ : QChar d) (me : RIdx K) :
    (∀ x : Arch K, (∀ v, x v ≠ 0) → modeR χ me x = 1) ↔
      ∀ x : ArchR K, (∀ v, x v ≠ 0) → modeR χ me (ofRealArch x) = 1 := by
  constructor
  · intro h x hx
    exact h (ofRealArch x) (fun v => ofRealArch_ne_zero_iff.mpr (hx v))
  · intro h
    have he_false : ∀ v : InfinitePlace K, me.2 v = false := by
      intro v
      let y : ArchR K := fun w => if w = v then (-1 : ℝ) else 1
      have hy : ∀ w, y w ≠ 0 := fun w => by dsimp [y]; split_ifs <;> norm_num
      have hnorm : ∀ w, ‖ofRealArch y w‖ = ‖(1 : Arch K) w‖ := fun w => by
        dsimp [y, ofRealArch]; split_ifs <;> simp
      have hrad : radModeR χ me.1 (ofRealArch y) = 1 :=
        (radModeR_only_norm χ me.1 hnorm).trans (radModeR_apply_one χ me.1)
      have hm := h y hy
      rw [modeR, hrad, mul_one, sgnChar_ofRealArch _ hy] at hm
      have hprod : (∏ w : InfinitePlace K, if me.2 w && signOfR y w then (-1 : ℂ) else 1) =
          if me.2 v then (-1 : ℂ) else 1 := by
        rw [Finset.prod_eq_single v]
        · have hsy : signOfR y v = true := by simp [signOfR, y]
          simp [hsy]
        · intro w _ hw
          have hsy : signOfR y w = false := by simp [signOfR, y, hw]
          simp [hsy]
        · intro hv; exact (hv (Finset.mem_univ v)).elim
      rw [hprod] at hm
      cases hmv : me.2 v
      · rfl
      · simp [hmv] at hm; norm_num at hm
    intro x hx
    have hsgn : sgnChar me.2 x = 1 := by
      simp [sgnChar, he_false]
    let y : ArchR K := fun v => ‖x v‖
    have hy : ∀ v, y v ≠ 0 := fun v => norm_ne_zero_iff.mpr (hx v)
    have hnorm : ∀ v, ‖x v‖ = ‖ofRealArch y v‖ := fun v => by
      dsimp only [y]
      rw [ofRealArch_apply, Complex.norm_real, norm_norm]
    have hm := h y hy
    rw [modeR, show sgnChar me.2 (ofRealArch y) = 1 by simp [sgnChar, he_false], one_mul] at hm
    rw [modeR, hsgn, one_mul, radModeR_only_norm χ me.1 hnorm, hm]

omit [IsTotallyReal K] in
/-- For a pure radial mode `radModeR χ m`, its square is trivial on `ArchR K` iff `radModeR χ m` is trivial! -/
lemma radModeR_sq_trivial_iff {d : 𝓞 K} (χ : QChar d) (m : Fin (NumberField.Units.rank K) → ℤ) :
    (∀ x : ArchR K, (∀ v, x v ≠ 0) → radModeR χ m (ofRealArch x) ^ 2 = 1) →
      ∀ x : Arch K, (∀ v, x v ≠ 0) → radModeR χ m x = 1 := by
  intro hsq x hx
  let y : ArchR K := fun v => Real.sqrt ‖x v‖
  have hy : ∀ v, y v ≠ 0 := fun v =>
    (Real.sqrt_pos.mpr (norm_pos_iff.mpr (hx v))).ne'
  have hnorm : ∀ v, ‖x v‖ = ‖(ofRealArch y * ofRealArch y) v‖ := fun v => by
    simp only [Pi.mul_apply, ofRealArch_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      y, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt (norm_nonneg _)]
  rw [radModeR_only_norm χ m hnorm,
    radModeR_mul χ m (fun v => ofRealArch_ne_zero_iff.mpr (hy v))
      (fun v => ofRealArch_ne_zero_iff.mpr (hy v)),
    ← sq]
  exact hsq y hy

end TotallyReal
end Shanks7
end
