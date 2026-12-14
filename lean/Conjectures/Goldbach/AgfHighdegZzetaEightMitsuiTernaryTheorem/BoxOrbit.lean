import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Boxes
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.SingularBasic
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Coordinates
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Torus
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Arithmetic
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Basic
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.ArchLattice
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.QCharBasic
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Units

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.MajorStatement (Apache-2.0). -/

open NumberField
namespace CMGold

def MajorEstimate (K : Type) [Field K] [NumberField K] (c : ℤ) (κ : ℝ) : Prop :=
  ∀ A B : ℕ, ∀ᶠ X : ℕ in Filter.atTop, ∀ r h : Fr K,
    0 < addOrderOf r → addOrderOf r ≤ scale A X → near (scale A X) X h →
    ‖vSum c X (r + h) - (κ : ℂ) * ram r * uSum c X h‖ ≤ skipBound K B X

end CMGold

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.BoxCharacter (Apache-2.0). -/

/- Finite character expansion on a major arc. The exceptional terms
are exactly the prime powers over primes dividing the denominator. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

def boxKernel (c : ℤ) (X : ℕ) (h : Fr K) (x : 𝓞 K) : ℂ :=
  (bump c X x : ℂ) * wave h x

def boxCharError (c : ℤ) (X : ℕ) (h : Fr K) (κ : ℝ) {d : 𝓞 K} (χ : QChar d) : ℂ :=
  (∑ x ∈ box K c X, (wt x : ℂ) * qCharEval χ x * boxKernel c X h x) -
    if χ = 1 then (κ : ℂ) * uSum c X h else 0

lemma norm_boxKernel_le (c : ℤ) (X : ℕ) (h : Fr K) (x : 𝓞 K) :
    ‖boxKernel c X h x‖ ≤ 1 := by
  rw [boxKernel, norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (bump_nonneg c X x)]
  exact bump_le_one c X x

lemma uSum_eq_boxKernel (c : ℤ) (X : ℕ) (h : Fr K) :
    uSum c X h = ∑ x ∈ box K c X, boxKernel c X h x := by
  simp only [uSum, expSum, boxKernel, one_mul]

private def boxCoef {d : 𝓞 K} (f : QMod d → ℂ) (χ : QChar d) : ℂ :=
  unitMean (fun y => f y * starRingEnd ℂ (χ y))

private lemma norm_boxCoef_le {d : 𝓞 K} (hd : d ≠ 0)
    {f : QMod d → ℂ} (hf : ∀ y, ‖f y‖ = 1) (χ : QChar d) :
    ‖boxCoef f χ‖ ≤ 1 := by
  let _ := fintypeQMod hd
  rw [boxCoef, unitMean_eq, norm_div, Complex.norm_natCast]
  apply div_le_one_of_le₀ _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, hf, Complex.norm_conj,
    norm_qChar_apply hd, Units.isUnit, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  exact le_rfl

private lemma boxCoef_one {d : 𝓞 K} (hd : d ≠ 0) (f : QMod d → ℂ) :
    boxCoef f 1 = unitMean f := by
  let _ := fintypeQMod hd
  rw [boxCoef, unitMean_eq, unitMean_eq]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [MulChar.one_apply u.isUnit, map_one, mul_one]

private lemma sum_boxCoef {d : 𝓞 K} (hd : d ≠ 0) [Fintype (QChar d)]
    (f : QMod d → ℂ) (y : QMod d) :
    ∑ χ : QChar d, boxCoef f χ * χ y = if IsUnit y then f y else 0 := by
  let _ := fintypeQMod hd
  have ht : (qTotient d : ℂ) ≠ 0 := by exact_mod_cast (qTotient_pos hd).ne'
  simp only [boxCoef, unitMean_eq, card_qMod_units_eq_qTotient hd, div_mul_eq_mul_div,
    Finset.sum_mul, mul_assoc]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_qChar_unit_orthog hd]
  by_cases hy : IsUnit y
  · rw [ite_eq_left hy]
    obtain ⟨u, rfl⟩ := hy
    simp only [Units.val_inj, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, mul_div_cancel_right₀ _ ht]
  · rw [ite_eq_right hy]
    have hne : ∀ u : (QMod d)ˣ, y ≠ (u : QMod d) := fun u he => hy ⟨u, he.symm⟩
    simp [hne]

private lemma boxChar_decomp (c : ℤ) (X : ℕ) (r h : Fr K) (κ : ℝ) {q : ℕ}
    (hq : addOrderOf r = q) (hd : (q : 𝓞 K) ≠ 0) [Fintype (QChar (q : 𝓞 K))] :
    ∑ χ : QChar (q : 𝓞 K), boxCoef (liftWave r q) χ * boxCharError c X h κ χ =
      (∑ x ∈ (box K c X).filter (fun x => IsCoprime x (q : 𝓞 K)),
        (wt x : ℂ) * wave r x * boxKernel c X h x) -
        (κ : ℂ) * ram r * uSum c X h := by
  have hr : q • r = 0 := hq ▸ addOrderOf_nsmul_eq_zero r
  simp only [boxCharError, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  · rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    have he : ∀ χ : QChar (q : 𝓞 K),
        boxCoef (liftWave r q) χ * ((wt x : ℂ) * qCharEval χ x * boxKernel c X h x) =
        (wt x : ℂ) * (boxCoef (liftWave r q) χ * χ (qModMk _ x)) * boxKernel c X h x :=
      fun χ => by rw [qCharEval]; ring
    simp_rw [he, ← Finset.sum_mul, ← Finset.mul_sum, sum_boxCoef hd, liftWave_mk hr,
      isUnit_qModMk_iff]
    split <;> simp
  · rw [boxCoef_one hd]
    have hram : unitMean (liftWave r q) = ram r := by rw [ram, hq]
    rw [hram]
    ring

private lemma box_bad_ident (c : ℤ) (X : ℕ) (κ : ℝ) (d : 𝓞 K) :
    ((∑ x ∈ (box K c X).filter (fun x => ¬ IsCoprime x d), wt x * bump c X x : ℝ) : ℂ) =
      boxCharError c X 0 κ (1 : QChar (1 : 𝓞 K)) - boxCharError c X 0 κ (1 : QChar d) := by
  simp only [boxCharError, ↓reduceIte, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib,
    boxKernel, wave_zero_left, mul_one, Complex.ofReal_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [qCharEval_one_apply, qCharEval_one_apply]
  by_cases hx : IsCoprime x d <;> simp [hx, isCoprime_one_right]

private lemma box_bad_bound (c : ℤ) (X : ℕ) (κ : ℝ) (d : 𝓞 K)
    {E : ℝ} (hone : ‖boxCharError c X 0 κ (1 : QChar (1 : 𝓞 K))‖ ≤ E)
    (hd : ‖boxCharError c X 0 κ (1 : QChar d)‖ ≤ E) :
    (∑ x ∈ (box K c X).filter (fun x => ¬ IsCoprime x d), wt x * bump c X x) ≤ 2 * E := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, box_bad_ident c X κ d, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hone hd)

/-- The finite Fourier expansion costs at most the size of the residue ring. -/
lemma box_major_reduction (c : ℤ) (X : ℕ) (r h : Fr K) (κ : ℝ) {q : ℕ}
    (hq : addOrderOf r = q) (hq0 : 0 < q) {E : ℝ} (hE : 0 ≤ E)
    (hχ : ∀ χ : QChar (q : 𝓞 K), ‖boxCharError c X h κ χ‖ ≤ E)
    (hone : ‖boxCharError c X 0 κ (1 : QChar (1 : 𝓞 K))‖ ≤ E)
    (hzero : ‖boxCharError c X 0 κ (1 : QChar (q : 𝓞 K))‖ ≤ E) :
    ‖vSum c X (r + h) - (κ : ℂ) * ram r * uSum c X h‖ ≤
      ((q : ℝ) ^ deg K + 2) * E := by
  have hd : (q : 𝓞 K) ≠ 0 := by exact_mod_cast hq0.ne'
  let _ := fintypeQChar hd
  let f : 𝓞 K → ℂ := fun x => (wt x : ℂ) * wave r x * boxKernel c X h x
  have he : vSum c X (r + h) = ∑ x ∈ box K c X, f x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [f, boxKernel]
    rw [wave_add_left, Complex.ofReal_mul]
    ring
  rw [he, ← Finset.sum_filter_add_sum_filter_not (box K c X)
    (fun x => IsCoprime x (q : 𝓞 K)) f, add_sub_right_comm, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · change ‖(∑ x ∈ (box K c X).filter (fun x => IsCoprime x (q : 𝓞 K)),
        (wt x : ℂ) * wave r x * boxKernel c X h x) - _‖ ≤ _
    rw [← boxChar_decomp c X r h κ hq hd]
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ χ : QChar (q : 𝓞 K),
        ‖boxCoef (liftWave r q) χ * boxCharError c X h κ χ‖ ≤ E := by
      intro χ
      rw [norm_mul]
      exact (mul_le_mul (norm_boxCoef_le hd (norm_liftWave r q) χ) (hχ χ)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul E)
    refine (Finset.sum_le_sum (s := Finset.univ) fun χ _ => hb χ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_qChar_eq_qTotient hd]
    have ht := qTotient_le_nrm hd
    rw [nrm_natCast] at ht
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hE
  · refine le_trans ?_ (box_bad_bound c X κ (q : 𝓞 K) hone hzero)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    have hw : 0 ≤ wt x := vm_nonneg _
    rw [show f x = (wt x : ℂ) * wave r x * boxKernel c X h x from rfl,
      norm_mul, norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hw, boxKernel, norm_mul, norm_wave, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (bump_nonneg c X x)]

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ArchLogs (Apache-2.0). -/

/- Radial and logarithmic coordinates at infinity. -/
open NumberField NumberField.Units
open NumberField.Units.dirichletUnitTheorem
open scoped Classical
noncomputable section
namespace CMGold

abbrev DIdx (K : Type) [Field K] [NumberField K] :=
  Fin (NumberField.Units.rank K) ⊕ InfinitePlace K

variable {K : Type} [Field K] [NumberField K]

def meanLog (x : Arch K) : ℝ :=
  (∑ v, Real.log ‖x v‖) / (Fintype.card (InfinitePlace K) : ℝ)

def archRadius (x : Arch K) : ℝ :=
  if ∀ v, x v ≠ 0 then Real.exp (meanLog x) else 0

def logBasis (K : Type) [Field K] [NumberField K] :
    Module.Basis (Fin (NumberField.Units.rank K)) ℝ (logSpace K) :=
  basisOfIsMaxRank (isMaxRank_fundSystem K)

def logCoord (x : Arch K) : Fin (NumberField.Units.rank K) → ℝ :=
  (logBasis K).equivFun (fun w => 2 * (Real.log ‖x w.val‖ - meanLog x))

def logLin (t : Fin (NumberField.Units.rank K) → ℝ) (v : InfinitePlace K) : ℝ :=
  ∑ i, t i * Real.log ‖emb (fundSystem K i : 𝓞 K) v‖

theorem arch_emb_ne_zero {x : 𝓞 K} (hx : x ≠ 0) (v : InfinitePlace K) : emb x v ≠ 0 := by
  exact (map_ne_zero_iff _ v.embedding.injective).mpr
    (mt RingOfIntegers.coe_eq_zero_iff.mp hx)

theorem arch_emb_unit_ne_zero (u : (𝓞 K)ˣ) (v : InfinitePlace K) :
    emb (u : 𝓞 K) v ≠ 0 := arch_emb_ne_zero u.ne_zero v

theorem arch_emb_mul (x y : 𝓞 K) : emb (x * y) = emb x * emb y := by
  ext v : 1
  simp [emb]

theorem arch_emb_one : emb (1 : 𝓞 K) = 1 := by
  ext v : 1
  simp [emb]

theorem arch_mul_ne_zero {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0)
    (v : InfinitePlace K) : (x * y) v ≠ 0 := mul_ne_zero (hx v) (hy v)

theorem arch_smul_ne_zero {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r)
    (v : InfinitePlace K) : (r • x) v ≠ 0 := smul_ne_zero hr.ne' (hx v)

theorem meanLog_mul {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0) :
    meanLog (x * y) = meanLog x + meanLog y := by
  simp only [meanLog, Pi.mul_apply, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (hx _)) (norm_ne_zero_iff.mpr (hy _)),
    Finset.sum_add_distrib, add_div]

theorem meanLog_smul {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    meanLog (r • x) = Real.log r + meanLog x := by
  have hn : (Fintype.card (InfinitePlace K) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [meanLog, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    Real.log_mul hr.ne' (norm_ne_zero_iff.mpr (hx _)), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hn]

theorem logCoord_mul {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0) :
    logCoord (x * y) = logCoord x + logCoord y := by
  rw [logCoord, logCoord, logCoord, ← map_add, meanLog_mul hx hy]
  congr 1
  funext w
  rw [Pi.add_apply, Pi.mul_apply, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (hx w.val)) (norm_ne_zero_iff.mpr (hy w.val))]
  ring

theorem logCoord_smul {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    logCoord (r • x) = logCoord x := by
  rw [logCoord, logCoord, meanLog_smul hx hr]
  congr 1
  funext w
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    Real.log_mul hr.ne' (norm_ne_zero_iff.mpr (hx w.val))]
  ring

theorem archRadius_pos {x : Arch K} (hx : ∀ v, x v ≠ 0) : 0 < archRadius x := by
  rw [archRadius, ite_eq_left hx]
  exact Real.exp_pos _

theorem archRadius_smul {r : ℝ} (hr : 0 < r) (x : Arch K) :
    archRadius (r • x) = r * archRadius x := by
  by_cases hx : ∀ v, x v ≠ 0
  · rw [archRadius, archRadius, ite_eq_left hx, ite_eq_left (arch_smul_ne_zero hx hr),
      meanLog_smul hx hr, Real.exp_add, Real.exp_log hr]
  · have hn : ¬ ∀ v, (r • x) v ≠ 0 := fun h =>
      hx fun v hv => h v (by rw [Pi.smul_apply, hv, smul_zero])
    rw [archRadius, archRadius, ite_eq_right hx, ite_eq_right hn, mul_zero]

variable [IsTotallyComplex K]

theorem arch_sum_log_unit (u : (𝓞 K)ˣ) :
    ∑ v, Real.log ‖emb (u : 𝓞 K) v‖ = 0 := by
  have h := sum_mult_mul_log u
  simp only [IsTotallyComplex.mult_eq, Nat.cast_ofNat, ← Finset.mul_sum] at h
  simp only [emb, InfinitePlace.norm_embedding_eq]
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem meanLog_unit (u : (𝓞 K)ˣ) : meanLog (emb (u : 𝓞 K)) = 0 := by
  rw [meanLog, arch_sum_log_unit, zero_div]

theorem archRadius_unit_mul (u : (𝓞 K)ˣ) (x : Arch K) :
    archRadius (emb (u : 𝓞 K) * x) = archRadius x := by
  by_cases hx : ∀ v, x v ≠ 0
  · rw [archRadius, archRadius, ite_eq_left hx,
      ite_eq_left (arch_mul_ne_zero (arch_emb_unit_ne_zero u) hx),
      meanLog_mul (arch_emb_unit_ne_zero u) hx, meanLog_unit, zero_add]
  · have hn : ¬ ∀ v, (emb (u : 𝓞 K) * x) v ≠ 0 := fun h =>
      hx fun v hv => h v (by rw [Pi.mul_apply, hv, mul_zero])
    rw [archRadius, archRadius, ite_eq_right hx, ite_eq_right hn]

theorem logCoord_unit (u : (𝓞 K)ˣ) :
    logCoord (emb (u : 𝓞 K)) = (logBasis K).equivFun (logEmbedding K (Additive.ofMul u)) := by
  rw [logCoord, meanLog_unit]
  congr 1
  funext w
  simp only [emb, InfinitePlace.norm_embedding_eq, sub_zero, logEmbedding_component,
    IsTotallyComplex.mult_eq, Nat.cast_ofNat]

theorem logCoord_fund (i j : Fin (NumberField.Units.rank K)) :
    logCoord (emb (fundSystem K i : 𝓞 K)) j = if i = j then 1 else 0 := by
  rw [logCoord_unit, logBasis, ← basisOfIsMaxRank_apply (isMaxRank_fundSystem K),
    Module.Basis.equivFun_self]

theorem logCoord_torsion {u : (𝓞 K)ˣ} (hu : u ∈ torsion K) :
    logCoord (emb (u : 𝓞 K)) = 0 := by
  rw [logCoord_unit, logEmbedding_eq_zero_iff.mpr hu, map_zero]

theorem sum_logLin (t : Fin (NumberField.Units.rank K) → ℝ) :
    ∑ v, logLin t v = 0 := by
  unfold logLin
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, arch_sum_log_unit, mul_zero, Finset.sum_const_zero]

theorem logLin_apply (t : Fin (NumberField.Units.rank K) → ℝ)
    (w : {v : InfinitePlace K // v ≠ w₀}) :
    (logBasis K).equivFun.symm t w = 2 * logLin t w.val := by
  rw [Module.Basis.equivFun_symm_apply, Finset.sum_apply, logLin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, logBasis, basisOfIsMaxRank_apply, logEmbedding_component,
    IsTotallyComplex.mult_eq, emb, InfinitePlace.norm_embedding_eq]
  push_cast
  ring

theorem logLin_logCoord (x : Arch K) (v : InfinitePlace K) :
    logLin (logCoord x) v = Real.log ‖x v‖ - meanLog x := by
  have hother : ∀ w : InfinitePlace K, w ≠ w₀ →
      logLin (logCoord x) w = Real.log ‖x w‖ - meanLog x := by
    intro w hw
    have h := logLin_apply (logCoord x) ⟨w, hw⟩
    rw [logCoord, LinearEquiv.symm_apply_apply] at h
    exact (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h.symm)
  by_cases hv : v = w₀
  · subst v
    let f : InfinitePlace K → ℝ := fun w => Real.log ‖x w‖ - meanLog x
    have hf : ∑ w, f w = 0 := by
      have hn : (Fintype.card (InfinitePlace K) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, meanLog, mul_div_cancel₀ _ hn, sub_self]
    have he : (∑ w, logLin (logCoord x) w) = ∑ w, f w := (sum_logLin _).trans hf.symm
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, Fintype.sum_eq_add_sum_subtype_ne f w₀] at he
    have he' : ∑ w : {v : InfinitePlace K // v ≠ w₀}, logLin (logCoord x) w.val =
        ∑ w : {v : InfinitePlace K // v ≠ w₀}, f w.val :=
      Finset.sum_congr rfl fun w _ => hother w.val w.prop
    rw [he'] at he
    exact add_right_cancel he
  · exact hother _ hv

theorem archRadius_emb (x : 𝓞 K) :
    archRadius (emb x) = (nrm x : ℝ) ^ (1 / (deg K : ℝ)) := by
  have hd : 0 < (deg K : ℝ) := by exact_mod_cast deg_pos K
  by_cases hx : x = 0
  · subst x
    have h : ¬ ∀ v, emb (0 : 𝓞 K) v ≠ 0 := fun hn => hn w₀ (by simp [emb])
    rw [archRadius, ite_eq_right h, nrm_eq_zero.mpr rfl, Nat.cast_zero,
      Real.zero_rpow (by positivity : (1 : ℝ) / (deg K : ℝ) ≠ 0)]
  have hn : 0 < (nrm x : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt nrm_eq_zero.mp hx))
  have hp : (nrm x : ℝ) = ∏ w : InfinitePlace K, ‖emb x w‖ ^ 2 := by
    have hp := InfinitePlace.prod_eq_abs_norm (x : K)
    rw [← Algebra.coe_norm_int] at hp
    simp only [IsTotallyComplex.mult_eq, Rat.cast_abs, Rat.cast_intCast] at hp
    rw [nrm, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    simp only [emb, InfinitePlace.norm_embedding_eq]
    exact hp.symm
  have hdeg : (deg K : ℝ) = (Fintype.card (InfinitePlace K) : ℝ) * 2 := by
    rw [deg_eq, ← InfinitePlace.sum_mult_eq]
    simp [IsTotallyComplex.mult_eq]
  rw [archRadius, ite_eq_left (arch_emb_ne_zero hx), Real.rpow_def_of_pos hn, hp,
    Real.log_prod (fun w _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (arch_emb_ne_zero hx w)))]
  simp only [Real.log_pow, Nat.cast_ofNat, ← Finset.mul_sum, hdeg, meanLog]
  congr 1
  ring

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.FejerBase (Apache-2.0). -/

open scoped Classical
noncomputable section
namespace CMGold

def circleE (t : ℝ) : ℂ := (AddCircle.toCircle (t : AddCircle (1 : ℝ)) : ℂ)

def freqBox (ι : Type) [Fintype ι] (M : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) (M : ℤ)

def fourierWave {ι : Type} [Fintype ι] (m : ι → ℤ) (s : ι → ℝ) : ℂ :=
  circleE (∑ i, (m i : ℝ) * s i)

theorem card_freqBox (ι : Type) [Fintype ι] (M : ℕ) :
    (freqBox ι M).card = (2 * M + 1) ^ Fintype.card ι := by
  simp only [freqBox, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
    Finset.card_univ]
  congr 1
  omega

theorem circleE_add (x y : ℝ) : circleE (x+y) = circleE x * circleE y := by
  simp [circleE, AddCircle.toCircle_add]

theorem circleE_zero : circleE 0 = 1 := by
  simp [circleE]

theorem norm_circleE (x : ℝ) : ‖circleE x‖ = 1 := Circle.norm_coe _

theorem norm_fourierWave {ι : Type} [Fintype ι] (m : ι → ℤ) (s : ι → ℝ) :
    ‖fourierWave m s‖ = 1 := norm_circleE _

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ArchDirection (Apache-2.0). -/

/- Logarithmic coordinates and the phases left after removing the unit action. -/
open NumberField NumberField.Units
open scoped Classical
noncomputable section
namespace CMGold

def unitPhase (z : ℂ) : ℝ := z.arg / (2 * Real.pi)

theorem dirE_exp (t : ℝ) :
    circleE t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  rw [circleE, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]

theorem dirE_ne_zero (t : ℝ) : circleE t ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_circleE]; norm_num)

theorem dirE_one : circleE 1 = 1 := by
  rw [circleE, AddCircle.coe_period]
  simp

theorem dirE_neg (t : ℝ) : circleE (-t) = (circleE t)⁻¹ := by
  apply mul_left_cancel₀ (dirE_ne_zero t)
  rw [← circleE_add, add_neg_cancel, circleE_zero, mul_inv_cancel₀ (dirE_ne_zero t)]

theorem dirE_sub (s t : ℝ) : circleE (s - t) = circleE s / circleE t := by
  rw [sub_eq_add_neg, circleE_add, dirE_neg, div_eq_mul_inv]

theorem dirE_int_mul (n : ℤ) (t : ℝ) :
    circleE (n * t) = circleE t ^ n := by
  rw [← zsmul_eq_mul, circleE, circleE, AddCircle.coe_zsmul,
    AddCircle.toCircle_zsmul, Circle.coe_zpow]

theorem dirE_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    circleE (∑ i ∈ s, f i) = ∏ i ∈ s, circleE (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [circleE_zero]
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, circleE_add, ih]

theorem dirE_unitPhase (z : ℂ) :
    (‖z‖ : ℂ) * circleE (unitPhase z) = z := by
  rw [dirE_exp, unitPhase, mul_div_cancel₀ _ Real.two_pi_pos.ne',
    Complex.norm_mul_exp_arg_mul_I]

theorem unitPhase_abs_le (z : ℂ) : |unitPhase z| ≤ 1 := by
  rw [unitPhase, abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
  linarith only [Complex.abs_arg_le_pi z, Real.pi_pos]

theorem dirE_unitPhase_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    circleE (unitPhase (z * w)) = circleE (unitPhase z) * circleE (unitPhase w) := by
  apply mul_left_cancel₀ (a := (‖z * w‖ : ℂ))
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (mul_ne_zero hz hw)))
  rw [dirE_unitPhase, norm_mul, Complex.ofReal_mul, mul_mul_mul_comm,
    dirE_unitPhase, dirE_unitPhase]

variable {K : Type} [Field K] [NumberField K]

def phaseLin (t : Fin (NumberField.Units.rank K) → ℝ) (v : InfinitePlace K) : ℝ :=
  ∑ i, t i * unitPhase (emb (fundSystem K i : 𝓞 K) v)

def archPoint (s : DIdx K → ℝ) : Arch K := fun v =>
  (Real.exp (logLin (fun i => s (Sum.inl i)) v) : ℂ) *
    circleE (s (Sum.inr v) + phaseLin (fun i => s (Sum.inl i)) v)

def archDir (x : Arch K) : DIdx K → ℝ :=
  Sum.elim (logCoord x) (fun v => unitPhase (x v) - phaseLin (logCoord x) v)

theorem phaseLin_add (s t : Fin (NumberField.Units.rank K) → ℝ) (v : InfinitePlace K) :
    phaseLin (s + t) v = phaseLin s v + phaseLin t v := by
  simp only [phaseLin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem logLin_add (s t : Fin (NumberField.Units.rank K) → ℝ) (v : InfinitePlace K) :
    logLin (s + t) v = logLin s v + logLin t v := by
  simp only [logLin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem norm_archPoint (s : DIdx K → ℝ) (v : InfinitePlace K) :
    ‖archPoint s v‖ = Real.exp (logLin (fun i => s (Sum.inl i)) v) := by
  rw [archPoint, norm_mul, norm_circleE, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem archPoint_ne_zero (s : DIdx K → ℝ) (v : InfinitePlace K) : archPoint s v ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_archPoint]; exact (Real.exp_pos _).ne')

theorem archPoint_add (s t : DIdx K → ℝ) :
    archPoint (s + t) = archPoint s * archPoint t := by
  funext v
  let f (x : DIdx K → ℝ) := fun i : Fin (NumberField.Units.rank K) => x (Sum.inl i)
  have h : f (s + t) = f s + f t := rfl
  change (Real.exp (logLin (f (s + t)) v) : ℂ) *
    circleE ((s (Sum.inr v) + t (Sum.inr v)) + phaseLin (f (s+t)) v) = _
  rw [h, logLin_add, Real.exp_add, Complex.ofReal_mul, phaseLin_add, add_add_add_comm,
    circleE_add, mul_mul_mul_comm]
  rfl

theorem archPoint_basis_unit (j : Fin (NumberField.Units.rank K)) :
    archPoint (Pi.single (Sum.inl j) 1 : DIdx K → ℝ) = emb (fundSystem K j : 𝓞 K) := by
  funext v
  simp [archPoint, logLin, phaseLin, Pi.single_apply, ite_mul,
    Real.exp_log (norm_pos_iff.mpr (arch_emb_unit_ne_zero (fundSystem K j) v)),
    dirE_unitPhase]

theorem archPoint_basis_phase (w : InfinitePlace K) :
    archPoint (Pi.single (Sum.inr w) 1 : DIdx K → ℝ) = 1 := by
  funext v
  by_cases h : v = w <;>
    simp [archPoint, logLin, phaseLin, h, circleE_zero, dirE_one]

theorem archDir_smul {x : Arch K} (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    archDir (r • x) = archDir x := by
  simp only [archDir, logCoord_smul hx hr, Pi.smul_apply, Complex.real_smul,
    unitPhase, Complex.arg_real_mul _ hr]

theorem dirE_archDir_mul {x y : Arch K} (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0)
    (i : DIdx K) :
    circleE (archDir (x * y) i) = circleE (archDir x i) * circleE (archDir y i) := by
  cases i with
  | inl j => simp [archDir, logCoord_mul hx hy, circleE_add]
  | inr v =>
    simp only [archDir, Sum.elim_inr, Pi.mul_apply, logCoord_mul hx hy, phaseLin_add,
      dirE_sub, dirE_unitPhase_mul (hx v) (hy v), circleE_add]
    ring

theorem dirWave_mul (m : DIdx K → ℤ) {x y : Arch K} (hx : ∀ v, x v ≠ 0)
    (hy : ∀ v, y v ≠ 0) :
    fourierWave m (archDir (x * y)) = fourierWave m (archDir x) * fourierWave m (archDir y) := by
  simp only [fourierWave, dirE_sum, dirE_int_mul, dirE_archDir_mul hx hy,
    mul_zpow, Finset.prod_mul_distrib]

variable [IsTotallyComplex K]

theorem archDir_fund (j : Fin (NumberField.Units.rank K)) :
    archDir (emb (fundSystem K j : 𝓞 K)) = Pi.single (Sum.inl j) 1 := by
  funext i
  cases i with
  | inl i => simp [archDir, logCoord_fund, Pi.single_apply, eq_comm]
  | inr v => simp [archDir, phaseLin, logCoord_fund, ite_mul]

theorem meanLog_archPoint (s : DIdx K → ℝ) : meanLog (archPoint s) = 0 := by
  simp only [meanLog, norm_archPoint, Real.log_exp, sum_logLin, zero_div]

theorem archRadius_archPoint (s : DIdx K → ℝ) : archRadius (archPoint s) = 1 := by
  rw [archRadius, ite_eq_left (archPoint_ne_zero s), meanLog_archPoint, Real.exp_zero]

theorem archPoint_archDir {x : Arch K} (hx : ∀ v, x v ≠ 0) :
    archPoint (archDir x) = Real.exp (-meanLog x) • x := by
  funext v
  simp only [archPoint, archDir, Sum.elim_inl, Sum.elim_inr, sub_add_cancel,
    logLin_logCoord, Pi.smul_apply, Complex.real_smul]
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (norm_pos_iff.mpr (hx v)), Complex.ofReal_mul,
    mul_comm (‖x v‖ : ℂ), mul_assoc, dirE_unitPhase]

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.BoxWeight (Apache-2.0). -/

/- Extend the tent and the slowly varying phase to the real span of the lattice.
The new variable is divided by the side parameter X. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

private lemma box_circle_lipschitz (x y : ℝ) :
    ‖circleE x - circleE y‖ ≤ 2 * Real.pi * |x-y| := by
  have he : circleE x - circleE y = (circleE (x-y) - 1) * circleE y := by
    rw [sub_mul, one_mul, ← circleE_add, sub_add_cancel]
  rw [he, norm_mul, norm_circleE, mul_one, dirE_exp, mul_comm _ Complex.I]
  have hh := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x-y))
  rwa [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at hh

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

private def boxTent (c : ℤ) (z : Arch K) : ℝ :=
  max 0 (1 - ‖archInv K (z - (c : Arch K))‖)

private def boxPhase (X : ℕ) (h : Fr K) (z : Arch K) : ℝ :=
  ∑ i, liftFr h i * ((X : ℝ) * archInv K z i)

def boxWeight (c : ℤ) (X : ℕ) (h : Fr K) (z : Arch K) : ℂ :=
  (boxTent c z : ℂ) * circleE (boxPhase X h z)

private lemma boxTent_bounds (c : ℤ) (z : Arch K) : 0 ≤ boxTent c z ∧ boxTent c z ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (norm_nonneg _))⟩

lemma norm_boxWeight (c : ℤ) (X : ℕ) (h : Fr K) (z : Arch K) :
    ‖boxWeight c X h z‖ ≤ 1 := by
  rw [boxWeight, norm_mul, norm_circleE, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (boxTent_bounds c z).1]
  exact (boxTent_bounds c z).2

lemma boxWeight_emb {X : ℕ} (hX : 0 < X) (c : ℤ) (h : Fr K) (x : 𝓞 K) :
    boxWeight c X h ((X : ℝ)⁻¹ • emb x) = boxKernel c X h x := by
  have hXp : (0 : ℝ) < X := by exact_mod_cast hX
  have hcent : emb (center K c X) = (X : ℝ) • (c : Arch K) := by
    funext v
    rw [emb_center, Pi.smul_apply, Pi.intCast_apply, Complex.real_smul,
      Complex.ofReal_natCast, mul_comm]
  have he : (X : ℝ)⁻¹ • emb x - (c : Arch K) =
      (X : ℝ)⁻¹ • emb (x - center K c X) := by
    rw [emb_sub, hcent, smul_sub, inv_smul_smul₀ hXp.ne']
  have hb : boxTent c ((X : ℝ)⁻¹ • emb x) = bump c X x := by
    rw [boxTent, he, map_smul, archInv_emb, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hXp), bump, ht, div_eq_inv_mul]
  have hw : circleE (boxPhase X h ((X : ℝ)⁻¹ • emb x)) = wave h x := by
    rw [boxPhase, map_smul, archInv_emb, wave, fr_apply_eq_lift]
    simp only [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hXp.ne']
    rfl
  rw [boxWeight, hb, hw, boxKernel]

/-- Every nonzero value lies in a fixed ball, independently of X or the frequency. -/
lemma boxWeight_support {c : ℤ} {X : ℕ} {h : Fr K} {z : Arch K} (hz : boxWeight c X h z ≠ 0) :
    ‖z‖ ≤ ‖(archFw K).toContinuousLinearMap‖ + ‖(c : Arch K)‖ := by
  have ht : ‖archInv K (z - (c : Arch K))‖ ≤ 1 := by
    by_contra! hgt
    have ht : boxTent c z = 0 := max_eq_left (sub_nonpos.mpr hgt.le)
    exact hz (by rw [boxWeight, ht, Complex.ofReal_zero, zero_mul])
  have h1 : ‖z - (c : Arch K)‖ ≤ ‖(archFw K).toContinuousLinearMap‖ := by
    have h2 := (archFw K).toContinuousLinearMap.le_opNorm (archInv K (z - (c : Arch K)))
    change ‖archFw K _‖ ≤ _ at h2
    rw [archFw_archInv] at h2
    exact h2.trans (mul_le_of_le_one_right (norm_nonneg _) ht)
  exact (norm_le_norm_sub_add z (c : Arch K)).trans (add_le_add_left h1 _)

private lemma boxTent_lipschitz (c : ℤ) (z w : Arch K) :
    |boxTent c z - boxTent c w| ≤ ‖(archInv K).toContinuousLinearMap‖ * ‖z-w‖ := by
  rw [boxTent, boxTent, max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← map_sub, sub_sub_sub_cancel_right]
  exact (archInv K).toContinuousLinearMap.le_opNorm _

private lemma boxPhase_lipschitz {X Q : ℕ} (hX : 0 < X) {h : Fr K}
    (hh : near Q X h) (z w : Arch K) :
    |boxPhase X h z - boxPhase X h w| ≤
      (deg K : ℝ) * Q * ‖(archInv K).toContinuousLinearMap‖ * ‖z-w‖ := by
  have hXp : (0 : ℝ) < X := by exact_mod_cast hX
  have hF (i : Idx K) : |liftFr h i| * X ≤ (Q : ℝ) := by
    apply (le_div_iff₀ hXp).mp
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans ((norm_liftFr h).le.trans hh)
  have hA (i : Idx K) : |archInv K z i - archInv K w i| ≤
      ‖(archInv K).toContinuousLinearMap‖ * ‖z-w‖ := by
    rw [← Pi.sub_apply, ← map_sub, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans ((archInv K).toContinuousLinearMap.le_opNorm _)
  rw [boxPhase, boxPhase, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Idx K, (Q : ℝ) * (‖(archInv K).toContinuousLinearMap‖ * ‖z-w‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos hXp, ← mul_assoc]
      exact mul_le_mul (hF i) (hA i) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, deg]; ring

def boxLip (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] : ℝ :=
  (1 + 2 * Real.pi * (deg K : ℝ)) * ‖(archInv K).toContinuousLinearMap‖

lemma boxLip_nonneg (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    0 ≤ boxLip K := by unfold boxLip; positivity

lemma boxWeight_lipschitz {X Q : ℕ} (hX : 0 < X) {h : Fr K}
    (hh : near Q X h) (c : ℤ) (z w : Arch K) :
    ‖boxWeight c X h z - boxWeight c X h w‖ ≤ boxLip K * (Q + 1 : ℝ) * ‖z-w‖ := by
  have h1 := boxTent_lipschitz c z w
  have h2 := (box_circle_lipschitz (boxPhase X h z) (boxPhase X h w)).trans
    (mul_le_mul_of_nonneg_left (boxPhase_lipschitz hX hh z w) (by positivity))
  have he : boxWeight c X h z - boxWeight c X h w =
      ((boxTent c z : ℂ) - boxTent c w) * circleE (boxPhase X h z) +
      (boxTent c w : ℂ) * (circleE (boxPhase X h z) - circleE (boxPhase X h w)) := by
    unfold boxWeight
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_circleE, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (boxTent_bounds c w).1]
  refine (add_le_add h1 ((mul_le_of_le_one_left (norm_nonneg _)
    (boxTent_bounds c w).2).trans h2)).trans ?_
  unfold boxLip
  have ht := norm_nonneg (archInv K).toContinuousLinearMap
  have hn := norm_nonneg (z-w)
  have hq : 0 ≤ (Q : ℝ) * ‖(archInv K).toContinuousLinearMap‖ * ‖z-w‖ := by positivity
  have hd : 0 ≤ Real.pi * deg K * ‖(archInv K).toContinuousLinearMap‖ * ‖z-w‖ := by positivity
  linarith only [hq, hd]

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.ArchModes (Apache-2.0). -/

/- The finite character fixes the shifts of the logarithmic frequencies.
Twisting by those shifts removes the action of the free units. Averaging
over roots of unity then selects the compatible frequencies. -/
open NumberField NumberField.Units
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K] {d : 𝓞 K}

def charLin (χ : QChar d) (t : Fin (NumberField.Units.rank K) → ℝ) : ℝ :=
  ∑ i, t i * unitPhase (qCharEval χ (fundSystem K i : 𝓞 K))

def mode (χ : QChar d) (m : DIdx K → ℤ) (x : Arch K) : ℂ :=
  fourierWave m (archDir x) * circleE (-charLin χ (logCoord x))

def ModeCompat (χ : QChar d) (m : DIdx K → ℤ) : Prop :=
  ∀ u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * mode χ m (emb (u : 𝓞 K)) = 1

theorem charLin_add (χ : QChar d) (s t : Fin (NumberField.Units.rank K) → ℝ) :
    charLin χ (s + t) = charLin χ s + charLin χ t := by
  simp only [charLin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem charLin_basis (hd : d ≠ 0) (χ : QChar d) (j : Fin (NumberField.Units.rank K)) :
    circleE (charLin χ (Pi.single j 1)) = qCharEval χ (fundSystem K j : 𝓞 K) := by
  have h := dirE_unitPhase (qCharEval χ (fundSystem K j : 𝓞 K))
  rw [norm_qCharEval_unit hd, Complex.ofReal_one, one_mul] at h
  simpa [charLin, Pi.single_apply, ite_mul] using h

theorem charLin_one (d : 𝓞 K) (s : Fin (NumberField.Units.rank K) → ℝ) :
    charLin (1 : QChar d) s = 0 := by
  unfold charLin
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [qCharEval_one_apply, ite_eq_left (qIsCoprime_unit d (fundSystem K i))]
  simp [unitPhase]

theorem mode_norm (χ : QChar d) (m : DIdx K → ℤ) (x : Arch K) :
    ‖mode χ m x‖ = 1 := by
  rw [mode, norm_mul, norm_fourierWave, norm_circleE, one_mul]

theorem mode_ne_zero (χ : QChar d) (m : DIdx K → ℤ) (x : Arch K) :
    mode χ m x ≠ 0 := norm_ne_zero_iff.mp (by rw [mode_norm]; norm_num)

theorem mode_mul (χ : QChar d) (m : DIdx K → ℤ) {x y : Arch K}
    (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0) :
    mode χ m (x*y) = mode χ m x * mode χ m y := by
  rw [mode, mode, mode, dirWave_mul m hx hy, logCoord_mul hx hy,
    charLin_add, neg_add, circleE_add, mul_mul_mul_comm]

theorem mode_scale (χ : QChar d) (m : DIdx K → ℤ) {x : Arch K}
    (hx : ∀ v, x v ≠ 0) {r : ℝ} (hr : 0 < r) :
    mode χ m (r • x) = mode χ m x := by
  rw [mode, mode, archDir_smul hx hr, logCoord_smul hx hr]

theorem mode_apply_one (χ : QChar d) (m : DIdx K → ℤ) : mode χ m 1 = 1 := by
  have h : ∀ v, (1 : Arch K) v ≠ 0 := fun _ => one_ne_zero
  apply mul_left_cancel₀ (mode_ne_zero χ m 1)
  rw [← mode_mul χ m h h, mul_one, mul_one]

theorem mode_changeLevel {e : 𝓞 K} (h : d ∣ e) (χ : QChar d) (m : DIdx K → ℤ)
    (x : Arch K) : mode (qChangeLevel h χ) m x = mode χ m x := by
  simp only [mode, charLin, qChangeLevel_eval_of_isCoprime h χ (qIsCoprime_unit e _)]

theorem mode_one_eq (m : DIdx K → ℤ) (x : Arch K) :
    mode (1 : QChar d) m x = mode (1 : QChar (1:𝓞 K)) m x := by
  rw [mode, mode, charLin_one, charLin_one]

theorem mode_one_zero (d : 𝓞 K) (x : Arch K) : mode (1 : QChar d) 0 x = 1 := by
  simp [mode, charLin_one, fourierWave, circleE_zero]

theorem mode_compat_one_iff (m : DIdx K → ℤ) :
    ModeCompat (1 : QChar d) m ↔ ModeCompat (1 : QChar (1:𝓞 K)) m := by
  unfold ModeCompat
  apply forall_congr'
  intro u
  rw [mode_one_eq (d := d), qCharEval_one_apply, qCharEval_one_apply,
    ite_eq_left (qIsCoprime_unit d u), ite_eq_left (qIsCoprime_unit (1 : 𝓞 K) u)]

def modeUnit (χ : QChar d) (m : DIdx K → ℤ) : (𝓞 K)ˣ →* ℂ where
  toFun u := qCharEval χ (u : 𝓞 K) * mode χ m (emb (u : 𝓞 K))
  map_one' := by rw [Units.val_one, qCharEval_one, arch_emb_one, mode_apply_one, one_mul]
  map_mul' u v := by
    rw [Units.val_mul, qCharEval_mul, arch_emb_mul,
      mode_mul χ m (arch_emb_unit_ne_zero u) (arch_emb_unit_ne_zero v), mul_mul_mul_comm]

theorem modeUnit_apply (χ : QChar d) (m : DIdx K → ℤ) (u : (𝓞 K)ˣ) :
    modeUnit χ m u = qCharEval χ (u : 𝓞 K) * mode χ m (emb (u : 𝓞 K)) := rfl

variable [IsTotallyComplex K]

theorem modeUnit_fund (hd : d ≠ 0) (χ : QChar d) (m : DIdx K → ℤ)
    (j : Fin (NumberField.Units.rank K)) : modeUnit χ m (fundSystem K j) = 1 := by
  have he : fourierWave m (Pi.single (Sum.inl j) 1) = 1 := by
    have hi (n : ℤ) : circleE (n : ℝ) = 1 := by
      simpa [dirE_one] using dirE_int_mul n 1
    simp [fourierWave, Pi.single_apply, mul_ite, hi]
  have hlog : logCoord (emb (fundSystem K j : 𝓞 K)) = Pi.single j 1 := by
    funext i
    simp [logCoord_fund, Pi.single_apply, eq_comm]
  rw [modeUnit_apply, mode, archDir_fund, he, one_mul, hlog, dirE_neg, charLin_basis hd,
    mul_inv_cancel₀ ((qCharEval_ne_zero_iff χ _).mpr (qIsCoprime_unit d (fundSystem K j)))]

theorem modeCompat_iff_torsion (hd : d ≠ 0) (χ : QChar d) (m : DIdx K → ℤ) :
    ModeCompat χ m ↔ ∀ ζ : torsion K, modeUnit χ m ζ.val = 1 := by
  refine ⟨fun h ζ => h ζ.val, fun h => ?_⟩
  have hk : ⊤ ≤ (modeUnit χ m).ker := by
    rw [← closure_fundSystem_sup_torsion_eq_top K, sup_le_iff, Subgroup.closure_le]
    refine ⟨?_, fun u hu => MonoidHom.mem_ker.mpr (h ⟨u, hu⟩)⟩
    rintro _ ⟨i, rfl⟩
    exact MonoidHom.mem_ker.mpr (modeUnit_fund hd χ m i)
  intro u
  exact MonoidHom.mem_ker.mp (hk (Subgroup.mem_top u))

theorem sum_modeUnit_torsion [Fintype (torsion K)] (hd : d ≠ 0) (χ : QChar d) (m : DIdx K → ℤ) :
    ∑ ζ : torsion K, modeUnit χ m ζ.val =
      if ModeCompat χ m then (Fintype.card (torsion K) : ℂ) else 0 := by
  by_cases h : ModeCompat χ m
  · rw [ite_eq_left h]
    simp only [(modeCompat_iff_torsion hd χ m).mp h, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  rw [ite_eq_right h]
  obtain ⟨ζ, hζ⟩ := not_forall.mp (mt (modeCompat_iff_torsion hd χ m).mpr h)
  have hm : modeUnit χ m ζ.val * ∑ w : torsion K, modeUnit χ m w.val =
      ∑ w : torsion K, modeUnit χ m w.val := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft ζ) _ _ fun w => (map_mul _ _ _).symm
  exact (mul_eq_zero.mp (show (modeUnit χ m ζ.val - 1) *
      (∑ w : torsion K, modeUnit χ m w.val) = 0 by rw [sub_mul, hm, one_mul, sub_self])).resolve_left
        (sub_ne_zero.mpr hζ)

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.BoxMode (Apache-2.0). -/

/- A single discrepancy compares prime powers to the underlying ideal lattice.
For a nonprincipal finite character the comparison weight vanishes. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

def boxCross {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
    (κ : ℝ) {d : 𝓞 K} (χ : QChar d) (I : Ideal (𝓞 K)) : ℂ :=
  (vm I : ℂ) * qCharEval χ (gen I) - if χ = 1 then (κ : ℂ) else 0

def ModeEstimate (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (κ : ℝ) : Prop :=
  ∃ k : ℕ, ∀ B : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {d : 𝓞 K}, d ≠ 0 → ∀ (χ : QChar d) (m : DIdx K → ℤ), ModeCompat χ m →
      ∀ N : ℕ, 2 ≤ N →
        ‖∑ I ∈ idealBall K N, boxCross κ χ I * mode χ m (emb (gen I))‖ ≤
          C * ((nrm d : ℝ) + ‖fun i => (m i : ℝ)‖ + 2) ^ k * N / Real.log N ^ B

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.BoxOrbit (Apache-2.0). -/

/- Sum the rescaled box weight over all generators of an ideal.
On a fixed bounded set of directions, only finitely many units contribute.
The same set of units works for every frequency and every side parameter. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

def boxDirection (z : Arch K) : Arch K := (archRadius z)⁻¹ • z

private def boxRaw (c : ℤ) (X : ℕ) (h : Fr K) {d : 𝓞 K} (χ : QChar d)
    (z : Arch K) : ℂ :=
  ∑' u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * boxWeight c X h (emb (u : 𝓞 K) * z)

def boxProfile (c : ℤ) (X : ℕ) (h : Fr K) {d : 𝓞 K} (χ : QChar d)
    (r : ℝ) (z : Arch K) : ℂ :=
  boxRaw c X h χ (r • boxDirection z)

omit [IsTotallyComplex K] in
lemma boxDirection_smul (z : Arch K) {a : ℝ} (ha : 0 < a) :
    boxDirection (a • z) = boxDirection z := by
  rw [boxDirection, boxDirection, archRadius_smul ha, smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

lemma boxProfile_smul (c : ℤ) (X : ℕ) (h : Fr K) {d : 𝓞 K} (χ : QChar d)
    (r : ℝ) (z : Arch K) {a : ℝ} (ha : 0 < a) :
    boxProfile c X h χ r (a • z) = boxProfile c X h χ r z := by
  rw [boxProfile, boxProfile, boxDirection_smul z ha]

lemma boxProfile_unit (c : ℤ) (X : ℕ) (h : Fr K) {d : 𝓞 K} (χ : QChar d)
    (r : ℝ) (z : Arch K) (u : (𝓞 K)ˣ) :
    qCharEval χ (u : 𝓞 K) * boxProfile c X h χ r (emb (u : 𝓞 K) * z) =
      boxProfile c X h χ r z := by
  have he : r • boxDirection (emb (u : 𝓞 K) * z) = emb (u : 𝓞 K) * (r • boxDirection z) := by
    rw [boxDirection, boxDirection, archRadius_unit_mul, mul_smul_comm, mul_smul_comm]
  rw [boxProfile, boxProfile, he, boxRaw, boxRaw, ← tsum_mul_left]
  refine Eq.trans ?_ ((Equiv.mulRight u).tsum_eq (fun v =>
    qCharEval χ (v : 𝓞 K) * boxWeight c X h (emb (v : 𝓞 K) * (r • boxDirection z))))
  refine tsum_congr fun v => ?_
  rw [show (Equiv.mulRight u) v = v * u from rfl, Units.val_mul, qCharEval_mul, emb_mul, mul_assoc (emb (v : 𝓞 K))]
  ring

private lemma boxRaw_finite {c : ℤ} {D : ℝ} (hD : 1 ≤ D)
    (X : ℕ) (h : Fr K) {d : 𝓞 K} (χ : QChar d) {z : Arch K}
    (hz : ∀ v, 1 / D ≤ ‖z v‖) :
    boxRaw c X h χ z =
      ∑ u ∈ (finite_bounded_units K
        ((‖(archFw K).toContinuousLinearMap‖ + ‖(c : Arch K)‖) * D)).toFinset,
        qCharEval χ (u : 𝓞 K) * boxWeight c X h (emb (u : 𝓞 K) * z) := by
  apply tsum_eq_sum
  intro u hu
  suffices he : boxWeight c X h (emb (u : 𝓞 K) * z) = 0 by rw [he, mul_zero]
  by_contra hn
  have hb := boxWeight_support hn
  apply hu
  rw [Set.Finite.mem_toFinset]
  intro v
  have hp := (norm_le_pi_norm _ v).trans hb
  rw [Pi.mul_apply, norm_mul] at hp
  rw [← div_le_iff₀ (zero_lt_one.trans_le hD), div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left (hz v) (norm_nonneg _)).trans hp

private theorem boxRaw_uniform (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (c : ℤ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {X Q : ℕ}, 0 < X → ∀ {h : Fr K}, near Q X h →
      ∀ {d : 𝓞 K}, d ≠ 0 → ∀ χ : QChar d,
      (∀ z : Arch K, (∀ v, 1 / D ≤ ‖z v‖) → ‖boxRaw c X h χ z‖ ≤ B) ∧
      (∀ z w : Arch K, (∀ v, 1 / D ≤ ‖z v‖) → (∀ v, 1 / D ≤ ‖w v‖) →
        ‖boxRaw c X h χ z - boxRaw c X h χ w‖ ≤ B * (Q + 1 : ℝ) * ‖z-w‖) := by
  let T := (‖(archFw K).toContinuousLinearMap‖ + ‖(c : Arch K)‖) * D
  let U := (finite_bounded_units K T).toFinset
  let B := max 1 (max (U.card : ℝ) ((U.card : ℝ) * boxLip K * T))
  have hcard : (U.card : ℝ) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hlip : (U.card : ℝ) * boxLip K * T ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, le_max_left _ _, ?_⟩
  intro X Q hX h hh d hd χ
  have he : ∀ z : Arch K, (∀ v, 1 / D ≤ ‖z v‖) →
      boxRaw c X h χ z = ∑ u ∈ U,
        qCharEval χ (u : 𝓞 K) * boxWeight c X h (emb (u : 𝓞 K) * z) :=
    fun _ hz => boxRaw_finite hD X h χ hz
  constructor
  · intro z hz
    rw [he z hz]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _u ∈ U, (1:ℝ)) (Finset.sum_le_sum fun u _ => ?_) ?_
    · rw [norm_mul, norm_qCharEval_unit hd, one_mul]
      exact norm_boxWeight _ _ _ _
    · simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hcard
  · intro z w hz hw
    rw [he z hz, he w hw, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hb := boxLip_nonneg K
    refine le_trans (b := ∑ _u ∈ U, boxLip K * (Q + 1 : ℝ) * (T * ‖z-w‖))
      (Finset.sum_le_sum fun u hu => ?_) ?_
    · have hT : 0 ≤ T := by unfold T; have := zero_lt_one.trans_le hD; positivity
      have hu' : ‖emb (u : 𝓞 K)‖ ≤ T :=
        (pi_norm_le_iff_of_nonneg hT).mpr ((Set.Finite.mem_toFinset _).mp hu)
      rw [← mul_sub, norm_mul, norm_qCharEval_unit hd, one_mul]
      refine (boxWeight_lipschitz hX hh _ _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← mul_sub]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hu' (norm_nonneg _))
    · rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ = (U.card : ℝ) * boxLip K * T * (Q + 1 : ℝ) * ‖z-w‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlip (by positivity)) (norm_nonneg _)

private theorem boxPoint_bounds (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ s : DIdx K → ℝ, ‖s‖ ≤ 2 → ∀ v, 1 / C ≤ ‖archPoint s v‖) ∧
      (∀ s t : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
        ‖archPoint s - archPoint t‖ ≤ C * ‖s-t‖) := by
  let S := Metric.closedBall (0 : DIdx K → ℝ) 2
  have hc : IsCompact S := isCompact_closedBall _ _
  have hp : ContDiff ℝ 1 (archPoint (K := K)) := by
    refine contDiff_pi.2 fun v => ?_
    simp only [archPoint, dirE_exp, logLin, phaseLin, ← Complex.ofRealCLM_apply]
    fun_prop
  obtain ⟨L, hL⟩ := hp.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) hc
  have hinv : Continuous (fun s : DIdx K → ℝ => (archPoint s)⁻¹) := by
    refine continuous_pi fun v => ?_
    exact ((continuous_apply v).comp hp.continuous).inv₀ (fun s => archPoint_ne_zero s v)
  obtain ⟨T, hT⟩ := hc.exists_bound_of_continuousOn hinv.continuousOn
  let C := max 1 (max T (L : ℝ))
  have hC : 1 ≤ C := le_max_left _ _
  have ht : T ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hl : (L : ℝ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hmem (s : DIdx K → ℝ) (hs : ‖s‖ ≤ 2) : s ∈ S := by
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using hs
  refine ⟨C, hC, ?_, ?_⟩
  · intro s hs v
    have h := (norm_le_pi_norm _ v).trans ((hT s (hmem s hs)).trans ht)
    rw [Pi.inv_apply, norm_inv] at h
    rw [one_div, inv_le_comm₀ (zero_lt_one.trans_le hC)
      (norm_pos_iff.mpr (archPoint_ne_zero s v))]
    exact h
  · intro s t hs ht'
    have hh := hL.dist_le_mul s (hmem s hs) t (hmem t ht')
    rw [dist_eq_norm, dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

variable [IsPrincipalIdealRing (𝓞 K)]

private theorem boxGen_bounds (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ I : Ideal (𝓞 K), I ≠ 0 →
      ‖boxDirection (emb (gen I))‖ ≤ C ∧
      ∀ v, 1 / C ≤ ‖boxDirection (emb (gen I)) v‖ := by
  obtain ⟨C, hC, hb⟩ := gen_emb_bounds K
  refine ⟨C, hC, ?_⟩
  intro I hI
  have hpos := archRadius_pos (emb_ne_zero (gen_ne_zero hI))
  have he (v : InfinitePlace K) :
      ‖boxDirection (emb (gen I)) v‖ = ‖emb (gen I) v‖ / archRadius (emb (gen I)) := by
    rw [boxDirection, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos), div_eq_inv_mul]
  constructor
  · refine (pi_norm_le_iff_of_nonneg (zero_le_one.trans hC)).mpr fun v => ?_
    rw [he, div_le_iff₀ hpos, archRadius_emb, nrm_gen]
    exact (hb I v).2
  · intro v
    rw [he, le_div_iff₀ hpos, archRadius_emb, nrm_gen, one_div, inv_mul_eq_div]
    exact (hb I v).1

omit [IsTotallyComplex K] [IsPrincipalIdealRing (𝓞 K)] in
private lemma box_scaled_lower {z : Arch K} {D C : ℝ} (hc : 1 ≤ C) (hcd : C ≤ D)
    (hz : ∀ v, 1 / C ≤ ‖z v‖) {r : ℝ} (hr : 1 ≤ r) :
    ∀ v, 1 / D ≤ ‖(r • z) v‖ := by
  intro v
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hr)]
  exact (div_le_div_of_nonneg_left zero_le_one (zero_lt_one.trans_le hc) hcd).trans
    ((hz v).trans (le_mul_of_one_le_left (norm_nonneg _) hr))

/-- Uniform bounds on the angular variable and on the radial variable.
For the latter only the values at the chosen balanced generators are needed. -/
theorem boxProfile_uniform (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (c : ℤ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Q : ℕ}, 0 < X → ∀ {h : Fr K}, near Q X h →
      ∀ {d : 𝓞 K}, d ≠ 0 → ∀ χ : QChar d, ∀ r : ℝ, 1 ≤ r → r ≤ R →
      (∀ s : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖boxProfile c X h χ r (archPoint s)‖ ≤ C) ∧
      (∀ s t : DIdx K → ℝ, ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
        ‖boxProfile c X h χ r (archPoint s) - boxProfile c X h χ r (archPoint t)‖ ≤
          C * (Q + 1 : ℝ) * ‖s-t‖) ∧
      (∀ I : Ideal (𝓞 K), I ≠ 0 → ∀ u : ℝ, 1 ≤ u →
        ‖boxProfile c X h χ u (emb (gen I)) - boxProfile c X h χ r (emb (gen I))‖ ≤
          C * (Q + 1 : ℝ) * |u-r|) := by
  obtain ⟨A, hA, ha, hl⟩ := boxPoint_bounds K
  obtain ⟨G, hG, hg⟩ := boxGen_bounds K
  let D := max A G
  have haD : A ≤ D := le_max_left _ _
  have hgD : G ≤ D := le_max_right _ _
  obtain ⟨B, hB, hb⟩ := boxRaw_uniform K c (hA.trans haD)
  let C := B * R * D
  have hc : B ≤ C := (le_mul_of_one_le_right (zero_le_one.trans hB) hR).trans
    (le_mul_of_one_le_right (by positivity) (hA.trans haD))
  refine ⟨C, hB.trans hc, ?_⟩
  intro X Q hX h hh d hd χ r hr hrR
  obtain ⟨hb1, hb2⟩ := hb hX hh hd χ
  have he (s : DIdx K → ℝ) : boxProfile c X h χ r (archPoint s) =
      boxRaw c X h χ (r • archPoint s) := by
    rw [boxProfile, boxDirection, archRadius_archPoint, inv_one, one_smul]
  have hlo (s : DIdx K → ℝ) (hs : ‖s‖ ≤ 2) :=
    box_scaled_lower hA haD (ha s hs) hr
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rw [he]
    exact (hb1 _ (hlo s hs)).trans hc
  · intro s t hs ht
    rw [he, he]
    refine (hb2 _ _ (hlo s hs) (hlo t ht)).trans ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hr)]
    have hst := (hl s t hs ht).trans (mul_le_mul_of_nonneg_right haD (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul hrR hst (norm_nonneg _) (zero_le_one.trans hR)) (by positivity)).trans_eq ?_
    unfold C
    ring
  · intro I hI u hu
    obtain ⟨h1,h2⟩ := hg I hI
    rw [boxProfile, boxProfile]
    refine (hb2 _ _ (box_scaled_lower hG hgD h2 hu)
      (box_scaled_lower hG hgD h2 hr)).trans ?_
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hBG : B * ‖boxDirection (emb (gen I))‖ ≤ C :=
      mul_le_mul ((le_mul_of_one_le_right (zero_le_one.trans hB) hR))
        (h1.trans hgD) (norm_nonneg _) (by positivity)
    calc
      _ = B * ‖boxDirection (emb (gen I))‖ * (Q + 1 : ℝ) * |u-r| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBG (by positivity)) (abs_nonneg _)

/-- The scaled norm radius for a nonzero ideal. -/
def boxRadius (X : ℕ) (I : Ideal (𝓞 K)) : ℝ :=
  (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) / X

private lemma boxProfile_gen {X : ℕ} (hX : 0 < X) (c : ℤ) (h : Fr K)
    {d : 𝓞 K} (χ : QChar d) {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    boxProfile c X h χ (boxRadius X I) (emb (gen I)) =
      ∑' u : (𝓞 K)ˣ, qCharEval χ (u : 𝓞 K) * boxKernel c X h (gen I * (u : 𝓞 K)) := by
  have hr : boxRadius X I = archRadius (emb (gen I)) / X := by
    rw [boxRadius, archRadius_emb, nrm_gen]
  have hn := (archRadius_pos (emb_ne_zero (gen_ne_zero hI))).ne'
  have he : boxRadius X I • boxDirection (emb (gen I)) = (X : ℝ)⁻¹ • emb (gen I) := by
    rw [hr, boxDirection, smul_smul, div_eq_inv_mul, mul_assoc, mul_inv_cancel₀ hn, mul_one]
  rw [boxProfile, he, boxRaw]
  refine tsum_congr fun u => ?_
  rw [← boxWeight_emb hX, emb_mul, mul_comm (emb (gen I)), mul_smul_comm]

private def boxTerm (c : ℤ) (X : ℕ) (h : Fr K) (κ : ℝ) {d : 𝓞 K}
    (χ : QChar d) (x : 𝓞 K) : ℂ :=
  ((wt x : ℂ) * qCharEval χ x - if χ = 1 then (κ : ℂ) else 0) * boxKernel c X h x

private lemma boxProfile_fiber {X : ℕ} (hX : 0 < X) (c : ℤ) (h : Fr K) (κ : ℝ)
    {d : 𝓞 K} (χ : QChar d) {I : Ideal (𝓞 K)} (hI : I ≠ 0) :
    boxCross κ χ I * boxProfile c X h χ (boxRadius X I) (emb (gen I)) =
      ∑ x ∈ (box K c X).filter (fun x => spanI x = I), boxTerm c X h κ χ x := by
  let f (x : 𝓞 K) := if spanI x = I then boxTerm c X h κ χ x else 0
  let g (u : (𝓞 K)ˣ) := gen I * (u : 𝓞 K)
  have hg : Function.Injective g := fun u v he =>
    Units.ext (mul_left_cancel₀ (gen_ne_zero hI) he)
  have hs : Function.support f ⊆ Set.range g := by
    intro x hx
    have he : spanI x = I := by
      by_contra hne
      exact hx (ite_eq_right hne)
    obtain ⟨u,hu⟩ := spanI_eq_iff_exists_unit.mp he
    exact ⟨u, hu.symm⟩
  have hzero (x : 𝓞 K) (hx : x ∉ box K c X) : f x = 0 := by
    simp [f, boxTerm, boxKernel, bump_eq_zero_of_notMem_box hX hx]
  have hsum : ∑' x, f x = ∑ x ∈ box K c X, f x := tsum_eq_sum hzero
  rw [Finset.sum_filter, ← hsum, ← hg.tsum_eq hs, boxProfile_gen hX _ _ _ hI,
    ← tsum_mul_left]
  refine tsum_congr fun u => ?_
  have he : spanI (g u) = I := spanI_eq_iff_exists_unit.mpr ⟨u, rfl⟩
  rw [show f (g u) = boxTerm c X h κ χ (g u) from ite_eq_left he,
    boxTerm, wt, he, boxCross]
  unfold g
  rw [qCharEval_mul]
  by_cases hχ : χ = 1
  · subst χ
    rw [ite_eq_left rfl, qCharEval_one_apply (d := d) (u : 𝓞 K),
      ite_eq_left (qIsCoprime_unit d u)]
    ring
  · rw [ite_eq_right hχ]
    ring

/-- Reindex the element sum by ideals, including every associate and exactly
one copy of each generator that lies in the box. -/
theorem boxCharError_ideal_sum {X : ℕ} (hX : 0 < X) {c : ℤ} (h : Fr K) (κ : ℝ)
    {d : 𝓞 K} (χ : QChar d) {S : Finset (Ideal (𝓞 K))}
    (hm : ∀ x ∈ box K c X, spanI x ∈ S) (hs : ∀ I ∈ S, I ≠ 0) :
    boxCharError c X h κ χ = ∑ I ∈ S,
      boxCross κ χ I * boxProfile c X h χ (boxRadius X I) (emb (gen I)) := by
  calc
    _ = ∑ x ∈ box K c X, boxTerm c X h κ χ x := by
      rw [boxCharError, uSum_eq_boxKernel]
      by_cases hχ : χ = 1
      · simp only [boxTerm, hχ, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      · simp only [boxTerm, ite_eq_right hχ, sub_zero]
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to hm]
      exact Finset.sum_congr rfl fun I hI => (boxProfile_fiber hX c h κ χ (hs I hI)).symm

end CMGold
end

end
