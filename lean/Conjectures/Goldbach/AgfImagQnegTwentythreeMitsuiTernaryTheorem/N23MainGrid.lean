import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMMajorStatement
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMCoordinates
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMTorus
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMArithmetic
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMArchLattice
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMArchDirection
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMGenerators
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMMinorScale

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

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

noncomputable section
open NumberField
namespace CMGold
variable {K : Type} [Field K] [NumberField K]
def boxRadius (X : ℕ) (I : Ideal (𝓞 K)) : ℝ :=
  (Ideal.absNorm I : ℝ) ^ (1 / (deg K : ℝ)) / X

end CMGold
end

open NumberField
open scoped Classical
noncomputable section
namespace CMGold.BoxGrid

variable {K : Type} [Field K] [NumberField K]

def edge (P i : ℕ) : ℝ := 1 + (i : ℝ) / P

def cut (K : Type) [Field K] [NumberField K] (X P i : ℕ) : ℕ :=
  ⌊(edge P i * X) ^ deg K⌋₊

def shell (K : Type) [Field K] [NumberField K] (X P i : ℕ) : Finset (Ideal (𝓞 K)) :=
  idealBall K (cut K X P (i+1)) \ idealBall K (cut K X P i)

def shells (K : Type) [Field K] [NumberField K] (X P D : ℕ) : Finset (Ideal (𝓞 K)) :=
  idealBall K (cut K X P (D*P)) \ idealBall K (cut K X P 0)

lemma edge_ge (P i : ℕ) : 1 ≤ edge P i := by
  unfold edge
  exact le_add_of_nonneg_right (by positivity)

lemma edge_pos (P i : ℕ) : 0 < edge P i := zero_lt_one.trans_le (edge_ge P i)

lemma edge_mono (P : ℕ) : Monotone (edge P) := by
  intro i j hij
  unfold edge
  gcongr

lemma edge_last {P : ℕ} (hP : 1 ≤ P) (D : ℕ) : edge P (D*P) = D + (1:ℝ) := by
  have hn : (P:ℝ) ≠ 0 := by positivity
  simp [edge, hn, add_comm]

lemma edge_le {P i D : ℕ} (hP : 1 ≤ P) (hi : i ≤ D*P) : edge P i ≤ D + (1:ℝ) := by
  rw [← edge_last hP D]
  exact edge_mono P hi

lemma cut_mono (K : Type) [Field K] [NumberField K] (X P : ℕ) : Monotone (cut K X P) := by
  intro i j hij
  apply Nat.floor_mono
  have he := edge_pos P i
  have hm := edge_mono P hij
  gcongr

lemma cut_ge (K : Type) [Field K] [NumberField K] {X : ℕ} (hX : 1 ≤ X) (P i : ℕ) :
    X ≤ cut K X P i := by
  apply Nat.le_floor
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  calc
    _ = (X:ℝ)^1 := (pow_one _).symm
    _ ≤ (X:ℝ) ^ deg K := pow_le_pow_right₀ hx (deg_pos K)
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (edge_ge P i)) _

lemma cut_le (K : Type) [Field K] [NumberField K] {P i D : ℕ} (hP : 1 ≤ P)
    (X : ℕ) (hi : i ≤ D*P) :
    (cut K X P i : ℝ) ≤ (D+1 : ℝ)^deg K * (X:ℝ)^deg K := by
  have he := edge_pos P i
  have hm := edge_le hP hi
  refine (Nat.floor_le (by positivity : 0 ≤ (edge P i * X) ^ deg K)).trans ?_
  rw [mul_pow]
  gcongr

lemma ball_mono {X Y : ℕ} (hle : X ≤ Y) : idealBall K X ⊆ idealBall K Y := by
  intro I hi
  obtain ⟨hI, h⟩ := mem_idealBall.mp hi
  exact mem_idealBall.mpr ⟨hI, h.trans hle⟩

lemma shell_sum {G : Type} [AddCommGroup G] (X P D : ℕ) (f : Ideal (𝓞 K) → G) :
    (∑ I ∈ shells K X P D, f I) =
      ∑ i ∈ Finset.range (D*P), ∑ I ∈ shell K X P i, f I := by
  rw [shells, Finset.sum_sdiff_eq_sub (ball_mono (cut_mono K X P (Nat.zero_le _)))]
  refine (Finset.sum_range_sub (fun i => ∑ I ∈ idealBall K (cut K X P i), f I) (D*P)).symm.trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    (Finset.sum_sdiff_eq_sub (ball_mono (cut_mono K X P (Nat.le_succ i)))).symm

lemma shell_radius {X P i : ℕ} (hX : 0 < X) {I : Ideal (𝓞 K)} (hI : I ∈ shell K X P i) :
    I ≠ 0 ∧ edge P i ≤ boxRadius X I ∧ boxRadius X I ≤ edge P i + 1 / (P:ℝ) := by
  obtain ⟨hu, hl⟩ := Finset.mem_sdiff.mp hI
  obtain ⟨hn, hb⟩ := mem_idealBall.mp hu
  have hl' : cut K X P i < Ideal.absNorm I :=
    lt_of_not_ge fun h => hl (mem_idealBall.mpr ⟨hn, h⟩)
  have he := edge_pos P i
  have hs := edge_pos P (i+1)
  have hx : (0:ℝ) < X := by positivity
  have heq : edge P i + 1 / (P:ℝ) = edge P (i+1) := by
    simp [edge, add_div, add_assoc]
  rw [heq, boxRadius, one_div, le_div_iff₀ hx, div_le_iff₀ hx]
  refine ⟨hn, ?_, ?_⟩
  · have hlt : (edge P i * X) ^ deg K < (Ideal.absNorm I : ℝ) := Nat.lt_of_floor_lt hl'
    have h := Real.rpow_le_rpow (by positivity) hlt.le (by positivity : 0 ≤ (deg K : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) (deg_pos K).ne'] at h
  · have hle : (Ideal.absNorm I : ℝ) ≤ (edge P (i+1) * X) ^ deg K :=
      (Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))
    have h := Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ (deg K : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) (deg_pos K).ne'] at h

lemma box_mem_shells {X P D : ℕ} (hX : 0 < X) (hP : 1 ≤ P) {c : ℤ}
    (hc : geoConst K + 2 ≤ |(c:ℝ)|) (hD : |(c:ℝ)| + geoConst K ≤ D) {x : 𝓞 K}
    (hx : x ∈ box K c X) : spanI x ∈ shells K X P D := by
  have hx' : (0:ℝ) < X := by positivity
  have hel : (X:ℝ) ^ deg K < (nrm x : ℝ) := by
    refine lt_of_lt_of_le (pow_lt_pow_left₀ (by linarith : (X:ℝ) < 2 * X)
      hx'.le (deg_pos K).ne') (nrm_lower_of_le_emb (by positivity) fun v => ?_)
    exact (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ |(c:ℝ)| - geoConst K)
      hx'.le).trans (norm_emb_box_bounds hx v).1
  have hn : spanI x ≠ 0 := by
    rw [Ne, spanI_eq_zero, ← nrm_eq_zero]
    exact Nat.ne_of_gt (by exact_mod_cast (lt_trans (by positivity) hel : (0:ℝ) < nrm x))
  have he := edge_pos P (D*P)
  refine Finset.mem_sdiff.mpr ⟨mem_idealBall.mpr ⟨hn, ?_⟩, ?_⟩
  · rw [absNorm_spanI]
    apply Nat.le_floor
    refine nrm_upper_of_emb_le (by positivity) fun v => (norm_emb_box_bounds hx v).2.trans ?_
    rw [edge_last hP]
    exact mul_le_mul_of_nonneg_right (hD.trans (le_add_of_nonneg_right zero_le_one)) hx'.le
  · intro h
    have h' := (mem_idealBall.mp h).2
    rw [absNorm_spanI, cut, show edge P 0 = 1 by simp [edge], one_mul] at h'
    exact hel.not_ge ((Nat.cast_le.mpr h').trans (Nat.floor_le (by positivity)))

end CMGold.BoxGrid
end
