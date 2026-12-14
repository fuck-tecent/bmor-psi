import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart1
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart2
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart5
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.CMPart6
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.ModePNT
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Primary
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7EmbBox

/-
Adapted from Conjectures.Goldbach.AgfHighdegShanksSevenMitsuiTpTernaryTheorem.BoxPNT
in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0).
-/

/-! Uniform 3D box Prime Number Theorem and Siegel-Walfisz estimates (`embBox_char_error`,
`subEmbBox_pnt_vm`, `subEmbBox_sw_nonprincipal`, `boxW_prime_asymp`, `rescaledBoxW_prime_upper`)
on `𝓞 K7` via 3D Lipschitz outer-trapezoid smoothing, radial shell Walsh-Fourier decomposition,
and `mode_pnt7`. -/

open NumberField Filter Finset CMGold
open scoped BigOperators Classical

noncomputable section

namespace Shanks7

/-! ### Part 1: Residue constant `κ7`, balanced totally-positive elements, and 3D trapezoid -/

/-- Inverse Dedekind zeta residue `κ7 = (Res_{s=1} ζ_{K7}(s))⁻¹`. -/
def κ7 : ℝ := (dedekindZeta_residue K7)⁻¹

lemma κ7_pos : 0 < κ7 := inv_pos.mpr (dedekindZeta_residue_pos K7)

/-- Main volume density of `boxW w`: `(κ7 / 7) * (2 / 10000)^3 * N(w)`. -/
def boxWMain (w : 𝓞 K7) : ℝ :=
  (κ7 / 7) * (2 / 10000 : ℝ) ^ 3 * (CMGold.nrm w : ℝ)

lemma boxWMain_pos {w : 𝓞 K7} (hw : ∀ v, 0 < realVal w v) : 0 < boxWMain w := by
  have hw_ne : w ≠ 0 := by
    intro h0; subst h0
    obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
    have := hw v0; simp at this
  have hn : (0 : ℝ) < (CMGold.nrm w : ℝ) := by exact_mod_cast (nrm_pos_iff w).2 hw_ne
  unfold boxWMain
  have hκ := κ7_pos
  positivity

/-- Archimedeanly balanced totally-positive element of `𝓞 K7` (produced by `normalize_totallyPos`). -/
def IsBalancedTP (w : 𝓞 K7) : Prop :=
  (∀ v : InfinitePlace K7, 0 < realVal w v) ∧
  (∀ v : InfinitePlace K7,
    cmin7 * (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)) ≤ realVal w v ∧
    realVal w v ≤ cmax7 * (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)))

private lemma abs_min_sub_min_le_max (x1 y1 x2 y2 : ℝ) :
    |min x1 y1 - min x2 y2| ≤ max |x1 - x2| |y1 - y2| := by
  rcases le_total x1 y1 with h1 | h1 <;> rcases le_total x2 y2 with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]
    exact le_max_left _ _
  · rw [min_eq_left h1, min_eq_right h2, abs_le]
    constructor <;> linarith [le_abs_self (x1 - x2), neg_abs_le (x1 - x2),
      le_abs_self (y1 - y2), neg_abs_le (y1 - y2),
      le_max_left |x1 - x2| |y1 - y2|, le_max_right |x1 - x2| |y1 - y2|]
  · rw [min_eq_right h1, min_eq_left h2, abs_le]
    constructor <;> linarith [le_abs_self (x1 - x2), neg_abs_le (x1 - x2),
      le_abs_self (y1 - y2), neg_abs_le (y1 - y2),
      le_max_left |x1 - x2| |y1 - y2|, le_max_right |x1 - x2| |y1 - y2|]
  · rw [min_eq_right h1, min_eq_right h2]
    exact le_max_right _ _

private lemma abs_max_sub_max_le_max (x1 y1 x2 y2 : ℝ) :
    |max x1 y1 - max x2 y2| ≤ max |x1 - x2| |y1 - y2| := by
  rcases le_total x1 y1 with h1 | h1 <;> rcases le_total x2 y2 with h2 | h2
  · rw [max_eq_right h1, max_eq_right h2]
    exact le_max_right _ _
  · rw [max_eq_right h1, max_eq_left h2, abs_le]
    constructor <;> linarith [le_abs_self (x1 - x2), neg_abs_le (x1 - x2),
      le_abs_self (y1 - y2), neg_abs_le (y1 - y2),
      le_max_left |x1 - x2| |y1 - y2|, le_max_right |x1 - x2| |y1 - y2|]
  · rw [max_eq_left h1, max_eq_right h2, abs_le]
    constructor <;> linarith [le_abs_self (x1 - x2), neg_abs_le (x1 - x2),
      le_abs_self (y1 - y2), neg_abs_le (y1 - y2),
      le_max_left |x1 - x2| |y1 - y2|, le_max_right |x1 - x2| |y1 - y2|]
  · rw [max_eq_left h1, max_eq_left h2]
    exact le_max_left _ _

/-- 1D outer trapezoid equal to `1` on `[a, b]`, `0` outside `(a - δ, b + δ)`, Lipschitz `1 / δ`. -/
private def trap1D (a b δ t : ℝ) : ℝ :=
  min 1 (max 0 (min ((t - (a - δ)) / δ) (((b + δ) - t) / δ)))

private lemma trap1D_bounds (a b δ t : ℝ) :
    0 ≤ trap1D a b δ t ∧ trap1D a b δ t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma trap1D_eq_one {a b δ t : ℝ} (hδ : 0 < δ) (ha : a ≤ t) (hb : t ≤ b) :
    trap1D a b δ t = 1 := by
  unfold trap1D
  have h1 : 1 ≤ (t - (a - δ)) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have h2 : 1 ≤ ((b + δ) - t) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hm : 1 ≤ min ((t - (a - δ)) / δ) (((b + δ) - t) / δ) := le_min h1 h2
  exact min_eq_left (hm.trans (le_max_right _ _))

private lemma trap1D_eq_zero_of_le {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a - δ) :
    trap1D a b δ t = 0 := by
  unfold trap1D
  have h1 : (t - (a - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have hm : min ((t - (a - δ)) / δ) (((b + δ) - t) / δ) ≤ 0 := (min_le_left _ _).trans h1
  rw [max_eq_left hm, min_eq_right zero_le_one]

private lemma trap1D_eq_zero_of_ge {a b δ t : ℝ} (hδ : 0 < δ) (ht : b + δ ≤ t) :
    trap1D a b δ t = 0 := by
  unfold trap1D
  have h2 : ((b + δ) - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  have hm : min ((t - (a - δ)) / δ) (((b + δ) - t) / δ) ≤ 0 := (min_le_right _ _).trans h2
  rw [max_eq_left hm, min_eq_right zero_le_one]

private lemma trap1D_support {a b δ t : ℝ} (hδ : 0 < δ) (hne : trap1D a b δ t ≠ 0) :
    a - δ < t ∧ t < b + δ := by
  refine ⟨lt_of_not_ge fun h => hne (trap1D_eq_zero_of_le hδ h),
    lt_of_not_ge fun h => hne (trap1D_eq_zero_of_ge hδ h)⟩

private lemma trap1D_lipschitz {a b δ : ℝ} (hδ : 0 < δ) (t1 t2 : ℝ) :
    |trap1D a b δ t1 - trap1D a b δ t2| ≤ (1 / δ) * |t1 - t2| := by
  unfold trap1D
  have hnn : 0 ≤ (1 / δ) * |t1 - t2| := by positivity
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le hnn ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  refine max_le hnn ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  have hL : |(t1 - (a - δ)) / δ - (t2 - (a - δ)) / δ| = (1 / δ) * |t1 - t2| := by
    rw [show (t1 - (a - δ)) / δ - (t2 - (a - δ)) / δ = (1 / δ) * (t1 - t2) by ring,
      abs_mul, abs_of_pos (one_div_pos.mpr hδ)]
  have hR : |((b + δ) - t1) / δ - ((b + δ) - t2) / δ| = (1 / δ) * |t1 - t2| := by
    rw [show ((b + δ) - t1) / δ - ((b + δ) - t2) / δ = (1 / δ) * (t2 - t1) by ring,
      abs_mul, abs_of_pos (one_div_pos.mpr hδ), abs_sub_comm]
  rw [hL, hR, max_self]

/-- 3D outer product trapezoid on `ArchR K7`. -/
private def boxTrap3D (α β : ArchR K7) (δ : ℝ) (z : ArchR K7) : ℂ :=
  ((∏ v : InfinitePlace K7, trap1D (α v) (β v) δ (z v) : ℝ) : ℂ)

private lemma boxTrap3D_real_bounds (α β : ArchR K7) (δ : ℝ) (z : ArchR K7) :
    0 ≤ (∏ v : InfinitePlace K7, trap1D (α v) (β v) δ (z v)) ∧
      (∏ v : InfinitePlace K7, trap1D (α v) (β v) δ (z v)) ≤ 1 :=
  ⟨Finset.prod_nonneg fun v _ => (trap1D_bounds (α v) (β v) δ (z v)).1,
    Finset.prod_le_one₀ (fun v _ => (trap1D_bounds (α v) (β v) δ (z v)).1)
      (fun v _ => (trap1D_bounds (α v) (β v) δ (z v)).2)⟩

private lemma norm_boxTrap3D (α β : ArchR K7) (δ : ℝ) (z : ArchR K7) :
    ‖boxTrap3D α β δ z‖ ≤ 1 := by
  rw [boxTrap3D, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (boxTrap3D_real_bounds α β δ z).1]
  exact (boxTrap3D_real_bounds α β δ z).2

private lemma boxTrap3D_eq_one {α β : ArchR K7} {δ : ℝ} (hδ : 0 < δ)
    {z : ArchR K7} (hz : ∀ v, α v ≤ z v ∧ z v ≤ β v) :
    boxTrap3D α β δ z = 1 := by
  unfold boxTrap3D
  suffices h : (∏ v : InfinitePlace K7, trap1D (α v) (β v) δ (z v)) = 1 by
    rw [h, Complex.ofReal_one]
  exact Finset.prod_eq_one fun v _ => trap1D_eq_one hδ (hz v).1 (hz v).2

private lemma boxTrap3D_support_coord {α β : ArchR K7} {δ : ℝ} (hδ : 0 < δ)
    {z : ArchR K7} (hne : boxTrap3D α β δ z ≠ 0) (v : InfinitePlace K7) :
    α v - δ < z v ∧ z v < β v + δ := by
  apply trap1D_support hδ
  intro h0
  apply hne
  unfold boxTrap3D
  rw [Finset.prod_eq_zero (Finset.mem_univ v) h0, Complex.ofReal_zero]

private lemma boxTrap3D_support_norm {α β : ArchR K7} {δ R : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hα : ∀ v, 4 ≤ α v) (hβ : ∀ v, β v ≤ R)
    {z : ArchR K7} (hne : boxTrap3D α β δ z ≠ 0) :
    ‖z‖ ≤ R + 1 := by
  have hR_nn : 0 ≤ R + 1 := by
    obtain ⟨v0⟩ := (inferInstance : Nonempty (InfinitePlace K7))
    linarith [hα v0, (boxTrap3D_support_coord hδ0 hne v0).1,
      (boxTrap3D_support_coord hδ0 hne v0).2, hβ v0]
  refine (pi_norm_le_iff_of_nonneg hR_nn).mpr fun v => ?_
  have hv := boxTrap3D_support_coord hδ0 hne v
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hα v, hδ1, hv.1, hR_nn], by linarith [hβ v, hδ1, hv.2]⟩

private lemma boxTrap3D_lipschitz (α β : ArchR K7) {P : ℕ} (hP : 1 ≤ P)
    (z w : ArchR K7) :
    ‖boxTrap3D α β (1 / (P : ℝ)) z - boxTrap3D α β (1 / (P : ℝ)) w‖ ≤
      3 * (P : ℝ) * ‖z - w‖ := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hδ : 0 < 1 / (P : ℝ) := one_div_pos.mpr hP_pos
  unfold boxTrap3D
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  let f : Fin 3 → ℝ := fun i => trap1D (α (placeOfFin i)) (β (placeOfFin i)) (1 / (P : ℝ)) (z (placeOfFin i))
  let g : Fin 3 → ℝ := fun i => trap1D (α (placeOfFin i)) (β (placeOfFin i)) (1 / (P : ℝ)) (w (placeOfFin i))
  have hpf : (∏ v : InfinitePlace K7, trap1D (α v) (β v) (1 / (P : ℝ)) (z v)) = ∏ i : Fin 3, f i :=
    (Fintype.prod_bijective placeOfFin placeOfFin_bijective _ _ fun _ => rfl).symm
  have hpg : (∏ v : InfinitePlace K7, trap1D (α v) (β v) (1 / (P : ℝ)) (w v)) = ∏ i : Fin 3, g i :=
    (Fintype.prod_bijective placeOfFin placeOfFin_bijective _ _ fun _ => rfl).symm
  rw [hpf, hpg, Fin.prod_univ_three, Fin.prod_univ_three]
  have hf_bd : ∀ i, 0 ≤ f i ∧ f i ≤ 1 := fun i => trap1D_bounds _ _ _ _
  have hg_bd : ∀ i, 0 ≤ g i ∧ g i ≤ 1 := fun i => trap1D_bounds _ _ _ _
  have hdiff : ∀ i : Fin 3, |f i - g i| ≤ (P : ℝ) * ‖z - w‖ := fun i => by
    have h1 := trap1D_lipschitz (a := α (placeOfFin i)) (b := β (placeOfFin i)) hδ
      (z (placeOfFin i)) (w (placeOfFin i))
    rw [one_div_one_div] at h1
    have h2 : |z (placeOfFin i) - w (placeOfFin i)| ≤ ‖z - w‖ := by
      rw [← Pi.sub_apply, ← Real.norm_eq_abs]
      exact norm_le_pi_norm (z - w) (placeOfFin i)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hP_pos.le)
  have htele : f 0 * f 1 * f 2 - g 0 * g 1 * g 2 =
      (f 0 - g 0) * (f 1 * f 2) + g 0 * (f 1 - g 1) * f 2 + (g 0 * g 1) * (f 2 - g 2) := by ring
  rw [htele]
  have ha := abs_add_le ((f 0 - g 0) * (f 1 * f 2) + g 0 * (f 1 - g 1) * f 2)
    ((g 0 * g 1) * (f 2 - g 2))
  have hb := abs_add_le ((f 0 - g 0) * (f 1 * f 2)) (g 0 * (f 1 - g 1) * f 2)
  have ht0 : |(f 0 - g 0) * (f 1 * f 2)| ≤ |f 0 - g 0| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hf_bd 1).1 (hf_bd 2).1)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_of_le_one_right (hf_bd 1).1 (hf_bd 2).2).trans (hf_bd 1).2)
  have ht1 : |g 0 * (f 1 - g 1) * f 2| ≤ |f 1 - g 1| := by
    rw [show g 0 * (f 1 - g 1) * f 2 = (f 1 - g 1) * (g 0 * f 2) by ring,
      abs_mul, abs_of_nonneg (mul_nonneg (hg_bd 0).1 (hf_bd 2).1)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_of_le_one_right (hg_bd 0).1 (hf_bd 2).2).trans (hg_bd 0).2)
  have ht2 : |(g 0 * g 1) * (f 2 - g 2)| ≤ |f 2 - g 2| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hg_bd 0).1 (hg_bd 1).1)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_right (hg_bd 0).1 (hg_bd 1).2).trans (hg_bd 0).2)
  linarith [hdiff 0, hdiff 1, hdiff 2]

/-! ### Part 2: Unit-orbit profile and radial shell Walsh-Fourier transfer from `mode_pnt7` -/

private def boxDirectionR (z : Arch K7) : ArchR K7 :=
  (archRadius z)⁻¹ • (fun v => (z v).re)

private def trapRaw (α β : ArchR K7) (P : ℕ) {d : 𝓞 K7} (χ : QChar d) (z : ArchR K7) : ℂ :=
  ∑' u : (𝓞 K7)ˣ, qCharEval χ (u : 𝓞 K7) * boxTrap3D α β (1 / (P : ℝ)) (embR' (u : 𝓞 K7) * z)

private def trapProfile (α β : ArchR K7) (P : ℕ) {d : 𝓞 K7} (χ : QChar d)
    (r : ℝ) (z : Arch K7) : ℂ :=
  trapRaw α β P χ (r • boxDirectionR z)

private lemma boxDirectionR_smul (z : Arch K7) {r : ℝ} (hr : 0 < r) :
    boxDirectionR (r • z) = boxDirectionR z := by
  funext v
  simp only [boxDirectionR, Pi.smul_apply, smul_eq_mul, archRadius_smul hr, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp

private lemma trapProfile_smul (α β : ArchR K7) (P : ℕ) {d : 𝓞 K7} (χ : QChar d)
    (r : ℝ) (x : ArchR K7) {t : ℝ} (ht : 0 < t) :
    trapProfile α β P χ r (t • ofRealArch x) = trapProfile α β P χ r (ofRealArch x) := by
  rw [trapProfile, trapProfile, boxDirectionR_smul _ ht]

private lemma boxDirectionR_unit_mul (u : (𝓞 K7)ˣ) (x : ArchR K7) :
    boxDirectionR (emb (u : 𝓞 K7) * ofRealArch x) =
      embR' (u : 𝓞 K7) * boxDirectionR (ofRealArch x) := by
  funext v
  simp only [boxDirectionR, archRadius_unit_mul_real, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  simp only [← ofRealArch_embR', ofRealArch_apply, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

private lemma trapProfile_unit (α β : ArchR K7) (P : ℕ) {d : 𝓞 K7} (χ : QChar d)
    (r : ℝ) (x : ArchR K7) (u : (𝓞 K7)ˣ) :
    qCharEval χ (u : 𝓞 K7) * trapProfile α β P χ r (emb (u : 𝓞 K7) * ofRealArch x) =
      trapProfile α β P χ r (ofRealArch x) := by
  have he : r • boxDirectionR (emb (u : 𝓞 K7) * ofRealArch x) =
      embR' (u : 𝓞 K7) * (r • boxDirectionR (ofRealArch x)) := by
    rw [boxDirectionR_unit_mul, mul_smul_comm]
  rw [trapProfile, trapProfile, he, trapRaw, trapRaw, ← tsum_mul_left]
  refine Eq.trans ?_ ((Equiv.mulRight u).tsum_eq (fun v =>
    qCharEval χ (v : 𝓞 K7) * boxTrap3D α β (1 / (P : ℝ))
      (embR' (v : 𝓞 K7) * (r • boxDirectionR (ofRealArch x)))))
  refine tsum_congr fun v => ?_
  rw [show (Equiv.mulRight u) v = v * u from rfl, Units.val_mul, qCharEval_mul, embR'_mul,
    mul_assoc (embR' (v : 𝓞 K7))]
  ring

private lemma trapRaw_finite {α β : ArchR K7} {R D : ℝ} (hD : 1 ≤ D)
    {P : ℕ} (hP : 1 ≤ P) (hα : ∀ v, 4 ≤ α v) (hβ : ∀ v, β v ≤ R)
    {d : 𝓞 K7} (χ : QChar d) {z : ArchR K7} (hz : ∀ v, 1 / D ≤ |z v|) :
    trapRaw α β P χ z =
      ∑ u ∈ (finite_bounded_units K7 ((R + 1) * D)).toFinset,
        qCharEval χ (u : 𝓞 K7) * boxTrap3D α β (1 / (P : ℝ)) (embR' (u : 𝓞 K7) * z) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hδ0 : 0 < 1 / (P : ℝ) := one_div_pos.mpr hP_pos
  have hδ1 : 1 / (P : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hP) hP_pos.le
  apply tsum_eq_sum
  intro u hu
  suffices he : boxTrap3D α β (1 / (P : ℝ)) (embR' (u : 𝓞 K7) * z) = 0 by rw [he, mul_zero]
  by_contra hn
  have hb := boxTrap3D_support_norm hδ0 hδ1 hα hβ hn
  apply hu
  rw [Set.Finite.mem_toFinset]
  intro v
  have hp := (norm_le_pi_norm _ v).trans hb
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul] at hp
  have hu_norm : ‖emb (u : 𝓞 K7) v‖ = |embR' (u : 𝓞 K7) v| := by
    rw [← ofRealArch_embR', ofRealArch_apply, Complex.norm_real, Real.norm_eq_abs]
  rw [hu_norm, ← div_le_iff₀ (zero_lt_one.trans_le hD), div_eq_mul_one_div]
  exact (mul_le_mul_of_nonneg_left (hz v) (abs_nonneg _)).trans hp

private lemma trapRaw_uniform (R : ℝ) (hR : 4 ≤ R) {D : ℝ} (hD : 1 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {α β : ArchR K7}, (∀ v, 4 ≤ α v) → (∀ v, β v ≤ R) →
      ∀ {P : ℕ}, 1 ≤ P → ∀ {d : 𝓞 K7}, d ≠ 0 → ∀ χ : QChar d,
      (∀ z : ArchR K7, (∀ v, 1 / D ≤ |z v|) → ‖trapRaw α β P χ z‖ ≤ B) ∧
      (∀ z w : ArchR K7, (∀ v, 1 / D ≤ |z v|) → (∀ v, 1 / D ≤ |w v|) →
        ‖trapRaw α β P χ z - trapRaw α β P χ w‖ ≤ B * (P : ℝ) * ‖z - w‖) := by
  let T := (R + 1) * D
  let U := (finite_bounded_units K7 T).toFinset
  let B := max 1 (max (U.card : ℝ) ((U.card : ℝ) * 3 * T))
  have hcard : (U.card : ℝ) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hlip : (U.card : ℝ) * 3 * T ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, le_max_left _ _, ?_⟩
  intro α β hα hβ P hP d hd χ
  have he : ∀ z : ArchR K7, (∀ v, 1 / D ≤ |z v|) →
      trapRaw α β P χ z = ∑ u ∈ U,
        qCharEval χ (u : 𝓞 K7) * boxTrap3D α β (1 / (P : ℝ)) (embR' (u : 𝓞 K7) * z) :=
    fun _ hz => trapRaw_finite hD hP hα hβ χ hz
  constructor
  · intro z hz
    rw [he z hz]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _u ∈ U, (1 : ℝ)) (Finset.sum_le_sum fun u _ => ?_) ?_
    · rw [norm_mul, norm_qCharEval_unit hd, one_mul]
      exact norm_boxTrap3D _ _ _ _
    · simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hcard
  · intro z w hz hw
    rw [he z hz, he w hw, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _u ∈ U, 3 * (P : ℝ) * (T * ‖z - w‖))
      (Finset.sum_le_sum fun u hu => ?_) ?_
    · have hT : 0 ≤ T := by unfold T; linarith [zero_lt_one.trans_le hD, mul_nonneg (by linarith : (0 : ℝ) ≤ R + 1) (zero_le_one.trans hD)]
      have hu' : ‖embR' (u : 𝓞 K7)‖ ≤ T := by
        rw [← norm_ofRealArch, ofRealArch_embR']
        exact (pi_norm_le_iff_of_nonneg hT).mpr ((Set.Finite.mem_toFinset _).mp hu)
      rw [← mul_sub, norm_mul, norm_qCharEval_unit hd, one_mul]
      refine (boxTrap3D_lipschitz α β hP _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← mul_sub]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hu' (norm_nonneg _))
    · rw [Finset.sum_const, nsmul_eq_mul]
      calc (U.card : ℝ) * (3 * (P : ℝ) * (T * ‖z - w‖))
          = ((U.card : ℝ) * 3 * T) * (P : ℝ) * ‖z - w‖ := by ring
        _ ≤ B * (P : ℝ) * ‖z - w‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hlip (by positivity)) (norm_nonneg _)

private lemma archRadius_archPointR (σ : InfinitePlace K7 → Bool)
    (s : Fin (NumberField.Units.rank K7) → ℝ) :
    archRadius (ofRealArch (archPointR σ s)) = 1 := by
  have hne : ∀ v, ofRealArch (archPointR σ s) v ≠ 0 :=
    fun v => ofRealArch_ne_zero_iff.mpr (archPointR_ne_zero σ s v)
  rw [archRadius, ite_eq_left hne]
  have hmean : meanLog (ofRealArch (archPointR σ s)) = 0 := by
    rw [meanLog]
    have hsum : ∑ v : InfinitePlace K7, Real.log ‖ofRealArch (archPointR σ s) v‖ = 0 := by
      have heq : ∀ v, Real.log ‖ofRealArch (archPointR σ s) v‖ = posLogLin s v := fun v => by
        rw [ofRealArch_apply, Complex.norm_real, Real.norm_eq_abs, abs_archPointR, Real.log_exp]
      simp_rw [heq]
      exact sum_posLogLin s
    rw [hsum, zero_div]
  rw [hmean, Real.exp_zero]

private lemma boxPointR_bounds :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ σ (s : Fin (NumberField.Units.rank K7) → ℝ), ‖s‖ ≤ 2 →
        ∀ v, 1 / C ≤ |archPointR σ s v|) ∧
      (∀ σ (s t : Fin (NumberField.Units.rank K7) → ℝ), ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
        ‖archPointR σ s - archPointR σ t‖ ≤ C * ‖s - t‖) := by
  let S := Metric.closedBall (0 : Fin (NumberField.Units.rank K7) → ℝ) 2
  have hc : IsCompact S := isCompact_closedBall _ _
  have hp : ∀ σ, ContDiff ℝ 1 (archPointR (K := K7) σ) := fun σ => by
    refine contDiff_pi.2 fun v => ?_
    unfold archPointR posLogLin
    fun_prop
  have hex : ∀ σ, ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ S, ∀ t ∈ S,
      ‖archPointR (K := K7) σ s - archPointR σ t‖ ≤ L * ‖s - t‖ := fun σ => by
    obtain ⟨L, hL⟩ := (hp σ).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) hc
    refine ⟨(L : ℝ), L.coe_nonneg, fun s hs t ht => ?_⟩
    simpa [dist_eq_norm] using hL.dist_le_mul s hs t ht
  choose Lf _ hLf using hex
  let Lmax : ℝ := Finset.univ.sup' Finset.univ_nonempty Lf
  have hinv : Continuous (fun s : Fin (NumberField.Units.rank K7) → ℝ =>
      fun v : InfinitePlace K7 => Real.exp (-posLogLin s v)) := by
    refine continuous_pi fun v => ?_
    unfold posLogLin
    fun_prop
  obtain ⟨T, hT⟩ := hc.exists_bound_of_continuousOn hinv.continuousOn
  let C := max 1 (max T Lmax)
  have hC : 1 ≤ C := le_max_left _ _
  have ht : T ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hl : Lmax ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hmem (s : Fin (NumberField.Units.rank K7) → ℝ) (hs : ‖s‖ ≤ 2) : s ∈ S := by
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using hs
  refine ⟨C, hC, ?_, ?_⟩
  · intro σ s hs v
    have h := (norm_le_pi_norm _ v).trans ((hT s (hmem s hs)).trans ht)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg] at h
    rw [abs_archPointR, one_div, inv_le_comm₀ (zero_lt_one.trans_le hC) (Real.exp_pos _)]
    exact h
  · intro σ s t hs ht'
    have hle : Lf σ ≤ C := (Finset.le_sup' Lf (Finset.mem_univ σ)).trans hl
    exact (hLf σ s (hmem s hs) t (hmem t ht')).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

private lemma boxGenR_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ I : Ideal (𝓞 K7), I ≠ 0 →
      ‖boxDirectionR (emb (gen I))‖ ≤ C ∧
      ∀ v, 1 / C ≤ |boxDirectionR (emb (gen I)) v| := by
  obtain ⟨C, hC, hb⟩ := gen_emb_bounds K7
  refine ⟨C, hC, ?_⟩
  intro I hI
  have hpos := archRadius_pos (emb_ne_zero (gen_ne_zero hI))
  have he (v : InfinitePlace K7) :
      |boxDirectionR (emb (gen I)) v| = ‖emb (gen I) v‖ / archRadius (emb (gen I)) := by
    rw [boxDirectionR, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos),
      div_eq_inv_mul]
    congr 1
    rw [← ofRealArch_embR', ofRealArch_apply, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · refine (pi_norm_le_iff_of_nonneg (zero_le_one.trans hC)).mpr fun v => ?_
    rw [Real.norm_eq_abs, he, div_le_iff₀ hpos, archRadius_emb_real, nrm_gen]
    exact (hb I v).2
  · intro v
    rw [he, le_div_iff₀ hpos, archRadius_emb_real, nrm_gen, one_div, inv_mul_eq_div]
    exact (hb I v).1

private lemma boxR_scaled_lower {z : ArchR K7} {D C : ℝ} (hc : 1 ≤ C) (hcd : C ≤ D)
    (hz : ∀ v, 1 / C ≤ |z v|) {r : ℝ} (hr : 1 ≤ r) :
    ∀ v, 1 / D ≤ |(r • z) v| := by
  intro v
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (zero_le_one.trans hr)]
  exact (div_le_div_of_nonneg_left zero_le_one (zero_lt_one.trans_le hc) hcd).trans
    ((hz v).trans (le_mul_of_one_le_left (abs_nonneg _) hr))

private lemma trapProfile_uniform (D_box : ℕ) (hD_box : 4 ≤ D_box) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {α β : ArchR K7},
      (∀ v, 4 ≤ α v) → (∀ v, β v ≤ (D_box : ℝ)) →
      ∀ {P : ℕ}, 1 ≤ P → ∀ {d : 𝓞 K7}, d ≠ 0 → ∀ χ : QChar d,
      ∀ r : ℝ, 1 ≤ r → r ≤ (D_box : ℝ) + 1 →
      (∀ σ (s : Fin (NumberField.Units.rank K7) → ℝ), ‖s‖ ≤ 2 →
        ‖trapProfile α β P χ r (ofRealArch (archPointR σ s))‖ ≤ C) ∧
      (∀ σ (s t : Fin (NumberField.Units.rank K7) → ℝ), ‖s‖ ≤ 2 → ‖t‖ ≤ 2 →
        ‖trapProfile α β P χ r (ofRealArch (archPointR σ s)) -
          trapProfile α β P χ r (ofRealArch (archPointR σ t))‖ ≤ C * (P : ℝ) * ‖s - t‖) ∧
      (∀ I : Ideal (𝓞 K7), I ≠ 0 → ∀ u : ℝ, 1 ≤ u →
        ‖trapProfile α β P χ u (emb (gen I)) - trapProfile α β P χ r (emb (gen I))‖ ≤
          C * (P : ℝ) * |u - r|) := by
  obtain ⟨A, hA, ha, hl⟩ := boxPointR_bounds
  obtain ⟨G, hG, hg⟩ := boxGenR_bounds
  let D := max A G
  have haD : A ≤ D := le_max_left _ _
  have hgD : G ≤ D := le_max_right _ _
  have hR4 : (4 : ℝ) ≤ (D_box : ℝ) := by exact_mod_cast hD_box
  have hR1 : (1 : ℝ) ≤ (D_box : ℝ) + 1 := by linarith
  obtain ⟨B, hB, hb⟩ := trapRaw_uniform (D_box : ℝ) hR4 (hA.trans haD)
  let C := B * ((D_box : ℝ) + 1) * D
  have hc : B ≤ C := (le_mul_of_one_le_right (zero_le_one.trans hB) hR1).trans
    (le_mul_of_one_le_right (by positivity) (hA.trans haD))
  refine ⟨C, hB.trans hc, ?_⟩
  intro α β hα hβ P hP d hd χ r hr hrR
  obtain ⟨hb1, hb2⟩ := hb hα hβ hP hd χ
  have he (σ) (s : Fin (NumberField.Units.rank K7) → ℝ) :
      trapProfile α β P χ r (ofRealArch (archPointR σ s)) =
        trapRaw α β P χ (r • archPointR σ s) := by
    rw [trapProfile, boxDirectionR, archRadius_archPointR, inv_one, one_smul]
    rfl
  have hlo (σ) (s : Fin (NumberField.Units.rank K7) → ℝ) (hs : ‖s‖ ≤ 2) :=
    boxR_scaled_lower hA haD (ha σ s hs) hr
  refine ⟨?_, ?_, ?_⟩
  · intro σ s hs
    rw [he]
    exact (hb1 _ (hlo σ s hs)).trans hc
  · intro σ s t hs ht
    rw [he, he]
    refine (hb2 _ _ (hlo σ s hs) (hlo σ t ht)).trans ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hr)]
    have hst := (hl σ s t hs ht).trans (mul_le_mul_of_nonneg_right haD (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul hrR hst (norm_nonneg _) (zero_le_one.trans hR1)) (by positivity)).trans_eq ?_
    unfold C; ring
  · intro I hI u hu
    obtain ⟨h1, h2⟩ := hg I hI
    rw [trapProfile, trapProfile]
    refine (hb2 _ _ (boxR_scaled_lower hG hgD h2 hu)
      (boxR_scaled_lower hG hgD h2 hr)).trans ?_
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hBG : B * ‖boxDirectionR (emb (gen I))‖ ≤ C :=
      mul_le_mul (le_mul_of_one_le_right (zero_le_one.trans hB) hR1)
        (h1.trans hgD) (norm_nonneg _) (by positivity)
    calc B * (P : ℝ) * (|u - r| * ‖boxDirectionR (emb (gen I))‖)
        = (B * ‖boxDirectionR (emb (gen I))‖) * (P : ℝ) * |u - r| := by ring
      _ ≤ C * (P : ℝ) * |u - r| := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hBG (by positivity)) (abs_nonneg _)

private def boxRadius7 (X : ℕ) (I : Ideal (𝓞 K7)) : ℝ :=
  (Ideal.absNorm I : ℝ) ^ (1 / (deg K7 : ℝ)) / X

private def embBoxOut (L U : InfinitePlace K7 → ℝ) (X : ℕ) (P : ℕ) : Finset (𝓞 K7) :=
  embBox (fun v => L v - (X : ℝ) / (P : ℝ)) (fun v => U v + (X : ℝ) / (P : ℝ))

private def trapTerm (L U : InfinitePlace K7 → ℝ) (X P : ℕ) (κ : ℝ) {d : 𝓞 K7}
    (χ : QChar d) (x : 𝓞 K7) : ℂ :=
  ((wt x : ℂ) * qCharEval χ x - if χ = 1 then (κ : ℂ) else 0) *
    boxTrap3D (fun v => L v / (X : ℝ)) (fun v => U v / (X : ℝ)) (1 / (P : ℝ))
      ((X : ℝ)⁻¹ • embR' x)

private lemma trapProfile_gen {X : ℕ} (_hX : 0 < X) (L U : InfinitePlace K7 → ℝ) (P : ℕ)
    {d : 𝓞 K7} (χ : QChar d) {I : Ideal (𝓞 K7)} (hI : I ≠ 0) :
    trapProfile (fun v => L v / (X : ℝ)) (fun v => U v / (X : ℝ)) P χ
        (boxRadius7 X I) (emb (gen I)) =
      ∑' u : (𝓞 K7)ˣ, qCharEval χ (u : 𝓞 K7) *
        boxTrap3D (fun v => L v / (X : ℝ)) (fun v => U v / (X : ℝ)) (1 / (P : ℝ))
          ((X : ℝ)⁻¹ • embR' (gen I * (u : 𝓞 K7))) := by
  have hr : boxRadius7 X I = archRadius (emb (gen I)) / X := by
    rw [boxRadius7, archRadius_emb_real, nrm_gen]
  have hn := (archRadius_pos (emb_ne_zero (gen_ne_zero hI))).ne'
  have he : boxRadius7 X I • boxDirectionR (emb (gen I)) = (X : ℝ)⁻¹ • embR' (gen I) := by
    rw [hr, boxDirectionR, smul_smul, div_eq_inv_mul, mul_assoc, mul_inv_cancel₀ hn, mul_one]
    rfl
  rw [trapProfile, he, trapRaw]
  refine tsum_congr fun u => ?_
  rw [embR'_mul, mul_comm (embR' (gen I)), mul_smul_comm]

private lemma trapTerm_eq_zero_of_notMem {L U : InfinitePlace K7 → ℝ} {X P : ℕ}
    (hX : 0 < X) (hP : 1 ≤ P) (κ : ℝ) {d : 𝓞 K7} (χ : QChar d) {x : 𝓞 K7}
    (hx : x ∉ embBoxOut L U X P) : trapTerm L U X P κ χ x = 0 := by
  unfold trapTerm
  suffices h0 : boxTrap3D (fun v => L v / (X : ℝ)) (fun v => U v / (X : ℝ)) (1 / (P : ℝ))
      ((X : ℝ)⁻¹ • embR' x) = 0 by
    rw [h0, mul_zero]
  by_contra hne
  apply hx
  rw [embBoxOut, mem_embBox]
  intro v
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hδ : 0 < 1 / (P : ℝ) := one_div_pos.mpr hP_pos
  obtain ⟨hlo, hhi⟩ := boxTrap3D_support_coord hδ hne v
  simp only [Pi.smul_apply, smul_eq_mul, ← realVal_eq_embR', inv_mul_eq_div] at hlo hhi
  have hlo' : L v / (X : ℝ) - 1 / (P : ℝ) = (L v - (X : ℝ) / (P : ℝ)) / (X : ℝ) := by
    field_simp [hX_pos.ne', hP_pos.ne']
  have hhi' : U v / (X : ℝ) + 1 / (P : ℝ) = (U v + (X : ℝ) / (P : ℝ)) / (X : ℝ) := by
    field_simp [hX_pos.ne', hP_pos.ne']
  rw [hlo', div_lt_div_iff_of_pos_right hX_pos] at hlo
  rw [hhi', div_lt_div_iff_of_pos_right hX_pos] at hhi
  exact ⟨hlo.le, hhi.le⟩

private lemma trapProfile_fiber {X P : ℕ} (hX : 0 < X) (hP : 1 ≤ P)
    (L U : InfinitePlace K7 → ℝ) (κ : ℝ)
    {d : 𝓞 K7} (χ : QChar d) {I : Ideal (𝓞 K7)} (hI : I ≠ 0) :
    boxCross7 κ χ I * trapProfile (fun v => L v / (X : ℝ)) (fun v => U v / (X : ℝ)) P χ
        (boxRadius7 X I) (emb (gen I)) =
      ∑ x ∈ (embBoxOut L U X P).filter (fun x => spanI x = I), trapTerm L U X P κ χ x := by
  let f (x : 𝓞 K7) := if spanI x = I then trapTerm L U X P κ χ x else 0
  let g (u : (𝓞 K7)ˣ) := gen I * (u : 𝓞 K7)
  have hg : Function.Injective g := fun u v he =>
    Units.ext (mul_left_cancel₀ (gen_ne_zero hI) he)
  have hs : Function.support f ⊆ Set.range g := by
    intro x hx
    have he : spanI x = I := by
      by_contra hne
      exact hx (ite_eq_right hne)
    obtain ⟨u, hu⟩ := spanI_eq_iff_exists_unit.mp he
    exact ⟨u, hu.symm⟩
  have hzero (x : 𝓞 K7) (hx : x ∉ embBoxOut L U X P) : f x = 0 := by
    simp [f, trapTerm_eq_zero_of_notMem hX hP κ χ hx]
  have hsum : ∑' x, f x = ∑ x ∈ embBoxOut L U X P, f x := tsum_eq_sum hzero
  rw [Finset.sum_filter, ← hsum, ← hg.tsum_eq hs, trapProfile_gen hX L U P χ hI,
    ← tsum_mul_left]
  refine tsum_congr fun u => ?_
  have he : spanI (g u) = I := spanI_eq_iff_exists_unit.mpr ⟨u, rfl⟩
  rw [show f (g u) = trapTerm L U X P κ χ (g u) from ite_eq_left he,
    trapTerm, wt, he, boxCross7]
  unfold g
  rw [qCharEval_mul]
  by_cases hχ : χ = 1
  · subst χ
    rw [ite_eq_left rfl, qCharEval_one_apply (d := d) (u : 𝓞 K7),
      ite_eq_left (qIsCoprime_unit d u)]
    ring
  · rw [ite_eq_right hχ]
    ring

private lemma trapSum_ideal_sum {X P : ℕ} (hX : 0 < X) (hP : 1 ≤ P)
    (L U : InfinitePlace K7 → ℝ) (κ : ℝ) {d : 𝓞 K7} (χ : QChar d)
    {S : Finset (Ideal (𝓞 K7))}
    (hm : ∀ x ∈ embBoxOut L U X P, spanI x ∈ S) (hs : ∀ I ∈ S, I ≠ 0) :
    ∑ x ∈ embBoxOut L U X P, trapTerm L U X P κ χ x =
      ∑ I ∈ S, boxCross7 κ χ I *
        trapProfile (fun v => L v / (X : ℝ)) (fun v => U v / (X : ℝ)) P χ
          (boxRadius7 X I) (emb (gen I)) := by
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  exact Finset.sum_congr rfl fun I hI => (trapProfile_fiber hX hP L U κ χ (hs I hI)).symm

private def edge7 (P i : ℕ) : ℝ := 1 + (i : ℝ) / P
private def cut7 (X P i : ℕ) : ℕ := ⌊(edge7 P i * X) ^ deg K7⌋₊
private def shell7 (X P i : ℕ) : Finset (Ideal (𝓞 K7)) :=
  idealBall K7 (cut7 X P (i + 1)) \ idealBall K7 (cut7 X P i)
private def shells7 (X P D : ℕ) : Finset (Ideal (𝓞 K7)) :=
  idealBall K7 (cut7 X P (D * P)) \ idealBall K7 (cut7 X P 0)

private lemma edge7_ge (P i : ℕ) : 1 ≤ edge7 P i :=
  le_add_of_nonneg_right (by positivity)

private lemma edge7_pos (P i : ℕ) : 0 < edge7 P i :=
  zero_lt_one.trans_le (edge7_ge P i)

private lemma edge7_mono (P : ℕ) : Monotone (edge7 P) := by
  intro i j hij; unfold edge7; gcongr

private lemma edge7_last {P : ℕ} (hP : 1 ≤ P) (D : ℕ) : edge7 P (D * P) = D + (1 : ℝ) := by
  have hn : (P : ℝ) ≠ 0 := by positivity
  simp [edge7, hn, add_comm]

private lemma edge7_le {P i D : ℕ} (hP : 1 ≤ P) (hi : i ≤ D * P) :
    edge7 P i ≤ D + (1 : ℝ) := by
  rw [← edge7_last hP D]; exact edge7_mono P hi

private lemma cut7_mono (X P : ℕ) : Monotone (cut7 X P) := by
  intro i j hij
  apply Nat.floor_mono
  have he := edge7_pos P i
  have hm := edge7_mono P hij
  gcongr

private lemma cut7_ge {X : ℕ} (hX : 1 ≤ X) (P i : ℕ) : X ≤ cut7 X P i := by
  apply Nat.le_floor
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  calc (X : ℝ)
      = (X : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (X : ℝ) ^ deg K7 := pow_le_pow_right₀ hx (deg_pos K7)
    _ ≤ (edge7 P i * X) ^ deg K7 := pow_le_pow_left₀ (by positivity)
        (le_mul_of_one_le_left (by positivity) (edge7_ge P i)) _

private lemma cut7_le {P i D : ℕ} (hP : 1 ≤ P) (X : ℕ) (hi : i ≤ D * P) :
    (cut7 X P i : ℝ) ≤ (D + 1 : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7 := by
  have he := edge7_pos P i
  have hm := edge7_le hP hi
  refine (Nat.floor_le (by positivity : 0 ≤ (edge7 P i * X) ^ deg K7)).trans ?_
  rw [mul_pow]; gcongr

private lemma ball7_mono {X Y : ℕ} (hle : X ≤ Y) : idealBall K7 X ⊆ idealBall K7 Y := by
  intro I hi
  obtain ⟨hI, h⟩ := mem_idealBall.mp hi
  exact mem_idealBall.mpr ⟨hI, h.trans hle⟩

private lemma shell7_sum {G : Type} [AddCommGroup G] (X P D : ℕ) (f : Ideal (𝓞 K7) → G) :
    (∑ I ∈ shells7 X P D, f I) = ∑ i ∈ Finset.range (D * P), ∑ I ∈ shell7 X P i, f I := by
  rw [shells7, Finset.sum_sdiff_eq_sub (ball7_mono (cut7_mono X P (Nat.zero_le _)))]
  refine (Finset.sum_range_sub (fun i => ∑ I ∈ idealBall K7 (cut7 X P i), f I) (D * P)).symm.trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    (Finset.sum_sdiff_eq_sub (ball7_mono (cut7_mono X P (Nat.le_succ i)))).symm

private lemma shell7_radius {X P i : ℕ} (hX : 0 < X) {I : Ideal (𝓞 K7)} (hI : I ∈ shell7 X P i) :
    I ≠ 0 ∧ edge7 P i ≤ boxRadius7 X I ∧ boxRadius7 X I ≤ edge7 P i + 1 / (P : ℝ) := by
  obtain ⟨hu, hl⟩ := Finset.mem_sdiff.mp hI
  obtain ⟨hn, hb⟩ := mem_idealBall.mp hu
  have hl' : cut7 X P i < Ideal.absNorm I :=
    lt_of_not_ge fun h => hl (mem_idealBall.mpr ⟨hn, h⟩)
  have he := edge7_pos P i
  have hs := edge7_pos P (i + 1)
  have hx : (0 : ℝ) < X := by positivity
  have heq : edge7 P i + 1 / (P : ℝ) = edge7 P (i + 1) := by
    simp [edge7, add_div, add_assoc]
  rw [heq, boxRadius7, one_div, le_div_iff₀ hx, div_le_iff₀ hx]
  refine ⟨hn, ?_, ?_⟩
  · have hlt : (edge7 P i * X) ^ deg K7 < (Ideal.absNorm I : ℝ) := Nat.lt_of_floor_lt hl'
    have h := Real.rpow_le_rpow (by positivity) hlt.le (by positivity : 0 ≤ (deg K7 : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) (deg_pos K7).ne'] at h
  · have hle : (Ideal.absNorm I : ℝ) ≤ (edge7 P (i + 1) * X) ^ deg K7 :=
      (Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))
    have h := Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ (deg K7 : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) (deg_pos K7).ne'] at h

private lemma embBoxOut_mem_shells7 {X P_lip P_sh D : ℕ} (hX : 0 < X)
    (hPlip : 1 ≤ P_lip) (hPsh : 1 ≤ P_sh)
    {L U : InfinitePlace K7 → ℝ}
    (hL : ∀ v, 4 * (X : ℝ) ≤ L v) (hU : ∀ v, U v ≤ (D : ℝ) * (X : ℝ))
    {x : 𝓞 K7} (hx : x ∈ embBoxOut L U X P_lip) : spanI x ∈ shells7 X P_sh D := by
  have hXp : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hPlp : (1 : ℝ) ≤ (P_lip : ℝ) := by exact_mod_cast hPlip
  have hdiv_le : (X : ℝ) / (P_lip : ℝ) ≤ (X : ℝ) := div_le_self hXp.le hPlp
  rw [embBoxOut, mem_embBox] at hx
  have hx_lo : ∀ v, 3 * (X : ℝ) ≤ realVal x v := fun v => by
    linarith [(hx v).1, hL v, hdiv_le]
  have hx_hi : ∀ v, realVal x v ≤ ((D : ℝ) + 1) * (X : ℝ) := fun v => by
    linarith [(hx v).2, hU v, hdiv_le]
  have hx_pos : ∀ v, 0 < realVal x v := fun v => by linarith [hx_lo v]
  have hel : (X : ℝ) ^ deg K7 < (nrm x : ℝ) := by
    rw [← prod_realVal_of_pos hx_pos]
    have h1 : (X : ℝ) ^ deg K7 < (3 * (X : ℝ)) ^ deg K7 :=
      pow_lt_pow_left₀ (by linarith) hXp.le (deg_pos K7).ne'
    have h2 : (3 * (X : ℝ)) ^ deg K7 ≤ ∏ v : InfinitePlace K7, realVal x v := by
      calc (3 * (X : ℝ)) ^ deg K7
          = ∏ _v : InfinitePlace K7, (3 * (X : ℝ)) := by
              rw [Finset.prod_const, Finset.card_univ, card_inf_eq_deg]
        _ ≤ ∏ v : InfinitePlace K7, realVal x v :=
              Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun v _ => hx_lo v)
    exact h1.trans_le h2
  have hn : spanI x ≠ 0 := by
    rw [Ne, spanI_eq_zero, ← nrm_eq_zero]
    exact Nat.ne_of_gt (by exact_mod_cast (lt_trans (by positivity) hel : (0 : ℝ) < nrm x))
  refine Finset.mem_sdiff.mpr ⟨mem_idealBall.mpr ⟨hn, ?_⟩, ?_⟩
  · rw [absNorm_spanI, cut7, edge7_last hPsh]
    apply Nat.le_floor
    rw [← prod_realVal_of_pos hx_pos, show (D + (1 : ℝ)) * (X : ℝ) = ((D : ℝ) + 1) * (X : ℝ) by ring]
    calc (∏ v : InfinitePlace K7, realVal x v)
        ≤ ∏ _v : InfinitePlace K7, (((D : ℝ) + 1) * (X : ℝ)) :=
            Finset.prod_le_prod₀ (fun v _ => (hx_pos v).le) (fun v _ => hx_hi v)
      _ = (((D : ℝ) + 1) * (X : ℝ)) ^ deg K7 := by
            rw [Finset.prod_const, Finset.card_univ, card_inf_eq_deg]
  · intro h
    have h' := (mem_idealBall.mp h).2
    rw [absNorm_spanI, cut7, show edge7 P_sh 0 = 1 by simp [edge7], one_mul] at h'
    exact hel.not_ge ((Nat.cast_le.mpr h').trans (Nat.floor_le (by positivity)))

private lemma cross7_bound {X P D : ℕ} (_ : 0 < X) (hl : 1 ≤ Real.log X) (hP : 1 ≤ P)
    (κ : ℝ) {d : 𝓞 K7} (hd : d ≠ 0) (χ : QChar d) {I : Ideal (𝓞 K7)}
    (hI : I ∈ shells7 X P D) :
    ‖boxCross7 κ χ I‖ ≤ (Real.log ((D + 1 : ℝ) ^ deg K7) + |κ| + deg K7) * Real.log X := by
  have hD : (1 : ℝ) ≤ (D + 1 : ℝ) ^ deg K7 :=
    one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg D))
  have hn := Real.log_nonneg hD
  obtain ⟨hI0, hN⟩ := mem_idealBall.mp (Finset.mem_sdiff.mp hI).1
  have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI0)
  have hb := Real.log_le_log (by positivity : 0 < (Ideal.absNorm I : ℝ))
    ((Nat.cast_le.mpr hN).trans (cut7_le hP X (le_refl (D * P))))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow (X : ℝ)] at hb
  have hv := vm_nonneg I
  have hif : ‖if χ = 1 then (κ : ℂ) else 0‖ ≤ |κ| := by split <;> simp
  refine (norm_sub_le _ _).trans (le_trans (add_le_add
    (show ‖(vm I : ℂ) * qCharEval χ (gen I)‖ ≤ vm I from ?_) hif) ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
    exact mul_le_of_le_one_right hv (norm_qCharEval_le_one hd _ _)
  · have hlog := le_mul_of_one_le_right (add_nonneg hn (abs_nonneg κ)) hl
    linarith only [hlog, (vm_le_log_absNorm I).trans hb]

private lemma total_cross7_bound (κ : ℝ) (D : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {X P : ℕ}, 0 < X → 1 ≤ Real.log X → 1 ≤ P →
    ∀ {d : 𝓞 K7}, d ≠ 0 → ∀ χ : QChar d,
    (∑ i ∈ Finset.range (D * P), ∑ I ∈ shell7 X P i, ‖boxCross7 κ χ I‖) ≤
      C * (X : ℝ) ^ deg K7 * Real.log X := by
  obtain ⟨G, _, hg⟩ := card_idealBall_le K7
  let S := (D + 1 : ℝ) ^ deg K7
  let B := Real.log S + |κ| + (deg K7 : ℝ)
  have hS : 1 ≤ S := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg D))
  have hB : 0 ≤ B := add_nonneg
    (add_nonneg (Real.log_nonneg hS) (abs_nonneg _)) (Nat.cast_nonneg _)
  refine ⟨G * S * B + 1, le_add_of_nonneg_left (by positivity), ?_⟩
  intro X P hX hl hP d hd χ
  have hcard : ((shells7 X P D).card : ℝ) ≤ G * (S * (X : ℝ) ^ deg K7) := by
    have h1 : shells7 X P D ⊆ idealBall K7 (cut7 X P (D * P)) := Finset.sdiff_subset
    exact (Nat.cast_le.mpr (Finset.card_le_card h1)).trans
      ((hg _).trans (mul_le_mul_of_nonneg_left (cut7_le hP X le_rfl) (by positivity)))
  rw [← shell7_sum X P D (fun I => ‖boxCross7 κ χ I‖)]
  calc (∑ I ∈ shells7 X P D, ‖boxCross7 κ χ I‖)
      ≤ ∑ _I ∈ shells7 X P D, B * Real.log X :=
        Finset.sum_le_sum fun _ hI => cross7_bound hX hl hP κ hd χ hI
    _ = ((shells7 X P D).card : ℝ) * (B * Real.log X) := by simp
    _ ≤ G * (S * (X : ℝ) ^ deg K7) * (B * Real.log X) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = G * S * B * (X : ℝ) ^ deg K7 * Real.log X := by ring
    _ ≤ (G * S * B + 1) * (X : ℝ) ^ deg K7 * Real.log X := by
        gcongr; exact le_add_of_nonneg_right zero_le_one

private lemma shell_approx_trap (D_box : ℕ) (hD_box : 4 ≤ D_box) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {X P_sh P_lip : ℕ}, 0 < X → 1 ≤ P_sh → 1 ≤ P_lip →
      ∀ {α β : ArchR K7}, (∀ v, 4 ≤ α v) → (∀ v, β v ≤ (D_box : ℝ)) →
      ∀ {d : 𝓞 K7}, d ≠ 0 → ∀ χ : QChar d, ∀ i : ℕ, i < D_box * P_sh →
      ∃ c : RIdx K7 → ℂ, (∀ me, ‖c me‖ ≤ A) ∧ (∀ me, ¬ ModeCompatR χ me → c me = 0) ∧
        ∀ I ∈ shell7 X P_sh i,
          ‖trapProfile α β P_lip χ (boxRadius7 X I) (emb (gen I)) -
            ∑ me ∈ freqBox (Fin (NumberField.Units.rank K7)) (P_sh ^ 2) ×ˢ
              (Finset.univ : Finset (InfinitePlace K7 → Bool)),
              c me * modeR χ me (emb (gen I))‖ ≤ A * (P_lip : ℝ) / P_sh := by
  obtain ⟨C, hC, hc⟩ := trapProfile_uniform D_box hD_box
  obtain ⟨B, hB, hb⟩ := exists_modeR_approx K7
  have ha : C ≤ C + 2 * B * C := le_add_of_nonneg_right (by positivity)
  refine ⟨C + 2 * B * C, hC.trans ha, ?_⟩
  intro X P_sh P_lip hX hPsh hPlip α β hα hβ d hd χ i hi
  obtain ⟨hs, ht, hr⟩ := hc hα hβ hPlip hd χ (edge7 P_sh i) (edge7_ge P_sh i) (edge7_le hPsh hi.le)
  obtain ⟨c, hcc, hcm, hcf⟩ := hb hd χ (trapProfile α β P_lip χ (edge7 P_sh i))
    C (C * (P_lip : ℝ)) (by positivity) (by positivity) hs
    (fun x _ _ hu => trapProfile_smul _ _ _ _ _ x hu)
    (fun x _ u => trapProfile_unit _ _ _ _ _ x u) ht (P_sh ^ 2) (Nat.one_le_pow _ _ hPsh)
  refine ⟨c, fun me => (hcc me).trans ha, hcm, ?_⟩
  intro I hI
  obtain ⟨hne, hl, hu⟩ := shell7_radius hX hI
  have hp : |boxRadius7 X I - edge7 P_sh i| ≤ 1 / (P_sh : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith only [hu]
  have hf := hcf (embR' (gen I)) (embR'_ne_zero (gen_ne_zero hne))
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg P_sh), ofRealArch_embR', ← Finset.sum_product'] at hf
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (trapProfile α β P_lip χ (edge7 P_sh i) (emb (gen I))) _).trans ?_
  refine (add_le_add ((hr I hne _ ((edge7_ge P_sh i).trans hl)).trans
    (mul_le_mul_of_nonneg_left hp (by positivity))) hf).trans ?_
  have hpl : C ≤ C * (P_lip : ℝ) := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hPlip)
  calc C * (P_lip : ℝ) * (1 / (P_sh : ℝ)) + B * (C * (P_lip : ℝ) + C) / (P_sh : ℝ)
      ≤ C * (P_lip : ℝ) * (1 / (P_sh : ℝ)) + B * (C * (P_lip : ℝ) + C * (P_lip : ℝ)) / (P_sh : ℝ) := by
        gcongr
    _ = (C + 2 * B * C) * (P_lip : ℝ) / (P_sh : ℝ) := by ring

private lemma poly_bound7 {ι μ : Type} (T : Finset ι) (U : Finset μ) (g f : ι → ℂ)
    (a : μ → ℂ) (w : μ → ι → ℂ) {E H : ℝ}
    (hf : ∀ I ∈ T, ‖f I - ∑ m ∈ U, a m * w m I‖ ≤ E)
    (hw : ∀ m ∈ U, ‖a m * ∑ I ∈ T, g I * w m I‖ ≤ H) :
    ‖∑ I ∈ T, g I * f I‖ ≤ (∑ I ∈ T, ‖g I‖) * E + (U.card : ℝ) * H := by
  refine (norm_le_norm_sub_add _ (∑ I ∈ T, g I * ∑ m ∈ U, a m * w m I)).trans ?_
  refine (add_le_add ?_ ?_)
  · rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    apply norm_sum_le_of_le
    intro I hI
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hf I hI) (norm_nonneg _)
  · have he : (∑ I ∈ T, g I * ∑ m ∈ U, a m * w m I) =
        ∑ m ∈ U, a m * ∑ I ∈ T, g I * w m I := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [he]
    exact (norm_sum_le_of_le U (n := fun _ => H) hw).trans (by simp)

private lemma freq_le7 {ι : Type} [Fintype ι] {M : ℕ} {m : ι → ℤ} (hm : m ∈ freqBox ι M) :
    ‖fun i => (m i : ℝ)‖ ≤ M := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have h : |m i| ≤ (M : ℤ) := abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hm i))
  exact_mod_cast h

private lemma mode_shell7 {X P D B k : ℕ} (hX : 2 ≤ X) (hl : 1 ≤ Real.log X) (hP : 1 ≤ P)
    {C : ℝ} (hC : 0 < C) (κ : ℝ) {d : 𝓞 K7} (hn : nrm d ≤ P) (χ : QChar d)
    {me : RIdx K7} (hm : me.1 ∈ freqBox (Fin (NumberField.Units.rank K7)) (P ^ 2))
    (he : ∀ N : ℕ, 2 ≤ N → ‖∑ I ∈ idealBall K7 N, boxCross7 κ χ I * modeR χ me (emb (gen I))‖ ≤
      C * ((nrm d : ℝ) + ‖fun i => (me.1 i : ℝ)‖ + 2) ^ k * N / Real.log N ^ B)
    {i : ℕ} (hi : i < D * P) :
    ‖∑ I ∈ shell7 X P i, boxCross7 κ χ I * modeR χ me (emb (gen I))‖ ≤
      2 * (C * (4 * (P : ℝ) ^ 2) ^ k * ((D + 1 : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7) / Real.log X ^ B) := by
  have hc : (nrm d : ℝ) + ‖fun i => (me.1 i : ℝ)‖ + 2 ≤ 4 * (P : ℝ) ^ 2 := by
    have h1 : (nrm d : ℝ) ≤ P := by exact_mod_cast hn
    have h2 := freq_le7 hm
    rw [Nat.cast_pow] at h2
    have hp : (1 : ℝ) ≤ P := by exact_mod_cast hP
    nlinarith only [h1, h2, hp, sq_nonneg ((P : ℝ) - 1)]
  have hend (j : ℕ) (hj : j ≤ D * P) :
      ‖∑ I ∈ idealBall K7 (cut7 X P j), boxCross7 κ χ I * modeR χ me (emb (gen I))‖ ≤
      C * (4 * (P : ℝ) ^ 2) ^ k * ((D + 1 : ℝ) ^ deg K7 * (X : ℝ) ^ deg K7) / Real.log X ^ B := by
    have hge := cut7_ge (show 1 ≤ X by omega) P j
    have hu := cut7_le hP X hj
    have hlo := Real.log_le_log (by positivity : 0 < (X : ℝ)) (Nat.cast_le.mpr hge)
    refine (he _ (hX.trans hge)).trans ?_
    exact div_le_div₀ (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) hC.le)
        hu (by positivity) (by positivity)) (by positivity)
      (pow_le_pow_left₀ (by positivity) hlo _)
  rw [shell7, Finset.sum_sdiff_eq_sub (ball7_mono (cut7_mono X P (Nat.le_succ i))), two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hend _ hi) (hend _ hi.le))

private lemma combine7 {Y L Z P A G D C R E : ℝ} (t k B : ℕ)
    (hY : 0 ≤ Y) (hL : 0 ≤ L) (hZ : 0 ≤ Z) (hP : 1 ≤ P)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hC : 0 ≤ C) (hR : 0 ≤ R) (hE : 0 ≤ E) :
    G * Y * L * (A * Z / P) +
      D * P * ((2 * P ^ 2 + 1) ^ t * E * (A * (2 * (C * (4 * P ^ 2) ^ k * (R * Y) / L ^ B)))) ≤
    max (G * A) (D * 3 ^ t * E * A * 2 * C * 4 ^ k * R) * Y *
      (Z * L / P + P ^ (1 + 2 * t + 2 * k) / L ^ B) := by
  have h : 2 * P ^ 2 + 1 ≤ 3 * P ^ 2 := by nlinarith only [hP, sq_nonneg (P - 1)]
  calc G * Y * L * (A * Z / P) +
        D * P * ((2 * P ^ 2 + 1) ^ t * E * (A * (2 * (C * (4 * P ^ 2) ^ k * (R * Y) / L ^ B))))
      ≤ G * Y * L * (A * Z / P) +
        D * P * ((3 * P ^ 2) ^ t * E * (A * (2 * (C * (4 * P ^ 2) ^ k * (R * Y) / L ^ B)))) := by
        gcongr
    _ = G * A * Y * (Z * L / P) +
        D * 3 ^ t * E * A * 2 * C * 4 ^ k * R * Y * (P ^ (1 + 2 * t + 2 * k) / L ^ B) := by
        rw [mul_pow 3, mul_pow 4, pow_add, pow_add, pow_mul, pow_mul]; ring
    _ ≤ max (G * A) (D * 3 ^ t * E * A * 2 * C * 4 ^ k * R) * Y *
        (Z * L / P + P ^ (1 + 2 * t + 2 * k) / L ^ B) := by
        rw [mul_add]
        exact (add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hY) (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hY) (by positivity)))

private lemma trap_character_bound {κ : ℝ} (hm : ModeEstimateR7 κ) (D_box : ℕ) (hD_box : 4 ≤ D_box) :
    ∃ T : ℕ, ∀ B : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ {X P_sh P_lip : ℕ}, 2 ≤ X → 1 ≤ Real.log X → 1 ≤ P_sh → 1 ≤ P_lip →
      ∀ {L U : InfinitePlace K7 → ℝ},
      (∀ v, 4 * (X : ℝ) ≤ L v) → (∀ v, U v ≤ (D_box : ℝ) * (X : ℝ)) →
      ∀ {d : 𝓞 K7}, d ≠ 0 → nrm d ≤ P_sh → ∀ χ : QChar d,
      ‖∑ x ∈ embBoxOut L U X P_lip, trapTerm L U X P_lip κ χ x‖ ≤
        C * (X : ℝ) ^ deg K7 *
          ((P_lip : ℝ) * Real.log X / P_sh + (P_sh : ℝ) ^ T / Real.log X ^ B) := by
  obtain ⟨A, hA, ha'⟩ := shell_approx_trap D_box hD_box
  obtain ⟨G, hG, hg⟩ := total_cross7_bound κ D_box
  obtain ⟨k, hk⟩ := hm
  let t := NumberField.Units.rank K7
  let Ec : ℝ := (Fintype.card (InfinitePlace K7 → Bool) : ℝ)
  refine ⟨1 + 2 * t + 2 * k, ?_⟩
  intro B
  obtain ⟨C, hC, he⟩ := hk B
  let R := (D_box + 1 : ℝ) ^ deg K7
  refine ⟨max (G * A) ((D_box : ℝ) * 3 ^ t * Ec * A * 2 * C * 4 ^ k * R),
    (one_le_mul_of_one_le_of_one_le hG hA).trans (le_max_left _ _), ?_⟩
  intro X P_sh P_lip hX hl hPsh hPlip L U hL hU d hd hn χ
  have hX' : 0 < X := by omega
  have hXp : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX'
  have hp : (1 : ℝ) ≤ P_sh := by exact_mod_cast hPsh
  have hα : ∀ v, 4 ≤ L v / (X : ℝ) := fun v => (le_div_iff₀ hXp).mpr (hL v)
  have hβ : ∀ v, U v / (X : ℝ) ≤ (D_box : ℝ) := fun v => (div_le_iff₀ hXp).mpr (hU v)
  let E := A * (P_lip : ℝ) / P_sh
  let H := 2 * (C * (4 * (P_sh : ℝ) ^ 2) ^ k * (R * (X : ℝ) ^ deg K7) / Real.log X ^ B)
  let Uf := freqBox (Fin (NumberField.Units.rank K7)) (P_sh ^ 2) ×ˢ
    (Finset.univ : Finset (InfinitePlace K7 → Bool))
  have hR : 0 ≤ R := by unfold R; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hEc : 0 ≤ Ec := Nat.cast_nonneg _
  rw [trapSum_ideal_sum hX' hPlip L U κ χ
      (fun _ hx => embBoxOut_mem_shells7 hX' hPlip hPsh hL hU hx)
      (fun _ hI => (mem_idealBall.mp (Finset.mem_sdiff.mp hI).1).1), shell7_sum]
  calc ‖∑ i ∈ Finset.range (D_box * P_sh), ∑ I ∈ shell7 X P_sh i,
        boxCross7 κ χ I * trapProfile (fun v => L v / (X : ℝ)) (fun v => U v / (X : ℝ)) P_lip χ
          (boxRadius7 X I) (emb (gen I))‖
      ≤ ∑ i ∈ Finset.range (D_box * P_sh),
        ((∑ I ∈ shell7 X P_sh i, ‖boxCross7 κ χ I‖) * E + (Uf.card : ℝ) * (A * H)) := by
        apply norm_sum_le_of_le
        intro i hi
        have hi' := Finset.mem_range.mp hi
        obtain ⟨c, hc1, hc2, hcf⟩ := ha' hX' hPsh hPlip hα hβ hd χ i hi'
        refine poly_bound7 _ Uf (boxCross7 κ χ)
          (fun I => trapProfile (fun v => L v / (X : ℝ)) (fun v => U v / (X : ℝ)) P_lip χ
            (boxRadius7 X I) (emb (gen I))) c
          (fun me I => modeR χ me (emb (gen I))) hcf ?_
        intro me hmem
        by_cases hmc : ModeCompatR χ me
        · rw [norm_mul]
          exact mul_le_mul (hc1 _)
            (mode_shell7 hX hl hPsh hC κ hn χ (Finset.mem_product.mp hmem).1 (he hd χ me hmc) hi')
            (norm_nonneg _) (by positivity)
        · rw [hc2 me hmc, zero_mul, norm_zero]
          positivity
    _ = (∑ i ∈ Finset.range (D_box * P_sh), ∑ I ∈ shell7 X P_sh i, ‖boxCross7 κ χ I‖) * E +
        (D_box : ℝ) * P_sh * ((2 * (P_sh : ℝ) ^ 2 + 1) ^ t * Ec * (A * H)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        simp only [Uf, Finset.card_product, card_freqBox, Fintype.card_fin, Finset.card_univ,
          Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, t, Ec]
    _ ≤ G * (X : ℝ) ^ deg K7 * Real.log X * E +
        (D_box : ℝ) * P_sh * ((2 * (P_sh : ℝ) ^ 2 + 1) ^ t * Ec * (A * H)) :=
        (add_le_add_left (mul_le_mul_of_nonneg_right (hg hX' hl hPsh hd χ) hE) _)
    _ ≤ _ := combine7 t k B (by positivity) (by positivity) (by positivity) hp
        (by positivity) (by positivity) hC.le hR hEc

/-! ### Part 3: Sharp `embBox` and `subEmbBox` character, PNT, and Siegel-Walfisz bounds -/

set_option maxHeartbeats 400000 in
private lemma sharp_sub_trap_bound {L U : InfinitePlace K7 → ℝ} {S : ℝ} {X P_lip : ℕ}
    (hS : 2 ≤ S) (hX : 1 ≤ X) (hXS : (X : ℝ) ≤ S) (hPlip : 1 ≤ P_lip)
    {c_hi : ℝ} (hc_hi : 1 ≤ c_hi)
    (hLU : ∀ v, 0 < L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S)
    {d : 𝓞 K7} (hd : d ≠ 0) (χ : QChar d) :
    ‖(∑ x ∈ embBox L U, ((wt x : ℂ) * qCharEval χ x - if χ = 1 then (κ7 : ℂ) else 0)) -
      (∑ x ∈ embBoxOut L U X P_lip, trapTerm L U X P_lip κ7 χ x)‖ ≤
      (20000 * c_hi ^ 3 * (4 + 3 * Real.log c_hi + |κ7|)) *
        (S ^ 3 * Real.log S / (P_lip : ℝ) + S ^ 2 * Real.log S) := by
  have hXp : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hPlp : (1 : ℝ) ≤ (P_lip : ℝ) := by exact_mod_cast hPlip
  have hPlp_pos : (0 : ℝ) < (P_lip : ℝ) := by positivity
  have hδ : 0 < 1 / (P_lip : ℝ) := one_div_pos.mpr hPlp_pos
  have hdiv_nn : 0 ≤ (X : ℝ) / (P_lip : ℝ) := by positivity
  have hdiv_le_S : (X : ℝ) / (P_lip : ℝ) ≤ S := (div_le_self hXp.le hPlp).trans hXS
  have hS_le_cS : S ≤ c_hi * S := le_mul_of_one_le_left (by positivity) hc_hi
  have hlogS_pos : 0 < Real.log S :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le (Real.log_le_log (by norm_num) hS)
  have hlogS_ge : (1 / 2 : ℝ) ≤ Real.log S := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact h2.trans (Real.log_le_log (by norm_num) hS)
  have hsub_box : embBox L U ⊆ embBoxOut L U X P_lip :=
    embBox_subset_of_le (fun v => by linarith) (fun v => by linarith)
  have hon_in : ∀ x ∈ embBox L U,
      trapTerm L U X P_lip κ7 χ x =
        ((wt x : ℂ) * qCharEval χ x - if χ = 1 then (κ7 : ℂ) else 0) := by
    intro x hx
    rw [mem_embBox] at hx
    unfold trapTerm
    have hone : boxTrap3D (fun v => L v / (X : ℝ)) (fun v => U v / (X : ℝ)) (1 / (P_lip : ℝ))
        ((X : ℝ)⁻¹ • embR' x) = 1 := by
      refine boxTrap3D_eq_one hδ fun v => ?_
      simp only [Pi.smul_apply, smul_eq_mul, ← realVal_eq_embR', inv_mul_eq_div]
      exact ⟨div_le_div_of_nonneg_right (hx v).1 hXp.le,
        div_le_div_of_nonneg_right (hx v).2 hXp.le⟩
    rw [hone, mul_one]
  have hdiff_eq :
      (∑ x ∈ embBox L U, ((wt x : ℂ) * qCharEval χ x - if χ = 1 then (κ7 : ℂ) else 0)) -
        (∑ x ∈ embBoxOut L U X P_lip, trapTerm L U X P_lip κ7 χ x) =
      -(∑ x ∈ embBoxOut L U X P_lip \ embBox L U, trapTerm L U X P_lip κ7 χ x) := by
    rw [← Finset.sum_sdiff hsub_box, Finset.sum_congr rfl hon_in]
    ring
  rw [hdiff_eq, norm_neg]
  -- Pointwise bound on trapTerm inside embBoxOut
  have hterm_le : ∀ x ∈ embBoxOut L U X P_lip,
      ‖trapTerm L U X P_lip κ7 χ x‖ ≤ (12 + 6 * Real.log c_hi + 2 * |κ7|) * Real.log S := by
    intro x hx
    unfold trapTerm
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_boxTrap3D _ _ _ _)).trans ?_
    have hif : ‖if χ = 1 then (κ7 : ℂ) else 0‖ ≤ |κ7| := by split <;> simp
    have hwt : ‖(wt x : ℂ) * qCharEval χ x‖ ≤ (12 + 6 * Real.log c_hi) * Real.log S := by
      by_cases hx0 : x = 0
      · subst hx0
        have hw0 : wt (0 : 𝓞 K7) = 0 := by
          rw [wt, spanI_eq_zero.mpr rfl, vm_zero]
        rw [hw0, Complex.ofReal_zero, zero_mul, norm_zero]
        have : 0 ≤ Real.log c_hi := Real.log_nonneg hc_hi
        positivity
      · have hwt_nn : 0 ≤ wt x := vm_nonneg _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwt_nn]
        refine (mul_le_of_le_one_right hwt_nn (norm_qCharEval_le_one hd χ x)).trans ?_
        have h1 : wt x ≤ Real.log (nrm x : ℝ) := by
          unfold wt; exact (vm_le_log_absNorm _).trans_eq (by rw [absNorm_spanI])
        have hn_pos : (0 : ℝ) < (nrm x : ℝ) := by exact_mod_cast (nrm_pos_iff x).2 hx0
        have hn_hi : (nrm x : ℝ) ≤ (2 * c_hi * S) ^ 3 := by
          rw [← prod_abs_realVal]
          calc (∏ v : InfinitePlace K7, |realVal x v|)
              ≤ ∏ _v : InfinitePlace K7, (2 * c_hi * S) := by
                refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun v _ => ?_
                have hxv := (mem_embBox.1 hx) v
                have hlv := hLU v
                have hcS_pos : 0 < c_hi * S := by positivity
                rw [abs_le]
                exact ⟨by linarith only [hxv.1, hlv.1, hdiv_le_S, hS_le_cS, hcS_pos],
                  by linarith only [hxv.2, hlv.2.2, hdiv_le_S, hS_le_cS]⟩
            _ = (2 * c_hi * S) ^ 3 := by
                rw [Finset.prod_const, Finset.card_univ, card_inf_eq_deg, deg_K7]
        have hlog_n : Real.log (nrm x : ℝ) ≤ 3 * (Real.log 2 + Real.log c_hi + Real.log S) := by
          refine (Real.log_le_log hn_pos hn_hi).trans_eq ?_
          rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by norm_num) (by positivity)]
          ring
        have hlog2_le : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
        have hlogc_nn : 0 ≤ Real.log c_hi := Real.log_nonneg hc_hi
        nlinarith only [h1, hlog_n, hlog2_le, hlogc_nn, hlogS_ge]
    refine (norm_sub_le _ _).trans ((add_le_add hwt hif).trans ?_)
    nlinarith only [abs_nonneg κ7, hlogS_ge]
  -- Cardinality bound on embBoxOut \ embBox
  have hS_out : 0 ≤ 3 * c_hi * S := by positivity
  have hLU_in : ∀ v, L v ≤ U v ∧ U v - L v ≤ c_hi * S := fun v =>
    ⟨(hLU v).2.1, by linarith only [(hLU v).1, (hLU v).2.2]⟩
  have hLU_out : ∀ v, (L v - (X : ℝ) / (P_lip : ℝ)) ≤ (U v + (X : ℝ) / (P_lip : ℝ)) ∧
      (U v + (X : ℝ) / (P_lip : ℝ)) - (L v - (X : ℝ) / (P_lip : ℝ)) ≤ 3 * c_hi * S := fun v =>
    ⟨by linarith only [(hLU v).2.1, hdiv_nn],
      by linarith only [(hLU v).1, (hLU v).2.2, hdiv_le_S, hS_le_cS]⟩
  have hcard_in := (abs_le.1 (card_embBox_approx (by positivity) hLU_in)).1
  have hcard_out := (abs_le.1 (card_embBox_approx hS_out hLU_out)).2
  have hcard_sdiff : (((embBoxOut L U X P_lip \ embBox L U).card : ℕ) : ℝ) =
      ((embBoxOut L U X P_lip).card : ℝ) - ((embBox L U).card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_box,
      Nat.cast_sub (Finset.card_le_card hsub_box)]
  have hvol_diff :
      (∏ v : InfinitePlace K7, ((U v + (X : ℝ) / (P_lip : ℝ)) - (L v - (X : ℝ) / (P_lip : ℝ)))) -
        (∏ v : InfinitePlace K7, (U v - L v)) ≤
      42 * c_hi ^ 2 * S ^ 3 / (P_lip : ℝ) := by
    let d_in : Fin 3 → ℝ := fun i => U (placeOfFin i) - L (placeOfFin i)
    set δx : ℝ := 2 * ((X : ℝ) / (P_lip : ℝ))
    have hδx_nn : 0 ≤ δx := by positivity
    have hδx_le : δx ≤ 2 * S / (P_lip : ℝ) := by
      dsimp [δx]; rw [mul_div_assoc]; gcongr
    have hδx_le2 : δx ≤ 2 * c_hi * S := by
      have hds : 2 * S / (P_lip : ℝ) ≤ 2 * S := div_le_self (by positivity) hPlp
      linarith only [hδx_le, hds, hS_le_cS]
    have hp1 : (∏ v : InfinitePlace K7, ((U v + (X : ℝ) / (P_lip : ℝ)) - (L v - (X : ℝ) / (P_lip : ℝ)))) =
        ∏ i : Fin 3, (d_in i + δx) := by
      refine (Fintype.prod_bijective placeOfFin placeOfFin_bijective _ _ fun i => ?_).symm
      dsimp [d_in, δx]; ring
    have hp2 : (∏ v : InfinitePlace K7, (U v - L v)) = ∏ i : Fin 3, d_in i :=
      (Fintype.prod_bijective placeOfFin placeOfFin_bijective _ _ fun _ => rfl).symm
    rw [hp1, hp2, Fin.prod_univ_three, Fin.prod_univ_three]
    have hd0 : 0 ≤ d_in 0 ∧ d_in 0 ≤ c_hi * S := ⟨sub_nonneg.mpr (hLU_in _).1, (hLU_in _).2⟩
    have hd1 : 0 ≤ d_in 1 ∧ d_in 1 ≤ c_hi * S := ⟨sub_nonneg.mpr (hLU_in _).1, (hLU_in _).2⟩
    have hd2 : 0 ≤ d_in 2 ∧ d_in 2 ≤ c_hi * S := ⟨sub_nonneg.mpr (hLU_in _).1, (hLU_in _).2⟩
    have hexp : (d_in 0 + δx) * (d_in 1 + δx) * (d_in 2 + δx) - d_in 0 * d_in 1 * d_in 2 =
        δx * (d_in 0 * d_in 1 + d_in 1 * d_in 2 + d_in 2 * d_in 0 +
          δx * (d_in 0 + d_in 1 + d_in 2) + δx ^ 2) := by ring
    have hbr : d_in 0 * d_in 1 + d_in 1 * d_in 2 + d_in 2 * d_in 0 +
        δx * (d_in 0 + d_in 1 + d_in 2) + δx ^ 2 ≤ 13 * c_hi ^ 2 * S ^ 2 := by
      have p01 : d_in 0 * d_in 1 ≤ c_hi ^ 2 * S ^ 2 :=
        (mul_le_mul hd0.2 hd1.2 hd1.1 (by positivity)).trans_eq (by ring)
      have p12 : d_in 1 * d_in 2 ≤ c_hi ^ 2 * S ^ 2 :=
        (mul_le_mul hd1.2 hd2.2 hd2.1 (by positivity)).trans_eq (by ring)
      have p20 : d_in 2 * d_in 0 ≤ c_hi ^ 2 * S ^ 2 :=
        (mul_le_mul hd2.2 hd0.2 hd0.1 (by positivity)).trans_eq (by ring)
      have psum : δx * (d_in 0 + d_in 1 + d_in 2) ≤ 6 * (c_hi ^ 2 * S ^ 2) := by
        calc δx * (d_in 0 + d_in 1 + d_in 2)
            ≤ (2 * c_hi * S) * (c_hi * S + c_hi * S + c_hi * S) :=
              mul_le_mul hδx_le2 (by linarith only [hd0.2, hd1.2, hd2.2])
                (by linarith only [hd0.1, hd1.1, hd2.1]) (by positivity)
          _ = 6 * (c_hi ^ 2 * S ^ 2) := by ring
      have psq : δx ^ 2 ≤ 4 * (c_hi ^ 2 * S ^ 2) := by
        calc δx ^ 2 ≤ (2 * c_hi * S) ^ 2 := pow_le_pow_left₀ hδx_nn hδx_le2 2
          _ = 4 * (c_hi ^ 2 * S ^ 2) := by ring
      rw [show 13 * c_hi ^ 2 * S ^ 2 = 13 * (c_hi ^ 2 * S ^ 2) by ring]
      linarith only [p01, p12, p20, psum, psq]
    calc (d_in 0 + δx) * (d_in 1 + δx) * (d_in 2 + δx) - d_in 0 * d_in 1 * d_in 2
        ≤ δx * (13 * c_hi ^ 2 * S ^ 2) := by rw [hexp]; exact mul_le_mul_of_nonneg_left hbr hδx_nn
      _ ≤ (2 * S / (P_lip : ℝ)) * (13 * c_hi ^ 2 * S ^ 2) :=
          mul_le_mul_of_nonneg_right hδx_le (by positivity)
      _ ≤ 42 * c_hi ^ 2 * S ^ 3 / (P_lip : ℝ) := by
          rw [div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ hPlp_pos.le
          have h0 : 0 ≤ c_hi ^ 2 * S ^ 3 := by positivity
          linarith only [h0]
  have hcard_le : (((embBoxOut L U X P_lip \ embBox L U).card : ℕ) : ℝ) ≤
      6 * c_hi ^ 3 * S ^ 3 / (P_lip : ℝ) + 5500 * c_hi ^ 3 * S ^ 2 := by
    have h1 : (((embBoxOut L U X P_lip \ embBox L U).card : ℕ) : ℝ) ≤
        ((∏ v, ((U v + (X : ℝ) / (P_lip : ℝ)) - (L v - (X : ℝ) / (P_lip : ℝ)))) -
          (∏ v, (U v - L v))) / 7 +
        500 * (1 + (3 * c_hi * S) ^ 2) + 500 * (1 + (c_hi * S) ^ 2) := by
      change ((embBoxOut L U X P_lip).card : ℝ) - _ ≤ _ at hcard_out
      linarith only [hcard_sdiff, hcard_in, hcard_out]
    have h2 : ((∏ v, ((U v + (X : ℝ) / (P_lip : ℝ)) - (L v - (X : ℝ) / (P_lip : ℝ)))) -
          (∏ v, (U v - L v))) / 7 ≤ 6 * c_hi ^ 3 * S ^ 3 / (P_lip : ℝ) := by
      calc _ ≤ (42 * c_hi ^ 2 * S ^ 3 / (P_lip : ℝ)) / 7 := by gcongr
        _ = 6 * c_hi ^ 2 * S ^ 3 / (P_lip : ℝ) := by ring
        _ ≤ 6 * c_hi ^ 3 * S ^ 3 / (P_lip : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hPlp_pos.le
            have h0 : 0 ≤ c_hi ^ 2 * S ^ 3 := by positivity
            nlinarith only [h0, hc_hi]
    have h3 : 500 * (1 + (3 * c_hi * S) ^ 2) + 500 * (1 + (c_hi * S) ^ 2) ≤
        5500 * c_hi ^ 3 * S ^ 2 := by
      have hc2_le3 : c_hi ^ 2 ≤ c_hi ^ 3 := pow_le_pow_right₀ hc_hi (by norm_num)
      have h4_le_S2 : (4 : ℝ) ≤ c_hi ^ 3 * S ^ 2 := by
        calc (4 : ℝ) = 1 * 2 ^ 2 := by norm_num
          _ ≤ c_hi ^ 3 * S ^ 2 :=
            mul_le_mul (one_le_pow₀ hc_hi) (pow_le_pow_left₀ (by norm_num) hS 2)
              (by norm_num) (by positivity)
      have hc3S2_nn : 0 ≤ c_hi ^ 3 * S ^ 2 := by positivity
      have hc2S2 : c_hi ^ 2 * S ^ 2 ≤ c_hi ^ 3 * S ^ 2 :=
        mul_le_mul_of_nonneg_right hc2_le3 (sq_nonneg S)
      linarith only [h4_le_S2, hc3S2_nn, hc2S2,
        show 500 * (1 + (3 * c_hi * S) ^ 2) + 500 * (1 + (c_hi * S) ^ 2) =
          1000 + 5000 * (c_hi ^ 2 * S ^ 2) by ring,
        show 5500 * c_hi ^ 3 * S ^ 2 = 5500 * (c_hi ^ 3 * S ^ 2) by ring]
    linarith only [h1, h2, h3]
  calc ‖∑ x ∈ embBoxOut L U X P_lip \ embBox L U, trapTerm L U X P_lip κ7 χ x‖
      ≤ ∑ x ∈ embBoxOut L U X P_lip \ embBox L U, ‖trapTerm L U X P_lip κ7 χ x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _x ∈ embBoxOut L U X P_lip \ embBox L U,
        (12 + 6 * Real.log c_hi + 2 * |κ7|) * Real.log S :=
        Finset.sum_le_sum fun x hx => hterm_le x (Finset.sdiff_subset hx)
    _ = (((embBoxOut L U X P_lip \ embBox L U).card : ℕ) : ℝ) *
        ((12 + 6 * Real.log c_hi + 2 * |κ7|) * Real.log S) := by simp
    _ ≤ (6 * c_hi ^ 3 * S ^ 3 / (P_lip : ℝ) + 5500 * c_hi ^ 3 * S ^ 2) *
        ((12 + 6 * Real.log c_hi + 2 * |κ7|) * Real.log S) :=
        mul_le_mul_of_nonneg_right hcard_le
          (mul_nonneg (by have := Real.log_nonneg hc_hi; positivity) hlogS_pos.le)
    _ ≤ (20000 * c_hi ^ 3 * (4 + 3 * Real.log c_hi + |κ7|)) *
        (S ^ 3 * Real.log S / (P_lip : ℝ) + S ^ 2 * Real.log S) := by
        have hK : 0 ≤ Real.log c_hi := Real.log_nonneg hc_hi
        have hA1 : 0 ≤ S ^ 3 * Real.log S / (P_lip : ℝ) := by positivity
        have hA2 : 0 ≤ S ^ 2 * Real.log S := by positivity
        have hc3_nn : 0 ≤ c_hi ^ 3 := by positivity
        rw [show (6 * c_hi ^ 3 * S ^ 3 / (P_lip : ℝ) + 5500 * c_hi ^ 3 * S ^ 2) *
            ((12 + 6 * Real.log c_hi + 2 * |κ7|) * Real.log S) =
          c_hi ^ 3 * (6 * (12 + 6 * Real.log c_hi + 2 * |κ7|)) *
            (S ^ 3 * Real.log S / (P_lip : ℝ)) +
          c_hi ^ 3 * (5500 * (12 + 6 * Real.log c_hi + 2 * |κ7|)) *
            (S ^ 2 * Real.log S) by ring]
        rw [show (20000 * c_hi ^ 3 * (4 + 3 * Real.log c_hi + |κ7|)) *
            (S ^ 3 * Real.log S / (P_lip : ℝ) + S ^ 2 * Real.log S) =
          c_hi ^ 3 * (20000 * (4 + 3 * Real.log c_hi + |κ7|)) *
            (S ^ 3 * Real.log S / (P_lip : ℝ)) +
          c_hi ^ 3 * (20000 * (4 + 3 * Real.log c_hi + |κ7|)) *
            (S ^ 2 * Real.log S) by ring]
        have hcoef1 : 6 * (12 + 6 * Real.log c_hi + 2 * |κ7|) ≤
            20000 * (4 + 3 * Real.log c_hi + |κ7|) := by
          linarith [hK, abs_nonneg κ7]
        have hcoef2 : 5500 * (12 + 6 * Real.log c_hi + 2 * |κ7|) ≤
            20000 * (4 + 3 * Real.log c_hi + |κ7|) := by
          linarith [hK, abs_nonneg κ7]
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef1 hc3_nn) hA1
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef2 hc3_nn) hA2

/-! ### Part 4: Uniform `embBox`, `subEmbBox`, and `kPrimaryBall` PNT and Siegel-Walfisz bounds -/

lemma log_pow_le_rpow7 {x α : ℝ} (hx : 1 ≤ x) (hα : 0 < α) (k : ℕ) (hk : 1 ≤ k) :
    (Real.log x) ^ k ≤ ((k : ℝ) / α) ^ k * x ^ α := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (α / (k : ℝ)))
  rw [Real.log_rpow hx_pos] at h1
  have h2 : Real.log x ≤ ((k : ℝ) / α) * x ^ (α / (k : ℝ)) := by
    have hle : (α / (k : ℝ)) * Real.log x ≤ x ^ (α / (k : ℝ)) := by linarith only [h1]
    have hm := mul_le_mul_of_nonneg_left hle (div_pos hk_pos hα).le
    have hcancel : ((k : ℝ) / α) * (α / (k : ℝ)) = 1 := by
      field_simp [hα.ne', hk_pos.ne']
    rwa [← mul_assoc, hcancel, one_mul] at hm
  calc (Real.log x) ^ k
      ≤ (((k : ℝ) / α) * x ^ (α / (k : ℝ))) ^ k :=
        pow_le_pow_left₀ (Real.log_nonneg hx) h2 k
    _ = ((k : ℝ) / α) ^ k * (x ^ (α / (k : ℝ))) ^ k := mul_pow _ _ _
    _ = ((k : ℝ) / α) ^ k * x ^ α := by
        rw [← Real.rpow_natCast (x ^ (α / (k : ℝ))) k, ← Real.rpow_mul hx_pos.le,
          div_mul_cancel₀ α hk_pos.ne']

lemma sq_mul_log_le_cube_div_log_rpow7 {S A : ℝ} (hS : 2 ≤ S) (hA : 0 < A) :
    S ^ 2 * Real.log S ≤
      (((⌈A⌉₊ + 2 : ℕ) : ℝ) ^ (⌈A⌉₊ + 2)) * S ^ 3 / (Real.log S) ^ A := by
  let m : ℕ := ⌈A⌉₊ + 2
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hm_ge1 : (1 : ℝ) ≤ ((m : ℝ) ^ m) :=
    one_le_pow₀ (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))
  have hS1 : 1 ≤ S := by linarith only [hS]
  have hlog_pos : 0 < Real.log S :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le (Real.log_le_log (by norm_num) hS)
  have hden_pos : 0 < (Real.log S) ^ A := Real.rpow_pos_of_pos hlog_pos A
  have hprod_le : Real.log S * (Real.log S) ^ A ≤ ((m : ℝ) ^ m) * S := by
    by_cases hlog1 : 1 ≤ Real.log S
    · have hAm : A ≤ ((⌈A⌉₊ + 1 : ℕ) : ℝ) :=
        (Nat.le_ceil A).trans (by exact_mod_cast Nat.le_succ _)
      have hpowA : (Real.log S) ^ A ≤ (Real.log S) ^ (⌈A⌉₊ + 1) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hlog1 hAm
      have h1 : Real.log S * (Real.log S) ^ A ≤ (Real.log S) ^ m := by
        calc Real.log S * (Real.log S) ^ A
            ≤ Real.log S * (Real.log S) ^ (⌈A⌉₊ + 1) :=
              mul_le_mul_of_nonneg_left hpowA hlog_pos.le
          _ = (Real.log S) ^ m := by
              rw [← pow_succ']
      have h2 := log_pow_le_rpow7 hS1 zero_lt_one m hm1
      rw [div_one, Real.rpow_one] at h2
      exact h1.trans h2
    · push Not at hlog1
      have hpow_le1 : (Real.log S) ^ A ≤ 1 := by
        have h0 := Real.rpow_le_rpow hlog_pos.le hlog1.le hA.le
        rwa [Real.one_rpow] at h0
      have h1 : Real.log S * (Real.log S) ^ A ≤ 1 :=
        (mul_le_of_le_one_right hlog_pos.le hpow_le1).trans hlog1.le
      have h2 : (1 : ℝ) ≤ ((m : ℝ) ^ m) * S := one_le_mul_of_one_le_of_one_le hm_ge1 hS1
      exact h1.trans h2
  rw [le_div_iff₀ hden_pos]
  calc S ^ 2 * Real.log S * (Real.log S) ^ A
      = S ^ 2 * (Real.log S * (Real.log S) ^ A) := by ring
    _ ≤ S ^ 2 * (((m : ℝ) ^ m) * S) :=
        mul_le_mul_of_nonneg_left hprod_le (sq_nonneg S)
    _ = ((m : ℝ) ^ m) * S ^ 3 := by ring

private lemma embBox_wt_pointwise_le {L U : InfinitePlace K7 → ℝ} {S c_hi : ℝ}
    (hS : 2 ≤ S) (hhi : 1 ≤ c_hi)
    (hLU : ∀ v, 0 < L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S)
    {x : 𝓞 K7} (hx : x ∈ embBox L U) :
    CMGold.wt x ≤ (6 * Real.log c_hi + 3) * Real.log S := by
  have hS_pos : 0 < S := by linarith only [hS]
  have hlogS_ge : (1 / 2 : ℝ) ≤ Real.log S := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact h2.trans (Real.log_le_log (by norm_num) hS)
  have hx0 : x ≠ 0 := embBox_ne_zero (fun v => (hLU v).1) hx
  have hn_pos : (0 : ℝ) < (CMGold.nrm x : ℝ) := by exact_mod_cast (nrm_pos_iff x).2 hx0
  have hn_hi : (CMGold.nrm x : ℝ) ≤ (c_hi * S) ^ 3 := by
    refine (embBox_nrm_bounds (fun v => (hLU v).1) hx).2.trans ?_
    calc (∏ v : InfinitePlace K7, U v)
        ≤ ∏ _v : InfinitePlace K7, (c_hi * S) :=
          Finset.prod_le_prod₀ (fun v _ => (embBox_pos (fun w => (hLU w).1) hx v).le.trans
            ((mem_embBox.1 hx) v).2) (fun v _ => (hLU v).2.2)
      _ = (c_hi * S) ^ 3 := by
          rw [Finset.prod_const, Finset.card_univ, card_inf_eq_deg, deg_K7]
  have h1 : CMGold.wt x ≤ Real.log (CMGold.nrm x : ℝ) := by
    unfold CMGold.wt
    exact (CMGold.vm_le_log_absNorm _).trans_eq (by rw [CMGold.absNorm_spanI])
  have h2 : Real.log (CMGold.nrm x : ℝ) ≤ 3 * (Real.log c_hi + Real.log S) := by
    refine (Real.log_le_log hn_pos hn_hi).trans_eq ?_
    rw [Real.log_pow, Real.log_mul (zero_lt_one.trans_le hhi).ne' hS_pos.ne']
    ring
  have hlogc_nn : 0 ≤ Real.log c_hi := Real.log_nonneg hhi
  nlinarith [h1, h2, hlogS_ge, hlogc_nn]

set_option maxHeartbeats 400000 in
private lemma embBox_char_error_aux {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi)
    (A B : ℝ) (hA : 0 < A) (_hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : ℝ}, 2 ≤ S →
      ∀ {L U : InfinitePlace K7 → ℝ},
      (∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S) →
      ∀ {d : 𝓞 K7}, d ≠ 0 → (CMGold.nrm d : ℝ) ≤ max 1 ((Real.log S) ^ B) →
      ∀ χ : CMGold.QChar d,
        ‖∑ x ∈ embBox L U,
          ((CMGold.wt x : ℂ) * CMGold.qCharEval χ x - if χ = 1 then (κ7 : ℂ) else 0)‖ ≤
          C * S ^ 3 / (Real.log S) ^ A := by
  let c0 : ℝ := min c_lo 1
  have hc0_pos : 0 < c0 := lt_min hlo zero_lt_one
  have hc0_le1 : c0 ≤ 1 := min_le_right _ _
  have hc0_le_lo : c0 ≤ c_lo := min_le_left _ _
  let D_box : ℕ := max 4 ⌈8 * c_hi / c0⌉₊
  have hD_box : 4 ≤ D_box := le_max_left _ _
  have hD_box_ge : 8 * c_hi / c0 ≤ (D_box : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 ⌈8 * c_hi / c0⌉₊)
  obtain ⟨T, hT_bound⟩ := trap_character_bound mode_pnt7 D_box hD_box
  let a_nat : ℕ := ⌈A⌉₊ + 1
  let b_nat : ℕ := ⌈B⌉₊ + 1
  let p_lip_exp : ℕ := a_nat + 2
  let p_sh_exp : ℕ := 2 * a_nat + b_nat + 4
  let B_mode : ℕ := T * p_sh_exp + a_nat
  obtain ⟨C_trap, hC_trap1, htrap⟩ := hT_bound B_mode
  let S0 : ℝ := max (16 / c0 + 8 * Real.exp 1 / c0 + 16) ((8 / c0) ^ 2)
  have hS0_ge16 : 16 ≤ S0 := by
    have h1 : 0 < 16 / c0 := by positivity
    have h2 : 0 < 8 * Real.exp 1 / c0 := by positivity
    exact (by linarith only [h1, h2] : (16 : ℝ) ≤ 16 / c0 + 8 * Real.exp 1 / c0 + 16).trans
      (le_max_left _ _)
  have _hS0_pos : 0 < S0 := by linarith only [hS0_ge16]
  have _hlogS0_pos : 0 < Real.log S0 :=
    Real.log_pos (by linarith only [hS0_ge16] : (1 : ℝ) < S0)
  let M_small : ℝ := ((c_hi * S0) ^ 3 + 500 * (1 + (c_hi * S0) ^ 2)) *
    ((6 * Real.log c_hi + 3) * Real.log S0 + |κ7|)
  let C_small : ℝ := M_small * (Real.log S0) ^ A / 8 + 1
  let K_sharp : ℝ := 20000 * c_hi ^ 3 * (4 + 3 * Real.log c_hi + |κ7|)
  let C_sq : ℝ := ((⌈A⌉₊ + 2 : ℕ) : ℝ) ^ (⌈A⌉₊ + 2)
  let C_large : ℝ := K_sharp * (1 + C_sq) + C_trap * (2 + (2 : ℝ) ^ (T + B_mode))
  have _hlogc_nn : 0 ≤ Real.log c_hi := Real.log_nonneg hhi
  have hC_small_pos : 0 < C_small := by
    dsimp [C_small, M_small]
    positivity
  refine ⟨max C_small C_large, hC_small_pos.trans_le (le_max_left _ _), ?_⟩
  intro S hS L U hLU d hd hd_le χ
  have hS_pos : 0 < S := by linarith only [hS]
  have hlogS_pos : 0 < Real.log S :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le (Real.log_le_log (by norm_num) hS)
  have hden_pos : 0 < (Real.log S) ^ A := Real.rpow_pos_of_pos hlogS_pos A
  have hLU_pos : ∀ v, 0 < L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S := fun v =>
    ⟨(mul_pos hlo hS_pos).trans_le (hLU v).1, (hLU v).2.1, (hLU v).2.2⟩
  by_cases hlarge : S0 ≤ S
  · -- Large-S regime: apply sharp_sub_trap_bound + trap_character_bound
    have hS_lin : 16 / c0 + 8 * Real.exp 1 / c0 + 16 ≤ S := (le_max_left _ _).trans hlarge
    have hS_sq : (8 / c0) ^ 2 ≤ S := (le_max_right _ _).trans hlarge
    let X : ℕ := ⌊(c0 / 4) * S⌋₊
    have hcS_ge4 : 4 ≤ (c0 / 4) * S := by
      have h1 : 16 / c0 ≤ S := by
        have : 0 < 8 * Real.exp 1 / c0 := by positivity
        linarith only [hS_lin, this]
      have h2 := mul_le_mul_of_nonneg_left h1 hc0_pos.le
      rw [mul_div_cancel₀ _ hc0_pos.ne'] at h2
      linarith only [h2]
    have hcS_exp : Real.exp 1 + 1 ≤ (c0 / 4) * S := by
      have h1 : 8 * Real.exp 1 / c0 ≤ S := by
        have : 0 < 16 / c0 := by positivity
        linarith only [hS_lin, this]
      have h2 := mul_le_mul_of_nonneg_left h1 hc0_pos.le
      rw [mul_div_cancel₀ _ hc0_pos.ne'] at h2
      have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      linarith only [h2, hexp1]
    have hX_ge4 : 4 ≤ X := Nat.le_floor hcS_ge4
    have hX_ge2 : 2 ≤ X := (by norm_num : 2 ≤ 4).trans hX_ge4
    have hX_ge1 : 1 ≤ X := (by norm_num : 1 ≤ 2).trans hX_ge2
    have hX_le_cS : (X : ℝ) ≤ (c0 / 4) * S := Nat.floor_le (by positivity)
    have hX_gt : (c0 / 4) * S - 1 < (X : ℝ) := by
      have h := Nat.lt_floor_add_one ((c0 / 4) * S)
      linarith only [h]
    have hX_le_S : (X : ℝ) ≤ S := by
      have h1 : (c0 / 4) * S ≤ (1 / 4 : ℝ) * S :=
        mul_le_mul_of_nonneg_right (by linarith only [hc0_le1]) hS_pos.le
      linarith only [hX_le_cS, h1, hS_pos]
    have hX_ge_c8 : (c0 / 8) * S ≤ (X : ℝ) := by
      linarith only [hX_gt, hcS_ge4]
    have hX_ge_exp1 : Real.exp 1 ≤ (X : ℝ) := by linarith only [hX_gt, hcS_exp]
    have hX_pos : (0 : ℝ) < (X : ℝ) := (Real.exp_pos 1).trans_le hX_ge_exp1
    have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos 1) hX_ge_exp1
      rwa [Real.log_exp] at h
    have hlogX_le_logS : Real.log (X : ℝ) ≤ Real.log S := Real.log_le_log hX_pos hX_le_S
    have hlogS_ge1 : 1 ≤ Real.log S := hlogX_ge1.trans hlogX_le_logS
    have hsqrt_le_X : Real.sqrt S ≤ (X : ℝ) := by
      have h8_le : 8 / c0 ≤ Real.sqrt S := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 / c0)]
        exact Real.sqrt_le_sqrt hS_sq
      have hmul : (8 / c0) * Real.sqrt S ≤ S := by
        calc (8 / c0) * Real.sqrt S ≤ Real.sqrt S * Real.sqrt S :=
              mul_le_mul_of_nonneg_right h8_le (Real.sqrt_nonneg S)
          _ = S := Real.mul_self_sqrt hS_pos.le
      have hmul2 := mul_le_mul_of_nonneg_left hmul hc0_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hc0_pos.ne'] at hmul2
      linarith only [hmul2, hX_ge_c8]
    have hlogX_ge_half : (1 / 2 : ℝ) * Real.log S ≤ Real.log (X : ℝ) := by
      have h := Real.log_le_log (Real.sqrt_pos.mpr hS_pos) hsqrt_le_X
      rw [Real.log_sqrt hS_pos.le] at h
      linarith only [h]
    have hL_4X : ∀ v, 4 * (X : ℝ) ≤ L v := fun v => by
      have h1 : 4 * (X : ℝ) ≤ c0 * S := by linarith only [hX_le_cS]
      have h2 : c0 * S ≤ c_lo * S := mul_le_mul_of_nonneg_right hc0_le_lo hS_pos.le
      exact (h1.trans h2).trans (hLU v).1
    have hU_DX : ∀ v, U v ≤ (D_box : ℝ) * (X : ℝ) := fun v => by
      have h1 : c_hi * S = (8 * c_hi / c0) * ((c0 / 8) * S) := by
        field_simp [hc0_pos.ne']
      calc U v ≤ c_hi * S := (hLU v).2.2
        _ = (8 * c_hi / c0) * ((c0 / 8) * S) := h1
        _ ≤ (D_box : ℝ) * (X : ℝ) :=
            mul_le_mul hD_box_ge hX_ge_c8 (by positivity) (Nat.cast_nonneg _)
    let P_lip : ℕ := ⌈(Real.log S) ^ p_lip_exp⌉₊
    let P_sh : ℕ := ⌈(Real.log S) ^ p_sh_exp⌉₊
    have hPlip_ge : (Real.log S) ^ p_lip_exp ≤ (P_lip : ℝ) := Nat.le_ceil _
    have hPsh_ge : (Real.log S) ^ p_sh_exp ≤ (P_sh : ℝ) := Nat.le_ceil _
    have hPlip_1 : 1 ≤ P_lip := by
      have : (1 : ℝ) ≤ (P_lip : ℝ) := (one_le_pow₀ hlogS_ge1).trans hPlip_ge
      exact_mod_cast this
    have hPsh_1 : 1 ≤ P_sh := by
      have : (1 : ℝ) ≤ (P_sh : ℝ) := (one_le_pow₀ hlogS_ge1).trans hPsh_ge
      exact_mod_cast this
    have hPlip_le : (P_lip : ℝ) ≤ 2 * (Real.log S) ^ p_lip_exp := by
      have h1 : (P_lip : ℝ) < (Real.log S) ^ p_lip_exp + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ (Real.log S) ^ p_lip_exp := one_le_pow₀ hlogS_ge1
      linarith only [h1, h2]
    have hPsh_le : (P_sh : ℝ) ≤ 2 * (Real.log S) ^ p_sh_exp := by
      have h1 : (P_sh : ℝ) < (Real.log S) ^ p_sh_exp + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ (Real.log S) ^ p_sh_exp := one_le_pow₀ hlogS_ge1
      linarith only [h1, h2]
    have hnrm_d_le : CMGold.nrm d ≤ P_sh := by
      have hB_le : B ≤ (b_nat : ℝ) :=
        (Nat.le_ceil B).trans (by exact_mod_cast Nat.le_succ _)
      have h1 : (Real.log S) ^ B ≤ (Real.log S) ^ b_nat := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hlogS_ge1 hB_le
      have h2 : (Real.log S) ^ b_nat ≤ (Real.log S) ^ p_sh_exp :=
        pow_le_pow_right₀ hlogS_ge1 (by dsimp [p_sh_exp]; omega)
      have h3 : max 1 ((Real.log S) ^ B) ≤ (P_sh : ℝ) :=
        (max_le (one_le_pow₀ hlogS_ge1) (h1.trans h2)).trans hPsh_ge
      exact_mod_cast (hd_le.trans h3)
    have hA_le : A ≤ (a_nat : ℝ) :=
      (Nat.le_ceil A).trans (by exact_mod_cast Nat.le_succ _)
    have hpowA_le : (Real.log S) ^ A ≤ (Real.log S) ^ a_nat := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlogS_ge1 hA_le
    -- Apply sharp_sub_trap_bound and trap_character_bound
    have hsharp := sharp_sub_trap_bound hS hX_ge1 hX_le_S hPlip_1 hhi hLU_pos hd χ
    have htr := htrap hX_ge2 hlogX_ge1 hPsh_1 hPlip_1 hL_4X hU_DX hd hnrm_d_le χ
    -- Bound each of the 4 error sub-terms against S^3 / (log S)^A
    have he1 : S ^ 3 * Real.log S / (P_lip : ℝ) ≤ S ^ 3 / (Real.log S) ^ A := by
      have h1 : (Real.log S) ^ A * Real.log S ≤ (P_lip : ℝ) := by
        calc (Real.log S) ^ A * Real.log S
            ≤ (Real.log S) ^ a_nat * Real.log S :=
              mul_le_mul_of_nonneg_right hpowA_le hlogS_pos.le
          _ = (Real.log S) ^ (a_nat + 1) := (pow_succ _ _).symm
          _ ≤ (Real.log S) ^ p_lip_exp :=
              pow_le_pow_right₀ hlogS_ge1 (by dsimp [p_lip_exp]; omega)
          _ ≤ (P_lip : ℝ) := hPlip_ge
      calc S ^ 3 * Real.log S / (P_lip : ℝ)
          ≤ S ^ 3 * Real.log S / ((Real.log S) ^ A * Real.log S) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h1
        _ = S ^ 3 / (Real.log S) ^ A :=
            mul_div_mul_right (S ^ 3) ((Real.log S) ^ A) hlogS_pos.ne'
    have he2 : S ^ 2 * Real.log S ≤ C_sq * S ^ 3 / (Real.log S) ^ A :=
      sq_mul_log_le_cube_div_log_rpow7 hS hA
    have he3 : (P_lip : ℝ) * Real.log (X : ℝ) / (P_sh : ℝ) ≤ 2 / (Real.log S) ^ A := by
      have hnum : (P_lip : ℝ) * Real.log (X : ℝ) ≤ 2 * (Real.log S) ^ (a_nat + 3) := by
        calc (P_lip : ℝ) * Real.log (X : ℝ)
            ≤ (2 * (Real.log S) ^ p_lip_exp) * Real.log S :=
              mul_le_mul hPlip_le hlogX_le_logS (by linarith only [hlogX_ge1]) (by positivity)
          _ = 2 * (Real.log S) ^ (a_nat + 3) := by
              dsimp [p_lip_exp]; rw [pow_succ]; ring
      have hden : (Real.log S) ^ A * (Real.log S) ^ (a_nat + 3) ≤ (P_sh : ℝ) := by
        calc (Real.log S) ^ A * (Real.log S) ^ (a_nat + 3)
            ≤ (Real.log S) ^ a_nat * (Real.log S) ^ (a_nat + 3) :=
              mul_le_mul_of_nonneg_right hpowA_le (by positivity)
          _ = (Real.log S) ^ (2 * a_nat + 3) := by
              rw [← pow_add, show a_nat + (a_nat + 3) = 2 * a_nat + 3 by omega]
          _ ≤ (Real.log S) ^ p_sh_exp :=
              pow_le_pow_right₀ hlogS_ge1 (by dsimp [p_sh_exp]; omega)
          _ ≤ (P_sh : ℝ) := hPsh_ge
      calc (P_lip : ℝ) * Real.log (X : ℝ) / (P_sh : ℝ)
          ≤ (2 * (Real.log S) ^ (a_nat + 3)) / ((Real.log S) ^ A * (Real.log S) ^ (a_nat + 3)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 2 / (Real.log S) ^ A :=
            mul_div_mul_right 2 ((Real.log S) ^ A) (pow_pos hlogS_pos _).ne'
    have he4 : (P_sh : ℝ) ^ T / (Real.log (X : ℝ)) ^ B_mode ≤
        (2 : ℝ) ^ (T + B_mode) / (Real.log S) ^ A := by
      have hnum : (P_sh : ℝ) ^ T ≤ (2 : ℝ) ^ T * (Real.log S) ^ (T * p_sh_exp) := by
        calc (P_sh : ℝ) ^ T ≤ (2 * (Real.log S) ^ p_sh_exp) ^ T :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hPsh_le T
          _ = (2 : ℝ) ^ T * ((Real.log S) ^ p_sh_exp) ^ T := mul_pow _ _ _
          _ = (2 : ℝ) ^ T * (Real.log S) ^ (T * p_sh_exp) := by
              rw [← pow_mul, mul_comm p_sh_exp T]
      have hden : ((1 / 2 : ℝ) ^ B_mode) * ((Real.log S) ^ (T * p_sh_exp) * (Real.log S) ^ A) ≤
          (Real.log (X : ℝ)) ^ B_mode := by
        calc ((1 / 2 : ℝ) ^ B_mode) * ((Real.log S) ^ (T * p_sh_exp) * (Real.log S) ^ A)
            ≤ ((1 / 2 : ℝ) ^ B_mode) * ((Real.log S) ^ (T * p_sh_exp) * (Real.log S) ^ a_nat) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hpowA_le (by positivity)) (by positivity)
          _ = ((1 / 2 : ℝ) * Real.log S) ^ B_mode := by
              dsimp [B_mode]; rw [← pow_add, ← mul_pow]
          _ ≤ (Real.log (X : ℝ)) ^ B_mode :=
              pow_le_pow_left₀ (by positivity) hlogX_ge_half B_mode
      calc (P_sh : ℝ) ^ T / (Real.log (X : ℝ)) ^ B_mode
          ≤ ((2 : ℝ) ^ T * (Real.log S) ^ (T * p_sh_exp)) /
              (((1 / 2 : ℝ) ^ B_mode) * ((Real.log S) ^ (T * p_sh_exp) * (Real.log S) ^ A)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = (2 : ℝ) ^ (T + B_mode) / (Real.log S) ^ A := by
            have hpow_ne : (Real.log S) ^ (T * p_sh_exp) ≠ 0 := (pow_pos hlogS_pos _).ne'
            rw [one_div_pow, pow_add (2 : ℝ) T B_mode]
            field_simp [hpow_ne, hden_pos.ne']
    have hX3 : (X : ℝ) ^ deg K7 ≤ S ^ 3 := by
      rw [deg_K7]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hX_le_S 3
    have htri := norm_le_norm_sub_add
      (∑ x ∈ embBox L U, ((CMGold.wt x : ℂ) * CMGold.qCharEval χ x - if χ = 1 then (κ7 : ℂ) else 0))
      (∑ x ∈ embBoxOut L U X P_lip, trapTerm L U X P_lip κ7 χ x)
    have hsharp' : K_sharp * (S ^ 3 * Real.log S / (P_lip : ℝ) + S ^ 2 * Real.log S) ≤
        K_sharp * (1 + C_sq) * S ^ 3 / (Real.log S) ^ A := by
      have hK_nn : 0 ≤ K_sharp := by dsimp [K_sharp]; positivity
      calc K_sharp * (S ^ 3 * Real.log S / (P_lip : ℝ) + S ^ 2 * Real.log S)
          ≤ K_sharp * (S ^ 3 / (Real.log S) ^ A + C_sq * S ^ 3 / (Real.log S) ^ A) :=
            mul_le_mul_of_nonneg_left (add_le_add he1 he2) hK_nn
        _ = K_sharp * (1 + C_sq) * S ^ 3 / (Real.log S) ^ A := by ring
    have htr' : C_trap * (X : ℝ) ^ deg K7 *
          ((P_lip : ℝ) * Real.log (X : ℝ) / (P_sh : ℝ) +
            (P_sh : ℝ) ^ T / (Real.log (X : ℝ)) ^ B_mode) ≤
        C_trap * (2 + (2 : ℝ) ^ (T + B_mode)) * S ^ 3 / (Real.log S) ^ A := by
      have hC_nn : 0 ≤ C_trap := zero_le_one.trans hC_trap1
      calc C_trap * (X : ℝ) ^ deg K7 *
            ((P_lip : ℝ) * Real.log (X : ℝ) / (P_sh : ℝ) +
              (P_sh : ℝ) ^ T / (Real.log (X : ℝ)) ^ B_mode)
          ≤ C_trap * S ^ 3 *
              (2 / (Real.log S) ^ A + (2 : ℝ) ^ (T + B_mode) / (Real.log S) ^ A) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hX3 hC_nn) (add_le_add he3 he4)
              (by positivity) (by positivity)
        _ = C_trap * (2 + (2 : ℝ) ^ (T + B_mode)) * S ^ 3 / (Real.log S) ^ A := by ring
    have htot : ‖∑ x ∈ embBox L U,
          ((CMGold.wt x : ℂ) * CMGold.qCharEval χ x - if χ = 1 then (κ7 : ℂ) else 0)‖ ≤
        C_large * S ^ 3 / (Real.log S) ^ A := by
      calc _ ≤ K_sharp * (1 + C_sq) * S ^ 3 / (Real.log S) ^ A +
              C_trap * (2 + (2 : ℝ) ^ (T + B_mode)) * S ^ 3 / (Real.log S) ^ A :=
            htri.trans (add_le_add (hsharp.trans hsharp') (htr.trans htr'))
        _ = C_large * S ^ 3 / (Real.log S) ^ A := by dsimp [C_large]; ring
    exact htot.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C_small C_large) (by positivity)) hden_pos.le)
  · -- Small-S regime: 2 ≤ S < S0
    push Not at hlarge
    have hS_le : S ≤ S0 := hlarge.le
    have hlogS_le : Real.log S ≤ Real.log S0 := Real.log_le_log hS_pos hS_le
    have hLU_card : ∀ v, L v ≤ U v ∧ U v - L v ≤ c_hi * S := fun v =>
      ⟨(hLU_pos v).2.1, by linarith only [(hLU_pos v).1, (hLU_pos v).2.2]⟩
    have hcard : ((embBox L U).card : ℝ) ≤ (c_hi * S0) ^ 3 + 500 * (1 + (c_hi * S0) ^ 2) := by
      have hb := (abs_le.mp (card_embBox_approx (by positivity) hLU_card)).2
      have hprod : (∏ v : InfinitePlace K7, (U v - L v)) / 7 ≤ (c_hi * S0) ^ 3 := by
        have h1 : (∏ v : InfinitePlace K7, (U v - L v)) ≤ (c_hi * S) ^ 3 := by
          calc (∏ v : InfinitePlace K7, (U v - L v))
              ≤ ∏ _v : InfinitePlace K7, (c_hi * S) :=
                Finset.prod_le_prod₀ (fun v _ => sub_nonneg.mpr (hLU_card v).1)
                  (fun v _ => (hLU_card v).2)
            _ = (c_hi * S) ^ 3 := by
                rw [Finset.prod_const, Finset.card_univ, card_inf_eq_deg, deg_K7]
        have h2 : (c_hi * S) ^ 3 ≤ (c_hi * S0) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hS_le (by positivity)) 3
        have h3 : (∏ v : InfinitePlace K7, (U v - L v)) / 7 ≤
            ∏ v : InfinitePlace K7, (U v - L v) :=
          div_le_self (Finset.prod_nonneg fun v _ => sub_nonneg.mpr (hLU_card v).1) (by norm_num)
        exact h3.trans (h1.trans h2)
      have hsq : (c_hi * S) ^ 2 ≤ (c_hi * S0) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hS_le (by positivity)) 2
      linarith only [hb, hprod, hsq]
    have hterm : ∀ x ∈ embBox L U,
        ‖(CMGold.wt x : ℂ) * CMGold.qCharEval χ x - if χ = 1 then (κ7 : ℂ) else 0‖ ≤
          (6 * Real.log c_hi + 3) * Real.log S0 + |κ7| := fun x hx => by
      have hif : ‖if χ = 1 then (κ7 : ℂ) else 0‖ ≤ |κ7| := by split <;> simp
      have hwt_nn : 0 ≤ CMGold.wt x := CMGold.vm_nonneg _
      have h1 : ‖(CMGold.wt x : ℂ) * CMGold.qCharEval χ x‖ ≤
          (6 * Real.log c_hi + 3) * Real.log S0 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hwt_nn]
        refine (mul_le_of_le_one_right hwt_nn (CMGold.norm_qCharEval_le_one hd χ x)).trans ?_
        exact (embBox_wt_pointwise_le hS hhi hLU_pos hx).trans
          (mul_le_mul_of_nonneg_left hlogS_le (by positivity))
      exact (norm_sub_le _ _).trans (add_le_add h1 hif)
    have hsum_le : ‖∑ x ∈ embBox L U,
        ((CMGold.wt x : ℂ) * CMGold.qCharEval χ x - if χ = 1 then (κ7 : ℂ) else 0)‖ ≤ M_small := by
      calc _ ≤ ∑ x ∈ embBox L U,
              ‖(CMGold.wt x : ℂ) * CMGold.qCharEval χ x - if χ = 1 then (κ7 : ℂ) else 0‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _x ∈ embBox L U, ((6 * Real.log c_hi + 3) * Real.log S0 + |κ7|) :=
            Finset.sum_le_sum hterm
        _ = ((embBox L U).card : ℝ) * ((6 * Real.log c_hi + 3) * Real.log S0 + |κ7|) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ M_small := mul_le_mul_of_nonneg_right hcard (by positivity)
    have hS3_ge8 : (8 : ℝ) ≤ S ^ 3 := by
      have h23 : (8 : ℝ) = 2 ^ 3 := by norm_num
      rw [h23]; exact pow_le_pow_left₀ (by norm_num) hS 3
    have hpowA : (Real.log S) ^ A ≤ (Real.log S0) ^ A :=
      Real.rpow_le_rpow hlogS_pos.le hlogS_le hA.le
    have hM_le : M_small ≤ C_small * S ^ 3 / (Real.log S) ^ A := by
      rw [le_div_iff₀ hden_pos]
      have hM_nn : 0 ≤ M_small := by dsimp [M_small]; positivity
      calc M_small * (Real.log S) ^ A
          ≤ M_small * (Real.log S0) ^ A := mul_le_mul_of_nonneg_left hpowA hM_nn
        _ = (M_small * (Real.log S0) ^ A / 8) * 8 := by ring
        _ ≤ C_small * S ^ 3 := by
            refine mul_le_mul ?_ hS3_ge8 (by norm_num) hC_small_pos.le
            dsimp [C_small]; linarith only
    exact (hsum_le.trans hM_le).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C_small C_large) (by positivity)) hden_pos.le)

/-- Uniform 3D embedding-box character discrepancy bound for any `χ : CMGold.QChar d`
with `N(d) ≤ (log S)^B`. -/
theorem embBox_char_error {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : ℝ}, 2 ≤ S →
      ∀ {L U : InfinitePlace K7 → ℝ},
      (∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S) →
      ∀ {d : 𝓞 K7}, d ≠ 0 → (CMGold.nrm d : ℝ) ≤ (Real.log S) ^ B →
      ∀ χ : CMGold.QChar d,
        ‖∑ x ∈ embBox L U,
          ((CMGold.wt x : ℂ) * CMGold.qCharEval χ x - if χ = 1 then (κ7 : ℂ) else 0)‖ ≤
          C * S ^ 3 / (Real.log S) ^ A := by
  obtain ⟨C, hC, hb⟩ := embBox_char_error_aux hlo hhi A B hA hB
  refine ⟨C, hC, ?_⟩
  intro S hS L U hLU d hd hd_le χ
  exact hb hS hLU hd (hd_le.trans (le_max_right 1 _)) χ

/-- Siegel-Walfisz bound on any balanced 3D embedding box `embBox L U` for all nonprincipal
characters `χ ≠ 1 : CMGold.QChar d` (no unit-triviality hypothesis required). -/
theorem embBox_sw_nonprincipal {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : ℝ}, 2 ≤ S →
      ∀ {L U : InfinitePlace K7 → ℝ},
      (∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S) →
      ∀ {d : 𝓞 K7}, d ≠ 0 → (CMGold.nrm d : ℝ) ≤ (Real.log S) ^ B →
      ∀ χ : CMGold.QChar d, χ ≠ 1 →
        ‖∑ x ∈ embBox L U, (CMGold.wt x : ℂ) * CMGold.qCharEval χ x‖ ≤
          C * S ^ 3 / (Real.log S) ^ A := by
  obtain ⟨C, hC, hb⟩ := embBox_char_error hlo hhi A B hA hB
  refine ⟨C, hC, ?_⟩
  intro S hS L U hLU d hd hd_le χ hχ
  have h := hb hS hLU hd hd_le χ
  simpa only [ite_eq_right hχ, sub_zero] using h

private lemma sum_sdiff_subEmbBox_wt_le {L U : InfinitePlace K7 → ℝ}
    (closedHi : InfinitePlace K7 → Bool) {S c_hi : ℝ}
    (hS : 2 ≤ S) (hhi : 1 ≤ c_hi)
    (hLU : ∀ v, 0 < L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S) :
    ∑ x ∈ embBox L U \ subEmbBox L U closedHi, CMGold.wt x ≤
      (3000 * c_hi ^ 2 * (6 * Real.log c_hi + 3)) * (S ^ 2 * Real.log S) := by
  have _hlogS_pos : 0 < Real.log S :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le (Real.log_le_log (by norm_num) hS)
  have _hlogc_nn : 0 ≤ Real.log c_hi := Real.log_nonneg hhi
  have hLU_w : ∀ v, L v ≤ U v ∧ U v - L v ≤ c_hi * S := fun v =>
    ⟨(hLU v).2.1, by linarith only [(hLU v).1, (hLU v).2.2]⟩
  have hcard := card_embBox_sdiff_subEmbBox_le closedHi (by positivity : 0 ≤ c_hi * S) hLU_w
  have hcard' : (((embBox L U \ subEmbBox L U closedHi).card : ℕ) : ℝ) ≤
      3000 * c_hi ^ 2 * S ^ 2 := by
    have h1 : (1 : ℝ) ≤ (c_hi * S) ^ 2 := by
      have hcS : 1 ≤ c_hi * S := one_le_mul_of_one_le_of_one_le hhi (by linarith only [hS])
      exact one_le_pow₀ hcS
    nlinarith [hcard, h1]
  calc ∑ x ∈ embBox L U \ subEmbBox L U closedHi, CMGold.wt x
      ≤ ∑ _x ∈ embBox L U \ subEmbBox L U closedHi, (6 * Real.log c_hi + 3) * Real.log S :=
        Finset.sum_le_sum fun x hx =>
          embBox_wt_pointwise_le hS hhi hLU (Finset.sdiff_subset hx)
    _ = (((embBox L U \ subEmbBox L U closedHi).card : ℕ) : ℝ) *
          ((6 * Real.log c_hi + 3) * Real.log S) := by simp
    _ ≤ (3000 * c_hi ^ 2 * S ^ 2) * ((6 * Real.log c_hi + 3) * Real.log S) :=
        mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ = (3000 * c_hi ^ 2 * (6 * Real.log c_hi + 3)) * (S ^ 2 * Real.log S) := by ring

/-- Siegel-Walfisz bound on any half-open sub-box `subEmbBox L U closedHi` for all nonprincipal
characters `χ ≠ 1 : CMGold.QChar d`. -/
theorem subEmbBox_sw_nonprincipal {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : ℝ}, 2 ≤ S →
      ∀ {L U : InfinitePlace K7 → ℝ} (closedHi : InfinitePlace K7 → Bool),
      (∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S) →
      ∀ {d : 𝓞 K7}, d ≠ 0 → (CMGold.nrm d : ℝ) ≤ (Real.log S) ^ B →
      ∀ χ : CMGold.QChar d, χ ≠ 1 →
        ‖∑ x ∈ subEmbBox L U closedHi, (CMGold.wt x : ℂ) * CMGold.qCharEval χ x‖ ≤
          C * S ^ 3 / (Real.log S) ^ A := by
  obtain ⟨C1, hC1, hsw⟩ := embBox_sw_nonprincipal hlo hhi A B hA hB
  let C_sq : ℝ := ((⌈A⌉₊ + 2 : ℕ) : ℝ) ^ (⌈A⌉₊ + 2)
  let C2 : ℝ := 3000 * c_hi ^ 2 * (6 * Real.log c_hi + 3) * C_sq
  have _hlogc_nn : 0 ≤ Real.log c_hi := Real.log_nonneg hhi
  have hC2_nn : 0 ≤ C2 := by dsimp [C2, C_sq]; positivity
  refine ⟨C1 + C2, by linarith only [hC1, hC2_nn], ?_⟩
  intro S hS L U closedHi hLU d hd hd_le χ hχ
  have hS_pos : 0 < S := by linarith only [hS]
  have hLU_pos : ∀ v, 0 < L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S := fun v =>
    ⟨(mul_pos hlo hS_pos).trans_le (hLU v).1, (hLU v).2.1, (hLU v).2.2⟩
  have hsub := subEmbBox_subset_embBox L U closedHi
  have hsplit : (∑ x ∈ subEmbBox L U closedHi, (CMGold.wt x : ℂ) * CMGold.qCharEval χ x) =
      (∑ x ∈ embBox L U, (CMGold.wt x : ℂ) * CMGold.qCharEval χ x) -
        (∑ x ∈ embBox L U \ subEmbBox L U closedHi, (CMGold.wt x : ℂ) * CMGold.qCharEval χ x) := by
    rw [← Finset.sum_sdiff hsub]; ring
  have hsdiff_norm :
      ‖∑ x ∈ embBox L U \ subEmbBox L U closedHi, (CMGold.wt x : ℂ) * CMGold.qCharEval χ x‖ ≤
        C2 * S ^ 3 / (Real.log S) ^ A := by
    calc ‖∑ x ∈ embBox L U \ subEmbBox L U closedHi, (CMGold.wt x : ℂ) * CMGold.qCharEval χ x‖
        ≤ ∑ x ∈ embBox L U \ subEmbBox L U closedHi, ‖(CMGold.wt x : ℂ) * CMGold.qCharEval χ x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ x ∈ embBox L U \ subEmbBox L U closedHi, CMGold.wt x := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hw_nn : 0 ≤ CMGold.wt x := CMGold.vm_nonneg _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw_nn]
          exact mul_le_of_le_one_right hw_nn (CMGold.norm_qCharEval_le_one hd χ x)
      _ ≤ (3000 * c_hi ^ 2 * (6 * Real.log c_hi + 3)) * (S ^ 2 * Real.log S) :=
          sum_sdiff_subEmbBox_wt_le closedHi hS hhi hLU_pos
      _ ≤ (3000 * c_hi ^ 2 * (6 * Real.log c_hi + 3)) * (C_sq * S ^ 3 / (Real.log S) ^ A) :=
          mul_le_mul_of_nonneg_left (sq_mul_log_le_cube_div_log_rpow7 hS hA) (by positivity)
      _ = C2 * S ^ 3 / (Real.log S) ^ A := by dsimp [C2]; ring
  rw [hsplit]
  calc ‖(∑ x ∈ embBox L U, (CMGold.wt x : ℂ) * CMGold.qCharEval χ x) -
          (∑ x ∈ embBox L U \ subEmbBox L U closedHi, (CMGold.wt x : ℂ) * CMGold.qCharEval χ x)‖
      ≤ ‖∑ x ∈ embBox L U, (CMGold.wt x : ℂ) * CMGold.qCharEval χ x‖ +
          ‖∑ x ∈ embBox L U \ subEmbBox L U closedHi, (CMGold.wt x : ℂ) * CMGold.qCharEval χ x‖ :=
        norm_sub_le _ _
    _ ≤ C1 * S ^ 3 / (Real.log S) ^ A + C2 * S ^ 3 / (Real.log S) ^ A :=
        (add_le_add (hsw hS hLU hd hd_le χ hχ) hsdiff_norm)
    _ = (C1 + C2) * S ^ 3 / (Real.log S) ^ A := by ring

/-- Prime Number Theorem (von Mangoldt weight `CMGold.wt`) on any balanced 3D embedding box. -/
theorem embBox_pnt_vm {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : ℝ}, 2 ≤ S →
      ∀ {L U : InfinitePlace K7 → ℝ},
      (∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S) →
        |(∑ x ∈ embBox L U, CMGold.wt x) - (κ7 / 7) * (∏ v : InfinitePlace K7, (U v - L v))| ≤
          C * S ^ 3 / (Real.log S) ^ A := by
  obtain ⟨C1, hC1, hchar⟩ := embBox_char_error_aux hlo hhi A 1 hA zero_lt_one
  let C_sq : ℝ := ((⌈A⌉₊ + 2 : ℕ) : ℝ) ^ (⌈A⌉₊ + 2)
  let C2 : ℝ := 2000 * κ7 * c_hi ^ 2 * C_sq
  have hκ_pos := κ7_pos
  have hC2_pos : 0 < C2 := by dsimp [C2, C_sq]; positivity
  refine ⟨C1 + C2, add_pos hC1 hC2_pos, ?_⟩
  intro S hS L U hLU
  have hS_pos : 0 < S := by linarith only [hS]
  have hlogS_ge : (1 / 2 : ℝ) ≤ Real.log S := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact h2.trans (Real.log_le_log (by norm_num) hS)
  have hd1 : (CMGold.nrm (1 : 𝓞 K7) : ℝ) ≤ max 1 ((Real.log S) ^ (1 : ℝ)) := by
    rw [nrm_one, Nat.cast_one]; exact le_max_left _ _
  have h1 := hchar hS hLU one_ne_zero hd1 (1 : CMGold.QChar (1 : 𝓞 K7))
  have hsum_eq :
      (∑ x ∈ embBox L U,
        ((CMGold.wt x : ℂ) * CMGold.qCharEval (1 : CMGold.QChar (1 : 𝓞 K7)) x -
          if (1 : CMGold.QChar (1 : 𝓞 K7)) = 1 then (κ7 : ℂ) else 0)) =
      (((∑ x ∈ embBox L U, CMGold.wt x) - κ7 * ((embBox L U).card : ℝ) : ℝ) : ℂ) := by
    have hq1 : ∀ x : 𝓞 K7, CMGold.qCharEval (1 : CMGold.QChar (1 : 𝓞 K7)) x = 1 := fun x => by
      rw [CMGold.qCharEval_one_apply, ite_eq_left isCoprime_one_right]
    simp only [hq1, mul_one, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      mul_comm (κ7 : ℂ)]
  rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs] at h1
  have hLU_w : ∀ v, L v ≤ U v ∧ U v - L v ≤ c_hi * S := fun v =>
    ⟨(hLU v).2.1, by linarith only [(mul_pos hlo hS_pos).trans_le (hLU v).1, (hLU v).2.2]⟩
  have hcard := card_embBox_approx (by positivity : 0 ≤ c_hi * S) hLU_w
  have hvol_err :
      |κ7 * ((embBox L U).card : ℝ) - (κ7 / 7) * (∏ v : InfinitePlace K7, (U v - L v))| ≤
        C2 * S ^ 3 / (Real.log S) ^ A := by
    have hrw : κ7 * ((embBox L U).card : ℝ) - (κ7 / 7) * (∏ v : InfinitePlace K7, (U v - L v)) =
        κ7 * (((embBox L U).card : ℝ) - (∏ v : InfinitePlace K7, (U v - L v)) / 7) := by ring
    rw [hrw, abs_mul, abs_of_pos hκ_pos]
    have h1_le : (1 : ℝ) ≤ (c_hi * S) ^ 2 := by
      have hcS : 1 ≤ c_hi * S := one_le_mul_of_one_le_of_one_le hhi (by linarith only [hS])
      exact one_le_pow₀ hcS
    have h2 : 500 * (1 + (c_hi * S) ^ 2) ≤ 2000 * c_hi ^ 2 * (S ^ 2 * Real.log S) := by
      nlinarith [h1_le, hlogS_ge]
    calc κ7 * |((embBox L U).card : ℝ) - (∏ v : InfinitePlace K7, (U v - L v)) / 7|
        ≤ κ7 * (500 * (1 + (c_hi * S) ^ 2)) := mul_le_mul_of_nonneg_left hcard hκ_pos.le
      _ ≤ κ7 * (2000 * c_hi ^ 2 * (S ^ 2 * Real.log S)) := mul_le_mul_of_nonneg_left h2 hκ_pos.le
      _ = (2000 * κ7 * c_hi ^ 2) * (S ^ 2 * Real.log S) := by ring
      _ ≤ (2000 * κ7 * c_hi ^ 2) * (C_sq * S ^ 3 / (Real.log S) ^ A) :=
          mul_le_mul_of_nonneg_left (sq_mul_log_le_cube_div_log_rpow7 hS hA) (by positivity)
      _ = C2 * S ^ 3 / (Real.log S) ^ A := by dsimp [C2]; ring
  have htri :
      |(∑ x ∈ embBox L U, CMGold.wt x) - (κ7 / 7) * (∏ v : InfinitePlace K7, (U v - L v))| ≤
        |(∑ x ∈ embBox L U, CMGold.wt x) - κ7 * ((embBox L U).card : ℝ)| +
          |κ7 * ((embBox L U).card : ℝ) - (κ7 / 7) * (∏ v : InfinitePlace K7, (U v - L v))| := by
    simpa only [sub_add_sub_cancel] using
      abs_add_le ((∑ x ∈ embBox L U, CMGold.wt x) - κ7 * ((embBox L U).card : ℝ))
        (κ7 * ((embBox L U).card : ℝ) - (κ7 / 7) * (∏ v : InfinitePlace K7, (U v - L v)))
  calc |(∑ x ∈ embBox L U, CMGold.wt x) - (κ7 / 7) * (∏ v : InfinitePlace K7, (U v - L v))|
      ≤ C1 * S ^ 3 / (Real.log S) ^ A + C2 * S ^ 3 / (Real.log S) ^ A :=
        htri.trans (add_le_add h1 hvol_err)
    _ = (C1 + C2) * S ^ 3 / (Real.log S) ^ A := by ring

/-- Prime Number Theorem (von Mangoldt weight `CMGold.wt`) on any half-open sub-box
`subEmbBox L U closedHi`. -/
theorem subEmbBox_pnt_vm {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hhi : 1 ≤ c_hi) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : ℝ}, 2 ≤ S →
      ∀ {L U : InfinitePlace K7 → ℝ} (closedHi : InfinitePlace K7 → Bool),
      (∀ v, c_lo * S ≤ L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S) →
        |(∑ x ∈ subEmbBox L U closedHi, CMGold.wt x) -
          (κ7 / 7) * (∏ v : InfinitePlace K7, (U v - L v))| ≤
          C * S ^ 3 / (Real.log S) ^ A := by
  obtain ⟨C1, hC1, hpnt⟩ := embBox_pnt_vm hlo hhi A hA
  let C_sq : ℝ := ((⌈A⌉₊ + 2 : ℕ) : ℝ) ^ (⌈A⌉₊ + 2)
  let C2 : ℝ := 3000 * c_hi ^ 2 * (6 * Real.log c_hi + 3) * C_sq
  have _hlogc_nn : 0 ≤ Real.log c_hi := Real.log_nonneg hhi
  have hC2_nn : 0 ≤ C2 := by dsimp [C2, C_sq]; positivity
  refine ⟨C1 + C2, by linarith only [hC1, hC2_nn], ?_⟩
  intro S hS L U closedHi hLU
  have hS_pos : 0 < S := by linarith only [hS]
  have hLU_pos : ∀ v, 0 < L v ∧ L v ≤ U v ∧ U v ≤ c_hi * S := fun v =>
    ⟨(mul_pos hlo hS_pos).trans_le (hLU v).1, (hLU v).2.1, (hLU v).2.2⟩
  have hsub := subEmbBox_subset_embBox L U closedHi
  have hsplit : (∑ x ∈ subEmbBox L U closedHi, CMGold.wt x) -
        (κ7 / 7) * (∏ v : InfinitePlace K7, (U v - L v)) =
      ((∑ x ∈ embBox L U, CMGold.wt x) - (κ7 / 7) * (∏ v : InfinitePlace K7, (U v - L v))) -
        (∑ x ∈ embBox L U \ subEmbBox L U closedHi, CMGold.wt x) := by
    rw [← Finset.sum_sdiff hsub]; ring
  have hsdiff_nn : 0 ≤ ∑ x ∈ embBox L U \ subEmbBox L U closedHi, CMGold.wt x :=
    Finset.sum_nonneg fun _ _ => CMGold.vm_nonneg _
  have hsdiff_le : ∑ x ∈ embBox L U \ subEmbBox L U closedHi, CMGold.wt x ≤
      C2 * S ^ 3 / (Real.log S) ^ A := by
    calc ∑ x ∈ embBox L U \ subEmbBox L U closedHi, CMGold.wt x
        ≤ (3000 * c_hi ^ 2 * (6 * Real.log c_hi + 3)) * (S ^ 2 * Real.log S) :=
          sum_sdiff_subEmbBox_wt_le closedHi hS hhi hLU_pos
      _ ≤ (3000 * c_hi ^ 2 * (6 * Real.log c_hi + 3)) * (C_sq * S ^ 3 / (Real.log S) ^ A) :=
          mul_le_mul_of_nonneg_left (sq_mul_log_le_cube_div_log_rpow7 hS hA) (by positivity)
      _ = C2 * S ^ 3 / (Real.log S) ^ A := by dsimp [C2]; ring
  rw [hsplit]
  calc |((∑ x ∈ embBox L U, CMGold.wt x) - (κ7 / 7) * (∏ v : InfinitePlace K7, (U v - L v))) -
          (∑ x ∈ embBox L U \ subEmbBox L U closedHi, CMGold.wt x)|
      ≤ |(∑ x ∈ embBox L U, CMGold.wt x) - (κ7 / 7) * (∏ v : InfinitePlace K7, (U v - L v))| +
          |∑ x ∈ embBox L U \ subEmbBox L U closedHi, CMGold.wt x| := abs_sub _ _
    _ = |(∑ x ∈ embBox L U, CMGold.wt x) - (κ7 / 7) * (∏ v : InfinitePlace K7, (U v - L v))| +
          ∑ x ∈ embBox L U \ subEmbBox L U closedHi, CMGold.wt x := by rw [abs_of_nonneg hsdiff_nn]
    _ ≤ C1 * S ^ 3 / (Real.log S) ^ A + C2 * S ^ 3 / (Real.log S) ^ A :=
        (add_le_add (hpnt hS hLU) hsdiff_le)
    _ = (C1 + C2) * S ^ 3 / (Real.log S) ^ A := by ring


end Shanks7
end
