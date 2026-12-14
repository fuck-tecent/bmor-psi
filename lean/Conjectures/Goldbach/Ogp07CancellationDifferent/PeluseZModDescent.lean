import Mathlib
import Conjectures.Goldbach.Ogp07CancellationDifferent.PeluseZModBase

/-!
# Abstract Finite Cyclic-Group Degree Lowering on ZMod M (PeluseZModDescent)

Implements Astra 1038Z polynomial-free finite cyclic-group degree lowering on ZMod M
using two applications of certified Peluse.gcs_general (zero MeasureTheory, zero real-frequency
rounding, zero good-fiber lemmas, zero Main dependency):
1. zmod_degree_lowering_step:
   (gU M (r + 2) F) ^ (2 ^ r) <= eps + Omega.card * (gU M (r + 1) F) ^ (1 / 2 ^ (r + 1)).
2. zmod_descent_to_fourier: iterated descent from gU M s F (s >= 2) down to gU M 2 F
   and a large Fourier coefficient.
-/

namespace Conjectures.Goldbach.Ogp07.PeluseExt

open Finset
open Conjectures.Goldbach.Ogp07.Common (eC)
open scoped BigOperators Classical

noncomputable section

private lemma conjPow_star_comm (n : ℕ) (z : ℂ) :
    star (Peluse.conjPow n z) = Peluse.conjPow n (star z) := by
  unfold Peluse.conjPow
  split_ifs <;> rfl

/-! ### 3. Abstract Polynomial-Free `ZMod M` Degree-Lowering Lemma (Astra `1038Z` §1) -/

/-- Uniform-weight `ZMod M` specialization of certified `Peluse.gcs_general`. -/
lemma gcs_zmod {M r : ℕ} [NeZero M] (hr : 1 ≤ r)
    (f : (Fin r → ZMod M) → ℂ) (g : Fin r → (Fin r → ZMod M) → ℂ)
    (hg : ∀ i v, ‖g i v‖ ≤ 1)
    (hg_ind : ∀ i v₁ v₂, (∀ j, j ≠ i → v₁ j = v₂ j) → g i v₁ = g i v₂) :
    ‖((((M : ℝ) ^ r)⁻¹ : ℝ) : ℂ) * ∑ v : Fin r → ZMod M, f v * ∏ i : Fin r, g i v‖ ^ (2 ^ r) ≤
      (((((M : ℝ) ^ (2 * r))⁻¹ : ℝ) : ℂ) *
        ∑ v₀ : Fin r → ZMod M, ∑ v₁ : Fin r → ZMod M,
          ∏ ω : Fin r → Bool,
            Peluse.conjPow (Peluse.boolWeight ω) (f (fun i => if ω i then v₁ i else v₀ i))).re := by
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hBase := Peluse.gcs_general (α := ZMod M) hr
    (fun _ : Fin r => (Finset.univ : Finset (ZMod M)))
    (fun _ _ => (M : ℝ)⁻¹)
    (fun _ _ => inv_nonneg.mpr hMPos.le)
    (fun _ => by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_inv_cancel₀ hMPos.ne'])
    f g hg hg_ind
  have hPiUniv : Fintype.piFinset (fun _ : Fin r => (Finset.univ : Finset (ZMod M))) = Finset.univ := by
    ext v; simp
  rw [hPiUniv] at hBase
  have hProd1 : (∏ _i : Fin r, (M : ℝ)⁻¹) = ((M : ℝ) ^ r)⁻¹ := by
    simp [Finset.prod_const]
  have hProd2 : (∏ _i : Fin r, (M : ℝ)⁻¹ * (M : ℝ)⁻¹) = ((M : ℝ) ^ (2 * r))⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, inv_pow, ← mul_inv,
      ← pow_add, show r + r = 2 * r by ring]
  simp_rw [hProd1, hProd2, ← Finset.mul_sum] at hBase
  exact hBase

/-- First coordinate where `ω : Fin r → Bool` takes value `b` (assuming `ω ≠ fun _ => !b`). -/
private def firstIdxWith {r : ℕ} (b : Bool) (ω : Fin r → Bool) (h : ∃ i, ω i = b) : Fin r :=
  Finset.min' (Finset.univ.filter fun i : Fin r => ω i = b)
    (by rcases h with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

private lemma firstIdxWith_spec {r : ℕ} (b : Bool) (ω : Fin r → Bool) (h : ∃ i, ω i = b) :
    ω (firstIdxWith b ω h) = b := by
  unfold firstIdxWith
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun i : Fin r => ω i = b) _)).2

/-- Box alternating sum `□φ(h₀, h₁) = ∑_{ω : Fin r → Bool} (if Even |ω| then φ(h^ω) else -φ(h^ω))`. -/
def boxAltSum {M r : ℕ} (φ : (Fin r → ZMod M) → ZMod M) (h₀ h₁ : Fin r → ZMod M) : ZMod M :=
  ∑ ω : Fin r → Bool,
    if Even (Peluse.boolWeight ω) then φ (fun i => if ω i then h₁ i else h₀ i)
    else -φ (fun i => if ω i then h₁ i else h₀ i)

/-- **Step 1 of Astra `1038Z` §1**: Applying `gcs_zmod` once to `T = E_h |A(h)|²` expands only
the all-`true` vertex `F(x + ∑ h_i) = E_y g_y`, yielding
`T ^ (2^r) ≤ E_{h₀, h₁} (∏_ω ‖A(h^ω)‖) * ‖(Γ_{h₁ - h₀})̂ (s_r • □φ(h₀, h₁))‖`. -/
private lemma zmod_dl_step1 {M r : ℕ} [NeZero M] (hr : 1 ≤ r)
    {ι : Type*} (Y : Finset ι) (hY : Y.Nonempty)
    (g : ι → ZMod M → ℂ) (hg : ∀ y ∈ Y, ∀ x, ‖g y x‖ ≤ 1)
    (φ : (Fin r → ZMod M) → ZMod M) :
    let F : ZMod M → ℂ := fun x => (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, g y x
    let A : (Fin r → ZMod M) → ℂ := fun h => zHat M (zDelta h F) (φ h)
    let T : ℝ := ((M : ℝ) ^ r)⁻¹ * ∑ h : Fin r → ZMod M, ‖A h‖ ^ 2
    let Γ : (Fin r → ZMod M) → ZMod M → ℂ := fun k x =>
      (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, zDelta k (g y) x
    T ^ (2 ^ r) ≤
      ((M : ℝ) ^ (2 * r))⁻¹ *
        ∑ h₀ : Fin r → ZMod M, ∑ h₁ : Fin r → ZMod M,
          (∏ ω : Fin r → Bool, ‖A (fun i => if ω i then h₁ i else h₀ i)‖) *
            ‖zHat M (Γ (h₁ - h₀)) (if Even r then boxAltSum φ h₀ h₁ else -boxAltSum φ h₀ h₁)‖ := by
  intro F A T Γ
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hYPos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hY.card_pos
  have hF1 : ∀ x : ZMod M, ‖F x‖ ≤ 1 := fun x => by
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hYPos.le)]
    calc
      (Y.card : ℝ)⁻¹ * ‖∑ y ∈ Y, g y x‖ ≤ (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, ‖g y x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hYPos.le)
      _ ≤ (Y.card : ℝ)⁻¹ * ∑ _y ∈ Y, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => hg y hy x) (inv_nonneg.mpr hYPos.le)
      _ = 1 := by simp [inv_mul_cancel₀ hYPos.ne']
  let ω₁ : Fin r → Bool := fun _ => true
  have hWeightTop : Peluse.boolWeight ω₁ = r := by
    unfold Peluse.boolWeight
    simp [ω₁]
  -- Partition `ω ≠ ω₁` by `firstIdxWith false` into `r` missing-coordinate `1`-bounded factors!
  let Gfac (x : ZMod M) (i : Fin r) (h : Fin r → ZMod M) : ℂ :=
    ∏ ω ∈ Finset.univ.filter (fun ω : Fin r → Bool =>
        ∃ hEx : ∃ j, ω j = false, firstIdxWith false ω hEx = i),
      Peluse.conjPow (Peluse.boolWeight ω) (F (x + ∑ j : Fin r, if ω j then h j else 0))
  have hGfac_le : ∀ x i h, ‖Gfac x i h‖ ≤ 1 := fun x i h => by
    unfold Gfac
    have hProd : ∀ S : Finset (Fin r → Bool),
        ‖∏ ω ∈ S, Peluse.conjPow (Peluse.boolWeight ω) (F (x + ∑ j : Fin r, if ω j then h j else 0))‖ ≤ 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, norm_mul, Peluse.norm_conjPow]
        exact (mul_le_mul (hF1 _) ih (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    exact hProd _
  have hGfac_ind : ∀ x i h₁ h₂, (∀ j, j ≠ i → h₁ j = h₂ j) → Gfac x i h₁ = Gfac x i h₂ := by
    intro x i h₁ h₂ hEq
    unfold Gfac
    refine Finset.prod_congr rfl fun ω hω => ?_
    rcases (Finset.mem_filter.mp hω).2 with ⟨hEx, hFirst⟩
    have hFalse : ω i = false := by rw [← hFirst]; exact firstIdxWith_spec false ω hEx
    congr 3
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp [hFalse]
    · rw [hEq j hji]
  have hDeltaSplit : ∀ (x : ZMod M) (h : Fin r → ZMod M),
      zDelta h F x =
        Peluse.conjPow r (F (x + ∑ j : Fin r, h j)) * ∏ i : Fin r, Gfac x i h := by
    intro x h
    unfold zDelta
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ω₁)]
    congr 1
    · rw [hWeightTop]; simp [ω₁]
    · let tag : (Fin r → Bool) → Fin r := fun ω =>
        if hEx : ∃ j, ω j = false then firstIdxWith false ω hEx else ⟨0, by omega⟩
      have hFib := (Finset.prod_fiberwise_of_maps_to (s := Finset.univ.erase ω₁)
        (t := (Finset.univ : Finset (Fin r))) (g := tag)
        (f := fun ω => Peluse.conjPow (Peluse.boolWeight ω) (F (x + ∑ j : Fin r, if ω j then h j else 0)))
        (fun _ _ => Finset.mem_univ _)).symm
      rw [hFib]
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold Gfac
      congr 1
      ext ω
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, tag]
      constructor
      · rintro ⟨hNe, hTag⟩
        have hEx : ∃ j, ω j = false := by
          by_contra hAll
          apply hNe; ext j
          cases hωj : ω j
          · exact absurd ⟨j, hωj⟩ hAll
          · rfl
        simp only [eq_true hEx, ↓reduceDIte] at hTag
        exact ⟨hEx, hTag⟩
      · rintro ⟨hEx, hFirst⟩
        have hNe : ω ≠ ω₁ := by
          rcases hEx with ⟨j, hj⟩
          intro hEq; rw [hEq] at hj; simp [ω₁] at hj
        exact ⟨hNe, by simp only [eq_true hEx, ↓reduceDIte]; exact hFirst⟩
  -- Rewrite `T` as `E_{x, y} E_h f_{x, y}(h) * ∏_i Gfac x i h`
  let fxy (x : ZMod M) (y : ι) (h : Fin r → ZMod M) : ℂ :=
    star (A h) * zChar M (-φ h) x * Peluse.conjPow r (g y (x + ∑ j : Fin r, h j))
  have hT_eq : (T : ℂ) =
      (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y,
        ((((M : ℝ) ^ r)⁻¹ : ℝ) : ℂ) * ∑ h : Fin r → ZMod M, fxy x y h * ∏ i : Fin r, Gfac x i h := by
    have hT_c : (T : ℂ) =
        ((((M : ℝ) ^ r)⁻¹ : ℝ) : ℂ) * ∑ h : Fin r → ZMod M,
          star (A h) * ((((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, zDelta h F x * zChar M (-φ h) x) := by
      dsimp [T]
      rw [Complex.ofReal_mul, Complex.ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      have h1 : ((‖A h‖ ^ 2 : ℝ) : ℂ) = star (A h) * A h := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1]; rfl
    have hConjF : ∀ (z : ZMod M), Peluse.conjPow r (F z) =
        (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, Peluse.conjPow r (g y z) := fun z => by
      dsimp [F]
      unfold Peluse.conjPow
      split_ifs
      · rfl
      · rw [star_mul', star_sum, Complex.star_def, Complex.conj_ofReal]
    rw [hT_c]
    calc
      ((((M : ℝ) ^ r)⁻¹ : ℝ) : ℂ) * ∑ h : Fin r → ZMod M,
          star (A h) * ((((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, zDelta h F x * zChar M (-φ h) x)
          = ((((M : ℝ) ^ r)⁻¹ : ℝ) : ℂ) * ((((M : ℝ)⁻¹ : ℝ) : ℂ) * ((((Y.card : ℝ)⁻¹ : ℝ) : ℂ) *
              ∑ h : Fin r → ZMod M, ∑ x : ZMod M, ∑ y ∈ Y,
                fxy x y h * ∏ i : Fin r, Gfac x i h)) := by
            congr 1
            rw [Finset.mul_sum (a := (((Y.card : ℝ)⁻¹ : ℝ) : ℂ)),
              Finset.mul_sum (a := (((M : ℝ)⁻¹ : ℝ) : ℂ))]
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.mul_sum (a := (((Y.card : ℝ)⁻¹ : ℝ) : ℂ)),
              Finset.mul_sum (a := (((M : ℝ)⁻¹ : ℝ) : ℂ)),
              Finset.mul_sum (a := (((M : ℝ)⁻¹ : ℝ) : ℂ)),
              Finset.mul_sum (a := star (A h))]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hDeltaSplit x h, hConjF]
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => by dsimp [fxy]; ring
      _ = (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y,
            ((((M : ℝ) ^ r)⁻¹ : ℝ) : ℂ) * ∑ h : Fin r → ZMod M, fxy x y h * ∏ i : Fin r, Gfac x i h := by
            rw [Finset.sum_comm]
            have hSwap2 :
                ∑ x : ZMod M, ∑ h : Fin r → ZMod M, ∑ y ∈ Y, fxy x y h * ∏ i : Fin r, Gfac x i h =
                  ∑ x : ZMod M, ∑ y ∈ Y, ∑ h : Fin r → ZMod M, fxy x y h * ∏ i : Fin r, Gfac x i h :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
            rw [hSwap2]
            rw [Finset.mul_sum (a := (((Y.card : ℝ)⁻¹ : ℝ) : ℂ)),
              Finset.mul_sum (a := (((M : ℝ)⁻¹ : ℝ) : ℂ)),
              Finset.mul_sum (a := ((((M : ℝ) ^ r)⁻¹ : ℝ) : ℂ)),
              Finset.mul_sum (a := (((M : ℝ)⁻¹ : ℝ) : ℂ))]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum (a := (((Y.card : ℝ)⁻¹ : ℝ) : ℂ)),
              Finset.mul_sum (a := (((M : ℝ)⁻¹ : ℝ) : ℂ)),
              Finset.mul_sum (a := ((((M : ℝ) ^ r)⁻¹ : ℝ) : ℂ)),
              Finset.mul_sum (a := (((Y.card : ℝ)⁻¹ : ℝ) : ℂ)),
              Finset.mul_sum (a := (((M : ℝ)⁻¹ : ℝ) : ℂ))]
            refine Finset.sum_congr rfl fun y _ => by ring
  -- Step 1b: Triangle inequality + Jensen `(E_{x,y} u)^{2^r} ≤ E_{x,y} u^{2^r}` + `gcs_zmod`!
  have hT0 : 0 ≤ T := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let innerSum (x : ZMod M) (y : ι) : ℂ :=
    ((((M : ℝ) ^ r)⁻¹ : ℝ) : ℂ) * ∑ h : Fin r → ZMod M, fxy x y h * ∏ i : Fin r, Gfac x i h
  have hT_le_avg : T ≤ (M : ℝ)⁻¹ * ∑ x : ZMod M, (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, ‖innerSum x y‖ := by
    have hNormT : ‖(T : ℂ)‖ = T := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT0]
    rw [← hNormT, hT_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hMPos.le)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_))
      (inv_nonneg.mpr hMPos.le)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hYPos.le)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hYPos.le)
  have hJensen :
      T ^ (2 ^ r) ≤ (M : ℝ)⁻¹ * ∑ x : ZMod M, (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, ‖innerSum x y‖ ^ (2 ^ r) := by
    have hJ1 := Peluse.sum_mul_pow_le_of_prob (Finset.univ : Finset (ZMod M)) (fun _ => (M : ℝ)⁻¹)
      (fun _ _ => inv_nonneg.mpr hMPos.le)
      (by simp [Finset.sum_const])
      (fun x => (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, ‖innerSum x y‖)
      (fun x _ => mul_nonneg (inv_nonneg.mpr hYPos.le) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
      (2 ^ r)
    have hL1 : ∑ x : ZMod M, (M : ℝ)⁻¹ * ((Y.card : ℝ)⁻¹ * ∑ y ∈ Y, ‖innerSum x y‖) =
        (M : ℝ)⁻¹ * ∑ x : ZMod M, (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, ‖innerSum x y‖ :=
      (Finset.mul_sum _ _ _).symm
    have hR1 : ∑ x : ZMod M, (M : ℝ)⁻¹ * ((Y.card : ℝ)⁻¹ * ∑ y ∈ Y, ‖innerSum x y‖) ^ (2 ^ r) =
        (M : ℝ)⁻¹ * ∑ x : ZMod M, ((Y.card : ℝ)⁻¹ * ∑ y ∈ Y, ‖innerSum x y‖) ^ (2 ^ r) :=
      (Finset.mul_sum _ _ _).symm
    rw [hL1, hR1] at hJ1
    refine (pow_le_pow_left₀ hT0 hT_le_avg (2 ^ r)).trans (hJ1.trans ?_)
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (inv_nonneg.mpr hMPos.le)
    have hJ2 := Peluse.sum_mul_pow_le_of_prob Y (fun _ => (Y.card : ℝ)⁻¹)
      (fun _ _ => inv_nonneg.mpr hYPos.le)
      (by simp only [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hYPos.ne'])
      (fun y => ‖innerSum x y‖) (fun _ _ => norm_nonneg _) (2 ^ r)
    have hL2 : ∑ y ∈ Y, (Y.card : ℝ)⁻¹ * ‖innerSum x y‖ = (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, ‖innerSum x y‖ :=
      (Finset.mul_sum _ _ _).symm
    have hR2 : ∑ y ∈ Y, (Y.card : ℝ)⁻¹ * ‖innerSum x y‖ ^ (2 ^ r) =
        (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, ‖innerSum x y‖ ^ (2 ^ r) :=
      (Finset.mul_sum _ _ _).symm
    rw [hL2, hR2] at hJ2
    exact hJ2
  -- Apply `gcs_zmod` for each fixed `(x, y)`
  have hGCS : ∀ x : ZMod M, ∀ y ∈ Y,
      ‖innerSum x y‖ ^ (2 ^ r) ≤
        (((((M : ℝ) ^ (2 * r))⁻¹ : ℝ) : ℂ) *
          ∑ h₀ : Fin r → ZMod M, ∑ h₁ : Fin r → ZMod M,
            ∏ ω : Fin r → Bool,
              Peluse.conjPow (Peluse.boolWeight ω) (fxy x y (fun i => if ω i then h₁ i else h₀ i))).re :=
    fun x y _ => gcs_zmod hr (fxy x y) (Gfac x) (hGfac_le x) (hGfac_ind x)
  have hAfterGCS :
      T ^ (2 ^ r) ≤
        ((((M : ℝ) ^ (2 * r))⁻¹ : ℝ) *
          ∑ h₀ : Fin r → ZMod M, ∑ h₁ : Fin r → ZMod M,
            ((((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y,
              ∏ ω : Fin r → Bool,
                Peluse.conjPow (Peluse.boolWeight ω) (fxy x y (fun i => if ω i then h₁ i else h₀ i))).re) := by
    have hStep := hJensen.trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => hGCS x y hy) (inv_nonneg.mpr hYPos.le))
        (inv_nonneg.mpr hMPos.le))
    refine hStep.trans_eq ?_
    have hMoveRe : ∀ x : ZMod M, ∀ y : ι,
        (((((M : ℝ) ^ (2 * r))⁻¹ : ℝ) : ℂ) *
          ∑ h₀ : Fin r → ZMod M, ∑ h₁ : Fin r → ZMod M,
            ∏ ω : Fin r → Bool,
              Peluse.conjPow (Peluse.boolWeight ω) (fxy x y (fun i => if ω i then h₁ i else h₀ i))).re =
        ((M : ℝ) ^ (2 * r))⁻¹ *
          ∑ h₀ : Fin r → ZMod M, ∑ h₁ : Fin r → ZMod M,
            (∏ ω : Fin r → Bool,
              Peluse.conjPow (Peluse.boolWeight ω) (fxy x y (fun i => if ω i then h₁ i else h₀ i))).re := by
      intro x y
      rw [Complex.re_ofReal_mul, Complex.re_sum]
      congr 1; exact Finset.sum_congr rfl fun h₀ _ => Complex.re_sum _ _
    simp_rw [hMoveRe]
    have hReAvg (h₀ h₁ : Fin r → ZMod M) :
        ((((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y,
            ∏ ω : Fin r → Bool,
              Peluse.conjPow (Peluse.boolWeight ω) (fxy x y (fun i => if ω i then h₁ i else h₀ i))).re =
          (M : ℝ)⁻¹ * ∑ x : ZMod M, (Y.card : ℝ)⁻¹ * ∑ y ∈ Y,
            (∏ ω : Fin r → Bool,
              Peluse.conjPow (Peluse.boolWeight ω) (fxy x y (fun i => if ω i then h₁ i else h₀ i))).re := by
      rw [Complex.re_ofReal_mul, Complex.re_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.re_ofReal_mul, Complex.re_sum]
    simp_rw [hReAvg]
    have hSwap :
        (M : ℝ)⁻¹ * ∑ x : ZMod M, (Y.card : ℝ)⁻¹ * ∑ y ∈ Y,
          ((M : ℝ) ^ (2 * r))⁻¹ * ∑ h₀ : Fin r → ZMod M, ∑ h₁ : Fin r → ZMod M,
            (∏ ω : Fin r → Bool,
              Peluse.conjPow (Peluse.boolWeight ω) (fxy x y (fun i => if ω i then h₁ i else h₀ i))).re =
        ((M : ℝ) ^ (2 * r))⁻¹ * ∑ h₀ : Fin r → ZMod M, ∑ h₁ : Fin r → ZMod M,
          (M : ℝ)⁻¹ * ∑ x : ZMod M, (Y.card : ℝ)⁻¹ * ∑ y ∈ Y,
            (∏ ω : Fin r → Bool,
              Peluse.conjPow (Peluse.boolWeight ω) (fxy x y (fun i => if ω i then h₁ i else h₀ i))).re := by
      have h1 : ∀ x : ZMod M,
          (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, ((M : ℝ) ^ (2 * r))⁻¹ *
            ∑ h₀ : Fin r → ZMod M, ∑ h₁ : Fin r → ZMod M,
              (∏ ω : Fin r → Bool,
                Peluse.conjPow (Peluse.boolWeight ω) (fxy x y (fun i => if ω i then h₁ i else h₀ i))).re =
          ((M : ℝ) ^ (2 * r))⁻¹ * ∑ h₀ : Fin r → ZMod M, ∑ h₁ : Fin r → ZMod M,
            (Y.card : ℝ)⁻¹ * ∑ y ∈ Y,
              (∏ ω : Fin r → Bool,
                Peluse.conjPow (Peluse.boolWeight ω) (fxy x y (fun i => if ω i then h₁ i else h₀ i))).re := by
        intro x
        rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₀ _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
      simp_rw [h1]
      rw [← Finset.mul_sum, mul_left_comm]
      congr 1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₀ _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
    exact hSwap
  -- Step 1c: Simplify the `(x, y)` average for each `(h₀, h₁)` BEFORE taking norm!
  refine hAfterGCS.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h₀ _ =>
    Finset.sum_le_sum fun h₁ _ => ?_) (by positivity))
  refine (Complex.re_le_norm _).trans ?_
  let Aprod : ℂ := ∏ ω : Fin r → Bool,
    Peluse.conjPow (Peluse.boolWeight ω) (star (A (fun i => if ω i then h₁ i else h₀ i)))
  have hNormAprod : ‖Aprod‖ = ∏ ω : Fin r → Bool, ‖A (fun i => if ω i then h₁ i else h₀ i)‖ := by
    dsimp [Aprod]
    rw [norm_prod]
    refine Finset.prod_congr rfl fun ω _ => ?_
    rw [Peluse.norm_conjPow, Complex.norm_conj]
  have hFactor :
      (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y,
          ∏ ω : Fin r → Bool,
            Peluse.conjPow (Peluse.boolWeight ω) (fxy x y (fun i => if ω i then h₁ i else h₀ i)) =
        Aprod * zChar M (boxAltSum φ h₀ h₁) (∑ i : Fin r, h₀ i) *
          (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ z : ZMod M,
            zChar M (-boxAltSum φ h₀ h₁) z * Peluse.conjPow r (Γ (h₁ - h₀) z) := by
    have hTerm (x : ZMod M) (y : ι) :
        ∏ ω : Fin r → Bool,
            Peluse.conjPow (Peluse.boolWeight ω) (fxy x y (fun i => if ω i then h₁ i else h₀ i)) =
          Aprod * zChar M (-boxAltSum φ h₀ h₁) x *
            Peluse.conjPow r (zDelta (h₁ - h₀) (g y) (x + ∑ i : Fin r, h₀ i)) := by
      dsimp [fxy, Aprod]
      simp_rw [Peluse.conjPow_mul, Finset.prod_mul_distrib]
      congr 1
      · congr 1
        have hCharProd :
            ∏ ω : Fin r → Bool,
                Peluse.conjPow (Peluse.boolWeight ω) (zChar M (-φ (fun i => if ω i then h₁ i else h₀ i)) x) =
              zChar M (-boxAltSum φ h₀ h₁) x := by
          unfold boxAltSum
          rw [← Finset.sum_neg_distrib, zChar_sum_left]
          refine Finset.prod_congr rfl fun ω _ => ?_
          rw [zChar_conjPow]
          by_cases he : Even (Peluse.boolWeight ω)
          · simp only [eq_true he, ↓reduceIte]
          · simp only [eq_false he, ↓reduceIte, neg_neg]
        exact hCharProd
      · unfold zDelta
        rw [Peluse.conjPow_prod]
        refine Finset.prod_congr rfl fun ω _ => ?_
        rw [← Peluse.conjPow_add, ← Peluse.conjPow_add, Nat.add_comm]
        congr 2
        have hShift :
            x + ∑ i : Fin r, (if ω i then h₁ i else h₀ i) =
              (x + ∑ i : Fin r, h₀ i) + ∑ i : Fin r, (if ω i then (h₁ - h₀) i else 0) := by
          rw [add_assoc, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          cases ω i <;> simp [Pi.sub_apply]
        rw [hShift]
    simp_rw [hTerm]
    have hPullY (x : ZMod M) :
        (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y,
            Aprod * zChar M (-boxAltSum φ h₀ h₁) x *
              Peluse.conjPow r (zDelta (h₁ - h₀) (g y) (x + ∑ i : Fin r, h₀ i)) =
          Aprod * (zChar M (-boxAltSum φ h₀ h₁) x *
            Peluse.conjPow r (Γ (h₁ - h₀) (x + ∑ i : Fin r, h₀ i))) := by
      have hConjΓ (z : ZMod M) : Peluse.conjPow r (Γ (h₁ - h₀) z) =
          (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, Peluse.conjPow r (zDelta (h₁ - h₀) (g y) z) := by
        dsimp [Γ]
        unfold Peluse.conjPow
        split_ifs
        · rfl
        · rw [star_mul', star_sum, Complex.star_def, Complex.conj_ofReal]
      rw [hConjΓ, ← Finset.mul_sum]
      ring
    simp_rw [hPullY]
    rw [← Finset.mul_sum]
    have hShiftX :
        ∑ x : ZMod M, zChar M (-boxAltSum φ h₀ h₁) x * Peluse.conjPow r (Γ (h₁ - h₀) (x + ∑ i : Fin r, h₀ i)) =
          zChar M (boxAltSum φ h₀ h₁) (∑ i : Fin r, h₀ i) *
            ∑ z : ZMod M, zChar M (-boxAltSum φ h₀ h₁) z * Peluse.conjPow r (Γ (h₁ - h₀) z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => x + ∑ i : Fin r, h₀ i)
        (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => add_right_cancel h)
        (fun z _ => ⟨z - ∑ i : Fin r, h₀ i, Finset.mem_univ _, sub_add_cancel _ _⟩)
        (fun x _ => ?_)
      have hCh : zChar M (boxAltSum φ h₀ h₁) (∑ i : Fin r, h₀ i) *
          zChar M (-boxAltSum φ h₀ h₁) (x + ∑ i : Fin r, h₀ i) =
          zChar M (-boxAltSum φ h₀ h₁) x := by
        rw [zChar_add_right, mul_left_comm, ← zChar_add_left, add_neg_cancel, zChar_zero_left, mul_one]
      rw [← hCh]; ring
    rw [hShiftX]; ring
  rw [hFactor]
  have hHatNorm :
      ‖(((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ z : ZMod M,
          zChar M (-boxAltSum φ h₀ h₁) z * Peluse.conjPow r (Γ (h₁ - h₀) z)‖ =
        ‖zHat M (Γ (h₁ - h₀)) (if Even r then boxAltSum φ h₀ h₁ else -boxAltSum φ h₀ h₁)‖ := by
    by_cases hrE : Even r
    · simp only [eq_true hrE, ↓reduceIte, Peluse.conjPow]
      unfold zHat
      congr 2; exact Finset.sum_congr rfl fun z _ => mul_comm _ _
    · simp only [eq_false hrE, ↓reduceIte, Peluse.conjPow]
      have h1 :
          (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ z : ZMod M, zChar M (-boxAltSum φ h₀ h₁) z * star (Γ (h₁ - h₀) z) =
            star (zHat M (Γ (h₁ - h₀)) (-boxAltSum φ h₀ h₁)) := by
        rw [← zHat_conj]
        unfold zHat
        congr 1; exact Finset.sum_congr rfl fun z _ => mul_comm _ _
      rw [h1, norm_star]
  have hNormProd :
      ‖Aprod * zChar M (boxAltSum φ h₀ h₁) (∑ i : Fin r, h₀ i) *
          (((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ z : ZMod M,
            zChar M (-boxAltSum φ h₀ h₁) z * Peluse.conjPow r (Γ (h₁ - h₀) z)‖ =
        ‖Aprod‖ * ‖(((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ z : ZMod M,
          zChar M (-boxAltSum φ h₀ h₁) z * Peluse.conjPow r (Γ (h₁ - h₀) z)‖ := by
    rw [mul_assoc (Aprod * zChar M (boxAltSum φ h₀ h₁) (∑ i : Fin r, h₀ i)),
      norm_mul, norm_mul, norm_zChar, mul_one]
  rw [hNormProd, hNormAprod, hHatNorm]

/-- **Step 3 of Astra `1038Z` §1**: Second application of `gcs_zmod` removing a decomposable
phase `ψ(h₀) = b - ∑_{ω ≠ 0} (±) φ(h^ω)` from `B = E_{h₀} ‖E_x (Δ_{h₀} F)(x) χ_{-ψ(h₀)}(x)‖²`,
giving `B ^ (2^r) ≤ gU M (r + 1) F`. -/
private lemma zmod_dl_step3 {M r : ℕ} [NeZero M] (hr : 1 ≤ r)
    {F : ZMod M → ℂ} (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (φ : (Fin r → ZMod M) → ZMod M) (h₁ : Fin r → ZMod M) (b : ZMod M) :
    let ω₀ : Fin r → Bool := fun _ => false
    let ψ : (Fin r → ZMod M) → ZMod M := fun h₀ =>
      b - ∑ ω ∈ Finset.univ.erase ω₀,
        if Even (Peluse.boolWeight ω) then φ (fun i => if ω i then h₁ i else h₀ i)
        else -φ (fun i => if ω i then h₁ i else h₀ i)
    let B : ℝ := ((M : ℝ) ^ r)⁻¹ * ∑ h₀ : Fin r → ZMod M, ‖zHat M (zDelta h₀ F) (ψ h₀)‖ ^ 2
    B ^ (2 ^ r) ≤ gU M (r + 1) F := by
  intro ω₀ ψ B
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  let ω₁ : Fin r → Bool := fun _ => true
  have hWeightTop : Peluse.boolWeight ω₁ = r := by unfold Peluse.boolWeight; simp [ω₁]
  -- Expand `B = E_{x, t} E_{h₀} (Δ_{h₀} (Δ_t F))(x) * χ_{ψ(h₀)}(t)`
  have hB_eq : (B : ℂ) =
      ((((M : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, ∑ t : ZMod M,
        ((((M : ℝ) ^ r)⁻¹ : ℝ) : ℂ) * ∑ h₀ : Fin r → ZMod M,
          zDelta h₀ (zDelta1 t F) x * zChar M (ψ h₀) t := by
    have hEachH (h₀ : Fin r → ZMod M) :
        ((‖zHat M (zDelta h₀ F) (ψ h₀)‖ ^ 2 : ℝ) : ℂ) =
          ((((M : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, ∑ t : ZMod M,
            zDelta h₀ (zDelta1 t F) x * zChar M (ψ h₀) t := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
      unfold zHat
      rw [star_mul', star_sum]
      have hScM : star ((((M : ℝ)⁻¹ : ℝ) : ℂ)) = (((M : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      rw [hScM]
      have hSqInv : ((((M : ℝ)⁻¹ : ℝ) : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ)) =
          ((((M : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
        simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]; ring
      calc
        ((((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ x : ZMod M, zDelta h₀ F x * zChar M (-ψ h₀) x) *
            ((((M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y : ZMod M, star (zDelta h₀ F y * zChar M (-ψ h₀) y))
            = ((((M : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
                ∑ x : ZMod M, ∑ y : ZMod M,
                  (zDelta h₀ F x * star (zDelta h₀ F y)) * zChar M (ψ h₀) (y - x) := by
              rw [← hSqInv]
              calc
                _ = ((((M : ℝ)⁻¹ : ℝ) : ℂ) * (((M : ℝ)⁻¹ : ℝ) : ℂ)) *
                      ((∑ x : ZMod M, zDelta h₀ F x * zChar M (-ψ h₀) x) *
                        (∑ y : ZMod M, star (zDelta h₀ F y * zChar M (-ψ h₀) y))) := by ring
                _ = _ := by
                      congr 1; rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun x _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun y _ => ?_
                      rw [star_mul', ← zChar_neg_left, neg_neg, zChar_sub_right, zChar_neg_left]
                      ring
        _ = ((((M : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
              ∑ x : ZMod M, ∑ t : ZMod M, zDelta h₀ (zDelta1 t F) x * zChar M (ψ h₀) t := by
              refine congrArg (((((M : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ·) ?_
              refine Finset.sum_congr rfl fun x _ => ?_
              refine Finset.sum_bij (fun y _ => y - x) (fun _ _ => Finset.mem_univ _)
                (fun a _ b _ h => sub_left_inj.mp h) (fun t _ => ⟨x + t, Finset.mem_univ _, by ring⟩)
                (fun y _ => ?_)
              refine congrArg (· * zChar M (ψ h₀) (y - x)) ?_
              have hComm : zDelta h₀ F x * star (zDelta h₀ F (x + (y - x))) =
                  zDelta h₀ (zDelta1 (y - x) F) x := by
                unfold zDelta zDelta1
                rw [star_prod, ← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun ω _ => ?_
                rw [Peluse.conjPow_mul, conjPow_star_comm]
                congr 3; ring
              have hyEq : x + (y - x) = y := by ring
              rw [← hComm, hyEq]
    dsimp [B]
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    simp_rw [hEachH]
    rw [← Finset.mul_sum, mul_left_comm]
    refine congrArg (((((M : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ·) ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
  -- Split `zDelta h₀ (zDelta1 t F) x * zChar M (ψ h₀) t` into `f_{x,t}(h₀) * ∏_i G'_{x,t,i}(h₀)`!
  let fxt (x t : ZMod M) (h₀ : Fin r → ZMod M) : ℂ :=
    Peluse.conjPow r (zDelta1 t F (x + ∑ j : Fin r, h₀ j))
  let G1 (x t : ZMod M) (i : Fin r) (h₀ : Fin r → ZMod M) : ℂ :=
    ∏ ω ∈ Finset.univ.filter (fun ω : Fin r → Bool =>
        ∃ hEx : ∃ j, ω j = false, firstIdxWith false ω hEx = i),
      Peluse.conjPow (Peluse.boolWeight ω) (zDelta1 t F (x + ∑ j : Fin r, if ω j then h₀ j else 0))
  let G2 (t : ZMod M) (i : Fin r) (h₀ : Fin r → ZMod M) : ℂ :=
    ∏ ω ∈ Finset.univ.filter (fun ω : Fin r → Bool =>
        ∃ hEx : ∃ j, ω j = true, firstIdxWith true ω hEx = i),
      zChar M (if Even (Peluse.boolWeight ω) then -φ (fun j => if ω j then h₁ j else h₀ j)
        else φ (fun j => if ω j then h₁ j else h₀ j)) t
  let Gtot (x t : ZMod M) (i : Fin r) (h₀ : Fin r → ZMod M) : ℂ :=
    G1 x t i h₀ * G2 t i h₀
  have hD1_le : ∀ t z, ‖zDelta1 t F z‖ ≤ 1 := fun t z => by
    unfold zDelta1; rw [norm_mul, norm_star]
    exact (mul_le_mul (hF1 z) (hF1 (z + t)) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hGtot_le : ∀ x t i h₀, ‖Gtot x t i h₀‖ ≤ 1 := fun x t i h₀ => by
    unfold Gtot G1 G2
    rw [norm_mul]
    have h1 : ∀ S : Finset (Fin r → Bool),
        ‖∏ ω ∈ S, Peluse.conjPow (Peluse.boolWeight ω) (zDelta1 t F (x + ∑ j : Fin r, if ω j then h₀ j else 0))‖ ≤ 1 := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, norm_mul, Peluse.norm_conjPow]
        exact (mul_le_mul (hD1_le t _) ih (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have h2 : ∀ S : Finset (Fin r → Bool),
        ‖∏ ω ∈ S, zChar M (if Even (Peluse.boolWeight ω) then -φ (fun j => if ω j then h₁ j else h₀ j)
          else φ (fun j => if ω j then h₁ j else h₀ j)) t‖ ≤ 1 := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, norm_mul, norm_zChar, one_mul]; exact ih
    exact (mul_le_mul (h1 _) (h2 _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hGtot_ind : ∀ x t i u v, (∀ j, j ≠ i → u j = v j) → Gtot x t i u = Gtot x t i v := by
    intro x t i u v hEq
    dsimp only [Gtot]
    refine congrArg₂ (· * ·) ?_ ?_
    · dsimp only [G1]
      refine Finset.prod_congr rfl fun ω hω => ?_
      rcases (Finset.mem_filter.mp hω).2 with ⟨hEx, hFirst⟩
      have hF : ω i = false := by rw [← hFirst]; exact firstIdxWith_spec false ω hEx
      congr 3; refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : j = i
      · subst hji; simp [hF]
      · rw [hEq j hji]
    · dsimp only [G2]
      refine Finset.prod_congr rfl fun ω hω => ?_
      rcases (Finset.mem_filter.mp hω).2 with ⟨hEx, hFirst⟩
      have hT : ω i = true := by rw [← hFirst]; exact firstIdxWith_spec true ω hEx
      have hFun : (fun j => if ω j then h₁ j else u j) = (fun j => if ω j then h₁ j else v j) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [hT]
        · rw [hEq j hji]
      rw [hFun]
  have hSplitAll : ∀ x t h₀,
      zDelta h₀ (zDelta1 t F) x * zChar M (ψ h₀) t =
        zChar M b t * (fxt x t h₀ * ∏ i : Fin r, Gtot x t i h₀) := by
    intro x t h₀
    have hDsplit : zDelta h₀ (zDelta1 t F) x = fxt x t h₀ * ∏ i : Fin r, G1 x t i h₀ := by
      unfold zDelta
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ω₁)]
      congr 1
      · dsimp [fxt]; rw [hWeightTop]; simp [ω₁]
      · let tag : (Fin r → Bool) → Fin r := fun ω =>
          if hEx : ∃ j, ω j = false then firstIdxWith false ω hEx else ⟨0, by omega⟩
        rw [(Finset.prod_fiberwise_of_maps_to (s := Finset.univ.erase ω₁)
          (t := (Finset.univ : Finset (Fin r))) (g := tag)
          (f := fun ω => Peluse.conjPow (Peluse.boolWeight ω)
            (zDelta1 t F (x + ∑ j : Fin r, if ω j then h₀ j else 0)))
          (fun _ _ => Finset.mem_univ _)).symm]
        refine Finset.prod_congr rfl fun i _ => ?_
        unfold G1; congr 1; ext ω
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, tag]
        constructor
        · rintro ⟨hNe, hTag⟩
          have hEx : ∃ j, ω j = false := by
            by_contra hAll; apply hNe; ext j
            cases hωj : ω j
            · exact absurd ⟨j, hωj⟩ hAll
            · rfl
          simp only [eq_true hEx, ↓reduceDIte] at hTag
          exact ⟨hEx, hTag⟩
        · rintro ⟨hEx, hFirst⟩
          have hNe : ω ≠ ω₁ := by
            rcases hEx with ⟨j, hj⟩; intro hEq; rw [hEq] at hj; simp [ω₁] at hj
          exact ⟨hNe, by simp only [eq_true hEx, ↓reduceDIte]; exact hFirst⟩
    have hCsplit : zChar M (ψ h₀) t = zChar M b t * ∏ i : Fin r, G2 t i h₀ := by
      dsimp [ψ]
      rw [sub_eq_add_neg, zChar_add_left, ← Finset.sum_neg_distrib, zChar_sum_left]
      congr 1
      let tag : (Fin r → Bool) → Fin r := fun ω =>
        if hEx : ∃ j, ω j = true then firstIdxWith true ω hEx else ⟨0, by omega⟩
      rw [(Finset.prod_fiberwise_of_maps_to (s := Finset.univ.erase ω₀)
        (t := (Finset.univ : Finset (Fin r))) (g := tag)
        (f := fun ω => zChar M (-(if Even (Peluse.boolWeight ω) then
          φ (fun j => if ω j then h₁ j else h₀ j) else -φ (fun j => if ω j then h₁ j else h₀ j))) t)
        (fun _ _ => Finset.mem_univ _)).symm]
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold G2
      have hSet : (Finset.univ.erase ω₀).filter (fun ω => tag ω = i) =
          Finset.univ.filter (fun ω : Fin r → Bool =>
            ∃ hEx : ∃ j, ω j = true, firstIdxWith true ω hEx = i) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, tag]
        constructor
        · rintro ⟨hNe, hTag⟩
          have hEx : ∃ j, ω j = true := by
            by_contra hAll; apply hNe; ext j
            cases hωj : ω j
            · rfl
            · exact absurd ⟨j, hωj⟩ hAll
          simp only [eq_true hEx, ↓reduceDIte] at hTag
          exact ⟨hEx, hTag⟩
        · rintro ⟨hEx, hFirst⟩
          have hNe : ω ≠ ω₀ := by
            rcases hEx with ⟨j, hj⟩; intro hEq; rw [hEq] at hj; simp [ω₀] at hj
          exact ⟨hNe, by simp only [eq_true hEx, ↓reduceDIte]; exact hFirst⟩
      rw [hSet]
      refine Finset.prod_congr rfl fun ω _ => ?_
      by_cases he : Even (Peluse.boolWeight ω)
      · simp only [eq_true he, ↓reduceIte]
      · simp only [eq_false he, ↓reduceIte, neg_neg]
    rw [hDsplit, hCsplit, Finset.prod_mul_distrib]; ring
  -- Triangle inequality + Jensen + `gcs_zmod`!
  have hB0 : 0 ≤ B := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let innerSum (x t : ZMod M) : ℂ :=
    ((((M : ℝ) ^ r)⁻¹ : ℝ) : ℂ) * ∑ h₀ : Fin r → ZMod M, fxt x t h₀ * ∏ i : Fin r, Gtot x t i h₀
  have hB_le : B ≤ ((M : ℝ) ^ 2)⁻¹ * ∑ x : ZMod M, ∑ t : ZMod M, ‖innerSum x t‖ := by
    have hNormB : ‖(B : ℂ)‖ = B := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB0]
    rw [← hNormB, hB_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_))) (by positivity)
    simp_rw [hSplitAll, ← Finset.mul_sum]
    rw [mul_left_comm, norm_mul, norm_zChar, one_mul]
  have hJensen : B ^ (2 ^ r) ≤ ((M : ℝ) ^ 2)⁻¹ * ∑ x : ZMod M, ∑ t : ZMod M, ‖innerSum x t‖ ^ (2 ^ r) := by
    let p : (ZMod M × ZMod M) → ℝ := fun _ => ((M : ℝ) ^ 2)⁻¹
    have hSumP : ∑ z : ZMod M × ZMod M, p z = 1 := by
      simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
        ← sq, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero 2 hMPos.ne')]
    have hJ := Peluse.sum_mul_pow_le_of_prob (Finset.univ : Finset (ZMod M × ZMod M)) p
      (fun _ _ => by dsimp [p]; positivity) hSumP (fun z => ‖innerSum z.1 z.2‖)
      (fun _ _ => norm_nonneg _) (2 ^ r)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hJ
    dsimp [p] at hJ
    simp_rw [← Finset.mul_sum] at hJ
    exact (pow_le_pow_left₀ hB0 hB_le (2 ^ r)).trans hJ
  have hGCS : ∀ x t : ZMod M,
      ‖innerSum x t‖ ^ (2 ^ r) ≤
        (((((M : ℝ) ^ (2 * r))⁻¹ : ℝ) : ℂ) *
          ∑ u₀ : Fin r → ZMod M, ∑ u₁ : Fin r → ZMod M,
            Peluse.conjPow r (zDelta (u₁ - u₀) (zDelta1 t F) (x + ∑ i : Fin r, u₀ i))).re := by
    intro x t
    have h1 := gcs_zmod hr (fxt x t) (Gtot x t) (hGtot_le x t) (hGtot_ind x t)
    refine h1.trans_eq ?_
    congr 2; refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u₁ _ => ?_
    unfold zDelta fxt
    rw [Peluse.conjPow_prod]
    refine Finset.prod_congr rfl fun ω _ => ?_
    rw [← Peluse.conjPow_add, ← Peluse.conjPow_add, Nat.add_comm]
    congr 2
    have hShift :
        x + ∑ i : Fin r, (if ω i then u₁ i else u₀ i) =
          (x + ∑ i : Fin r, u₀ i) + ∑ i : Fin r, (if ω i then (u₁ - u₀) i else 0) := by
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      cases ω i <;> simp [Pi.sub_apply]
    rw [hShift]
  refine hJensen.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun t _ => hGCS x t) (by positivity)).trans_eq ?_)
  -- Average over `(x, t, u₀, u₁)` equals `gU M (r + 1) F`!
  have hMoveRe (x t : ZMod M) :
      (((((M : ℝ) ^ (2 * r))⁻¹ : ℝ) : ℂ) *
        ∑ u₀ : Fin r → ZMod M, ∑ u₁ : Fin r → ZMod M,
          Peluse.conjPow r (zDelta (u₁ - u₀) (zDelta1 t F) (x + ∑ i : Fin r, u₀ i))).re =
      ((M : ℝ) ^ (2 * r))⁻¹ *
        ∑ u₀ : Fin r → ZMod M, ∑ u₁ : Fin r → ZMod M,
          (Peluse.conjPow r (zDelta (u₁ - u₀) (zDelta1 t F) (x + ∑ i : Fin r, u₀ i))).re := by
    rw [Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; exact Finset.sum_congr rfl fun u₀ _ => Complex.re_sum _ _
  simp_rw [hMoveRe, ← Finset.mul_sum]
  have hComplexSum :
      ∑ x : ZMod M, ∑ t : ZMod M, ∑ u₀ : Fin r → ZMod M, ∑ u₁ : Fin r → ZMod M,
          Peluse.conjPow r (zDelta (u₁ - u₀) (zDelta1 t F) (x + ∑ i : Fin r, u₀ i)) =
        (((M : ℝ) ^ r : ℝ) : ℂ) *
          Peluse.conjPow r (∑ z : ZMod M, ∑ h : Fin (r + 1) → ZMod M, zDelta h F z) := by
    have hSwap :
        ∑ x : ZMod M, ∑ t : ZMod M, ∑ u₀ : Fin r → ZMod M, ∑ u₁ : Fin r → ZMod M,
            Peluse.conjPow r (zDelta (u₁ - u₀) (zDelta1 t F) (x + ∑ i : Fin r, u₀ i)) =
          ∑ u₀ : Fin r → ZMod M, ∑ u₁ : Fin r → ZMod M, ∑ t : ZMod M, ∑ x : ZMod M,
            Peluse.conjPow r (zDelta (u₁ - u₀) (zDelta1 t F) (x + ∑ i : Fin r, u₀ i)) := by
      have hA : ∀ x : ZMod M,
          ∑ t : ZMod M, ∑ u₀ : Fin r → ZMod M, ∑ u₁ : Fin r → ZMod M,
              Peluse.conjPow r (zDelta (u₁ - u₀) (zDelta1 t F) (x + ∑ i : Fin r, u₀ i)) =
            ∑ u₀ : Fin r → ZMod M, ∑ u₁ : Fin r → ZMod M, ∑ t : ZMod M,
              Peluse.conjPow r (zDelta (u₁ - u₀) (zDelta1 t F) (x + ∑ i : Fin r, u₀ i)) := fun x => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u₀ _ => Finset.sum_comm
      simp_rw [hA]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₀ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u₁ _ => Finset.sum_comm
    rw [hSwap]
    have hInner (u₀ : Fin r → ZMod M) :
        ∑ u₁ : Fin r → ZMod M, ∑ t : ZMod M, ∑ x : ZMod M,
            Peluse.conjPow r (zDelta (u₁ - u₀) (zDelta1 t F) (x + ∑ i : Fin r, u₀ i)) =
          Peluse.conjPow r (∑ z : ZMod M, ∑ h : Fin (r + 1) → ZMod M, zDelta h F z) := by
      have hShiftX (u₁ : Fin r → ZMod M) (t : ZMod M) :
          ∑ x : ZMod M, Peluse.conjPow r (zDelta (u₁ - u₀) (zDelta1 t F) (x + ∑ i : Fin r, u₀ i)) =
            ∑ z : ZMod M, Peluse.conjPow r (zDelta (u₁ - u₀) (zDelta1 t F) z) :=
        Finset.sum_bij (fun x _ => x + ∑ i : Fin r, u₀ i) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => add_right_cancel h)
          (fun z _ => ⟨z - ∑ i : Fin r, u₀ i, Finset.mem_univ _, sub_add_cancel _ _⟩)
          (fun _ _ => rfl)
      simp_rw [hShiftX]
      have hShiftU :
          ∑ u₁ : Fin r → ZMod M, ∑ t : ZMod M, ∑ z : ZMod M,
              Peluse.conjPow r (zDelta (u₁ - u₀) (zDelta1 t F) z) =
            ∑ k : Fin r → ZMod M, ∑ t : ZMod M, ∑ z : ZMod M,
              Peluse.conjPow r (zDelta k (zDelta1 t F) z) :=
        Finset.sum_bij (fun u₁ _ => u₁ - u₀) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => sub_left_inj.mp h)
          (fun k _ => ⟨k + u₀, Finset.mem_univ _, add_sub_cancel_right k u₀⟩)
          (fun _ _ => rfl)
      rw [hShiftU]
      have hPullConj :
          ∑ k : Fin r → ZMod M, ∑ t : ZMod M, ∑ z : ZMod M, Peluse.conjPow r (zDelta k (zDelta1 t F) z) =
            Peluse.conjPow r (∑ k : Fin r → ZMod M, ∑ t : ZMod M, ∑ z : ZMod M, zDelta k (zDelta1 t F) z) := by
        unfold Peluse.conjPow; split_ifs
        · rfl
        · symm; rw [star_sum]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [star_sum]; refine Finset.sum_congr rfl fun t _ => star_sum _ _
      rw [hPullConj]
      have hReord :
          ∑ k : Fin r → ZMod M, ∑ t : ZMod M, ∑ z : ZMod M, zDelta k (zDelta1 t F) z =
            ∑ z : ZMod M, ∑ h : Fin (r + 1) → ZMod M, zDelta h F z := by
        let eCons : (Fin (r + 1) → ZMod M) ≃ ZMod M × (Fin r → ZMod M) :=
          { toFun := fun h => (h 0, Fin.tail h)
            invFun := fun p => Fin.cons (α := fun _ => ZMod M) p.1 p.2
            left_inv := fun h => by ext i; cases i using Fin.cases <;> rfl
            right_inv := fun ⟨a, b⟩ => by ext <;> rfl }
        have hSwapZ :
            ∑ k : Fin r → ZMod M, ∑ t : ZMod M, ∑ z : ZMod M, zDelta k (zDelta1 t F) z =
              ∑ z : ZMod M, ∑ t : ZMod M, ∑ k : Fin r → ZMod M, zDelta k (zDelta1 t F) z := by
          rw [Finset.sum_comm]
          have h1 : ∀ t : ZMod M,
              ∑ k : Fin r → ZMod M, ∑ z : ZMod M, zDelta k (zDelta1 t F) z =
                ∑ z : ZMod M, ∑ k : Fin r → ZMod M, zDelta k (zDelta1 t F) z :=
            fun _ => Finset.sum_comm
          simp_rw [h1]
          exact Finset.sum_comm
        rw [hSwapZ]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Equiv.sum_comp eCons.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => ?_
        dsimp only [eCons, Equiv.coe_fn_symm_mk]
        exact (zDelta_cons t k F z).symm
      rw [hReord]
    simp_rw [hInner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
  have hReEq :
      ∑ x : ZMod M, ∑ t : ZMod M, ∑ u₀ : Fin r → ZMod M, ∑ u₁ : Fin r → ZMod M,
          (Peluse.conjPow r (zDelta (u₁ - u₀) (zDelta1 t F) (x + ∑ i : Fin r, u₀ i))).re =
        ((M : ℝ) ^ r) * (∑ z : ZMod M, ∑ h : Fin (r + 1) → ZMod M, zDelta h F z).re := by
    have h1 := congrArg Complex.re hComplexSum
    simp only [Complex.re_sum, Complex.re_ofReal_mul] at h1
    rw [h1]
    congr 1
    unfold Peluse.conjPow
    split_ifs
    · rfl
    · exact Complex.conj_re _
  rw [← mul_assoc, hReEq]
  unfold gU gUC
  rw [Complex.re_ofReal_mul]
  have hSc : ((M : ℝ) ^ 2)⁻¹ * ((M : ℝ) ^ (2 * r))⁻¹ * (M : ℝ) ^ r = ((M : ℝ) ^ (r + 1 + 1))⁻¹ := by
    have hMneR : (M : ℝ) ≠ 0 := hMPos.ne'
    have hExp1 : 2 * r = r + r := by ring
    have hExp2 : r + 1 + 1 = r + 2 := by omega
    rw [hExp1, hExp2, pow_add, pow_add]
    field_simp [hMneR]
  rw [← mul_assoc, hSc]

/-- **Polynomial-Free Finite Cyclic-Group Degree-Lowering Step (Astra `1038Z` §1)**:
For any `1`-bounded average `F = E_{y ∈ Y} g_y` on `ZMod M`, `r ≥ 1`, and symmetric `Ω ⊆ ZMod M`
controlling all Fourier tails `‖(Γ_k)̂(a)‖ ≤ ε` (`a ∉ Ω`),
`(gU M (r + 2) F) ^ (2 ^ r) ≤ ε + Ω.card * (gU M (r + 1) F) ^ (1 / 2 ^ (r + 1))`. -/
theorem zmod_degree_lowering_step {M r : ℕ} [NeZero M] (hr : 1 ≤ r)
    {ι : Type*} (Y : Finset ι) (hY : Y.Nonempty)
    (g : ι → ZMod M → ℂ) (hg : ∀ y ∈ Y, ∀ x, ‖g y x‖ ≤ 1)
    (Ω : Finset (ZMod M)) (hΩSym : ∀ b ∈ Ω, -b ∈ Ω)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hTail : ∀ (k : Fin r → ZMod M) (a : ZMod M), a ∉ Ω →
      ‖zHat M (fun x => (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, zDelta k (g y) x) a‖ ≤ ε) :
    let F : ZMod M → ℂ := fun x => (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, g y x
    (gU M (r + 2) F) ^ (2 ^ r) ≤
      ε + (Ω.card : ℝ) * (gU M (r + 1) F) ^ ((1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) := by
  intro F
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hYPos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hY.card_pos
  have hF1 : ∀ x : ZMod M, ‖F x‖ ≤ 1 := fun x => by
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hYPos.le)]
    calc
      (Y.card : ℝ)⁻¹ * ‖∑ y ∈ Y, g y x‖ ≤ (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, ‖g y x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hYPos.le)
      _ ≤ (Y.card : ℝ)⁻¹ * ∑ _y ∈ Y, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => hg y hy x) (inv_nonneg.mpr hYPos.le)
      _ = 1 := by simp [inv_mul_cancel₀ hYPos.ne']
  -- Choose finite frequency maximizer `φ : (Fin r → ZMod M) → ZMod M`
  have hExistMax : ∀ h : Fin r → ZMod M,
      ∃ a : ZMod M, ∀ a' : ZMod M, ‖zHat M (zDelta h F) a'‖ ≤ ‖zHat M (zDelta h F) a‖ := fun h =>
    Finset.exists_max_image Finset.univ (fun a : ZMod M => ‖zHat M (zDelta h F) a‖)
      ⟨0, Finset.mem_univ 0⟩ |> fun ⟨a, _, ha⟩ => ⟨a, fun a' => ha a' (Finset.mem_univ a')⟩
  choose φ hφMax using hExistMax
  let A : (Fin r → ZMod M) → ℂ := fun h => zHat M (zDelta h F) (φ h)
  let T : ℝ := ((M : ℝ) ^ r)⁻¹ * ∑ h : Fin r → ZMod M, ‖A h‖ ^ 2
  let Γ : (Fin r → ZMod M) → ZMod M → ℂ := fun k x =>
    (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, zDelta k (g y) x
  have hA1 : ∀ h, ‖A h‖ ≤ 1 := fun h => norm_zHat_le_one M (norm_zDelta_le_one h hF1) (φ h)
  have hΓ1 : ∀ k a, ‖zHat M (Γ k) a‖ ≤ 1 := fun k a => by
    refine norm_zHat_le_one M (fun x => ?_) a
    dsimp [Γ]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hYPos.le)]
    calc
      (Y.card : ℝ)⁻¹ * ‖∑ y ∈ Y, zDelta k (g y) x‖
          ≤ (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, ‖zDelta k (g y) x‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hYPos.le)
      _ ≤ (Y.card : ℝ)⁻¹ * ∑ _y ∈ Y, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => norm_zDelta_le_one k (hg y hy) x)
              (inv_nonneg.mpr hYPos.le)
      _ = 1 := by simp [inv_mul_cancel₀ hYPos.ne']
  have hgU_le_T : gU M (r + 2) F ≤ T := gU_add_two_le_max_hat_sq M r hF1 φ hφMax
  have hgU_nn : 0 ≤ gU M (r + 2) F := (gUC_real_nonneg M (r + 2) (by omega) F).2
  have hStep1 := zmod_dl_step1 hr Y hY g hg φ
  -- Step 2: Split each `(h₀, h₁)` into `boxAltSum φ h₀ h₁ ∉ Ω` (≤ ε) vs `∈ Ω`!
  let ω₀ : Fin r → Bool := fun _ => false
  let ψOf (h₁ : Fin r → ZMod M) (b : ZMod M) (h₀ : Fin r → ZMod M) : ZMod M :=
    b - ∑ ω ∈ Finset.univ.erase ω₀,
      if Even (Peluse.boolWeight ω) then φ (fun i => if ω i then h₁ i else h₀ i)
      else -φ (fun i => if ω i then h₁ i else h₀ i)
  have hPointwise : ∀ h₀ h₁ : Fin r → ZMod M,
      (∏ ω : Fin r → Bool, ‖A (fun i => if ω i then h₁ i else h₀ i)‖) *
          ‖zHat M (Γ (h₁ - h₀)) (if Even r then boxAltSum φ h₀ h₁ else -boxAltSum φ h₀ h₁)‖ ≤
        ε + ∑ b ∈ Ω, ‖zHat M (zDelta h₀ F) (ψOf h₁ b h₀)‖ := by
    intro h₀ h₁
    have hProdLe1 : ∏ ω : Fin r → Bool, ‖A (fun i => if ω i then h₁ i else h₀ i)‖ ≤ 1 := by
      have hP : ∀ S : Finset (Fin r → Bool),
          ∏ ω ∈ S, ‖A (fun i => if ω i then h₁ i else h₀ i)‖ ≤ 1 := by
        intro S; induction S using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact (mul_le_mul (hA1 _) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
      exact hP Finset.univ
    by_cases hMem : boxAltSum φ h₀ h₁ ∈ Ω
    · -- Good frequency `b := boxAltSum φ h₀ h₁ ∈ Ω`
      let b : ZMod M := boxAltSum φ h₀ h₁
      have hφEq : φ h₀ = ψOf h₁ b h₀ := by
        have hSplitBox : boxAltSum φ h₀ h₁ =
            φ h₀ + ∑ ω ∈ Finset.univ.erase ω₀,
              if Even (Peluse.boolWeight ω) then φ (fun i => if ω i then h₁ i else h₀ i)
              else -φ (fun i => if ω i then h₁ i else h₀ i) := by
          unfold boxAltSum
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ω₀)]
          congr 1
          have hw0 : Peluse.boolWeight ω₀ = 0 := by unfold Peluse.boolWeight; simp [ω₀]
          simp [hw0, ω₀]
        dsimp [ψOf, b]
        rw [hSplitBox, add_sub_cancel_right]
      have hProdLeA0 : ∏ ω : Fin r → Bool, ‖A (fun i => if ω i then h₁ i else h₀ i)‖ ≤ ‖A h₀‖ := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ω₀)]
        have h0Eq : (fun i => if ω₀ i then h₁ i else h₀ i) = h₀ := by ext i; simp [ω₀]
        rw [h0Eq]
        have hRest : ∏ ω ∈ Finset.univ.erase ω₀, ‖A (fun i => if ω i then h₁ i else h₀ i)‖ ≤ 1 := by
          have hP : ∀ S : Finset (Fin r → Bool),
              ∏ ω ∈ S, ‖A (fun i => if ω i then h₁ i else h₀ i)‖ ≤ 1 := by
            intro S; induction S using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha]
              exact (mul_le_mul (hA1 _) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
          exact hP _
        exact (mul_le_mul_of_nonneg_left hRest (norm_nonneg _)).trans_eq (mul_one _)
      have hSingle : ‖A h₀‖ ≤ ∑ b' ∈ Ω, ‖zHat M (zDelta h₀ F) (ψOf h₁ b' h₀)‖ := by
        have hEqA : ‖A h₀‖ = ‖zHat M (zDelta h₀ F) (ψOf h₁ b h₀)‖ := by dsimp [A]; rw [hφEq]
        rw [hEqA]
        exact Finset.single_le_sum (f := fun b' => ‖zHat M (zDelta h₀ F) (ψOf h₁ b' h₀)‖)
          (fun _ _ => norm_nonneg _) hMem
      have hBound1 :
          (∏ ω : Fin r → Bool, ‖A (fun i => if ω i then h₁ i else h₀ i)‖) *
              ‖zHat M (Γ (h₁ - h₀)) (if Even r then boxAltSum φ h₀ h₁ else -boxAltSum φ h₀ h₁)‖ ≤
            ‖A h₀‖ := by
        exact (mul_le_mul hProdLeA0 (hΓ1 _ _) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
      exact hBound1.trans (hSingle.trans (le_add_of_nonneg_left hε))
    · -- Bad frequency `boxAltSum φ h₀ h₁ ∉ Ω`
      have hNotMem : (if Even r then boxAltSum φ h₀ h₁ else -boxAltSum φ h₀ h₁) ∉ Ω := by
        by_cases hrE : Even r
        · simp only [eq_true hrE, ↓reduceIte]; exact hMem
        · simp only [eq_false hrE, ↓reduceIte]
          intro hNegMem
          have := hΩSym _ hNegMem
          rw [neg_neg] at this
          exact hMem this
      have hTailB := hTail (h₁ - h₀) _ hNotMem
      have hSum0 : 0 ≤ ∑ b ∈ Ω, ‖zHat M (zDelta h₀ F) (ψOf h₁ b h₀)‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hProdBound :
          (∏ ω : Fin r → Bool, ‖A (fun i => if ω i then h₁ i else h₀ i)‖) *
              ‖zHat M (Γ (h₁ - h₀)) (if Even r then boxAltSum φ h₀ h₁ else -boxAltSum φ h₀ h₁)‖ ≤ ε :=
        (mul_le_mul hProdLe1 hTailB (norm_nonneg _) zero_le_one).trans_eq (one_mul ε)
      exact hProdBound.trans (le_add_of_nonneg_right hSum0)
  -- Average `hPointwise` over `(h₀, h₁)` and apply CS + `zmod_dl_step3` per `(h₁, b)`!
  have hAvgBound :
      ((M : ℝ) ^ (2 * r))⁻¹ *
          ∑ h₀ : Fin r → ZMod M, ∑ h₁ : Fin r → ZMod M,
            (ε + ∑ b ∈ Ω, ‖zHat M (zDelta h₀ F) (ψOf h₁ b h₀)‖) ≤
        ε + (Ω.card : ℝ) * (gU M (r + 1) F) ^ ((1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) := by
    have hCardH : ((Finset.univ : Finset (Fin r → ZMod M)).card : ℝ) = (M : ℝ) ^ r := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl
    have hSplit :
        ((M : ℝ) ^ (2 * r))⁻¹ *
            ∑ h₀ : Fin r → ZMod M, ∑ h₁ : Fin r → ZMod M,
              (ε + ∑ b ∈ Ω, ‖zHat M (zDelta h₀ F) (ψOf h₁ b h₀)‖) =
          ε + ((M : ℝ) ^ r)⁻¹ * ∑ h₁ : Fin r → ZMod M,
            ∑ b ∈ Ω, ((M : ℝ) ^ r)⁻¹ * ∑ h₀ : Fin r → ZMod M, ‖zHat M (zDelta h₀ F) (ψOf h₁ b h₀)‖ := by
      have hInv : ((M : ℝ) ^ (2 * r))⁻¹ = ((M : ℝ) ^ r)⁻¹ * ((M : ℝ) ^ r)⁻¹ := by
        rw [show 2 * r = r + r by ring, pow_add, mul_inv]
      simp_rw [Finset.sum_add_distrib]
      rw [mul_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · simp only [Finset.sum_const, nsmul_eq_mul, hCardH]
        rw [hInv]; field_simp [hMPos.ne']
      · rw [hInv, mul_assoc, Finset.sum_comm]
        refine congrArg (((M : ℝ) ^ r)⁻¹ * ·) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
    rw [hSplit]
    refine add_le_add le_rfl ?_
    have hPerH1B (h₁ : Fin r → ZMod M) (b : ZMod M) :
        ((M : ℝ) ^ r)⁻¹ * ∑ h₀ : Fin r → ZMod M, ‖zHat M (zDelta h₀ F) (ψOf h₁ b h₀)‖ ≤
          (gU M (r + 1) F) ^ ((1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) := by
      let B : ℝ := ((M : ℝ) ^ r)⁻¹ * ∑ h₀ : Fin r → ZMod M, ‖zHat M (zDelta h₀ F) (ψOf h₁ b h₀)‖ ^ 2
      have hB0 : 0 ≤ B := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hCS : (((M : ℝ) ^ r)⁻¹ * ∑ h₀ : Fin r → ZMod M, ‖zHat M (zDelta h₀ F) (ψOf h₁ b h₀)‖) ^ 2 ≤ B := by
        have hJ := Peluse.sum_mul_pow_le_of_prob (Finset.univ : Finset (Fin r → ZMod M))
          (fun _ => ((M : ℝ) ^ r)⁻¹) (fun _ _ => by positivity)
          (by rw [Finset.sum_const, nsmul_eq_mul, hCardH, mul_inv_cancel₀ (pow_ne_zero r hMPos.ne')])
          (fun h₀ => ‖zHat M (zDelta h₀ F) (ψOf h₁ b h₀)‖) (fun _ _ => norm_nonneg _) 2
        rw [← Finset.mul_sum, ← Finset.mul_sum] at hJ
        exact hJ
      have hStep3 : B ^ (2 ^ r) ≤ gU M (r + 1) F := zmod_dl_step3 hr hF1 φ h₁ b
      have hPow2r1 :
          (((M : ℝ) ^ r)⁻¹ * ∑ h₀ : Fin r → ZMod M, ‖zHat M (zDelta h₀ F) (ψOf h₁ b h₀)‖) ^ (2 ^ (r + 1)) ≤
            gU M (r + 1) F := by
        have hExp : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
        rw [hExp, pow_mul]
        exact (pow_le_pow_left₀ (sq_nonneg _) hCS (2 ^ r)).trans hStep3
      have hLHS0 : 0 ≤ ((M : ℝ) ^ r)⁻¹ * ∑ h₀ : Fin r → ZMod M, ‖zHat M (zDelta h₀ F) (ψOf h₁ b h₀)‖ :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      have hPowPos : (0 : ℝ) < ((2 ^ (r + 1) : ℕ) : ℝ) := by positivity
      have hRoot := Real.rpow_le_rpow (pow_nonneg hLHS0 _) hPow2r1 (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ (r + 1) : ℕ) : ℝ))
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLHS0, mul_one_div_cancel hPowPos.ne', Real.rpow_one] at hRoot
      exact hRoot
    calc
      ((M : ℝ) ^ r)⁻¹ * ∑ h₁ : Fin r → ZMod M,
          ∑ b ∈ Ω, ((M : ℝ) ^ r)⁻¹ * ∑ h₀ : Fin r → ZMod M, ‖zHat M (zDelta h₀ F) (ψOf h₁ b h₀)‖
          ≤ ((M : ℝ) ^ r)⁻¹ * ∑ _h₁ : Fin r → ZMod M,
              ∑ _b ∈ Ω, (gU M (r + 1) F) ^ ((1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h₁ _ =>
              Finset.sum_le_sum fun b _ => hPerH1B h₁ b) (by positivity)
      _ = (Ω.card : ℝ) * (gU M (r + 1) F) ^ ((1 : ℝ) / ((2 ^ (r + 1) : ℕ) : ℝ)) := by
            simp only [Finset.sum_const, hCardH, nsmul_eq_mul]
            field_simp [hMPos.ne']
  exact (pow_le_pow_left₀ hgU_nn hgU_le_T (2 ^ r)).trans
    (hStep1.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h₀ _ =>
      Finset.sum_le_sum fun h₁ _ => hPointwise h₀ h₁) (by positivity)).trans hAvgBound))

private lemma zmod_descent_to_u2 {C_Ω B_Ω : ℝ} (hCΩ : 1 ≤ C_Ω) (hBΩ : 1 ≤ B_Ω) (k : ℕ) :
    ∃ (c_k B_k : ℝ), 0 < c_k ∧ c_k ≤ 1 ∧ 1 ≤ B_k ∧
      ∀ (M : ℕ) [NeZero M] {ι : Type*} (Y : Finset ι), Y.Nonempty →
        ∀ (g : ι → ZMod M → ℂ), (∀ y ∈ Y, ∀ x, ‖g y x‖ ≤ 1) →
        ∀ {η : ℝ}, 0 < η → η ≤ 1 →
        (∀ (r : ℕ), 1 ≤ r → r ≤ k → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
          ∃ Ω : Finset (ZMod M), (∀ b ∈ Ω, -b ∈ Ω) ∧
            (Ω.card : ℝ) ≤ C_Ω * ε ^ (-B_Ω) ∧
            ∀ (kVec : Fin r → ZMod M) (a : ZMod M), a ∉ Ω →
              ‖zHat M (fun x => (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, zDelta kVec (g y) x) a‖ ≤ ε) →
        let F : ZMod M → ℂ := fun x => (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, g y x
        η ≤ gU M (k + 2) F →
        c_k * η ^ B_k ≤ gU M 2 F := by
  induction k with
  | zero =>
    refine ⟨1, 1, zero_lt_one, le_rfl, le_rfl, ?_⟩
    intro M _ ι Y _ g _ η hη0 _ _ F hLo
    simpa [Real.rpow_one] using hLo
  | succ k ih =>
    obtain ⟨c_k, B_k, hck0, hck1, hBk1, hIH⟩ := ih
    let r : ℕ := k + 1
    let p : ℕ := 2 ^ r
    let q : ℕ := 2 ^ (r + 1)
    let c_step : ℝ := (1 / (2 * C_Ω * (2 : ℝ) ^ B_Ω)) ^ q
    let B_step : ℝ := (p : ℝ) * (1 + B_Ω) * (q : ℝ)
    have hcstep0 : 0 < c_step := by dsimp [c_step]; positivity
    have hcstep1 : c_step ≤ 1 := by
      dsimp [c_step]
      have h2B : (1 : ℝ) ≤ (2 : ℝ) ^ B_Ω := Real.one_le_rpow (by norm_num) (by linarith)
      have h2C : (1 : ℝ) ≤ 2 * C_Ω := by linarith
      have hDen : (1 : ℝ) ≤ 2 * C_Ω * (2 : ℝ) ^ B_Ω := one_le_mul_of_one_le_of_one_le h2C h2B
      have hFrac : 1 / (2 * C_Ω * (2 : ℝ) ^ B_Ω) ≤ 1 := (div_le_one (by linarith)).mpr hDen
      exact pow_le_one₀ (by positivity) hFrac
    have hBstep1 : 1 ≤ B_step := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have h1B : (1 : ℝ) ≤ 1 + B_Ω := by linarith
      dsimp [B_step]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp1 h1B) hq1
    let c_new : ℝ := c_k * c_step ^ B_k
    let B_new : ℝ := B_step * B_k
    have hcnew0 : 0 < c_new := by dsimp [c_new]; positivity
    have hcnew1 : c_new ≤ 1 := by
      dsimp [c_new]
      have h1 : c_step ^ B_k ≤ 1 := Real.rpow_le_one hcstep0.le hcstep1 (by linarith)
      exact (mul_le_mul hck1 h1 (Real.rpow_nonneg hcstep0.le B_k) zero_le_one).trans_eq (mul_one 1)
    have hBnew1 : 1 ≤ B_new := one_le_mul_of_one_le_of_one_le hBstep1 hBk1
    refine ⟨c_new, B_new, hcnew0, hcnew1, hBnew1, ?_⟩
    intro M _ ι Y hY g hg η hη0 hη1 hTails F hLo
    let ε : ℝ := η ^ p / 2
    have hε0 : 0 < ε := by dsimp [ε]; positivity
    have hε1 : ε ≤ 1 := by
      have hηp : η ^ p ≤ 1 := pow_le_one₀ hη0.le hη1
      dsimp [ε]; linarith
    obtain ⟨Ω, hΩSym, hΩCard, hTailR⟩ := hTails r (by dsimp [r]; omega) le_rfl ε hε0 hε1
    have hDL := zmod_degree_lowering_step (M := M) (r := r) (by dsimp [r]; omega)
      Y hY g hg Ω hΩSym hε0.le hTailR
    have hgU_nn : 0 ≤ gU M (r + 1) F := (gUC_real_nonneg M (r + 1) (by dsimp [r]; omega) F).2
    have hLoPow : η ^ p ≤ (gU M (r + 2) F) ^ p := pow_le_pow_left₀ hη0.le hLo p
    have hHalf : η ^ p / 2 ≤ (Ω.card : ℝ) * (gU M (r + 1) F) ^ ((1 : ℝ) / (q : ℝ)) := by
      dsimp [ε, p, q] at hDL ⊢
      linarith
    have hεNeg : ε ^ (-B_Ω) = (2 : ℝ) ^ B_Ω * η ^ (-(p : ℝ) * B_Ω) := by
      dsimp [ε]
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul hη0.le, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num), inv_inv]
      ring_nf
    have hΩPos : 0 < C_Ω * ε ^ (-B_Ω) := by positivity
    have hRootLo :
        (η ^ p / 2) / (C_Ω * ε ^ (-B_Ω)) ≤ (gU M (r + 1) F) ^ ((1 : ℝ) / (q : ℝ)) := by
      rw [div_le_iff₀ hΩPos]
      calc
        η ^ p / 2 ≤ (Ω.card : ℝ) * (gU M (r + 1) F) ^ ((1 : ℝ) / (q : ℝ)) := hHalf
        _ ≤ (C_Ω * ε ^ (-B_Ω)) * (gU M (r + 1) F) ^ ((1 : ℝ) / (q : ℝ)) :=
          mul_le_mul_of_nonneg_right hΩCard (Real.rpow_nonneg hgU_nn _)
        _ = (gU M (r + 1) F) ^ ((1 : ℝ) / (q : ℝ)) * (C_Ω * ε ^ (-B_Ω)) := mul_comm _ _
    have hSimp :
        (η ^ p / 2) / (C_Ω * ε ^ (-B_Ω)) =
          (1 / (2 * C_Ω * (2 : ℝ) ^ B_Ω)) * η ^ ((p : ℝ) * (1 + B_Ω)) := by
      rw [hεNeg]
      have hPowComb : η ^ p / η ^ (-(p : ℝ) * B_Ω) = η ^ ((p : ℝ) * (1 + B_Ω)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_sub hη0]
        congr 1; ring
      have h2Bne : (2 : ℝ) ^ B_Ω ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) B_Ω).ne'
      have hCΩne : C_Ω ≠ 0 := by linarith
      have hηne : η ^ (-(p : ℝ) * B_Ω) ≠ 0 := (Real.rpow_pos_of_pos hη0 _).ne'
      rw [← hPowComb]
      field_simp [h2Bne, hCΩne, hηne]
    rw [hSimp] at hRootLo
    have hStepLo : c_step * η ^ B_step ≤ gU M (r + 1) F := by
      have hPowQ := pow_le_pow_left₀ (by positivity) hRootLo q
      have hRHS : ((gU M (r + 1) F) ^ ((1 : ℝ) / (q : ℝ))) ^ q = gU M (r + 1) F := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hgU_nn, one_div_mul_cancel (by positivity),
          Real.rpow_one]
      rw [hRHS, mul_pow, ← Real.rpow_natCast (η ^ ((p : ℝ) * (1 + B_Ω))),
        ← Real.rpow_mul hη0.le] at hPowQ
      exact hPowQ
    let η' : ℝ := c_step * η ^ B_step
    have hη'0 : 0 < η' := by dsimp [η']; positivity
    have hη'1 : η' ≤ 1 := by
      have h1 : η ^ B_step ≤ 1 := Real.rpow_le_one hη0.le hη1 (by linarith)
      dsimp [η']
      exact (mul_le_mul hcstep1 h1 (Real.rpow_nonneg hη0.le B_step) zero_le_one).trans_eq (mul_one 1)
    have hLower := hIH M Y hY g hg hη'0 hη'1
      (fun r' hr'1 hr'k => hTails r' hr'1 (by omega)) hStepLo
    have hEqPow : c_k * η' ^ B_k = c_new * η ^ B_new := by
      dsimp [η', c_new, B_new]
      rw [Real.mul_rpow hcstep0.le (by positivity), ← Real.rpow_mul hη0.le]
      ring
    rwa [hEqPow] at hLower

/-- **Iterated `ZMod M` Descent to `U^2` & Fourier Coefficient** (Astra `1038Z` §1 + §3):
Starting from `gU M s F ≥ η` (`s ≥ 2`, `0 < η ≤ 1`), assuming that for every `1 ≤ r ≤ s - 2`
and every `0 < ε ≤ 1` there is a symmetric `Ω_r(ε) ⊆ ZMod M` of cardinality `≤ C_Ω * ε^(-B_Ω)`
controlling all `r`-difference Fourier tails `≤ ε`, descends step by step to `gU M 2 F` and
extracts a frequency `a : ZMod M` with `‖zHat M F a‖ ≥ c * η^B`. -/
theorem zmod_descent_to_fourier {s : ℕ} (hs : 2 ≤ s) {C_Ω B_Ω : ℝ} (hCΩ : 1 ≤ C_Ω) (hBΩ : 1 ≤ B_Ω) :
    ∃ (c_f B_f : ℝ), 0 < c_f ∧ 1 ≤ B_f ∧
      ∀ (M : ℕ) [NeZero M] {ι : Type*} (Y : Finset ι), Y.Nonempty →
        ∀ (g : ι → ZMod M → ℂ), (∀ y ∈ Y, ∀ x, ‖g y x‖ ≤ 1) →
        ∀ {η : ℝ}, 0 < η → η ≤ 1 →
        (∀ (r : ℕ), 1 ≤ r → r + 2 ≤ s → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
          ∃ Ω : Finset (ZMod M), (∀ b ∈ Ω, -b ∈ Ω) ∧
            (Ω.card : ℝ) ≤ C_Ω * ε ^ (-B_Ω) ∧
            ∀ (k : Fin r → ZMod M) (a : ZMod M), a ∉ Ω →
              ‖zHat M (fun x => (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, zDelta k (g y) x) a‖ ≤ ε) →
        let F : ZMod M → ℂ := fun x => (((Y.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ y ∈ Y, g y x
        η ≤ gU M s F →
        ∃ a : ZMod M, c_f * η ^ B_f ≤ ‖zHat M F a‖ := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  obtain ⟨c_k, B_k, hck0, _, hBk1, hInd⟩ := zmod_descent_to_u2 hCΩ hBΩ k
  refine ⟨Real.sqrt c_k, B_k, Real.sqrt_pos.mpr hck0, hBk1, ?_⟩
  intro M _ ι Y hY g hg η hη0 hη1 hTails F hLo
  have hU2 := hInd M Y hY g hg hη0 hη1 (fun r hr1 hrk => hTails r hr1 (by omega)) hLo
  rw [gU_two_eq_sum_pow_four] at hU2
  obtain ⟨a, _, haMax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod M))
    (fun a : ZMod M => ‖zHat M F a‖) ⟨0, Finset.mem_univ 0⟩
  have hF1 : ∀ x : ZMod M, ‖F x‖ ≤ 1 := fun x => by
    have hYPos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hY.card_pos
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hYPos.le)]
    calc
      (Y.card : ℝ)⁻¹ * ‖∑ y ∈ Y, g y x‖ ≤ (Y.card : ℝ)⁻¹ * ∑ y ∈ Y, ‖g y x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hYPos.le)
      _ ≤ (Y.card : ℝ)⁻¹ * ∑ _y ∈ Y, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy => hg y hy x) (inv_nonneg.mpr hYPos.le)
      _ = 1 := by simp [inv_mul_cancel₀ hYPos.ne']
  have hL2 : ∑ b : ZMod M, ‖zHat M F b‖ ^ 2 ≤ 1 := by
    rw [zParseval]
    have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
    calc
      (M : ℝ)⁻¹ * ∑ x : ZMod M, ‖F x‖ ^ 2
          ≤ (M : ℝ)⁻¹ * ∑ _x : ZMod M, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (inv_nonneg.mpr hMPos.le)
            have h1 := hF1 x; nlinarith [norm_nonneg (F x)]
      _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ hMPos.ne']
  have hMaxSq : c_k * η ^ B_k ≤ ‖zHat M F a‖ ^ 2 := by
    calc
      c_k * η ^ B_k ≤ ∑ b : ZMod M, ‖zHat M F b‖ ^ 4 := hU2
      _ ≤ ∑ b : ZMod M, ‖zHat M F a‖ ^ 2 * ‖zHat M F b‖ ^ 2 := by
            refine Finset.sum_le_sum fun b _ => ?_
            have hSq : ‖zHat M F b‖ ^ 2 ≤ ‖zHat M F a‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (haMax b (Finset.mem_univ b)) 2
            calc
              ‖zHat M F b‖ ^ 4 = ‖zHat M F b‖ ^ 2 * ‖zHat M F b‖ ^ 2 := by ring
              _ ≤ ‖zHat M F a‖ ^ 2 * ‖zHat M F b‖ ^ 2 := mul_le_mul_of_nonneg_right hSq (sq_nonneg _)
      _ = ‖zHat M F a‖ ^ 2 * ∑ b : ZMod M, ‖zHat M F b‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ ‖zHat M F a‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)
      _ = ‖zHat M F a‖ ^ 2 := mul_one _
  refine ⟨a, ?_⟩
  have hRoot := Real.sqrt_le_sqrt hMaxSq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hck0.le, Real.sqrt_eq_rpow (η ^ B_k),
    ← Real.rpow_mul hη0.le] at hRoot
  have hExpMono : η ^ B_k ≤ η ^ (B_k * (1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hη0 hη1 (by linarith)
  exact (mul_le_mul_of_nonneg_left hExpMono (Real.sqrt_nonneg c_k)).trans hRoot


end

end Conjectures.Goldbach.Ogp07.PeluseExt
