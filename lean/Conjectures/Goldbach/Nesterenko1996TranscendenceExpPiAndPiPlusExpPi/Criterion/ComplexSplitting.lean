import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.Criterion.HeightNorm
import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ChowForm.Bezout
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Complex Specialization of Chow Forms, Plücker Projective Distance, and Row-Shear Invariance

This module provides the geometric and algebraic-specialization ingredients for Nesterenko's
archimedean Bézout estimates:
1. `skewVec ω s` and `plucker ω z`, with `∑ k, skewVec ω s k * z k = ∑ t, s t * plucker ω z t`
   and `skewVec ω (plucker v u) k = (v · ω) * u k - (u · ω) * v k`.
2. Lagrange's identity `pluckerNormSq ω z + ‖⟨ω, z⟩‖² = vecNormSq ω * vecNormSq z`, unit-vector
   projective distance `pluckerDist ω z ∈ [0, 1]`, and homogeneous Lipschitz telescoping bounds.
3. Complex specialization `chowForm_resultant_eval_complex` via Going-Up + `IsAlgClosed.lift`.
4. Exact row-shear invariance `chowForm_row_shear_invariant`.
-/

namespace Nesterenko1996.Criterion

open MvPolynomial Nesterenko1996.ChowForm

section PluckerAndLagrange

/-- Skew-symmetric action `S(s) · ω` for `s : Fin 6 → ℂ` and `ω : Fin 4 → ℂ`. -/
def skewVec (ω : Fin 4 → ℂ) (s : Fin 6 → ℂ) : Fin 4 → ℂ
  | 0 => s 0 * ω 1 + s 1 * ω 2 + s 2 * ω 3
  | 1 => -s 0 * ω 0 + s 3 * ω 2 + s 4 * ω 3
  | 2 => -s 1 * ω 0 - s 3 * ω 1 + s 5 * ω 3
  | 3 => -s 2 * ω 0 - s 4 * ω 1 - s 5 * ω 2

/-- Six Plücker coordinates `ω_j z_i - ω_i z_j` (`0 ≤ i < j ≤ 3`). -/
def plucker (ω z : Fin 4 → ℂ) : Fin 6 → ℂ
  | 0 => ω 1 * z 0 - ω 0 * z 1
  | 1 => ω 2 * z 0 - ω 0 * z 2
  | 2 => ω 3 * z 0 - ω 0 * z 3
  | 3 => ω 2 * z 1 - ω 1 * z 2
  | 4 => ω 3 * z 1 - ω 1 * z 3
  | 5 => ω 3 * z 2 - ω 2 * z 3

lemma dot_skewVec_eq_dot_plucker (ω s_vec : Fin 4 → ℂ) (s : Fin 6 → ℂ) :
    ∑ k : Fin 4, skewVec ω s k * s_vec k = ∑ t : Fin 6, s t * plucker ω s_vec t := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_six, skewVec, plucker]
  ring

lemma skewVec_plucker (ω v u : Fin 4 → ℂ) (k : Fin 4) :
    skewVec ω (plucker v u) k =
      (∑ r : Fin 4, v r * ω r) * u k - (∑ r : Fin 4, u r * ω r) * v k := by
  fin_cases k <;> simp only [Fin.sum_univ_four, skewVec, plucker, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> ring

/-- Squared Euclidean norm `∑ k, ‖v k‖^2` on `ℂ^4`. -/
noncomputable def vecNormSq (v : Fin 4 → ℂ) : ℝ := ∑ k : Fin 4, ‖v k‖ ^ 2

/-- Euclidean norm `√(∑ k, ‖v k‖^2)` on `ℂ^4`. -/
noncomputable def vecNorm (v : Fin 4 → ℂ) : ℝ := Real.sqrt (vecNormSq v)

/-- Squared Euclidean norm `∑ t, ‖plucker ω z t‖^2` of the Plücker vector. -/
noncomputable def pluckerNormSq (ω z : Fin 4 → ℂ) : ℝ := ∑ t : Fin 6, ‖plucker ω z t‖ ^ 2

/-- Euclidean norm of the Plücker vector. -/
noncomputable def pluckerNorm (ω z : Fin 4 → ℂ) : ℝ := Real.sqrt (pluckerNormSq ω z)

/-- Projective Plücker distance `‖ω ∧ z‖₂ / (‖ω‖₂ ‖z‖₂)`. -/
noncomputable def pluckerDist (ω z : Fin 4 → ℂ) : ℝ :=
  pluckerNorm ω z / (vecNorm ω * vecNorm z)

lemma vecNormSq_nonneg (v : Fin 4 → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNorm_nonneg (v : Fin 4 → ℂ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _

lemma pluckerNormSq_nonneg (ω z : Fin 4 → ℂ) : 0 ≤ pluckerNormSq ω z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma pluckerNorm_nonneg (ω z : Fin 4 → ℂ) : 0 ≤ pluckerNorm ω z := Real.sqrt_nonneg _

lemma pluckerDist_nonneg (ω z : Fin 4 → ℂ) : 0 ≤ pluckerDist ω z :=
  div_nonneg (pluckerNorm_nonneg _ _) (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))

lemma norm_coord_le_vecNorm (v : Fin 4 → ℂ) (k : Fin 4) : ‖v k‖ ≤ vecNorm v := by
  rw [vecNorm]
  have h1 : ‖v k‖ ^ 2 ≤ vecNormSq v := by
    rw [vecNormSq]
    exact Finset.single_le_sum (f := fun i : Fin 4 => ‖v i‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  exact (Real.sqrt_sq (norm_nonneg (v k))) ▸ Real.sqrt_le_sqrt h1

lemma vecNorm_pos_of_ne_zero {v : Fin 4 → ℂ} (hv : ∃ k : Fin 4, v k ≠ 0) : 0 < vecNorm v := by
  obtain ⟨k, hk⟩ := hv
  exact lt_of_lt_of_le (norm_pos_iff.mpr hk) (norm_coord_le_vecNorm v k)

/-- Complex Lagrange identity in `ℂ^4`:
`∑_{i < j} |ω_j z_i - ω_i z_j|^2 + |∑_k conj(ω_k) z_k|^2 = (∑_k |ω_k|^2) (∑_k |z_k|^2)`. -/
lemma lagrange_identity (ω z : Fin 4 → ℂ) :
    pluckerNormSq ω z + ‖∑ k : Fin 4, starRingEnd ℂ (ω k) * z k‖ ^ 2 =
      vecNormSq ω * vecNormSq z := by
  have hC : ((pluckerNormSq ω z + ‖∑ k : Fin 4, starRingEnd ℂ (ω k) * z k‖ ^ 2 : ℝ) : ℂ) =
      ((vecNormSq ω * vecNormSq z : ℝ) : ℂ) := by
    simp only [pluckerNormSq, vecNormSq, Fin.sum_univ_six, Fin.sum_univ_four, plucker,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj',
      map_add, map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  exact Complex.ofReal_injective hC

lemma pluckerDist_le_one (ω z : Fin 4 → ℂ) : pluckerDist ω z ≤ 1 := by
  by_cases h0 : vecNorm ω * vecNorm z = 0
  · simp [pluckerDist, h0]
  · have hpos : 0 < vecNorm ω * vecNorm z :=
      lt_of_le_of_ne (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)) (Ne.symm h0)
    rw [pluckerDist, div_le_one hpos]
    have hsq : pluckerNormSq ω z ≤ vecNormSq ω * vecNormSq z := by
      have hL := lagrange_identity ω z
      nlinarith [sq_nonneg ‖∑ k : Fin 4, starRingEnd ℂ (ω k) * z k‖]
    calc pluckerNorm ω z
        = Real.sqrt (pluckerNormSq ω z) := rfl
      _ ≤ Real.sqrt (vecNormSq ω * vecNormSq z) := Real.sqrt_le_sqrt hsq
      _ = vecNorm ω * vecNorm z := Real.sqrt_mul (vecNormSq_nonneg ω) _

/-- Choosing a phase `λ` with `‖λ‖ = 1` aligning `ẑ` with `ω̂` yields
`‖ω̂_k - λ ẑ_k‖ ≤ √2 * pluckerDist ω z` for every coordinate `k : Fin 4`. -/
lemma exists_unit_phase_dist_le {ω z : Fin 4 → ℂ}
    (hω : 0 < vecNorm ω) (hz : 0 < vecNorm z) :
    ∃ lam : ℂ, ‖lam‖ = 1 ∧ ∀ k : Fin 4,
      ‖ω k / (vecNorm ω : ℂ) - lam * (z k / (vecNorm z : ℂ))‖ ≤
        Real.sqrt 2 * pluckerDist ω z := by
  set u : Fin 4 → ℂ := fun k => ω k / (vecNorm ω : ℂ)
  set v : Fin 4 → ℂ := fun k => z k / (vecNorm z : ℂ)
  have hu_sq : ∑ k : Fin 4, ‖u k‖ ^ 2 = 1 := by
    have h1 : ∀ k : Fin 4, ‖u k‖ ^ 2 = ‖ω k‖ ^ 2 / vecNormSq ω := fun k => by
      dsimp only [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hω.le, div_pow, vecNorm,
        Real.sq_sqrt (vecNormSq_nonneg ω)]
    simp_rw [h1, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    change vecNormSq ω / vecNormSq ω = 1
    have hpos : 0 < vecNormSq ω := by
      by_contra hle; push Not at hle
      have h0 : vecNormSq ω = 0 := le_antisymm hle (vecNormSq_nonneg ω)
      rw [vecNorm, h0, Real.sqrt_zero] at hω; exact lt_irrefl 0 hω
    exact div_self hpos.ne'
  have hv_sq : ∑ k : Fin 4, ‖v k‖ ^ 2 = 1 := by
    have h1 : ∀ k : Fin 4, ‖v k‖ ^ 2 = ‖z k‖ ^ 2 / vecNormSq z := fun k => by
      dsimp only [v]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le, div_pow, vecNorm,
        Real.sq_sqrt (vecNormSq_nonneg z)]
    simp_rw [h1, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    change vecNormSq z / vecNormSq z = 1
    have hpos : 0 < vecNormSq z := by
      by_contra hle; push Not at hle
      have h0 : vecNormSq z = 0 := le_antisymm hle (vecNormSq_nonneg z)
      rw [vecNorm, h0, Real.sqrt_zero] at hz; exact lt_irrefl 0 hz
    exact div_self hpos.ne'
  set ip : ℂ := ∑ k : Fin 4, starRingEnd ℂ (u k) * v k
  have hip_sq : (pluckerDist ω z) ^ 2 + ‖ip‖ ^ 2 = 1 := by
    have hL := lagrange_identity ω z
    have hω_sq_pos : 0 < vecNormSq ω := by
      have h1 : vecNorm ω ^ 2 = vecNormSq ω := Real.sq_sqrt (vecNormSq_nonneg ω)
      rw [← h1]; exact pow_pos hω 2
    have hz_sq_pos : 0 < vecNormSq z := by
      have h2 : vecNorm z ^ 2 = vecNormSq z := Real.sq_sqrt (vecNormSq_nonneg z)
      rw [← h2]; exact pow_pos hz 2
    have hden_pos : 0 < vecNormSq ω * vecNormSq z := mul_pos hω_sq_pos hz_sq_pos
    have hip_eq : ‖ip‖ ^ 2 = ‖∑ k : Fin 4, starRingEnd ℂ (ω k) * z k‖ ^ 2 / (vecNormSq ω * vecNormSq z) := by
      have heq : ip = (∑ k : Fin 4, starRingEnd ℂ (ω k) * z k) / ((vecNorm ω * vecNorm z : ℝ) : ℂ) := by
        dsimp only [ip, u, v]
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_div₀, Complex.conj_ofReal, Complex.ofReal_mul, ← div_eq_mul_inv]
        ring
      rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hω.le hz.le), div_pow,
        mul_pow, vecNorm, vecNorm, Real.sq_sqrt (vecNormSq_nonneg ω), Real.sq_sqrt (vecNormSq_nonneg z)]
    have hpd_eq : (pluckerDist ω z) ^ 2 = pluckerNormSq ω z / (vecNormSq ω * vecNormSq z) := by
      rw [pluckerDist, div_pow, mul_pow, pluckerNorm, vecNorm, vecNorm,
        Real.sq_sqrt (pluckerNormSq_nonneg _ _), Real.sq_sqrt (vecNormSq_nonneg ω),
        Real.sq_sqrt (vecNormSq_nonneg z)]
    rw [hpd_eq, hip_eq, ← add_div, hL, div_self hden_pos.ne']
  set lam : ℂ := if ip = 0 then 1 else starRingEnd ℂ ip / (‖ip‖ : ℂ)
  have hlam_norm : ‖lam‖ = 1 := by
    dsimp only [lam]
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr h0)
  have hlam_ip : lam * ip = (‖ip‖ : ℂ) := by
    dsimp only [lam]
    split_ifs with h0
    · simp [h0]
    · rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, sq,
        Complex.ofReal_mul]
      have hne : (‖ip‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      exact mul_div_cancel_right₀ _ hne
  have hsum_diff : ∑ k : Fin 4, ‖u k - lam * v k‖ ^ 2 = 2 - 2 * ‖ip‖ := by
    have hC : ((∑ k : Fin 4, ‖u k - lam * v k‖ ^ 2 : ℝ) : ℂ) = ((2 - 2 * ‖ip‖ : ℝ) : ℂ) := by
      have hexp : ∀ k : Fin 4, ((‖u k - lam * v k‖ ^ 2 : ℝ) : ℂ) =
          ((‖u k‖ ^ 2 : ℝ) : ℂ) + ((‖v k‖ ^ 2 : ℝ) : ℂ) -
            lam * (starRingEnd ℂ (u k) * v k) - starRingEnd ℂ (lam * (starRingEnd ℂ (u k) * v k)) := fun k => by
        rw [Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow,
          ← Complex.mul_conj', ← Complex.mul_conj', ← Complex.mul_conj']
        have hlam_sq : lam * starRingEnd ℂ lam = 1 := by
          rw [Complex.mul_conj', hlam_norm]; simp
        simp only [map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        calc (u k - lam * v k) * (starRingEnd ℂ (u k) - starRingEnd ℂ lam * starRingEnd ℂ (v k))
            = u k * starRingEnd ℂ (u k) + (lam * starRingEnd ℂ lam) * (v k * starRingEnd ℂ (v k)) -
              lam * (starRingEnd ℂ (u k) * v k) -
              starRingEnd ℂ lam * (u k * starRingEnd ℂ (v k)) := by ring
          _ = _ := by rw [hlam_sq, one_mul]
      rw [Complex.ofReal_sum]
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum]
      have h1 : ∑ k : Fin 4, ((‖u k‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, hu_sq]; simp
      have h2 : ∑ k : Fin 4, ((‖v k‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, hv_sq]; simp
      have h3 : lam * ∑ k : Fin 4, starRingEnd ℂ (u k) * v k = (‖ip‖ : ℂ) := hlam_ip
      have h4 : starRingEnd ℂ (∑ k : Fin 4, lam * (starRingEnd ℂ (u k) * v k)) = (‖ip‖ : ℂ) := by
        rw [← Finset.mul_sum, hlam_ip, Complex.conj_ofReal]
      rw [h1, h2, h3, h4, Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      ring
    exact Complex.ofReal_injective hC
  have hip_le_one : ‖ip‖ ≤ 1 := by
    have hsq1 : ‖ip‖ ^ 2 ≤ 1 := by linarith [sq_nonneg (pluckerDist ω z)]
    by_contra hlt; push Not at hlt
    have h1 : 1 * 1 < ‖ip‖ * ‖ip‖ := mul_lt_mul hlt hlt.le zero_lt_one (by linarith)
    rw [one_mul, ← sq] at h1
    linarith
  have hle_2pd : 2 - 2 * ‖ip‖ ≤ 2 * (pluckerDist ω z) ^ 2 := by
    have h1 : ‖ip‖ ^ 2 ≤ ‖ip‖ := by
      rw [sq]
      exact mul_le_of_le_one_right (norm_nonneg ip) hip_le_one
    linarith
  refine ⟨lam, hlam_norm, fun k => ?_⟩
  have hk_sq : ‖u k - lam * v k‖ ^ 2 ≤ 2 * (pluckerDist ω z) ^ 2 := by
    have hle_sum : ‖u k - lam * v k‖ ^ 2 ≤ ∑ r : Fin 4, ‖u r - lam * v r‖ ^ 2 :=
      Finset.single_le_sum (f := fun r : Fin 4 => ‖u r - lam * v r‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    linarith [hle_sum, hsum_diff, hle_2pd]
  calc ‖u k - lam * v k‖
      = Real.sqrt (‖u k - lam * v k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (2 * (pluckerDist ω z) ^ 2) := Real.sqrt_le_sqrt hk_sq
    _ = Real.sqrt 2 * pluckerDist ω z := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (pluckerDist_nonneg _ _)]

/-! ### Homogeneous Lipschitz Telescoping Bounds -/

private lemma norm_pow_sub_pow_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit : a ^ (k + 1) - b ^ (k + 1) = a ^ k * (a - b) + (a ^ k - b ^ k) * b := by ring
    rw [hsplit]
    have ha_k : ‖a ^ k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
    calc ‖a ^ k * (a - b) + (a ^ k - b ^ k) * b‖
        ≤ ‖a ^ k * (a - b)‖ + ‖(a ^ k - b ^ k) * b‖ := norm_add_le _ _
      _ = ‖a ^ k‖ * ‖a - b‖ + ‖a ^ k - b ^ k‖ * ‖b‖ := by rw [norm_mul, norm_mul]
      _ ≤ 1 * ‖a - b‖ + ((k : ℝ) * ‖a - b‖) * 1 :=
          (add_le_add (mul_le_mul_of_nonneg_right ha_k (norm_nonneg _))
            (mul_le_mul ih hb (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))))
      _ = ((k + 1 : ℕ) : ℝ) * ‖a - b‖ := by push_cast; ring

private lemma real_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    exact (mul_le_mul_of_nonneg_right ha1 hs0).trans (by simpa using hs1)

private lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ) (d : ι → ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (hdiff : ∀ i ∈ s, ‖f i - g i‖ ≤ (d i : ℝ) * δ) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ ((∑ i ∈ s, d i : ℕ) : ℝ) * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hsplit : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [hsplit]
    have hpf : ‖∏ i ∈ s, f i‖ ≤ 1 := by
      rw [norm_prod]
      exact real_prod_le_one s (fun i => ‖f i‖) (fun _ _ => norm_nonneg _) fun i hi =>
        hf i (Finset.mem_insert_of_mem hi)
    have hga : ‖g a‖ ≤ 1 := hg a (Finset.mem_insert_self a s)
    have hda : ‖f a - g a‖ ≤ (d a : ℝ) * δ := hdiff a (Finset.mem_insert_self a s)
    have hih : ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ ((∑ i ∈ s, d i : ℕ) : ℝ) * δ :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hg i (Finset.mem_insert_of_mem hi))
         (fun i hi => hdiff i (Finset.mem_insert_of_mem hi))
    calc ‖(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)‖
        ≤ ‖(f a - g a) * ∏ i ∈ s, f i‖ + ‖g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)‖ := norm_add_le _ _
      _ = ‖f a - g a‖ * ‖∏ i ∈ s, f i‖ + ‖g a‖ * ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ((d a : ℝ) * δ) * 1 + 1 * (((∑ i ∈ s, d i : ℕ) : ℝ) * δ) :=
          (add_le_add
            (mul_le_mul hda hpf (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hδ))
            (mul_le_mul hga hih (norm_nonneg _) zero_le_one))
      _ = ((d a + ∑ i ∈ s, d i : ℕ) : ℝ) * δ := by push_cast; ring

/-- Lipschitz bound on the unit polydisc for a homogeneous polynomial `P` of degree `D`. -/
lemma norm_eval_sub_le_of_unit {σ : Type*} [Fintype σ] {D : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous D) {u v : σ → ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ k, ‖u k‖ ≤ 1) (hv : ∀ k, ‖v k‖ ≤ 1) (hdiff : ∀ k, ‖u k - v k‖ ≤ δ) :
    ‖MvPolynomial.eval u P - MvPolynomial.eval v P‖ ≤ (D : ℝ) * l1Norm P * δ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_sub_distrib]
  calc ‖∑ e ∈ P.support, (P.coeff e * ∏ k : σ, u k ^ e k - P.coeff e * ∏ k : σ, v k ^ e k)‖
      ≤ ∑ e ∈ P.support, ‖P.coeff e * ∏ k : σ, u k ^ e k - P.coeff e * ∏ k : σ, v k ^ e k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ e ∈ P.support, ‖P.coeff e‖ * ((D : ℝ) * δ) := by
        refine Finset.sum_le_sum fun e he => ?_
        rw [← mul_sub, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hdeg : ∑ k : σ, e k = D := by
          have hw := hP (MvPolynomial.mem_support_iff.mp he)
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
        rw [← hdeg]
        exact norm_prod_sub_prod_le Finset.univ (fun k => u k ^ e k) (fun k => v k ^ e k)
          (fun k => e k) hδ
          (fun k _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hu k))
          (fun k _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hv k))
          (fun k _ => (norm_pow_sub_pow_le (hu k) (hv k) (e k)).trans
            (mul_le_mul_of_nonneg_left (hdiff k) (Nat.cast_nonneg _)))
    _ = (D : ℝ) * l1Norm P * δ := by rw [← Finset.sum_mul, l1Norm]; ring

/-- Scaling identity for homogeneous polynomials `P(c • v) = c^D * P(v)`. -/
lemma eval_smul_of_isHomogeneous {σ : Type*} {D : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous D) (c : ℂ) (v : σ → ℂ) :
    MvPolynomial.eval (fun k => c * v k) P = c ^ D * MvPolynomial.eval v P := by
  have h1 := hP.eval_smul c v
  simpa [Pi.smul_def, smul_eq_mul] using h1

/-- Evaluation bound via projective Plücker distance: for any homogeneous `Q` of degree `D`
and nonzero `ω, z : Fin 4 → ℂ`,
`‖Q(z)‖ ≤ (vecNorm z)^D * (‖Q(ω)‖ / (vecNorm ω)^D + √2 * D * l1Norm Q * pluckerDist ω z)`. -/
lemma norm_eval_le_of_pluckerDist {D : ℕ} {Q : MvPolynomial (Fin 4) ℂ} (hQ : Q.IsHomogeneous D)
    {ω z : Fin 4 → ℂ} (hω : 0 < vecNorm ω) (hz : 0 < vecNorm z) :
    ‖MvPolynomial.eval z Q‖ ≤
      (vecNorm z) ^ D *
        (‖MvPolynomial.eval ω Q‖ / (vecNorm ω) ^ D +
          Real.sqrt 2 * (D : ℝ) * l1Norm Q * pluckerDist ω z) := by
  obtain ⟨lam, hlam, hdist⟩ := exists_unit_phase_dist_le hω hz
  set u : Fin 4 → ℂ := fun k => ω k / (vecNorm ω : ℂ)
  set v : Fin 4 → ℂ := fun k => lam * (z k / (vecNorm z : ℂ))
  have hu : ∀ k, ‖u k‖ ≤ 1 := fun k => by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hω.le, div_le_one hω]
    exact norm_coord_le_vecNorm ω k
  have hv : ∀ k, ‖v k‖ ≤ 1 := fun k => by
    dsimp only [v]
    rw [norm_mul, hlam, one_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hz.le,
      div_le_one hz]
    exact norm_coord_le_vecNorm z k
  have hdiff := norm_eval_sub_le_of_unit hQ
    (mul_nonneg (Real.sqrt_nonneg 2) (pluckerDist_nonneg ω z)) hu hv hdist
  have hQu : ‖MvPolynomial.eval u Q‖ = ‖MvPolynomial.eval ω Q‖ / (vecNorm ω) ^ D := by
    have hsmul : u = fun k => ((vecNorm ω : ℂ)⁻¹) * ω k := by
      ext k; simp [u, div_eq_inv_mul]
    rw [hsmul, eval_smul_of_isHomogeneous hQ, norm_mul, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hω.le, inv_pow, inv_mul_eq_div]
  have hQv : ‖MvPolynomial.eval v Q‖ = ‖MvPolynomial.eval z Q‖ / (vecNorm z) ^ D := by
    have hsmul : v = fun k => (lam * (vecNorm z : ℂ)⁻¹) * z k := by
      ext k; simp [v, div_eq_inv_mul, mul_assoc]
    rw [hsmul, eval_smul_of_isHomogeneous hQ, norm_mul, norm_pow, norm_mul, hlam, one_mul,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hz.le, inv_pow, inv_mul_eq_div]
  have htri : ‖MvPolynomial.eval v Q‖ ≤ ‖MvPolynomial.eval u Q‖ +
      ‖MvPolynomial.eval u Q - MvPolynomial.eval v Q‖ := by
    have h1 : MvPolynomial.eval v Q = MvPolynomial.eval u Q -
        (MvPolynomial.eval u Q - MvPolynomial.eval v Q) := by ring
    calc ‖MvPolynomial.eval v Q‖
        = ‖MvPolynomial.eval u Q - (MvPolynomial.eval u Q - MvPolynomial.eval v Q)‖ := congrArg norm h1
      _ ≤ ‖MvPolynomial.eval u Q‖ + ‖MvPolynomial.eval u Q - MvPolynomial.eval v Q‖ := norm_sub_le _ _
  have hdiv : ‖MvPolynomial.eval z Q‖ / (vecNorm z) ^ D ≤
      ‖MvPolynomial.eval ω Q‖ / (vecNorm ω) ^ D +
        Real.sqrt 2 * (D : ℝ) * l1Norm Q * pluckerDist ω z := by
    rw [← hQv, ← hQu]
    have hmul_eq : (D : ℝ) * l1Norm Q * (Real.sqrt 2 * pluckerDist ω z) =
        Real.sqrt 2 * (D : ℝ) * l1Norm Q * pluckerDist ω z := by ring
    linarith [htri, hdiff, hmul_eq]
  have hzD : 0 < (vecNorm z) ^ D := pow_pos hz D
  rwa [div_le_iff₀ hzD, mul_comm] at hdiv

/-- Lower bound on `pluckerDist ω z` when a homogeneous polynomial `B` vanishes at `z`. -/
lemma pluckerDist_ge_of_eval_zero {D : ℕ} {B : MvPolynomial (Fin 4) ℂ} (hB : B.IsHomogeneous D)
    {ω z : Fin 4 → ℂ} (hω : 0 < vecNorm ω) (hz : 0 < vecNorm z)
    (hz0 : MvPolynomial.eval z B = 0) :
    ‖MvPolynomial.eval ω B‖ ≤ Real.sqrt 2 * (D : ℝ) * l1Norm B * (vecNorm ω) ^ D * pluckerDist ω z := by
  have h := norm_eval_le_of_pluckerDist hB hz hω
  rw [hz0, norm_zero, zero_div, zero_add] at h
  have hsymm : pluckerDist z ω = pluckerDist ω z := by
    have hsq : pluckerNormSq z ω = pluckerNormSq ω z := by
      simp only [pluckerNormSq, Fin.sum_univ_six, plucker]
      have hswap : ∀ a b c d : ℂ, ‖a * b - c * d‖ = ‖d * c - b * a‖ := fun a b c d => by
        rw [show a * b - c * d = -(d * c - b * a) by ring, norm_neg]
      simp only [hswap]
    rw [pluckerDist, pluckerDist, pluckerNorm, pluckerNorm, hsq, mul_comm (vecNorm z)]
  rw [hsymm] at h
  linarith

end PluckerAndLagrange

section ComplexSpecialization

/-- Going-Up + `IsAlgClosed.lift`: any ring homomorphism `φ : R →+* ℂ` extends to any integral
domain extension `S / R` with injective `algebraMap R S`. -/
lemma exists_ringHom_comp_eq_of_isIntegral {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (algebraMap R S)) (φ : R →+* ℂ) :
    ∃ Φ : S →+* ℂ, ∀ r : R, Φ (algebraMap R S r) = φ r := by
  let P : Ideal R := RingHom.ker φ
  have hP_prime : P.IsPrime := RingHom.ker_isPrime φ
  have hker_le : RingHom.ker (algebraMap R S) ≤ P := by
    intro r hr
    rw [RingHom.mem_ker] at hr
    have hr0 : r = 0 := hinj (hr.trans (map_zero _).symm)
    subst hr0; exact P.zero_mem
  obtain ⟨Q, hQ_prime, hQ_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := S) P hker_le
  let Rbar := R ⧸ P
  let Sbar := S ⧸ Q
  have : IsDomain Rbar := Ideal.Quotient.isDomain P
  have : IsDomain Sbar := Ideal.Quotient.isDomain Q
  have hle : P ≤ Ideal.comap (algebraMap R S) Q := le_of_eq hQ_under.symm
  let fbar : Rbar →+* Sbar := Ideal.quotientMap Q (algebraMap R S) hle
  have hfbar_inj : Function.Injective fbar := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk Q (algebraMap R S r) = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx
    have hrP : r ∈ P := by rw [← hQ_under]; exact hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hrP
  let gbar : Rbar →+* ℂ := Ideal.Quotient.lift P φ fun _ hr => hr
  have hgbar_inj : Function.Injective gbar := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change φ r = 0 at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let _ : Algebra Rbar Sbar := fbar.toAlgebra
  let _ : Algebra Rbar ℂ := gbar.toAlgebra
  have : FaithfulSMul Rbar Sbar := (faithfulSMul_iff_algebraMap_injective Rbar Sbar).mpr hfbar_inj
  have : FaithfulSMul Rbar ℂ := (faithfulSMul_iff_algebraMap_injective Rbar ℂ).mpr hgbar_inj
  have : Module.IsTorsionFree Rbar Sbar :=
    Module.IsTorsionFree.of_smul_eq_zero fun {r x} h => by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp (fun hr => hfbar_inj (hr.trans (map_zero _).symm)) id
  have : Module.IsTorsionFree Rbar ℂ :=
    Module.IsTorsionFree.of_smul_eq_zero fun {r x} h => by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp (fun hr => hgbar_inj (hr.trans (map_zero _).symm)) id
  have : Algebra.IsIntegral Rbar Sbar := ⟨fun y => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hp_monic, hp_root⟩ := Algebra.IsIntegral.isIntegral (R := R) s
    refine ⟨p.map (Ideal.Quotient.mk P), hp_monic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap Rbar Sbar).comp (Ideal.Quotient.mk P) =
        (Ideal.Quotient.mk Q).comp (algebraMap R S) := by
      ext r; rfl
    rw [hcomp, ← Polynomial.hom_eval₂, hp_root, map_zero]⟩
  have : Algebra.IsAlgebraic Rbar Sbar := Algebra.IsIntegral.isAlgebraic
  let ψ : Sbar →ₐ[Rbar] ℂ := IsAlgClosed.lift
  refine ⟨ψ.toRingHom.comp (Ideal.Quotient.mk Q), fun r => ?_⟩
  change ψ (Ideal.Quotient.mk Q (algebraMap R S r)) = φ r
  have heq : Ideal.Quotient.mk Q (algebraMap R S r) = algebraMap Rbar Sbar (Ideal.Quotient.mk P r) := rfl
  rw [heq, ψ.commutes]
  rfl

/-- Complex specialization of the Chow form and resultant over `ℤ` at any `u : Fin m × Fin 4 → ℂ`
where `(chowLead h𝔭 hdim)(u) ≠ 0`: produces `d = chowDeg h𝔭 hdim` points `z : Fin d → Fin 4 → ℂ`
on `V(𝔭)` (with `z σ 0 = 1`) giving the linear splitting of `chowForm(u, ·)` and the exact
product formula `resultant(u) = chowLead(u)^D * ∏_σ Q(z σ)`. -/
theorem chowForm_resultant_eval_complex {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {D : ℕ} {Q : MvPolynomial (Fin 4) ℤ} (hQ_hom : Q.IsHomogeneous D)
    (u : Fin m × Fin 4 → ℂ)
    (hlead : MvPolynomial.eval₂ (Int.castRingHom ℂ) u (chowLead h𝔭 hdim) ≠ 0) :
    ∃ z : Fin (chowDeg h𝔭 hdim) → Fin 4 → ℂ,
      (∀ σ, z σ 0 = 1) ∧
      (∀ σ, ∀ (dH : ℕ) (H : MvPolynomial (Fin 4) ℤ), H.IsHomogeneous dH → H ∈ 𝔭 →
        MvPolynomial.eval₂ (Int.castRingHom ℂ) (z σ) H = 0) ∧
      (∀ x : Fin 4 → ℂ,
        MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun p => Fin.lastCases x (fun j k => u (j, k)) p.1 p.2)
          (chowForm h𝔭 hdim) =
        MvPolynomial.eval₂ (Int.castRingHom ℂ) u (chowLead h𝔭 hdim) *
          ∏ σ : Fin (chowDeg h𝔭 hdim), ∑ k : Fin 4, x k * z σ k) ∧
      MvPolynomial.eval₂ (Int.castRingHom ℂ) u (resultant h𝔭 hdim hQ_hom) =
        (MvPolynomial.eval₂ (Int.castRingHom ℂ) u (chowLead h𝔭 hdim)) ^ D *
          ∏ σ : Fin (chowDeg h𝔭 hdim), MvPolynomial.eval₂ (Int.castRingHom ℂ) (z σ) Q := by
  classical
  have : IsDomain (CoordRing 𝔭) := coordRing_isDomain h𝔭
  let _ : Algebra (E1 ℤ m) (L1 𝔭 m) := (embE1 h𝔭 hdim).toAlgebra
  have : FiniteDimensional (E1 ℤ m) (L1 𝔭 m) := L1_finiteDimensional h𝔭 hdim
  have : Algebra.IsSeparable (E1 ℤ m) (L1 𝔭 m) := L1_isSeparable h𝔭 hdim
  set R := R1 ℤ m
  set Ω := Omega ℤ m
  set c : R := chowLead h𝔭 hdim
  set cΩ : Ω := algebraMap R Ω c
  set cu : ℂ := MvPolynomial.eval₂ (Int.castRingHom ℂ) u c
  set Emb := L1 𝔭 m →ₐ[E1 ℤ m] Ω
  set d := chowDeg h𝔭 hdim
  have hd_pos : 1 ≤ d := chowDeg_pos h𝔭 hdim
  have hcard : Fintype.card Emb = d := by
    dsimp only [d]
    rw [chowDeg_eq_finrank h𝔭 hdim]
    exact AlgHom.card (E1 ℤ m) (L1 𝔭 m) Ω
  let eEmb : Fin d ≃ Emb := (Fintype.equivFinOfCardEq hcard).symm
  -- Build the integral `R`-subalgebra `A ⊆ Ω` generated by `{cΩ * β_σ(k)}`
  let gen : Emb × Fin 4 → Ω := fun p => cΩ * betaPoint h𝔭 hdim p.1 p.2
  let A : Subalgebra R Ω := Algebra.adjoin R (Set.range gen)
  have : Algebra.IsIntegral R A := by
    have hle : A ≤ integralClosure R Ω := Algebra.adjoin_le fun _ hx => by
      rcases hx with ⟨⟨σ, k⟩, rfl⟩
      exact chowLead_mul_betaPoint_isIntegral h𝔭 hdim σ k
    exact ⟨fun a => (isIntegral_algHom_iff A.val Subtype.val_injective).mp (hle a.2)⟩
  have hR_inj_Ω : Function.Injective (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R (E1 ℤ m) Ω]
    exact (algebraMap (E1 ℤ m) Ω).injective.comp (IsFractionRing.injective R (E1 ℤ m))
  have hR_inj_A : Function.Injective (algebraMap R A) := fun r₁ r₂ h =>
    hR_inj_Ω (congrArg Subtype.val h)
  -- Lift `φ := eval₂ (Int.castRingHom ℂ) u : R →+* ℂ` to `Φ : A →+* ℂ`!
  let φ : R →+* ℂ := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) u
  obtain ⟨Φ, hΦ⟩ := exists_ringHom_comp_eq_of_isIntegral (S := A) hR_inj_A φ
  have hΦ_c : Φ (algebraMap R A c) = cu := hΦ c
  let cβ : Emb → Fin 4 → A := fun σ k => ⟨gen (σ, k), Algebra.subset_adjoin ⟨(σ, k), rfl⟩⟩
  let z : Fin d → Fin 4 → ℂ := fun i k => Φ (cβ (eEmb i) k) / cu
  have hcβ_val : ∀ σ k, (cβ σ k : Ω) = cΩ * betaPoint h𝔭 hdim σ k := fun _ _ => rfl
  have hΦ_cβ : ∀ i k, Φ (cβ (eEmb i) k) = cu * z i k := fun i k => by
    dsimp only [z]; exact (mul_div_cancel₀ _ hlead).symm
  -- Verify all 4 properties!
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · -- (1) `z i 0 = 1`
    intro i
    dsimp only [z]
    have h0 : cβ (eEmb i) 0 = algebraMap R A c := by
      apply Subtype.ext
      change cΩ * betaPoint h𝔭 hdim (eEmb i) 0 = cΩ
      rw [show betaPoint h𝔭 hdim (eEmb i) 0 = 1 from rfl, mul_one]
    rw [h0, hΦ_c, div_self hlead]
  · -- (2) `∀ H ∈ 𝔭` homog of deg `dH`, `H(z i) = 0`
    intro i dH H hH_hom hH_mem
    have hH_cβ : MvPolynomial.eval₂ (algebraMap ℤ A) (cβ (eEmb i)) H = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero]
      have hval : ((MvPolynomial.eval₂ (algebraMap ℤ A) (cβ (eEmb i)) H : A) : Ω) =
          MvPolynomial.eval₂ (algebraMap ℤ Ω) (fun k => cΩ * betaPoint h𝔭 hdim (eEmb i) k) H := by
        change A.val.toRingHom (MvPolynomial.eval₂ (algebraMap ℤ A) (cβ (eEmb i)) H) = _
        rw [MvPolynomial.hom_eval₂]
        rfl
      rw [hval]
      have hsmul : MvPolynomial.eval₂ (algebraMap ℤ Ω) (fun k => cΩ * betaPoint h𝔭 hdim (eEmb i) k) H =
          cΩ ^ dH * MvPolynomial.eval₂ (algebraMap ℤ Ω) (betaPoint h𝔭 hdim (eEmb i)) H := by
        have h1 := (hH_hom.map (algebraMap ℤ Ω)).eval_smul cΩ (betaPoint h𝔭 hdim (eEmb i))
        simpa [MvPolynomial.eval_map, Pi.smul_def, smul_eq_mul] using h1
      rw [hsmul, (eval₂_betaPoint_eq_zero_iff h𝔭 hdim (eEmb i) hH_hom).mpr hH_mem, mul_zero]
    have hΦ_eval : Φ (MvPolynomial.eval₂ (algebraMap ℤ A) (cβ (eEmb i)) H) =
        MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun k => cu * z i k) H := by
      rw [MvPolynomial.hom_eval₂]
      congr 1
      · ext n; simp
      · ext k; exact hΦ_cβ i k
    have h0 : MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun k => cu * z i k) H = 0 := by
      rw [← hΦ_eval, hH_cβ, map_zero]
    have hsmul_C : MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun k => cu * z i k) H =
        cu ^ dH * MvPolynomial.eval₂ (Int.castRingHom ℂ) (z i) H := by
      have h1 := (hH_hom.map (Int.castRingHom ℂ)).eval_smul cu (z i)
      simpa [MvPolynomial.eval_map, Pi.smul_def, smul_eq_mul] using h1
    rw [hsmul_C] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero dH hlead)
  · -- (3) `chowForm(u, x) = cu * ∏ i, ∑ k, x k * z i k`
    intro x
    let splitA : MvPolynomial (Fin (m + 1) × Fin 4) ℤ →+* MvPolynomial (Fin 4) A :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap ℤ A)) fun p =>
        Fin.lastCases (MvPolynomial.X p.2) (fun j => MvPolynomial.C (algebraMap R A (MvPolynomial.X (j, p.2)))) p.1
    have hsplitA_val : (splitA (chowForm h𝔭 hdim)).map A.val.toRingHom =
        evalRowsLtOmega ℤ m (chowForm h𝔭 hdim) := by
      have hcomp : (MvPolynomial.map A.val.toRingHom).comp splitA = (evalRowsLtOmega ℤ m).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro n; simp [splitA]
        · rintro ⟨j, k⟩
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [splitA, evalRowsLtOmega_X_last]
          · simp [splitA, evalRowsLtOmega_X_castSucc]; rfl
      exact RingHom.congr_fun hcomp (chowForm h𝔭 hdim)
    -- In `MvPolynomial (Fin 4) A`, `C (c^(d-1)) * splitA F = ∏_σ (∑_k X_k * C (cβ σ k))`!
    have hsplit_eq : MvPolynomial.C ((algebraMap R A c) ^ (d - 1)) * splitA (chowForm h𝔭 hdim) =
        ∏ σ : Emb, ∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.C (cβ σ k) := by
      apply MvPolynomial.map_injective A.val.toRingHom Subtype.val_injective
      rw [map_mul, MvPolynomial.map_C, hsplitA_val, chowForm_splits h𝔭 hdim, map_prod]
      have hA_c : A.val.toRingHom ((algebraMap R A c) ^ (d - 1)) = cΩ ^ (d - 1) := by
        rw [map_pow]; rfl
      rw [hA_c, ← mul_assoc, ← MvPolynomial.C_mul, ← pow_succ, Nat.sub_add_cancel hd_pos]
      have hprod_eq : (∏ σ : Emb, (∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.C (cβ σ k)).map A.val.toRingHom) =
          MvPolynomial.C (cΩ ^ d) * splitProd h𝔭 hdim := by
        have hfac : ∀ σ : Emb,
            (∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.C (cβ σ k)).map A.val.toRingHom =
              MvPolynomial.C cΩ * ∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.C (betaPoint h𝔭 hdim σ k) := fun σ => by
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
          change MvPolynomial.X k * MvPolynomial.C (cΩ * betaPoint h𝔭 hdim σ k) = _
          rw [MvPolynomial.C_mul]; ring
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard,
          ← map_pow]
        rfl
      exact hprod_eq.symm
    -- Apply `MvPolynomial.eval₂Hom Φ x` to `hsplit_eq`!
    have hev := congrArg (MvPolynomial.eval₂Hom Φ x) hsplit_eq
    have hlhs : MvPolynomial.eval₂Hom Φ x (splitA (chowForm h𝔭 hdim)) =
        MvPolynomial.eval₂ (Int.castRingHom ℂ)
          (fun p => Fin.lastCases x (fun j k => u (j, k)) p.1 p.2) (chowForm h𝔭 hdim) := by
      have hcomp : (MvPolynomial.eval₂Hom Φ x).comp splitA =
          MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
            (fun p => Fin.lastCases x (fun j k => u (j, k)) p.1 p.2) := by
        apply MvPolynomial.ringHom_ext
        · intro n; simp [splitA]
        · rintro ⟨j, k⟩
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [splitA]
          · simp only [RingHom.comp_apply, splitA, MvPolynomial.eval₂Hom_X',
              Fin.lastCases_castSucc, MvPolynomial.eval₂Hom_C, hΦ]
            dsimp only [φ]
            exact MvPolynomial.eval₂Hom_X' _ _ _
      exact RingHom.congr_fun hcomp (chowForm h𝔭 hdim)
    rw [map_mul, MvPolynomial.eval₂Hom_C, map_pow, hΦ_c, hlhs, map_prod] at hev
    have hrhs : (∏ σ : Emb, MvPolynomial.eval₂Hom Φ x (∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.C (cβ σ k))) =
        cu ^ d * ∏ i : Fin d, ∑ k : Fin 4, x k * z i k := by
      rw [← Equiv.prod_comp eEmb]
      have hterm : ∀ i : Fin d,
          MvPolynomial.eval₂Hom Φ x (∑ k : Fin 4, MvPolynomial.X k * MvPolynomial.C (cβ (eEmb i) k)) =
            cu * ∑ k : Fin 4, x k * z i k := fun i => by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, hΦ_cβ i k]
        ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hrhs] at hev
    have hpow : cu ^ d = cu ^ (d - 1) * cu := by rw [← pow_succ, Nat.sub_add_cancel hd_pos]
    rw [hpow, mul_assoc] at hev
    exact mul_left_cancel₀ (pow_ne_zero (d - 1) hlead) hev
  · -- (4) `resultant(u) = cu^D * ∏ i, Q(z i)`
    have hres_A : (algebraMap R A c) ^ ((d - 1) * D) * algebraMap R A (resultant h𝔭 hdim hQ_hom) =
        ∏ σ : Emb, MvPolynomial.eval₂ (algebraMap ℤ A) (cβ σ) Q := by
      apply Subtype.ext
      have hLHS : (((algebraMap R A c) ^ ((d - 1) * D) * algebraMap R A (resultant h𝔭 hdim hQ_hom) : A) : Ω) =
          cΩ ^ ((d - 1) * D) * algebraMap R Ω (resultant h𝔭 hdim hQ_hom) := by
        simp [cΩ]
      rw [hLHS, resultant_algebraMap_Omega h𝔭 hdim hQ_hom]
      have hRHS : ((∏ σ : Emb, MvPolynomial.eval₂ (algebraMap ℤ A) (cβ σ) Q : A) : Ω) =
          cΩ ^ (d * D) * ∏ σ : Emb, MvPolynomial.eval₂ (algebraMap ℤ Ω) (betaPoint h𝔭 hdim σ) Q := by
        change A.val (∏ σ : Emb, MvPolynomial.eval₂ (algebraMap ℤ A) (cβ σ) Q) = _
        rw [map_prod]
        have hfac : ∀ σ : Emb,
            A.val.toRingHom (MvPolynomial.eval₂ (algebraMap ℤ A) (cβ σ) Q) =
              cΩ ^ D * MvPolynomial.eval₂ (algebraMap ℤ Ω) (betaPoint h𝔭 hdim σ) Q := fun σ => by
          rw [MvPolynomial.hom_eval₂]
          have hsmul := (hQ_hom.map (algebraMap ℤ Ω)).eval_smul cΩ (betaPoint h𝔭 hdim σ)
          simpa [MvPolynomial.eval_map, Pi.smul_def, smul_eq_mul, cβ, gen] using hsmul
        change ∏ σ : Emb, A.val.toRingHom (MvPolynomial.eval₂ (algebraMap ℤ A) (cβ σ) Q) = _
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard,
          ← pow_mul, mul_comm D d]
      rw [hRHS, ← mul_assoc, ← pow_add]
      congr 2
      have h1 : (d - 1) * D + D = d * D := by
        calc (d - 1) * D + D = (d - 1 + 1) * D := by ring
          _ = d * D := by rw [Nat.sub_add_cancel hd_pos]
      rw [h1]
    have hΦ_res := congrArg Φ hres_A
    rw [map_mul, map_pow, hΦ_c, hΦ, map_prod] at hΦ_res
    have hRHS_C : (∏ σ : Emb, Φ (MvPolynomial.eval₂ (algebraMap ℤ A) (cβ σ) Q)) =
        cu ^ (d * D) * ∏ i : Fin d, MvPolynomial.eval₂ (Int.castRingHom ℂ) (z i) Q := by
      rw [← Equiv.prod_comp eEmb]
      have hfac : ∀ i : Fin d,
          Φ (MvPolynomial.eval₂ (algebraMap ℤ A) (cβ (eEmb i)) Q) =
            cu ^ D * MvPolynomial.eval₂ (Int.castRingHom ℂ) (z i) Q := fun i => by
        rw [MvPolynomial.hom_eval₂]
        have heq : MvPolynomial.eval₂ (Φ.comp (algebraMap ℤ A)) (fun k => Φ (cβ (eEmb i) k)) Q =
            MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun k => cu * z i k) Q := by
          congr 1
          · ext n; simp
          · ext k; exact hΦ_cβ i k
        rw [heq]
        have hsmul := (hQ_hom.map (Int.castRingHom ℂ)).eval_smul cu (z i)
        simpa [MvPolynomial.eval_map, Pi.smul_def, smul_eq_mul] using hsmul
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul, mul_comm D d]
    rw [hRHS_C] at hΦ_res
    have hpow : cu ^ (d * D) = cu ^ ((d - 1) * D) * cu ^ D := by
      rw [← pow_add]
      congr 1
      have h1 : (d - 1) * D + D = d * D := by
        calc (d - 1) * D + D = (d - 1 + 1) * D := by ring
          _ = d * D := by rw [Nat.sub_add_cancel hd_pos]
      exact h1.symm
    rw [hpow, mul_assoc] at hΦ_res
    exact mul_left_cancel₀ (pow_ne_zero ((d - 1) * D) hlead) hΦ_res

end ComplexSpecialization

section RowShearInvariance

/-- A polynomial in `MvPolynomial (Fin n) ℂ` vanishing on all integer tuples `ℤ^n` is zero. -/
private lemma mvPoly_eq_zero_of_eval_int_eq_zero : ∀ {n : ℕ} {p : MvPolynomial (Fin n) ℂ},
    (∀ v : Fin n → ℤ, MvPolynomial.eval (fun i => (v i : ℂ)) p = 0) → p = 0 := by
  intro n
  induction n with
  | zero =>
    intro p hp
    have hpeq : p = MvPolynomial.C (p.coeff 0) := by
      ext e
      have he0 : e = 0 := by ext i; exact Fin.elim0 i
      subst he0; simp
    have h0 := hp Fin.elim0
    rw [hpeq, MvPolynomial.eval_C] at h0
    rw [hpeq, h0, map_zero]
  | succ n ih =>
    intro p hp
    let e := MvPolynomial.finSuccEquiv ℂ n
    have hC : ∀ a : MvPolynomial (Fin n) ℂ,
        e.symm (Polynomial.C a) = MvPolynomial.rename Fin.succ a := fun a => by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      induction a using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.rename_C]; exact (e.commutes c).symm
      | add a₁ a₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
      | mul_X a i ha =>
        rw [map_mul, map_mul, map_mul, MvPolynomial.rename_X, ha]
        congr 1
        exact MvPolynomial.finSuccEquiv_X_succ.symm
    have hX : e.symm Polynomial.X = MvPolynomial.X 0 := by
      apply e.injective; rw [AlgEquiv.apply_symm_apply]; exact MvPolynomial.finSuccEquiv_X_zero.symm
    have heval : ∀ (x₀ : ℂ) (c' : Fin n → ℂ) (r : Polynomial (MvPolynomial (Fin n) ℂ)),
        MvPolynomial.eval (Fin.cons x₀ c') (e.symm r) = (r.map (MvPolynomial.eval c')).eval x₀ := by
      intro x₀ c' r
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ hr₁ hr₂ =>
        rw [map_add, map_add, Polynomial.map_add, Polynomial.eval_add, hr₁, hr₂]
      | monomial d a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          hC, hX, MvPolynomial.eval_rename, MvPolynomial.eval_X, Fin.cons_zero]
        congr 1
    -- For every `v' : Fin n → ℤ`, the univariate polynomial `(e p).map (eval v')` vanishes on all `ℤ`, hence is `0`!
    have hcoeff_zero : ∀ k : ℕ, (e p).coeff k = 0 := by
      intro k
      refine ih fun v' => ?_
      set q : Polynomial ℂ := (e p).map (MvPolynomial.eval (fun i => (v' i : ℂ)))
      have hq_int : ∀ z : ℤ, q.eval (z : ℂ) = 0 := fun z => by
        have h1 := hp (Fin.cons (α := fun _ => ℤ) z v')
        have hcons : (fun i : Fin (n + 1) => ((Fin.cons (α := fun _ => ℤ) z v' i : ℤ) : ℂ)) =
            Fin.cons (α := fun _ => ℂ) (z : ℂ) (fun i => (v' i : ℂ)) := by
          ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        rw [hcons, ← e.symm_apply_apply p, heval] at h1
        exact h1
      have hq0 : q = 0 := by
        by_contra hne
        have hinf : (Set.range (Int.cast : ℤ → ℂ)).Infinite :=
          Set.infinite_range_of_injective Int.cast_injective
        obtain ⟨x, ⟨z, rfl⟩, hxnot⟩ := (hinf.sdiff (Finset.finite_toSet q.roots.toFinset)).nonempty
        exact hxnot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hq_int z)))
      have hc := congrArg (fun r : Polynomial ℂ => r.coeff k) hq0
      simpa [q] using hc
    have hep0 : e p = 0 := AddMonoidAlgebra.ext (Finsupp.ext fun k => by
      simpa using hcoeff_zero k)
    exact e.injective (hep0.trans (map_zero _).symm)

private lemma chowForm_row_sum {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    {e : Fin (m + 1) × Fin 4 →₀ ℕ} (he : e ∈ (chowForm h𝔭 hdim).support) (j : Fin (m + 1)) :
    ∑ k : Fin 4, e (j, k) = chowDeg h𝔭 hdim := by
  have hw := chowForm_isWeightedHomogeneous h𝔭 hdim j (MvPolynomial.mem_support_iff.mp he)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
  simp only [rowWeight, smul_eq_mul, mul_ite, mul_one, mul_zero] at hw
  rw [Fintype.sum_prod_type] at hw
  have hinner : ∀ x : Fin (m + 1), (∑ k : Fin 4, if x = j then e (x, k) else 0) =
      if x = j then ∑ k : Fin 4, e (x, k) else 0 := fun x => by
    split_ifs <;> simp
  simp_rw [hinner] at hw
  simpa [Finset.sum_ite_eq'] using hw

/-- Row-shear invariance of `chowForm` for integer shear parameters `lam : Fin m → ℤ`. -/
lemma chowForm_row_shear_int {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) (lam : Fin m → ℤ) :
    let σ : MvPolynomial (Fin (m + 1) × Fin 4) ℤ →ₐ[ℤ] MvPolynomial (Fin (m + 1) × Fin 4) ℤ :=
      MvPolynomial.aeval fun p =>
        Fin.lastCases (MvPolynomial.X (Fin.last m, p.2))
          (fun j => MvPolynomial.X (j.castSucc, p.2) + MvPolynomial.C (lam j) * MvPolynomial.X (Fin.last m, p.2)) p.1
    σ (chowForm h𝔭 hdim) = chowForm h𝔭 hdim := by
  classical
  intro σ
  set F := chowForm h𝔭 hdim
  set d := chowDeg h𝔭 hdim
  have hF0 : F ≠ 0 := chowForm_ne_zero h𝔭 hdim
  -- 1. `phiChow (σ F) = 0`, hence `F ∣ σ F`
  let τ : MvPolynomial (Fin (m + 1) × Fin 3) (FuncField 𝔭) →ₐ[FuncField 𝔭]
      MvPolynomial (Fin (m + 1) × Fin 3) (FuncField 𝔭) :=
    MvPolynomial.aeval fun p =>
      Fin.lastCases (MvPolynomial.X (Fin.last m, p.2))
        (fun j => MvPolynomial.X (j.castSucc, p.2) +
          MvPolynomial.C (algebraMap ℤ (FuncField 𝔭) (lam j)) * MvPolynomial.X (Fin.last m, p.2)) p.1
  have hcomm : ∀ g, phiChow 𝔭 m (σ g) = τ (phiChow 𝔭 m g) := by
    have hcomp : (phiChow 𝔭 m).toRingHom.comp σ.toRingHom =
        τ.toRingHom.comp (phiChow 𝔭 m).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro n; simp [σ, τ, phiChow]
      · rintro ⟨j, k⟩
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · refine Fin.cases ?_ (fun i => ?_) k
          · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, σ,
              MvPolynomial.aeval_X, Fin.lastCases_last, phiChow, Fin.cases_zero, linForm,
              map_neg, map_sum, map_mul, τ, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          · simp [σ, τ, phiChow]
        · refine Fin.cases ?_ (fun i => ?_) k
          · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, σ,
              MvPolynomial.aeval_X, Fin.lastCases_castSucc, map_add, map_mul, MvPolynomial.aeval_C,
              phiChow, Fin.cases_zero, linForm, map_neg, map_sum, τ, MvPolynomial.algebraMap_eq]
            rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum,
              ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have halg : algebraMap ℤ (MvPolynomial (Fin (m + 1) × Fin 3) (FuncField 𝔭)) (lam j') =
                MvPolynomial.C (algebraMap ℤ (FuncField 𝔭) (lam j')) := rfl
            rw [halg]; ring
          · simp [σ, τ, phiChow]
    exact fun g => RingHom.congr_fun hcomp g
  have hdvd : F ∣ σ F := by
    rw [← phiChow_eq_zero_iff_dvd h𝔭 hdim, hcomm, (phiChow_eq_zero_iff_dvd h𝔭 hdim F).mpr dvd_rfl,
      map_zero]
  obtain ⟨Q, hQ⟩ := hdvd
  -- 2. Total degree of `σ F` equals total degree of `F`, so `Q = C c`!
  have hF_hom : F.IsHomogeneous ((m + 1) * d) := by
    intro e he
    have heS : e ∈ F.support := MvPolynomial.mem_support_iff.mpr he
    have hrow : ∀ j : Fin (m + 1), ∑ k : Fin 4, e (j, k) = d := fun j =>
      chowForm_row_sum h𝔭 hdim heS j
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [Pi.one_apply, smul_eq_mul, mul_one, Fintype.sum_prod_type, hrow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
  have hσF_hom : (σ F).IsHomogeneous ((m + 1) * d) := by
    have hσ_lin : ∀ p : Fin (m + 1) × Fin 4, (σ (MvPolynomial.X p)).IsHomogeneous 1 := by
      rintro ⟨j, k⟩
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simpa [σ] using MvPolynomial.isHomogeneous_X ℤ (Fin.last m, k)
      · simp only [σ, MvPolynomial.aeval_X, Fin.lastCases_castSucc]
        have h2 : (MvPolynomial.C (lam j') * MvPolynomial.X (Fin.last m, k)).IsHomogeneous 1 := by
          simpa using (MvPolynomial.isHomogeneous_C _ (lam j')).mul
            (MvPolynomial.isHomogeneous_X ℤ (Fin.last m, k))
        exact (MvPolynomial.isHomogeneous_X ℤ (j'.castSucc, k)).add h2
    have hσ_hom : ∀ (n : ℕ) (P : MvPolynomial (Fin (m + 1) × Fin 4) ℤ),
        P.IsHomogeneous n → (σ P).IsHomogeneous n := by
      intro n P hP
      rw [P.as_sum, map_sum]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
      rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
      have hdeg : ∑ p : Fin (m + 1) × Fin 4, e p = n := by
        have hw := hP (MvPolynomial.mem_support_iff.mp he)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
      have hC_hom : (σ (MvPolynomial.C (P.coeff e))).IsHomogeneous 0 := by
        simpa [σ] using MvPolynomial.isHomogeneous_C _ (P.coeff e)
      have hprod_hom : (e.prod fun p k => σ (MvPolynomial.X p) ^ k).IsHomogeneous n := by
        rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← hdeg]
        have hgen : ∀ s : Finset (Fin (m + 1) × Fin 4),
            (∏ p ∈ s, σ (MvPolynomial.X p) ^ e p).IsHomogeneous (∑ p ∈ s, e p) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using MvPolynomial.isHomogeneous_one _ ℤ
          | @insert p s hp ih =>
            rw [Finset.prod_insert hp, Finset.sum_insert hp]
            have hpow : (σ (MvPolynomial.X p) ^ e p).IsHomogeneous (e p) := by
              simpa using (hσ_lin p).pow (e p)
            exact hpow.mul ih
        exact hgen Finset.univ
      simpa using hC_hom.mul hprod_hom
    exact hσ_hom _ F hF_hom
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQ
    -- `σ` is injective (with inverse `σ_{-lam}`)!
    let σ_inv : MvPolynomial (Fin (m + 1) × Fin 4) ℤ →ₐ[ℤ] MvPolynomial (Fin (m + 1) × Fin 4) ℤ :=
      MvPolynomial.aeval fun p =>
        Fin.lastCases (MvPolynomial.X (Fin.last m, p.2))
          (fun j => MvPolynomial.X (j.castSucc, p.2) + MvPolynomial.C (-lam j) * MvPolynomial.X (Fin.last m, p.2)) p.1
    have hinv : σ_inv (σ F) = F := by
      have hcomp : σ_inv.comp σ = AlgHom.id ℤ _ := by
        ext ⟨j, k⟩
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp [σ, σ_inv]
        · simp [σ, σ_inv]
      exact AlgHom.congr_fun hcomp F
    rw [hQ, map_zero] at hinv
    exact hF0 hinv.symm
  have hQ_hom0 : Q.IsHomogeneous 0 := by
    rw [hQ] at hσF_hom
    obtain ⟨d₁, d₂, hd₁, hd₂, hsum⟩ := isWeightedHomogeneous_of_mul (mul_ne_zero hF0 hQ_ne) hσF_hom
    have hd1 : d₁ = (m + 1) * d := isWeightedHomogeneous_unique hF0 hd₁ hF_hom
    have hd2 : d₂ = 0 := by omega
    rwa [hd2] at hd₂
  have hQ_eq : Q = MvPolynomial.C (Q.coeff 0) := by
    ext e
    by_cases he0 : e = 0
    · subst he0; rw [MvPolynomial.coeff_C, ite_eq_left rfl]
    · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm he0)]
      by_contra hne
      have hw := hQ_hom0 hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hw
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
      have h0 : ∀ p, e p = 0 := fun p =>
        Nat.eq_zero_of_le_zero (hw ▸ Finset.single_le_sum (f := fun q => e q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p))
      exact he0 (Finsupp.ext h0)
  set c : ℤ := Q.coeff 0
  have hσF_eq : σ F = MvPolynomial.C c * F := by rw [hQ, hQ_eq, mul_comm]
  -- 3. Scale rows `< m` by `Polynomial.X` and read the `X^(m * d)` coefficient to get `c = 1`!
  let R := MvPolynomial (Fin (m + 1) × Fin 4) ℤ
  let scaleLt : R →+* Polynomial R :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) fun p =>
      Fin.lastCases (Polynomial.C (MvPolynomial.X (Fin.last m, p.2)))
        (fun j => Polynomial.X * Polynomial.C (MvPolynomial.X (j.castSucc, p.2))) p.1
  have hlt_deg : ∀ e ∈ F.support, ∑ p : Fin (m + 1) × Fin 4,
      (Fin.lastCases 0 (fun _ => e p) p.1) = m * d := fun e he => by
    have hrow : ∀ j : Fin (m + 1), ∑ k : Fin 4, e (j, k) = d := fun j =>
      chowForm_row_sum h𝔭 hdim he j
    rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Finset.sum_const_zero, add_zero]
    simp_rw [hrow]
    simp
  -- Compute `(scaleLt (C c * F)).coeff (m * d) = C c * F` and `(scaleLt (σ F)).coeff (m * d) = F`!
  have hscale_mon : ∀ e ∈ F.support,
      scaleLt (MvPolynomial.monomial e (F.coeff e)) =
        Polynomial.C (MvPolynomial.monomial e (F.coeff e)) * Polynomial.X ^ (m * d) := fun e he => by
    rw [MvPolynomial.monomial_eq, map_mul scaleLt, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp_rw [map_pow]
    have hfac : ∀ p : Fin (m + 1) × Fin 4,
        scaleLt (MvPolynomial.X p) ^ e p =
          Polynomial.C (MvPolynomial.X p ^ e p) * Polynomial.X ^ (Fin.lastCases 0 (fun _ => e p) p.1) := by
      rintro ⟨j, k⟩
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have h0 : scaleLt (MvPolynomial.X (Fin.last m, k)) = Polynomial.C (MvPolynomial.X (Fin.last m, k)) := by
          dsimp only [scaleLt]; rw [MvPolynomial.eval₂Hom_X']; simp
        rw [h0, ← Polynomial.C_pow, Fin.lastCases_last, pow_zero, mul_one]
      · have h1 : scaleLt (MvPolynomial.X (j'.castSucc, k)) =
            Polynomial.X * Polynomial.C (MvPolynomial.X (j'.castSucc, k)) := by
          dsimp only [scaleLt]; rw [MvPolynomial.eval₂Hom_X']; simp
        rw [h1, mul_pow, ← Polynomial.C_pow, Fin.lastCases_castSucc, mul_comm]
    simp_rw [hfac, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, hlt_deg e he]
    simp [scaleLt, mul_assoc]
  have hrhs_coeff : (scaleLt (MvPolynomial.C c * F)).coeff (m * d) = MvPolynomial.C c * F := by
    rw [map_mul scaleLt, show scaleLt (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) by simp [scaleLt],
      F.as_sum, map_sum, Finset.sum_congr rfl hscale_mon, ← Finset.sum_mul, ← map_sum,
      ← F.as_sum, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  have hcoeff_mul_top : ∀ {p q : Polynomial R} {a b : ℕ},
      p.natDegree ≤ a → q.natDegree ≤ b → (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
    intro p q a b hp hq
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
    · intro x hx hne
      have hsum : x.1 + x.2 = a + b := Finset.mem_antidiagonal.mp hx
      have hgt : a < x.1 ∨ b < x.2 := by
        by_contra hall; push Not at hall
        have h1 : x.1 = a := by omega
        have h2 : x.2 = b := by omega
        exact hne (Prod.ext h1 h2)
      rcases hgt with ha | hb
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt ha), zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hb), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
  have hscale_σ_mon : ∀ e ∈ F.support,
      (scaleLt (σ (MvPolynomial.monomial e (F.coeff e)))).coeff (m * d) =
        MvPolynomial.monomial e (F.coeff e) := fun e he => by
    rw [MvPolynomial.monomial_eq, map_mul σ, map_mul scaleLt, map_finsuppProd, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp_rw [map_pow]
    have hdeg_le : ∀ p : Fin (m + 1) × Fin 4,
        (scaleLt (σ (MvPolynomial.X p)) ^ e p).natDegree ≤ Fin.lastCases 0 (fun _ => e p) p.1 ∧
        (scaleLt (σ (MvPolynomial.X p)) ^ e p).coeff (Fin.lastCases 0 (fun _ => e p) p.1) =
          MvPolynomial.X p ^ e p := by
      rintro ⟨j, k⟩
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · have h0 : scaleLt (σ (MvPolynomial.X (Fin.last m, k))) =
            Polynomial.C (MvPolynomial.X (Fin.last m, k)) := by
          dsimp only [σ, scaleLt]; rw [MvPolynomial.aeval_X, Fin.lastCases_last, MvPolynomial.eval₂Hom_X']; simp
        rw [h0, ← Polynomial.C_pow, Fin.lastCases_last]
        exact ⟨by simp, Polynomial.coeff_C_zero⟩
      · simp only [Fin.lastCases_castSucc]
        have hlin : scaleLt (σ (MvPolynomial.X (j'.castSucc, k))) =
            Polynomial.C (MvPolynomial.X (j'.castSucc, k)) * Polynomial.X +
              Polynomial.C (MvPolynomial.C (lam j') * MvPolynomial.X (Fin.last m, k)) := by
          have hσx : σ (MvPolynomial.X (j'.castSucc, k)) =
              MvPolynomial.X (j'.castSucc, k) + MvPolynomial.C (lam j') * MvPolynomial.X (Fin.last m, k) := by
            simp [σ]
          have hs1 : scaleLt (MvPolynomial.X (j'.castSucc, k)) =
              Polynomial.X * Polynomial.C (MvPolynomial.X (j'.castSucc, k)) := by
            dsimp only [scaleLt]; rw [MvPolynomial.eval₂Hom_X']; simp
          have hs2 : scaleLt (MvPolynomial.C (lam j')) = Polynomial.C (MvPolynomial.C (lam j')) := by
            dsimp only [scaleLt]; rw [MvPolynomial.eval₂Hom_C]; rfl
          have hs3 : scaleLt (MvPolynomial.X (Fin.last m, k)) =
              Polynomial.C (MvPolynomial.X (Fin.last m, k)) := by
            dsimp only [scaleLt]; rw [MvPolynomial.eval₂Hom_X']; simp
          rw [hσx, map_add, map_mul, hs1, hs2, hs3, ← map_mul Polynomial.C, mul_comm Polynomial.X]
        rw [hlin]
        set a : R := MvPolynomial.X (j'.castSucc, k)
        set b : R := MvPolynomial.C (lam j') * MvPolynomial.X (Fin.last m, k)
        have hpow_ind : ∀ n : ℕ, ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ n).natDegree ≤ n ∧
            ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ n).coeff n = a ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ r ih =>
            rw [pow_succ]
            have hd1 : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
              refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
              exact (Polynomial.natDegree_mul_le).trans (by simp)
            have hnd : ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ r *
                (Polynomial.C a * Polynomial.X + Polynomial.C b)).natDegree ≤ r + 1 :=
              Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih.1 hd1)
            refine ⟨hnd, ?_⟩
            rw [hcoeff_mul_top ih.1 hd1, ih.2]
            simp [pow_succ]
        exact hpow_ind (e (j'.castSucc, k))
    have hprod_ind : ∀ s : Finset (Fin (m + 1) × Fin 4),
        (∏ p ∈ s, scaleLt (σ (MvPolynomial.X p)) ^ e p).natDegree ≤
          ∑ p ∈ s, Fin.lastCases 0 (fun _ => e p) p.1 ∧
        (∏ p ∈ s, scaleLt (σ (MvPolynomial.X p)) ^ e p).coeff
          (∑ p ∈ s, Fin.lastCases 0 (fun _ => e p) p.1) = ∏ p ∈ s, MvPolynomial.X p ^ e p := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert p s hp ih =>
        rw [Finset.prod_insert hp, Finset.sum_insert hp, Finset.prod_insert hp]
        refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hdeg_le p).1 ih.1), ?_⟩
        rw [hcoeff_mul_top (hdeg_le p).1 ih.1, (hdeg_le p).2, ih.2]
    have htot := hprod_ind Finset.univ
    rw [hlt_deg e he] at htot
    rw [show scaleLt (σ (MvPolynomial.C (F.coeff e))) = Polynomial.C (MvPolynomial.C (F.coeff e)) by
      simp [σ, scaleLt], Polynomial.coeff_C_mul, htot.2]
  have hlhs_coeff : (scaleLt (σ F)).coeff (m * d) = F := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum, map_sum]
    change (Polynomial.lcoeff R (m * d)) _ = F
    rw [map_sum]
    change ∑ e ∈ F.support, (scaleLt (σ (MvPolynomial.monomial e (F.coeff e)))).coeff (m * d) = F
    rw [Finset.sum_congr rfl hscale_σ_mon, ← F.as_sum]
  have hEq : MvPolynomial.C c * F = F := by rw [← hrhs_coeff, ← hσF_eq, hlhs_coeff]
  have hc1 : c = 1 := by
    have h1 : (MvPolynomial.C c - 1) * F = 0 := by rw [sub_mul, one_mul, hEq, sub_self]
    have hc0 : MvPolynomial.C c - (1 : R) = 0 := (mul_eq_zero.mp h1).resolve_right hF0
    have hcoeff := congrArg (fun g : R => g.coeff 0) hc0
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, ite_eq_left rfl, MvPolynomial.coeff_one,
      ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    exact sub_eq_zero.mp hcoeff
  rw [hσF_eq, hc1, map_one, one_mul]

/-- Exact complex row-shear invariance of `chowForm`: for any `ω, v : Fin 4 → ℂ` and `u : Fin m × Fin 4 → ℂ`,
`(v · ω)^(m * d) * F_𝔭(u, v) = F_𝔭(skewVec ω (plucker v u), v)`. -/
theorem chowForm_row_shear_invariant {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m)
    (ω v : Fin 4 → ℂ) (u : Fin m × Fin 4 → ℂ) :
    (∑ r : Fin 4, v r * ω r) ^ (m * chowDeg h𝔭 hdim) *
        MvPolynomial.eval₂ (Int.castRingHom ℂ)
          (fun p => Fin.lastCases v (fun j k => u (j, k)) p.1 p.2) (chowForm h𝔭 hdim) =
      MvPolynomial.eval₂ (Int.castRingHom ℂ)
        (fun p => Fin.lastCases v (fun j k => skewVec ω (plucker v (fun r => u (j, r))) k) p.1 p.2)
        (chowForm h𝔭 hdim) := by
  set F := chowForm h𝔭 hdim
  set d := chowDeg h𝔭 hdim
  -- First lift integer shear invariance to ALL `t : Fin m → ℂ`: `F(u_j + t_j * v, v) = F(u_j, v)`!
  have hshear_C : ∀ (u' : Fin m × Fin 4 → ℂ) (t : Fin m → ℂ),
      MvPolynomial.eval₂ (Int.castRingHom ℂ)
        (fun p => Fin.lastCases v (fun j k => u' (j, k) + t j * v k) p.1 p.2) F =
      MvPolynomial.eval₂ (Int.castRingHom ℂ)
        (fun p => Fin.lastCases v (fun j k => u' (j, k)) p.1 p.2) F := by
    intro u' t
    let P : MvPolynomial (Fin m) ℂ :=
      MvPolynomial.eval₂ (MvPolynomial.C.comp (Int.castRingHom ℂ))
        (fun p => Fin.lastCases (MvPolynomial.C (v p.2))
          (fun j => MvPolynomial.C (u' (j, p.2)) + MvPolynomial.X j * MvPolynomial.C (v p.2)) p.1) F -
      MvPolynomial.C (MvPolynomial.eval₂ (Int.castRingHom ℂ)
        (fun p => Fin.lastCases v (fun j k => u' (j, k)) p.1 p.2) F)
    have hP_eval : ∀ s : Fin m → ℂ, MvPolynomial.eval s P =
        MvPolynomial.eval₂ (Int.castRingHom ℂ)
          (fun p => Fin.lastCases v (fun j k => u' (j, k) + s j * v k) p.1 p.2) F -
        MvPolynomial.eval₂ (Int.castRingHom ℂ)
          (fun p => Fin.lastCases v (fun j k => u' (j, k)) p.1 p.2) F := fun s => by
      dsimp only [P]
      rw [map_sub, MvPolynomial.eval_C]
      congr 1
      change (MvPolynomial.eval s) (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom ℂ)) _ F) = _
      have hcomp : (MvPolynomial.eval s).comp
          (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom ℂ))
            (fun p : Fin (m + 1) × Fin 4 => Fin.lastCases (MvPolynomial.C (v p.2))
              (fun j => MvPolynomial.C (u' (j, p.2)) + MvPolynomial.X j * MvPolynomial.C (v p.2)) p.1)) =
          MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
            (fun p : Fin (m + 1) × Fin 4 => Fin.lastCases v (fun j k => u' (j, k) + s j * v k) p.1 p.2) := by
        apply MvPolynomial.ringHom_ext
        · intro n; simp
        · rintro ⟨j, k⟩
          refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp
      exact RingHom.congr_fun hcomp F
    have hP0 : P = 0 := by
      refine mvPoly_eq_zero_of_eval_int_eq_zero fun lam => ?_
      rw [hP_eval, sub_eq_zero]
      have hint := chowForm_row_shear_int h𝔭 hdim lam
      have hev := congrArg (MvPolynomial.eval₂ (Int.castRingHom ℂ)
        (fun p : Fin (m + 1) × Fin 4 => Fin.lastCases v (fun j k => u' (j, k)) p.1 p.2)) hint
      have hlhs : MvPolynomial.eval₂ (Int.castRingHom ℂ)
          (fun p : Fin (m + 1) × Fin 4 => Fin.lastCases v (fun j k => u' (j, k)) p.1 p.2)
          ((MvPolynomial.aeval fun p : Fin (m + 1) × Fin 4 => Fin.lastCases (MvPolynomial.X (Fin.last m, p.2))
            (fun j => MvPolynomial.X (j.castSucc, p.2) +
              MvPolynomial.C (lam j) * MvPolynomial.X (Fin.last m, p.2)) p.1) F) =
          MvPolynomial.eval₂ (Int.castRingHom ℂ)
            (fun p : Fin (m + 1) × Fin 4 => Fin.lastCases v (fun j k => u' (j, k) + (lam j : ℂ) * v k) p.1 p.2) F := by
        have hcomp : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
            (fun p : Fin (m + 1) × Fin 4 => Fin.lastCases v (fun j k => u' (j, k)) p.1 p.2)).comp
            ((MvPolynomial.aeval fun p : Fin (m + 1) × Fin 4 => Fin.lastCases (MvPolynomial.X (Fin.last m, p.2))
              (fun j => MvPolynomial.X (j.castSucc, p.2) +
                MvPolynomial.C (lam j) * MvPolynomial.X (Fin.last m, p.2)) p.1).toRingHom) =
            MvPolynomial.eval₂Hom (Int.castRingHom ℂ)
              (fun p : Fin (m + 1) × Fin 4 => Fin.lastCases v (fun j k => u' (j, k) + (lam j : ℂ) * v k) p.1 p.2) := by
          apply MvPolynomial.ringHom_ext
          · intro n; simp
          · rintro ⟨j, k⟩
            refine Fin.lastCases ?_ (fun j' => ?_) j
            · simp
            · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                MvPolynomial.aeval_X, Fin.lastCases_castSucc, map_add, map_mul,
                MvPolynomial.eval₂Hom_X', Fin.lastCases_last]
              rw [MvPolynomial.eval₂Hom_C]
              rfl
        exact RingHom.congr_fun hcomp F
      exact hlhs.symm.trans hev
    have hPt := hP_eval t
    rw [hP0, map_zero] at hPt
    exact sub_eq_zero.mp hPt.symm
  -- Row-scaling helper: scaling rows `< m` by `a` multiplies `F` by `a ^ (m * d)`!
  have hscale_lt : ∀ (a : ℂ) (u' : Fin m × Fin 4 → ℂ),
      MvPolynomial.eval₂ (Int.castRingHom ℂ)
        (fun p => Fin.lastCases v (fun j k => a * u' (j, k)) p.1 p.2) F =
      a ^ (m * d) * MvPolynomial.eval₂ (Int.castRingHom ℂ)
        (fun p => Fin.lastCases v (fun j k => u' (j, k)) p.1 p.2) F := by
    intro a u'
    rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hrow : ∀ j : Fin (m + 1), ∑ k : Fin 4, e (j, k) = d := fun j =>
      chowForm_row_sum h𝔭 hdim he j
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    conv_lhs => rw [Fin.prod_univ_castSucc]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    have hcast : ∏ j : Fin m, ∏ k : Fin 4, (a * u' (j, k)) ^ e (j.castSucc, k) =
        a ^ (m * d) * ∏ j : Fin m, ∏ k : Fin 4, (u' (j, k)) ^ e (j.castSucc, k) := by
      have hrow_prod : ∀ j : Fin m, ∏ k : Fin 4, (a * u' (j, k)) ^ e (j.castSucc, k) =
          a ^ d * ∏ k : Fin 4, (u' (j, k)) ^ e (j.castSucc, k) := fun j => by
        simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hrow j.castSucc]
      simp_rw [hrow_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul, mul_comm d m]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, hcast]
    ring
  -- Now finish via `skewVec_plucker`!
  set a : ℂ := ∑ r : Fin 4, v r * ω r
  set b : Fin m → ℂ := fun j => ∑ r : Fin 4, u (j, r) * ω r
  have hrhs_rew : (fun p : Fin (m + 1) × Fin 4 =>
      Fin.lastCases (motive := fun _ => Fin 4 → ℂ) v
        (fun j k => skewVec ω (plucker v (fun r => u (j, r))) k) p.1 p.2) =
      (fun p => Fin.lastCases (motive := fun _ => Fin 4 → ℂ) v
        (fun j k => a * u (j, k) + (-b j) * v k) p.1 p.2) := by
    funext p
    rcases p with ⟨j, k⟩
    refine Fin.lastCases (motive := fun j =>
      Fin.lastCases (motive := fun _ => Fin 4 → ℂ) v
        (fun j k => skewVec ω (plucker v (fun r => u (j, r))) k) j k =
      Fin.lastCases (motive := fun _ => Fin 4 → ℂ) v
        (fun j k => a * u (j, k) + (-b j) * v k) j k) ?_ (fun j' => ?_) j
    · simp
    · simp only [Fin.lastCases_castSucc, skewVec_plucker]
      dsimp only [a, b]; ring
  rw [hrhs_rew, hshear_C (fun p => a * u p) (fun j => -b j), hscale_lt a u]

end RowShearInvariance

end Nesterenko1996.Criterion
