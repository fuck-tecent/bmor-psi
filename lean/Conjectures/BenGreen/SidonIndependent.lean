import Mathlib
import Conjectures.Erdos.P774

/-!
# Finite decomposition of harmonic Sidon sets (`L-ben-green-sidon-independent`)

Ben Green, *100 Open Problems*, Problem 96 (Pisier's problem for `ℤ`).

We prove that every harmonic Sidon set `L ⊆ ℤ \ {0}` is a finite union of
dissociated (distinct finite subset sums) sets, in two steps:
1. **Pisier (1983) / Bourgain (1985) forward direction (self-contained):**
   - From `A L = c₀(L)` we apply the Open Mapping Theorem to the Fourier
     restriction operator `L¹(𝕋) → C₀(L, ℂ)` to obtain a uniform interpolation
     constant `K ≥ 1`.
   - Using convolution against sign interpolants, elementary moment averaging
     over `±1` signs, and `cosh y ≤ exp (y² / 2)`, we establish the
     sub-Gaussian Riesz-product bound
     `∫ ∏_{n ∈ F} (1 + λ Re e(n x)) dx ≤ 4 exp (K² λ² |F|)` for `λ ∈ [0, 1]`.
   - Expanding the Riesz product gives the weighted count of `{-1, 0, 1}`-relations
     `R_s(F) ≤ 4 (5 K √(|F|/s))^s`.
   - A finite Bernoulli subset `B ⊆ F` of density `p = 1 / (1600 K²)` satisfies
     `|B| > p |F| / 2` and has no relation of support size `≥ p |F| / 4`;
     deleting a relation of maximum support size leaves a dissociated subset
     `D ⊆ B` of size `|D| ≥ |F| / (51200 K²)`.
2. **Decomposition via `Conjectures.Erdos.P774`:**
   Splitting `L ⊆ ℤ \ {0}` into its positive and negative parts in `ℕ`, finite
   parts decompose into singletons and infinite parts decompose via the
   already-verified theorem `Conjectures.Erdos.P774`.
-/

namespace Conjectures.BenGreen.SidonIndependentProof

open MeasureTheory Filter Finset Topology
open scoped ZeroAtInfty BigOperators

private noncomputable abbrev μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle

private lemma integral_fourier_eq (m : ℤ) :
    (∫ t : AddCircle (1 : ℝ), (fourier m t : ℂ) ∂μ) = if m = 0 then 1 else 0 := by
  have h0 : fourierCoeff (T := (1 : ℝ)) (fourier m) 0 =
      (Pi.single (M := fun _ : ℤ => ℂ) m (1 : ℂ)) 0 :=
    congrFun (fourierCoeff_fourier (T := (1 : ℝ)) m) 0
  rw [fourierCoeff] at h0
  simp only [neg_zero, fourier_zero, one_smul] at h0
  rw [h0, Pi.single_apply]
  by_cases hm : m = 0 <;> simp [hm, eq_comm]

private lemma fourier_sub (n : ℤ) (x y : AddCircle (1 : ℝ)) :
    (fourier n (x - y) : ℂ) = (fourier n x : ℂ) * (fourier (-n) y : ℂ) := by
  rw [sub_eq_add_neg, fourier_apply, fourier_apply, fourier_apply, smul_add, smul_neg, ← neg_smul,
    AddCircle.toCircle_add]
  rfl

private lemma fourier_norm_one (n : ℤ) (x : AddCircle (1 : ℝ)) :
    ‖(fourier n x : ℂ)‖ = 1 := by
  simp [fourier_apply]

private lemma fourier_re_abs_le_one (n : ℤ) (x : AddCircle (1 : ℝ)) :
    |(fourier n x : ℂ).re| ≤ 1 := by
  have h := Complex.abs_re_le_norm (fourier n x : ℂ)
  rwa [fourier_norm_one] at h

private lemma fourier_im_abs_le_one (n : ℤ) (x : AddCircle (1 : ℝ)) :
    |(fourier n x : ℂ).im| ≤ 1 := by
  have h := Complex.abs_im_le_norm (fourier n x : ℂ)
  rwa [fourier_norm_one] at h

private lemma fourier_add_neg_eq_two_re (n : ℤ) (x : AddCircle (1 : ℝ)) :
    (fourier n x : ℂ) + (fourier (-n) x : ℂ) = (2 * (fourier n x : ℂ).re : ℂ) := by
  rw [fourier_neg]
  simpa [mul_comm] using Complex.add_conj (fourier n x : ℂ)

/-! ### Section 1: Open Mapping Theorem → uniform interpolation constant `K ≥ 1` -/

private lemma exists_sidon_interpolant (L : Set ℤ)
    (hD : {g : L → ℂ | ∃ f : AddCircle (1 : ℝ) → ℂ, Integrable f μ ∧
            ∀ l : L, g l = fourierCoeff f (l : ℤ)} =
          {g : L → ℂ | Tendsto g cofinite (𝓝 0)}) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (F : Finset ℤ), (F : Set ℤ) ⊆ L →
      ∀ (σ : ℤ → ℂ), (∀ n ∈ F, ‖σ n‖ ≤ 1) →
        ∃ f : AddCircle (1 : ℝ) → ℂ, Integrable f μ ∧
          (∫ t, ‖f t‖ ∂μ) ≤ K ∧ ∀ n ∈ F, fourierCoeff f n = σ n := by
  let toFun : Lp ℂ 1 μ → C₀(L, ℂ) := fun f =>
    { toFun := fun l => fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) (l : ℤ)
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [Filter.cocompact_eq_cofinite]
        have hmem : (fun l : L => fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) (l : ℤ)) ∈
            {g : L → ℂ | ∃ h : AddCircle (1 : ℝ) → ℂ, Integrable h μ ∧
              ∀ l : L, g l = fourierCoeff h (l : ℤ)} :=
          ⟨f, L1.integrable_coeFn f, fun _ => rfl⟩
        rw [hD] at hmem
        exact hmem }
  have hadd : ∀ f g : Lp ℂ 1 μ, toFun (f + g) = toFun f + toFun g := by
    intro f g
    ext l
    change fourierCoeff ((f + g : Lp ℂ 1 μ) : AddCircle (1 : ℝ) → ℂ) (l : ℤ) =
      fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) (l : ℤ) +
      fourierCoeff (g : AddCircle (1 : ℝ) → ℂ) (l : ℤ)
    have hcongr := fourierCoeff_congr_ae (Lp.coeFn_add f g)
    have h1 := congrFun hcongr (l : ℤ)
    rw [h1]
    exact congrFun (fourierCoeff.add (L1.integrable_coeFn f) (L1.integrable_coeFn g)) (l : ℤ)
  have hsmul : ∀ (c : ℂ) (f : Lp ℂ 1 μ), toFun (c • f) = c • toFun f := by
    intro c f
    ext l
    change fourierCoeff ((c • f : Lp ℂ 1 μ) : AddCircle (1 : ℝ) → ℂ) (l : ℤ) =
      c * fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) (l : ℤ)
    have hcongr := fourierCoeff_congr_ae (Lp.coeFn_smul c f)
    have h1 := congrFun hcongr (l : ℤ)
    rw [h1]
    simpa [smul_eq_mul] using fourierCoeff.const_smul (f : AddCircle (1 : ℝ) → ℂ) c (l : ℤ)
  have hbound : ∀ f : Lp ℂ 1 μ, ‖toFun f‖ ≤ 1 * ‖f‖ := by
    intro f
    rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun l => ?_
    change ‖fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) (l : ℤ)‖ ≤ ‖f‖
    rw [fourierCoeff, L1.norm_eq_integral_norm]
    calc
      ‖∫ t, fourier (-(l : ℤ)) t • f t ∂μ‖
          ≤ ∫ t, ‖fourier (-(l : ℤ)) t • f t‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ t, ‖f t‖ ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          change ‖(fourier (-(l : ℤ)) t : ℂ) * f t‖ = ‖f t‖
          rw [norm_mul, fourier_norm_one, one_mul]
  let Φ : Lp ℂ 1 μ →L[ℂ] C₀(L, ℂ) :=
    LinearMap.mkContinuous ⟨⟨toFun, hadd⟩, hsmul⟩ 1 hbound
  have hsurj : Function.Surjective Φ := by
    intro y
    have hy : Tendsto (y : L → ℂ) cofinite (𝓝 0) := by
      have h1 := y.zero_at_infty'
      rwa [Filter.cocompact_eq_cofinite] at h1
    have hmem : (y : L → ℂ) ∈ {g : L → ℂ | ∃ f : AddCircle (1 : ℝ) → ℂ, Integrable f μ ∧
        ∀ l : L, g l = fourierCoeff f (l : ℤ)} := by
      rw [hD]; exact hy
    obtain ⟨f, hf, hfeq⟩ := hmem
    refine ⟨hf.toL1 f, ?_⟩
    ext l
    change fourierCoeff ((hf.toL1 f : Lp ℂ 1 μ) : AddCircle (1 : ℝ) → ℂ) (l : ℤ) = y l
    have hcongr := fourierCoeff_congr_ae (hf.coeFn_toL1)
    rw [congrFun hcongr (l : ℤ), ← hfeq l]
  obtain ⟨K₀, hK₀, hpre⟩ := Φ.exists_preimage_norm_le hsurj
  refine ⟨max K₀ 1, le_max_right _ _, fun F hFL σ hσ => ?_⟩
  let gfun : L → ℂ := fun l => if (l : ℤ) ∈ F then σ (l : ℤ) else 0
  have hg_tendsto : Tendsto gfun (cocompact L) (𝓝 0) := by
    rw [Filter.cocompact_eq_cofinite]
    refine tendsto_nhds.2 fun U hU h0U => ?_
    rw [Filter.mem_cofinite]
    have hsub : (gfun ⁻¹' U)ᶜ ⊆ {l : L | (l : ℤ) ∈ F} := by
      intro l hl
      simp only [Set.mem_compl_iff, Set.mem_preimage] at hl
      by_contra hnot
      have hnot' : (l : ℤ) ∉ F := hnot
      have : gfun l = 0 := by simp [gfun, hnot']
      exact hl (this ▸ h0U)
    have hfin : ({l : L | (l : ℤ) ∈ F} : Set L).Finite :=
      (F.finite_toSet).preimage (Subtype.val_injective.injOn)
    exact hfin.subset hsub
  let y : C₀(L, ℂ) :=
    { toFun := gfun
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := hg_tendsto }
  have hy_norm : ‖y‖ ≤ 1 := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun l => ?_
    change ‖gfun l‖ ≤ 1
    dsimp only [gfun]
    split_ifs with hl
    · exact hσ (l : ℤ) hl
    · simp
  obtain ⟨fL1, hfL1_eq, hfL1_norm⟩ := hpre y
  refine ⟨(fL1 : AddCircle (1 : ℝ) → ℂ), L1.integrable_coeFn fL1, ?_, ?_⟩
  · rw [← L1.norm_eq_integral_norm]
    calc
      ‖fL1‖ ≤ K₀ * ‖y‖ := hfL1_norm
      _ ≤ K₀ * 1 := mul_le_mul_of_nonneg_left hy_norm hK₀.le
      _ = K₀ := mul_one K₀
      _ ≤ max K₀ 1 := le_max_left _ _
  · intro n hn
    let l : L := ⟨n, hFL hn⟩
    have hl := congrArg (fun (z : C₀(L, ℂ)) => z l) hfL1_eq
    change fourierCoeff (fL1 : AddCircle (1 : ℝ) → ℂ) n = gfun l at hl
    simpa [gfun, l, hn] using hl

/-! ### Section 2: Elementary Young inequality and `L^{2q}` convolution moment bound -/

private lemma nat_mul_le_pred_add_pow (n : ℕ) (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (n : ℝ) * t ≤ ((n - 1 : ℕ) : ℝ) + t ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hk : 1 ≤ k + 1 := Nat.succ_pos k
      have hih := ih hk
      have hprod : 0 ≤ (t - 1) * (t ^ (k + 1) - 1) := by
        rcases le_total 1 t with h1 | h1
        · exact mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (one_le_pow₀ h1))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h1)
            (sub_nonpos.2 (pow_le_one₀ ht h1))
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
      have hsub1 : (((k + 1) - 1 : ℕ) : ℝ) = (k : ℝ) := by simp
      have hsub2 : (((k + 2) - 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by simp
      rw [hsub1, hcast] at hih
      rw [hsub2, hcast2, pow_succ]
      nlinarith

private lemma integral_mul_pow_le (n : ℕ) (hn : 1 ≤ n)
    {w g : AddCircle (1 : ℝ) → ℝ}
    (hw_int : Integrable w μ) (hw_nn : ∀ y, 0 ≤ w y)
    (hg_cont : Continuous g) (hg_nn : ∀ y, 0 ≤ g y) :
    (∫ y, w y * g y ∂μ) ^ n ≤
      (∫ y, w y ∂μ) ^ (n - 1) * (∫ y, w y * g y ^ n ∂μ) := by
  have hg_bdd : ∃ M : ℝ, ∀ y, ‖g y‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
    exact ⟨M, fun y => hM y (Set.mem_univ y)⟩
  obtain ⟨M, hM⟩ := hg_bdd
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (g 0)) (hM 0)
  have hwg_int : Integrable (fun y => w y * g y) μ := by
    refine Integrable.mono' (hw_int.mul_const M)
      (hw_int.aestronglyMeasurable.mul hg_cont.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hw_nn y)]
    exact mul_le_mul_of_nonneg_left (hM y) (hw_nn y)
  have hwgn_int : Integrable (fun y => w y * g y ^ n) μ := by
    refine Integrable.mono' (hw_int.mul_const (M ^ n))
      (hw_int.aestronglyMeasurable.mul (hg_cont.pow n).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hw_nn y), norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM y) n) (hw_nn y)
  set A := ∫ y, w y ∂μ
  set C := ∫ y, w y * g y ^ n ∂μ
  have hA0 : 0 ≤ A := integral_nonneg hw_nn
  have hC0 : 0 ≤ C := integral_nonneg fun y => mul_nonneg (hw_nn y) (pow_nonneg (hg_nn y) n)
  by_cases hAeq : A = 0
  · have hw0 : w =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hw_nn hw_int).1 hAeq
    have hwg0 : (fun y => w y * g y) =ᵐ[μ] fun _ => 0 := by
      filter_upwards [hw0] with y hy
      simp [hy]
    rw [integral_congr_ae hwg0, integral_zero, zero_pow (by omega)]
    exact mul_nonneg (pow_nonneg hA0 _) hC0
  · by_cases hCeq : C = 0
    · have hwgn0 : (fun y => w y * g y ^ n) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun y => mul_nonneg (hw_nn y) (pow_nonneg (hg_nn y) n))
          hwgn_int).1 hCeq
      have hwg0 : (fun y => w y * g y) =ᵐ[μ] fun _ => 0 := by
        filter_upwards [hwgn0] with y hy
        have h1 : w y = 0 ∨ g y ^ n = 0 := mul_eq_zero.1 hy
        rcases h1 with hwz | hgnz
        · simp [hwz]
        · have hgz : g y = 0 := eq_zero_of_pow_eq_zero hgnz
          simp [hgz]
      rw [integral_congr_ae hwg0, integral_zero, zero_pow (by omega)]
      exact mul_nonneg (pow_nonneg hA0 _) hC0
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hAeq)
      have hCpos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hCeq)
      set B : ℝ := (C / A) ^ ((1 : ℝ) / (n : ℝ))
      have hBpos : 0 < B := Real.rpow_pos_of_pos (div_pos hCpos hApos) _
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hBpow : B ^ n = C / A := by
        rw [← Real.rpow_natCast B n, ← Real.rpow_mul (div_nonneg hC0 hA0)]
        rw [one_div_mul_cancel hn_ne, Real.rpow_one]
      have hpt : ∀ y, (n : ℝ) * (w y * g y) / B ≤
          ((n - 1 : ℕ) : ℝ) * w y + (w y * g y ^ n) / B ^ n := by
        intro y
        have h1 := nat_mul_le_pred_add_pow n hn (div_nonneg (hg_nn y) hBpos.le)
        rw [div_pow] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (hw_nn y)
        have hL : w y * ((n : ℝ) * (g y / B)) = (n : ℝ) * (w y * g y) / B := by ring
        have hR : w y * (((n - 1 : ℕ) : ℝ) + g y ^ n / B ^ n) =
            ((n - 1 : ℕ) : ℝ) * w y + (w y * g y ^ n) / B ^ n := by ring
        linarith
      have hint : ∫ y, (n : ℝ) * (w y * g y) / B ∂μ ≤
          ∫ y, (((n - 1 : ℕ) : ℝ) * w y + (w y * g y ^ n) / B ^ n) ∂μ := by
        refine integral_mono ?_ ?_ hpt
        · exact (hwg_int.const_mul (n : ℝ)).div_const B
        · exact (hw_int.const_mul _).add (hwgn_int.div_const _)
      rw [integral_div, integral_const_mul, integral_add (hw_int.const_mul _)
        (hwgn_int.div_const _), integral_const_mul, integral_div] at hint
      change (n : ℝ) * (∫ y, w y * g y ∂μ) / B ≤ ((n - 1 : ℕ) : ℝ) * A + C / B ^ n at hint
      have hCB : C / B ^ n = A := by
        rw [hBpow]
        field_simp [hApos.ne', hCpos.ne']
      have hcast_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      rw [hCB, hcast_sub] at hint
      have hmul : (n : ℝ) * (∫ y, w y * g y ∂μ) / B ≤ (n : ℝ) * A := by linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
      have hle_AB : (∫ y, w y * g y ∂μ) ≤ A * B := by
        have h1 : (n : ℝ) * (∫ y, w y * g y ∂μ) ≤ (n : ℝ) * (A * B) := by
          have := (div_le_iff₀ hBpos).1 hmul
          linarith
        exact le_of_mul_le_mul_left h1 hn_pos
      have hnn_int : 0 ≤ ∫ y, w y * g y ∂μ :=
        integral_nonneg fun y => mul_nonneg (hw_nn y) (hg_nn y)
      calc
        (∫ y, w y * g y ∂μ) ^ n ≤ (A * B) ^ n := pow_le_pow_left₀ hnn_int hle_AB n
        _ = A ^ n * B ^ n := mul_pow A B n
        _ = A ^ n * (C / A) := by rw [hBpow]
        _ = A ^ (n - 1) * C := by
            have hAn : A ^ n = A ^ (n - 1) * A := by
              conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
            rw [hAn]
            field_simp [hApos.ne']

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (hfa.trans hga)

private lemma convolution_moment_bound (L : Set ℤ) (K : ℝ) (_hK : 1 ≤ K)
    (hInterp : ∀ (F : Finset ℤ), (F : Set ℤ) ⊆ L →
      ∀ (σ : ℤ → ℂ), (∀ n ∈ F, ‖σ n‖ ≤ 1) →
        ∃ f : AddCircle (1 : ℝ) → ℂ, Integrable f μ ∧
          (∫ t, ‖f t‖ ∂μ) ≤ K ∧ ∀ n ∈ F, fourierCoeff f n = σ n)
    (F : Finset ℤ) (hFL : (F : Set ℤ) ⊆ L)
    (σ : ℤ → ℝ) (hσ : ∀ n ∈ F, σ n = 1 ∨ σ n = -1) (q : ℕ) :
    (∫ x, ‖∑ n ∈ F, (fourier n x : ℂ)‖ ^ (2 * q) ∂μ) ≤
      K ^ (2 * q) * (∫ x, ‖∑ n ∈ F, (σ n : ℂ) * (fourier n x : ℂ)‖ ^ (2 * q) ∂μ) := by
  cases q with
  | zero => simp [μ]
  | succ m =>
    set n : ℕ := 2 * (m + 1)
    have hn : 1 ≤ n := by omega
    have hσ_norm : ∀ k ∈ F, ‖(σ k : ℂ)‖ ≤ 1 := by
      intro k hk
      rcases hσ k hk with h1 | h1 <;> simp [h1]
    obtain ⟨f, hf_int, hf_norm, hf_coeff⟩ := hInterp F hFL (fun k => (σ k : ℂ)) hσ_norm
    let P : AddCircle (1 : ℝ) → ℂ := fun x => ∑ k ∈ F, (fourier k x : ℂ)
    let Pσ : AddCircle (1 : ℝ) → ℂ := fun x => ∑ k ∈ F, (σ k : ℂ) * (fourier k x : ℂ)
    have hPσ_cont : Continuous Pσ := by
      refine continuous_finsetSum F fun k _ => ?_
      exact continuous_const.mul (fourier k).continuous
    have hP_eq : ∀ x : AddCircle (1 : ℝ), P x = ∫ y, f y * Pσ (x - y) ∂μ := by
      intro x
      have hsum_eq : ∀ y, f y * Pσ (x - y) =
          ∑ k ∈ F, ((σ k : ℂ) * (fourier k x : ℂ)) * (fourier (-k) y • f y) := by
        intro y
        simp only [Pσ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [fourier_sub]
        change f y * ((σ k : ℂ) * ((fourier k x : ℂ) * (fourier (-k) y : ℂ))) =
          (σ k : ℂ) * (fourier k x : ℂ) * ((fourier (-k) y : ℂ) * f y)
        ring
      simp_rw [hsum_eq]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [integral_const_mul]
        change (fourier k x : ℂ) = (σ k : ℂ) * (fourier k x : ℂ) * fourierCoeff f k
        rw [hf_coeff k hk]
        rcases hσ k hk with h1 | h1 <;> simp [h1]
      · intro k _
        exact (hf_int.fourier_smul (-k)).const_mul _
    have hpt_le : ∀ x : AddCircle (1 : ℝ),
        ‖P x‖ ^ n ≤ (∫ y, ‖f y‖ ∂μ) ^ (n - 1) * ∫ y, ‖f y‖ * ‖Pσ (x - y)‖ ^ n ∂μ := by
      intro x
      have h1 : ‖P x‖ ≤ ∫ y, ‖f y‖ * ‖Pσ (x - y)‖ ∂μ := by
        rw [hP_eq x]
        calc
          ‖∫ y, f y * Pσ (x - y) ∂μ‖ ≤ ∫ y, ‖f y * Pσ (x - y)‖ ∂μ :=
            norm_integral_le_integral_norm _
          _ = ∫ y, ‖f y‖ * ‖Pσ (x - y)‖ ∂μ := by
            simp_rw [norm_mul]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 n
      have h3 := integral_mul_pow_le n hn (w := fun y => ‖f y‖) (g := fun y => ‖Pσ (x - y)‖)
        hf_int.norm (fun y => norm_nonneg (f y))
        (hPσ_cont.comp ((continuous_const (y := x)).sub continuous_id)).norm
        (fun y => norm_nonneg (Pσ (x - y)))
      exact h2.trans h3
    have hP_cont : Continuous (fun x => ‖P x‖ ^ n) := by
      refine ((continuous_finsetSum F fun k _ => (fourier k).continuous).norm).pow n
    have hM_bound : ∀ z : AddCircle (1 : ℝ), ‖Pσ z‖ ≤ (F.card : ℝ) := by
      intro z
      calc
        ‖Pσ z‖ ≤ ∑ k ∈ F, ‖(σ k : ℂ) * (fourier k z : ℂ)‖ := norm_sum_le _ _
        _ = ∑ k ∈ F, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [norm_mul, fourier_norm_one, mul_one]
          rcases hσ k hk with h1 | h1 <;> simp [h1]
        _ = (F.card : ℝ) := by simp
    have hprod_int : Integrable (Function.uncurry fun (x y : AddCircle (1 : ℝ)) =>
        ‖f y‖ * ‖Pσ (x - y)‖ ^ n) (μ.prod μ) := by
      have hmeas_f : AEStronglyMeasurable
          (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => ‖f p.2‖) (μ.prod μ) :=
        hf_int.norm.aestronglyMeasurable.comp_snd
      have hmeas_P : AEStronglyMeasurable
          (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => ‖Pσ (p.1 - p.2)‖ ^ n) (μ.prod μ) :=
        ((hPσ_cont.comp (continuous_fst.sub continuous_snd)).norm.pow n).aestronglyMeasurable
      have hdom : Integrable (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) =>
          ‖f p.2‖ * (F.card : ℝ) ^ n) (μ.prod μ) := by
        have h1 : Integrable (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) =>
            (1 : ℝ) * ‖f p.2‖) (μ.prod μ) :=
          (integrable_const (1 : ℝ)).mul_prod hf_int.norm
        simpa [one_mul] using h1.mul_const ((F.card : ℝ) ^ n)
      refine Integrable.mono' hdom (hmeas_f.mul hmeas_P) (Eventually.of_forall fun p => ?_)
      simp only [Function.uncurry, norm_mul, Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hM_bound _) n) (norm_nonneg _)
    have hrhs_int : Integrable (fun x => (∫ y, ‖f y‖ ∂μ) ^ (n - 1) *
        ∫ y, ‖f y‖ * ‖Pσ (x - y)‖ ^ n ∂μ) μ :=
      hprod_int.integral_prod_left.const_mul _
    have hint_le : (∫ x, ‖P x‖ ^ n ∂μ) ≤
        (∫ y, ‖f y‖ ∂μ) ^ (n - 1) * ∫ x, ∫ y, ‖f y‖ * ‖Pσ (x - y)‖ ^ n ∂μ ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono
        (hP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        hrhs_int hpt_le
    rw [integral_integral_swap hprod_int] at hint_le
    have hshift : ∀ y : AddCircle (1 : ℝ),
        (∫ x, ‖f y‖ * ‖Pσ (x - y)‖ ^ n ∂μ) = ‖f y‖ * ∫ x, ‖Pσ x‖ ^ n ∂μ := by
      intro y
      rw [integral_const_mul]
      congr 1
      have hsub : (fun x : AddCircle (1 : ℝ) => ‖Pσ (x - y)‖ ^ n) =
          (fun x => ‖Pσ (x + (-y))‖ ^ n) := by
        ext x; rw [sub_eq_add_neg]
      rw [hsub]
      exact integral_add_right_eq_self (μ := μ) (fun x => ‖Pσ x‖ ^ n) (-y)
    simp_rw [hshift] at hint_le
    rw [integral_mul_const] at hint_le
    have hcombine : (∫ y, ‖f y‖ ∂μ) ^ (n - 1) * ((∫ y, ‖f y‖ ∂μ) * ∫ x, ‖Pσ x‖ ^ n ∂μ) =
        (∫ y, ‖f y‖ ∂μ) ^ n * ∫ x, ‖Pσ x‖ ^ n ∂μ := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
    rw [hcombine] at hint_le
    have hfn_nn : 0 ≤ ∫ y, ‖f y‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    have hPσ_nn : 0 ≤ ∫ x, ‖Pσ x‖ ^ n ∂μ := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
    exact hint_le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hfn_nn hf_norm n) hPσ_nn)

/-! ### Section 3: Sub-Gaussian Riesz-product bound -/

private lemma cosh_le_exp_sq_div_two (y : ℝ) : Real.cosh y ≤ Real.exp (y ^ 2 / 2) := by
  suffices h : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) by
    rcases le_total 0 y with hy | hy
    · exact h y hy
    · have := h (-y) (neg_nonneg.2 hy)
      simpa [Real.cosh_neg, neg_sq] using this
  intro x hx
  have hsinh : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := by
    intro t ht
    let k : ℝ → ℝ := fun u => u * Real.cosh u - Real.sinh u
    have hk_deriv : ∀ u, HasDerivAt k (u * Real.sinh u) u := by
      intro u
      have h1 : HasDerivAt (fun u => u * Real.cosh u) (1 * Real.cosh u + u * Real.sinh u) u :=
        (hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)
      have h2 := h1.sub (Real.hasDerivAt_sinh u)
      convert h2 using 1; ring
    have hk_mono : MonotoneOn k (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hk_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hk_deriv u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hk_deriv u).deriv]
          have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
          exact mul_nonneg hu0 (Real.sinh_nonneg_iff.2 hu0))
    have h0 : k 0 ≤ k t := hk_mono Set.self_mem_Ici ht ht
    simp only [k, zero_mul, Real.sinh_zero, sub_zero] at h0
    linarith
  let g : ℝ → ℝ := fun u => Real.exp (-(u ^ 2 / 2)) * Real.cosh u
  have hg_deriv : ∀ u, HasDerivAt g (Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u)) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2 / 2)) (-u) u := by
      have := ((hasDerivAt_pow 2 u).div_const 2).neg
      convert this using 1; ring
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2 / 2)))
        (Real.exp (-(u ^ 2 / 2)) * (-u)) u := h1.exp
    have h3 := h2.mul (Real.hasDerivAt_cosh u)
    convert h3 using 1; ring
  have hg_anti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hg_deriv u).deriv]
        have hu0 : 0 ≤ u := le_of_lt (by simpa using hu)
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.2 (hsinh u hu0)))
  have hgx : g x ≤ g 0 := hg_anti Set.self_mem_Ici hx hx
  simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, Real.cosh_zero,
    mul_one] at hgx
  have hpos := Real.exp_pos (x ^ 2 / 2)
  have := mul_le_mul_of_nonneg_left hgx hpos.le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at this
  exact this

private lemma sum_exp_signs (F : Finset ℤ) (w : ℤ → ℝ) :
    (∑ S ∈ F.powerset, Real.exp (∑ n ∈ F, (if n ∈ S then (1 : ℝ) else -1) * w n)) =
      (2 : ℝ) ^ F.card * ∏ n ∈ F, Real.cosh (w n) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : (∑ S ∈ F.powerset,
          Real.exp (∑ n ∈ insert a F, (if n ∈ S then (1 : ℝ) else -1) * w n)) =
          Real.exp (-w a) * ∑ S ∈ F.powerset,
            Real.exp (∑ n ∈ F, (if n ∈ S then (1 : ℝ) else -1) * w n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
        rw [Finset.sum_insert ha, ite_eq_right_iff.2 (fun h => (haS h).elim), Real.exp_add]
        ring_nf
      have h2 : (∑ S ∈ F.powerset.image (insert a),
          Real.exp (∑ n ∈ insert a F, (if n ∈ S then (1 : ℝ) else -1) * w n)) =
          Real.exp (w a) * ∑ S ∈ F.powerset,
            Real.exp (∑ n ∈ F, (if n ∈ S then (1 : ℝ) else -1) * w n) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun S hS => ?_
          rw [Finset.sum_insert ha, ite_eq_left_iff.2 (fun h => (h (Finset.mem_insert_self a S)).elim), one_mul, Real.exp_add]
          congr 2
          refine Finset.sum_congr rfl fun n hn => ?_
          have hna : n ≠ a := fun h => ha (h ▸ hn)
          simp [hna]
        · intro S₁ hS₁ S₂ hS₂ heq
          have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.1 hS₁ h)
          have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.1 hS₂ h)
          have := congrArg (fun T => T.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [h1, h2, ih, Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ]
      rw [Real.cosh_eq]
      ring
    · rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      rcases Finset.mem_image.1 hS₂ with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.1 hS₁ (Finset.mem_insert_self a T))

private lemma sum_cosh_signs (F : Finset ℤ) (w : ℤ → ℝ) :
    (∑ S ∈ F.powerset, Real.cosh (∑ n ∈ F, (if n ∈ S then (1 : ℝ) else -1) * w n)) =
      (2 : ℝ) ^ F.card * ∏ n ∈ F, Real.cosh (w n) := by
  have hpos := sum_exp_signs F w
  have hneg := sum_exp_signs F (fun n => -w n)
  have hneg_prod : (∏ n ∈ F, Real.cosh (-w n)) = ∏ n ∈ F, Real.cosh (w n) :=
    Finset.prod_congr rfl fun n _ => Real.cosh_neg (w n)
  rw [hneg_prod] at hneg
  have hneg_sum : (∑ S ∈ F.powerset, Real.exp (∑ n ∈ F, (if n ∈ S then (1 : ℝ) else -1) * (-w n))) =
      ∑ S ∈ F.powerset, Real.exp (-(∑ n ∈ F, (if n ∈ S then (1 : ℝ) else -1) * w n)) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hneg_sum] at hneg
  have hcosh : (∑ S ∈ F.powerset, Real.cosh (∑ n ∈ F, (if n ∈ S then (1 : ℝ) else -1) * w n)) =
      ((∑ S ∈ F.powerset, Real.exp (∑ n ∈ F, (if n ∈ S then (1 : ℝ) else -1) * w n)) +
       (∑ S ∈ F.powerset, Real.exp (-(∑ n ∈ F, (if n ∈ S then (1 : ℝ) else -1) * w n)))) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => Real.cosh_eq _
  rw [hcosh, hpos, hneg]
  ring

private lemma hasSum_cosh_even (y : ℝ) :
    HasSum (fun q : ℕ => y ^ (2 * q) / ((2 * q).factorial : ℝ)) (Real.cosh y) := by
  have h1 : HasSum (fun k : ℕ => y ^ k / (k.factorial : ℝ)) (Real.exp y) := by
    simp [Real.exp_eq_exp_ℝ, NormedSpace.expSeries_div_hasSum_exp]
  have h2 : HasSum (fun k : ℕ => (-y) ^ k / (k.factorial : ℝ)) (Real.exp (-y)) := by
    simp [Real.exp_eq_exp_ℝ, NormedSpace.expSeries_div_hasSum_exp]
  have h3 : HasSum (fun k : ℕ => (y ^ k + (-y) ^ k) / (2 * (k.factorial : ℝ))) (Real.cosh y) := by
    rw [Real.cosh_eq]
    have hadd := (h1.add h2).div_const 2
    refine hadd.congr_fun fun k => ?_
    ring
  rw [hasSum_iff_tendsto_nat_of_nonneg] at h3 ⊢
  · have hpair : ∀ M : ℕ,
        (∑ q ∈ Finset.range M, y ^ (2 * q) / ((2 * q).factorial : ℝ)) =
        ∑ k ∈ Finset.range (2 * M), (y ^ k + (-y) ^ k) / (2 * (k.factorial : ℝ)) := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        have heven : (-y) ^ (2 * m) = y ^ (2 * m) := by
          rw [neg_pow, Even.neg_one_pow ⟨m, by omega⟩, one_mul]
        have hodd : (-y) ^ (2 * m + 1) = -(y ^ (2 * m + 1)) := by
          rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul]
        rw [heven, hodd]
        ring
    simp_rw [hpair]
    exact h3.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩))
  · intro q
    exact div_nonneg (by rw [pow_mul]; positivity) (Nat.cast_nonneg _)
  · intro k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have : (-y) ^ (m + m) = y ^ (m + m) := by
        rw [neg_pow, Even.neg_one_pow ⟨m, rfl⟩, one_mul]
      rw [this, ← two_mul, show m + m = 2 * m by omega]
      exact div_nonneg (by rw [pow_mul]; positivity) (by positivity)
    · have : (-y) ^ (2 * m + 1) = -(y ^ (2 * m + 1)) := by
        rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul]
      rw [this, add_neg_cancel, zero_div]

private lemma cosh_partial_sum_le (y : ℝ) (M : ℕ) :
    (∑ q ∈ Finset.range M, y ^ (2 * q) / ((2 * q).factorial : ℝ)) ≤ Real.cosh y :=
  sum_le_hasSum (Finset.range M) (fun q _ =>
    div_nonneg (by rw [pow_mul]; positivity) (Nat.cast_nonneg _)) (hasSum_cosh_even y)

private lemma riesz_product_integral_le (L : Set ℤ) (K : ℝ) (hK : 1 ≤ K)
    (hInterp : ∀ (F : Finset ℤ), (F : Set ℤ) ⊆ L →
      ∀ (σ : ℤ → ℂ), (∀ n ∈ F, ‖σ n‖ ≤ 1) →
        ∃ f : AddCircle (1 : ℝ) → ℂ, Integrable f μ ∧
          (∫ t, ‖f t‖ ∂μ) ≤ K ∧ ∀ n ∈ F, fourierCoeff f n = σ n)
    (F : Finset ℤ) (hFL : (F : Set ℤ) ⊆ L) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    (∫ x, ∏ n ∈ F, (1 + lam * (fourier n x : ℂ).re) ∂μ) ≤
      4 * Real.exp (K ^ 2 * lam ^ 2 * (F.card : ℝ)) := by
  let G : AddCircle (1 : ℝ) → ℝ := fun x => ∑ n ∈ F, (fourier n x : ℂ).re
  have hG_cont : Continuous G :=
    continuous_finsetSum F fun n _ => Complex.continuous_re.comp (fourier n).continuous
  have hprod_cont : Continuous (fun x : AddCircle (1 : ℝ) => ∏ n ∈ F, (1 + lam * (fourier n x : ℂ).re)) :=
    continuous_finsetProd F fun n _ =>
      continuous_const.add (continuous_const.mul (Complex.continuous_re.comp (fourier n).continuous))
  have hcosh_cont : Continuous (fun x => Real.cosh (lam * G x)) :=
    Real.continuous_cosh.comp (continuous_const.mul hG_cont)
  have hpt_prod : ∀ x, (∏ n ∈ F, (1 + lam * (fourier n x : ℂ).re)) ≤ 2 * Real.cosh (lam * G x) := by
    intro x
    have h1 : (∏ n ∈ F, (1 + lam * (fourier n x : ℂ).re)) ≤
        ∏ n ∈ F, Real.exp (lam * (fourier n x : ℂ).re) := by
      refine prod_le_prod_nonneg F (fun n _ => ?_) (fun n _ => ?_)
      · have habs := fourier_re_abs_le_one n x
        have hlo : -1 ≤ (fourier n x : ℂ).re := (abs_le.1 habs).1
        nlinarith
      · linarith [Real.add_one_le_exp (lam * (fourier n x : ℂ).re)]
    rw [← Real.exp_sum, ← Finset.mul_sum] at h1
    have h2 : Real.exp (lam * G x) ≤ 2 * Real.cosh (lam * G x) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(lam * G x))]
    exact h1.trans h2
  have h_partial : ∀ M : ℕ,
      (∫ x, (∑ q ∈ Finset.range M, (lam * G x) ^ (2 * q) / ((2 * q).factorial : ℝ)) ∂μ) ≤
        2 * Real.exp (K ^ 2 * lam ^ 2 * (F.card : ℝ)) := by
    intro M
    let U : Finset ℤ → AddCircle (1 : ℝ) → ℝ := fun S x =>
      ∑ n ∈ F, (if n ∈ S then (1 : ℝ) else -1) * (fourier n x : ℂ).re
    let V : Finset ℤ → AddCircle (1 : ℝ) → ℝ := fun S x =>
      ∑ n ∈ F, (if n ∈ S then (1 : ℝ) else -1) * (fourier n x : ℂ).im
    have hU_cont : ∀ S, Continuous (U S) := fun S =>
      continuous_finsetSum F fun n _ =>
        continuous_const.mul (Complex.continuous_re.comp (fourier n).continuous)
    have hV_cont : ∀ S, Continuous (V S) := fun S =>
      continuous_finsetSum F fun n _ =>
        continuous_const.mul (Complex.continuous_im.comp (fourier n).continuous)
    have hq_bound : ∀ q : ℕ,
        (∫ x, G x ^ (2 * q) ∂μ) ≤
          K ^ (2 * q) * (2 : ℝ) ^ q *
            ((2 : ℝ) ^ F.card)⁻¹ *
            ∑ S ∈ F.powerset, ∫ x, (U S x ^ (2 * q) + V S x ^ (2 * q)) ∂μ := by
      intro q
      have hG_le_P : (∫ x, G x ^ (2 * q) ∂μ) ≤ ∫ x, ‖∑ n ∈ F, (fourier n x : ℂ)‖ ^ (2 * q) ∂μ := by
        refine integral_mono
          ((hG_cont.pow (2 * q)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((((continuous_finsetSum F fun n _ => (fourier n).continuous).norm).pow (2 * q)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          fun x => ?_
        have hre : G x = (∑ n ∈ F, (fourier n x : ℂ)).re := by
          simp [G, Complex.re_sum]
        rw [hre]
        have h1 : |(∑ n ∈ F, (fourier n x : ℂ)).re| ≤ ‖∑ n ∈ F, (fourier n x : ℂ)‖ :=
          Complex.abs_re_le_norm _
        have h2 : (∑ n ∈ F, (fourier n x : ℂ)).re ^ (2 * q) =
            |(∑ n ∈ F, (fourier n x : ℂ)).re| ^ (2 * q) := by
          rw [pow_mul, pow_mul, sq_abs]
        rw [h2]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 (2 * q)
      have hS_bound : ∀ S ∈ F.powerset,
          (∫ x, ‖∑ n ∈ F, (fourier n x : ℂ)‖ ^ (2 * q) ∂μ) ≤
            K ^ (2 * q) * (2 : ℝ) ^ q * ∫ x, (U S x ^ (2 * q) + V S x ^ (2 * q)) ∂μ := by
        intro S _
        let σ : ℤ → ℝ := fun n => if n ∈ S then 1 else -1
        have hσ : ∀ n ∈ F, σ n = 1 ∨ σ n = -1 := fun n _ => by
          dsimp [σ]; split_ifs <;> simp
        have hconv := convolution_moment_bound L K hK hInterp F hFL σ hσ q
        have hUV : ∀ x, ‖∑ n ∈ F, (σ n : ℂ) * (fourier n x : ℂ)‖ ^ (2 * q) ≤
            (2 : ℝ) ^ q * (U S x ^ (2 * q) + V S x ^ (2 * q)) := by
          intro x
          set z : ℂ := ∑ n ∈ F, (σ n : ℂ) * (fourier n x : ℂ)
          have hz_re : z.re = U S x := by
            simp [z, U, σ, Complex.re_sum]
          have hz_im : z.im = V S x := by
            simp [z, V, σ, Complex.im_sum]
          have hnorm_sq : ‖z‖ ^ 2 = U S x ^ 2 + V S x ^ 2 := by
            rw [← hz_re, ← hz_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
            ring
          rw [pow_mul, hnorm_sq]
          have hmax : U S x ^ 2 + V S x ^ 2 ≤ 2 * max (U S x ^ 2) (V S x ^ 2) := by
            linarith [le_max_left (U S x ^ 2) (V S x ^ 2), le_max_right (U S x ^ 2) (V S x ^ 2)]
          calc
            (U S x ^ 2 + V S x ^ 2) ^ q
                ≤ (2 * max (U S x ^ 2) (V S x ^ 2)) ^ q :=
                  pow_le_pow_left₀ (by positivity) hmax q
            _ = (2 : ℝ) ^ q * (max (U S x ^ 2) (V S x ^ 2)) ^ q := mul_pow _ _ q
            _ ≤ (2 : ℝ) ^ q * ((U S x ^ 2) ^ q + (V S x ^ 2) ^ q) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rcases le_total (U S x ^ 2) (V S x ^ 2) with hle | hle
                · rw [max_eq_right hle]; linarith [pow_nonneg (sq_nonneg (U S x)) q]
                · rw [max_eq_left hle]; linarith [pow_nonneg (sq_nonneg (V S x)) q]
            _ = (2 : ℝ) ^ q * (U S x ^ (2 * q) + V S x ^ (2 * q)) := by
                simp only [pow_mul]
        have hint_UV : (∫ x, ‖∑ n ∈ F, (σ n : ℂ) * (fourier n x : ℂ)‖ ^ (2 * q) ∂μ) ≤
            (2 : ℝ) ^ q * ∫ x, (U S x ^ (2 * q) + V S x ^ (2 * q)) ∂μ := by
          rw [← integral_const_mul]
          refine integral_mono
            ((((continuous_finsetSum F fun n _ =>
                continuous_const.mul (fourier n).continuous).norm).pow (2 * q)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (((continuous_const.mul (((hU_cont S).pow (2 * q)).add ((hV_cont S).pow (2 * q))))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            hUV
        calc
          (∫ x, ‖∑ n ∈ F, (fourier n x : ℂ)‖ ^ (2 * q) ∂μ)
              ≤ K ^ (2 * q) * (∫ x, ‖∑ n ∈ F, (σ n : ℂ) * (fourier n x : ℂ)‖ ^ (2 * q) ∂μ) := hconv
          _ ≤ K ^ (2 * q) * ((2 : ℝ) ^ q * ∫ x, (U S x ^ (2 * q) + V S x ^ (2 * q)) ∂μ) :=
              mul_le_mul_of_nonneg_left hint_UV (by positivity)
          _ = K ^ (2 * q) * (2 : ℝ) ^ q * ∫ x, (U S x ^ (2 * q) + V S x ^ (2 * q)) ∂μ := by ring
      have hsum_le : (2 : ℝ) ^ F.card * (∫ x, ‖∑ n ∈ F, (fourier n x : ℂ)‖ ^ (2 * q) ∂μ) ≤
          K ^ (2 * q) * (2 : ℝ) ^ q *
            ∑ S ∈ F.powerset, ∫ x, (U S x ^ (2 * q) + V S x ^ (2 * q)) ∂μ := by
        have hcard : (F.powerset.card : ℝ) = (2 : ℝ) ^ F.card := by
          rw [Finset.card_powerset]; push_cast; rfl
        rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
        exact Finset.sum_le_sum hS_bound
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ F.card := by positivity
      calc
        (∫ x, G x ^ (2 * q) ∂μ) ≤ ∫ x, ‖∑ n ∈ F, (fourier n x : ℂ)‖ ^ (2 * q) ∂μ := hG_le_P
        _ = ((2 : ℝ) ^ F.card)⁻¹ *
            ((2 : ℝ) ^ F.card * ∫ x, ‖∑ n ∈ F, (fourier n x : ℂ)‖ ^ (2 * q) ∂μ) := by
          field_simp [h2pos.ne']
        _ ≤ ((2 : ℝ) ^ F.card)⁻¹ *
            (K ^ (2 * q) * (2 : ℝ) ^ q *
              ∑ S ∈ F.powerset, ∫ x, (U S x ^ (2 * q) + V S x ^ (2 * q)) ∂μ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = K ^ (2 * q) * (2 : ℝ) ^ q * ((2 : ℝ) ^ F.card)⁻¹ *
            ∑ S ∈ F.powerset, ∫ x, (U S x ^ (2 * q) + V S x ^ (2 * q)) ∂μ := by ring
    let r : ℝ := Real.sqrt 2 * K * lam
    have hr_pow : ∀ q : ℕ, r ^ (2 * q) = lam ^ (2 * q) * K ^ (2 * q) * (2 : ℝ) ^ q := by
      intro q
      rw [pow_mul]
      have hr2 : r ^ 2 = lam ^ 2 * K ^ 2 * 2 := by
        dsimp [r]
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith [hsq]
      rw [hr2, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    rw [integral_finsetSum]
    · calc
        (∑ q ∈ Finset.range M, ∫ x, (lam * G x) ^ (2 * q) / ((2 * q).factorial : ℝ) ∂μ)
            = ∑ q ∈ Finset.range M,
                (lam ^ (2 * q) / ((2 * q).factorial : ℝ)) * ∫ x, G x ^ (2 * q) ∂μ := by
              refine Finset.sum_congr rfl fun q _ => ?_
              simp_rw [mul_pow, mul_div_right_comm, integral_const_mul]
        _ ≤ ∑ q ∈ Finset.range M,
              (lam ^ (2 * q) / ((2 * q).factorial : ℝ)) *
                (K ^ (2 * q) * (2 : ℝ) ^ q * ((2 : ℝ) ^ F.card)⁻¹ *
                  ∑ S ∈ F.powerset, ∫ x, (U S x ^ (2 * q) + V S x ^ (2 * q)) ∂μ) := by
              refine Finset.sum_le_sum fun q _ =>
                mul_le_mul_of_nonneg_left (hq_bound q) (by positivity)
        _ = ((2 : ℝ) ^ F.card)⁻¹ *
              ∑ S ∈ F.powerset,
                ∫ x, ((∑ q ∈ Finset.range M, (r * U S x) ^ (2 * q) / ((2 * q).factorial : ℝ)) +
                      (∑ q ∈ Finset.range M, (r * V S x) ^ (2 * q) / ((2 * q).factorial : ℝ))) ∂μ := by
              have hswap : ∀ S ∈ F.powerset,
                  (∫ x, ((∑ q ∈ Finset.range M, (r * U S x) ^ (2 * q) / ((2 * q).factorial : ℝ)) +
                         (∑ q ∈ Finset.range M, (r * V S x) ^ (2 * q) / ((2 * q).factorial : ℝ))) ∂μ) =
                  ∑ q ∈ Finset.range M,
                    (r ^ (2 * q) / ((2 * q).factorial : ℝ)) *
                      ∫ x, (U S x ^ (2 * q) + V S x ^ (2 * q)) ∂μ := by
                intro S _
                have hpt : ∀ x,
                    (∑ q ∈ Finset.range M, (r * U S x) ^ (2 * q) / ((2 * q).factorial : ℝ)) +
                    (∑ q ∈ Finset.range M, (r * V S x) ^ (2 * q) / ((2 * q).factorial : ℝ)) =
                    ∑ q ∈ Finset.range M,
                      (r ^ (2 * q) / ((2 * q).factorial : ℝ)) * (U S x ^ (2 * q) + V S x ^ (2 * q)) := by
                  intro x
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun q _ => ?_
                  rw [mul_pow, mul_pow]; ring
                simp_rw [hpt]
                rw [integral_finsetSum]
                · refine Finset.sum_congr rfl fun q _ => integral_const_mul _ _
                · intro q _
                  exact (continuous_const.mul (((hU_cont S).pow (2 * q)).add ((hV_cont S).pow (2 * q)))).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)
              rw [Finset.sum_congr rfl hswap, Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [← Finset.mul_sum, hr_pow q]
              ring
        _ ≤ ((2 : ℝ) ^ F.card)⁻¹ *
              ∑ S ∈ F.powerset, ∫ x, (Real.cosh (r * U S x) + Real.cosh (r * V S x)) ∂μ := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => ?_) (by positivity)
              refine integral_mono
                (((continuous_finsetSum _ fun q _ =>
                    ((continuous_const.mul (hU_cont S)).pow (2 * q)).div_const _).add
                  (continuous_finsetSum _ fun q _ =>
                    ((continuous_const.mul (hV_cont S)).pow (2 * q)).div_const _)).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (((Real.continuous_cosh.comp (continuous_const.mul (hU_cont S))).add
                  (Real.continuous_cosh.comp (continuous_const.mul (hV_cont S)))).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                fun x => add_le_add (cosh_partial_sum_le _ M) (cosh_partial_sum_le _ M)
        _ = ∫ x, ((2 : ℝ) ^ F.card)⁻¹ *
              ∑ S ∈ F.powerset, (Real.cosh (r * U S x) + Real.cosh (r * V S x)) ∂μ := by
              rw [integral_const_mul, integral_finsetSum]
              intro S _
              exact ((Real.continuous_cosh.comp (continuous_const.mul (hU_cont S))).add
                (Real.continuous_cosh.comp (continuous_const.mul (hV_cont S)))).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
        _ ≤ ∫ _x : AddCircle (1 : ℝ), (2 * Real.exp (K ^ 2 * lam ^ 2 * (F.card : ℝ))) ∂μ := by
              refine integral_mono
                ((continuous_const.mul (continuous_finsetSum _ fun S _ =>
                  (Real.continuous_cosh.comp (continuous_const.mul (hU_cont S))).add
                  (Real.continuous_cosh.comp (continuous_const.mul (hV_cont S))))).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (integrable_const _)
                fun x => ?_
              rw [Finset.sum_add_distrib]
              have hUeq : (∑ S ∈ F.powerset, Real.cosh (r * U S x)) =
                  (2 : ℝ) ^ F.card * ∏ n ∈ F, Real.cosh (r * (fourier n x : ℂ).re) := by
                have := sum_cosh_signs F (fun n => r * (fourier n x : ℂ).re)
                rw [← this]
                refine Finset.sum_congr rfl fun S _ => ?_
                congr 1; simp only [U, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ => by ring
              have hVeq : (∑ S ∈ F.powerset, Real.cosh (r * V S x)) =
                  (2 : ℝ) ^ F.card * ∏ n ∈ F, Real.cosh (r * (fourier n x : ℂ).im) := by
                have := sum_cosh_signs F (fun n => r * (fourier n x : ℂ).im)
                rw [← this]
                refine Finset.sum_congr rfl fun S _ => ?_
                congr 1; simp only [V, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n _ => by ring
              rw [hUeq, hVeq, ← mul_add]
              have h2pos : (0 : ℝ) < (2 : ℝ) ^ F.card := by positivity
              rw [← mul_assoc, inv_mul_cancel₀ h2pos.ne', one_mul]
              have hr2 : r ^ 2 / 2 = K ^ 2 * lam ^ 2 := by
                dsimp [r]
                have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
                nlinarith [hsq]
              have hUprod : (∏ n ∈ F, Real.cosh (r * (fourier n x : ℂ).re)) ≤
                  Real.exp (K ^ 2 * lam ^ 2 * (F.card : ℝ)) := by
                calc
                  (∏ n ∈ F, Real.cosh (r * (fourier n x : ℂ).re))
                      ≤ ∏ n ∈ F, Real.exp ((r * (fourier n x : ℂ).re) ^ 2 / 2) :=
                        prod_le_prod_nonneg F (fun n _ => (Real.cosh_pos _).le)
                          (fun n _ => cosh_le_exp_sq_div_two _)
                  _ ≤ ∏ _n ∈ F, Real.exp (K ^ 2 * lam ^ 2) := by
                        refine prod_le_prod_nonneg F (fun n _ => (Real.exp_pos _).le) fun n _ => ?_
                        apply Real.exp_le_exp.2
                        have hre2 : (fourier n x : ℂ).re ^ 2 ≤ 1 := by
                          have h1 := fourier_re_abs_le_one n x
                          have h2 : 0 ≤ |(fourier n x : ℂ).re| := abs_nonneg _
                          rw [← sq_abs]
                          nlinarith
                        have hsq : (r * (fourier n x : ℂ).re) ^ 2 / 2 =
                            (r ^ 2 / 2) * (fourier n x : ℂ).re ^ 2 := by ring
                        rw [hsq, hr2]
                        nlinarith [sq_nonneg (K * lam)]
                  _ = Real.exp (K ^ 2 * lam ^ 2 * (F.card : ℝ)) := by
                        rw [Finset.prod_const, ← Real.exp_nat_mul, mul_comm]
              have hVprod : (∏ n ∈ F, Real.cosh (r * (fourier n x : ℂ).im)) ≤
                  Real.exp (K ^ 2 * lam ^ 2 * (F.card : ℝ)) := by
                calc
                  (∏ n ∈ F, Real.cosh (r * (fourier n x : ℂ).im))
                      ≤ ∏ n ∈ F, Real.exp ((r * (fourier n x : ℂ).im) ^ 2 / 2) :=
                        prod_le_prod_nonneg F (fun n _ => (Real.cosh_pos _).le)
                          (fun n _ => cosh_le_exp_sq_div_two _)
                  _ ≤ ∏ _n ∈ F, Real.exp (K ^ 2 * lam ^ 2) := by
                        refine prod_le_prod_nonneg F (fun n _ => (Real.exp_pos _).le) fun n _ => ?_
                        apply Real.exp_le_exp.2
                        have him2 : (fourier n x : ℂ).im ^ 2 ≤ 1 := by
                          have h1 := fourier_im_abs_le_one n x
                          have h2 : 0 ≤ |(fourier n x : ℂ).im| := abs_nonneg _
                          rw [← sq_abs]
                          nlinarith
                        have hsq : (r * (fourier n x : ℂ).im) ^ 2 / 2 =
                            (r ^ 2 / 2) * (fourier n x : ℂ).im ^ 2 := by ring
                        rw [hsq, hr2]
                        nlinarith [sq_nonneg (K * lam)]
                  _ = Real.exp (K ^ 2 * lam ^ 2 * (F.card : ℝ)) := by
                        rw [Finset.prod_const, ← Real.exp_nat_mul, mul_comm]
              linarith
        _ = 2 * Real.exp (K ^ 2 * lam ^ 2 * (F.card : ℝ)) := by simp [μ]
    · intro q _
      exact (((continuous_const.mul hG_cont).pow (2 * q)).div_const _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have htend : Tendsto
      (fun M : ℕ => ∫ x, (∑ q ∈ Finset.range M, (lam * G x) ^ (2 * q) / ((2 * q).factorial : ℝ)) ∂μ)
      atTop (𝓝 (∫ x, Real.cosh (lam * G x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => Real.cosh (lam * G x))
      (fun M => (continuous_finsetSum _ fun q _ =>
        ((continuous_const.mul hG_cont).pow (2 * q)).div_const _).aestronglyMeasurable)
      (hcosh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun M => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg]
      · exact cosh_partial_sum_le (lam * G x) M
      · exact Finset.sum_nonneg fun q _ =>
          div_nonneg (by rw [pow_mul]; positivity) (Nat.cast_nonneg _)
    · exact (hasSum_cosh_even (lam * G x)).tendsto_sum_nat
  have hcosh_int_le : (∫ x, Real.cosh (lam * G x) ∂μ) ≤
      2 * Real.exp (K ^ 2 * lam ^ 2 * (F.card : ℝ)) :=
    le_of_tendsto htend (Eventually.of_forall h_partial)
  have hprod_le_2cosh : (∫ x, ∏ n ∈ F, (1 + lam * (fourier n x : ℂ).re) ∂μ) ≤
      2 * ∫ x, Real.cosh (lam * G x) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono
      (hprod_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul hcosh_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      hpt_prod
  linarith

/-! ### Section 4: Riesz product expansion as weighted relation count -/

private def disjPairs (F : Finset ℤ) : Finset (Finset ℤ × Finset ℤ) :=
  (F.powerset ×ˢ F.powerset).filter fun pn => Disjoint pn.1 pn.2

private def relPairs (F : Finset ℤ) : Finset (Finset ℤ × Finset ℤ) :=
  (disjPairs F).filter fun pn => pn.1.sum id = pn.2.sum id

private lemma riesz_product_expand (F : Finset ℤ) (lam : ℝ) (x : AddCircle (1 : ℝ)) :
    (∏ n ∈ F, (1 + (lam : ℂ) * ((fourier n x : ℂ).re : ℂ))) =
      ∑ pn ∈ disjPairs F,
        ((lam / 2 : ℝ) : ℂ) ^ (pn.1.card + pn.2.card) *
          (fourier (pn.1.sum id - pn.2.sum id) x : ℂ) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have hdisj : disjPairs ∅ = {(∅, ∅)} := by
      ext ⟨P, N⟩
      simp [disjPairs]
      rintro rfl rfl
      exact disjoint_empty_left _
    rw [hdisj]
    simp
  | @insert a F ha ih =>
    rw [Finset.prod_insert ha, ih]
    have hfactor : (1 : ℂ) + (lam : ℂ) * ((fourier a x : ℂ).re : ℂ) =
        1 + ((lam / 2 : ℝ) : ℂ) * (fourier a x : ℂ) +
        ((lam / 2 : ℝ) : ℂ) * (fourier (-a) x : ℂ) := by
      have hre := fourier_add_neg_eq_two_re a x
      push_cast
      linear_combination (lam : ℂ) / 2 * hre.symm
    rw [hfactor]
    let f1 : Finset ℤ × Finset ℤ → Finset ℤ × Finset ℤ := fun pn => (insert a pn.1, pn.2)
    let f2 : Finset ℤ × Finset ℤ → Finset ℤ × Finset ℤ := fun pn => (pn.1, insert a pn.2)
    have hpart : disjPairs (insert a F) =
        disjPairs F ∪ (disjPairs F).image f1 ∪ (disjPairs F).image f2 := by
      ext ⟨P, N⟩
      simp only [disjPairs, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hP, hN⟩, hdisj⟩
        by_cases haP : a ∈ P
        · have haN : a ∉ N := Finset.disjoint_left.1 hdisj haP
          left; right
          refine ⟨(P.erase a, N), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · intro z hz
            have h1 := Finset.mem_erase.1 hz
            rcases Finset.mem_insert.1 (hP h1.2) with rfl | hzF
            · exact (h1.1 rfl).elim
            · exact hzF
          · intro z hz
            rcases Finset.mem_insert.1 (hN hz) with rfl | hzF
            · exact (haN hz).elim
            · exact hzF
          · exact hdisj.mono_left (Finset.erase_subset a P)
          · ext <;> simp [f1, Finset.insert_erase haP]
        · by_cases haN : a ∈ N
          · right
            refine ⟨(P, N.erase a), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
            · intro z hz
              rcases Finset.mem_insert.1 (hP hz) with rfl | hzF
              · exact (haP hz).elim
              · exact hzF
            · intro z hz
              have h1 := Finset.mem_erase.1 hz
              rcases Finset.mem_insert.1 (hN h1.2) with rfl | hzF
              · exact (h1.1 rfl).elim
              · exact hzF
            · exact hdisj.mono_right (Finset.erase_subset a N)
            · ext <;> simp [f2, Finset.insert_erase haN]
          · left; left
            refine ⟨⟨?_, ?_⟩, hdisj⟩
            · intro z hz
              rcases Finset.mem_insert.1 (hP hz) with rfl | hzF
              · exact (haP hz).elim
              · exact hzF
            · intro z hz
              rcases Finset.mem_insert.1 (hN hz) with rfl | hzF
              · exact (haN hz).elim
              · exact hzF
      · rintro ((⟨⟨hP, hN⟩, hdisj⟩ | ⟨⟨P', N'⟩, ⟨⟨hP', hN'⟩, hdisj⟩, heq⟩) |
          ⟨⟨P', N'⟩, ⟨⟨hP', hN'⟩, hdisj⟩, heq⟩)
        · exact ⟨⟨hP.trans (Finset.subset_insert a F), hN.trans (Finset.subset_insert a F)⟩, hdisj⟩
        · cases heq
          refine ⟨⟨Finset.insert_subset_insert a hP', hN'.trans (Finset.subset_insert a F)⟩, ?_⟩
          exact Finset.disjoint_insert_left.2 ⟨fun h => ha (hN' h), hdisj⟩
        · cases heq
          refine ⟨⟨hP'.trans (Finset.subset_insert a F), Finset.insert_subset_insert a hN'⟩, ?_⟩
          exact Finset.disjoint_insert_right.2 ⟨fun h => ha (hP' h), hdisj⟩
    have hd01 : Disjoint (disjPairs F) ((disjPairs F).image f1) := by
      rw [Finset.disjoint_left]
      intro pn h1 h2
      rcases Finset.mem_image.1 h2 with ⟨q, _, rfl⟩
      have hP := (Finset.mem_powerset.1 (Finset.mem_product.1 (Finset.mem_filter.1 h1).1).1)
      exact ha (hP (Finset.mem_insert_self a q.1))
    have hd02 : Disjoint (disjPairs F ∪ (disjPairs F).image f1) ((disjPairs F).image f2) := by
      rw [Finset.disjoint_left]
      intro pn h1 h2
      rcases Finset.mem_image.1 h2 with ⟨q, _, rfl⟩
      rcases Finset.mem_union.1 h1 with h1a | h1b
      · have hN := (Finset.mem_powerset.1 (Finset.mem_product.1 (Finset.mem_filter.1 h1a).1).2)
        exact ha (hN (Finset.mem_insert_self a q.2))
      · rcases Finset.mem_image.1 h1b with ⟨r, hr, heq⟩
        have hNr := Finset.mem_powerset.1 (Finset.mem_product.1 (Finset.mem_filter.1 hr).1).2
        have hNeq : r.2 = insert a q.2 := congrArg Prod.snd heq
        exact ha (hNr (hNeq ▸ Finset.mem_insert_self a q.2))
    have hf1_inj : Set.InjOn f1 (disjPairs F : Set (Finset ℤ × Finset ℤ)) := by
      intro p hp q hq heq
      have haP : a ∉ p.1 := fun h => ha (Finset.mem_powerset.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1 h)
      have haQ : a ∉ q.1 := fun h => ha (Finset.mem_powerset.1 (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).1 h)
      dsimp only [f1] at heq
      rcases Prod.mk.inj heq with ⟨h1', h2⟩
      have h1 : p.1 = q.1 := by
        have := congrArg (fun z : Finset ℤ => z.erase a) h1'
        simpa [Finset.erase_insert haP, Finset.erase_insert haQ] using this
      exact Prod.ext h1 h2
    have hf2_inj : Set.InjOn f2 (disjPairs F : Set (Finset ℤ × Finset ℤ)) := by
      intro p hp q hq heq
      have haP : a ∉ p.2 := fun h => ha (Finset.mem_powerset.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2 h)
      have haQ : a ∉ q.2 := fun h => ha (Finset.mem_powerset.1 (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).2 h)
      dsimp only [f2] at heq
      rcases Prod.mk.inj heq with ⟨h1, h2'⟩
      have h2 : p.2 = q.2 := by
        have := congrArg (fun z : Finset ℤ => z.erase a) h2'
        simpa [Finset.erase_insert haP, Finset.erase_insert haQ] using this
      exact Prod.ext h1 h2
    rw [hpart, Finset.sum_union hd02, Finset.sum_union hd01,
      Finset.sum_image hf1_inj, Finset.sum_image hf2_inj]
    rw [add_mul, add_mul, one_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun pn hpn => ?_
      have haP : a ∉ pn.1 := fun h =>
        ha (Finset.mem_powerset.1 (Finset.mem_product.1 (Finset.mem_filter.1 hpn).1).1 h)
      dsimp only [f1]
      rw [Finset.card_insert_of_notMem haP, Finset.sum_insert haP, id_eq]
      have hsum : a + pn.1.sum id - pn.2.sum id = a + (pn.1.sum id - pn.2.sum id) := by ring
      rw [hsum, fourier_add]
      have hcard : pn.1.card + 1 + pn.2.card = pn.1.card + pn.2.card + 1 := by omega
      rw [hcard, pow_succ]
      ring
    · refine Finset.sum_congr rfl fun pn hpn => ?_
      have haN : a ∉ pn.2 := fun h =>
        ha (Finset.mem_powerset.1 (Finset.mem_product.1 (Finset.mem_filter.1 hpn).1).2 h)
      dsimp only [f2]
      rw [Finset.card_insert_of_notMem haN, Finset.sum_insert haN, id_eq]
      have hsum : pn.1.sum id - (a + pn.2.sum id) = (-a) + (pn.1.sum id - pn.2.sum id) := by ring
      rw [hsum, fourier_add]
      have hcard : pn.1.card + (pn.2.card + 1) = pn.1.card + pn.2.card + 1 := by omega
      rw [hcard, pow_succ]
      ring

private lemma riesz_product_integral_eq_rel_sum (F : Finset ℤ) (lam : ℝ) :
    (∫ x, ∏ n ∈ F, (1 + lam * (fourier n x : ℂ).re) ∂μ) =
      ∑ pn ∈ relPairs F, (lam / 2) ^ (pn.1.card + pn.2.card) := by
  have hC : (∫ x, ((∏ n ∈ F, (1 + lam * (fourier n x : ℂ).re) : ℝ) : ℂ) ∂μ) =
      ((∑ pn ∈ relPairs F, (lam / 2) ^ (pn.1.card + pn.2.card) : ℝ) : ℂ) := by
    have hpt : ∀ x : AddCircle (1 : ℝ),
        ((∏ n ∈ F, (1 + lam * (fourier n x : ℂ).re) : ℝ) : ℂ) =
        ∑ pn ∈ disjPairs F,
          ((lam / 2 : ℝ) : ℂ) ^ (pn.1.card + pn.2.card) *
            (fourier (pn.1.sum id - pn.2.sum id) x : ℂ) := by
      intro x
      rw [← riesz_product_expand]
      push_cast; rfl
    simp_rw [hpt]
    rw [integral_finsetSum]
    · have hterm : ∀ pn ∈ disjPairs F,
          (∫ x, ((lam / 2 : ℝ) : ℂ) ^ (pn.1.card + pn.2.card) *
            (fourier (pn.1.sum id - pn.2.sum id) x : ℂ) ∂μ) =
          if pn.1.sum id = pn.2.sum id then ((lam / 2 : ℝ) : ℂ) ^ (pn.1.card + pn.2.card) else 0 := by
        intro pn _
        rw [integral_const_mul, integral_fourier_eq]
        simp only [sub_eq_zero]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      change (∑ pn ∈ relPairs F, ((lam / 2 : ℝ) : ℂ) ^ (pn.1.card + pn.2.card)) = _
      push_cast; rfl
    · intro pn _
      exact (continuous_const.mul (fourier _).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hre := congrArg Complex.re hC
  have hcomm : (∫ x, ((∏ n ∈ F, (1 + lam * (fourier n x : ℂ).re) : ℝ) : ℂ) ∂μ).re =
      ∫ x, ∏ n ∈ F, (1 + lam * (fourier n x : ℂ).re) ∂μ := by
    simpa using integral_ofReal (μ := μ) (f := fun x => ∏ n ∈ F, (1 + lam * (fourier n x : ℂ).re))
    |> fun h => congrArg Complex.re h
  rw [hcomm, Complex.ofReal_re] at hre
  exact hre

private lemma rel_count_bound (L : Set ℤ) (K : ℝ) (hK : 1 ≤ K)
    (hInterp : ∀ (F : Finset ℤ), (F : Set ℤ) ⊆ L →
      ∀ (σ : ℤ → ℂ), (∀ n ∈ F, ‖σ n‖ ≤ 1) →
        ∃ f : AddCircle (1 : ℝ) → ℂ, Integrable f μ ∧
          (∫ t, ‖f t‖ ∂μ) ≤ K ∧ ∀ n ∈ F, fourierCoeff f n = σ n)
    (F : Finset ℤ) (hFL : (F : Set ℤ) ⊆ L) (s : ℕ) (hs1 : 1 ≤ s) (hsN : s ≤ F.card) :
    (((relPairs F).filter fun pn => pn.1.card + pn.2.card = s).card : ℝ) ≤
      4 * (5 * K * Real.sqrt ((F.card : ℝ) / (s : ℝ))) ^ s := by
  have hNpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hsN)
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 (by omega)
  have hKpos : (0 : ℝ) < K := by linarith
  set lam : ℝ := Real.sqrt ((s : ℝ) / (2 * K ^ 2 * (F.card : ℝ)))
  have hlam0 : 0 < lam := Real.sqrt_pos.2 (by positivity)
  have hlam1 : lam ≤ 1 := by
    refine Real.sqrt_le_one.2 ?_
    rw [div_le_one (by positivity)]
    have hsle : (s : ℝ) ≤ (F.card : ℝ) := Nat.cast_le.2 hsN
    have hK2 : 1 ≤ K ^ 2 := by nlinarith
    nlinarith
  have hsum_le := riesz_product_integral_le L K hK hInterp F hFL lam hlam0.le hlam1
  rw [riesz_product_integral_eq_rel_sum] at hsum_le
  set Rs := ((relPairs F).filter fun pn => pn.1.card + pn.2.card = s)
  have hterm_le : (Rs.card : ℝ) * (lam / 2) ^ s ≤
      ∑ pn ∈ relPairs F, (lam / 2) ^ (pn.1.card + pn.2.card) := by
    calc
      (Rs.card : ℝ) * (lam / 2) ^ s
          = ∑ pn ∈ Rs, (lam / 2) ^ (pn.1.card + pn.2.card) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun pn hpn => ?_
            rw [(Finset.mem_filter.1 hpn).2]
      _ ≤ ∑ pn ∈ relPairs F, (lam / 2) ^ (pn.1.card + pn.2.card) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
  have hlam_sq : lam ^ 2 = (s : ℝ) / (2 * K ^ 2 * (F.card : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hexp_arg : K ^ 2 * lam ^ 2 * (F.card : ℝ) = (s : ℝ) / 2 := by
    rw [hlam_sq]
    field_simp [hKpos.ne', hNpos.ne']
  rw [hexp_arg] at hsum_le
  have hmain : (Rs.card : ℝ) * (lam / 2) ^ s ≤ 4 * Real.exp ((s : ℝ) / 2) :=
    hterm_le.trans hsum_le
  have h2lam : (2 / lam) * Real.exp (1 / 2) ≤ 5 * K * Real.sqrt ((F.card : ℝ) / (s : ℝ)) := by
    have hinv : 2 / lam = 2 * Real.sqrt 2 * K * Real.sqrt ((F.card : ℝ) / (s : ℝ)) := by
      have h1 : lam = Real.sqrt (s : ℝ) / (Real.sqrt 2 * K * Real.sqrt (F.card : ℝ)) := by
        dsimp [lam]
        rw [Real.sqrt_div hspos.le, Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hKpos.le]
      rw [h1, Real.sqrt_div hNpos.le]
      field_simp [(Real.sqrt_pos.2 hspos).ne', (Real.sqrt_pos.2 hNpos).ne',
        (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne', hKpos.ne']
    rw [hinv]
    have hexp_le : 2 * Real.sqrt 2 * Real.exp (1 / 2) ≤ 5 := by
      have hsq_le : (2 * Real.sqrt 2 * Real.exp (1 / 2)) ^ 2 ≤ 5 ^ 2 := by
        have h1 : (2 * Real.sqrt 2 * Real.exp (1 / 2)) ^ 2 = 8 * Real.exp 1 := by
          have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have he2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
            rw [sq, ← Real.exp_add]; norm_num
          calc
            (2 * Real.sqrt 2 * Real.exp (1 / 2)) ^ 2
                = 4 * Real.sqrt 2 ^ 2 * Real.exp (1 / 2) ^ 2 := by ring
            _ = 4 * 2 * Real.exp 1 := by rw [hs2, he2]
            _ = 8 * Real.exp 1 := by ring
        rw [h1]
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2), Real.sqrt_nonneg 2]
    have hmul := mul_le_mul_of_nonneg_right hexp_le
      (mul_nonneg hKpos.le (Real.sqrt_nonneg ((F.card : ℝ) / (s : ℝ))))
    linarith
  have hexp_pow : Real.exp ((s : ℝ) / 2) = (Real.exp (1 / 2)) ^ s := by
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hdiv : (Rs.card : ℝ) ≤ 4 * ((2 / lam) * Real.exp (1 / 2)) ^ s := by
    have hlp : 0 < (lam / 2) ^ s := by positivity
    rw [hexp_pow] at hmain
    have := (le_div_iff₀ hlp).2 hmain
    calc
      (Rs.card : ℝ) ≤ 4 * Real.exp (1 / 2) ^ s / (lam / 2) ^ s := this
      _ = 4 * ((2 / lam) * Real.exp (1 / 2)) ^ s := by
        rw [mul_pow, div_pow, div_pow]
        field_simp [hlam0.ne']
  exact hdiv.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h2lam s) (by norm_num))

/-! ### Section 5: Finite Bernoulli extraction and maximal-relation deletion -/

private def bernW (N : ℕ) (p : ℝ) (B : Finset ℤ) : ℝ :=
  p ^ B.card * (1 - p) ^ (N - B.card)

private lemma bernW_nonneg {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (B : Finset ℤ) :
    0 ≤ bernW N p B :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

private lemma sum_bernW (F : Finset ℤ) (p : ℝ) :
    (∑ B ∈ F.powerset, bernW F.card p B) = 1 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [bernW]
  | @insert a F ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : (∑ B ∈ F.powerset, bernW (insert a F).card p B) =
          (1 - p) * ∑ B ∈ F.powerset, bernW F.card p B := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hle : B.card ≤ F.card := Finset.card_le_card (Finset.mem_powerset.1 hB)
        simp only [bernW, Finset.card_insert_of_notMem ha]
        rw [show F.card + 1 - B.card = (F.card - B.card) + 1 by omega, pow_succ]
        ring
      have h2 : (∑ B ∈ F.powerset.image (insert a), bernW (insert a F).card p B) =
          p * ∑ B ∈ F.powerset, bernW F.card p B := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun B hB => ?_
          have haB : a ∉ B := fun h => ha (Finset.mem_powerset.1 hB h)
          simp only [bernW, Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haB,
            Nat.add_sub_add_right, pow_succ]
          ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.1 hS₁ h)
          have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.1 hS₂ h)
          have := congrArg (fun T => T.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [h1, h2, ih]; ring
    · rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      rcases Finset.mem_image.1 hS₂ with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.1 hS₁ (Finset.mem_insert_self a T))

private lemma sum_bernW_var (F : Finset ℤ) (p : ℝ) :
    (∑ B ∈ F.powerset, bernW F.card p B * ((B.card : ℝ) - p * (F.card : ℝ)) ^ 2) =
      p * (1 - p) * (F.card : ℝ) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [bernW]
  | @insert a F ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : (∑ B ∈ F.powerset,
          bernW (insert a F).card p B * ((B.card : ℝ) - p * ((insert a F).card : ℝ)) ^ 2) =
          ∑ B ∈ F.powerset,
            (1 - p) * bernW F.card p B * (((B.card : ℝ) - p * (F.card : ℝ)) - p) ^ 2 := by
        refine Finset.sum_congr rfl fun B hB => ?_
        have hle : B.card ≤ F.card := Finset.card_le_card (Finset.mem_powerset.1 hB)
        simp only [bernW, Finset.card_insert_of_notMem ha]
        rw [show F.card + 1 - B.card = (F.card - B.card) + 1 by omega, pow_succ]
        push_cast; ring
      have h2 : (∑ B ∈ F.powerset.image (insert a),
          bernW (insert a F).card p B * ((B.card : ℝ) - p * ((insert a F).card : ℝ)) ^ 2) =
          ∑ B ∈ F.powerset,
            p * bernW F.card p B * (((B.card : ℝ) - p * (F.card : ℝ)) + (1 - p)) ^ 2 := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun B hB => ?_
          have haB : a ∉ B := fun h => ha (Finset.mem_powerset.1 hB h)
          simp only [bernW, Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haB,
            Nat.add_sub_add_right, pow_succ]
          push_cast; ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have ha₁ : a ∉ S₁ := fun h => ha (Finset.mem_powerset.1 hS₁ h)
          have ha₂ : a ∉ S₂ := fun h => ha (Finset.mem_powerset.1 hS₂ h)
          have := congrArg (fun T => T.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [h1, h2, ← Finset.sum_add_distrib]
      have hcomb : ∀ B ∈ F.powerset,
          (1 - p) * bernW F.card p B * (((B.card : ℝ) - p * (F.card : ℝ)) - p) ^ 2 +
          p * bernW F.card p B * (((B.card : ℝ) - p * (F.card : ℝ)) + (1 - p)) ^ 2 =
          bernW F.card p B * ((B.card : ℝ) - p * (F.card : ℝ)) ^ 2 +
          p * (1 - p) * bernW F.card p B := by
        intro B _; ring
      rw [Finset.sum_congr rfl hcomb, Finset.sum_add_distrib, ← Finset.mul_sum,
        ih, sum_bernW, Finset.card_insert_of_notMem ha]
      push_cast; ring
    · rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      rcases Finset.mem_image.1 hS₂ with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.1 hS₁ (Finset.mem_insert_self a T))

private lemma sum_bernW_superset (F U : Finset ℤ) (hUF : U ⊆ F) (p : ℝ) :
    (∑ B ∈ F.powerset.filter (fun B => U ⊆ B), bernW F.card p B) = p ^ U.card := by
  classical
  have hbij : F.powerset.filter (fun B => U ⊆ B) = (F \ U).powerset.image (fun T => T ∪ U) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hBF, hUB⟩
      refine ⟨B \ U, Finset.sdiff_subset_sdiff hBF Subset.rfl, Finset.sdiff_union_of_subset hUB⟩
    · rintro ⟨T, hT, rfl⟩
      refine ⟨Finset.union_subset (hT.trans Finset.sdiff_subset) hUF, Finset.subset_union_right⟩
  rw [hbij, Finset.sum_image]
  · have hterm : ∀ T ∈ (F \ U).powerset,
        bernW F.card p (T ∪ U) = p ^ U.card * bernW (F \ U).card p T := by
      intro T hT
      have hdisj : Disjoint T U :=
        Finset.disjoint_of_subset_left (Finset.mem_powerset.1 hT) Finset.sdiff_disjoint
      have hcard_TU : (T ∪ U).card = T.card + U.card := Finset.card_union_of_disjoint hdisj
      have hcard_FU : (F \ U).card = F.card - U.card := Finset.card_sdiff_of_subset hUF
      have hsub : F.card - (T.card + U.card) = (F \ U).card - T.card := by omega
      simp only [bernW, hcard_TU, hsub, pow_add]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_bernW, mul_one]
  · intro T₁ hT₁ T₂ hT₂ heq
    have hd1 : Disjoint T₁ U :=
      Finset.disjoint_of_subset_left (Finset.mem_powerset.1 hT₁) Finset.sdiff_disjoint
    have hd2 : Disjoint T₂ U :=
      Finset.disjoint_of_subset_left (Finset.mem_powerset.1 hT₂) Finset.sdiff_disjoint
    have := congrArg (fun S => S \ U) heq
    simpa [Finset.union_sdiff_cancel_right hd1, Finset.union_sdiff_cancel_right hd2] using this

private lemma exists_good_of_two_bad {α : Type*} [DecidableEq α]
    (U s t : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x)
    (htot : (∑ x ∈ U, f x) = 1) (hs : (∑ x ∈ s, f x) ≤ 1 / 8) (ht : (∑ x ∈ t, f x) ≤ 1 / 8) :
    ∃ x ∈ U, x ∉ s ∧ x ∉ t := by
  by_contra hnone
  push Not at hnone
  have hcov : U ⊆ s ∪ t := by
    intro x hx
    rw [Finset.mem_union]
    by_cases h1 : x ∈ s
    · exact Or.inl h1
    · exact Or.inr (hnone x hx h1)
  have h1 : (1 : ℝ) ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
    calc
      (1 : ℝ) = ∑ x ∈ U, f x := htot.symm
      _ ≤ ∑ x ∈ s ∪ t, f x :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun x _ _ => hf x)
      _ = (∑ x ∈ s, f x) + (∑ x ∈ t \ s, f x) := by
        rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
      _ ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
        have hsub : (∑ x ∈ t \ s, f x) ≤ ∑ x ∈ t, f x :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hf x)
        linarith
  linarith

private lemma exists_large_dissociated_of_sidon (L : Set ℤ) (h0 : (0 : ℤ) ∉ L)
    (K : ℝ) (hK : 1 ≤ K)
    (hInterp : ∀ (F : Finset ℤ), (F : Set ℤ) ⊆ L →
      ∀ (σ : ℤ → ℂ), (∀ n ∈ F, ‖σ n‖ ≤ 1) →
        ∃ f : AddCircle (1 : ℝ) → ℂ, Integrable f μ ∧
          (∫ t, ‖f t‖ ∂μ) ≤ K ∧ ∀ n ∈ F, fourierCoeff f n = σ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : Finset ℤ, (F : Set ℤ) ⊆ L →
      ∃ D ⊆ F, c * (F.card : ℝ) ≤ (D.card : ℝ) ∧
        ∀ X Y : Finset ℤ, X ⊆ D → Y ⊆ D → (∑ x ∈ X, x) = (∑ y ∈ Y, y) → X = Y := by
  classical
  have hKpos : (0 : ℝ) < K := by linarith
  set p : ℝ := 1 / (1600 * K ^ 2)
  set c : ℝ := 1 / (51200 * K ^ 2)
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_one (by positivity)]
    nlinarith
  have hc0 : 0 < c := by positivity
  refine ⟨c, hc0, fun F hFL => ?_⟩
  by_cases hFempty : F = ∅
  · subst hFempty
    exact ⟨∅, Subset.rfl, by simp, fun X Y hX hY _ => by
      simp [Finset.subset_empty.1 hX, Finset.subset_empty.1 hY]⟩
  · by_cases hsmall : (F.card : ℝ) < 51200 * K ^ 2
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 hFempty
      have ha0 : a ≠ 0 := fun h => h0 (h ▸ hFL ha)
      refine ⟨{a}, Finset.singleton_subset_iff.2 ha, ?_, ?_⟩
      · simp only [Finset.card_singleton, Nat.cast_one]
        dsimp [c]
        rw [one_div_mul_eq_div, div_le_one (by positivity)]
        exact hsmall.le
      · intro X Y hX hY hsum
        rcases Finset.subset_singleton_iff.1 hX with rfl | rfl <;>
        rcases Finset.subset_singleton_iff.1 hY with rfl | rfl
        · rfl
        · simp at hsum; exact (ha0 hsum.symm).elim
        · simp at hsum; exact (ha0 hsum).elim
        · rfl
    · push Not at hsmall
      set N : ℕ := F.card
      have hpN32 : 32 ≤ p * (N : ℝ) := by
        dsimp [p]
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        linarith
      let BadSize : Finset (Finset ℤ) :=
        F.powerset.filter fun B => (B.card : ℝ) ≤ p * (N : ℝ) / 2
      let BadRel : Finset (Finset ℤ) :=
        F.powerset.filter fun B =>
          ∃ pn ∈ relPairs F, pn.1 ⊆ B ∧ pn.2 ⊆ B ∧
            p * (N : ℝ) / 4 ≤ ((pn.1.card + pn.2.card : ℕ) : ℝ)
      have hBadSize_le : (∑ B ∈ BadSize, bernW N p B) ≤ 1 / 8 := by
        have h1 : (p * (N : ℝ) / 2) ^ 2 * (∑ B ∈ BadSize, bernW N p B) ≤
            ∑ B ∈ F.powerset, bernW N p B * ((B.card : ℝ) - p * (N : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]
          calc
            (∑ B ∈ BadSize, (p * (N : ℝ) / 2) ^ 2 * bernW N p B)
                ≤ ∑ B ∈ BadSize, bernW N p B * ((B.card : ℝ) - p * (N : ℝ)) ^ 2 := by
                  refine Finset.sum_le_sum fun B hB => ?_
                  have hle : (B.card : ℝ) ≤ p * (N : ℝ) / 2 := (Finset.mem_filter.1 hB).2
                  have hsq : (p * (N : ℝ) / 2) ^ 2 ≤ ((B.card : ℝ) - p * (N : ℝ)) ^ 2 := by nlinarith
                  have hw : 0 ≤ bernW N p B := bernW_nonneg hp0.le hp1 B
                  nlinarith
            _ ≤ ∑ B ∈ F.powerset, bernW N p B * ((B.card : ℝ) - p * (N : ℝ)) ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun B _ _ => mul_nonneg (bernW_nonneg hp0.le hp1 B) (sq_nonneg _))
        rw [sum_bernW_var] at h1
        have hvar_le : p * (1 - p) * (N : ℝ) ≤ p * (N : ℝ) := by
          have : 0 ≤ p * (N : ℝ) := by linarith
          nlinarith
        have h2 : (p * (N : ℝ) / 2) ^ 2 * (∑ B ∈ BadSize, bernW N p B) ≤ p * (N : ℝ) :=
          h1.trans hvar_le
        nlinarith
      let LongRels : Finset (Finset ℤ × Finset ℤ) :=
        (relPairs F).filter fun pn => p * (N : ℝ) / 4 ≤ ((pn.1.card + pn.2.card : ℕ) : ℝ)
      have hBadRel_le : (∑ B ∈ BadRel, bernW N p B) ≤ 1 / 8 := by
        have h1 : (∑ B ∈ BadRel, bernW N p B) ≤
            ∑ B ∈ F.powerset,
              ∑ pn ∈ LongRels,
                if pn.1 ∪ pn.2 ⊆ B then bernW N p B else 0 := by
          calc
            (∑ B ∈ BadRel, bernW N p B)
                ≤ ∑ B ∈ BadRel, ∑ pn ∈ LongRels,
                    if pn.1 ∪ pn.2 ⊆ B then bernW N p B else 0 := by
                  refine Finset.sum_le_sum fun B hB => ?_
                  obtain ⟨pn, hpn_rel, h1B, h2B, hlen⟩ := (Finset.mem_filter.1 hB).2
                  have hpn_long : pn ∈ LongRels := Finset.mem_filter.2 ⟨hpn_rel, hlen⟩
                  have hunion : pn.1 ∪ pn.2 ⊆ B := Finset.union_subset h1B h2B
                  have hterm := Finset.single_le_sum (f := fun q : Finset ℤ × Finset ℤ =>
                      if q.1 ∪ q.2 ⊆ B then bernW N p B else 0)
                    (fun q _ => by split_ifs; exact bernW_nonneg hp0.le hp1 B; exact le_rfl)
                    hpn_long
                  simpa [hunion] using hterm
            _ ≤ ∑ B ∈ F.powerset, ∑ pn ∈ LongRels,
                    if pn.1 ∪ pn.2 ⊆ B then bernW N p B else 0 :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun B _ _ => Finset.sum_nonneg fun q _ => by
                      split_ifs; exact bernW_nonneg hp0.le hp1 B; exact le_rfl)
        rw [Finset.sum_comm] at h1
        have h2 : (∑ pn ∈ LongRels, ∑ B ∈ F.powerset,
            if pn.1 ∪ pn.2 ⊆ B then bernW N p B else 0) =
            ∑ pn ∈ LongRels, p ^ (pn.1.card + pn.2.card) := by
          refine Finset.sum_congr rfl fun pn hpn => ?_
          rw [← Finset.sum_filter]
          have hdisj_pn := Finset.mem_filter.1 (Finset.mem_filter.1 hpn).1
          have hsub1 := Finset.mem_powerset.1 (Finset.mem_product.1 (Finset.mem_filter.1 hdisj_pn.1).1).1
          have hsub2 := Finset.mem_powerset.1 (Finset.mem_product.1 (Finset.mem_filter.1 hdisj_pn.1).1).2
          have hdisj : Disjoint pn.1 pn.2 := (Finset.mem_filter.1 hdisj_pn.1).2
          rw [sum_bernW_superset F (pn.1 ∪ pn.2) (Finset.union_subset hsub1 hsub2) p,
            Finset.card_union_of_disjoint hdisj]
        rw [h2] at h1
        let m : ℕ := Nat.ceil (p * (N : ℝ) / 4)
        have hm8 : 8 ≤ m := by
          have h1 : ((8 : ℕ) : ℝ) ≤ p * (N : ℝ) / 4 := by norm_num; linarith
          have h2 : ((8 : ℕ) : ℝ) ≤ (m : ℝ) := h1.trans (Nat.le_ceil (p * (N : ℝ) / 4))
          exact Nat.cast_le.1 h2
        have hgroup : (∑ pn ∈ LongRels, p ^ (pn.1.card + pn.2.card)) ≤
            ∑ s ∈ Finset.Icc m N,
              (((relPairs F).filter fun pn => pn.1.card + pn.2.card = s).card : ℝ) * p ^ s := by
          have hfiber : (∑ pn ∈ LongRels, p ^ (pn.1.card + pn.2.card)) =
              ∑ s ∈ Finset.Icc m N,
                ∑ pn ∈ LongRels.filter (fun pn => pn.1.card + pn.2.card = s),
                  p ^ (pn.1.card + pn.2.card) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun pn : Finset ℤ × Finset ℤ => pn.1.card + pn.2.card)]
            intro pn hpn
            rw [Finset.mem_Icc]
            have hmem := Finset.mem_filter.1 hpn
            have hdisj_pn := Finset.mem_filter.1 (Finset.mem_filter.1 hmem.1).1
            have hsub1 := Finset.mem_powerset.1 (Finset.mem_product.1 hdisj_pn.1).1
            have hsub2 := Finset.mem_powerset.1 (Finset.mem_product.1 hdisj_pn.1).2
            have hcard_le : pn.1.card + pn.2.card ≤ N := by
              rw [← Finset.card_union_of_disjoint hdisj_pn.2]
              exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)
            exact ⟨Nat.ceil_le.2 hmem.2, hcard_le⟩
          rw [hfiber]
          refine Finset.sum_le_sum fun s _ => ?_
          have hsub : LongRels.filter (fun pn => pn.1.card + pn.2.card = s) ⊆
              (relPairs F).filter (fun pn => pn.1.card + pn.2.card = s) :=
            Finset.filter_subset_filter _ (Finset.filter_subset _ _)
          calc
            (∑ pn ∈ LongRels.filter (fun pn => pn.1.card + pn.2.card = s),
                p ^ (pn.1.card + pn.2.card))
                ≤ ∑ pn ∈ (relPairs F).filter (fun pn => pn.1.card + pn.2.card = s),
                    p ^ (pn.1.card + pn.2.card) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            _ = (((relPairs F).filter fun pn => pn.1.card + pn.2.card = s).card : ℝ) * p ^ s := by
                  rw [← nsmul_eq_mul, ← Finset.sum_const]
                  refine Finset.sum_congr rfl fun pn hpn => ?_
                  rw [(Finset.mem_filter.1 hpn).2]
        have hterm_geom : ∀ s ∈ Finset.Icc m N,
            (((relPairs F).filter fun pn => pn.1.card + pn.2.card = s).card : ℝ) * p ^ s ≤
              4 * (1 / 4 : ℝ) ^ s := by
          intro s hs
          have hs_lo : m ≤ s := (Finset.mem_Icc.1 hs).1
          have hs_hi : s ≤ N := (Finset.mem_Icc.1 hs).2
          have hs1 : 1 ≤ s := by omega
          have hrc := rel_count_bound L K hK hInterp F hFL s hs1 hs_hi
          have hs_real : p * (N : ℝ) / 4 ≤ (s : ℝ) :=
            (Nat.le_ceil (p * (N : ℝ) / 4)).trans (Nat.cast_le.2 hs_lo)
          have hbase : 5 * K * Real.sqrt ((N : ℝ) / (s : ℝ)) * p ≤ 1 / 4 := by
            have hNs : (N : ℝ) / (s : ℝ) ≤ 4 / p := by
              rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) hp0]
              linarith
            have hsq : Real.sqrt ((N : ℝ) / (s : ℝ)) ≤ Real.sqrt (4 / p) := Real.sqrt_le_sqrt hNs
            have hsqrt4p : Real.sqrt (4 / p) = 80 * K := by
              dsimp [p]
              have : 4 / (1 / (1600 * K ^ 2)) = (80 * K) ^ 2 := by field_simp [hKpos.ne']; ring
              rw [this, Real.sqrt_sq (by linarith)]
            calc
              5 * K * Real.sqrt ((N : ℝ) / (s : ℝ)) * p
                  ≤ 5 * K * (80 * K) * p := by
                    rw [← hsqrt4p]
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hsq (by positivity)) hp0.le
              _ = 1 / 4 := by
                    dsimp [p]; field_simp [hKpos.ne']; ring
          calc
            (((relPairs F).filter fun pn => pn.1.card + pn.2.card = s).card : ℝ) * p ^ s
                ≤ (4 * (5 * K * Real.sqrt ((N : ℝ) / (s : ℝ))) ^ s) * p ^ s :=
                  mul_le_mul_of_nonneg_right hrc (by positivity)
            _ = 4 * (5 * K * Real.sqrt ((N : ℝ) / (s : ℝ)) * p) ^ s := by
                  rw [mul_assoc, ← mul_pow]
            _ ≤ 4 * (1 / 4 : ℝ) ^ s :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase s) (by norm_num)
        have hgeom : (∑ s ∈ Finset.Icc m N, (4 : ℝ) * (1 / 4 : ℝ) ^ s) ≤ 1 / 8 := by
          rw [← Finset.mul_sum]
          have hsum_le : (∑ s ∈ Finset.Icc m N, (1 / 4 : ℝ) ^ s) ≤ (1 / 4 : ℝ) ^ m * (4 / 3) := by
            by_cases hmn : m ≤ N
            · have hshift : (∑ s ∈ Finset.Icc m N, (1 / 4 : ℝ) ^ s) =
                  (1 / 4 : ℝ) ^ m * ∑ j ∈ Finset.range (N - m + 1), (1 / 4 : ℝ) ^ j := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun s _ => s - m) ?_ ?_ ?_ ?_
                · intro s hs
                  rw [Finset.mem_Icc] at hs
                  rw [Finset.mem_range]; omega
                · intro s₁ hs₁ s₂ hs₂ h
                  rw [Finset.mem_Icc] at hs₁ hs₂; omega
                · intro j hj
                  rw [Finset.mem_range] at hj
                  exact ⟨m + j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
                · intro s hs
                  rw [Finset.mem_Icc] at hs
                  rw [← pow_add, Nat.add_sub_cancel' hs.1]
              rw [hshift]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
              have hnn : 0 ≤ (1 / 4 : ℝ) ^ (N - m + 1) := by positivity
              have hrew : ((1 / 4 : ℝ) ^ (N - m + 1) - 1) / (1 / 4 - 1) =
                  (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (N - m + 1)) := by ring
              linarith
            · have hemp : Finset.Icc m N = ∅ := Finset.Icc_eq_empty hmn
              rw [hemp, Finset.sum_empty]
              positivity
          have hpow8 : (1 / 4 : ℝ) ^ m ≤ (1 / 4 : ℝ) ^ 8 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hm8
          calc
            4 * (∑ s ∈ Finset.Icc m N, (1 / 4 : ℝ) ^ s)
                ≤ 4 * ((1 / 4 : ℝ) ^ m * (4 / 3)) :=
                  mul_le_mul_of_nonneg_left hsum_le (by norm_num)
            _ ≤ 4 * ((1 / 4 : ℝ) ^ 8 * (4 / 3)) := by nlinarith
            _ ≤ 1 / 8 := by norm_num
        exact h1.trans (hgroup.trans ((Finset.sum_le_sum hterm_geom).trans hgeom))
      have hexistsB : ∃ B ∈ F.powerset, B ∉ BadSize ∧ B ∉ BadRel :=
        exists_good_of_two_bad F.powerset BadSize BadRel (bernW N p)
          (bernW_nonneg hp0.le hp1) (sum_bernW F p) hBadSize_le hBadRel_le
      obtain ⟨B, hBF_pow, hBsize, hBrel⟩ := hexistsB
      have hBF : B ⊆ F := Finset.mem_powerset.1 hBF_pow
      have hBcard : p * (N : ℝ) / 2 < (B.card : ℝ) := by
        by_contra hle
        push Not at hle
        exact hBsize (Finset.mem_filter.2 ⟨hBF_pow, hle⟩)
      have hB_no_long : ∀ pn ∈ relPairs B,
          ((pn.1.card + pn.2.card : ℕ) : ℝ) < p * (N : ℝ) / 4 := by
        intro pn hpn
        by_contra hge
        push Not at hge
        have hpn_disj := Finset.mem_filter.1 (Finset.mem_filter.1 hpn).1
        have h1B : pn.1 ⊆ B := Finset.mem_powerset.1 (Finset.mem_product.1 hpn_disj.1).1
        have h2B : pn.2 ⊆ B := Finset.mem_powerset.1 (Finset.mem_product.1 hpn_disj.1).2
        have hpnF : pn ∈ relPairs F := by
          refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2
            ⟨Finset.mem_powerset.2 (h1B.trans hBF), Finset.mem_powerset.2 (h2B.trans hBF)⟩,
            hpn_disj.2⟩, (Finset.mem_filter.1 hpn).2⟩
        exact hBrel (Finset.mem_filter.2 ⟨hBF_pow, ⟨pn, hpnF, h1B, h2B, hge⟩⟩)
      have hRelB_ne : (relPairs B).Nonempty :=
        ⟨(∅, ∅), by simp [relPairs, disjPairs]⟩
      obtain ⟨pnStar, hpnStar_mem, hpnStar_max⟩ :=
        Finset.exists_max_image (relPairs B) (fun pn => pn.1.card + pn.2.card) hRelB_ne
      have hstar_disj := Finset.mem_filter.1 (Finset.mem_filter.1 hpnStar_mem).1
      have hPstar_sub : pnStar.1 ⊆ B :=
        Finset.mem_powerset.1 (Finset.mem_product.1 hstar_disj.1).1
      have hNstar_sub : pnStar.2 ⊆ B :=
        Finset.mem_powerset.1 (Finset.mem_product.1 hstar_disj.1).2
      have hstar_eq : pnStar.1.sum id = pnStar.2.sum id := (Finset.mem_filter.1 hpnStar_mem).2
      set D : Finset ℤ := B \ (pnStar.1 ∪ pnStar.2)
      refine ⟨D, Finset.sdiff_subset.trans hBF, ?_, ?_⟩
      · have hU_sub : pnStar.1 ∪ pnStar.2 ⊆ B := Finset.union_subset hPstar_sub hNstar_sub
        have hDcard : D.card = B.card - (pnStar.1.card + pnStar.2.card) := by
          rw [Finset.card_sdiff_of_subset hU_sub, Finset.card_union_of_disjoint hstar_disj.2]
        have hle_B : pnStar.1.card + pnStar.2.card ≤ B.card := by
          rw [← Finset.card_union_of_disjoint hstar_disj.2]
          exact Finset.card_le_card hU_sub
        have hstar_lt := hB_no_long pnStar hpnStar_mem
        have hD_cast : (D.card : ℝ) = (B.card : ℝ) - ((pnStar.1.card + pnStar.2.card : ℕ) : ℝ) := by
          rw [hDcard, Nat.cast_sub hle_B]
        have hc_le : c * (N : ℝ) ≤ p * (N : ℝ) / 4 := by
          dsimp [c, p]
          have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
          have hK2 : (0 : ℝ) < K ^ 2 := by positivity
          rw [one_div_mul_eq_div, one_div_mul_eq_div, div_div]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      · intro X Y hXD hYD hsum
        set X' := X \ Y
        set Y' := Y \ X
        have hX'Y'_disj : Disjoint X' Y' :=
          Finset.disjoint_left.2 fun a h1 h2 => (Finset.mem_sdiff.1 h1).2 (Finset.mem_sdiff.1 h2).1
        have hX'D : X' ⊆ D := Finset.sdiff_subset.trans hXD
        have hY'D : Y' ⊆ D := Finset.sdiff_subset.trans hYD
        have hX'_sum : X'.sum id = Y'.sum id := by
          have hXsplit : (∑ x ∈ X \ Y, x) + (∑ x ∈ X ∩ Y, x) = ∑ x ∈ X, x := by
            rw [← Finset.sum_union (Finset.disjoint_sdiff_inter X Y), Finset.sdiff_union_inter]
          have hYsplit : (∑ y ∈ Y \ X, y) + (∑ y ∈ Y ∩ X, y) = ∑ y ∈ Y, y := by
            rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Y X), Finset.sdiff_union_inter]
          rw [Finset.inter_comm] at hYsplit
          change (∑ x ∈ X, x) = (∑ y ∈ Y, y) at hsum
          simp only [X', Y', id_eq]
          linarith
        let Pnew := pnStar.1 ∪ X'
        let Nnew := pnStar.2 ∪ Y'
        have hD_disj_P : Disjoint D pnStar.1 :=
          Finset.disjoint_of_subset_right Finset.subset_union_left Finset.sdiff_disjoint
        have hD_disj_N : Disjoint D pnStar.2 :=
          Finset.disjoint_of_subset_right Finset.subset_union_right Finset.sdiff_disjoint
        have hPstar_X' : Disjoint pnStar.1 X' := (hD_disj_P.mono_left hX'D).symm
        have hPstar_Y' : Disjoint pnStar.1 Y' := (hD_disj_P.mono_left hY'D).symm
        have hNstar_X' : Disjoint pnStar.2 X' := (hD_disj_N.mono_left hX'D).symm
        have hNstar_Y' : Disjoint pnStar.2 Y' := (hD_disj_N.mono_left hY'D).symm
        have hnew_disj : Disjoint Pnew Nnew := by
          rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨hstar_disj.2, hPstar_Y'⟩, ⟨hNstar_X'.symm, hX'Y'_disj⟩⟩
        have hnew_sum : Pnew.sum id = Nnew.sum id := by
          rw [Finset.sum_union hPstar_X', Finset.sum_union hNstar_Y', hstar_eq, hX'_sum]
        have hnew_mem : (Pnew, Nnew) ∈ relPairs B := by
          refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2
            ⟨Finset.mem_powerset.2 (Finset.union_subset hPstar_sub (hX'D.trans Finset.sdiff_subset)),
             Finset.mem_powerset.2 (Finset.union_subset hNstar_sub (hY'D.trans Finset.sdiff_subset))⟩,
            hnew_disj⟩, hnew_sum⟩
        have hle : Pnew.card + Nnew.card ≤ pnStar.1.card + pnStar.2.card :=
          hpnStar_max (Pnew, Nnew) hnew_mem
        have hcard_new : Pnew.card + Nnew.card =
            pnStar.1.card + pnStar.2.card + X'.card + Y'.card := by
          rw [Finset.card_union_of_disjoint hPstar_X', Finset.card_union_of_disjoint hNstar_Y']
          omega
        have hX'0 : X'.card = 0 := by omega
        have hY'0 : Y'.card = 0 := by omega
        have hXY : X ⊆ Y := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hX'0)
        have hYX : Y ⊆ X := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hY'0)
        exact Finset.Subset.antisymm hXY hYX

/-! ### Section 6: Gluing positive and negative parts via `Conjectures.Erdos.P774` -/

private def dissNat (A : Set ℕ) : Prop :=
  ∀ X Y : Finset ℕ, (X : Set ℕ) ⊆ A → (Y : Set ℕ) ⊆ A → X.sum id = Y.sum id → X = Y

private def dissInt (A : Set ℤ) : Prop :=
  ∀ S T : Finset ℤ, (S : Set ℤ) ⊆ A → (T : Set ℤ) ⊆ A → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T

private lemma cover_nat_set (A : Set ℕ) (h0 : (0 : ℕ) ∉ A)
    (hprop : ∃ c : ℝ, 0 < c ∧ ∀ B : Finset ℕ, (B : Set ℕ) ⊆ A →
      ∃ S ⊆ B, c * (B.card : ℝ) ≤ (S.card : ℝ) ∧ dissNat (S : Set ℕ)) :
    ∃ T : Finset (Set ℕ), (∀ B ∈ T, dissNat B) ∧ A = ⋃₀ (T : Set (Set ℕ)) := by
  classical
  by_cases hfin : A.Finite
  · refine ⟨hfin.toFinset.image (fun a : ℕ => ({a} : Set ℕ)), ?_, ?_⟩
    · intro B hB
      rcases Finset.mem_image.1 hB with ⟨a, ha, rfl⟩
      have ha0 : a ≠ 0 := fun h => h0 (h ▸ hfin.mem_toFinset.1 ha)
      intro X Y hX hY hsum
      have hX' : X ⊆ {a} := by
        intro x hx; exact Finset.mem_singleton.2 (Set.mem_singleton_iff.1 (hX hx))
      have hY' : Y ⊆ {a} := by
        intro y hy; exact Finset.mem_singleton.2 (Set.mem_singleton_iff.1 (hY hy))
      rcases Finset.subset_singleton_iff.1 hX' with rfl | rfl <;>
      rcases Finset.subset_singleton_iff.1 hY' with rfl | rfl
      · rfl
      · simp at hsum; exact (ha0 hsum.symm).elim
      · simp at hsum; exact (ha0 hsum).elim
      · rfl
    · ext a
      simp only [Set.mem_sUnion, Finset.mem_coe, Finset.mem_image]
      constructor
      · intro ha
        exact ⟨{a}, ⟨a, hfin.mem_toFinset.2 ha, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        exact hfin.mem_toFinset.1 hb
  · exact Conjectures.Erdos.P774 A hfin hprop

private lemma dissInt_image_nat (B : Set ℕ) (hB : dissNat B) :
    dissInt ((fun n : ℕ => (n : ℤ)) '' B) := by
  classical
  intro S T hS hT hsum
  let Sn : Finset ℕ := S.image Int.natAbs
  let Tn : Finset ℕ := T.image Int.natAbs
  have hS_img : Sn.image (fun n : ℕ => (n : ℤ)) = S := by
    ext z
    simp only [Sn, Finset.mem_image]
    constructor
    · rintro ⟨n, ⟨w, hw, rfl⟩, rfl⟩
      rcases hS hw with ⟨m, _, rfl⟩
      simpa using hw
    · intro hz
      rcases hS hz with ⟨m, _, rfl⟩
      exact ⟨m, ⟨(m : ℤ), hz, by simp⟩, rfl⟩
  have hT_img : Tn.image (fun n : ℕ => (n : ℤ)) = T := by
    ext z
    simp only [Tn, Finset.mem_image]
    constructor
    · rintro ⟨n, ⟨w, hw, rfl⟩, rfl⟩
      rcases hT hw with ⟨m, _, rfl⟩
      simpa using hw
    · intro hz
      rcases hT hz with ⟨m, _, rfl⟩
      exact ⟨m, ⟨(m : ℤ), hz, by simp⟩, rfl⟩
  have hSnB : (Sn : Set ℕ) ⊆ B := by
    intro n hn
    rcases Finset.mem_image.1 hn with ⟨w, hw, rfl⟩
    rcases hS hw with ⟨m, hmB, rfl⟩
    simpa using hmB
  have hTnB : (Tn : Set ℕ) ⊆ B := by
    intro n hn
    rcases Finset.mem_image.1 hn with ⟨w, hw, rfl⟩
    rcases hT hw with ⟨m, hmB, rfl⟩
    simpa using hmB
  have hnat_sum : Sn.sum id = Tn.sum id := by
    have h1 : (∑ x ∈ S, x) = ((Sn.sum id : ℕ) : ℤ) := by
      rw [← hS_img, Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h)]
      simp
    have h2 : (∑ x ∈ T, x) = ((Tn.sum id : ℕ) : ℤ) := by
      rw [← hT_img, Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h)]
      simp
    have hcast : ((Sn.sum id : ℕ) : ℤ) = ((Tn.sum id : ℕ) : ℤ) := by linarith
    exact Nat.cast_injective hcast
  have hSnTn := hB Sn Tn hSnB hTnB hnat_sum
  rw [← hS_img, ← hT_img, hSnTn]

private lemma dissInt_image_neg_nat (B : Set ℕ) (hB : dissNat B) :
    dissInt ((fun n : ℕ => -(n : ℤ)) '' B) := by
  classical
  intro S T hS hT hsum
  let Sn : Finset ℕ := S.image Int.natAbs
  let Tn : Finset ℕ := T.image Int.natAbs
  have hS_img : Sn.image (fun n : ℕ => -(n : ℤ)) = S := by
    ext z
    simp only [Sn, Finset.mem_image]
    constructor
    · rintro ⟨n, ⟨w, hw, rfl⟩, rfl⟩
      rcases hS hw with ⟨m, _, rfl⟩
      simpa using hw
    · intro hz
      rcases hS hz with ⟨m, _, rfl⟩
      exact ⟨m, ⟨-(m : ℤ), hz, by simp⟩, rfl⟩
  have hT_img : Tn.image (fun n : ℕ => -(n : ℤ)) = T := by
    ext z
    simp only [Tn, Finset.mem_image]
    constructor
    · rintro ⟨n, ⟨w, hw, rfl⟩, rfl⟩
      rcases hT hw with ⟨m, _, rfl⟩
      simpa using hw
    · intro hz
      rcases hT hz with ⟨m, _, rfl⟩
      exact ⟨m, ⟨-(m : ℤ), hz, by simp⟩, rfl⟩
  have hSnB : (Sn : Set ℕ) ⊆ B := by
    intro n hn
    rcases Finset.mem_image.1 hn with ⟨w, hw, rfl⟩
    rcases hS hw with ⟨m, hmB, rfl⟩
    simpa using hmB
  have hTnB : (Tn : Set ℕ) ⊆ B := by
    intro n hn
    rcases Finset.mem_image.1 hn with ⟨w, hw, rfl⟩
    rcases hT hw with ⟨m, hmB, rfl⟩
    simpa using hmB
  have hnat_sum : Sn.sum id = Tn.sum id := by
    have hinj : Function.Injective (fun n : ℕ => -(n : ℤ)) := fun a b h =>
      Nat.cast_injective (neg_injective h)
    have h1 : (∑ x ∈ S, x) = -((Sn.sum id : ℕ) : ℤ) := by
      rw [← hS_img, Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.sum_neg_distrib]
      simp
    have h2 : (∑ x ∈ T, x) = -((Tn.sum id : ℕ) : ℤ) := by
      rw [← hT_img, Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.sum_neg_distrib]
      simp
    have hcast : ((Sn.sum id : ℕ) : ℤ) = ((Tn.sum id : ℕ) : ℤ) := by linarith
    exact Nat.cast_injective hcast
  have hSnTn := hB Sn Tn hSnB hTnB hnat_sum
  rw [← hS_img, ← hT_img, hSnTn]

end Conjectures.BenGreen.SidonIndependentProof

open Conjectures.BenGreen.SidonIndependentProof in
theorem Conjectures.BenGreen.SidonIndependent : (by
  classical
  exact
    let A := fun L : Set ℤ => {g : L → ℂ | ∃ f : AddCircle (1 : ℝ) → ℂ, MeasureTheory.Integrable f AddCircle.haarAddCircle ∧ ∀ l : L, g l = fourierCoeff f (l : ℤ)}
    let D := fun L : Set ℤ => A L = {g : L → ℂ | Filter.Tendsto g Filter.cofinite (nhds 0)}
    ∀ L : Set ℤ, 0 ∉ L → D L → ∃ (n : ℕ) (B : Fin n → Set ℤ), (∀ i, ∀ S T : Finset ℤ, (S : Set ℤ) ⊆ B i → (T : Set ℤ) ⊆ B i → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S=T) ∧ L = ⋃ i, B i) := by
  classical
  dsimp only
  intro L h0 hD
  obtain ⟨K, hK, hInterp⟩ := exists_sidon_interpolant L hD
  obtain ⟨c, hc, hpropInt⟩ := exists_large_dissociated_of_sidon L h0 K hK hInterp
  let Lpos : Set ℕ := {n : ℕ | (n : ℤ) ∈ L}
  let Lneg : Set ℕ := {n : ℕ | -(n : ℤ) ∈ L}
  have h0_pos : (0 : ℕ) ∉ Lpos := by simpa [Lpos] using h0
  have h0_neg : (0 : ℕ) ∉ Lneg := by simpa [Lneg] using h0
  have hprop_pos : ∃ c' : ℝ, 0 < c' ∧ ∀ B : Finset ℕ, (B : Set ℕ) ⊆ Lpos →
      ∃ S ⊆ B, c' * (B.card : ℝ) ≤ (S.card : ℝ) ∧ dissNat (S : Set ℕ) := by
    refine ⟨c, hc, fun B hB => ?_⟩
    let Bz : Finset ℤ := B.image (fun n : ℕ => (n : ℤ))
    have hBzL : (Bz : Set ℤ) ⊆ L := by
      intro z hz
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hz) with ⟨n, hn, rfl⟩
      exact hB hn
    obtain ⟨Dz, hDzB, hDzCard, hDzDiss⟩ := hpropInt Bz hBzL
    let S : Finset ℕ := B.filter fun n => (n : ℤ) ∈ Dz
    have hS_img : S.image (fun n : ℕ => (n : ℤ)) = Dz := by
      ext z
      simp only [S, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨n, ⟨_, hnDz⟩, rfl⟩; exact hnDz
      · intro hz
        rcases Finset.mem_image.1 (hDzB hz) with ⟨n, hnB, rfl⟩
        exact ⟨n, ⟨hnB, hz⟩, rfl⟩
    have hBcard : Bz.card = B.card :=
      Finset.card_image_of_injective B Nat.cast_injective
    have hScard : S.card = Dz.card := by
      rw [← hS_img, Finset.card_image_of_injective S Nat.cast_injective]
    refine ⟨S, Finset.filter_subset _ _, ?_, ?_⟩
    · rw [hScard, ← hBcard]; exact hDzCard
    · intro X Y hXS hYS hsum
      let Xz : Finset ℤ := X.image (fun n : ℕ => (n : ℤ))
      let Yz : Finset ℤ := Y.image (fun n : ℕ => (n : ℤ))
      have hXzD : Xz ⊆ Dz := by
        intro z hz
        rcases Finset.mem_image.1 hz with ⟨n, hnX, rfl⟩
        exact (Finset.mem_filter.1 (hXS hnX)).2
      have hYzD : Yz ⊆ Dz := by
        intro z hz
        rcases Finset.mem_image.1 hz with ⟨n, hnY, rfl⟩
        exact (Finset.mem_filter.1 (hYS hnY)).2
      have hsumz : (∑ x ∈ Xz, x) = (∑ y ∈ Yz, y) := by
        rw [Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h),
          Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h)]
        rw [← Nat.cast_sum, ← Nat.cast_sum]
        exact congrArg (Nat.cast : ℕ → ℤ) hsum
      have hXYz := hDzDiss Xz Yz hXzD hYzD hsumz
      ext n
      have hiff : (n : ℤ) ∈ Xz ↔ (n : ℤ) ∈ Yz := by rw [hXYz]
      simpa [Xz, Yz, Nat.cast_injective.eq_iff] using hiff
  have hprop_neg : ∃ c' : ℝ, 0 < c' ∧ ∀ B : Finset ℕ, (B : Set ℕ) ⊆ Lneg →
      ∃ S ⊆ B, c' * (B.card : ℝ) ≤ (S.card : ℝ) ∧ dissNat (S : Set ℕ) := by
    refine ⟨c, hc, fun B hB => ?_⟩
    have hinj : Function.Injective (fun n : ℕ => -(n : ℤ)) := fun a b h =>
      Nat.cast_injective (neg_injective h)
    let Bz : Finset ℤ := B.image (fun n : ℕ => -(n : ℤ))
    have hBzL : (Bz : Set ℤ) ⊆ L := by
      intro z hz
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hz) with ⟨n, hn, rfl⟩
      exact hB hn
    obtain ⟨Dz, hDzB, hDzCard, hDzDiss⟩ := hpropInt Bz hBzL
    let S : Finset ℕ := B.filter fun n => -(n : ℤ) ∈ Dz
    have hS_img : S.image (fun n : ℕ => -(n : ℤ)) = Dz := by
      ext z
      simp only [S, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨n, ⟨_, hnDz⟩, rfl⟩; exact hnDz
      · intro hz
        rcases Finset.mem_image.1 (hDzB hz) with ⟨n, hnB, rfl⟩
        exact ⟨n, ⟨hnB, hz⟩, rfl⟩
    have hBcard : Bz.card = B.card := Finset.card_image_of_injective B hinj
    have hScard : S.card = Dz.card := by
      rw [← hS_img, Finset.card_image_of_injective S hinj]
    refine ⟨S, Finset.filter_subset _ _, ?_, ?_⟩
    · rw [hScard, ← hBcard]; exact hDzCard
    · intro X Y hXS hYS hsum
      let Xz : Finset ℤ := X.image (fun n : ℕ => -(n : ℤ))
      let Yz : Finset ℤ := Y.image (fun n : ℕ => -(n : ℤ))
      have hXzD : Xz ⊆ Dz := by
        intro z hz
        rcases Finset.mem_image.1 hz with ⟨n, hnX, rfl⟩
        exact (Finset.mem_filter.1 (hXS hnX)).2
      have hYzD : Yz ⊆ Dz := by
        intro z hz
        rcases Finset.mem_image.1 hz with ⟨n, hnY, rfl⟩
        exact (Finset.mem_filter.1 (hYS hnY)).2
      have hsumz : (∑ x ∈ Xz, x) = (∑ y ∈ Yz, y) := by
        rw [Finset.sum_image (fun _ _ _ _ h => hinj h),
          Finset.sum_image (fun _ _ _ _ h => hinj h),
          Finset.sum_neg_distrib, Finset.sum_neg_distrib]
        congr 1
        rw [← Nat.cast_sum, ← Nat.cast_sum]
        exact congrArg (Nat.cast : ℕ → ℤ) hsum
      have hXYz := hDzDiss Xz Yz hXzD hYzD hsumz
      ext n
      have hiff : -(n : ℤ) ∈ Xz ↔ -(n : ℤ) ∈ Yz := by rw [hXYz]
      simpa [Xz, Yz, hinj.eq_iff] using hiff
  obtain ⟨Tpos, hTpos_diss, hTpos_eq⟩ := cover_nat_set Lpos h0_pos hprop_pos
  obtain ⟨Tneg, hTneg_diss, hTneg_eq⟩ := cover_nat_set Lneg h0_neg hprop_neg
  let T : Finset (Set ℤ) :=
    Tpos.image (fun B => (fun n : ℕ => (n : ℤ)) '' B) ∪
    Tneg.image (fun B => (fun n : ℕ => -(n : ℤ)) '' B)
  refine ⟨T.card, fun i => (T.equivFin.symm i : Set ℤ), ?_, ?_⟩
  · intro i
    dsimp only
    have hi : (T.equivFin.symm i : Set ℤ) ∈ T := (T.equivFin.symm i).2
    rcases Finset.mem_union.1 hi with h1 | h2
    · rcases Finset.mem_image.1 h1 with ⟨B, hB, heq⟩
      rw [← heq]
      exact dissInt_image_nat B (hTpos_diss B hB)
    · rcases Finset.mem_image.1 h2 with ⟨B, hB, heq⟩
      rw [← heq]
      exact dissInt_image_neg_nat B (hTneg_diss B hB)
  · ext z
    simp only [Set.mem_iUnion]
    constructor
    · intro hzL
      rcases lt_trichotomy z 0 with hlt | rfl | hgt
      · have hz_eq : -((z.natAbs : ℕ) : ℤ) = z := by omega
        have hmem : z.natAbs ∈ Lneg := by
          change -((z.natAbs : ℕ) : ℤ) ∈ L
          rwa [hz_eq]
        rw [hTneg_eq] at hmem
        rcases Set.mem_sUnion.1 hmem with ⟨B, hB, hnB⟩
        have hBm : ((fun n : ℕ => -(n : ℤ)) '' B) ∈ T :=
          Finset.mem_union_right _ (Finset.mem_image.2 ⟨B, Finset.mem_coe.1 hB, rfl⟩)
        refine ⟨T.equivFin ⟨_, hBm⟩, ?_⟩
        simp only [Equiv.symm_apply_apply]
        exact ⟨z.natAbs, hnB, hz_eq⟩
      · exact (h0 hzL).elim
      · have hmem : z.natAbs ∈ Lpos := by
          change ((z.natAbs : ℕ) : ℤ) ∈ L
          have hz_eq : ((z.natAbs : ℕ) : ℤ) = z := Int.natAbs_of_nonneg hgt.le
          rwa [hz_eq]
        rw [hTpos_eq] at hmem
        rcases Set.mem_sUnion.1 hmem with ⟨B, hB, hnB⟩
        have hBm : ((fun n : ℕ => (n : ℤ)) '' B) ∈ T :=
          Finset.mem_union_left _ (Finset.mem_image.2 ⟨B, Finset.mem_coe.1 hB, rfl⟩)
        refine ⟨T.equivFin ⟨_, hBm⟩, ?_⟩
        simp only [Equiv.symm_apply_apply]
        exact ⟨z.natAbs, hnB, Int.natAbs_of_nonneg hgt.le⟩
    · rintro ⟨i, hzi⟩
      have hi : (T.equivFin.symm i : Set ℤ) ∈ T := (T.equivFin.symm i).2
      rcases Finset.mem_union.1 hi with h1 | h2
      · rcases Finset.mem_image.1 h1 with ⟨B, hB, heq⟩
        rw [← heq] at hzi
        rcases hzi with ⟨n, hnB, rfl⟩
        have hnLpos : n ∈ Lpos := by
          rw [hTpos_eq]
          exact Set.mem_sUnion.2 ⟨B, Finset.mem_coe.2 hB, hnB⟩
        exact hnLpos
      · rcases Finset.mem_image.1 h2 with ⟨B, hB, heq⟩
        rw [← heq] at hzi
        rcases hzi with ⟨n, hnB, rfl⟩
        have hnLneg : n ∈ Lneg := by
          rw [hTneg_eq]
          exact Set.mem_sUnion.2 ⟨B, Finset.mem_coe.2 hB, hnB⟩
        exact hnLneg
