import Mathlib

/-!
Elementary facts about `W I r = inf_{det γ = 1} ∏_k I(γ_k)^r` for a homogeneous quasi-norm `I`.
-/

open Filter Topology
open scoped ENNReal

namespace ArakDeg

noncomputable section

/-- the wedge functional -/
def W {n : ℕ} (I : (Fin n → ℂ) → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, I (γ k) ^ r

theorem W_const_mul {n : ℕ} (I : (Fin n → ℂ) → ℝ≥0∞) (r : ℝ) (hr : 0 ≤ r) (a : ℝ≥0∞)
    (ha0 : a ≠ 0) (hat : a ≠ ⊤) :
    W (fun c => a * I c) r = (a ^ r) ^ n * W I r := by
  have h1 : a ^ r ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 ha0) hat).ne'
  have h2 : a ^ r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr hat
  have h0 : (a ^ r) ^ n ≠ 0 := pow_ne_zero _ h1
  have h0' : (a ^ r) ^ n ≠ ⊤ := ENNReal.pow_ne_top h2
  unfold W
  rw [ENNReal.mul_iInf_of_ne h0 h0']
  congr 1
  funext γ
  rw [ENNReal.mul_iInf_of_ne h0 h0']
  congr 1
  funext _
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hr, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem mul_vecMul_row {n : ℕ} (γ A : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    (γ * A) k = Matrix.vecMul (γ k) A := by
  ext j; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem W_vecMul {n : ℕ} (I : (Fin n → ℂ) → ℝ≥0∞) (r : ℝ)
    (hom : ∀ (l : ℂ) (c : Fin n → ℂ), I (l • c) ^ r = ‖l‖ₑ * I c ^ r)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.det ≠ 0) :
    W (fun c => I (Matrix.vecMul c A)) r = ‖A.det‖ₑ * W I r := by
  cases n with
  | zero =>
    have : A.det = 1 := Matrix.det_isEmpty
    rw [this, eNorm_one, one_mul]
    unfold W
    congr 1
  | succ n =>
    set d := A.det with hd
    have hdu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
    have hd0 : ‖d‖ₑ ≠ 0 := by simpa using hA
    have hdt : ‖d‖ₑ ≠ ⊤ := eNorm_ne_top
    have hprod : ∀ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (v : Fin (n + 1) → ℂ),
        ∏ k, I (M.updateRow 0 v k) ^ r = I v ^ r * ∏ k : Fin n, I (M k.succ) ^ r := by
      intro M v
      rw [Fin.prod_univ_succ, Matrix.updateRow_self]
      congr 1
    apply le_antisymm
    · -- upper bound
      unfold W
      rw [ENNReal.mul_iInf_of_ne hd0 hdt]
      refine le_iInf fun δ => ?_
      rw [ENNReal.mul_iInf_of_ne hd0 hdt]
      refine le_iInf fun hδ => ?_
      set δ' := δ.updateRow 0 (d • δ 0)
      have hδ' : δ'.det = d := by
        simp only [δ', Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, hδ, mul_one]
      refine iInf_le_of_le (δ' * A⁻¹) (iInf_le_of_le ?_ ?_)
      · rw [Matrix.det_mul, hδ', Matrix.det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hA]
      · have hrow : ∀ k, Matrix.vecMul ((δ' * A⁻¹) k) A = δ' k := by
          intro k
          rw [← mul_vecMul_row, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdu, Matrix.mul_one]
        simp only [hrow]
        rw [hprod δ (d • δ 0), hom, Fin.prod_univ_succ, mul_assoc]
    · -- lower bound
      unfold W
      refine le_iInf fun γ => le_iInf fun hγ => ?_
      set M := γ * A
      set δ := M.updateRow 0 (d⁻¹ • M 0)
      have hδ : δ.det = 1 := by
        simp only [δ, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, M, Matrix.det_mul, hγ,
          one_mul]
        exact inv_mul_cancel₀ hA
      have key : ∏ k, I (Matrix.vecMul (γ k) A) ^ r = ‖d‖ₑ * ∏ k, I (δ k) ^ r := by
        have e1 : ∀ k, Matrix.vecMul (γ k) A = M k := fun k => (mul_vecMul_row γ A k).symm
        simp only [e1]
        rw [hprod M (d⁻¹ • M 0), hom, Fin.prod_univ_succ, ← mul_assoc, ← mul_assoc, ← eNorm_mul,
          mul_inv_cancel₀ hA, eNorm_one, one_mul]
      rw [key]
      gcongr
      exact iInf_le_of_le δ (iInf_le_of_le hδ le_rfl)

theorem prod_row_norm_ge {n : ℕ} (γ : Matrix (Fin n) (Fin n) ℂ) (hγ : γ.det = 1) :
    ENNReal.ofReal (1 / (n.factorial : ℝ)) ≤ ∏ k, ‖γ k‖ₑ := by
  have hne : ∀ k, γ k ≠ 0 := by
    intro k hk
    have := Matrix.det_eq_zero_of_row_eq_zero k (fun j => congrFun hk j)
    rw [hγ] at this; exact one_ne_zero this
  have hN : ∀ k, 0 < ‖γ k‖ := fun k => norm_pos_iff.2 (hne k)
  set B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => ((‖γ i‖ : ℂ))⁻¹ * γ i j
  have hB : B.det = (∏ i, ((‖γ i‖ : ℂ))⁻¹) * γ.det := by
    simpa [B] using Matrix.det_mul_column (fun i => ((‖γ i‖ : ℂ))⁻¹) γ
  have hle : ∀ i j, NormedField.toAbsoluteValue ℂ (B i j) ≤ 1 := by
    intro i j
    show ‖B i j‖ ≤ 1
    simp only [B, Matrix.of_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hN i)]
    rw [inv_mul_le_iff₀ (hN i)]
    simpa using norm_le_pi_norm (γ i) j
  have := Matrix.det_le hle
  simp only [one_pow, nsmul_eq_mul, mul_one, Fintype.card_fin] at this
  change ‖B.det‖ ≤ _ at this
  rw [hB, hγ, mul_one, norm_prod] at this
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hN _)] at this
  rw [Finset.prod_inv_distrib] at this
  have hP : 0 < ∏ k, ‖γ k‖ := Finset.prod_pos fun k _ => hN k
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h2 : 1 / (n.factorial : ℝ) ≤ ∏ k, ‖γ k‖ := by
    rw [div_le_iff₀ hfac]
    rw [inv_le_iff_one_le_mul₀ hP] at this
    linarith [mul_comm (∏ k, ‖γ k‖) (n.factorial : ℝ)]
  calc ENNReal.ofReal (1 / (n.factorial : ℝ)) ≤ ENNReal.ofReal (∏ k, ‖γ k‖) := ENNReal.ofReal_le_ofReal h2
    _ = ∏ k, ‖γ k‖ₑ := by
        rw [ENNReal.ofReal_prod_of_nonneg (s := Finset.univ) (f := fun k => ‖γ k‖)
          (fun k _ => norm_nonneg _)]
        exact Finset.prod_congr rfl fun k _ => (ofReal_norm _)

theorem W_pos_fin {n : ℕ} (I : (Fin n → ℂ) → ℝ≥0∞) (r : ℝ) (hr : 0 < r)
    (hfin : ∀ c, I c < ⊤) (hpos : ∀ c, c ≠ 0 → 0 < I c)
    (hom : ∀ (l : ℂ) (c : Fin n → ℂ), I (l • c) ^ r = ‖l‖ₑ * I c ^ r)
    (hlsc : ∀ (c : Fin n → ℂ) (cs : ℕ → Fin n → ℂ), Tendsto cs atTop (𝓝 c) →
      I c ≤ liminf (fun j => I (cs j)) atTop) :
    0 < W I r ∧ W I r < ⊤ := by
  constructor
  · -- lower bound
    set κ := ⨅ c ∈ Metric.sphere (0 : Fin n → ℂ) 1, I c with hκ
    have hκ0 : 0 < κ := by
      rw [pos_iff_ne_zero]
      intro h0
      have hsmall : ∀ j : ℕ, ∃ c ∈ Metric.sphere (0 : Fin n → ℂ) 1, I c < (j : ℝ≥0∞)⁻¹ := by
        intro j
        have : κ < (j : ℝ≥0∞)⁻¹ := by rw [h0]; simp
        rw [hκ] at this
        simpa [iInf_lt_iff] using this
      choose cs hcs hlt using hsmall
      obtain ⟨c, hc, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).tendsto_subseq hcs
      have h1 := hlsc c (cs ∘ φ) hlim
      have hto : Tendsto (fun j => I ((cs ∘ φ) j)) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          ENNReal.tendsto_inv_nat_nhds_zero (fun _ => zero_le) (fun j => ?_)
        refine (hlt (φ j)).le.trans ?_
        exact ENNReal.inv_le_inv.2 (by exact_mod_cast hφ.id_le j)
      rw [hto.liminf_eq] at h1
      have hc0 : c ≠ 0 := by
        intro h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hc; exact zero_ne_one hc
      exact (hpos c hc0).ne' (le_antisymm h1 zero_le)
    have hκr : 0 < κ ^ r := by
      rcases eq_or_ne κ ⊤ with h | h
      · rw [h, ENNReal.top_rpow_of_pos hr]; exact ENNReal.zero_lt_top
      · exact ENNReal.rpow_pos hκ0 h
    have hlow : ∀ c : Fin n → ℂ, c ≠ 0 → ‖c‖ₑ * κ ^ r ≤ I c ^ r := by
      intro c hc
      have hn : 0 < ‖c‖ := norm_pos_iff.2 hc
      set u : Fin n → ℂ := ((‖c‖ : ℂ))⁻¹ • c
      have hu : u ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hn, inv_mul_cancel₀ hn.ne']
      have hcu : c = ((‖c‖ : ℂ)) • u := by
        simp only [u, smul_smul]
        rw [mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
      conv_rhs => rw [hcu, hom]
      have : ‖((‖c‖ : ℂ))‖ₑ = ‖c‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hn]
      rw [this]
      gcongr
      exact iInf₂_le u hu
    have hW : (κ ^ r) ^ n * ENNReal.ofReal (1 / (n.factorial : ℝ)) ≤ W I r := by
      unfold W
      refine le_iInf fun γ => le_iInf fun hγ => ?_
      have hne : ∀ k, γ k ≠ 0 := by
        intro k hk
        have := Matrix.det_eq_zero_of_row_eq_zero k (fun j => congrFun hk j)
        rw [hγ] at this; exact one_ne_zero this
      calc (κ ^ r) ^ n * ENNReal.ofReal (1 / (n.factorial : ℝ))
          ≤ (κ ^ r) ^ n * ∏ k, ‖γ k‖ₑ := by gcongr; exact prod_row_norm_ge γ hγ
        _ = ∏ k, ‖γ k‖ₑ * κ ^ r := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              mul_comm]
        _ ≤ ∏ k, I (γ k) ^ r := Finset.prod_le_prod fun k _ => hlow (γ k) (hne k)
    refine lt_of_lt_of_le ?_ hW
    refine ENNReal.mul_pos (pow_ne_zero _ hκr.ne') ?_
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    positivity
  · -- upper bound with γ = 1
    unfold W
    refine lt_of_le_of_lt (iInf_le_of_le (1 : Matrix (Fin n) (Fin n) ℂ)
      (iInf_le_of_le Matrix.det_one le_rfl)) ?_
    exact ENNReal.prod_lt_top fun k _ => ENNReal.rpow_lt_top_of_nonneg hr.le (hfin _).ne

end

end ArakDeg
