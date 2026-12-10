import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.SoftDefs

/-! Level-one Poincare series: absolute convergence, invariance, bounds, holomorphy in s
(gap_and_operator Lemma 2.4(a,b)). -/

namespace DISoft.SR

open MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups
open Conjectures.QuadraticPrimes.LpfBaselineMatrices

theorem norm_seed (m : ℕ) (s : ℂ) (z : ℍ) :
    ‖seed m s z‖ = z.im ^ s.re * Real.exp (-(2 * Real.pi * m) * z.im) := by
  unfold seed dampedPoincareSeed
  rw [norm_mul, norm_mul, cusp_horizontal_phase_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_cpow_eq_rpow_re_of_pos z.im_pos]

theorem seed_eq (m : ℕ) (s : ℂ) (z : ℍ) :
    seed m s z = (z.im : ℂ) ^ s * Complex.exp (2 * Real.pi * Complex.I * m * (z : ℂ)) := by
  unfold seed dampedPoincareSeed cuspHorizontalPhase
  rw [mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  have hz : (z : ℂ) = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im (z : ℂ)).symm
  rw [hz]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem seed_translate (m : ℕ) (s : ℂ) (u : unitTranslationSubgroup 1) (z : ℍ) :
    seed m s (u • z) = seed m s z :=
  damped_poincare_seed_invariant_translation 1 (m : ℤ) (2 * Real.pi * m) s u z

theorem two_pi_m_pos {m : ℕ} (hm : 1 ≤ m) : 0 < 2 * Real.pi * (m : ℝ) := by
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  positivity

/-- The library majorant at level one, identity matrix. -/
theorem seed_coset_majorant {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re)
    (z : ℍ) (hy : a ≤ z.im) :
    (Summable fun r : CosetIdx => ‖seed m s (r.out⁻¹ • z)‖) ∧
      (∑' r : CosetIdx, ‖seed m s (r.out⁻¹ • z)‖) ≤
        z.im ^ s.re * Real.exp (-(2 * Real.pi * m) * z.im) +
        (a⁻¹ + 8) * z.im ^ (1 - s.re) * (∑' c : ℕ, ((c + 1 : ℕ) : ℝ) ^ (1 - 2 * s.re)) := by
  have h := gamma0_cusp_absolute_coset_sum 1 1 (m : ℤ) (two_pi_m_pos hm) ha hs z hy
  simp only [one_smul] at h
  exact h

theorem summable_norm_seed {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) (z : ℍ) :
    Summable (fun r : CosetIdx => ‖seed m s (r.out⁻¹ • z)‖) :=
  (seed_coset_majorant hm z.im_pos hs z le_rfl).1

/-- Real-exponent uniform bound on `{Im z ≥ a}`. -/
theorem tsum_norm_seed_le_real {m : ℕ} (hm : 1 ≤ m) {σ a : ℝ} (hσ : 1 < σ) (ha : 0 < a) :
    ∃ B : ℝ, ∀ z : ℍ, a ≤ z.im → ∑' r : CosetIdx, ‖seed m (σ : ℂ) (r.out⁻¹ • z)‖ ≤ B := by
  obtain ⟨C, -, hC⟩ := bounded_damped_rpow_above (K := σ) ha (two_pi_m_pos hm)
  let K := (a⁻¹ + 8) * (∑' c : ℕ, ((c + 1 : ℕ) : ℝ) ^ (1 - 2 * σ))
  have hK : 0 ≤ K := mul_nonneg (by positivity) (tsum_nonneg (fun c => by positivity))
  refine ⟨C + K * a ^ (1 - σ), fun z hy => ?_⟩
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  obtain ⟨-, hSum⟩ := seed_coset_majorant hm ha hs z hy
  simp only [Complex.ofReal_re] at hSum
  refine hSum.trans ?_
  have h1 := hC z.im hy
  have h2 : z.im ^ (1 - σ) ≤ a ^ (1 - σ) :=
    Real.rpow_le_rpow_of_nonpos ha hy (by linarith)
  have h3 : K * z.im ^ (1 - σ) ≤ K * a ^ (1 - σ) := mul_le_mul_of_nonneg_left h2 hK
  have h4 : (a⁻¹ + 8) * z.im ^ (1 - σ) * (∑' c : ℕ, ((c + 1 : ℕ) : ℝ) ^ (1 - 2 * σ)) =
      K * z.im ^ (1 - σ) := by simp only [K]; ring
  linarith

theorem norm_seed_le_two {m : ℕ} {σ₀ σ₁ : ℝ} {s : ℂ} (h0 : σ₀ ≤ s.re) (h1 : s.re ≤ σ₁) (w : ℍ) :
    ‖seed m s w‖ ≤ ‖seed m (σ₀ : ℂ) w‖ + ‖seed m (σ₁ : ℂ) w‖ := by
  rw [norm_seed, norm_seed, norm_seed, Complex.ofReal_re, Complex.ofReal_re]
  have hE := Real.exp_pos (-(2 * Real.pi * m) * w.im)
  have hy := w.im_pos
  have hA : 0 ≤ w.im ^ σ₀ := Real.rpow_nonneg hy.le _
  have hB : 0 ≤ w.im ^ σ₁ := Real.rpow_nonneg hy.le _
  have key : w.im ^ s.re ≤ w.im ^ σ₀ + w.im ^ σ₁ := by
    rcases le_total 1 w.im with h | h
    · have := Real.rpow_le_rpow_of_exponent_le h h1
      linarith
    · have := Real.rpow_le_rpow_of_exponent_ge hy h h0
      linarith
  nlinarith

/-- Uniform bound on a vertical strip in s, on {Im z ≥ a}. -/
theorem tsum_norm_seed_le_of_im {m : ℕ} (hm : 1 ≤ m) {σ₀ σ₁ a : ℝ} (h1 : 1 < σ₀) (ha : 0 < a) :
    ∃ B : ℝ, ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ → ∀ z : ℍ, a ≤ z.im →
      ∑' r : CosetIdx, ‖seed m s (r.out⁻¹ • z)‖ ≤ B := by
  set σ₂ := max σ₀ σ₁ with hσ₂
  have h2 : 1 < σ₂ := lt_of_lt_of_le h1 (le_max_left _ _)
  obtain ⟨B₀, hB₀⟩ := tsum_norm_seed_le_real hm h1 ha
  obtain ⟨B₂, hB₂⟩ := tsum_norm_seed_le_real hm h2 ha
  refine ⟨B₀ + B₂, fun s hs0 hs1 z hy => ?_⟩
  have hs1' : s.re ≤ σ₂ := hs1.trans (le_max_right _ _)
  have S0 := summable_norm_seed hm (s := (σ₀ : ℂ)) (by simpa using h1) z
  have S2 := summable_norm_seed hm (s := (σ₂ : ℂ)) (by simpa using h2) z
  have hle : ∀ r : CosetIdx, ‖seed m s (r.out⁻¹ • z)‖ ≤
      ‖seed m (σ₀ : ℂ) (r.out⁻¹ • z)‖ + ‖seed m (σ₂ : ℂ) (r.out⁻¹ • z)‖ :=
    fun r => norm_seed_le_two hs0 hs1' _
  calc ∑' r : CosetIdx, ‖seed m s (r.out⁻¹ • z)‖
      ≤ ∑' r : CosetIdx, (‖seed m (σ₀ : ℂ) (r.out⁻¹ • z)‖ + ‖seed m (σ₂ : ℂ) (r.out⁻¹ • z)‖) :=
        (summable_norm_seed hm (lt_of_lt_of_le h1 hs0) z).tsum_le_tsum hle (S0.add S2)
    _ = (∑' r : CosetIdx, ‖seed m (σ₀ : ℂ) (r.out⁻¹ • z)‖) +
          ∑' r : CosetIdx, ‖seed m (σ₂ : ℂ) (r.out⁻¹ • z)‖ := S0.tsum_add S2
    _ ≤ B₀ + B₂ := add_le_add (hB₀ z hy) (hB₂ z hy)

/-- The element of `effectiveGamma0 1` induced by `g`. -/
noncomputable def toGamma0One (g : SL(2, ℤ)) : effectiveGamma0 1 :=
  ⟨toEffectiveModularMatrix g, ⟨g, by
    change g ∈ CongruenceSubgroup.Gamma0 1
    rw [CongruenceSubgroup.Gamma0_mem]
    exact Subsingleton.elim _ _, rfl⟩⟩

theorem toGamma0One_smul (g : SL(2, ℤ)) (z : ℍ) : toGamma0One g • z = g • z := rfl

/-- Changing the representative within a coset: generic coefficient type. -/
theorem cosetSum_smul_gen {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (f : ℍ → α)
    (hf : ∀ u : unitTranslationSubgroup 1, ∀ z, f (u • z) = f z)
    (g : SL(2, ℤ)) (z : ℍ) :
    ∑' r : CosetIdx, f (r.out⁻¹ • (g • z)) = ∑' r : CosetIdx, f (r.out⁻¹ • z) := by
  let γ : effectiveGamma0 1 := toGamma0One g
  have key : ∀ r : CosetIdx, f ((γ⁻¹ • r).out⁻¹ • z) = f (r.out⁻¹ • (g • z)) := by
    intro r
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (unitTranslationSubgroup 1) (γ⁻¹ * r.out)
    have hq : (γ⁻¹ • r : CosetIdx) =
        (QuotientGroup.mk (γ⁻¹ * r.out) : CosetIdx) := by
      conv_lhs => rw [← QuotientGroup.out_eq' r]
      rfl
    rw [hq, hh, mul_inv_rev, mul_inv_rev, inv_inv, mul_smul, mul_smul]
    have h1 := hf h⁻¹ (r.out⁻¹ • (γ • z))
    rw [Subgroup.smul_def, Subgroup.coe_inv] at h1
    rw [h1]
    rfl
  rw [← (MulAction.toPerm γ⁻¹ : Equiv.Perm CosetIdx).tsum_eq (fun r : CosetIdx => f (r.out⁻¹ • z))]
  exact tsum_congr fun r => (key r).symm

/-- Coset sums of T-invariant functions are Γ-invariant (no summability needed: `Equiv.tsum_eq`). -/
theorem cosetSum_smul (f : ℍ → ℂ) (hf : ∀ u : unitTranslationSubgroup 1, ∀ z, f (u • z) = f z)
    (g : SL(2, ℤ)) (z : ℍ) :
    ∑' r : CosetIdx, f (r.out⁻¹ • (g • z)) = ∑' r : CosetIdx, f (r.out⁻¹ • z) :=
  cosetSum_smul_gen f hf g z

theorem poinc_isModInv (m : ℕ) (s : ℂ) : IsModInv (poinc m s) := by
  intro g z
  exact cosetSum_smul (seed m s) (seed_translate m s) g z

theorem poinc_eq_tsum (m : ℕ) (s : ℂ) (z : ℍ) :
    poinc m s z = ∑' r : CosetIdx, seed m s (r.out⁻¹ • z) := rfl

/-- Global bound (via invariance and `ModularGroup.exists_smul_mem_fd`). -/
theorem poinc_bdd {m : ℕ} (hm : 1 ≤ m) {σ₀ σ₁ : ℝ} (h1 : 1 < σ₀) :
    ∃ B : ℝ, ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ σ₁ → ∀ z : ℍ,
      ‖poinc m s z‖ ≤ B ∧ ∑' r : CosetIdx, ‖seed m s (r.out⁻¹ • z)‖ ≤ B := by
  obtain ⟨B, hB⟩ := tsum_norm_seed_le_of_im hm (σ₁ := σ₁) h1 (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨B, fun s hs0 hs1 z => ?_⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  have h34 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg
  have hpos := (g • z).im_pos
  have hy : (1 : ℝ) / 2 ≤ (g • z).im := by nlinarith
  have hinv := cosetSum_smul_gen (fun w => ‖seed m s w‖)
    (fun u w => by simp only [seed_translate]) g z
  have hT : ∑' r : CosetIdx, ‖seed m s (r.out⁻¹ • z)‖ ≤ B := by
    rw [← hinv]
    exact hB s hs0 hs1 (g • z) hy
  refine ⟨?_, hT⟩
  rw [poinc_eq_tsum]
  exact (norm_tsum_le_tsum_norm (summable_norm_seed hm (lt_of_lt_of_le h1 hs0) z)).trans hT

theorem differentiable_seed_s (m : ℕ) (w : ℍ) : Differentiable ℂ (fun s => seed m s w) := by
  intro s
  unfold seed dampedPoincareSeed
  have hw : (w.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.im_pos.ne'
  exact ((differentiableAt_id.const_cpow (Or.inl hw)).mul_const _).mul_const _

theorem differentiableOn_poinc_pt {m : ℕ} (hm : 1 ≤ m) (z : ℍ) :
    DifferentiableOn ℂ (fun s => poinc m s z) {s : ℂ | 1 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 1 < s₀.re := hs₀
  let σ₀ : ℝ := (1 + s₀.re) / 2
  let σ₁ : ℝ := s₀.re + 1
  have hσ₀ : 1 < σ₀ := by simp only [σ₀]; linarith
  let U : Set ℂ := {s : ℂ | σ₀ < s.re ∧ s.re < σ₁}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hmem : s₀ ∈ U := ⟨by simp only [σ₀]; linarith, by simp only [σ₁]; linarith⟩
  have S0 := summable_norm_seed hm (s := (σ₀ : ℂ)) (by simpa using hσ₀) z
  have S1 := summable_norm_seed hm (s := (σ₁ : ℂ)) (by simp only [Complex.ofReal_re, σ₁]; linarith) z
  have hD : DifferentiableOn ℂ (fun s => ∑' r : CosetIdx, seed m s (r.out⁻¹ • z)) U :=
    differentiableOn_tsum_of_summable_norm (S0.add S1)
      (fun r => (differentiable_seed_s m (r.out⁻¹ • z)).differentiableOn) hU
      (fun r s hs => norm_seed_le_two hs.1.le hs.2.le _)
  have hAt : DifferentiableAt ℂ (fun s => poinc m s z) s₀ :=
    hD.differentiableAt (hU.mem_nhds hmem)
  exact hAt.differentiableWithinAt

theorem stronglyMeasurable_poinc {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) :
    MeasureTheory.StronglyMeasurable (poinc m s) := by
  have _hm := hm
  have _hs := hs
  have hC : Countable SL(2, ℤ) := by
    let _ : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
      (inferInstance : Countable (Fin 2 → Fin 2 → ℤ))
    exact Function.Injective.countable (f := fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ))
      Subtype.val_injective
  have : Countable effectiveModularGroup := to_effective_modular_matrix_surjective.countable
  have hM : Measurable (poinc m s) := by
    apply Measurable.tsum
    intro r
    exact (damped_poincare_seed_continuous (m : ℤ) (2 * Real.pi * m) s).measurable.comp
      (measurePreserving_effective_modular_matrix
        ((r.out⁻¹ : effectiveGamma0 1) : effectiveModularGroup)).measurable
  exact hM.stronglyMeasurable

end DISoft.SR
