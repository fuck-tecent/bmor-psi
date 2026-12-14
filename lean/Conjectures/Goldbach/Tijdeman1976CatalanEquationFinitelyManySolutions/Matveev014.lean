import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev007
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev008
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev009
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev010
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Height.Northcott
import Mathlib.NumberTheory.Height.NumberField

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.ConstBounds -/
section
open Real Finset

namespace Matveev

lemma four_e_Cn_le (k χ : ℕ) (hχ : 0 < χ) : 4 * exp 1 * Cn k χ ≤ Cn (k + 1) χ := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hfac0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hχ0 : (0 : ℝ) < χ := by exact_mod_cast hχ
  have he : 0 < exp 1 := exp_pos 1
  set P : ℝ := 16 / ((k.factorial : ℝ) * χ) * exp 1 ^ k with hP
  have hP0 : 0 ≤ P := by positivity
  have e1 : Cn (k + 1) χ = P * (4 * exp 1 * ((k + 2) / (k + 1)) * (2 * k + 3 + 2 * χ) *
      (k + 3) * (4 * ((k : ℝ) + 2)) ^ (k + 1) * (exp 1 * (k + 1) / 2) ^ χ) := by
    rw [Cn, hP, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have e2 : 4 * exp 1 * Cn k χ = P * (4 * exp 1 * 1 * (2 * k + 1 + 2 * χ) * (k + 2) *
      (4 * ((k : ℝ) + 1)) ^ (k + 1) * (exp 1 * k / 2) ^ χ) := by
    rw [Cn, hP]; ring
  rw [e1, e2]
  have h1 : (1 : ℝ) ≤ (k + 2) / (k + 1) := by rw [le_div_iff₀ hk1]; linarith
  gcongr <;> linarith

lemma C0_le_succ (k : ℕ) (hk : 1 ≤ k) {D : ℝ} (hD : 1 ≤ D) : C0 k D ≤ C0 (k + 1) D := by
  rw [C0_eq k hk hD, C0_eq (k + 1) (by omega) hD]
  have : log (k : ℝ) ≤ log ((k + 1 : ℕ) : ℝ) :=
    log_le_log (by exact_mod_cast hk) (by exact_mod_cast Nat.le_succ k)
  push_cast at this ⊢
  linarith

lemma W0_inner_pos {B D : ℝ} (hB : 0 < B) (hD : 1 ≤ D) :
    0 < 1.5 * exp 1 * B * D * log (exp 1 * D) := by
  have hL : 1 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' (by linarith), log_exp]; have := log_nonneg hD; linarith
  have := exp_pos 1
  have : 0 < D := by linarith
  positivity

lemma W0_mul_left {c B D : ℝ} (hc : 0 < c) (hB : 0 < B) (hD : 1 ≤ D) :
    W0 (c * B) D = log c + W0 B D := by
  rw [W0, W0, ← log_mul hc.ne' (W0_inner_pos hB hD).ne']
  ring_nf

lemma W0_mono {B B' D : ℝ} (hB : 0 < B) (hBB : B ≤ B') (hD : 1 ≤ D) : W0 B D ≤ W0 B' D := by
  rw [W0, W0]
  refine log_le_log (W0_inner_pos hB hD) ?_
  have hL : 0 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' (by linarith), log_exp]; have := log_nonneg hD; linarith
  have := exp_pos 1
  have : 0 ≤ D := by linarith
  gcongr

lemma W0_ge_one {B D : ℝ} (hB : 1 ≤ B) (hD : 1 ≤ D) : 1 ≤ W0 B D := by
  rw [W0]
  calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
    _ ≤ _ := log_le_log (exp_pos 1) ?_
  have hL : 1 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' (by linarith), log_exp]; have := log_nonneg hD; linarith
  have he := exp_pos 1
  have h1 : exp 1 ≤ 1.5 * exp 1 := by linarith
  have h2 : 1.5 * exp 1 ≤ 1.5 * exp 1 * B := le_mul_of_one_le_right (by positivity) hB
  have h3 : 1.5 * exp 1 * B ≤ 1.5 * exp 1 * B * D :=
    le_mul_of_one_le_right (by positivity) hD
  have h4 : 1.5 * exp 1 * B * D ≤ 1.5 * exp 1 * B * D * log (exp 1 * D) :=
    le_mul_of_one_le_right (by positivity) hL
  linarith

lemma Cn_ge (m χ : ℕ) (hm : 1 ≤ m) (hχ : χ = 1 ∨ χ = 2) :
    62.5 * 6.25 ^ (m - 1) ≤ Cn m χ := by
  have he := exp_one_gt_d9
  have hχ0 : 0 < χ := by rcases hχ with rfl | rfl <;> norm_num
  induction m, hm using Nat.le_induction with
  | base =>
    rcases hχ with rfl | rfl
    · simp only [Cn]; norm_num; nlinarith
    · simp only [Cn]; norm_num; nlinarith [sq_nonneg (exp 1)]
  | succ k hk ih =>
    have h4 := four_e_Cn_le k χ hχ0
    have h5 : 6.25 * Cn k χ ≤ 4 * exp 1 * Cn k χ :=
      mul_le_mul_of_nonneg_right (by linarith) (Cn_nonneg k χ)
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
    linarith

lemma exp_one_le_pow_succ_div (k : ℕ) : exp 1 ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (k + 2) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hq : 0 < ((k : ℝ) + 2) / ((k : ℝ) + 1) := by positivity
  rw [← exp_log (pow_pos hq _), exp_le_exp, log_pow]
  have h := one_sub_inv_le_log_of_pos hq
  have h2 : 1 - (((k : ℝ) + 2) / ((k : ℝ) + 1))⁻¹ = 1 / ((k : ℝ) + 2) := by
    field_simp; ring
  rw [h2] at h
  push_cast
  calc (1 : ℝ) = ((k : ℝ) + 2) * (1 / ((k : ℝ) + 2)) := by field_simp
    _ ≤ ((k : ℝ) + 2) * log (((k : ℝ) + 2) / ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h hk2.le

lemma four_e_sq_Cn_le (k χ : ℕ) (hχ : 0 < χ) : 4 * exp 1 ^ 2 * Cn k χ ≤ Cn (k + 1) χ := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hfac0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hχ0 : (0 : ℝ) < χ := by exact_mod_cast hχ
  have he : 0 < exp 1 := exp_pos 1
  set q : ℝ := ((k : ℝ) + 2) / ((k : ℝ) + 1) with hq
  have hq1 := exp_one_le_pow_succ_div k
  rw [← hq] at hq1
  set P : ℝ := 16 / ((k.factorial : ℝ) * χ) * exp 1 ^ k with hP
  have hP0 : 0 ≤ P := by positivity
  have e1 : Cn (k + 1) χ = P * (4 * exp 1 * q ^ (k + 2) * (2 * k + 3 + 2 * χ) *
      (k + 3) * (4 * ((k : ℝ) + 1)) ^ (k + 1) * (exp 1 * (k + 1) / 2) ^ χ) := by
    have h4 : (4 * (((k + 1 : ℕ) : ℝ) + 1)) ^ (k + 1 + 1) =
        4 * ((k : ℝ) + 1) * (4 * ((k : ℝ) + 1)) ^ (k + 1) * q ^ (k + 2) := by
      push_cast; rw [hq, div_pow, mul_pow, mul_pow]; field_simp; ring
    rw [Cn, h4, hP, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have e2 : 4 * exp 1 ^ 2 * Cn k χ = P * (4 * exp 1 * exp 1 * (2 * k + 1 + 2 * χ) * (k + 2) *
      (4 * ((k : ℝ) + 1)) ^ (k + 1) * (exp 1 * k / 2) ^ χ) := by
    rw [Cn, hP]; ring
  rw [e1, e2]
  gcongr <;> linarith

lemma four_e_sq_gt : (29.55 : ℝ) < 4 * exp 1 ^ 2 := by
  have := exp_one_gt_d9; nlinarith

lemma Cn_add_ge (r k χ : ℕ) (hχ : 0 < χ) : (4 * exp 1 ^ 2) ^ k * Cn r χ ≤ Cn (r + k) χ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := four_e_sq_Cn_le (r + k) χ hχ
    have h0 : 0 ≤ 4 * exp 1 ^ 2 := by positivity
    calc (4 * exp 1 ^ 2) ^ (k + 1) * Cn r χ = 4 * exp 1 ^ 2 * ((4 * exp 1 ^ 2) ^ k * Cn r χ) := by
          ring
      _ ≤ 4 * exp 1 ^ 2 * Cn (r + k) χ := mul_le_mul_of_nonneg_left ih h0
      _ ≤ Cn (r + k + 1) χ := h

lemma Cn_add_ge' (r k χ : ℕ) (hχ : 0 < χ) (hk : 1 ≤ k) :
    4.72 * 6.25 ^ k * Cn r χ ≤ Cn (r + k) χ := by
  refine le_trans ?_ (Cn_add_ge r k χ hχ)
  refine mul_le_mul_of_nonneg_right ?_ (Cn_nonneg r χ)
  have h1 := four_e_sq_gt
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h2 : (6.25 : ℝ) ^ j ≤ (4 * exp 1 ^ 2) ^ j := pow_le_pow_left₀ (by norm_num) (by linarith) j
  rw [pow_succ, pow_succ]
  have : (0 : ℝ) ≤ 6.25 ^ j := by positivity
  nlinarith

lemma Cn_one_ge (χ : ℕ) (hχ : χ = 1 ∨ χ = 2) : 50000 ≤ Cn 1 χ := by
  have he := exp_one_gt_d9
  have h3 : (2.7182818283 : ℝ) ^ 3 ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he.le 3
  rcases hχ with rfl | rfl
  · simp only [Cn]; norm_num; nlinarith
  · simp only [Cn]; norm_num; nlinarith

lemma log_Cn_ge (n χ : ℕ) (hn : 1 ≤ n) (hχ : χ = 1 ∨ χ = 2) :
    10.39 + 3.386 * ((n : ℝ) - 1) ≤ log (Cn n χ) := by
  have hχ0 : 0 < χ := by rcases hχ with rfl | rfl <;> norm_num
  have h1 := Cn_add_ge 1 (n - 1) χ hχ0
  rw [show 1 + (n - 1) = n by omega] at h1
  have h50 := Cn_one_ge χ hχ
  have he0 : 0 < 4 * exp 1 ^ 2 := by positivity
  have hpos : 0 < (4 * exp 1 ^ 2) ^ (n - 1) * Cn 1 χ := by positivity
  have hl := log_le_log hpos h1
  rw [log_mul (by positivity) (by linarith), log_pow, log_mul (by norm_num) (by positivity),
    log_pow, log_exp] at hl
  have hl50 : 10.39 ≤ log (Cn 1 χ) := by
    have h2 : (2 : ℝ) ^ 15 ≤ Cn 1 χ := by linarith
    have h3 := log_le_log (by positivity) h2
    rw [log_pow] at h3
    have h4 := log_two_gt_d9
    push_cast at h3
    linarith
  have hl4 : 1.386 ≤ log (4 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    have := log_two_gt_d9; push_cast; linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn]; simp
  rw [hcast] at hl
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  push_cast at hl
  have h5 : 3.386 * ((n : ℝ) - 1) ≤ ((n : ℝ) - 1) * (log 4 + 2 * 1) := by nlinarith
  linarith

lemma factorial_succ_le_pow (k n : ℕ) (h : k + 1 ≤ n) : (k + 1).factorial ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ]
    calc (k + 1 + 1) * (k + 1).factorial ≤ n * n ^ k :=
          Nat.mul_le_mul (by omega) (ih (by omega))
      _ = n ^ k * n := by ring

lemma log_le_eighth (x : ℝ) (hx : 0 < x) : log x ≤ x / 8 + 1.08 := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < x / 8)
  rw [log_div hx.ne' (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow] at h
  have := log_two_lt_d9
  push_cast at h
  linarith

lemma log_six_quarter_le : log (6.25 : ℝ) ≤ 1.85 := by
  have he := exp_one_gt_d9
  have he2 : (7.389 : ℝ) ≤ exp 1 ^ 2 := by nlinarith
  have h := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 6.25 / exp 1 ^ 2)
  rw [log_div (by norm_num) (by positivity), log_pow, log_exp] at h
  have h2 : 6.25 / exp 1 ^ 2 ≤ 0.85 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  push_cast at h
  linarith

end Matveev
end

/- Matveev.DiscBound -/
section
open NumberField Height Real

namespace Matveev

def DiscBound (K : Type*) [Field K] [NumberField K] {ι : Type*} (α : ι → K) : Prop :=
  ∀ a : ℝ, 0 ≤ a → (∀ j, logHeight₁ (α j) ≤ a) →
    log |(discr K : ℝ)| ≤
      Module.finrank ℚ K * log (Module.finrank ℚ K) + 2 * ((Module.finrank ℚ K : ℝ) - 1) * a

lemma discBound_of_family {K : Type*} [Field K] [NumberField K] {ι : Type*} (α : ι → K)
    {κ : Type*} [Fintype κ] (β : κ → K) (hK : IntermediateField.adjoin ℚ (Set.range β) = ⊤)
    (hβ : ∀ k, logHeight₁ (β k) = 0 ∨ ∃ j, β k = α j) : DiscBound K α :=
  fun a ha0 ha ↦ masser_discr β hK fun k ↦ by
    rcases hβ k with h | ⟨j, h⟩
    · rw [h]; exact ha0
    · rw [h]; exact ha j

lemma discBound_of_adjoin {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    (α : ι → K) (hK : IntermediateField.adjoin ℚ (Set.range α) = ⊤) : DiscBound K α :=
  discBound_of_family α α hK fun k ↦ Or.inr ⟨k, rfl⟩

end Matveev
end

/- Matveev.ExpPart -/
section
open Height Real Finset

namespace Matveev

variable {K : Type*} [Field K] (σ : K →+* ℂ) {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)

noncomputable def expPart {μ : ι → ℝ} (hμ : μ ∈ fracMult σ α ℓ) : K := hμ.choose

variable {σ α ℓ}

lemma expPart_ne_zero {μ : ι → ℝ} (hμ : μ ∈ fracMult σ α ℓ) : expPart σ α ℓ hμ ≠ 0 :=
  hμ.choose_spec.1

lemma expPart_exp {μ : ι → ℝ} (hμ : μ ∈ fracMult σ α ℓ) :
    Complex.exp (∑ j, (μ j : ℂ) * ℓ j) = σ (expPart σ α ℓ hμ) :=
  hμ.choose_spec.2.1

lemma expPart_log {μ : ι → ℝ} (hμ : μ ∈ fracMult σ α ℓ) (v : AbsoluteValue K ℝ) :
    log (v (expPart σ α ℓ hμ)) = ∑ j, μ j * log (v (α j)) :=
  hμ.choose_spec.2.2 v

lemma expPart_congr {μ μ' : ι → ℝ} (e : μ = μ') (hμ : μ ∈ fracMult σ α ℓ)
    (hμ' : μ' ∈ fracMult σ α ℓ) : expPart σ α ℓ hμ = expPart σ α ℓ hμ' := by
  subst e; rfl

variable (σ α ℓ)

noncomputable def expVec (v₀ : ι → ℝ) (L₀ : Finset (ι → ℝ))
    (hL₀ : ∀ l ∈ L₀, l - v₀ ∈ fracMult σ α ℓ) (x : ℤ) : {l // l ∈ L₀} → K :=
  fun l ↦ expPart σ α ℓ (AddSubgroup.zsmul_mem _ (hL₀ l.1 l.2) x)

variable {σ α ℓ}

theorem logHeight_expVec_le [AdmissibleAbsValues K] (hα : ∀ j, α j ≠ 0) {v₀ : ι → ℝ}
    {L₀ : Finset (ι → ℝ)} (hL₀ : ∀ l ∈ L₀, l - v₀ ∈ fracMult σ α ℓ) (hne : L₀.Nonempty)
    {A : ι → ℝ} (hA : ∀ j, 0 < A j) (hAh : ∀ j, logHeight₁ (α j) ≤ A j) {L : ℝ}
    (hbox : ∀ l ∈ L₀, ∀ j, |l j| ≤ L / (2 * A j)) (x : ℤ) :
    logHeight (expVec σ α ℓ v₀ L₀ hL₀ x) ≤ Fintype.card ι * |(x : ℝ)| * L := by
  have : Nonempty {l // l ∈ L₀} := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have h := logHeight_le_of_log_eq α hα (expVec σ α ℓ v₀ L₀ hL₀ x)
    (fun l ↦ expPart_ne_zero _) (fun l j ↦ (x : ℝ) * (l.1 j - v₀ j))
    (fun l v ↦ by
      rw [expVec, expPart_log]
      refine sum_congr rfl fun j _ ↦ ?_
      simp [Pi.smul_apply, Pi.sub_apply, zsmul_eq_mul])
    (fun j ↦ (x : ℝ) * v₀ j) (fun j ↦ |(x : ℝ)| * (L / (2 * A j)))
    (fun l j ↦ by
      rw [show (x : ℝ) * (l.1 j - v₀ j) + x * v₀ j = x * l.1 j by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left (hbox l.1 l.2 j) (abs_nonneg _))
  refine h.trans ?_
  calc ∑ j, |(x : ℝ)| * (L / (2 * A j)) * (2 * logHeight₁ (α j))
      ≤ ∑ j, |(x : ℝ)| * (L / (2 * A j)) * (2 * A j) := by
        refine sum_le_sum fun j _ ↦ ?_
        have h0 : 0 ≤ L / (2 * A j) := (abs_nonneg _).trans (hbox hne.choose hne.choose_spec j)
        have : 0 ≤ |(x : ℝ)| * (L / (2 * A j)) := mul_nonneg (abs_nonneg _) h0
        exact mul_le_mul_of_nonneg_left (by linarith [hAh j]) this
    _ = ∑ _j : ι, |(x : ℝ)| * L := by
        refine sum_congr rfl fun j _ ↦ ?_
        have := (hA j).ne'
        field_simp
    _ = Fintype.card ι * |(x : ℝ)| * L := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

end Matveev
end

/- Matveev.FracLattice -/
section
open Finset Height

namespace Matveev.FracLattice

variable {K : Type*} [Field K] [NumberField K]

lemma logHeight_le {ι : Type*} [Fintype ι] (α : ι → K) (hα : ∀ k, α k ≠ 0) {γ : K} (hγ : γ ≠ 0)
    (l : ι → ℝ)
    (hlog : ∀ v : AbsoluteValue K ℝ, Real.log (v γ) = ∑ k, l k * Real.log (v (α k))) :
    logHeight₁ γ ≤ ∑ k, |l k| * logHeight₁ (α k) := by
  have hfin : ∀ k ∈ (univ : Finset ι), FinNA fun v : AbsoluteValue K ℝ ↦
      |l k| * |Real.log (v (α k))| := fun k _ ↦
    (FinNA.comp (hα k) (φ := fun y ↦ |Real.log y|) (by simp)).const_mul _
  have h := placeSum_mono (FinNA.comp hγ (φ := fun y ↦ |Real.log y|) (by simp)) (FinNA.sum univ hfin)
    fun v ↦ by
      rw [hlog v]
      refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun k _ ↦ abs_mul _ _)
  rw [placeSum_abs_log hγ, placeSum_sum univ hfin] at h
  simp only [placeSum_const_mul, placeSum_abs_log (hα _)] at h
  have e : ∑ k, |l k| * (2 * logHeight₁ (α k)) = 2 * ∑ k, |l k| * logHeight₁ (α k) := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [e] at h
  linarith

lemma finite_exp_eq (c : ℂ) (B : ℝ) : {z : ℂ | Complex.exp z = c ∧ ‖z‖ ≤ B}.Finite := by
  rcases Set.eq_empty_or_nonempty {z : ℂ | Complex.exp z = c ∧ ‖z‖ ≤ B} with h | ⟨z₀, hz₀, hB₀⟩
  · rw [h]; exact Set.finite_empty
  have hfin : (Set.Icc (-⌈B⌉) ⌈B⌉ : Set ℤ).Finite := Set.finite_Icc _ _
  refine (hfin.image fun n : ℤ ↦ z₀ + n * (2 * Real.pi * Complex.I)).subset ?_
  rintro z ⟨hz, hzB⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hz.trans hz₀.symm)
  refine ⟨n, ?_, hn.symm⟩
  have h1 : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ ≤ 2 * B := by
    have : (n : ℂ) * (2 * Real.pi * Complex.I) = z - z₀ := by rw [hn]; ring
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have h2 : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2] at h1
  have h3 : |(n : ℝ)| ≤ B := by
    have := abs_nonneg (n : ℝ)
    nlinarith [Real.pi_gt_three]
  obtain ⟨h4, h5⟩ := abs_le.mp (h3.trans (Int.le_ceil B))
  exact ⟨by exact_mod_cast h4, by exact_mod_cast h5⟩

theorem finite_logs (σ : K →+* ℂ) (B : ℝ) :
    {z : ℂ | ‖z‖ ≤ B ∧ ∃ γ : K, logHeight₁ γ ≤ B ∧ Complex.exp z = σ γ}.Finite := by
  have hK : {γ : K | logHeight₁ γ ≤ B}.Finite := Northcott.finite_le B
  refine (hK.biUnion fun γ _ ↦ finite_exp_eq (σ γ) B).subset ?_
  rintro z ⟨hz, γ, hγ, he⟩
  exact Set.mem_biUnion hγ ⟨he, hz⟩

variable {ι : Type*} [Fintype ι] (σ : K →+* ℂ) (α : ι → K) (ℓ : ι → ℂ)

omit [NumberField K] [Fintype ι] in
lemma ne_zero_of_exp (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (j : ι) : α j ≠ 0 := fun h ↦ by
  have := hℓ j
  rw [h, map_zero] at this
  exact Complex.exp_ne_zero _ this

lemma mem_logs (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) {l : ι → ℝ} (hl : l ∈ fracMult σ α ℓ)
    (l' : ι → ℝ) (hl' : ∀ j, |l' j| ≤ 1) (hs : ∑ j, (l j : ℂ) * ℓ j = ∑ j, (l' j : ℂ) * ℓ j)
    (hv : ∀ v : AbsoluteValue K ℝ,
      ∑ j, l j * Real.log (v (α j)) = ∑ j, l' j * Real.log (v (α j))) :
    ∑ j, (l j : ℂ) * ℓ j ∈ {z : ℂ | ‖z‖ ≤ ∑ j, (‖ℓ j‖ + logHeight₁ (α j)) ∧
      ∃ γ : K, logHeight₁ γ ≤ ∑ j, (‖ℓ j‖ + logHeight₁ (α j)) ∧ Complex.exp z = σ γ} := by
  have hh : ∀ j, 0 ≤ logHeight₁ (α j) := fun j ↦ zero_le_logHeight₁ _
  obtain ⟨γ, hγ0, he, hlog⟩ := hl
  refine ⟨?_, γ, ?_, he⟩
  · rw [hs]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [hl' j, norm_nonneg (ℓ j), hh j]
  · refine (logHeight_le α (ne_zero_of_exp σ α ℓ hℓ) hγ0 l' fun v ↦ (hlog v).trans (hv v)).trans
      (sum_le_sum fun j _ ↦ ?_)
    nlinarith [hl' j, norm_nonneg (ℓ j), hh j]

theorem eq_zero_of_null (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (l : ι → ℝ) (hs : ∑ j, (l j : ℂ) * ℓ j = 0)
    (hv : ∀ v : AbsoluteValue K ℝ, ∑ j, l j * Real.log (v (α j)) = 0) : l = 0 := by
  
  set b : ℕ → ι → ℤ := fun m j ↦ round (m * l j) with hb
  set Z : Set ℂ := {z : ℂ | ‖z‖ ≤ ∑ j, (‖ℓ j‖ + logHeight₁ (α j)) ∧
      ∃ γ : K, logHeight₁ γ ≤ ∑ j, (‖ℓ j‖ + logHeight₁ (α j)) ∧ Complex.exp z = σ γ} with hZ
  have hZf : Z.Finite := finite_logs σ _
  set f : (ι → ℤ) → ℂ := fun k ↦ ∑ j, (k j : ℂ) * ℓ j with hf
  have hfinj : Function.Injective f := by
    intro k k' hkk
    have h0 : ∑ j, (k j - k' j) • ℓ j = 0 := by
      simp only [zsmul_eq_mul, Int.cast_sub, sub_mul, sum_sub_distrib]
      exact sub_eq_zero.mpr hkk
    funext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hind _ h0 j)
  have hbZ : ∀ m, f (b m) ∈ Z := by
    intro m
    have hmem : (fun j ↦ (b m j : ℝ)) ∈ fracMult σ α ℓ :=
      intLattice_le_fracMult σ α ℓ hℓ fun j ↦ ⟨b m j, rfl⟩
    have h := mem_logs σ α ℓ hℓ hmem (fun j ↦ (b m j : ℝ) - m * l j) ?_ ?_ ?_
    · simp only [Complex.ofReal_intCast] at h
      exact h
    · intro j
      have := abs_sub_round ((m : ℝ) * l j)
      rw [abs_sub_comm] at this
      exact this.trans (by norm_num)
    · have : ∑ j, ((m : ℂ) * (l j : ℂ)) * ℓ j = 0 := by
        simp only [mul_assoc, ← mul_sum, hs, mul_zero]
      push_cast
      simp only [sub_mul, sum_sub_distrib, this, sub_zero]
    · intro v
      have : ∑ j, ((m : ℝ) * l j) * Real.log (v (α j)) = 0 := by
        simp only [mul_assoc, ← mul_sum, hv, mul_zero]
      simp only [sub_mul, sum_sub_distrib, this, sub_zero]
  have hfinite : (Set.range b).Finite := by
    refine Set.Finite.of_finite_image (f := f) (hZf.subset ?_) hfinj.injOn
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact hbZ m
  funext j
  by_contra hj
  have hj' : 0 < |l j| := abs_pos.mpr hj
  obtain ⟨B, hB⟩ := (hfinite.image fun k ↦ |(k j : ℝ)|).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_gt ((B + 1) / |l j|)
  rw [div_lt_iff₀ hj'] at hm
  have h1 : |(b m j : ℝ)| ≤ B := hB ⟨b m, ⟨m, rfl⟩, rfl⟩
  have h2 : |(m : ℝ) * l j - b m j| ≤ 1 / 2 := abs_sub_round _
  have h3 : |(m : ℝ) * l j| ≤ |(m : ℝ) * l j - b m j| + |(b m j : ℝ)| := by
    have := abs_add_le ((m : ℝ) * l j - b m j) (b m j)
    simpa using this
  rw [abs_mul, Nat.abs_cast] at h3
  linarith

theorem eq_of_sum_eq (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    {l l' : ι → ℝ} (hl : l - l' ∈ fracMult σ α ℓ)
    (hs : ∑ j, (l j : ℂ) * ℓ j = ∑ j, (l' j : ℂ) * ℓ j) : l = l' := by
  obtain ⟨γ, -, he, hlog⟩ := hl
  have h0 : ∑ j, ((l - l') j : ℂ) * ℓ j = 0 := by
    simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib, hs, sub_self]
  have hγ : γ = 1 := by
    rw [h0, Complex.exp_zero] at he
    exact σ.injective (he.symm.trans (map_one σ).symm)
  refine sub_eq_zero.mp (eq_zero_of_null σ α ℓ hℓ hind _ h0 fun v ↦ ?_)
  rw [← hlog v, hγ, map_one, Real.log_one]

theorem relIndex_ne_zero (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ) :
    (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0 := by
  set Λ := fracMult σ α ℓ with hΛ
  set S : Set (ι → ℝ) := {l | l ∈ Λ ∧ ∀ j, |l j| ≤ 1} with hS
  have hSf : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun l ↦ ∑ j, (l j : ℂ) * ℓ j)
      ((finite_logs σ (∑ j, (‖ℓ j‖ + logHeight₁ (α j)))).subset ?_) ?_
    · rintro _ ⟨l, ⟨hl, hl1⟩, rfl⟩
      exact mem_logs σ α ℓ hℓ hl l hl1 rfl fun _ ↦ rfl
    · intro l hl l' hl' h
      exact eq_of_sum_eq σ α ℓ hℓ hind (Λ.sub_mem hl.1 hl'.1) h
  have : Finite S := hSf
  have hfin : Finite (Λ ⧸ (intLattice ι).addSubgroupOf Λ) := by
    refine Finite.of_surjective
      (fun s : S ↦ (QuotientAddGroup.mk ⟨s.1, s.2.1⟩ : Λ ⧸ (intLattice ι).addSubgroupOf Λ)) ?_
    intro q
    obtain ⟨⟨l, hl⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hint : (fun j ↦ ((⌊l j⌋ : ℤ) : ℝ)) ∈ intLattice ι := fun j ↦ ⟨_, rfl⟩
    have hint' := intLattice_le_fracMult σ α ℓ hℓ hint
    refine ⟨⟨l - fun j ↦ ((⌊l j⌋ : ℤ) : ℝ), Λ.sub_mem hl hint', fun j ↦ ?_⟩, ?_⟩
    · show |l j - ⌊l j⌋| ≤ 1
      rw [abs_of_nonneg (by linarith [Int.floor_le (l j)])]
      linarith [Int.lt_floor_add_one (l j)]
    · rw [QuotientAddGroup.eq]
      show -(l - fun j ↦ ((⌊l j⌋ : ℤ) : ℝ)) + l ∈ intLattice ι
      simpa using hint
  exact AddSubgroup.index_ne_zero_of_finite

end Matveev.FracLattice
end
