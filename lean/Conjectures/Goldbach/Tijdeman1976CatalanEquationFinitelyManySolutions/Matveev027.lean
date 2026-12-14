import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev014
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev021
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev022
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev025
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev026
import Mathlib.Analysis.SpecialFunctions.Exp

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.Assembly20 -/
section
open Real

namespace Matveev

lemma exp_053_le' : exp 0.53 ≤ 1.705 := by
  have h := exp_bound_div_one_sub_of_interval (x := 0.01325) (by norm_num) (by norm_num)
  have e : exp 0.53 = exp 0.01325 ^ 40 := by rw [← exp_nat_mul]; norm_num
  rw [e]
  calc exp 0.01325 ^ 40 ≤ (1 / (1 - 0.01325)) ^ 40 := by gcongr
    _ ≤ 1.705 := by norm_num

namespace MData

variable {P : MData}

theorem Valid.lam_bound (hP : P.Valid) {y : ℝ}
    (h : y ≤ -(Cn P.n P.κ * C0 P.n P.D * W0 P.B P.D * P.D ^ 2 * P.Ω)) :
    y < -(1.14 * (2 ^ (P.n + 1) * ((2 * (P.n : ℝ) + 1) / P.κ + 2) * P.D * P.G)) := by
  have hκ0 : P.κ ≠ 0 := by rcases hP.hκ with h | h <;> rw [h] <;> norm_num
  have hκ : (0 : ℝ) < P.κ := by exact_mod_cast Nat.pos_of_ne_zero hκ0
  have hn : (2 : ℝ) ≤ P.n := by exact_mod_cast hP.hn
  have hE := exp_053_le'
  have hE0 := exp_pos 0.53
  set c := (P.κ : ℝ) * ((P.n : ℝ) + 2.1) * exp 0.53 with hc
  have hc0 : 0 < c := by positivity
  have hCn : Cn P.n P.κ = 2 ^ (P.n + 2) * (2 * P.n + 1 + 2 * P.κ) * (P.n + 2) * P.xi / c := by
    rw [eq_div_iff hc0.ne']; exact Cn_mul_eq P.n P.κ hκ0
  set Z := 2 ^ (P.n + 1) * (2 * (P.n : ℝ) + 1 + 2 * P.κ) * P.xi * C0 P.n P.D * W0 P.B P.D *
    P.D ^ 2 * P.Ω with hZ
  have hZ0 : 0 < Z := by
    have := hP.xi_pos; have := hP.C0_pos; have := hP.W0_pos; have := hP.hΩ
    have : (0 : ℝ) < P.D := by linarith [hP.hD]
    positivity
  have hL : 1.14 * (2 ^ (P.n + 1) * ((2 * (P.n : ℝ) + 1) / P.κ + 2) * P.D * P.G) =
      1.14 * Z / P.κ := by
    rw [hP.G_eq, hZ]; field_simp
  have hR : Cn P.n P.κ * C0 P.n P.D * W0 P.B P.D * P.D ^ 2 * P.Ω = 2 * (P.n + 2) * Z / c := by
    rw [hCn, hZ, pow_succ]; field_simp
  have key : 1.14 * c < 2 * ((P.n : ℝ) + 2) * P.κ := by
    have h1 : c ≤ P.κ * ((P.n : ℝ) + 2.1) * 1.705 := by
      rw [hc]; exact mul_le_mul_of_nonneg_left hE (by positivity)
    nlinarith
  have hlt : 1.14 * Z / P.κ < 2 * (P.n + 2) * Z / c := by
    rw [div_lt_div_iff₀ hκ hc0]
    have := mul_lt_mul_of_pos_left key hZ0
    nlinarith
  rw [hL]
  rw [hR] at h
  linarith

end MData

end Matveev
end

/- Matveev.Cited.MatveevLemma81 -/
section
open Polynomial Real

namespace Matveev

theorem matveev_lemma81 (H : ℕ) (hH : 1 ≤ H) (m₀ L₀ : ℕ) :
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ exp (1.03883 * H * m₀) ∧
      ∀ (x : ℤ) (l : ℕ), l ≤ L₀ → ∀ m ≤ m₀,
        ∃ k : ℤ, (d : ℚ) * (hasseDeriv m (genBinom ℚ H l)).eval (x : ℚ) = k := by
  refine ⟨Nat.lcmUpto H ^ m₀, pow_pos (Nat.lcmUpto_pos H) _, ?_, fun x l _ m hm ↦ ?_⟩
  · have hL : (0 : ℝ) < Nat.lcmUpto H := Nat.cast_pos.mpr (Nat.lcmUpto_pos H)
    rw [Nat.cast_pow, ← exp_log (pow_pos hL m₀), log_pow, ← Chebyshev.psi_eq_log_lcmUpto,
      exp_le_exp, mul_comm (m₀ : ℝ)]
    exact mul_le_mul_of_nonneg_right (rosser_schoenfeld_psi H) (Nat.cast_nonneg m₀)
  · obtain ⟨k, hk⟩ := LcmHasse.lcm_pow_mul_hasseDeriv hH l m x
    refine ⟨(Nat.lcmUpto H : ℤ) ^ (m₀ - m) * k, ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left, Nat.cast_pow, pow_add, Int.cast_mul, ← hk, Int.cast_pow,
      Int.cast_natCast]
    ring

end Matveev
end

/- Matveev.Cited.MatveevProp51 -/
section
open NumberField Height Real

namespace Matveev

theorem matveev_prop51_index {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j) :
    (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0 ∧
      1 < (∏ j, A j) * xi0 (Fintype.card ι) (chi σ) *
        ((Module.finrank ℚ K : ℝ) / (intLattice ι).relIndex (fracMult σ α ℓ)) *
        log (exp (4 + Fintype.card ι) * (Module.finrank ℚ K : ℝ)) :=
  IndexBound.index σ α ℓ hℓ hind A hA

lemma xi0_nonneg (ν χ : ℕ) : 0 ≤ xi0 ν χ := by
  unfold xi0; split_ifs <;> positivity

theorem matveev_prop51 {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j) :
    1 < (∏ j, A j) * xi0 (Fintype.card ι) (chi σ) * (Module.finrank ℚ K : ℝ) *
      log (exp (4 + Fintype.card ι) * (Module.finrank ℚ K : ℝ)) := by
  obtain ⟨hN, h⟩ := matveev_prop51_index σ α ℓ hℓ hind A hA
  set N := (intLattice ι).relIndex (fracMult σ α ℓ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hD : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hA0 : 0 ≤ ∏ j, A j := Finset.prod_nonneg fun j _ ↦ (norm_nonneg _).trans (hA j).2
  have hlog : 0 ≤ log (exp (4 + Fintype.card ι) * (Module.finrank ℚ K : ℝ)) := by
    rw [log_mul (exp_pos _).ne' (by linarith), log_exp]
    have := log_nonneg hD
    positivity
  have hDN : (Module.finrank ℚ K : ℝ) / N ≤ Module.finrank ℚ K :=
    div_le_self (by linarith) hN1
  have h0 : 0 ≤ (∏ j, A j) * xi0 (Fintype.card ι) (chi σ) :=
    mul_nonneg hA0 (xi0_nonneg _ _)
  calc 1 < _ := h
    _ ≤ (∏ j, A j) * xi0 (Fintype.card ι) (chi σ) * (Module.finrank ℚ K : ℝ) *
          log (exp (4 + Fintype.card ι) * (Module.finrank ℚ K : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDN h0) hlog

end Matveev
end

/- Matveev.Lemma142 -/
section
open Real NumberField Height

namespace Matveev

lemma xi0_pred_le (n κ : ℕ) (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    3.1 * xi0 (n - 1) κ ≤ xi0 n κ := by
  rcases Nat.lt_or_ge n 3 with h | h
  · obtain rfl : n = 2 := by omega
    rcases hκ with rfl | rfl <;> norm_num [xi0]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hκ0 : (0 : ℝ) < κ := by rcases hκ with rfl | rfl <;> norm_num
    simp only [Nat.add_sub_cancel, xi0, show m ≠ 0 by omega, show m ≠ 1 by omega,
      show m + 1 ≠ 0 by omega, show m + 1 ≠ 1 by omega, ↓reduceIte]
    push_cast
    have hm : (m : ℝ) ^ κ ≤ ((m : ℝ) + 1) ^ κ :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) κ
    calc 3.1 * (3.1 ^ m * (m : ℝ) ^ κ / κ) = 3.1 ^ (m + 1) * ((m : ℝ) ^ κ / κ) := by ring
      _ ≤ 3.1 ^ (m + 1) * (((m : ℝ) + 1) ^ κ / κ) := by gcongr
      _ = _ := by ring

namespace MData

variable {P : MData}

theorem Valid.lemma142_numeric (hP : P.Valid) {a : ℝ}
    (ha : a ≤ P.Ω * xi0 (P.n - 1) P.κ * P.D * log (exp ((P.n : ℝ) + 3) * P.D)) :
    log P.D / 2 + a ≤ 0.3 * P.e1 * P.G := by
  have hD0 : 0 < P.D := by linarith [hP.hD]
  have h51 := hP.h51
  rw [log_mul (exp_pos _).ne' hD0.ne', log_exp] at h51 ha
  have hC := hP.C0_ge
  have hW' : 2.25 * (P.n : ℝ) + 13 + 2 * log P.D ≤ W0 P.B P.D := by
    have := hP.h63; have := hP.logn; linarith
  have hl0 : 0 ≤ log P.D := hP.logD
  have hn := hP.n_ge
  have hξ0 := xi0_pos P.n P.κ hP.hκ
  have hpred := xi0_pred_le P.n P.κ hP.hn hP.hκ
  have hΩ := hP.hΩ
  set l := log P.D with hl
  set X := xi0 P.n P.κ * P.D * P.Ω with hX
  have hX0 : 0 < X := by positivity
  
  have hX1 : 1 < X * (4 + P.n + l) := by
    have hN := hP.N_ge
    have hN0 : (0 : ℝ) < P.N := by linarith
    have e : P.Ω * xi0 P.n P.κ * (P.D / P.N) * (4 + P.n + l) = X * (4 + P.n + l) / P.N := by
      rw [hX]; field_simp
    rw [e, lt_div_iff₀ hN0] at h51
    linarith
  
  have hG : 0.3 * P.e1 * P.G = 0.15 * X * (C0 P.n P.D * W0 P.B P.D) := by
    rw [hP.G_eq]
    have h := hP.e1_mul_xi
    calc 0.3 * P.e1 * (C0 P.n P.D * W0 P.B P.D * P.xi * P.D * P.Ω)
        = 0.3 * (P.e1 * P.xi) * C0 P.n P.D * W0 P.B P.D * P.D * P.Ω := by ring
      _ = _ := by rw [h, hX]; ring
  
  have ha' : a ≤ X * (P.n + 3 + l) / 3.1 := by
    have hpos : 0 ≤ P.Ω * P.D * (P.n + 3 + l) := by positivity
    calc a ≤ P.Ω * xi0 (P.n - 1) P.κ * P.D * (P.n + 3 + l) := ha
      _ = xi0 (P.n - 1) P.κ * (P.Ω * P.D * (P.n + 3 + l)) := by ring
      _ ≤ (xi0 P.n P.κ / 3.1) * (P.Ω * P.D * (P.n + 3 + l)) := by
          gcongr; rw [le_div_iff₀ (by norm_num)]; linarith
      _ = _ := by rw [hX]; ring
  have hCW : (4.4 * (P.n : ℝ) + 7 + 2 * l) * (2.25 * P.n + 13 + 2 * l) ≤
      C0 P.n P.D * W0 P.B P.D := mul_le_mul hC hW' (by positivity) (by linarith)
  have hpoly : l / 2 * (4 + P.n + l) + (P.n + 3 + l) / 3.1 ≤
      0.15 * ((4.4 * (P.n : ℝ) + 7 + 2 * l) * (2.25 * P.n + 13 + 2 * l)) := by
    have h1 := mul_nonneg hl0 (by linarith : (0 : ℝ) ≤ P.n)
    have h2 := sq_nonneg l
    have h3 := sq_nonneg (P.n : ℝ)
    have e : (P.n + 3 + l) / 3.1 = (P.n + 3 + l) * (10 / 31) := by ring
    rw [e]
    nlinarith
  have hl2 : l / 2 ≤ l / 2 * (X * (4 + P.n + l)) :=
    le_mul_of_one_le_right (by positivity) hX1.le
  rw [hG]
  calc l / 2 + a ≤ l / 2 * (X * (4 + P.n + l)) + X * (P.n + 3 + l) / 3.1 := by linarith
    _ = X * (l / 2 * (4 + P.n + l) + (P.n + 3 + l) / 3.1) := by ring
    _ ≤ X * (0.15 * ((4.4 * (P.n : ℝ) + 7 + 2 * l) * (2.25 * P.n + 13 + 2 * l))) :=
        mul_le_mul_of_nonneg_left hpoly hX0.le
    _ ≤ X * (0.15 * (C0 P.n P.D * W0 P.B P.D)) := by gcongr
    _ = 0.15 * X * (C0 P.n P.D * W0 P.B P.D) := by ring

theorem Valid.lemma142 (hP : P.Valid) {K : Type*} [Field K] [NumberField K] {ι : Type*}
    [Fintype ι] (α : ι → K) (hdisc : DiscBound K α)
    (hD : P.D = Module.finrank ℚ K) {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ j, logHeight₁ (α j) ≤ a)
    (haB : a ≤ P.Ω * xi0 (P.n - 1) P.κ * P.D * log (exp ((P.n : ℝ) + 3) * P.D)) :
    log |(discr K : ℝ)| / (2 * P.D) ≤ 0.3 * P.e1 * P.G := by
  have hM := hdisc a ha0 ha
  rw [← hD] at hM
  have hN := hP.lemma142_numeric haB
  have hD0 : 0 < P.D := by linarith [hP.hD]
  rw [div_le_iff₀ (by positivity)]
  have : P.D * log P.D + 2 * (P.D - 1) * a ≤ 2 * P.D * (log P.D / 2 + a) := by nlinarith
  nlinarith

end MData

end Matveev
end
