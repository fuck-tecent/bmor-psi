import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev001
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev004
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev005
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.Cited.Matveev1Lemma51 -/
section
open MeasureTheory

namespace Matveev

def solidW0 {ι : Type*} [Fintype ι] (ℓ : ι → ℂ) (A : ι → ℝ) (L η : ℝ) : Set (ι → ℝ) :=
  {w | (∀ j, |w j| ≤ L / (2 * A j)) ∧ ‖∑ j, (w j : ℂ) * ℓ j‖ ≤ L / η}

theorem matveev1_lemma51 {ι : Type*} [Fintype ι] (ℓ : ι → ℂ) (A : ι → ℝ)
    (hA : ∀ j, 0 < A j) (hℓA : ∀ j, ‖ℓ j‖ ≤ A j) (χ : ℕ) (hχ : χ = 1 ∨ χ = 2)
    (hreal : χ = 1 → ∀ j, (ℓ j).im = 0) {L η : ℝ} (hL : 0 < L)
    (hη : 2 / (Fintype.card ι : ℝ) ≤ η) :
    ENNReal.ofReal (((Fintype.card ι : ℝ) / 2 * η)⁻¹ ^ χ * (L ^ Fintype.card ι / ∏ j, A j)) ≤
      volume (solidW0 ℓ A L η) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hn
  · have hχ0 : χ ≠ 0 := by omega
    simp [h0, hχ0]
  set n := Fintype.card ι
  set e : ι ≃ Fin n := Fintype.equivFin ι
  have hpres := volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) e
  have hprod : ∏ j, A (e.symm j) = ∏ j, A j := e.symm.prod_comp A
  
  have key : ENNReal.ofReal (((n : ℝ) / 2 * η)⁻¹ ^ χ * (L ^ n / ∏ j, A j)) ≤
      volume {w : Fin n → ℝ | (∀ j, |w j| ≤ L / (2 * A (e.symm j))) ∧
        ‖∑ j, (w j : ℂ) * ℓ (e.symm j)‖ ≤ L / η} := by
    rcases hχ with rfl | rfl
    · have h := SectionVolume.volume_small_box hn (fun j ↦ (ℓ (e.symm j)).re)
        (fun j ↦ A (e.symm j)) (fun j ↦ hA _)
        (fun j ↦ (Complex.abs_re_le_norm _).trans (hℓA _)) hL hη
      rw [Module.finrank_self, hprod] at h
      refine h.trans_eq ?_
      congr 1
      ext w
      have hsum : ∑ j, (w j : ℂ) * ℓ (e.symm j) =
          ((∑ j, w j • (ℓ (e.symm j)).re : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_eq_mul, Complex.ofReal_mul]
        congr 1
        exact Complex.ext rfl (by simpa using hreal rfl _)
      simp only [Set.mem_ofPred_eq, hsum, Complex.norm_real]
    · have h := SectionVolume.volume_small_box hn (fun j ↦ ℓ (e.symm j))
        (fun j ↦ A (e.symm j)) (fun j ↦ hA _) (fun j ↦ hℓA _) hL hη
      rw [Complex.finrank_real_complex, hprod] at h
      simpa only [Complex.real_smul] using h
  refine key.trans_eq ?_
  rw [← hpres.measure_preimage_equiv]
  congr 1
  ext w
  have hw : ∀ j, MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e w j = w (e.symm j) := by
    intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
  simp only [solidW0, Set.mem_preimage, Set.mem_ofPred_eq, hw]
  rw [e.symm.forall_congr_left, e.symm.sum_comp (fun i ↦ (w i : ℂ) * ℓ i)]
  simp

end Matveev
end

/- Matveev.ContractNumerics -/
section
open Real

namespace Matveev

lemma rpow_five_half (x : ℝ) (hx : 0 < x) : x ^ (5.5 : ℝ) = x ^ (3.5 : ℝ) * x ^ 2 := by
  rw [show (5.5 : ℝ) = 3.5 + ((2 : ℕ) : ℝ) by norm_num, Real.rpow_add hx, Real.rpow_natCast]

lemma rpow_four_half (x : ℝ) (hx : 0 < x) : x ^ (4.5 : ℝ) = x ^ (3.5 : ℝ) * x := by
  rw [show (4.5 : ℝ) = 3.5 + ((1 : ℕ) : ℝ) by norm_num, Real.rpow_add hx, Real.rpow_natCast,
    pow_one]

lemma C1_one (m : ℕ) (hm : 1 ≤ m) :
    C1 m 1 = exp 1 / 2 * 30 ^ (m + 3) * (m : ℝ) ^ (4.5 : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [C1, rpow_four_half _ hm0]
  push_cast
  ring

lemma C1_le_quarter {m χ : ℕ} (hm : 1 ≤ m) (hχ : χ = 1 ∨ χ = 2) :
    C1 m χ ≤ exp 1 ^ 2 / 4 * 30 ^ (m + 3) * (m : ℝ) ^ (5.5 : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he : (2 : ℝ) < exp 1 := by have := exp_one_gt_d9; linarith
  have hZ : (0 : ℝ) ≤ 30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ) := by positivity
  rw [rpow_five_half _ hm0]
  rcases hχ with rfl | rfl
  · have key : exp 1 * m / 2 ≤ exp 1 ^ 2 / 4 * (m : ℝ) ^ 2 := by
      have h2 : 2 ≤ exp 1 * m := by nlinarith
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ exp 1 * m)
      nlinarith
    calc C1 m 1 = (exp 1 * m / 2) * (30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ)) := by
          rw [C1]; push_cast; ring
      _ ≤ (exp 1 ^ 2 / 4 * (m : ℝ) ^ 2) * (30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ)) :=
          mul_le_mul_of_nonneg_right key hZ
      _ = _ := by ring
  · have key : 1 / 2 * (exp 1 * m / 2) ^ 2 ≤ exp 1 ^ 2 / 4 * (m : ℝ) ^ 2 := by nlinarith
    calc C1 m 2 = (1 / 2 * (exp 1 * m / 2) ^ 2) * (30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ)) := by
          rw [C1]; push_cast; ring
      _ ≤ (exp 1 ^ 2 / 4 * (m : ℝ) ^ 2) * (30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ)) :=
          mul_le_mul_of_nonneg_right key hZ
      _ = _ := by ring

lemma C1_le_eighth {m χ : ℕ} (hm : 2 ≤ m) (hχ : χ = 1 ∨ χ = 2) :
    C1 m χ ≤ exp 1 ^ 2 / 8 * 30 ^ (m + 3) * (m : ℝ) ^ (5.5 : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have he : (2 : ℝ) < exp 1 := by have := exp_one_gt_d9; linarith
  have hZ : (0 : ℝ) ≤ 30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ) := by positivity
  rw [rpow_five_half _ hm0]
  rcases hχ with rfl | rfl
  · have key : exp 1 * m / 2 ≤ exp 1 ^ 2 / 8 * (m : ℝ) ^ 2 := by
      have h4 : 4 ≤ exp 1 * m := by nlinarith
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ exp 1 * m)
      nlinarith
    calc C1 m 1 = (exp 1 * m / 2) * (30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ)) := by
          rw [C1]; push_cast; ring
      _ ≤ (exp 1 ^ 2 / 8 * (m : ℝ) ^ 2) * (30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ)) :=
          mul_le_mul_of_nonneg_right key hZ
      _ = _ := by ring
  · exact le_of_eq (by rw [C1]; push_cast; ring)

lemma pow_mix {a d k : ℕ} (hd : 1 ≤ d) (h : a + d = k) :
    (30 : ℝ) ^ a * 6.25 ^ d * 30 ≤ 30 ^ k * 6.25 := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  subst h
  have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6.25) (by norm_num : (6.25 : ℝ) ≤ 30) d'
  calc (30 : ℝ) ^ a * 6.25 ^ (d' + 1) * 30 = (30 ^ a * 30 * 6.25) * 6.25 ^ d' := by ring
    _ ≤ (30 ^ a * 30 * 6.25) * 30 ^ d' := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 30 ^ (a + (d' + 1)) * 6.25 := by ring

lemma six_pow_le (n : ℕ) : (6.25 : ℝ) ^ n ≤ 30 ^ n :=
  pow_le_pow_left₀ (by norm_num) (by norm_num) n

theorem num_complex {n m d : ℕ} (hn : 1 ≤ n) (hmd : m + d = n + 1) (hm : 1 ≤ m) {χ : ℕ}
    (hχ : χ = 1 ∨ χ = 2) :
    C1 m χ * π * 6.25 ^ d + log 2 * 6.25 ^ n ≤ 3 * 30 ^ (n + 4) * ((n : ℝ) + 1) ^ (5.5 : ℝ) := by
  have he := exp_one_lt_d9
  have he' := exp_one_gt_d9
  have hpi := pi_lt_d2
  have hl2 := log_two_lt_d9
  have hl20 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith
  have hNr : (1 : ℝ) ≤ N ^ (5.5 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hmN : (m : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : m ≤ n + 1)
  have hmr : (m : ℝ) ^ (5.5 : ℝ) ≤ N ^ (5.5 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hmN (by norm_num)
  set W : ℝ := 30 ^ (n + 4) * N ^ (5.5 : ℝ) with hW
  have h30 : (30 : ℝ) ^ (n + 4) = 30 ^ n * 810000 := by rw [pow_add]; norm_num
  have hlog : log 2 * 6.25 ^ n ≤ 0.01 * W := by
    have h1 := six_pow_le n
    have h2 : (0 : ℝ) ≤ 30 ^ n := by positivity
    have h3 : 30 ^ n * 810000 ≤ 30 ^ (n + 4) * N ^ (5.5 : ℝ) := by
      rw [← h30]; exact le_mul_of_one_le_right (by positivity) hNr
    rw [hW]; nlinarith
  have hπ0 : (0 : ℝ) < π := pi_pos
  have he2 : exp 1 ^ 2 < 7.39 := by nlinarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · 
    obtain rfl : m = n + 1 := by omega
    have hC := C1_le_eighth (m := n + 1) (by omega) hχ
    push_cast at hC
    rw [← hN] at hC
    have hC' : C1 (n + 1) χ * π ≤ exp 1 ^ 2 / 8 * W * π := by
      rw [hW]; refine mul_le_mul_of_nonneg_right ?_ hπ0.le
      calc C1 (n + 1) χ ≤ exp 1 ^ 2 / 8 * 30 ^ (n + 1 + 3) * N ^ (5.5 : ℝ) := hC
        _ = _ := by ring
    have hW0 : 0 ≤ W := by positivity
    have : exp 1 ^ 2 / 8 * W * π ≤ 2.91 * W := by
      have : exp 1 ^ 2 / 8 * π ≤ 2.91 := by nlinarith
      nlinarith
    rw [pow_zero, mul_one]
    linarith
  · have hC := C1_le_quarter hm hχ
    have hmix := pow_mix (a := m + 3) (d := d) (k := n + 4) hd (by omega)
    have h30m : (0 : ℝ) ≤ 30 ^ (m + 3) := by positivity
    have hW0 : 0 ≤ W := by positivity
    
    have h1 : C1 m χ * 6.25 ^ d ≤ exp 1 ^ 2 / 4 * (6.25 / 30) * W := by
      have hC2 : C1 m χ ≤ exp 1 ^ 2 / 4 * 30 ^ (m + 3) * N ^ (5.5 : ℝ) :=
        hC.trans (mul_le_mul_of_nonneg_left hmr (by positivity))
      have h6 : (0 : ℝ) ≤ 6.25 ^ d := by positivity
      have hmix' : (30 : ℝ) ^ (m + 3) * 6.25 ^ d ≤ 30 ^ (n + 4) * (6.25 / 30) := by
        have := hmix; linarith
      calc C1 m χ * 6.25 ^ d ≤ (exp 1 ^ 2 / 4 * 30 ^ (m + 3) * N ^ (5.5 : ℝ)) * 6.25 ^ d :=
            mul_le_mul_of_nonneg_right hC2 h6
        _ = exp 1 ^ 2 / 4 * N ^ (5.5 : ℝ) * (30 ^ (m + 3) * 6.25 ^ d) := by ring
        _ ≤ exp 1 ^ 2 / 4 * N ^ (5.5 : ℝ) * (30 ^ (n + 4) * (6.25 / 30)) :=
            mul_le_mul_of_nonneg_left hmix' (by positivity)
        _ = _ := by rw [hW]; ring
    have h2 : C1 m χ * π * 6.25 ^ d ≤ exp 1 ^ 2 / 4 * (6.25 / 30) * W * π := by
      calc C1 m χ * π * 6.25 ^ d = (C1 m χ * 6.25 ^ d) * π := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hπ0.le
    have : exp 1 ^ 2 / 4 * (6.25 / 30) * W * π ≤ 1.3 * W := by
      have : exp 1 ^ 2 / 4 * (6.25 / 30) * π ≤ 1.3 := by nlinarith
      nlinarith
    linarith

theorem num_real {n m d : ℕ} (hn : 1 ≤ n) (hmd : m + d = n) (hm : 1 ≤ m) :
    C1 m 1 * 6.25 ^ d + log 2 * 6.25 ^ n ≤ 1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) := by
  have he := exp_one_lt_d9
  have hl2 := log_two_lt_d9
  have hl20 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNr : (1 : ℝ) ≤ (n : ℝ) ^ (4.5 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hmr : (m : ℝ) ^ (4.5 : ℝ) ≤ (n : ℝ) ^ (4.5 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : m ≤ n)) (by norm_num)
  set W : ℝ := 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) with hW
  have hW0 : 0 ≤ W := by positivity
  have h30 : (30 : ℝ) ^ (n + 3) = 30 ^ n * 27000 := by rw [pow_add]; norm_num
  have hlog : log 2 * 6.25 ^ n ≤ 0.001 * W := by
    have h1 := six_pow_le n
    have h2 : (0 : ℝ) ≤ 30 ^ n := by positivity
    have h3 : 30 ^ n * 27000 ≤ 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) := by
      rw [← h30]; exact le_mul_of_one_le_right (by positivity) hNr
    rw [hW]; nlinarith
  have hC : C1 m 1 ≤ exp 1 / 2 * 30 ^ (m + 3) * (n : ℝ) ^ (4.5 : ℝ) := by
    rw [C1_one m hm]
    exact mul_le_mul_of_nonneg_left hmr (by positivity)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : m = n := by omega
    rw [pow_zero, mul_one]
    have : exp 1 / 2 * 30 ^ (m + 3) * (m : ℝ) ^ (4.5 : ℝ) ≤ 1.36 * W := by
      rw [hW, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · have hmix := pow_mix (a := m + 3) (d := d) (k := n + 3) hd (by omega)
    have hmix' : (30 : ℝ) ^ (m + 3) * 6.25 ^ d ≤ 30 ^ (n + 3) * (6.25 / 30) := by
      have := hmix; linarith
    have h6 : (0 : ℝ) ≤ 6.25 ^ d := by positivity
    have h1 : C1 m 1 * 6.25 ^ d ≤ exp 1 / 2 * (6.25 / 30) * W := by
      calc C1 m 1 * 6.25 ^ d ≤ (exp 1 / 2 * 30 ^ (m + 3) * (n : ℝ) ^ (4.5 : ℝ)) * 6.25 ^ d :=
            mul_le_mul_of_nonneg_right hC h6
        _ = exp 1 / 2 * (n : ℝ) ^ (4.5 : ℝ) * (30 ^ (m + 3) * 6.25 ^ d) := by ring
        _ ≤ exp 1 / 2 * (n : ℝ) ^ (4.5 : ℝ) * (30 ^ (n + 3) * (6.25 / 30)) :=
            mul_le_mul_of_nonneg_left hmix' (by positivity)
        _ = _ := by rw [hW]; ring
    have : exp 1 / 2 * (6.25 / 30) * W ≤ 0.3 * W :=
      mul_le_mul_of_nonneg_right (by norm_num; linarith) hW0
    linarith

lemma big_complex (n : ℕ) :
    2 ≤ 3 * 30 ^ (n + 4) * ((n : ℝ) + 1) ^ (5.5 : ℝ) * 0.16 ^ n := by
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (5.5 : ℝ) :=
    Real.one_le_rpow (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith) (by norm_num)
  have h2 : (1 : ℝ) ≤ 30 ^ n * 0.16 ^ n := by
    rw [← mul_pow]; exact one_le_pow₀ (by norm_num)
  have h3 : (30 : ℝ) ^ (n + 4) = 30 ^ n * 810000 := by rw [pow_add]; norm_num
  rw [h3]
  have h4 : (0 : ℝ) ≤ 30 ^ n * 0.16 ^ n := by positivity
  nlinarith

lemma big_real {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ 1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) * 0.16 ^ n := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (4.5 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have h2 : (1 : ℝ) ≤ 30 ^ n * 0.16 ^ n := by
    rw [← mul_pow]; exact one_le_pow₀ (by norm_num)
  have h3 : (30 : ℝ) ^ (n + 3) = 30 ^ n * 27000 := by rw [pow_add]; norm_num
  rw [h3]
  have h4 : (0 : ℝ) ≤ 30 ^ n * 0.16 ^ n := by positivity
  nlinarith

end Matveev
end

/- Matveev.Cor23Numerics -/
section
open Real

namespace Matveev

lemma log_le_half (x : ℝ) (hx : 0 < x) : log x ≤ x / 2 - 0.3 := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < x / 2)
  rw [log_div hx.ne' (by norm_num)] at h
  have := log_two_lt_d9
  linarith

lemma succ_pow_le (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) ^ (n + 1) ≤ exp 1 * ((n : ℝ) + 1) * (n : ℝ) ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 + 1 / (n : ℝ)) ^ n ≤ exp 1 := by
    have : 1 + 1 / (n : ℝ) ≤ exp (1 / n) := by have := add_one_le_exp (1 / (n : ℝ)); linarith
    calc (1 + 1 / (n : ℝ)) ^ n ≤ (exp (1 / n)) ^ n := pow_le_pow_left₀ (by positivity) this n
      _ = exp 1 := by rw [← exp_nat_mul]; congr 1; field_simp
  calc ((n : ℝ) + 1) ^ (n + 1) = ((n : ℝ) + 1) * ((1 + 1 / (n : ℝ)) * n) ^ n := by
        rw [pow_succ, mul_comm]; congr 2; field_simp
    _ = ((n : ℝ) + 1) * (1 + 1 / (n : ℝ)) ^ n * (n : ℝ) ^ n := by rw [mul_pow]; ring
    _ ≤ ((n : ℝ) + 1) * exp 1 * (n : ℝ) ^ n := by gcongr
    _ = _ := by ring

lemma key_poly (x : ℝ) (hx : 2 ≤ x) :
    128 * 2.7182818286 * ((2 * x + 5) * (x + 2) * (x + 1)) * max 1 (x / 6) * (7.15 * x + 7) ≤
      27000 * 2.5 * x ^ 4 * (1 + 0.015 * x) := by
  rcases le_total x 6 with h6 | h6
  · rw [max_eq_left (by linarith)]
    nlinarith [sq_nonneg x, mul_pos (by linarith : (0 : ℝ) < x) (by linarith : (0 : ℝ) < x),
      pow_pos (by linarith : (0 : ℝ) < x) 3, pow_pos (by linarith : (0 : ℝ) < x) 4]
  · rw [max_eq_right (by linarith)]
    nlinarith [sq_nonneg x, mul_pos (by linarith : (0 : ℝ) < x) (by linarith : (0 : ℝ) < x),
      pow_pos (by linarith : (0 : ℝ) < x) 3, pow_pos (by linarith : (0 : ℝ) < x) 4,
      pow_pos (by linarith : (0 : ℝ) < x) 5]

lemma C0_one (m : ℕ) (hm : 1 ≤ m) : C0 m 1 = 4.4 * m + 7 + 5.5 * log m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [C0, mul_one, one_pow, mul_one, log_exp, mul_one,
    log_mul (exp_pos _).ne' (Real.rpow_pos_of_pos hm0 _).ne', log_exp, log_rpow hm0]

lemma C0_eq (m : ℕ) (hm : 1 ≤ m) {D : ℝ} (hD : 1 ≤ D) :
    C0 m D = 4.4 * m + 7 + 5.5 * log m + 2 * log D + log (1 + log D) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD0 : 0 < D := by linarith
  have hL : 1 ≤ 1 + log D := by have := log_nonneg hD; linarith
  have hlD : log (exp 1 * D) = 1 + log D := by rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]
  rw [C0, hlD, log_mul (by positivity) (by linarith), log_mul (by positivity) (by positivity),
    log_mul (exp_pos _).ne' (Real.rpow_pos_of_pos hm0 _).ne', log_exp, log_rpow hm0, log_pow]
  push_cast; ring

lemma C0_one_ge (m : ℕ) (hm : 1 ≤ m) : 3 ≤ C0 m 1 := by
  rw [C0_one m hm]
  have : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast hm)
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

lemma C0_le (m : ℕ) (hm : 1 ≤ m) {D : ℝ} (hD : 1 ≤ D) :
    C0 m D ≤ C0 m 1 * log (exp 1 * D) := by
  have hD0 : 0 < D := by linarith
  rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp, C0_eq m hm hD]
  have h3 := C0_one_ge m hm
  rw [C0_one m hm] at h3 ⊢
  have hlD : 0 ≤ log D := log_nonneg hD
  have hll : log (1 + log D) ≤ log D := by
    have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + log D); linarith
  nlinarith

lemma C0_nonneg (m : ℕ) (hm : 1 ≤ m) {D : ℝ} (hD : 1 ≤ D) : 0 ≤ C0 m D := by
  rw [C0_eq m hm hD]
  have : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast hm)
  have : 0 ≤ log D := log_nonneg hD
  have : 0 ≤ log (1 + log D) := log_nonneg (by linarith)
  positivity

lemma W0_le {B D : ℝ} (hB : 1 ≤ B) (hD : 1 ≤ D) (hBD : 1.5 * D * log (exp 1 * D) ≤ B) :
    W0 B D ≤ 2 * log (exp 1 * B) := by
  have hD0 : 0 < D := by linarith
  have hB0 : 0 < B := by linarith
  have hL : 1 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]; have := log_nonneg hD; linarith
  rw [W0, log_mul (exp_pos 1).ne' hB0.ne']
  rw [log_exp]
  calc log (1.5 * exp 1 * B * D * log (exp 1 * D))
      = log (exp 1 * B * (1.5 * D * log (exp 1 * D))) := by ring_nf
    _ ≤ log (exp 1 * B * B) := log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left hBD (by positivity))
    _ = 1 + 2 * log B := by
        rw [log_mul (by positivity) hB0.ne', log_mul (exp_pos 1).ne' hB0.ne', log_exp]; ring
    _ ≤ 2 * (1 + log B) := by have := log_nonneg hB; linarith

lemma W0_nonneg {B D : ℝ} (hB : 1 ≤ B) (hD : 1 ≤ D) : 0 ≤ W0 B D := by
  have hD0 : 0 < D := by linarith
  have hL : 1 ≤ log (exp 1 * D) := by
    rw [log_mul (exp_pos 1).ne' hD0.ne', log_exp]; have := log_nonneg hD; linarith
  have he : (2 : ℝ) ≤ exp 1 := by have := exp_one_gt_d9; linarith
  refine log_nonneg ?_
  have h1 : (1 : ℝ) ≤ 1.5 * exp 1 := by linarith
  have h2 : (1 : ℝ) ≤ 1.5 * exp 1 * B := one_le_mul_of_one_le_of_one_le h1 hB
  have h3 : (1 : ℝ) ≤ 1.5 * exp 1 * B * D := one_le_mul_of_one_le_of_one_le h2 hD
  exact one_le_mul_of_one_le_of_one_le h3 hL

lemma C1_ge {m χ : ℕ} (hm : 1 ≤ m) (hχ : χ = 1 ∨ χ = 2) : 24300 * 30 ^ m ≤ C1 m χ := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he : (2.7 : ℝ) ≤ exp 1 := by have := exp_one_gt_d9; linarith
  have hr : (1 : ℝ) ≤ (m : ℝ) ^ (3.5 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
  have hF : (0.9 : ℝ) ≤ (1 / (χ : ℝ)) * (exp 1 * m / 2) ^ χ := by
    rcases hχ with rfl | rfl
    · push_cast; nlinarith
    · push_cast
      have : (1.35 : ℝ) ≤ exp 1 * m / 2 := by nlinarith
      nlinarith
  have h30 : (30 : ℝ) ^ (m + 3) = 27000 * 30 ^ m := by rw [pow_add]; norm_num; ring
  have h0 : (0 : ℝ) ≤ 30 ^ m := by positivity
  rw [C1, h30]
  calc 24300 * (30 : ℝ) ^ m = 0.9 * (27000 * 30 ^ m) * 1 := by ring
    _ ≤ (1 / (χ : ℝ)) * (exp 1 * m / 2) ^ χ * (27000 * 30 ^ m) * (m : ℝ) ^ (3.5 : ℝ) := by
        gcongr

set_option maxHeartbeats 1000000 in

theorem two_Cn_le_C1 {m χ : ℕ} (hm : 2 ≤ m) (hχ : χ = 1 ∨ χ = 2) :
    2 * Cn m χ * max 1 ((m : ℝ) / 6) * C0 m 1 ≤ C1 m χ := by
  set x : ℝ := (m : ℝ) with hxdef
  have hx2 : (2 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hm
  have hx0 : 0 < x := by linarith
  have he1 := exp_one_lt_d9
  have he2 := exp_one_gt_d9
  have he0 : 0 < exp 1 := exp_pos 1
  set F : ℝ := (1 / (χ : ℝ)) * (exp 1 * x / 2) ^ χ with hF
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  set M : ℝ := max 1 (x / 6) with hM
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  set c0 : ℝ := C0 m 1 with hc0
  have hc0' : c0 ≤ 7.15 * x + 7 := by
    rw [hc0, C0_one m (by omega)]
    have := log_le_half x hx0
    rw [← hxdef]; linarith
  have hc00 : 0 ≤ c0 := le_trans (by norm_num) (C0_one_ge m (by omega))
  
  set K : ℝ := 16 * (1 / (m.factorial : ℝ)) * exp 1 ^ m * (2 * x + 1 + 2 * χ) * (x + 2) *
    (4 ^ (m + 1) * (x + 1) ^ (m + 1)) with hK
  have hCn : Cn m χ = F * K := by
    have hχ0 : (χ : ℝ) ≠ 0 := by rcases hχ with rfl | rfl <;> norm_num
    rw [Cn, hF, hK, mul_pow]
    field_simp
    rw [hxdef]
    ring
  have hC1 : C1 m χ = F * (27000 * 30 ^ m * x ^ (3.5 : ℝ)) := by
    rw [C1, hF, pow_add]; norm_num; ring
  
  have hst := Stirling.le_factorial_stirling m
  rw [← hxdef] at hst
  have hsq : 0 < √(2 * π * x) := Real.sqrt_pos.mpr (by positivity)
  have hfact : 1 / (m.factorial : ℝ) ≤ exp 1 ^ m / (√(2 * π * x) * x ^ m) := by
    rw [div_pow] at hst
    have hpos : 0 < √(2 * π * x) * (x ^ m / exp 1 ^ m) := by positivity
    calc 1 / (m.factorial : ℝ) ≤ 1 / (√(2 * π * x) * (x ^ m / exp 1 ^ m)) :=
          one_div_le_one_div_of_le hpos hst
      _ = exp 1 ^ m / (√(2 * π * x) * x ^ m) := by field_simp
  have hsp := succ_pow_le m (by omega)
  rw [← hxdef] at hsp
  have hχ5 : 2 * x + 1 + 2 * (χ : ℝ) ≤ 2 * x + 5 := by
    rcases hχ with rfl | rfl <;> norm_num <;> linarith
  have hKle : K ≤ 64 * exp 1 * (4 * exp 1 ^ 2) ^ m * ((2 * x + 5) * (x + 2) * (x + 1)) /
      √(2 * π * x) := by
    calc K ≤ 16 * (exp 1 ^ m / (√(2 * π * x) * x ^ m)) * exp 1 ^ m * (2 * x + 5) * (x + 2) *
          (4 ^ (m + 1) * (exp 1 * (x + 1) * x ^ m)) := by
          rw [hK]
          gcongr
      _ = 64 * exp 1 * (4 * exp 1 ^ 2) ^ m * ((2 * x + 5) * (x + 2) * (x + 1)) /
          √(2 * π * x) := by
          rw [mul_pow, ← pow_mul, pow_succ]
          field_simp
          ring
  
  have h4e : 4 * exp 1 ^ 2 * 1.015 ≤ 30 := by nlinarith
  have h30 : (4 * exp 1 ^ 2) ^ m * (1 + 0.015 * x) ≤ 30 ^ m := by
    have hb : 1 + (m : ℝ) * 0.015 ≤ (1 + 0.015) ^ m :=
      one_add_mul_le_pow (by norm_num) m
    calc (4 * exp 1 ^ 2) ^ m * (1 + 0.015 * x) ≤ (4 * exp 1 ^ 2) ^ m * (1 + 0.015) ^ m := by
          gcongr; rw [hxdef]; linarith
      _ = (4 * exp 1 ^ 2 * 1.015) ^ m := by
          rw [show (1 + 0.015 : ℝ) = 1.015 by norm_num, ← mul_pow]
      _ ≤ 30 ^ m := pow_le_pow_left₀ (by positivity) h4e m
  
  have hroot : 2.5 * x ^ 4 ≤ x ^ (3.5 : ℝ) * √(2 * π * x) := by
    have h2π : (2.5 : ℝ) ≤ √(2 * π) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have := pi_gt_d2; nlinarith
    rw [Real.sqrt_mul (by positivity) x, Real.sqrt_eq_rpow x]
    have : x ^ (3.5 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ 4 := by
      rw [← Real.rpow_add hx0, show (3.5 : ℝ) + 1 / 2 = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    calc 2.5 * x ^ 4 ≤ √(2 * π) * x ^ 4 := by gcongr
      _ = x ^ (3.5 : ℝ) * (√(2 * π) * x ^ (1 / 2 : ℝ)) := by rw [← this]; ring
  
  have hpoly := key_poly x hx2
  have hP0 : 0 ≤ (2 * x + 5) * (x + 2) * (x + 1) := by positivity
  have hpoly' : 128 * exp 1 * ((2 * x + 5) * (x + 2) * (x + 1)) * M * c0 ≤
      27000 * 2.5 * x ^ 4 * (1 + 0.015 * x) := by
    calc 128 * exp 1 * ((2 * x + 5) * (x + 2) * (x + 1)) * M * c0
        ≤ 128 * 2.7182818286 * ((2 * x + 5) * (x + 2) * (x + 1)) * M * (7.15 * x + 7) := by
          gcongr
      _ ≤ _ := hpoly
  
  have hmain : 2 * K * M * c0 ≤ 27000 * 30 ^ m * x ^ (3.5 : ℝ) := by
    have hE : (0 : ℝ) ≤ (4 * exp 1 ^ 2) ^ m := by positivity
    have step1 : 2 * K * M * c0 ≤ 2 * (64 * exp 1 * (4 * exp 1 ^ 2) ^ m *
        ((2 * x + 5) * (x + 2) * (x + 1)) / √(2 * π * x)) * M * c0 := by gcongr
    have step2 : 2 * (64 * exp 1 * (4 * exp 1 ^ 2) ^ m * ((2 * x + 5) * (x + 2) * (x + 1)) /
        √(2 * π * x)) * M * c0 =
        (4 * exp 1 ^ 2) ^ m * (128 * exp 1 * ((2 * x + 5) * (x + 2) * (x + 1)) * M * c0) /
          √(2 * π * x) := by ring
    have step3 : (4 * exp 1 ^ 2) ^ m * (128 * exp 1 * ((2 * x + 5) * (x + 2) * (x + 1)) * M * c0)
        ≤ (4 * exp 1 ^ 2) ^ m * (27000 * 2.5 * x ^ 4 * (1 + 0.015 * x)) :=
      mul_le_mul_of_nonneg_left hpoly' hE
    have step4 : (4 * exp 1 ^ 2) ^ m * (27000 * 2.5 * x ^ 4 * (1 + 0.015 * x)) ≤
        27000 * 30 ^ m * x ^ (3.5 : ℝ) * √(2 * π * x) := by
      calc (4 * exp 1 ^ 2) ^ m * (27000 * 2.5 * x ^ 4 * (1 + 0.015 * x))
          = 27000 * ((4 * exp 1 ^ 2) ^ m * (1 + 0.015 * x)) * (2.5 * x ^ 4) := by ring
        _ ≤ 27000 * 30 ^ m * (x ^ (3.5 : ℝ) * √(2 * π * x)) := by gcongr
        _ = _ := by ring
    rw [step2] at step1
    calc 2 * K * M * c0 ≤ _ := step1
      _ ≤ 27000 * 30 ^ m * x ^ (3.5 : ℝ) := by
          rw [div_le_iff₀ hsq]; exact step3.trans step4
  rw [hCn, hC1]
  calc 2 * (F * K) * M * c0 = F * (2 * K * M * c0) := by ring
    _ ≤ F * (27000 * 30 ^ m * x ^ (3.5 : ℝ)) := mul_le_mul_of_nonneg_left hmain hF0

end Matveev
end

/- Matveev.CramerCoeffs -/
section
open Finset

namespace Matveev

lemma exists_common_den {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ p : ι → ℤ, ∀ j, (p j : ℚ) = q j * N := by
  classical
  refine ⟨∏ j, (q j).den, prod_pos fun j _ ↦ (q j).den_pos,
    fun j ↦ (q j).num * ∏ i ∈ univ.erase j, ((q i).den : ℤ), fun j ↦ ?_⟩
  rw [← mul_prod_erase univ (fun i ↦ (q i).den) (mem_univ j)]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

lemma abs_det_mul_prod_le_colsum {m : Type*} [Fintype m] [DecidableEq m] (N : Matrix m m ℝ)
    (u : m → ℝ) (hu : ∀ k, 0 ≤ u k) :
    |N.det| * ∏ k, u k ≤ ∏ i, ∑ k, |N k i| * u k := by
  have hσ : ∀ σ : Equiv.Perm m, |(Equiv.Perm.sign σ • ∏ i, N (σ i) i : ℝ)| * ∏ k, u k =
      ∏ i, |N (σ i) i| * u (σ i) := by
    intro σ
    have hs : |(Equiv.Perm.sign σ • ∏ i, N (σ i) i : ℝ)| = |∏ i, N (σ i) i| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    rw [hs, ← Equiv.prod_comp σ u, abs_prod, ← prod_mul_distrib]
  have hnn : ∀ f : m → m, 0 ≤ ∏ i, |N (f i) i| * u (f i) := fun f ↦
    prod_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hu _)
  rw [Matrix.det_apply, prod_univ_sum, Fintype.piFinset_univ]
  calc |∑ σ : Equiv.Perm m, Equiv.Perm.sign σ • ∏ i, N (σ i) i| * ∏ k, u k
      ≤ (∑ σ : Equiv.Perm m, |(Equiv.Perm.sign σ • ∏ i, N (σ i) i : ℝ)|) * ∏ k, u k :=
        mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (prod_nonneg fun k _ ↦ hu k)
    _ = ∑ σ : Equiv.Perm m, ∏ i, |N (σ i) i| * u (σ i) := by
        rw [sum_mul]; exact sum_congr rfl fun σ _ ↦ hσ σ
    _ = ∑ f ∈ univ.map ⟨fun σ : Equiv.Perm m ↦ (σ : m → m), DFunLike.coe_injective⟩,
          ∏ i, |N (f i) i| * u (f i) := by rw [sum_map]; rfl
    _ ≤ ∑ f : m → m, ∏ i, |N (f i) i| * u (f i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun f _ _ ↦ hnn f

lemma linearIndependent_rat_of_int {ι κ : Type*} [Fintype κ] (Z : κ → ι → ℤ)
    (hZ : LinearIndependent ℤ Z) : LinearIndependent ℚ (fun i j ↦ (Z i j : ℚ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨N, hN, p, hp⟩ := exists_common_den g
  have hpz : ∑ i, p i • Z i = 0 := by
    funext j
    have := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    have h2 : ((∑ i, p i * Z i j : ℤ) : ℚ) = (∑ i, g i * (Z i j : ℚ)) * N := by
      push_cast; rw [sum_mul]; exact sum_congr rfl fun i _ ↦ by rw [hp i]; ring
    rw [this, zero_mul] at h2
    exact_mod_cast h2
  have := Fintype.linearIndependent_iff.mp hZ p hpz i
  have h3 := hp i
  rw [this, Int.cast_zero] at h3
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  exact (mul_eq_zero.mp h3.symm).resolve_right hN'

set_option maxHeartbeats 400000 in

theorem cramer_coeffs {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (Z : Fin r → ι → ℤ)
    (hZ : LinearIndependent ℤ Z) (b : ι → ℤ) (m₀ : ℤ) (m : Fin r → ℤ) (hm₀ : m₀ ≠ 0)
    (hrel : m₀ • b = ∑ i, m i • Z i) (j₀ : ι) (hb : b j₀ ≠ 0)
    (A : ι → ℝ) (hA : ∀ j, 0 < A j) (X : Fin r → ℝ) (hX : ∀ i, ∑ j, |(Z i j : ℝ)| * A j ≤ X i)
    (Xb : ℝ) (hXb : ∀ j, |(b j : ℝ)| * A j ≤ Xb) :
    ∃ (J : Finset ι) (c₀ : ℤ) (c : Fin r → ℤ), j₀ ∈ J ∧ J.card = r ∧ c₀ ≠ 0 ∧
      c₀ • b = ∑ i, c i • Z i ∧ |(c₀ : ℝ)| * ∏ j ∈ J, A j ≤ ∏ i, X i ∧
      ∀ i, |(c i : ℝ)| * X i * ∏ j ∈ J, A j ≤ r * Xb * ∏ i, X i := by
  classical
  
  let v : ι → (Fin r → ℚ) := fun j i ↦ (Z i j : ℚ)
  have hZq := linearIndependent_rat_of_int Z hZ
  have hspan : Submodule.span ℚ (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    have hfv : ∀ j, f (v j) = 0 := fun j ↦ hle (Submodule.subset_span ⟨j, rfl⟩)
    let y : Fin r → ℚ := fun i ↦ f (fun j ↦ if i = j then 1 else 0)
    have hfy : ∀ w : Fin r → ℚ, f w = ∑ i, w i * y i := by
      intro w; rw [LinearMap.pi_apply_eq_sum_univ f w]; simp [y]
    have hy : ∑ i, y i • (fun j ↦ (Z i j : ℚ)) = 0 := by
      funext j
      have := hfv j
      rw [hfy] at this
      simpa [v, mul_comm] using this
    have hy0 := Fintype.linearIndependent_iff.mp hZq y hy
    apply hf0
    refine LinearMap.ext fun w ↦ ?_
    rw [hfy]
    simp [hy0]
  
  have hrelj : ∀ j, m₀ * b j = ∑ i, m i * Z i j := by
    intro j
    have := congrFun hrel j
    simpa [Finset.sum_apply] using this
  have hv0 : v j₀ ≠ 0 := by
    intro h
    have hz : ∀ i, Z i j₀ = 0 := fun i ↦ by
      have := congrFun h i; simpa [v] using this
    have := hrelj j₀
    simp only [hz, mul_zero, sum_const_zero] at this
    exact mul_ne_zero hm₀ hb this
  
  obtain ⟨b₁, -, hj₀b, hsp, hind⟩ := exists_linearIndepOn_extension
    (LinearIndepOn.singleton (R := ℚ) hv0) (Set.subset_univ {j₀})
  set J : Finset ι := b₁.toFinset with hJdef
  have hJcoe : (J : Set ι) = b₁ := Set.coe_toFinset b₁
  have hj₀J : j₀ ∈ J := by rw [Set.mem_toFinset]; exact hj₀b rfl
  have hindJ : LinearIndependent ℚ (fun j : J ↦ v j) := by rw [← hJcoe] at hind; exact hind
  have hrangeJ : Set.range (fun j : J ↦ v j) = v '' (J : Set ι) := by ext x; simp
  have hJspan : Submodule.span ℚ (Set.range (fun j : J ↦ v j)) = ⊤ := by
    rw [hrangeJ, hJcoe, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hsp ⟨j, Set.mem_univ _, rfl⟩
  have hcard : J.card = r := by
    have := finrank_span_eq_card hindJ
    rw [hJspan, finrank_top, Module.finrank_fin_fun, Fintype.card_coe] at this
    exact this.symm
  
  let e : Fin r ≃ J := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hcard])
  let N : Matrix (Fin r) (Fin r) ℤ := fun k i ↦ Z i (e k)
  have hNdet : N.det ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    have hrow : LinearIndependent ℚ (fun k ↦ v (e k)) := hindJ.comp e e.injective
    have hsum : ∑ k, (y k : ℚ) • v (e k) = 0 := by
      funext i
      have := congrFun hy i
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, N] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v]
      exact_mod_cast this
    have := Fintype.linearIndependent_iff.mp hrow (fun k ↦ (y k : ℚ)) hsum
    apply hy0
    funext k
    exact_mod_cast this k
  
  let bJ : Fin r → ℤ := fun k ↦ b (e k)
  let c : Fin r → ℤ := N.cramer bJ
  have hc : Matrix.mulVec N c = N.det • bJ := Matrix.mulVec_cramer N bJ
  
  have hw : Matrix.mulVec N (m₀ • c - N.det • m) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hc]
    funext k
    have h1 := hrelj (e k)
    have h2 : (Matrix.mulVec N m) k = ∑ i, m i * Z i (e k) := by
      simp only [Matrix.mulVec, dotProduct, N]; exact sum_congr rfl fun i _ ↦ by ring
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, h2, ← h1, bJ]
    ring
  have hw0 : m₀ • c - N.det • m = 0 := by
    by_contra hne
    exact hNdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne, hw⟩)
  have hmc : ∀ i, m₀ * c i = N.det * m i := by
    intro i; have := congrFun hw0 i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at this; linarith
  have hrel' : N.det • b = ∑ i, c i • Z i := by
    funext j
    apply mul_left_cancel₀ hm₀
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    calc m₀ * (N.det * b j) = N.det * (m₀ * b j) := by ring
      _ = N.det * ∑ i, m i * Z i j := by rw [hrelj j]
      _ = ∑ i, (N.det * m i) * Z i j := by rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i, (m₀ * c i) * Z i j := sum_congr rfl fun i _ ↦ by rw [hmc i]
      _ = m₀ * ∑ i, c i * Z i j := by rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
  
  have hprodJ : ∏ k, A (e k) = ∏ j ∈ J, A j := by
    rw [Equiv.prod_comp e (fun j : J ↦ A j)]; exact prod_coe_sort J A
  have hsumJ : ∀ g : ι → ℝ, (∀ j, 0 ≤ g j) → ∑ k, g (e k) ≤ ∑ j, g j := by
    intro g hg
    rw [Equiv.sum_comp e (fun j : J ↦ g j), sum_coe_sort J g]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ J) fun j _ _ ↦ hg j
  have hAe : ∀ k, 0 ≤ A (e k) := fun k ↦ (hA _).le
  set F : Fin r → ℝ := fun i ↦ ∑ k, |((N k i : ℤ) : ℝ)| * A (e k) with hF
  have hF0 : ∀ i, 0 ≤ F i := fun i ↦ sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (hAe k)
  have hFX : ∀ i, F i ≤ X i := fun i ↦
    (hsumJ (fun j ↦ |(Z i j : ℝ)| * A j) fun j ↦ mul_nonneg (abs_nonneg _) (hA j).le).trans (hX i)
  have hX0 : ∀ i, 0 ≤ X i := fun i ↦ (hF0 i).trans (hFX i)
  have hdetR : ∀ M : Matrix (Fin r) (Fin r) ℤ,
      |(M.det : ℝ)| * ∏ k, A (e k) ≤ ∏ i, ∑ k, |((M k i : ℤ) : ℝ)| * A (e k) := by
    intro M
    have := abs_det_mul_prod_le_colsum ((Int.castRingHom ℝ).mapMatrix M) (fun k ↦ A (e k)) hAe
    rw [← RingHom.map_det] at this
    simpa using this
  refine ⟨J, N.det, c, hj₀J, hcard, hNdet, hrel', ?_, ?_⟩
  · rw [← hprodJ]
    exact (hdetR N).trans (prod_le_prod₀ (fun i _ ↦ hF0 i) fun i _ ↦ hFX i)
  · intro i
    have hS : ∑ k, |((bJ k : ℤ) : ℝ)| * A (e k) ≤ r * Xb := by
      calc ∑ k, |((bJ k : ℤ) : ℝ)| * A (e k) ≤ ∑ _k : Fin r, Xb := sum_le_sum fun k _ ↦ hXb _
        _ = r * Xb := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hupd : (fun i' ↦ ∑ k, |(((N.updateCol i bJ) k i' : ℤ) : ℝ)| * A (e k)) =
        Function.update F i (∑ k, |((bJ k : ℤ) : ℝ)| * A (e k)) := by
      funext i'
      by_cases h : i' = i
      · subst h; simp [Matrix.updateCol_apply]
      · simp [Matrix.updateCol_apply, h, hF]
    have h1 := hdetR (N.updateCol i bJ)
    rw [hupd, prod_update_of_mem (mem_univ i), sdiff_singleton_eq_erase,
      ← Matrix.cramer_apply] at h1
    have h2 : ∏ i' ∈ univ.erase i, F i' ≤ ∏ i' ∈ univ.erase i, X i' :=
      prod_le_prod₀ (fun i' _ ↦ hF0 i') fun i' _ ↦ hFX i'
    have h3 : |(c i : ℝ)| * ∏ k, A (e k) ≤ r * Xb * ∏ i' ∈ univ.erase i, X i' :=
      h1.trans (mul_le_mul hS h2 (prod_nonneg fun i' _ ↦ hF0 i')
        (le_trans (sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (hAe k)) hS))
    rw [hprodJ] at h3
    calc |(c i : ℝ)| * X i * ∏ j ∈ J, A j = X i * (|(c i : ℝ)| * ∏ j ∈ J, A j) := by ring
      _ ≤ X i * (r * Xb * ∏ i' ∈ univ.erase i, X i') := mul_le_mul_of_nonneg_left h3 (hX0 i)
      _ = r * Xb * (X i * ∏ i' ∈ univ.erase i, X i') := by ring
      _ = r * Xb * ∏ i, X i := by rw [mul_prod_erase _ X (mem_univ i)]

end Matveev
end
