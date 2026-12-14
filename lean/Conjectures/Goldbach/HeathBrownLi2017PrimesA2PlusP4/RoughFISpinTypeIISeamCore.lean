import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI2d
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.SpinReciprocityHBLi

/-!
# Seam Core: 2D Gauss Reduction, Enlarging Moduli, Fourier Inversion & Bilinear QLS (Pod 4)

Self-contained algebraic, geometric, Fourier, and QLS building blocks for the seam range
`L^(99/100) ≤ D ≤ L^(101/100)`:
1. 2D Gauss lattice reduction (`exists_gauss_reduced_basis`, `cramer_lattice_coords`,
   `card_congLattice_box_le`, `card_bad_t0_prime_sq_le`).
2. Enlarging moduli (`enlarging_moduli_single_d_le`) & exact reciprocity flip (`jacobiSym_seam_pair_flip`).
3. Gaussian Fourier inversion (`gaussian_fourier_id`, `gaussian_fourier_trunc_err`).
4. `boxPrimOdd`, `jacobi_line_l2_eq_pair_sum`, `card_pairs_z2Det_eq_le`.
5. `seam_line_param_iff` and `seam_dyadic_jacobi_bilinear_le`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical
open Complex Real MeasureTheory




/-! ### Section 1: 2D Gauss Lattice Basis Reduction on `Λ(q, t₀)` -/

/-- Squared Euclidean norm on `ℤ × ℤ`. -/
def z2NormSq (v : ℤ × ℤ) : ℤ := v.1 ^ 2 + v.2 ^ 2

/-- Inner product on `ℤ × ℤ`. -/
def z2Dot (v₁ v₂ : ℤ × ℤ) : ℤ := v₁.1 * v₂.1 + v₁.2 * v₂.2

/-- Determinant on `ℤ × ℤ`. -/
def z2Det (v₁ v₂ : ℤ × ℤ) : ℤ := v₁.1 * v₂.2 - v₁.2 * v₂.1

lemma z2NormSq_nonneg (v : ℤ × ℤ) : 0 ≤ z2NormSq v := by
  unfold z2NormSq; nlinarith [sq_nonneg v.1, sq_nonneg v.2]

lemma z2NormSq_pos_of_ne_zero {v : ℤ × ℤ} (hv : v ≠ (0, 0)) : 0 < z2NormSq v := by
  unfold z2NormSq
  by_contra h
  have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  exact hv (Prod.ext h1 h2)

lemma z2Det_sq_add_z2Dot_sq (v₁ v₂ : ℤ × ℤ) :
    z2Det v₁ v₂ ^ 2 + z2Dot v₁ v₂ ^ 2 = z2NormSq v₁ * z2NormSq v₂ := by
  unfold z2Det z2Dot z2NormSq; ring

/-- Congruence lattice membership `v ∈ Λ(q, t₀)` (`q ∣ (v.2 - t₀ * v.1)`). -/
def InCongLattice (q t₀ : ℕ) (v : ℤ × ℤ) : Prop :=
  (q : ℤ) ∣ (v.2 - (t₀ : ℤ) * v.1)

lemma inCongLattice_add {q t₀ : ℕ} {v₁ v₂ : ℤ × ℤ}
    (h₁ : InCongLattice q t₀ v₁) (h₂ : InCongLattice q t₀ v₂) :
    InCongLattice q t₀ (v₁.1 + v₂.1, v₁.2 + v₂.2) := by
  unfold InCongLattice at *
  have hid : (v₁.2 + v₂.2) - (t₀ : ℤ) * (v₁.1 + v₂.1) =
      (v₁.2 - (t₀ : ℤ) * v₁.1) + (v₂.2 - (t₀ : ℤ) * v₂.1) := by ring
  rw [hid]; exact dvd_add h₁ h₂

lemma inCongLattice_sub {q t₀ : ℕ} {v₁ v₂ : ℤ × ℤ}
    (h₁ : InCongLattice q t₀ v₁) (h₂ : InCongLattice q t₀ v₂) :
    InCongLattice q t₀ (v₁.1 - v₂.1, v₁.2 - v₂.2) := by
  unfold InCongLattice at *
  have hid : (v₁.2 - v₂.2) - (t₀ : ℤ) * (v₁.1 - v₂.1) =
      (v₁.2 - (t₀ : ℤ) * v₁.1) - (v₂.2 - (t₀ : ℤ) * v₂.1) := by ring
  rw [hid]; exact dvd_sub h₁ h₂

lemma inCongLattice_neg {q t₀ : ℕ} {v : ℤ × ℤ} (h : InCongLattice q t₀ v) :
    InCongLattice q t₀ (-v.1, -v.2) := by
  unfold InCongLattice at *
  have hid : -v.2 - (t₀ : ℤ) * (-v.1) = -(v.2 - (t₀ : ℤ) * v.1) := by ring
  rw [hid]; exact dvd_neg.mpr h

/-- Gauss reduction step by strong induction on `(z2NormSq v₁ + z2NormSq v₂).toNat`. -/
private lemma gauss_reduce_aux (q t₀ : ℕ) (hq : 1 ≤ q) :
    ∀ S : ℕ, ∀ v₁ v₂ : ℤ × ℤ,
      (z2NormSq v₁ + z2NormSq v₂).toNat = S →
      InCongLattice q t₀ v₁ → InCongLattice q t₀ v₂ → z2Det v₁ v₂ = (q : ℤ) →
      ∃ w₁ w₂ : ℤ × ℤ,
        InCongLattice q t₀ w₁ ∧ InCongLattice q t₀ w₂ ∧ z2Det w₁ w₂ = (q : ℤ) ∧
        z2NormSq w₁ ≤ z2NormSq w₂ ∧ 2 * |z2Dot w₁ w₂| ≤ z2NormSq w₁ := by
  intro S
  induction S using Nat.strongRecOn with
  | ind S ih =>
    intro v₁ v₂ hS hL₁ hL₂ hdet
    -- Normalize so `‖v₁‖² ≤ ‖v₂‖²` without changing `‖v₁‖² + ‖v₂‖²` or `det = q`.
    have hnorm : ∀ u₁ u₂ : ℤ × ℤ,
        (z2NormSq u₁ + z2NormSq u₂).toNat = S →
        InCongLattice q t₀ u₁ → InCongLattice q t₀ u₂ → z2Det u₁ u₂ = (q : ℤ) →
        z2NormSq u₁ ≤ z2NormSq u₂ →
        ∃ w₁ w₂ : ℤ × ℤ,
          InCongLattice q t₀ w₁ ∧ InCongLattice q t₀ w₂ ∧ z2Det w₁ w₂ = (q : ℤ) ∧
          z2NormSq w₁ ≤ z2NormSq w₂ ∧ 2 * |z2Dot w₁ w₂| ≤ z2NormSq w₁ := by
      intro u₁ u₂ hSu huL₁ huL₂ hudet hle
      by_cases hred : 2 * |z2Dot u₁ u₂| ≤ z2NormSq u₁
      · exact ⟨u₁, u₂, huL₁, huL₂, hudet, hle, hred⟩
      · have hgt : z2NormSq u₁ < 2 * |z2Dot u₁ u₂| := by omega
        by_cases hpos : 0 ≤ z2Dot u₁ u₂
        · set u₂' : ℤ × ℤ := (u₂.1 - u₁.1, u₂.2 - u₁.2)
          have hdec : z2NormSq u₂' < z2NormSq u₂ := by
            have hid : z2NormSq u₂' = z2NormSq u₂ - 2 * z2Dot u₁ u₂ + z2NormSq u₁ := by
              unfold z2NormSq z2Dot u₂'; ring
            rw [abs_of_nonneg hpos] at hgt; linarith
          have hS' : (z2NormSq u₁ + z2NormSq u₂').toNat < S := by
            have hnn1 := z2NormSq_nonneg u₁
            have hnn2' := z2NormSq_nonneg u₂'
            omega
          exact ih _ hS' u₁ u₂' rfl huL₁ (inCongLattice_sub huL₂ huL₁) (by
            unfold z2Det at hudet ⊢; dsimp only [u₂']; linarith)
        · set u₂' : ℤ × ℤ := (u₂.1 + u₁.1, u₂.2 + u₁.2)
          have hdec : z2NormSq u₂' < z2NormSq u₂ := by
            have hid : z2NormSq u₂' = z2NormSq u₂ + 2 * z2Dot u₁ u₂ + z2NormSq u₁ := by
              unfold z2NormSq z2Dot u₂'; ring
            rw [abs_of_neg (by omega)] at hgt; linarith
          have hS' : (z2NormSq u₁ + z2NormSq u₂').toNat < S := by
            have hnn1 := z2NormSq_nonneg u₁
            have hnn2' := z2NormSq_nonneg u₂'
            omega
          exact ih _ hS' u₁ u₂' rfl huL₁ (inCongLattice_add huL₂ huL₁) (by
            unfold z2Det at hudet ⊢; dsimp only [u₂']; linarith)
    by_cases hle : z2NormSq v₁ ≤ z2NormSq v₂
    · exact hnorm v₁ v₂ hS hL₁ hL₂ hdet hle
    · refine hnorm v₂ (-v₁.1, -v₁.2) ?_ hL₂ (inCongLattice_neg hL₁) ?_ ?_
      · have h1 : z2NormSq (-v₁.1, -v₁.2) = z2NormSq v₁ := by unfold z2NormSq; ring
        rw [h1, add_comm]; exact hS
      · unfold z2Det at hdet ⊢; linarith
      · have h1 : z2NormSq (-v₁.1, -v₁.2) = z2NormSq v₁ := by unfold z2NormSq; ring
        rw [h1]; omega

/-- **Existence of a 2D Gauss-reduced basis** of `Λ(q, t₀)` with `det(v₁, v₂) = q`,
`0 < ‖v₁‖² ≤ ‖v₂‖²`, `2 * |v₁ · v₂| ≤ ‖v₁‖²`, and `3 * ‖v₁‖² * ‖v₂‖² ≤ 4 * q^2`. -/
theorem exists_gauss_reduced_basis (q t₀ : ℕ) (hq : 1 ≤ q) :
    ∃ v₁ v₂ : ℤ × ℤ,
      InCongLattice q t₀ v₁ ∧ InCongLattice q t₀ v₂ ∧ z2Det v₁ v₂ = (q : ℤ) ∧
      0 < z2NormSq v₁ ∧ z2NormSq v₁ ≤ z2NormSq v₂ ∧
      2 * |z2Dot v₁ v₂| ≤ z2NormSq v₁ ∧
      3 * z2NormSq v₁ * z2NormSq v₂ ≤ 4 * (q : ℤ) ^ 2 := by
  have hL1 : InCongLattice q t₀ (1, (t₀ : ℤ)) := by
    unfold InCongLattice; simp
  have hL2 : InCongLattice q t₀ (0, (q : ℤ)) := by
    unfold InCongLattice; simp
  have hdet : z2Det (1, (t₀ : ℤ)) (0, (q : ℤ)) = (q : ℤ) := by
    unfold z2Det; ring
  obtain ⟨v₁, v₂, hvL₁, hvL₂, hvdet, hvle, hvred⟩ :=
    gauss_reduce_aux q t₀ hq _ (1, (t₀ : ℤ)) (0, (q : ℤ)) rfl hL1 hL2 hdet
  have hv1_pos : 0 < z2NormSq v₁ := by
    apply z2NormSq_pos_of_ne_zero
    intro h0; rw [h0] at hvdet; unfold z2Det at hvdet; dsimp only at hvdet; omega
  have hprod : 3 * z2NormSq v₁ * z2NormSq v₂ ≤ 4 * (q : ℤ) ^ 2 := by
    have hpyth := z2Det_sq_add_z2Dot_sq v₁ v₂
    rw [hvdet] at hpyth
    have hdot_sq : 4 * z2Dot v₁ v₂ ^ 2 ≤ z2NormSq v₁ ^ 2 := by
      have h1 : (2 * |z2Dot v₁ v₂|) ^ 2 ≤ z2NormSq v₁ ^ 2 := by
        nlinarith [abs_nonneg (z2Dot v₁ v₂)]
      simpa [mul_pow, sq_abs] using h1
    nlinarith
  exact ⟨v₁, v₂, hvL₁, hvL₂, hvdet, hv1_pos, hvle, hvred, hprod⟩

/-- Exact Cramer coordinate bijection on `Λ(q, t₀)` with respect to any unimodular basis
`v₁, v₂ ∈ Λ(q, t₀)` (`det(v₁, v₂) = q`). -/
lemma cramer_lattice_coords {q t₀ : ℕ} (hq : 1 ≤ q) {v₁ v₂ : ℤ × ℤ}
    (hv₁ : InCongLattice q t₀ v₁) (hv₂ : InCongLattice q t₀ v₂) (hdet : z2Det v₁ v₂ = (q : ℤ))
    {z : ℤ × ℤ} (hz : InCongLattice q t₀ z) :
    ∃ u v : ℤ,
      z = (u * v₁.1 + v * v₂.1, u * v₁.2 + v * v₂.2) ∧
      u * (q : ℤ) = z2Det z v₂ ∧
      v * (q : ℤ) = z2Det v₁ z ∧
      u ^ 2 * (q : ℤ) ^ 2 ≤ z2NormSq z * z2NormSq v₂ ∧
      v ^ 2 * (q : ℤ) ^ 2 ≤ z2NormSq z * z2NormSq v₁ := by
  have hq_ne : (q : ℤ) ≠ 0 := by omega
  -- Both `z2Det z v₂` and `z2Det v₁ z` are divisible by `q` since `z, v₁, v₂ ∈ Λ(q, t₀)`.
  have hdvd_u : (q : ℤ) ∣ z2Det z v₂ := by
    have hid : z2Det z v₂ = z.1 * (v₂.2 - (t₀ : ℤ) * v₂.1) - v₂.1 * (z.2 - (t₀ : ℤ) * z.1) := by
      unfold z2Det; ring
    rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right hv₂ _) (dvd_mul_of_dvd_right hz _)
  have hdvd_v : (q : ℤ) ∣ z2Det v₁ z := by
    have hid : z2Det v₁ z = v₁.1 * (z.2 - (t₀ : ℤ) * z.1) - z.1 * (v₁.2 - (t₀ : ℤ) * v₁.1) := by
      unfold z2Det; ring
    rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_right hv₁ _)
  rcases hdvd_u with ⟨u, hu⟩
  rcases hdvd_v with ⟨v, hv⟩
  have hu' : u * (q : ℤ) = z2Det z v₂ := by linarith
  have hv' : v * (q : ℤ) = z2Det v₁ z := by linarith
  have hz_eq : z = (u * v₁.1 + v * v₂.1, u * v₁.2 + v * v₂.2) := by
    refine Prod.ext ?_ ?_
    · apply mul_left_cancel₀ hq_ne
      have hid : (q : ℤ) * (u * v₁.1 + v * v₂.1) = z2Det z v₂ * v₁.1 + z2Det v₁ z * v₂.1 := by
        linear_combination v₁.1 * hu' + v₂.1 * hv'
      rw [hid]; unfold z2Det at hdet ⊢; linear_combination -z.1 * hdet
    · apply mul_left_cancel₀ hq_ne
      have hid : (q : ℤ) * (u * v₁.2 + v * v₂.2) = z2Det z v₂ * v₁.2 + z2Det v₁ z * v₂.2 := by
        linear_combination v₁.2 * hu' + v₂.2 * hv'
      rw [hid]; unfold z2Det at hdet ⊢; linear_combination -z.2 * hdet
  have hu_le : u ^ 2 * (q : ℤ) ^ 2 ≤ z2NormSq z * z2NormSq v₂ := by
    have h1 : u ^ 2 * (q : ℤ) ^ 2 = z2Det z v₂ ^ 2 := by linear_combination (u * (q : ℤ) + z2Det z v₂) * hu'
    rw [h1]; linarith [z2Det_sq_add_z2Dot_sq z v₂, sq_nonneg (z2Dot z v₂)]
  have hv_le : v ^ 2 * (q : ℤ) ^ 2 ≤ z2NormSq z * z2NormSq v₁ := by
    have h1 : v ^ 2 * (q : ℤ) ^ 2 = z2Det v₁ z ^ 2 := by linear_combination (v * (q : ℤ) + z2Det v₁ z) * hv'
    have hcomm : z2NormSq v₁ * z2NormSq z = z2NormSq z * z2NormSq v₁ := mul_comm _ _
    rw [h1]; linarith [z2Det_sq_add_z2Dot_sq v₁ z, sq_nonneg (z2Dot v₁ z)]
  exact ⟨u, v, hz_eq, hu', hv', hu_le, hv_le⟩

/-- Exact determinant rescaling in basis `(v₁, v₂)`:
`det(u₁ v₁ + w₁ v₂, u₂ v₁ + w₂ v₂) = det(v₁, v₂) * (u₁ w₂ - w₁ u₂)`. -/
lemma z2Det_basis_mul (v₁ v₂ : ℤ × ℤ) (u₁ w₁ u₂ w₂ : ℤ) :
    z2Det (u₁ * v₁.1 + w₁ * v₂.1, u₁ * v₁.2 + w₁ * v₂.2)
          (u₂ * v₁.1 + w₂ * v₂.1, u₂ * v₁.2 + w₂ * v₂.2) =
      z2Det v₁ v₂ * (u₁ * w₂ - w₁ * u₂) := by
  unfold z2Det; ring

/-- Uniform cardinality bound for `Λ(q, t₀) ∩ [-L, L]^2`: for ANY `1 ≤ q ≤ L` and ANY `t₀ : ℕ`,
`#{(a, b) ∈ [-L, L]^2 : q ∣ (b - t₀ a)} ≤ 50 * L^2 / q` (in `ℝ`). -/
theorem card_congLattice_box_le {L q : ℕ} (hq : 1 ≤ q) (hqL : q ≤ L) (t₀ : ℕ) :
    ((((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun z => InCongLattice q t₀ z)).card : ℕ) : ℝ) ≤
      50 * (L : ℝ) ^ 2 / (q : ℝ) := by
  obtain ⟨v₁, v₂, hvL₁, hvL₂, hvdet, hv1_pos, hvle, _, hprod⟩ :=
    exists_gauss_reduced_basis q t₀ hq
  have hv2_pos : 0 < z2NormSq v₂ := lt_of_lt_of_le hv1_pos hvle
  set U : ℕ := Nat.floor (Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) / (q : ℝ))
  set V : ℕ := Nat.floor (Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₁ : ℝ)) / (q : ℝ))
  have hsub : (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
      (fun z => InCongLattice q t₀ z) ⊆
      (Finset.Icc (-(U : ℤ)) (U : ℤ) ×ˢ Finset.Icc (-(V : ℤ)) (V : ℤ)).image
        (fun uv => (uv.1 * v₁.1 + uv.2 * v₂.1, uv.1 * v₁.2 + uv.2 * v₂.2)) := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hpr, hL⟩
    rcases Finset.mem_product.mp hpr with ⟨hz1, hz2⟩
    have ha_le : |z.1| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hz1)
    have hb_le : |z.2| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hz2)
    have hzn_le : z2NormSq z ≤ 2 * (L : ℤ) ^ 2 := by
      unfold z2NormSq
      have h1 : z.1 ^ 2 ≤ (L : ℤ) ^ 2 := by nlinarith [abs_le.mp ha_le]
      have h2 : z.2 ^ 2 ≤ (L : ℤ) ^ 2 := by nlinarith [abs_le.mp hb_le]
      linarith
    obtain ⟨u, v, hz_eq, _, _, hu_le, hv_le⟩ := cramer_lattice_coords hq hvL₁ hvL₂ hvdet hL
    have hu_abs : u.natAbs ≤ U := by
      apply Nat.le_floor
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ))]
      have h1 : ((u.natAbs : ℝ) * (q : ℝ)) ^ 2 ≤ 2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ) := by
        have h1Z : (u.natAbs : ℤ) ^ 2 * (q : ℤ) ^ 2 ≤ 2 * (L : ℤ) ^ 2 * z2NormSq v₂ := by
          rw [Int.natAbs_sq]
          exact hu_le.trans (mul_le_mul_of_nonneg_right hzn_le hv2_pos.le)
        have h1R : ((u.natAbs : ℝ) ^ 2) * ((q : ℝ) ^ 2) ≤ 2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ) := by
          have hcast : (((u.natAbs : ℤ) ^ 2 * (q : ℤ) ^ 2 : ℤ) : ℝ) ≤ ((2 * (L : ℤ) ^ 2 * z2NormSq v₂ : ℤ) : ℝ) :=
            Int.cast_le.mpr h1Z
          have hu_eq : ((u.natAbs : ℝ) ^ 2) = (u : ℝ) ^ 2 := by
            rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
          push_cast at hcast; rw [sq_abs] at hcast; rw [hu_eq]; exact hcast
        linarith [show ((u.natAbs : ℝ) * (q : ℝ)) ^ 2 = (u.natAbs : ℝ) ^ 2 * (q : ℝ) ^ 2 by ring]
      exact Real.le_sqrt_of_sq_le h1
    have hv_abs : v.natAbs ≤ V := by
      apply Nat.le_floor
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ))]
      have h1 : ((v.natAbs : ℝ) * (q : ℝ)) ^ 2 ≤ 2 * (L : ℝ) ^ 2 * (z2NormSq v₁ : ℝ) := by
        have h1Z : (v.natAbs : ℤ) ^ 2 * (q : ℤ) ^ 2 ≤ 2 * (L : ℤ) ^ 2 * z2NormSq v₁ := by
          rw [Int.natAbs_sq]
          exact hv_le.trans (mul_le_mul_of_nonneg_right hzn_le hv1_pos.le)
        have h1R : ((v.natAbs : ℝ) ^ 2) * ((q : ℝ) ^ 2) ≤ 2 * (L : ℝ) ^ 2 * (z2NormSq v₁ : ℝ) := by
          have hcast : (((v.natAbs : ℤ) ^ 2 * (q : ℤ) ^ 2 : ℤ) : ℝ) ≤ ((2 * (L : ℤ) ^ 2 * z2NormSq v₁ : ℤ) : ℝ) :=
            Int.cast_le.mpr h1Z
          have hv_eq : ((v.natAbs : ℝ) ^ 2) = (v : ℝ) ^ 2 := by
            rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
          push_cast at hcast; rw [sq_abs] at hcast; rw [hv_eq]; exact hcast
        linarith [show ((v.natAbs : ℝ) * (q : ℝ)) ^ 2 = (v.natAbs : ℝ) ^ 2 * (q : ℝ) ^ 2 by ring]
      exact Real.le_sqrt_of_sq_le h1
    refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, hz_eq.symm⟩
    · constructor <;> omega
    · constructor <;> omega
  have hcardU : (Finset.Icc (-(U : ℤ)) (U : ℤ)).card = 2 * U + 1 := by rw [Int.card_Icc]; omega
  have hcardV : (Finset.Icc (-(V : ℤ)) (V : ℤ)).card = 2 * V + 1 := by rw [Int.card_Icc]; omega
  have hcard_nat : ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
      (fun z => InCongLattice q t₀ z)).card ≤ (2 * U + 1) * (2 * V + 1) := by
    calc _ ≤ ((Finset.Icc (-(U : ℤ)) (U : ℤ) ×ˢ Finset.Icc (-(V : ℤ)) (V : ℤ)).image _).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Icc (-(U : ℤ)) (U : ℤ) ×ˢ Finset.Icc (-(V : ℤ)) (V : ℤ)).card := Finset.card_image_le
      _ = (2 * U + 1) * (2 * V + 1) := by rw [Finset.card_product, hcardU, hcardV]
  have hU_le : (U : ℝ) ≤ Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) / (q : ℝ) :=
    Nat.floor_le (by positivity)
  have hV_le : (V : ℝ) ≤ Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₁ : ℝ)) / (q : ℝ) :=
    Nat.floor_le (by positivity)
  have h1_le_V : (1 : ℝ) ≤ Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₁ : ℝ)) / (q : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ)), one_mul]
    apply Real.le_sqrt_of_sq_le
    have hqR : (q : ℝ) ≤ (L : ℝ) := by exact_mod_cast hqL
    have hv1R : (1 : ℝ) ≤ (z2NormSq v₁ : ℝ) := by exact_mod_cast hv1_pos
    nlinarith
  have h1_le_U : (1 : ℝ) ≤ Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) / (q : ℝ) := by
    refine h1_le_V.trans ?_
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hvle) (by positivity))) (by positivity)
  have hprod_sqrt : Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) *
      Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₁ : ℝ)) ≤ 3 * (L : ℝ) ^ 2 * (q : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hprodR : 3 * (z2NormSq v₁ : ℝ) * (z2NormSq v₂ : ℝ) ≤ 4 * (q : ℝ) ^ 2 := by
      exact_mod_cast hprod
    have hid : 2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ) * (2 * (L : ℝ) ^ 2 * (z2NormSq v₁ : ℝ)) =
        4 * (L : ℝ) ^ 4 * ((z2NormSq v₁ : ℝ) * (z2NormSq v₂ : ℝ)) := by ring
    rw [hid]
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) L) 4, sq_nonneg (q : ℝ)]
  calc (((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun z => InCongLattice q t₀ z)).card : ℝ)
      ≤ (2 * (U : ℝ) + 1) * (2 * (V : ℝ) + 1) := by exact_mod_cast hcard_nat
    _ ≤ (3 * (Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) / (q : ℝ))) *
        (3 * (Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₁ : ℝ)) / (q : ℝ))) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = 9 * (Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) *
             Real.sqrt (2 * (L : ℝ) ^ 2 * (z2NormSq v₁ : ℝ))) / ((q : ℝ) ^ 2) := by ring
    _ ≤ 9 * (3 * (L : ℝ) ^ 2 * (q : ℝ)) / ((q : ℝ) ^ 2) := by gcongr
    _ = 27 * (L : ℝ) ^ 2 / (q : ℝ) := by
        have hq_ne : (q : ℝ) ≠ 0 := by positivity
        field_simp [hq_ne]; ring
    _ ≤ 50 * (L : ℝ) ^ 2 / (q : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith [sq_nonneg (L : ℝ)]

/-- Number of bad residues `t₀ ∈ Finset.range (p^2)` for which `Λ(p^2, t₀)` has a nonzero vector
`v` with `z2NormSq v < (p / K)^2` (`p` prime, `1 ≤ K ≤ p`): at most `9 * (p / K)^2`. -/
theorem card_bad_t0_prime_sq_le {p K : ℕ} (hp : p.Prime) (hK : 1 ≤ K) (hKp : K ≤ p) :
    ((Finset.range (p ^ 2)).filter (fun t₀ =>
      ∃ v : ℤ × ℤ, v ≠ (0, 0) ∧ InCongLattice (p ^ 2) t₀ v ∧
        z2NormSq v < ((p / K : ℕ) : ℤ) ^ 2)).card ≤
      9 * (p / K) ^ 2 := by
  set B := p / K
  have hB1 : 1 ≤ B := Nat.div_pos hKp hK
  have hB_le : B ≤ p := Nat.div_le_self p K
  -- Every bad `t₀` has a witness `v = (x, y)` with `x^2 + y^2 < B^2 ≤ p^2`, forcing `p ∤ x`!
  -- Thus `t₀` is uniquely determined mod `p^2` by `(x, y) ∈ [-B, B]^2`.
  set S := (Finset.range (p ^ 2)).filter (fun t₀ =>
      ∃ v : ℤ × ℤ, v ≠ (0, 0) ∧ InCongLattice (p ^ 2) t₀ v ∧ z2NormSq v < (B : ℤ) ^ 2)
  have hchoose : ∀ t₀ ∈ S, ∃ v ∈ (Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)),
      ¬ (p : ℤ) ∣ v.1 ∧ InCongLattice (p ^ 2) t₀ v := by
    intro t₀ ht₀
    rcases (Finset.mem_filter.mp ht₀).2 with ⟨v, hv_ne, hvL, hv_lt⟩
    have hv1_le : |v.1| ≤ (B : ℤ) := by
      have : v.1 ^ 2 ≤ (B : ℤ) ^ 2 := by unfold z2NormSq at hv_lt; nlinarith [sq_nonneg v.2]
      rw [abs_le]; constructor <;> nlinarith
    have hv2_le : |v.2| ≤ (B : ℤ) := by
      have : v.2 ^ 2 ≤ (B : ℤ) ^ 2 := by unfold z2NormSq at hv_lt; nlinarith [sq_nonneg v.1]
      rw [abs_le]; constructor <;> nlinarith
    have hnd : ¬ (p : ℤ) ∣ v.1 := by
      intro hd1
      have hp_dvd_p2 : (p : ℤ) ∣ ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self p (by norm_num)
      have h1 : (p : ℤ) ∣ v.2 - (t₀ : ℤ) * v.1 := dvd_trans hp_dvd_p2 hvL
      have hd2 : (p : ℤ) ∣ v.2 := by
        have hid : v.2 = (v.2 - (t₀ : ℤ) * v.1) + (t₀ : ℤ) * v.1 := by ring
        rw [hid]; exact dvd_add h1 (dvd_mul_of_dvd_right hd1 _)
      have hsq1 : (p : ℤ) ^ 2 ∣ v.1 ^ 2 := pow_dvd_pow_of_dvd hd1 2
      have hsq2 : (p : ℤ) ^ 2 ∣ v.2 ^ 2 := pow_dvd_pow_of_dvd hd2 2
      have hsq : (p : ℤ) ^ 2 ∣ z2NormSq v := dvd_add hsq1 hsq2
      have hpos : 0 < z2NormSq v := z2NormSq_pos_of_ne_zero hv_ne
      have hge : (p : ℤ) ^ 2 ≤ z2NormSq v := Int.le_of_dvd hpos hsq
      have hBp : (B : ℤ) ^ 2 ≤ (p : ℤ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hB_le 2
      omega
    exact ⟨v, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hv1_le),
      Finset.mem_Icc.mpr (abs_le.mp hv2_le)⟩, hnd, hvL⟩
  let pick : ℕ → ℤ × ℤ := fun t₀ =>
    if h : t₀ ∈ S then (hchoose t₀ h).choose else (0, 0)
  have hmaps : ∀ t₀ ∈ S, pick t₀ ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
    intro t₀ ht₀; simp only [pick, dif_pos ht₀]; exact (hchoose t₀ ht₀).choose_spec.1
  have hinj : Set.InjOn pick (S : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have ht1S : t₁ ∈ S := Finset.mem_coe.mp ht₁
    have ht2S : t₂ ∈ S := Finset.mem_coe.mp ht₂
    simp only [pick, dif_pos ht1S, dif_pos ht2S] at heq
    set v := (hchoose t₁ ht1S).choose
    have hnd : ¬ (p : ℤ) ∣ v.1 := (hchoose t₁ ht1S).choose_spec.2.1
    have hL1 : InCongLattice (p ^ 2) t₁ v := (hchoose t₁ ht1S).choose_spec.2.2
    have hL2 : InCongLattice (p ^ 2) t₂ v := heq ▸ (hchoose t₂ ht2S).choose_spec.2.2
    have hdiff : ((p ^ 2 : ℕ) : ℤ) ∣ ((t₁ : ℤ) - (t₂ : ℤ)) * v.1 := by
      have hid : ((t₁ : ℤ) - (t₂ : ℤ)) * v.1 = (v.2 - (t₂ : ℤ) * v.1) - (v.2 - (t₁ : ℤ) * v.1) := by ring
      rw [hid]; exact dvd_sub hL2 hL1
    have hcop : IsCoprime ((p ^ 2 : ℕ) : ℤ) v.1 := by
      have hcp : IsCoprime (p : ℤ) v.1 := by
        rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
        rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p v.1.natAbs) with h1 | hself
        · simpa [Int.natAbs_natCast] using h1
        · exfalso; exact hnd (Int.natCast_dvd.mpr (hself ▸ Nat.gcd_dvd_right p v.1.natAbs))
      simpa [Nat.cast_pow] using hcp.pow_left (m := 2)
    have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ ((t₁ : ℤ) - (t₂ : ℤ)) := hcop.dvd_of_dvd_mul_right hdiff
    have ht1_lt : t₁ < p ^ 2 := Finset.mem_range.mp (Finset.mem_filter.mp ht1S).1
    have ht2_lt : t₂ < p ^ 2 := Finset.mem_range.mp (Finset.mem_filter.mp ht2S).1
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hqne
      have ha : ((p ^ 2 : ℕ) : ℤ) ≤ |(t₁ : ℤ) - (t₂ : ℤ)| := by
        rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have := Int.one_le_abs hqne; nlinarith [Nat.cast_nonneg (α := ℤ) (p ^ 2)]
      have hb : |(t₁ : ℤ) - (t₂ : ℤ)| < ((p ^ 2 : ℕ) : ℤ) := by rw [abs_lt]; constructor <;> omega
      omega
    rw [hq0, mul_zero] at hq; omega
  have hcardB : (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by rw [Int.card_Icc]; omega
  calc S.card
      ≤ (Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).card :=
        Finset.card_le_card_of_injOn pick (fun t ht => Finset.mem_coe.mpr (hmaps t ht)) hinj
    _ = (2 * B + 1) * (2 * B + 1) := by rw [Finset.card_product, hcardB]
    _ ≤ 9 * B ^ 2 := by nlinarith

/-! ### Section 2: Single-Prime Principle of Enlarging Moduli (`d ↦ d * p^2`) -/

/-- Exact partition of `p ∤ a` points into unique residue classes `t₀ ∈ Finset.range (p^2)`
with `p^2 ∣ (b - t₀ * a)`. -/
lemma existsUnique_t0_mod_prime_sq {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ∃! t₀ ∈ Finset.range (p ^ 2), InCongLattice (p ^ 2) t₀ (a, b) := by
  have hp2_pos : 0 < p ^ 2 := by have := hp.pos; positivity
  have hcop : IsCoprime a ((p ^ 2 : ℕ) : ℤ) := by
    have hcp : IsCoprime a (p : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
      rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right a.natAbs p) with h1 | hself
      · simpa [Int.natAbs_natCast] using h1
      · exfalso; exact ha (Int.natCast_dvd.mpr (hself ▸ Nat.gcd_dvd_left a.natAbs p))
    simpa [Nat.cast_pow] using hcp.pow_right (n := 2)
  rcases hcop with ⟨u, v, huv⟩
  set t0Z : ℤ := (b * u) % ((p ^ 2 : ℕ) : ℤ)
  have ht0_nn : 0 ≤ t0Z := Int.emod_nonneg _ (by positivity)
  have ht0_lt : t0Z < ((p ^ 2 : ℕ) : ℤ) := Int.emod_lt_of_pos _ (by positivity)
  refine ⟨t0Z.toNat, ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
  · unfold InCongLattice
    have hcast : (t0Z.toNat : ℤ) = t0Z := Int.toNat_of_nonneg ht0_nn
    rw [hcast]
    have hmod : t0Z ≡ b * u [ZMOD ((p ^ 2 : ℕ) : ℤ)] := Int.mod_modEq (b * u) _
    have hd1 : ((p ^ 2 : ℕ) : ℤ) ∣ (b * u - t0Z) := Int.modEq_iff_dvd.mp hmod
    have hid : b - t0Z * a = a * (b * u - t0Z) + ((p ^ 2 : ℕ) : ℤ) * (b * v) := by
      linear_combination -b * huv
    rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_right _ _)
  · intro t' ⟨ht'_r, ht'_L⟩
    have ht'_lt : t' < p ^ 2 := Finset.mem_range.mp ht'_r
    have hcast : (t0Z.toNat : ℤ) = t0Z := Int.toNat_of_nonneg ht0_nn
    have hL0 : InCongLattice (p ^ 2) t0Z.toNat (a, b) := by
      unfold InCongLattice; rw [hcast]
      have hd1 : ((p ^ 2 : ℕ) : ℤ) ∣ (b * u - t0Z) := Int.modEq_iff_dvd.mp (Int.mod_modEq (b * u) _)
      have hid : b - t0Z * a = a * (b * u - t0Z) + ((p ^ 2 : ℕ) : ℤ) * (b * v) := by
        linear_combination -b * huv
      rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_right _ _)
    have hdiff : ((p ^ 2 : ℕ) : ℤ) ∣ ((t' : ℤ) - (t0Z.toNat : ℤ)) * a := by
      have hid : ((t' : ℤ) - (t0Z.toNat : ℤ)) * a = (b - (t0Z.toNat : ℤ) * a) - (b - (t' : ℤ) * a) := by ring
      rw [hid]; exact dvd_sub hL0 ht'_L
    have hcop' : IsCoprime ((p ^ 2 : ℕ) : ℤ) a := ⟨v, u, by linarith⟩
    have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ ((t' : ℤ) - (t0Z.toNat : ℤ)) :=
      hcop'.dvd_of_dvd_mul_right hdiff
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hqne
      have ha1 : ((p ^ 2 : ℕ) : ℤ) ≤ |(t' : ℤ) - (t0Z.toNat : ℤ)| := by
        rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have := Int.one_le_abs hqne; nlinarith [Nat.cast_nonneg (α := ℤ) (p ^ 2)]
      have hb1 : |(t' : ℤ) - (t0Z.toNat : ℤ)| < ((p ^ 2 : ℕ) : ℤ) := by rw [abs_lt]; constructor <;> omega
      omega
    rw [hq0, mul_zero] at hq; omega

/-- **Single-Prime Principle of Enlarging Moduli** (`d ↦ d * p^2`):
for any prime `p`, any modulus `d`, any box `B = [-L, L]^2`, and any `α : ℤ × ℤ → ℂ`,
splitting `p ∣ a` vs `p ∤ a` and partitioning `p ∤ a` by `t₀ ∈ range (p^2)` gives:
`∑_{t < d} ‖∑_{d ∣ b - t a} α(a, b) (a / d)‖² ≤ 2 ∑_{t < d} ‖∑_{p ∣ a, d ∣ b - t a} α(a, b) (a / d)‖² + 2 p^2 ∑_{t₀ < p^2} ∑_{t < d} ‖∑_{p ∤ a, p^2 ∣ b - t₀ a, d ∣ b - t a} α(a, b) (a / d)‖²`. -/
theorem enlarging_moduli_single_d_le {p d : ℕ} (hp : p.Prime) (B : Finset (ℤ × ℤ)) (α : ℤ × ℤ → ℂ) :
    (∑ t ∈ Finset.range d,
        ‖∑ ab ∈ B, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      2 * (∑ t ∈ Finset.range d,
        ‖∑ ab ∈ B.filter (fun ab => (p : ℤ) ∣ ab.1),
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) +
      2 * ((p ^ 2 : ℕ) : ℝ) * ∑ t₀ ∈ Finset.range (p ^ 2), ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ (B.filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab),
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 := by
  have hper_t : ∀ t ∈ Finset.range d,
      ‖∑ ab ∈ B, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 ≤
      2 * ‖∑ ab ∈ B.filter (fun ab => (p : ℤ) ∣ ab.1),
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 +
      2 * ((p ^ 2 : ℕ) : ℝ) * ∑ t₀ ∈ Finset.range (p ^ 2),
        ‖∑ ab ∈ (B.filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab),
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 := by
    intro t _
    let f : ℤ × ℤ → ℂ := fun ab => if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0
    have hsplit : ∑ ab ∈ B, f ab =
        (∑ ab ∈ B.filter (fun ab => (p : ℤ) ∣ ab.1), f ab) +
        (∑ ab ∈ B.filter (fun ab => ¬ (p : ℤ) ∣ ab.1), f ab) := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
      congr 1; ext ab; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hpart_t0 : ∑ ab ∈ B.filter (fun ab => ¬ (p : ℤ) ∣ ab.1), f ab =
        ∑ t₀ ∈ Finset.range (p ^ 2),
          ∑ ab ∈ (B.filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab), f ab := by
      have hbi : B.filter (fun ab => ¬ (p : ℤ) ∣ ab.1) =
          (Finset.range (p ^ 2)).biUnion (fun t₀ =>
            (B.filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab)) := by
        ext ab
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro ⟨hB, hnd⟩
          rcases (existsUnique_t0_mod_prime_sq hp hnd).exists with ⟨t₀, ht₀, hL⟩
          exact ⟨t₀, ht₀, ⟨hB, hnd⟩, hL⟩
        · rintro ⟨_, _, h, _⟩; exact h
      have hdisj : Set.PairwiseDisjoint (Finset.range (p ^ 2) : Set ℕ)
          (fun t₀ => (B.filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab)) := by
        intro t₁ ht₁ t₂ ht₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro ab h1 h2
        have hnd := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have hu := existsUnique_t0_mod_prime_sq hp (b := ab.2) hnd
        have eq1 := hu.unique ⟨Finset.mem_coe.mp ht₁, (Finset.mem_filter.mp h1).2⟩
          ⟨Finset.mem_coe.mp ht₂, (Finset.mem_filter.mp h2).2⟩
        exact hne eq1
      conv_lhs => rw [hbi]
      exact Finset.sum_biUnion hdisj
    have hnorm2 : ∀ x y : ℂ, ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y => by
      have h1 := norm_add_le x y
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    have hcs_t0 : ‖∑ t₀ ∈ Finset.range (p ^ 2),
          ∑ ab ∈ (B.filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab), f ab‖ ^ 2 ≤
        ((p ^ 2 : ℕ) : ℝ) * ∑ t₀ ∈ Finset.range (p ^ 2),
          ‖∑ ab ∈ (B.filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab), f ab‖ ^ 2 := by
      have htri : ‖∑ t₀ ∈ Finset.range (p ^ 2),
          ∑ ab ∈ (B.filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab), f ab‖ ≤
          ∑ t₀ ∈ Finset.range (p ^ 2),
            ‖∑ ab ∈ (B.filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab), f ab‖ :=
        norm_sum_le _ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (p ^ 2)) (fun _ => (1 : ℝ))
        (fun t₀ => ‖∑ ab ∈ (B.filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab), f ab‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
      exact hsq.trans hcs
    calc ‖∑ ab ∈ B, f ab‖ ^ 2
        = ‖(∑ ab ∈ B.filter (fun ab => (p : ℤ) ∣ ab.1), f ab) +
           (∑ ab ∈ B.filter (fun ab => ¬ (p : ℤ) ∣ ab.1), f ab)‖ ^ 2 := by rw [hsplit]
      _ ≤ 2 * ‖∑ ab ∈ B.filter (fun ab => (p : ℤ) ∣ ab.1), f ab‖ ^ 2 +
          2 * ‖∑ ab ∈ B.filter (fun ab => ¬ (p : ℤ) ∣ ab.1), f ab‖ ^ 2 := hnorm2 _ _
      _ = 2 * ‖∑ ab ∈ B.filter (fun ab => (p : ℤ) ∣ ab.1), f ab‖ ^ 2 +
          2 * ‖∑ t₀ ∈ Finset.range (p ^ 2),
            ∑ ab ∈ (B.filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab), f ab‖ ^ 2 := by
          rw [hpart_t0]
      _ ≤ 2 * ‖∑ ab ∈ B.filter (fun ab => (p : ℤ) ∣ ab.1), f ab‖ ^ 2 +
          2 * (((p ^ 2 : ℕ) : ℝ) * ∑ t₀ ∈ Finset.range (p ^ 2),
            ‖∑ ab ∈ (B.filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab), f ab‖ ^ 2) := by
          gcongr
      _ = _ := by ring
  calc ∑ t ∈ Finset.range d, _
      ≤ ∑ t ∈ Finset.range d, _ := Finset.sum_le_sum hper_t
    _ = 2 * (∑ t ∈ Finset.range d, _) +
        2 * ((p ^ 2 : ℕ) : ℝ) * ∑ t₀ ∈ Finset.range (p ^ 2), ∑ t ∈ Finset.range d, _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]

/-! ### Section 3: Exact GCD-Factored Quadratic Reciprocity Flip (`d ↦ r_sf`) -/

/-- Exact arithmetic identity for the quadratic reciprocity flip after factoring out
`g = Nat.gcd z₁.re.natAbs z₂.re.natAbs`:
if `z₁, z₂` are primitive with odd `z₁.re, z₂.re`, `g = gcd(|z₁.re|, |z₂.re|)`,
`a₁' = z₁.re / g`, `a₂' = z₂.re / g`, `Δ' = a₁' * z₂.im - a₂' * z₁.im ≠ 0`,
and `|Δ'| = d * k` (`d` odd, `gcd(g, d) = 1`), then `k` is AUTOMATICALLY coprime to BOTH
`a₁'.natAbs` and `a₂'.natAbs`! -/
lemma coprime_quot_det_of_gcd_re {z₁ z₂ : GaussianInt}
    (hz₁ : IsPrimitive z₁) (hz₂ : IsPrimitive z₂) (hz1_re : z₁.re ≠ 0)
    {d k : ℕ}
    (hfac : (z₁.re / (Nat.gcd z₁.re.natAbs z₂.re.natAbs : ℤ) * z₂.im -
             z₂.re / (Nat.gcd z₁.re.natAbs z₂.re.natAbs : ℤ) * z₁.im).natAbs = d * k) :
    Nat.Coprime k (z₁.re / (Nat.gcd z₁.re.natAbs z₂.re.natAbs : ℤ)).natAbs ∧
    Nat.Coprime k (z₂.re / (Nat.gcd z₁.re.natAbs z₂.re.natAbs : ℤ)).natAbs := by
  set g := Nat.gcd z₁.re.natAbs z₂.re.natAbs
  set a₁' := z₁.re / (g : ℤ)
  set a₂' := z₂.re / (g : ℤ)
  set Δ' := a₁' * z₂.im - a₂' * z₁.im
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hz1_re)
  have hd1 : (g : ℤ) ∣ z₁.re := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hd2 : (g : ℤ) ∣ z₂.re := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have ha1_abs : a₁'.natAbs = z₁.re.natAbs / g := by
    dsimp only [a₁']; rw [Int.natAbs_ediv_of_dvd hd1, Int.natAbs_natCast]
  have ha2_abs : a₂'.natAbs = z₂.re.natAbs / g := by
    dsimp only [a₂']; rw [Int.natAbs_ediv_of_dvd hd2, Int.natAbs_natCast]
  have hcop_a : Nat.Coprime a₁'.natAbs a₂'.natAbs := by
    rw [ha1_abs, ha2_abs]; exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hprim1' : Nat.Coprime a₁'.natAbs z₁.im.natAbs :=
    Nat.Coprime.coprime_dvd_left (ha1_abs ▸ Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) hz₁
  have hprim2' : Nat.Coprime a₂'.natAbs z₂.im.natAbs :=
    Nat.Coprime.coprime_dvd_left (ha2_abs ▸ Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)) hz₂
  have hcop_Δ1 : Nat.Coprime Δ'.natAbs a₁'.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
    have hqΔ : (q : ℤ) ∣ Δ' := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_left _ _))
    have hqa1 : (q : ℤ) ∣ a₁' := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_right _ _))
    have hq_prod : (q : ℤ) ∣ a₂' * z₁.im := by
      have hid : a₂' * z₁.im = a₁' * z₂.im - Δ' := by dsimp only [Δ']; ring
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_left hqa1 _) hqΔ
    have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    rcases hqZ.dvd_or_dvd hq_prod with hqa2 | hqb1
    · exact hq.not_dvd_one (hcop_a.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hqa1) (Int.natCast_dvd.mp hqa2))
    · exact hq.not_dvd_one (hprim1'.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hqa1) (Int.natCast_dvd.mp hqb1))
  have hcop_Δ2 : Nat.Coprime Δ'.natAbs a₂'.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
    have hqΔ : (q : ℤ) ∣ Δ' := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_left _ _))
    have hqa2 : (q : ℤ) ∣ a₂' := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_right _ _))
    have hq_prod : (q : ℤ) ∣ a₁' * z₂.im := by
      have hid : a₁' * z₂.im = Δ' + a₂' * z₁.im := by dsimp only [Δ']; ring
      rw [hid]; exact dvd_add hqΔ (dvd_mul_of_dvd_left hqa2 _)
    have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    rcases hqZ.dvd_or_dvd hq_prod with hqa1 | hqb2
    · exact hq.not_dvd_one (hcop_a.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hqa1) (Int.natCast_dvd.mp hqa2))
    · exact hq.not_dvd_one (hprim2'.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hqa2) (Int.natCast_dvd.mp hqb2))
  have hk_dvd : k ∣ Δ'.natAbs := ⟨d, by linarith⟩
  exact ⟨Nat.Coprime.coprime_dvd_left hk_dvd hcop_Δ1, Nat.Coprime.coprime_dvd_left hk_dvd hcop_Δ2⟩

/-- Product quadratic reciprocity flip for primitive `z₁', z₂'` with odd coprime real parts:
if `|gImDet z₁' z₂'| = d * (2^e * m^2 * r)` with `d, m, r` odd and `k = 2^e * m^2 * r` coprime
to `|z₁'.re|` and `|z₂'.re|`, then
`jacobiSym (z₁'.re * z₂'.re) d` equals a completely factored sign × `gSpin z₁' * gSpin z₂' * jacobiSym (z₁'.re * z₂'.re) r`! -/
theorem jacobiSym_seam_pair_flip {z₁' z₂' : GaussianInt}
    (hz₁ : IsPrimitive z₁') (hz₂ : IsPrimitive z₂')
    (ha1_odd : Odd z₁'.re.natAbs) (ha2_odd : Odd z₂'.re.natAbs)
    (hcop_a : Nat.Coprime z₁'.re.natAbs z₂'.re.natAbs)
    {d e m r : ℕ} (hd_odd : Odd d) (hm_odd : Odd m) (hr_odd : Odd r)
    (hfac : (gImDet z₁' z₂').natAbs = d * (2 ^ e * m ^ 2 * r))
    (hcop1 : Nat.Coprime (2 ^ e * m ^ 2 * r) z₁'.re.natAbs)
    (hcop2 : Nat.Coprime (2 ^ e * m ^ 2 * r) z₂'.re.natAbs) :
    let Δ' := gImDet z₁' z₂'
    let sgn1 : ℤ :=
      jacobiSym (intSign z₁'.re) d *
      (if z₁'.re.natAbs % 4 = 3 ∧ d % 4 = 3 then -1 else 1) *
      jacobiSym (intSign Δ') z₁'.re.natAbs *
      jacobiSym (-1) z₁'.re.natAbs *
      jacobiSym ((2 ^ e : ℕ) : ℤ) z₁'.re.natAbs *
      (if z₁'.re.natAbs % 4 = 3 ∧ r % 4 = 3 then -1 else 1) *
      jacobiSym (intSign z₁'.re) r
    let sgn2 : ℤ :=
      jacobiSym (intSign z₂'.re) d *
      (if z₂'.re.natAbs % 4 = 3 ∧ d % 4 = 3 then -1 else 1) *
      jacobiSym (intSign Δ') z₂'.re.natAbs *
      jacobiSym ((2 ^ e : ℕ) : ℤ) z₂'.re.natAbs *
      (if z₂'.re.natAbs % 4 = 3 ∧ r % 4 = 3 then -1 else 1) *
      jacobiSym (intSign z₂'.re) r
    let sgn12 : ℤ :=
      jacobiSym (intSign z₂'.re) z₁'.re.natAbs *
      jacobiSym (intSign z₁'.re) z₂'.re.natAbs *
      (if z₁'.re.natAbs % 4 = 3 ∧ z₂'.re.natAbs % 4 = 3 then -1 else 1)
    jacobiSym (z₁'.re * z₂'.re) d =
      sgn1 * sgn2 * sgn12 * gSpin z₁' * gSpin z₂' * jacobiSym (z₁'.re * z₂'.re) r := by
  intro Δ' sgn1 sgn2 sgn12
  have h1_flip := jacobiSym_large_d_flip ha1_odd hd_odd hfac hcop1
  have h2_flip := jacobiSym_large_d_flip ha2_odd hd_odd hfac hcop2
  -- Evaluate `jacobiSym Δ' |z₁'.re|` and `jacobiSym Δ' |z₂'.re|` via `SpinReciprocityFI`
  have hsp1 : jacobiSym Δ' z₁'.re.natAbs =
      jacobiSym (-1) z₁'.re.natAbs * gSpin z₁' * jacobiSym z₂'.re z₁'.re.natAbs := by
    have h := spin_mul_jacobi_re_eq_jacobi_imDet_symm (z₂ := z₂') hz₁
    have hneg : jacobiSym (-Δ') z₁'.re.natAbs = jacobiSym (-1) z₁'.re.natAbs * jacobiSym Δ' z₁'.re.natAbs := by
      rw [← jacobiSym.mul_left]; congr 1; ring
    have hsq_sp : gSpin z₁' ^ 2 = 1 := gSpin_sq_eq_one hz₁
    have hsq_m1 : jacobiSym (-1 : ℤ) z₁'.re.natAbs ^ 2 = 1 := jacobiSym.sq_one (by simp)
    have h1 : jacobiSym z₂'.re z₁'.re.natAbs = gSpin z₁' * (jacobiSym (-1) z₁'.re.natAbs * jacobiSym Δ' z₁'.re.natAbs) := by
      rw [← hneg]; exact h
    have h2 := congr_arg (jacobiSym (-1) z₁'.re.natAbs * gSpin z₁' * ·) h1.symm
    linear_combination h2 - jacobiSym Δ' z₁'.re.natAbs * hsq_m1 -
      jacobiSym Δ' z₁'.re.natAbs * jacobiSym (-1) z₁'.re.natAbs ^ 2 * hsq_sp
  have hsp2 : jacobiSym Δ' z₂'.re.natAbs = gSpin z₂' * jacobiSym z₁'.re z₂'.re.natAbs :=
    jacobi_imDet_eq_spin_mul hz₂
  -- Helper for `(-1)^(a/2 * (b/2))` on odd naturals
  have hqr_sign : ∀ {a b : ℕ}, Odd a → Odd b →
      (-1 : ℤ) ^ (a / 2 * (b / 2)) = if a % 4 = 3 ∧ b % 4 = 3 then -1 else 1 := by
    intro a b ha hb
    have ha2 : a % 2 = 1 := Nat.odd_iff.mp ha
    have hb2 : b % 2 = 1 := Nat.odd_iff.mp hb
    by_cases h1 : a % 4 = 3 <;> by_cases h2 : b % 4 = 3
    · simp only [h1, h2, and_self, ↓reduceIte]
      have ho : Odd (a / 2 * (b / 2)) := Odd.mul (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega))
      exact ho.neg_one_pow
    · simp only [h1, h2, and_false, ↓reduceIte]
      have he : Even (a / 2 * (b / 2)) := Even.mul_left (Nat.even_iff.mpr (by omega)) _
      exact he.neg_one_pow
    · simp only [h1, h2, false_and, ↓reduceIte]
      have he : Even (a / 2 * (b / 2)) := Even.mul_right (Nat.even_iff.mpr (by omega)) _
      exact he.neg_one_pow
    · simp only [h1, h2, and_self, ↓reduceIte]
      have he : Even (a / 2 * (b / 2)) := Even.mul_right (Nat.even_iff.mpr (by omega)) _
      exact he.neg_one_pow
  -- Factor `jacobiSym (2^e * m^2 * r)` and eliminate `m^2` (odd square coprime to `|z₁'.re|`, `|z₂'.re|`)
  have hm_sq1 : jacobiSym ((m ^ 2 : ℕ) : ℤ) z₁'.re.natAbs = 1 := by
    have hcop_m1 : Nat.Coprime m z₁'.re.natAbs :=
      Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self m (by norm_num)) _) _) hcop1
    rw [Nat.cast_pow, sq, jacobiSym.mul_left, ← sq]
    exact jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hcop_m1)
  have hm_sq2 : jacobiSym ((m ^ 2 : ℕ) : ℤ) z₂'.re.natAbs = 1 := by
    have hcop_m2 : Nat.Coprime m z₂'.re.natAbs :=
      Nat.Coprime.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self m (by norm_num)) _) _) hcop2
    rw [Nat.cast_pow, sq, jacobiSym.mul_left, ← sq]
    exact jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hcop_m2)
  have hk1 : jacobiSym ((2 ^ e * m ^ 2 * r : ℕ) : ℤ) z₁'.re.natAbs =
      jacobiSym ((2 ^ e : ℕ) : ℤ) z₁'.re.natAbs * jacobiSym (r : ℤ) z₁'.re.natAbs := by
    push_cast; rw [jacobiSym.mul_left, jacobiSym.mul_left, ← Nat.cast_pow, hm_sq1, mul_one]
  have hk2 : jacobiSym ((2 ^ e * m ^ 2 * r : ℕ) : ℤ) z₂'.re.natAbs =
      jacobiSym ((2 ^ e : ℕ) : ℤ) z₂'.re.natAbs * jacobiSym (r : ℤ) z₂'.re.natAbs := by
    push_cast; rw [jacobiSym.mul_left, jacobiSym.mul_left, ← Nat.cast_pow, hm_sq2, mul_one]
  -- Quadratic reciprocity on `(r / |z₁'.re|)`, `(r / |z₂'.re|)`, and `(|z₁'.re| / |z₂'.re|) * (|z₂'.re| / |z₁'.re|)`
  have hqr_r1 : jacobiSym (r : ℤ) z₁'.re.natAbs =
      (if z₁'.re.natAbs % 4 = 3 ∧ r % 4 = 3 then -1 else 1) * jacobiSym (z₁'.re.natAbs : ℤ) r := by
    rw [jacobiSym.quadratic_reciprocity hr_odd ha1_odd, mul_comm (r / 2), hqr_sign ha1_odd hr_odd]
  have hqr_r2 : jacobiSym (r : ℤ) z₂'.re.natAbs =
      (if z₂'.re.natAbs % 4 = 3 ∧ r % 4 = 3 then -1 else 1) * jacobiSym (z₂'.re.natAbs : ℤ) r := by
    rw [jacobiSym.quadratic_reciprocity hr_odd ha2_odd, mul_comm (r / 2), hqr_sign ha2_odd hr_odd]
  have hqr_12 : jacobiSym (z₂'.re.natAbs : ℤ) z₁'.re.natAbs * jacobiSym (z₁'.re.natAbs : ℤ) z₂'.re.natAbs =
      (if z₁'.re.natAbs % 4 = 3 ∧ z₂'.re.natAbs % 4 = 3 then -1 else 1) := by
    have hsq : jacobiSym (z₁'.re.natAbs : ℤ) z₂'.re.natAbs ^ 2 = 1 :=
      jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hcop_a)
    rw [jacobiSym.quadratic_reciprocity ha2_odd ha1_odd, mul_comm (z₂'.re.natAbs / 2), hqr_sign ha1_odd ha2_odd]
    linear_combination (if z₁'.re.natAbs % 4 = 3 ∧ z₂'.re.natAbs % 4 = 3 then -1 else 1) * hsq
  -- Expand signs `z₁'.re = intSign z₁'.re * |z₁'.re|` everywhere
  have hz1_sgn : z₁'.re = intSign z₁'.re * (z₁'.re.natAbs : ℤ) := (intSign_mul_natAbs z₁'.re).symm
  have hz2_sgn : z₂'.re = intSign z₂'.re * (z₂'.re.natAbs : ℤ) := (intSign_mul_natAbs z₂'.re).symm
  have hjs1_d : jacobiSym z₁'.re d = jacobiSym (intSign z₁'.re) d * jacobiSym (z₁'.re.natAbs : ℤ) d := by
    conv_lhs => rw [hz1_sgn]; rw [jacobiSym.mul_left]
  have hjs2_d : jacobiSym z₂'.re d = jacobiSym (intSign z₂'.re) d * jacobiSym (z₂'.re.natAbs : ℤ) d := by
    conv_lhs => rw [hz2_sgn]; rw [jacobiSym.mul_left]
  have hjs1_r : jacobiSym z₁'.re r = jacobiSym (intSign z₁'.re) r * jacobiSym (z₁'.re.natAbs : ℤ) r := by
    conv_lhs => rw [hz1_sgn]; rw [jacobiSym.mul_left]
  have hjs2_r : jacobiSym z₂'.re r = jacobiSym (intSign z₂'.re) r * jacobiSym (z₂'.re.natAbs : ℤ) r := by
    conv_lhs => rw [hz2_sgn]; rw [jacobiSym.mul_left]
  have hjs2_1 : jacobiSym z₂'.re z₁'.re.natAbs =
      jacobiSym (intSign z₂'.re) z₁'.re.natAbs * jacobiSym (z₂'.re.natAbs : ℤ) z₁'.re.natAbs := by
    conv_lhs => rw [hz2_sgn]; rw [jacobiSym.mul_left]
  have hjs1_2 : jacobiSym z₁'.re z₂'.re.natAbs =
      jacobiSym (intSign z₁'.re) z₂'.re.natAbs * jacobiSym (z₁'.re.natAbs : ℤ) z₂'.re.natAbs := by
    conv_lhs => rw [hz1_sgn]; rw [jacobiSym.mul_left]
  have hsq_s1r : jacobiSym (intSign z₁'.re) r ^ 2 = 1 := by
    rw [sq, ← jacobiSym.mul_left, ← sq, intSign_sq, jacobiSym.one_left]
  have hsq_s2r : jacobiSym (intSign z₂'.re) r ^ 2 = 1 := by
    rw [sq, ← jacobiSym.mul_left, ← sq, intSign_sq, jacobiSym.one_left]
  rw [jacobiSym.mul_left, jacobiSym.mul_left, hjs1_d, hjs2_d, h1_flip, h2_flip,
      hk1, hk2, hsp1, hsp2, hqr_r1, hqr_r2, hjs2_1, hjs1_2, hjs1_r, hjs2_r]
  dsimp only [sgn1, sgn2, sgn12]
  have hprod_eq : jacobiSym (z₂'.re.natAbs : ℤ) z₁'.re.natAbs * jacobiSym (z₁'.re.natAbs : ℤ) z₂'.re.natAbs =
      (if z₁'.re.natAbs % 4 = 3 ∧ z₂'.re.natAbs % 4 = 3 then -1 else 1) := hqr_12
  calc _ = (jacobiSym (intSign z₁'.re) d *
            (if z₁'.re.natAbs % 4 = 3 ∧ d % 4 = 3 then -1 else 1) *
            jacobiSym (intSign Δ') z₁'.re.natAbs *
            jacobiSym (-1) z₁'.re.natAbs *
            jacobiSym ((2 ^ e : ℕ) : ℤ) z₁'.re.natAbs *
            (if z₁'.re.natAbs % 4 = 3 ∧ r % 4 = 3 then -1 else 1)) *
           (jacobiSym (intSign z₂'.re) d *
            (if z₂'.re.natAbs % 4 = 3 ∧ d % 4 = 3 then -1 else 1) *
            jacobiSym (intSign Δ') z₂'.re.natAbs *
            jacobiSym ((2 ^ e : ℕ) : ℤ) z₂'.re.natAbs *
            (if z₂'.re.natAbs % 4 = 3 ∧ r % 4 = 3 then -1 else 1)) *
           (jacobiSym (intSign z₂'.re) z₁'.re.natAbs *
            jacobiSym (intSign z₁'.re) z₂'.re.natAbs *
            (jacobiSym (z₂'.re.natAbs : ℤ) z₁'.re.natAbs * jacobiSym (z₁'.re.natAbs : ℤ) z₂'.re.natAbs)) *
           gSpin z₁' * gSpin z₂' *
           (jacobiSym (z₁'.re.natAbs : ℤ) r * jacobiSym (z₂'.re.natAbs : ℤ) r) := by ring
    _ = (jacobiSym (intSign z₁'.re) d *
            (if z₁'.re.natAbs % 4 = 3 ∧ d % 4 = 3 then -1 else 1) *
            jacobiSym (intSign Δ') z₁'.re.natAbs *
            jacobiSym (-1) z₁'.re.natAbs *
            jacobiSym ((2 ^ e : ℕ) : ℤ) z₁'.re.natAbs *
            (if z₁'.re.natAbs % 4 = 3 ∧ r % 4 = 3 then -1 else 1)) *
           (jacobiSym (intSign z₂'.re) d *
            (if z₂'.re.natAbs % 4 = 3 ∧ d % 4 = 3 then -1 else 1) *
            jacobiSym (intSign Δ') z₂'.re.natAbs *
            jacobiSym ((2 ^ e : ℕ) : ℤ) z₂'.re.natAbs *
            (if z₂'.re.natAbs % 4 = 3 ∧ r % 4 = 3 then -1 else 1)) *
           (jacobiSym (intSign z₂'.re) z₁'.re.natAbs *
            jacobiSym (intSign z₁'.re) z₂'.re.natAbs *
            (if z₁'.re.natAbs % 4 = 3 ∧ z₂'.re.natAbs % 4 = 3 then -1 else 1)) *
           gSpin z₁' * gSpin z₂' *
           ((jacobiSym (intSign z₁'.re) r ^ 2 * jacobiSym (intSign z₂'.re) r ^ 2) *
            (jacobiSym (z₁'.re.natAbs : ℤ) r * jacobiSym (z₂'.re.natAbs : ℤ) r)) := by
          rw [hprod_eq, hsq_s1r, hsq_s2r, one_mul, one_mul]
    _ = _ := by ring


open scoped BigOperators

/-! ### Section 1: Gaussian–Mellin Identity & Truncated Integral Error -/

/-- Gaussian Fourier identity:
`exp(-u^2) = (1 / (2 √π)) * ∫ ξ : ℝ, exp(-ξ^2 / 4) * exp(i ξ u)`. -/
theorem gaussian_fourier_id (u : ℝ) :
    ((Real.exp (-(u ^ 2)) : ℝ) : ℂ) =
      ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
        ∫ ξ : ℝ, Complex.exp (-((ξ : ℂ) ^ 2) / 4) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)) := by
  have hb : (0 : ℝ) < ((1 / 4 : ℂ)).re := by norm_num
  have hG := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hb (-2 * u)
  -- Simplify RHS: `(π / (1/4))^(1/2) = 2 √π`
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hrhs : ((Real.pi : ℂ) / (1 / 4 : ℂ)) ^ (1 / 2 : ℂ) = ((2 * Real.sqrt Real.pi : ℝ) : ℂ) := by
    have h1 : (Real.pi : ℂ) / (1 / 4 : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h1, show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
    push_cast
    have h2 : (4 * Real.pi : ℝ) ^ ((1 : ℝ) / 2) = 2 * Real.sqrt Real.pi := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
    simpa using congr_arg Complex.ofReal h2
  -- Rewrite integrand: `cexp(-(1/4) * (ξ - 2 u I)^2) = cexp(u^2) * cexp(-ξ^2/4) * cexp(I ξ u)`
  have hfun : (fun ξ : ℝ => Complex.exp (-(1 / 4 : ℂ) * ((ξ : ℂ) + ((-2 * u : ℝ) : ℂ) * Complex.I) ^ 2)) =
      (fun ξ : ℝ => Complex.exp ((u : ℂ) ^ 2) *
        (Complex.exp (-((ξ : ℂ) ^ 2) / 4) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)))) := by
    ext ξ
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -(u : ℂ) ^ 2 * hI2
  rw [hfun, integral_const_mul, hrhs] at hG
  have hmul := congr_arg (fun z : ℂ => ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Complex.exp (-((u : ℂ) ^ 2)) * z) hG
  have hcancel1 : Complex.exp (-((u : ℂ) ^ 2)) * Complex.exp ((u : ℂ) ^ 2) = 1 := by
    rw [← Complex.exp_add]; simp
  have h2sq_ne : (2 * Real.sqrt Real.pi : ℂ) ≠ 0 := by
    have : 0 < 2 * Real.sqrt Real.pi := by positivity
    exact_mod_cast this.ne'
  have hL : ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Complex.exp (-((u : ℂ) ^ 2)) *
      (Complex.exp ((u : ℂ) ^ 2) *
        ∫ ξ : ℝ, Complex.exp (-((ξ : ℂ) ^ 2) / 4) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))) =
      ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
        ∫ ξ : ℝ, Complex.exp (-((ξ : ℂ) ^ 2) / 4) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)) := by
    calc _ = ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
              (Complex.exp (-((u : ℂ) ^ 2)) * Complex.exp ((u : ℂ) ^ 2)) *
              ∫ ξ : ℝ, Complex.exp (-((ξ : ℂ) ^ 2) / 4) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)) := by ring
      _ = _ := by rw [hcancel1, mul_one]
  have hR : ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Complex.exp (-((u : ℂ) ^ 2)) *
      ((2 * Real.sqrt Real.pi : ℝ) : ℂ) = ((Real.exp (-(u ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast
    field_simp [h2sq_ne]
  rw [hL, hR] at hmul
  exact hmul.symm

/-- Tail bound for the Gaussian integral: for `T ≥ 1`,
`∫ ξ in (Set.Icc (-T) T)ᶜ, exp(-ξ^2 / 4) ≤ 8 * exp(-T^2 / 4)`. -/
theorem gaussian_tail_compl_Icc_le {T : ℝ} (hT : 1 ≤ T) :
    ∫ ξ in (Set.Icc (-T) T)ᶜ, Real.exp (-(ξ ^ 2) / 4) ≤ 8 * Real.exp (-(T ^ 2) / 4) := by
  have hint_all : Integrable (fun ξ : ℝ => Real.exp (-(ξ ^ 2) / 4)) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, neg_mul] using
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  have hsplit : (Set.Icc (-T) T)ᶜ = Set.Iio (-T) ∪ Set.Ioi T := by
    ext ξ; simp [Set.mem_Icc, Set.mem_Iio, Set.mem_Ioi]; constructor <;> intro h
    · by_cases h1 : ξ < -T
      · exact Or.inl h1
      · exact Or.inr (by linarith [h (by linarith)])
    · rcases h with h1 | h2 <;> intro hle <;> linarith
  have hdisj : Disjoint (Set.Iio (-T)) (Set.Ioi T) := Set.disjoint_left.mpr (fun ξ h1 h2 => by
    simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith)
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_all.integrableOn hint_all.integrableOn]
  -- Bound `∫_{T}^{∞} exp(-ξ^2 / 4)` using `ξ^2 / 4 ≥ -T^2 / 4 + (T / 2) * ξ` for `ξ ≥ T`
  have hright : ∫ ξ in Set.Ioi T, Real.exp (-(ξ ^ 2) / 4) ≤ 4 * Real.exp (-(T ^ 2) / 4) := by
    have hdom_int : IntegrableOn (fun ξ : ℝ => Real.exp (T ^ 2 / 4) * Real.exp (-(T / 2) * ξ)) (Set.Ioi T) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(T / 2) < 0) T).const_mul _
    have hle : ∫ ξ in Set.Ioi T, Real.exp (-(ξ ^ 2) / 4) ≤
        ∫ ξ in Set.Ioi T, Real.exp (T ^ 2 / 4) * Real.exp (-(T / 2) * ξ) := by
      refine setIntegral_mono_on hint_all.integrableOn hdom_int measurableSet_Ioi (fun ξ _ => ?_)
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (ξ - T)]
    have heval : ∫ ξ in Set.Ioi T, Real.exp (T ^ 2 / 4) * Real.exp (-(T / 2) * ξ) =
        Real.exp (-(T ^ 2) / 4) * (2 / T) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(T / 2) < 0) T]
      have hexp : Real.exp (T ^ 2 / 4) * Real.exp (-(T / 2) * T) = Real.exp (-(T ^ 2) / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      have hTne : T ≠ 0 := by linarith
      calc Real.exp (T ^ 2 / 4) * (-Real.exp (-(T / 2) * T) / -(T / 2))
          = (Real.exp (T ^ 2 / 4) * Real.exp (-(T / 2) * T)) * (2 / T) := by field_simp [hTne]
        _ = Real.exp (-(T ^ 2) / 4) * (2 / T) := by rw [hexp]
    have h2T : 2 / T ≤ 4 := by
      rw [div_le_iff₀ (by linarith : 0 < T)]; linarith
    calc ∫ ξ in Set.Ioi T, Real.exp (-(ξ ^ 2) / 4)
        ≤ Real.exp (-(T ^ 2) / 4) * (2 / T) := hle.trans_eq heval
      _ ≤ Real.exp (-(T ^ 2) / 4) * 4 := mul_le_mul_of_nonneg_left h2T (Real.exp_nonneg _)
      _ = 4 * Real.exp (-(T ^ 2) / 4) := by ring
  have hleft : ∫ ξ in Set.Iio (-T), Real.exp (-(ξ ^ 2) / 4) =
      ∫ ξ in Set.Ioi T, Real.exp (-(ξ ^ 2) / 4) := by
    have h1 := integral_comp_neg_Ioi (c := T) (f := fun ξ : ℝ => Real.exp (-(ξ ^ 2) / 4))
    simp only [neg_sq] at h1
    rw [← integral_Iic_eq_integral_Iio]
    exact h1.symm
  linarith

/-- Truncated Gaussian–Mellin error bound: for any `u : ℝ` and `T ≥ 1`,
`‖exp(-u^2) - (1 / (2 √π)) * ∫ ξ in Set.Icc (-T) T, exp(-ξ^2 / 4) * exp(i ξ u)‖ ≤ 4 * exp(-T^2 / 4)`. -/
theorem gaussian_fourier_trunc_err (u : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    ‖((Real.exp (-(u ^ 2)) : ℝ) : ℂ) -
      ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
        ∫ ξ in Set.Icc (-T) T, Complex.exp (-((ξ : ℂ) ^ 2) / 4) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))‖ ≤
      4 * Real.exp (-(T ^ 2) / 4) := by
  let f : ℝ → ℂ := fun ξ => Complex.exp (-((ξ : ℂ) ^ 2) / 4) * Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))
  have hnorm_f : ∀ ξ : ℝ, ‖f ξ‖ = Real.exp (-(ξ ^ 2) / 4) := fun ξ => by
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    have hre1 : (-((ξ : ℂ) ^ 2) / 4).re = -(ξ ^ 2) / 4 := by
      have : -((ξ : ℂ) ^ 2) / 4 = ((-(ξ ^ 2) / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    have hre2 : (Complex.I * (ξ : ℂ) * (u : ℂ)).re = 0 := by
      rw [show Complex.I * (ξ : ℂ) * (u : ℂ) = ((ξ * u : ℝ) : ℂ) * Complex.I by push_cast; ring]
      simp
    rw [hre1, hre2, Real.exp_zero, mul_one]
  have hint_real : Integrable (fun ξ : ℝ => Real.exp (-(ξ ^ 2) / 4)) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, neg_mul] using
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  have hcont_f : Continuous f := by
    dsimp only [f]; fun_prop
  have hint_f : Integrable f :=
    hint_real.mono' hcont_f.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => (hnorm_f ξ).le)
  have hsplit := integral_add_compl measurableSet_Icc hint_f (s := Set.Icc (-T) T)
  rw [gaussian_fourier_id u, ← hsplit, mul_add, add_sub_cancel_left]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.sqrt Real.pi))]
  have hpi1 : (1 : ℝ) ≤ Real.sqrt Real.pi := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.pi_gt_three]
  have hc_le : 1 / (2 * Real.sqrt Real.pi) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hint_le : ‖∫ ξ in (Set.Icc (-T) T)ᶜ, f ξ‖ ≤ ∫ ξ in (Set.Icc (-T) T)ᶜ, Real.exp (-(ξ ^ 2) / 4) := by
    calc ‖∫ ξ in (Set.Icc (-T) T)ᶜ, f ξ‖
        ≤ ∫ ξ in (Set.Icc (-T) T)ᶜ, ‖f ξ‖ := norm_integral_le_integral_norm _
      _ = ∫ ξ in (Set.Icc (-T) T)ᶜ, Real.exp (-(ξ ^ 2) / 4) := by simp_rw [hnorm_f]
  calc (1 / (2 * Real.sqrt Real.pi)) * ‖∫ ξ in (Set.Icc (-T) T)ᶜ, f ξ‖
      ≤ (1 / 2) * (8 * Real.exp (-(T ^ 2) / 4)) :=
        mul_le_mul hc_le (hint_le.trans (gaussian_tail_compl_Icc_le hT)) (norm_nonneg _) (by norm_num)
    _ = 4 * Real.exp (-(T ^ 2) / 4) := by ring

/-! ### Section 2: Binomial Rank-1 Separation of `(1 + (y - x))^{i ξ}` -/


/-- Primitive integer lattice points `(a, b) ∈ [-L, L]^2` with odd first coordinate `a`. -/
def boxPrimOdd (L : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
    (fun ab => Int.gcd ab.1 ab.2 = 1 ∧ Odd ab.1.natAbs)

lemma card_boxPrimOdd_le {L : ℕ} (hL : 1 ≤ L) :
    ((boxPrimOdd L).card : ℝ) ≤ 9 * (L : ℝ) ^ 2 := by
  have hsub : (boxPrimOdd L).card ≤ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hIcc : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by rw [Int.card_Icc]; omega
  rw [Finset.card_product, hIcc] at hsub
  have hR : ((boxPrimOdd L).card : ℝ) ≤ (2 * (L : ℝ) + 1) * (2 * (L : ℝ) + 1) := by exact_mod_cast hsub
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  nlinarith

lemma card_boxPrimOdd_re_dvd_le {L p : ℕ} (hL : 1 ≤ L) (hp : 1 ≤ p) (hpL : p ≤ L) :
    (((boxPrimOdd L).filter (fun ab => (p : ℤ) ∣ ab.1)).card : ℝ) ≤ 12 * (L : ℝ) ^ 2 / (p : ℝ) := by
  set K := L / p
  have hsub : (boxPrimOdd L).filter (fun ab => (p : ℤ) ∣ ab.1) ⊆
      (Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).image
        (fun kb => (kb.1 * (p : ℤ), kb.2)) := by
    intro ab hab
    rcases Finset.mem_filter.mp hab with ⟨hB, hdvd⟩
    rcases Finset.mem_filter.mp hB with ⟨hpr, _, _⟩
    rcases Finset.mem_product.mp hpr with ⟨ha, hb⟩
    rcases hdvd with ⟨k, hk⟩
    have ha_abs : |ab.1| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp ha)
    have hk_nat : k.natAbs ≤ K := by
      have h1 : p * k.natAbs = ab.1.natAbs := by
        have := congr_arg Int.natAbs hk; simpa [Int.natAbs_mul] using this.symm
      have h2 : ab.1.natAbs ≤ L := by have := abs_le.mp ha_abs; omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
    refine Finset.mem_image.mpr ⟨(k, ab.2), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, hb⟩, ?_⟩
    · constructor <;> omega
    · dsimp only; exact Prod.ext (by linarith) rfl
  have hIccK : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by rw [Int.card_Icc]; omega
  have hIccL : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by rw [Int.card_Icc]; omega
  have hcard : ((boxPrimOdd L).filter (fun ab => (p : ℤ) ∣ ab.1)).card ≤ (2 * K + 1) * (2 * L + 1) := by
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_image_le
      _ = (2 * K + 1) * (2 * L + 1) := by rw [Finset.card_product, hIccK, hIccL]
  have hR : (((boxPrimOdd L).filter (fun ab => (p : ℤ) ∣ ab.1)).card : ℝ) ≤
      (2 * (K : ℝ) + 1) * (2 * (L : ℝ) + 1) := by exact_mod_cast hcard
  have hKp : (K : ℝ) ≤ (L : ℝ) / (p : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (p : ℝ))]
    exact_mod_cast Nat.div_mul_le_self L p
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hL_ge_p : (p : ℝ) ≤ (L : ℝ) := by exact_mod_cast hpL
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h1le : (1 : ℝ) ≤ (L : ℝ) / (p : ℝ) := (one_le_div hp_pos).mpr hL_ge_p
  calc (((boxPrimOdd L).filter (fun ab => (p : ℤ) ∣ ab.1)).card : ℝ)
      ≤ (2 * ((L : ℝ) / (p : ℝ)) + (L : ℝ) / (p : ℝ)) * (2 * (L : ℝ) + (L : ℝ)) := by nlinarith
    _ = 9 * (L : ℝ) ^ 2 / (p : ℝ) := by ring
    _ ≤ 12 * (L : ℝ) ^ 2 / (p : ℝ) := by
        apply div_le_div_of_nonneg_right (by nlinarith) hp_pos.le

/-- Exact L² orthogonality identity for a single modulus `d ≥ 1`:
`∑_{t < d} ‖∑_{ab ∈ B, d ∣ b - t a} α(ab) (a / d)‖²` equals the pair sum
`∑_{z₁, z₂ ∈ B, d ∣ z2Det z₁ z₂} α(z₁) conj(α(z₂)) (z₁.1 * z₂.1 / d)` (as a complex equality). -/
theorem jacobi_line_l2_eq_pair_sum {d : ℕ} (hd : 1 ≤ d) (B : Finset (ℤ × ℤ)) (α : ℤ × ℤ → ℂ) :
    ((∑ t ∈ Finset.range d,
        ‖∑ ab ∈ B, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 : ℝ) : ℂ) =
      ∑ z₁ ∈ B, ∑ z₂ ∈ B,
        if (d : ℤ) ∣ z2Det z₁ z₂ then α z₁ * starRingEnd ℂ (α z₂) * (jacobiSym (z₁.1 * z₂.1) d : ℂ) else 0 := by
  have hd_pos : 0 < d := by omega
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [Complex.ofReal_sum, hsq, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z₁ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z₂ _ => ?_)
  have hterm : ∀ t ∈ Finset.range d,
      (if (d : ℤ) ∣ (z₁.2 - (t : ℤ) * z₁.1) then α z₁ * (jacobiSym z₁.1 d : ℂ) else 0) *
      starRingEnd ℂ (if (d : ℤ) ∣ (z₂.2 - (t : ℤ) * z₂.1) then α z₂ * (jacobiSym z₂.1 d : ℂ) else 0) =
      if (d : ℤ) ∣ (z₁.2 - (t : ℤ) * z₁.1) ∧ (d : ℤ) ∣ (z₂.2 - (t : ℤ) * z₂.1) then
        α z₁ * starRingEnd ℂ (α z₂) * (jacobiSym (z₁.1 * z₂.1) d : ℂ)
      else 0 := by
    intro t _
    by_cases h1 : (d : ℤ) ∣ (z₁.2 - (t : ℤ) * z₁.1) <;>
    by_cases h2 : (d : ℤ) ∣ (z₂.2 - (t : ℤ) * z₂.1)
    · simp only [h1, h2, and_self, ↓reduceIte, map_mul, map_intCast, jacobiSym.mul_left]
      push_cast; ring
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  rw [Finset.sum_congr rfl hterm]
  by_cases hcop : Nat.Coprime z₁.1.natAbs d
  · have hcopZ : IsCoprime z₁.1 (d : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop.gcd_eq_one)
    rcases hcopZ with ⟨u, v, huv⟩
    set t0Z : ℤ := (z₁.2 * u) % (d : ℤ)
    have ht0_nn : 0 ≤ t0Z := Int.emod_nonneg _ (by positivity)
    have ht0_lt : t0Z < (d : ℤ) := Int.emod_lt_of_pos _ (by positivity)
    set t₀ : ℕ := t0Z.toNat
    have ht0_cast : (t₀ : ℤ) = t0Z := Int.toNat_of_nonneg ht0_nn
    have ht0_mem : t₀ ∈ Finset.range d := Finset.mem_range.mpr (by omega)
    have ht0_dvd : (d : ℤ) ∣ (z₁.2 - (t₀ : ℤ) * z₁.1) := by
      rw [ht0_cast]
      have hd1 : (d : ℤ) ∣ (z₁.2 * u - t0Z) := Int.modEq_iff_dvd.mp (Int.mod_modEq (z₁.2 * u) _)
      have hid : z₁.2 - t0Z * z₁.1 = z₁.1 * (z₁.2 * u - t0Z) + (d : ℤ) * (z₁.2 * v) := by
        linear_combination -z₁.2 * huv
      rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_right _ _)
    have huniq : ∀ t ∈ Finset.range d, (d : ℤ) ∣ (z₁.2 - (t : ℤ) * z₁.1) ↔ t = t₀ := by
      intro t ht
      constructor
      · intro hdt
        have hdiff : (d : ℤ) ∣ ((t : ℤ) - (t₀ : ℤ)) * z₁.1 := by
          have hid : ((t : ℤ) - (t₀ : ℤ)) * z₁.1 = (z₁.2 - (t₀ : ℤ) * z₁.1) - (z₁.2 - (t : ℤ) * z₁.1) := by ring
          rw [hid]; exact dvd_sub ht0_dvd hdt
        have hcopZ' : IsCoprime (d : ℤ) z₁.1 := ⟨v, u, by linarith⟩
        rcases hcopZ'.dvd_of_dvd_mul_right hdiff with ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_contra hne
          have h1 : (d : ℤ) ≤ |(t : ℤ) - (t₀ : ℤ)| := by
            rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have := Int.one_le_abs hne; nlinarith [Nat.cast_nonneg (α := ℤ) d]
          have h2 : |(t : ℤ) - (t₀ : ℤ)| < (d : ℤ) := by
            have := Finset.mem_range.mp ht; rw [abs_lt]; constructor <;> omega
          omega
        rw [hq0, mul_zero] at hq; omega
      · rintro rfl; exact ht0_dvd
    have hdet_iff : (d : ℤ) ∣ (z₂.2 - (t₀ : ℤ) * z₂.1) ↔ (d : ℤ) ∣ z2Det z₁ z₂ := by
      have hid : z₁.1 * (z₂.2 - (t₀ : ℤ) * z₂.1) = z2Det z₁ z₂ + z₂.1 * (z₁.2 - (t₀ : ℤ) * z₁.1) := by
        unfold z2Det; ring
      have hcopZ' : IsCoprime (d : ℤ) z₁.1 := ⟨v, u, by linarith⟩
      constructor
      · intro h2
        have h1 : (d : ℤ) ∣ z2Det z₁ z₂ + z₂.1 * (z₁.2 - (t₀ : ℤ) * z₁.1) := by
          rw [← hid]; exact dvd_mul_of_dvd_right h2 _
        exact (dvd_add_left (dvd_mul_of_dvd_right ht0_dvd _)).mp h1
      · intro hdet
        have h1 : (d : ℤ) ∣ z₁.1 * (z₂.2 - (t₀ : ℤ) * z₂.1) := by
          rw [hid]; exact dvd_add hdet (dvd_mul_of_dvd_right ht0_dvd _)
        exact hcopZ'.dvd_of_dvd_mul_left h1
    rw [Finset.sum_eq_single t₀]
    · simp only [ht0_dvd, true_and, hdet_iff]
    · intro t ht hne
      have : ¬ (d : ℤ) ∣ (z₁.2 - (t : ℤ) * z₁.1) := fun h => hne ((huniq t ht).mp h)
      simp [this]
    · intro h; exact absurd ht0_mem h
  · have hj0 : jacobiSym (z₁.1 * z₂.1) d = 0 := by
      haveI : NeZero d := ⟨by omega⟩
      rw [jacobiSym.mul_left]
      have h1 : jacobiSym z₁.1 d = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr (fun hg => by
        apply hcop; simpa [Int.gcd, Nat.Coprime] using hg)
      rw [h1, zero_mul]
    simp [hj0]

/-! ### Section 2: Determinant Fibre Counting & Divisor Moments on `q ∣ z2Det` -/

/-- For any primitive `z₁` with `z₁.1 ≠ 0` and any `m : ℤ`, the number of `z₂ ∈ [-L, L]^2`
with `z2Det z₁ z₂ = m` is at most `4 * L / max |z₁.1| |z₁.2| + 1`. -/
lemma card_z2_of_z2Det_eq_le {L : ℕ} {z₁ : ℤ × ℤ} (hprim : Int.gcd z₁.1 z₁.2 = 1) (ha1 : z₁.1 ≠ 0) (m : ℤ) :
    ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun z₂ => z2Det z₁ z₂ = m)).card ≤
      4 * L / max z₁.1.natAbs z₁.2.natAbs + 1 := by
  set S := (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
    (fun z₂ => z2Det z₁ z₂ = m)
  set r := max z₁.1.natAbs z₁.2.natAbs
  have hr_pos : 1 ≤ r := by
    have : 1 ≤ z₁.1.natAbs := Int.natAbs_pos.mpr ha1
    exact this.trans (le_max_left _ _)
  by_cases hne : S.Nonempty
  · rcases hne with ⟨z₀, hz₀⟩
    have hz₀_mem := Finset.mem_filter.mp hz₀
    have hz₀_box := Finset.mem_product.mp hz₀_mem.1
    have ha0 : |z₀.1| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hz₀_box.1)
    have hb0 : |z₀.2| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hz₀_box.2)
    set K := 2 * L / r
    have hsub : S ⊆ (Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun k => (z₀.1 + k * z₁.1, z₀.2 + k * z₁.2)) := by
      intro z₂ hz₂
      have hz₂_mem := Finset.mem_filter.mp hz₂
      have hz₂_box := Finset.mem_product.mp hz₂_mem.1
      have ha2 : |z₂.1| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hz₂_box.1)
      have hb2 : |z₂.2| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hz₂_box.2)
      have hdet0 : z₁.1 * (z₂.2 - z₀.2) = z₁.2 * (z₂.1 - z₀.1) := by
        have h1 := hz₀_mem.2; have h2 := hz₂_mem.2; unfold z2Det at h1 h2; linarith
      have hcop : IsCoprime z₁.1 z₁.2 := Int.isCoprime_iff_gcd_eq_one.mpr hprim
      rcases hcop.dvd_of_dvd_mul_left ⟨z₂.2 - z₀.2, hdet0.symm⟩ with ⟨k, hk⟩
      have hk2 : z₂.2 - z₀.2 = k * z₁.2 := mul_left_cancel₀ ha1 (by rw [hdet0, hk]; ring)
      have hka : k.natAbs * z₁.1.natAbs ≤ 2 * L := by
        have h1 : k.natAbs * z₁.1.natAbs = (z₂.1 - z₀.1).natAbs := by
          have := congr_arg Int.natAbs hk; simpa [Int.natAbs_mul, mul_comm] using this.symm
        have := abs_le.mp ha0; have := abs_le.mp ha2
        rw [h1]; omega
      have hkb : k.natAbs * z₁.2.natAbs ≤ 2 * L := by
        have h1 : k.natAbs * z₁.2.natAbs = (z₂.2 - z₀.2).natAbs := by
          have := congr_arg Int.natAbs hk2; simpa [Int.natAbs_mul] using this.symm
        have := abs_le.mp hb0; have := abs_le.mp hb2
        rw [h1]; omega
      have hkr : k.natAbs * r ≤ 2 * L := by
        dsimp only [r]; rcases le_total z₁.1.natAbs z₁.2.natAbs with hle | hle
        · rw [max_eq_right hle]; exact hkb
        · rw [max_eq_left hle]; exact hka
      have hk_leK : k.natAbs ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr hkr
      refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      exact Prod.ext (by linarith) (by linarith)
    have hcardI : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by rw [Int.card_Icc]; omega
    have h2K : 2 * K ≤ 4 * L / r := by
      have h1 : (2 * K) * r ≤ 4 * L := by
        calc (2 * K) * r = 2 * (K * r) := by ring
          _ ≤ 2 * (2 * L) := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self (2 * L) r)
          _ = 4 * L := by ring
      exact (Nat.le_div_iff_mul_le (by omega)).mpr h1
    calc S.card ≤ ((Finset.Icc (-(K : ℤ)) (K : ℤ)).image _).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc (-(K : ℤ)) (K : ℤ)).card := Finset.card_image_le
      _ = 2 * K + 1 := hcardI
      _ ≤ 4 * L / r + 1 := by omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- For `L ≥ 1`, `B ⊆ boxPrimOdd L`, and any `m ≥ 1`, the number of pairs `(z₁, z₂) ∈ B × B`
with `|z2Det z₁ z₂| = m` is at most `120 * L ^ 2`. -/
theorem card_pairs_z2Det_eq_le {L m : ℕ} (hL : 1 ≤ L) {B : Finset (ℤ × ℤ)} (hB : B ⊆ boxPrimOdd L) :
    ((B ×ˢ B).filter (fun p => (z2Det p.1 p.2).natAbs = m)).card ≤ 120 * L ^ 2 := by
  have hfibre : ∀ z₁ ∈ B,
      (B.filter (fun z₂ => (z2Det z₁ z₂).natAbs = m)).card ≤
        2 * (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1) := by
    intro z₁ hz₁
    have hz₁_mem := Finset.mem_filter.mp (hB hz₁)
    have ha1_ne : z₁.1 ≠ 0 := by
      intro h0; rw [h0] at hz₁_mem; simp at hz₁_mem
    have hsub : B.filter (fun z₂ => (z2Det z₁ z₂).natAbs = m) ⊆
        ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun z₂ => z2Det z₁ z₂ = (m : ℤ))) ∪
        ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun z₂ => z2Det z₁ z₂ = -(m : ℤ))) := by
      intro z₂ hz₂
      rcases Finset.mem_filter.mp hz₂ with ⟨hz₂B, hnat⟩
      have hz₂_box := (Finset.mem_filter.mp (hB hz₂B)).1
      rcases Int.natAbs_eq_iff.mp hnat with hpos | hneg
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz₂_box, hpos⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz₂_box, hneg⟩)
    calc (B.filter (fun z₂ => (z2Det z₁ z₂).natAbs = m)).card
        ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1) + (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1) :=
          Nat.add_le_add (card_z2_of_z2Det_eq_le hz₁_mem.2.1 ha1_ne (m : ℤ))
            (card_z2_of_z2Det_eq_le hz₁_mem.2.1 ha1_ne (-(m : ℤ)))
      _ = 2 * (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1) := by ring
  have hsum_card : ((B ×ˢ B).filter (fun p => (z2Det p.1 p.2).natAbs = m)).card =
      ∑ z₁ ∈ B, (B.filter (fun z₂ => (z2Det z₁ z₂).natAbs = m)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun z₁ _ => by rw [Finset.card_filter])
  rw [hsum_card]
  have h1 : (∑ z₁ ∈ B, (B.filter (fun z₂ => (z2Det z₁ z₂).natAbs = m)).card) ≤
      ∑ z₁ ∈ B, 2 * (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1) :=
    Finset.sum_le_sum hfibre
  have hB_box : B ⊆ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
      (fun z₁ => 1 ≤ max z₁.1.natAbs z₁.2.natAbs) := by
    intro z₁ hz₁
    have hmem := Finset.mem_filter.mp (hB hz₁)
    refine Finset.mem_filter.mpr ⟨hmem.1, ?_⟩
    have ha1_pos : 1 ≤ z₁.1.natAbs := by rcases hmem.2.2 with ⟨k, hk⟩; omega
    exact ha1_pos.trans (le_max_left _ _)
  have h2 : (∑ z₁ ∈ B, 2 * (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1)) ≤
      ∑ r ∈ Finset.Icc 1 L,
        (((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
          (fun z₁ => max z₁.1.natAbs z₁.2.natAbs = r)).card) * (2 * (4 * L / r + 1)) := by
    calc (∑ z₁ ∈ B, 2 * (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1))
        ≤ ∑ z₁ ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
            (fun z₁ => 1 ≤ max z₁.1.natAbs z₁.2.natAbs), 2 * (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1) :=
          Finset.sum_le_sum_of_subset hB_box
      _ = ∑ r ∈ Finset.Icc 1 L, ∑ z₁ ∈ ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
            (fun z₁ => 1 ≤ max z₁.1.natAbs z₁.2.natAbs)).filter (fun z₁ => max z₁.1.natAbs z₁.2.natAbs = r),
              2 * (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1) := by
          symm
          refine Finset.sum_fiberwise_of_maps_to (fun z₁ hz₁ => ?_) _
          rcases Finset.mem_filter.mp hz₁ with ⟨hpr, h1r⟩
          rcases Finset.mem_product.mp hpr with ⟨ha, hb⟩
          have ha_le := Finset.mem_Icc.mp ha; have hb_le := Finset.mem_Icc.mp hb
          exact Finset.mem_Icc.mpr ⟨h1r, max_le (by omega) (by omega)⟩
      _ = _ := by
          refine Finset.sum_congr rfl (fun r hr => ?_)
          have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
          have heq_f : ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
                (fun z₁ => 1 ≤ max z₁.1.natAbs z₁.2.natAbs)).filter (fun z₁ => max z₁.1.natAbs z₁.2.natAbs = r) =
              (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
                (fun z₁ => max z₁.1.natAbs z₁.2.natAbs = r) := by
            ext z₁; simp only [Finset.mem_filter]; constructor
            · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
          rw [heq_f]
          calc ∑ z₁ ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
                (fun z₁ => max z₁.1.natAbs z₁.2.natAbs = r), 2 * (4 * L / max z₁.1.natAbs z₁.2.natAbs + 1)
              = ∑ _z₁ ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
                (fun z₁ => max z₁.1.natAbs z₁.2.natAbs = r), 2 * (4 * L / r + 1) :=
                Finset.sum_congr rfl (fun z₁ hz₁ => by rw [(Finset.mem_filter.mp hz₁).2])
            _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hshell : ∀ r ∈ Finset.Icc 1 L,
      ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun z₁ => max z₁.1.natAbs z₁.2.natAbs = r)).card ≤ 12 * r := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hsub : (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
          (fun z₁ => max z₁.1.natAbs z₁.2.natAbs = r) ⊆
        (({(r : ℤ), -(r : ℤ)} ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)) ∪
         (Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ {(r : ℤ), -(r : ℤ)})) := by
      intro z₁ hz₁
      have hm := (Finset.mem_filter.mp hz₁).2
      have h1 : z₁.1.natAbs ≤ r := hm ▸ le_max_left _ _
      have h2 : z₁.2.natAbs ≤ r := hm ▸ le_max_right _ _
      have hor : z₁.1.natAbs = r ∨ z₁.2.natAbs = r := by omega
      rcases hor with ha | hb
      · apply Finset.mem_union_left
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        rcases Int.natAbs_eq_iff.mp ha with h | h <;> simp [h]
      · apply Finset.mem_union_right
        refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        rcases Int.natAbs_eq_iff.mp hb with h | h <;> simp [h]
    have hIccr : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by rw [Int.card_Icc]; omega
    have hpair : ({(r : ℤ), -(r : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ({(r : ℤ), -(r : ℤ)} ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)).card +
          (Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ {(r : ℤ), -(r : ℤ)}).card := Finset.card_union_le _ _
      _ = ({(r : ℤ), -(r : ℤ)} : Finset ℤ).card * (2 * r + 1) +
          (2 * r + 1) * ({(r : ℤ), -(r : ℤ)} : Finset ℤ).card := by rw [Finset.card_product, Finset.card_product, hIccr]
      _ ≤ 2 * (2 * r + 1) + (2 * r + 1) * 2 := by nlinarith
      _ ≤ 12 * r := by omega
  have h3 : (∑ r ∈ Finset.Icc 1 L,
        ((Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
          (fun z₁ => max z₁.1.natAbs z₁.2.natAbs = r)).card * (2 * (4 * L / r + 1))) ≤
      ∑ _r ∈ Finset.Icc 1 L, 120 * L := by
    refine Finset.sum_le_sum (fun r hr => ?_)
    have hrL : r ≤ L := (Finset.mem_Icc.mp hr).2
    have hmul : r * (4 * L / r) ≤ 4 * L := Nat.mul_div_le (4 * L) r
    calc _ ≤ (12 * r) * (2 * (4 * L / r + 1)) := Nat.mul_le_mul_right _ (hshell r hr)
      _ = 24 * (r * (4 * L / r)) + 24 * r := by ring
      _ ≤ 24 * (4 * L) + 24 * L := by nlinarith
      _ = 120 * L := by ring
  have h4 : (∑ _r ∈ Finset.Icc 1 L, 120 * L) = 120 * L ^ 2 := by
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; have : L + 1 - 1 = L := by omega
    rw [this]; ring
  exact ((h1.trans h2).trans h3).trans_eq h4

/-- Determinant size bound on `boxPrimOdd L`: `|z2Det z₁ z₂| ≤ 2 * L ^ 2`. -/
lemma z2Det_natAbs_le_of_mem_boxPrimOdd {L : ℕ} {z₁ z₂ : ℤ × ℤ}
    (hz₁ : z₁ ∈ boxPrimOdd L) (hz₂ : z₂ ∈ boxPrimOdd L) :
    (z2Det z₁ z₂).natAbs ≤ 2 * L ^ 2 := by
  have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hz₁).1
  have h2 := Finset.mem_product.mp (Finset.mem_filter.mp hz₂).1
  have ha1 : |z₁.1| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp h1.1)
  have hb1 : |z₁.2| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp h1.2)
  have ha2 : |z₂.1| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp h2.1)
  have hb2 : |z₂.2| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp h2.2)
  have hdet : |z2Det z₁ z₂| ≤ 2 * (L : ℤ) ^ 2 := by
    unfold z2Det
    calc |z₁.1 * z₂.2 - z₁.2 * z₂.1|
        ≤ |z₁.1 * z₂.2| + |z₁.2 * z₂.1| := abs_sub _ _
      _ = |z₁.1| * |z₂.2| + |z₁.2| * |z₂.1| := by rw [abs_mul, abs_mul]
      _ ≤ (L : ℤ) * (L : ℤ) + (L : ℤ) * (L : ℤ) := by nlinarith [abs_nonneg z₁.1, abs_nonneg z₂.2, abs_nonneg z₁.2, abs_nonneg z₂.1]
      _ = 2 * (L : ℤ) ^ 2 := by ring
  have hcast : ((z2Det z₁ z₂).natAbs : ℤ) ≤ ((2 * L ^ 2 : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs]; exact_mod_cast hdet
  exact_mod_cast hcast

/-- Divisor-moment bound over primitive pairs `(z₁, z₂) ∈ B × B` (`B ⊆ boxPrimOdd L`)
with `z2Det z₁ z₂ ≠ 0`, `q ∣ z2Det z₁ z₂`, and `|z2Det z₁ z₂| ≤ M_cap` (`q ≤ M_cap`):
`∑ τ(|Δ|)^r ≤ 120 * L^2 * τ(q)^r * (M_cap / q) * (log(M_cap / q) + 1)^{2^r}`. -/

lemma seam_line_param_iff {r : ℕ} (hr : 1 ≤ r) {p₁ p₂ : ℤ × ℤ}
    (hprim₁ : Int.gcd p₁.1 p₁.2 = 1) (hprim₂ : Int.gcd p₂.1 p₂.2 = 1) :
    ((r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs) ↔
    ∃! t : ℕ, t ∈ Finset.range r ∧ (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) ∧ (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) := by
  constructor
  · rintro ⟨hdet, hcop₁, hcop₂⟩
    have hcop₁' : IsCoprime p₁.1 (r : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by
        have h1 : Int.gcd p₁.1 (r : ℤ) = Nat.gcd p₁.1.natAbs r := by simp [Int.gcd]
        rw [h1, Nat.gcd_comm]; exact hcop₁.gcd_eq_one)
    have hcop₁'_save := hcop₁'
    rcases hcop₁'_save with ⟨u, v, huv⟩
    set t_int : ℤ := (p₁.2 * u) % (r : ℤ)
    have hr_pos : (0 : ℤ) < (r : ℤ) := by positivity
    have ht_nn : 0 ≤ t_int := Int.emod_nonneg _ hr_pos.ne'
    have ht_lt : t_int < (r : ℤ) := Int.emod_lt_of_pos _ hr_pos
    set t : ℕ := t_int.toNat
    have ht_cast : (t : ℤ) = t_int := Int.toNat_of_nonneg ht_nn
    have ht_mem : t ∈ Finset.range r := Finset.mem_range.mpr (by omega)
    have hd1 : (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) := by
      have hmod : (r : ℤ) ∣ (p₁.2 * u - t_int) := by
        refine ⟨(p₁.2 * u) / (r : ℤ), ?_⟩
        have := Int.mul_ediv_add_emod (p₁.2 * u) (r : ℤ); linarith
      have hid : p₁.2 - (t : ℤ) * p₁.1 = p₁.2 * v * (r : ℤ) + p₁.1 * (p₁.2 * u - t_int) := by
        rw [ht_cast]
        calc p₁.2 - t_int * p₁.1 = p₁.2 * (u * p₁.1 + v * (r : ℤ)) - t_int * p₁.1 := by rw [huv, mul_one]
          _ = p₁.2 * v * (r : ℤ) + p₁.1 * (p₁.2 * u - t_int) := by ring
      rw [hid]; exact dvd_add ⟨p₁.2 * v, by ring⟩ (dvd_mul_of_dvd_right hmod _)
    have hd2 : (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) := by
      have hmul : (r : ℤ) ∣ p₁.1 * (p₂.2 - (t : ℤ) * p₂.1) := by
        have hid : p₁.1 * (p₂.2 - (t : ℤ) * p₂.1) = z2Det p₁ p₂ + p₂.1 * (p₁.2 - (t : ℤ) * p₁.1) := by
          unfold z2Det; ring
        rw [hid]; exact dvd_add hdet (dvd_mul_of_dvd_right hd1 _)
      have hcop_rev : IsCoprime (r : ℤ) p₁.1 := hcop₁'.symm
      exact hcop_rev.dvd_of_dvd_mul_left hmul
    refine ⟨t, ⟨ht_mem, hd1, hd2⟩, ?_⟩
    rintro t' ⟨ht'_mem, hd1', _⟩
    have ht'_lt : t' < r := Finset.mem_range.mp ht'_mem
    have hsub : (r : ℤ) ∣ ((t' : ℤ) - (t : ℤ)) * p₁.1 := by
      have hid : ((t' : ℤ) - (t : ℤ)) * p₁.1 = (p₁.2 - (t : ℤ) * p₁.1) - (p₁.2 - (t' : ℤ) * p₁.1) := by ring
      rw [hid]; exact dvd_sub hd1 hd1'
    have hdiff : (r : ℤ) ∣ ((t' : ℤ) - (t : ℤ)) := hcop₁'.symm.dvd_of_dvd_mul_right hsub
    rcases hdiff with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega
  · rintro ⟨t, ⟨_, hd1, hd2⟩, _⟩
    have hcop_of : ∀ p : ℤ × ℤ, Int.gcd p.1 p.2 = 1 → (r : ℤ) ∣ (p.2 - (t : ℤ) * p.1) → Nat.Coprime r p.1.natAbs := by
      intro p hp hd
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
      have hqr : (q : ℤ) ∣ (r : ℤ) := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_left _ _))
      have hq1 : (q : ℤ) ∣ p.1 := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_right _ _))
      have hq2 : (q : ℤ) ∣ p.2 := by
        have hid : p.2 = (p.2 - (t : ℤ) * p.1) + (t : ℤ) * p.1 := by ring
        rw [hid]; exact dvd_add (dvd_trans hqr hd) (dvd_mul_of_dvd_right hq1 _)
      have hqg : q ∣ Int.gcd p.1 p.2 := Nat.dvd_gcd (Int.natCast_dvd.mp hq1) (Int.natCast_dvd.mp hq2)
      rw [hp] at hqg; exact hq.ne_one (Nat.dvd_one.mp hqg)
    have hdet : (r : ℤ) ∣ z2Det p₁ p₂ := by
      have hid : z2Det p₁ p₂ = p₁.1 * (p₂.2 - (t : ℤ) * p₂.1) - p₂.1 * (p₁.2 - (t : ℤ) * p₁.1) := by
        unfold z2Det; ring
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_right hd1 _)
    exact ⟨hdet, hcop_of p₁ hprim₁ hd1, hcop_of p₂ hprim₂ hd2⟩

/-- Bilinear Heath-Brown QLS bound on `[-M, M]^2` for `r ∈ oddSqfDyadicDiv R T_τ` coprime to `g`. -/
theorem seam_dyadic_jacobi_bilinear_le {C_hb ε : ℝ} (hC : 0 < C_hb) (hε : 0 < ε)
    (hPrimal : ∀ {M' R' T_τ' D₀' : ℕ}, 1 ≤ M' → 1 ≤ R' → 1 ≤ D₀' → D₀' ≤ 2 * R' →
      ∀ (α : ℤ × ℤ → ℂ),
        let Dset := oddSqfDyadicDiv R' T_τ'
        let L_f := 2 * M' + 2
        let K : ℝ := ((M' : ℝ) * (2 * (R' : ℝ))) ^ ε
        let M_qls : ℝ := (D₀' : ℝ) +
          4 * C_hb * K * (4 * (D₀' : ℝ) * (M' : ℝ) +
            ((Nat.log 2 M' + 1 : ℕ) : ℝ) * Real.sqrt (M' : ℝ) * (2 * (R' : ℝ)))
        let B_tot : ℝ :=
          8 * (T_τ' : ℝ) * ((2 / (D₀' : ℝ)) * ((L_f : ℝ) + 12 * (R' : ℝ)) ^ 2 +
              48 * (R' : ℝ) * ((L_f : ℝ) + 12 * (R' : ℝ))) +
          4 * ((L_f : ℝ) + (D₀' : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ' : ℝ) / (R' : ℝ)) * M_qls
        (∑ r ∈ Dset, ∑ t ∈ Finset.range r,
            ‖∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ),
                if (r : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 r : ℂ) else 0‖ ^ 2) ≤
          B_tot * ∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ), ‖α ab‖ ^ 2)
    {M R T_τ D₀ g : ℕ} (hM : 1 ≤ M) (hR : 1 ≤ R) (hD₀ : 1 ≤ D₀) (hD₀_le : D₀ ≤ 2 * R) (hg : 1 ≤ g)
    (v₁ v₂ : ℤ × ℤ)
    {S₁ S₂ : Finset (ℤ × ℤ)}
    (hS₁ : S₁ ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ))
    (hS₂ : S₂ ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ))
    (hprim₁ : ∀ p ∈ S₁, Int.gcd p.1 p.2 = 1 ∧ (g : ℤ) ∣ (p.1 * v₁.1 + p.2 * v₂.1))
    (hprim₂ : ∀ p ∈ S₂, Int.gcd p.1 p.2 = 1 ∧ (g : ℤ) ∣ (p.1 * v₁.1 + p.2 * v₂.1))
    {β₁ β₂ : ℤ × ℤ → ℂ} (hβ₁ : ∀ p, ‖β₁ p‖ ≤ 1) (hβ₂ : ∀ p, ‖β₂ p‖ ≤ 1)
    {w : ℕ → ℂ} (hw : ∀ r, ‖w r‖ ≤ 1) :
    let Dsub := (oddSqfDyadicDiv R T_τ).filter (fun r => Nat.Coprime g r)
    let L_f := 2 * M + 2
    let K : ℝ := ((M : ℝ) * (2 * (R : ℝ))) ^ ε
    let M_qls : ℝ := (D₀ : ℝ) +
      4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ) +
        ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))
    let B_tot : ℝ :=
      8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 +
          48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (R : ℝ)) * M_qls
    let a' : ℤ × ℤ → ℤ := fun p => (p.1 * v₁.1 + p.2 * v₂.1) / (g : ℤ)
    ‖∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂, β₁ p₁ * β₂ p₂ *
      ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
        w r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)‖ ≤
      B_tot * Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ)) := by
  dsimp only
  set Dset := oddSqfDyadicDiv R T_τ
  set Dsub := Dset.filter (fun r => Nat.Coprime g r)
  set a' : ℤ × ℤ → ℤ := fun p => (p.1 * v₁.1 + p.2 * v₂.1) / (g : ℤ)
  set Box := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  -- Step 1: Swap sums to bring `r ∈ Dsub` and `t ∈ range r` outside
  have hswap :
      (∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂, β₁ p₁ * β₂ p₂ *
        ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
          w r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)) =
      ∑ r ∈ Dsub, w r * ∑ t ∈ Finset.range r, (jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℂ) *
        (∑ p₁ ∈ S₁, if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
        (∑ p₂ ∈ S₂, if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0) := by
    have h1 : ∀ p₁ ∈ S₁, ∀ p₂ ∈ S₂,
        β₁ p₁ * β₂ p₂ *
          ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
            w r * (jacobiSym (a' p₁ * a' p₂) r : ℂ) =
        ∑ r ∈ Dsub, w r * ∑ t ∈ Finset.range r, (jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℂ) *
          ((if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
           (if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0)) := by
      intro p₁ hp₁ p₂ hp₂
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hr1 : 1 ≤ r := by
        have h := (Finset.mem_filter.mp hr).1
        simp only [Dset, oddSqfDyadicDiv, oddSqf, Finset.mem_filter, Finset.mem_Icc] at h
        exact h.1.1.1
      have hcop_gr : Nat.Coprime g r := (Finset.mem_filter.mp hr).2
      have hbij := seam_line_param_iff hr1 (hprim₁ p₁ hp₁).1 (hprim₂ p₂ hp₂).1
      by_cases hcond : (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs
      · rw [if_pos hcond]
        rcases hbij.mp hcond with ⟨t₀, ⟨ht₀_mem, hd1, hd2⟩, huniq⟩
        have hsum_t : (∑ t ∈ Finset.range r, (jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℂ) *
            ((if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
             (if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0))) =
            (jacobiSym ((v₁.1 + (t₀ : ℤ) * v₂.1) ^ 2) r : ℂ) *
              ((β₁ p₁ * (jacobiSym p₁.1 r : ℂ)) * (β₂ p₂ * (jacobiSym p₂.1 r : ℂ))) := by
          rw [Finset.sum_eq_single t₀]
          · simp [hd1, hd2]
          · intro t ht hne
            by_cases h12 : (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) ∧ (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1)
            · exact absurd (huniq t ⟨ht, h12.1, h12.2⟩) hne
            · by_cases h1' : (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1)
              · have h2' : ¬ (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) := fun h => h12 ⟨h1', h⟩
                simp [h2']
              · simp [h1']
          · intro hnot; exact absurd ht₀_mem hnot
        rw [hsum_t]
        have hjs_eq : jacobiSym (a' p₁ * a' p₂) r =
            jacobiSym ((v₁.1 + (t₀ : ℤ) * v₂.1) ^ 2) r * jacobiSym p₁.1 r * jacobiSym p₂.1 r := by
          have hg1 : (g : ℤ) * a' p₁ = p₁.1 * v₁.1 + p₁.2 * v₂.1 := Int.mul_ediv_cancel' (hprim₁ p₁ hp₁).2
          have hg2 : (g : ℤ) * a' p₂ = p₂.1 * v₁.1 + p₂.2 * v₂.1 := Int.mul_ediv_cancel' (hprim₂ p₂ hp₂).2
          have hcong1 : (g : ℤ) * a' p₁ ≡ p₁.1 * (v₁.1 + (t₀ : ℤ) * v₂.1) [ZMOD (r : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            have hid : p₁.1 * (v₁.1 + (t₀ : ℤ) * v₂.1) - (g : ℤ) * a' p₁ = -v₂.1 * (p₁.2 - (t₀ : ℤ) * p₁.1) := by
              rw [hg1]; ring
            rw [hid]; exact dvd_mul_of_dvd_right hd1 _
          have hcong2 : (g : ℤ) * a' p₂ ≡ p₂.1 * (v₁.1 + (t₀ : ℤ) * v₂.1) [ZMOD (r : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            have hid : p₂.1 * (v₁.1 + (t₀ : ℤ) * v₂.1) - (g : ℤ) * a' p₂ = -v₂.1 * (p₂.2 - (t₀ : ℤ) * p₂.1) := by
              rw [hg2]; ring
            rw [hid]; exact dvd_mul_of_dvd_right hd2 _
          have hprod_cong : ((g : ℤ) ^ 2) * (a' p₁ * a' p₂) ≡
              ((v₁.1 + (t₀ : ℤ) * v₂.1) ^ 2) * (p₁.1 * p₂.1) [ZMOD (r : ℤ)] := by
            have h1 := hcong1.mul hcong2
            have hL : (g : ℤ) * a' p₁ * ((g : ℤ) * a' p₂) = (g : ℤ) ^ 2 * (a' p₁ * a' p₂) := by ring
            have hR : p₁.1 * (v₁.1 + (t₀ : ℤ) * v₂.1) * (p₂.1 * (v₁.1 + (t₀ : ℤ) * v₂.1)) =
                (v₁.1 + (t₀ : ℤ) * v₂.1) ^ 2 * (p₁.1 * p₂.1) := by ring
            rwa [hL, hR] at h1
          have hg2_one : jacobiSym ((g : ℤ) ^ 2) r = 1 := by
            rw [sq, jacobiSym.mul_left, ← sq]
            exact jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hcop_gr)
          calc jacobiSym (a' p₁ * a' p₂) r
              = jacobiSym ((g : ℤ) ^ 2 * (a' p₁ * a' p₂)) r := by symm; rw [jacobiSym.mul_left, hg2_one, one_mul]
            _ = jacobiSym ((v₁.1 + (t₀ : ℤ) * v₂.1) ^ 2 * (p₁.1 * p₂.1)) r := jacobiSym.mod_left' hprod_cong
            _ = jacobiSym ((v₁.1 + (t₀ : ℤ) * v₂.1) ^ 2) r * jacobiSym p₁.1 r * jacobiSym p₂.1 r := by
                rw [jacobiSym.mul_left, jacobiSym.mul_left, mul_assoc]
        rw [hjs_eq]; push_cast; ring
      · rw [if_neg hcond]
        have hzero : ∀ t ∈ Finset.range r,
            (if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
            (if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0) = 0 := by
          intro t ht
          by_cases hd1 : (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1)
          · by_cases hd2 : (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1)
            · exfalso; apply hcond; rw [hbij]
              have hcop1 : Nat.Coprime r p₁.1.natAbs := by
                rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne1
                obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
                have hqr : (q : ℤ) ∣ (r : ℤ) := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_left _ _))
                have hq1 : (q : ℤ) ∣ p₁.1 := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_right _ _))
                have hq2 : (q : ℤ) ∣ p₁.2 := by
                  have hid : p₁.2 = (p₁.2 - (t : ℤ) * p₁.1) + (t : ℤ) * p₁.1 := by ring
                  rw [hid]; exact dvd_add (dvd_trans hqr hd1) (dvd_mul_of_dvd_right hq1 _)
                have hqg : q ∣ Int.gcd p₁.1 p₁.2 := Nat.dvd_gcd (Int.natCast_dvd.mp hq1) (Int.natCast_dvd.mp hq2)
                rw [(hprim₁ p₁ hp₁).1] at hqg; exact hq.ne_one (Nat.dvd_one.mp hqg)
              refine ⟨t, ⟨ht, hd1, hd2⟩, ?_⟩
              rintro t' ⟨ht', hd1', _⟩
              have ht_lt := Finset.mem_range.mp ht; have ht'_lt := Finset.mem_range.mp ht'
              have hsub : (r : ℤ) ∣ ((t' : ℤ) - (t : ℤ)) * p₁.1 := by
                have hid : ((t' : ℤ) - (t : ℤ)) * p₁.1 = (p₁.2 - (t : ℤ) * p₁.1) - (p₁.2 - (t' : ℤ) * p₁.1) := by ring
                rw [hid]; exact dvd_sub hd1 hd1'
              have hcop1' : IsCoprime (r : ℤ) p₁.1 :=
                Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop1.gcd_eq_one)
              rcases hcop1'.dvd_of_dvd_mul_right hsub with ⟨k, hk⟩
              have hk0 : k = 0 := by nlinarith
              rw [hk0, mul_zero] at hk; omega
            · simp [hd2]
          · simp [hd1]
        have hsum0 : (∑ t ∈ Finset.range r, (jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℂ) *
            ((if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
             (if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0))) = 0 :=
          Finset.sum_eq_zero (fun t ht => by rw [hzero t ht, mul_zero])
        rw [hsum0, mul_zero]
    rw [Finset.sum_congr rfl (fun p₁ hp₁ => Finset.sum_congr rfl (fun p₂ hp₂ => h1 p₁ hp₁ p₂ hp₂))]
    have hcomm : (∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂, ∑ r ∈ Dsub,
        w r * ∑ t ∈ Finset.range r, (jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℂ) *
          ((if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
           (if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0))) =
        ∑ r ∈ Dsub, w r * ∑ t ∈ Finset.range r, (jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℂ) *
          ∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂,
            (if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
            (if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h2 : ∀ p₂ ∈ S₂, (∑ p₁ ∈ S₁, ∑ r ∈ Dsub, ∑ t ∈ Finset.range r,
          w r * ((jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℂ) *
            ((if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
             (if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0)))) =
          ∑ r ∈ Dsub, ∑ t ∈ Finset.range r, ∑ p₁ ∈ S₁,
            w r * ((jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℂ) *
              ((if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
               (if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0))) := fun p₂ _ => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun r _ => Finset.sum_comm)
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.sum_comm]
    rw [hcomm]
    refine Finset.sum_congr rfl (fun r _ => congr_arg _ (Finset.sum_congr rfl (fun t _ => ?_)))
    rw [← Finset.sum_mul_sum]; ring
  rw [hswap]
  -- Step 2: Triangle inequality + Cauchy-Schwarz over `(r, t)` + `hPrimal`
  let F₁ : ℕ → ℕ → ℝ := fun r t =>
    ‖∑ p₁ ∈ S₁, if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0‖
  let F₂ : ℕ → ℕ → ℝ := fun r t =>
    ‖∑ p₂ ∈ S₂, if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0‖
  have htri : ‖∑ r ∈ Dsub, w r * ∑ t ∈ Finset.range r, (jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℂ) *
        (∑ p₁ ∈ S₁, if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
        (∑ p₂ ∈ S₂, if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0)‖ ≤
      ∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₁ r t * F₂ r t := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun r => ∑ t ∈ Finset.range r, F₁ r t * F₂ r t) (fun r _ => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    rw [norm_mul]
    refine (mul_le_mul (hw r) (norm_sum_le _ _) (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    refine Finset.sum_le_sum (fun t _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_intCast]
    have hj : |(jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℝ)| ≤ 1 := by
      rcases jacobiSym.trichotomy ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r with h | h | h <;> (rw [h]; norm_num)
    calc |(jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℝ)| * F₁ r t * F₂ r t
        ≤ 1 * F₁ r t * F₂ r t := by gcongr
      _ = F₁ r t * F₂ r t := by ring
  have hcs : (∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₁ r t * F₂ r t) ≤
      Real.sqrt (∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₁ r t ^ 2) *
      Real.sqrt (∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₂ r t ^ 2) := by
    let idx := Dset.sigma (fun r => Finset.range r)
    have hL : (∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₁ r t * F₂ r t) = ∑ x ∈ idx, F₁ x.1 x.2 * F₂ x.1 x.2 :=
      (Finset.sum_sigma Dset (fun r => Finset.range r) (fun x => F₁ x.1 x.2 * F₂ x.1 x.2)).symm
    have hR1 : (∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₁ r t ^ 2) = ∑ x ∈ idx, F₁ x.1 x.2 ^ 2 :=
      (Finset.sum_sigma Dset (fun r => Finset.range r) (fun x => F₁ x.1 x.2 ^ 2)).symm
    have hR2 : (∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₂ r t ^ 2) = ∑ x ∈ idx, F₂ x.1 x.2 ^ 2 :=
      (Finset.sum_sigma Dset (fun r => Finset.range r) (fun x => F₂ x.1 x.2 ^ 2)).symm
    rw [hL, hR1, hR2, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq idx (fun x => F₁ x.1 x.2) (fun x => F₂ x.1 x.2))
  let L_f := 2 * M + 2
  let K : ℝ := ((M : ℝ) * (2 * (R : ℝ))) ^ ε
  let M_qls : ℝ := (D₀ : ℝ) +
    4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ) +
      ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))
  let B_tot : ℝ :=
    8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 +
        48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) +
    4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (R : ℝ)) * M_qls
  have hB_nn : 0 ≤ B_tot := by positivity
  have hL2 : ∀ (S : Finset (ℤ × ℤ)) (hS : S ⊆ Box) (β : ℤ × ℤ → ℂ) (hβ : ∀ p, ‖β p‖ ≤ 1),
      (∑ r ∈ Dset, ∑ t ∈ Finset.range r,
        ‖∑ p ∈ S, if (r : ℤ) ∣ (p.2 - (t : ℤ) * p.1) then β p * (jacobiSym p.1 r : ℂ) else 0‖ ^ 2) ≤
      B_tot * (S.card : ℝ) := by
    intro S hS β hβ
    let α' : ℤ × ℤ → ℂ := fun p => if p ∈ S then β p else 0
    have hpr := hPrimal (T_τ' := T_τ) hM hR hD₀ hD₀_le α'
    have hrew : (∑ r ∈ Dset, ∑ t ∈ Finset.range r,
        ‖∑ p ∈ S, if (r : ℤ) ∣ (p.2 - (t : ℤ) * p.1) then β p * (jacobiSym p.1 r : ℂ) else 0‖ ^ 2) =
        ∑ r ∈ Dset, ∑ t ∈ Finset.range r,
          ‖∑ p ∈ Box, if (r : ℤ) ∣ (p.2 - (t : ℤ) * p.1) then α' p * (jacobiSym p.1 r : ℂ) else 0‖ ^ 2 := by
      refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun t _ => congr_arg (· ^ 2) (congr_arg norm ?_)))
      rw [← Finset.sum_subset hS]
      · refine Finset.sum_congr rfl (fun p hp => by dsimp only [α']; simp [hp])
      · intro p _ hnot; dsimp only [α']; simp [hnot]
    have hnorm : (∑ p ∈ Box, ‖α' p‖ ^ 2) ≤ (S.card : ℝ) := by
      rw [← Finset.sum_subset hS (fun p _ hnot => by dsimp only [α']; simp [hnot])]
      calc (∑ p ∈ S, ‖α' p‖ ^ 2) ≤ ∑ _p ∈ S, (1 : ℝ) := Finset.sum_le_sum (fun p hp => by
            dsimp only [α']; rw [if_pos hp]; have h1 := hβ p; nlinarith [norm_nonneg (β p)])
        _ = (S.card : ℝ) := by simp
    rw [hrew]
    exact hpr.trans (mul_le_mul_of_nonneg_left hnorm hB_nn)
  have h1 := hL2 S₁ hS₁ β₁ hβ₁
  have h2 := hL2 S₂ hS₂ β₂ hβ₂
  calc ‖_‖ ≤ ∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₁ r t * F₂ r t := htri
    _ ≤ Real.sqrt (∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₁ r t ^ 2) *
        Real.sqrt (∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₂ r t ^ 2) := hcs
    _ ≤ Real.sqrt (B_tot * (S₁.card : ℝ)) * Real.sqrt (B_tot * (S₂.card : ℝ)) :=
        mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = B_tot * Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ)) := by
        rw [Real.sqrt_mul hB_nn, Real.sqrt_mul hB_nn, Real.sqrt_mul (Nat.cast_nonneg _)]
        have hsq : Real.sqrt B_tot * Real.sqrt B_tot = B_tot := Real.mul_self_sqrt hB_nn
        calc Real.sqrt B_tot * Real.sqrt (S₁.card : ℝ) * (Real.sqrt B_tot * Real.sqrt (S₂.card : ℝ))
            = (Real.sqrt B_tot * Real.sqrt B_tot) * (Real.sqrt (S₁.card : ℝ) * Real.sqrt (S₂.card : ℝ)) := by ring
          _ = B_tot * (Real.sqrt (S₁.card : ℝ) * Real.sqrt (S₂.card : ℝ)) := by rw [hsq]

/-! ### Section 6: Elementary Divisor-Function Power Bound -/

private lemma finset_prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (ε : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ ε = ∏ i ∈ s, (f i) ^ ε := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Real.mul_rpow (hf a (Finset.mem_cons_self a s))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))]

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact mul_le_mul (hfg a (Finset.mem_cons_self a s))
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)) (fun i hi => hfg i (Finset.mem_cons_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi))
      ((hf a (Finset.mem_cons_self a s)).trans (hfg a (Finset.mem_cons_self a s)))

/-- Elementary divisor bound: for every `ε > 0`, there exists `C > 0` such that
`(n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε` for all `n ≥ 1`. -/
lemma divisors_card_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set P₀ : ℕ := Nat.ceil (Real.exp ((1 : ℝ) / ε) * 2) + 2
  set K₀ : ℝ := max ((2 : ℝ) / (ε * Real.log 2)) 1
  have hK₀_ge1 : 1 ≤ K₀ := le_max_right _ _
  have hK₀_ge : (2 : ℝ) / (ε * Real.log 2) ≤ K₀ := le_max_left _ _
  set C : ℝ := ∏ _p ∈ (Finset.Icc 1 P₀).filter Nat.Prime, K₀
  have hC_pos : 0 < C := Finset.prod_pos fun _ _ => by linarith
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  have hfac : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors (by omega : n ≠ 0), Nat.cast_prod]
  have hn_eq : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p) := by
    have h1 : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
      have hnat := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization] at hnat
      have hcast := congrArg (Nat.cast (R := ℝ)) hnat.symm
      simpa only [Nat.cast_prod, Nat.cast_pow] using hcast
    rw [h1, finset_prod_rpow_eq _ _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm, Real.rpow_mul (by positivity),
      Real.rpow_natCast]
  rw [hfac, hn_eq]
  have hdiv_le : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ ε) ^ (n.factorization p) ≤
        if p ≤ P₀ then K₀ else 1 := by
    intro p hp
    have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hk1 : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    set k : ℕ := n.factorization p
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hpow_ge : 1 + (k : ℝ) * (ε * Real.log (p : ℝ)) ≤ ((p : ℝ) ^ ε) ^ k := by
      have h1 : ((p : ℝ) ^ ε) ^ k = Real.exp ((k : ℝ) * (ε * Real.log (p : ℝ))) := by
        rw [Real.rpow_def_of_pos hp_pos, ← Real.exp_nat_mul]; congr 1; ring
      rw [h1]; linarith [Real.add_one_le_exp ((k : ℝ) * (ε * Real.log (p : ℝ)))]
    split_ifs with hle
    · have hlog2_le : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
      have hdenom_ge : (k : ℝ) * (ε * Real.log 2) ≤ ((p : ℝ) ^ ε) ^ k := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith [mul_le_mul_of_nonneg_left hlog2_le hε.le]
      have hnum_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        push_cast; linarith
      rw [div_le_iff₀ (by positivity)]
      have h1 : ((2 : ℝ) / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) = 2 * (k : ℝ) := by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        field_simp [hε.ne', hlog2_pos.ne']
      calc ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := hnum_le
        _ = ((2 : ℝ) / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) := h1.symm
        _ ≤ ((2 : ℝ) / (ε * Real.log 2)) * ((p : ℝ) ^ ε) ^ k :=
            mul_le_mul_of_nonneg_left hdenom_ge (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity)
        _ ≤ K₀ * ((p : ℝ) ^ ε) ^ k := mul_le_mul_of_nonneg_right hK₀_ge (by positivity)
    · have hp_gt : Real.exp ((1 : ℝ) / ε) < (p : ℝ) := by
        have hgt : P₀ < p := by omega
        have h1 : Real.exp ((1 : ℝ) / ε) * 2 ≤ (Nat.ceil (Real.exp ((1 : ℝ) / ε) * 2) : ℝ) := Nat.le_ceil _
        have h2 : (P₀ : ℝ) < (p : ℝ) := by exact_mod_cast hgt
        have h3 : (Nat.ceil (Real.exp ((1 : ℝ) / ε) * 2) : ℝ) ≤ (P₀ : ℝ) := by
          dsimp only [P₀]; push_cast; linarith
        have hpos_e : 0 < Real.exp ((1 : ℝ) / ε) := Real.exp_pos _
        linarith
      have hlogp_gt : (1 : ℝ) / ε ≤ Real.log (p : ℝ) :=
        (Real.le_log_iff_exp_le hp_pos).mpr hp_gt.le
      have hprod_ge1 : 1 ≤ ε * Real.log (p : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlogp_gt hε.le
        rwa [mul_one_div_cancel hε.ne'] at this
      have hk_ge : ((k + 1 : ℕ) : ℝ) ≤ 1 + (k : ℝ) * (ε * Real.log (p : ℝ)) := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast; nlinarith
      rw [div_le_one (by positivity)]
      exact hk_ge.trans hpow_ge
  have hprod_div :
      (∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ)) /
        (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ (n.factorization p)) ≤ C := by
    rw [← Finset.prod_div_distrib]
    have hsub : n.primeFactors.filter (fun p => p ≤ P₀) ⊆ (Finset.Icc 1 P₀).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpf, hple⟩
      have hpr := Nat.prime_of_mem_primeFactors hpf
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hple⟩, hpr⟩
    have hcard_le : (n.primeFactors.filter (fun p => p ≤ P₀)).card ≤ ((Finset.Icc 1 P₀).filter Nat.Prime).card :=
      Finset.card_le_card hsub
    calc ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ ε) ^ (n.factorization p)
        ≤ ∏ p ∈ n.primeFactors, (if p ≤ P₀ then K₀ else 1) :=
          finset_prod_le_prod_real _ _ _ (fun p _ => by positivity) hdiv_le
      _ = ∏ _p ∈ n.primeFactors.filter (fun p => p ≤ P₀), K₀ := by
          rw [Finset.prod_filter]
      _ = K₀ ^ (n.primeFactors.filter (fun p => p ≤ P₀)).card := Finset.prod_const K₀
      _ ≤ K₀ ^ ((Finset.Icc 1 P₀).filter Nat.Prime).card := pow_le_pow_right₀ hK₀_ge1 hcard_le
      _ = C := (Finset.prod_const K₀).symm
  exact (div_le_iff₀ (Finset.prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).pos; positivity)).mp hprod_div

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
