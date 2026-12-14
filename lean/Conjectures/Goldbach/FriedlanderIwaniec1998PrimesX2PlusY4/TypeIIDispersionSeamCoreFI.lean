import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionTailsFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIJacobiDualFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.SpinReciprocityFI

/-!
# Friedlander–Iwaniec (1998) — Seam Core: 2D Gauss Lattice Reduction & Enlarging Moduli

Provides the self-contained algebraic and geometric core for the Friedlander–Iwaniec (1998)
Section 13 Principle of Enlarging Moduli (`d ↦ d * p^2`) closing the seam `D ≈ √D₁`:
1. `exists_gauss_reduced_basis`: for every `q ≥ 1` and `t₀ < q`, constructs a Gauss-reduced
   basis `(v₁, v₂)` of the congruence lattice `Λ(q, t₀) = {(a, b) ∈ ℤ² : q ∣ (b - t₀ a)}`
   with `det(v₁, v₂) = q`, `‖v₁‖² ≤ ‖v₂‖²`, `2 * |v₁ · v₂| ≤ ‖v₁‖²`, and `‖v₁‖² * ‖v₂‖² ≤ 2 q^2`.
2. `cramer_lattice_coords`: exact integer coordinate bijection `(a, b) ↔ (u, v)` on `Λ(q, t₀)`
   with Cramer bounds `u^2 * q^2 ≤ (a^2 + b^2) * ‖v₂‖²`, `v^2 * q^2 ≤ (a^2 + b^2) * ‖v₁‖²`, and
   exact determinant rescaling `a₁ b₂ - a₂ b₁ = q * (u₁ v₂ - u₂ v₁)`.
3. `card_lattice_box_le` and `card_bad_t0_le`: uniform point-count bound `≤ 50 L^2 / q` for
   EVERY `t₀ < q` (`q ≤ L`), and exact count `≤ 9 p^2 / K^2` of bad residues `t₀ < p^2` whose
   shortest vector has `‖v₁‖² < p^2 / K^2`.
4. `enlarging_moduli_prime_sq_le`: the 1-prime Principle of Enlarging Moduli inequality
   splitting `p ∣ d`, `p ∣ a`, and `d ↦ d * p^2`.
5. `jacobiSym_seam_flip_via_gcd`: exact quadratic reciprocity flip `d ↦ r_sf` after factoring
   out `g = gcd(|a₁|, |a₂|)` so `k' = |Δ / g| / d` is automatically coprime to `a₁ / g` and `a₂ / g`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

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

/-! ### Section 4: Dyadic Binary Tree Separation of `z2Det > 0` -/

/-- For `a, b < 2 ^ J`, `a < b` iff there exists a unique `(j, m)` with `j < J`, `m < 2 ^ j`
such that `a / 2 ^ (J - 1 - j) = 2 * m` and `b / 2 ^ (J - 1 - j) = 2 * m + 1`. -/
theorem dyadic_nat_lt_iff_existsUnique {J a b : ℕ} (ha : a < 2 ^ J) (hb : b < 2 ^ J) :
    a < b ↔ ∃! jm : ℕ × ℕ, jm.1 < J ∧ jm.2 < 2 ^ jm.1 ∧
      a / 2 ^ (J - 1 - jm.1) = 2 * jm.2 ∧ b / 2 ^ (J - 1 - jm.1) = 2 * jm.2 + 1 := by
  constructor
  · intro hlt
    -- Induction on `J` for existence, then direct proof of uniqueness
    have hex : ∀ (N x y : ℕ), x < 2 ^ N → y < 2 ^ N → x < y →
        ∃ jm : ℕ × ℕ, jm.1 < N ∧ jm.2 < 2 ^ jm.1 ∧
          x / 2 ^ (N - 1 - jm.1) = 2 * jm.2 ∧ y / 2 ^ (N - 1 - jm.1) = 2 * jm.2 + 1 := by
      intro N
      induction N with
      | zero => intro x y hx hy hxy; simp at hx hy; omega
      | succ n ih =>
        intro x y hx hy hxy
        by_cases htop : x / 2 ^ n < y / 2 ^ n
        · have hx2 : x / 2 ^ n < 2 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa [pow_succ'] using hx
          have hy2 : y / 2 ^ n < 2 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa [pow_succ'] using hy
          have hsub0 : n + 1 - 1 - 0 = n := by omega
          have hq0 : x / 2 ^ n = 0 := by have := Nat.zero_le (x / 2 ^ n); omega
          have hq1 : y / 2 ^ n = 1 := by omega
          exact ⟨(0, 0), Nat.succ_pos n, by simp, by dsimp only; rw [hsub0, hq0], by dsimp only; rw [hsub0, hq1]⟩
        · have heq : x / 2 ^ n = y / 2 ^ n := by
            have := Nat.div_le_div_right (c := 2 ^ n) hxy.le; omega
          have hrem : x % 2 ^ n < y % 2 ^ n := by
            have hx_eq := Nat.div_add_mod x (2 ^ n)
            have hy_eq := Nat.div_add_mod y (2 ^ n)
            rw [heq] at hx_eq; omega
          obtain ⟨⟨j, m⟩, hj, hm, hxm, hym⟩ := ih (x % 2 ^ n) (y % 2 ^ n)
            (Nat.mod_lt x (by positivity)) (Nat.mod_lt y (by positivity)) hrem
          dsimp only at hj hm hxm hym
          have hsub : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
          have hdiv_split : ∀ z : ℕ, z / 2 ^ (n - 1 - j) =
              (z / 2 ^ n) * 2 ^ (j + 1) + (z % 2 ^ n) / 2 ^ (n - 1 - j) := by
            intro z
            have hq : 2 ^ n = 2 ^ (n - 1 - j) * 2 ^ (j + 1) := by
              rw [← pow_add]; congr 1; omega
            have hrewrite : z = 2 ^ (n - 1 - j) * ((z / 2 ^ n) * 2 ^ (j + 1)) + z % 2 ^ n := by
              have hdm := (Nat.div_add_mod z (2 ^ n)).symm
              calc z = 2 ^ n * (z / 2 ^ n) + z % 2 ^ n := hdm
                _ = 2 ^ (n - 1 - j) * 2 ^ (j + 1) * (z / 2 ^ n) + z % 2 ^ n := by rw [hq]
                _ = _ := by ring
            conv_lhs => rw [hrewrite]
            rw [Nat.mul_add_div (by positivity)]
          refine ⟨(j + 1, (x / 2 ^ n) * 2 ^ j + m), by omega, ?_, ?_, ?_⟩
          · have hx2 : x / 2 ^ n < 2 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa [pow_succ'] using hx
            have h0le := Nat.zero_le (x / 2 ^ n)
            have : (x / 2 ^ n) * 2 ^ j + m < 2 * 2 ^ j := by
              rcases (by omega : x / 2 ^ n = 0 ∨ x / 2 ^ n = 1) with h0 | h1
              · rw [h0]; simp; omega
              · rw [h1]; omega
            simpa [pow_succ'] using this
          · dsimp only; rw [hsub, hdiv_split x, hxm]; ring
          · dsimp only; rw [hsub, hdiv_split y, ← heq, hym]; ring
    obtain ⟨jm, hjm⟩ := hex J a b ha hb hlt
    refine ⟨jm, hjm, ?_⟩
    rintro ⟨j', m'⟩ ⟨hj', hm', ha', hb'⟩
    have huniq_j : j' = jm.1 := by
      by_contra hne
      have hsame : ∀ {j₁ j₂ m₁ m₂ : ℕ}, j₁ < j₂ → j₂ < J →
          a / 2 ^ (J - 1 - j₁) = 2 * m₁ → b / 2 ^ (J - 1 - j₁) = 2 * m₁ + 1 →
          a / 2 ^ (J - 1 - j₂) = 2 * m₂ → b / 2 ^ (J - 1 - j₂) = 2 * m₂ + 1 → False := by
        intro j₁ j₂ m₁ m₂ hlt12 hj2 ha1 hb1 ha2 hb2
        have hstep : J - 1 - j₁ = (J - 1 - j₂) + (j₂ - j₁) := by omega
        have hda : a / 2 ^ (J - 1 - j₁) = (2 * m₂) / 2 ^ (j₂ - j₁) := by
          rw [hstep, pow_add, ← Nat.div_div_eq_div_mul, ha2]
        have hdb : b / 2 ^ (J - 1 - j₁) = (2 * m₂ + 1) / 2 ^ (j₂ - j₁) := by
          rw [hstep, pow_add, ← Nat.div_div_eq_div_mul, hb2]
        have hge2 : ∃ k, j₂ - j₁ = k + 1 := ⟨j₂ - j₁ - 1, by omega⟩
        rcases hge2 with ⟨k, hk⟩
        rw [hk, pow_succ', ← Nat.div_div_eq_div_mul] at hda hdb
        have h1 : (2 * m₂) / 2 = m₂ := by omega
        have h2 : (2 * m₂ + 1) / 2 = m₂ := by omega
        rw [h1] at hda; rw [h2] at hdb
        omega
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · exact hsame hlt' hjm.1 ha' hb' hjm.2.2.1 hjm.2.2.2
      · exact hsame hgt' hj' hjm.2.2.1 hjm.2.2.2 ha' hb'
    subst huniq_j
    have hm_eq : m' = jm.2 := by have := hjm.2.2.1; dsimp only at ha'; omega
    exact Prod.ext rfl hm_eq
  · rintro ⟨⟨j, m⟩, ⟨hj, _, ha', hb'⟩, _⟩
    have ha_lt : a < (2 * m + 1) * 2 ^ (J - 1 - j) := by
      have h1 := Nat.lt_div_mul_add (a := a) (b := 2 ^ (J - 1 - j)) (by positivity)
      rw [ha'] at h1; linarith
    have hb_ge : (2 * m + 1) * 2 ^ (J - 1 - j) ≤ b := by
      have h1 := Nat.div_mul_le_self b (2 ^ (J - 1 - j))
      rw [hb'] at h1; exact h1
    omega

/-- Dyadic slope bin index for `(u, v) ∈ [1, M] × [-M, M]` with resolution `J`. -/
noncomputable def slopeBin (M J : ℕ) (p : ℤ × ℤ) : ℕ :=
  Nat.floor ((2 ^ J : ℝ) * (((p.2 : ℝ) / (p.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)))

/-- For `M ≥ 1` and `2 ^ J > (2 * M + 1) * M ^ 2`, `slopeBin M J p < 2 ^ J` and
`z2Det p₁ p₂ > 0 ↔ slopeBin M J p₁ < slopeBin M J p₂` on `[1, M] × [-M, M]`. -/
theorem slopeBin_lt_iff_z2Det_pos {M J : ℕ} (hM : 1 ≤ M) (hJ : (2 * M + 1) * M ^ 2 < 2 ^ J)
    {p₁ p₂ : ℤ × ℤ} (hp₁u : 1 ≤ p₁.1) (hp₁uM : p₁.1 ≤ (M : ℤ)) (hp₁v : |p₁.2| ≤ (M : ℤ))
    (hp₂u : 1 ≤ p₂.1) (hp₂uM : p₂.1 ≤ (M : ℤ)) (hp₂v : |p₂.2| ≤ (M : ℤ)) :
    (slopeBin M J p₁ < 2 ^ J ∧ slopeBin M J p₂ < 2 ^ J) ∧
      (0 < z2Det p₁ p₂ ↔ slopeBin M J p₁ < slopeBin M J p₂) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hden_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by linarith
  have h2J_pos : (0 : ℝ) < (2 ^ J : ℝ) := by positivity
  have hfrange : ∀ p : ℤ × ℤ, 1 ≤ p.1 → |p.2| ≤ (M : ℤ) →
      0 ≤ ((p.2 : ℝ) / (p.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1) ∧
      ((p.2 : ℝ) / (p.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1) < 1 := by
    intro p hpu hpv
    have hpuR : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hpu
    have hpvR : |(p.2 : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hpv
    have hdiv_abs : |(p.2 : ℝ) / (p.1 : ℝ)| ≤ (M : ℝ) := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (p.1 : ℝ))]
      exact (div_le_self (abs_nonneg _) hpuR).trans hpvR
    have hdiv_le := abs_le.mp hdiv_abs
    constructor
    · exact div_nonneg (by linarith) hden_pos.le
    · rw [div_lt_one hden_pos]; linarith
  have hlt1 : slopeBin M J p₁ < 2 ^ J := by
    unfold slopeBin
    rw [Nat.floor_lt (mul_nonneg h2J_pos.le (hfrange p₁ hp₁u hp₁v).1)]
    calc (2 ^ J : ℝ) * (((p₁.2 : ℝ) / (p₁.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1))
        < (2 ^ J : ℝ) * 1 := mul_lt_mul_of_pos_left (hfrange p₁ hp₁u hp₁v).2 h2J_pos
      _ = ((2 ^ J : ℕ) : ℝ) := by push_cast; ring
  have hlt2 : slopeBin M J p₂ < 2 ^ J := by
    unfold slopeBin
    rw [Nat.floor_lt (mul_nonneg h2J_pos.le (hfrange p₂ hp₂u hp₂v).1)]
    calc (2 ^ J : ℝ) * (((p₂.2 : ℝ) / (p₂.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1))
        < (2 ^ J : ℝ) * 1 := mul_lt_mul_of_pos_left (hfrange p₂ hp₂u hp₂v).2 h2J_pos
      _ = ((2 ^ J : ℕ) : ℝ) := by push_cast; ring
  refine ⟨⟨hlt1, hlt2⟩, ?_⟩
  have hpu1_pos : (0 : ℝ) < (p₁.1 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < p₁.1)
  have hpu2_pos : (0 : ℝ) < (p₂.1 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < p₂.1)
  have hdiff : (((p₂.2 : ℝ) / (p₂.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)) -
      (((p₁.2 : ℝ) / (p₁.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)) =
      (z2Det p₁ p₂ : ℝ) / ((2 * (M : ℝ) + 1) * (p₁.1 : ℝ) * (p₂.1 : ℝ)) := by
    unfold z2Det; push_cast; field_simp; ring
  constructor
  · intro hdet
    have hdet1 : (1 : ℝ) ≤ (z2Det p₁ p₂ : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ z2Det p₁ p₂)
    have hprod_le : (2 * (M : ℝ) + 1) * (p₁.1 : ℝ) * (p₂.1 : ℝ) < (2 ^ J : ℝ) := by
      have hJR : ((2 * M + 1 : ℝ) * (M : ℝ) ^ 2) < (2 ^ J : ℝ) := by exact_mod_cast hJ
      have hp1M : (p₁.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hp₁uM
      have hp2M : (p₂.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hp₂uM
      have h12 : (p₁.1 : ℝ) * (p₂.1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hgap : (1 : ℝ) < (2 ^ J : ℝ) * (((p₂.2 : ℝ) / (p₂.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)) -
        (2 ^ J : ℝ) * (((p₁.2 : ℝ) / (p₁.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)) := by
      rw [← mul_sub, hdiff]
      have hdenom_pos : (0 : ℝ) < (2 * (M : ℝ) + 1) * (p₁.1 : ℝ) * (p₂.1 : ℝ) := by positivity
      rw [mul_div_assoc', lt_div_iff₀ hdenom_pos, one_mul]
      nlinarith
    unfold slopeBin
    have hfl1 : (Nat.floor ((2 ^ J : ℝ) * (((p₁.2 : ℝ) / (p₁.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1))) : ℝ) ≤
        (2 ^ J : ℝ) * (((p₁.2 : ℝ) / (p₁.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)) :=
      Nat.floor_le (mul_nonneg h2J_pos.le (hfrange p₁ hp₁u hp₁v).1)
    have hfl2 : (2 ^ J : ℝ) * (((p₂.2 : ℝ) / (p₂.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)) <
        (Nat.floor ((2 ^ J : ℝ) * (((p₂.2 : ℝ) / (p₂.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1))) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hnatR : (Nat.floor ((2 ^ J : ℝ) * (((p₁.2 : ℝ) / (p₁.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1))) : ℝ) <
        (Nat.floor ((2 ^ J : ℝ) * (((p₂.2 : ℝ) / (p₂.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1))) : ℝ) := by linarith
    exact_mod_cast hnatR
  · intro hlt
    by_contra hle
    have hdet_le : (z2Det p₁ p₂ : ℝ) ≤ 0 := by exact_mod_cast (by omega : z2Det p₁ p₂ ≤ 0)
    have hf_le : ((p₂.2 : ℝ) / (p₂.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1) ≤
        ((p₁.2 : ℝ) / (p₁.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1) := by
      have : ((p₂.2 : ℝ) / (p₂.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1) -
          ((p₁.2 : ℝ) / (p₁.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1) ≤ 0 := by
        rw [hdiff]; exact div_nonpos_of_nonpos_of_nonneg hdet_le (by positivity)
      linarith
    have hfl_le : slopeBin M J p₂ ≤ slopeBin M J p₁ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left hf_le h2J_pos.le)
    omega

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
