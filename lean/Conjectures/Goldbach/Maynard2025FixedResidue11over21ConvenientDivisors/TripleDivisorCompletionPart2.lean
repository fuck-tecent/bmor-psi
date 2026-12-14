import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorCompletionPart1
namespace Conjectures.Goldbach.Maynard11over21.TripleDivisor
open Finset
open scoped BigOperators Classical
noncomputable section
private lemma zmod_inv_castHom {q d : ℕ} [NeZero q] [NeZero d] (hdiv : q ∣ d)
    {x : ℕ} (hx : Nat.Coprime x d) :
    ZMod.castHom hdiv (ZMod q) ((x : ZMod d)⁻¹) = (x : ZMod q)⁻¹ := by
  have hx_q : Nat.Coprime x q := hx.coprime_dvd_right hdiv
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime x d).mpr hx
  obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime x q).mpr hx_q
  rw [← hu, ZMod.inv_coe_unit, ← hv, ZMod.inv_coe_unit]
  have hmul : (ZMod.castHom hdiv (ZMod q) ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) * (v : ZMod q) = 1 := by
    have h1 := congrArg (ZMod.castHom hdiv (ZMod q)) (show ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * (u : ZMod d) = 1 by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    simpa only [map_mul, map_one, hu, map_natCast, ← hv] using h1
  have hmul2 := congrArg (· * ((v⁻¹ : (ZMod q)ˣ) : ZMod q)) hmul
  simpa only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, one_mul] using hmul2

private lemma invModL_eq_inv {q d : ℕ} [NeZero q] [NeZero d] (hqd : Nat.Coprime q d) :
    ((invModL hqd : (ZMod q)ˣ) : ZMod q) = (d : ZMod q)⁻¹ := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime d q).mpr hqd.symm
  rw [← hu, ZMod.inv_coe_unit]
  have h1 := invModL_mul hqd
  rw [← hu] at h1
  have h2 := congrArg (· * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)) h1
  simpa only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, one_mul] using h2

private lemma invModR_eq_inv {q d : ℕ} [NeZero q] [NeZero d] (hqd : Nat.Coprime q d) :
    ((invModR hqd : (ZMod d)ˣ) : ZMod d) = (q : ZMod d)⁻¹ := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime q d).mpr hqd
  rw [← hu, ZMod.inv_coe_unit]
  have h1 := invModR_mul hqd
  rw [← hu] at h1
  have h2 := congrArg (· * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) h1
  simpa only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, one_mul] using h2

private lemma zmod_mul_inv_of_coprime {q x y : ℕ} [NeZero q]
    (hx : Nat.Coprime x q) (hy : Nat.Coprime y q) :
    ((x : ZMod q) * (y : ZMod q))⁻¹ = (x : ZMod q)⁻¹ * (y : ZMod q)⁻¹ := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime x q).mpr hx
  obtain ⟨v, hv⟩ := (ZMod.isUnit_iff_coprime y q).mpr hy
  rw [← hu, ← hv, ← Units.val_mul, ZMod.inv_coe_unit, ZMod.inv_coe_unit, ZMod.inv_coe_unit,
    mul_inv_rev, Units.val_mul, mul_comm]

private lemma zmod_pow_inv_of_coprime {q x : ℕ} [NeZero q] (hx : Nat.Coprime x q) (n : ℕ) :
    ((x : ZMod q) ^ n)⁻¹ = ((x : ZMod q)⁻¹) ^ n := by
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime x q).mpr hx
  rw [← hu, ← Units.val_pow_eq_pow_val, ZMod.inv_coe_unit, ZMod.inv_coe_unit,
    ← Units.val_pow_eq_pow_val, inv_pow]

private lemma Fsum_crt_inv_mul {q d : ℕ} [NeZero q] [NeZero d] (hqd : Nat.Coprime q d)
    (h₁ h₂ h₃ a : ℤ) (m : ℕ) (hmq : Nat.Coprime m q) (hmd : Nat.Coprime m d) :
    Fsum (h₁ : ZMod (q * d)) (h₂ : ZMod (q * d)) (h₃ : ZMod (q * d))
      ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹) =
    Fsum (h₁ : ZMod q) (h₂ : ZMod q) (h₃ : ZMod q)
      ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹) *
    Fsum (h₁ : ZMod d) (h₂ : ZMod d) (h₃ : ZMod d)
      ((a : ZMod d) * ((m : ZMod d) * (q : ZMod d) ^ 3)⁻¹) := by
  rw [Fsum_crt hqd]
  simp only [map_mul, map_intCast,
    zmod_inv_castHom (dvd_mul_right q d) (hmq.mul_right hmd),
    zmod_inv_castHom (dvd_mul_left d q) (hmq.mul_right hmd),
    invModL_eq_inv hqd, invModR_eq_inv hqd]
  have hd3 : Nat.Coprime (d ^ 3) q := hqd.symm.pow_left 3
  have hq3 : Nat.Coprime (q ^ 3) d := hqd.pow_left 3
  have hL : (a : ZMod q) * (m : ZMod q)⁻¹ * (d : ZMod q)⁻¹ ^ 3 =
      (a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹ := by
    rw [← zmod_pow_inv_of_coprime hqd.symm 3, ← Nat.cast_pow, mul_assoc,
      ← zmod_mul_inv_of_coprime hmq hd3, Nat.cast_pow]
  have hR : (a : ZMod d) * (m : ZMod d)⁻¹ * (q : ZMod d)⁻¹ ^ 3 =
      (a : ZMod d) * ((m : ZMod d) * (q : ZMod d) ^ 3)⁻¹ := by
    rw [← zmod_pow_inv_of_coprime hqd 3, ← Nat.cast_pow, mul_assoc,
      ← zmod_mul_inv_of_coprime hmd hq3, Nat.cast_pow]
  rw [hL, hR]


private lemma triple_smooth_K1_orthant_bd {M_sh : ℝ} (hM_sh : 0 < M_sh)
    (hsh : ∀ (r Δ : ℝ), 0 < Δ →
      ContDiff ℝ 2 (shiftBumpHat r Δ) ∧
      (∀ ξ : ℝ, ‖shiftBumpHat r Δ ξ‖ ≤ M_sh) ∧
      (∀ ξ : ℝ, ‖deriv (shiftBumpHat r Δ) ξ‖ ≤ M_sh * (|r| + Δ)) ∧
      (∀ ξ : ℝ, ‖deriv (deriv (shiftBumpHat r Δ)) ξ‖ ≤ M_sh * (|r| + Δ) ^ 2))
    (a : ℤ) (d Q₀ Q₁ H₁ H₂ H₃ : ℕ) [NeZero d]
    (hd : 1 ≤ d) (hQ₀ : 1 ≤ Q₀) (hQ : Q₀ ≤ Q₁) (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) (hH₃ : 1 ≤ H₃)
    {r₁ Δ₁ R₁ r₂ Δ₂ R₂ r₃ Δ₃ R₃ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hR₁ : 0 < R₁) (hr₁ : |r₁| + Δ₁ ≤ R₁)
    (hΔ₂ : 0 < Δ₂) (hR₂ : 0 < R₂) (hr₂ : |r₂| + Δ₂ ≤ R₂)
    (hΔ₃ : 0 < Δ₃) (hR₃ : 0 < R₃) (hr₃ : |r₃| + Δ₃ ≤ R₃)
    {σ₁ σ₂ σ₃ : ℤ} (hσ₁ : σ₁ = -1 ∨ σ₁ = 1) (hσ₂ : σ₂ = -1 ∨ σ₂ = 1) (hσ₃ : σ₃ = -1 ∨ σ₃ = 1)
    (M_fin : Finset ℕ) (c α : ℕ → ℂ) {M_sup : ℝ} (hM_sup : 0 ≤ M_sup)
    (hSup : ∀ Q' ∈ Finset.Icc Q₀ Q₁, ∀ H₁' ∈ Finset.Icc 1 H₁, ∀ H₂' ∈ Finset.Icc 1 H₂, ∀ H₃' ∈ Finset.Icc 1 H₃,
      ∀ bq bm b₁ b₂ b₃ : ZMod d,
        ‖FsumBox a d Q₀ Q' H₁' H₂' H₃' σ₁ σ₂ σ₃ b₁ b₂ b₃ M_fin
          (fun q => if (q : ZMod d) = bq then (((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q else 0)
          (fun m => if Nat.Coprime m d ∧ (m : ZMod d) = bm then α m else 0)‖ ≤ M_sup) :
    let K_abel (R : ℝ) (H : ℕ) : ℝ :=
      M_sh + M_sh * (R / (d : ℝ)) * ((H + 1 : ℕ) : ℝ) / (Q₀ : ℝ) +
        M_sh * (R / (d : ℝ)) ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2
    ‖∑ q ∈ (Finset.Icc Q₀ Q₁).filter (fun q => Nat.Coprime q (a.natAbs * d)),
      ∑ k₁ ∈ Finset.Icc 1 H₁, ∑ k₂ ∈ Finset.Icc 1 H₂, ∑ k₃ ∈ Finset.Icc 1 H₃,
        shiftBumpHat r₁ Δ₁ (((σ₁ * (k₁ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
        shiftBumpHat r₂ Δ₂ (((σ₂ * (k₂ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
        shiftBumpHat r₃ Δ₃ (((σ₃ * (k₃ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
        (c q * (((1 / ((q * d : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) *
          ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)), α m *
            Fsum0 (q * d) ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod (q * d)) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod (q * d))
                 ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod (q * d))
                 ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹)))‖ ≤
      16 * ((d : ℝ) ^ 4 / (Q₀ : ℝ) ^ 3) * K_abel R₁ H₁ * K_abel R₂ H₂ * K_abel R₃ H₃ * M_sup := by
  intro K_abel
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀
  let w₁ (ξ : ℝ) : ℂ := shiftBumpHat r₁ Δ₁ ((σ₁ : ℝ) * (ξ / R₁))
  let w₂ (ξ : ℝ) : ℂ := shiftBumpHat r₂ Δ₂ ((σ₂ : ℝ) * (ξ / R₂))
  let w₃ (ξ : ℝ) : ℂ := shiftBumpHat r₃ Δ₃ ((σ₃ : ℝ) * (ξ / R₃))
  obtain ⟨hcd1, hw10, hw11, hw12⟩ := h5TripleDivisorCompletion_rescaled_shiftBumpHat_C2 hM_sh hΔ₁ hR₁ hr₁
    (hsh r₁ Δ₁ hΔ₁).1 (hsh r₁ Δ₁ hΔ₁).2.1 (hsh r₁ Δ₁ hΔ₁).2.2.1 (hsh r₁ Δ₁ hΔ₁).2.2.2 hσ₁
  obtain ⟨hcd2, hw20, hw21, hw22⟩ := h5TripleDivisorCompletion_rescaled_shiftBumpHat_C2 hM_sh hΔ₂ hR₂ hr₂
    (hsh r₂ Δ₂ hΔ₂).1 (hsh r₂ Δ₂ hΔ₂).2.1 (hsh r₂ Δ₂ hΔ₂).2.2.1 (hsh r₂ Δ₂ hΔ₂).2.2.2 hσ₂
  obtain ⟨hcd3, hw30, hw31, hw32⟩ := h5TripleDivisorCompletion_rescaled_shiftBumpHat_C2 hM_sh hΔ₃ hR₃ hr₃
    (hsh r₃ Δ₃ hΔ₃).1 (hsh r₃ Δ₃ hΔ₃).2.1 (hsh r₃ Δ₃ hΔ₃).2.2.1 (hsh r₃ Δ₃ hΔ₃).2.2.2 hσ₃
  let c₁ : ℝ := R₁ / (d : ℝ)
  let c₂ : ℝ := R₂ / (d : ℝ)
  let c₃ : ℝ := R₃ / (d : ℝ)
  have hw_eval (r Δ R : ℝ) (hR : 0 < R) (σ : ℤ) (k q : ℕ) :
      shiftBumpHat r Δ (((σ * (k : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) =
      shiftBumpHat r Δ ((σ : ℝ) * ((R / (d : ℝ)) * (k : ℝ) / (q : ℝ) / R)) := by
    congr 1; push_cast; field_simp [hR.ne', hd_pos.ne']

  let A_res (bq bm b₁ b₂ b₃ : ZMod d) (q k₁ k₂ k₃ : ℕ) : ℂ :=
    if Nat.Coprime q (a.natAbs * d) ∧ (q : ZMod d) = bq ∧
       ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod d) = b₁ ∧
       ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod d) = b₂ ∧
       ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod d) = b₃ then
      ((((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q) *
        ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q ∧ Nat.Coprime m d ∧ (m : ZMod d) = bm),
          α m * Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
            ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹)
    else 0

  have hcrt_expand (q : ℕ) (hqI : q ∈ Finset.Icc Q₀ Q₁) (k₁ k₂ k₃ : ℕ) :
      (if Nat.Coprime q (a.natAbs * d) then
        c q * (((1 / ((q * d : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) *
          ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)), α m *
            Fsum0 (q * d) ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod (q * d)) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod (q * d))
                 ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod (q * d))
                 ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹))
      else 0) =
      ((1 / (((Q₀ * d : ℕ) : ℝ) ^ 3) : ℝ) : ℂ) *
        ∑ bq : ZMod d, ∑ bm : ZMod d, ∑ b₁ : ZMod d, ∑ b₂ : ZMod d, ∑ b₃ : ZMod d,
          Fsum b₁ b₂ b₃ ((a : ZMod d) * (bm * bq ^ 3)⁻¹) * A_res bq bm b₁ b₂ b₃ q k₁ k₂ k₃ := by
    by_cases hqcop : Nat.Coprime q (a.natAbs * d)
    · simp only [eq_true hqcop, ↓reduceIte]
      have hq1 : 1 ≤ q := by have := (mem_Icc.mp hqI).1; omega
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have : NeZero q := ⟨by omega⟩
      have : NeZero (q * d) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
      have hqd : Nat.Coprime q d := hqcop.coprime_dvd_right (dvd_mul_left d a.natAbs)

      have hcol :
          (∑ bq : ZMod d, ∑ bm : ZMod d, ∑ b₁ : ZMod d, ∑ b₂ : ZMod d, ∑ b₃ : ZMod d,
            Fsum b₁ b₂ b₃ ((a : ZMod d) * (bm * bq ^ 3)⁻¹) * A_res bq bm b₁ b₂ b₃ q k₁ k₂ k₃) =
          ∑ bm : ZMod d,
            Fsum ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod d) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod d)
                 ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod d) ((a : ZMod d) * (bm * (q : ZMod d) ^ 3)⁻¹) *
            (((((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q) *
              ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q ∧ Nat.Coprime m d ∧ (m : ZMod d) = bm),
                α m * Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                  ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹)) := by
        have hstep (x : ZMod d) (g : ZMod d → ℂ) : (∑ b : ZMod d, if x = b then g b else 0) = g x := by
          simp [Finset.sum_ite_eq]
        have h3 (bq bm b₁ b₂ : ZMod d) :
            (∑ b₃ : ZMod d, Fsum b₁ b₂ b₃ ((a : ZMod d) * (bm * bq ^ 3)⁻¹) *
              A_res bq bm b₁ b₂ b₃ q k₁ k₂ k₃) =
            if (q : ZMod d) = bq ∧ ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod d) = b₁ ∧
               ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod d) = b₂ then
              Fsum b₁ b₂ ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod d) ((a : ZMod d) * (bm * bq ^ 3)⁻¹) *
                (((((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q) *
                  ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q ∧ Nat.Coprime m d ∧ (m : ZMod d) = bm),
                    α m * Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                      ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹))
            else 0 := by
          dsimp only [A_res]
          by_cases hP : (q : ZMod d) = bq ∧ ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod d) = b₁ ∧
              ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod d) = b₂
          · simp only [eq_true hqcop, eq_true hP.1, eq_true hP.2.1, eq_true hP.2.2, true_and, ↓reduceIte]
            trans (∑ b₃ : ZMod d, if ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod d) = b₃ then
                Fsum b₁ b₂ b₃ ((a : ZMod d) * (bm * bq ^ 3)⁻¹) *
                  (((((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q) *
                    ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q ∧ Nat.Coprime m d ∧ (m : ZMod d) = bm),
                      α m * Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                        ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹)) else 0)
            · refine sum_congr rfl fun b₃ _ => by split_ifs <;> ring
            · exact hstep _ _
          · simp only [hP, ↓reduceIte]
            refine sum_eq_zero fun b₃ _ => ?_
            have hf : ¬ (Nat.Coprime q (a.natAbs * d) ∧ (q : ZMod d) = bq ∧
                ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod d) = b₁ ∧ ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod d) = b₂ ∧
                ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod d) = b₃) := fun h => hP ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
            simp only [hf, ↓reduceIte, mul_zero]
        simp_rw [h3]
        have h2 (bq bm b₁ : ZMod d) :
            (∑ b₂ : ZMod d, if (q : ZMod d) = bq ∧ ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod d) = b₁ ∧
                ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod d) = b₂ then
              Fsum b₁ b₂ ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod d) ((a : ZMod d) * (bm * bq ^ 3)⁻¹) *
                (((((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q) *
                  ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q ∧ Nat.Coprime m d ∧ (m : ZMod d) = bm),
                    α m * Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                      ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹)) else 0) =
            if (q : ZMod d) = bq ∧ ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod d) = b₁ then
              Fsum b₁ ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod d) ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod d) ((a : ZMod d) * (bm * bq ^ 3)⁻¹) *
                (((((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q) *
                  ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q ∧ Nat.Coprime m d ∧ (m : ZMod d) = bm),
                    α m * Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                      ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹))
            else 0 := by
          by_cases hP : (q : ZMod d) = bq ∧ ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod d) = b₁
          · simp only [eq_true hP.1, eq_true hP.2, true_and, ↓reduceIte]; exact hstep _ _
          · simp only [hP, ↓reduceIte]
            refine sum_eq_zero fun b₂ _ => ?_
            have hf : ¬ ((q : ZMod d) = bq ∧ ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod d) = b₁ ∧
                ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod d) = b₂) := fun h => hP ⟨h.1, h.2.1⟩
            simp only [hf, ↓reduceIte]
        simp_rw [h2]
        have h1 (bq bm : ZMod d) :
            (∑ b₁ : ZMod d, if (q : ZMod d) = bq ∧ ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod d) = b₁ then
              Fsum b₁ ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod d) ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod d) ((a : ZMod d) * (bm * bq ^ 3)⁻¹) *
                (((((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q) *
                  ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q ∧ Nat.Coprime m d ∧ (m : ZMod d) = bm),
                    α m * Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                      ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹)) else 0) =
            if (q : ZMod d) = bq then
              Fsum ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod d) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod d)
                   ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod d) ((a : ZMod d) * (bm * bq ^ 3)⁻¹) *
                (((((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q) *
                  ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q ∧ Nat.Coprime m d ∧ (m : ZMod d) = bm),
                    α m * Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                      ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹))
            else 0 := by
          by_cases hP : (q : ZMod d) = bq
          · simp only [eq_true hP, true_and, ↓reduceIte]; exact hstep _ _
          · simp only [hP, false_and, ↓reduceIte, sum_const_zero]
        simp_rw [h1]
        have h0 (bq : ZMod d) :
            (∑ bm : ZMod d, if (q : ZMod d) = bq then
              Fsum ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod d) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod d)
                   ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod d) ((a : ZMod d) * (bm * bq ^ 3)⁻¹) *
                (((((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q) *
                  ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q ∧ Nat.Coprime m d ∧ (m : ZMod d) = bm),
                    α m * Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                      ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹)) else 0) =
            if (q : ZMod d) = bq then
              ∑ bm : ZMod d,
                Fsum ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod d) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod d)
                     ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod d) ((a : ZMod d) * (bm * bq ^ 3)⁻¹) *
                  (((((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q) *
                    ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q ∧ Nat.Coprime m d ∧ (m : ZMod d) = bm),
                      α m * Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                        ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹))
            else 0 := by by_cases h : (q : ZMod d) = bq <;> simp [h]
        simp_rw [h0]
        exact hstep _ _
      rw [hcol]

      have hfib :
          (∑ bm : ZMod d,
            Fsum ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod d) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod d)
                 ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod d) ((a : ZMod d) * (bm * (q : ZMod d) ^ 3)⁻¹) *
            (((((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q) *
              ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q ∧ Nat.Coprime m d ∧ (m : ZMod d) = bm),
                α m * Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                  ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹))) =
          (((((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q)) *
            ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)),
              α m * Fsum0 (q * d) ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod (q * d)) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod (q * d))
                ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod (q * d)) ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹) := by
        have hstep1 :
            (∑ bm : ZMod d,
              Fsum ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod d) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod d)
                   ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod d) ((a : ZMod d) * (bm * (q : ZMod d) ^ 3)⁻¹) *
              (((((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q) *
                ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q ∧ Nat.Coprime m d ∧ (m : ZMod d) = bm),
                  α m * Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                    ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹))) =
            (((((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q)) *
              ∑ bm : ZMod d,
                ∑ m ∈ (M_fin.filter (fun m => Nat.Coprime m (q * d))).filter (fun m : ℕ => (m : ZMod d) = bm),
                  α m * Fsum0 (q * d) ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod (q * d)) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod (q * d))
                    ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod (q * d)) ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹) := by
          rw [mul_sum]
          refine sum_congr rfl fun bm _ => ?_
          have hf_eq : M_fin.filter (fun m => Nat.Coprime m q ∧ Nat.Coprime m d ∧ (m : ZMod d) = bm) =
              (M_fin.filter (fun m => Nat.Coprime m (q * d))).filter (fun m : ℕ => (m : ZMod d) = bm) := by
            ext m; simp only [mem_filter, Nat.coprime_mul_iff_right]; tauto
          rw [hf_eq]; simp only [mul_sum]
          refine sum_congr rfl fun m hm => ?_
          obtain ⟨hmqd, hmbm⟩ := mem_filter.mp hm
          have hmq := (Nat.coprime_mul_iff_right.mp (mem_filter.mp hmqd).2).1
          have hmd := (Nat.coprime_mul_iff_right.mp (mem_filter.mp hmqd).2).2
          rw [Fsum0_eq, Fsum0_eq, Fsum_crt_inv_mul hqd _ _ _ a m hmq hmd, hmbm]; ring
        rw [hstep1, Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)]
      rw [hfib]
      have hscale : ((1 / (((Q₀ * d : ℕ) : ℝ) ^ 3) : ℝ) : ℂ) * ((((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q) =
          c q * ((1 / ((q * d : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) := by
        push_cast
        have hQ0c : (Q₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ₀_pos.ne'
        have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
        have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqpos.ne'
        field_simp [hQ0c, hdc, hqc]
      rw [← mul_assoc, ← hscale, mul_assoc]
    · simp only [hqcop, ↓reduceIte]
      have hz : ∀ bq bm b₁ b₂ b₃ : ZMod d, A_res bq bm b₁ b₂ b₃ q k₁ k₂ k₃ = 0 := by
        intro bq bm b₁ b₂ b₃; dsimp only [A_res]; simp only [hqcop, false_and, ↓reduceIte]
      simp [hz]

  have hrewrite :
      (∑ q ∈ (Finset.Icc Q₀ Q₁).filter (fun q => Nat.Coprime q (a.natAbs * d)),
        ∑ k₁ ∈ Finset.Icc 1 H₁, ∑ k₂ ∈ Finset.Icc 1 H₂, ∑ k₃ ∈ Finset.Icc 1 H₃,
          shiftBumpHat r₁ Δ₁ (((σ₁ * (k₁ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
          shiftBumpHat r₂ Δ₂ (((σ₂ * (k₂ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
          shiftBumpHat r₃ Δ₃ (((σ₃ * (k₃ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
          (c q * (((1 / ((q * d : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) *
            ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)), α m *
              Fsum0 (q * d) ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod (q * d)) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod (q * d))
                   ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod (q * d))
                   ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹)))) =
      ((1 / (((Q₀ * d : ℕ) : ℝ) ^ 3) : ℝ) : ℂ) *
        ∑ bq : ZMod d, ∑ bm : ZMod d, ∑ b₁ : ZMod d, ∑ b₂ : ZMod d, ∑ b₃ : ZMod d,
          Fsum b₁ b₂ b₃ ((a : ZMod d) * (bm * bq ^ 3)⁻¹) *
            ∑ q ∈ Finset.Icc Q₀ Q₁, ∑ k₁ ∈ Finset.Icc 1 H₁, ∑ k₂ ∈ Finset.Icc 1 H₂, ∑ k₃ ∈ Finset.Icc 1 H₃,
              w₁ (c₁ * (k₁ : ℝ) / (q : ℝ)) * w₂ (c₂ * (k₂ : ℝ) / (q : ℝ)) * w₃ (c₃ * (k₃ : ℝ) / (q : ℝ)) *
                A_res bq bm b₁ b₂ b₃ q k₁ k₂ k₃ := by
    rw [sum_filter]
    have hstep1 :
        (∑ q ∈ Finset.Icc Q₀ Q₁,
          if Nat.Coprime q (a.natAbs * d) then
            ∑ k₁ ∈ Finset.Icc 1 H₁, ∑ k₂ ∈ Finset.Icc 1 H₂, ∑ k₃ ∈ Finset.Icc 1 H₃,
              shiftBumpHat r₁ Δ₁ (((σ₁ * (k₁ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
              shiftBumpHat r₂ Δ₂ (((σ₂ * (k₂ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
              shiftBumpHat r₃ Δ₃ (((σ₃ * (k₃ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
              (c q * (((1 / ((q * d : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) *
                ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)), α m *
                  Fsum0 (q * d) ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod (q * d)) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod (q * d))
                       ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod (q * d))
                       ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹)))
          else 0) =
        ∑ q ∈ Finset.Icc Q₀ Q₁, ∑ k₁ ∈ Finset.Icc 1 H₁, ∑ k₂ ∈ Finset.Icc 1 H₂, ∑ k₃ ∈ Finset.Icc 1 H₃,
          w₁ (c₁ * (k₁ : ℝ) / (q : ℝ)) * w₂ (c₂ * (k₂ : ℝ) / (q : ℝ)) * w₃ (c₃ * (k₃ : ℝ) / (q : ℝ)) *
            (((1 / (((Q₀ * d : ℕ) : ℝ) ^ 3) : ℝ) : ℂ) *
              ∑ bq : ZMod d, ∑ bm : ZMod d, ∑ b₁ : ZMod d, ∑ b₂ : ZMod d, ∑ b₃ : ZMod d,
                Fsum b₁ b₂ b₃ ((a : ZMod d) * (bm * bq ^ 3)⁻¹) * A_res bq bm b₁ b₂ b₃ q k₁ k₂ k₃) := by
      refine sum_congr rfl fun q hq => ?_
      have hite_in :
          (if Nat.Coprime q (a.natAbs * d) then
            ∑ k₁ ∈ Finset.Icc 1 H₁, ∑ k₂ ∈ Finset.Icc 1 H₂, ∑ k₃ ∈ Finset.Icc 1 H₃,
              shiftBumpHat r₁ Δ₁ (((σ₁ * (k₁ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
              shiftBumpHat r₂ Δ₂ (((σ₂ * (k₂ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
              shiftBumpHat r₃ Δ₃ (((σ₃ * (k₃ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
              (c q * (((1 / ((q * d : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) *
                ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)), α m *
                  Fsum0 (q * d) ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod (q * d)) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod (q * d))
                       ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod (q * d))
                       ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹)))
          else 0) =
          ∑ k₁ ∈ Finset.Icc 1 H₁, ∑ k₂ ∈ Finset.Icc 1 H₂, ∑ k₃ ∈ Finset.Icc 1 H₃,
            shiftBumpHat r₁ Δ₁ (((σ₁ * (k₁ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
            shiftBumpHat r₂ Δ₂ (((σ₂ * (k₂ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
            shiftBumpHat r₃ Δ₃ (((σ₃ * (k₃ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
            (if Nat.Coprime q (a.natAbs * d) then
              c q * (((1 / ((q * d : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) *
                ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)), α m *
                  Fsum0 (q * d) ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod (q * d)) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod (q * d))
                       ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod (q * d))
                       ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹))
            else 0) := by
        by_cases h : Nat.Coprime q (a.natAbs * d) <;> simp [h]
      rw [hite_in]
      refine sum_congr rfl fun k₁ _ => sum_congr rfl fun k₂ _ => sum_congr rfl fun k₃ _ => ?_
      rw [hcrt_expand q hq k₁ k₂ k₃]
      dsimp only [w₁, w₂, w₃, c₁, c₂, c₃]
      rw [hw_eval r₁ Δ₁ R₁ hR₁ σ₁ k₁ q, hw_eval r₂ Δ₂ R₂ hR₂ σ₂ k₂ q, hw_eval r₃ Δ₃ R₃ hR₃ σ₃ k₃ q]
    rw [hstep1]

    let S_box := Finset.Icc Q₀ Q₁ ×ˢ (Finset.Icc 1 H₁ ×ˢ (Finset.Icc 1 H₂ ×ˢ Finset.Icc 1 H₃))
    let S_res := (Finset.univ : Finset (ZMod d)) ×ˢ ((Finset.univ : Finset (ZMod d)) ×ˢ
      ((Finset.univ : Finset (ZMod d)) ×ˢ ((Finset.univ : Finset (ZMod d)) ×ˢ (Finset.univ : Finset (ZMod d)))))
    have hL :
        (∑ q ∈ Finset.Icc Q₀ Q₁, ∑ k₁ ∈ Finset.Icc 1 H₁, ∑ k₂ ∈ Finset.Icc 1 H₂, ∑ k₃ ∈ Finset.Icc 1 H₃,
          w₁ (c₁ * (k₁ : ℝ) / (q : ℝ)) * w₂ (c₂ * (k₂ : ℝ) / (q : ℝ)) * w₃ (c₃ * (k₃ : ℝ) / (q : ℝ)) *
            (((1 / (((Q₀ * d : ℕ) : ℝ) ^ 3) : ℝ) : ℂ) *
              ∑ bq : ZMod d, ∑ bm : ZMod d, ∑ b₁ : ZMod d, ∑ b₂ : ZMod d, ∑ b₃ : ZMod d,
                Fsum b₁ b₂ b₃ ((a : ZMod d) * (bm * bq ^ 3)⁻¹) * A_res bq bm b₁ b₂ b₃ q k₁ k₂ k₃)) =
        ((1 / (((Q₀ * d : ℕ) : ℝ) ^ 3) : ℝ) : ℂ) *
          ∑ x ∈ S_box, ∑ y ∈ S_res,
            w₁ (c₁ * (x.2.1 : ℝ) / (x.1 : ℝ)) * w₂ (c₂ * (x.2.2.1 : ℝ) / (x.1 : ℝ)) *
              w₃ (c₃ * (x.2.2.2 : ℝ) / (x.1 : ℝ)) *
              (Fsum y.2.2.1 y.2.2.2.1 y.2.2.2.2 ((a : ZMod d) * (y.2.1 * y.1 ^ 3)⁻¹) *
                A_res y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2) := by
      simp only [S_box, S_res, Finset.sum_product, mul_sum]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have hR :
        ((1 / (((Q₀ * d : ℕ) : ℝ) ^ 3) : ℝ) : ℂ) *
          (∑ bq : ZMod d, ∑ bm : ZMod d, ∑ b₁ : ZMod d, ∑ b₂ : ZMod d, ∑ b₃ : ZMod d,
            Fsum b₁ b₂ b₃ ((a : ZMod d) * (bm * bq ^ 3)⁻¹) *
              ∑ q ∈ Finset.Icc Q₀ Q₁, ∑ k₁ ∈ Finset.Icc 1 H₁, ∑ k₂ ∈ Finset.Icc 1 H₂, ∑ k₃ ∈ Finset.Icc 1 H₃,
                w₁ (c₁ * (k₁ : ℝ) / (q : ℝ)) * w₂ (c₂ * (k₂ : ℝ) / (q : ℝ)) * w₃ (c₃ * (k₃ : ℝ) / (q : ℝ)) *
                  A_res bq bm b₁ b₂ b₃ q k₁ k₂ k₃) =
        ((1 / (((Q₀ * d : ℕ) : ℝ) ^ 3) : ℝ) : ℂ) *
          ∑ y ∈ S_res, ∑ x ∈ S_box,
            w₁ (c₁ * (x.2.1 : ℝ) / (x.1 : ℝ)) * w₂ (c₂ * (x.2.2.1 : ℝ) / (x.1 : ℝ)) *
              w₃ (c₃ * (x.2.2.2 : ℝ) / (x.1 : ℝ)) *
              (Fsum y.2.2.1 y.2.2.2.1 y.2.2.2.2 ((a : ZMod d) * (y.2.1 * y.1 ^ 3)⁻¹) *
                A_res y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2) := by
      refine congrArg (_ * ·) ?_
      simp only [S_box, S_res, Finset.sum_product, mul_sum]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by ring
    rw [hL, hR, sum_comm]
  rw [hrewrite, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

  have habel_each (bq bm b₁ b₂ b₃ : ZMod d) :
      ‖∑ q ∈ Finset.Icc Q₀ Q₁, ∑ k₁ ∈ Finset.Icc 1 H₁, ∑ k₂ ∈ Finset.Icc 1 H₂, ∑ k₃ ∈ Finset.Icc 1 H₃,
        w₁ (c₁ * (k₁ : ℝ) / (q : ℝ)) * w₂ (c₂ * (k₂ : ℝ) / (q : ℝ)) * w₃ (c₃ * (k₃ : ℝ) / (q : ℝ)) *
          A_res bq bm b₁ b₂ b₃ q k₁ k₂ k₃‖ ≤
      16 * K_abel R₁ H₁ * K_abel R₂ H₂ * K_abel R₃ H₃ * M_sup := by
    refine abel_sum_4d_prod_bound hQ₀ hQ hH₁ hH₂ hH₃ (by positivity) (by positivity) (by positivity)
      hM_sh.le hM_sh.le hM_sh.le hcd1 hcd2 hcd3 hw10 hw11 hw12 hw20 hw21 hw22 hw30 hw31 hw32
      (A_res bq bm b₁ b₂ b₃) hM_sup ?_
    intro Q' hQ' H₁' hH₁' H₂' hH₂' H₃' hH₃'
    have hbox_eq :
        (∑ q ∈ Finset.Icc Q₀ Q', ∑ k₁ ∈ Finset.Icc 1 H₁', ∑ k₂ ∈ Finset.Icc 1 H₂', ∑ k₃ ∈ Finset.Icc 1 H₃',
          A_res bq bm b₁ b₂ b₃ q k₁ k₂ k₃) =
        FsumBox a d Q₀ Q' H₁' H₂' H₃' σ₁ σ₂ σ₃ b₁ b₂ b₃ M_fin
          (fun q => if (q : ZMod d) = bq then (((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q else 0)
          (fun m => if Nat.Coprime m d ∧ (m : ZMod d) = bm then α m else 0) := by
      unfold FsumBox
      rw [sum_filter]
      refine sum_congr rfl fun q _ => ?_
      dsimp only
      by_cases hqc : Nat.Coprime q (a.natAbs * d)
      · simp only [eq_true hqc, ↓reduceIte]
        by_cases hbq : (q : ZMod d) = bq
        · simp only [eq_true hbq, ↓reduceIte]

          have h1 :
              (∑ k₁ ∈ Finset.Icc 1 H₁', ∑ k₂ ∈ Finset.Icc 1 H₂', ∑ k₃ ∈ Finset.Icc 1 H₃',
                A_res bq bm b₁ b₂ b₃ q k₁ k₂ k₃) =
              ((((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q) *
                ∑ k₁ ∈ (Finset.Icc 1 H₁').filter (fun k : ℕ => ((σ₁ * (k : ℤ) : ℤ) : ZMod d) = b₁),
                  ∑ k₂ ∈ (Finset.Icc 1 H₂').filter (fun k : ℕ => ((σ₂ * (k : ℤ) : ℤ) : ZMod d) = b₂),
                    ∑ k₃ ∈ (Finset.Icc 1 H₃').filter (fun k : ℕ => ((σ₃ * (k : ℤ) : ℤ) : ZMod d) = b₃),
                      ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q ∧ Nat.Coprime m d ∧ (m : ZMod d) = bm),
                        α m * Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                          ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹) := by
            rw [sum_filter, mul_sum]
            refine sum_congr rfl fun k₁ _ => ?_
            by_cases hk1 : ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod d) = b₁
            · simp only [eq_true hk1, ↓reduceIte]
              rw [sum_filter, mul_sum]
              refine sum_congr rfl fun k₂ _ => ?_
              by_cases hk2 : ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod d) = b₂
              · simp only [eq_true hk2, ↓reduceIte]
                rw [sum_filter, mul_sum]
                refine sum_congr rfl fun k₃ _ => ?_
                by_cases hk3 : ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod d) = b₃
                · dsimp only [A_res]; simp only [eq_true hqc, eq_true hbq, eq_true hk1, eq_true hk2, eq_true hk3, and_self, ↓reduceIte]
                · dsimp only [A_res]; simp only [hk3, and_false, ↓reduceIte, mul_zero]
              · simp only [hk2, ↓reduceIte, mul_zero]
                refine sum_eq_zero fun k₃ _ => ?_
                dsimp only [A_res]; simp only [hk2, false_and, and_false, ↓reduceIte]
            · simp only [hk1, ↓reduceIte, mul_zero]
              refine sum_eq_zero fun k₂ _ => sum_eq_zero fun k₃ _ => ?_
              dsimp only [A_res]; simp only [hk1, false_and, and_false, ↓reduceIte]
          rw [h1]
          refine congrArg (((((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q) * ·) ?_

          have hm_filt :
              (∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q),
                (if Nat.Coprime m d ∧ (m : ZMod d) = bm then α m else 0) *
                  ∑ k₁ ∈ (Finset.Icc 1 H₁').filter (fun k : ℕ => ((σ₁ * (k : ℤ) : ℤ) : ZMod d) = b₁),
                    ∑ k₂ ∈ (Finset.Icc 1 H₂').filter (fun k : ℕ => ((σ₂ * (k : ℤ) : ℤ) : ZMod d) = b₂),
                      ∑ k₃ ∈ (Finset.Icc 1 H₃').filter (fun k : ℕ => ((σ₃ * (k : ℤ) : ℤ) : ZMod d) = b₃),
                        Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                          ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹)) =
              ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q ∧ Nat.Coprime m d ∧ (m : ZMod d) = bm),
                ∑ k₁ ∈ (Finset.Icc 1 H₁').filter (fun k : ℕ => ((σ₁ * (k : ℤ) : ℤ) : ZMod d) = b₁),
                  ∑ k₂ ∈ (Finset.Icc 1 H₂').filter (fun k : ℕ => ((σ₂ * (k : ℤ) : ℤ) : ZMod d) = b₂),
                    ∑ k₃ ∈ (Finset.Icc 1 H₃').filter (fun k : ℕ => ((σ₃ * (k : ℤ) : ℤ) : ZMod d) = b₃),
                      α m * Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                        ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q) ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹) := by
            have hf : M_fin.filter (fun m => Nat.Coprime m q ∧ Nat.Coprime m d ∧ (m : ZMod d) = bm) =
                (M_fin.filter (fun m => Nat.Coprime m q)).filter (fun m => Nat.Coprime m d ∧ (m : ZMod d) = bm) := by
              ext m; simp only [mem_filter]; tauto
            conv_rhs => rw [hf, sum_filter]
            refine sum_congr rfl fun m _ => ?_
            by_cases hmd : Nat.Coprime m d ∧ (m : ZMod d) = bm
            · simp only [eq_true hmd, ↓reduceIte, mul_sum]
            · simp only [eq_false hmd, ↓reduceIte, zero_mul]
          rw [hm_filt]

          symm
          rw [sum_comm]
          refine sum_congr rfl fun _ _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun _ _ => sum_comm
        · simp only [hbq, ↓reduceIte, zero_mul]
          refine sum_eq_zero fun k₁ _ => sum_eq_zero fun k₂ _ => sum_eq_zero fun k₃ _ => ?_
          dsimp only [A_res]; simp only [hbq, false_and, and_false, ↓reduceIte]
      · simp only [hqc, ↓reduceIte]
        refine sum_eq_zero fun k₁ _ => sum_eq_zero fun k₂ _ => sum_eq_zero fun k₃ _ => ?_
        dsimp only [A_res]; simp only [hqc, false_and, ↓reduceIte]
    rw [hbox_eq]
    exact hSup Q' hQ' H₁' hH₁' H₂' hH₂' H₃' hH₃' bq bm b₁ b₂ b₃

  have hK_nn : 0 ≤ 16 * K_abel R₁ H₁ * K_abel R₂ H₂ * K_abel R₃ H₃ * M_sup := by
    dsimp only [K_abel]; positivity
  calc
    (1 / (((Q₀ * d : ℕ) : ℝ) ^ 3)) *
        ‖∑ bq : ZMod d, ∑ bm : ZMod d, ∑ b₁ : ZMod d, ∑ b₂ : ZMod d, ∑ b₃ : ZMod d,
          Fsum b₁ b₂ b₃ ((a : ZMod d) * (bm * bq ^ 3)⁻¹) *
            ∑ q ∈ Finset.Icc Q₀ Q₁, ∑ k₁ ∈ Finset.Icc 1 H₁, ∑ k₂ ∈ Finset.Icc 1 H₂, ∑ k₃ ∈ Finset.Icc 1 H₃,
              w₁ (c₁ * (k₁ : ℝ) / (q : ℝ)) * w₂ (c₂ * (k₂ : ℝ) / (q : ℝ)) * w₃ (c₃ * (k₃ : ℝ) / (q : ℝ)) *
                A_res bq bm b₁ b₂ b₃ q k₁ k₂ k₃‖
      ≤ (1 / (((Q₀ * d : ℕ) : ℝ) ^ 3)) *
          ∑ _bq : ZMod d, ∑ _bm : ZMod d, ∑ _b₁ : ZMod d, ∑ _b₂ : ZMod d, ∑ _b₃ : ZMod d,
            ((d : ℝ) ^ 2 * (16 * K_abel R₁ H₁ * K_abel R₂ H₂ * K_abel R₃ H₃ * M_sup)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (norm_sum_le _ _).trans (sum_le_sum fun bq _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun bm _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun b₁ _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun b₂ _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun b₃ _ => ?_)))))
        rw [norm_mul]
        exact mul_le_mul (h5TripleDivisorCompletion_norm_Fsum_le _ _ _ _) (habel_each bq bm b₁ b₂ b₃) (norm_nonneg _) (by positivity)
    _ = (1 / (((Q₀ * d : ℕ) : ℝ) ^ 3)) *
          ((d : ℝ) ^ 5 * ((d : ℝ) ^ 2 * (16 * K_abel R₁ H₁ * K_abel R₂ H₂ * K_abel R₃ H₃ * M_sup))) := by
        simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        have h : ∀ x y : ℝ, x * (x * (x * (x * (x * y)))) = x ^ 5 * y := fun _ _ => by ring
        exact congrArg ((1 / (((Q₀ * d : ℕ) : ℝ) ^ 3)) * ·) (h _ _)
    _ = 16 * ((d : ℝ) ^ 4 / (Q₀ : ℝ) ^ 3) * K_abel R₁ H₁ * K_abel R₂ H₂ * K_abel R₃ H₃ * M_sup := by
        rw [Nat.cast_mul]
        have h : ∀ d0 q0 k : ℝ, d0 ≠ 0 → q0 ≠ 0 →
            (1 / (q0 * d0) ^ 3) * (d0 ^ 5 * (d0 ^ 2 * (16 * k))) = 16 * (d0 ^ 4 / q0 ^ 3) * k :=
          fun _ _ _ hd0 hq0 => by field_simp [hd0, hq0]
        simpa only [mul_assoc] using h (d : ℝ) (Q₀ : ℝ) (K_abel R₁ H₁ * K_abel R₂ H₂ * K_abel R₃ H₃ * M_sup)
          hd_pos.ne' hQ₀_pos.ne'



theorem triple_smooth_K1_main_part :
    ∃ M_sh : ℝ, 0 < M_sh ∧
      ∀ (a : ℤ) (d Q₀ Q₁ H₁ H₂ H₃ : ℕ),
        1 ≤ d → Nat.Coprime d a.natAbs → 1 ≤ Q₀ → Q₀ ≤ Q₁ → 1 ≤ H₁ → 1 ≤ H₂ → 1 ≤ H₃ →
        ∀ (A₁ B₁ Δ₁ A₂ B₂ Δ₂ A₃ B₃ Δ₃ : ℝ),
          0 < Δ₁ → 4 * Δ₁ ≤ A₁ → A₁ ≤ B₁ →
          0 < Δ₂ → 4 * Δ₂ ≤ A₂ → A₂ ≤ B₂ →
          0 < Δ₃ → 4 * Δ₃ ≤ A₃ → A₃ ≤ B₃ →
          ∀ (M_fin : Finset ℕ) (c α : ℕ → ℂ) {M_sup : ℝ}, 0 ≤ M_sup →
            (∀ Q' ∈ Finset.Icc Q₀ Q₁, ∀ H₁' ∈ Finset.Icc 1 H₁, ∀ H₂' ∈ Finset.Icc 1 H₂, ∀ H₃' ∈ Finset.Icc 1 H₃,
              ∀ σ₁ ∈ ({(-1 : ℤ), 1} : Finset ℤ), ∀ σ₂ ∈ ({(-1 : ℤ), 1} : Finset ℤ), ∀ σ₃ ∈ ({(-1 : ℤ), 1} : Finset ℤ),
              ∀ bq bm b₁ b₂ b₃ : ZMod d,
                ‖FsumBox a d Q₀ Q' H₁' H₂' H₃' σ₁ σ₂ σ₃ b₁ b₂ b₃ M_fin
                  (fun q => if (q : ZMod d) = bq then (((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q else 0)
                  (fun m => if Nat.Coprime m d ∧ (m : ZMod d) = bm then α m else 0)‖ ≤ M_sup) →
            let L₁ := B₁ - A₁ + 4 * Δ₁
            let L₂ := B₂ - A₂ + 4 * Δ₂
            let L₃ := B₃ - A₃ + 4 * Δ₃
            let R₁ := B₁ + 3 * Δ₁
            let R₂ := B₂ + 3 * Δ₂
            let R₃ := B₃ + 3 * Δ₃
            let K_abel (R : ℝ) (H : ℕ) : ℝ :=
              M_sh + M_sh * (R / (d : ℝ)) * ((H + 1 : ℕ) : ℝ) / (Q₀ : ℝ) +
                M_sh * (R / (d : ℝ)) ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2
            ‖∑ q ∈ (Finset.Icc Q₀ Q₁).filter (fun q => Nat.Coprime q (a.natAbs * d)), c q *
              ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)), α m *
                (((1 / ((q * d : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) *
                  ∑ h₁ ∈ nzIcc H₁, ∑ h₂ ∈ nzIcc H₂, ∑ h₃ ∈ nzIcc H₃,
                    trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / ((q * d : ℕ) : ℝ)) *
                    trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / ((q * d : ℕ) : ℝ)) *
                    trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / ((q * d : ℕ) : ℝ)) *
                    Fsum0 (q * d) (h₁ : ZMod (q * d)) (h₂ : ZMod (q * d)) (h₃ : ZMod (q * d))
                      ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹))‖ ≤
              128 * (L₁ * L₂ * L₃ * (d : ℝ) ^ 4 / (Q₀ : ℝ) ^ 3) *
                K_abel R₁ H₁ * K_abel R₂ H₂ * K_abel R₃ H₃ * M_sup := by
  obtain ⟨M_sh, hM_sh, hsh⟩ := shiftBumpHat_C2_bounds
  refine ⟨M_sh, hM_sh, ?_⟩
  intro a d Q₀ Q₁ H₁ H₂ H₃ hd _hda hQ₀ hQ hH₁ hH₂ hH₃ A₁ B₁ Δ₁ A₂ B₂ Δ₂ A₃ B₃ Δ₃
    hΔ₁ hA₁ hAB₁ hΔ₂ hA₂ hAB₂ hΔ₃ hA₃ hAB₃ M_fin c α M_sup hM_sup hSup
    L₁ L₂ L₃ R₁ R₂ R₃ K_abel
  have : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast hQ₀
  have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; linarith
  have hR₂_pos : 0 < R₂ := by dsimp only [R₂]; linarith
  have hR₃_pos : 0 < R₃ := by dsimp only [R₃]; linarith
  have hbm1 : 1 ≤ bumpMass := bumpMass_bounds.1
  have hbm_pos : 0 < bumpMass := bumpMass_pos

  let Qgood := (Finset.Icc Q₀ Q₁).filter (fun q => Nat.Coprime q (a.natAbs * d))
  let G_inner (q : ℕ) (h₁ h₂ h₃ : ℤ) : ℂ :=
    c q * (((1 / ((q * d : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) *
      ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)), α m *
        Fsum0 (q * d) (h₁ : ZMod (q * d)) (h₂ : ZMod (q * d)) (h₃ : ZMod (q * d))
          ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹))
  let Idx := Qgood ×ˢ (nzIcc H₁ ×ˢ (nzIcc H₂ ×ˢ nzIcc H₃))
  have hrewrite_sum :
      (∑ q ∈ Qgood, c q * ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)), α m *
        (((1 / ((q * d : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) *
          ∑ h₁ ∈ nzIcc H₁, ∑ h₂ ∈ nzIcc H₂, ∑ h₃ ∈ nzIcc H₃,
            trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / ((q * d : ℕ) : ℝ)) *
            trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / ((q * d : ℕ) : ℝ)) *
            trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / ((q * d : ℕ) : ℝ)) *
            Fsum0 (q * d) (h₁ : ZMod (q * d)) (h₂ : ZMod (q * d)) (h₃ : ZMod (q * d))
              ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹))) =
      (((1 / bumpMass : ℝ) : ℂ) ^ 3) *
        ∫ s₁ in (A₁ - 2 * Δ₁)..(B₁ + 2 * Δ₁),
          ∫ s₂ in (A₂ - 2 * Δ₂)..(B₂ + 2 * Δ₂),
            ∫ s₃ in (A₃ - 2 * Δ₃)..(B₃ + 2 * Δ₃),
              ∑ x ∈ Idx,
                shiftBumpHat (s₁ - 3 * Δ₁ / 2) Δ₁ ((x.2.1 : ℝ) / ((x.1 * d : ℕ) : ℝ)) *
                shiftBumpHat (s₂ - 3 * Δ₂ / 2) Δ₂ ((x.2.2.1 : ℝ) / ((x.1 * d : ℕ) : ℝ)) *
                shiftBumpHat (s₃ - 3 * Δ₃ / 2) Δ₃ ((x.2.2.2 : ℝ) / ((x.1 * d : ℕ) : ℝ)) *
                G_inner x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    have hflat :
        (∑ q ∈ Qgood, c q * ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)), α m *
          (((1 / ((q * d : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) *
            ∑ h₁ ∈ nzIcc H₁, ∑ h₂ ∈ nzIcc H₂, ∑ h₃ ∈ nzIcc H₃,
              trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / ((q * d : ℕ) : ℝ)) *
              trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / ((q * d : ℕ) : ℝ)) *
              trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / ((q * d : ℕ) : ℝ)) *
              Fsum0 (q * d) (h₁ : ZMod (q * d)) (h₂ : ZMod (q * d)) (h₃ : ZMod (q * d))
                ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹))) =
        ∑ x ∈ Idx,
          trapHat A₁ B₁ Δ₁ ((x.2.1 : ℝ) / ((x.1 * d : ℕ) : ℝ)) *
          trapHat A₂ B₂ Δ₂ ((x.2.2.1 : ℝ) / ((x.1 * d : ℕ) : ℝ)) *
          trapHat A₃ B₃ Δ₃ ((x.2.2.2 : ℝ) / ((x.1 * d : ℕ) : ℝ)) *
          G_inner x.1 x.2.1 x.2.2.1 x.2.2.2 := by
      dsimp only [Idx]
      rw [Finset.sum_product]
      refine sum_congr rfl fun q _ => ?_
      rw [Finset.sum_product]
      have hprod2 : ∀ h₁ : ℤ,
          (∑ x ∈ nzIcc H₂ ×ˢ nzIcc H₃,
            trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / ((q * d : ℕ) : ℝ)) *
            trapHat A₂ B₂ Δ₂ ((x.1 : ℝ) / ((q * d : ℕ) : ℝ)) *
            trapHat A₃ B₃ Δ₃ ((x.2 : ℝ) / ((q * d : ℕ) : ℝ)) *
            G_inner q h₁ x.1 x.2) =
          ∑ h₂ ∈ nzIcc H₂, ∑ h₃ ∈ nzIcc H₃,
            trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / ((q * d : ℕ) : ℝ)) *
            trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / ((q * d : ℕ) : ℝ)) *
            trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / ((q * d : ℕ) : ℝ)) *
            G_inner q h₁ h₂ h₃ := fun _ => Finset.sum_product _ _ _
      simp_rw [hprod2]
      dsimp only [G_inner]
      have hm_in :
          (∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)), α m *
            (((1 / ((q * d : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) *
              ∑ h₁ ∈ nzIcc H₁, ∑ h₂ ∈ nzIcc H₂, ∑ h₃ ∈ nzIcc H₃,
                trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / ((q * d : ℕ) : ℝ)) *
                trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / ((q * d : ℕ) : ℝ)) *
                trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / ((q * d : ℕ) : ℝ)) *
                Fsum0 (q * d) (h₁ : ZMod (q * d)) (h₂ : ZMod (q * d)) (h₃ : ZMod (q * d))
                  ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹))) =
          ∑ h₁ ∈ nzIcc H₁, ∑ h₂ ∈ nzIcc H₂, ∑ h₃ ∈ nzIcc H₃,
            trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / ((q * d : ℕ) : ℝ)) *
            trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / ((q * d : ℕ) : ℝ)) *
            trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / ((q * d : ℕ) : ℝ)) *
            (((1 / ((q * d : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) *
              ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)), α m *
                Fsum0 (q * d) (h₁ : ZMod (q * d)) (h₂ : ZMod (q * d)) (h₃ : ZMod (q * d))
                  ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹)) := by
        have hstep1 :
            (∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)), α m *
              (((1 / ((q * d : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) *
                ∑ h₁ ∈ nzIcc H₁, ∑ h₂ ∈ nzIcc H₂, ∑ h₃ ∈ nzIcc H₃,
                  trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / ((q * d : ℕ) : ℝ)) *
                  trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / ((q * d : ℕ) : ℝ)) *
                  trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / ((q * d : ℕ) : ℝ)) *
                  Fsum0 (q * d) (h₁ : ZMod (q * d)) (h₂ : ZMod (q * d)) (h₃ : ZMod (q * d))
                    ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹))) =
            ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)),
              ∑ h₁ ∈ nzIcc H₁, ∑ h₂ ∈ nzIcc H₂, ∑ h₃ ∈ nzIcc H₃,
                trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / ((q * d : ℕ) : ℝ)) *
                trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / ((q * d : ℕ) : ℝ)) *
                trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / ((q * d : ℕ) : ℝ)) *
                (((1 / ((q * d : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) * (α m *
                  Fsum0 (q * d) (h₁ : ZMod (q * d)) (h₂ : ZMod (q * d)) (h₃ : ZMod (q * d))
                    ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹))) := by
          refine sum_congr rfl fun m _ => ?_
          simp_rw [mul_sum]; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        rw [hstep1, sum_comm]
        refine sum_congr rfl fun h₁ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun h₂ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun h₃ _ => ?_
        simp_rw [mul_sum]
      rw [hm_in, mul_sum]
      refine sum_congr rfl fun h₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun h₂ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun h₃ _ => by ring
    rw [hflat]
    have hpull :
        (∑ x ∈ Idx,
          trapHat A₁ B₁ Δ₁ ((x.2.1 : ℝ) / ((x.1 * d : ℕ) : ℝ)) *
          trapHat A₂ B₂ Δ₂ ((x.2.2.1 : ℝ) / ((x.1 * d : ℕ) : ℝ)) *
          trapHat A₃ B₃ Δ₃ ((x.2.2.2 : ℝ) / ((x.1 * d : ℕ) : ℝ)) *
          G_inner x.1 x.2.1 x.2.2.1 x.2.2.2) =
        (((1 / bumpMass : ℝ) : ℂ) ^ 3) *
          ∑ x ∈ Idx,
            (∫ s₁ in (A₁ - 2 * Δ₁)..(B₁ + 2 * Δ₁),
              shiftBumpHat (s₁ - 3 * Δ₁ / 2) Δ₁ ((x.2.1 : ℝ) / ((x.1 * d : ℕ) : ℝ))) *
            (∫ s₂ in (A₂ - 2 * Δ₂)..(B₂ + 2 * Δ₂),
              shiftBumpHat (s₂ - 3 * Δ₂ / 2) Δ₂ ((x.2.2.1 : ℝ) / ((x.1 * d : ℕ) : ℝ))) *
            (∫ s₃ in (A₃ - 2 * Δ₃)..(B₃ + 2 * Δ₃),
              shiftBumpHat (s₃ - 3 * Δ₃ / 2) Δ₃ ((x.2.2.2 : ℝ) / ((x.1 * d : ℕ) : ℝ))) *
            G_inner x.1 x.2.1 x.2.2.1 x.2.2.2 := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => by unfold trapHat; ring
    rw [hpull]
    refine congrArg ((((1 / bumpMass : ℝ) : ℂ) ^ 3) * ·) ?_
    exact h5TripleDivisorCompletion_sum_three_integrals_eq Idx _ _ _ _ _ _
      (fun x s₁ => shiftBumpHat (s₁ - 3 * Δ₁ / 2) Δ₁ ((x.2.1 : ℝ) / ((x.1 * d : ℕ) : ℝ)))
      (fun x s₂ => shiftBumpHat (s₂ - 3 * Δ₂ / 2) Δ₂ ((x.2.2.1 : ℝ) / ((x.1 * d : ℕ) : ℝ)))
      (fun x s₃ => shiftBumpHat (s₃ - 3 * Δ₃ / 2) Δ₃ ((x.2.2.2 : ℝ) / ((x.1 * d : ℕ) : ℝ)))
      (fun x => G_inner x.1 x.2.1 x.2.2.1 x.2.2.2)
      (fun _ _ => h5TripleDivisorCompletion_continuous_shiftBumpHat_s _ _)
      (fun _ _ => h5TripleDivisorCompletion_continuous_shiftBumpHat_s _ _)
      (fun _ _ => h5TripleDivisorCompletion_continuous_shiftBumpHat_s _ _)

  have hpointwise : ∀ s₁ ∈ Set.Icc (A₁ - 2 * Δ₁) (B₁ + 2 * Δ₁),
      ∀ s₂ ∈ Set.Icc (A₂ - 2 * Δ₂) (B₂ + 2 * Δ₂),
      ∀ s₃ ∈ Set.Icc (A₃ - 2 * Δ₃) (B₃ + 2 * Δ₃),
        ‖∑ x ∈ Idx,
          shiftBumpHat (s₁ - 3 * Δ₁ / 2) Δ₁ ((x.2.1 : ℝ) / ((x.1 * d : ℕ) : ℝ)) *
          shiftBumpHat (s₂ - 3 * Δ₂ / 2) Δ₂ ((x.2.2.1 : ℝ) / ((x.1 * d : ℕ) : ℝ)) *
          shiftBumpHat (s₃ - 3 * Δ₃ / 2) Δ₃ ((x.2.2.2 : ℝ) / ((x.1 * d : ℕ) : ℝ)) *
          G_inner x.1 x.2.1 x.2.2.1 x.2.2.2‖ ≤
        128 * ((d : ℝ) ^ 4 / (Q₀ : ℝ) ^ 3) *
          K_abel R₁ H₁ * K_abel R₂ H₂ * K_abel R₃ H₃ * M_sup := by
    intro s₁ hs₁ s₂ hs₂ s₃ hs₃
    have hr1 : |s₁ - 3 * Δ₁ / 2| + Δ₁ ≤ R₁ := by
      rw [abs_of_nonneg (by linarith [hs₁.1])]; dsimp only [R₁]; linarith [hs₁.2]
    have hr2 : |s₂ - 3 * Δ₂ / 2| + Δ₂ ≤ R₂ := by
      rw [abs_of_nonneg (by linarith [hs₂.1])]; dsimp only [R₂]; linarith [hs₂.2]
    have hr3 : |s₃ - 3 * Δ₃ / 2| + Δ₃ ≤ R₃ := by
      rw [abs_of_nonneg (by linarith [hs₃.1])]; dsimp only [R₃]; linarith [hs₃.2]
    let signs : Finset ℤ := {(-1 : ℤ), 1}
    have hcard_signs : signs.card = 2 := by decide
    have horthants :
        (∑ x ∈ Idx,
          shiftBumpHat (s₁ - 3 * Δ₁ / 2) Δ₁ ((x.2.1 : ℝ) / ((x.1 * d : ℕ) : ℝ)) *
          shiftBumpHat (s₂ - 3 * Δ₂ / 2) Δ₂ ((x.2.2.1 : ℝ) / ((x.1 * d : ℕ) : ℝ)) *
          shiftBumpHat (s₃ - 3 * Δ₃ / 2) Δ₃ ((x.2.2.2 : ℝ) / ((x.1 * d : ℕ) : ℝ)) *
          G_inner x.1 x.2.1 x.2.2.1 x.2.2.2) =
        ∑ σ₁ ∈ signs, ∑ σ₂ ∈ signs, ∑ σ₃ ∈ signs,
          ∑ q ∈ Qgood, ∑ k₁ ∈ Finset.Icc 1 H₁, ∑ k₂ ∈ Finset.Icc 1 H₂, ∑ k₃ ∈ Finset.Icc 1 H₃,
            shiftBumpHat (s₁ - 3 * Δ₁ / 2) Δ₁ (((σ₁ * (k₁ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
            shiftBumpHat (s₂ - 3 * Δ₂ / 2) Δ₂ (((σ₂ * (k₂ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
            shiftBumpHat (s₃ - 3 * Δ₃ / 2) Δ₃ (((σ₃ * (k₃ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
            G_inner q (σ₁ * (k₁ : ℤ)) (σ₂ * (k₂ : ℤ)) (σ₃ * (k₃ : ℤ)) := by
      dsimp only [Idx]
      rw [Finset.sum_product]
      have h1 : ∀ q ∈ Qgood,
          (∑ y ∈ nzIcc H₁ ×ˢ (nzIcc H₂ ×ˢ nzIcc H₃),
            shiftBumpHat (s₁ - 3 * Δ₁ / 2) Δ₁ ((y.1 : ℝ) / ((q * d : ℕ) : ℝ)) *
            shiftBumpHat (s₂ - 3 * Δ₂ / 2) Δ₂ ((y.2.1 : ℝ) / ((q * d : ℕ) : ℝ)) *
            shiftBumpHat (s₃ - 3 * Δ₃ / 2) Δ₃ ((y.2.2 : ℝ) / ((q * d : ℕ) : ℝ)) *
            G_inner q y.1 y.2.1 y.2.2) =
          ∑ σ₁ ∈ signs, ∑ σ₂ ∈ signs, ∑ σ₃ ∈ signs,
            ∑ k₁ ∈ Finset.Icc 1 H₁, ∑ k₂ ∈ Finset.Icc 1 H₂, ∑ k₃ ∈ Finset.Icc 1 H₃,
              shiftBumpHat (s₁ - 3 * Δ₁ / 2) Δ₁ (((σ₁ * (k₁ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
              shiftBumpHat (s₂ - 3 * Δ₂ / 2) Δ₂ (((σ₂ * (k₂ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
              shiftBumpHat (s₃ - 3 * Δ₃ / 2) Δ₃ (((σ₃ * (k₃ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
              G_inner q (σ₁ * (k₁ : ℤ)) (σ₂ * (k₂ : ℤ)) (σ₃ * (k₃ : ℤ)) := by
        intro q _
        rw [Finset.sum_product]
        have hp2 : ∀ h₁ ∈ nzIcc H₁,
            (∑ z ∈ nzIcc H₂ ×ˢ nzIcc H₃,
              shiftBumpHat (s₁ - 3 * Δ₁ / 2) Δ₁ ((h₁ : ℝ) / ((q * d : ℕ) : ℝ)) *
              shiftBumpHat (s₂ - 3 * Δ₂ / 2) Δ₂ ((z.1 : ℝ) / ((q * d : ℕ) : ℝ)) *
              shiftBumpHat (s₃ - 3 * Δ₃ / 2) Δ₃ ((z.2 : ℝ) / ((q * d : ℕ) : ℝ)) *
              G_inner q h₁ z.1 z.2) =
            ∑ h₂ ∈ nzIcc H₂, ∑ h₃ ∈ nzIcc H₃,
              shiftBumpHat (s₁ - 3 * Δ₁ / 2) Δ₁ ((h₁ : ℝ) / ((q * d : ℕ) : ℝ)) *
              shiftBumpHat (s₂ - 3 * Δ₂ / 2) Δ₂ ((h₂ : ℝ) / ((q * d : ℕ) : ℝ)) *
              shiftBumpHat (s₃ - 3 * Δ₃ / 2) Δ₃ ((h₃ : ℝ) / ((q * d : ℕ) : ℝ)) *
              G_inner q h₁ h₂ h₃ := fun _ _ => Finset.sum_product _ _ _
        rw [sum_congr rfl hp2, sum_nzIcc_eq_two_signs]
        refine sum_congr rfl fun σ₁ _ => ?_
        have hstep2 : ∀ k₁ ∈ Finset.Icc 1 H₁,
            (∑ h₂ ∈ nzIcc H₂, ∑ h₃ ∈ nzIcc H₃,
              shiftBumpHat (s₁ - 3 * Δ₁ / 2) Δ₁ (((σ₁ * (k₁ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
              shiftBumpHat (s₂ - 3 * Δ₂ / 2) Δ₂ ((h₂ : ℝ) / ((q * d : ℕ) : ℝ)) *
              shiftBumpHat (s₃ - 3 * Δ₃ / 2) Δ₃ ((h₃ : ℝ) / ((q * d : ℕ) : ℝ)) *
              G_inner q (σ₁ * (k₁ : ℤ)) h₂ h₃) =
            ∑ σ₂ ∈ signs, ∑ σ₃ ∈ signs, ∑ k₂ ∈ Finset.Icc 1 H₂, ∑ k₃ ∈ Finset.Icc 1 H₃,
              shiftBumpHat (s₁ - 3 * Δ₁ / 2) Δ₁ (((σ₁ * (k₁ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
              shiftBumpHat (s₂ - 3 * Δ₂ / 2) Δ₂ (((σ₂ * (k₂ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
              shiftBumpHat (s₃ - 3 * Δ₃ / 2) Δ₃ (((σ₃ * (k₃ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
              G_inner q (σ₁ * (k₁ : ℤ)) (σ₂ * (k₂ : ℤ)) (σ₃ * (k₃ : ℤ)) := by
          intro k₁ _
          rw [sum_nzIcc_eq_two_signs]
          refine sum_congr rfl fun σ₂ _ => ?_
          have hstep3 : ∀ k₂ ∈ Finset.Icc 1 H₂,
              (∑ h₃ ∈ nzIcc H₃,
                shiftBumpHat (s₁ - 3 * Δ₁ / 2) Δ₁ (((σ₁ * (k₁ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
                shiftBumpHat (s₂ - 3 * Δ₂ / 2) Δ₂ (((σ₂ * (k₂ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
                shiftBumpHat (s₃ - 3 * Δ₃ / 2) Δ₃ ((h₃ : ℝ) / ((q * d : ℕ) : ℝ)) *
                G_inner q (σ₁ * (k₁ : ℤ)) (σ₂ * (k₂ : ℤ)) h₃) =
              ∑ σ₃ ∈ signs, ∑ k₃ ∈ Finset.Icc 1 H₃,
                shiftBumpHat (s₁ - 3 * Δ₁ / 2) Δ₁ (((σ₁ * (k₁ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
                shiftBumpHat (s₂ - 3 * Δ₂ / 2) Δ₂ (((σ₂ * (k₂ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
                shiftBumpHat (s₃ - 3 * Δ₃ / 2) Δ₃ (((σ₃ * (k₃ : ℤ) : ℤ) : ℝ) / ((q * d : ℕ) : ℝ)) *
                G_inner q (σ₁ * (k₁ : ℤ)) (σ₂ * (k₂ : ℤ)) (σ₃ * (k₃ : ℤ)) :=
            fun _ _ => sum_nzIcc_eq_two_signs H₃ _
          rw [sum_congr rfl hstep3, sum_comm]
        rw [sum_congr rfl hstep2, sum_comm]
        refine sum_congr rfl fun _ _ => sum_comm
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => sum_comm
    rw [horthants]
    calc
      ‖∑ σ₁ ∈ signs, ∑ σ₂ ∈ signs, ∑ σ₃ ∈ signs, _‖
        ≤ ∑ _σ₁ ∈ signs, ∑ _σ₂ ∈ signs, ∑ _σ₃ ∈ signs,
            (16 * ((d : ℝ) ^ 4 / (Q₀ : ℝ) ^ 3) * K_abel R₁ H₁ * K_abel R₂ H₂ * K_abel R₃ H₃ * M_sup) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun σ₁ hσ₁ =>
            (norm_sum_le _ _).trans (sum_le_sum fun σ₂ hσ₂ =>
            (norm_sum_le _ _).trans (sum_le_sum fun σ₃ hσ₃ => ?_)))
          have hσ1_or : σ₁ = -1 ∨ σ₁ = 1 :=
            (Finset.mem_insert.mp hσ₁).imp id Finset.mem_singleton.mp
          have hσ2_or : σ₂ = -1 ∨ σ₂ = 1 :=
            (Finset.mem_insert.mp hσ₂).imp id Finset.mem_singleton.mp
          have hσ3_or : σ₃ = -1 ∨ σ₃ = 1 :=
            (Finset.mem_insert.mp hσ₃).imp id Finset.mem_singleton.mp
          dsimp only [Qgood, G_inner]
          exact triple_smooth_K1_orthant_bd hM_sh hsh a d Q₀ Q₁ H₁ H₂ H₃ hd hQ₀ hQ hH₁ hH₂ hH₃
            hΔ₁ hR₁_pos hr1 hΔ₂ hR₂_pos hr2 hΔ₃ hR₃_pos hr3 hσ1_or hσ2_or hσ3_or M_fin c α hM_sup
            fun Q' hQ' H₁' hH₁' H₂' hH₂' H₃' hH₃' bq bm b₁ b₂ b₃ =>
              hSup Q' hQ' H₁' hH₁' H₂' hH₂' H₃' hH₃' σ₁ hσ₁ σ₂ hσ₂ σ₃ hσ₃ bq bm b₁ b₂ b₃
      _ = 128 * ((d : ℝ) ^ 4 / (Q₀ : ℝ) ^ 3) * K_abel R₁ H₁ * K_abel R₂ H₂ * K_abel R₃ H₃ * M_sup := by
          simp only [sum_const, hcard_signs, nsmul_eq_mul, Nat.cast_ofNat]
          have h : ∀ a b c d e : ℝ, 2 * (2 * (2 * (16 * a * b * c * d * e))) = 128 * a * b * c * d * e :=
            fun _ _ _ _ _ => by ring
          exact h _ _ _ _ _

  rw [hrewrite_sum, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hbm_le1 : (1 / bumpMass) ^ 3 ≤ 1 := by
    have h1 : 1 / bumpMass ≤ 1 := (div_le_one hbm_pos).mpr hbm1
    calc (1 / bumpMass) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ = 1 := one_pow 3
  have hint_bd := h5TripleDivisorCompletion_norm_three_integrals_le (a₁ := A₁ - 2 * Δ₁) (b₁ := B₁ + 2 * Δ₁)
    (a₂ := A₂ - 2 * Δ₂) (b₂ := B₂ + 2 * Δ₂) (a₃ := A₃ - 2 * Δ₃) (b₃ := B₃ + 2 * Δ₃)
    (by linarith) (by linarith) (by linarith) (by dsimp only [K_abel]; positivity)
    (fun s₁ s₂ s₃ => ∑ x ∈ Idx,
      shiftBumpHat (s₁ - 3 * Δ₁ / 2) Δ₁ ((x.2.1 : ℝ) / ((x.1 * d : ℕ) : ℝ)) *
      shiftBumpHat (s₂ - 3 * Δ₂ / 2) Δ₂ ((x.2.2.1 : ℝ) / ((x.1 * d : ℕ) : ℝ)) *
      shiftBumpHat (s₃ - 3 * Δ₃ / 2) Δ₃ ((x.2.2.2 : ℝ) / ((x.1 * d : ℕ) : ℝ)) *
      G_inner x.1 x.2.1 x.2.2.1 x.2.2.2)
    hpointwise
  have hlen1 : (B₁ + 2 * Δ₁) - (A₁ - 2 * Δ₁) = L₁ := by dsimp only [L₁]; ring
  have hlen2 : (B₂ + 2 * Δ₂) - (A₂ - 2 * Δ₂) = L₂ := by dsimp only [L₂]; ring
  have hlen3 : (B₃ + 2 * Δ₃) - (A₃ - 2 * Δ₃) = L₃ := by dsimp only [L₃]; ring
  rw [hlen1, hlen2, hlen3] at hint_bd
  calc
    (1 / bumpMass) ^ 3 * ‖∫ s₁ in (A₁ - 2 * Δ₁)..(B₁ + 2 * Δ₁), _‖
      ≤ 1 * (L₁ * L₂ * L₃ * (128 * ((d : ℝ) ^ 4 / (Q₀ : ℝ) ^ 3) *
          K_abel R₁ H₁ * K_abel R₂ H₂ * K_abel R₃ H₃ * M_sup)) :=
        mul_le_mul hbm_le1 hint_bd (norm_nonneg _) zero_le_one
    _ = 128 * (L₁ * L₂ * L₃ * (d : ℝ) ^ 4 / (Q₀ : ℝ) ^ 3) *
          K_abel R₁ H₁ * K_abel R₂ H₂ * K_abel R₃ H₃ * M_sup := by
        have h : ∀ l1 l2 l3 d4 q3 k : ℝ,
            1 * (l1 * l2 * l3 * (128 * (d4 / q3) * k)) = 128 * (l1 * l2 * l3 * d4 / q3) * k :=
          fun _ _ _ _ _ _ => by ring
        simpa only [mul_assoc] using h L₁ L₂ L₃ ((d : ℝ) ^ 4) ((Q₀ : ℝ) ^ 3)
          (K_abel R₁ H₁ * K_abel R₂ H₂ * K_abel R₃ H₃ * M_sup)



theorem triple_smooth_K1 (K_deg : ℕ) (hK : 1 ≤ K_deg) :
    ∃ C_cop C_K M_sh : ℝ, 0 < C_cop ∧ 0 < C_K ∧ 0 < M_sh ∧
      ∀ (a : ℤ) (d Q₀ Q₁ N₁ N₂ N₃ H₁ H₂ H₃ : ℕ),
        1 ≤ d → Nat.Coprime d a.natAbs → 1 ≤ Q₀ → Q₀ ≤ Q₁ → 1 ≤ H₁ → 1 ≤ H₂ → 1 ≤ H₃ →
        ∀ (A₁ B₁ Δ₁ A₂ B₂ Δ₂ A₃ B₃ Δ₃ : ℝ),
          0 < Δ₁ → 4 * Δ₁ ≤ A₁ → A₁ ≤ B₁ → B₁ + 5 * Δ₁ ≤ (N₁ : ℝ) →
          0 < Δ₂ → 4 * Δ₂ ≤ A₂ → A₂ ≤ B₂ → B₂ + 5 * Δ₂ ≤ (N₂ : ℝ) →
          0 < Δ₃ → 4 * Δ₃ ≤ A₃ → A₃ ≤ B₃ → B₃ + 5 * Δ₃ ≤ (N₃ : ℝ) →
          ∀ (M_fin : Finset ℕ) (c α : ℕ → ℂ) {B_c B_α M_sup : ℝ},
            0 ≤ B_c → 0 ≤ B_α → 0 ≤ M_sup →
            (∀ q ∈ Finset.Icc Q₀ Q₁, ‖c q‖ ≤ B_c) →
            (∀ m ∈ M_fin, ‖α m‖ ≤ B_α) →
            (∀ Q' ∈ Finset.Icc Q₀ Q₁, ∀ H₁' ∈ Finset.Icc 1 H₁, ∀ H₂' ∈ Finset.Icc 1 H₂, ∀ H₃' ∈ Finset.Icc 1 H₃,
              ∀ σ₁ ∈ ({(-1 : ℤ), 1} : Finset ℤ), ∀ σ₂ ∈ ({(-1 : ℤ), 1} : Finset ℤ), ∀ σ₃ ∈ ({(-1 : ℤ), 1} : Finset ℤ),
              ∀ bq bm b₁ b₂ b₃ : ZMod d,
                ‖FsumBox a d Q₀ Q' H₁' H₂' H₃' σ₁ σ₂ σ₃ b₁ b₂ b₃ M_fin
                  (fun q => if (q : ZMod d) = bq then (((Q₀ : ℝ) / (q : ℝ)) ^ 3 : ℝ) * c q else 0)
                  (fun m => if Nat.Coprime m d ∧ (m : ZMod d) = bm then α m else 0)‖ ≤ M_sup) →
            let L₁ := B₁ - A₁ + 4 * Δ₁
            let L₂ := B₂ - A₂ + 4 * Δ₂
            let L₃ := B₃ - A₃ + 4 * Δ₃
            let R₁ := B₁ + 3 * Δ₁
            let R₂ := B₂ + 3 * Δ₂
            let R₃ := B₃ + 3 * Δ₃
            let K_abel (R : ℝ) (H : ℕ) : ℝ :=
              M_sh + M_sh * (R / (d : ℝ)) * ((H + 1 : ℕ) : ℝ) / (Q₀ : ℝ) +
                M_sh * (R / (d : ℝ)) ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2
            ‖smoothTripleSum a d Q₀ Q₁ N₁ N₂ N₃ A₁ B₁ Δ₁ A₂ B₂ Δ₂ A₃ B₃ Δ₃ M_fin c α‖ ≤
              B_c * B_α * (M_fin.card : ℝ) *
                (∑ q ∈ (Finset.Icc Q₀ Q₁).filter (fun q => Nat.Coprime q (a.natAbs * d)),
                  (2 * C_cop * (((q * d).divisors.card : ℝ) / ((q * d).totient : ℝ)) *
                    ((L₁ / Δ₁) * (N₂ : ℝ) * (N₃ : ℝ) + (N₁ : ℝ) * (L₂ / Δ₂) * (N₃ : ℝ) +
                     (N₁ : ℝ) * (N₂ : ℝ) * (L₃ / Δ₃)) +
                   2 * M_sh * (L₁ * (N₂ : ℝ) * L₃ / ((q * d : ℕ) : ℝ) ^ 2) * (H₁ : ℝ) * ((q * d).divisors.card : ℝ) +
                   4 * M_sh ^ 2 * (L₁ * L₂ * L₃ / ((q * d : ℕ) : ℝ) ^ 3) * (H₁ : ℝ) * (H₃ : ℝ) *
                     ((q * d).divisors.card : ℝ) ^ 2 +
                   C_K * (N₂ : ℝ) * (N₃ : ℝ) * (L₁ / Δ₁) * (((q * d : ℕ) : ℝ) / ((H₁ : ℝ) * Δ₁)) ^ K_deg +
                   2 * M_sh * C_K * L₁ * (N₂ : ℝ) * (H₁ : ℝ) * (L₃ / Δ₃) *
                     (((q * d : ℕ) : ℝ) / ((H₃ : ℝ) * Δ₃)) ^ K_deg +
                   4 * M_sh ^ 2 * C_K * L₁ * L₃ * (H₁ : ℝ) * (H₃ : ℝ) * (L₂ / Δ₂) *
                     (((q * d : ℕ) : ℝ) / ((H₂ : ℝ) * Δ₂)) ^ K_deg)) +
              128 * (L₁ * L₂ * L₃ * (d : ℝ) ^ 4 / (Q₀ : ℝ) ^ 3) *
                K_abel R₁ H₁ * K_abel R₂ H₂ * K_abel R₃ H₃ * M_sup := by
  obtain ⟨C_cop, C_K, M_sh1, hC_cop, hC_K, hM1, hinner⟩ := inner_triple_completion K_deg hK
  obtain ⟨M_sh2, hM2, hmain⟩ := triple_smooth_K1_main_part
  let M_sh := max M_sh1 M_sh2
  refine ⟨C_cop, C_K, M_sh, hC_cop, hC_K, lt_of_lt_of_le hM1 (le_max_left _ _), ?_⟩
  intro a d Q₀ Q₁ N₁ N₂ N₃ H₁ H₂ H₃ hd hda hQ₀ hQ hH₁ hH₂ hH₃
    A₁ B₁ Δ₁ A₂ B₂ Δ₂ A₃ B₃ Δ₃ hΔ₁ hA₁ hAB₁ hBN₁ hΔ₂ hA₂ hAB₂ hBN₂ hΔ₃ hA₃ hAB₃ hBN₃
    M_fin c α B_c B_α M_sup hBc hBα hM_sup hc hα hSup L₁ L₂ L₃ R₁ R₂ R₃ K_abel
  let Qgood := (Finset.Icc Q₀ Q₁).filter (fun q => Nat.Coprime q (a.natAbs * d))

  have hrestrict_m :
      smoothTripleSum a d Q₀ Q₁ N₁ N₂ N₃ A₁ B₁ Δ₁ A₂ B₂ Δ₂ A₃ B₃ Δ₃ M_fin c α =
      ∑ q ∈ Qgood, c q * ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)), α m *
        ∑ n₁ ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 N₂, ∑ n₃ ∈ Finset.Icc 1 N₃,
          trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) * trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
            apWeightC a (q * d) (m * n₁ * n₂ * n₃) := by
    unfold smoothTripleSum
    refine sum_congr rfl fun q hq => ?_
    refine congrArg (c q * ·) ?_
    rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    by_cases hmqd : Nat.Coprime m (q * d)
    · simp only [eq_true hmqd, ↓reduceIte]
    · simp only [hmqd, ↓reduceIte]
      have hqcop := (mem_filter.mp hq).2
      have hqda : Nat.Coprime (q * d) a.natAbs :=
        (hqcop.coprime_dvd_right (dvd_mul_right a.natAbs d)).mul_left hda
      have hzero : ∀ n₁ n₂ n₃ : ℕ, apWeightC a (q * d) (m * n₁ * n₂ * n₃) = 0 := by
        intro n₁ n₂ n₃
        have hncop : ¬ Nat.Coprime (m * n₁ * n₂ * n₃) (q * d) := fun hc =>
          hmqd ((Nat.coprime_mul_iff_left.mp ((Nat.coprime_mul_iff_left.mp (Nat.coprime_mul_iff_left.mp hc).1).1)).1)
        have hndvd : ¬ (((q * d : ℕ) : ℤ) ∣ ((m * n₁ * n₂ * n₃ : ℕ) : ℤ) - a) := by
          intro hdvd
          have hq1 : 1 ≤ q := by have := (mem_Icc.mp (mem_filter.mp hq).1).1; omega
          have : NeZero (q * d) := ⟨by exact Nat.mul_ne_zero (by omega) (by omega)⟩
          have hz : ((m * n₁ * n₂ * n₃ : ℕ) : ZMod (q * d)) = (a : ZMod (q * d)) := by
            have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q * d)).mpr hdvd
            simp only [Int.cast_sub, Int.cast_natCast, sub_eq_zero] at this; exact this
          have hu : IsUnit ((m * n₁ * n₂ * n₃ : ℕ) : ZMod (q * d)) :=
            hz ▸ h5TripleDivisorCompletion_isUnit_intCast_of_coprime' hqda.symm
          exact hncop ((ZMod.isUnit_iff_coprime _ _).mp hu)
        unfold apWeightC apWeightR
        simp only [eq_false hncop, eq_false hndvd, ↓reduceIte, sub_self, Complex.ofReal_zero]
      simp [hzero]
  let MainTerm : ℂ :=
    ∑ q ∈ Qgood, c q * ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)), α m *
      (((1 / ((q * d : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) *
        ∑ h₁ ∈ nzIcc H₁, ∑ h₂ ∈ nzIcc H₂, ∑ h₃ ∈ nzIcc H₃,
          trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / ((q * d : ℕ) : ℝ)) *
          trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / ((q * d : ℕ) : ℝ)) *
          trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / ((q * d : ℕ) : ℝ)) *
          Fsum0 (q * d) (h₁ : ZMod (q * d)) (h₂ : ZMod (q * d)) (h₃ : ZMod (q * d))
            ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹))
  have herr_bd :
      ‖smoothTripleSum a d Q₀ Q₁ N₁ N₂ N₃ A₁ B₁ Δ₁ A₂ B₂ Δ₂ A₃ B₃ Δ₃ M_fin c α - MainTerm‖ ≤
      B_c * B_α * (M_fin.card : ℝ) *
        (∑ q ∈ Qgood,
          (2 * C_cop * (((q * d).divisors.card : ℝ) / ((q * d).totient : ℝ)) *
            ((L₁ / Δ₁) * (N₂ : ℝ) * (N₃ : ℝ) + (N₁ : ℝ) * (L₂ / Δ₂) * (N₃ : ℝ) +
             (N₁ : ℝ) * (N₂ : ℝ) * (L₃ / Δ₃)) +
           2 * M_sh * (L₁ * (N₂ : ℝ) * L₃ / ((q * d : ℕ) : ℝ) ^ 2) * (H₁ : ℝ) * ((q * d).divisors.card : ℝ) +
           4 * M_sh ^ 2 * (L₁ * L₂ * L₃ / ((q * d : ℕ) : ℝ) ^ 3) * (H₁ : ℝ) * (H₃ : ℝ) *
             ((q * d).divisors.card : ℝ) ^ 2 +
           C_K * (N₂ : ℝ) * (N₃ : ℝ) * (L₁ / Δ₁) * (((q * d : ℕ) : ℝ) / ((H₁ : ℝ) * Δ₁)) ^ K_deg +
           2 * M_sh * C_K * L₁ * (N₂ : ℝ) * (H₁ : ℝ) * (L₃ / Δ₃) *
             (((q * d : ℕ) : ℝ) / ((H₃ : ℝ) * Δ₃)) ^ K_deg +
           4 * M_sh ^ 2 * C_K * L₁ * L₃ * (H₁ : ℝ) * (H₃ : ℝ) * (L₂ / Δ₂) *
             (((q * d : ℕ) : ℝ) / ((H₂ : ℝ) * Δ₂)) ^ K_deg)) := by
    rw [hrestrict_m]
    dsimp only [MainTerm]
    rw [← sum_sub_distrib, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
    obtain ⟨hqI, hqcop⟩ := mem_filter.mp hq
    have hq1 : 1 ≤ q := by have := (mem_Icc.mp hqI).1; omega
    have : NeZero (q * d) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
    have hqda : Nat.Coprime (q * d) a.natAbs :=
      (hqcop.coprime_dvd_right (dvd_mul_right a.natAbs d)).mul_left hda
    rw [← mul_sub, ← sum_sub_distrib, norm_mul]
    have hM1_le : M_sh1 ≤ M_sh := le_max_left _ _
    have hM1sq : M_sh1 ^ 2 ≤ M_sh ^ 2 := pow_le_pow_left₀ hM1.le hM1_le 2
    let E_q : ℝ :=
      2 * C_cop * (((q * d).divisors.card : ℝ) / ((q * d).totient : ℝ)) *
        ((L₁ / Δ₁) * (N₂ : ℝ) * (N₃ : ℝ) + (N₁ : ℝ) * (L₂ / Δ₂) * (N₃ : ℝ) +
         (N₁ : ℝ) * (N₂ : ℝ) * (L₃ / Δ₃)) +
      2 * M_sh * (L₁ * (N₂ : ℝ) * L₃ / ((q * d : ℕ) : ℝ) ^ 2) * (H₁ : ℝ) * ((q * d).divisors.card : ℝ) +
      4 * M_sh ^ 2 * (L₁ * L₂ * L₃ / ((q * d : ℕ) : ℝ) ^ 3) * (H₁ : ℝ) * (H₃ : ℝ) *
        ((q * d).divisors.card : ℝ) ^ 2 +
      C_K * (N₂ : ℝ) * (N₃ : ℝ) * (L₁ / Δ₁) * (((q * d : ℕ) : ℝ) / ((H₁ : ℝ) * Δ₁)) ^ K_deg +
      2 * M_sh * C_K * L₁ * (N₂ : ℝ) * (H₁ : ℝ) * (L₃ / Δ₃) *
        (((q * d : ℕ) : ℝ) / ((H₃ : ℝ) * Δ₃)) ^ K_deg +
      4 * M_sh ^ 2 * C_K * L₁ * L₃ * (H₁ : ℝ) * (H₃ : ℝ) * (L₂ / Δ₂) *
        (((q * d : ℕ) : ℝ) / ((H₂ : ℝ) * Δ₂)) ^ K_deg
    have hL1_nn : 0 ≤ L₁ := by dsimp only [L₁]; linarith only [hΔ₁, hAB₁]
    have hL2_nn : 0 ≤ L₂ := by dsimp only [L₂]; linarith only [hΔ₂, hAB₂]
    have hL3_nn : 0 ≤ L₃ := by dsimp only [L₃]; linarith only [hΔ₃, hAB₃]
    have hEq_nn : 0 ≤ E_q := by dsimp only [E_q]; positivity
    have hmsum :
        ‖∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)),
          (α m * (∑ n₁ ∈ Finset.Icc 1 N₁, ∑ n₂ ∈ Finset.Icc 1 N₂, ∑ n₃ ∈ Finset.Icc 1 N₃,
              trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) * trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) *
                apWeightC a (q * d) (m * n₁ * n₂ * n₃)) -
           α m * (((1 / ((q * d : ℕ) : ℝ) ^ 3 : ℝ) : ℂ) *
              ∑ h₁ ∈ nzIcc H₁, ∑ h₂ ∈ nzIcc H₂, ∑ h₃ ∈ nzIcc H₃,
                trapHat A₁ B₁ Δ₁ ((h₁ : ℝ) / ((q * d : ℕ) : ℝ)) *
                trapHat A₂ B₂ Δ₂ ((h₂ : ℝ) / ((q * d : ℕ) : ℝ)) *
                trapHat A₃ B₃ Δ₃ ((h₃ : ℝ) / ((q * d : ℕ) : ℝ)) *
                Fsum0 (q * d) (h₁ : ZMod (q * d)) (h₂ : ZMod (q * d)) (h₃ : ZMod (q * d))
                  ((a : ZMod (q * d)) * (m : ZMod (q * d))⁻¹)))‖ ≤
        B_α * (M_fin.card : ℝ) * E_q := by
      calc
        _ ≤ ∑ _m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)), B_α * E_q := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
          obtain ⟨hmM, hmqd⟩ := mem_filter.mp hm
          rw [← mul_sub, norm_mul]
          have hin := hinner a (q * d) N₁ N₂ N₃ H₁ H₂ H₃ m hqda hmqd hH₁ hH₂ hH₃
            A₁ B₁ Δ₁ A₂ B₂ Δ₂ A₃ B₃ Δ₃ hΔ₁ hA₁ hAB₁ hBN₁ hΔ₂ hA₂ hAB₂ hBN₂ hΔ₃ hA₃ hAB₃ hBN₃
          simp_rw [← Fsum0_eq] at hin
          refine mul_le_mul (hα m hmM) (hin.trans ?_) (norm_nonneg _) hBα
          dsimp only [E_q]
          have h1 : 2 * M_sh1 * (L₁ * (N₂ : ℝ) * L₃ / ((q * d : ℕ) : ℝ) ^ 2) * (H₁ : ℝ) * ((q * d).divisors.card : ℝ) ≤
              2 * M_sh * (L₁ * (N₂ : ℝ) * L₃ / ((q * d : ℕ) : ℝ) ^ 2) * (H₁ : ℝ) * ((q * d).divisors.card : ℝ) := by
            have hnn : 0 ≤ (L₁ * (N₂ : ℝ) * L₃ / ((q * d : ℕ) : ℝ) ^ 2) * (H₁ : ℝ) * ((q * d).divisors.card : ℝ) := by
              positivity
            have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1_le (by norm_num : (0 : ℝ) ≤ 2)) hnn
            simpa only [mul_assoc] using hle
          have h2 : 4 * M_sh1 ^ 2 * (L₁ * L₂ * L₃ / ((q * d : ℕ) : ℝ) ^ 3) * (H₁ : ℝ) * (H₃ : ℝ) * ((q * d).divisors.card : ℝ) ^ 2 ≤
              4 * M_sh ^ 2 * (L₁ * L₂ * L₃ / ((q * d : ℕ) : ℝ) ^ 3) * (H₁ : ℝ) * (H₃ : ℝ) * ((q * d).divisors.card : ℝ) ^ 2 := by
            have hnn : 0 ≤ (L₁ * L₂ * L₃ / ((q * d : ℕ) : ℝ) ^ 3) * (H₁ : ℝ) * (H₃ : ℝ) * ((q * d).divisors.card : ℝ) ^ 2 := by
              positivity
            have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1sq (by norm_num : (0 : ℝ) ≤ 4)) hnn
            simpa only [mul_assoc] using hle
          have h3 : 2 * M_sh1 * C_K * L₁ * (N₂ : ℝ) * (H₁ : ℝ) * (L₃ / Δ₃) * (((q * d : ℕ) : ℝ) / ((H₃ : ℝ) * Δ₃)) ^ K_deg ≤
              2 * M_sh * C_K * L₁ * (N₂ : ℝ) * (H₁ : ℝ) * (L₃ / Δ₃) * (((q * d : ℕ) : ℝ) / ((H₃ : ℝ) * Δ₃)) ^ K_deg := by
            have hnn : 0 ≤ C_K * L₁ * (N₂ : ℝ) * (H₁ : ℝ) * (L₃ / Δ₃) * (((q * d : ℕ) : ℝ) / ((H₃ : ℝ) * Δ₃)) ^ K_deg := by
              positivity
            have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1_le (by norm_num : (0 : ℝ) ≤ 2)) hnn
            simpa only [mul_assoc] using hle
          have h4 : 4 * M_sh1 ^ 2 * C_K * L₁ * L₃ * (H₁ : ℝ) * (H₃ : ℝ) * (L₂ / Δ₂) * (((q * d : ℕ) : ℝ) / ((H₂ : ℝ) * Δ₂)) ^ K_deg ≤
              4 * M_sh ^ 2 * C_K * L₁ * L₃ * (H₁ : ℝ) * (H₃ : ℝ) * (L₂ / Δ₂) * (((q * d : ℕ) : ℝ) / ((H₂ : ℝ) * Δ₂)) ^ K_deg := by
            have hnn : 0 ≤ C_K * L₁ * L₃ * (H₁ : ℝ) * (H₃ : ℝ) * (L₂ / Δ₂) * (((q * d : ℕ) : ℝ) / ((H₂ : ℝ) * Δ₂)) ^ K_deg := by
              positivity
            have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1sq (by norm_num : (0 : ℝ) ≤ 4)) hnn
            simpa only [mul_assoc] using hle
          exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl h1) h2) le_rfl) h3) h4
        _ = ((M_fin.filter (fun m => Nat.Coprime m (q * d))).card : ℝ) * (B_α * E_q) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (M_fin.card : ℝ) * (B_α * E_q) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le M_fin _) (mul_nonneg hBα hEq_nn)
        _ = B_α * (M_fin.card : ℝ) * E_q := by rw [← mul_assoc, mul_comm (M_fin.card : ℝ) B_α]
    calc
      ‖c q‖ * ‖∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (q * d)), _‖
        ≤ B_c * (B_α * (M_fin.card : ℝ) * E_q) := mul_le_mul (hc q hqI) hmsum (norm_nonneg _) hBc
      _ = B_c * B_α * (M_fin.card : ℝ) * E_q := by rw [← mul_assoc, ← mul_assoc]
  have hmain_bd : ‖MainTerm‖ ≤
      128 * (L₁ * L₂ * L₃ * (d : ℝ) ^ 4 / (Q₀ : ℝ) ^ 3) *
        K_abel R₁ H₁ * K_abel R₂ H₂ * K_abel R₃ H₃ * M_sup := by
    have h2 := hmain a d Q₀ Q₁ H₁ H₂ H₃ hd hda hQ₀ hQ hH₁ hH₂ hH₃
      A₁ B₁ Δ₁ A₂ B₂ Δ₂ A₃ B₃ Δ₃ hΔ₁ hA₁ hAB₁ hΔ₂ hA₂ hAB₂ hΔ₃ hA₃ hAB₃
      M_fin c α hM_sup hSup
    have hM2_le : M_sh2 ≤ M_sh := le_max_right _ _
    have hK_mono (R : ℝ) (H : ℕ) (hR : 0 ≤ R) :
        M_sh2 + M_sh2 * (R / (d : ℝ)) * ((H + 1 : ℕ) : ℝ) / (Q₀ : ℝ) +
          M_sh2 * (R / (d : ℝ)) ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2 ≤ K_abel R H := by
      dsimp only [K_abel]
      have h1 : 0 ≤ (R / (d : ℝ)) * ((H + 1 : ℕ) : ℝ) / (Q₀ : ℝ) := by positivity
      have h2 : 0 ≤ (R / (d : ℝ)) ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2 := by positivity
      have ha : M_sh2 * (R / (d : ℝ)) * ((H + 1 : ℕ) : ℝ) / (Q₀ : ℝ) ≤
          M_sh * (R / (d : ℝ)) * ((H + 1 : ℕ) : ℝ) / (Q₀ : ℝ) := by
        have := mul_le_mul_of_nonneg_right hM2_le h1; simpa only [mul_assoc, mul_div_assoc] using this
      have hb : M_sh2 * (R / (d : ℝ)) ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2 ≤
          M_sh * (R / (d : ℝ)) ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hM2_le h2; simpa only [mul_assoc, mul_div_assoc] using this
      exact add_le_add (add_le_add hM2_le ha) hb
    have hR1_nn : 0 ≤ R₁ := by dsimp only [R₁]; linarith only [hΔ₁, hA₁, hAB₁]
    have hR2_nn : 0 ≤ R₂ := by dsimp only [R₂]; linarith only [hΔ₂, hA₂, hAB₂]
    have hR3_nn : 0 ≤ R₃ := by dsimp only [R₃]; linarith only [hΔ₃, hA₃, hAB₃]
    have hL1_nn : 0 ≤ L₁ := by dsimp only [L₁]; linarith only [hΔ₁, hAB₁]
    have hL2_nn : 0 ≤ L₂ := by dsimp only [L₂]; linarith only [hΔ₂, hAB₂]
    have hL3_nn : 0 ≤ L₃ := by dsimp only [L₃]; linarith only [hΔ₃, hAB₃]
    refine h2.trans ?_
    have hpref_nn : 0 ≤ 128 * (L₁ * L₂ * L₃ * (d : ℝ) ^ 4 / (Q₀ : ℝ) ^ 3) := by positivity
    have hK_nn (R : ℝ) (H : ℕ) (hR : 0 ≤ R) : 0 ≤ K_abel R H := by dsimp only [K_abel]; positivity
    have hK2_nn (R : ℝ) (H : ℕ) (hR : 0 ≤ R) :
        0 ≤ M_sh2 + M_sh2 * (R / (d : ℝ)) * ((H + 1 : ℕ) : ℝ) / (Q₀ : ℝ) +
          M_sh2 * (R / (d : ℝ)) ^ 2 * (((H + 1 : ℕ) : ℝ) ^ 2) / (Q₀ : ℝ) ^ 2 := by positivity
    refine mul_le_mul_of_nonneg_right ?_ hM_sup
    refine mul_le_mul ?_ (hK_mono R₃ H₃ hR3_nn) (hK2_nn R₃ H₃ hR3_nn)
      (mul_nonneg (mul_nonneg hpref_nn (hK_nn R₁ H₁ hR1_nn)) (hK_nn R₂ H₂ hR2_nn))
    refine mul_le_mul ?_ (hK_mono R₂ H₂ hR2_nn) (hK2_nn R₂ H₂ hR2_nn)
      (mul_nonneg hpref_nn (hK_nn R₁ H₁ hR1_nn))
    exact mul_le_mul_of_nonneg_left (hK_mono R₁ H₁ hR1_nn) hpref_nn
  have htri : ‖smoothTripleSum a d Q₀ Q₁ N₁ N₂ N₃ A₁ B₁ Δ₁ A₂ B₂ Δ₂ A₃ B₃ Δ₃ M_fin c α‖ ≤
      ‖smoothTripleSum a d Q₀ Q₁ N₁ N₂ N₃ A₁ B₁ Δ₁ A₂ B₂ Δ₂ A₃ B₃ Δ₃ M_fin c α - MainTerm‖ + ‖MainTerm‖ := by
    have h : ∀ u v : ℂ, ‖u‖ ≤ ‖u - v‖ + ‖v‖ := fun u v => by
      have := norm_add_le (u - v) v; rwa [sub_add_cancel] at this
    exact h _ _
  exact htri.trans (add_le_add herr_bd hmain_bd)




def FsumBoxSqfree (a : ℤ) (d Q₀ Q' H₁ H₂ H₃ : ℕ) (σ₁ σ₂ σ₃ : ℤ)
    (b₁ b₂ b₃ : ZMod d) (M_fin : Finset ℕ) (c α : ℕ → ℂ) : ℂ :=
  ∑ q ∈ (Finset.Icc Q₀ Q').filter (fun q => Squarefree q ∧ Nat.Coprime q (a.natAbs * d)), c q *
    ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m q), α m *
      ∑ k₁ ∈ (Finset.Icc 1 H₁).filter (fun k : ℕ => ((σ₁ * (k : ℤ) : ℤ) : ZMod d) = b₁),
        ∑ k₂ ∈ (Finset.Icc 1 H₂).filter (fun k : ℕ => ((σ₂ * (k : ℤ) : ℤ) : ZMod d) = b₂),
          ∑ k₃ ∈ (Finset.Icc 1 H₃).filter (fun k : ℕ => ((σ₃ * (k : ℤ) : ℤ) : ZMod d) = b₃),
            Fsum0 q ((σ₁ * (k₁ : ℤ) : ℤ) : ZMod q) ((σ₂ * (k₂ : ℤ) : ℤ) : ZMod q)
                 ((σ₃ * (k₃ : ℤ) : ℤ) : ZMod q)
                 ((a : ZMod q) * ((m : ZMod q) * (d : ZMod q) ^ 3)⁻¹)

lemma FsumBox_eq_FsumBoxSqfree {a : ℤ} {d Q₀ Q' H₁ H₂ H₃ : ℕ} {σ₁ σ₂ σ₃ : ℤ}
    {b₁ b₂ b₃ : ZMod d} {M_fin : Finset ℕ} {c α : ℕ → ℂ}
    (hsq_supp : ∀ q, c q ≠ 0 → Squarefree q) :
    FsumBox a d Q₀ Q' H₁ H₂ H₃ σ₁ σ₂ σ₃ b₁ b₂ b₃ M_fin c α =
    FsumBoxSqfree a d Q₀ Q' H₁ H₂ H₃ σ₁ σ₂ σ₃ b₁ b₂ b₃ M_fin c α := by
  unfold FsumBox FsumBoxSqfree
  have hfilt : (Finset.Icc Q₀ Q').filter (fun q => Squarefree q ∧ Nat.Coprime q (a.natAbs * d)) =
      ((Finset.Icc Q₀ Q').filter (fun q => Nat.Coprime q (a.natAbs * d))).filter Squarefree := by
    ext q; simp only [mem_filter]; tauto
  conv_rhs => rw [hfilt, sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases hsq : Squarefree q
  · simp only [eq_true hsq, ↓reduceIte]
  · have hc0 : c q = 0 := by by_contra hne; exact hsq (hsq_supp q hne)
    simp only [eq_false hsq, hc0, zero_mul, ↓reduceIte]


def K2Sum (a : ℤ) (d Q₀ Q' H₁ H₂ H₃ d₀ d₁ e₁ e₂ e₃ : ℕ)
    (σ₁ σ₂ σ₃ : ℤ) (b₁' b₂' b₃' : ZMod d) (M_fin : Finset ℕ) (c α : ℕ → ℂ) : ℂ :=
  ∑ q'' ∈ (Finset.Icc ((Q₀ + d₀ * d₁ - 1) / (d₀ * d₁)) (Q' / (d₀ * d₁))).filter
      (fun q'' => Squarefree q'' ∧ Nat.Coprime q'' (a.natAbs * d * (d₀ * d₁))),
    ((((d₀ * d₁ * q'' : ℕ) : ℝ) / (Q' : ℝ) : ℝ) : ℂ) * c (d₀ * d₁ * q'') *
      ∑ m ∈ M_fin.filter (fun m => Nat.Coprime m (d₀ * d₁ * q'')), α m *
        ∑ k₁'' ∈ (Finset.Icc 1 (H₁ / (d₀ * e₁))).filter
            (fun k : ℕ => (k : ZMod d) = b₁' ∧ Nat.Coprime k (q'' * (d₁ / e₁))),
          ∑ k₂'' ∈ (Finset.Icc 1 (H₂ / (d₀ * e₂))).filter
              (fun k : ℕ => (k : ZMod d) = b₂' ∧ Nat.Coprime k (q'' * (d₁ / e₂))),
            ∑ k₃'' ∈ (Finset.Icc 1 (H₃ / (d₀ * e₃))).filter
                (fun k : ℕ => (k : ZMod d) = b₃' ∧ Nat.Coprime k (q'' * (d₁ / e₃))),
              Kl30 q'' (((σ₁ * σ₂ * σ₃ * a * ((e₁ * e₂ * e₃ : ℕ) : ℤ)) : ZMod q'') *
                   ((k₁'' * k₂'' * k₃'' : ℕ) : ZMod q'') *
                   ((m : ZMod q'') * ((d * d₁ : ℕ) : ZMod q'') ^ 3)⁻¹)

lemma h5TripleDivisorCompletion_Fsum_sqfree_decompose {a : ℤ} {d d₀ d₁ e₁ e₂ e₃ q'' m k₁'' k₂'' k₃'' : ℕ}
    [NeZero d₀] [NeZero d₁] [NeZero q''] [NeZero (d₀ * d₁ * q'')]
    (hsq_01 : Squarefree (d₀ * d₁)) (_hsq_q'' : Squarefree q'')
    (hcop_01_q'' : Nat.Coprime (d₀ * d₁) q'')
    (hcop_q_ad : Nat.Coprime (d₀ * d₁ * q'') (a.natAbs * d))
    (hcop_mq : Nat.Coprime m (d₀ * d₁ * q''))
    (he₁ : e₁ ∣ d₁) (he₂ : e₂ ∣ d₁) (he₃ : e₃ ∣ d₁) (hd₁_dvd : d₁ ∣ e₁ * e₂ * e₃)
    (hk₁_cop : Nat.Coprime k₁'' (q'' * (d₁ / e₁)))
    (hk₂_cop : Nat.Coprime k₂'' (q'' * (d₁ / e₂)))
    (hk₃_cop : Nat.Coprime k₃'' (q'' * (d₁ / e₃)))
    {σ₁ σ₂ σ₃ : ℤ} (hσ₁ : σ₁ = -1 ∨ σ₁ = 1) (hσ₂ : σ₂ = -1 ∨ σ₂ = 1) (hσ₃ : σ₃ = -1 ∨ σ₃ = 1) :
    Fsum ((σ₁ * ((d₀ * e₁ * k₁'' : ℕ) : ℤ) : ℤ) : ZMod (d₀ * d₁ * q''))
         ((σ₂ * ((d₀ * e₂ * k₂'' : ℕ) : ℤ) : ℤ) : ZMod (d₀ * d₁ * q''))
         ((σ₃ * ((d₀ * e₃ * k₃'' : ℕ) : ℤ) : ℤ) : ZMod (d₀ * d₁ * q''))
         ((a : ZMod (d₀ * d₁ * q'')) * ((m : ZMod (d₀ * d₁ * q'')) * (d : ZMod (d₀ * d₁ * q'')) ^ 3)⁻¹) =
    (d₀.totient : ℂ) ^ 2 * Hsqfree e₁ e₂ e₃ d₁ * (q'' : ℂ) *
      Kl3 (((σ₁ * σ₂ * σ₃ * a * ((e₁ * e₂ * e₃ : ℕ) : ℤ)) : ZMod q'') *
           ((k₁'' * k₂'' * k₃'' : ℕ) : ZMod q'') *
           ((m : ZMod q'') * ((d * d₁ : ℕ) : ZMod q'') ^ 3)⁻¹) := by
  have hcop_01 : Nat.Coprime d₀ d₁ := (Nat.squarefree_mul_iff.mp hsq_01).1
  have hsq_1 : Squarefree d₁ := hsq_01.of_mul_right
  have hcop_0_1q : Nat.Coprime d₀ (d₁ * q'') := hcop_01.mul_right (hcop_01_q''.coprime_dvd_left (dvd_mul_right d₀ d₁))
  have hcop_1_q : Nat.Coprime d₁ q'' := hcop_01_q''.coprime_dvd_left (dvd_mul_left d₁ d₀)
  have : NeZero (d₁ * q'') := ⟨Nat.mul_ne_zero (NeZero.ne d₁) (NeZero.ne q'')⟩
  have hassoc_q : d₀ * d₁ * q'' = d₀ * (d₁ * q'') := Nat.mul_assoc d₀ d₁ q''

  have hcop_a_q : Nat.Coprime a.natAbs (d₀ * d₁ * q'') :=
    (hcop_q_ad.coprime_dvd_right (dvd_mul_right a.natAbs d)).symm
  have hcop_d_q : Nat.Coprime d (d₀ * d₁ * q'') :=
    (hcop_q_ad.coprime_dvd_right (dvd_mul_left d a.natAbs)).symm
  have hcop_md3_q : Nat.Coprime (m * d ^ 3) (d₀ * d₁ * q'') := hcop_mq.mul_left (hcop_d_q.pow_left 3)
  have hA_unit : IsUnit ((a : ZMod (d₀ * d₁ * q'')) *
      ((m : ZMod (d₀ * d₁ * q'')) * (d : ZMod (d₀ * d₁ * q'')) ^ 3)⁻¹) := by
    have h1 : IsUnit (a : ZMod (d₀ * d₁ * q'')) := h5TripleDivisorCompletion_isUnit_intCast_of_coprime' hcop_a_q
    have h2 : IsUnit ((m : ZMod (d₀ * d₁ * q'')) * (d : ZMod (d₀ * d₁ * q'')) ^ 3) := by
      have := (ZMod.isUnit_iff_coprime (m * d ^ 3) (d₀ * d₁ * q'')).mpr hcop_md3_q
      simpa only [Nat.cast_mul, Nat.cast_pow] using this
    obtain ⟨u, hu⟩ := h2
    rw [← hu, ZMod.inv_coe_unit]
    exact h1.mul u⁻¹.isUnit

  have hstep1 :
      Fsum ((σ₁ * ((d₀ * e₁ * k₁'' : ℕ) : ℤ) : ℤ) : ZMod (d₀ * d₁ * q''))
           ((σ₂ * ((d₀ * e₂ * k₂'' : ℕ) : ℤ) : ℤ) : ZMod (d₀ * d₁ * q''))
           ((σ₃ * ((d₀ * e₃ * k₃'' : ℕ) : ℤ) : ℤ) : ZMod (d₀ * d₁ * q''))
           ((a : ZMod (d₀ * d₁ * q'')) * ((m : ZMod (d₀ * d₁ * q'')) * (d : ZMod (d₀ * d₁ * q'')) ^ 3)⁻¹) =
      (d₀.totient : ℂ) ^ 2 *
        Fsum ((σ₁ * ((e₁ * k₁'' : ℕ) : ℤ) : ℤ) : ZMod (d₁ * q''))
             ((σ₂ * ((e₂ * k₂'' : ℕ) : ℤ) : ℤ) : ZMod (d₁ * q''))
             ((σ₃ * ((e₃ * k₃'' : ℕ) : ℤ) : ℤ) : ZMod (d₁ * q''))
             ((a : ZMod (d₁ * q'')) * ((m : ZMod (d₁ * q'')) * (d : ZMod (d₁ * q'')) ^ 3)⁻¹) := by
    have hrew : ∀ (n : ℕ) (hn : d₀ * d₁ * q'' = n) [NeZero n],
        Fsum ((σ₁ * ((d₀ * e₁ * k₁'' : ℕ) : ℤ) : ℤ) : ZMod (d₀ * d₁ * q''))
             ((σ₂ * ((d₀ * e₂ * k₂'' : ℕ) : ℤ) : ℤ) : ZMod (d₀ * d₁ * q''))
             ((σ₃ * ((d₀ * e₃ * k₃'' : ℕ) : ℤ) : ℤ) : ZMod (d₀ * d₁ * q''))
             ((a : ZMod (d₀ * d₁ * q'')) * ((m : ZMod (d₀ * d₁ * q'')) * (d : ZMod (d₀ * d₁ * q'')) ^ 3)⁻¹) =
        Fsum ((σ₁ * ((d₀ * e₁ * k₁'' : ℕ) : ℤ) : ℤ) : ZMod n)
             ((σ₂ * ((d₀ * e₂ * k₂'' : ℕ) : ℤ) : ℤ) : ZMod n)
             ((σ₃ * ((d₀ * e₃ * k₃'' : ℕ) : ℤ) : ℤ) : ZMod n)
             ((a : ZMod n) * ((m : ZMod n) * (d : ZMod n) ^ 3)⁻¹) := by
      intro n hn _; subst hn; rfl
    rw [hrew (d₀ * (d₁ * q'')) hassoc_q]
    have hpull_d0 (σ : ℤ) (e k : ℕ) :
        ((σ * ((d₀ * e * k : ℕ) : ℤ) : ℤ) : ZMod (d₀ * (d₁ * q''))) =
        (d₀ : ZMod (d₀ * (d₁ * q''))) * ((σ * ((e * k : ℕ) : ℤ) : ℤ) : ZMod (d₀ * (d₁ * q''))) := by
      push_cast; ring
    rw [hpull_d0 σ₁ e₁ k₁'', hpull_d0 σ₂ e₂ k₂'', hpull_d0 σ₃ e₃ k₃'']
    have hA_unit' : IsUnit ((a : ZMod (d₀ * (d₁ * q''))) *
        ((m : ZMod (d₀ * (d₁ * q''))) * (d : ZMod (d₀ * (d₁ * q''))) ^ 3)⁻¹) := by
      rw [← hassoc_q]; exact hA_unit
    rw [Fsum_mul_factor_coprime hcop_0_1q _ _ _ _ hA_unit']
    congr 1
    simp only [map_intCast, map_mul]
    have hcast_inv : ZMod.castHom (dvd_mul_left (d₁ * q'') d₀) (ZMod (d₁ * q''))
        (((m : ZMod (d₀ * (d₁ * q''))) * (d : ZMod (d₀ * (d₁ * q''))) ^ 3)⁻¹) =
        ((m : ZMod (d₁ * q'')) * (d : ZMod (d₁ * q'')) ^ 3)⁻¹ := by
      have hc := zmod_inv_castHom (dvd_mul_left (d₁ * q'') d₀) (hassoc_q ▸ hcop_md3_q)
      simpa only [Nat.cast_mul, Nat.cast_pow] using hc
    rw [hcast_inv]

  rw [hstep1, Fsum_crt hcop_1_q]
  simp only [map_intCast, map_mul]
  have hcop_md3_1q : Nat.Coprime (m * d ^ 3) (d₁ * q'') :=
    (hassoc_q ▸ hcop_md3_q).coprime_dvd_right (dvd_mul_left (d₁ * q'') d₀)
  have hinv_d1 : ZMod.castHom (dvd_mul_right d₁ q'') (ZMod d₁)
      (((m : ZMod (d₁ * q'')) * (d : ZMod (d₁ * q'')) ^ 3)⁻¹) =
      ((m : ZMod d₁) * (d : ZMod d₁) ^ 3)⁻¹ := by
    have hc := zmod_inv_castHom (dvd_mul_right d₁ q'') hcop_md3_1q
    simpa only [Nat.cast_mul, Nat.cast_pow] using hc
  have hinv_q'' : ZMod.castHom (dvd_mul_left q'' d₁) (ZMod q'')
      (((m : ZMod (d₁ * q'')) * (d : ZMod (d₁ * q'')) ^ 3)⁻¹) =
      ((m : ZMod q'') * (d : ZMod q'') ^ 3)⁻¹ := by
    have hc := zmod_inv_castHom (dvd_mul_left q'' d₁) hcop_md3_1q
    simpa only [Nat.cast_mul, Nat.cast_pow] using hc
  rw [hinv_d1, hinv_q'']

  have hmod_d1 :
      Fsum ((σ₁ * ((e₁ * k₁'' : ℕ) : ℤ) : ℤ) : ZMod d₁)
           ((σ₂ * ((e₂ * k₂'' : ℕ) : ℤ) : ℤ) : ZMod d₁)
           ((σ₃ * ((e₃ * k₃'' : ℕ) : ℤ) : ℤ) : ZMod d₁)
           ((a : ZMod d₁) * ((m : ZMod d₁) * (d : ZMod d₁) ^ 3)⁻¹ *
             ((invModL hcop_1_q : (ZMod d₁)ˣ) : ZMod d₁) ^ 3) =
      Hsqfree e₁ e₂ e₃ d₁ := by
    let A₁ : ZMod d₁ := (a : ZMod d₁) * ((m : ZMod d₁) * (d : ZMod d₁) ^ 3)⁻¹ *
      ((invModL hcop_1_q : (ZMod d₁)ˣ) : ZMod d₁) ^ 3
    have hA1_u : IsUnit A₁ := by
      have ha1 : IsUnit (a : ZMod d₁) := h5TripleDivisorCompletion_isUnit_intCast_of_coprime'
        (hcop_a_q.coprime_dvd_right ((dvd_mul_left d₁ d₀).trans (dvd_mul_right _ q'')))
      have hmd1 : IsUnit ((m : ZMod d₁) * (d : ZMod d₁) ^ 3) := by
        have := (ZMod.isUnit_iff_coprime (m * d ^ 3) d₁).mpr
          (hcop_md3_1q.coprime_dvd_right (dvd_mul_right d₁ q''))
        simpa only [Nat.cast_mul, Nat.cast_pow] using this
      obtain ⟨u, hu⟩ := hmd1
      dsimp only [A₁]; rw [← hu, ZMod.inv_coe_unit]
      exact (ha1.mul u⁻¹.isUnit).mul ((invModL hcop_1_q).isUnit.pow 3)
    let a1Z : ℤ := (A₁.val : ℕ)
    have ha1Z_eq : (a1Z : ZMod d₁) = A₁ := by simp [a1Z]
    have ha1Z_cop : Nat.Coprime a1Z.natAbs d₁ := by
      have : IsUnit (a1Z.natAbs : ZMod d₁) := by
        change IsUnit (((A₁.val : ℕ) : ℤ).natAbs : ZMod d₁)
        rw [Int.natAbs_natCast, ZMod.natCast_zmod_val]
        exact hA1_u
      exact (ZMod.isUnit_iff_coprime _ _).mp this
    have hdiv_prod : (d₁ : ℤ) ∣
        (σ₁ * ((e₁ * k₁'' : ℕ) : ℤ)) * (σ₂ * ((e₂ * k₂'' : ℕ) : ℤ)) * (σ₃ * ((e₃ * k₃'' : ℕ) : ℤ)) := by
      have hnat : d₁ ∣ (e₁ * k₁'') * (e₂ * k₂'') * (e₃ * k₃'') := by
        have h1 : e₁ * e₂ * e₃ ∣ (e₁ * k₁'') * (e₂ * k₂'') * (e₃ * k₃'') :=
          ⟨k₁'' * k₂'' * k₃'', by ring⟩
        exact hd₁_dvd.trans h1
      have h2 : (d₁ : ℤ) ∣ (((e₁ * k₁'') * (e₂ * k₂'') * (e₃ * k₃'') : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr hnat
      have h3 : (σ₁ * ((e₁ * k₁'' : ℕ) : ℤ)) * (σ₂ * ((e₂ * k₂'' : ℕ) : ℤ)) * (σ₃ * ((e₃ * k₃'' : ℕ) : ℤ)) =
          (σ₁ * σ₂ * σ₃) * (((e₁ * k₁'') * (e₂ * k₂'') * (e₃ * k₃'') : ℕ) : ℤ) := by push_cast; ring
      rw [h3]; exact h2.mul_left _
    have hgcd_e (σ : ℤ) (hσ : σ = -1 ∨ σ = 1) (e k : ℕ) (he : e ∣ d₁) (hk : Nat.Coprime k (d₁ / e)) :
        Int.gcd (σ * ((e * k : ℕ) : ℤ)) d₁ = e := by
      have habs : (σ * ((e * k : ℕ) : ℤ)).natAbs = e * k := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        rcases hσ with rfl | rfl <;> simp
      change Nat.gcd (σ * ((e * k : ℕ) : ℤ)).natAbs d₁ = e
      rw [habs]
      conv_lhs => rw [← Nat.mul_div_cancel' he]
      rw [Nat.gcd_mul_left, hk.gcd_eq_one, mul_one]
    have h1 := Fsum_sqfree_eq_Hsqfree hsq_1 (σ₁ * ((e₁ * k₁'' : ℕ) : ℤ))
      (σ₂ * ((e₂ * k₂'' : ℕ) : ℤ)) (σ₃ * ((e₃ * k₃'' : ℕ) : ℤ)) a1Z ha1Z_cop hdiv_prod
    rw [ha1Z_eq] at h1
    rw [h1, hgcd_e σ₁ hσ₁ e₁ k₁'' he₁ (hk₁_cop.coprime_dvd_right (dvd_mul_left (d₁ / e₁) q'')),
      hgcd_e σ₂ hσ₂ e₂ k₂'' he₂ (hk₂_cop.coprime_dvd_right (dvd_mul_left (d₁ / e₂) q'')),
      hgcd_e σ₃ hσ₃ e₃ k₃'' he₃ (hk₃_cop.coprime_dvd_right (dvd_mul_left (d₁ / e₃) q''))]

  have hmod_q'' :
      Fsum ((σ₁ * ((e₁ * k₁'' : ℕ) : ℤ) : ℤ) : ZMod q'')
           ((σ₂ * ((e₂ * k₂'' : ℕ) : ℤ) : ℤ) : ZMod q'')
           ((σ₃ * ((e₃ * k₃'' : ℕ) : ℤ) : ℤ) : ZMod q'')
           ((a : ZMod q'') * ((m : ZMod q'') * (d : ZMod q'') ^ 3)⁻¹ *
             ((invModR hcop_1_q : (ZMod q'')ˣ) : ZMod q'') ^ 3) =
      (q'' : ℂ) *
        Kl3 (((σ₁ * σ₂ * σ₃ * a * ((e₁ * e₂ * e₃ : ℕ) : ℤ)) : ZMod q'') *
             ((k₁'' * k₂'' * k₃'' : ℕ) : ZMod q'') *
             ((m : ZMod q'') * ((d * d₁ : ℕ) : ZMod q'') ^ 3)⁻¹) := by
    have hσ_u (σ : ℤ) (hσ : σ = -1 ∨ σ = 1) : IsUnit (σ : ZMod q'') := by
      rcases hσ with rfl | rfl
      · simp only [Int.cast_neg, Int.cast_one]; exact isUnit_one.neg
      · simp only [Int.cast_one]; exact isUnit_one
    have hcop_ek (e k : ℕ) (he : e ∣ d₁) (hk : Nat.Coprime k (q'' * (d₁ / e))) :
        IsUnit (((e * k : ℕ) : ℤ) : ZMod q'') := by
      rw [Int.cast_natCast]
      exact (ZMod.isUnit_iff_coprime (e * k) q'').mpr
        ((hcop_1_q.coprime_dvd_left he).mul_left (hk.coprime_dvd_right (dvd_mul_right q'' _)))
    have hu1 : IsUnit ((σ₁ * ((e₁ * k₁'' : ℕ) : ℤ) : ℤ) : ZMod q'') := by
      rw [Int.cast_mul]; exact (hσ_u σ₁ hσ₁).mul (hcop_ek e₁ k₁'' he₁ hk₁_cop)
    have hu2 : IsUnit ((σ₂ * ((e₂ * k₂'' : ℕ) : ℤ) : ℤ) : ZMod q'') := by
      rw [Int.cast_mul]; exact (hσ_u σ₂ hσ₂).mul (hcop_ek e₂ k₂'' he₂ hk₂_cop)
    have hu3 : IsUnit ((σ₃ * ((e₃ * k₃'' : ℕ) : ℤ) : ℤ) : ZMod q'') := by
      rw [Int.cast_mul]; exact (hσ_u σ₃ hσ₃).mul (hcop_ek e₃ k₃'' he₃ hk₃_cop)
    have haq : IsUnit (a : ZMod q'') := h5TripleDivisorCompletion_isUnit_intCast_of_coprime'
      (hcop_a_q.coprime_dvd_right (dvd_mul_left q'' (d₀ * d₁)))
    have hmd_cop : Nat.Coprime (m * d ^ 3) q'' := hcop_md3_1q.coprime_dvd_right (dvd_mul_left q'' d₁)
    have hmd_u : IsUnit ((m : ZMod q'') * (d : ZMod q'') ^ 3) := by
      have := (ZMod.isUnit_iff_coprime (m * d ^ 3) q'').mpr hmd_cop
      simpa only [Nat.cast_mul, Nat.cast_pow] using this
    have hAq : IsUnit ((a : ZMod q'') * ((m : ZMod q'') * (d : ZMod q'') ^ 3)⁻¹ *
        ((invModR hcop_1_q : (ZMod q'')ˣ) : ZMod q'') ^ 3) := by
      obtain ⟨u, hu⟩ := hmd_u
      rw [← hu, ZMod.inv_coe_unit]
      exact (haq.mul u⁻¹.isUnit).mul ((invModR hcop_1_q).isUnit.pow 3)
    rw [Fsum_units_eq_Kl3 hAq hu1 hu2 hu3, invModR_eq_inv hcop_1_q]
    congr 2
    have hinv_comb : ((m : ZMod q'') * (d : ZMod q'') ^ 3)⁻¹ * (d₁ : ZMod q'')⁻¹ ^ 3 =
        ((m : ZMod q'') * ((d * d₁ : ℕ) : ZMod q'') ^ 3)⁻¹ := by
      have hd1_3 : Nat.Coprime (d₁ ^ 3) q'' := hcop_1_q.pow_left 3
      rw [← zmod_pow_inv_of_coprime hcop_1_q 3, ← Nat.cast_pow,
        ← Nat.cast_pow, ← Nat.cast_mul, ← zmod_mul_inv_of_coprime hmd_cop hd1_3]
      push_cast; congr 1; ring
    calc
      (a : ZMod q'') * ((m : ZMod q'') * (d : ZMod q'') ^ 3)⁻¹ * (d₁ : ZMod q'')⁻¹ ^ 3 *
          ((σ₁ * ((e₁ * k₁'' : ℕ) : ℤ) : ℤ) : ZMod q'') *
          ((σ₂ * ((e₂ * k₂'' : ℕ) : ℤ) : ℤ) : ZMod q'') *
          ((σ₃ * ((e₃ * k₃'' : ℕ) : ℤ) : ℤ) : ZMod q'')
        = ((a : ZMod q'') * ((σ₁ * ((e₁ * k₁'' : ℕ) : ℤ) : ℤ) : ZMod q'') *
            ((σ₂ * ((e₂ * k₂'' : ℕ) : ℤ) : ℤ) : ZMod q'') *
            ((σ₃ * ((e₃ * k₃'' : ℕ) : ℤ) : ℤ) : ZMod q'')) *
            (((m : ZMod q'') * (d : ZMod q'') ^ 3)⁻¹ * (d₁ : ZMod q'')⁻¹ ^ 3) := by ring
      _ = _ := by rw [hinv_comb]; push_cast; ring
  rw [hmod_d1, hmod_q'']; ring




end
end Conjectures.Goldbach.Maynard11over21.TripleDivisor
