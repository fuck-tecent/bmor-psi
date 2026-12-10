import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.B.Expand

/-!
# Exact multiplicative character expansion of `Phi N q j (x₁ - y₁)` for size-x shifts

For `Q = |N| * q`, expands the arithmetic kernel
`Phi N q j (x₁ - y₁) = 1_{N | x₁ - y₁} e(j ((x₁ - y₁)/N) / q)`
for `(x₁, Q) = (y₁, Q) = 1` as
  `∑ ψ ∈ kerChars N q, ∑ χ : DirichletCharacter ℂ Q, phiCoeff N q j χ (χ * ψ) * χ x₁ * star ((χ * ψ) y₁)`
where `(kerChars N q).card <= q` and `‖phiCoeff N q j χ₁ χ₂‖ <= q / Q.totient`.
-/

noncomputable section

open scoped BigOperators
open Finset Complex

namespace KcShift148.Major

open KcShiftTII KcShiftTII.HB
open Classical

/-- Modulus `Q = |N| * q`. -/
abbrev Qmod (N : ℤ) (q : ℕ) : ℕ := N.natAbs * q

lemma Qmod_pos {N : ℤ} (hN : N ≠ 0) {q : ℕ} (hq : 0 < q) : 0 < Qmod N q :=
  Nat.mul_pos (Int.natAbs_pos.mpr hN) hq

/-- Kernel of `unitsMap : (ZMod (|N|*q))ˣ →* (ZMod q)ˣ`. -/
def kerUnits (N : ℤ) (q : ℕ) : Subgroup (ZMod (Qmod N q))ˣ :=
  (ZMod.unitsMap (dvd_mul_left q N.natAbs)).ker

/-- Characters `mod Q` that are trivial on `kerUnits N q`. -/
def kerChars (N : ℤ) (q : ℕ) : Finset (DirichletCharacter ℂ (Qmod N q)) :=
  Finset.univ.filter fun ψ => ∀ c ∈ kerUnits N q, ψ (c : ZMod (Qmod N q)) = 1

lemma mem_kerChars {N : ℤ} {q : ℕ} {ψ : DirichletCharacter ℂ (Qmod N q)} :
    ψ ∈ kerChars N q ↔ ∀ c ∈ kerUnits N q, ψ (c : ZMod (Qmod N q)) = 1 := by
  unfold kerChars; simp

/-- Helper: on a unit `c : (ZMod Q)ˣ`, `χ ((c : ZMod Q)⁻¹) = χ⁻¹ (c : ZMod Q)`. -/
lemma char_inv_unit {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q) (c : (ZMod Q)ˣ) :
    χ ((c : ZMod Q)⁻¹) = χ⁻¹ (c : ZMod Q) := by
  have h1 : (c : ZMod Q) * (c : ZMod Q)⁻¹ = 1 := ZMod.mul_inv_of_unit _ c.isUnit
  have hmul1 : χ (c : ZMod Q) * χ ((c : ZMod Q)⁻¹) = 1 := by
    rw [← map_mul, h1, map_one]
  have hmul2 : χ (c : ZMod Q) * χ⁻¹ (c : ZMod Q) = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply c.isUnit]
  have hne : χ (c : ZMod Q) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul1; exact zero_ne_one hmul1
  exact mul_left_cancel₀ hne (hmul1.trans hmul2.symm)

lemma sum_kerUnits_char {N : ℤ} {q : ℕ} [NeZero (Qmod N q)]
    (ψ : DirichletCharacter ℂ (Qmod N q)) :
    (∑ c : kerUnits N q, ψ ((c : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q))) =
      if ψ ∈ kerChars N q then (Fintype.card (kerUnits N q) : ℂ) else 0 := by
  by_cases hψ : ψ ∈ kerChars N q
  · simp only [hψ, ↓reduceIte]
    have h1 : ∀ c : kerUnits N q, ψ ((c : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)) = 1 :=
      fun c => mem_kerChars.mp hψ c.1 c.2
    simp [h1]
  · simp only [hψ, ↓reduceIte]
    have hex : ∃ c₀ : kerUnits N q, ψ ((c₀ : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)) ≠ 1 := by
      rw [mem_kerChars] at hψ
      push Not at hψ
      obtain ⟨c₀, hc₀, hne⟩ := hψ
      exact ⟨⟨c₀, hc₀⟩, hne⟩
    obtain ⟨c₀, hc₀ne⟩ := hex
    set S : ℂ := ∑ c : kerUnits N q, ψ ((c : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q))
    have hshift : ψ ((c₀ : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)) * S = S := by
      dsimp [S]
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft c₀) _ _ fun c => ?_
      change ψ ((c₀ : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)) *
          ψ ((c : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)) =
        ψ (((c₀ * c : kerUnits N q) : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q))
      simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
    have hmul : (ψ ((c₀ : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)) - 1) * S = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hc₀ne)

lemma card_kerChars_le {N : ℤ} (hN : N ≠ 0) {q : ℕ} (hq : 0 < q) [NeZero (Qmod N q)] [NeZero q] :
    (kerChars N q).card ≤ q := by
  have hsum : (kerChars N q).card * Fintype.card (kerUnits N q) = (Qmod N q).totient := by
    have hC : ((kerChars N q).card : ℂ) * (Fintype.card (kerUnits N q) : ℂ) =
        ((Qmod N q).totient : ℂ) := by
      calc ((kerChars N q).card : ℂ) * (Fintype.card (kerUnits N q) : ℂ)
          = ∑ ψ : DirichletCharacter ℂ (Qmod N q),
              if ψ ∈ kerChars N q then (Fintype.card (kerUnits N q) : ℂ) else 0 := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            have hfilt : Finset.univ.filter (fun ψ => ψ ∈ kerChars N q) = kerChars N q := by
              ext ψ; simp
            rw [hfilt]
        _ = ∑ ψ : DirichletCharacter ℂ (Qmod N q),
              ∑ c : kerUnits N q, ψ ((c : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)) := by
            refine Finset.sum_congr rfl fun ψ _ => (sum_kerUnits_char ψ).symm
        _ = ∑ c : kerUnits N q,
              ∑ ψ : DirichletCharacter ℂ (Qmod N q),
                ψ ((c : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)) := Finset.sum_comm
        _ = ∑ c : kerUnits N q,
              if ((c : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)) = 1 then ((Qmod N q).totient : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            have h1 := DirichletCharacter.sum_char_inv_mul_char_eq (n := Qmod N q) ℂ
              isUnit_one ((c : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q))
            have hinv1 : (1 : ZMod (Qmod N q))⁻¹ = 1 := by
              simp
            simp only [hinv1, map_one, one_mul] at h1
            rw [h1]
            by_cases hc1 : ((c : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)) = 1
            · simp [hc1]
            · simp [hc1, Ne.symm hc1]
        _ = ((Qmod N q).totient : ℂ) := by
            rw [Finset.sum_eq_single (1 : kerUnits N q)]
            · simp
            · intro c _ hcne
              have hne1 : ((c : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)) ≠ 1 := by
                intro h1
                apply hcne
                ext
                simpa using h1
              simp [hne1]
            · intro h; exact absurd (Finset.mem_univ _) h
    exact_mod_cast hC
  have hKpos : 0 < Fintype.card (kerUnits N q) := Fintype.card_pos_iff.mpr ⟨1⟩
  have hlag : Fintype.card (kerUnits N q) * (kerUnits N q).index = (Qmod N q).totient := by
    have h1 := Subgroup.card_mul_index (kerUnits N q)
    simpa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using h1
  have hcard_eq : (kerChars N q).card = (kerUnits N q).index := by
    have : (kerChars N q).card * Fintype.card (kerUnits N q) =
        (kerUnits N q).index * Fintype.card (kerUnits N q) := by
      rw [hsum, mul_comm, hlag]
    exact Nat.eq_of_mul_eq_mul_right hKpos this
  have hind_le : (kerUnits N q).index ≤ q.totient := by
    have heq := QuotientGroup.quotientKerEquivRange (ZMod.unitsMap (dvd_mul_left q N.natAbs))
    have h1 : (kerUnits N q).index = Fintype.card ((ZMod (Qmod N q))ˣ ⧸ kerUnits N q) := by
      rw [Subgroup.index, Nat.card_eq_fintype_card]
    have h2 : Fintype.card ((ZMod (Qmod N q))ˣ ⧸ kerUnits N q) =
        Fintype.card (ZMod.unitsMap (dvd_mul_left q N.natAbs)).range :=
      Fintype.card_congr heq.toEquiv
    have h3 : Fintype.card (ZMod.unitsMap (dvd_mul_left q N.natAbs)).range ≤
        Fintype.card (ZMod q)ˣ :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    rw [h1, h2]
    simpa [ZMod.card_units_eq_totient] using h3
  exact (hcard_eq ▸ hind_le).trans (Nat.totient_le q)

/-- Invariance of `Phi N q j` under scaling by `c ∈ kerUnits N q`. -/
lemma Phi_mul_kerUnits {N : ℤ} (hN : N ≠ 0) {q : ℕ} (hq : 0 < q) [NeZero (Qmod N q)] [NeZero q]
    (j : ℤ) (c : (ZMod (Qmod N q))ˣ) (hc : c ∈ kerUnits N q) (v₁ v₂ : (ZMod (Qmod N q))ˣ) :
    Phi N q j ((((c * v₁ : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)).val : ℤ) -
        (((c * v₂ : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)).val : ℤ)) =
      Phi N q j (((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ)) := by
  have hc_mod : ((c : ZMod (Qmod N q)).val : ℤ) ≡ 1 [ZMOD (q : ℤ)] := by
    have hcast : ZMod.castHom (dvd_mul_left q N.natAbs) (ZMod q) (c : ZMod (Qmod N q)) = 1 := by
      have h1 : ZMod.unitsMap (dvd_mul_left q N.natAbs) c = 1 := hc
      exact congrArg Units.val h1
    have h2 : (((c : ZMod (Qmod N q)).val : ℤ) : ZMod q) = (1 : ZMod q) := by
      simpa [ZMod.castHom_apply, ZMod.cast_natCast (dvd_mul_left q N.natAbs)] using hcast
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using h2)
  have hmul_mod : ∀ v : (ZMod (Qmod N q))ˣ,
      (((c * v : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)).val : ℤ) ≡
        ((c : ZMod (Qmod N q)).val : ℤ) * ((v : ZMod (Qmod N q)).val : ℤ) [ZMOD ((Qmod N q) : ℤ)] := by
    intro v
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    simp
  have hdiff_mod : ((((c * v₁ : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)).val : ℤ) -
        (((c * v₂ : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)).val : ℤ)) ≡
      ((c : ZMod (Qmod N q)).val : ℤ) *
        (((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ)) [ZMOD ((Qmod N q) : ℤ)] := by
    have h1 := (hmul_mod v₁).sub (hmul_mod v₂)
    simpa [mul_sub] using h1
  have hper := Phi_periodic hN hq j (Int.modEq_iff_dvd.mp hdiff_mod.symm)
  rw [hper]
  set t : ℤ := ((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ)
  have hc_cop : IsCoprime ((c : ZMod (Qmod N q)).val : ℤ) N := by
    have hu : Nat.Coprime (c : ZMod (Qmod N q)).val (Qmod N q) := (ZMod.isUnit_iff_coprime _ _).mp (by
      simp)
    have hNcop : Nat.Coprime (c : ZMod (Qmod N q)).val N.natAbs := hu.coprime_mul_right_right
    rw [Int.isCoprime_iff_gcd_eq_one]
    change Nat.gcd (c : ZMod (Qmod N q)).val N.natAbs = 1
    exact hNcop.gcd_eq_one
  unfold Phi
  by_cases ht : N ∣ t
  · have hct : N ∣ ((c : ZMod (Qmod N q)).val : ℤ) * t := dvd_mul_of_dvd_right ht _
    simp only [hct, ht, ↓reduceIte]
    obtain ⟨k, hk⟩ := ht
    rw [hk]
    have hdiv1 : ((c : ZMod (Qmod N q)).val : ℤ) * (N * k) / N = ((c : ZMod (Qmod N q)).val : ℤ) * k := by
      rw [show ((c : ZMod (Qmod N q)).val : ℤ) * (N * k) = N * (((c : ZMod (Qmod N q)).val : ℤ) * k) by ring]
      exact Int.mul_ediv_cancel_left _ hN
    have hdiv2 : N * k / N = k := Int.mul_ediv_cancel_left _ hN
    rw [hdiv1, hdiv2]
    obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hc_mod.symm
    have hcm : ((c : ZMod (Qmod N q)).val : ℤ) = 1 + (q : ℤ) * m := by linarith
    rw [hcm]
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have harg : (j : ℝ) * (((1 + (q : ℤ) * m) * k : ℤ) : ℝ) / (q : ℝ) =
        (j : ℝ) * (k : ℝ) / (q : ℝ) + ((j * m * k : ℤ) : ℝ) := by
      push_cast; field_simp
    rw [harg, ee_add, ee_int, mul_one]
  · have hct : ¬ (N ∣ ((c : ZMod (Qmod N q)).val : ℤ) * t) := fun h => ht (hc_cop.symm.dvd_of_dvd_mul_left h)
    simp only [hct, ht, ↓reduceIte]

/-- Fourier coefficient `C(χ₁, χ₂)` of `Phi N q j (v₁ - v₂)` on `(ZMod Q)ˣ × (ZMod Q)ˣ`. -/
def phiCoeff (N : ℤ) (q : ℕ) [NeZero (Qmod N q)] (j : ℤ)
    (χ₁ χ₂ : DirichletCharacter ℂ (Qmod N q)) : ℂ :=
  ((Qmod N q).totient : ℂ)⁻¹ ^ 2 *
    ∑ v₁ : (ZMod (Qmod N q))ˣ, ∑ v₂ : (ZMod (Qmod N q))ˣ,
      Phi N q j (((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ)) *
        χ₁ ((v₁ : ZMod (Qmod N q))⁻¹) * star (χ₂ ((v₂ : ZMod (Qmod N q))⁻¹))

/-- Vanishing of `phiCoeff N q j χ₁ χ₂` unless `χ₁⁻¹ * χ₂ ∈ kerChars N q`. -/
lemma phiCoeff_eq_zero_of_not_mem {N : ℤ} (hN : N ≠ 0) {q : ℕ} (hq : 0 < q)
    [NeZero (Qmod N q)] [NeZero q] (j : ℤ)
    (χ₁ χ₂ : DirichletCharacter ℂ (Qmod N q))
    (hnot : χ₁⁻¹ * χ₂ ∉ kerChars N q) :
    phiCoeff N q j χ₁ χ₂ = 0 := by
  rw [mem_kerChars] at hnot
  push Not at hnot
  obtain ⟨c, hc, hne⟩ := hnot
  set S : ℂ := ∑ v₁ : (ZMod (Qmod N q))ˣ, ∑ v₂ : (ZMod (Qmod N q))ˣ,
      Phi N q j (((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ)) *
        χ₁ ((v₁ : ZMod (Qmod N q))⁻¹) * star (χ₂ ((v₂ : ZMod (Qmod N q))⁻¹))
  have hmul_val : χ₁ ((c : ZMod (Qmod N q))⁻¹) * star (χ₂ ((c : ZMod (Qmod N q))⁻¹)) =
      (χ₁⁻¹ * χ₂) (c : ZMod (Qmod N q)) := by
    rw [char_inv_unit χ₁ c, char_inv_unit χ₂ c, MulChar.star_apply', inv_inv, MulChar.mul_apply]
  have hinv_mul : ∀ v : (ZMod (Qmod N q))ˣ,
      ((c * v : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q))⁻¹ =
        (c : ZMod (Qmod N q))⁻¹ * (v : ZMod (Qmod N q))⁻¹ := by
    intro v
    have hcv : ((c * v : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)) *
        ((c : ZMod (Qmod N q))⁻¹ * (v : ZMod (Qmod N q))⁻¹) = 1 := by
      rw [Units.val_mul]
      calc ((c : ZMod (Qmod N q)) * (v : ZMod (Qmod N q))) *
            ((c : ZMod (Qmod N q))⁻¹ * (v : ZMod (Qmod N q))⁻¹)
          = ((c : ZMod (Qmod N q)) * (c : ZMod (Qmod N q))⁻¹) *
            ((v : ZMod (Qmod N q)) * (v : ZMod (Qmod N q))⁻¹) := by ring
        _ = 1 * 1 := by rw [ZMod.mul_inv_of_unit _ c.isUnit, ZMod.mul_inv_of_unit _ v.isUnit]
        _ = 1 := one_mul 1
    have hcv2 : ((c * v : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)) *
        ((c * v : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q))⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ (c * v).isUnit
    exact (c * v).isUnit.mul_left_cancel (hcv2.trans hcv.symm)
  have hshift : (χ₁⁻¹ * χ₂) (c : ZMod (Qmod N q)) * S = S := by
    rw [← hmul_val]
    dsimp [S]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun v₁ => ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun v₂ => ?_
    change χ₁ ((c : ZMod (Qmod N q))⁻¹) * star (χ₂ ((c : ZMod (Qmod N q))⁻¹)) *
        (Phi N q j (((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ)) *
          χ₁ ((v₁ : ZMod (Qmod N q))⁻¹) * star (χ₂ ((v₂ : ZMod (Qmod N q))⁻¹))) =
      Phi N q j ((((c * v₁ : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)).val : ℤ) -
          (((c * v₂ : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q)).val : ℤ)) *
        χ₁ (((c * v₁ : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q))⁻¹) *
        star (χ₂ (((c * v₂ : (ZMod (Qmod N q))ˣ) : ZMod (Qmod N q))⁻¹))
    rw [Phi_mul_kerUnits hN hq j c hc v₁ v₂, hinv_mul v₁, hinv_mul v₂, map_mul, map_mul, star_mul]
    ring
  have hS0 : S = 0 :=
    (mul_eq_zero.mp (by linear_combination hshift)).resolve_left (sub_ne_zero.mpr hne)
  unfold phiCoeff
  change ((Qmod N q).totient : ℂ)⁻¹ ^ 2 * S = 0
  rw [hS0, mul_zero]

/-- Norm bound `‖phiCoeff N q j χ₁ χ₂‖ <= q / Q.totient`. -/
lemma norm_phiCoeff_le {N : ℤ} (hN : N ≠ 0) {q : ℕ} (hq : 0 < q) [NeZero (Qmod N q)]
    (j : ℤ) (χ₁ χ₂ : DirichletCharacter ℂ (Qmod N q)) :
    ‖phiCoeff N q j χ₁ χ₂‖ ≤ (q : ℝ) / ((Qmod N q).totient : ℝ) := by
  have hφpos : (0 : ℝ) < ((Qmod N q).totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Qmod_pos hN hq))
  have hPhi_le : ∀ t : ℤ, ‖Phi N q j t‖ ≤ if N ∣ t then (1 : ℝ) else 0 := by
    intro t
    unfold Phi
    by_cases ht : N ∣ t
    · simp only [ht, ↓reduceIte, norm_ee, le_refl]
    · simp only [ht, ↓reduceIte, norm_zero, le_refl]
  have hinner : ∀ v₁ : (ZMod (Qmod N q))ˣ,
      (∑ v₂ : (ZMod (Qmod N q))ˣ,
        if N ∣ (((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ))
        then (1 : ℝ) else 0) ≤ (q : ℝ) := by
    intro v₁
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun v₂ : (ZMod (Qmod N q))ˣ =>
        N ∣ (((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ)))).card ≤ q := by
      have hsub : (Finset.univ.filter (fun v₂ : (ZMod (Qmod N q))ˣ =>
          N ∣ (((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ)))).image
          (fun v₂ : (ZMod (Qmod N q))ˣ => (v₂ : ZMod (Qmod N q)).val / N.natAbs) ⊆ Finset.range q := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨v₂, _, rfl⟩
        rw [Finset.mem_range]
        have hlt : (v₂ : ZMod (Qmod N q)).val < N.natAbs * q := ZMod.val_lt _
        exact Nat.div_lt_of_lt_mul (mul_comm N.natAbs q ▸ hlt)
      have hinj : Set.InjOn (fun v₂ : (ZMod (Qmod N q))ˣ => (v₂ : ZMod (Qmod N q)).val / N.natAbs)
          (Finset.univ.filter (fun v₂ : (ZMod (Qmod N q))ˣ =>
            N ∣ (((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ))) :
              Set (ZMod (Qmod N q))ˣ) := by
        intro u₁ hu₁ u₂ hu₂ hdiv
        rw [Finset.mem_coe, Finset.mem_filter] at hu₁ hu₂
        have hmod1 : (u₁ : ZMod (Qmod N q)).val % N.natAbs = (v₁ : ZMod (Qmod N q)).val % N.natAbs := by
          have : ((u₁ : ZMod (Qmod N q)).val : ℤ) ≡ ((v₁ : ZMod (Qmod N q)).val : ℤ) [ZMOD (N.natAbs : ℤ)] :=
            Int.modEq_iff_dvd.mpr (Int.natAbs_dvd.mpr hu₁.2)
          exact Int.ofNat.inj (by simpa [Int.ModEq, Int.natCast_emod] using this)
        have hmod2 : (u₂ : ZMod (Qmod N q)).val % N.natAbs = (v₁ : ZMod (Qmod N q)).val % N.natAbs := by
          have : ((u₂ : ZMod (Qmod N q)).val : ℤ) ≡ ((v₁ : ZMod (Qmod N q)).val : ℤ) [ZMOD (N.natAbs : ℤ)] :=
            Int.modEq_iff_dvd.mpr (Int.natAbs_dvd.mpr hu₂.2)
          exact Int.ofNat.inj (by simpa [Int.ModEq, Int.natCast_emod] using this)
        have hval : (u₁ : ZMod (Qmod N q)).val = (u₂ : ZMod (Qmod N q)).val := by
          dsimp only at hdiv
          rw [← Nat.div_add_mod (u₁ : ZMod (Qmod N q)).val N.natAbs,
              ← Nat.div_add_mod (u₂ : ZMod (Qmod N q)).val N.natAbs,
              hdiv, hmod1, hmod2]
        ext
        exact ZMod.val_injective (Qmod N q) hval
      calc _ = ((Finset.univ.filter _).image
            (fun v₂ : (ZMod (Qmod N q))ˣ => (v₂ : ZMod (Qmod N q)).val / N.natAbs)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range q).card := Finset.card_le_card hsub
        _ = q := Finset.card_range q
    exact_mod_cast hcard
  have hsum_le : ‖∑ v₁ : (ZMod (Qmod N q))ˣ, ∑ v₂ : (ZMod (Qmod N q))ˣ,
      Phi N q j (((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ)) *
        χ₁ ((v₁ : ZMod (Qmod N q))⁻¹) * star (χ₂ ((v₂ : ZMod (Qmod N q))⁻¹))‖ ≤
        ((Qmod N q).totient : ℝ) * (q : ℝ) := by
    calc _ ≤ ∑ v₁ : (ZMod (Qmod N q))ˣ, ∑ v₂ : (ZMod (Qmod N q))ˣ,
          ‖Phi N q j (((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ)) *
            χ₁ ((v₁ : ZMod (Qmod N q))⁻¹) * star (χ₂ ((v₂ : ZMod (Qmod N q))⁻¹))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun v₁ _ => norm_sum_le _ _)
      _ ≤ ∑ v₁ : (ZMod (Qmod N q))ˣ, ∑ v₂ : (ZMod (Qmod N q))ˣ,
          if N ∣ (((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ))
          then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun v₁ _ => Finset.sum_le_sum fun v₂ _ => ?_
          rw [norm_mul, norm_mul, norm_star]
          have h1 := DirichletCharacter.norm_le_one χ₁ ((v₁ : ZMod (Qmod N q))⁻¹)
          have h2 := DirichletCharacter.norm_le_one χ₂ ((v₂ : ZMod (Qmod N q))⁻¹)
          have h3 := hPhi_le (((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ))
          calc ‖Phi N q j _‖ * ‖χ₁ _‖ * ‖χ₂ _‖
              ≤ ‖Phi N q j _‖ * 1 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2 (norm_nonneg _) (by positivity)
            _ = ‖Phi N q j _‖ := by ring
            _ ≤ _ := h3
      _ ≤ ∑ _v₁ : (ZMod (Qmod N q))ˣ, (q : ℝ) := Finset.sum_le_sum fun v₁ _ => hinner v₁
      _ = ((Qmod N q).totient : ℝ) * (q : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
  unfold phiCoeff
  rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  calc (((Qmod N q).totient : ℝ)⁻¹) ^ 2 * ‖_‖
      ≤ (((Qmod N q).totient : ℝ)⁻¹) ^ 2 * (((Qmod N q).totient : ℝ) * (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = (q : ℝ) / ((Qmod N q).totient : ℝ) := by field_simp

/-- Exact multiplicative expansion of `Phi N q j ((x₁ : ℤ) - (y₁ : ℤ))` for coprime `x₁, y₁`. -/
theorem Phi_char_expand {N : ℤ} (hN : N ≠ 0) {q : ℕ} (hq : 0 < q) [NeZero (Qmod N q)] [NeZero q]
    (j : ℤ) {x₁ y₁ : ℕ} (hx₁ : Nat.Coprime x₁ (Qmod N q)) (hy₁ : Nat.Coprime y₁ (Qmod N q)) :
    Phi N q j ((x₁ : ℤ) - (y₁ : ℤ)) =
      ∑ ψ ∈ kerChars N q, ∑ χ : DirichletCharacter ℂ (Qmod N q),
        phiCoeff N q j χ (χ * ψ) * χ (x₁ : ZMod (Qmod N q)) *
          star ((χ * ψ) (y₁ : ZMod (Qmod N q))) := by
  have hφpos : (0 : ℝ) < ((Qmod N q).totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Qmod_pos hN hq))
  have hφC : ((Qmod N q).totient : ℂ) ≠ 0 := by exact_mod_cast hφpos.ne'
  have hux : IsUnit (x₁ : ZMod (Qmod N q)) := (ZMod.isUnit_iff_coprime x₁ (Qmod N q)).mpr hx₁
  have huy : IsUnit (y₁ : ZMod (Qmod N q)) := (ZMod.isUnit_iff_coprime y₁ (Qmod N q)).mpr hy₁
  have hfull : Phi N q j ((x₁ : ℤ) - (y₁ : ℤ)) =
      ∑ χ₁ : DirichletCharacter ℂ (Qmod N q), ∑ χ₂ : DirichletCharacter ℂ (Qmod N q),
        phiCoeff N q j χ₁ χ₂ * χ₁ (x₁ : ZMod (Qmod N q)) * star (χ₂ (y₁ : ZMod (Qmod N q))) := by
    have hper : Phi N q j ((x₁ : ℤ) - (y₁ : ℤ)) =
        Phi N q j (((hux.unit : ZMod (Qmod N q)).val : ℤ) - ((huy.unit : ZMod (Qmod N q)).val : ℤ)) := by
      apply Phi_periodic hN hq j
      rw [← Int.modEq_iff_dvd]
      have e1 : ((hux.unit : ZMod (Qmod N q)).val : ℤ) ≡ (x₁ : ℤ) [ZMOD ((Qmod N q) : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast,
          ZMod.natCast_zmod_val, hux.unit_spec]
      have e2 : ((huy.unit : ZMod (Qmod N q)).val : ℤ) ≡ (y₁ : ℤ) [ZMOD ((Qmod N q) : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, Int.cast_natCast,
          ZMod.natCast_zmod_val, huy.unit_spec]
      exact e1.sub e2
    rw [hper]
    have hrhs : (∑ χ₁ : DirichletCharacter ℂ (Qmod N q), ∑ χ₂ : DirichletCharacter ℂ (Qmod N q),
        phiCoeff N q j χ₁ χ₂ * χ₁ (x₁ : ZMod (Qmod N q)) * star (χ₂ (y₁ : ZMod (Qmod N q)))) =
        (((Qmod N q).totient : ℂ)⁻¹ ^ 2) *
          ∑ v₁ : (ZMod (Qmod N q))ˣ, ∑ v₂ : (ZMod (Qmod N q))ˣ,
            Phi N q j (((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ)) *
              (∑ χ₁ : DirichletCharacter ℂ (Qmod N q),
                χ₁ ((v₁ : ZMod (Qmod N q))⁻¹) * χ₁ (x₁ : ZMod (Qmod N q))) *
              (∑ χ₂ : DirichletCharacter ℂ (Qmod N q),
                star (χ₂ ((v₂ : ZMod (Qmod N q))⁻¹)) * star (χ₂ (y₁ : ZMod (Qmod N q)))) := by
      -- Expand both sides as 4-fold sums over `(χ₁, χ₂, v₁, v₂)` and compare.
      have hL : (∑ χ₁ : DirichletCharacter ℂ (Qmod N q), ∑ χ₂ : DirichletCharacter ℂ (Qmod N q),
          phiCoeff N q j χ₁ χ₂ * χ₁ (x₁ : ZMod (Qmod N q)) * star (χ₂ (y₁ : ZMod (Qmod N q)))) =
          ∑ p : (DirichletCharacter ℂ (Qmod N q) × DirichletCharacter ℂ (Qmod N q)) ×
                ((ZMod (Qmod N q))ˣ × (ZMod (Qmod N q))ˣ),
            (((Qmod N q).totient : ℂ)⁻¹ ^ 2) *
              Phi N q j (((p.2.1 : ZMod (Qmod N q)).val : ℤ) - ((p.2.2 : ZMod (Qmod N q)).val : ℤ)) *
              (p.1.1 ((p.2.1 : ZMod (Qmod N q))⁻¹) * p.1.1 (x₁ : ZMod (Qmod N q))) *
              (star (p.1.2 ((p.2.2 : ZMod (Qmod N q))⁻¹)) * star (p.1.2 (y₁ : ZMod (Qmod N q)))) := by
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun χ₁ _ => Finset.sum_congr rfl fun χ₂ _ => ?_
        unfold phiCoeff
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => by ring
      have hR : (((Qmod N q).totient : ℂ)⁻¹ ^ 2) *
          ∑ v₁ : (ZMod (Qmod N q))ˣ, ∑ v₂ : (ZMod (Qmod N q))ˣ,
            Phi N q j (((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ)) *
              (∑ χ₁ : DirichletCharacter ℂ (Qmod N q),
                χ₁ ((v₁ : ZMod (Qmod N q))⁻¹) * χ₁ (x₁ : ZMod (Qmod N q))) *
              (∑ χ₂ : DirichletCharacter ℂ (Qmod N q),
                star (χ₂ ((v₂ : ZMod (Qmod N q))⁻¹)) * star (χ₂ (y₁ : ZMod (Qmod N q)))) =
          ∑ q_ : ((ZMod (Qmod N q))ˣ × (ZMod (Qmod N q))ˣ) ×
                (DirichletCharacter ℂ (Qmod N q) × DirichletCharacter ℂ (Qmod N q)),
            (((Qmod N q).totient : ℂ)⁻¹ ^ 2) *
              Phi N q j (((q_.1.1 : ZMod (Qmod N q)).val : ℤ) - ((q_.1.2 : ZMod (Qmod N q)).val : ℤ)) *
              (q_.2.1 ((q_.1.1 : ZMod (Qmod N q))⁻¹) * q_.2.1 (x₁ : ZMod (Qmod N q))) *
              (star (q_.2.2 ((q_.1.2 : ZMod (Qmod N q))⁻¹)) * star (q_.2.2 (y₁ : ZMod (Qmod N q)))) := by
        simp only [Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        symm
        calc ∑ χ₁ : DirichletCharacter ℂ (Qmod N q), ∑ χ₂ : DirichletCharacter ℂ (Qmod N q),
              (((Qmod N q).totient : ℂ)⁻¹ ^ 2) *
                Phi N q j (((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ)) *
                (χ₁ ((v₁ : ZMod (Qmod N q))⁻¹) * χ₁ (x₁ : ZMod (Qmod N q))) *
                (star (χ₂ ((v₂ : ZMod (Qmod N q))⁻¹)) * star (χ₂ (y₁ : ZMod (Qmod N q))))
            = ∑ χ₁ : DirichletCharacter ℂ (Qmod N q),
                (((Qmod N q).totient : ℂ)⁻¹ ^ 2) *
                  Phi N q j (((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ)) *
                  (χ₁ ((v₁ : ZMod (Qmod N q))⁻¹) * χ₁ (x₁ : ZMod (Qmod N q))) *
                  (∑ χ₂ : DirichletCharacter ℂ (Qmod N q),
                    star (χ₂ ((v₂ : ZMod (Qmod N q))⁻¹)) * star (χ₂ (y₁ : ZMod (Qmod N q)))) :=
              Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
          _ = (∑ χ₁ : DirichletCharacter ℂ (Qmod N q),
                (((Qmod N q).totient : ℂ)⁻¹ ^ 2) *
                  Phi N q j (((v₁ : ZMod (Qmod N q)).val : ℤ) - ((v₂ : ZMod (Qmod N q)).val : ℤ)) *
                  (χ₁ ((v₁ : ZMod (Qmod N q))⁻¹) * χ₁ (x₁ : ZMod (Qmod N q)))) *
                (∑ χ₂ : DirichletCharacter ℂ (Qmod N q),
                  star (χ₂ ((v₂ : ZMod (Qmod N q))⁻¹)) * star (χ₂ (y₁ : ZMod (Qmod N q)))) :=
              (Finset.sum_mul _ _ _).symm
          _ = _ := by
              rw [← Finset.mul_sum]; ring
      rw [hL, hR]
      exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
    rw [hrhs]
    have horth1 : ∀ v₁ : (ZMod (Qmod N q))ˣ,
        ∑ χ₁ : DirichletCharacter ℂ (Qmod N q),
          χ₁ ((v₁ : ZMod (Qmod N q))⁻¹) * χ₁ (x₁ : ZMod (Qmod N q)) =
          if (v₁ : ZMod (Qmod N q)) = (x₁ : ZMod (Qmod N q)) then ((Qmod N q).totient : ℂ) else 0 :=
      fun v₁ => DirichletCharacter.sum_char_inv_mul_char_eq (n := Qmod N q) ℂ v₁.isUnit (x₁ : ZMod (Qmod N q))
    have horth2 : ∀ v₂ : (ZMod (Qmod N q))ˣ,
        ∑ χ₂ : DirichletCharacter ℂ (Qmod N q),
          star (χ₂ ((v₂ : ZMod (Qmod N q))⁻¹)) * star (χ₂ (y₁ : ZMod (Qmod N q))) =
          if (v₂ : ZMod (Qmod N q)) = (y₁ : ZMod (Qmod N q)) then ((Qmod N q).totient : ℂ) else 0 := by
      intro v₂
      have hst : (∑ χ₂ : DirichletCharacter ℂ (Qmod N q),
          star (χ₂ ((v₂ : ZMod (Qmod N q))⁻¹)) * star (χ₂ (y₁ : ZMod (Qmod N q)))) =
          star (∑ χ₂ : DirichletCharacter ℂ (Qmod N q),
            χ₂ ((v₂ : ZMod (Qmod N q))⁻¹) * χ₂ (y₁ : ZMod (Qmod N q))) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun χ₂ _ => ?_
        rw [star_mul, mul_comm]
      rw [hst, DirichletCharacter.sum_char_inv_mul_char_eq (n := Qmod N q) ℂ v₂.isUnit (y₁ : ZMod (Qmod N q))]
      split_ifs <;> simp
    simp_rw [horth1, horth2]
    rw [Finset.sum_eq_single hux.unit]
    · rw [Finset.sum_eq_single huy.unit]
      · simp only [IsUnit.unit_spec, ↓reduceIte]
        field_simp [hφC]
      · intro v₂ _ hv₂
        have hne : (v₂ : ZMod (Qmod N q)) ≠ (y₁ : ZMod (Qmod N q)) := fun h =>
          hv₂ (Units.ext (h.trans huy.unit_spec.symm))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v₁ _ hv₁
      refine Finset.sum_eq_zero fun v₂ _ => ?_
      have hne : (v₁ : ZMod (Qmod N q)) ≠ (x₁ : ZMod (Qmod N q)) := fun h =>
        hv₁ (Units.ext (h.trans hux.unit_spec.symm))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hfull]
  trans ∑ χ₁ : DirichletCharacter ℂ (Qmod N q), ∑ ψ : DirichletCharacter ℂ (Qmod N q),
      phiCoeff N q j χ₁ (χ₁ * ψ) * χ₁ (x₁ : ZMod (Qmod N q)) *
        star ((χ₁ * ψ) (y₁ : ZMod (Qmod N q)))
  · refine Finset.sum_congr rfl fun χ₁ _ => ?_
    exact (Fintype.sum_equiv (Equiv.mulLeft χ₁) _ _ fun _ => rfl).symm
  · rw [Finset.sum_comm]
    rw [← Finset.sum_subset (Finset.subset_univ (kerChars N q))]
    intro ψ _ hnot
    refine Finset.sum_eq_zero fun χ₁ _ => ?_
    have h0 := phiCoeff_eq_zero_of_not_mem hN hq j χ₁ (χ₁ * ψ) (by simpa using hnot)
    rw [h0, zero_mul, zero_mul]

end KcShift148.Major
