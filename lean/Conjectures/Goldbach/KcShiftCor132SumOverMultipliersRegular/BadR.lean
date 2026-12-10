import Mathlib
import Conjectures.Goldbach.KcShiftCor132SumOverMultipliersRegular.RegDefs
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Bad.SL14S
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Bad.SL5S
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Bad.SL69S
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.SCell
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.STrans

/-!
Regular-shift (`0 < |N| ≤ x^θ`, `θ < 1/2`, exclusion modulus `N`) sharp bad-state removal `(G1#)`,
`KcShiftReg.minBadR : KcShiftReg.MinBadRStmt`.

Uses `KcShiftReg.divisor_bound_rpow` with `ε = δ / 64` so that `τ(|N|)^3 ≤ C_div^3 * X^(3 δ / 64)`
is absorbed into `min(A, N₀)^(-1/8) ≤ X^(-δ/8)`, yielding `CellProp X N δ (δ / 64) (C * C_div^3)`
uniformly for all `X ≥ 1` and `0 < |N| ≤ X`. Since `markSetR` and `fDR` already enforce
`¬ (p ∣ |N|)` and `Nat.Coprime m |N|`, the index translation into `bad_core_reg` requires no
upper bound on `|N|` relative to `exp(lam 1)` or `exp(L^ζ)`.
-/

namespace KcShiftReg.BadR

open scoped BigOperators
open KcThm26.BadB KcThm26.BadB.Sh

set_option maxHeartbeats 4000000 in
/-- Uniform-in-`N` per-cell count from `FiberEquiShiftStmt` for `0 < |N| ≤ X`. -/
theorem cellProp_reg (hF : KcShiftTII.FiberEquiShiftStmt) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ c₀ C_F : ℝ, 0 < c₀ ∧ 0 < C_F ∧ ∃ X₇ : ℝ, 1 ≤ X₇ ∧
      ∀ X : ℝ, X₇ ≤ X → ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ X →
        CellProp X N δ c₀ C_F := by
  classical
  obtain ⟨C, hC, hmat⟩ := hF
  obtain ⟨C_div, hCdiv_pos, hdiv⟩ := KcShiftReg.divisor_bound_rpow (ε := δ / 64) (by positivity)
  refine ⟨δ / 64, C * C_div ^ 3, by positivity, by positivity, 1, le_rfl, ?_⟩
  intro X hX N hN hNX D Y M N₀ c a G i j₁ j₀ hD hY hM hN₀ hHDYMN hcsq hasq hca hcH haH hcaH hline hG hi
  have hXpos : (0 : ℝ) < X := by linarith
  have hXd : (1 : ℝ) ≤ X ^ δ := Real.one_le_rpow hX hδ0.le
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by linarith) hM
  have hN₀pos : (0 : ℝ) < N₀ := lt_of_lt_of_le (by linarith) hN₀
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  set A : ℝ := (D : ℝ) * Y * M with hAdef
  have hMA : (M : ℝ) ≤ A := by
    have h1 : (1 : ℝ) ≤ (D : ℝ) * Y := by nlinarith
    nlinarith
  have hA : X ^ δ ≤ A := hM.trans hMA
  have hApos : 0 < A := by linarith
  have hc1 : 0 < c := Nat.pos_of_ne_zero hcsq.ne_zero
  have ha1 : 0 < a := Nat.pos_of_ne_zero hasq.ne_zero
  have hS1 : 0 < c * a := Nat.mul_pos hc1 ha1
  have hSsq : Squarefree (c * a) := (Nat.squarefree_mul hca).mpr ⟨hcsq, hasq⟩
  have hSH : Nat.Coprime (c * a) (-N).natAbs := by
    rw [Int.natAbs_neg]; exact Nat.Coprime.mul_left hcH haH
  let ap : ℕ → ℤ := fun p => if p ∣ c then 1 else j₀
  let bp : ℕ → ℤ := fun p => if p ∣ c then 0 else j₁
  have hlineF : ∀ p ∈ (c * a).primeFactors, ¬ ((p : ℤ) ∣ ap p ∧ (p : ℤ) ∣ bp p) := by
    intro p hp ⟨h1, h2⟩
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    by_cases hpc : p ∣ c
    · simp only [ap, hpc, ite_true] at h1
      have : p ∣ 1 := by exact_mod_cast h1
      exact hpp.not_dvd_one this
    · simp only [ap, bp, hpc, ite_false] at h1 h2
      have hpa : p ∣ a :=
        ((Nat.Prime.dvd_mul hpp).mp (Nat.dvd_of_mem_primeFactors hp)).resolve_left hpc
      exact hline p (Nat.mem_primeFactors.mpr ⟨hpp, hpa, hasq.ne_zero⟩) ⟨h1, h2⟩
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  have hc₁ : (0 : ℝ) ≤ (i : ℝ) / G := by positivity
  have hc₁₂ : (i : ℝ) / G ≤ ((i : ℝ) + 1) / G :=
    div_le_div_of_nonneg_right (by linarith) hGpos.le
  have hc₂ : ((i : ℝ) + 1) / G ≤ 1 := by
    rw [div_le_one hGpos]
    have : i + 1 ≤ G := hi
    exact_mod_cast this
  have hmin : X ^ δ ≤ min A (N₀ : ℝ) := le_min hA hN₀
  have hminpos : 0 < min A (N₀ : ℝ) := lt_of_lt_of_le (by linarith) hmin
  have hSsmall : ((c * a : ℕ) : ℝ) ≤ min A (N₀ : ℝ) ^ (1 / 64 : ℝ) := by
    refine hcaH.trans ?_
    calc X ^ (δ / 64) = (X ^ δ) ^ (1 / 64 : ℝ) := by
          rw [← Real.rpow_mul hXpos.le]; ring_nf
      _ ≤ min A (N₀ : ℝ) ^ (1 / 64 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hmin (by norm_num)
  have hDAB : ((-N).natAbs : ℝ) ≤ A * (N₀ : ℝ) := by
    rw [Int.natAbs_neg]; rw [hAdef]; linarith
  set W : ℤ := 32 * (((D * Y * M : ℕ) : ℤ) + 1) * ((N₀ : ℤ) + 1) with hWdef
  have hW : 32 * (A + 1) * ((N₀ : ℝ) + 1) ≤ (W : ℝ) := by
    rw [hWdef, hAdef]; push_cast; exact le_rfl
  have h := hmat (-N) (c * a) A (N₀ : ℝ) 1 16 1 2 ((i : ℝ) / G) (((i : ℝ) + 1) / G) ap bp W
    (neg_ne_zero.mpr hN) hS1 hApos hN₀pos hDAB hSsq hSH hSsmall hlineF le_rfl (by norm_num)
    le_rfl le_rfl (by norm_num) (by norm_num) hc₁ hc₁₂ hc₂ hW
  set T := ((Finset.range N.natAbs) ×ˢ (Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ
        Finset.Icc N₀ (2 * N₀))).filter
      (fun t : ℕ × (ℕ × ℕ) =>
        N ∣ (t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ) ∧
        Int.gcd (t.2.1 : ℤ) (((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N) = 1 ∧
        c ∣ t.2.1 ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) +
          j₁ * ((((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N : ZMod t.2.1)⁻¹).val : ℕ) : ℤ) ∧
        (i : ℝ) / (G : ℝ) ≤
          (((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N : ZMod t.2.1)⁻¹).val : ℝ) /
            (t.2.1 : ℝ) ∧
        (((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N : ZMod t.2.1)⁻¹).val : ℝ) /
            (t.2.1 : ℝ) ≤ ((i : ℝ) + 1) / (G : ℝ)) with hTdef
  have hM1 : 0 < M := Nat.cast_pos.mp hMpos
  have hDYM : 0 < D * Y * M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hM1
  have hmem : ∀ t ∈ T, cellMat N t ∈
      KcShiftTII.fiberRegion (-N) A (N₀ : ℝ) 1 16 1 2 ((i : ℝ) / G) (((i : ℝ) + 1) / G) (c * a) ap bp W := by
    intro t ht
    simp only [hTdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc] at ht
    obtain ⟨⟨htH, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hdvd, hgcd, hcx, hax, hr1, hr2⟩ := ht
    have hxpos : 0 < t.2.1 := lt_of_lt_of_le hDYM hx1
    have hxr : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hxpos
    set z : ℤ := ((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N with hz
    obtain ⟨hzx, hlt⟩ := inv_props hxpos hgcd
    set x0 : ℤ := ((((z : ZMod t.2.1)⁻¹).val : ℕ) : ℤ) with hx0
    have hyz : (t.2.2 : ℤ) = (t.1 : ℤ) * (t.2.1 : ℤ) + N * z := by
      rw [hz, Int.mul_ediv_cancel' hdvd]; ring
    have hxd : (t.2.1 : ℤ) ∣ x0 * (t.2.2 : ℤ) - N := by
      obtain ⟨q, hq⟩ := hzx
      exact ⟨x0 * (t.1 : ℤ) + N * q, by rw [hyz]; linear_combination N * hq⟩
    have hdet : (t.2.1 : ℤ) * ((x0 * (t.2.2 : ℤ) - N) / (t.2.1 : ℤ)) - x0 * (t.2.2 : ℤ) =
        -N := by
      rw [Int.mul_ediv_cancel' hxd]; ring
    have hx1r : A * 1 ≤ ((t.2.1 : ℤ) : ℝ) := by
      have : ((D * Y * M : ℕ) : ℝ) ≤ t.2.1 := by exact_mod_cast hx1
      push_cast at this ⊢; rw [hAdef]; linarith
    have hx2r : ((t.2.1 : ℤ) : ℝ) ≤ A * 16 := by
      have : (t.2.1 : ℝ) ≤ ((16 * D * Y * M : ℕ) : ℝ) := by exact_mod_cast hx2
      push_cast at this ⊢; rw [hAdef]; linarith
    have hy1r : (N₀ : ℝ) * 1 ≤ ((t.2.2 : ℤ) : ℝ) := by
      have : (N₀ : ℝ) ≤ t.2.2 := by exact_mod_cast hy1
      push_cast; linarith
    have hy2r : ((t.2.2 : ℤ) : ℝ) ≤ (N₀ : ℝ) * 2 := by
      have : (t.2.2 : ℝ) ≤ ((2 * N₀ : ℕ) : ℝ) := by exact_mod_cast hy2
      push_cast at this ⊢; linarith
    have hcx1 : (i : ℝ) / G * ((t.2.1 : ℤ) : ℝ) ≤ (x0 : ℝ) := by
      have := (le_div_iff₀ hxr).mp hr1
      rw [hx0]; push_cast at this ⊢; exact this
    have hcx2 : (x0 : ℝ) ≤ ((i : ℝ) + 1) / G * ((t.2.1 : ℤ) : ℝ) := by
      have := (div_le_iff₀ hxr).mp hr2
      rw [hx0]; push_cast at this ⊢; exact this
    obtain ⟨hcb, hdb⟩ := KcShiftTII.C1.entries_le (D := -N) hApos hN₀pos hDAB le_rfl le_rfl
      le_rfl (by norm_num) hc₁ hc₂ hx1r hx2r hy1r hy2r hcx1 hcx2 hdet
    have hc' := abs_le.mp (le_trans hcb hW)
    have hd' := abs_le.mp (le_trans hdb hW)
    show (((t.2.1 : ℤ), x0), ((t.2.2 : ℤ), (x0 * (t.2.2 : ℤ) - N) / (t.2.1 : ℤ))) ∈ _
    rw [KcShiftTII.C1.mem_fiber]
    refine ⟨⟨hx1r, hx2r, ?_, ?_, hy1r, hy2r, ?_, ?_⟩, ?_, hcx1, hcx2, hdet, ?_, ?_⟩
    · have : ((-W : ℤ) : ℝ) ≤ (x0 : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · exact_mod_cast hc'.2
    · have : ((-W : ℤ) : ℝ) ≤
          (((x0 * (t.2.2 : ℤ) - N) / (t.2.1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · exact_mod_cast hd'.2
    · exact_mod_cast hxpos.ne'
    · obtain ⟨q, hq⟩ := hzx
      exact ⟨-q, z, by linear_combination hq⟩
    · intro p hp
      by_cases hpc : p ∣ c
      · simp only [ap, bp, hpc, ite_true]
        have : (p : ℤ) ∣ (t.2.1 : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans hpc hcx)
        simpa using this
      · simp only [ap, bp, hpc, ite_false]
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpa : p ∣ a :=
          ((Nat.Prime.dvd_mul hpp).mp (Nat.dvd_of_mem_primeFactors hp)).resolve_left hpc
        exact dvd_trans (Int.natCast_dvd_natCast.mpr hpa) hax
  have hinj : Set.InjOn (cellMat N) (T : Set (ℕ × (ℕ × ℕ))) := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [hTdef, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc, Set.mem_ofPred_eq] at ht₁ ht₂
    exact cellMat_inj hN ht₁.1.1 ht₂.1.1 (lt_of_lt_of_le hDYM ht₁.1.2.1.1) ht₁.2.1 ht₂.2.1
      ht₁.2.2.1 ht₂.2.2.1 heq
  have hcard : (T.card : ℝ) ≤
      ((KcShiftTII.fiberRegion (-N) A (N₀ : ℝ) 1 16 1 2 ((i : ℝ) / G) (((i : ℝ) + 1) / G) (c * a) ap bp
        W).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn (cellMat N) hmem hinj
  have hP := L7_prod_inv_succ_le (c * a) hSsq
  have hP0 : 0 ≤ ∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  have hcG : ((i : ℝ) + 1) / G - i / G = 1 / G := by field_simp; ring
  have hca_r : ((c * a : ℕ) : ℝ) = (c : ℝ) * a := by push_cast; ring
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc1
  have har : (0 : ℝ) < a := by exact_mod_cast ha1
  have hmain : (6 / Real.pi ^ 2) * (16 - 1) * (2 - 1) * (((i : ℝ) + 1) / G - i / G) *
      (∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) ≤ 10 / ((G : ℝ) * c * a) := by
    rw [hcG]
    rw [hca_r] at hP
    have hpi0 : 0 < Real.pi ^ 2 := by positivity
    have h6 : 6 / Real.pi ^ 2 * (16 - 1) * (2 - 1) ≤ 10 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hpi0]
      nlinarith [Real.pi_gt_three]
    calc 6 / Real.pi ^ 2 * (16 - 1) * (2 - 1) * (1 / (G : ℝ)) *
          ∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)
        ≤ 10 * (1 / (G : ℝ)) * (1 / ((c : ℝ) * a)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h6 (by positivity)) hP hP0 (by positivity)
      _ = 10 / ((G : ℝ) * c * a) := by field_simp
  have hS1r : (1 : ℝ) ≤ ((c * a : ℕ) : ℝ) := by exact_mod_cast hS1
  have hS45 : ((c * a : ℕ) : ℝ) ^ 4 ≤ ((c * a : ℕ) : ℝ) ^ 5 :=
    pow_le_pow_right₀ hS1r (by norm_num)
  have hN1 : 1 ≤ N.natAbs := Int.natAbs_pos.mpr hN
  have hτ_le : ((-N).natAbs.divisors.card : ℝ) ≤ C_div * X ^ (δ / 64) := by
    rw [Int.natAbs_neg]
    exact (hdiv N.natAbs hN1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hNX (by positivity)) hCdiv_pos.le)
  have hτ3 : ((-N).natAbs.divisors.card : ℝ) ^ 3 ≤ C_div ^ 3 * X ^ (3 * δ / 64) := by
    calc ((-N).natAbs.divisors.card : ℝ) ^ 3
        ≤ (C_div * X ^ (δ / 64)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hτ_le 3
      _ = C_div ^ 3 * (X ^ (δ / 64)) ^ 3 := mul_pow _ _ _
      _ = C_div ^ 3 * X ^ (3 * δ / 64) := by
          rw [← Real.rpow_natCast (X ^ (δ / 64)) 3, ← Real.rpow_mul hXpos.le]
          congr 2; push_cast; ring
  have hminX8 : min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) ≤ X ^ (-(δ / 8)) := by
    calc min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) ≤ (X ^ δ) ^ (-1 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hmin (by norm_num)
      _ = X ^ (-(δ / 8)) := by rw [← Real.rpow_mul hXpos.le]; ring_nf
  have hτmin : ((-N).natAbs.divisors.card : ℝ) ^ 3 * min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) ≤
      C_div ^ 3 * X ^ (-(δ / 64)) := by
    calc ((-N).natAbs.divisors.card : ℝ) ^ 3 * min A (N₀ : ℝ) ^ (-1 / 8 : ℝ)
        ≤ (C_div ^ 3 * X ^ (3 * δ / 64)) * X ^ (-(δ / 8)) :=
          mul_le_mul hτ3 hminX8 (by positivity) (by positivity)
      _ = C_div ^ 3 * (X ^ (3 * δ / 64) * X ^ (-(δ / 8))) := by ring
      _ = C_div ^ 3 * X ^ (3 * δ / 64 + -(δ / 8)) := by rw [← Real.rpow_add hXpos]
      _ ≤ C_div ^ 3 * X ^ (-(δ / 64)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) (by positivity)
  have habs := abs_le.mp h
  calc (T.card : ℝ)
      ≤ _ := hcard
    _ ≤ A * (N₀ : ℝ) * ((6 / Real.pi ^ 2) * (16 - 1) * (2 - 1) * (((i : ℝ) + 1) / G - i / G) *
          (∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1))) +
        C * ((c * a : ℕ) : ℝ) ^ 4 * A * (N₀ : ℝ) * ((-N).natAbs.divisors.card : ℝ) ^ 3 *
          min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) := by linarith [habs.2]
    _ ≤ A * (N₀ : ℝ) * (10 / ((G : ℝ) * c * a)) +
        A * (N₀ : ℝ) * ((C * C_div ^ 3) * ((c * a : ℕ) : ℝ) ^ 5 * X ^ (-(δ / 64))) := by
        have hAN : 0 ≤ A * (N₀ : ℝ) := by positivity
        refine add_le_add (mul_le_mul_of_nonneg_left hmain hAN) ?_
        have e : C * ((c * a : ℕ) : ℝ) ^ 4 * A * (N₀ : ℝ) * ((-N).natAbs.divisors.card : ℝ) ^ 3 *
            min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) = A * (N₀ : ℝ) * (C *
              (((c * a : ℕ) : ℝ) ^ 4 *
                (((-N).natAbs.divisors.card : ℝ) ^ 3 * min A (N₀ : ℝ) ^ (-1 / 8 : ℝ)))) := by ring
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ hAN
        have e2 : (C * C_div ^ 3) * ((c * a : ℕ) : ℝ) ^ 5 * X ^ (-(δ / 64)) =
            C * (((c * a : ℕ) : ℝ) ^ 5 * (C_div ^ 3 * X ^ (-(δ / 64)))) := by ring
        rw [e2]
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        exact mul_le_mul hS45 hτmin (by positivity) (by positivity)
    _ = (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
        (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
          (C * C_div ^ 3) * ((c * a : ℕ) : ℝ) ^ 5 * X ^ (-(δ / 64))) := by
        rw [hAdef]; ring

set_option maxHeartbeats 4000000 in
open Classical in
/-- Uniform-in-`N` bad-state removal for abstract marks valid for all `0 < |N| ≤ X`. -/
theorem bad_core_reg {ι ζ δ : ℝ}
    {c₀ C_F : ℝ} (hc₀ : 0 < c₀) (hC_F : 0 < C_F) {X₇ : ℝ}
    (hcell : ∀ X : ℝ, X₇ ≤ X → ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ X →
      CellProp X N δ c₀ C_F)
    {θ₂ ϱ A₀ C E B₀ : ℝ} {k : ℕ} {η ψ : ℝ → ℝ}
    (hθ₂ : 0 < θ₂) (hι : 0 < ι) (hsum : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1) (hA₀ : 0 < A₀) (hk : 1 ≤ k)
    (hC : 0 < C) (hE : 0 < E) (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0) (hψ_even : ∀ u, ψ (-u) = ψ u)
    (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    (hB₀ : 50 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3) ≤ B₀)
    (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 2) :
    ∃ H₀ : ℝ, 4 ≤ H₀ ∧ ∀ X : ℝ, H₀ ≤ X →
      Real.exp 20 ≤ Real.log X ∧ 7 / 3 * Real.log X ^ θ₂ ≤ Real.log X ∧
      ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ X →
      ∀ Bd : ℕ, X ≤ (Bd : ℝ) → ∀ (Λ : ℕ → ℝ) (Jp : Finset ℕ) (T K : ℝ), MHs X k Λ Jp T K →
      B₀ * Real.log (Real.log X) ≤ T → K ≤ 7 / 3 * Real.log X ^ θ₂ →
      let L := Real.log X
      let z := Real.exp (L ^ ζ)
      let J := ⌊L ^ ι⌋₊
      let inInt := fun j p : ℕ =>
        p.Prime ∧ ¬ p ∣ N.natAbs ∧
          Real.exp (Λ j) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp (2 * Λ j)
      let P_j := fun j : ℕ => (Finset.Icc 1 Bd).filter (inInt j)
      let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
      let V := ∏ j ∈ Jp, V_j j
      let isActiveProd := fun a : ℕ =>
        ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
      let isProdCard := fun (m c : ℕ) =>
        ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
          c = ∏ j ∈ Jp, ∏ p ∈ S j, p
      ∀ M N₀ M₁ M₂ N₁ N₂ Y D : ℕ,
        X ^ δ ≤ (M : ℝ) → X ^ δ ≤ (N₀ : ℝ) →
        M ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M →
        N₀ ≤ N₁ → N₁ ≤ N₂ → N₂ ≤ 2 * N₀ →
        1 ≤ Y →
        (N.natAbs : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
        ((Finset.Icc Y (4 * Y)).filter isActiveProd).Nonempty →
        1 ≤ D →
        D ≤ (4 * Y) ^ (2 * J) →
      ∀ αc β : ℕ → ℂ, (∀ m, ‖αc m‖ ≤ L ^ C) → (∀ n, ‖β n‖ ≤ L ^ C) →
      ∀ hw : ℕ → ℂ, (∀ a', ‖hw a'‖ ≤ 1) →
        let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
        let I_M := (Finset.Ioc M₁ M₂).filter
          (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N.natAbs)
        let I_N := Finset.Ioc N₁ N₂
        let M_arc : Set ℝ :=
          {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
            ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
              Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
        let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
        let H_min := fun (t : ℤ) (a b : ℕ) =>
          if N ∣ t then
            ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                  (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
          else 0
        let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
        let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
        let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
          N ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
            Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N) = 1
        let S_fiber := fun (α : ℕ) =>
          (B_D.filter (inFiber α)).biUnion (fun v =>
            (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
              (fun c => (v, c)))
        let r_fib := fun (α : ℕ) (v : ℕ × ℕ) =>
          (((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)
        let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
        let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
          ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
        let goodState := fun (c : ℕ) (r : ℝ) =>
          (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
            ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
              (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
          (∀ I ∈ Jp.powerset, ∀ hI : I.Nonempty,
            let i_star := I.max' hI
            let lam_star := Λ i_star
            let Z_set := (Finset.Icc 1 Bd).filter (isProdOn (I.erase i_star))
            let T_set := (Finset.Icc 1 Bd).filter (isProdOn (Jp \ I))
            let V_out := ∏ j ∈ Jp \ I, V_j j
            let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
              (fun b => c / b)
            let badT := fun (Tf : ℕ) =>
              ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
                d₁ * Z₁ ≠ d₂ * Z₂ ∧
                distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
                  100 * Real.exp (-lam_star)
            ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
        let K_T := fun (u u' : (ℕ × ℕ) × ℕ) =>
          let d := Nat.gcd u.2 u'.2
          let b := u.2 / d
          let a := u'.2 / d
          let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
          if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
            (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
              η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
              hw a * star (hw b) * H_min (detv / (d : ℤ)) a b
          else 0
        let K_A := fun (α : ℕ) (u u' : (ℕ × ℕ) × ℕ) =>
          if goodState u.2 (r_fib α u.1) ∧ goodState u'.2 (r_fib α u'.1) then K_T u u' else 0
        let f_D := fun (u : (ℕ × ℕ) × ℕ) =>
          if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
            αc (u.1.1 / u.2) * β u.1.2
          else 0
        let pairT : ℂ :=
          ∑ α ∈ Finset.range N.natAbs, (κ_J : ℂ) *
            ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f_D u) * K_T u u' * f_D u'
        let pairA : ℂ :=
          ∑ α ∈ Finset.range N.natAbs, (κ_J : ℂ) *
            ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f_D u) * K_A α u u' * f_D u'
        ‖pairT - pairA‖ ≤ 1 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E := by
  classical
  obtain ⟨H₉, hH₉, hnum⟩ := KcShiftSharp.Bad.L9_choose (ι := ι) (θ₂ := θ₂) (ϱ := ϱ) (A₀ := A₀)
    (C := C) (E := E) (c₀ := c₀) (C_F := C_F) (B₀ := B₀) (k := k) hθ₂ hι hsum hϱ1 hA₀ hk hC hE
    hc₀ hC_F hB₀
  refine ⟨max X₇ H₉, le_trans hH₉ (le_max_right _ _), fun X hH => ?_⟩
  have hH7 : X₇ ≤ X := le_trans (le_max_left _ _) hH
  have hH9 : H₉ ≤ X := le_trans (le_max_right _ _) hH
  have hH4 : 4 ≤ X := le_trans hH₉ hH9
  obtain ⟨h20, hθL, hYD⟩ := hnum X hH9
  refine ⟨h20, hθL, ?_⟩
  intro N hN hNX Bd hBd Λ Jp T K hJp hT hKθ L z J inInt P_j V_j V isActiveProd isProdCard
    M N₀ M₁ M₂ N₁ N₂ Y D hM_lo hN₀_lo hM1 hM12 hM2 hN01 hN12 hN2 hY1 hHYMN
    hAY_ne hD1 hD_hi αc β hα hβ hw hhw A_Y I_M I_N M_arc m_arc H_min κ_J B_D inFiber S_fiber r_fib
    distInt isProdOn goodState K_T K_A f_D pairT pairA
  have hK0 : 0 ≤ K :=
    le_trans (Finset.sum_nonneg (fun j _ => by linarith [hJp.lo j, hJp.T40])) hJp.sum
  obtain ⟨a₀, ha₀⟩ := hAY_ne
  obtain ⟨ha₀I, ha₀P⟩ := Finset.mem_filter.1 ha₀
  obtain ⟨-, -, -, haT, haK⟩ := KcThm26.BadB.Sh.activeProd_props hH4 hk hJp ha₀P
  obtain ⟨hYa1, hYa2⟩ := Finset.mem_Icc.1 ha₀I
  have hYa1' : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast hYa1
  have hYa2' : (a₀ : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast hYa2
  have hY_lo : Real.exp T / 4 ≤ (Y : ℝ) := by linarith
  have hY_hi : (Y : ℝ) ≤ Real.exp K := hYa1'.trans haK
  obtain ⟨hS32, hG10, hfinal⟩ := hYD T K hT hK0 hKθ Y D hY1 hY_lo hY_hi hD1 hD_hi
  obtain ⟨hVj, hV_lo, _hV_hi⟩ := KcThm26.BadB.Sh.Vj_bounds hH4 hN hNX hBd hJp
  have hVj' : ∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j := fun j hj => (hVj j hj).1
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  have hL1 : (1 : ℝ) < L := KcThm26.BadB.Sh.one_lt_log_of_four_le hH4
  have hLpos : (0 : ℝ) < L := by linarith
  have hH1r : (1 : ℝ) ≤ X ^ δ :=
    Real.one_le_rpow (by linarith) hδ0.le
  have hM1' : 1 ≤ M := by
    have h2 : (1 : ℝ) ≤ (M : ℝ) := hH1r.trans hM_lo
    exact_mod_cast h2
  obtain ⟨G, hG_def⟩ : ∃ G : ℕ, G = ⌈X ^ (c₀ / 2)⌉₊ := ⟨_, rfl⟩
  have hHc : (0 : ℝ) < X ^ (c₀ / 2) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hG_lo : X ^ (c₀ / 2) ≤ (G : ℝ) := by rw [hG_def]; exact Nat.le_ceil _
  have hG_hi : (G : ℝ) ≤ X ^ (c₀ / 2) + 1 := by
    rw [hG_def]; exact (Nat.ceil_lt_add_one hHc.le).le
  have hG1 : 1 ≤ G := by rw [hG_def]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hHc).ne'
  have hG10' : ((10 * D * Y : ℕ) : ℝ) ≤ (G : ℝ) := hG10.trans hG_lo
  have hκ_nn : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hVpos.le _)
  have hF : 0 ≤ L ^ C * L ^ C := by positivity
  let w : ℕ → ((ℕ × ℕ) × ℕ) → ℝ := fun α u =>
    if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1) then 1 else 0
  have hw0 : ∀ α u, 0 ≤ w α u := by
    intro α u
    show 0 ≤ (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  have hw1 : ∀ α u, w α u ≤ 1 := by
    intro α u
    show (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  have hwsupp : ∀ α u, w α u ≠ 0 →
      (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N ∧ ¬ goodState u.2 (r_fib α u.1) := by
    intro α u h
    by_contra hc
    apply h
    show (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0) = 0
    rw [ite_eq_right (fun h' => hc ⟨h'.1.1, h'.1.2, h'.2⟩)]
  have hwf : ∀ α u, f_D u ≠ 0 → ¬ goodState u.2 (r_fib α u.1) → 1 ≤ w α u := by
    intro α u hf hg
    have hc : (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N := by
      by_contra hc
      apply hf
      show (if (u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N then
        αc (u.1.1 / u.2) * β u.1.2 else 0) = 0
      rw [ite_eq_right hc]
    show 1 ≤ (if ((u.1.1 / u.2) ∈ I_M ∧ u.1.2 ∈ I_N) ∧ ¬ goodState u.2 (r_fib α u.1)
      then (1 : ℝ) else 0)
    rw [ite_eq_left ⟨hc, hg⟩]
  have hf : ∀ u, ‖f_D u‖ ≤ L ^ C * L ^ C := fun u => KcThm26.BadB.L1b_fD_norm hF (fun m n => by
    rw [norm_mul]; exact mul_le_mul (hα m) (hβ n) (norm_nonneg _) (Real.rpow_nonneg hLpos.le _)) u
  have hHsym : ∀ t a b, H_min (-t) b a = star (H_min t a b) := fun t a b =>
    KcThm26.BadB.Sh.H_min_conj_symm (N := N) (Y := Y) (m_arc := m_arc) hψ_even t a b
  let K0 := fun (u u' : (ℕ × ℕ) × ℕ) =>
    let d := Nat.gcd u.2 u'.2
    let b := u.2 / d
    let a := u'.2 / d
    let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
    if b ∈ A_Y ∧ a ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
      (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
        η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
        H_min (detv / (d : ℤ)) a b
    else 0
  have hK0s : ∀ u u', K0 u' u = star (K0 u u') := fun u u' =>
    KcThm26.BadB.L1c_KT_symm (J := J) (k := k) (D := D) (Y := Y) (V := V) (η := η)
      (A_Y := A_Y) hD1 hHsym u u'
  have hKn : ∀ u u', ‖K_T u u'‖ =
      ‖hw (u'.2 / Nat.gcd u.2 u'.2)‖ * ‖hw (u.2 / Nat.gcd u.2 u'.2)‖ * ‖K0 u u'‖ := by
    intro u u'
    simp only [K_T, K0]
    split_ifs
    · simp only [norm_mul, norm_star]; ring
    · simp
  have hKle : ∀ u u', ‖K_T u u'‖ ≤ ‖K0 u u'‖ := by
    intro u u'
    rw [hKn]
    have h1 := hhw (u'.2 / Nat.gcd u.2 u'.2)
    have h2 := hhw (u.2 / Nat.gcd u.2 u'.2)
    have h3 := norm_nonneg (K0 u u')
    have h4 : ‖hw (u'.2 / Nat.gcd u.2 u'.2)‖ * ‖hw (u.2 / Nat.gcd u.2 u'.2)‖ ≤ 1 := by
      nlinarith [norm_nonneg (hw (u'.2 / Nat.gcd u.2 u'.2)), norm_nonneg (hw (u.2 / Nat.gcd u.2 u'.2))]
    nlinarith [norm_nonneg (hw (u'.2 / Nat.gcd u.2 u'.2)), norm_nonneg (hw (u.2 / Nat.gcd u.2 u'.2))]
  have hK : ∀ u u', ‖K_T u' u‖ = ‖K_T u u'‖ := by
    intro u u'
    rw [hKn, hKn, hK0s, norm_star, Nat.gcd_comm]
    ring
  have h1 := KcThm26.BadB.L1_reduction (Finset.range N.natAbs) S_fiber κ_J (L ^ C * L ^ C) hκ_nn hF
    f_D K_T K_A (fun α u => goodState u.2 (r_fib α u.1)) w hf hK
    (fun α u u' h₁ h₂ => ite_eq_left ⟨h₁, h₂⟩) (fun α u u' h => ite_eq_right h) hw0 hwf
  have h4 := KcShiftSharp.Bad.L4_reindex (ι := ι) (ζ := ζ) (X := X) (N := N) (Bd := Bd) (k := k)
    (A₀ := A₀) (η := η) (ψ := ψ) (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁)
    (N₂ := N₂) (Y := Y) (D := D) (G := G) hH4 hN hk hA₀ hY1 hD1 hM1' hη01 hψ0 hψ01 hJp hVpos w
    hw0 hw1 hwsupp
  have h8 := KcShiftSharp.Bad.L8_sum (ι := ι) (ζ := ζ) (δ := δ) (X := X) (N := N) (Bd := Bd)
    (k := k) (A₀ := A₀) (η := η) (ψ := ψ) (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M₁) (M₂ := M₂)
    (N₁ := N₁) (N₂ := N₂) (Y := Y) (D := D) (G := G) hH4 hBd hk hA₀ hc₀ hC_F
    (hcell X hH7 N hN hNX) hY1 hD1 hG1 hM_lo hN₀_lo hHYMN hJp hVj' hJp.KL hY_hi hG10' hS32
  have h9 := hfinal G V κ_J hG_lo hG_hi hV_lo hκ_nn le_rfl
  have hX : 0 ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by positivity
  have hP : κ_J * ∑ α ∈ Finset.range N.natAbs, ∑ u ∈ S_fiber α, w α u * ∑ u' ∈ S_fiber α, ‖K0 u u'‖ ≤
      (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
        KcShiftSharp.Bad.PhiBS X k J Y D G T K A₀ c₀ C_F V κ_J := le_trans h4 h8
  calc ‖pairT - pairA‖
      ≤ 2 * (L ^ C * L ^ C) ^ 2 * (κ_J * ∑ α ∈ Finset.range N.natAbs, ∑ u ∈ S_fiber α,
          w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖) := h1
    _ ≤ 2 * (L ^ C * L ^ C) ^ 2 * (κ_J * ∑ α ∈ Finset.range N.natAbs, ∑ u ∈ S_fiber α,
          w α u * ∑ u' ∈ S_fiber α, ‖K0 u u'‖) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hκ_nn) (by positivity)
        refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun u _ => ?_
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u' _ => hKle u u') (hw0 α u)
    _ ≤ 2 * (L ^ C * L ^ C) ^ 2 * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
          KcShiftSharp.Bad.PhiBS X k J Y D G T K A₀ c₀ C_F V κ_J) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
    _ = ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (2 * (L ^ C * L ^ C) ^ 2 * KcShiftSharp.Bad.PhiBS X k J Y D G T K A₀ c₀ C_F V κ_J) := by ring
    _ ≤ ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) * (1 / L ^ E) :=
        mul_le_mul_of_nonneg_left h9 hX
    _ = 1 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E := by ring

lemma mem_markSetR_iff {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {i : Fin k} {ℓ : ℕ} :
    ℓ ∈ KcShiftReg.markSetR x N k lam i ↔
      (1 ≤ ℓ ∧ ℓ ≤ Nat.floor (5 * x) + N.natAbs) ∧ Nat.Prime ℓ ∧
      Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
      (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs) := by
  unfold KcShiftReg.markSetR
  rw [Finset.mem_filter, Finset.mem_Icc]

lemma inInt_iff_markR {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {j : ℕ} (hj : j < k)
    (h2 : 2 * lam (j + 1) ≤ Real.log x) (hx : 0 < x) (p : ℕ) :
    (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ↔
      p ∈ KcShiftReg.markSetR x N k lam ⟨j, hj⟩ := by
  rw [mem_markSetR_iff, KcThm26.BadB.LamExt_lt hj]
  constructor
  · rintro ⟨hp, hndvd, h1, h2'⟩
    refine ⟨⟨hp.one_lt.le, ?_⟩, hp, h1, h2', hndvd⟩
    have : (p : ℝ) ≤ 5 * x := by
      calc (p : ℝ) ≤ Real.exp (2 * lam (j + 1)) := h2'
        _ ≤ Real.exp (Real.log x) := Real.exp_le_exp.2 h2
        _ = x := Real.exp_log hx
        _ ≤ 5 * x := by linarith
    have hfl : p ≤ Nat.floor (5 * x) := Nat.le_floor this
    omega
  · rintro ⟨-, hp, h1, h2', hndvd⟩
    exact ⟨hp, hndvd, h1, h2'⟩

lemma prodOnR_iff {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (inI : ℕ → ℕ → Prop)
    (hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ), inI j p ↔ p ∈ KcShiftReg.markSetR x N k lam ⟨j, hj⟩)
    (U : Finset (Fin k)) (n : ℕ) :
    (∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ KcShiftReg.markSetR x N k lam i) ∧ n = ∏ i ∈ U, f i) ↔
      (∃ g : ℕ → ℕ, (∀ j ∈ U.map Fin.valEmbedding, inI j (g j)) ∧
        n = ∏ j ∈ U.map Fin.valEmbedding, g j) := by
  classical
  constructor
  · rintro ⟨f, hf, hn⟩
    refine ⟨fun j => if h : j < k then f ⟨j, h⟩ else 0, ?_, ?_⟩
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
      have := (hP i.val i.isLt (f i)).2 (hf i hi)
      simpa [Fin.valEmbedding, i.isLt] using this
    · rw [hn, Finset.prod_map]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [Fin.valEmbedding, i.isLt]
  · rintro ⟨g, hg, hn⟩
    refine ⟨fun i => g i.val, ?_, ?_⟩
    · intro i hi
      exact (hP i.val i.isLt (g i.val)).1 (hg _ (Finset.mem_map_of_mem _ hi))
    · rw [hn, Finset.prod_map]
      rfl

lemma prodCardR_iff {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (P_j : ℕ → Finset ℕ)
    (hP : ∀ (j : ℕ) (hj : j < k), P_j j = KcShiftReg.markSetR x N k lam ⟨j, hj⟩) (m c : ℕ) :
    (∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (KcShiftReg.markSetR x N k lam i).powersetCard m) ∧
        c = ∏ i, ∏ p ∈ S i, p) ↔
      (∃ S : ℕ → Finset ℕ, (∀ j ∈ Finset.range k, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Finset.range k, ∏ p ∈ S j, p) := by
  classical
  constructor
  · rintro ⟨S, hS, hc⟩
    refine ⟨fun j => if h : j < k then S ⟨j, h⟩ else ∅, ?_, ?_⟩
    · intro j hj
      have hj' := Finset.mem_range.1 hj
      simp only [hj', dite_true]
      rw [hP j hj']
      exact hS _
    · rw [hc, ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [i.isLt]
  · rintro ⟨S, hS, hc⟩
    refine ⟨fun i => S i.val, ?_, ?_⟩
    · intro i
      have := hS i.val (Finset.mem_range.2 i.isLt)
      rwa [hP i.val i.isLt] at this
    · rw [hc, ← Fin.prod_univ_eq_prod_range (fun j => ∏ p ∈ S j, p) k]

open Classical in
lemma goodR_iff {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ↔
        p ∈ KcShiftReg.markSetR x N k lam ⟨j, hj⟩)
    (A_Y : Finset ℕ) (_Y D c : ℕ) (r : ℝ) :
    let P := KcShiftReg.markSetR x N k lam
    let V_i := fun i : Fin k => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
    let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
    let isProdOn := fun (U : Finset (Fin k)) (n : ℕ) =>
      ∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ P i) ∧ n = ∏ i ∈ U, f i
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧
        Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)
    let P_j := fun j : ℕ => (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let isProdOn' := fun (U : Finset ℕ) (n : ℕ) =>
      ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
    ((∀ I : Finset (Fin k), ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := lam ((i_star : ℕ) + 1)
        let Z_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
          (isProdOn (I.erase i_star))
        let T_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
          (isProdOn (Finset.univ \ I))
        let V_out := ∏ i ∈ Finset.univ \ I, V_i i
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4)) ↔
      (∀ I ∈ (Finset.range k).powerset, ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := KcThm26.BadB.LamExt k lam i_star
        let Z_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
          (isProdOn' (I.erase i_star))
        let T_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
          (isProdOn' (Finset.range k \ I))
        let V_out := ∏ j ∈ Finset.range k \ I, V_j j
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))) := by
  intro P V_i distInt isProdOn inInt P_j V_j isProdOn'
  have hPeq : ∀ (j : ℕ) (hj : j < k), P_j j = P ⟨j, hj⟩ := by
    intro j hj
    ext p
    constructor
    · intro hp
      exact (hP j hj p).1 (Finset.mem_filter.1 hp).2
    · intro hp
      have h2 := (hP j hj p).2 hp
      have h3 := (mem_markSetR_iff.1 hp).1
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 h3, h2⟩
  have hprod : ∀ (U : Finset (Fin k)) (n : ℕ),
      isProdOn U n ↔ isProdOn' (U.map Fin.valEmbedding) n := fun U n => prodOnR_iff inInt hP U n
  have hone : ∀ (I : Finset (Fin k)) (hI : I.Nonempty),
      let i_star := I.max' hI
      (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (isProdOn (I.erase i_star)) =
          (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
            (isProdOn' ((I.map Fin.valEmbedding).erase (i_star : ℕ))) ∧
        (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (isProdOn (Finset.univ \ I)) =
          (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
            (isProdOn' (Finset.range k \ I.map Fin.valEmbedding)) ∧
        ∏ i ∈ Finset.univ \ I, V_i i = ∏ j ∈ Finset.range k \ I.map Fin.valEmbedding, V_j j ∧
        lam ((i_star : ℕ) + 1) = KcThm26.BadB.LamExt k lam (i_star : ℕ) := by
    intro I hI i_star
    refine ⟨?_, ?_, ?_, (KcThm26.BadB.LamExt_lt i_star.isLt).symm⟩
    · apply Finset.filter_congr
      intro n _
      rw [hprod, KcThm26.BadB.map_erase_val]
    · apply Finset.filter_congr
      intro n _
      rw [hprod, KcThm26.BadB.map_sdiff_val]
    · rw [← KcThm26.BadB.map_sdiff_val, Finset.prod_map]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      show V_i i = V_j (i : ℕ)
      simp only [V_i, V_j]
      rw [hPeq i.val i.isLt]
  constructor
  · intro h I' hI' hne
    obtain ⟨I, rfl⟩ := KcThm26.BadB.exists_map_val (k := k) I' (Finset.mem_powerset.1 hI')
    have hIne : I.Nonempty := Finset.map_nonempty.1 hne
    have hmax : (I.map Fin.valEmbedding).max' hne = ((I.max' hIne : Fin k) : ℕ) :=
      KcThm26.BadB.max'_map_val I hIne
    obtain ⟨hZ, hT, hV, hl⟩ := hone I hIne
    have h1 := h I hIne
    simp only [] at h1 ⊢
    rw [hmax]
    rw [hZ, hT, hV, hl] at h1
    exact h1
  · intro h I hI
    have hne : (I.map Fin.valEmbedding).Nonempty := Finset.map_nonempty.2 hI
    have hmax : (I.map Fin.valEmbedding).max' hne = ((I.max' hI : Fin k) : ℕ) :=
      KcThm26.BadB.max'_map_val I hI
    obtain ⟨hZ, hT, hV, hl⟩ := hone I hI
    have h1 := h (I.map Fin.valEmbedding) (Finset.mem_powerset.2 (by
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hj
      exact Finset.mem_range.2 i.isLt)) hne
    simp only [] at h1 ⊢
    rw [hmax] at h1
    rw [hZ, hT, hV, hl]
    exact h1

open Classical in
lemma goodStateR_iff_core {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ↔
        p ∈ KcShiftReg.markSetR x N k lam ⟨j, hj⟩)
    (Y D c : ℕ) (r : ℝ)
    {A_Y : Finset ℕ} (hAY : KcShiftReg.AYR x N k lam Y = A_Y) :
    KcShiftReg.goodStateR x N k lam D Y c r ↔
      (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
        ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
          (Y : ℝ) ^ (-(51 : ℝ) / 100) <
            |(l : ℝ) * ((c / b : ℕ) : ℝ) * r - (round ((l : ℝ) * ((c / b : ℕ) : ℝ) * r) : ℝ)|) ∧
      (∀ I ∈ (Finset.range k).powerset, ∀ hI : I.Nonempty,
        let i_star := I.max' hI
        let lam_star := KcThm26.BadB.LamExt k lam i_star
        let inInt := fun j p : ℕ =>
          p.Prime ∧ ¬ p ∣ N.natAbs ∧
            Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)
        let P_j := fun j : ℕ => (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (inInt j)
        let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
        let isProdOn' := fun (U : Finset ℕ) (n : ℕ) =>
          ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
        let Z_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
          (isProdOn' (I.erase i_star))
        let T_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
          (isProdOn' (Finset.range k \ I))
        let V_out := ∏ j ∈ Finset.range k \ I, V_j j
        let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
          (fun b => c / b)
        let badT := fun (Tf : ℕ) =>
          ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
            d₁ * Z₁ ≠ d₂ * Z₂ ∧
            |(((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r -
              (round ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) : ℝ)| <
              100 * Real.exp (-lam_star)
        ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4)) := by
  subst hAY
  unfold KcShiftReg.goodStateR
  refine and_congr ?_ ?_
  · refine forall_congr' fun b => ?_
    have hbf : c.divisors.filter (fun b => b ∈ KcShiftReg.AYR x N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D) =
        c.divisors.filter (fun b => b ∈ KcShiftReg.AYR x N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D) :=
      Finset.filter_congr fun _ _ => Iff.rfl
    exact imp_congr (by rw [hbf]) (forall_congr' fun l => imp_congr Iff.rfl Iff.rfl)
  · refine Iff.trans ?_ (goodR_iff hP (KcShiftReg.AYR x N k lam Y) Y D c r)
    refine forall_congr' fun I => forall_congr' fun hI => ?_
    refine iff_of_eq (congrArg (· ≤ Real.exp (-lam ((I.max' hI : ℕ) + 1) / 4)) ?_)
    refine Finset.sum_congr ?_ fun _ _ => rfl
    refine Finset.ext fun Tf => ?_
    simp only [Finset.mem_filter, KcShiftReg.isProdOnR, KcShiftTII.distInt]

lemma inAR_iff_prod_r {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcShiftReg.markSetR x N k lam i) (KcShiftReg.markSetR x N k lam j))
    (a : ℕ) :
    KcShiftReg.InAR x N k lam a ↔
      ∃ f : Fin k → ℕ, (∀ i, f i ∈ KcShiftReg.markSetR x N k lam i) ∧ a = ∏ i, f i := by
  classical
  have hinj_of : ∀ f : Fin k → ℕ, (∀ i, f i ∈ KcShiftReg.markSetR x N k lam i) →
      Function.Injective f := by
    intro f hf i j hfij
    by_contra hne
    have hd := hdisj i j hne
    have hi := hf i
    rw [hfij] at hi
    exact Finset.disjoint_left.mp hd hi (hf j)
  constructor
  · rintro ⟨hsq, hcard, hone⟩
    have hex : ∀ i : Fin k, ∃ y,
        a.primeFactors.filter (fun ℓ => ℓ ∈ KcShiftReg.markSetR x N k lam i) = {y} :=
      fun i => Finset.card_eq_one.mp (by convert hone i)
    choose f hf using hex
    have hfmem : ∀ i, f i ∈ a.primeFactors ∧ f i ∈ KcShiftReg.markSetR x N k lam i := by
      intro i
      have : f i ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ KcShiftReg.markSetR x N k lam i) := by
        rw [hf i]; exact Finset.mem_singleton_self _
      exact Finset.mem_filter.mp this
    have hinj := hinj_of f (fun i => (hfmem i).2)
    have hsub : Finset.univ.image f ⊆ a.primeFactors := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact (hfmem i).1
    have hcardim : (Finset.univ.image f).card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have heq : Finset.univ.image f = a.primeFactors :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcardim, hcard])
    refine ⟨f, fun i => (hfmem i).2, ?_⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq, ← heq, Finset.prod_image]
    intro y _ z _ hyz
    exact hinj hyz
  · rintro ⟨f, hf, rfl⟩
    have hinj := hinj_of f hf
    have hprime : ∀ i ∈ (Finset.univ : Finset (Fin k)), (f i).Prime :=
      fun i _ => (mem_markSetR_iff.mp (hf i)).2.1
    obtain ⟨hsq, hpf⟩ := KcThm26.BadB.squarefree_prod_distinct_primes Finset.univ f hprime
      (hinj.injOn)
    refine ⟨hsq, ?_, ?_⟩
    · rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro i
      rw [Finset.card_eq_one]
      refine ⟨f i, ?_⟩
      ext y
      rw [hpf, Finset.mem_filter, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ⟨⟨j, _, rfl⟩, hj⟩
        by_contra hne
        have hji : j ≠ i := fun h => hne (h ▸ rfl)
        exact Finset.disjoint_left.mp (hdisj j i hji) (hf j) hj
      · rintro rfl
        exact ⟨⟨i, Finset.mem_univ _, rfl⟩, hf i⟩

lemma inAR_iff_old_r {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcShiftReg.markSetR x N k lam i) (KcShiftReg.markSetR x N k lam j))
    (hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ↔
        p ∈ KcShiftReg.markSetR x N k lam ⟨j, hj⟩)
    (a : ℕ) :
    KcShiftReg.InAR x N k lam a ↔ ∃ f : ℕ → ℕ, (∀ j ∈ Finset.range k,
        (f j).Prime ∧ ¬ f j ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (f j : ℝ) ∧
          (f j : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ∧
        a = ∏ j ∈ Finset.range k, f j := by
  rw [inAR_iff_prod_r hdisj a, ← KcThm26.BadB.map_univ_range]
  rw [← prodOnR_iff (fun j p => p.Prime ∧ ¬ p ∣ N.natAbs ∧
        Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) hP Finset.univ a]
  simp only [Finset.mem_univ, true_implies]

lemma VmassR_eq_r {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ↔
        p ∈ KcShiftReg.markSetR x N k lam ⟨j, hj⟩) :
    KcShiftReg.VmassR x N k lam = ∏ j ∈ Finset.range k,
      ∑ p ∈ (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun p : ℕ =>
        p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)), (1 : ℝ) / (p : ℝ) := by
  classical
  unfold KcShiftReg.VmassR
  rw [← Fin.prod_univ_eq_prod_range (fun j =>
    ∑ p ∈ (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)), (1 : ℝ) / (p : ℝ)) k]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  constructor
  · intro hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨(mem_markSetR_iff.1 hp).1, (hP i.val i.isLt p).2 hp⟩
  · intro hp
    rw [Finset.mem_filter] at hp
    exact (hP i.val i.isLt p).1 hp.2

end KcShiftReg.BadR

open Classical KcShiftTII KcShiftSharp KcShiftReg in
set_option maxHeartbeats 4000000 in
theorem KcShiftReg.minBadR : KcShiftReg.MinBadRStmt := by
  intro θ θ₂ ζ ι ϱ C E t k hPR η ψ hη hψ
  have hPF := paramHypR_facts hPR
  obtain ⟨hθ0, hθh, hθ₂, hθ₂h, _hθζ, _hζ1, _hζ56, hι, hsum, hϱ_lt, hC, hE, _hF0, hk, _, _, _⟩ := hPR
  have hδ0 : 0 < deltaR θ := hPF.2.2.1
  have hδ1 : deltaR θ ≤ 1 / 2 := by linarith [hPF.2.2.2.1]
  have hA₀ : 0 < A0R t := by linarith [hPF.2.2.2.2.2.2.2.2.2.2.2.1]
  have hB₀2 : 2 ≤ B0R θ ι C E t k := by linarith [hPF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hB₀' : 50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A0R t + 3) ≤ B0R θ ι C E t k :=
    hPF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨c₀, C_F, hc₀, hC_F, X₇, _hX₇1, hcell⟩ :=
    KcShiftReg.BadR.cellProp_reg C1.fiberEquiShift hδ0
  obtain ⟨X₀, _hX₀, hcore⟩ := KcShiftReg.BadR.bad_core_reg (ι := ι) (ζ := ζ) (δ := deltaR θ)
    (η := η) (ψ := ψ) (E := E + 1) hc₀ hC_F hcell hθ₂ hι hsum (by linarith) hA₀ hk hC
    (by linarith) hη.2.2 hψ.2.2.1 hψ.2.2.2.1 hψ.2.2.2.2 hB₀' hδ0 hδ1
  refine ⟨1, one_pos, max X₀ 3, le_max_right _ _, ?_⟩
  intro x hx N hN hNθ lam hF M₁ M₂ a b c₂ d₂ Y D hMR hMa hb hMc hd α βc hα hβc h hh
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hxX₀ : X₀ ≤ x := le_trans (le_max_left _ _) hx
  obtain ⟨h20, hθL, hc⟩ := hcore x hxX₀
  obtain ⟨hM₁, hM₂, hX34, _hX1, hY1, hAYne, hD1, _hDlo, hDhi⟩ := hMR
  set L := Real.log x with hLdef
  have hL1 : 1 < L := by
    have := Real.add_one_le_exp (20 : ℝ); linarith
  have hLpos : 0 < L := by linarith
  have hNX : (N.natAbs : ℝ) ≤ x := by
    calc (N.natAbs : ℝ) ≤ x ^ θ := hNθ
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  by_cases hab : a ≤ b ∧ c₂ ≤ d₂
  swap
  · have hf0 : ∀ u, fDR x N ζ a b c₂ d₂ (fun m => star (α m)) βc u = 0 := by
      intro u
      unfold fDR
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      exfalso
      apply hab
      obtain ⟨h1', -⟩ := Finset.mem_filter.1 h1
      obtain ⟨h11, h12⟩ := Finset.mem_Ioc.1 h1'
      obtain ⟨h21, h22⟩ := Finset.mem_Ioc.1 h2
      exact ⟨by omega, by omega⟩
    have hT0 : pairTDR x N k lam η ψ (A0R t) ζ ι h M₁ M₂ a b c₂ d₂ Y α βc D = 0 := by
      simp only [pairTDR, hf0, star_zero, zero_mul, mul_zero, Finset.sum_const_zero]
    have hA0 : pairADSR x N k lam η ψ (A0R t) ζ ι h M₁ M₂ a b c₂ d₂ Y α βc D = 0 := by
      simp only [pairADSR, hf0, star_zero, zero_mul, mul_zero, Finset.sum_const_zero]
    rw [hT0, hA0, sub_zero, norm_zero]
    have : (0 : ℝ) ≤ (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * L ^ (-(E + 1)) := by positivity
    linarith
  obtain ⟨hab', hcd⟩ := hab
  obtain ⟨hMH, hK⟩ := KcThm26.BadB.Sh.MHs_of_family hF hB₀2 hθ₂h hk h20 hθL
  have hBd : x ≤ ((Nat.floor (5 * x) + N.natAbs : ℕ) : ℝ) := by
    have h1 := Nat.lt_floor_add_one (5 * x)
    push_cast
    have h2 : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
    linarith
  have hB0 : 0 < B0R θ ι C E t k := by linarith
  have hP' : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ↔
        p ∈ markSetR x N k lam ⟨j, hj⟩ := by
    intro j hj p
    apply KcShiftReg.BadR.inInt_iff_markR hj _ hxpos
    have h1 := hMH.le_K (Finset.mem_range.2 hj)
    rw [KcThm26.BadB.LamExt_lt hj] at h1
    exact h1.trans hMH.KL
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetR x N k lam i) (markSetR x N k lam j) :=
    fun i j hij => markSetR_disjoint hF hB0 hL1 hij
  have hA' := fun a => (KcShiftReg.BadR.inAR_iff_old_r hdisj hP' a).symm
  have hV := (KcShiftReg.BadR.VmassR_eq_r hP').symm
  have hPC := fun m c => (KcShiftReg.BadR.prodCardR_iff (x := x) (N := N) (k := k) (lam := lam)
    (fun j => (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)))
    (fun j hj => by
      ext p
      rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨-, hp⟩; exact (hP' j hj p).1 hp
      · intro hp; exact ⟨(KcShiftReg.BadR.mem_markSetR_iff.1 hp).1, (hP' j hj p).2 hp⟩) m c).symm
  have hG := fun A Y D c r => (KcShiftReg.BadR.goodR_iff hP' A Y D c r).symm
  dsimp only at hG
  have hNYM : (N.natAbs : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) := by
    have hY1r : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
    have hx34 : (N.natAbs : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
      hNθ.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
    have h0 : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
    have h5 : (M₁ : ℝ) * (M₂ : ℝ) ≤ (Y : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hY1r h0
      linarith
    calc (N.natAbs : ℝ) ≤ x ^ (3 / 4 : ℝ) := hx34
      _ ≤ (M₁ : ℝ) * (M₂ : ℝ) := hX34
      _ ≤ (Y : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) := h5
      _ = (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) := by ring
  have hAY' : ((Finset.Icc Y (4 * Y)).filter (fun a => ∃ f : ℕ → ℕ, (∀ j ∈ Finset.range k,
        (f j).Prime ∧ ¬ f j ∣ N.natAbs ∧ Real.exp (KcThm26.BadB.LamExt k lam j) < (f j : ℝ) ∧
          (f j : ℝ) ≤ Real.exp (2 * KcThm26.BadB.LamExt k lam j)) ∧
            a = ∏ j ∈ Finset.range k, f j)).Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hAYne
    refine ⟨a₀, ?_⟩
    unfold AYR at ha₀
    rw [Finset.mem_filter] at ha₀ ⊢
    exact ⟨ha₀.1, (hA' a₀).2 ha₀.2⟩
  have hα_star : ∀ m, ‖star (α m)‖ ≤ L ^ C := fun m => by rw [norm_star]; exact hα m
  have key := hc N hN hNX (Nat.floor (5 * x) + N.natAbs) hBd (KcThm26.BadB.LamExt k lam)
    (Finset.range k) (lam 1) _ hMH hF.1 hK M₁ M₂ a b c₂ d₂ Y D hM₁ hM₂ hMa hab' hb hMc hcd hd
    hY1 hNYM hAY' hD1 hDhi (fun m => star (α m)) βc hα_star hβc h hh
  dsimp only at key
  simp only [hA', hV, hPC] at key
  have hAYeq : AYR x N k lam Y = (Finset.Icc Y (4 * Y)).filter (fun y => InAR x N k lam y) := by
    unfold AYR; exact Finset.filter_congr (fun _ _ => Iff.rfl)
  have hgood := fun c r => KcShiftReg.BadR.goodStateR_iff_core hP' Y D c r hAYeq
  dsimp only at hgood
  have hfin : ‖pairTDR x N k lam η ψ (A0R t) ζ ι h M₁ M₂ a b c₂ d₂ Y α βc D -
      pairADSR x N k lam η ψ (A0R t) ζ ι h M₁ M₂ a b c₂ d₂ Y α βc D‖ ≤
      1 * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / L ^ (E + 1) := by
    simp only [pairTDR, pairADSR, KASR, hgood]
    simp only [KTR, fDR, stateSetR, kappaJR, Hmin, minorArcs, majorArcs, boxD, inFiber, rFib,
      isProdCardR, Jpar, hAYeq, ← hLdef]
    convert key using 30
    all_goals first
      | exact Iff.rfl
      | exact Finset.filter_congr fun _ _ => Iff.rfl
  calc ‖pairTDR x N k lam η ψ (A0R t) ζ ι h M₁ M₂ a b c₂ d₂ Y α βc D -
        pairADSR x N k lam η ψ (A0R t) ζ ι h M₁ M₂ a b c₂ d₂ Y α βc D‖
      ≤ 1 * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / L ^ (E + 1) := hfin
    _ = 1 * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * L ^ (-(E + 1)) := by
        rw [Real.rpow_neg hLpos.le, div_eq_mul_inv]
