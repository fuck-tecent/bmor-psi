import Mathlib
import Conjectures.Goldbach.KcShiftCor147BilinearPrefixSupremum.Defs
import Conjectures.Goldbach.KcShiftProp148WeightedCountSizeX.Minor.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.SL69
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.SCell
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.STrans

/-!
# Removal of bad states uniformly for size-x shifts (`MinBadXStmt`)

Proves `KcShift148.Minor.minBadX : KcShift148.Minor.MinBadXStmt` uniformly in `|N| <= X / 250`
by reusing `SBase`, `SL14`, `SL5`, `SL69`, `SCell`, and `STrans` directly:
1. `cellProp_of_fiber_unif`: absorbs `τ(|N|)^3` into `(min A B)^(-1/8)` via
   `divisors_completion_loss` at `ε = δ / 48` for `|N| <= X`, yielding `CellProp X N δ (δ/64) C_F`
   with `C_F` independent of `N`.
2. `L4_reindex_unif` and `bad_core_unif`: invokes `L9_choose`, `L1_reduction`, `L4_abstract`,
   and `L8_sum` uniformly in `N` with `|N| <= X` and arbitrary bounded endpoint vector `f`.
3. `minBadX`: bridges `markSetX`, `AYX`, `VmassX`, `stateSetX`, `goodStateX`, `KTX`, `KAX`
   directly to the abstract marks of `SL69`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftCor147

open KcShift148 KcShift148.Minor

open KcShiftTII KcThm26.BadB KcThm26.BadB.Sh

/-! ## Step 1: Uniform per-cell bound from `FiberEquiShiftStmt` -/

open Classical in
private lemma cell_card_le_fiberRegion {N : ℤ} {D Y M N₀ c a G i : ℕ} {j₁ j₀ W : ℤ}
    (hN : N ≠ 0) (hD : 1 ≤ D) (hY : 1 ≤ Y) (hMpos : (0 : ℝ) < M) (hN₀pos : (0 : ℝ) < N₀)
    (hDAB : ((-N).natAbs : ℝ) ≤ ((D : ℝ) * Y * M) * (N₀ : ℝ))
    (hG : 1 ≤ G) (hi : i < G)
    (hW : 32 * (((D : ℝ) * Y * M) + 1) * ((N₀ : ℝ) + 1) ≤ (W : ℝ)) :
    let A : ℝ := (D : ℝ) * Y * M
    let ap : ℕ → ℤ := fun p => if p ∣ c then 1 else j₀
    let bp : ℕ → ℤ := fun p => if p ∣ c then 0 else j₁
    ((((Finset.range N.natAbs) ×ˢ (Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ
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
              (t.2.1 : ℝ) ≤ ((i : ℝ) + 1) / (G : ℝ))).card : ℝ) ≤
    ((KcShiftTII.fiberRegion (-N) A (N₀ : ℝ) 1 16 1 2 ((i : ℝ) / G) (((i : ℝ) + 1) / G)
      (c * a) ap bp W).card : ℝ) := by
  intro A ap bp
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hApos : 0 < A := by
    have : (0 : ℝ) < (D : ℝ) * Y := by positivity
    exact mul_pos this hMpos
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  have hc₁ : (0 : ℝ) ≤ (i : ℝ) / G := by positivity
  have hc₂ : ((i : ℝ) + 1) / G ≤ 1 := by
    rw [div_le_one hGpos]
    have : i + 1 ≤ G := hi
    exact_mod_cast this
  have hM1 : 0 < M := Nat.cast_pos.mp hMpos
  have hDYM : 0 < D * Y * M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hM1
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
  have hmem : ∀ t ∈ T, cellMat N t ∈
      KcShiftTII.fiberRegion (-N) A (N₀ : ℝ) 1 16 1 2 ((i : ℝ) / G) (((i : ℝ) + 1) / G)
        (c * a) ap bp W := by
    intro t ht
    simp only [hTdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc] at ht
    obtain ⟨⟨_htH, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hdvd, hgcd, hcx, hax, hr1, hr2⟩ := ht
    have hxpos : 0 < t.2.1 := lt_of_lt_of_le hDYM hx1
    have hxr : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hxpos
    set z : ℤ := ((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N with hz
    obtain ⟨hzx, _hlt⟩ := inv_props hxpos hgcd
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
      push_cast at this ⊢; linarith only [this]
    have hx2r : ((t.2.1 : ℤ) : ℝ) ≤ A * 16 := by
      have : (t.2.1 : ℝ) ≤ ((16 * D * Y * M : ℕ) : ℝ) := by exact_mod_cast hx2
      push_cast at this ⊢; linarith only [this]
    have hy1r : (N₀ : ℝ) * 1 ≤ ((t.2.2 : ℤ) : ℝ) := by
      have : (N₀ : ℝ) ≤ t.2.2 := by exact_mod_cast hy1
      push_cast; linarith only [this]
    have hy2r : ((t.2.2 : ℤ) : ℝ) ≤ (N₀ : ℝ) * 2 := by
      have : (t.2.2 : ℝ) ≤ ((2 * N₀ : ℕ) : ℝ) := by exact_mod_cast hy2
      push_cast at this ⊢; linarith only [this]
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
    · have : ((-W : ℤ) : ℝ) ≤ (x0 : ℝ) := by push_cast; linarith only [hc'.1]
      exact_mod_cast this
    · exact_mod_cast hc'.2
    · have : ((-W : ℤ) : ℝ) ≤
          (((x0 * (t.2.2 : ℤ) - N) / (t.2.1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith only [hd'.1]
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
  exact_mod_cast Finset.card_le_card_of_injOn (cellMat N) hmem hinj

private lemma cell_tau_absorb {X δ K A : ℝ} {N : ℤ} {N₀ : ℕ}
    (hX : 1 ≤ X) (hN : N ≠ 0) (hNX : (N.natAbs : ℝ) ≤ X) (hδ0 : 0 < δ) (hK : 0 < K)
    (hpay : (N.natAbs.divisors.card : ℝ) * (3 + 2 * Real.log (N.natAbs : ℝ)) ≤
      K * (N.natAbs : ℝ) ^ (δ / 48))
    (hmin : X ^ δ ≤ min A (N₀ : ℝ)) :
    ((-N).natAbs.divisors.card : ℝ) ^ 3 * min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) ≤
      K ^ 3 * X ^ (-(δ / 64)) := by
  have hXpos : (0 : ℝ) < X := by linarith only [hX]
  have hNa1 : 1 ≤ N.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)
  have hNa1r : (1 : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast hNa1
  have hlogN : 1 ≤ 3 + 2 * Real.log (N.natAbs : ℝ) := by
    linarith only [Real.log_nonneg hNa1r]
  have hτ_N : ((-N).natAbs.divisors.card : ℝ) ≤ K * X ^ (δ / 48) := by
    rw [Int.natAbs_neg]
    have h1 : (N.natAbs.divisors.card : ℝ) ≤ K * (N.natAbs : ℝ) ^ (δ / 48) :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hlogN).trans hpay
    have h2 : (N.natAbs : ℝ) ^ (δ / 48) ≤ X ^ (δ / 48) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hNX (by linarith only [hδ0])
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hK.le)
  have hτ3 : ((-N).natAbs.divisors.card : ℝ) ^ 3 ≤ K ^ 3 * X ^ (δ / 16) := by
    calc ((-N).natAbs.divisors.card : ℝ) ^ 3
        ≤ (K * X ^ (δ / 48)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hτ_N 3
      _ = K ^ 3 * (X ^ (δ / 48)) ^ 3 := by ring
      _ = K ^ 3 * X ^ (δ / 16) := by
          rw [← Real.rpow_mul_natCast hXpos.le]; congr 2; push_cast; ring
  have hminX : min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) ≤ X ^ (-(δ / 8)) := by
    calc min A (N₀ : ℝ) ^ (-1 / 8 : ℝ)
        ≤ (X ^ δ) ^ (-1 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hXpos _) hmin (by norm_num)
      _ = X ^ (-(δ / 8)) := by rw [← Real.rpow_mul hXpos.le]; ring_nf
  have hminpos : 0 < min A (N₀ : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hmin
  calc ((-N).natAbs.divisors.card : ℝ) ^ 3 * min A (N₀ : ℝ) ^ (-1 / 8 : ℝ)
      ≤ (K ^ 3 * X ^ (δ / 16)) * X ^ (-(δ / 8)) :=
        mul_le_mul hτ3 hminX (Real.rpow_nonneg hminpos.le _)
          (mul_nonneg (pow_nonneg hK.le _) (Real.rpow_nonneg hXpos.le _))
    _ = K ^ 3 * (X ^ (δ / 16) * X ^ (-(δ / 8))) := by ring
    _ = K ^ 3 * X ^ (δ / 16 + -(δ / 8)) := by rw [← Real.rpow_add hXpos]
    _ ≤ K ^ 3 * X ^ (-(δ / 64)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith only [hδ0]))
          (pow_nonneg hK.le _)

private theorem cellProp_of_fiber_unif (hF : KcShiftTII.FiberEquiShiftStmt) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ c₀ C_F : ℝ, 0 < c₀ ∧ 0 < C_F ∧
      ∀ (X : ℝ) (N : ℤ), 1 ≤ X → N ≠ 0 → (N.natAbs : ℝ) ≤ X →
        CellProp X N δ c₀ C_F := by
  classical
  obtain ⟨C, hC, hmat⟩ := hF
  obtain ⟨K, hK, hpay⟩ :=
    MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.divisors_completion_loss
      (ε := δ / 48) (by positivity)
  refine ⟨δ / 64, C * K ^ 3, by positivity, mul_pos hC (pow_pos hK 3), ?_⟩
  intro X N hX hN hNX D Y M N₀ c a G i j₁ j₀ hD hY hM hN₀ hHDYMN hcsq hasq hca hcH haH hcaH hline hG hi
  have hXpos : (0 : ℝ) < X := by linarith only [hX]
  have hXd : (1 : ℝ) ≤ X ^ δ := Real.one_le_rpow hX hδ0.le
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by linarith only [hXd]) hM
  have hN₀pos : (0 : ℝ) < N₀ := lt_of_lt_of_le (by linarith only [hXd]) hN₀
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  set A : ℝ := (D : ℝ) * Y * M with hAdef
  have hMA : (M : ℝ) ≤ A := by
    have h1 : (1 : ℝ) ≤ (D : ℝ) * Y := by nlinarith only [hDr, hYr]
    nlinarith only [h1, hMpos]
  have hA : X ^ δ ≤ A := hM.trans hMA
  have hApos : 0 < A := by linarith only [hXd, hA]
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
  have hc₁ : (0 : ℝ) ≤ (i : ℝ) / G := div_nonneg (Nat.cast_nonneg _) hGpos.le
  have hc₁₂ : (i : ℝ) / G ≤ ((i : ℝ) + 1) / G :=
    div_le_div_of_nonneg_right (by linarith) hGpos.le
  have hc₂ : ((i : ℝ) + 1) / G ≤ 1 := by
    rw [div_le_one hGpos]
    have : i + 1 ≤ G := hi
    exact_mod_cast this
  have hmin : X ^ δ ≤ min A (N₀ : ℝ) := le_min hA hN₀
  have hminpos : 0 < min A (N₀ : ℝ) := lt_of_lt_of_le (by linarith only [hXd]) hmin
  have hSsmall : ((c * a : ℕ) : ℝ) ≤ min A (N₀ : ℝ) ^ (1 / 64 : ℝ) := by
    refine hcaH.trans ?_
    calc X ^ (δ / 64) = (X ^ δ) ^ (1 / 64 : ℝ) := by
          rw [← Real.rpow_mul hXpos.le]; ring_nf
      _ ≤ min A (N₀ : ℝ) ^ (1 / 64 : ℝ) :=
          Real.rpow_le_rpow (by linarith only [hXd]) hmin (by norm_num)
  have hDAB : ((-N).natAbs : ℝ) ≤ A * (N₀ : ℝ) := by
    rw [Int.natAbs_neg, hAdef]; linarith only [hHDYMN]
  set W : ℤ := 32 * (((D * Y * M : ℕ) : ℤ) + 1) * ((N₀ : ℤ) + 1) with hWdef
  have hW : 32 * (A + 1) * ((N₀ : ℝ) + 1) ≤ (W : ℝ) := by
    rw [hWdef, hAdef]; push_cast; exact le_rfl
  have h := hmat (-N) (c * a) A (N₀ : ℝ) 1 16 1 2 ((i : ℝ) / G) (((i : ℝ) + 1) / G) ap bp W
    (neg_ne_zero.mpr hN) hS1 hApos hN₀pos hDAB hSsq hSH hSsmall hlineF le_rfl (by norm_num)
    le_rfl le_rfl (by norm_num) (by norm_num) hc₁ hc₁₂ hc₂ hW
  have hcard := cell_card_le_fiberRegion (c := c) (a := a) (j₁ := j₁) (j₀ := j₀)
    hN hD hY hMpos hN₀pos hDAB hG hi hW
  have hP := L7_prod_inv_succ_le (c * a) hSsq
  have hP0 : 0 ≤ ∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) :=
    Finset.prod_nonneg (fun _ _ => div_nonneg zero_le_one (by positivity))
  have hcG : ((i : ℝ) + 1) / G - i / G = 1 / G := by field_simp; ring
  have hca_r : ((c * a : ℕ) : ℝ) = (c : ℝ) * a := by push_cast; ring
  have hmain : (6 / Real.pi ^ 2) * (16 - 1) * (2 - 1) * (((i : ℝ) + 1) / G - i / G) *
      (∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)) ≤ 10 / ((G : ℝ) * c * a) := by
    rw [hcG]
    rw [hca_r] at hP
    have hpi0 : 0 < Real.pi ^ 2 := pow_pos Real.pi_pos 2
    have h6 : 6 / Real.pi ^ 2 * (16 - 1) * (2 - 1) ≤ 10 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hpi0]
      nlinarith only [Real.pi_gt_three]
    calc 6 / Real.pi ^ 2 * (16 - 1) * (2 - 1) * (1 / (G : ℝ)) *
          ∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)
        ≤ 10 * (1 / (G : ℝ)) * (1 / ((c : ℝ) * a)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h6 (div_nonneg zero_le_one hGpos.le))
            hP hP0 (mul_nonneg (by norm_num) (div_nonneg zero_le_one hGpos.le))
      _ = 10 / ((G : ℝ) * c * a) := by field_simp
  have hS1r : (1 : ℝ) ≤ ((c * a : ℕ) : ℝ) := by exact_mod_cast hS1
  have hS45 : ((c * a : ℕ) : ℝ) ^ 4 ≤ ((c * a : ℕ) : ℝ) ^ 5 :=
    pow_le_pow_right₀ hS1r (by norm_num)
  have hNa1 : 1 ≤ N.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)
  have hτmin := cell_tau_absorb hX hN hNX hδ0 hK (hpay N.natAbs (by omega)) hmin
  have habs := abs_le.mp h
  have hAN : 0 ≤ A * (N₀ : ℝ) := mul_nonneg hApos.le hN₀pos.le
  calc _
      ≤ ((KcShiftTII.fiberRegion (-N) A (N₀ : ℝ) 1 16 1 2 ((i : ℝ) / G) (((i : ℝ) + 1) / G)
          (c * a) ap bp W).card : ℝ) := hcard
    _ ≤ A * (N₀ : ℝ) * ((6 / Real.pi ^ 2) * (16 - 1) * (2 - 1) * (((i : ℝ) + 1) / G - i / G) *
          (∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1))) +
        C * ((c * a : ℕ) : ℝ) ^ 4 * A * (N₀ : ℝ) * ((-N).natAbs.divisors.card : ℝ) ^ 3 *
          min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) := by linarith only [habs.2]
    _ ≤ A * (N₀ : ℝ) * (10 / ((G : ℝ) * c * a)) +
        A * (N₀ : ℝ) * (C * K ^ 3 * ((c * a : ℕ) : ℝ) ^ 5 * X ^ (-(δ / 64))) := by
        refine le_add_aux (mul_le_mul_of_nonneg_left hmain hAN) ?_
        have e : C * ((c * a : ℕ) : ℝ) ^ 4 * A * (N₀ : ℝ) *
            ((-N).natAbs.divisors.card : ℝ) ^ 3 * min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) =
            A * (N₀ : ℝ) * (C * (((c * a : ℕ) : ℝ) ^ 4 *
              (((-N).natAbs.divisors.card : ℝ) ^ 3 * min A (N₀ : ℝ) ^ (-1 / 8 : ℝ)))) := by ring
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ hAN
        have e2 : C * K ^ 3 * ((c * a : ℕ) : ℝ) ^ 5 * X ^ (-(δ / 64)) =
            C * (((c * a : ℕ) : ℝ) ^ 5 * (K ^ 3 * X ^ (-(δ / 64)))) := by ring
        rw [e2]
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        exact mul_le_mul hS45 hτmin
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hminpos.le _))
          (pow_nonneg (Nat.cast_nonneg _) _)
    _ = (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
        (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
          C * K ^ 3 * ((c * a : ℕ) : ℝ) ^ 5 * X ^ (-(δ / 64))) := by
        rw [hAdef]; ring
where
  le_add_aux {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by linarith only [h1, h2]

/-! ## Step 2: Uniform reindexing (independent of `I_M`, `I_N`) and `bad_core_unif` -/

open Classical in
private theorem L4_reindex_unif {ι ζ T K : ℝ} {Λ : ℕ → ℝ} {X : ℝ} {N : ℤ} {Bd : ℕ}
    {k : ℕ} {A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ Y D G : ℕ}
    (hH : 4 ≤ X) (hN : N ≠ 0) (hk : 1 ≤ k) (hA₀ : 0 < A₀) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hM1 : 1 ≤ M)
    (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0)
    (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) :
    let L := Real.log X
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
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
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
        ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
          (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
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
          H_min (detv / (d : ℤ)) a b
      else 0
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / N : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Ncount := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range N.natAbs) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    let RS : ℝ := κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Ncount c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
    MHs X k Λ Jp T K → 0 < V →
    ∀ w : ℕ → ((ℕ × ℕ) × ℕ) → ℝ, (∀ α u, w α u ≤ 1) →
      (∀ α u, w α u ≠ 0 → ¬ goodState u.2 (r_fib α u.1)) →
      κ_J * ∑ α ∈ Finset.range N.natAbs, ∑ u ∈ S_fiber α, w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖ ≤ RS := by
  intro L J inInt P_j V_j V isActiveProd isProdCard A_Y M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T x0f C_set Bset kb Ncount R0 RS
    hJp hV w hw1 hwp
  have h2c := L2c_tuple_props (X := X) (N := N) (Bd := Bd) (ι := ι) (ζ := ζ) (A₀ := A₀)
    (η := η) (ψ := ψ) (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M) (M₂ := M) (N₁ := N₀) (N₂ := N₀)
    (G := G) hH hN hk hY1 hD1 hM1 hψ0 hJp
  have h2d := L2d_tuple_inj (X := X) (N := N) (Bd := Bd) (ι := ι) (ζ := ζ) (A₀ := A₀)
    (η := η) (ψ := ψ) (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M) (M₂ := M) (N₁ := N₀) (N₂ := N₀)
    (G := G) hH hN hk hY1 hD1 hM1 hJp
  have h3b := L3b_KT_le_kb (X := X) (N := N) (Bd := Bd) (ι := ι) (ζ := ζ) (A₀ := A₀)
    (η := η) (ψ := ψ) (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M) (M₂ := M) (N₁ := N₀) (N₂ := N₀)
    (G := G) hH hN hk hA₀ hY1 hD1 hM1 hη01 hψ0 hψ01 hJp hV
  have hmem : ∀ α : ℕ, ∀ u ∈ S_fiber α,
      u.1 ∈ B_D ∧ inFiber α u.1 ∧ u.2 ∣ u.1.1 ∧ u.2 ∈ C_set := by
    intro α u hu
    simp only [S_fiber, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Nat.mem_divisors] at hu
    obtain ⟨v, ⟨hvB, hvF⟩, c, ⟨⟨hcv, hv0⟩, hc8, hcP⟩, rfl⟩ := hu
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · exact absurd (Nat.eq_zero_of_zero_dvd (h ▸ hcv)) hv0
      · exact h
    refine ⟨hvB, hvF, hcv, ?_⟩
    simp only [C_set, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hc1, hc8⟩, hcP⟩
  have hκ : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hV.le _)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  show κ_J * _ ≤ κ_J * _
  refine mul_le_mul_of_nonneg_left ?_ hκ
  refine Sh.L4_abstract S_fiber B_D C_set Bset A_Y (Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)))
    (Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)) kb
    (fun c a j₁ j₀ t => inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ goodState c (r_fib t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * r_fib t.1 t.2 ≤ 16)
    Ncount K_T (tupleOf N) w ?_ hw1 ?_ ?_ ?_ ?_ ?_
  · intro α _ u hu
    exact ⟨(hmem α u hu).1, (hmem α u hu).2.2.2⟩
  · intro b a m
    simp only [kb]
    refine mul_nonneg (div_nonneg zero_le_one (mul_nonneg (pow_nonneg (by positivity) _) hV.le)) ?_
    refine le_trans (by norm_num : (0 : ℝ) ≤ 0 + 0) ?_
    have h1 : (0 : ℝ) ≤ (if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have h2 : (0 : ℝ) ≤ 16 * L ^ (3 * A₀) / (Y : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hL _)) (Nat.cast_nonneg _)
    linarith
  · intro α _ u hu u' hu'
    exact h3b α u hu u' hu'
  · intro α _ u hu u₁ hu₁ u₂ hu₂ h1 h2 he
    exact h2d α u hu u₁ hu₁ u₂ hu₂ h1 h2 he
  · intro α _ u hu hw u' hu' hK
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h2c α u hu u' hu' hK
    obtain ⟨_, hF, hdvd, _⟩ := hmem α u hu
    exact ⟨h1, h2, h3, h4, hF, hdvd, hwp α u hw, h5, h6, h7, h8, h9⟩
  · intro c a j₁ j₀ T hT hP
    exact Finset.card_le_card (fun t ht => Finset.mem_filter.mpr ⟨hT ht, hP t ht⟩)

open Classical in
private theorem bad_core_unif {ι ζ δ c₀ C_F θ₂ ϱ A₀ C E B₀ : ℝ} {k : ℕ} {η ψ : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hC_F : 0 < C_F)
    (hcell : ∀ (X : ℝ) (N : ℤ), 1 ≤ X → N ≠ 0 → (N.natAbs : ℝ) ≤ X → CellProp X N δ c₀ C_F)
    (hθ₂ : 0 < θ₂) (hι : 0 < ι) (hsum : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1) (hA₀ : 0 < A₀) (hk : 1 ≤ k)
    (hC : 0 < C) (hE : 0 < E) (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0) (hψ_even : ∀ u, ψ (-u) = ψ u)
    (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    (hB₀ : 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3) ≤ B₀)
    (hδ0 : 0 < δ) :
    ∃ H₀ : ℝ, 4 ≤ H₀ ∧ ∀ X : ℝ, H₀ ≤ X →
      Real.exp 20 ≤ Real.log X ∧ 7 / 3 * Real.log X ^ θ₂ ≤ Real.log X ∧
      ∀ (N : ℤ), N ≠ 0 → (N.natAbs : ℝ) ≤ X →
      ∀ Bd : ℕ, X ≤ (Bd : ℝ) → ∀ (Λ : ℕ → ℝ) (Jp : Finset ℕ) (T K : ℝ), MHs X k Λ Jp T K →
      B₀ * Real.log (Real.log X) ≤ T → K ≤ 7 / 3 * Real.log X ^ θ₂ →
      let L := Real.log X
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
      ∀ M N₀ Y D : ℕ,
        X ^ δ ≤ (M : ℝ) → X ^ δ ≤ (N₀ : ℝ) →
        1 ≤ Y →
        (N.natAbs : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
        ((Finset.Icc Y (4 * Y)).filter isActiveProd).Nonempty →
        1 ≤ D →
        D ≤ (4 * Y) ^ (2 * J) →
      ∀ f : ((ℕ × ℕ) × ℕ) → ℂ, (∀ u, ‖f u‖ ≤ L ^ C * L ^ C) →
      ∀ hw : ℕ → ℂ, (∀ a', ‖hw a'‖ ≤ 1) →
        let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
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
            ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
              (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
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
        let pairT : ℂ :=
          ∑ α ∈ Finset.range N.natAbs, (κ_J : ℂ) *
            ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f u) * K_T u u' * f u'
        let pairA : ℂ :=
          ∑ α ∈ Finset.range N.natAbs, (κ_J : ℂ) *
            ∑ u ∈ S_fiber α, ∑ u' ∈ S_fiber α, star (f u) * K_A α u u' * f u'
        ‖pairT - pairA‖ ≤ 1 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E := by
  obtain ⟨H₉, hH₉, hnum⟩ := Sh.L9_choose (ι := ι) (θ₂ := θ₂) (ϱ := ϱ) (A₀ := A₀) (C := C) (E := E)
    (c₀ := c₀) (C_F := C_F) (B₀ := B₀) (k := k) hθ₂ hι hsum hϱ1 hA₀ hk hC hE hc₀ hC_F hB₀
  refine ⟨H₉, hH₉, fun X hH => ?_⟩
  have hH4 : 4 ≤ X := hH₉.trans hH
  obtain ⟨h20, hθL, hYD⟩ := hnum X hH
  refine ⟨h20, hθL, ?_⟩
  intro N hN hNX Bd hBd Λ Jp T K hJp hT hKθ L J inInt P_j V_j V isActiveProd isProdCard
    M N₀ Y D hM_lo hN₀_lo hY1 hHYMN hAY_ne hD1 hD_hi f hf hw hhw A_Y M_arc m_arc H_min κ_J B_D
    inFiber S_fiber r_fib distInt isProdOn goodState K_T K_A pairT pairA
  have hK0 : 0 ≤ K :=
    le_trans (Finset.sum_nonneg (fun j _ => by linarith only [hJp.lo j, hJp.T40])) hJp.sum
  obtain ⟨a₀, ha₀⟩ := hAY_ne
  obtain ⟨ha₀I, ha₀P⟩ := Finset.mem_filter.1 ha₀
  obtain ⟨-, -, -, haT, haK⟩ := activeProd_props hH4 hk hJp ha₀P
  obtain ⟨hYa1, hYa2⟩ := Finset.mem_Icc.1 ha₀I
  have hYa1' : (Y : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast hYa1
  have hYa2' : (a₀ : ℝ) ≤ 4 * (Y : ℝ) := by exact_mod_cast hYa2
  have hY_lo : Real.exp T / 4 ≤ (Y : ℝ) := by linarith only [hYa2', haT]
  have hY_hi : (Y : ℝ) ≤ Real.exp K := hYa1'.trans haK
  obtain ⟨hS32, hG10, hfinal⟩ := hYD T K hT hK0 hKθ Y D hY1 hY_lo hY_hi hD1 hD_hi
  obtain ⟨hVj, hV_lo, _hV_hi⟩ := Vj_bounds hH4 hN hNX hBd hJp
  have hVj' : ∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j := fun j hj => (hVj j hj).1
  have hVpos : 0 < V := lt_of_lt_of_le (pow_pos (by norm_num : (0 : ℝ) < 1 / 30) k) hV_lo
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH4
  have hLpos : (0 : ℝ) < L := by linarith only [hL1]
  have hH1r : (1 : ℝ) ≤ X ^ δ := Real.one_le_rpow (by linarith only [hH4]) hδ0.le
  have hM1' : 1 ≤ M := by
    have h2 : (1 : ℝ) ≤ (M : ℝ) := hH1r.trans hM_lo
    exact_mod_cast h2
  obtain ⟨G, hG_def⟩ : ∃ G : ℕ, G = ⌈X ^ (c₀ / 2)⌉₊ := ⟨_, rfl⟩
  have hHc : (0 : ℝ) < X ^ (c₀ / 2) := Real.rpow_pos_of_pos (by linarith only [hH4]) _
  have hG_lo : X ^ (c₀ / 2) ≤ (G : ℝ) := by rw [hG_def]; exact Nat.le_ceil _
  have hG_hi : (G : ℝ) ≤ X ^ (c₀ / 2) + 1 := by
    rw [hG_def]; exact (Nat.ceil_lt_add_one hHc.le).le
  have hG1 : 1 ≤ G := by rw [hG_def]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hHc).ne'
  have hG10' : ((10 * D * Y : ℕ) : ℝ) ≤ (G : ℝ) := hG10.trans hG_lo
  have hκ_nn : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hVpos.le _)
  have hF0 : 0 ≤ L ^ C * L ^ C := mul_nonneg (Real.rpow_nonneg hLpos.le _) (Real.rpow_nonneg hLpos.le _)
  -- Indicator weight on bad states (no `I_M` / `I_N` restriction needed)
  let w : ℕ → ((ℕ × ℕ) × ℕ) → ℝ := fun α u =>
    if ¬ goodState u.2 (r_fib α u.1) then 1 else 0
  have hw0 : ∀ α u, 0 ≤ w α u := fun α u => by
    show 0 ≤ (if ¬ goodState u.2 (r_fib α u.1) then (1 : ℝ) else 0)
    split_ifs <;> norm_num
  have hw1 : ∀ α u, w α u ≤ 1 := fun α u => by
    show (if ¬ goodState u.2 (r_fib α u.1) then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  have hwsupp : ∀ α u, w α u ≠ 0 → ¬ goodState u.2 (r_fib α u.1) := by
    intro α u h hgood
    apply h
    show (if ¬ goodState u.2 (r_fib α u.1) then (1 : ℝ) else 0) = 0
    rw [ite_eq_right (fun hn => absurd hgood hn)]
  have hwf : ∀ α u, f u ≠ 0 → ¬ goodState u.2 (r_fib α u.1) → 1 ≤ w α u := by
    intro α u _ hg
    show 1 ≤ (if ¬ goodState u.2 (r_fib α u.1) then (1 : ℝ) else 0)
    rw [ite_eq_left hg]
  have hHsym : ∀ t a b, H_min (-t) b a = star (H_min t a b) := fun t a b =>
    H_min_conj_symm (N := N) (Y := Y) (m_arc := m_arc) hψ_even t a b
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
    L1c_KT_symm (J := J) (k := k) (D := D) (Y := Y) (V := V) (η := η)
      (A_Y := A_Y) hD1 hHsym u u'
  have hKn : ∀ u u', ‖K_T u u'‖ =
      ‖hw (u'.2 / Nat.gcd u.2 u'.2)‖ * ‖hw (u.2 / Nat.gcd u.2 u'.2)‖ * ‖K0 u u'‖ := by
    intro u u'
    simp only [K_T, K0]
    split_ifs
    · simp only [norm_mul, norm_star]; ring
    · simp only [norm_zero, mul_zero]
  have hKle : ∀ u u', ‖K_T u u'‖ ≤ ‖K0 u u'‖ := by
    intro u u'
    rw [hKn]
    have h4 : ‖hw (u'.2 / Nat.gcd u.2 u'.2)‖ * ‖hw (u.2 / Nat.gcd u.2 u'.2)‖ ≤ 1 :=
      (mul_le_of_le_one_right (norm_nonneg _) (hhw _)).trans (hhw _)
    exact mul_le_of_le_one_left (norm_nonneg _) h4
  have hK : ∀ u u', ‖K_T u' u‖ = ‖K_T u u'‖ := by
    intro u u'
    rw [hKn, hKn, hK0s, norm_star, Nat.gcd_comm]
    ring
  have h1 := L1_reduction (Finset.range N.natAbs) S_fiber κ_J (L ^ C * L ^ C) hκ_nn hF0 f K_T K_A
    (fun α u => goodState u.2 (r_fib α u.1)) w hf hK
    (fun α u u' h₁ h₂ => ite_eq_left ⟨h₁, h₂⟩) (fun α u u' h => ite_eq_right h) hw0 hwf
  have h4 := L4_reindex_unif (ι := ι) (ζ := ζ) (X := X) (N := N) (Bd := Bd) (k := k) (A₀ := A₀)
    (η := η) (ψ := ψ) (Jp := Jp) (M := M) (N₀ := N₀) (Y := Y) (D := D) (G := G)
    hH4 hN hk hA₀ hY1 hD1 hM1' hη01 hψ0 hψ01 hJp hVpos w hw1 hwsupp
  have h8 := L8_sum (ι := ι) (ζ := ζ) (δ := δ) (X := X) (N := N) (Bd := Bd) (k := k) (A₀ := A₀)
    (η := η) (ψ := ψ) (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M) (M₂ := M) (N₁ := N₀) (N₂ := N₀)
    (Y := Y) (D := D) (G := G) hH4 hBd hk hA₀ hc₀ hC_F (hcell X N (by linarith only [hH4]) hN hNX)
    hY1 hD1 hG1 hM_lo hN₀_lo hHYMN hJp hVj' hJp.KL hY_hi hG10' hS32
  have h9 := hfinal G V κ_J hG_lo hG_hi hV_lo hκ_nn le_rfl
  have hX : 0 ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have h2F0 : 0 ≤ 2 * (L ^ C * L ^ C) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hP : κ_J * ∑ α ∈ Finset.range N.natAbs, ∑ u ∈ S_fiber α, w α u * ∑ u' ∈ S_fiber α, ‖K0 u u'‖ ≤
      (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) * PhiB X k J Y D G T K A₀ c₀ C_F V κ_J :=
    le_trans h4 h8
  calc ‖pairT - pairA‖
      ≤ 2 * (L ^ C * L ^ C) ^ 2 * (κ_J * ∑ α ∈ Finset.range N.natAbs, ∑ u ∈ S_fiber α,
          w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖) := h1
    _ ≤ 2 * (L ^ C * L ^ C) ^ 2 * (κ_J * ∑ α ∈ Finset.range N.natAbs, ∑ u ∈ S_fiber α,
          w α u * ∑ u' ∈ S_fiber α, ‖K0 u u'‖) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hκ_nn) h2F0
        refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun u _ => ?_
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u' _ => hKle u u') (hw0 α u)
    _ ≤ 2 * (L ^ C * L ^ C) ^ 2 * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
          PhiB X k J Y D G T K A₀ c₀ C_F V κ_J) :=
        mul_le_mul_of_nonneg_left hP h2F0
    _ = ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (2 * (L ^ C * L ^ C) ^ 2 * PhiB X k J Y D G T K A₀ c₀ C_F V κ_J) := by ring
    _ ≤ ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) * (1 / L ^ E) :=
        mul_le_mul_of_nonneg_left h9 hX
    _ = 1 * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E := by ring

/-! ## Step 3: Bridge lemmas from `markSetX` to `Finset.range k` marks -/

private lemma inInt_iff_markX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x)
    {j : ℕ} (hj : j < k) (p : ℕ) :
    (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * LamExt k lam j)) ↔
      p ∈ markSetX x N k lam ⟨j, hj⟩ := by
  rw [mem_markSetX, LamExt_lt hj]
  have hmono : lam (j + 1) ≤ lam k := HA.lam_mono hF hB hL _ _ (by omega) (by omega) le_rfl
  constructor
  · rintro ⟨hp, hnd, hlo, hhi⟩
    have hle : (p : ℝ) ≤ (Nat.ceil (Real.exp (2 * lam k)) : ℝ) :=
      hhi.trans ((Real.exp_le_exp.mpr (by linarith)).trans (Nat.le_ceil _))
    exact ⟨⟨hp.one_lt.le, Nat.cast_le.mp hle⟩, hp, hlo, hhi, hnd⟩
  · rintro ⟨-, hp, hlo, hhi, hnd⟩
    exact ⟨hp, hnd, hlo, hhi⟩

private lemma Pj_eq_markSetX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {B₀ θ₂ : ℝ}
    (hF : Family x k lam B₀ θ₂) (hB : 0 < B₀) (hL : 1 < Real.log x)
    {Bd : ℕ} (hBd : Real.exp (2 * lam k) ≤ (Bd : ℝ)) {j : ℕ} (hj : j < k) :
    (Finset.Icc 1 Bd).filter (fun p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * LamExt k lam j)) = markSetX x N k lam ⟨j, hj⟩ := by
  rw [markSetX_eq_filter_Icc hF hB hL hBd ⟨j, hj⟩]
  refine Finset.filter_congr fun p _ => ?_
  rw [LamExt_lt hj]
  tauto

private lemma prodOnX_iff {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (inI : ℕ → ℕ → Prop)
    (hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ), inI j p ↔ p ∈ markSetX x N k lam ⟨j, hj⟩)
    (U : Finset (Fin k)) (n : ℕ) :
    isProdOnX x N k lam U n ↔
      (∃ g : ℕ → ℕ, (∀ j ∈ U.map Fin.valEmbedding, inI j (g j)) ∧
        n = ∏ j ∈ U.map Fin.valEmbedding, g j) := by
  classical
  unfold isProdOnX
  constructor
  · rintro ⟨f, hf, hn⟩
    refine ⟨fun j => if h : j < k then f ⟨j, h⟩ else 0, ?_, ?_⟩
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
      have := (hP i.val i.isLt (f i)).2 (hf i hi)
      simpa [Fin.valEmbedding, i.isLt] using this
    · rw [hn, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Fin.valEmbedding, i.isLt]
  · rintro ⟨g, hg, hn⟩
    refine ⟨fun i => g i.val, ?_, ?_⟩
    · intro i hi
      exact (hP i.val i.isLt (g i.val)).1 (hg _ (Finset.mem_map_of_mem _ hi))
    · rw [hn, Finset.prod_map]
      rfl

private lemma prodCardX_iff {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (P_j : ℕ → Finset ℕ)
    (hP : ∀ (j : ℕ) (hj : j < k), P_j j = markSetX x N k lam ⟨j, hj⟩) (m c : ℕ) :
    isProdCardX x N k lam m c ↔
      (∃ S : ℕ → Finset ℕ, (∀ j ∈ Finset.range k, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Finset.range k, ∏ p ∈ S j, p) := by
  classical
  unfold isProdCardX
  constructor
  · rintro ⟨S, hS, hc⟩
    refine ⟨fun j => if h : j < k then S ⟨j, h⟩ else ∅, ?_, ?_⟩
    · intro j hj
      have hj' := Finset.mem_range.1 hj
      simp only [hj', dite_true]
      rw [hP j hj']
      exact hS _
    · rw [hc, ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [i.isLt]
  · rintro ⟨S, hS, hc⟩
    refine ⟨fun i => S i.val, ?_, ?_⟩
    · intro i
      have := hS i.val (Finset.mem_range.2 i.isLt)
      rwa [hP i.val i.isLt] at this
    · rw [hc, ← Fin.prod_univ_eq_prod_range (fun j => ∏ p ∈ S j, p) k]

private lemma inAX_iff_old {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j))
    (inI : ℕ → ℕ → Prop)
    (hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ), inI j p ↔ p ∈ markSetX x N k lam ⟨j, hj⟩)
    (a : ℕ) :
    InAX x N k lam a ↔
      (∃ f : ℕ → ℕ, (∀ j ∈ Finset.range k, inI j (f j)) ∧ a = ∏ j ∈ Finset.range k, f j) := by
  have h1 : InAX x N k lam a ↔ isProdOnX x N k lam Finset.univ a := by
    unfold isProdOnX
    simp only [Finset.mem_univ, true_implies]
    exact ⟨inAX_prod hdisj, fun ⟨_, hf, heq⟩ => heq ▸ prod_inAX hdisj hf⟩
  rw [h1, prodOnX_iff inI hP Finset.univ a, map_univ_range]

private lemma VmassX_eq_old {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (P_j : ℕ → Finset ℕ)
    (hP : ∀ (j : ℕ) (hj : j < k), P_j j = markSetX x N k lam ⟨j, hj⟩) :
    VmassX x N k lam = ∏ j ∈ Finset.range k, ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ) := by
  unfold VmassX
  rw [← Fin.prod_univ_eq_prod_range (fun j => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)) k]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hP i.val i.isLt]

open Classical in
private lemma goodStateX_iff_old {x : ℝ} {N : ℤ} {k Y : ℕ} {lam : ℕ → ℝ}
    {A_Y : Finset ℕ} (hAY : AYX x N k lam Y = A_Y)
    (hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * LamExt k lam j)) ↔ p ∈ markSetX x N k lam ⟨j, hj⟩)
    (hPeq : ∀ (j : ℕ) (hj : j < k),
      (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun p : ℕ =>
        p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (LamExt k lam j) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp (2 * LamExt k lam j)) = markSetX x N k lam ⟨j, hj⟩)
    (D c : ℕ) (r : ℝ) :
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ N.natAbs ∧
        Real.exp (LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * LamExt k lam j)
    let P_j := fun j : ℕ => (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (inInt j)
    let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
    let isProdOn := fun (U : Finset ℕ) (n : ℕ) =>
      ∃ f : ℕ → ℕ, (∀ j ∈ U, inInt j (f j)) ∧ n = ∏ j ∈ U, f j
    let distInt' := fun (u : ℝ) => |u - (round u : ℝ)|
    goodStateX x N k lam D Y c r ↔
      ((∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
          ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
            (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt' ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
        (∀ I ∈ (Finset.range k).powerset, ∀ hI : I.Nonempty,
          let i_star := I.max' hI
          let lam_star := LamExt k lam i_star
          let Z_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
            (isProdOn (I.erase i_star))
          let T_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
            (isProdOn (Finset.range k \ I))
          let V_out := ∏ j ∈ Finset.range k \ I, V_j j
          let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
            (fun b => c / b)
          let badT := fun (Tf : ℕ) =>
            ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
              d₁ * Z₁ ≠ d₂ * Z₂ ∧
              distInt' ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
                100 * Real.exp (-lam_star)
          ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))) := by
  intro inInt P_j V_j isProdOn distInt'
  unfold goodStateX
  have hDsub_eq :
      (c.divisors.filter (fun b => b ∈ AYX x N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D)) =
      (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)) := by
    refine Finset.filter_congr fun b _ => ?_
    rw [hAY]
  refine and_congr ?_ ?_
  · rw [hDsub_eq]; rfl
  · have hprod : ∀ (U : Finset (Fin k)) (n : ℕ),
        isProdOnX x N k lam U n ↔ isProdOn (U.map Fin.valEmbedding) n :=
      fun U n => prodOnX_iff inInt hP U n
    have hone : ∀ (I : Finset (Fin k)) (hI : I.Nonempty),
        let i_star := I.max' hI
        (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
            (isProdOnX x N k lam (I.erase i_star)) =
            (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
              (isProdOn ((I.map Fin.valEmbedding).erase (i_star : ℕ))) ∧
          (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
            (isProdOnX x N k lam (Finset.univ \ I)) =
            (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
              (isProdOn (Finset.range k \ I.map Fin.valEmbedding)) ∧
          (∏ i ∈ Finset.univ \ I, ∑ p ∈ markSetX x N k lam i, (1 : ℝ) / (p : ℝ)) =
            ∏ j ∈ Finset.range k \ I.map Fin.valEmbedding, V_j j ∧
          lam ((i_star : ℕ) + 1) = LamExt k lam (i_star : ℕ) := by
      intro I hI i_star
      refine ⟨?_, ?_, ?_, (LamExt_lt i_star.isLt).symm⟩
      · refine Finset.filter_congr fun n _ => ?_
        rw [hprod, map_erase_val]
      · refine Finset.filter_congr fun n _ => ?_
        rw [hprod, map_sdiff_val]
      · rw [← map_sdiff_val, Finset.prod_map]
        refine Finset.prod_congr rfl fun i _ => ?_
        change (∑ p ∈ markSetX x N k lam i, (1 : ℝ) / (p : ℝ)) = V_j i.val
        simp only [V_j, P_j]
        rw [hPeq i.val i.isLt]
    constructor
    · intro h I' hI' hne
      obtain ⟨I, rfl⟩ := exists_map_val (k := k) I' (Finset.mem_powerset.1 hI')
      have hIne : I.Nonempty := Finset.map_nonempty.1 hne
      have hmax : (I.map Fin.valEmbedding).max' hne = ((I.max' hIne : Fin k) : ℕ) :=
        max'_map_val I hIne
      obtain ⟨hZ, hT, hV, hl⟩ := hone I hIne
      have h1 := h I hIne
      simp only [] at h1 ⊢
      rw [hmax]
      rw [hDsub_eq, hZ, hT, hV, hl] at h1
      convert h1 using 2
      refine Finset.filter_congr fun Tf _ => Iff.rfl
    · intro h I hI
      have hne : (I.map Fin.valEmbedding).Nonempty := Finset.map_nonempty.2 hI
      have hmax : (I.map Fin.valEmbedding).max' hne = ((I.max' hI : Fin k) : ℕ) :=
        max'_map_val I hI
      obtain ⟨hZ, hT, hV, hl⟩ := hone I hI
      have h1 := h (I.map Fin.valEmbedding) (Finset.mem_powerset.2 fun j hj => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hj
        exact Finset.mem_range.2 i.isLt) hne
      simp only [] at h1 ⊢
      rw [hmax] at h1
      rw [hDsub_eq, hZ, hT, hV, hl]
      convert h1 using 2
      refine Finset.filter_congr fun Tf _ => Iff.rfl

/-! ## Step 4: Main theorem `minBadX : MinBadXStmt` -/

theorem minBadXd : MinBadXdStmt := by
  classical
  intro θ₂ ζ ι ϱ δ C E ζβ k hδ0 hδ39 hP η ψ hη hψ
  obtain ⟨_hF, _hFt, hA₀1, _hEs, _hD1, _hιk2, _hB1, _hB2, hB3, hB1000⟩ := paramHypX_facts hP
  obtain ⟨hθ₂, hθ₂h, _hθζ, _hζ1, _hζ56, hι, hsum, hϱ, hC, hE, _hζβ, _hF0, hk, _hιk⟩ := hP
  set A₀ := A0par C E ζ ζβ ι ϱ k with hA₀def
  set B₀ := B0parX C E ζ ζβ ι ϱ k with hB₀def
  have hA₀ : 0 < A₀ := by linarith
  have hB₀2 : 2 ≤ B₀ := by linarith
  have hB₀0 : 0 < B₀ := by linarith
  have hB₀' : 12 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A₀ + 3) ≤ B₀ := by
    have hι1 : ι < 1 := by linarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hιk : (k : ℝ) * ι ≤ (k : ℝ) := by nlinarith
    have hD1eq : D1ParX C E A₀ = (E + 11 * A₀ + 4 * C + 4) / 2 := by
      unfold D1ParX EsParX; ring
    have hB3' : 1000 * (8 * D1ParX C E A₀ + 4 * (k : ℝ) + 5) ≤ B₀ := hB3
    rw [hD1eq] at hB3'
    linarith
  obtain ⟨c₀, C_F, hc₀, hC_F, hcell⟩ :=
    cellProp_of_fiber_unif KcShiftTII.C1.fiberEquiShift hδ0
  obtain ⟨H₀, hH₀4, hcore⟩ := bad_core_unif (ι := ι) (ζ := ζ) (δ := δ) (η := η) (ψ := ψ)
    (E := E + 1) hc₀ hC_F hcell hθ₂ hι hsum (by linarith) hA₀ hk hC (by linarith)
    hη.2.2 hψ.2.2.1 hψ.2.2.2.1 hψ.2.2.2.2 hB₀' hδ0
  refine ⟨1, one_pos, H₀, by linarith, ?_⟩
  intro x hx N hN _A₀' lam hF M₁ M₂ a b c₂ d₂ Y D hMR _hMa _hb _hMc _hd α β hα hβ h hh J pairT pairA
  obtain ⟨h20, hθL, hc⟩ := hcore x hx
  have hx4 : 4 ≤ x := hH₀4.trans hx
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  set L := Real.log x with hLdef
  have hL1 : 1 < L := one_lt_log_of_four_le hx4
  have hLpos : 0 < L := by linarith
  obtain ⟨hM₁, hM₂', _hX34, hX1, hN250, hY1, hAYne, hD1, _hDlo, hDhi⟩ := hMR
  have hM₂ : x ^ δ ≤ (M₂ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx1 hδ39).trans hM₂'
  have hM12_nn : (0 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) := by positivity
  have hNX : (N.natAbs : ℝ) ≤ x := by linarith
  have hNYM : (N.natAbs : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) := by
    have hY1r : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY1
    have h1 : (M₁ : ℝ) * (M₂ : ℝ) ≤ (Y : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) :=
      le_mul_of_one_le_left hM12_nn hY1r
    linarith
  obtain ⟨hMH, hK⟩ := MHs_of_family hF hB₀2 hθ₂h hk h20 hθL
  set Bd : ℕ := Nat.floor (5 * x) + N.natAbs with hBd_def
  have hBd : x ≤ (Bd : ℝ) := by
    have h1 := Nat.lt_floor_add_one (5 * x)
    have h2 : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
    rw [hBd_def]; push_cast; linarith
  have h2lamk : 2 * lam k ≤ Real.log x := (family_large_s hF hB₀2 hθ₂h h20).2.1
  have hBd_lam : Real.exp (2 * lam k) ≤ (Bd : ℝ) := by
    calc Real.exp (2 * lam k) ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr h2lamk
      _ = x := Real.exp_log hxpos
      _ ≤ (Bd : ℝ) := hBd
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j) :=
    fun i j hij => markSetX_disjoint hF hB₀0 hL1 hij
  have hP' : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * LamExt k lam j)) ↔ p ∈ markSetX x N k lam ⟨j, hj⟩ :=
    fun j hj p => inInt_iff_markX hF hB₀0 hL1 hj p
  have hPeq : ∀ (j : ℕ) (hj : j < k),
      (Finset.Icc 1 Bd).filter (fun p : ℕ =>
        p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (LamExt k lam j) < (p : ℝ) ∧
          (p : ℝ) ≤ Real.exp (2 * LamExt k lam j)) = markSetX x N k lam ⟨j, hj⟩ :=
    fun j hj => Pj_eq_markSetX hF hB₀0 hL1 hBd_lam hj
  have hA' := inAX_iff_old hdisj _ hP'
  have hV := VmassX_eq_old _ hPeq
  have hPC := prodCardX_iff _ hPeq
  have hAYeq : AYX x N k lam Y =
      (Finset.Icc Y (4 * Y)).filter (fun a => ∃ f : ℕ → ℕ, (∀ j ∈ Finset.range k,
        (f j).Prime ∧ ¬ f j ∣ N.natAbs ∧ Real.exp (LamExt k lam j) < (f j : ℝ) ∧
          (f j : ℝ) ≤ Real.exp (2 * LamExt k lam j)) ∧ a = ∏ j ∈ Finset.range k, f j) := by
    unfold AYX
    exact Finset.filter_congr fun y _ => hA' y
  have hAY' : ((Finset.Icc Y (4 * Y)).filter (fun a => ∃ f : ℕ → ℕ, (∀ j ∈ Finset.range k,
      (f j).Prime ∧ ¬ f j ∣ N.natAbs ∧ Real.exp (LamExt k lam j) < (f j : ℝ) ∧
        (f j : ℝ) ≤ Real.exp (2 * LamExt k lam j)) ∧ a = ∏ j ∈ Finset.range k, f j)).Nonempty :=
    hAYeq ▸ hAYne
  have hG : ∀ c r, goodStateX x N k lam D Y c r ↔ _ :=
    fun c r => goodStateX_iff_old hAYeq hP' hPeq D c r
  have hf_bound : ∀ u, ‖fD x ζ a b c₂ d₂ α β u‖ ≤ L ^ C * L ^ C := by
    intro u
    unfold fD
    split_ifs
    · rw [norm_mul]
      exact mul_le_mul (hα _) (hβ _) (norm_nonneg _) (Real.rpow_nonneg hLpos.le _)
    · rw [norm_zero]; positivity
  have key := hc N hN hNX Bd hBd (LamExt k lam) (Finset.range k) (lam 1) _ hMH hF.1 hK
    M₁ M₂ Y D hM₁ hM₂ hY1 hNYM hAY' hD1 hDhi (fD x ζ a b c₂ d₂ α β) hf_bound h hh
  dsimp only at key
  have hfin : ‖pairT - pairA‖ ≤ 1 * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / L ^ (E + 1) := by
    have hκ : kappaJX x N k lam J =
        ((Nat.factorial (J + 1) : ℝ) ^ k) /
          ((∏ j ∈ Finset.range k, ∑ p ∈ (Finset.Icc 1 Bd).filter (fun p : ℕ =>
            p.Prime ∧ ¬ p ∣ N.natAbs ∧ Real.exp (LamExt k lam j) < (p : ℝ) ∧
              (p : ℝ) ≤ Real.exp (2 * LamExt k lam j)), (1 : ℝ) / (p : ℝ)) ^ (J + 1)) := by
      unfold kappaJX; rw [hV]
    refine le_trans (le_of_eq ?_) key
    refine congrArg norm (congrArg₂ Sub.sub ?_ ?_)
    · dsimp only [pairT]
      refine Finset.sum_congr rfl fun g _ => ?_
      refine congrArg₂ Mul.mul (congrArg Complex.ofReal hκ) ?_
      refine Finset.sum_congr ?_ fun u _ => Finset.sum_congr ?_ fun u' _ => ?_
      · unfold stateSetX boxD inFiber
        refine Finset.biUnion_congr ?_ fun v _ => ?_
        · ext v; simp only [Finset.mem_filter]
        · refine congrArg (Finset.image _) ?_
          ext c
          simp only [Finset.mem_filter, hPC (J + 1) c]; rfl
      · unfold stateSetX boxD inFiber
        refine Finset.biUnion_congr ?_ fun v _ => ?_
        · ext v; simp only [Finset.mem_filter]
        · refine congrArg (Finset.image _) ?_
          ext c
          simp only [Finset.mem_filter, hPC (J + 1) c]; rfl
      · refine congrArg₂ Mul.mul (congrArg₂ Mul.mul rfl ?_) rfl
        unfold KTX Hmin minorArcs majorArcs
        simp only [hAYeq, hV]
        refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
        refine congrArg₂ Mul.mul rfl ?_
        exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    · dsimp only [pairA]
      refine Finset.sum_congr rfl fun g _ => ?_
      refine congrArg₂ Mul.mul (congrArg Complex.ofReal hκ) ?_
      refine Finset.sum_congr ?_ fun u _ => Finset.sum_congr ?_ fun u' _ => ?_
      · unfold stateSetX boxD inFiber
        refine Finset.biUnion_congr ?_ fun v _ => ?_
        · ext v; simp only [Finset.mem_filter]
        · refine congrArg (Finset.image _) ?_
          ext c
          simp only [Finset.mem_filter, hPC (J + 1) c]; rfl
      · unfold stateSetX boxD inFiber
        refine Finset.biUnion_congr ?_ fun v _ => ?_
        · ext v; simp only [Finset.mem_filter]
        · refine congrArg (Finset.image _) ?_
          ext c
          simp only [Finset.mem_filter, hPC (J + 1) c]; rfl
      · refine congrArg₂ Mul.mul (congrArg₂ Mul.mul rfl ?_) rfl
        unfold KAX
        refine ite_congr (propext (and_congr (hG u.2 (rFib N g u.1)) (hG u'.2 (rFib N g u'.1))))
          (fun _ => ?_) (fun _ => rfl)
        unfold KTX Hmin minorArcs majorArcs
        simp only [hAYeq, hV]
        refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
        refine congrArg₂ Mul.mul rfl ?_
        exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  calc ‖pairT - pairA‖ ≤ 1 * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / L ^ (E + 1) := hfin
    _ = 1 * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * L ^ (-(E + 1)) := by
        rw [Real.rpow_neg hLpos.le, div_eq_mul_inv]

end KcShiftCor147
