import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P037
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P085

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Bad.SCell.
Source SHA256 f3053244a3006e718caa15ebaafa5ca1957c165896d8cf6fe85bf9ca88af0adc; Git blob 84c18ea18253f1b09ac232b9fc84863c9d2720f6.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! MinBadShift, part SCell: the per-cell count `CellProp X N δ c₀ C_F` at a fixed shift `N`,
from FiberEquiShiftStmt (Proposition I.6.1 at the shift).  A fibre point `(g, x, y)` with
`y = g x + N z`, `gcd(x, z) = 1`, `x₀ = z⁻¹ mod x` gives the matrix `((x, x₀), (y, d))` with
`x d - x₀ y = -N`; this map is injective, so the count is at most the number of matrices of
determinant `-N`.  Here `c₀ = δ/64` and `C_F = C τ(|N|)^3`. -/

namespace KcThm26.BadB.Sh

open scoped BigOperators

/-- The matrix attached to a fibre point. -/
def cellMat (N : ℤ) (t : ℕ × (ℕ × ℕ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let z : ℤ := ((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / N
  let x0 : ℤ := (((((z : ZMod t.2.1)⁻¹).val : ℕ)) : ℤ)
  (((t.2.1 : ℤ), x0), ((t.2.2 : ℤ), (x0 * (t.2.2 : ℤ) - N) / (t.2.1 : ℤ)))

/-- The inverse of `z` modulo `x`, for `gcd(x, z) = 1`. -/
theorem inv_props {x : ℕ} {z : ℤ} (hx : 0 < x) (hgcd : Int.gcd (x : ℤ) z = 1) :
    (x : ℤ) ∣ z * ((((z : ZMod x)⁻¹).val : ℕ) : ℤ) - 1 ∧ ((z : ZMod x)⁻¹).val < x := by
  have : NeZero x := ⟨hx.ne'⟩
  have hunit : IsUnit ((z : ZMod x)) := by
    have hic : IsCoprime (x : ℤ) z := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
    obtain ⟨u, v, huv⟩ := hic
    apply IsUnit.of_mul_eq_one (v : ZMod x)
    have := congrArg (fun w : ℤ => (w : ZMod x)) huv
    push_cast at this
    rw [ZMod.natCast_self, mul_zero, zero_add] at this
    rw [mul_comm]; exact this
  refine ⟨?_, ZMod.val_lt _⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hunit, sub_self]

theorem cellMat_inj {N : ℤ} (hN : N ≠ 0) {t₁ t₂ : ℕ × (ℕ × ℕ)}
    (h1g : t₁.1 < N.natAbs) (h2g : t₂.1 < N.natAbs) (hx1 : 0 < t₁.2.1)
    (hf1 : N ∣ (t₁.2.2 : ℤ) - (t₁.1 : ℤ) * (t₁.2.1 : ℤ))
    (hf2 : N ∣ (t₂.2.2 : ℤ) - (t₂.1 : ℤ) * (t₂.2.1 : ℤ))
    (hg1 : Int.gcd (t₁.2.1 : ℤ) (((t₁.2.2 : ℤ) - (t₁.1 : ℤ) * (t₁.2.1 : ℤ)) / N) = 1)
    (hg2 : Int.gcd (t₂.2.1 : ℤ) (((t₂.2.2 : ℤ) - (t₂.1 : ℤ) * (t₂.2.1 : ℤ)) / N) = 1)
    (heq : cellMat N t₁ = cellMat N t₂) : t₁ = t₂ := by
  obtain ⟨g₁, x₁, y₁⟩ := t₁
  obtain ⟨g₂, x₂, y₂⟩ := t₂
  simp only [cellMat, Prod.mk.injEq] at heq h1g h2g hx1 hf1 hf2 hg1 hg2 ⊢
  obtain ⟨⟨hx, hx0⟩, hy, -⟩ := heq
  have hx' : x₁ = x₂ := by exact_mod_cast hx
  have hy' : y₁ = y₂ := by exact_mod_cast hy
  subst hx' hy'
  refine ⟨?_, rfl, rfl⟩
  set z₁ : ℤ := ((y₁ : ℤ) - (g₁ : ℤ) * (x₁ : ℤ)) / N with hz₁
  set z₂ : ℤ := ((y₁ : ℤ) - (g₂ : ℤ) * (x₁ : ℤ)) / N with hz₂
  obtain ⟨hd1, -⟩ := inv_props hx1 hg1
  obtain ⟨hd2, -⟩ := inv_props hx1 hg2
  set w : ℤ := ((((z₁ : ZMod x₁)⁻¹).val : ℕ) : ℤ) with hw
  have hw2 : ((((z₂ : ZMod x₁)⁻¹).val : ℕ) : ℤ) = w := hx0.symm
  rw [hw2] at hd2
  -- x₁ ∣ (z₁ - z₂) * w, and w is coprime to x₁
  have hdz : (x₁ : ℤ) ∣ (z₁ - z₂) * w := by
    have := dvd_sub hd1 hd2
    rw [show z₁ * w - 1 - (z₂ * w - 1) = (z₁ - z₂) * w by ring] at this
    exact this
  have hcopw : IsCoprime (x₁ : ℤ) w := by
    obtain ⟨q, hq⟩ := hd1
    exact ⟨-q, z₁, by linear_combination hq⟩
  have hxz : (x₁ : ℤ) ∣ z₁ - z₂ := hcopw.dvd_of_dvd_mul_right hdz
  obtain ⟨s, hs⟩ := hxz
  have e1 : N * z₁ = (y₁ : ℤ) - (g₁ : ℤ) * (x₁ : ℤ) := Int.mul_ediv_cancel' hf1
  have e2 : N * z₂ = (y₁ : ℤ) - (g₂ : ℤ) * (x₁ : ℤ) := Int.mul_ediv_cancel' hf2
  have hx0' : (x₁ : ℤ) ≠ 0 := by exact_mod_cast hx1.ne'
  have hgs : (g₂ : ℤ) - (g₁ : ℤ) = N * s := by
    have : (x₁ : ℤ) * ((g₂ : ℤ) - (g₁ : ℤ)) = (x₁ : ℤ) * (N * s) := by
      linear_combination e2 - e1 + N * hs
    exact mul_left_cancel₀ hx0' this
  have hb1 : (g₁ : ℤ) < (N.natAbs : ℤ) := by exact_mod_cast h1g
  have hb2 : (g₂ : ℤ) < (N.natAbs : ℤ) := by exact_mod_cast h2g
  have hNa : (N.natAbs : ℤ) = |N| := Int.natCast_natAbs N
  have hs0 : s = 0 := by
    by_contra hs0
    have h1 : |N| ≤ |N * s| := by
      rw [abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hs0)
    rw [← hgs] at h1
    have h2 : |(g₂ : ℤ) - (g₁ : ℤ)| < |N| := by
      rw [abs_lt]; constructor <;> omega
    omega
  rw [hs0, mul_zero] at hgs
  omega

set_option maxHeartbeats 4000000 in
/-- The per-cell count from FiberEquiShiftStmt. -/
theorem cellProp_of_fiber (hF : KcShiftTII.FiberEquiShiftStmt) {δ : ℝ} (hδ0 : 0 < δ)
    (N : ℤ) (hN : N ≠ 0) :
    ∃ c₀ C_F : ℝ, 0 < c₀ ∧ 0 < C_F ∧ ∃ X₇ : ℝ, ∀ X : ℝ, X₇ ≤ X → CellProp X N δ c₀ C_F := by
  classical
  obtain ⟨C, hC, hmat⟩ := hF
  have hNa0 : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  have hτ1 : (1 : ℝ) ≤ ((-N).natAbs.divisors.card : ℝ) := by
    rw [Int.natAbs_neg]
    have : 0 < N.natAbs.divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hNa0⟩
    exact_mod_cast this
  refine ⟨δ / 64, C * ((-N).natAbs.divisors.card : ℝ) ^ 3, by positivity,
    mul_pos hC (by positivity), 1, ?_⟩
  intro X hX D Y M N₀ c a G i j₁ j₀ hD hY hM hN₀ hHDYMN hcsq hasq hca hcH haH hcaH hline hG hi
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
  -- the injection into the matrix region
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
      Finset.mem_Icc, Set.mem_setOf_eq] at ht₁ ht₂
    exact cellMat_inj hN ht₁.1.1 ht₂.1.1 (lt_of_lt_of_le hDYM ht₁.1.2.1.1) ht₁.2.1 ht₂.2.1
      ht₁.2.2.1 ht₂.2.2.1 heq
  have hcard : (T.card : ℝ) ≤
      ((KcShiftTII.fiberRegion (-N) A (N₀ : ℝ) 1 16 1 2 ((i : ℝ) / G) (((i : ℝ) + 1) / G) (c * a) ap bp
        W).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn (cellMat N) hmem hinj
  -- the main term and the error term
  have hP := KcThm26.BadB.L7_prod_inv_succ_le (c * a) hSsq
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
  have hminX : min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) ≤ X ^ (-(δ / 64)) := by
    calc min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) ≤ (X ^ δ) ^ (-1 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hmin (by norm_num)
      _ = X ^ (-(δ / 8)) := by rw [← Real.rpow_mul hXpos.le]; ring_nf
      _ ≤ X ^ (-(δ / 64)) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hτ0 : (0 : ℝ) ≤ ((-N).natAbs.divisors.card : ℝ) ^ 3 := by positivity
  have habs := abs_le.mp h
  calc (T.card : ℝ)
      ≤ _ := hcard
    _ ≤ A * (N₀ : ℝ) * ((6 / Real.pi ^ 2) * (16 - 1) * (2 - 1) * (((i : ℝ) + 1) / G - i / G) *
          (∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1))) +
        C * ((c * a : ℕ) : ℝ) ^ 4 * A * (N₀ : ℝ) * ((-N).natAbs.divisors.card : ℝ) ^ 3 *
          min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) := by linarith [habs.2]
    _ ≤ A * (N₀ : ℝ) * (10 / ((G : ℝ) * c * a)) +
        A * (N₀ : ℝ) * (C * ((-N).natAbs.divisors.card : ℝ) ^ 3 * ((c * a : ℕ) : ℝ) ^ 5 *
          X ^ (-(δ / 64))) := by
        have hAN : 0 ≤ A * (N₀ : ℝ) := by positivity
        refine add_le_add (mul_le_mul_of_nonneg_left hmain hAN) ?_
        have e : C * ((c * a : ℕ) : ℝ) ^ 4 * A * (N₀ : ℝ) * ((-N).natAbs.divisors.card : ℝ) ^ 3 *
            min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) = A * (N₀ : ℝ) * (C * ((-N).natAbs.divisors.card : ℝ) ^ 3 *
              (((c * a : ℕ) : ℝ) ^ 4 * min A (N₀ : ℝ) ^ (-1 / 8 : ℝ))) := by ring
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ hAN
        have e2 : C * ((-N).natAbs.divisors.card : ℝ) ^ 3 * ((c * a : ℕ) : ℝ) ^ 5 *
            X ^ (-(δ / 64)) = C * ((-N).natAbs.divisors.card : ℝ) ^ 3 *
              (((c * a : ℕ) : ℝ) ^ 5 * X ^ (-(δ / 64))) := by ring
        rw [e2]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hS45 hminX (by positivity) (by positivity)
    _ = (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
        (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
          C * ((-N).natAbs.divisors.card : ℝ) ^ 3 * ((c * a : ℕ) : ℝ) ^ 5 * X ^ (-(δ / 64))) := by
        rw [hAdef]; ring

/- The fixed-shift statement above is retained; the new constant precedes N. -/
set_option maxHeartbeats 4000000 in
/- The cell count with one uniform fiber constant and an explicit decay input. -/
theorem cellProp_uniform_pointwise (hF : KcShiftTII.FiberEquiShiftStmt)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ C_F : ℝ, 0 < C_F ∧ ∀ X : ℝ, 1 ≤ X → ∀ N : ℤ, N ≠ 0 →
      (N.natAbs.divisors.card : ℝ) ^ 3 ≤ X ^ (δ / 128) →
      CellProp X N δ (δ / 128) C_F := by
  classical
  obtain ⟨C, hC, hmat⟩ := hF
  refine ⟨C, hC, ?_⟩
  intro X hX N hN hτ
  have hNa0 : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  have hτ1 : (1 : ℝ) ≤ ((-N).natAbs.divisors.card : ℝ) := by
    rw [Int.natAbs_neg]
    have : 0 < N.natAbs.divisors.card :=
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hNa0⟩
    exact_mod_cast this
  intro D Y M N₀ c a G i j₁ j₀ hD hY hM hN₀ hHDYMN hcsq hasq hca hcH haH hcaH hline hG hi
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
    calc X ^ (δ / 128) ≤ X ^ (δ / 64) :=
          Real.rpow_le_rpow_of_exponent_le hX (by linarith)
      _ = (X ^ δ) ^ (1 / 64 : ℝ) := by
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
  -- the injection into the matrix region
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
      Finset.mem_Icc, Set.mem_setOf_eq] at ht₁ ht₂
    exact cellMat_inj hN ht₁.1.1 ht₂.1.1 (lt_of_lt_of_le hDYM ht₁.1.2.1.1) ht₁.2.1 ht₂.2.1
      ht₁.2.2.1 ht₂.2.2.1 heq
  have hcard : (T.card : ℝ) ≤
      ((KcShiftTII.fiberRegion (-N) A (N₀ : ℝ) 1 16 1 2 ((i : ℝ) / G) (((i : ℝ) + 1) / G) (c * a) ap bp
        W).card : ℝ) := by
    exact_mod_cast Finset.card_le_card_of_injOn (cellMat N) hmem hinj
  -- the main term and the error term
  have hP := KcThm26.BadB.L7_prod_inv_succ_le (c * a) hSsq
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
  have hminX : min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) ≤ X ^ (-(δ / 64)) := by
    calc min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) ≤ (X ^ δ) ^ (-1 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hmin (by norm_num)
      _ = X ^ (-(δ / 8)) := by rw [← Real.rpow_mul hXpos.le]; ring_nf
      _ ≤ X ^ (-(δ / 64)) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hτ0 : (0 : ℝ) ≤ ((-N).natAbs.divisors.card : ℝ) ^ 3 := by positivity
  have habs := abs_le.mp h
  have hold : (T.card : ℝ) ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
      (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
        C * ((-N).natAbs.divisors.card : ℝ) ^ 3 * ((c * a : ℕ) : ℝ) ^ 5 *
          X ^ (-(δ / 64))) := by
    calc (T.card : ℝ)
        ≤ _ := hcard
      _ ≤ A * (N₀ : ℝ) * ((6 / Real.pi ^ 2) * (16 - 1) * (2 - 1) * (((i : ℝ) + 1) / G - i / G) *
            (∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1))) +
          C * ((c * a : ℕ) : ℝ) ^ 4 * A * (N₀ : ℝ) * ((-N).natAbs.divisors.card : ℝ) ^ 3 *
            min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) := by linarith [habs.2]
      _ ≤ A * (N₀ : ℝ) * (10 / ((G : ℝ) * c * a)) +
          A * (N₀ : ℝ) * (C * ((-N).natAbs.divisors.card : ℝ) ^ 3 * ((c * a : ℕ) : ℝ) ^ 5 *
            X ^ (-(δ / 64))) := by
          have hAN : 0 ≤ A * (N₀ : ℝ) := by positivity
          refine add_le_add (mul_le_mul_of_nonneg_left hmain hAN) ?_
          have e : C * ((c * a : ℕ) : ℝ) ^ 4 * A * (N₀ : ℝ) * ((-N).natAbs.divisors.card : ℝ) ^ 3 *
              min A (N₀ : ℝ) ^ (-1 / 8 : ℝ) = A * (N₀ : ℝ) * (C * ((-N).natAbs.divisors.card : ℝ) ^ 3 *
                (((c * a : ℕ) : ℝ) ^ 4 * min A (N₀ : ℝ) ^ (-1 / 8 : ℝ))) := by ring
          rw [e]
          refine mul_le_mul_of_nonneg_left ?_ hAN
          have e2 : C * ((-N).natAbs.divisors.card : ℝ) ^ 3 * ((c * a : ℕ) : ℝ) ^ 5 *
              X ^ (-(δ / 64)) = C * ((-N).natAbs.divisors.card : ℝ) ^ 3 *
                (((c * a : ℕ) : ℝ) ^ 5 * X ^ (-(δ / 64))) := by ring
          rw [e2]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hS45 hminX (by positivity) (by positivity)
      _ = (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
          (10 / ((G : ℝ) * (c : ℝ) * (a : ℝ)) +
            C * ((-N).natAbs.divisors.card : ℝ) ^ 3 * ((c * a : ℕ) : ℝ) ^ 5 * X ^ (-(δ / 64))) := by
          rw [hAdef]; ring

  have hτ' : ((-N).natAbs.divisors.card : ℝ) ^ 3 ≤ X ^ (δ / 128) := by
    simpa only [Int.natAbs_neg] using hτ
  have hτdec : ((-N).natAbs.divisors.card : ℝ) ^ 3 * X ^ (-(δ / 64)) ≤
      X ^ (-(δ / 128)) := by
    calc
      _ ≤ X ^ (δ / 128) * X ^ (-(δ / 64)) :=
        mul_le_mul_of_nonneg_right hτ' (Real.rpow_nonneg hXpos.le _)
      _ = _ := by
        rw [← Real.rpow_add hXpos]
        congr 1
        ring
  have herr : C * ((-N).natAbs.divisors.card : ℝ) ^ 3 * ((c * a : ℕ) : ℝ) ^ 5 *
      X ^ (-(δ / 64)) ≤ C * ((c * a : ℕ) : ℝ) ^ 5 * X ^ (-(δ / 128)) := by
    calc
      _ = (C * ((c * a : ℕ) : ℝ) ^ 5) *
          (((-N).natAbs.divisors.card : ℝ) ^ 3 * X ^ (-(δ / 64))) := by ring
      _ ≤ (C * ((c * a : ℕ) : ℝ) ^ 5) * X ^ (-(δ / 128)) :=
        mul_le_mul_of_nonneg_left hτdec (by positivity)
      _ = _ := rfl
  exact hold.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl herr)
    (by positivity : 0 ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)))

end KcThm26.BadB.Sh

end SourcePart001

