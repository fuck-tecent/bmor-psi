import Mathlib
import Conjectures.Goldbach.ChowlaHadicFiberEquidistribution
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.Defs

/-! H-C1, part 1: FiberEquiShiftStmt (Proposition I.6.1 at the shift).

For a negative determinant the region is the one of ChowlaFiber.primitive_matrix_estimate.
For a positive determinant the involution `((x, c), (y, d)) ↦ ((x, x - c), (y, y - d))`
changes the sign of the determinant, replaces the window `[c₁, c₂]` by `[1 - c₂, 1 - c₁]`
and the line data `(ap, bp)` by `(ap + bp, -bp)`. -/

namespace KcShiftTII.C1

open Finset ChowlaFiber

/-- Membership in the region of ChowlaFiber.primitiveLineRegion, unfolded. -/
theorem mem_prim {D : ℤ} {A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {S : ℕ} {ap bp : ℕ → ℤ} {x c y d : ℤ} :
    ((x, c), (y, d)) ∈ primitiveLineRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp ↔
      (A * a₁ ≤ (x : ℝ) ∧ (x : ℝ) ≤ A * a₂ ∧ B * b₁ ≤ (y : ℝ) ∧ (y : ℝ) ≤ B * b₂ ∧ x ≠ 0 ∧
        c₁ * (x : ℝ) ≤ (c : ℝ) ∧ (c : ℝ) ≤ c₂ * (x : ℝ) ∧ x * d - c * y = D) ∧
      (∀ p ∈ S.primeFactors, (p : ℤ) ∣ ap p * x + bp p * c) ∧ IsCoprime x c := by
  classical
  unfold primitiveLineRegion lineRegion
  rw [Finset.mem_filter, Finset.mem_filter, region_iff]
  simp only [lineCondition, determinant]
  tauto

/-- Membership in fiberRegion, unfolded. -/
theorem mem_fiber {D : ℤ} {A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {S : ℕ} {ap bp : ℕ → ℤ} {W : ℤ}
    {x c y d : ℤ} :
    ((x, c), (y, d)) ∈ fiberRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp W ↔
      (A * a₁ ≤ (x : ℝ) ∧ (x : ℝ) ≤ A * a₂ ∧ -W ≤ c ∧ c ≤ W ∧
        B * b₁ ≤ (y : ℝ) ∧ (y : ℝ) ≤ B * b₂ ∧ -W ≤ d ∧ d ≤ W) ∧
      x ≠ 0 ∧ c₁ * (x : ℝ) ≤ (c : ℝ) ∧ (c : ℝ) ≤ c₂ * (x : ℝ) ∧ x * d - c * y = D ∧
      IsCoprime x c ∧ ∀ p ∈ S.primeFactors, (p : ℤ) ∣ ap p * x + bp p * c := by
  classical
  unfold fiberRegion
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  tauto

/-- The entries `c, d` of a matrix of the region are bounded by `32 (A+1)(B+1)`. -/
theorem entries_le {D : ℤ} {A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {x c y d : ℤ}
    (hA : 0 < A) (hB : 0 < B) (hDAB : (D.natAbs : ℝ) ≤ A * B)
    (ha₁ : 1 ≤ a₁) (ha₂ : a₂ ≤ 16) (hb₁ : 1 ≤ b₁) (hb₂ : b₂ ≤ 16)
    (hc₁ : 0 ≤ c₁) (hc₂ : c₂ ≤ 1)
    (hx1 : A * a₁ ≤ (x : ℝ)) (hx2 : (x : ℝ) ≤ A * a₂) (hy1 : B * b₁ ≤ (y : ℝ))
    (hy2 : (y : ℝ) ≤ B * b₂) (hcx1 : c₁ * (x : ℝ) ≤ (c : ℝ)) (hcx2 : (c : ℝ) ≤ c₂ * (x : ℝ))
    (hdet : x * d - c * y = D) :
    |(c : ℝ)| ≤ 32 * (A + 1) * (B + 1) ∧ |(d : ℝ)| ≤ 32 * (A + 1) * (B + 1) := by
  have hxA : A ≤ (x : ℝ) := by nlinarith
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le hA hxA
  have hc0 : (0 : ℝ) ≤ c := le_trans (mul_nonneg hc₁ hx0.le) hcx1
  have hcx : (c : ℝ) ≤ x := le_trans hcx2 (by nlinarith)
  have hy0 : (0 : ℝ) ≤ y := le_trans (by nlinarith) hy1
  have hdetR : (x : ℝ) * d = (D : ℝ) + c * y := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hdet
    push_cast at this
    linarith
  have hDabs : |(D : ℝ)| ≤ A * B := by
    have e : (D.natAbs : ℝ) = |(D : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [← e]
    exact hDAB
  constructor
  · rw [abs_of_nonneg hc0]
    nlinarith
  · have hxd : |(x : ℝ) * d| ≤ A * B + x * y := by
      rw [hdetR]
      calc |(D : ℝ) + c * y| ≤ |(D : ℝ)| + |(c : ℝ) * y| := abs_add_le _ _
        _ ≤ A * B + x * y := by
          rw [abs_of_nonneg (mul_nonneg hc0 hy0)]
          gcongr
    rw [abs_mul, abs_of_pos hx0] at hxd
    have hAB : A * B ≤ (x : ℝ) * B := by nlinarith
    have hd : (x : ℝ) * |(d : ℝ)| ≤ (x : ℝ) * (B + y) := by nlinarith
    have hd' : |(d : ℝ)| ≤ B + y := le_of_mul_le_mul_left hd hx0
    nlinarith

/-- With a large window the two regions coincide. -/
theorem fiber_eq_prim {D : ℤ} {A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {S : ℕ} {ap bp : ℕ → ℤ} {W : ℤ}
    (hA : 0 < A) (hB : 0 < B) (hDAB : (D.natAbs : ℝ) ≤ A * B)
    (ha₁ : 1 ≤ a₁) (ha₂ : a₂ ≤ 16) (hb₁ : 1 ≤ b₁) (hb₂ : b₂ ≤ 16)
    (hc₁ : 0 ≤ c₁) (hc₂ : c₂ ≤ 1) (hW : 32 * (A + 1) * (B + 1) ≤ (W : ℝ)) :
    fiberRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp W =
      primitiveLineRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp := by
  ext ⟨⟨x, c⟩, y, d⟩
  rw [mem_fiber, mem_prim]
  constructor
  · rintro ⟨⟨h1, h2, -, -, h3, h4, -, -⟩, h5, h6, h7, h8, h9, h10⟩
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h10, h9⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h10, h9⟩
    obtain ⟨hcb, hdb⟩ := entries_le hA hB hDAB ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ h1 h2 h3 h4 h6 h7 h8
    have hc' := abs_le.mp (le_trans hcb hW)
    have hd' := abs_le.mp (le_trans hdb hW)
    refine ⟨⟨h1, h2, ?_, ?_, h3, h4, ?_, ?_⟩, h5, h6, h7, h8, h9, h10⟩
    · have : ((-W : ℤ) : ℝ) ≤ (c : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · exact_mod_cast hc'.2
    · have : ((-W : ℤ) : ℝ) ≤ (d : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · exact_mod_cast hd'.2

/-- The involution changing the sign of the determinant. -/
def flip (M : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((M.1.1, M.1.1 - M.1.2), (M.2.1, M.2.1 - M.2.2))

theorem flip_flip (M : (ℤ × ℤ) × (ℤ × ℤ)) : flip (flip M) = M := by
  rcases M with ⟨⟨x, c⟩, y, d⟩
  simp [flip]

theorem isCoprime_sub_iff {x c : ℤ} : IsCoprime x (x - c) ↔ IsCoprime x c := by
  constructor
  · rintro ⟨u, v, h⟩
    exact ⟨u + v, -v, by linear_combination h⟩
  · rintro ⟨u, v, h⟩
    exact ⟨u + v, -v, by linear_combination h⟩

theorem flip_mem {D : ℤ} {A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {S : ℕ} {ap bp : ℕ → ℤ}
    {M : (ℤ × ℤ) × (ℤ × ℤ)}
    (hM : M ∈ primitiveLineRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp) :
    flip M ∈ primitiveLineRegion (-D) A B a₁ a₂ b₁ b₂ (1 - c₂) (1 - c₁) S
      (fun p => ap p + bp p) (fun p => -bp p) := by
  rcases M with ⟨⟨x, c⟩, y, d⟩
  rw [mem_prim] at hM
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h10, h9⟩ := hM
  show ((x, x - c), (y, y - d)) ∈ _
  rw [mem_prim]
  refine ⟨⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩, ?_, isCoprime_sub_iff.mpr h9⟩
  · push_cast; linarith
  · push_cast; linarith
  · rw [← h8]; ring
  · intro p hp
    have := h10 p hp
    rwa [show (ap p + bp p) * x + -bp p * (x - c) = ap p * x + bp p * c by ring]

theorem flip_mem' {D : ℤ} {A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} {S : ℕ} {ap bp : ℕ → ℤ}
    {M : (ℤ × ℤ) × (ℤ × ℤ)}
    (hM : M ∈ primitiveLineRegion (-D) A B a₁ a₂ b₁ b₂ (1 - c₂) (1 - c₁) S
      (fun p => ap p + bp p) (fun p => -bp p)) :
    flip M ∈ primitiveLineRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp := by
  have h := flip_mem hM
  have e1 : (1 : ℝ) - (1 - c₁) = c₁ := by ring
  have e2 : (1 : ℝ) - (1 - c₂) = c₂ := by ring
  rw [e1, e2, neg_neg] at h
  have e3 : (fun p => (ap p + bp p) + -bp p) = ap := by funext p; ring
  have e4 : (fun p => -(-bp p)) = bp := by funext p; ring
  rw [e3, e4] at h
  exact h

theorem card_flip (D : ℤ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (S : ℕ) (ap bp : ℕ → ℤ) :
    (primitiveLineRegion D A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp).card =
      (primitiveLineRegion (-D) A B a₁ a₂ b₁ b₂ (1 - c₂) (1 - c₁) S
        (fun p => ap p + bp p) (fun p => -bp p)).card := by
  refine Finset.card_bij' (fun M _ => flip M) (fun M _ => flip M)
    (fun M hM => flip_mem hM) (fun M hM => flip_mem' hM)
    (fun M _ => flip_flip M) (fun M _ => flip_flip M)

/-- The estimate for a negative determinant, from ChowlaFiber.primitive_matrix_estimate. -/
theorem neg_case :
    ∃ C : ℝ, 0 < C ∧ ∀ (Dt : ℤ) (S : ℕ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (ap bp : ℕ → ℤ),
      Dt < 0 → 0 < S → 0 < A → 0 < B → (Dt.natAbs : ℝ) ≤ A * B →
      Squarefree S → S.Coprime Dt.natAbs →
      (∀ p ∈ S.primeFactors, ¬ ((p : ℤ) ∣ ap p ∧ (p : ℤ) ∣ bp p)) →
      1 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 16 → 1 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 16 →
      0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 →
      |((primitiveLineRegion Dt A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp).card : ℝ) -
        A * B * ((6 / Real.pi ^ 2) * (a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁) *
          (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)))| ≤
        C * (S : ℝ) ^ 4 * A * B * (Dt.natAbs.divisors.card : ℝ) ^ 3 * min A B ^ (-1 / 8 : ℝ) := by
  obtain ⟨C, hC, h⟩ := primitive_matrix_estimate
  refine ⟨C, hC, ?_⟩
  intro Dt S A B a₁ a₂ b₁ b₂ c₁ c₂ ap bp hD hS hA hB hDAB hsq hcop hline
    ha₁ ha ha₂ hb₁ hb hb₂ hc₁ hc hc₂
  have hH : 0 < Dt.natAbs := Int.natAbs_pos.mpr hD.ne
  have hDe : Dt = -((Dt.natAbs : ℕ) : ℤ) := by omega
  have := h Dt.natAbs S A B a₁ a₂ b₁ b₂ c₁ c₂ ap bp hH hS hA hB hDAB hsq hcop hline
    ha₁ ha ha₂ hb₁ hb hb₂ hc₁ hc hc₂
  rw [← hDe] at this
  exact this

theorem fiberEquiShift : FiberEquiShiftStmt := by
  obtain ⟨C, hC, h⟩ := neg_case
  refine ⟨C, hC, ?_⟩
  intro Dt S A B a₁ a₂ b₁ b₂ c₁ c₂ ap bp Wd hD0 hS hA hB hDAB hsq hcop _hSsmall hline
    ha₁ ha ha₂ hb₁ hb hb₂ hc₁ hc hc₂ hW
  rw [fiber_eq_prim hA hB hDAB ha₁ ha₂ hb₁ hb₂ hc₁ hc₂ hW]
  rcases lt_or_gt_of_ne hD0 with hneg | hpos
  · exact h Dt S A B a₁ a₂ b₁ b₂ c₁ c₂ ap bp hneg hS hA hB hDAB hsq hcop hline
      ha₁ ha ha₂ hb₁ hb hb₂ hc₁ hc hc₂
  · rw [card_flip]
    have hline' : ∀ p ∈ S.primeFactors,
        ¬ ((p : ℤ) ∣ (fun p => ap p + bp p) p ∧ (p : ℤ) ∣ (fun p => -bp p) p) := by
      intro p hp ⟨h1, h2⟩
      apply hline p hp
      have h2' : (p : ℤ) ∣ bp p := (dvd_neg).mp h2
      refine ⟨?_, h2'⟩
      have := dvd_sub h1 h2'
      simpa using this
    have hna : (-Dt).natAbs = Dt.natAbs := Int.natAbs_neg Dt
    have key := h (-Dt) S A B a₁ a₂ b₁ b₂ (1 - c₂) (1 - c₁) (fun p => ap p + bp p)
      (fun p => -bp p) (by omega) hS hA hB (by rw [hna]; exact hDAB) hsq (by rw [hna]; exact hcop)
      hline' ha₁ ha ha₂ hb₁ hb hb₂ (by linarith) (by linarith) (by linarith)
    rw [hna] at key
    have e : (1 - c₁) - (1 - c₂) = c₂ - c₁ := by ring
    rw [e] at key
    exact key

end KcShiftTII.C1
