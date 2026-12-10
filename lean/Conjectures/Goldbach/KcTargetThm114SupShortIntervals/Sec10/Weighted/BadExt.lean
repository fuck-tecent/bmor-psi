import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Bad.L69
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Bad.Trans
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.One

/-! Lemma 5.4 with an extra test on the second ratio `r2Fib` (block (e), Proposition 10.17,
Step 5).  This file handles the `wE` row sum corresponding to `¬ ext c (r2Fib N g v)`.

Method:
* `CellProp3` and `cell3_of_fiber`: 3D sub-box count from `FiberEquiStmt` on
  `[A a₁, A a₂] × [B₀ b₁, B₀ b₂] × [i₃ / G, (i₃ + 1) / G]`.
* `measure_unit_shift`, `bad3_slice_card_le`, `bad3_cells_card_le`: for each `(i₁, i₂)`, the
  variation of `N / (x y)` is at most `16 / G`, so `r2Fib` lies in an interval of width `17 / G`.
  By 1-periodicity and the switching set `Z`, the number of bad `i₃ < G` is at most
  `G μ + 54 #Z`.
* `ext_reindex`: reindexing of the `wE` row sum by `(c, b, a, m, j₀)` via `L4_abstract`.
* `ext_j0_sum` and `ext_rows_core`: 3D `j₀`-sum via `L6_j0_count`, summation via `L8_aux_sum`,
  and final numerics with `G = ⌈H^(c₀/6)⌉₊`.
* `ExtCond`, `ExtRowsAt`, `extRows_at`: translation to `Family` and `KcSec10.W` definitions. -/

namespace KcSec10.W

open Finset MeasureTheory KcThm26 KcThm26.BadB KcThm26.MinRed

open scoped BigOperators

/-! ### Section 1: 3D cell count from `FiberEquiStmt` -/

open Classical in
/-- Per-3D-cell base-point count supplied by `FiberEquiStmt`. -/
def CellProp3 (H : ℕ) (δ c₀ C_F : ℝ) : Prop :=
  ∀ D Y M N₀ c a G i₁ i₂ i₃ : ℕ, ∀ j₁ j₀ : ℤ,
    1 ≤ D → 1 ≤ Y → (H : ℝ) ^ δ ≤ (M : ℝ) → (H : ℝ) ^ δ ≤ (N₀ : ℝ) →
    (H : ℝ) ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
    Squarefree c → Squarefree a → Nat.Coprime c a → Nat.Coprime c H → Nat.Coprime a H →
    ((c * a : ℕ) : ℝ) ≤ (H : ℝ) ^ c₀ →
    (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) →
    1 ≤ G → i₁ < G → i₂ < G → i₃ < G →
    let A : ℝ := (D : ℝ) * (Y : ℝ) * (M : ℝ)
    let a₁ : ℝ := 1 + 15 * (i₁ : ℝ) / (G : ℝ)
    let a₂ : ℝ := 1 + 15 * ((i₁ : ℝ) + 1) / (G : ℝ)
    let b₁ : ℝ := 1 + (i₂ : ℝ) / (G : ℝ)
    let b₂ : ℝ := 1 + ((i₂ : ℝ) + 1) / (G : ℝ)
    ((((Finset.range H) ×ˢ (Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ
        Finset.Icc N₀ (2 * N₀))).filter
      (fun t : ℕ × (ℕ × ℕ) =>
        (H : ℤ) ∣ (t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ) ∧
        Int.gcd (t.2.1 : ℤ) (((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / (H : ℤ)) = 1 ∧
        c ∣ t.2.1 ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) +
          j₁ * ((((((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / (H : ℤ) : ZMod t.2.1)⁻¹).val : ℕ) : ℤ) ∧
        A * a₁ ≤ (t.2.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ A * a₂ ∧
        (N₀ : ℝ) * b₁ ≤ (t.2.2 : ℝ) ∧ (t.2.2 : ℝ) ≤ (N₀ : ℝ) * b₂ ∧
        (i₃ : ℝ) / (G : ℝ) ≤ rFib H t.1 t.2 ∧
        rFib H t.1 t.2 ≤ ((i₃ : ℝ) + 1) / (G : ℝ))).card : ℝ) ≤
      (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) *
        (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
          C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀))

set_option maxHeartbeats 1000000 in
theorem cell3_of_fiber (hFib : FiberEquiStmt) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ c₀ C_F : ℝ, 0 < c₀ ∧ 0 < C_F ∧ ∃ H₇ : ℕ, 4 ≤ H₇ ∧
      ∀ H : ℕ, H₇ ≤ H → CellProp3 H δ c₀ C_F := by
  obtain ⟨c₀, C, hc₀, hC, H₀, hH₀, hF⟩ := hFib δ hδ0 hδ1
  refine ⟨c₀, C, hc₀, hC, H₀, hH₀, ?_⟩
  intro H hH D Y M N₀ c a G i₁ i₂ i₃ j₁ j₀ hD hY hM hN₀ hHDYMN hcsq hasq hca hcH haH hcaH
    hline hG hi₁ hi₂ hi₃
  dsimp only
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hHrp : (0 : ℝ) < (H : ℝ) ^ δ := Real.rpow_pos_of_pos hHpos _
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le hHrp hM
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hA : (H : ℝ) ^ δ ≤ (D : ℝ) * Y * M := by
    have h1 : (1 : ℝ) ≤ (D : ℝ) * Y := by nlinarith
    have : (M : ℝ) ≤ (D : ℝ) * Y * M := by nlinarith
    linarith
  have hc1 : 0 < c := Nat.pos_of_ne_zero hcsq.ne_zero
  have ha1 : 0 < a := Nat.pos_of_ne_zero hasq.ne_zero
  have hS1 : 1 ≤ c * a := Nat.mul_pos hc1 ha1
  have hSsq : Squarefree (c * a) := (Nat.squarefree_mul hca).mpr ⟨hcsq, hasq⟩
  have hSH : Nat.Coprime (c * a) H := Nat.Coprime.mul_left hcH haH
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
  set a₁ : ℝ := 1 + 15 * (i₁ : ℝ) / (G : ℝ)
  set a₂ : ℝ := 1 + 15 * ((i₁ : ℝ) + 1) / (G : ℝ)
  set b₁ : ℝ := 1 + (i₂ : ℝ) / (G : ℝ)
  set b₂ : ℝ := 1 + ((i₂ : ℝ) + 1) / (G : ℝ)
  set c₁ : ℝ := (i₃ : ℝ) / (G : ℝ)
  set c₂ : ℝ := ((i₃ : ℝ) + 1) / (G : ℝ)
  have ha₁ : 1 ≤ a₁ := by
    have : 0 ≤ 15 * (i₁ : ℝ) / (G : ℝ) := by positivity
    linarith
  have ha₁₂ : a₁ ≤ a₂ := by
    have : 15 * (i₁ : ℝ) / (G : ℝ) ≤ 15 * ((i₁ : ℝ) + 1) / (G : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hGpos.le
    linarith
  have ha₂ : a₂ ≤ 16 := by
    have h1 : ((i₁ : ℝ) + 1) / (G : ℝ) ≤ 1 := by
      rw [div_le_one hGpos]
      have : i₁ + 1 ≤ G := hi₁
      exact_mod_cast this
    have h2 : 15 * ((i₁ : ℝ) + 1) / (G : ℝ) = 15 * (((i₁ : ℝ) + 1) / (G : ℝ)) := by ring
    linarith
  have hb₁ : 1 ≤ b₁ := by
    have : 0 ≤ (i₂ : ℝ) / (G : ℝ) := by positivity
    linarith
  have hb₁₂ : b₁ ≤ b₂ := by
    have : (i₂ : ℝ) / (G : ℝ) ≤ ((i₂ : ℝ) + 1) / (G : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hGpos.le
    linarith
  have hb₂ : b₂ ≤ 2 := by
    have h1 : ((i₂ : ℝ) + 1) / (G : ℝ) ≤ 1 := by
      rw [div_le_one hGpos]
      have : i₂ + 1 ≤ G := hi₂
      exact_mod_cast this
    linarith
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₁₂ : c₁ ≤ c₂ := div_le_div_of_nonneg_right (by linarith) hGpos.le
  have hc₂ : c₂ ≤ 1 := by
    rw [div_le_one hGpos]
    have : i₃ + 1 ≤ G := hi₃
    exact_mod_cast this
  have h := hF H hH ((D : ℝ) * Y * M) (N₀ : ℝ) hA hN₀ hHDYMN (c * a) hS1 hSsq hSH hcaH
    ap bp hlineF a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₁₂ ha₂ hb₁ hb₁₂ hb₂ hc₁ hc₁₂ hc₂
  have hAB : (0 : ℝ) < (D : ℝ) * Y * M * N₀ :=
    mul_pos (mul_pos (mul_pos (by exact_mod_cast (by omega : 0 < D)) (by exact_mod_cast (by omega : 0 < Y)))
      (lt_of_lt_of_le hHrp hM)) (lt_of_lt_of_le hHrp hN₀)
  refine (L7_card_le_of_abs hAB h ?_).trans ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at ht ⊢
    obtain ⟨⟨htH, ⟨hx1, _⟩, ⟨_, _⟩⟩, hdvd, hgcd, hcx, hax, hxa1, hxa2, hyb1, hyb2, hr1, hr2⟩ := ht
    have hM1 : 0 < M := Nat.cast_pos.mp hMpos
    have hDYM : 0 < D * Y * M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hM1
    have hxpos : 0 < t.2.1 := lt_of_lt_of_le hDYM hx1
    have hxr : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hxpos
    refine ⟨⟨htH, ⟨Nat.ceil_le.mpr hxa1, Nat.le_floor hxa2⟩,
      ⟨Nat.ceil_le.mpr hyb1, Nat.le_floor hyb2⟩⟩, ?_⟩
    set z : ℤ := ((t.2.2 : ℤ) - (t.1 : ℤ) * (t.2.1 : ℤ)) / (H : ℤ) with hz
    have : NeZero t.2.1 := ⟨hxpos.ne'⟩
    have hyz : (t.2.2 : ℤ) = (t.1 : ℤ) * (t.2.1 : ℤ) + (H : ℤ) * z := by
      rw [hz, Int.mul_ediv_cancel' hdvd]; ring
    have hcop : Nat.Coprime t.2.1 z.natAbs := by
      rw [Int.gcd_eq_natAbs] at hgcd
      simpa using hgcd
    have hunit : IsUnit ((z : ZMod t.2.1)) := by
      have hic : IsCoprime (t.2.1 : ℤ) z := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
      obtain ⟨u, v, huv⟩ := hic
      apply IsUnit.of_mul_eq_one (v : ZMod t.2.1)
      have := congrArg (fun w : ℤ => (w : ZMod t.2.1)) huv
      push_cast at this
      rw [ZMod.natCast_self, mul_zero, zero_add] at this
      rw [mul_comm]; exact this
    refine ⟨z, hyz, hcop, ((z : ZMod t.2.1)⁻¹).val, ZMod.val_lt _, ?_, ?_, ?_, ?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.mul_inv_of_unit _ hunit, sub_self]
    · unfold rFib at hr1
      exact (le_div_iff₀ hxr).mp hr1
    · unfold rFib at hr2
      exact (div_le_iff₀ hxr).mp hr2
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
  · refine mul_le_mul_of_nonneg_left ?_ hAB.le
    refine add_le_add ?_ le_rfl
    have hP := L7_prod_inv_succ_le (c * a) hSsq
    have hP0 : 0 ≤ ∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) :=
      Finset.prod_nonneg (fun p _ => by positivity)
    have haG : a₂ - a₁ = 15 / (G : ℝ) := by simp only [a₁, a₂]; field_simp; ring
    have hbG : b₂ - b₁ = 1 / (G : ℝ) := by simp only [b₁, b₂]; field_simp; ring
    have hcG : c₂ - c₁ = 1 / (G : ℝ) := by simp only [c₁, c₂]; field_simp; ring
    rw [haG, hbG, hcG]
    have hca_r : ((c * a : ℕ) : ℝ) = (c : ℝ) * a := by push_cast; ring
    rw [hca_r] at hP
    have hcr : (0 : ℝ) < c := by exact_mod_cast hc1
    have har : (0 : ℝ) < a := by exact_mod_cast ha1
    have hpi0 : 0 < Real.pi ^ 2 := by positivity
    have h6 : 6 / Real.pi ^ 2 * 15 ≤ 10 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpi0]
      nlinarith [Real.pi_gt_three]
    calc 6 / Real.pi ^ 2 * (15 / (G : ℝ)) * (1 / (G : ℝ)) * (1 / (G : ℝ)) *
          ∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1)
        = (6 / Real.pi ^ 2 * 15) * (1 / (G : ℝ) ^ 3) *
          ∏ p ∈ (c * a).primeFactors, (1 : ℝ) / ((p : ℝ) + 1) := by ring
      _ ≤ 10 * (1 / (G : ℝ) ^ 3) * (1 / ((c : ℝ) * a)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h6 (by positivity)) hP hP0 (by positivity)
      _ = 10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) := by field_simp

/-! ### Section 2: Measure shift and 3D bad-cell count -/

/-- For a 1-periodic predicate `P` and `σ ∈ [0,1]`, the outer measure of `[σ - 1, σ] ∩ {P}` is
at most that of `[0, 1] ∩ {P}`. -/
lemma measure_unit_shift (P : ℝ → Prop) (hper : ∀ ρ : ℝ, ∀ m : ℤ, P (ρ + m) ↔ P ρ)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    volume (Set.Icc (σ - 1) σ ∩ {ρ | P ρ}) ≤ volume (Set.Icc (0 : ℝ) 1 ∩ {ρ | P ρ}) := by
  set S : Set ℝ := {ρ | P ρ}
  have hsub : Set.Icc (σ - 1) σ ∩ S ⊆
      ({σ - 1} : Set ℝ) ∪ ((Set.Ioc (σ - 1) 0 ∩ S) ∪ (Set.Icc 0 σ ∩ S)) := by
    intro x ⟨⟨hx1, hx2⟩, hxS⟩
    rcases lt_or_eq_of_le hx1 with hlt | heq
    · rcases le_or_gt x 0 with h0 | h0
      · exact Or.inr (Or.inl ⟨⟨hlt, h0⟩, hxS⟩)
      · exact Or.inr (Or.inr ⟨⟨h0.le, hx2⟩, hxS⟩)
    · exact Or.inl heq.symm
  have himg : (fun x : ℝ => x + 1) '' (Set.Ioc (σ - 1) 0 ∩ S) = Set.Ioc σ 1 ∩ S := by
    ext y
    constructor
    · rintro ⟨x, ⟨⟨hx1, hx2⟩, hxS⟩, rfl⟩
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      show P (x + 1)
      have := (hper x 1).mp
      simpa using (hper x 1).mpr hxS
    · rintro ⟨⟨hy1, hy2⟩, hyS⟩
      refine ⟨y - 1, ⟨⟨by linarith, by linarith⟩, ?_⟩, by ring⟩
      show P (y - 1)
      have h1 : y - 1 + ((1 : ℤ) : ℝ) = y := by push_cast; ring
      have := (hper (y - 1) 1).mp
      rw [h1] at this
      exact this hyS
  have hshift : volume (Set.Ioc (σ - 1) 0 ∩ S) = volume (Set.Ioc σ 1 ∩ S) := by
    rw [← himg, Set.image_add_right, measure_preimage_add_right]
  have hpart1 : (Set.Icc (0 : ℝ) 1 ∩ S) ∩ Set.Iic σ = Set.Icc 0 σ ∩ S := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    constructor
    · rintro ⟨⟨⟨h0, _⟩, hS⟩, hs⟩; exact ⟨⟨h0, hs⟩, hS⟩
    · rintro ⟨⟨h0, hs⟩, hS⟩; exact ⟨⟨⟨h0, hs.trans hσ1⟩, hS⟩, hs⟩
  have hpart2 : (Set.Icc (0 : ℝ) 1 ∩ S) \ Set.Iic σ = Set.Ioc σ 1 ∩ S := by
    ext x
    simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic, Set.mem_Ioc, not_le]
    constructor
    · rintro ⟨⟨⟨_, h1⟩, hS⟩, hs⟩; exact ⟨⟨hs, h1⟩, hS⟩
    · rintro ⟨⟨hs, h1⟩, hS⟩; exact ⟨⟨⟨hσ0.trans hs.le, h1⟩, hS⟩, hs⟩
  calc volume (Set.Icc (σ - 1) σ ∩ S)
      ≤ volume (({σ - 1} : Set ℝ) ∪ ((Set.Ioc (σ - 1) 0 ∩ S) ∪ (Set.Icc 0 σ ∩ S))) :=
        measure_mono hsub
    _ ≤ volume ({σ - 1} : Set ℝ) + volume ((Set.Ioc (σ - 1) 0 ∩ S) ∪ (Set.Icc 0 σ ∩ S)) :=
        measure_union_le _ _
    _ ≤ 0 + (volume (Set.Ioc (σ - 1) 0 ∩ S) + volume (Set.Icc 0 σ ∩ S)) := by
        rw [Real.volume_singleton]
        exact add_le_add_right (measure_union_le _ _) _
    _ = volume (Set.Icc 0 σ ∩ S) + volume (Set.Ioc σ 1 ∩ S) := by
        rw [zero_add, hshift, add_comm]
    _ = volume ((Set.Icc (0 : ℝ) 1 ∩ S) ∩ Set.Iic σ) +
          volume ((Set.Icc (0 : ℝ) 1 ∩ S) \ Set.Iic σ) := by
        rw [hpart1, hpart2]
    _ = volume (Set.Icc (0 : ℝ) 1 ∩ S) := measure_inter_add_diff _ measurableSet_Iic

/-- Indices `i₃ < G` whose shifted interval `[σ₀ - (i₃+1)/G, σ₁ - i₃/G]` contains a point
failing `P`. -/
noncomputable def badSlice (G : ℕ) (σ₀ σ₁ : ℝ) (P : ℝ → Prop) : Finset ℕ :=
  by
    classical
    exact (Finset.range G).filter (fun i₃ =>
      ∃ u : ℝ, σ₀ - ((i₃ : ℝ) + 1) / (G : ℝ) ≤ u ∧ u ≤ σ₁ - (i₃ : ℝ) / (G : ℝ) ∧ ¬ P u)

lemma badSlice_card_le (G : ℕ) (hG : 1 ≤ G) (σ₀ σ₁ : ℝ) (hσ0 : 0 ≤ σ₀) (hσ01 : σ₀ ≤ σ₁)
    (hσ1 : σ₁ ≤ 1) (hσw : σ₁ - σ₀ ≤ 16 / (G : ℝ)) (P : ℝ → Prop)
    (hper : ∀ ρ : ℝ, ∀ m : ℤ, P (ρ + m) ↔ P ρ) (μ : ℝ)
    (hmeas : volume.real (Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ P ρ}) ≤ μ)
    (Z : Finset ℝ) (hZ01 : ∀ z ∈ Z, 0 ≤ z ∧ z < 1)
    (hsw : ∀ ρ ρ' : ℝ, ρ ≤ ρ' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (ρ ≤ z + m ∧ z + m ≤ ρ')) →
      (P ρ ↔ P ρ')) :
    ((badSlice G σ₀ σ₁ P).card : ℝ) ≤ (G : ℝ) * μ + 54 * (Z.card : ℝ) := by
  classical
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  let isBdry : ℕ → Prop := fun i₃ =>
    ∃ z ∈ Z, ∃ m : ℤ, σ₀ - ((i₃ : ℝ) + 1) / (G : ℝ) ≤ z + (m : ℝ) ∧
      z + (m : ℝ) ≤ σ₁ - (i₃ : ℝ) / (G : ℝ)
  set B := (badSlice G σ₀ σ₁ P).filter isBdry with hBdef
  set I := (badSlice G σ₀ σ₁ P).filter (fun i₃ => ¬ isBdry i₃) with hIdef
  have hsplit : (badSlice G σ₀ σ₁ P).card = B.card + I.card :=
    (Finset.card_filter_add_card_filter_not (s := badSlice G σ₀ σ₁ P) isBdry).symm
  -- Part A: boundary cells `B.card ≤ 54 * Z.card`
  have hB : B.card ≤ 54 * Z.card := by
    let Mset : Finset ℤ := Finset.Icc (-1 : ℤ) 1
    let hit : ℝ × ℤ → Finset ℕ := fun zm =>
      (Finset.range G).filter (fun i₃ =>
        σ₀ - ((i₃ : ℝ) + 1) / (G : ℝ) ≤ zm.1 + (zm.2 : ℝ) ∧
        zm.1 + (zm.2 : ℝ) ≤ σ₁ - (i₃ : ℝ) / (G : ℝ))
    have hBsub : B ⊆ (Z ×ˢ Mset).biUnion hit := by
      intro i₃ hi₃
      rw [hBdef, Finset.mem_filter] at hi₃
      obtain ⟨hmem, z, hz, m, hm1, hm2⟩ := hi₃
      have hiG : i₃ < G := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
      have hi1G : ((i₃ : ℝ) + 1) / (G : ℝ) ≤ 1 := by
        rw [div_le_one hGpos]; exact_mod_cast hiG
      have hi0G : (0 : ℝ) ≤ (i₃ : ℝ) / (G : ℝ) := by positivity
      obtain ⟨hz0, hz1⟩ := hZ01 z hz
      have hm_hi : (m : ℝ) ≤ 1 := by linarith
      have hm_lo : (-2 : ℝ) < (m : ℝ) := by linarith
      have hm1' : m ≤ 1 := by exact_mod_cast hm_hi
      have hm2' : -2 < m := by exact_mod_cast hm_lo
      refine Finset.mem_biUnion.mpr ⟨(z, m), Finset.mem_product.mpr ⟨hz, Finset.mem_Icc.mpr ⟨by omega, hm1'⟩⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiG, hm1, hm2⟩
    have hhit : ∀ zm ∈ Z ×ˢ Mset, (hit zm).card ≤ 18 := by
      intro zm _
      set x : ℝ := (G : ℝ) * (σ₀ - (zm.1 + (zm.2 : ℝ))) - 1
      set lo : ℤ := ⌈x⌉
      have hinj : Set.InjOn (fun i : ℕ => (i : ℤ)) (hit zm : Set ℕ) := fun a _ b _ h => by
        simpa using h
      have hmaps : Set.MapsTo (fun i : ℕ => (i : ℤ)) (hit zm : Set ℕ)
          (Finset.Icc lo (lo + 17) : Set ℤ) := by
        intro i₃ hi₃
        simp only [Finset.mem_coe, hit, Finset.mem_filter] at hi₃
        obtain ⟨_, h1, h2⟩ := hi₃
        have h1' : (G : ℝ) * (σ₀ - (zm.1 + (zm.2 : ℝ))) ≤ (i₃ : ℝ) + 1 := by
          have hh : σ₀ - (zm.1 + (zm.2 : ℝ)) ≤ ((i₃ : ℝ) + 1) / (G : ℝ) := by linarith
          have h3 := mul_le_mul_of_nonneg_left hh hGpos.le
          have e : (G : ℝ) * (((i₃ : ℝ) + 1) / (G : ℝ)) = (i₃ : ℝ) + 1 := by field_simp
          linarith
        have h2' : (i₃ : ℝ) ≤ (G : ℝ) * (σ₁ - (zm.1 + (zm.2 : ℝ))) := by
          have hh : (i₃ : ℝ) / (G : ℝ) ≤ σ₁ - (zm.1 + (zm.2 : ℝ)) := by linarith
          have h3 := mul_le_mul_of_nonneg_left hh hGpos.le
          have e : (G : ℝ) * ((i₃ : ℝ) / (G : ℝ)) = (i₃ : ℝ) := by field_simp
          linarith
        have hGw : (G : ℝ) * (σ₁ - σ₀) ≤ 16 := by
          have h3 := mul_le_mul_of_nonneg_left hσw hGpos.le
          have e : (G : ℝ) * (16 / (G : ℝ)) = 16 := by field_simp
          linarith
        have hlo : x ≤ (i₃ : ℝ) := by simp only [x]; linarith
        have hlo' : lo ≤ (i₃ : ℤ) := Int.ceil_le.mpr (by exact_mod_cast hlo)
        have hhi : (i₃ : ℝ) < ((lo + 18 : ℤ) : ℝ) := by
          have hc : x ≤ (lo : ℝ) := Int.le_ceil x
          push_cast; simp only [x] at hc; nlinarith
        have hhi' : (i₃ : ℤ) < lo + 18 := by exact_mod_cast hhi
        show ((i₃ : ℕ) : ℤ) ∈ ((Finset.Icc lo (lo + 17) : Finset ℤ) : Set ℤ)
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hlo', by omega⟩)
      calc (hit zm).card ≤ (Finset.Icc lo (lo + 17)).card :=
            Finset.card_le_card_of_injOn _ hmaps hinj
        _ = 18 := by rw [Int.card_Icc]; omega
    calc B.card ≤ ((Z ×ˢ Mset).biUnion hit).card := Finset.card_le_card hBsub
      _ ≤ ∑ zm ∈ Z ×ˢ Mset, (hit zm).card := Finset.card_biUnion_le
      _ ≤ ∑ _zm ∈ Z ×ˢ Mset, 18 := Finset.sum_le_sum hhit
      _ = (Z ×ˢ Mset).card * 18 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 54 * Z.card := by
          rw [Finset.card_product]
          have hM : Mset.card = 3 := by decide
          rw [hM]; ring
  -- Part B: interior bad cells `(I.card : ℝ) ≤ G * μ`
  have hI : (I.card : ℝ) ≤ (G : ℝ) * μ := by
    let J : ℕ → Set ℝ := fun i₃ =>
      Set.Ico (σ₀ - ((i₃ : ℝ) + 1) / (G : ℝ)) (σ₀ - (i₃ : ℝ) / (G : ℝ))
    have hdisj : Set.PairwiseDisjoint (I : Set ℕ) J := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      simp only [J, Set.mem_Ico] at hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        have : ((i : ℝ) + 1) / (G : ℝ) ≤ (j : ℝ) / (G : ℝ) :=
          div_le_div_of_nonneg_right this hGpos.le
        linarith
      · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
        have : ((j : ℝ) + 1) / (G : ℝ) ≤ (i : ℝ) / (G : ℝ) :=
          div_le_div_of_nonneg_right this hGpos.le
        linarith
    have hsub : (⋃ i₃ ∈ I, J i₃) ⊆ Set.Icc (σ₀ - 1) σ₀ ∩ {ρ | ¬ P ρ} := by
      intro x hx
      simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨i₃, hi₃, hxi⟩ := hx
      rw [hIdef, Finset.mem_filter] at hi₃
      obtain ⟨hbad, hnbdry⟩ := hi₃
      rw [badSlice, Finset.mem_filter] at hbad
      obtain ⟨hiG, u, hu1, hu2, hPu⟩ := hbad
      have hiG' : i₃ < G := Finset.mem_range.mp hiG
      have hi1G : ((i₃ : ℝ) + 1) / (G : ℝ) ≤ 1 := by
        rw [div_le_one hGpos]; exact_mod_cast hiG'
      have hi0G : (0 : ℝ) ≤ (i₃ : ℝ) / (G : ℝ) := by positivity
      simp only [J, Set.mem_Ico] at hxi
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      show ¬ P x
      have hx_in : σ₀ - ((i₃ : ℝ) + 1) / (G : ℝ) ≤ x ∧ x ≤ σ₁ - (i₃ : ℝ) / (G : ℝ) :=
        ⟨hxi.1, by linarith⟩
      have havoid : ∀ z ∈ Z, ∀ m : ℤ, ¬ (min x u ≤ z + (m : ℝ) ∧ z + (m : ℝ) ≤ max x u) := by
        intro z hz m ⟨h1, h2⟩
        apply hnbdry
        refine ⟨z, hz, m, ?_, ?_⟩
        · exact le_trans (le_min hx_in.1 hu1) h1
        · exact le_trans h2 (max_le hx_in.2 hu2)
      have heq := hsw (min x u) (max x u) (min_le_max) havoid
      rcases le_total x u with hxu | hux
      · rw [min_eq_left hxu, max_eq_right hxu] at heq
        exact fun hPx => hPu (heq.mp hPx)
      · rw [min_eq_right hux, max_eq_left hux] at heq
        exact fun hPx => hPu (heq.mpr hPx)
    have hJvol : ∀ i₃ ∈ I, volume (J i₃) = ENNReal.ofReal (1 / (G : ℝ)) := by
      intro i₃ _
      simp only [J, Real.volume_Ico]
      congr 1; field_simp; ring
    have hvol_le : volume (⋃ i₃ ∈ I, J i₃) ≤ volume (Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ P ρ}) :=
      (measure_mono hsub).trans (measure_unit_shift (fun ρ => ¬ P ρ)
        (fun ρ m => not_congr (hper ρ m)) hσ0 (hσ01.trans hσ1))
    have hsum_eq : volume (⋃ i₃ ∈ I, J i₃) = ENNReal.ofReal ((I.card : ℝ) / (G : ℝ)) := by
      rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ico)]
      rw [Finset.sum_congr rfl hJvol, Finset.sum_const, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]
    have hfin : volume (Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ P ρ}) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (measure_mono Set.inter_subset_left)
    have hdiv : (I.card : ℝ) / (G : ℝ) ≤ μ := by
      refine le_trans ?_ hmeas
      rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal hfin, ← hsum_eq]
      exact hvol_le
    have := (div_le_iff₀ hGpos).mp hdiv
    linarith
  have hBR : (B.card : ℝ) ≤ 54 * (Z.card : ℝ) := by exact_mod_cast hB
  have hsp : ((badSlice G σ₀ σ₁ P).card : ℝ) = (B.card : ℝ) + (I.card : ℝ) := by
    exact_mod_cast hsplit
  linarith

/-- The 3D bad cells `(i₁, i₂, i₃) ∈ range G ×ˢ range G ×ˢ range G` for a predicate `P`. -/
noncomputable def badCells3 (H D Y M N₀ G : ℕ) (P : ℝ → Prop) : Finset (ℕ × ℕ × ℕ) :=
  by
    classical
    exact ((Finset.range G ×ˢ Finset.range G) ×ˢ Finset.range G).filter (fun idx =>
      let i₁ := idx.1.1
      let i₂ := idx.1.2
      let i₃ := idx.2
      let a₁ : ℝ := 1 + 15 * (i₁ : ℝ) / (G : ℝ)
      let a₂ : ℝ := 1 + 15 * ((i₁ : ℝ) + 1) / (G : ℝ)
      let b₁ : ℝ := 1 + (i₂ : ℝ) / (G : ℝ)
      let b₂ : ℝ := 1 + ((i₂ : ℝ) + 1) / (G : ℝ)
      let σ₀ : ℝ := (H : ℝ) / ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) * a₂ * b₂)
      let σ₁ : ℝ := (H : ℝ) / ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) * a₁ * b₁)
      ∃ u : ℝ, σ₀ - ((i₃ : ℝ) + 1) / (G : ℝ) ≤ u ∧ u ≤ σ₁ - (i₃ : ℝ) / (G : ℝ) ∧ ¬ P u)
      |>.image (fun idx => (idx.1.1, idx.1.2, idx.2))

lemma badCells3_card_le (H D Y M N₀ G : ℕ) (hG : 1 ≤ G)
    (hAB : (0 : ℝ) < (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ))
    (hHAB : (H : ℝ) ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ))
    (P : ℝ → Prop) (hper : ∀ ρ : ℝ, ∀ m : ℤ, P (ρ + m) ↔ P ρ) (μ : ℝ)
    (hmeas : volume.real (Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ P ρ}) ≤ μ)
    (Z : Finset ℝ) (hZ01 : ∀ z ∈ Z, 0 ≤ z ∧ z < 1)
    (hsw : ∀ ρ ρ' : ℝ, ρ ≤ ρ' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (ρ ≤ z + m ∧ z + m ≤ ρ')) →
      (P ρ ↔ P ρ')) :
    ((badCells3 H D Y M N₀ G P).card : ℝ) ≤
      (G : ℝ) ^ 3 * μ + 54 * (G : ℝ) ^ 2 * (Z.card : ℝ) := by
  classical
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  set AB : ℝ := (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)
  have hHAB1 : (H : ℝ) / AB ≤ 1 := (div_le_one hAB).mpr hHAB
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hHAB0 : 0 ≤ (H : ℝ) / AB := div_nonneg hH0 hAB.le
  -- Bound the filtered product directly (image can only shrink cardinality)
  have hle1 : (badCells3 H D Y M N₀ G P).card ≤
      ∑ p ∈ Finset.range G ×ˢ Finset.range G,
        (badSlice G
          ((H : ℝ) / (AB * (1 + 15 * ((p.1 : ℝ) + 1) / (G : ℝ)) * (1 + ((p.2 : ℝ) + 1) / (G : ℝ))))
          ((H : ℝ) / (AB * (1 + 15 * (p.1 : ℝ) / (G : ℝ)) * (1 + (p.2 : ℝ) / (G : ℝ)))) P).card := by
    unfold badCells3
    refine (Finset.card_image_le).trans ?_
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [badSlice, Finset.card_filter]
  have hleR : ((badCells3 H D Y M N₀ G P).card : ℝ) ≤
      ∑ p ∈ Finset.range G ×ˢ Finset.range G,
        ((badSlice G
          ((H : ℝ) / (AB * (1 + 15 * ((p.1 : ℝ) + 1) / (G : ℝ)) * (1 + ((p.2 : ℝ) + 1) / (G : ℝ))))
          ((H : ℝ) / (AB * (1 + 15 * (p.1 : ℝ) / (G : ℝ)) * (1 + (p.2 : ℝ) / (G : ℝ)))) P).card : ℝ) := by
    exact_mod_cast hle1
  refine hleR.trans ?_
  have hterm : ∀ p ∈ Finset.range G ×ˢ Finset.range G,
      ((badSlice G
        ((H : ℝ) / (AB * (1 + 15 * ((p.1 : ℝ) + 1) / (G : ℝ)) * (1 + ((p.2 : ℝ) + 1) / (G : ℝ))))
        ((H : ℝ) / (AB * (1 + 15 * (p.1 : ℝ) / (G : ℝ)) * (1 + (p.2 : ℝ) / (G : ℝ)))) P).card : ℝ) ≤
      (G : ℝ) * μ + 54 * (Z.card : ℝ) := by
    intro p _
    set a₁ : ℝ := 1 + 15 * (p.1 : ℝ) / (G : ℝ)
    set a₂ : ℝ := 1 + 15 * ((p.1 : ℝ) + 1) / (G : ℝ)
    set b₁ : ℝ := 1 + (p.2 : ℝ) / (G : ℝ)
    set b₂ : ℝ := 1 + ((p.2 : ℝ) + 1) / (G : ℝ)
    have ha₁ : 1 ≤ a₁ := by have : 0 ≤ 15 * (p.1 : ℝ) / (G : ℝ) := (by positivity); linarith
    have hb₁ : 1 ≤ b₁ := by have : 0 ≤ (p.2 : ℝ) / (G : ℝ) := (by positivity); linarith
    have ha₁₂ : a₁ ≤ a₂ := by
      have : 15 * (p.1 : ℝ) / (G : ℝ) ≤ 15 * ((p.1 : ℝ) + 1) / (G : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hGpos.le
      linarith
    have hb₁₂ : b₁ ≤ b₂ := by
      have : (p.2 : ℝ) / (G : ℝ) ≤ ((p.2 : ℝ) + 1) / (G : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hGpos.le
      linarith
    have ha₂ : 1 ≤ a₂ := ha₁.trans ha₁₂
    have hb₂ : 1 ≤ b₂ := hb₁.trans hb₁₂
    have ha12_pos : 0 < a₁ * b₁ := by positivity
    have ha22_pos : 0 < a₂ * b₂ := by positivity
    have hσ0 : 0 ≤ (H : ℝ) / (AB * a₂ * b₂) := by positivity
    have hσ01 : (H : ℝ) / (AB * a₂ * b₂) ≤ (H : ℝ) / (AB * a₁ * b₁) := by
      apply div_le_div_of_nonneg_left hH0 (by positivity)
      have h1 : a₁ * b₁ ≤ a₂ * b₂ := mul_le_mul ha₁₂ hb₁₂ (by positivity) (by positivity)
      nlinarith
    have hσ1 : (H : ℝ) / (AB * a₁ * b₁) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : 1 ≤ a₁ * b₁ := by nlinarith
      nlinarith
    have hσw : (H : ℝ) / (AB * a₁ * b₁) - (H : ℝ) / (AB * a₂ * b₂) ≤ 16 / (G : ℝ) := by
      have hid : (H : ℝ) / (AB * a₁ * b₁) - (H : ℝ) / (AB * a₂ * b₂) =
          ((H : ℝ) / AB) * ((a₂ - a₁) / (a₁ * a₂ * b₁) + (b₂ - b₁) / (a₂ * b₁ * b₂)) := by
        have hABne : AB ≠ 0 := hAB.ne'
        have ha1ne : a₁ ≠ 0 := by linarith
        have ha2ne : a₂ ≠ 0 := by linarith
        have hb1ne : b₁ ≠ 0 := by linarith
        have hb2ne : b₂ ≠ 0 := by linarith
        field_simp; ring
      rw [hid]
      have hd1 : a₂ - a₁ = 15 / (G : ℝ) := by simp only [a₁, a₂]; field_simp; ring
      have hd2 : b₂ - b₁ = 1 / (G : ℝ) := by simp only [b₁, b₂]; field_simp; ring
      have h1 : (a₂ - a₁) / (a₁ * a₂ * b₁) ≤ a₂ - a₁ :=
        div_le_self (by linarith) (by nlinarith)
      have h2 : (b₂ - b₁) / (a₂ * b₁ * b₂) ≤ b₂ - b₁ :=
        div_le_self (by linarith) (by nlinarith)
      have hsum : (a₂ - a₁) / (a₁ * a₂ * b₁) + (b₂ - b₁) / (a₂ * b₁ * b₂) ≤ 16 / (G : ℝ) := by
        have e3 : (16 : ℝ) / (G : ℝ) = 15 / (G : ℝ) + 1 / (G : ℝ) := by ring
        rw [hd1, hd2, e3]; rw [hd1] at h1; rw [hd2] at h2; linarith
      have hsum0 : 0 ≤ (a₂ - a₁) / (a₁ * a₂ * b₁) + (b₂ - b₁) / (a₂ * b₁ * b₂) := by
        exact add_nonneg
          (div_nonneg (by linarith) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)).le)
          (div_nonneg (by linarith) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)).le)
      calc ((H : ℝ) / AB) * ((a₂ - a₁) / (a₁ * a₂ * b₁) + (b₂ - b₁) / (a₂ * b₁ * b₂))
          ≤ 1 * (16 / (G : ℝ)) := mul_le_mul hHAB1 hsum hsum0 zero_le_one
        _ = 16 / (G : ℝ) := one_mul _
    exact badSlice_card_le G hG _ _ hσ0 hσ01 hσ1 hσw P hper μ hmeas Z hZ01 hsw
  calc ∑ p ∈ Finset.range G ×ˢ Finset.range G, _
      ≤ ∑ _p ∈ Finset.range G ×ˢ Finset.range G, ((G : ℝ) * μ + 54 * (Z.card : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.range G ×ˢ Finset.range G).card : ℕ) : ℝ) * ((G : ℝ) * μ + 54 * (Z.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (G : ℝ) ^ 3 * μ + 54 * (G : ℝ) ^ 2 * (Z.card : ℝ) := by
        rw [Finset.card_product, Finset.card_range]; push_cast; ring

/-! ### Section 3: Reindexing, 3D `j₀`-sum, and summation for `ext` -/

lemma card_le_of_cover_gen {β γ : Type*} [DecidableEq γ] (s : Finset β) (I : Finset γ)
    (f : β → γ) (b : ℝ) (hf : ∀ x ∈ s, f x ∈ I)
    (hb : ∀ i ∈ I, ((s.filter (fun x => f x = i)).card : ℝ) ≤ b) :
    (s.card : ℝ) ≤ (I.card : ℝ) * b := by
  rw [Finset.card_eq_sum_card_fiberwise hf]
  push_cast
  calc ∑ i ∈ I, ((s.filter (fun x => f x = i)).card : ℝ) ≤ ∑ _i ∈ I, b := Finset.sum_le_sum hb
    _ = (I.card : ℝ) * b := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Mapping a value `u ∈ [0, 1]` to a cell index `i < G` with `i / G ≤ u ≤ (i + 1) / G`. -/
lemma clamp_cell {G : ℕ} (hG : 1 ≤ G) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let i := min (G - 1) ⌊u * (G : ℝ)⌋₊
    i < G ∧ (i : ℝ) / (G : ℝ) ≤ u ∧ u ≤ ((i : ℝ) + 1) / (G : ℝ) := by
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG
  set i := min (G - 1) ⌊u * (G : ℝ)⌋₊
  have hiG : i < G := lt_of_le_of_lt (min_le_left _ _) (by omega)
  refine ⟨hiG, ?_, ?_⟩
  · rw [div_le_iff₀ hGpos]
    have h1 : (i : ℝ) ≤ (⌊u * (G : ℝ)⌋₊ : ℝ) := by exact_mod_cast min_le_right _ _
    exact h1.trans (Nat.floor_le (mul_nonneg hu0 hGpos.le))
  · rw [le_div_iff₀ hGpos]
    by_cases hlt : ⌊u * (G : ℝ)⌋₊ ≤ G - 1
    · have hi : i = ⌊u * (G : ℝ)⌋₊ := min_eq_right hlt
      rw [hi]
      exact (Nat.lt_floor_add_one _).le
    · have hi : i = G - 1 := min_eq_left (by omega)
      rw [hi]
      have hG1 : ((G - 1 : ℕ) : ℝ) + 1 = (G : ℝ) := by
        rw [Nat.cast_sub hG, Nat.cast_one]; ring
      rw [hG1]
      exact mul_le_of_le_one_left hGpos.le hu1

section ExtCore

variable {ι ζ T K δ : ℝ} {Λ : ℕ → ℝ}

open Classical in
/-- Reindexing of the `wE` row sum by `(c, b, a, m, j₀)`, via `L4_abstract`. -/
theorem ext_reindex {H k : ℕ} {A₀ : ℝ} {η ψ : ℝ → ℝ} {Jp : Finset ℕ}
    {M N₀ M₁ M₂ N₁ N₂ Y D G : ℕ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (hA₀ : 0 < A₀) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D) (hM1 : 1 ≤ M)
    (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0)
    (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) (ext : ℕ → ℝ → Prop) :
    let L := Real.log (H : ℝ)
    let J := ⌊L ^ ι⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧ Real.exp (Λ j) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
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
      if (H : ℤ) ∣ t then
        ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
          MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
            (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
              (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
      else 0
    let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    let S_fiber := fun (α : ℕ) =>
      (B_D.filter (inFiber α)).biUnion (fun v =>
        (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
          (fun c => (v, c)))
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
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
    let kb := fun (b a : ℕ) (m : ℤ) =>
      (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
        ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
    let Next := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ ext c (r2Fib H t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * rFib H t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * rFib H t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    MH H k Λ Jp T K → 0 < V →
    ∀ w : ℕ → ((ℕ × ℕ) × ℕ) → ℝ, (∀ α u, w α u ≤ 1) →
      (∀ α u, w α u ≠ 0 → ¬ ext u.2 (r2Fib H α u.1)) →
      κ_J * ∑ α ∈ Finset.range H, ∑ u ∈ S_fiber α, w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖ ≤
        κ_J * ∑ c ∈ C_set, ∑ b ∈ Bset c, ∑ a ∈ A_Y,
          ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)),
          ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
            kb b a m * (Next c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ) := by
  intro L J inInt P_j V_j V isActiveProd isProdCard A_Y M_arc m_arc H_min κ_J B_D inFiber
    S_fiber K_T x0f C_set Bset kb Next R0 hJp hV w hw1 hwp
  have h2c := L2c_tuple_props (ι := ι) (ζ := 0) (A₀ := A₀) (η := η) (ψ := ψ) (Jp := Jp) (M := M)
    (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (G := G) hH hk hY1 hD1 hM1 hψ0 hJp
  have h2d := L2d_tuple_inj (ι := ι) (ζ := 0) (A₀ := A₀) (η := η) (ψ := ψ) (Jp := Jp) (M := M)
    (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (G := G) hH hk hY1 hD1 hM1 hJp
  have h3b := L3b_KT_le_kb (ι := ι) (ζ := 0) (A₀ := A₀) (η := η) (ψ := ψ) (Jp := Jp) (M := M)
    (N₀ := N₀) (M₁ := M₁) (M₂ := M₂) (N₁ := N₁) (N₂ := N₂) (G := G) hH hk hA₀ hY1 hD1 hM1
    hη01 hψ0 hψ01 hJp hV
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
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
  refine mul_le_mul_of_nonneg_left ?_ hκ
  refine L4_abstract S_fiber B_D C_set Bset A_Y (Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)))
    (Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)) kb
    (fun c a j₁ j₀ t => inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ ext c (r2Fib H t.1 t.2) ∧
      Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
      (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
      (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * rFib H t.1 t.2 ∧
      (j₀ : ℝ) + (j₁ : ℝ) * rFib H t.1 t.2 ≤ 16)
    Next K_T (tupleOf H) w ?_ hw1 ?_ ?_ ?_ ?_ ?_
  · intro α _ u hu
    exact ⟨(hmem α u hu).1, (hmem α u hu).2.2.2⟩
  · intro b a m
    simp only [kb]
    apply mul_nonneg
    · exact div_nonneg zero_le_one (mul_nonneg (pow_nonneg (by positivity) _) hV.le)
    · apply add_nonneg
      · split_ifs <;> norm_num
      · exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hL _)) (Nat.cast_nonneg _)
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

set_option maxHeartbeats 1000000 in
open Classical in
/-- 3D `j₀`-sum for `ext`: sum over `j₀` bounded by `18 · card(badCells3) · Bd₃`. -/
theorem ext_j0_sum {H k : ℕ} {Jp : Finset ℕ} {M N₀ Y D G : ℕ} {c₀ C_F : ℝ}
    (hH : 4 ≤ H) (hk : 1 ≤ k) (hY1 : 1 ≤ Y) (hD1 : 1 ≤ D)
    (hG1 : 1 ≤ G) (hC_F0 : 0 ≤ C_F) (hcell3 : CellProp3 H δ c₀ C_F)
    (hM_lo : (H : ℝ) ^ δ ≤ (M : ℝ)) (hN₀_lo : (H : ℝ) ^ δ ≤ (N₀ : ℝ))
    (hHYMN : (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ))
    (hS : ((32 * D * Y ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) ^ c₀)
    (ext : ℕ → ℝ → Prop) (hJp : MH H k Λ Jp T K) :
    let L := Real.log (H : ℝ)
    let J := ⌊L ^ ι⌋₊
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧ Real.exp (Λ j) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * Λ j)
    let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
    let isActiveProd := fun a : ℕ =>
      ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let isProdCard := fun (m c : ℕ) =>
      ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
        c = ∏ j ∈ Jp, ∏ p ∈ S j, p
    let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
    let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
    let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
      (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
        Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
    let x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
      ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
    let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
    let Next := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
      (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
        inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ ext c (r2Fib H t.1 t.2) ∧
        Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
        (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
        (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * rFib H t.1 t.2 ∧
        (j₀ : ℝ) + (j₁ : ℝ) * rFib H t.1 t.2 ≤ 16)).card
    let R0 : ℕ := 16 + 10 * D * Y
    ∀ c ∈ C_set, (∀ ρ : ℝ, ∀ m : ℤ, ext c (ρ + m) ↔ ext c ρ) →
    ∀ a ∈ A_Y, ∀ j₁ : ℤ, |j₁| ≤ (G : ℤ) →
      ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), (Next c a j₁ j₀ : ℝ) ≤
        18 * ((badCells3 H D Y M N₀ G (ext c)).card : ℝ) *
          ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
            C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀)) := by
  intro L J inInt P_j isActiveProd isProdCard A_Y B_D inFiber x0f C_set Next R0 c hc hper a ha
    j₁ hj₁
  have hJp_card : Jp.card = k := hJp.card
  obtain ⟨hcIcc, hcprod⟩ := Finset.mem_filter.mp hc
  obtain ⟨haIcc, haprod⟩ := Finset.mem_filter.mp ha
  obtain ⟨_, hc8⟩ := Finset.mem_Icc.mp hcIcc
  obtain ⟨_, ha4⟩ := Finset.mem_Icc.mp haIcc
  obtain ⟨hsq_c, hcop_cH, -, -, -⟩ :=
    prodCard_props (m := J + 1) (c := c) hH hk hJp.sp2 hJp.lo hJp_card hcprod
  obtain ⟨hsq_a, hcop_aH, -, -, -⟩ := activeProd_props (a := a) hH hk hJp haprod
  have hca_nat : c * a ≤ 32 * D * Y ^ 2 := by
    calc c * a ≤ (8 * D * Y) * (4 * Y) := Nat.mul_le_mul hc8 ha4
      _ = 32 * D * Y ^ 2 := by ring
  have hca_le : ((c * a : ℕ) : ℝ) ≤ (H : ℝ) ^ c₀ :=
    le_trans (by exact_mod_cast hca_nat) hS
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hHDYMN : (H : ℝ) ≤ (D : ℝ) * Y * M * N₀ := by
    have h0 : (0 : ℝ) ≤ (Y : ℝ) * M * N₀ := by positivity
    nlinarith
  have hGpos : (0 : ℝ) < G := by exact_mod_cast hG1
  have hMpos : (0 : ℝ) < M :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < H)) _) hM_lo
  have hN0pos : (0 : ℝ) < N₀ :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < H)) _) hN₀_lo
  have hM1 : 0 < M := Nat.cast_pos.mp hMpos
  have hApos : (0 : ℝ) < (D : ℝ) * Y * M := by positivity
  set Bd : ℝ := (D : ℝ) * Y * M * N₀ *
    (10 / ((G : ℝ) ^ 3 * c * a) + C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀)) with hBd
  have hBd0 : 0 ≤ Bd :=
    mul_nonneg (by positivity)
      (add_nonneg (by positivity) (mul_nonneg (mul_nonneg hC_F0 (by positivity)) (by positivity)))
  set bad3 := badCells3 H D Y M N₀ G (ext c) with hbad3
  let win : ℕ × ℕ × ℕ → ℤ → Prop := fun idx j₀ =>
    ∃ r : ℝ, (idx.2.2 : ℝ) / (G : ℝ) ≤ r ∧ r ≤ ((idx.2.2 : ℝ) + 1) / (G : ℝ) ∧
      (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * r ∧ (j₀ : ℝ) + (j₁ : ℝ) * r ≤ 16
  let cellMap : ℕ × (ℕ × ℕ) → ℕ × ℕ × ℕ := fun t =>
    (min (G - 1) ⌊((((t.2.1 : ℝ) / ((D : ℝ) * Y * M) - 1) / 15) * (G : ℝ))⌋₊,
     min (G - 1) ⌊(((t.2.2 : ℝ) / (N₀ : ℝ) - 1) * (G : ℝ))⌋₊,
     ⌊rFib H t.1 t.2 * (G : ℝ)⌋₊)
  have key : ∀ j₀ : ℤ,
      (Next c a j₁ j₀ : ℝ) ≤ ((bad3.filter (fun idx => win idx j₀)).card : ℝ) * Bd := by
    intro j₀
    by_cases hcond : Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁))
    · refine card_le_of_cover_gen _ _ cellMap Bd ?_ ?_
      · intro t ht
        rw [Finset.mem_filter] at ht
        obtain ⟨htmem, -, -, hext, -, -, -, hw1, hw2⟩ := ht
        have htB := (Finset.mem_product.mp htmem).2
        obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp htB).1
        obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp htB).2
        have hxpos : 0 < t.2.1 :=
          lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hM1) hx1
        have hxr : (0 : ℝ) < t.2.1 := by exact_mod_cast hxpos
        have : NeZero t.2.1 := ⟨hxpos.ne'⟩
        have hr0 : 0 ≤ rFib H t.1 t.2 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hr1 : rFib H t.1 t.2 < 1 := by
          unfold rFib; rw [div_lt_one hxr]; exact_mod_cast ZMod.val_lt _
        -- bounds on u₁, u₂
        have hx1R : (D : ℝ) * Y * M ≤ t.2.1 := by exact_mod_cast hx1
        have hx2R : (t.2.1 : ℝ) ≤ 16 * ((D : ℝ) * Y * M) := by
          have : (t.2.1 : ℝ) ≤ ((16 * D * Y * M : ℕ) : ℝ) := by exact_mod_cast hx2
          push_cast at this; linarith
        have hy1R : (N₀ : ℝ) ≤ t.2.2 := by exact_mod_cast hy1
        have hy2R : (t.2.2 : ℝ) ≤ 2 * (N₀ : ℝ) := by
          have : (t.2.2 : ℝ) ≤ ((2 * N₀ : ℕ) : ℝ) := by exact_mod_cast hy2
          push_cast at this; linarith
        have hu10 : 0 ≤ ((t.2.1 : ℝ) / ((D : ℝ) * Y * M) - 1) / 15 := by
          have : 1 ≤ (t.2.1 : ℝ) / ((D : ℝ) * Y * M) := (one_le_div hApos).mpr hx1R
          linarith
        have hu11 : ((t.2.1 : ℝ) / ((D : ℝ) * Y * M) - 1) / 15 ≤ 1 := by
          have : (t.2.1 : ℝ) / ((D : ℝ) * Y * M) ≤ 16 := (div_le_iff₀ hApos).mpr hx2R
          linarith
        have hu20 : 0 ≤ (t.2.2 : ℝ) / (N₀ : ℝ) - 1 := by
          have : 1 ≤ (t.2.2 : ℝ) / (N₀ : ℝ) := (one_le_div hN0pos).mpr hy1R
          linarith
        have hu21 : (t.2.2 : ℝ) / (N₀ : ℝ) - 1 ≤ 1 := by
          have : (t.2.2 : ℝ) / (N₀ : ℝ) ≤ 2 := (div_le_iff₀ hN0pos).mpr hy2R
          linarith
        obtain ⟨hi1G, hi1lo, hi1hi⟩ := clamp_cell hG1 hu10 hu11
        obtain ⟨hi2G, hi2lo, hi2hi⟩ := clamp_cell hG1 hu20 hu21
        set i₁ := (cellMap t).1
        set i₂ := (cellMap t).2.1
        set i₃ := (cellMap t).2.2
        have hi1lo' : (i₁ : ℝ) / (G : ℝ) ≤ ((t.2.1 : ℝ) / ((D : ℝ) * Y * M) - 1) / 15 := hi1lo
        have hi1hi' : ((t.2.1 : ℝ) / ((D : ℝ) * Y * M) - 1) / 15 ≤ ((i₁ : ℝ) + 1) / (G : ℝ) := hi1hi
        have hi2lo' : (i₂ : ℝ) / (G : ℝ) ≤ (t.2.2 : ℝ) / (N₀ : ℝ) - 1 := hi2lo
        have hi2hi' : (t.2.2 : ℝ) / (N₀ : ℝ) - 1 ≤ ((i₂ : ℝ) + 1) / (G : ℝ) := hi2hi
        have hrG0 : 0 ≤ rFib H t.1 t.2 * G := mul_nonneg hr0 hGpos.le
        have hi3G : i₃ < G := (Nat.floor_lt hrG0).mpr (by nlinarith)
        have hi3lo : (i₃ : ℝ) / G ≤ rFib H t.1 t.2 := by
          rw [div_le_iff₀ hGpos]; exact Nat.floor_le hrG0
        have hi3hi : rFib H t.1 t.2 ≤ ((i₃ : ℝ) + 1) / G := by
          rw [le_div_iff₀ hGpos]; exact (Nat.lt_floor_add_one _).le
        -- box bounds for x and y in terms of a₁, a₂, b₁, b₂
        set a₁ : ℝ := 1 + 15 * (i₁ : ℝ) / (G : ℝ)
        set a₂ : ℝ := 1 + 15 * ((i₁ : ℝ) + 1) / (G : ℝ)
        set b₁ : ℝ := 1 + (i₂ : ℝ) / (G : ℝ)
        set b₂ : ℝ := 1 + ((i₂ : ℝ) + 1) / (G : ℝ)
        have hxa1 : ((D : ℝ) * Y * M) * a₁ ≤ (t.2.1 : ℝ) := by
          have h1 : a₁ ≤ (t.2.1 : ℝ) / ((D : ℝ) * Y * M) := by
            have : 15 * ((i₁ : ℝ) / (G : ℝ)) ≤ (t.2.1 : ℝ) / ((D : ℝ) * Y * M) - 1 := by linarith
            simp only [a₁]; linarith [mul_div_assoc (15 : ℝ) (i₁ : ℝ) (G : ℝ)]
          exact (le_div_iff₀ hApos).mp h1 |> fun h => by linarith
        have hxa2 : (t.2.1 : ℝ) ≤ ((D : ℝ) * Y * M) * a₂ := by
          have h1 : (t.2.1 : ℝ) / ((D : ℝ) * Y * M) ≤ a₂ := by
            have : (t.2.1 : ℝ) / ((D : ℝ) * Y * M) - 1 ≤ 15 * (((i₁ : ℝ) + 1) / (G : ℝ)) := by linarith
            simp only [a₂]; linarith [mul_div_assoc (15 : ℝ) ((i₁ : ℝ) + 1) (G : ℝ)]
          exact (div_le_iff₀ hApos).mp h1 |> fun h => by linarith
        have hyb1 : (N₀ : ℝ) * b₁ ≤ (t.2.2 : ℝ) := by
          have h1 : b₁ ≤ (t.2.2 : ℝ) / (N₀ : ℝ) := by simp only [b₁]; linarith
          exact (le_div_iff₀ hN0pos).mp h1 |> fun h => by linarith
        have hyb2 : (t.2.2 : ℝ) ≤ (N₀ : ℝ) * b₂ := by
          have h1 : (t.2.2 : ℝ) / (N₀ : ℝ) ≤ b₂ := by simp only [b₂]; linarith
          exact (div_le_iff₀ hN0pos).mp h1 |> fun h => by linarith
        -- show `u = -rFib + H/(xy)` lies in the shifted interval and fails `ext c`
        set u : ℝ := -rFib H t.1 t.2 + (H : ℝ) / ((t.2.1 : ℝ) * (t.2.2 : ℝ))
        have hPu : ¬ ext c u := by
          intro h1
          apply hext
          unfold r2Fib
          have h2 : Int.fract u + (⌊u⌋ : ℝ) = u := Int.fract_add_floor u
          exact (hper (Int.fract u) ⌊u⌋).mp (by rwa [h2])
        have hxy_pos : 0 < (t.2.1 : ℝ) * (t.2.2 : ℝ) :=
          mul_pos (by linarith) (by linarith)
        have ha1one : 1 ≤ a₁ := by
          have : 0 ≤ 15 * (i₁ : ℝ) / (G : ℝ) := (by positivity)
          simp only [a₁]; linarith
        have hb1one : 1 ≤ b₁ := by
          have : 0 ≤ (i₂ : ℝ) / (G : ℝ) := (by positivity)
          simp only [b₁]; linarith
        have hAB1_pos : 0 < (D : ℝ) * Y * M * N₀ * a₁ * b₁ :=
          mul_pos (mul_pos (mul_pos hApos hN0pos) (by linarith)) (by linarith)
        have hxy_lo : (D : ℝ) * Y * M * N₀ * a₁ * b₁ ≤ (t.2.1 : ℝ) * (t.2.2 : ℝ) := by
          have := mul_le_mul hxa1 hyb1 (by positivity) (by positivity)
          linarith
        have hxy_hi : (t.2.1 : ℝ) * (t.2.2 : ℝ) ≤ (D : ℝ) * Y * M * N₀ * a₂ * b₂ := by
          have := mul_le_mul hxa2 hyb2 (by positivity) (by positivity)
          linarith
        have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
        have hsig_lo : (H : ℝ) / ((D : ℝ) * Y * M * N₀ * a₂ * b₂) ≤
            (H : ℝ) / ((t.2.1 : ℝ) * (t.2.2 : ℝ)) :=
          div_le_div_of_nonneg_left hH0 hxy_pos hxy_hi
        have hsig_hi : (H : ℝ) / ((t.2.1 : ℝ) * (t.2.2 : ℝ)) ≤
            (H : ℝ) / ((D : ℝ) * Y * M * N₀ * a₁ * b₁) :=
          div_le_div_of_nonneg_left hH0 hAB1_pos hxy_lo
        rw [Finset.mem_filter]
        refine ⟨?_, rFib H t.1 t.2, hi3lo, hi3hi, hw1, hw2⟩
        rw [hbad3, badCells3, Finset.mem_image]
        refine ⟨((i₁, i₂), i₃), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range,
          Finset.mem_range, Finset.mem_range]
        exact ⟨⟨⟨hi1G, hi2G⟩, hi3G⟩, u, by simp only [u]; linarith, by simp only [u]; linarith, hPu⟩
      · intro idx hidx
        rw [Finset.mem_filter] at hidx
        have hmem3 : idx ∈ bad3 := hidx.1
        rw [hbad3, badCells3, Finset.mem_image] at hmem3
        obtain ⟨⟨⟨j1', j2'⟩, j3'⟩, hjmem, hjeq⟩ := hmem3
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range,
          Finset.mem_range, Finset.mem_range] at hjmem
        obtain ⟨⟨⟨hj1G, hj2G⟩, hj3G⟩, -⟩ := hjmem
        have h1eq : j1' = idx.1 := by cases hjeq; rfl
        have h2eq : j2' = idx.2.1 := by cases hjeq; rfl
        have h3eq : j3' = idx.2.2 := by cases hjeq; rfl
        subst h1eq; subst h2eq; subst h3eq
        refine le_trans ?_ (hcell3 D Y M N₀ c a G idx.1 idx.2.1 idx.2.2 j₁ j₀ hD1 hY1 hM_lo
          hN₀_lo hHDYMN hsq_c hsq_a (Nat.Coprime.symm hcond.1) hcop_cH hcop_aH hca_le hcond.2
          hG1 hj1G hj2G hj3G)
        refine Nat.cast_le.mpr (Finset.card_le_card ?_)
        intro t ht
        rw [Finset.mem_filter] at ht
        obtain ⟨ht1, hti⟩ := ht
        rw [Finset.mem_filter] at ht1
        obtain ⟨htmem, hfib, hcx, -, -, -, hax, -, -⟩ := ht1
        have htB := (Finset.mem_product.mp htmem).2
        obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp htB).1
        obtain ⟨hy1, hy2⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp htB).2
        have hx1R : (D : ℝ) * Y * M ≤ t.2.1 := by exact_mod_cast hx1
        have hx2R : (t.2.1 : ℝ) ≤ 16 * ((D : ℝ) * Y * M) := by
          have : (t.2.1 : ℝ) ≤ ((16 * D * Y * M : ℕ) : ℝ) := by exact_mod_cast hx2
          push_cast at this; linarith
        have hy1R : (N₀ : ℝ) ≤ t.2.2 := by exact_mod_cast hy1
        have hy2R : (t.2.2 : ℝ) ≤ 2 * (N₀ : ℝ) := by
          have : (t.2.2 : ℝ) ≤ ((2 * N₀ : ℕ) : ℝ) := by exact_mod_cast hy2
          push_cast at this; linarith
        have hu10 : 0 ≤ ((t.2.1 : ℝ) / ((D : ℝ) * Y * M) - 1) / 15 := by
          have : 1 ≤ (t.2.1 : ℝ) / ((D : ℝ) * Y * M) := (one_le_div hApos).mpr hx1R
          linarith
        have hu11 : ((t.2.1 : ℝ) / ((D : ℝ) * Y * M) - 1) / 15 ≤ 1 := by
          have : (t.2.1 : ℝ) / ((D : ℝ) * Y * M) ≤ 16 := (div_le_iff₀ hApos).mpr hx2R
          linarith
        have hu20 : 0 ≤ (t.2.2 : ℝ) / (N₀ : ℝ) - 1 := by
          have : 1 ≤ (t.2.2 : ℝ) / (N₀ : ℝ) := (one_le_div hN0pos).mpr hy1R
          linarith
        have hu21 : (t.2.2 : ℝ) / (N₀ : ℝ) - 1 ≤ 1 := by
          have : (t.2.2 : ℝ) / (N₀ : ℝ) ≤ 2 := (div_le_iff₀ hN0pos).mpr hy2R
          linarith
        obtain ⟨_, hc1lo, hc1hi⟩ := clamp_cell hG1 hu10 hu11
        obtain ⟨_, hc2lo, hc2hi⟩ := clamp_cell hG1 hu20 hu21
        have he1 : (cellMap t).1 = idx.1 := congrArg Prod.fst hti
        have he2 : (cellMap t).2.1 = idx.2.1 := congrArg (fun p => p.2.1) hti
        have he3 : (cellMap t).2.2 = idx.2.2 := congrArg (fun p => p.2.2) hti
        change min (G - 1) ⌊((((t.2.1 : ℝ) / ((D : ℝ) * Y * M) - 1) / 15) * (G : ℝ))⌋₊ = idx.1 at he1
        change min (G - 1) ⌊(((t.2.2 : ℝ) / (N₀ : ℝ) - 1) * (G : ℝ))⌋₊ = idx.2.1 at he2
        change ⌊rFib H t.1 t.2 * (G : ℝ)⌋₊ = idx.2.2 at he3
        rw [he1] at hc1lo hc1hi
        rw [he2] at hc2lo hc2hi
        have hr0 : 0 ≤ rFib H t.1 t.2 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hrG0 : 0 ≤ rFib H t.1 t.2 * G := mul_nonneg hr0 hGpos.le
        have hfl1 : (idx.2.2 : ℝ) ≤ rFib H t.1 t.2 * G := by rw [← he3]; exact Nat.floor_le hrG0
        have hfl2 : rFib H t.1 t.2 * G < (idx.2.2 : ℝ) + 1 := by
          rw [← he3]; exact Nat.lt_floor_add_one _
        rw [Finset.mem_filter]
        refine ⟨htmem, hfib.1, hfib.2, hcx, hax, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have : 1 + 15 * (idx.1 : ℝ) / (G : ℝ) ≤ (t.2.1 : ℝ) / ((D : ℝ) * Y * M) := by
            linarith [mul_div_assoc (15 : ℝ) (idx.1 : ℝ) (G : ℝ)]
          have := (le_div_iff₀ hApos).mp this; linarith
        · have : (t.2.1 : ℝ) / ((D : ℝ) * Y * M) ≤ 1 + 15 * ((idx.1 : ℝ) + 1) / (G : ℝ) := by
            linarith [mul_div_assoc (15 : ℝ) ((idx.1 : ℝ) + 1) (G : ℝ)]
          have := (div_le_iff₀ hApos).mp this; linarith
        · have : 1 + (idx.2.1 : ℝ) / (G : ℝ) ≤ (t.2.2 : ℝ) / (N₀ : ℝ) := by linarith
          have := (le_div_iff₀ hN0pos).mp this; linarith
        · have : (t.2.2 : ℝ) / (N₀ : ℝ) ≤ 1 + ((idx.2.1 : ℝ) + 1) / (G : ℝ) := by linarith
          have := (div_le_iff₀ hN0pos).mp this; linarith
        · rw [div_le_iff₀ hGpos]; linarith
        · rw [le_div_iff₀ hGpos]; linarith
    · have h0 : Next c a j₁ j₀ = 0 := by
        show (((Finset.range H) ×ˢ B_D).filter _).card = 0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro t - ⟨-, -, -, h1, h2, -⟩
        exact hcond ⟨h1, h2⟩
      rw [h0, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hBd0
  have hswap : ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), (bad3.filter (fun idx => win idx j₀)).card =
      ∑ idx ∈ bad3, ((Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)).filter (fun j₀ => win idx j₀)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  calc ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ), (Next c a j₁ j₀ : ℝ)
      ≤ ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
          ((bad3.filter (fun idx => win idx j₀)).card : ℝ) * Bd :=
        Finset.sum_le_sum (fun j₀ _ => key j₀)
    _ = (∑ idx ∈ bad3, (((Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)).filter
          (fun j₀ => win idx j₀)).card : ℝ)) * Bd := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast hswap
    _ ≤ (∑ _idx ∈ bad3, (18 : ℝ)) * Bd := by
        refine mul_le_mul_of_nonneg_right ?_ hBd0
        refine Finset.sum_le_sum (fun idx _ => ?_)
        have h6 : ((Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)).filter (fun j₀ => win idx j₀)).card ≤ 18 :=
          L6_j0_count (Finset.Icc (-(R0 : ℤ)) (R0 : ℤ)) j₁ G idx.2.2 hG1 hj₁
        exact_mod_cast h6
    _ = 18 * (bad3.card : ℝ) * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
            C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀)) := by
        rw [Finset.sum_const, nsmul_eq_mul, hBd]; ring

set_option maxHeartbeats 2000000 in
/-- Numeric choices for `ext_rows_core` with `G = ⌈H^(c₀/6)⌉₊`. -/
theorem ext_choose {θ₂ ϱ A₀ C E c₀ C_F K' CZ : ℝ} {k : ℕ}
    (hθ₂ : 0 < θ₂) (hι : 0 < ι) (hsum : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1) (hA₀ : 0 < A₀)
    (hk : 1 ≤ k) (hC : 0 < C) (hE : 0 < E) (hc₀ : 0 < c₀) (hC_F : 0 < C_F)
    (hK' : 0 ≤ K') (hCZ : 0 ≤ CZ) :
    ∃ H₉ : ℕ, 4 ≤ H₉ ∧ ∀ H : ℕ, H₉ ≤ H →
      let L := Real.log (H : ℝ)
      let J := ⌊L ^ ι⌋₊
      Real.exp 20 ≤ L ∧ 7 / 3 * L ^ θ₂ ≤ L ∧
      ∀ K : ℝ, 0 ≤ K → K ≤ 7 / 3 * L ^ θ₂ →
      ∀ Y D : ℕ, 1 ≤ Y → (Y : ℝ) ≤ Real.exp K → 1 ≤ D → D ≤ (4 * Y) ^ (2 * J) →
        ((32 * D * Y ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) ^ c₀ ∧
        ((10 * D * Y : ℕ) : ℝ) ≤ (H : ℝ) ^ (c₀ / 6) ∧
        ∀ (G : ℕ) (V κ μ : ℝ),
          (H : ℝ) ^ (c₀ / 6) ≤ (G : ℝ) → (G : ℝ) ≤ (H : ℝ) ^ (c₀ / 6) + 1 →
          ((1 : ℝ) / 30) ^ k ≤ V → 0 ≤ κ →
          κ ≤ ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1)) →
          0 ≤ μ → μ ≤ 1 →
          let NB := (G : ℝ) ^ 3 * μ + 54 * (G : ℝ) ^ 2 * (CZ * L ^ K' * (D : ℝ) * (Y : ℝ))
          2 * (L ^ C * L ^ C) ^ 2 *
            (180 * (1 + 176 * L ^ (3 * A₀)) * (NB / (G : ℝ) ^ 3) +
              κ * (32 * (D : ℝ) * (Y : ℝ) ^ 2) * (1 + 176 * L ^ (3 * A₀)) / V * 18 * NB *
                C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀)) ≤
            63720 * L ^ (4 * C + 3 * A₀) * μ + 1 / L ^ E := by
  obtain ⟨Ke, hKdef⟩ : ∃ Ke : ℝ, Ke = 17 * (k : ℝ) + 88 := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = 4 * C + 3 * A₀ + K' + E := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (ϱ - ι) / (2 * ι) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hsdef]; apply div_pos <;> linarith
  have hιs : ι * (1 + s) < ϱ := by
    rw [hsdef, mul_add, mul_one, mul_div_assoc', mul_comm ι (ϱ - ι),
      mul_div_mul_right _ _ hι.ne']
    linarith
  obtain ⟨C₁, hC₁def⟩ : ∃ C₁ : ℝ, C₁ = 3440880 * CZ := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂def⟩ : ∃ C₂ : ℝ, C₂ = 6372 * C_F * (8 + 216 * CZ) := ⟨_, rfl⟩
  have hev : ∀ᶠ L : ℝ in Filter.atTop,
      Real.exp 20 ≤ L ∧ 7 / 3 * L ^ θ₂ ≤ L ^ (1 : ℝ) ∧ 7 / 3 * L ^ θ₂ ≤ L ^ ϱ ∧
      4 * L ^ ι ≤ L ^ ϱ ∧ 14 / 3 * L ^ (ι + θ₂) ≤ L ^ ϱ ∧
      2 ^ (1 + s) / s * L ^ (ι * (1 + s)) ≤ L ^ ϱ ∧ 15 * L ^ ι ≤ L ^ ϱ ∧
      (12 * Ke / c₀) * L ^ ϱ ≤ L ^ (1 : ℝ) ∧ 32 ≤ L ^ ϱ ∧
      C₁ * (L ^ p * Real.exp (-(c₀ / 12) * L ^ (1 : ℝ))) ≤ 1 / 2 ∧
      C₂ * (L ^ p * Real.exp (-(c₀ / 4) * L ^ (1 : ℝ))) ≤ 1 / 2 := by
    have e0 := Filter.eventually_ge_atTop (Real.exp 20)
    have e1 := L9_ev_pow (7 / 3) θ₂ 1 (by linarith)
    have e2 := L9_ev_pow (7 / 3) θ₂ ϱ (by linarith)
    have e3 := L9_ev_pow 4 ι ϱ (by linarith)
    have e4 := L9_ev_pow (14 / 3) (ι + θ₂) ϱ (by linarith)
    have e5 := L9_ev_pow (2 ^ (1 + s) / s) (ι * (1 + s)) ϱ hιs
    have e6 := L9_ev_pow 15 ι ϱ (by linarith)
    have e7 := L9_ev_pow (12 * Ke / c₀) ϱ 1 hϱ1
    have e8 := (tendsto_rpow_atTop (by linarith : (0 : ℝ) < ϱ)).eventually_ge_atTop 32
    have e9 := L9_ev_small C₁ p 1 (c₀ / 12) one_pos (by positivity)
    have e10 := L9_ev_small C₂ p 1 (c₀ / 4) one_pos (by positivity)
    filter_upwards [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] with L h0 h1 h2 h3 h4 h5 h6
      h7 h8 h9 h10
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨H₉, hH₉4, hall⟩ := L9_of_eventually hev
  refine ⟨H₉, hH₉4, fun H hH => ?_⟩
  obtain ⟨h20, hθL, hθr, hιr, hιθr, hfacr, h15r, hKer, hr32, hsw_ev, herr_ev⟩ := hall H hH
  clear hall hev
  rw [Real.rpow_one] at hθL hKer hsw_ev herr_ev
  have hH4 : 4 ≤ H := hH₉4.trans hH
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.2 (by omega)
  have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
  dsimp only
  set L := Real.log (H : ℝ) with hLdef
  set J := ⌊L ^ ι⌋₊ with hJdef
  set r := L ^ ϱ with hrdef
  have h20' : (21 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hJι : (J : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hL0.le _)
  have hLι1 : 1 ≤ L ^ ι := Real.one_le_rpow hL1 hι.le
  clear_value L J r
  refine ⟨h20, hθL, ?_⟩
  intro K hK0 hKθ Y D hY1 hYhi hD1 hDhi
  have hr0 : 0 ≤ r := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.2 hY1
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD1
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg _
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2); nlinarith
  have hlog4 : Real.log 4 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).2 hexp2
  have hlogY : Real.log Y ≤ K := (Real.log_le_iff_le_exp hYpos).2 hYhi
  have hJK : (J : ℝ) * K ≤ 7 / 3 * L ^ (ι + θ₂) := by
    calc (J : ℝ) * K ≤ L ^ ι * (7 / 3 * L ^ θ₂) := mul_le_mul hJι hKθ hK0 (by positivity)
      _ = 7 / 3 * L ^ (ι + θ₂) := by rw [Real.rpow_add hL0]; ring
  have hlogD : Real.log D ≤ 8 * r := by
    have h1 : (D : ℝ) ≤ (4 * (Y : ℝ)) ^ (2 * J) := by exact_mod_cast hDhi
    have h2 : Real.log D ≤ Real.log ((4 * (Y : ℝ)) ^ (2 * J)) := Real.log_le_log hDpos h1
    rw [Real.log_pow, Real.log_mul (by norm_num) hYpos.ne'] at h2
    push_cast at h2
    have ha : (J : ℝ) * Real.log 4 ≤ (J : ℝ) * 2 := mul_le_mul_of_nonneg_left hlog4 hJ0
    have hb : (J : ℝ) * Real.log Y ≤ (J : ℝ) * K := mul_le_mul_of_nonneg_left hlogY hJ0
    nlinarith
  have hDexp : (D : ℝ) ≤ Real.exp (8 * r) := (Real.log_le_iff_le_exp hDpos).1 hlogD
  have hYexp : (Y : ℝ) ≤ Real.exp (2 * r) := hYhi.trans (Real.exp_le_exp.2 (by linarith))
  have hDYexp : (D : ℝ) * (Y : ℝ) ≤ Real.exp (10 * r) := by
    calc (D : ℝ) * (Y : ℝ) ≤ Real.exp (8 * r) * Real.exp (2 * r) := by gcongr
      _ = Real.exp (10 * r) := by rw [← Real.exp_add]; ring_nf
  have hexpr : (32 : ℝ) ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  have hS : (32 : ℝ) * D * (Y : ℝ) ^ 2 ≤ Real.exp (13 * r) := by
    calc (32 : ℝ) * D * (Y : ℝ) ^ 2 ≤ Real.exp r * Real.exp (8 * r) * Real.exp (2 * r) ^ 2 := by
          gcongr
      _ = Real.exp (13 * r) := by
          rw [show (13 : ℝ) * r = r + 8 * r + (2 * r + 2 * r) by ring, Real.exp_add,
            Real.exp_add, Real.exp_add]; ring
  have h10 : (10 : ℝ) * D * Y ≤ Real.exp (11 * r) := by
    calc (10 : ℝ) * D * Y ≤ Real.exp r * Real.exp (8 * r) * Real.exp (2 * r) := by gcongr; linarith
      _ = Real.exp (11 * r) := by
          rw [show (11 : ℝ) * r = r + 8 * r + 2 * r by ring, Real.exp_add, Real.exp_add]
  have hHrpow : ∀ x : ℝ, (H : ℝ) ^ x = Real.exp (L * x) := by
    intro x; rw [hLdef]; exact Real.rpow_def_of_pos hHpos x
  have hKe88 : (88 : ℝ) ≤ Ke := by
    rw [hKdef]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith
  have hKeL : 12 * Ke * r ≤ L * c₀ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₀] at hKer; linarith
  have h88r : 88 * r ≤ Ke * r := mul_le_mul_of_nonneg_right hKe88 hr0
  refine ⟨?_, ?_, ?_⟩
  · push_cast; rw [hHrpow]; exact hS.trans (Real.exp_le_exp.2 (by nlinarith))
  · push_cast; rw [hHrpow]; exact h10.trans (Real.exp_le_exp.2 (by nlinarith))
  intro G V κ μ hGlo hGhi hV hκ0 hκ hμ0 hμ1
  try dsimp only
  set Hc := (H : ℝ) ^ (c₀ / 6) with hHcdef
  have hHc1 : 1 ≤ Hc := by rw [hHcdef]; exact Real.one_le_rpow hH1 (by linarith)
  have hHcpos : 0 < Hc := by linarith
  have hGpos : (0 : ℝ) < G := lt_of_lt_of_le hHcpos hGlo
  have hG2Hc : (G : ℝ) ≤ 2 * Hc := by linarith
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hinvV : 1 / V ≤ (30 : ℝ) ^ k := by
    rw [div_le_iff₀ hVpos]
    calc (1 : ℝ) = 30 ^ k * (1 / 30) ^ k := by rw [← mul_pow]; norm_num
      _ ≤ 30 ^ k * V := by gcongr
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h30 : (30 : ℝ) ≤ Real.exp 5 := by
    have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    calc (30 : ℝ) ≤ 2 ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
  have hJ1pos : (0 : ℝ) < (J : ℝ) + 1 := by linarith
  have hfac : (Nat.factorial (J + 1) : ℝ) ≤
      Real.exp (((J : ℝ) + 1) * Real.log ((J : ℝ) + 1)) := by
    calc (Nat.factorial (J + 1) : ℝ) ≤ (((J + 1) ^ (J + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.factorial_le_pow (J + 1)
      _ = ((J : ℝ) + 1) ^ (J + 1) := by push_cast; ring
      _ = Real.exp (((J : ℝ) + 1) * Real.log ((J : ℝ) + 1)) := by
          rw [show ((J : ℝ) + 1) * Real.log ((J : ℝ) + 1) =
              ((J + 1 : ℕ) : ℝ) * Real.log ((J : ℝ) + 1) by push_cast; ring,
            Real.exp_nat_mul, Real.exp_log hJ1pos]
  have hJlog : ((J : ℝ) + 1) * Real.log ((J : ℝ) + 1) ≤ r := by
    have h1 : Real.log ((J : ℝ) + 1) ≤ ((J : ℝ) + 1) ^ s / s :=
      Real.log_le_rpow_div hJ1pos.le hs0
    have h2 : ((J : ℝ) + 1) * (((J : ℝ) + 1) ^ s / s) = ((J : ℝ) + 1) ^ (1 + s) / s := by
      rw [Real.rpow_add hJ1pos, Real.rpow_one]; ring
    have h3 : ((J : ℝ) + 1) ^ (1 + s) ≤ (2 * L ^ ι) ^ (1 + s) :=
      Real.rpow_le_rpow hJ1pos.le (by linarith) (by linarith)
    have h4 : (2 * L ^ ι) ^ (1 + s) = 2 ^ (1 + s) * L ^ (ι * (1 + s)) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hL0.le _), ← Real.rpow_mul hL0.le]
    calc ((J : ℝ) + 1) * Real.log ((J : ℝ) + 1) ≤ ((J : ℝ) + 1) * (((J : ℝ) + 1) ^ s / s) :=
          mul_le_mul_of_nonneg_left h1 hJ1pos.le
      _ = ((J : ℝ) + 1) ^ (1 + s) / s := h2
      _ ≤ (2 * L ^ ι) ^ (1 + s) / s := div_le_div_of_nonneg_right h3 hs0.le
      _ = 2 ^ (1 + s) / s * L ^ (ι * (1 + s)) := by rw [h4]; ring
      _ ≤ r := hfacr
  have hκV : κ / V ≤ Real.exp (17 * (k : ℝ) * r) := by
    have hinvV0 : 0 ≤ 1 / V := (one_div_pos.2 hVpos).le
    calc κ / V = κ * (1 / V) := by ring
      _ ≤ ((Nat.factorial (J + 1) : ℝ) ^ k / V ^ (J + 1)) * (1 / V) :=
          mul_le_mul_of_nonneg_right hκ hinvV0
      _ = (Nat.factorial (J + 1) : ℝ) ^ k * (1 / V) ^ (J + 1 + 1) := by
          rw [one_div_pow, mul_one_div, mul_one_div, div_div, ← pow_succ]
      _ ≤ (Real.exp (((J : ℝ) + 1) * Real.log ((J : ℝ) + 1))) ^ k *
            ((30 : ℝ) ^ k) ^ (J + 1 + 1) := by gcongr
      _ ≤ (Real.exp (((J : ℝ) + 1) * Real.log ((J : ℝ) + 1))) ^ k *
            (Real.exp 5 ^ k) ^ (J + 1 + 1) := by gcongr
      _ = Real.exp ((k : ℝ) * (((J : ℝ) + 1) * Real.log ((J : ℝ) + 1) + 5 * ((J : ℝ) + 2))) := by
          rw [← pow_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; push_cast; ring
      _ ≤ Real.exp (17 * (k : ℝ) * r) := by
          apply Real.exp_le_exp.2
          have hq : ((J : ℝ) + 1) * Real.log ((J : ℝ) + 1) + 5 * ((J : ℝ) + 2) ≤ 17 * r := by
            linarith
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          have := mul_le_mul_of_nonneg_left hq hk0
          linarith
  have hLA1 : 1 ≤ L ^ (3 * A₀) := Real.one_le_rpow hL1 (by linarith)
  have hLK1 : 1 ≤ L ^ K' := Real.one_le_rpow hL1 hK'
  have hP177 : 1 + 176 * L ^ (3 * A₀) ≤ 177 * L ^ (3 * A₀) := by linarith
  have hL4C : (L ^ C * L ^ C) ^ 2 = L ^ (4 * C) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1; push_cast; ring
  have hL4CA : (L ^ C * L ^ C) ^ 2 * L ^ (3 * A₀) = L ^ (4 * C + 3 * A₀) := by
    rw [hL4C, ← Real.rpow_add hL0]
  have hLp_eq : L ^ (4 * C + 3 * A₀) * L ^ K' * L ^ E = L ^ p := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, hpdef]
  have hLEpos : 0 < L ^ E := Real.rpow_pos_of_pos hL0 E
  set NB := (G : ℝ) ^ 3 * μ + 54 * (G : ℝ) ^ 2 * (CZ * L ^ K' * (D : ℝ) * (Y : ℝ)) with hNBdef
  -- Split LHS into: (1) μ main term, (2) switching main term, (3) FiberEqui error term
  have hNB_div : NB / (G : ℝ) ^ 3 = μ + 54 * CZ * L ^ K' * ((D : ℝ) * (Y : ℝ)) / (G : ℝ) := by
    rw [hNBdef]; field_simp
  have hterm12 :
      2 * (L ^ C * L ^ C) ^ 2 * (180 * (1 + 176 * L ^ (3 * A₀)) * (NB / (G : ℝ) ^ 3)) ≤
      63720 * L ^ (4 * C + 3 * A₀) * μ + (1 / 2) / L ^ E := by
    rw [hNB_div]
    have hmul : 2 * (L ^ C * L ^ C) ^ 2 * (180 * (1 + 176 * L ^ (3 * A₀))) ≤
        63720 * L ^ (4 * C + 3 * A₀) := by
      calc 2 * (L ^ C * L ^ C) ^ 2 * (180 * (1 + 176 * L ^ (3 * A₀)))
          ≤ 2 * (L ^ C * L ^ C) ^ 2 * (180 * (177 * L ^ (3 * A₀))) := by gcongr
        _ = 63720 * ((L ^ C * L ^ C) ^ 2 * L ^ (3 * A₀)) := by ring
        _ = 63720 * L ^ (4 * C + 3 * A₀) := by rw [hL4CA]
    have hnonneg : 0 ≤ μ + 54 * CZ * L ^ K' * ((D : ℝ) * (Y : ℝ)) / (G : ℝ) :=
      (add_nonneg hμ0 (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCZ)
        (Real.rpow_nonneg hL0.le _)) (by positivity)) (Nat.cast_nonneg _)))
    have hstep1 : 2 * (L ^ C * L ^ C) ^ 2 * (180 * (1 + 176 * L ^ (3 * A₀)) *
          (μ + 54 * CZ * L ^ K' * ((D : ℝ) * (Y : ℝ)) / (G : ℝ))) ≤
        63720 * L ^ (4 * C + 3 * A₀) * μ +
          3440880 * CZ * L ^ (4 * C + 3 * A₀) * L ^ K' * ((D : ℝ) * (Y : ℝ) / (G : ℝ)) := by
      calc 2 * (L ^ C * L ^ C) ^ 2 * (180 * (1 + 176 * L ^ (3 * A₀)) *
            (μ + 54 * CZ * L ^ K' * ((D : ℝ) * (Y : ℝ)) / (G : ℝ)))
          = (2 * (L ^ C * L ^ C) ^ 2 * (180 * (1 + 176 * L ^ (3 * A₀)))) *
            (μ + 54 * CZ * L ^ K' * ((D : ℝ) * (Y : ℝ)) / (G : ℝ)) := by ring
        _ ≤ (63720 * L ^ (4 * C + 3 * A₀)) *
            (μ + 54 * CZ * L ^ K' * ((D : ℝ) * (Y : ℝ)) / (G : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul hnonneg
        _ = _ := by ring
    refine hstep1.trans (add_le_add le_rfl ?_)
    have hDYG : (D : ℝ) * (Y : ℝ) / (G : ℝ) ≤ Real.exp (-(c₀ / 12) * L) := by
      calc (D : ℝ) * (Y : ℝ) / (G : ℝ)
          ≤ Real.exp (10 * r) / Hc := div_le_div₀ (Real.exp_pos _).le hDYexp hHcpos hGlo
        _ = Real.exp (10 * r - L * (c₀ / 6)) := by rw [hHcdef, hHrpow, Real.exp_sub]
        _ ≤ Real.exp (-(c₀ / 12) * L) :=
            Real.exp_le_exp.2 (by linarith [hKeL, h88r, mul_nonneg hL0.le hc₀.le])
    rw [le_div_iff₀ hLEpos]
    calc 3440880 * CZ * L ^ (4 * C + 3 * A₀) * L ^ K' * ((D : ℝ) * (Y : ℝ) / (G : ℝ)) * L ^ E
        = C₁ * (L ^ (4 * C + 3 * A₀) * L ^ K' * L ^ E) * ((D : ℝ) * (Y : ℝ) / (G : ℝ)) := by
          rw [hC₁def]; ring
      _ = C₁ * (L ^ p * ((D : ℝ) * (Y : ℝ) / (G : ℝ))) := by rw [hLp_eq]; ring
      _ ≤ C₁ * (L ^ p * Real.exp (-(c₀ / 12) * L)) := by
          have hC10 : 0 ≤ C₁ := by rw [hC₁def]; positivity
          gcongr
      _ ≤ 1 / 2 := hsw_ev
  have hterm3 :
      2 * (L ^ C * L ^ C) ^ 2 *
        (κ * (32 * (D : ℝ) * (Y : ℝ) ^ 2) * (1 + 176 * L ^ (3 * A₀)) / V * 18 * NB *
          C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀)) ≤
      (1 / 2) / L ^ E := by
    have hG3 : (G : ℝ) ^ 3 ≤ 8 * Hc ^ 3 := by
      calc (G : ℝ) ^ 3 ≤ (2 * Hc) ^ 3 := pow_le_pow_left₀ hGpos.le hG2Hc 3
        _ = 8 * Hc ^ 3 := by ring
    have hG2 : (G : ℝ) ^ 2 ≤ 4 * Hc ^ 3 := by
      have hHc23 : Hc ^ 2 ≤ Hc ^ 3 := pow_le_pow_right₀ hHc1 (by norm_num)
      calc (G : ℝ) ^ 2 ≤ (2 * Hc) ^ 2 := pow_le_pow_left₀ hGpos.le hG2Hc 2
        _ = 4 * Hc ^ 2 := by ring
        _ ≤ 4 * Hc ^ 3 := by linarith
    have hNB_le : NB ≤ (8 + 216 * CZ) * Hc ^ 3 * L ^ K' * Real.exp (10 * r) := by
      have h1 : (G : ℝ) ^ 3 * μ ≤ 8 * Hc ^ 3 * L ^ K' * Real.exp (10 * r) := by
        have h80 : 0 ≤ 8 * Hc ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hHcpos.le 3)
        have h1a : (G : ℝ) ^ 3 * μ ≤ 8 * Hc ^ 3 * 1 := mul_le_mul hG3 hμ1 hμ0 h80
        have hexp1 : (1 : ℝ) ≤ Real.exp (10 * r) := Real.one_le_exp (by linarith)
        have h1b : 1 ≤ L ^ K' * Real.exp (10 * r) :=
          one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hL1 hK') hexp1
        calc (G : ℝ) ^ 3 * μ ≤ 8 * Hc ^ 3 * 1 := h1a
          _ ≤ 8 * Hc ^ 3 * (L ^ K' * Real.exp (10 * r)) := mul_le_mul_of_nonneg_left h1b h80
          _ = 8 * Hc ^ 3 * L ^ K' * Real.exp (10 * r) := by ring
      have h2 : 54 * (G : ℝ) ^ 2 * (CZ * L ^ K' * (D : ℝ) * (Y : ℝ)) ≤
          216 * CZ * Hc ^ 3 * L ^ K' * Real.exp (10 * r) := by
        calc 54 * (G : ℝ) ^ 2 * (CZ * L ^ K' * (D : ℝ) * (Y : ℝ))
            = 54 * CZ * (G : ℝ) ^ 2 * L ^ K' * ((D : ℝ) * (Y : ℝ)) := by ring
          _ ≤ 54 * CZ * (4 * Hc ^ 3) * L ^ K' * Real.exp (10 * r) := by gcongr
          _ = 216 * CZ * Hc ^ 3 * L ^ K' * Real.exp (10 * r) := by ring
      rw [hNBdef]; linarith
    have hHc3_Hm : Hc ^ 3 * (H : ℝ) ^ (-c₀) = Real.exp (-(c₀ / 2) * L) := by
      rw [hHcdef, hHrpow, hHrpow, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    have hS6 : (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 6 ≤ Real.exp (78 * r) := by
      calc (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 6 ≤ (Real.exp (13 * r)) ^ 6 :=
            pow_le_pow_left₀ (by positivity) hS 6
        _ = Real.exp (78 * r) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hexp_comb : Real.exp (17 * (k : ℝ) * r) * Real.exp (78 * r) * Real.exp (10 * r) *
        Real.exp (-(c₀ / 2) * L) ≤ Real.exp (-(c₀ / 4) * L) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have : 17 * (k : ℝ) * r + 78 * r + 10 * r = Ke * r := by rw [hKdef]; ring
      linarith [hKeL, mul_nonneg hL0.le hc₀.le]
    rw [le_div_iff₀ hLEpos]
    have hrearr : 2 * (L ^ C * L ^ C) ^ 2 *
        (κ * (32 * (D : ℝ) * (Y : ℝ) ^ 2) * (1 + 176 * L ^ (3 * A₀)) / V * 18 * NB *
          C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀)) * L ^ E =
        36 * C_F * (L ^ C * L ^ C) ^ 2 * (1 + 176 * L ^ (3 * A₀)) * L ^ E *
          (κ / V) * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 6 * NB * (H : ℝ) ^ (-c₀) := by ring
    rw [hrearr]
    calc 36 * C_F * (L ^ C * L ^ C) ^ 2 * (1 + 176 * L ^ (3 * A₀)) * L ^ E *
          (κ / V) * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 6 * NB * (H : ℝ) ^ (-c₀)
        ≤ 36 * C_F * (L ^ C * L ^ C) ^ 2 * (177 * L ^ (3 * A₀)) * L ^ E *
          Real.exp (17 * (k : ℝ) * r) * Real.exp (78 * r) *
          ((8 + 216 * CZ) * Hc ^ 3 * L ^ K' * Real.exp (10 * r)) * (H : ℝ) ^ (-c₀) := by
          gcongr
      _ = C₂ * ((L ^ C * L ^ C) ^ 2 * L ^ (3 * A₀) * L ^ K' * L ^ E) *
          (Real.exp (17 * (k : ℝ) * r) * Real.exp (78 * r) * Real.exp (10 * r) *
            (Hc ^ 3 * (H : ℝ) ^ (-c₀))) := by
          rw [hC₂def]; ring
      _ = C₂ * (L ^ p * (Real.exp (17 * (k : ℝ) * r) * Real.exp (78 * r) * Real.exp (10 * r) *
            Real.exp (-(c₀ / 2) * L))) := by
          rw [hL4CA, hLp_eq, hHc3_Hm]; ring
      _ ≤ C₂ * (L ^ p * Real.exp (-(c₀ / 4) * L)) := by
          have hC20 : 0 ≤ C₂ := by rw [hC₂def]; positivity
          gcongr
      _ ≤ 1 / 2 := herr_ev
  calc 2 * (L ^ C * L ^ C) ^ 2 *
        (180 * (1 + 176 * L ^ (3 * A₀)) * (NB / (G : ℝ) ^ 3) +
          κ * (32 * (D : ℝ) * (Y : ℝ) ^ 2) * (1 + 176 * L ^ (3 * A₀)) / V * 18 * NB *
            C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀))
      = 2 * (L ^ C * L ^ C) ^ 2 * (180 * (1 + 176 * L ^ (3 * A₀)) * (NB / (G : ℝ) ^ 3)) +
        2 * (L ^ C * L ^ C) ^ 2 *
          (κ * (32 * (D : ℝ) * (Y : ℝ) ^ 2) * (1 + 176 * L ^ (3 * A₀)) / V * 18 * NB *
            C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀)) := by ring
    _ ≤ (63720 * L ^ (4 * C + 3 * A₀) * μ + (1 / 2) / L ^ E) + (1 / 2) / L ^ E := by
        exact add_le_add hterm12 hterm3
    _ = 63720 * L ^ (4 * C + 3 * A₀) * μ + 1 / L ^ E := by ring

set_option maxHeartbeats 2000000 in
open Classical in
/-- Core bound for the `wE` row sum in abstract mark form. -/
theorem ext_rows_core (hFib : FiberEquiStmt) {θ₂ ϱ A₀ C E K' Cμ CZ : ℝ} {k : ℕ} {η ψ : ℝ → ℝ}
    (hθ₂ : 0 < θ₂) (hι : 0 < ι) (hsum : θ₂ + ι < ϱ) (hϱ1 : ϱ < 1) (hA₀ : 0 < A₀) (hk : 1 ≤ k)
    (hC : 0 < C) (hE : 0 < E) (hK' : 0 ≤ K') (hCμ : 0 ≤ Cμ) (hCZ : 0 ≤ CZ)
    (hη01 : ∀ u, 0 ≤ η u ∧ η u ≤ 1) (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0)
    (hψ01 : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ H₀ : ℕ, 4 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      Real.exp 20 ≤ Real.log (H : ℝ) ∧ 7 / 3 * Real.log (H : ℝ) ^ θ₂ ≤ Real.log (H : ℝ) ∧
      ∀ (Λ : ℕ → ℝ) (Jp : Finset ℕ) (T K : ℝ), MH H k Λ Jp T K →
      K ≤ 7 / 3 * Real.log (H : ℝ) ^ θ₂ →
      let L := Real.log (H : ℝ)
      let J := ⌊L ^ ι⌋₊
      let inInt := fun j p : ℕ =>
        p.Prime ∧ ¬ p ∣ H ∧ Real.exp (Λ j) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2 * Λ j)
      let P_j := fun j : ℕ => (Finset.Icc 1 H).filter (inInt j)
      let V_j := fun j : ℕ => ∑ p ∈ P_j j, (1 : ℝ) / (p : ℝ)
      let V := ∏ j ∈ Jp, V_j j
      let isActiveProd := fun a : ℕ =>
        ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
      let isProdCard := fun (m c : ℕ) =>
        ∃ S : ℕ → Finset ℕ, (∀ j ∈ Jp, S j ∈ (P_j j).powersetCard m) ∧
          c = ∏ j ∈ Jp, ∏ p ∈ S j, p
      ∀ M N₀ Y D : ℕ,
        (H : ℝ) ^ δ ≤ (M : ℝ) → (H : ℝ) ^ δ ≤ (N₀ : ℝ) →
        1 ≤ Y → (H : ℝ) ≤ (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) →
        ((Finset.Icc Y (4 * Y)).filter isActiveProd).Nonempty →
        1 ≤ D → D ≤ (4 * Y) ^ (2 * J) →
        ∀ ext : ℕ → ℝ → Prop,
          (∀ c : ℕ, 1 ≤ c → c ≤ 8 * D * Y → isProdCard (J + 1) c →
            (∀ ρ : ℝ, ∀ m : ℤ, ext c (ρ + m) ↔ ext c ρ) ∧
            volume.real (Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ ext c ρ}) ≤
              Cμ * L ^ (-(E + 4 * C + 3 * A₀)) ∧
            ∃ Z : Finset ℝ, (Z.card : ℝ) ≤ CZ * L ^ K' * (D : ℝ) * (Y : ℝ) ∧
              (∀ z ∈ Z, 0 ≤ z ∧ z < 1) ∧
              ∀ ρ ρ' : ℝ, ρ ≤ ρ' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (ρ ≤ z + m ∧ z + m ≤ ρ')) →
                (ext c ρ ↔ ext c ρ')) →
          let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
          let M_arc : Set ℝ :=
            {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
              ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
                Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}
          let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ M_arc
          let H_min := fun (t : ℤ) (a b : ℕ) =>
            if (H : ℤ) ∣ t then
              ((ψ ((t : ℝ) / ((H : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
                MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                  (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                    (((t / (H : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
            else 0
          let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
          let B_D := Finset.Icc (D * Y * M) (16 * D * Y * M) ×ˢ Finset.Icc N₀ (2 * N₀)
          let inFiber := fun (α : ℕ) (v : ℕ × ℕ) =>
            (H : ℤ) ∣ (v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ) ∧
              Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ)) = 1
          let S_fiber := fun (α : ℕ) =>
            (B_D.filter (inFiber α)).biUnion (fun v =>
              (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard (J + 1) c)).image
                (fun c => (v, c)))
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
          ∀ w : ℕ → ((ℕ × ℕ) × ℕ) → ℝ, (∀ α u, w α u ≤ 1) →
            (∀ α u, w α u ≠ 0 → ¬ ext u.2 (r2Fib H α u.1)) →
            2 * (L ^ C * L ^ C) ^ 2 * (κ_J * ∑ α ∈ Finset.range H, ∑ u ∈ S_fiber α,
              w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖) ≤
              (63720 * Cμ + 1) * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E := by
  classical
  obtain ⟨c₀, C_F, hc₀, hC_F, H₇, hH₇, hcell3⟩ := cell3_of_fiber hFib hδ0 hδ1
  obtain ⟨H₉, hH₉, hnum⟩ := ext_choose (ι := ι) (θ₂ := θ₂) (ϱ := ϱ) (A₀ := A₀) (C := C) (E := E)
    (c₀ := c₀) (C_F := C_F) (K' := K') (CZ := CZ) (k := k) hθ₂ hι hsum hϱ1 hA₀ hk hC hE hc₀
    hC_F hK' hCZ
  refine ⟨max H₇ H₉, le_trans hH₉ (le_max_right _ _), fun H hH => ?_⟩
  have hH7 : H₇ ≤ H := le_trans (le_max_left _ _) hH
  have hH9 : H₉ ≤ H := le_trans (le_max_right _ _) hH
  have hH4 : 4 ≤ H := le_trans hH₉ hH9
  obtain ⟨h20, hθL, hYD⟩ := hnum H hH9
  refine ⟨h20, hθL, ?_⟩
  intro Λ Jp T K hJp hKθ L J inInt P_j V_j V isActiveProd isProdCard
    M N₀ Y D hM_lo hN₀_lo hY1 hHYMN hAY_ne hD1 hD_hi ext hext
    A_Y M_arc m_arc H_min κ_J B_D inFiber S_fiber K_T w hw1 hwsupp
  have hK0 : 0 ≤ K :=
    le_trans (Finset.sum_nonneg (fun j _ => by linarith [hJp.lo j, hJp.T40])) hJp.sum
  obtain ⟨a₀, ha₀⟩ := hAY_ne
  obtain ⟨ha₀I, ha₀P⟩ := Finset.mem_filter.1 ha₀
  obtain ⟨-, -, -, -, haK⟩ := activeProd_props hH4 hk hJp ha₀P
  obtain ⟨hYa1, _⟩ := Finset.mem_Icc.1 ha₀I
  have hY_hi : (Y : ℝ) ≤ Real.exp K := (by exact_mod_cast hYa1 : (Y : ℝ) ≤ a₀).trans haK
  obtain ⟨hS32, hG10, hfinal⟩ := hYD K hK0 hKθ Y D hY1 hY_hi hD1 hD_hi
  obtain ⟨hVj, hV_lo, _⟩ := Vj_bounds hH4 hJp
  have hVj' : ∀ j ∈ Jp, (1 : ℝ) / 30 ≤ V_j j := fun j hj => (hVj j hj).1
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV_lo
  have hL1 : (1 : ℝ) < L := KcThm26.MinRed.one_lt_log_of_four_le hH4
  have hLpos : (0 : ℝ) < L := by linarith
  have hH1r : (1 : ℝ) ≤ (H : ℝ) ^ δ :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) hδ0.le
  have hM1' : 1 ≤ M := by
    have h2 : (1 : ℝ) ≤ (M : ℝ) := hH1r.trans hM_lo
    exact_mod_cast h2
  obtain ⟨G, hG_def⟩ : ∃ G : ℕ, G = ⌈(H : ℝ) ^ (c₀ / 6)⌉₊ := ⟨_, rfl⟩
  have hHc : (0 : ℝ) < (H : ℝ) ^ (c₀ / 6) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < H)) _
  have hG_lo : (H : ℝ) ^ (c₀ / 6) ≤ (G : ℝ) := by rw [hG_def]; exact Nat.le_ceil _
  have hG_hi : (G : ℝ) ≤ (H : ℝ) ^ (c₀ / 6) + 1 := by
    rw [hG_def]; exact (Nat.ceil_lt_add_one hHc.le).le
  have hG1 : 1 ≤ G := by rw [hG_def]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hHc).ne'
  have hG10' : ((10 * D * Y : ℕ) : ℝ) ≤ (G : ℝ) := hG10.trans hG_lo
  have hGn : 10 * D * Y ≤ G := by exact_mod_cast hG10'
  have hκ_nn : 0 ≤ κ_J := div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hVpos.le _)
  -- Step 1: reindexing
  have hre := ext_reindex (ι := ι) (H := H) (k := k) (A₀ := A₀) (η := η) (ψ := ψ)
    (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M) (M₂ := M) (N₁ := N₀) (N₂ := N₀) (Y := Y)
    (D := D) (G := G) hH4 hk hA₀ hY1 hD1 hM1' hη01 hψ0 hψ01 ext hJp hVpos w hw1 hwsupp
  -- Step 2: card facts, kb sum, 3D j0 sum, and L8_aux_sum
  have h8a := L8a_card_facts (H := H) (k := k) (ι := ι) (ζ := 0) (A₀ := A₀) (η := η) (ψ := ψ)
    (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M) (M₂ := M) (N₁ := N₀) (N₂ := N₀) (Y := Y)
    (D := D) (G := G) hH4 hk hY1 hD1 hJp hVj' hJp.KL
  have hBcard := h8a.2.1
  have hAsum := h8a.2.2.1
  have hκsum := h8a.2.2.2.1
  have hCcard := h8a.2.2.2.2.1
  have hAcard := h8a.2.2.2.2.2.1
  have hCprops := h8a.2.2.2.2.2.2.1
  have hAprops := h8a.2.2.2.2.2.2.2
  have h3 := L3c_sum_kb (H := H) (k := k) (ι := ι) (ζ := 0) (A₀ := A₀) (η := η) (ψ := ψ)
    (Jp := Jp) (M := M) (N₀ := N₀) (M₁ := M) (M₂ := M) (N₁ := N₀) (N₂ := N₀) (Y := Y)
    (D := D) (G := G) hA₀ hH4 hY1 hVpos
  have h7 := ext_j0_sum (ι := ι) (δ := δ) (H := H) (k := k) (Jp := Jp) (M := M) (N₀ := N₀)
    (Y := Y) (D := D) (G := G) hH4 hk hY1 hD1 hG1 hC_F.le (hcell3 H hH7) hM_lo hN₀_lo hHYMN
    hS32 ext hJp
  set μ : ℝ := min 1 (Cμ * L ^ (-(E + 4 * C + 3 * A₀))) with hμdef
  have hμ0 : 0 ≤ μ := le_min zero_le_one (by positivity)
  have hμ1 : μ ≤ 1 := min_le_left _ _
  have hμC : μ ≤ Cμ * L ^ (-(E + 4 * C + 3 * A₀)) := min_le_right _ _
  set NB : ℝ := (G : ℝ) ^ 3 * μ + 54 * (G : ℝ) ^ 2 * (CZ * L ^ K' * (D : ℝ) * (Y : ℝ)) with hNBdef
  have hNB0 : 0 ≤ NB := by positivity
  have hABpos : (0 : ℝ) < (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by
    have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM_lo
    have hN0pos : (0 : ℝ) < N₀ := lt_of_lt_of_le (by positivity) hN₀_lo
    positivity
  have hHAB : (H : ℝ) ≤ (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) := by
    have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1
    have h0 : (0 : ℝ) ≤ (Y : ℝ) * M * N₀ := by positivity
    nlinarith
  set C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
  set Bset := fun c : ℕ => c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)
  set kb := fun (b a : ℕ) (m : ℤ) =>
    (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
      ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
  set x0f := fun (α : ℕ) (v : ℕ × ℕ) =>
    ((((v.2 : ℤ) - (α : ℤ) * (v.1 : ℤ)) / (H : ℤ) : ZMod v.1)⁻¹).val
  set Next := fun (c a : ℕ) (j₁ j₀ : ℤ) =>
    (((Finset.range H) ×ˢ B_D).filter (fun t : ℕ × (ℕ × ℕ) =>
      inFiber t.1 t.2 ∧ c ∣ t.2.1 ∧ ¬ ext c (r2Fib H t.1 t.2) ∧
      Nat.Coprime a c ∧ (∀ p ∈ a.primeFactors, ¬ ((p : ℤ) ∣ j₀ ∧ (p : ℤ) ∣ j₁)) ∧
      (a : ℤ) ∣ j₀ * (t.2.1 : ℤ) + j₁ * (x0f t.1 t.2 : ℤ) ∧
      (1 : ℝ) / 16 ≤ (j₀ : ℝ) + (j₁ : ℝ) * rFib H t.1 t.2 ∧
      (j₀ : ℝ) + (j₁ : ℝ) * rFib H t.1 t.2 ≤ 16)).card
  set R0 : ℕ := 16 + 10 * D * Y
  have hbad_le : ∀ c ∈ C_set, ((badCells3 H D Y M N₀ G (ext c)).card : ℝ) ≤ NB := by
    intro c hc
    obtain ⟨hcI, hcP⟩ := Finset.mem_filter.mp hc
    obtain ⟨hc1, hc8⟩ := Finset.mem_Icc.mp hcI
    obtain ⟨hper, hmeasC, Z, hZc, hZ01, hsw⟩ := hext c hc1 hc8 hcP
    have hmeas1 : volume.real (Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ ext c ρ}) ≤ 1 := by
      have hfin : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp
      have h1 := measureReal_mono (μ := volume)
        (Set.inter_subset_left (s := Set.Icc (0 : ℝ) 1) (t := {ρ | ¬ ext c ρ})) hfin
      simpa [Real.volume_real_Icc] using h1
    have hmeas_μ : volume.real (Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ ext c ρ}) ≤ μ :=
      le_min hmeas1 hmeasC
    have hbc := badCells3_card_le H D Y M N₀ G hG1 hABpos hHAB (ext c) hper μ hmeas_μ Z hZ01 hsw
    refine hbc.trans ?_
    rw [hNBdef]
    gcongr
  have hinner : ∀ c ∈ C_set, ∀ b ∈ Bset c, ∀ a ∈ A_Y,
      ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)),
        ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
          kb b a m * (Next c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ) ≤
      (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) * 18 * NB *
        ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
        (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
          C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀)) := by
    intro c hc b hb a ha
    obtain ⟨hcI, hcP⟩ := Finset.mem_filter.mp hc
    obtain ⟨hc1, hc8⟩ := Finset.mem_Icc.mp hcI
    have hper := (hext c hc1 hc8 hcP).1
    have ha4 := (hAprops a ha).2.2.2
    have hlt2D : c / b < 2 * D := (Finset.mem_filter.mp hb).2.2.2
    have hca : ((c * a : ℕ) : ℝ) ^ 5 ≤ (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 := by
      have h1 : c * a ≤ 32 * D * Y ^ 2 := by
        calc c * a ≤ (8 * D * Y) * (4 * Y) := Nat.mul_le_mul hc8 ha4
          _ = 32 * D * Y ^ 2 := by ring
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h1) 5
    have hb1 : (0 : ℝ) ≤ 10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
        C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀) := by positivity
    have hb2 : 10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
          C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀) ≤
        10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
          C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀) := by
      have hHc0 : (0 : ℝ) ≤ (H : ℝ) ^ (-c₀) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hca hC_F.le
      have h2 := mul_le_mul_of_nonneg_right h1 hHc0
      linarith
    have hb3 := le_trans hb1 hb2
    have hNBX : (0 : ℝ) ≤ 18 * NB * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) := by positivity
    calc ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)),
          ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
            kb b a m * (Next c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ)
        = ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), kb b a m *
            ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
              (Next c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ) := by
          refine Finset.sum_congr rfl fun m _ => ?_; rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), kb b a m *
            (18 * NB * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
              (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
                C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀))) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hkb0 : 0 ≤ kb b a m := by
            show 0 ≤ (1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) *
              ((if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) + 16 * L ^ (3 * A₀) / (Y : ℝ))
            have hif : (0 : ℝ) ≤ (if m = (a : ℤ) - (b : ℤ) then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            positivity
          refine mul_le_mul_of_nonneg_left ?_ hkb0
          have hm' := Finset.mem_Icc.mp hm
          have hmabs : |m| ≤ 5 * (Y : ℤ) := abs_le.mpr ⟨hm'.1, hm'.2⟩
          have hd : ((c / b : ℕ) : ℤ) ≤ 2 * (D : ℤ) := by exact_mod_cast hlt2D.le
          have hj1 : |((c / b : ℕ) : ℤ) * m| ≤ (G : ℤ) := by
            rw [abs_mul, Nat.abs_cast]
            calc ((c / b : ℕ) : ℤ) * |m| ≤ (2 * (D : ℤ)) * (5 * (Y : ℤ)) :=
                  mul_le_mul hd hmabs (abs_nonneg _) (by positivity)
              _ = ((10 * D * Y : ℕ) : ℤ) := by push_cast; ring
              _ ≤ (G : ℤ) := by exact_mod_cast hGn
          refine (h7 c hc hper a ha _ hj1).trans ?_
          have hbc := hbad_le c hc
          calc 18 * ((badCells3 H D Y M N₀ G (ext c)).card : ℝ) *
                ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
                (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
                  C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀))
              ≤ 18 * NB * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
                (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
                  C_F * ((c * a : ℕ) : ℝ) ^ 5 * (H : ℝ) ^ (-c₀)) := by
                refine mul_le_mul_of_nonneg_right ?_ hb1
                refine mul_le_mul_of_nonneg_right ?_ hABpos.le
                linarith
            _ ≤ 18 * NB * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
                (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
                  C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀)) :=
                mul_le_mul_of_nonneg_left hb2 hNBX
      _ = (∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)), kb b a m) *
            (18 * NB * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
              (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
                C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀))) := by
          rw [Finset.sum_mul]
      _ ≤ (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) *
            (18 * NB * ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
              (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
                C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀))) :=
          mul_le_mul_of_nonneg_right (h3 b a) (mul_nonneg hNBX hb3)
      _ = (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) * 18 * NB *
            ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
            (10 / ((G : ℝ) ^ 3 * (c : ℝ) * (a : ℝ)) +
              C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀)) := by ring
  have hG3pos : (0 : ℝ) < (G : ℝ) ^ 3 := by positivity
  have hKbQ : (1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V) * ((J + 1 : ℝ) ^ k) =
      (1 + 176 * L ^ (3 * A₀)) / V := by
    have hQpos : (0 : ℝ) < ((J + 1 : ℝ) ^ k) := by positivity
    field_simp
  have h8 := L8_aux_sum C_set Bset A_Y
    (fun c b a => ∑ m ∈ Finset.Icc (-(5 * (Y : ℤ))) (5 * (Y : ℤ)),
      ∑ j₀ ∈ Finset.Icc (-(R0 : ℤ)) (R0 : ℤ),
        kb b a m * (Next c a (((c / b : ℕ) : ℤ) * m) j₀ : ℝ))
    κ_J ((1 + 176 * L ^ (3 * A₀)) / (((J + 1 : ℝ) ^ k) * V)) NB
    ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) ((G : ℝ) ^ 3) V (1 + 176 * L ^ (3 * A₀))
    ((J + 1 : ℝ) ^ k) (D : ℝ) (Y : ℝ) C_F ((32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5) ((H : ℝ) ^ (-c₀))
    hκ_nn (by positivity) hNB0 hABpos.le hG3pos hVpos (by positivity) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by positivity)
    (fun c hc => by exact_mod_cast (hCprops c hc).2.2.1)
    (fun a ha => by exact_mod_cast le_trans hY1 (hAprops a ha).2.2.1)
    hinner (fun c hc => by exact_mod_cast hBcard c hc) hAsum hκsum hCcard hAcard hKbQ
  have h9 := hfinal G V κ_J μ hG_lo hG_hi hV_lo hκ_nn le_rfl hμ0 hμ1
  have hμ_fin : 63720 * L ^ (4 * C + 3 * A₀) * μ ≤ 63720 * Cμ / L ^ E := by
    have hLE : L ^ (4 * C + 3 * A₀) * L ^ (-(E + 4 * C + 3 * A₀)) = 1 / L ^ E := by
      rw [← Real.rpow_add hLpos, show 4 * C + 3 * A₀ + -(E + 4 * C + 3 * A₀) = -E by ring,
        Real.rpow_neg hLpos.le, one_div]
    calc 63720 * L ^ (4 * C + 3 * A₀) * μ
        ≤ 63720 * L ^ (4 * C + 3 * A₀) * (Cμ * L ^ (-(E + 4 * C + 3 * A₀))) := by gcongr
      _ = 63720 * Cμ * (L ^ (4 * C + 3 * A₀) * L ^ (-(E + 4 * C + 3 * A₀))) := by ring
      _ = 63720 * Cμ / L ^ E := by rw [hLE]; ring
  have hP := le_trans hre h8
  calc 2 * (L ^ C * L ^ C) ^ 2 * (κ_J * ∑ α ∈ Finset.range H, ∑ u ∈ S_fiber α,
          w α u * ∑ u' ∈ S_fiber α, ‖K_T u u'‖)
      ≤ 2 * (L ^ C * L ^ C) ^ 2 * (((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (180 * (1 + 176 * L ^ (3 * A₀)) * (NB / (G : ℝ) ^ 3) +
            κ_J * (32 * (D : ℝ) * (Y : ℝ) ^ 2) * (1 + 176 * L ^ (3 * A₀)) / V * 18 * NB *
              C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀))) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
    _ = ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (2 * (L ^ C * L ^ C) ^ 2 *
            (180 * (1 + 176 * L ^ (3 * A₀)) * (NB / (G : ℝ) ^ 3) +
              κ_J * (32 * (D : ℝ) * (Y : ℝ) ^ 2) * (1 + 176 * L ^ (3 * A₀)) / V * 18 * NB *
                C_F * (32 * (D : ℝ) * (Y : ℝ) ^ 2) ^ 5 * (H : ℝ) ^ (-c₀))) := by ring
    _ ≤ ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) *
          (63720 * L ^ (4 * C + 3 * A₀) * μ + 1 / L ^ E) :=
        mul_le_mul_of_nonneg_left h9 hABpos.le
    _ ≤ ((D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ)) * (63720 * Cμ / L ^ E + 1 / L ^ E) :=
        mul_le_mul_of_nonneg_left (add_le_add hμ_fin le_rfl) hABpos.le
    _ = (63720 * Cμ + 1) * (D : ℝ) * (Y : ℝ) * (M : ℝ) * (N₀ : ℝ) / L ^ E := by ring

end ExtCore

/-! ### Section 4: Family-level `ExtCond`, `ExtRowsAt`, `extRows_at` -/

/-- Conditions on an extra test `ext c ρ` for Lemma 5.4_w: 1-periodicity, measure bound
`≤ Cμ L^(-(E + 4C + 3A₀))` on `[0,1]`, and switching set `Z ⊂ [0,1)` of size `≤ CZ L^K' D Y`. -/
def ExtCond (N k : ℕ) (lam : ℕ → ℝ) (ι A₀ C E : ℝ) (Y D : ℕ) (K' Cμ CZ : ℝ)
    (ext : ℕ → ℝ → Prop) : Prop :=
  let L := Real.log (N : ℝ)
  let J := ⌊L ^ ι⌋₊
  ∀ c : ℕ, 1 ≤ c → c ≤ 8 * D * Y → IsProdCard N k lam (J + 1) c →
    (∀ ρ : ℝ, ∀ m : ℤ, ext c (ρ + m) ↔ ext c ρ) ∧
    volume.real (Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ ext c ρ}) ≤
      Cμ * L ^ (-(E + 4 * C + 3 * A₀)) ∧
    ∃ Z : Finset ℝ, (Z.card : ℝ) ≤ CZ * L ^ K' * (D : ℝ) * (Y : ℝ) ∧
      (∀ z ∈ Z, 0 ≤ z ∧ z < 1) ∧
      ∀ ρ ρ' : ℝ, ρ ≤ ρ' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (ρ ≤ z + m ∧ z + m ≤ ρ')) →
        (ext c ρ ↔ ext c ρ')

/-- The bad-row bound for the extra test `ext c (r2Fib N g v)`. -/
def ExtRowsAt (θ₂ ι A₀ : ℝ) (k : ℕ) (C E : ℝ) (η ψ : ℝ → ℝ) (B₀ K' Cμ CZ : ℝ) : Prop :=
  by
    classical
    exact
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ lam : ℕ → ℝ, Family N k lam B₀ θ₂ →
        ∀ M₁ M₂ Y D : ℕ,
          (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
          1 ≤ Y → (N : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) → (AY N k lam Y).Nonempty →
          1 ≤ D → D ≤ (4 * Y) ^ (2 * ⌊Real.log (N : ℝ) ^ ι⌋₊) →
        ∀ ext : ℕ → ℝ → Prop, ExtCond N k lam ι A₀ C E Y D K' Cμ CZ ext →
          2 * (Real.log (N : ℝ) ^ C * Real.log (N : ℝ) ^ C) ^ 2 *
              (kappaJ N k lam ⌊Real.log (N : ℝ) ^ ι⌋₊ * ∑ g ∈ Finset.range N,
                ∑ u ∈ SFiber N k lam ⌊Real.log (N : ℝ) ^ ι⌋₊ M₁ M₂ Y D g,
                  (if ¬ ext u.2 (r2Fib N g u.1) then (1 : ℝ) else 0) *
                  ∑ u' ∈ SFiber N k lam ⌊Real.log (N : ℝ) ^ ι⌋₊ M₁ M₂ Y D g,
                    ‖KTw N k lam η ψ A₀ ⌊Real.log (N : ℝ) ^ ι⌋₊ Y D TW.one u u'‖) ≤
            (63720 * Cμ + 1) * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) / Real.log (N : ℝ) ^ E

set_option maxHeartbeats 2000000 in
theorem extRows_at (hFib : FiberEquiStmt) (θ₂ ι ϱ : ℝ) (hθ₂ : 0 < θ₂) (hθ₂h : θ₂ < 1 / 2)
    (hι : 0 < ι) (hsum : θ₂ + ι < ϱ) (hϱ : ϱ < 1 - θ₂)
    (A₀ : ℝ) (hA₀ : 0 < A₀) (k : ℕ) (hk : 1 ≤ k) (C E : ℝ) (hC : 0 < C) (hE : 0 < E)
    (η ψ : ℝ → ℝ) (hη : IsBump η) (hψ : IsCutoff ψ) (B₀ : ℝ) (hB₀2 : 2 ≤ B₀)
    (K' Cμ CZ : ℝ) (hK' : 0 ≤ K') (hCμ : 0 ≤ Cμ) (hCZ : 0 ≤ CZ) :
    ExtRowsAt θ₂ ι A₀ k C E η ψ B₀ K' Cμ CZ := by
  classical
  unfold ExtRowsAt
  intro δ hδ0 hδ1
  have hϱ1 : ϱ < 1 := by linarith
  obtain ⟨H₀, hH₀, hcore⟩ := ext_rows_core (ι := ι) (δ := δ) (η := η) (ψ := ψ) hFib hθ₂ hι
    hsum hϱ1 hA₀ hk hC hE hK' hCμ hCZ hη.2.2 hψ.2.2.1 hψ.2.2.2.2 hδ0 hδ1
  refine ⟨H₀, hH₀, ?_⟩
  intro N hN lam hF
  have hN3 : 3 ≤ N := by omega
  have hB0 : 0 < B₀ := by linarith
  obtain ⟨h20, hθL, hc⟩ := hcore N hN
  obtain ⟨hMH, hK⟩ := MH_of_family hF hB₀2 hθ₂h hN3 hk h20 hθL
  have key := hc (LamExt k lam) (Finset.range k) (lam 1) _ hMH hK
  have hP : ∀ (j : ℕ) (hj : j < k) (p : ℕ),
      (p.Prime ∧ ¬ p ∣ N ∧ Real.exp (LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * LamExt k lam j)) ↔ p ∈ markSet N k lam ⟨j, hj⟩ := by
    intro j hj p
    apply inInt_iff_mark hj _ (by omega)
    have h1 := hMH.le_K (Finset.mem_range.2 hj)
    rw [LamExt_lt hj] at h1
    exact h1.trans hMH.KL
  have hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSet N k lam i) (markSet N k lam j) :=
    fun i j hij => markSet_disjoint hF hB0 hN3 hij
  have hA' := fun a => (inA_iff_old hdisj hP a).symm
  have hV := (Vmass_eq hP).symm
  have hPC := fun m c => (prodCard_iff (N := N) (k := k) (lam := lam)
    (fun j => (Finset.Icc 1 N).filter (fun p : ℕ =>
      p.Prime ∧ ¬ p ∣ N ∧ Real.exp (LamExt k lam j) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * LamExt k lam j)))
    (fun j hj => by
      ext p
      rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨-, hp⟩; exact (hP j hj p).1 hp
      · intro hp; exact ⟨(mem_markSet.1 hp).1, (hP j hj p).2 hp⟩) m c).symm
  intro M₁ M₂ Y D hM₁ hM₂ hY1 hNY hAY hD1 hDhi ext hext
  have hAY' : ((Finset.Icc Y (4 * Y)).filter (fun a => ∃ f : ℕ → ℕ, (∀ j ∈ Finset.range k,
        (f j).Prime ∧ ¬ f j ∣ N ∧ Real.exp (LamExt k lam j) < (f j : ℝ) ∧
          (f j : ℝ) ≤ Real.exp (2 * LamExt k lam j)) ∧ a = ∏ j ∈ Finset.range k, f j)).Nonempty := by
    obtain ⟨a, ha⟩ := hAY
    refine ⟨a, ?_⟩
    unfold AY at ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, (hA' a).2 ha.2⟩
  have hext' : ∀ c : ℕ, 1 ≤ c → c ≤ 8 * D * Y →
      (∃ S : ℕ → Finset ℕ, (∀ j ∈ Finset.range k,
        S j ∈ ((Finset.Icc 1 N).filter (fun p : ℕ =>
          p.Prime ∧ ¬ p ∣ N ∧ Real.exp (LamExt k lam j) < (p : ℝ) ∧
            (p : ℝ) ≤ Real.exp (2 * LamExt k lam j))).powersetCard
          (⌊Real.log (N : ℝ) ^ ι⌋₊ + 1)) ∧ c = ∏ j ∈ Finset.range k, ∏ p ∈ S j, p) →
      (∀ ρ : ℝ, ∀ m : ℤ, ext c (ρ + m) ↔ ext c ρ) ∧
      volume.real (Set.Icc (0 : ℝ) 1 ∩ {ρ | ¬ ext c ρ}) ≤
        Cμ * Real.log (N : ℝ) ^ (-(E + 4 * C + 3 * A₀)) ∧
      ∃ Z : Finset ℝ, (Z.card : ℝ) ≤ CZ * Real.log (N : ℝ) ^ K' * (D : ℝ) * (Y : ℝ) ∧
        (∀ z ∈ Z, 0 ≤ z ∧ z < 1) ∧
        ∀ ρ ρ' : ℝ, ρ ≤ ρ' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (ρ ≤ z + m ∧ z + m ≤ ρ')) →
          (ext c ρ ↔ ext c ρ') := by
    intro c hc1 hc8 hcP
    exact hext c hc1 hc8 ((hPC _ c).mp hcP)
  let w : ℕ → (ℕ × ℕ) × ℕ → ℝ := fun g u => if ¬ ext u.2 (r2Fib N g u.1) then 1 else 0
  have hw1 : ∀ g u, w g u ≤ 1 := fun g u => by dsimp only [w]; split_ifs <;> norm_num
  have hwsupp : ∀ g u, w g u ≠ 0 → ¬ ext u.2 (r2Fib N g u.1) := fun g u h => by
    dsimp only [w] at h; by_contra hc; simp [hc] at h
  have key2 := key M₁ M₂ Y D hM₁ hM₂ hY1 hNY hAY' hD1 hDhi ext hext' w hw1 hwsupp
  dsimp only at key2
  simp only [hA', hV, hPC] at key2
  simp only [KTw_one]
  unfold SFiber kappaJ IsProdCard InFiber Hmin majorArcs
  have hAYeq : AY N k lam Y = (Finset.Icc Y (4 * Y)).filter (fun x => InA N k lam x) := by
    unfold AY; exact Finset.filter_congr (fun _ _ => Iff.rfl)
  convert key2 using 30
  all_goals first | exact hAYeq | exact hAYeq.symm | congr!

end KcSec10.W
