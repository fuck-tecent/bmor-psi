import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIExactIntegralAux

/-!
# 2D Periodic Block Tiling and Arithmetic Fiber Helpers

Provides:
1. 2D periodic lattice-sum vs Lebesgue-integral comparison via `P × P` block tiling
   (`abs_periodic_sum_sub_integral_le`, `card_tiles_cross_line_le`, `card_tiles_cross_circle_le`).
2. Arithmetic helpers: `oddSqfUpTo`, `abs_psiMod_div_totient_le_one`,
   `detIm_eq_zero_iff_eq_of_primaryPrimitive`, `odd_dvd_qOdd_iff_dvd_detIm`,
   `sum_inv_detIm_div_totient_le`, `mod8_primary_im_count`, and
   `card_zBox_norm_evenOdd_eq_two_mul_rho`.
-/

open scoped BigOperators Classical
open MeasureTheory

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

section PeriodicBlockTiling

def tileBox (P : ℕ) (a b : ℤ) : Set (ℝ × ℝ) :=
  Set.Ico ((a : ℝ) * (P : ℝ)) (((a + 1 : ℤ) : ℝ) * (P : ℝ)) ×ˢ
  Set.Ico ((b : ℝ) * (P : ℝ)) (((b + 1 : ℤ) : ℝ) * (P : ℝ))

def tileBoxClosed (P : ℕ) (a b : ℤ) : Set (ℝ × ℝ) :=
  Set.Icc ((a : ℝ) * (P : ℝ)) (((a + 1 : ℤ) : ℝ) * (P : ℝ)) ×ˢ
  Set.Icc ((b : ℝ) * (P : ℝ)) (((b + 1 : ℤ) : ℝ) * (P : ℝ))

def tileCrossesSet (P : ℕ) (S : Set (ℝ × ℝ)) (a b : ℤ) : Prop :=
  (∃ z ∈ tileBox P a b, z ∈ S) ∧ (∃ z ∈ tileBox P a b, z ∉ S)

def tileCrossesLine (P : ℕ) (α β γ : ℝ) (a b : ℤ) : Prop :=
  (∃ z ∈ tileBoxClosed P a b, α * z.1 + β * z.2 ≤ γ) ∧
  (∃ z ∈ tileBoxClosed P a b, γ ≤ α * z.1 + β * z.2)

def tileCrossesCircle (P : ℕ) (r2 : ℝ) (a b : ℤ) : Prop :=
  (∃ z ∈ tileBoxClosed P a b, z.1 ^ 2 + z.2 ^ 2 ≤ r2) ∧
  (∃ z ∈ tileBoxClosed P a b, r2 ≤ z.1 ^ 2 + z.2 ^ 2)

lemma tileBox_subset_closed (P : ℕ) (a b : ℤ) : tileBox P a b ⊆ tileBoxClosed P a b :=
  Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self

lemma measurableSet_tileBox (P : ℕ) (a b : ℤ) : MeasurableSet (tileBox P a b) :=
  measurableSet_Ico.prod measurableSet_Ico

lemma volume_tileBox {P : ℕ} (a b : ℤ) : volume (tileBox P a b) = ENNReal.ofReal ((P : ℝ) ^ 2) := by
  unfold tileBox; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  have h1 : (((a + 1 : ℤ) : ℝ) * (P : ℝ) - (a : ℝ) * (P : ℝ)) = (P : ℝ) := by push_cast; ring
  have h2 : (((b + 1 : ℤ) : ℝ) * (P : ℝ) - (b : ℝ) * (P : ℝ)) = (P : ℝ) := by push_cast; ring
  rw [h1, h2, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), sq]

lemma tileBox_pairwiseDisjoint (P : ℕ) (hP : 1 ≤ P) :
    Set.PairwiseDisjoint (Set.univ : Set (ℤ × ℤ)) (fun ab => tileBox P ab.1 ab.2) := by
  intro ab₁ _ ab₂ _ hne
  rw [Function.onFun, Set.disjoint_left]; intro z hz1 hz2
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hlt : ∀ u v : ℤ, (u : ℝ) * (P : ℝ) < ((v + 1 : ℤ) : ℝ) * (P : ℝ) → u ≤ v := fun u v h => by
    have : u < v + 1 := by exact_mod_cast (lt_of_mul_lt_mul_right h hP_pos.le)
    omega
  exact hne (Prod.ext
    (le_antisymm (hlt _ _ (lt_of_le_of_lt hz1.1.1 hz2.1.2)) (hlt _ _ (lt_of_le_of_lt hz2.1.1 hz1.1.2)))
    (le_antisymm (hlt _ _ (lt_of_le_of_lt hz1.2.1 hz2.2.2)) (hlt _ _ (lt_of_le_of_lt hz2.2.1 hz1.2.2))))

/-- At most `3 * (2 * N + 1)` tiles in `[-N, N]^2` cross any line `α * x + β * y = γ` with `(α, β) ≠ (0, 0)`. -/
lemma card_tiles_cross_line_le {P N : ℕ} (hP : 1 ≤ P) {α β γ : ℝ} (hαβ : α ≠ 0 ∨ β ≠ 0) :
    let G := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
    (G.filter (fun ab => tileCrossesLine P α β γ ab.1 ab.2)).card ≤ 3 * (2 * N + 1) := by
  dsimp only
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hcardI : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
  have hfixed_b : ∀ (A B C : ℝ), |B| ≤ |A| → A ≠ 0 → ∀ b : ℤ,
      ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun a => tileCrossesLine P A B C a b)).card ≤ 3 := by
    intro A B C hBA hA b
    set S := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun a => tileCrossesLine P A B C a b)
    by_cases hne : S.Nonempty
    · set m := S.min' hne
      have hm_cr : tileCrossesLine P A B C m b := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
      have hsub : S ⊆ Finset.Ico m (m + 3) := by
        intro a ha
        have ha_cr : tileCrossesLine P A B C a b := (Finset.mem_filter.mp ha).2
        refine Finset.mem_Ico.mpr ⟨Finset.min'_le S a ha, ?_⟩
        by_contra hge; push Not at hge
        have hgap : (2 : ℝ) * (P : ℝ) ≤ ((a : ℝ) - ((m + 1 : ℤ) : ℝ)) * (P : ℝ) := by
          have hR : ((m + 3 : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hge
          push_cast at hR ⊢; nlinarith
        rcases lt_or_gt_of_ne hA with hAneg | hApos
        · rcases hm_cr.1 with ⟨z₁, hz₁, hle⟩; rcases ha_cr.2 with ⟨z₂, hz₂, hge2⟩
          have hy_diff : |z₂.2 - z₁.2| ≤ (P : ℝ) := by
            rw [abs_le]; have := hz₁.2.1; have := hz₁.2.2; have := hz₂.2.1; have := hz₂.2.2
            push_cast at *; constructor <;> linarith
          have hBterm : B * (z₂.2 - z₁.2) ≤ (-A) * (P : ℝ) :=
            (le_abs_self _).trans ((abs_mul _ _).le.trans ((mul_le_mul hBA hy_diff (abs_nonneg _) (abs_nonneg _)).trans_eq (by rw [abs_of_neg hAneg])))
          nlinarith [hz₁.1.2, hz₂.1.1]
        · rcases hm_cr.2 with ⟨z₁, hz₁, hge1⟩; rcases ha_cr.1 with ⟨z₂, hz₂, hle2⟩
          have hy_diff : |z₁.2 - z₂.2| ≤ (P : ℝ) := by
            rw [abs_le]; have := hz₁.2.1; have := hz₁.2.2; have := hz₂.2.1; have := hz₂.2.2
            push_cast at *; constructor <;> linarith
          have hBterm : B * (z₁.2 - z₂.2) ≤ A * (P : ℝ) :=
            (le_abs_self _).trans ((abs_mul _ _).le.trans ((mul_le_mul hBA hy_diff (abs_nonneg _) (abs_nonneg _)).trans_eq (by rw [abs_of_pos hApos])))
          nlinarith [hz₁.1.2, hz₂.1.1]
      calc S.card ≤ (Finset.Ico m (m + 3)).card := Finset.card_le_card hsub
        _ = 3 := by rw [Int.card_Ico]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  by_cases hBA : |β| ≤ |α|
  · have hα_ne : α ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hBA
      have hβ0 : β = 0 := abs_eq_zero.mp (le_antisymm hBA (abs_nonneg _))
      rcases hαβ with h | h <;> exact h (by assumption)
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    calc _ = ∑ b ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun a => tileCrossesLine P α β γ a b)).card :=
              Finset.sum_congr rfl fun b _ => (Finset.card_filter _ _).symm
      _ ≤ ∑ _b ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), 3 := Finset.sum_le_sum fun b _ => hfixed_b α β γ hBA hα_ne b
      _ = 3 * (2 * N + 1) := by rw [Finset.sum_const, hcardI, smul_eq_mul, mul_comm]
  · have hβ_ne : β ≠ 0 := by
      intro h0; have hAB : |α| ≤ |β| := by linarith
      rw [h0, abs_zero] at hAB
      have hα0 : α = 0 := abs_eq_zero.mp (le_antisymm hAB (abs_nonneg _))
      rcases hαβ with h | h <;> exact h (by assumption)
    have hsym : ∀ a b : ℤ, tileCrossesLine P α β γ a b ↔ tileCrossesLine P β α γ b a := fun a b => by
      unfold tileCrossesLine tileBoxClosed
      constructor <;> rintro ⟨⟨z₁, hz₁, h1⟩, ⟨z₂, hz₂, h2⟩⟩ <;>
        exact ⟨⟨(z₁.2, z₁.1), ⟨hz₁.2, hz₁.1⟩, by linarith⟩, ⟨(z₂.2, z₂.1), ⟨hz₂.2, hz₂.1⟩, by linarith⟩⟩
    rw [Finset.card_filter, Finset.sum_product]
    calc _ = ∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun b => tileCrossesLine P β α γ b a)).card :=
              Finset.sum_congr rfl fun a _ => by
                rw [Finset.card_filter]; exact Finset.sum_congr rfl fun b _ => by simp only [hsym a b]
      _ ≤ ∑ _a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), 3 := Finset.sum_le_sum fun a _ => hfixed_b β α γ (by linarith) hβ_ne a
      _ = 3 * (2 * N + 1) := by rw [Finset.sum_const, hcardI, smul_eq_mul, mul_comm]

/-- At most `8 * (2 * N + 1)` tiles in `[-N, N]^2` cross any circle `x^2 + y^2 = r2`. -/
lemma card_tiles_cross_circle_le {P N : ℕ} (hP : 1 ≤ P) (r2 : ℝ) :
    let G := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
    (G.filter (fun ab => tileCrossesCircle P r2 ab.1 ab.2)).card ≤ 8 * (2 * N + 1) := by
  dsimp only
  set I := Finset.Icc (-(N : ℤ)) (N : ℤ)
  set C := (I ×ˢ I).filter (fun ab => tileCrossesCircle P r2 ab.1 ab.2)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hQ1_diag : ∀ c : ℤ, (C.filter (fun ab => 0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ ab.1 - ab.2 = c)).card ≤ 2 := by
    intro c
    set D := C.filter (fun ab => 0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ ab.1 - ab.2 = c)
    set As := D.image Prod.fst
    have hcard_eq : D.card = As.card := (Finset.card_image_of_injOn fun x hx y hy hxy =>
      Prod.ext hxy (by have := (Finset.mem_filter.mp hx).2.2.2; have := (Finset.mem_filter.mp hy).2.2.2; omega)).symm
    rw [hcard_eq]
    by_cases hne : As.Nonempty
    · set m := As.min' hne
      rcases Finset.mem_image.mp (Finset.min'_mem As hne) with ⟨⟨m1, m2⟩, hmD, hm_eq⟩
      dsimp only at hm_eq
      have hm_cr : tileCrossesCircle P r2 m1 m2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hmD).1).2
      have hm_cond := (Finset.mem_filter.mp hmD).2
      have hsub : As ⊆ Finset.Ico m1 (m1 + 2) := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨⟨a1, a2⟩, haD, ha_eq⟩
        dsimp only at ha_eq; subst ha_eq
        have ha_cr : tileCrossesCircle P r2 a1 a2 := (Finset.mem_filter.mp (Finset.mem_filter.mp haD).1).2
        have ha_cond := (Finset.mem_filter.mp haD).2
        refine Finset.mem_Ico.mpr ⟨hm_eq ▸ Finset.min'_le As a1 ha, ?_⟩
        by_contra hge; push Not at hge
        have hstep_a : ((m1 + 1 : ℤ) : ℝ) < (a1 : ℝ) := by exact_mod_cast (by omega : m1 + 1 < a1)
        have hstep_b : ((m2 + 1 : ℤ) : ℝ) < (a2 : ℝ) := by exact_mod_cast (by omega : m2 + 1 < a2)
        have hm1_nn : (0 : ℝ) ≤ (m1 : ℝ) := by exact_mod_cast hm_cond.1
        have hm2_nn : (0 : ℝ) ≤ (m2 : ℝ) := by exact_mod_cast hm_cond.2.1
        have ha1_nn : (0 : ℝ) ≤ (a1 : ℝ) := by exact_mod_cast ha_cond.1
        have ha2_nn : (0 : ℝ) ≤ (a2 : ℝ) := by exact_mod_cast ha_cond.2.1
        rcases hm_cr.2 with ⟨z₁, hz₁, hge_r⟩; rcases ha_cr.1 with ⟨z₂, hz₂, hle_r⟩
        have h1 : z₁.1 ^ 2 + z₁.2 ^ 2 ≤ (((m1 + 1 : ℤ) : ℝ) * (P : ℝ)) ^ 2 + (((m2 + 1 : ℤ) : ℝ) * (P : ℝ)) ^ 2 := by
          have hnn1 : 0 ≤ z₁.1 := le_trans (by positivity) hz₁.1.1
          have hnn2 : 0 ≤ z₁.2 := le_trans (by positivity) hz₁.2.1
          nlinarith [hz₁.1.2, hz₁.2.2]
        have h2 : ((a1 : ℝ) * (P : ℝ)) ^ 2 + ((a2 : ℝ) * (P : ℝ)) ^ 2 ≤ z₂.1 ^ 2 + z₂.2 ^ 2 := by
          have ha1p : 0 ≤ (a1 : ℝ) * (P : ℝ) := by positivity
          have ha2p : 0 ≤ (a2 : ℝ) * (P : ℝ) := by positivity
          nlinarith [hz₂.1.1, hz₂.2.1]
        have hm1p : (0 : ℝ) ≤ ((m1 + 1 : ℤ) : ℝ) * (P : ℝ) := by push_cast; nlinarith
        have hm2p : (0 : ℝ) ≤ ((m2 + 1 : ℤ) : ℝ) * (P : ℝ) := by push_cast; nlinarith
        have h1' : ((m1 + 1 : ℤ) : ℝ) * (P : ℝ) < (a1 : ℝ) * (P : ℝ) := mul_lt_mul_of_pos_right hstep_a hP_pos
        have h2' : ((m2 + 1 : ℤ) : ℝ) * (P : ℝ) < (a2 : ℝ) * (P : ℝ) := mul_lt_mul_of_pos_right hstep_b hP_pos
        have hsq1 : (((m1 + 1 : ℤ) : ℝ) * (P : ℝ)) ^ 2 < ((a1 : ℝ) * (P : ℝ)) ^ 2 := by nlinarith
        have hsq2 : (((m2 + 1 : ℤ) : ℝ) * (P : ℝ)) ^ 2 < ((a2 : ℝ) * (P : ℝ)) ^ 2 := by nlinarith
        linarith
      calc As.card ≤ (Finset.Ico m1 (m1 + 2)).card := Finset.card_le_card hsub
        _ = 2 := by rw [Int.card_Ico]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  have hQ1 : (C.filter (fun ab => 0 ≤ ab.1 ∧ 0 ≤ ab.2)).card ≤ 2 * (2 * N + 1) := by
    have hsub : C.filter (fun ab => 0 ≤ ab.1 ∧ 0 ≤ ab.2) ⊆
        I.biUnion (fun c => C.filter (fun ab => 0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ ab.1 - ab.2 = c)) := fun ab hab => by
      rcases Finset.mem_filter.mp hab with ⟨hC, ha0, hb0⟩
      have hG := Finset.mem_product.mp (Finset.mem_filter.mp hC).1
      have haI := Finset.mem_Icc.mp hG.1; have hbI := Finset.mem_Icc.mp hG.2
      exact Finset.mem_biUnion.mpr ⟨ab.1 - ab.2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_filter.mpr ⟨hC, ha0, hb0, rfl⟩⟩
    calc _ ≤ ∑ c ∈ I, (C.filter (fun ab => 0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ ab.1 - ab.2 = c)).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ I, 2 := Finset.sum_le_sum fun c _ => hQ1_diag c
      _ = 2 * (2 * N + 1) := by rw [Finset.sum_const, show I.card = 2 * N + 1 by rw [Int.card_Icc]; omega, smul_eq_mul, mul_comm]
  have hrefl_x : ∀ a b : ℤ, tileCrossesCircle P r2 a b → tileCrossesCircle P r2 (-a - 1) b := by
    intro a b ⟨⟨z₁, hz₁, h1⟩, ⟨z₂, hz₂, h2⟩⟩
    refine ⟨⟨(-z₁.1, z₁.2), ⟨⟨?_, ?_⟩, hz₁.2⟩, by nlinarith⟩, ⟨(-z₂.1, z₂.2), ⟨⟨?_, ?_⟩, hz₂.2⟩, by nlinarith⟩⟩ <;>
      (have := hz₁.1.1; have := hz₁.1.2; have := hz₂.1.1; have := hz₂.1.2; push_cast at *; linarith)
  have hrefl_y : ∀ a b : ℤ, tileCrossesCircle P r2 a b → tileCrossesCircle P r2 a (-b - 1) := by
    intro a b ⟨⟨z₁, hz₁, h1⟩, ⟨z₂, hz₂, h2⟩⟩
    refine ⟨⟨(z₁.1, -z₁.2), ⟨hz₁.1, ⟨?_, ?_⟩⟩, by nlinarith⟩, ⟨(z₂.1, -z₂.2), ⟨hz₂.1, ⟨?_, ?_⟩⟩, by nlinarith⟩⟩ <;>
      (have := hz₁.2.1; have := hz₁.2.2; have := hz₂.2.1; have := hz₂.2.2; push_cast at *; linarith)
  have hQ_bound : ∀ (sx sy : Bool),
      (C.filter (fun ab => (if sx then 0 ≤ ab.1 else ab.1 < 0) ∧ (if sy then 0 ≤ ab.2 else ab.2 < 0))).card ≤
      2 * (2 * N + 1) := by
    intro sx sy
    let f : ℤ × ℤ → ℤ × ℤ := fun ab => (if sx then ab.1 else -ab.1 - 1, if sy then ab.2 else -ab.2 - 1)
    refine le_trans (Finset.card_le_card_of_injOn f ?_ ?_) hQ1
    · intro ab hab
      rcases Finset.mem_filter.mp hab with ⟨hC, ha, hb⟩
      rcases Finset.mem_filter.mp hC with ⟨hG, hcr⟩
      rcases Finset.mem_product.mp hG with ⟨haI, hbI⟩
      rw [Finset.mem_Icc] at haI hbI
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, ?_⟩, ?_, ?_⟩
      · cases sx <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at ha ⊢ <;> omega
      · cases sy <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;> omega
      · cases sx <;> cases sy <;> dsimp only [f]
        · exact hrefl_y _ _ (hrefl_x _ _ hcr)
        · exact hrefl_x _ _ hcr
        · exact hrefl_y _ _ hcr
        · exact hcr
      · cases sx <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at ha ⊢ <;> omega
      · cases sy <;> simp only [f, Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;> omega
    · intro x _ y _ hxy; simp only [f, Prod.mk.injEq] at hxy
      cases sx <;> cases sy <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxy <;> exact Prod.ext (by omega) (by omega)
  set Q1 := C.filter (fun ab => (if true then 0 ≤ ab.1 else ab.1 < 0) ∧ (if true then 0 ≤ ab.2 else ab.2 < 0))
  set Q2 := C.filter (fun ab => (if false then 0 ≤ ab.1 else ab.1 < 0) ∧ (if true then 0 ≤ ab.2 else ab.2 < 0))
  set Q3 := C.filter (fun ab => (if false then 0 ≤ ab.1 else ab.1 < 0) ∧ (if false then 0 ≤ ab.2 else ab.2 < 0))
  set Q4 := C.filter (fun ab => (if true then 0 ≤ ab.1 else ab.1 < 0) ∧ (if false then 0 ≤ ab.2 else ab.2 < 0))
  have hunion : C ⊆ Q1 ∪ Q2 ∪ Q3 ∪ Q4 := fun ab hab => by
    by_cases ha : 0 ≤ ab.1 <;> by_cases hb : 0 ≤ ab.2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hab, by simp [ha], by simp [hb]⟩)))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hab, by simp [ha], by simp [show ab.2 < 0 by omega]⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hab, by simp [show ab.1 < 0 by omega], by simp [hb]⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hab, by simp [show ab.1 < 0 by omega], by simp [show ab.2 < 0 by omega]⟩))
  have h0 := Finset.card_le_card hunion
  have h1 := Finset.card_union_le (Q1 ∪ Q2 ∪ Q3) Q4
  have h2 := Finset.card_union_le (Q1 ∪ Q2) Q3
  have h3 := Finset.card_union_le Q1 Q2
  have b1 : Q1.card ≤ 2 * (2 * N + 1) := hQ_bound true true
  have b2 : Q2.card ≤ 2 * (2 * N + 1) := hQ_bound false true
  have b3 : Q3.card ≤ 2 * (2 * N + 1) := hQ_bound false false
  have b4 : Q4.card ≤ 2 * (2 * N + 1) := hQ_bound true false
  omega

/-- General 2D periodic lattice-sum vs Lebesgue-integral comparison via `P × P` block tiling. -/
theorem abs_periodic_sum_sub_integral_le {P N : ℕ} (hP : 1 ≤ P)
    (A : ℤ × ℤ → ℝ) (B_A : ℝ) (hBA : 0 ≤ B_A)
    (hper : ∀ x y dx dy : ℤ, A (x + dx * (P : ℤ), y + dy * (P : ℤ)) = A (x, y))
    (hbound : ∀ x y : ℤ, |A (x, y)| ≤ B_A)
    (S : Set (ℝ × ℝ)) (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ Set.Ico (-((N : ℤ) : ℝ) * (P : ℝ)) ((((N : ℤ) + 1 : ℤ) : ℝ) * (P : ℝ)) ×ˢ
                  Set.Ico (-((N : ℤ) : ℝ) * (P : ℝ)) ((((N : ℤ) + 1 : ℤ) : ℝ) * (P : ℝ)))
    (B_tiles : ℕ)
    (hcross_le : ((Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
      (fun ab => tileCrossesSet P S ab.1 ab.2)).card ≤ B_tiles) :
    let avg : ℝ := (1 / (P : ℝ) ^ 2) * ∑ rx ∈ Finset.range P, ∑ ry ∈ Finset.range P, A ((rx : ℤ), (ry : ℤ))
    let boxInt := Finset.Ico (-(N : ℤ) * (P : ℤ)) (((N : ℤ) + 1) * (P : ℤ))
    |(∑ x ∈ boxInt, ∑ y ∈ boxInt, if ((x : ℝ), (y : ℝ)) ∈ S then A (x, y) else 0) -
      avg * (volume S).toReal| ≤
    2 * B_A * (P : ℝ) ^ 2 * (B_tiles : ℝ) := by
  dsimp only
  set G := Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)
  set boxInt := Finset.Ico (-(N : ℤ) * (P : ℤ)) (((N : ℤ) + 1) * (P : ℤ))
  set avg : ℝ := (1 / (P : ℝ) ^ 2) * ∑ rx ∈ Finset.range P, ∑ ry ∈ Finset.range P, A ((rx : ℤ), (ry : ℤ))
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have havg_le : |avg| ≤ B_A := by
    dsimp only [avg]; rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ (1 / (P : ℝ) ^ 2) * ∑ rx ∈ Finset.range P, ∑ ry ∈ Finset.range P, |A ((rx : ℤ), (ry : ℤ))| :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) (by positivity)
      _ ≤ (1 / (P : ℝ) ^ 2) * ∑ _rx ∈ Finset.range P, ∑ _ry ∈ Finset.range P, B_A :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hbound _ _) (by positivity)
      _ = B_A := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hP_pos.ne']
  have h1d : ∀ f : ℤ → ℝ, (∑ x ∈ boxInt, f x) =
      ∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ rx ∈ Finset.range P, f (a * (P : ℤ) + (rx : ℤ)) := by
    intro f
    have hPz : (0 : ℤ) < (P : ℤ) := by exact_mod_cast (by omega : 0 < P)
    have hdisj : Set.PairwiseDisjoint (Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ)
        (fun a => (Finset.range P).image (fun rx : ℕ => a * (P : ℤ) + (rx : ℤ))) := by
      intro a₁ _ a₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨r1, hr1, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨r2, hr2, heq⟩
      have := Finset.mem_range.mp hr1; have := Finset.mem_range.mp hr2
      exact hne (by nlinarith)
    have hbi : (Finset.Icc (-(N : ℤ)) (N : ℤ)).biUnion
        (fun a => (Finset.range P).image (fun rx : ℕ => a * (P : ℤ) + (rx : ℤ))) = boxInt := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_range, boxInt, Finset.mem_Ico]
      constructor
      · rintro ⟨a, ⟨ha1, ha2⟩, r, hr, rfl⟩; constructor <;> nlinarith
      · rintro ⟨hx1, hx2⟩
        refine ⟨x / (P : ℤ), ⟨(Int.le_ediv_iff_mul_le hPz).mpr (by linarith), ?_⟩, (x % (P : ℤ)).toNat, ?_, ?_⟩
        · have := (Int.ediv_lt_iff_lt_mul hPz).mpr (by linarith : x < ((N : ℤ) + 1) * (P : ℤ)); omega
        · have := Int.emod_nonneg x hPz.ne'; have := Int.emod_lt_of_pos x hPz; omega
        · rw [Int.toNat_of_nonneg (Int.emod_nonneg x hPz.ne'), mul_comm, Int.mul_ediv_add_emod]
    rw [← hbi, Finset.sum_biUnion hdisj]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_image (fun _ _ _ _ h => by omega)
  have hsum_tile : (∑ x ∈ boxInt, ∑ y ∈ boxInt, if ((x : ℝ), (y : ℝ)) ∈ S then A (x, y) else 0) =
      ∑ ab ∈ G, ∑ rx ∈ Finset.range P, ∑ ry ∈ Finset.range P,
        if (((ab.1 * (P : ℤ) + (rx : ℤ) : ℤ) : ℝ), ((ab.2 * (P : ℤ) + (ry : ℤ) : ℤ) : ℝ)) ∈ S then
          A (ab.1 * (P : ℤ) + (rx : ℤ), ab.2 * (P : ℤ) + (ry : ℤ)) else 0 := by
    rw [h1d]; dsimp only [G]; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc (∑ rx ∈ Finset.range P, ∑ y ∈ boxInt,
            if (((a * (P : ℤ) + (rx : ℤ) : ℤ) : ℝ), (y : ℝ)) ∈ S then A (a * (P : ℤ) + (rx : ℤ), y) else 0)
        = ∑ rx ∈ Finset.range P, ∑ b ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ ry ∈ Finset.range P,
            if (((a * (P : ℤ) + (rx : ℤ) : ℤ) : ℝ), ((b * (P : ℤ) + (ry : ℤ) : ℤ) : ℝ)) ∈ S then
              A (a * (P : ℤ) + (rx : ℤ), b * (P : ℤ) + (ry : ℤ)) else 0 :=
          Finset.sum_congr rfl fun rx _ => h1d _
      _ = _ := Finset.sum_comm
  have hS_union : S = ⋃ ab ∈ G, (S ∩ tileBox P ab.1 ab.2) := by
    ext z; simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hz; have hzb := hS_sub hz
      set a : ℤ := ⌊z.1 / (P : ℝ)⌋; set b : ℤ := ⌊z.2 / (P : ℝ)⌋
      have ha1 : -(N : ℤ) ≤ a := Int.le_floor.mpr ((le_div_iff₀ hP_pos).mpr (by exact_mod_cast hzb.1.1))
      have ha2 : a ≤ (N : ℤ) := by
        have := Int.floor_lt.mpr (show z.1 / (P : ℝ) < (((N : ℤ) + 1 : ℤ) : ℝ) from (div_lt_iff₀ hP_pos).mpr hzb.1.2); omega
      have hb1 : -(N : ℤ) ≤ b := Int.le_floor.mpr ((le_div_iff₀ hP_pos).mpr (by exact_mod_cast hzb.2.1))
      have hb2 : b ≤ (N : ℤ) := by
        have := Int.floor_lt.mpr (show z.2 / (P : ℝ) < (((N : ℤ) + 1 : ℤ) : ℝ) from (div_lt_iff₀ hP_pos).mpr hzb.2.2); omega
      refine ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, ha2⟩, Finset.mem_Icc.mpr ⟨hb1, hb2⟩⟩, hz,
        ⟨⟨(le_div_iff₀ hP_pos).mp (Int.floor_le _), ?_⟩, ⟨(le_div_iff₀ hP_pos).mp (Int.floor_le _), ?_⟩⟩⟩
      · have := (div_lt_iff₀ hP_pos).mp (Int.lt_floor_add_one (z.1 / (P : ℝ))); push_cast; linarith
      · have := (div_lt_iff₀ hP_pos).mp (Int.lt_floor_add_one (z.2 / (P : ℝ))); push_cast; linarith
    · rintro ⟨_, _, hz, _⟩; exact hz
  have hvol_split : (volume S).toReal = ∑ ab ∈ G, (volume (S ∩ tileBox P ab.1 ab.2)).toReal := by
    have hdisj_G : Set.PairwiseDisjoint (G : Set (ℤ × ℤ)) (fun ab => S ∩ tileBox P ab.1 ab.2) := fun ab₁ _ ab₂ _ hne =>
      (tileBox_pairwiseDisjoint P hP (Set.mem_univ _) (Set.mem_univ _) hne).mono Set.inter_subset_right Set.inter_subset_right
    have hfin_G : ∀ ab ∈ G, volume (S ∩ tileBox P ab.1 ab.2) ≠ ⊤ := fun ab _ =>
      ((measure_mono Set.inter_subset_right).trans_lt (by rw [volume_tileBox]; exact ENNReal.ofReal_lt_top)).ne
    conv_lhs => rw [hS_union]
    rw [measure_biUnion_finset hdisj_G (fun ab _ => hS_meas.inter (measurableSet_tileBox P ab.1 ab.2)), ENNReal.toReal_sum hfin_G]
  rw [hsum_tile, hvol_split, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hper_tile : ∀ ab ∈ G,
      |(∑ rx ∈ Finset.range P, ∑ ry ∈ Finset.range P,
          if (((ab.1 * (P : ℤ) + (rx : ℤ) : ℤ) : ℝ), ((ab.2 * (P : ℤ) + (ry : ℤ) : ℤ) : ℝ)) ∈ S then
            A (ab.1 * (P : ℤ) + (rx : ℤ), ab.2 * (P : ℤ) + (ry : ℤ)) else 0) -
        avg * (volume (S ∩ tileBox P ab.1 ab.2)).toReal| ≤
      if tileCrossesSet P S ab.1 ab.2 then 2 * B_A * (P : ℝ) ^ 2 else 0 := by
    intro ab _
    have hpt : ∀ rx ∈ Finset.range P, ∀ ry ∈ Finset.range P,
        ((((ab.1 * (P : ℤ) + (rx : ℤ) : ℤ) : ℝ), ((ab.2 * (P : ℤ) + (ry : ℤ) : ℤ) : ℝ)) ∈ tileBox P ab.1 ab.2) := by
      intro rx hrx ry hry
      have hrx' : (rx : ℝ) < (P : ℝ) := by exact_mod_cast Finset.mem_range.mp hrx
      have hry' : (ry : ℝ) < (P : ℝ) := by exact_mod_cast Finset.mem_range.mp hry
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (push_cast; linarith [Nat.cast_nonneg (α := ℝ) rx, Nat.cast_nonneg (α := ℝ) ry])
    have hper_ab : ∀ rx ry : ℕ, A (ab.1 * (P : ℤ) + (rx : ℤ), ab.2 * (P : ℤ) + (ry : ℤ)) = A ((rx : ℤ), (ry : ℤ)) :=
      fun rx ry => by have := hper (rx : ℤ) (ry : ℤ) ab.1 ab.2; rwa [add_comm (rx : ℤ), add_comm (ry : ℤ)] at this
    by_cases hcr : tileCrossesSet P S ab.1 ab.2
    · rw [ite_eq_left hcr]
      have h1 : |∑ rx ∈ Finset.range P, ∑ ry ∈ Finset.range P,
          if (((ab.1 * (P : ℤ) + (rx : ℤ) : ℤ) : ℝ), ((ab.2 * (P : ℤ) + (ry : ℤ) : ℤ) : ℝ)) ∈ S then
            A (ab.1 * (P : ℤ) + (rx : ℤ), ab.2 * (P : ℤ) + (ry : ℤ)) else 0| ≤ B_A * (P : ℝ) ^ 2 := by
        calc _ ≤ ∑ _rx ∈ Finset.range P, ∑ _ry ∈ Finset.range P, B_A :=
              ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)).trans
                (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs; exact hbound _ _; rw [abs_zero]; exact hBA)
          _ = B_A * (P : ℝ) ^ 2 := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have h2 : |avg * (volume (S ∩ tileBox P ab.1 ab.2)).toReal| ≤ B_A * (P : ℝ) ^ 2 := by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        have hvol_le : (volume (S ∩ tileBox P ab.1 ab.2)).toReal ≤ (P : ℝ) ^ 2 := by
          have hm : volume (S ∩ tileBox P ab.1 ab.2) ≤ ENNReal.ofReal ((P : ℝ) ^ 2) :=
            (measure_mono Set.inter_subset_right).trans_eq (volume_tileBox ab.1 ab.2)
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal (sq_nonneg _))
        exact mul_le_mul havg_le hvol_le ENNReal.toReal_nonneg hBA
      exact (abs_sub _ _).trans (by linarith)
    · rw [ite_eq_right hcr]
      by_cases hex : ∃ z ∈ tileBox P ab.1 ab.2, z ∈ S
      · have hall : ∀ z ∈ tileBox P ab.1 ab.2, z ∈ S := fun z hz => by by_contra hn; exact hcr ⟨hex, ⟨z, hz, hn⟩⟩
        have hsum_all : (∑ rx ∈ Finset.range P, ∑ ry ∈ Finset.range P,
            if (((ab.1 * (P : ℤ) + (rx : ℤ) : ℤ) : ℝ), ((ab.2 * (P : ℤ) + (ry : ℤ) : ℤ) : ℝ)) ∈ S then
              A (ab.1 * (P : ℤ) + (rx : ℤ), ab.2 * (P : ℤ) + (ry : ℤ)) else 0) = avg * (P : ℝ) ^ 2 := by
          rw [Finset.sum_congr rfl fun rx hrx => Finset.sum_congr rfl fun ry hry => by
            rw [ite_eq_left (hall _ (hpt rx hrx ry hry)), hper_ab rx ry]]
          dsimp only [avg]; field_simp [hP_pos.ne']
        rw [hsum_all, Set.inter_eq_right.mpr hall, volume_tileBox, ENNReal.toReal_ofReal (sq_nonneg _), sub_self, abs_zero]
      · push Not at hex
        have hsum0 : (∑ rx ∈ Finset.range P, ∑ ry ∈ Finset.range P,
            if (((ab.1 * (P : ℤ) + (rx : ℤ) : ℤ) : ℝ), ((ab.2 * (P : ℤ) + (ry : ℤ) : ℤ) : ℝ)) ∈ S then
              A (ab.1 * (P : ℤ) + (rx : ℤ), ab.2 * (P : ℤ) + (ry : ℤ)) else 0) = 0 :=
          Finset.sum_eq_zero fun rx hrx => Finset.sum_eq_zero fun ry hry => ite_eq_right (hex _ (hpt rx hrx ry hry))
        have hinter0 : S ∩ tileBox P ab.1 ab.2 = ∅ := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]; rintro ⟨hS, hT⟩; exact hex z hT hS
        rw [hsum0, hinter0, measure_empty, ENNReal.toReal_zero, mul_zero, sub_self, abs_zero]
  calc _ ≤ ∑ ab ∈ G, if tileCrossesSet P S ab.1 ab.2 then 2 * B_A * (P : ℝ) ^ 2 else 0 :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hper_tile)
    _ = ((G.filter (fun ab => tileCrossesSet P S ab.1 ab.2)).card : ℝ) * (2 * B_A * (P : ℝ) ^ 2) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (B_tiles : ℝ) * (2 * B_A * (P : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcross_le) (by positivity)
    _ = 2 * B_A * (P : ℝ) ^ 2 * (B_tiles : ℝ) := by ring

end PeriodicBlockTiling

section ArithmeticHelpers

/-- Odd squarefree integers in `[1, G₀]`. -/
noncomputable def oddSqfUpTo (G₀ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 G₀).filter (fun g => Odd g ∧ Squarefree g)

lemma mem_oddSqfUpTo_iff {G₀ g : ℕ} :
    g ∈ oddSqfUpTo G₀ ↔ 1 ≤ g ∧ g ≤ G₀ ∧ Odd g ∧ Squarefree g := by
  unfold oddSqfUpTo; simp only [Finset.mem_filter, Finset.mem_Icc, and_assoc]

lemma abs_psiMod_le_totient {g : ℕ} (hg : 1 ≤ g) (hsqf : Squarefree g) (w z : GaussianInt) :
    |psiMod g w z| ≤ (Nat.totient g : ℝ) := by
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    by_cases hg1 : g = 1
    · subst hg1; simp [psiMod_one]
    · obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
      set g' := g / p
      have hgg' : g = p * g' := (Nat.mul_div_cancel' hpg).symm
      have hg'_pos : 1 ≤ g' := Nat.div_pos (Nat.le_of_dvd (by omega) hpg) hp.pos
      have hg'_lt : g' < g := by
        calc g' = 1 * g' := (one_mul _).symm
          _ < p * g' := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega)
          _ = g := hgg'.symm
      have hcop : Nat.Coprime p g' := hp.coprime_iff_not_dvd.mpr fun h => hp.not_isUnit (hsqf p (by rw [hgg']; exact mul_dvd_mul_left p h))
      have hsqf' : Squarefree g' := hsqf.squarefree_of_dvd ⟨p, by rw [mul_comm]; exact hgg'⟩
      rw [hgg', psiMod_mul_of_coprime hcop, abs_mul, Nat.totient_mul hcop, Nat.cast_mul]
      have hp_le : |psiMod p w z| ≤ (Nat.totient p : ℝ) := by
        rw [psiMod_prime hp, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        split_ifs
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_one]; linarith
      exact mul_le_mul hp_le (ih g' hg'_lt hg'_pos hsqf') (abs_nonneg _) (Nat.cast_nonneg _)

/-- Universal pointwise bound `|psiMod g w z / φ(g)| ≤ 1` for squarefree `g ≥ 1`. -/
lemma abs_psiMod_div_totient_le_one {g : ℕ} (hg : 1 ≤ g) (hsqf : Squarefree g) (w z : GaussianInt) :
    |psiMod g w z / (Nat.totient g : ℝ)| ≤ 1 := by
  have hphi_pos : (0 : ℝ) < (Nat.totient g : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < g)
  rw [abs_div, abs_of_pos hphi_pos, div_le_one hphi_pos]
  exact abs_psiMod_le_totient hg hsqf w z

/-- For primary primitive `w₁, w₂`, `detIm w₁ w₂ = 0 ↔ w₁ = w₂`. -/
lemma detIm_eq_zero_iff_eq_of_primaryPrimitive {M : ℕ} {w₁ w₂ : GaussianInt}
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M) :
    detIm w₁ w₂ = 0 ↔ w₁ = w₂ := by
  constructor
  · intro hdet
    have h1 := mem_primaryPrimitiveSet_iff.mp hw₁; have h2 := mem_primaryPrimitiveSet_iff.mp hw₂
    have heq : w₁.im * w₂.re = w₁.re * w₂.im := sub_eq_zero.mp hdet
    have hd1 : w₁.re ∣ w₂.re := (Int.isCoprime_iff_gcd_eq_one.mpr h1.2.2.2).dvd_of_dvd_mul_left ⟨w₂.im, by linarith⟩
    have hd2 : w₂.re ∣ w₁.re := (Int.isCoprime_iff_gcd_eq_one.mpr h2.2.2.2).dvd_of_dvd_mul_left ⟨w₁.im, by linarith⟩
    have hre_ne : w₁.re ≠ 0 := by rcases h1.2.2.1 with ⟨hr, _, _⟩; omega
    rcases Int.associated_iff.mp (associated_of_dvd_dvd hd1 hd2) with hre | hre
    · exact Zsqrtd.ext hre (mul_left_cancel₀ hre_ne (by rw [← heq, hre]; ring))
    · have him : w₁.im = -w₂.im := by
        have := mul_left_cancel₀ hre_ne (show w₁.re * w₂.im = w₁.re * (-w₁.im) by rw [← heq, hre]; ring)
        linarith
      rcases h1.2.2.1 with ⟨_, _, hs1⟩; rcases h2.2.2.1 with ⟨_, _, hs2⟩; omega
  · rintro rfl; unfold detIm; ring

/-- For odd `g` and `q = |detIm w₁ w₂|`, `g ∣ q_odd ↔ (g : ℤ) ∣ detIm w₁ w₂`. -/
lemma odd_dvd_qOdd_iff_dvd_detIm {g : ℕ} (hodd : Odd g) {w₁ w₂ : GaussianInt} :
    let q := (detIm w₁ w₂).natAbs
    g ∣ q / 2 ^ (q.factorization 2) ↔ (g : ℤ) ∣ detIm w₁ w₂ := by
  dsimp only
  set q := (detIm w₁ w₂).natAbs; set e := q.factorization 2
  have hq_eq : q = 2 ^ e * (q / 2 ^ e) := (Nat.mul_div_cancel' (Nat.ordProj_dvd q 2)).symm
  have hcop : Nat.Coprime g (2 ^ e) := (Nat.coprime_two_right.mpr hodd).pow_right e
  have hcast : (g : ℤ) ∣ detIm w₁ w₂ ↔ g ∣ q := Int.natCast_dvd
  rw [hcast]
  constructor
  · intro h; rw [hq_eq]; exact dvd_mul_of_dvd_right h _
  · intro h; rw [hq_eq] at h; exact hcop.dvd_of_dvd_mul_left h

/-- Sum of `1 / |detIm w₁ w₂|` weighted by `∑_{g ≤ G₀, g ∣ q_odd} 1 / φ(g)` over off-diagonal pairs. -/
theorem sum_inv_detIm_div_totient_le {M G₀ : ℕ} (hM : 1 ≤ M) (hG₀ : 1 ≤ G₀) :
    (∑ w₁ ∈ primaryPrimitiveSet M,
      ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        (∑ g ∈ (oddSqfUpTo G₀).filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
          (1 : ℝ) / (Nat.totient g : ℝ)) / ((detIm w₁ w₂).natAbs : ℝ)) ≤
    180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (Real.log (G₀ : ℝ) + 1) := by
  have hrew : ∀ w₁ ∈ primaryPrimitiveSet M, ∀ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
      (∑ g ∈ (oddSqfUpTo G₀).filter (fun g => g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
        (1 : ℝ) / (Nat.totient g : ℝ)) / ((detIm w₁ w₂).natAbs : ℝ) =
      ∑ g ∈ oddSqfUpTo G₀,
        if g ∣ (detIm w₁ w₂).natAbs then ((1 : ℝ) / (Nat.totient g : ℝ)) / ((detIm w₁ w₂).natAbs : ℝ) else 0 := by
    intro w₁ _ w₂ _
    rw [Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hiff : g ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ↔ g ∣ (detIm w₁ w₂).natAbs :=
      (odd_dvd_qOdd_iff_dvd_detIm (w₁ := w₁) (w₂ := w₂) (mem_oddSqfUpTo_iff.mp hg).2.2.1).trans Int.natCast_dvd
    by_cases hd : g ∣ (detIm w₁ w₂).natAbs
    · rw [ite_eq_left (hiff.mpr hd), ite_eq_left hd]
    · rw [ite_eq_right (fun h => hd (hiff.mp h)), ite_eq_right hd]
  rw [Finset.sum_congr rfl fun w₁ hw₁ => Finset.sum_congr rfl fun w₂ hw₂ => hrew w₁ hw₁ w₂ hw₂]
  have hswap : (∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          ∑ g ∈ oddSqfUpTo G₀, if g ∣ (detIm w₁ w₂).natAbs then ((1 : ℝ) / (Nat.totient g : ℝ)) / ((detIm w₁ w₂).natAbs : ℝ) else 0) =
      ∑ g ∈ oddSqfUpTo G₀, ((1 : ℝ) / (Nat.totient g : ℝ)) *
        ∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          if g ∣ (detIm w₁ w₂).natAbs then (1 : ℝ) / ((detIm w₁ w₂).natAbs : ℝ) else 0 := by
    calc _ = ∑ w₁ ∈ primaryPrimitiveSet M, ∑ g ∈ oddSqfUpTo G₀,
              ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
                if g ∣ (detIm w₁ w₂).natAbs then ((1 : ℝ) / (Nat.totient g : ℝ)) / ((detIm w₁ w₂).natAbs : ℝ) else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ g ∈ oddSqfUpTo G₀, ∑ w₁ ∈ primaryPrimitiveSet M,
            ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
              if g ∣ (detIm w₁ w₂).natAbs then ((1 : ℝ) / (Nat.totient g : ℝ)) / ((detIm w₁ w₂).natAbs : ℝ) else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun g _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w₂ _ => by split_ifs <;> ring
  rw [hswap]
  have hcard_q : ∀ q : ℕ, 1 ≤ q →
      ((primaryPrimitiveSet M ×ˢ primaryPrimitiveSet M).filter (fun p => (detIm p.1 p.2).natAbs = q)).card ≤ 180 * M := by
    intro q _
    have h1 : ((primaryPrimitiveSet M ×ˢ primaryPrimitiveSet M).filter (fun p => (detIm p.1 p.2).natAbs = q)).card ≤
        ∑ w₁ ∈ primaryPrimitiveSet M,
          (((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ = (q : ℤ))).card +
           ((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ = -(q : ℤ))).card) := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_le_sum fun w₁ _ => ?_
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w₂ _ => ?_
      by_cases ha : (detIm w₁ w₂).natAbs = q
      · rcases Int.natAbs_eq (detIm w₁ w₂) with he | he
        · rw [ite_eq_left ha, ite_eq_left (by omega : detIm w₁ w₂ = (q : ℤ))]; omega
        · rw [ite_eq_left ha, ite_eq_left (by omega : detIm w₁ w₂ = -(q : ℤ))]; omega
      · rw [ite_eq_right ha]; omega
    have h2 : (∑ w₁ ∈ primaryPrimitiveSet M,
        (((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ = (q : ℤ))).card +
         ((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ = -(q : ℤ))).card)) ≤
        10 * (primaryPrimitiveSet M).card := by
      calc _ ≤ ∑ _w₁ ∈ primaryPrimitiveSet M, 10 := Finset.sum_le_sum fun w₁ hw₁ => by
              have a := card_detIm_eq_fixed_le hM hw₁ (q : ℤ)
              have b := card_detIm_eq_fixed_le hM hw₁ (-(q : ℤ)); omega
        _ = 10 * (primaryPrimitiveSet M).card := by simp [mul_comm]
    have h3 := card_primaryPrimitiveSet_le hM; omega
  have hper_g : ∀ g ∈ oddSqfUpTo G₀,
      (∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        if g ∣ (detIm w₁ w₂).natAbs then (1 : ℝ) / ((detIm w₁ w₂).natAbs : ℝ) else 0) ≤
      180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) / (g : ℝ) := by
    intro g hg
    have hg1 : 1 ≤ g := (mem_oddSqfUpTo_iff.mp hg).1
    have h1 : (∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          if g ∣ (detIm w₁ w₂).natAbs then (1 : ℝ) / ((detIm w₁ w₂).natAbs : ℝ) else 0) =
        ∑ p ∈ (primaryPrimitiveSet M ×ˢ primaryPrimitiveSet M).filter
            (fun p => detIm p.1 p.2 ≠ 0 ∧ g ∣ (detIm p.1 p.2).natAbs), (1 : ℝ) / ((detIm p.1 p.2).natAbs : ℝ) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun w₂ _ => by split_ifs <;> simp_all
    rw [h1]
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (2 * M) : Set ℕ)
        (fun r => (primaryPrimitiveSet M ×ˢ primaryPrimitiveSet M).filter (fun p => (detIm p.1 p.2).natAbs = g * r)) :=
      fun r₁ _ r₂ _ hne => by
        rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        exact hne (Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have hsub : (primaryPrimitiveSet M ×ˢ primaryPrimitiveSet M).filter (fun p => detIm p.1 p.2 ≠ 0 ∧ g ∣ (detIm p.1 p.2).natAbs) ⊆
        (Finset.Icc 1 (2 * M)).biUnion (fun r => (primaryPrimitiveSet M ×ˢ primaryPrimitiveSet M).filter (fun p => (detIm p.1 p.2).natAbs = g * r)) := by
      intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpP, hne, ⟨r, hr⟩⟩
      rcases Finset.mem_product.mp hpP with ⟨hw₁, hw₂⟩
      have hq_pos : 1 ≤ (detIm p.1 p.2).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne)
      have hq_le : (detIm p.1 p.2).natAbs ≤ 2 * M := detIm_natAbs_le_two_mul hw₁ hw₂
      have hr1 : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        rw [hr0, mul_zero] at hr; omega
      have hr2 : r ≤ 2 * M := by have := Nat.mul_le_mul_right r hg1; omega
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, hr2⟩, Finset.mem_filter.mpr ⟨hpP, hr⟩⟩
    calc _ ≤ ∑ r ∈ Finset.Icc 1 (2 * M),
              (((primaryPrimitiveSet M ×ˢ primaryPrimitiveSet M).filter (fun p => (detIm p.1 p.2).natAbs = g * r)).card : ℝ) / ((g * r : ℕ) : ℝ) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
            rw [Finset.sum_biUnion hdisj]
            refine Finset.sum_le_sum fun r _ => ?_
            rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2], Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ r ∈ Finset.Icc 1 (2 * M), (180 * (M : ℝ)) / ((g : ℝ) * (r : ℝ)) :=
            Finset.sum_le_sum fun r hr => by
              rw [Nat.cast_mul]; refine div_le_div_of_nonneg_right ?_ (by positivity)
              exact_mod_cast hcard_q (g * r) (Nat.mul_pos (by omega) (Finset.mem_Icc.mp hr).1)
      _ = (180 * (M : ℝ) / (g : ℝ)) * ∑ r ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (r : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (180 * (M : ℝ) / (g : ℝ)) * (Real.log ((2 * M : ℕ) : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (harmonic_sum_le_log_add_one (D := 2 * M) (by omega)) (by positivity)
      _ = 180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) / (g : ℝ) := by ring
  have hlog_nn : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) + 1 :=
    by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * M) : (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ))]
  calc _ ≤ ∑ g ∈ oddSqfUpTo G₀, ((1 : ℝ) / (Nat.totient g : ℝ)) *
            (180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) / (g : ℝ)) :=
          Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hper_g g hg) (by positivity)
    _ ≤ ∑ g ∈ oddSqfUpTo G₀, (180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1)) * ((1 : ℝ) / (g : ℝ)) :=
          Finset.sum_le_sum fun g hg => by
            have hg1 : 1 ≤ g := (mem_oddSqfUpTo_iff.mp hg).1
            have h1 : (1 : ℝ) / (Nat.totient g : ℝ) ≤ 1 :=
              div_le_one_of_le₀ (by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < g)) (by positivity)
            have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) / (g : ℝ) by positivity)
            linarith [show 1 * (180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) / (g : ℝ)) =
              180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1) * (1 / (g : ℝ)) by ring]
    _ = (180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1)) * ∑ g ∈ oddSqfUpTo G₀, (1 : ℝ) / (g : ℝ) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (180 * (M : ℝ) * (Real.log ((2 * M : ℕ) : ℝ) + 1)) * (Real.log (G₀ : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
            (harmonic_sum_le_log_add_one (D := G₀) hG₀)) (by positivity)

private lemma mod8_primary_im_check :
    ∀ (zr zi : ZMod 8), zr.val % 2 = 0 → zi.val % 2 = 1 →
      ((Finset.univ : Finset (ZMod 8 × ZMod 8)).filter (fun w =>
        w.1.val % 2 = 1 ∧ w.2.val % 2 = 0 ∧ (w.1 + w.2).val % 4 = 1 ∧
        w.1 * zi + w.2 * zr = 1)).card = 2 := by
  decide

private lemma intCast_zmod8_val_aux (n : ℤ) : ((n : ZMod 8).val : ℤ) = n % 8 := by
  have hnn : 0 ≤ n % 8 := Int.emod_nonneg n (by norm_num)
  have hltz : n % 8 < 8 := Int.emod_lt_of_pos n (by norm_num)
  have h1 : (n : ZMod 8) = ((n % 8).toNat : ZMod 8) := by
    calc (n : ZMod 8) = ((n % 8 : ℤ) : ZMod 8) := (ZMod.intCast_mod n 8).symm
      _ = (((n % 8).toNat : ℤ) : ZMod 8) := by rw [Int.toNat_of_nonneg hnn]
      _ = ((n % 8).toNat : ZMod 8) := Int.cast_natCast _
  rw [h1, ZMod.val_natCast_of_lt (by omega : (n % 8).toNat < 8), Int.toNat_of_nonneg hnn]

/-- For fixed `z` with `2 ∣ z.re`, `¬ 2 ∣ z.im` and any odd `k`, exactly `2` residue classes
`w' ∈ (ZMod 8)²` satisfy `IsPrimary (k * w')` and `Im((k * w') * z) ≡ 1 (mod 8)`. -/
lemma mod8_primary_im_count {k : ℕ} (hk : Odd k) {z : GaussianInt}
    (hzre : (2 : ℤ) ∣ z.re) (hzim : ¬ (2 : ℤ) ∣ z.im) :
    (∑ x ∈ Finset.range 8, ∑ y ∈ Finset.range 8,
      if IsPrimary (⟨(k : ℤ) * (x : ℤ), (k : ℤ) * (y : ℤ)⟩ : GaussianInt) ∧
         (((⟨(k : ℤ) * (x : ℤ), (k : ℤ) * (y : ℤ)⟩ * z).im : ZMod 8) = 1) then (1 : ℝ) else 0) = 2 := by
  have hzr2 : (z.re : ZMod 8).val % 2 = 0 := by
    have := intCast_zmod8_val_aux z.re; rcases hzre with ⟨t, ht⟩; omega
  have hzi2 : (z.im : ZMod 8).val % 2 = 1 := by
    have := intCast_zmod8_val_aux z.im
    have hmod : z.im % 2 = 1 := (Int.emod_two_eq_zero_or_one z.im).resolve_left fun h0 => hzim (Int.dvd_of_emod_eq_zero h0)
    omega
  have hk_unit : IsUnit ((k : ℕ) : ZMod 8) :=
    (ZMod.isUnit_iff_coprime k 8).mpr (by simpa using (Nat.coprime_two_right.mpr hk).pow_right 3)
  have hbij : (∑ x ∈ Finset.range 8, ∑ y ∈ Finset.range 8,
      if IsPrimary (⟨(k : ℤ) * (x : ℤ), (k : ℤ) * (y : ℤ)⟩ : GaussianInt) ∧
         (((⟨(k : ℤ) * (x : ℤ), (k : ℤ) * (y : ℤ)⟩ * z).im : ZMod 8) = 1) then (1 : ℝ) else 0) =
      (((Finset.univ : Finset (ZMod 8 × ZMod 8)).filter (fun w =>
        w.1.val % 2 = 1 ∧ w.2.val % 2 = 0 ∧ (w.1 + w.2).val % 4 = 1 ∧
        w.1 * (z.im : ZMod 8) + w.2 * (z.re : ZMod 8) = 1)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun xy _ => (((k : ZMod 8) * (xy.1 : ZMod 8)), ((k : ZMod 8) * (xy.2 : ZMod 8))))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb heq
      rcases Finset.mem_product.mp ha with ⟨ha1, ha2⟩; rcases Finset.mem_product.mp hb with ⟨hb1, hb2⟩
      simp only [Prod.mk.injEq] at heq
      have h1' := congrArg ZMod.val (hk_unit.mul_left_cancel heq.1)
      have h2' := congrArg ZMod.val (hk_unit.mul_left_cancel heq.2)
      rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha1), ZMod.val_natCast_of_lt (Finset.mem_range.mp hb1)] at h1'
      rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha2), ZMod.val_natCast_of_lt (Finset.mem_range.mp hb2)] at h2'
      exact Prod.ext h1' h2'
    · intro w _; rcases hk_unit with ⟨u, hu⟩
      let uinv : ZMod 8 := (u⁻¹ : (ZMod 8)ˣ)
      refine ⟨((uinv * w.1).val, (uinv * w.2).val),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt (uinv * w.1)),
          Finset.mem_range.mpr (ZMod.val_lt (uinv * w.2))⟩, ?_⟩
      ext <;> dsimp only [uinv] <;> rw [ZMod.natCast_zmod_val, ← hu, ← mul_assoc] <;> simp
    · intro xy _
      have hiff : (IsPrimary (⟨(k : ℤ) * (xy.1 : ℤ), (k : ℤ) * (xy.2 : ℤ)⟩ : GaussianInt) ∧
            (((⟨(k : ℤ) * (xy.1 : ℤ), (k : ℤ) * (xy.2 : ℤ)⟩ * z).im : ZMod 8) = 1)) ↔
          (((k : ZMod 8) * (xy.1 : ZMod 8)).val % 2 = 1 ∧ ((k : ZMod 8) * (xy.2 : ZMod 8)).val % 2 = 0 ∧
           ((k : ZMod 8) * (xy.1 : ZMod 8) + (k : ZMod 8) * (xy.2 : ZMod 8)).val % 4 = 1 ∧
           (k : ZMod 8) * (xy.1 : ZMod 8) * (z.im : ZMod 8) + (k : ZMod 8) * (xy.2 : ZMod 8) * (z.re : ZMod 8) = 1) := by
        unfold IsPrimary
        have hv1 : (((k : ZMod 8) * (xy.1 : ZMod 8)).val : ℤ) = ((k : ℤ) * (xy.1 : ℤ)) % 8 := by
          simpa using intCast_zmod8_val_aux ((k : ℤ) * (xy.1 : ℤ))
        have hv2 : (((k : ZMod 8) * (xy.2 : ZMod 8)).val : ℤ) = ((k : ℤ) * (xy.2 : ℤ)) % 8 := by
          simpa using intCast_zmod8_val_aux ((k : ℤ) * (xy.2 : ℤ))
        have hvs : (((k : ZMod 8) * (xy.1 : ZMod 8) + (k : ZMod 8) * (xy.2 : ZMod 8)).val : ℤ) =
            ((k : ℤ) * (xy.1 : ℤ) + (k : ℤ) * (xy.2 : ℤ)) % 8 := by
          simpa using intCast_zmod8_val_aux ((k : ℤ) * (xy.1 : ℤ) + (k : ℤ) * (xy.2 : ℤ))
        have him_cast : (((⟨(k : ℤ) * (xy.1 : ℤ), (k : ℤ) * (xy.2 : ℤ)⟩ * z).im : ZMod 8)) =
            (k : ZMod 8) * (xy.1 : ZMod 8) * (z.im : ZMod 8) + (k : ZMod 8) * (xy.2 : ZMod 8) * (z.re : ZMod 8) := by
          rw [gmul_im]; push_cast; ring
        rw [him_cast]
        constructor
        · rintro ⟨⟨h1, h2, h3⟩, h4⟩; dsimp only at h1 h2 h3; exact ⟨by omega, by omega, by omega, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩; dsimp only; exact ⟨⟨by omega, by omega, by omega⟩, h4⟩
      by_cases hc : IsPrimary (⟨(k : ℤ) * (xy.1 : ℤ), (k : ℤ) * (xy.2 : ℤ)⟩ : GaussianInt) ∧
          (((⟨(k : ℤ) * (xy.1 : ℤ), (k : ℤ) * (xy.2 : ℤ)⟩ * z).im : ZMod 8) = 1)
      · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]; simp
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]; simp
  rw [hbij, mod8_primary_im_check (z.re : ZMod 8) (z.im : ZMod 8) hzr2 hzi2]; norm_num

/-- Every Gaussian integer with squarefree norm is primitive. -/
lemma isPrimitive_of_squarefree_norm {z : GaussianInt} (hsqf : Squarefree z.norm.natAbs) :
    IsPrimitive z := by
  unfold IsPrimitive; set g := Int.gcd z.re z.im
  have h1 : (g : ℤ) ∣ z.re := Int.gcd_dvd_left z.re z.im
  have h2 : (g : ℤ) ∣ z.im := Int.gcd_dvd_right z.re z.im
  have hg_sq : g * g ∣ z.norm.natAbs := by
    rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
    have hn : z.norm = ((g * g : ℕ) : ℤ) * (a ^ 2 + b ^ 2) := by rw [gnorm_eq, ha, hb]; push_cast; ring
    exact Int.natCast_dvd.mp ⟨a ^ 2 + b ^ 2, hn⟩
  exact Nat.isUnit_iff.mp (hsqf g hg_sq)

private def primaryNormBox (n : ℕ) : Finset GaussianInt :=
  let R : ℤ := (Nat.sqrt n : ℤ)
  (((Finset.Icc (-R) R ×ˢ Finset.Icc (-R) R).image (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt))).filter
    (fun w => IsPrimary w ∧ w.norm = (n : ℤ)))

private lemma mem_primaryNormBox_iff {n : ℕ} {w : GaussianInt} :
    w ∈ primaryNormBox n ↔ IsPrimary w ∧ w.norm = (n : ℤ) := by
  unfold primaryNormBox
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨(w.re, w.im), ⟨?_, ?_⟩, rfl⟩, h⟩
    · have hle : (w.re.natAbs : ℤ) ≤ (Nat.sqrt n : ℤ) := by
        exact_mod_cast Nat.le_sqrt'.mpr (show w.re.natAbs ^ 2 ≤ n by
          exact_mod_cast (show (w.re.natAbs : ℤ) ^ 2 ≤ (n : ℤ) by rw [Int.natAbs_sq, ← h.2, gnorm_eq]; nlinarith [sq_nonneg w.im]))
      exact ⟨by linarith [neg_abs_le w.re, Int.natCast_natAbs w.re], by linarith [le_abs_self w.re, Int.natCast_natAbs w.re]⟩
    · have hle : (w.im.natAbs : ℤ) ≤ (Nat.sqrt n : ℤ) := by
        exact_mod_cast Nat.le_sqrt'.mpr (show w.im.natAbs ^ 2 ≤ n by
          exact_mod_cast (show (w.im.natAbs : ℤ) ^ 2 ≤ (n : ℤ) by rw [Int.natAbs_sq, ← h.2, gnorm_eq]; nlinarith [sq_nonneg w.re]))
      exact ⟨by linarith [neg_abs_le w.im, Int.natCast_natAbs w.im], by linarith [le_abs_self w.im, Int.natCast_natAbs w.im]⟩

private lemma card_primaryNormBox_eq_rho {d : ℕ} (hd : 1 ≤ d) (hodd : Odd d) (hsqf : Squarefree d) :
    (primaryNormBox d).card = rho d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd1 : d = 1
    · subst hd1
      have hset : primaryNormBox 1 = {1} := by
        ext w; rw [mem_primaryNormBox_iff, Finset.mem_singleton]
        exact ⟨fun ⟨hp, hn⟩ => unit_eq_one_of_isPrimary_mul hn isPrimary_one (by simpa using hp),
               fun h => h ▸ ⟨isPrimary_one, Zsqrtd.norm_one⟩⟩
      rw [hset, Finset.card_singleton, rho_one]
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      set d' := d / p; have hdd' : d = p * d' := (Nat.mul_div_cancel' hpd).symm
      have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
      have hd'_lt : d' < d := by
        calc d' = 1 * d' := (one_mul _).symm
          _ < p * d' := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega)
          _ = d := hdd'.symm
      have hp_odd : Odd p := hodd.of_dvd_nat hpd
      have hd'_odd : Odd d' := hodd.of_dvd_nat ⟨p, by rw [mul_comm]; exact hdd'⟩
      have hcop : Nat.Coprime p d' := hp.coprime_iff_not_dvd.mpr fun h => hp.not_isUnit (hsqf p (by rw [hdd']; exact mul_dvd_mul_left p h))
      have hd'_sqf : Squarefree d' := hsqf.squarefree_of_dvd ⟨p, by rw [mul_comm]; exact hdd'⟩
      have hp2 : p ≠ 2 := by rcases hp_odd with ⟨k, rfl⟩; omega
      have hp_mod4 : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp_odd with ⟨k, rfl⟩; omega
      rw [hdd', rho_mul_of_coprime hcop]
      rcases hp_mod4 with hp1 | hp3
      · rw [rho_prime_eq_two hp hp1]
        have : Fact p.Prime := ⟨hp⟩
        obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq (by omega : p % 4 ≠ 3)
        set π₀ : GaussianInt := ⟨(x : ℤ), (y : ℤ)⟩
        have hnorm0 : π₀.norm = (p : ℤ) := by rw [gnorm_eq]; dsimp only [π₀]; exact_mod_cast hxy
        obtain ⟨u, ⟨hu_norm, hu_prim⟩, _⟩ := exists_unique_primary_associate (by rw [hnorm0]; exact_mod_cast hp_odd : Odd π₀.norm)
        set π : GaussianInt := u * π₀
        have hπ_norm : π.norm = (p : ℤ) := by rw [Zsqrtd.norm_mul, hu_norm, one_mul, hnorm0]
        have hπ_prime : Prime π := prime_of_norm_prime hp hπ_norm
        have hπ_ne0 : π ≠ 0 := fun h0 => hp.ne_zero (by rw [h0] at hπ_norm; simp at hπ_norm; exact_mod_cast hπ_norm.symm)
        have hst_ne0 : star π ≠ 0 := fun h0 => hπ_ne0 (by simpa using congrArg star h0)
        have hpart : primaryNormBox (p * d') =
            (primaryNormBox d').image (fun w' => π * w') ∪ (primaryNormBox d').image (fun w' => star π * w') := by
          ext w; simp only [Finset.mem_union, Finset.mem_image, mem_primaryNormBox_iff]
          constructor
          · rintro ⟨hw_prim, hw_norm⟩
            have hπ_dvd_ww : π ∣ w * star w :=
              dvd_trans ⟨star π, by rw [mul_star_eq_norm, hπ_norm]⟩
                (by rw [mul_star_eq_norm, hw_norm]; exact ⟨(d' : GaussianInt), by push_cast; ring⟩)
            rcases hπ_prime.dvd_or_dvd hπ_dvd_ww with ⟨w', rfl⟩ | ⟨w', hw'⟩
            · left; refine ⟨w', ⟨isPrimary_of_mul_left hu_prim hw_prim, ?_⟩, rfl⟩
              rw [Zsqrtd.norm_mul, hπ_norm] at hw_norm
              exact mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero) (by push_cast at hw_norm; exact hw_norm)
            · right
              have hst_eq : w = star π * star w' := by
                have := congrArg star hw'; simp only [star_star, star_mul] at this; rw [mul_comm] at this; exact this
              refine ⟨star w', ⟨isPrimary_of_mul_left (isPrimary_star hu_prim) (hst_eq ▸ hw_prim), ?_⟩, hst_eq.symm⟩
              have hn := hst_eq ▸ hw_norm; rw [Zsqrtd.norm_mul, norm_star_eq, hπ_norm] at hn
              exact mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero) (by push_cast at hn; exact hn)
          · rintro (⟨w', ⟨hw'_prim, hw'_norm⟩, rfl⟩ | ⟨w', ⟨hw'_prim, hw'_norm⟩, rfl⟩)
            · exact ⟨isPrimary_mul hu_prim hw'_prim, by rw [Zsqrtd.norm_mul, hπ_norm, hw'_norm]; push_cast; rfl⟩
            · exact ⟨isPrimary_mul (isPrimary_star hu_prim) hw'_prim, by rw [Zsqrtd.norm_mul, norm_star_eq, hπ_norm, hw'_norm]; push_cast; rfl⟩
        have hdisj : Disjoint ((primaryNormBox d').image (fun w' => π * w')) ((primaryNormBox d').image (fun w' => star π * w')) := by
          rw [Finset.disjoint_left]; intro w hw1 hw2
          rcases Finset.mem_image.mp hw1 with ⟨w₁, hw₁, rfl⟩; rcases Finset.mem_image.mp hw2 with ⟨w₂, _, heq⟩
          have hw_sqf : Squarefree (π * w₁).norm.natAbs := by
            rw [Zsqrtd.norm_mul, hπ_norm, (mem_primaryNormBox_iff.mp hw₁).2]; exact_mod_cast (hdd' ▸ hsqf)
          exact not_dvd_both_star hp hp2 hπ_norm (isPrimitive_of_squarefree_norm hw_sqf) ⟨w₁, rfl⟩ ⟨w₂, heq.symm⟩
        rw [hpart, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hπ_ne0 h),
          Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hst_ne0 h),
          ih d' hd'_lt hd'_pos hd'_odd hd'_sqf]; ring
      · rw [rho_prime_eq_zero hp hp3, zero_mul, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw; rcases mem_primaryNormBox_iff.mp hw with ⟨_, hw_norm⟩
        have hw_primtv : IsPrimitive w := isPrimitive_of_squarefree_norm (by rw [hw_norm, Int.natAbs_natCast]; exact hdd' ▸ hsqf)
        have : Fact p.Prime := ⟨hp⟩
        have hsq_mod : IsSquare (-1 : ZMod p) := by
          have hp_w : (p : ℤ) ∣ w.re ^ 2 + w.im ^ 2 := by rw [← gnorm_eq, hw_norm]; exact ⟨(d' : ℤ), by push_cast; rfl⟩
          have h0 : (w.re : ZMod p) ^ 2 + (w.im : ZMod p) ^ 2 = 0 := by
            simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_w
          have him_ne : (w.im : ZMod p) ≠ 0 := by
            intro h0i; have hpi := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0i
            rw [h0i, zero_pow (by norm_num), add_zero] at h0
            have hpr := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (mul_self_eq_zero.mp (by simpa [sq] using h0))
            have hg : p ∣ Int.gcd w.re w.im := Nat.dvd_gcd (Int.natCast_dvd.mp hpr) (Int.natCast_dvd.mp hpi)
            rw [hw_primtv] at hg; exact hp.not_dvd_one hg
          refine ⟨(w.re : ZMod p) * (w.im : ZMod p)⁻¹, ?_⟩
          have h1 : (w.re : ZMod p) ^ 2 = -(w.im : ZMod p) ^ 2 := eq_neg_of_add_eq_zero_left h0
          calc (-1 : ZMod p) = -((w.im : ZMod p) * (w.im : ZMod p)⁻¹) ^ 2 := by rw [mul_inv_cancel₀ him_ne]; simp
            _ = -(w.im : ZMod p) ^ 2 * ((w.im : ZMod p)⁻¹) ^ 2 := by ring
            _ = (w.re : ZMod p) ^ 2 * ((w.im : ZMod p)⁻¹) ^ 2 := by rw [← h1]
            _ = ((w.re : ZMod p) * (w.im : ZMod p)⁻¹) * ((w.re : ZMod p) * (w.im : ZMod p)⁻¹) := by ring
        exact (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq_mod hp3

/-- Exact cardinality of the even-real/odd-imag Gaussian fiber of odd squarefree norm `d` inside `zBox X M`. -/
theorem card_zBox_norm_evenOdd_eq_two_mul_rho {X M d : ℕ}
    (hd1 : 1 ≤ d) (hd_le : d ≤ X / M) (hodd : Odd d) (hsqf : Squarefree d) :
    ((zBox X M).filter (fun z => z.norm.natAbs = d ∧ (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im)).card =
      2 * rho d := by
  set S := (zBox X M).filter (fun z => z.norm.natAbs = d ∧ (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im)
  set P := primaryNormBox d
  set iG : GaussianInt := ⟨0, 1⟩
  have hiG_norm : iG.norm = 1 := by rw [gnorm_eq]; norm_num
  have hiG_ne0 : iG ≠ 0 := fun h0 => by have := congrArg Zsqrtd.im h0; simp [iG] at this
  have hS_eq : S = P.image (fun w => iG * w) ∪ P.image (fun w => (-iG) * w) := by
    ext z; simp only [S, P, Finset.mem_filter, mem_zBox_iff, Finset.mem_union, Finset.mem_image, mem_primaryNormBox_iff]
    constructor
    · rintro ⟨⟨hz1, _⟩, hzd, hre_ev, _⟩
      have hzn : z.norm = (d : ℤ) := by rw [← hzd, Int.natAbs_of_nonneg (by omega : 0 ≤ z.norm)]
      obtain ⟨u, ⟨hu_norm, hu_prim⟩, _⟩ := exists_unique_primary_associate (by rw [hzn]; exact_mod_cast hodd : Odd z.norm)
      rcases eq_unit_of_norm_eq_one hu_norm with rfl | rfl | rfl | rfl
      · exfalso; rcases hu_prim with ⟨hr, _, _⟩; rcases hre_ev with ⟨t, ht⟩
        have : ((⟨1, 0⟩ : GaussianInt) * z).re = z.re := by rw [gmul_re]; ring
        rw [this, ht] at hr; omega
      · exfalso; rcases hu_prim with ⟨hr, _, _⟩; rcases hre_ev with ⟨t, ht⟩
        have : ((⟨-1, 0⟩ : GaussianInt) * z).re = -z.re := by rw [gmul_re]; ring
        rw [this, ht] at hr; omega
      · right; refine ⟨(⟨0, 1⟩ : GaussianInt) * z, ⟨hu_prim, by rw [Zsqrtd.norm_mul, hu_norm, one_mul, hzn]⟩, ?_⟩
        ext <;> simp [iG]
      · left; refine ⟨(⟨0, -1⟩ : GaussianInt) * z, ⟨hu_prim, by rw [Zsqrtd.norm_mul, hu_norm, one_mul, hzn]⟩, ?_⟩
        ext <;> simp [iG]
    · rintro (⟨w, ⟨hw_prim, hw_norm⟩, rfl⟩ | ⟨w, ⟨hw_prim, hw_norm⟩, rfl⟩)
      · have hn : (iG * w).norm = (d : ℤ) := by rw [Zsqrtd.norm_mul, hiG_norm, one_mul, hw_norm]
        refine ⟨⟨by omega, by rw [hn]; exact_mod_cast hd_le⟩, by rw [hn]; exact Int.natAbs_natCast d, ?_, ?_⟩
        · rw [gmul_re]; rcases Int.dvd_of_emod_eq_zero hw_prim.2.1 with ⟨t, ht⟩; exact ⟨-t, by dsimp [iG]; linarith⟩
        · rw [gmul_im]; rcases hw_prim with ⟨hr, _, _⟩; intro ⟨t, ht⟩; dsimp [iG] at ht; omega
      · have hn : ((-iG) * w).norm = (d : ℤ) := by rw [Zsqrtd.norm_mul, Zsqrtd.norm_neg, hiG_norm, one_mul, hw_norm]
        refine ⟨⟨by omega, by rw [hn]; exact_mod_cast hd_le⟩, by rw [hn]; exact Int.natAbs_natCast d, ?_, ?_⟩
        · rw [gmul_re]; rcases Int.dvd_of_emod_eq_zero hw_prim.2.1 with ⟨t, ht⟩; exact ⟨t, by simp [iG]; linarith⟩
        · rw [gmul_im]; rcases hw_prim with ⟨hr, _, _⟩; intro ⟨t, ht⟩; simp [iG] at ht; omega
  have hdisj : Disjoint (P.image (fun w => iG * w)) (P.image (fun w => (-iG) * w)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨w₁, hw₁, rfl⟩; rcases Finset.mem_image.mp hz2 with ⟨w₂, hw₂, heq⟩
    have hw_neg : w₁ = -w₂ := mul_left_cancel₀ hiG_ne0 (by rw [← heq]; ring)
    have h1 := (mem_primaryNormBox_iff.mp hw₁).1.2.2; have h2 := (mem_primaryNormBox_iff.mp hw₂).1.2.2
    have hre : w₁.re = -w₂.re := by rw [hw_neg]; rfl
    have him : w₁.im = -w₂.im := by rw [hw_neg]; rfl
    omega
  rw [hS_eq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hiG_ne0 h),
    Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ (neg_ne_zero.mpr hiG_ne0) h),
    card_primaryNormBox_eq_rho hd1 hodd hsqf]; ring

end ArithmeticHelpers

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
