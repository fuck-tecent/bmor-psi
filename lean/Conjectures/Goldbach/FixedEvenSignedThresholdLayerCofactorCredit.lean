import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

theorem Conjectures.Goldbach.FixedEvenSignedThresholdLayerCofactorCredit : (by
  classical
  exact ∀ (P U C : Finset ℕ) (h : ℕ) (d : ℕ → Fin h)
    (a b H G L : ℕ → ℝ) (K R ε : Fin h → ℝ) (k k₀ Δ B : ℝ),
    Disjoint P U → Disjoint P C → Disjoint U C →
    (∀ n ∈ P, H n = 1 ∧ G n = 0) →
    (∀ n ∈ C, 0 ≤ a n ∧ 0 ≤ b n ∧ 0 ≤ G n ∧
      0 ≤ L n ∧ L n ≤ min (G n) (max (H n) 0)) →
    let I := P ∪ U ∪ C
    let w := fun n => a n - b n
    let y := fun n => max (H n - G n) 0
    let X := fun j : Fin h => C.filter (fun n => d n = j)
    (-Δ) ≤ (∑ n ∈ I, w n * H n) →
    (∑ n ∈ I, w n * G n) ≤ B →
    0 ≤ k →
    (∀ j : Fin h, k ≤ K j ∧ K j ≤ k₀ ∧ 0 ≤ ε j ∧ 0 ≤ R j ∧
      (∀ n ∈ X j, y n ≤ R j) ∧
      (∀ t : ℝ, 0 < t → t ≤ R j →
        (∑ n ∈ (X j).filter (fun n => t ≤ y n), a n) ≤
          K j * (∑ n ∈ (X j).filter (fun n => t ≤ y n), b n) + ε j)) →
    (∀ j : Fin h, (∑ n ∈ X j, a n * y n) ≤
      K j * (∑ n ∈ X j, b n * y n) + R j * ε j) ∧
    (∑ n ∈ P, b n) - Δ - B +
      (∑ j : Fin h,
        ((∑ n ∈ X j, b n * (H n - k₀ * max (H n) 0 +
          (k₀-K j)*max (H n) 0 + k*L n - G n)) - R j * ε j)) ≤
      (∑ n ∈ P, a n) + (∑ n ∈ U, w n * (H n - G n))) := by
  classical
  dsimp only
  intro P U C h d a b H G L K R ε k k₀ Δ B hPU hPC hUC hP hC hΔ hB hk hlayer
  set I : Finset ℕ := P ∪ U ∪ C
  set w : ℕ → ℝ := fun n => a n - b n
  set y : ℕ → ℝ := fun n => max (H n - G n) 0
  set X : Fin h → Finset ℕ := fun j => C.filter (fun n => d n = j)
  have hpeel : ∀ (s : Finset ℕ) (Kj ej : ℝ), 0 ≤ ej →
      ∀ (m : ℕ) (Y : ℕ → ℝ) (M : ℝ),
        (s.filter (fun n => 0 < Y n)).card ≤ m →
        0 ≤ M → (∀ n ∈ s, 0 ≤ Y n ∧ Y n ≤ M) →
        (∀ t : ℝ, 0 < t → t ≤ M →
          (∑ n ∈ s.filter (fun n => t ≤ Y n), a n) ≤
            Kj * (∑ n ∈ s.filter (fun n => t ≤ Y n), b n) + ej) →
        (∑ n ∈ s, a n * Y n) ≤ Kj * (∑ n ∈ s, b n * Y n) + M * ej := by
    intro s Kj ej hej m
    induction m with
    | zero =>
      intro Y M hcard hM hYM _
      have hemp : s.filter (fun n => 0 < Y n) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hY0 : ∀ n ∈ s, Y n = 0 := by
        intro n hn
        have hnot : ¬ 0 < Y n := fun hpos => by
          have hmem : n ∈ s.filter (fun n => 0 < Y n) := Finset.mem_filter.mpr ⟨hn, hpos⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty n hmem
        linarith [(hYM n hn).1]
      have h1 : (∑ n ∈ s, a n * Y n) = 0 :=
        Finset.sum_eq_zero fun n hn => by rw [hY0 n hn, mul_zero]
      have h2 : (∑ n ∈ s, b n * Y n) = 0 :=
        Finset.sum_eq_zero fun n hn => by rw [hY0 n hn, mul_zero]
      rw [h1, h2, mul_zero, zero_add]
      exact mul_nonneg hM hej
    | succ m ih =>
      intro Y M hcard hM hYM hthresh
      set spos := s.filter (fun n => 0 < Y n)
      by_cases hne : spos.Nonempty
      · have himg_ne : (spos.image Y).Nonempty := hne.image Y
        set t₀ : ℝ := (spos.image Y).min' himg_ne
        have ht₀_mem : t₀ ∈ spos.image Y := Finset.min'_mem _ himg_ne
        obtain ⟨n₀, hn₀_pos, hn₀_eq⟩ := Finset.mem_image.mp ht₀_mem
        have hn₀_s : n₀ ∈ s := (Finset.mem_filter.mp hn₀_pos).1
        have ht₀_pos : 0 < t₀ := by rw [← hn₀_eq]; exact (Finset.mem_filter.mp hn₀_pos).2
        have ht₀_leM : t₀ ≤ M := by rw [← hn₀_eq]; exact (hYM n₀ hn₀_s).2
        have ht₀_le : ∀ n ∈ spos, t₀ ≤ Y n := fun n hn =>
          Finset.min'_le (spos.image Y) (Y n) (Finset.mem_image_of_mem Y hn)
        have hfilt_t₀ : s.filter (fun n => t₀ ≤ Y n) = spos := by
          ext n
          simp only [spos, Finset.mem_filter]
          constructor
          · intro ⟨hns, hle⟩
            exact ⟨hns, lt_of_lt_of_le ht₀_pos hle⟩
          · intro ⟨hns, hpos⟩
            exact ⟨hns, ht₀_le n (Finset.mem_filter.mpr ⟨hns, hpos⟩)⟩
        set Y' : ℕ → ℝ := fun n => if n ∈ spos then Y n - t₀ else 0
        have hY_split : ∀ n ∈ s, Y n = Y' n + (if n ∈ spos then t₀ else 0) := by
          intro n hn
          dsimp only [Y']
          by_cases hns : n ∈ spos
          · simp only [hns, ↓reduceIte]
            ring
          · have hY0 : Y n = 0 := by
              have hnot : ¬ 0 < Y n := fun hp => hns (Finset.mem_filter.mpr ⟨hn, hp⟩)
              linarith [(hYM n hn).1]
            simp only [hns, ↓reduceIte, add_zero, hY0]
        have hY'_bound : ∀ n ∈ s, 0 ≤ Y' n ∧ Y' n ≤ M - t₀ := by
          intro n hn
          dsimp only [Y']
          by_cases hns : n ∈ spos
          · simp only [hns, ↓reduceIte]
            have h1 := ht₀_le n hns
            have h2 := (hYM n hn).2
            constructor <;> linarith
          · simp only [hns, ↓reduceIte]
            constructor <;> linarith
        have hY'_filt : ∀ t : ℝ, 0 < t → t ≤ M - t₀ →
            s.filter (fun n => t ≤ Y' n) = s.filter (fun n => t + t₀ ≤ Y n) := by
          intro t ht _
          ext n
          simp only [Finset.mem_filter]
          constructor
          · intro ⟨hns, hle⟩
            refine ⟨hns, ?_⟩
            dsimp only [Y'] at hle
            by_cases hnsp : n ∈ spos
            · simp only [hnsp, ↓reduceIte] at hle
              linarith
            · simp only [hnsp, ↓reduceIte] at hle
              linarith
          · intro ⟨hns, hle⟩
            refine ⟨hns, ?_⟩
            have hnsp : n ∈ spos := Finset.mem_filter.mpr ⟨hns, by linarith⟩
            dsimp only [Y']
            simp only [hnsp, ↓reduceIte]
            linarith
        have hY'_thresh : ∀ t : ℝ, 0 < t → t ≤ M - t₀ →
            (∑ n ∈ s.filter (fun n => t ≤ Y' n), a n) ≤
              Kj * (∑ n ∈ s.filter (fun n => t ≤ Y' n), b n) + ej := by
          intro t ht htM
          rw [hY'_filt t ht htM]
          exact hthresh (t + t₀) (by linarith) (by linarith)
        have hssub : s.filter (fun n => 0 < Y' n) ⊂ spos := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨n₀, hn₀_pos, ?_⟩
            simp only [Finset.mem_filter, Y', hn₀_pos, ↓reduceIte, hn₀_eq, sub_self, lt_irrefl,
              and_false, not_false_eq_true]
          · intro n hn
            simp only [Finset.mem_filter, Y'] at hn
            by_contra hnsp
            simp only [hnsp, ↓reduceIte, lt_irrefl] at hn
            exact hn.2
        have hcard' : (s.filter (fun n => 0 < Y' n)).card ≤ m := by
          have hlt : (s.filter (fun n => 0 < Y' n)).card < spos.card := Finset.card_lt_card hssub
          omega
        have hih := ih Y' (M - t₀) hcard' (by linarith) hY'_bound hY'_thresh
        have hstep0 := hthresh t₀ ht₀_pos ht₀_leM
        rw [hfilt_t₀] at hstep0
        have hstep_mul : t₀ * (∑ n ∈ spos, a n) ≤ t₀ * (Kj * (∑ n ∈ spos, b n) + ej) :=
          mul_le_mul_of_nonneg_left hstep0 ht₀_pos.le
        have hsum_a : (∑ n ∈ s, a n * Y n) = (∑ n ∈ s, a n * Y' n) + t₀ * (∑ n ∈ spos, a n) := by
          have h1 : (∑ n ∈ s, a n * Y n) =
              ∑ n ∈ s, (a n * Y' n + (if n ∈ spos then t₀ * a n else 0)) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [hY_split n hn, mul_add]
            congr 1
            by_cases hnsp : n ∈ spos <;> simp only [hnsp, ↓reduceIte, mul_zero]
            ring
          rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.mul_sum]
          have hsf : s.filter (fun n => n ∈ spos) = spos := by
            ext n
            simp only [spos, Finset.mem_filter]
            tauto
          rw [hsf]
        have hsum_b : (∑ n ∈ s, b n * Y n) = (∑ n ∈ s, b n * Y' n) + t₀ * (∑ n ∈ spos, b n) := by
          have h1 : (∑ n ∈ s, b n * Y n) =
              ∑ n ∈ s, (b n * Y' n + (if n ∈ spos then t₀ * b n else 0)) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [hY_split n hn, mul_add]
            congr 1
            by_cases hnsp : n ∈ spos <;> simp only [hnsp, ↓reduceIte, mul_zero]
            ring
          rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.mul_sum]
          have hsf : s.filter (fun n => n ∈ spos) = spos := by
            ext n
            simp only [spos, Finset.mem_filter]
            tauto
          rw [hsf]
        rw [hsum_a, hsum_b]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hY0 : ∀ n ∈ s, Y n = 0 := by
          intro n hn
          have hnot : ¬ 0 < Y n := fun hp => by
            have hmem : n ∈ spos := Finset.mem_filter.mpr ⟨hn, hp⟩
            rw [hne] at hmem
            exact Finset.notMem_empty n hmem
          linarith [(hYM n hn).1]
        have h1 : (∑ n ∈ s, a n * Y n) = 0 :=
          Finset.sum_eq_zero fun n hn => by rw [hY0 n hn, mul_zero]
        have h2 : (∑ n ∈ s, b n * Y n) = 0 :=
          Finset.sum_eq_zero fun n hn => by rw [hY0 n hn, mul_zero]
        rw [h1, h2, mul_zero, zero_add]
        exact mul_nonneg hM hej
  have hpart1 : ∀ j : Fin h,
      (∑ n ∈ X j, a n * y n) ≤ K j * (∑ n ∈ X j, b n * y n) + R j * ε j := by
    intro j
    rcases hlayer j with ⟨_, _, hεj, hRj, hyR, hthresh⟩
    refine hpeel (X j) (K j) (ε j) hεj ((X j).filter (fun n => 0 < y n)).card y (R j)
      (le_refl _) hRj (fun n hn => ⟨le_max_right _ _, hyR n hn⟩) hthresh
  refine ⟨hpart1, ?_⟩
  have hI_diff : (-Δ) - B ≤ ∑ n ∈ I, w n * (H n - G n) := by
    have hrew : (∑ n ∈ I, w n * (H n - G n)) =
        (∑ n ∈ I, w n * H n) - (∑ n ∈ I, w n * G n) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    linarith
  have hPUC : Disjoint (P ∪ U) C := Finset.disjoint_union_left.mpr ⟨hPC, hUC⟩
  have hI_split :
      (∑ n ∈ I, w n * (H n - G n)) =
        ((∑ n ∈ P, a n) - (∑ n ∈ P, b n)) +
        (∑ n ∈ U, w n * (H n - G n)) +
        (∑ n ∈ C, w n * (H n - G n)) := by
    dsimp only [I]
    rw [Finset.sum_union hPUC, Finset.sum_union hPU]
    congr 2
    have hP_eq : (∑ n ∈ P, w n * (H n - G n)) = ∑ n ∈ P, (a n - b n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hPn := hP n hn
      dsimp only [w]
      rw [hPn.1, hPn.2]
      ring
    rw [hP_eq, Finset.sum_sub_distrib]
  have hC_part : (∑ n ∈ C, w n * (H n - G n)) = ∑ j : Fin h, ∑ n ∈ X j, w n * (H n - G n) := by
    symm
    have h1 : (∑ j : Fin h, ∑ n ∈ X j, w n * (H n - G n)) =
        ∑ j : Fin h, ∑ n ∈ C, if d n = j then w n * (H n - G n) else 0 :=
      Finset.sum_congr rfl fun j _ => Finset.sum_filter _ _
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
  have hper_j : ∀ j : Fin h,
      ((∑ n ∈ X j, b n * (H n - k₀ * max (H n) 0 +
          (k₀ - K j) * max (H n) 0 + k * L n - G n)) - R j * ε j) +
        (∑ n ∈ X j, w n * (H n - G n)) ≤ 0 := by
    intro j
    rcases hlayer j with ⟨hkK, _, _, _, _, _⟩
    have hcomb :
        (∑ n ∈ X j, b n * (H n - k₀ * max (H n) 0 +
            (k₀ - K j) * max (H n) 0 + k * L n - G n)) +
          (∑ n ∈ X j, w n * (H n - G n)) ≤
          (∑ n ∈ X j, a n * y n) - K j * (∑ n ∈ X j, b n * y n) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun n hn => ?_
      have hnC : n ∈ C := (Finset.mem_filter.mp hn).1
      rcases hC n hnC with ⟨han, hbn, hGn, hLn0, hLn_min⟩
      have hLnG : L n ≤ G n := le_trans hLn_min (min_le_left _ _)
      have hLnH : L n ≤ max (H n) 0 := le_trans hLn_min (min_le_right _ _)
      have hay : a n * (H n - G n) ≤ a n * y n :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) han
      have hy_plus_L : y n + L n ≤ max (H n) 0 := by
        dsimp only [y]
        by_cases hHG : H n - G n ≤ 0
        · rw [max_eq_right hHG, zero_add]
          exact hLnH
        · have hHG' : 0 ≤ H n - G n := by linarith
          rw [max_eq_left hHG']
          have hHn : 0 ≤ H n := by linarith
          rw [max_eq_left hHn]
          linarith
      have hKy : K j * y n ≤ K j * max (H n) 0 - k * L n := by
        have hKj_nn : 0 ≤ K j := le_trans hk hkK
        have h1 : K j * (y n + L n) ≤ K j * max (H n) 0 :=
          mul_le_mul_of_nonneg_left hy_plus_L hKj_nn
        have h2 : k * L n ≤ K j * L n := mul_le_mul_of_nonneg_right hkK hLn0
        linarith
      have hbKy : b n * (K j * y n) ≤ b n * (K j * max (H n) 0 - k * L n) :=
        mul_le_mul_of_nonneg_left hKy hbn
      have hid :
          b n * (H n - k₀ * max (H n) 0 + (k₀ - K j) * max (H n) 0 + k * L n - G n) +
            w n * (H n - G n) =
            a n * (H n - G n) - b n * (K j * max (H n) 0 - k * L n) := by
        dsimp only [w]
        ring
      rw [hid]
      linarith
    linarith [hcomb, hpart1 j]
  have hsum_j :
      (∑ j : Fin h,
        ((∑ n ∈ X j, b n * (H n - k₀ * max (H n) 0 +
            (k₀ - K j) * max (H n) 0 + k * L n - G n)) - R j * ε j)) +
        (∑ j : Fin h, ∑ n ∈ X j, w n * (H n - G n)) ≤ 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonpos fun j _ => hper_j j
  linarith
