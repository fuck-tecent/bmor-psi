import Mathlib

namespace SharpPrefixPricesHelper

private lemma interleave_le {B : ℕ → ℝ} (hB0 : B 0 = 0) (hBm : Monotone B)
    {w1 w2 : ℕ → ℝ} :
    ∀ n k l : ℕ, k + l = n →
    ∀ (a : Fin k → ℕ) (b : Fin l → ℕ), StrictMono a → StrictMono b →
    (∀ i j, a i ≠ b j) →
    (∀ i < k, 0 ≤ w1 i) → (∀ j < l, 0 ≤ w2 j) →
    (∀ i ≤ k, ∑ h ∈ Finset.range i, w1 h ≤ B i) →
    (∀ j ≤ l, ∑ h ∈ Finset.range j, w2 h ≤ B j) →
    (∑ i : Fin k, w1 i.val) * (∑ j : Fin l, w2 j.val) ≤
    (∑ i : Fin k, w1 i.val * B (Finset.univ.filter fun j => b j < a i).card) +
    (∑ j : Fin l, w2 j.val * B (Finset.univ.filter fun i => a i < b j).card) := by
  intro n
  induction n with
  | zero =>
    intro k l hkl a b _ _ _ _ _ _ _
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    subst hk; subst hl
    simp
  | succ n ih =>
    intro k l hkl a b ha hb hne hw1 hw2 hB1 hB2
    have hBnn : ∀ m : ℕ, 0 ≤ B m := fun m => hB0 ▸ hBm (Nat.zero_le m)
    cases k with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_mul, zero_add]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hw2 j.val j.isLt) (hBnn _)
    | succ k =>
      cases l with
      | zero =>
        simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (hw1 i.val i.isLt) (hBnn _)
      | succ l =>
        have hne_last := hne (Fin.last k) (Fin.last l)
        rcases lt_or_gt_of_ne hne_last with hlt | hgt
        · -- a (last k) < b (last l)
          have hall : ∀ i : Fin (k + 1), a i < b (Fin.last l) := fun i =>
            lt_of_le_of_lt (ha.monotone (Fin.le_last i)) hlt
          have hcard_last :
              (Finset.univ.filter fun i : Fin (k + 1) => a i < b (Fin.last l)).card = k + 1 := by
            rw [Finset.filter_true_of_mem (fun i _ => hall i), Finset.card_univ, Fintype.card_fin]
          have hcard_a : ∀ i : Fin (k + 1),
              (Finset.univ.filter fun j : Fin (l + 1) => b j < a i).card =
              (Finset.univ.filter fun j : Fin l => b j.castSucc < a i).card := by
            intro i
            refine Finset.card_bij (fun j hj => ⟨j.val, ?_⟩) ?_ ?_ ?_
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hne_j : j ≠ Fin.last l := by
                intro heq; subst heq; exact absurd (lt_trans hj (hall i)) (lt_irrefl _)
              exact lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hne_j (Fin.ext h))
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact hj
            · intro j1 _ j2 _ h
              exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact ⟨j.castSucc, by simp [hj], Fin.ext rfl⟩
          have hih := ih (k + 1) l (by omega) a (fun j => b j.castSucc) ha
            (hb.comp Fin.strictMono_castSucc) (fun i j => hne i j.castSucc)
            hw1 (fun j hj => hw2 j (Nat.lt_succ_of_lt hj))
            hB1 (fun j hj => hB2 j (Nat.le_succ_of_le hj))
          rw [Fin.sum_univ_castSucc (f := fun j : Fin (l + 1) => w2 j.val),
              Fin.sum_univ_castSucc (f := fun j : Fin (l + 1) =>
                w2 j.val * B (Finset.univ.filter fun i => a i < b j).card)]
          simp only [Fin.val_castSucc, Fin.val_last, hcard_last]
          have hsum_eq :
              (∑ i : Fin (k + 1), w1 i.val * B (Finset.univ.filter fun j : Fin (l + 1) => b j < a i).card) =
              (∑ i : Fin (k + 1), w1 i.val * B (Finset.univ.filter fun j : Fin l => b j.castSucc < a i).card) :=
            Finset.sum_congr rfl fun i _ => by rw [hcard_a i]
          rw [hsum_eq]
          have hpref1 : ∑ i : Fin (k + 1), w1 i.val ≤ B (k + 1) := by
            have := hB1 (k + 1) (le_refl _)
            rwa [← Fin.sum_univ_eq_sum_range] at this
          have hlast_le : (∑ i : Fin (k + 1), w1 i.val) * w2 l ≤ w2 l * B (k + 1) := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hpref1 (hw2 l (Nat.lt_succ_self l))
          linarith
        · -- b (last l) < a (last k)
          have hall : ∀ j : Fin (l + 1), b j < a (Fin.last k) := fun j =>
            lt_of_le_of_lt (hb.monotone (Fin.le_last j)) hgt
          have hcard_last :
              (Finset.univ.filter fun j : Fin (l + 1) => b j < a (Fin.last k)).card = l + 1 := by
            rw [Finset.filter_true_of_mem (fun j _ => hall j), Finset.card_univ, Fintype.card_fin]
          have hcard_b : ∀ j : Fin (l + 1),
              (Finset.univ.filter fun i : Fin (k + 1) => a i < b j).card =
              (Finset.univ.filter fun i : Fin k => a i.castSucc < b j).card := by
            intro j
            refine Finset.card_bij (fun i hi => ⟨i.val, ?_⟩) ?_ ?_ ?_
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have hne_i : i ≠ Fin.last k := by
                intro heq; subst heq; exact absurd (lt_trans hi (hall j)) (lt_irrefl _)
              exact lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hne_i (Fin.ext h))
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact hi
            · intro i1 _ i2 _ h
              exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact ⟨i.castSucc, by simp [hi], Fin.ext rfl⟩
          have hih := ih k (l + 1) (by omega) (fun i => a i.castSucc) b
            (ha.comp Fin.strictMono_castSucc) hb (fun i j => hne i.castSucc j)
            (fun i hi => hw1 i (Nat.lt_succ_of_lt hi)) hw2
            (fun i hi => hB1 i (Nat.le_succ_of_le hi)) hB2
          rw [Fin.sum_univ_castSucc (f := fun i : Fin (k + 1) => w1 i.val),
              Fin.sum_univ_castSucc (f := fun i : Fin (k + 1) =>
                w1 i.val * B (Finset.univ.filter fun j => b j < a i).card)]
          simp only [Fin.val_castSucc, Fin.val_last, hcard_last]
          have hsum_eq :
              (∑ j : Fin (l + 1), w2 j.val * B (Finset.univ.filter fun i : Fin (k + 1) => a i < b j).card) =
              (∑ j : Fin (l + 1), w2 j.val * B (Finset.univ.filter fun i : Fin k => a i.castSucc < b j).card) :=
            Finset.sum_congr rfl fun j _ => by rw [hcard_b j]
          rw [hsum_eq]
          have hpref2 : ∑ j : Fin (l + 1), w2 j.val ≤ B (l + 1) := by
            have := hB2 (l + 1) (le_refl _)
            rwa [← Fin.sum_univ_eq_sum_range] at this
          have hlast_le : w1 k * (∑ j : Fin (l + 1), w2 j.val) ≤ w1 k * B (l + 1) :=
            mul_le_mul_of_nonneg_left hpref2 (hw1 k (Nat.lt_succ_self k))
          linarith

private lemma abel_sum (d c : ℕ → ℝ) :
    ∀ m : ℕ,
    ∑ i ∈ Finset.range (m + 1), d i * c i =
    (∑ h ∈ Finset.range (m + 1), d h) * c m -
    ∑ i ∈ Finset.range m, (∑ h ∈ Finset.range (i + 1), d h) * (c (i + 1) - c i) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (f := fun i => d i * c i), ih,
        Finset.sum_range_succ (f := fun i => (∑ h ∈ Finset.range (i + 1), d h) * (c (i + 1) - c i)),
        Finset.sum_range_succ (f := d) (m + 1)]
    ring

private lemma counterexample :
    let pref := fun (w : ℕ → ℕ → ℝ) (k i : ℕ) => ∑ h ∈ Finset.range i, w k h
    let data := fun (A B : ℕ → ℝ) (w : ℕ → ℕ → ℝ) => Monotone B ∧ B 0=0 ∧
     ∀ k, 0 ≤ A k ∧ A k ≤ B k ∧ pref w k k = A k ∧ ∀ i < k, 0 ≤ w k i
    let valid := fun (A B : ℕ → ℝ) (w : ℕ → ℕ → ℝ) =>
     ∀ (k l : ℕ) (a : Fin k → ℕ) (b : Fin l → ℕ), StrictMono a → StrictMono b →
     (∀ i j, a i ≠ b j) → A k*A l ≤
     (∑ i, w k i.val*B (Finset.univ.filter fun j => b j < a i).card) +
     (∑ j, w l j.val*B (Finset.univ.filter fun i => a i < b j).card)
    let ok := fun (B : ℕ → ℝ) (w : ℕ → ℕ → ℝ) => ∀ k i : ℕ, i ≤ k → pref w k i ≤ B i
    let hit := fun A B : ℕ → ℝ => ∃ k, 0 < A k ∧ A k=B k
    ∃ A B w, data A B w ∧ ¬hit A B ∧ valid A B w ∧ ¬ok B w := by
  let A : ℕ → ℝ := fun k => if k = 2 then 3 else 0
  let B : ℕ → ℝ := fun n => if n = 0 then 0 else if n = 1 then 1 else 10
  let w : ℕ → ℕ → ℝ := fun k i =>
    if k = 2 then (if i = 0 then 2 else if i = 1 then 1 else 0) else 0
  refine ⟨A, B, w, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, by simp [B], ?_⟩
    · intro x y hxy
      dsimp [B]
      split_ifs <;> first | omega | norm_num
    · intro k
      by_cases hk : k = 2
      · subst hk
        refine ⟨by norm_num [A], by norm_num [A, B], ?_, ?_⟩
        · simp [A, w, Finset.sum_range_succ]
          norm_num
        · intro i _
          dsimp [w]
          split_ifs <;> norm_num
      · refine ⟨by simp [A, hk], ?_, ?_, ?_⟩
        · dsimp [A, B]
          rw [if_neg hk]
          split_ifs <;> norm_num
        · simp [A, w, hk]
        · intro i _
          simp [w, hk]
  · rintro ⟨k, hpos, heq⟩
    by_cases hk : k = 2
    · subst hk; norm_num [A, B] at heq
    · simp [A, hk] at hpos
  · intro k l a b ha hb hne
    have hBnn : ∀ m : ℕ, 0 ≤ B m := by
      intro m; dsimp [B]; split_ifs <;> norm_num
    have hwnn : ∀ m i : ℕ, 0 ≤ w m i := by
      intro m i; dsimp [w]; split_ifs <;> norm_num
    by_cases hkl : k = 2 ∧ l = 2
    · rcases hkl with ⟨rfl, rfl⟩
      have ha01 : a 0 < a 1 := ha (by decide : (0 : Fin 2) < 1)
      have hb01 : b 0 < b 1 := hb (by decide : (0 : Fin 2) < 1)
      have h00 : a 0 ≠ b 0 := hne 0 0
      have h01 : a 0 ≠ b 1 := hne 0 1
      have h10 : a 1 ≠ b 0 := hne 1 0
      have h11 : a 1 ≠ b 1 := hne 1 1
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one]
      have hA : A 2 * A 2 = 9 := by norm_num [A]
      have hw0 : w 2 0 = 2 := by norm_num [w]
      have hw1 : w 2 1 = 1 := by norm_num [w]
      rw [hA, hw0, hw1]
      have hcard_ge1 : ∀ (c : ℕ), 1 ≤ c → (1 : ℝ) ≤ B c := by
        intro c hc; dsimp [B]; split_ifs <;> first | omega | norm_num
      have hcard_eq2 : B 2 = 10 := by norm_num [B]
      have hB_nonneg : ∀ c, (0 : ℝ) ≤ B c := hBnn
      rcases lt_or_gt_of_ne h00 with h_a0_b0 | h_b0_a0
      · -- a 0 < b 0
        have hb0_ge1 : 1 ≤ (Finset.univ.filter fun i : Fin 2 => a i < b 0).card :=
          Finset.card_pos.mpr ⟨0, by simp [h_a0_b0]⟩
        rcases lt_or_gt_of_ne h10 with h_a1_b0 | h_b0_a1
        · -- a 0 < a 1 < b 0 < b 1
          have hb0_eq2 : (Finset.univ.filter fun i : Fin 2 => a i < b 0).card = 2 := by
            rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
            intro i _; fin_cases i <;> assumption
          have hb1_eq2 : (Finset.univ.filter fun i : Fin 2 => a i < b 1).card = 2 := by
            rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
            intro i _; fin_cases i <;> simp <;> omega
          rw [hb0_eq2, hb1_eq2, hcard_eq2]
          have := hB_nonneg (Finset.univ.filter fun j : Fin 2 => b j < a 0).card
          have := hB_nonneg (Finset.univ.filter fun j : Fin 2 => b j < a 1).card
          linarith
        · -- a 0 < b 0 < a 1
          have ha1_ge1 : 1 ≤ (Finset.univ.filter fun j : Fin 2 => b j < a 1).card :=
            Finset.card_pos.mpr ⟨0, by simp [h_b0_a1]⟩
          rcases lt_or_gt_of_ne h11 with h_a1_b1 | h_b1_a1
          · -- a 0 < b 0 < a 1 < b 1
            have hb1_eq2 : (Finset.univ.filter fun i : Fin 2 => a i < b 1).card = 2 := by
              rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
              intro i _; fin_cases i <;> simp <;> omega
            rw [hb1_eq2, hcard_eq2]
            have := hB_nonneg (Finset.univ.filter fun j : Fin 2 => b j < a 0).card
            have := hcard_ge1 _ ha1_ge1
            have := hcard_ge1 _ hb0_ge1
            linarith
          · -- a 0 < b 0 < b 1 < a 1
            have ha1_eq2 : (Finset.univ.filter fun j : Fin 2 => b j < a 1).card = 2 := by
              rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
              intro j _; fin_cases j <;> simp <;> omega
            rw [ha1_eq2, hcard_eq2]
            have := hB_nonneg (Finset.univ.filter fun j : Fin 2 => b j < a 0).card
            have := hcard_ge1 _ hb0_ge1
            have := hB_nonneg (Finset.univ.filter fun i : Fin 2 => a i < b 1).card
            linarith
      · -- b 0 < a 0 (symmetric)
        have ha0_ge1 : 1 ≤ (Finset.univ.filter fun j : Fin 2 => b j < a 0).card :=
          Finset.card_pos.mpr ⟨0, by simp [h_b0_a0]⟩
        rcases lt_or_gt_of_ne h01 with h_a0_b1 | h_b1_a0
        · -- b 0 < a 0 < b 1
          have hb1_ge1 : 1 ≤ (Finset.univ.filter fun i : Fin 2 => a i < b 1).card :=
            Finset.card_pos.mpr ⟨0, by simp [h_a0_b1]⟩
          rcases lt_or_gt_of_ne h11 with h_a1_b1 | h_b1_a1
          · -- b 0 < a 0 < a 1 < b 1
            have hb1_eq2 : (Finset.univ.filter fun i : Fin 2 => a i < b 1).card = 2 := by
              rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
              intro i _; fin_cases i <;> simp <;> omega
            rw [hb1_eq2, hcard_eq2]
            have := hcard_ge1 _ ha0_ge1
            have := hB_nonneg (Finset.univ.filter fun j : Fin 2 => b j < a 1).card
            have := hB_nonneg (Finset.univ.filter fun i : Fin 2 => a i < b 0).card
            linarith
          · -- b 0 < a 0 < b 1 < a 1
            have ha1_eq2 : (Finset.univ.filter fun j : Fin 2 => b j < a 1).card = 2 := by
              rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
              intro j _; fin_cases j <;> simp <;> omega
            rw [ha1_eq2, hcard_eq2]
            have := hcard_ge1 _ ha0_ge1
            have := hB_nonneg (Finset.univ.filter fun i : Fin 2 => a i < b 0).card
            have := hcard_ge1 _ hb1_ge1
            linarith
        · -- b 0 < b 1 < a 0 < a 1
          have ha0_eq2 : (Finset.univ.filter fun j : Fin 2 => b j < a 0).card = 2 := by
            rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
            intro j _; fin_cases j <;> simp <;> omega
          have ha1_eq2 : (Finset.univ.filter fun j : Fin 2 => b j < a 1).card = 2 := by
            rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
            intro j _; fin_cases j <;> simp <;> omega
          rw [ha0_eq2, ha1_eq2, hcard_eq2]
          have := hB_nonneg (Finset.univ.filter fun i : Fin 2 => a i < b 0).card
          have := hB_nonneg (Finset.univ.filter fun i : Fin 2 => a i < b 1).card
          linarith
    · have hzero : A k * A l = 0 := by
        dsimp [A]
        split_ifs <;> simp_all
      rw [hzero]
      exact add_nonneg
        (Finset.sum_nonneg fun i _ => mul_nonneg (hwnn k i.val) (hBnn _))
        (Finset.sum_nonneg fun j _ => mul_nonneg (hwnn l j.val) (hBnn _))
  · intro hok
    have h21 := hok 2 1 (by omega)
    simp [w, B] at h21

end SharpPrefixPricesHelper

theorem Conjectures.TwinPrimes.SharpPrefixPricesForAnInterleaving :
    (by
  classical
  exact
    let pref := fun (w : ℕ → ℕ → ℝ) (k i : ℕ) => ∑ h ∈ Finset.range i, w k h
    let data := fun (A B : ℕ → ℝ) (w : ℕ → ℕ → ℝ) => Monotone B ∧ B 0=0 ∧
     ∀ k, 0 ≤ A k ∧ A k ≤ B k ∧ pref w k k = A k ∧ ∀ i < k, 0 ≤ w k i
    let valid := fun (A B : ℕ → ℝ) (w : ℕ → ℕ → ℝ) =>
     ∀ (k l : ℕ) (a : Fin k → ℕ) (b : Fin l → ℕ), StrictMono a → StrictMono b →
     (∀ i j, a i ≠ b j) → A k*A l ≤
     (∑ i, w k i.val*B (Finset.univ.filter fun j => b j < a i).card) +
     (∑ j, w l j.val*B (Finset.univ.filter fun i => a i < b j).card)
    let ok := fun (B : ℕ → ℝ) (w : ℕ → ℕ → ℝ) => ∀ k i : ℕ, i ≤ k → pref w k i ≤ B i
    let hit := fun A B : ℕ → ℝ => ∃ k, 0 < A k ∧ A k=B k
    (∀ A B w, data A B w → hit A B →
     let v := fun k i => min (A k) (B (i+1))-min (A k) (B i)
     (valid A B w ↔ ok B w) ∧ data A B v ∧ valid A B v ∧
     (valid A B w → ∀ (k : ℕ) (c : ℕ → ℝ), Monotone c →
      let cost := fun d : ℕ → ℕ → ℝ => ∑ i ∈ Finset.range k, d k i*c i
      cost v ≤ cost w ∧ (cost v = cost w ↔ (∀ i : ℕ, i+1 < k → c i < c (i+1) → pref w k (i+1)=min (A k) (B (i+1)))))) ∧
    ∃ A B w, data A B w ∧ ¬hit A B ∧ valid A B w ∧ ¬ok B w) := by
  classical
  refine ⟨?_, SharpPrefixPricesHelper.counterexample⟩
  intro A B w hdata hhit
  rcases hdata with ⟨hBm, hB0, hAk⟩
  dsimp only at hAk
  rcases hhit with ⟨k0, hA0pos, hA0eq⟩
  let v : ℕ → ℕ → ℝ := fun k i => min (A k) (B (i + 1)) - min (A k) (B i)
  have hv_pref : ∀ k i : ℕ, ∑ h ∈ Finset.range i, v k h = min (A k) (B i) := by
    intro k i
    induction i with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, hB0]
      exact (min_eq_right (hAk k).1).symm
    | succ i ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [v]
      ring
  have hok_imp_valid : ∀ (u : ℕ → ℕ → ℝ),
      (∀ k, 0 ≤ A k ∧ A k ≤ B k ∧ (∑ h ∈ Finset.range k, u k h) = A k ∧ ∀ i < k, 0 ≤ u k i) →
      (∀ k i : ℕ, i ≤ k → ∑ h ∈ Finset.range i, u k h ≤ B i) →
      ∀ (k l : ℕ) (a : Fin k → ℕ) (b : Fin l → ℕ), StrictMono a → StrictMono b →
      (∀ i j, a i ≠ b j) → A k * A l ≤
      (∑ i, u k i.val * B (Finset.univ.filter fun j => b j < a i).card) +
      (∑ j, u l j.val * B (Finset.univ.filter fun i => a i < b j).card) := by
    intro u hu hok k l a b ha hb hne
    have hk_eq : ∑ i : Fin k, u k i.val = A k := by
      rw [Fin.sum_univ_eq_sum_range]; exact (hu k).2.2.1
    have hl_eq : ∑ j : Fin l, u l j.val = A l := by
      rw [Fin.sum_univ_eq_sum_range]; exact (hu l).2.2.1
    rw [← hk_eq, ← hl_eq]
    exact SharpPrefixPricesHelper.interleave_le hB0 hBm (k + l) k l rfl a b ha hb hne
      (hu k).2.2.2 (hu l).2.2.2 (hok k) (hok l)
  have hvalid_iff :
      (∀ (k l : ℕ) (a : Fin k → ℕ) (b : Fin l → ℕ), StrictMono a → StrictMono b →
       (∀ i j, a i ≠ b j) → A k * A l ≤
       (∑ i, w k i.val * B (Finset.univ.filter fun j => b j < a i).card) +
       (∑ j, w l j.val * B (Finset.univ.filter fun i => a i < b j).card)) ↔
      (∀ k i : ℕ, i ≤ k → ∑ h ∈ Finset.range i, w k h ≤ B i) := by
    constructor
    · intro hval k i hik
      let a : Fin k → ℕ := fun m => if m.val < i then m.val else m.val + k0
      let b : Fin k0 → ℕ := fun j => i + j.val
      have ha : StrictMono a := by
        intro x y hxy
        dsimp [a]
        split_ifs <;> omega
      have hb : StrictMono b := by
        intro x y hxy
        dsimp [b]
        omega
      have hne : ∀ x y, a x ≠ b y := by
        intro x y
        dsimp [a, b]
        split_ifs <;> omega
      have hv := hval k k0 a b ha hb hne
      have hsum_a :
          (∑ m : Fin k, w k m.val * B (Finset.univ.filter fun j : Fin k0 => b j < a m).card) =
          (A k - ∑ h ∈ Finset.range i, w k h) * A k0 := by
        have hterm : ∀ m : Fin k,
            w k m.val * B (Finset.univ.filter fun j : Fin k0 => b j < a m).card =
            if m.val < i then 0 else w k m.val * A k0 := by
          intro m
          by_cases hm : m.val < i
          · rw [if_pos hm]
            have hemp : (Finset.univ.filter fun j : Fin k0 => b j < a m) = ∅ := by
              ext j; simp [a, b, hm]; omega
            rw [hemp, Finset.card_empty, hB0, mul_zero]
          · rw [if_neg hm]
            have hfull : (Finset.univ.filter fun j : Fin k0 => b j < a m) = Finset.univ := by
              ext j; simp [a, b, hm]; omega
            rw [hfull, Finset.card_univ, Fintype.card_fin, ← hA0eq]
        rw [Finset.sum_congr rfl fun m _ => hterm m]
        have hsplit :
            (∑ m : Fin k, if m.val < i then w k m.val * A k0 else 0) +
            (∑ m : Fin k, if m.val < i then 0 else w k m.val * A k0) =
            ∑ m : Fin k, w k m.val * A k0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs <;> ring
        have htot : ∑ m : Fin k, w k m.val * A k0 = A k * A k0 := by
          rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range, (hAk k).2.2.1]
        have hfirst :
            (∑ m : Fin k, if m.val < i then w k m.val * A k0 else 0) =
            (∑ h ∈ Finset.range i, w k h) * A k0 := by
          rw [Fin.sum_univ_eq_sum_range (f := fun m => if m < i then w k m * A k0 else 0),
              ← Finset.sum_filter]
          have hflt : (Finset.range k).filter (fun m => m < i) = Finset.range i := by
            ext m; simp; omega
          rw [hflt, ← Finset.sum_mul]
        linarith
      have hsum_b :
          (∑ j : Fin k0, w k0 j.val * B (Finset.univ.filter fun m : Fin k => a m < b j).card) =
          A k0 * B i := by
        have hcard : ∀ j : Fin k0,
            (Finset.univ.filter fun m : Fin k => a m < b j).card = i := by
          intro j
          have heq :
              (Finset.univ.filter fun m : Fin k => a m < b j) =
              Finset.univ.filter fun m : Fin k => m.val < i := by
            ext m; simp [a, b]; split_ifs <;> omega
          rw [heq]
          refine (Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_).trans (Finset.card_range i)
          · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm; exact Finset.mem_range.mpr hm
          · intro m1 _ m2 _ h; exact Fin.ext h
          · intro m hm
            have hm' : m < i := Finset.mem_range.mp hm
            exact ⟨⟨m, lt_of_lt_of_le hm' hik⟩, by simp [hm'], rfl⟩
        rw [Finset.sum_congr rfl fun j _ => by rw [hcard j], ← Finset.sum_mul,
            Fin.sum_univ_eq_sum_range, (hAk k0).2.2.1]
      rw [hsum_a, hsum_b] at hv
      nlinarith
    · exact hok_imp_valid w hAk
  have hv_Ak : ∀ k, 0 ≤ A k ∧ A k ≤ B k ∧ (∑ h ∈ Finset.range k, v k h) = A k ∧ ∀ i < k, 0 ≤ v k i := by
    intro k
    refine ⟨(hAk k).1, (hAk k).2.1, ?_, ?_⟩
    · rw [hv_pref k k, min_eq_left (hAk k).2.1]
    · intro i _
      dsimp [v]
      have : min (A k) (B i) ≤ min (A k) (B (i + 1)) :=
        min_le_min_left (A k) (hBm (Nat.le_succ i))
      linarith
  have hv_ok : ∀ k i : ℕ, i ≤ k → ∑ h ∈ Finset.range i, v k h ≤ B i := by
    intro k i _
    rw [hv_pref k i]
    exact min_le_right _ _
  refine ⟨hvalid_iff, ⟨hBm, hB0, hv_Ak⟩, hok_imp_valid v hv_Ak hv_ok, ?_⟩
  intro hval k c hc
  have hok : ∀ k' i : ℕ, i ≤ k' → ∑ h ∈ Finset.range i, w k' h ≤ B i := hvalid_iff.mp hval
  have hpref_le : ∀ i ≤ k, ∑ h ∈ Finset.range i, w k h ≤ min (A k) (B i) := by
    intro i hik
    refine le_min ?_ (hok k i hik)
    rw [← (hAk k).2.2.1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hik)
      fun h hh _ => (hAk k).2.2.2 h (Finset.mem_range.mp hh)
  cases k with
  | zero =>
    simp
  | succ m =>
    have hdiff :
        (∑ i ∈ Finset.range (m + 1), w (m + 1) i * c i) -
        (∑ i ∈ Finset.range (m + 1), v (m + 1) i * c i) =
        ∑ i ∈ Finset.range m,
          (min (A (m + 1)) (B (i + 1)) - ∑ h ∈ Finset.range (i + 1), w (m + 1) h) *
          (c (i + 1) - c i) := by
      have h1 := SharpPrefixPricesHelper.abel_sum (fun i => w (m + 1) i - v (m + 1) i) c m
      have hL :
          ∑ i ∈ Finset.range (m + 1), (w (m + 1) i - v (m + 1) i) * c i =
          (∑ i ∈ Finset.range (m + 1), w (m + 1) i * c i) -
          (∑ i ∈ Finset.range (m + 1), v (m + 1) i * c i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have htot : ∑ h ∈ Finset.range (m + 1), (w (m + 1) h - v (m + 1) h) = 0 := by
        rw [Finset.sum_sub_distrib, (hAk (m + 1)).2.2.1, (hv_Ak (m + 1)).2.2.1, sub_self]
      rw [hL, htot, zero_mul, zero_sub] at h1
      rw [h1, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_sub_distrib, hv_pref (m + 1) (i + 1)]
      ring
    have hterm_nn : ∀ i ∈ Finset.range m,
        0 ≤ (min (A (m + 1)) (B (i + 1)) - ∑ h ∈ Finset.range (i + 1), w (m + 1) h) *
            (c (i + 1) - c i) := by
      intro i hi
      have him : i + 1 ≤ m + 1 := by have := Finset.mem_range.mp hi; omega
      exact mul_nonneg (sub_nonneg.mpr (hpref_le (i + 1) him)) (sub_nonneg.mpr (hc (Nat.le_succ i)))
    have hle :
        (∑ i ∈ Finset.range (m + 1), v (m + 1) i * c i) ≤
        (∑ i ∈ Finset.range (m + 1), w (m + 1) i * c i) := by
      have hnn := Finset.sum_nonneg hterm_nn
      linarith
    refine ⟨hle, ?_⟩
    constructor
    · intro heq i hi hci
      have hsum0 :
          ∑ j ∈ Finset.range m,
            (min (A (m + 1)) (B (j + 1)) - ∑ h ∈ Finset.range (j + 1), w (m + 1) h) *
            (c (j + 1) - c j) = 0 := by linarith
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 i
        (Finset.mem_range.mpr (by omega))
      rcases mul_eq_zero.mp hj0 with h1 | h2
      · linarith
      · linarith
    · intro hall
      dsimp only at hall
      have hsum0 :
          ∑ j ∈ Finset.range m,
            (min (A (m + 1)) (B (j + 1)) - ∑ h ∈ Finset.range (j + 1), w (m + 1) h) *
            (c (j + 1) - c j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjm : j + 1 < m + 1 := by have := Finset.mem_range.mp hj; omega
        rcases eq_or_lt_of_le (hc (Nat.le_succ j)) with hceq | hclt
        · rw [hceq, sub_self, mul_zero]
        · rw [hall j hjm hclt, sub_self, zero_mul]
      linarith
