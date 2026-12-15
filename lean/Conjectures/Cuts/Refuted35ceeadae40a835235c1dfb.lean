import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

private def drive (i : ℕ) : ℕ :=
  (if Nat.Prime (2*i+1) then 1 else 0) +
  (if Nat.Prime (2477340-(2*i+1)) then 1 else 0)

private def orbit (t : ℝ) : ℕ → ℝ
  | 0 => t
  | i+1 => (drive i : ℝ) - (orbit t i)^2

private def reach (i : ℕ) (a b : ℝ) : Prop :=
  ∀ y : ℝ, a ≤ y → y ≤ b → ∃ t : ℝ, 8*|orbit t 0| ≤ 1 ∧
    (∀ j ≤ i, |orbit t j| ≤ 2) ∧ |orbit t i| = y

private theorem advance {i : ℕ} {a b c d : ℝ} (h : reach i a b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (_hc : 0 ≤ c) (hd : d ≤ 2)
    (cover : ∀ y : ℝ, c ≤ y → y ≤ d →
      ∃ u : ℝ, |u| = y ∧ a^2 ≤ (drive i : ℝ) - u ∧ (drive i : ℝ) - u ≤ b^2) :
    reach (i+1) c d := by
  intro y hy hy'
  obtain ⟨u, hu, hl, hr⟩ := cover y hy hy'
  have hn := le_trans (sq_nonneg a) hl
  obtain ⟨t, ht, hj, he⟩ := h _ ((Real.le_sqrt ha hn).mpr hl)
    (Real.sqrt_le_iff.mpr ⟨hb, hr⟩)
  have e : |orbit t (i+1)| = y := by
    rw [orbit, ← sq_abs, he, Real.sq_sqrt hn, sub_sub_cancel, hu]
  refine ⟨t, ht, ?_, e⟩
  intro j hj'
  rcases Nat.eq_or_lt_of_le hj' with rfl | hj''
  · exact e.le.trans (hy'.trans hd)
  · exact hj j (Nat.le_of_lt_succ hj'')

private theorem up {i m : ℕ} {a b c d : ℝ} (h : reach i a b)
    (hm : drive i = m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : d ≤ 2)
    (hl : a^2 ≤ (m : ℝ) - d) (hr : (m : ℝ) - c ≤ b^2) : reach (i+1) c d := by
  apply advance h ha hb hc hd
  intro y hy hy'
  rw [hm]
  exact ⟨y, abs_of_nonneg (hc.trans hy), hl.trans (sub_le_sub_left hy' _),
    (sub_le_sub_left hy _).trans hr⟩

private theorem down {i m : ℕ} {a b c d : ℝ} (h : reach i a b)
    (hm : drive i = m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : d ≤ 2)
    (hl : a^2 ≤ (m : ℝ) + c) (hr : (m : ℝ) + d ≤ b^2) : reach (i+1) c d := by
  apply advance h ha hb hc hd
  intro y hy hy'
  rw [hm]
  refine ⟨-y, by rw [abs_neg, abs_of_nonneg (hc.trans hy)], ?_⟩
  rw [sub_neg_eq_add]
  exact ⟨hl.trans (add_le_add_right hy _), (add_le_add_right hy' _).trans hr⟩

private theorem startOrbit : reach 0 0 (1/8) := by
  intro y hy hy'
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [orbit, abs_of_nonneg hy]
    linarith
  · intro j hj
    rw [Nat.eq_zero_of_le_zero hj, orbit, abs_of_nonneg hy]
    linarith
  · rw [orbit, abs_of_nonneg hy]

private def bitP (p : ℕ) : ℕ := if Nat.Prime p then 1 else 0

private theorem evalDrive (i p q a b : ℕ) (hp : 2*i+1 = p) (hq : 2477340-(2*i+1) = q)
    (h : bitP p = a) (g : bitP q = b) : drive i = a+b :=
  congrArg₂ Nat.add ((congrArg bitP hp).trans h) ((congrArg bitP hq).trans g)

private theorem yesP (p : ℕ) (h : Nat.Prime p) : bitP p = 1 := if_pos h
private theorem noP (p : ℕ) (h : ¬ Nat.Prime p) : bitP p = 0 := if_neg h

private theorem step1 : reach 1 (63/64) (1) := by
  apply up (m := 1) startOrbit
  · exact evalDrive 0 1 2477339 0 1 rfl rfl
      (noP _ (by norm_num)) (yesP _ (by norm_num))
  all_goals norm_num

private theorem step2 : reach 2 (0) (155029/5000000) := by
  apply up (m := 1) step1
  · exact evalDrive 1 3 2477337 1 0 rfl rfl
      (yesP _ (by norm_num)) (noP _ (by norm_num))
  all_goals norm_num

private theorem step3 : reach 3 (9990387/10000000) (1) := by
  apply up (m := 1) step2
  · exact evalDrive 2 5 2477335 1 0 rfl rfl
      (yesP _ (by norm_num)) (noP _ (by norm_num))
  all_goals norm_num

private theorem step4 : reach 4 (1) (626201/625000) := by
  apply up (m := 2) step3
  · exact evalDrive 3 7 2477333 1 1 rfl rfl
      (yesP _ (by norm_num)) (yesP _ (by norm_num))
  all_goals norm_num

private theorem step5 : reach 5 (1) (2509617/2500000) := by
  apply down (m := 0) step4
  · exact evalDrive 4 9 2477331 0 0 rfl rfl
      (noP _ (by norm_num)) (noP _ (by norm_num))
  all_goals norm_num

private theorem step6 : reach 6 (9922917/10000000) (1) := by
  apply up (m := 2) step5
  · exact evalDrive 5 11 2477329 1 1 rfl rfl
      (yesP _ (by norm_num)) (yesP _ (by norm_num))
  all_goals norm_num

private theorem step7 : reach 7 (1) (10153571/10000000) := by
  apply up (m := 2) step6
  · exact evalDrive 6 13 2477327 1 1 rfl rfl
      (yesP _ (by norm_num)) (yesP _ (by norm_num))
  all_goals norm_num

private theorem step8 : reach 8 (1) (20619/20000) := by
  apply down (m := 0) step7
  · exact evalDrive 7 15 2477325 0 0 rfl rfl
      (noP _ (by norm_num)) (noP _ (by norm_num))
  all_goals norm_num

private theorem step9 : reach 9 (0) (628579/10000000) := by
  apply down (m := 1) step8
  · exact evalDrive 8 17 2477323 1 0 rfl rfl
      (yesP _ (by norm_num)) (noP _ (by norm_num))
  all_goals norm_num

private theorem step10 : reach 10 (9960489/10000000) (1) := by
  apply up (m := 1) step9
  · exact evalDrive 9 19 2477321 1 0 rfl rfl
      (yesP _ (by norm_num)) (noP _ (by norm_num))
  all_goals norm_num

private theorem step11 : reach 11 (1984227/2000000) (1) := by
  apply down (m := 0) step10
  · exact evalDrive 10 21 2477319 0 0 rfl rfl
      (noP _ (by norm_num)) (noP _ (by norm_num))
  all_goals norm_num

private theorem step12 : reach 12 (1) (2539277/2500000) := by
  apply up (m := 2) step11
  · exact evalDrive 11 23 2477317 1 1 rfl rfl
      (yesP _ (by norm_num)) (yesP _ (by norm_num))
  all_goals norm_num

private theorem step13 : reach 13 (1) (2579171/2500000) := by
  apply down (m := 0) step12
  · exact evalDrive 12 25 2477315 0 0 rfl rfl
      (noP _ (by norm_num)) (noP _ (by norm_num))
  all_goals norm_num

private theorem step14 : reach 14 (1) (2660849/2500000) := by
  apply down (m := 0) step13
  · exact evalDrive 13 27 2477313 0 0 rfl rfl
      (noP _ (by norm_num)) (noP _ (by norm_num))
  all_goals norm_num

private theorem step15 : reach 15 (8671813/10000000) (1) := by
  apply up (m := 2) step14
  · exact evalDrive 14 29 2477311 1 1 rfl rfl
      (yesP _ (by norm_num)) (yesP _ (by norm_num))
  all_goals norm_num

private theorem step16 : reach 16 (1) (2495993/2000000) := by
  apply up (m := 2) step15
  · exact evalDrive 15 31 2477309 1 1 rfl rfl
      (yesP _ (by norm_num)) (yesP _ (by norm_num))
  all_goals norm_num

private theorem step17 : reach 17 (1) (1946869/1250000) := by
  apply down (m := 0) step16
  · exact evalDrive 16 33 2477307 0 0 rfl rfl
      (noP _ (by norm_num)) (noP _ (by norm_num))
  all_goals norm_num

private theorem step18 : reach 18 (1) (2) := by
  apply down (m := 0) step17
  · exact evalDrive 17 35 2477305 0 0 rfl rfl
      (noP _ (by norm_num)) (noP _ (by norm_num))
  all_goals norm_num

private theorem step19 : reach 19 (0) (2) := by
  apply down (m := 1) step18
  · exact evalDrive 18 37 2477303 1 0 rfl rfl
      (yesP _ (by norm_num)) (noP _ (by norm_num))
  all_goals norm_num

theorem Conjectures.Cuts.Refuted35ceeadae40a835235c1dfb : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let A := fun i : ℕ => Nat.Prime (2*i+1)
        let B := fun i : ℕ => Nat.Prime (n-(2*i+1))
        let Z := fun i : ℕ => (if A i then 1 else 0 : ℕ)+(if B i then 1 else 0)
        ∀ x : ℕ → ℝ, 8*|x 0| ≤ 1 →
          (∀ i < k^3, x (i+1) = (Z i:ℝ) - (x i)^2) →
          ∃ j ≤ k^3, 2 < |x j|) := by
  intro H
  have tail : ∀ i ≥ 19, reach i 0 2 := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact step19
    | succ i _ ih =>
      have hz : drive i ≤ 2 := by
        unfold drive
        split <;> split <;> norm_num
      apply down (m := drive i) ih rfl
      all_goals norm_num
      exact_mod_cast (show drive i + 2 ≤ 4 by omega)
  obtain ⟨t, ht, hj, _⟩ := tail (21^3) (by norm_num) 0 le_rfl (by norm_num)
  obtain ⟨j, hle, hgt⟩ := H 21 (by norm_num) 2477340 (by norm_num) (by norm_num)
    ⟨1238670, by norm_num⟩ (orbit t) ht (fun i _ => by rw [orbit]; rfl)
  exact (hj j hle).not_gt hgt

