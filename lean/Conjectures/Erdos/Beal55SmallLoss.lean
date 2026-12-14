import Mathlib
import Conjectures.Erdos.Beal55FourSplittingCounts
namespace Small55

open scoped Classical

theorem inclusion (P : Finset ℕ) (_hp : ∀ p ∈ P, p.Prime) (bad : ℕ → Prop) [DecidablePred bad] (D E : ℝ)
    (hh : ∀ a b : Bool,
      |(((P.filter fun p => 7 ≤ p ∧ bad p ∧ (a = true → p % 3 = 1) ∧
        (b = true → p % 5 = 1 ∨ p % 5 = 4)).card : ℝ) -
        D / ((if a then 2 else 1) * (if b then 2 else 1)))| ≤ E) :
    (((P.filter fun p => 7 ≤ p ∧ (p % 3 = 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)) ∧
      bad p).card : ℝ)) ≤ D / 4 + 4 * E := by
  let cnt (a b : Bool) : ℝ := ((P.filter fun p => 7 ≤ p ∧ bad p ∧
    (a = true → p % 3 = 1) ∧ (b = true → p % 5 = 1 ∨ p % 5 = 4)).card : ℝ)
  change ∀ a b : Bool, |cnt a b - D / ((if a then 2 else 1) * (if b then 2 else 1))| ≤ E at hh
  refine le_trans (b := cnt false false - cnt true false - cnt false true + cnt true true) ?_ ?_
  · simp only [cnt, ← Finset.sum_boole, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    simp only [Bool.false_eq_true, false_implies, true_implies, and_true]
    split_ifs <;> norm_num <;> grind
  · have h00 := (abs_le.mp (hh false false)).2
    have h10 := (abs_le.mp (hh true false)).1
    have h01 := (abs_le.mp (hh false true)).1
    have h11 := (abs_le.mp (hh true true)).2
    norm_num only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, div_one] at h00 h10 h01 h11
    linarith only [h00,h10,h01,h11]

end Small55

namespace Small55

theorem sum_bound (R : Finset ℕ) (h : ∀ r ∈ R, 7 ≤ r) :
    (∑ r ∈ R, (1 : ℝ) / (r * ((r : ℝ) - 1))) ≤ 1 / 6 := by
  let M := R.sup id + 1
  have sub : R ⊆ Finset.Ico 7 M := by
    intro r hr
    exact Finset.mem_Ico.mpr ⟨h r hr, Nat.lt_succ_of_le (Finset.le_sup (f := id) hr)⟩
  let F (n : ℕ) := (1 : ℝ) / (n + 6)
  calc
    _ ≤ ∑ r ∈ Finset.Ico 7 M, (1 : ℝ) / (r * ((r : ℝ) - 1)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg sub ?_
      intro r hr _
      have hr' : (7 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Ico.mp hr).1
      have : 0 < (r : ℝ) - 1 := by linarith
      positivity
    _ = ∑ n ∈ Finset.range (M - 7), (F n - F (n + 1)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold F
      push_cast
      have hn := Nat.cast_nonneg (α := ℝ) n
      have h1 : 0 < (7 : ℝ) + n - 1 := by linarith
      have h2 : 0 < (n : ℝ) + 7 - 1 := by linarith
      field_simp
      ring
    _ = F 0 - F (M - 7) := Finset.sum_range_sub' F _
    _ ≤ 1 / 6 := by
      have hn : 0 ≤ F (M - 7) := by unfold F; positivity
      simpa [F] using sub_le_self (F 0) hn

end Small55

namespace Small55

theorem loss (C ε : ℝ) (hc : 0 < C) (he : 0 < ε) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → 100 ≤ X ∧
    (Real.sqrt X / (Real.log X)^3) * (4 * C * Real.sqrt X * Real.log X) ≤
      ε * (((Finset.Icc 2 X).filter Nat.Prime).card : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (4 * C / (ε * Real.log 2)))
  refine ⟨max 100 M, fun X hX => ⟨by omega, ?_⟩⟩
  have hX4 : 4 ≤ X := by omega
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlarge : 4 * C ≤ Real.log X * (ε * Real.log 2) := by
    apply (div_le_iff₀ (mul_pos he h₂)).mp
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (by positivity : 0 < (X : ℝ))]
    exact hM.le.trans (by exact_mod_cast (show M ≤ X by omega))
  rw [← Nat.primesLE_eq_filter_Icc_two, Nat.primesLE_card_eq_primeCounting]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Chebyshev.pi_ge_of_four_le hX4) he.le)
  calc
    _ = 4 * C * ((X : ℝ) / Real.log X ^ 2) := by
      field_simp
      rw [Real.sq_sqrt (by positivity)]
    _ ≤ (Real.log X * (ε * Real.log 2)) * ((X : ℝ) / Real.log X ^ 2) :=
      mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by field_simp

end Small55

private theorem combineSmall
    (hFourSplittingCounts : (by
  classical
  exact
    let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
    let bad := fun (p r : ℕ) => r.Prime ∧ 7 ≤ r ∧ r ∣ p-1 ∧
      (5 : ZMod p) ^ ((p-1)/r) = 1
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 100 ≤ X → ∀ r : ℕ, r.Prime → 7 ≤ r →
    (r : ℝ) ≤ Real.sqrt X / (Real.log X)^3 → ∀ a b : Bool,
    let S := (primes X).filter fun p => 7 ≤ p ∧ bad p r ∧
      (a = true → p % 3 = 1) ∧ (b = true → p % 5 = 1 ∨ p % 5 = 4)
    let d := (r : ℝ) * ((r : ℝ)-1) * (if a then 2 else 1) * (if b then 2 else 1)
    |(S.card : ℝ) - ((primes X).card : ℝ) / d| ≤ C * Real.sqrt X * Real.log X)) : (by
  classical
  exact
    let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
    let ok := fun p : ℕ => p % 3 = 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)
    let bad := fun (p r : ℕ) => r.Prime ∧ 7 ≤ r ∧ r ∣ p-1 ∧
      (5 : ZMod p) ^ ((p-1)/r) = 1
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (((primes X).filter (fun p => 7 ≤ p ∧ ok p ∧
      ∃ r : ℕ, bad p r ∧ (r : ℝ) ≤ Real.sqrt X / (Real.log X)^3)).card : ℝ) ≤
      (1/24 + ε) * ((primes X).card : ℝ)) := by
  classical
  intro primes ok bad ε hε
  obtain ⟨C,hC,hfour⟩ := hFourSplittingCounts
  obtain ⟨N,hN⟩ := Small55.loss C ε hC hε
  refine ⟨N,fun X hx => ?_⟩
  obtain ⟨hX,hE⟩ := hN X hx
  let Y := Real.sqrt X / (Real.log X)^3
  let R := (Finset.Icc 1 ⌊Y⌋₊).filter fun r => r.Prime ∧ 7 ≤ r
  let P := primes X
  let S := fun r : ℕ => P.filter fun p => 7 ≤ p ∧ ok p ∧ bad p r
  let E := C * Real.sqrt X * Real.log X
  let w := fun r : ℕ => (1:ℝ) / ((r:ℝ) * ((r:ℝ)-1))
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hR : (R.card:ℝ) ≤ Y := by
    have hle := Finset.card_filter_le (Finset.Icc 1 ⌊Y⌋₊) (fun r => r.Prime ∧ 7 ≤ r)
    have hr : R.card ≤ ⌊Y⌋₊ := by simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hle
    exact (Nat.cast_le.mpr hr).trans (Nat.floor_le hy)
  have hsum : ∑ r ∈ R, w r ≤ 1 / 6 := Small55.sum_bound R fun r hr => (Finset.mem_filter.mp hr).2.2
  have hs (r : ℕ) (hr : r ∈ R) : ((S r).card:ℝ) ≤ (P.card:ℝ) / 4 * w r + 4 * E := by
    obtain ⟨hi, hpr, h7⟩ := Finset.mem_filter.mp hr
    have hrY : (r:ℝ) ≤ Y := (Nat.le_floor_iff hy).mp (Finset.mem_Icc.mp hi).2
    let D := (P.card:ℝ) / ((r:ℝ) * ((r:ℝ)-1))
    rw [show (P.card:ℝ) / 4 * w r = D / 4 by unfold w D; ring]
    refine Small55.inclusion P (fun p hp => (Finset.mem_filter.mp hp).2) (fun p => bad p r) D E ?_
    intro a b
    have he := hfour X hX r hpr h7 hrY a b
    dsimp only at he
    unfold D
    rw [div_div, ← mul_assoc]
    exact he
  refine le_trans (b := ((R.biUnion S).card:ℝ)) ?_ ?_
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpP,hp7,hok,r,hb,hY⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hb.1.one_le, Nat.le_floor hY⟩,hb.1,hb.2.1⟩,
      Finset.mem_filter.mpr ⟨hpP,hp7,hok,hb⟩⟩
  · have he : (R.card:ℝ) * (4 * E) ≤ ε * (P.card:ℝ) := by
      refine (mul_le_mul_of_nonneg_right hR (show 0 ≤ 4 * E by unfold E; positivity)).trans ?_
      rw [show 4 * E = 4 * C * Real.sqrt X * Real.log X by unfold E; ring]
      exact hE
    calc
      _ ≤ ∑ r ∈ R, ((S r).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ r ∈ R, ((P.card:ℝ) / 4 * w r + 4 * E) := Finset.sum_le_sum hs
      _ = (P.card:ℝ) / 4 * (∑ r ∈ R, w r) + R.card * (4 * E) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (P.card:ℝ) / 4 * (1/6) + ε * (P.card:ℝ) :=
        by exact add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) he
      _ = _ := by unfold P; ring

theorem Conjectures.Erdos.Beal55SmallLoss : (by
  classical
  exact
    let primes := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
    let ok := fun p : ℕ => p % 3 = 2 ∧ (p % 5 = 2 ∨ p % 5 = 3)
    let bad := fun (p r : ℕ) => r.Prime ∧ 7 ≤ r ∧ r ∣ p-1 ∧
      (5 : ZMod p) ^ ((p-1)/r) = 1
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (((primes X).filter (fun p => 7 ≤ p ∧ ok p ∧
      ∃ r : ℕ, bad p r ∧ (r : ℝ) ≤ Real.sqrt X / (Real.log X)^3)).card : ℝ) ≤
      (1/24 + ε) * ((primes X).card : ℝ)) := by
  exact combineSmall Conjectures.Erdos.Beal55FourSplittingCounts
