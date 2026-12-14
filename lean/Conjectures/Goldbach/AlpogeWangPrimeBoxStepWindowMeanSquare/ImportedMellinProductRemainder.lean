import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Upstream source: AlpogeWangPrimeBoxMellinProductRemainder
-- Goldbach-Proofs main commit 45b9b2cd3ec69a6393733a7ba72dc974df7c9fdb; author team109.
-- Original source SHA256 e9e9d72d842ceaec5798d420a9e2af70e4da08552de0b65407909258e0703e93.
-- Adapted with task-local names.

open Finset
private theorem blockProd {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (M : ι → ℂ)
    (U : ι → ℝ) (hU : ∀ i, 0 ≤ U i) (D : ℝ) (hD : 1 ≤ D) (h : ∀ i, ‖M i‖ ≤ U i/D) :
    ‖∏ i ∈ s, M i‖ ≤ (∏ i ∈ s, U i)/D := by
  rw [norm_prod]
  calc
    _ ≤ ∏ i ∈ s, (U i/D) := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h i)
    _ = (∏ i ∈ s, U i)/D^s.card := by rw [prod_div_distrib,prod_const]
    _ ≤ _ := div_le_div_of_nonneg_left (prod_nonneg fun i _ => hU i) (by linarith) (le_self_pow₀ hD hs.card_pos.ne')

theorem Conjectures.Goldbach.StepWindowOwnedMellinProductRemainder : (by
  classical
  exact
    ∀ (k : ℕ) (P : Fin k → ℝ) (M E : Fin k → ℂ)
        (X Z C B t : ℝ) (principal : Bool),
      0 < k → 1 ≤ Z → 1 ≤ C → 1 ≤ B → (∀ i, Z ≤ P i) →
      (∏ i, P i) ≤ X →
      (∀ i, ‖E i‖ ≤ C*Real.sqrt (P i)) →
      (∀ i, ‖M i‖ ≤ B*P i/(1+|t|)) →
      ‖(∏ i, ((if principal then M i else 0) + E i)) -
        (if principal then ∏ i, M i else 0)‖ ≤
        C^k*Real.sqrt X +
          (if principal then ((2 : ℝ)^k-1)*(max B C)^k*X/(Real.sqrt Z*(1+|t|)) else 0)) := by
  classical
  intro k P M E X Z C B t principal hk hZ hC hB hP hX hE hM
  have hp (i) : 0 ≤ P i := by linarith [hP i]
  have hc : 0 ≤ C := by linarith
  have allE : ‖∏ i, E i‖ ≤ C^k*Real.sqrt X := by
    rw [norm_prod]
    calc
      _ ≤ ∏ i, (C*Real.sqrt (P i)) := prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hE i)
      _ = C^k*Real.sqrt (∏ i, P i) := by simp [prod_mul_distrib, Real.sqrt_prod _ (fun i _ => hp i)]
      _ ≤ _ := by gcongr
  cases principal with
  | false => simpa using allE
  | true =>
    simp only [ite_true]
    let W := max B C
    let U (i : Fin k) := W*P i
    let d := 1+|t|
    let z := Real.sqrt Z
    have hw : 0 ≤ W := (show 0 ≤ B by linarith).trans (le_max_left _ _)
    have hu (i) : 0 ≤ U i := mul_nonneg hw (hp i)
    have hd : 1 ≤ d := by dsimp [d]; linarith [abs_nonneg t]
    have hz : 1 ≤ z := by dsimp [z]; simpa using Real.sqrt_le_sqrt hZ
    have hE' (i) : ‖E i‖ ≤ U i/z := by
      apply (le_div_iff₀ (lt_of_lt_of_le zero_lt_one hz)).mpr
      calc
        _ ≤ (C*Real.sqrt (P i))*Real.sqrt (P i) :=
          mul_le_mul (hE i) (Real.sqrt_le_sqrt (hP i)) (by positivity : 0 ≤ Real.sqrt Z) (by positivity)
        _ = C*P i := by rw [mul_assoc,Real.mul_self_sqrt (hp i)]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right B C) (hp i)
    have hM' (i) : ‖M i‖ ≤ U i/d := (hM i).trans (by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left B C) (hp i)) (show 0 ≤ 1+|t| by positivity))
    let p (s : Finset (Fin k)) := (∏ i ∈ s, M i) * ∏ i ∈ sᶜ, E i
    let V := W^k*X/(z*d)
    have hX0 : 0 ≤ X := (prod_nonneg fun i _ => hp i).trans hX
    have hV : 0 ≤ V := by dsimp [V]; positivity
    have mixed (s : Finset (Fin k)) (hs : s ≠ ∅) (hs' : s ≠ univ) : ‖p s‖ ≤ V := by
      have hn : sᶜ.Nonempty := nonempty_iff_ne_empty.mpr (by simpa using hs')
      dsimp only [p]; rw [norm_mul]
      calc
        _ ≤ ((∏ i ∈ s, U i)/d)*((∏ i ∈ sᶜ, U i)/z) := mul_le_mul
          (blockProd s (nonempty_iff_ne_empty.mpr hs) M U hu d hd hM')
          (blockProd sᶜ hn E U hu z hz hE') (norm_nonneg _) (div_nonneg (prod_nonneg fun i _ => hu i) (by linarith))
        _ = (∏ i, U i)/(z*d) := by rw [div_mul_div_comm,prod_mul_prod_compl,mul_comm d z]
        _ ≤ _ := by dsimp [U,V]; rw [prod_mul_distrib]; simp only [prod_const,card_univ,Fintype.card_fin]; gcongr
    let R := (univ : Finset (Finset (Fin k))).erase univ
    have nontr : (∅ : Finset (Fin k)) ≠ univ := by
      intro he
      have hh := congrArg Finset.card he
      simp at hh
      omega
    have hempty : ∅ ∈ R := mem_erase.mpr ⟨nontr,mem_univ _⟩
    have summ : ∏ i, (M i+E i) - ∏ i,M i = (∑ s ∈ R.erase ∅, p s) + ∏ i,E i := by
      rw [Fintype.prod_add]
      change (∑ s, p s) - _ = _
      rw [← sum_erase_add _ p (mem_univ (univ:Finset (Fin k)))]
      change (∑ s ∈ R, p s) + p univ - _ = _
      rw [← sum_erase_add R p hempty]
      simp [p]
    rw [summ]
    apply (norm_add_le _ _).trans
    have count : ((R.erase ∅).card:ℝ) ≤ (2:ℝ)^k-1 := by
      have hcard : R.card+1 = 2^k := by
        dsimp [R]; rw [card_erase_add_one (mem_univ _)]; simp
      have hle := card_le_card (erase_subset (∅:Finset (Fin k)) R)
      have hh : (R.card:ℝ)+1 = (2:ℝ)^k := by exact_mod_cast hcard
      have : ((R.erase ∅).card:ℝ) ≤ R.card := by exact_mod_cast hle
      linarith
    have hbnd : ‖∑ s ∈ R.erase ∅, p s‖ ≤ ((2:ℝ)^k-1)*V := calc
      _ ≤ ∑ s ∈ R.erase ∅, ‖p s‖ := norm_sum_le _ _
      _ ≤ ∑ _s ∈ R.erase ∅, V := sum_le_sum fun s h => mixed s (mem_erase.mp h).1 (mem_erase.mp (mem_erase.mp h).2).1
      _ = ((R.erase ∅).card:ℝ)*V := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right count hV
    apply (add_le_add hbnd allE).trans_eq
    dsimp [V,W,z,d]
    ring
