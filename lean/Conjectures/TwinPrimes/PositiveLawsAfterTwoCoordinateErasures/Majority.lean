import Conjectures.TwinPrimes.PositiveLawsAfterTwoCoordinateErasures.Projection

namespace Erased
open Finset
noncomputable section
open scoped Classical

variable {m : ℕ} {q : Fin m → ℕ}
theorem em_wallis (k : ℕ) :
    Real.Wallis.W k * (2*(k:ℝ)+1) * (bias k)^2 = 1 := by
  have hf : ((Nat.factorial (2*k)):ℝ) =
      ((2*k).choose k:ℝ) * Nat.factorial k * Nat.factorial k := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2*k by omega)
    rw [show 2*k-k=k by omega] at h
    exact_mod_cast h.symm
  have hp : (2:ℝ)^(4*k) = (4^k)^2 := by
    rw [pow_mul, pow_right_comm (4:ℝ) k 2]
    norm_num
  have hc : (0:ℝ) < (2*k).choose k := by
    exact_mod_cast Nat.choose_pos (show k ≤ 2*k by omega)
  rw [Real.Wallis.W_eq_factorial_ratio, hf, hp, bias]
  field_simp

theorem em_scale (k : ℕ) :
    1 ≤ Real.sqrt (2*Real.pi*((2*k+1:ℕ):ℝ)) * (bias k/2) := by
  push_cast
  have h : 1 ≤ (Real.sqrt (2*Real.pi*(2*(k:ℝ)+1)) * (bias k/2))^2 := by
    calc
      1 = Real.Wallis.W k * (2*(k:ℝ)+1) * (bias k)^2 := (em_wallis k).symm
      _ ≤ (Real.pi/2) * (2*(k:ℝ)+1) * (bias k)^2 := by
        gcongr
        exact Real.Wallis.W_le k
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
  have hp : 0 ≤ Real.sqrt (2*Real.pi*(2*(k:ℝ)+1)) * (bias k/2) := by
    unfold bias
    positivity
  nlinarith

theorem asymptotic (ε : ℝ) (he : 0 < ε) (M : ℕ) :
    ∃ k : ℕ, M ≤ 2*k+1 ∧ 3 ≤ 2*k+1 ∧
      1-ε ≤ Real.sqrt (2*Real.pi*((2*k+1:ℕ):ℝ)) * (bias k/2) := by
  exact ⟨M+1, by omega, by omega, (sub_le_self _ he.le).trans (em_scale _)⟩

def em_fam (k : ℕ) : Finset (Finset (Fin (2*k+1))) :=
  univ.powerset.filter (fun S => k < S.card)

theorem em_card (k : ℕ) : 2*(em_fam k).card = 2^(2*k+1) := by
  let P := (univ : Finset (Fin (2*k+1))).powerset
  have h : (em_fam k).card = (P.filter (fun S => ¬k < S.card)).card := by
    refine card_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [em_fam, P, mem_filter, mem_powerset, subset_univ, true_and,
        card_compl, Fintype.card_fin] at hS ⊢
      omega
    · intro S hS
      simp only [em_fam, P, mem_filter, mem_powerset, subset_univ, true_and,
        card_compl, Fintype.card_fin] at hS ⊢
      omega
    · intro S _
      exact compl_compl _
    · intro S _
      exact compl_compl _
  rw [two_mul, h]
  conv_lhs => lhs; rw [← h]
  change (P.filter (fun S => k < S.card)).card + _ = _
  rw [card_filter_add_card_filter_not]
  simp [P]

theorem em_split (k : ℕ) (i : Fin (2*k+1)) :
    ((em_fam k).filter (fun S => i ∈ S)).card =
      ((em_fam k).filter (fun S => i ∉ S)).card + (2*k).choose k := by
  let A := (em_fam k).filter (fun S => i ∈ S)
  let B := (em_fam k).filter (fun S => i ∉ S)
  have he : (A.filter (fun S => S.card = k+1)) =
      ((univ : Finset (Fin (2*k+1))).powersetCard (k+1)).filter ({i} ⊆ ·) := by
    ext S
    simp only [A, em_fam, mem_filter, mem_powerset, subset_univ, true_and,
      mem_powersetCard, singleton_subset_iff]
    by_cases h : S.card = k+1 <;> simp [h]
  have ht : (A.filter (fun S => S.card = k+1)).card = (2*k).choose k := by
    rw [he, card_filter_powersetCard_subset _ _ _ (subset_univ _) (by simp)]
    simp
  have hb : (A.filter (fun S => ¬S.card = k+1)).card = B.card := by
    refine card_bij' (fun S _ => S.erase i) (fun S _ => insert i S) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [B, A, em_fam, mem_filter, mem_powerset, subset_univ, true_and] at hS ⊢
      rw [card_erase_of_mem hS.1.2]
      exact ⟨by omega, notMem_erase _ _⟩
    · intro S hS
      simp only [B, A, em_fam, mem_filter, mem_powerset, subset_univ, true_and] at hS ⊢
      rw [card_insert_of_notMem hS.2]
      exact ⟨⟨by omega, mem_insert_self _ _⟩, by omega⟩
    · intro S hS
      exact insert_erase (mem_filter.mp (mem_filter.mp hS).1).2
    · intro S hS
      exact erase_insert (mem_filter.mp hS).2
  change A.card = B.card + _
  rw [add_comm B.card, ← hb, ← ht, card_filter_add_card_filter_not]

def em_word (S : Finset (Fin m)) (i : Fin m) : ZMod 2 := if i ∈ S then 1 else 0

theorem em_inj : Function.Injective (em_word (m := m)) := by
  intro S T h
  ext j
  have hj := congrFun h j
  by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> simp_all [em_word]

theorem majority (k : ℕ) :
    ∃ W : Finset (Fin (2*k+1) → ZMod 2), 2*W.card = 2^(2*k+1) ∧
      ∀ (i : Fin (2*k+1)) (b : ZMod 2),
        |2*((W.filter (fun w => w i = b)).card:ℝ)/W.card - 1| = bias k := by
  refine ⟨(em_fam k).image em_word, ?_, ?_⟩
  · rw [card_image_of_injective _ em_inj, em_card]
  intro i b
  rw [filter_image, card_image_of_injective _ em_inj, card_image_of_injective _ em_inj]
  have hw : (em_fam k).card = 4^k := by
    have h := em_card k
    rw [pow_succ, pow_mul, show (2:ℕ)^2=4 by decide] at h
    omega
  have ht : ((em_fam k).filter (fun S => i ∈ S)).card +
      ((em_fam k).filter (fun S => i ∉ S)).card = 4^k :=
    (card_filter_add_card_filter_not _).trans hw
  have hR : (((em_fam k).filter (fun S => i ∈ S)).card:ℝ) +
      ((em_fam k).filter (fun S => i ∉ S)).card = 4^k := by exact_mod_cast ht
  have hd : (((em_fam k).filter (fun S => i ∈ S)).card:ℝ) =
      ((em_fam k).filter (fun S => i ∉ S)).card + (2*k).choose k := by
    exact_mod_cast em_split k i
  rw [hw, Nat.cast_pow, Nat.cast_ofNat]
  have hp : (4:ℝ)^k ≠ 0 := by positivity
  have hc : 0 ≤ bias k := by unfold bias; positivity
  have hb : b=0 ∨ b=1 := by revert b; decide
  rcases hb with rfl|rfl
  · have h0 : (em_fam k).filter (fun S => em_word S i = 0) =
        (em_fam k).filter (fun S => i ∉ S) := by
      ext S
      by_cases h : i ∈ S <;> simp [em_word, h]
    rw [h0]
    have h : 2*(((em_fam k).filter (fun S => i ∉ S)).card:ℝ) / 4^k - 1 = -bias k := by
      unfold bias
      field_simp
      linarith
    rw [h, abs_neg, abs_of_nonneg hc]
  · have h1 : (em_fam k).filter (fun S => em_word S i = 1) =
        (em_fam k).filter (fun S => i ∈ S) := by
      ext S
      by_cases h : i ∈ S <;> simp [em_word, h]
    rw [h1]
    have h : 2*(((em_fam k).filter (fun S => i ∈ S)).card:ℝ) / 4^k - 1 = bias k := by
      unfold bias
      field_simp
      linarith
    rw [h, abs_of_nonneg hc]

end
end Erased
