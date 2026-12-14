import Mathlib

open Finset

namespace SampleRows

variable {h t : ℕ}

lemma singleCount (ht : 1 ≤ t) (hh : 2 ≤ h) (i : Fin h) :
    let Ω := (univ : Finset (Fin h)).powersetCard t
    ((Ω.filter (fun r => i ∈ r)).card : ℝ) = (t : ℝ) / h * Ω.card := by
  intro Ω
  have e : (Ω.filter (fun r => i ∈ r)).card = (h-1).choose (t-1) := by
    simpa [Ω] using card_filter_powersetCard_subset {i} univ t (subset_univ _) (by simpa)
  have c : (h : ℝ) * (↑((h-1).choose (t-1)) : ℝ) = (h.choose t : ℝ) * t := by
    exact_mod_cast (show h * (h-1).choose (t-1) = h.choose t * t by
      simpa [Nat.sub_add_cancel ht, Nat.sub_add_cancel (show 1 ≤ h by omega)] using
        Nat.add_one_mul_choose_eq (h-1) (t-1))
  rw [e, div_mul_eq_mul_div, eq_div_iff (by positivity : (h : ℝ) ≠ 0)]
  simpa [Ω, mul_comm] using c

lemma pairCount (ht : 1 ≤ t) (hh : 2 ≤ h) (i j : Fin h) (hne : i ≠ j) :
    let Ω := (univ : Finset (Fin h)).powersetCard t
    ((Ω.filter (fun r => i ∈ r ∧ j ∈ r)).card : ℝ) =
      ((t : ℝ) - 1) / (h - 1 : ℝ) * (Ω.filter (fun r => i ∈ r)).card := by
  intro Ω
  have e : (Ω.filter (fun r => i ∈ r)).card = (h-1).choose (t-1) := by
    simpa [Ω] using card_filter_powersetCard_subset {i} univ t (subset_univ _) (by simpa)
  by_cases ht2 : 2 ≤ t
  · have e2 : (Ω.filter (fun r => i ∈ r ∧ j ∈ r)).card = (h-2).choose (t-2) := by
      simpa [Ω, hne, insert_subset_iff] using
        card_filter_powersetCard_subset {i,j} univ t (subset_univ _) (by simpa [hne])
    have c : ((h : ℝ)-1) * (↑((h-2).choose (t-2)) : ℝ) =
        ((h-1).choose (t-1) : ℝ) * (t-1 : ℝ) := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub (show 1 ≤ h by omega), ← Nat.cast_sub ht]
      exact_mod_cast (show (h-1) * (h-2).choose (t-2) = (h-1).choose (t-1) * (t-1) by
        simpa only [show h-2+1=h-1 by omega, show t-2+1=t-1 by omega] using
          Nat.add_one_mul_choose_eq (h-2) (t-2))
    have hp : (1 : ℝ) < h := by exact_mod_cast (show 1 < h by omega)
    rw [e, e2, div_mul_eq_mul_div, eq_div_iff (by linarith : (h : ℝ)-1 ≠ 0)]
    simpa [mul_comm] using c
  · have emp : Ω.filter (fun r => i ∈ r ∧ j ∈ r) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro r hr
      obtain ⟨hr, hi, hj⟩ := mem_filter.mp hr
      have hc := card_le_card (show ({i,j} : Finset (Fin h)) ⊆ r by simp [insert_subset_iff,hi,hj])
      simp [hne, (mem_powersetCard.mp hr).2] at hc
      omega
    simp [emp, show t = 1 by omega]

end SampleRows

set_option maxHeartbeats 1800000 in
theorem Conjectures.Goldbach.FixedEvenRowPairGramBudget : (by
  classical
  exact ∀ (h m t : ℕ) (X : Matrix (Fin h) (Fin m) ℝ)
    (K : Finset (Fin h) → Finset (Fin m)),
    2 ≤ h → 1 ≤ t → t ≤ h → (∀ i j, 0 ≤ X i j ∧ X i j ≤ 1) →
    let Ω := (Finset.univ : Finset (Fin h)).powersetCard t
    let avg := fun f : Finset (Fin h) → ℝ => (∑ s ∈ Ω, f s) / (Ω.card : ℝ)
    let n := fun i j => ((Finset.univ.filter (fun q => X i q ≠ 0 ∧ X j q ≠ 0)).card : ℝ)
    let moment := fun s : Finset (Fin h) =>
      ∑ i ∈ s, ∑ j ∈ s, (∑ q ∈ K s, X i q * X j q)^2
    avg moment ≤ (t : ℝ) / h * (∑ i, (n i i)^2) +
      ((t : ℝ) * (t - 1 : ℝ) / ((h : ℝ) * (h - 1 : ℝ))) *
        (∑ i, ∑ j, if i = j then 0 else (n i j)^2)) := by
  intro h m t X K hh ht th hx Ω avg n moment
  classical
  have ho : (0 : ℝ) < Ω.card := by
    exact_mod_cast (card_pos.mpr (powersetCard_nonempty.mpr (by simpa using th)) : 0 < Ω.card)
  have bound (s : Finset (Fin h)) (i j : Fin h) :
      (∑ q ∈ K s, X i q * X j q)^2 ≤ (n i j)^2 := by
    have pos (q : Fin m) := mul_nonneg (hx i q).1 (hx j q).1
    apply pow_le_pow_left₀ (sum_nonneg fun q _ => pos q)
    apply (sum_le_sum_of_subset_of_nonneg (subset_univ (K s)) (fun q _ _ => pos q)).trans
    unfold n
    rw [← sum_boole]
    refine sum_le_sum fun q _ => ?_
    split_ifs with hc
    · exact mul_le_one₀ (hx i q).2 (hx j q).1 (hx j q).2
    · by_cases hq : X i q = 0
      · simp [hq]
      · simp [show X j q = 0 by by_contra hj; exact hc ⟨hq,hj⟩]
  let w := fun (s : Finset (Fin h)) i j => if i ∈ s ∧ j ∈ s then (n i j)^2 else 0
  have step (s : Finset (Fin h)) : moment s ≤ ∑ i, ∑ j, w s i j := by
    apply (sum_le_sum fun i (_ : i ∈ s) => sum_le_sum fun j (_ : j ∈ s) => bound s i j).trans_eq
    have e (i : Fin h) : (∑ j, w s i j) = if i ∈ s then ∑ j ∈ s, (n i j)^2 else 0 := by
      by_cases hi : i ∈ s <;> simp [w,hi,sum_ite_mem]
    simp_rw [e]
    simp [sum_ite_mem]
  unfold avg
  apply (div_le_div_of_nonneg_right (sum_le_sum fun s (_ : s ∈ Ω) => step s) ho.le).trans_eq
  rw [sum_comm, sum_div, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, sum_div, mul_sum]
  have diag : (t : ℝ) / h * (n i i)^2 =
      ∑ j : Fin h, if i = j then (t : ℝ) / h * (n i j)^2 else 0 := by simp
  rw [diag, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold w
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases hij : i = j
  · subst j
    simp only [and_self, if_true, mul_zero, add_zero]
    rw [SampleRows.singleCount ht hh i]
    change ((t : ℝ) / h * Ω.card * (n i i)^2) / Ω.card = _
    rw [div_eq_iff ho.ne']
    ring
  · simp only [hij, if_false, zero_add]
    rw [SampleRows.pairCount ht hh i j hij, SampleRows.singleCount ht hh i]
    change (((t : ℝ)-1) / (h-1 : ℝ) * ((t : ℝ) / h * Ω.card) * (n i j)^2) / Ω.card = _
    rw [div_eq_iff ho.ne', div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
