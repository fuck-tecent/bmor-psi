import Mathlib

open Finset

set_option maxHeartbeats 800000 in
private theorem five_center (t : Fin 5 → ℝ) (ht : ∀ i, 303/2000 < t i)
    (h1 : (∑ i, t i) = 1) (P : Finset (Finset (Fin 5)))
    (hp : ∀ A ∈ P, A.card = 2 ∧ 1/2 < ∑ i ∈ A, t i)
    (hR : 4 ≤ P.card) :
    P.card = 4 ∧ ∃ i, 1/3 < t i ∧ ∀ A ∈ P, i ∈ A := by
  classical
  let D := fun i : Fin 5 => P.filter (fun A => i ∈ A)
  have hd : ∃ i, 4 ≤ (D i).card := by
    by_contra! hh
    let f := fun i => t i - 303/2000
    have hlow : (∑ _A ∈ P, (1/2 - 2*(303/2000) : ℝ)) ≤ ∑ A ∈ P, ∑ i ∈ A, f i := by
      apply sum_le_sum
      intro A ha
      simp only [f, sum_sub_distrib, sum_const, nsmul_eq_mul, (hp A ha).1]
      push_cast
      linarith [(hp A ha).2]
    have hx : (∑ A ∈ P, ∑ i ∈ A, f i) = ∑ i, (D i).card * f i := by
      calc
        _ = ∑ A ∈ P, ∑ i : Fin 5, if i ∈ A then f i else 0 := by
          simp [sum_ite_mem]
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro i _
          rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hu : (∑ i, (D i).card * f i) ≤ ∑ i, (3 : ℝ) * f i := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (hh i))
        (sub_nonneg.mpr (ht i).le)
    rw [sum_const, nsmul_eq_mul, hx] at hlow
    rw [← mul_sum] at hu
    simp only [f, sum_sub_distrib, h1, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at hu
    have hr : (4:ℝ) ≤ P.card := by exact_mod_cast hR
    push_cast at hu
    linarith
  obtain ⟨i, hi⟩ := hd
  let S := (univ : Finset (Fin 5)).erase i
  have hs : S.card = 4 := by simp [S]
  have hsub : D i ⊆ S.image (fun j => ({i,j} : Finset (Fin 5))) := by
    intro A ha
    obtain ⟨hap, hai⟩ := mem_filter.mp ha
    obtain ⟨x,y,hxy,hA⟩ := card_eq_two.mp (hp A hap).1
    subst A
    simp only [mem_insert, mem_singleton] at hai
    rcases hai with h | h
    · subst x
      exact mem_image.mpr ⟨y, mem_erase.mpr ⟨hxy.symm, mem_univ _⟩, rfl⟩
    · subst y
      exact mem_image.mpr ⟨x, mem_erase.mpr ⟨hxy, mem_univ _⟩, pair_comm _ _⟩
  have hle : (S.image (fun j => ({i,j} : Finset (Fin 5)))).card ≤ 4 :=
    card_image_le.trans hs.le
  have heq := eq_of_subset_of_card_le hsub (hle.trans hi)
  have hcen : 1/3 < t i := by
    have hj : (∑ _j ∈ S, (1/2 : ℝ)) < ∑ j ∈ S, (t i + t j) := by
      apply sum_lt_sum_of_nonempty (card_pos.mp (by omega))
      intro j hj
      have hmem : ({i,j} : Finset (Fin 5)) ∈ D i := by
        rw [heq]
        exact mem_image_of_mem _ hj
      have hne := (mem_erase.mp hj).1.symm
      simpa [hne] using (hp _ (mem_filter.mp hmem).1).2
    rw [sum_add_distrib, sum_const, sum_const, hs, nsmul_eq_mul, nsmul_eq_mul] at hj
    have hh : (∑ j ∈ S, t j) + t i = 1 :=
      (sum_erase_add univ t (mem_univ i)).trans h1
    push_cast at hj
    linarith
  have hall : ∀ A ∈ P, i ∈ A := by
    intro A ha
    by_contra h
    have hcard : (Aᶜ.erase i).card = 2 := by
      rw [card_erase_of_mem (mem_compl.mpr h), card_compl, Fintype.card_fin, (hp A ha).1]
    have hsum : (∑ _j ∈ Aᶜ.erase i, (303/2000 : ℝ)) ≤ ∑ j ∈ Aᶜ.erase i, t j :=
      sum_le_sum fun j _ => (ht j).le
    rw [sum_const, nsmul_eq_mul, hcard] at hsum
    push_cast at hsum
    linarith [(hp A ha).2, sum_erase_add Aᶜ t (mem_compl.mpr h), sum_add_sum_compl A t]
  have hpD : P ⊆ D i := fun A ha => mem_filter.mpr ⟨ha, hall A ha⟩
  exact ⟨le_antisymm ((card_le_card hpD).trans ((card_le_card hsub).trans hle)) hR, i, hcen, hall⟩

set_option maxHeartbeats 900000 in
theorem Conjectures.Goldbach.FixedEvenFiveFactorMobiusSignCost : (by
  classical
  exact ∀ (t : Fin 5 → ℝ), (∀ i, 303/2000 < t i) → (∑ i, t i) = 1 →
    let U : Finset (Fin 5) := Finset.univ
    let T := fun A : Finset (Fin 5) => ∑ i ∈ A, t i
    (∀ A ∈ U.powersetCard 2, T A ≠ 1/2) →
    let H := ∑ A ∈ U.powerset.filter (fun A => T A < 1/2), (-1 : ℝ)^A.card
    let P := (U.powersetCard 2).filter (fun A => 1/2 < T A)
    let R := (P.card : ℝ)
    let J := ((P.filter (fun A => ∀ i ∈ A, t i ≤ 1/3)).card : ℝ)
    R ≤ 4 ∧ H = 6-2*R ∧
    (R = 4 → ∃ i : Fin 5, 1/3 < t i ∧ ∀ A ∈ P, i ∈ A) ∧
    max H 0 = H + (if R = 4 then 2 else 0) ∧
    max H 0 ≤ 6-(3/2)*R-J/2) := by
  classical
  intro t ht h1 U T havoid H P R J
  have hp : ∀ A ∈ P, A.card = 2 ∧ 1/2 < ∑ i ∈ A, t i := by
    intro A ha
    exact ⟨(mem_powersetCard.mp (mem_filter.mp ha).1).2, (mem_filter.mp ha).2⟩
  have hr4 := five_center t ht h1 P hp
  have hr : R ≤ 4 := by
    have h : P.card ≤ 4 := by
      by_cases he : 4 ≤ P.card
      · exact (hr4 he).1.le
      · omega
    unfold R
    exact_mod_cast h
  have he : R = 4 → ∃ i : Fin 5, 1/3 < t i ∧ ∀ A ∈ P, i ∈ A := by
    intro h
    unfold R at h
    have hc : P.card = 4 := by exact_mod_cast h
    exact (hr4 hc.ge).2
  have hH : H = 6 - 2 * R := by
    have high : ∀ A : Finset (Fin 5), 4 ≤ A.card → 1/2 < T A := by
      intro A ha
      have h : (∑ _i ∈ A, (303/2000 : ℝ)) ≤ T A := sum_le_sum fun i _ => (ht i).le
      rw [sum_const, nsmul_eq_mul] at h
      have hn : (4:ℝ) ≤ A.card := by exact_mod_cast ha
      linarith
    have hpt (A : Finset (Fin 5)) :
        (if T A < 1/2 then (-1 : ℝ)^A.card else 0) =
        (if A ∈ U.powersetCard 0 then (1:ℝ) else 0) -
        (if A ∈ U.powersetCard 1 then 1 else 0) +
        (if A ∈ U.powersetCard 2 then 1 else 0) -
        (if A ∈ P then 1 else 0) - (if Aᶜ ∈ P then 1 else 0) := by
      have hc : Aᶜ.card = 5 - A.card := by rw [card_compl, Fintype.card_fin]
      have hadd : T A + T Aᶜ = 1 := (sum_add_sum_compl A t).trans h1
      have pm (B : Finset (Fin 5)) : B ∈ P ↔ B.card = 2 ∧ 1/2 < T B := by
        simp [P, U, mem_powersetCard]
      have pc (n : ℕ) : A ∈ U.powersetCard n ↔ A.card = n := by
        simp [U, mem_powersetCard]
      simp only [pc, pm]
      by_cases h4 : 4 ≤ A.card
      · have hl := (high A h4).not_gt
        rw [ite_eq_right hl]
        simp [ show A.card ≠ 0 by omega, show A.card ≠ 1 by omega,
              show A.card ≠ 2 by omega, show Aᶜ.card ≠ 2 by omega]
      have hle : A.card ≤ 3 := by omega
      interval_cases hn : A.card
      · have hl : T A < 1/2 := by linarith [high Aᶜ (by omega)]
        norm_num [hl, show Aᶜ.card = 5 by omega]
      · have hl : T A < 1/2 := by linarith [high Aᶜ (by omega)]
        norm_num [hl, show Aᶜ.card = 4 by omega]
      · have hne := havoid A ((pc 2).mpr rfl)
        rcases lt_or_gt_of_ne hne with hl | hg
        · norm_num [hl, hl.not_gt, show Aᶜ.card = 3 by omega]
        · norm_num [hg, hg.not_gt, show Aᶜ.card = 3 by omega]
      · have iff1 : 1/2 < T Aᶜ ↔ T A < 1/2 := by constructor <;> intro hx <;> linarith
        by_cases hl : T A < 1/2 <;> norm_num [iff1, hl, show Aᶜ.card = 2 by omega]
    have cnt (S : Finset (Finset (Fin 5))) :
        (∑ A : Finset (Fin 5), if A ∈ S then (1:ℝ) else 0) = S.card := by
      simp [sum_ite_mem]
    have cc : (∑ A : Finset (Fin 5), if Aᶜ ∈ P then (1:ℝ) else 0) = P.card := by
      refine Eq.trans ?_ (cnt P)
      exact sum_nbij' (fun A => Aᶜ) (fun A => Aᶜ) (by simp) (by simp) (by simp) (by simp)
        (fun _ _ => rfl)
    unfold H
    rw [sum_filter, show U.powerset = univ from powerset_univ]
    simp only [hpt, sum_sub_distrib, sum_add_distrib, cnt, cc, card_powersetCard]
    norm_num [U, R, Nat.choose]
    <;> ring
  refine ⟨hr, hH, he, ?_⟩
  by_cases h4 : R = 4
  · obtain ⟨i, hi, hmem⟩ := he h4
    have hj : J = 0 := by
      have hz : P.filter (fun A => ∀ j ∈ A, t j ≤ 1/3) = ∅ := by
        ext A
        simp only [mem_filter, notMem_empty, iff_false]
        exact fun h => hi.not_ge (h.2 i (hmem A h.1))
      unfold J
      rw [hz, card_empty, Nat.cast_zero]
    norm_num [hH, h4, hj]
  · have h3 : R ≤ 3 := by
      unfold R at hr h4 ⊢
      have hs : P.card ≤ 4 := by exact_mod_cast hr
      have hn : P.card ≠ 4 := by exact_mod_cast h4
      exact_mod_cast (show P.card ≤ 3 by omega)
    have hj : J ≤ R := by
      unfold J R
      exact_mod_cast card_filter_le P _
    rw [ite_eq_right h4, max_eq_left (by linarith : 0 ≤ H)]
    constructor <;> linarith
