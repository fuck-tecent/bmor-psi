import Mathlib

open Finset
namespace RoughSign

private theorem many {k : ℕ} (hk : k = 5) (t : Fin k → ℝ)
    (bound : ∀ A : Finset (Fin k), A.card = 4 →
      (∑ i ∈ A, t i) < 1 - 1663/10000) :
    6 ≤ (((univ : Finset (Fin k)).powersetCard 2).filter
      (fun A => (∑ i ∈ A, t i) < (1 - 1663/10000)/2)).card := by
  classical
  let U : Finset (Fin k) := univ
  have hU : U.card = 5 := by simp [U, hk]
  obtain ⟨a, ha, hm⟩ := U.exists_max_image t (card_pos.mp (by omega))
  let p := fun A : Finset (Fin k) => (∑ i ∈ A, t i) < (1 - 1663/10000)/2
  change 6 ≤ ((U.powersetCard 2).filter p).card
  by_cases h : ∀ A ∈ (U.erase a).powersetCard 2, p A
  · have he : ((U.erase a).powersetCard 2).card = 6 := by
      rw [card_powersetCard, card_erase_of_mem ha, hU]; decide
    rw [← he]
    exact card_le_card (fun A hA => mem_filter.mpr
      ⟨powersetCard_mono (erase_subset a U) hA, h A hA⟩)
  push Not at h
  obtain ⟨A, hA, hL⟩ := h
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hA
  have haA : a ∉ A := fun h' => (mem_erase.mp (hsub h')).1 rfl
  have hs : ((U.powersetCard 2).filter (fun B => ¬p B)) ⊆ (insert a A).powersetCard 2 := by
    intro B hB
    obtain ⟨hB, hb⟩ := mem_filter.mp hB
    obtain ⟨hBU, h2⟩ := mem_powersetCard.mp hB
    refine mem_powersetCard.mpr ⟨?_, h2⟩
    intro i hi
    by_contra hi'
    simp only [mem_insert, not_or] at hi'
    have h4 : (insert i (insert a A)).card = 4 := by
      rw [card_insert_of_notMem (by simp [hi']), card_insert_of_notMem haA, hc]
    have hlt := bound _ h4
    rw [sum_insert (by simp [hi']), sum_insert haA] at hlt
    have hu := sum_le_card_nsmul (B.erase i) t (t a)
      (fun j hj => hm j (hBU (mem_of_mem_erase hj)))
    rw [card_erase_of_mem hi, h2, show 2-1=1 by rfl, one_smul] at hu
    have he := sum_erase_add B t hi
    unfold p at hb hL
    linarith
  have h3 := card_le_card hs
  rw [card_powersetCard, card_insert_of_notMem haA, hc, show Nat.choose (2+1) 2 = 3 by decide] at h3
  have h10 := card_filter_add_card_filter_not (s := U.powersetCard 2) p
  rw [card_powersetCard, hU, show Nat.choose 5 2 = 10 by decide] at h10
  omega

end RoughSign

theorem Conjectures.Goldbach.FixedEvenRoughSimplexCoefficientSign : (by
  classical
  exact ∀ (k : ℕ) (t : Fin k → ℝ), 2 ≤ k → k ≤ 6 →
    let ν : ℝ := 1663/10000
    let b := (1-ν)/2
    (∀ i, ν < t i) → (∑ i, t i) = 1 →
    let U : Finset (Fin k) := Finset.univ
    let T := fun A : Finset (Fin k) => ∑ i ∈ A, t i
    (∀ A : Finset (Fin k), A.Nonempty → A ≠ U → T A ≠ 1/2 ∧ T A ≠ b) →
    let count := fun (j : ℕ) (x : ℝ) =>
      (((U.powersetCard j).filter (fun A => T A < x)).card : ℤ)
    let d := count 2 b
    let e := (((U.powersetCard 2).filter (fun A => 1/2 < T A)).card : ℤ)
    let B := 1 - count 1 (1/2) + count 2 (1/2) - d - count 3 (1/2)
    B ≤ 0 ∧ (k = 2 → B = 0) ∧
      (k = 3 → B = if count 1 (1/2) = 3 then -2 else -d) ∧
      (k = 4 → B = -d) ∧
      (k = 5 → 6 ≤ d ∧ B = 6-d-2*e) ∧ (k = 6 → B = -15)) := by
  classical
  intro k t hk hl ν b ht hs U T hav count d e B
  have cu : U.card = k := by simp [U]
  have tc (A : Finset (Fin k)) : T A + T Aᶜ = 1 := (sum_add_sum_compl A t).trans hs
  have lt (A : Finset (Fin k)) (h : A.card < k) :
      T A < 1 - ((k - A.card : ℕ) : ℝ) * ν := by
    have cc : Aᶜ.card = k - A.card := by rw [card_compl, Fintype.card_fin]
    have H := sum_lt_sum_of_nonempty (s := Aᶜ) (f := fun _ => ν) (g := t)
      (card_pos.mp (by omega)) (fun i _ => ht i)
    rw [sum_const, nsmul_eq_mul, cc] at H
    change _ < T Aᶜ at H
    linarith [tc A]
  have full (j : ℕ) (x : ℝ) (hj : j < k)
      (hx : 1 - ((k - j : ℕ) : ℝ) * ν ≤ x) : count j x = k.choose j := by
    have hf : (U.powersetCard j).filter (fun A => T A < x) = U.powersetCard j := by
      apply filter_eq_self.mpr
      intro A hA
      have he := (mem_powersetCard.mp hA).2
      exact lt_of_lt_of_le (lt A (by omega)) (by rwa [he])
    unfold count
    rw [hf, card_powersetCard, cu]
  have zero (j : ℕ) (x : ℝ) (hj : k ≤ j) (hx : x ≤ 1) : count j x = 0 := by
    have hf : (U.powersetCard j).filter (fun A => T A < x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      obtain ⟨hm, H⟩ := mem_filter.mp ha
      obtain ⟨hsu, hcard⟩ := mem_powersetCard.mp hm
      have he := eq_of_subset_of_card_le hsu (by omega)
      rw [he] at H
      exact (not_lt.mpr (hx.trans_eq hs.symm)) H
    unfold count
    rw [hf]; simp
  have comp (j l : ℕ) (hj : 0 < j) (hl' : 0 < l) (he : j+l = k) :
      count j (1/2) + count l (1/2) = k.choose j := by
    let p := fun A => T A < 1/2
    have hh : ((U.powersetCard j).filter (fun A => ¬p A)).card =
        ((U.powersetCard l).filter p).card := by
      apply card_bij (fun A _ => Aᶜ)
      · intro A hA
        obtain ⟨hm, h⟩ := mem_filter.mp hA
        have ha := (mem_powersetCard.mp hm).2
        have hne : A ≠ U := by intro h; rw [h, cu] at ha; omega
        have ht' := (hav A (card_pos.mp (by omega)) hne).1
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
        · rw [card_compl, Fintype.card_fin]; omega
        · unfold p at *
          have hbig : 1/2 < T A := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm ht')
          linarith [tc A]
      · intro A _ C _ h
        simpa using congrArg (fun D : Finset (Fin k) => Dᶜ) h
      · intro A hA
        obtain ⟨hm, h⟩ := mem_filter.mp hA
        have ha := (mem_powersetCard.mp hm).2
        refine ⟨Aᶜ, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩, compl_compl _⟩
        · rw [card_compl, Fintype.card_fin]; omega
        · unfold p at *
          linarith [tc A]
    have H := card_filter_add_card_filter_not (s := U.powersetCard j) p
    rw [hh, card_powersetCard, cu] at H
    unfold count
    rw [← Nat.cast_add, H]
  have hde : d ≤ count 2 (1/2) := by
    apply Int.ofNat_le.mpr
    exact card_le_card (show (U.powersetCard 2).filter (fun A => T A < b)
        ⊆ (U.powersetCard 2).filter (fun A => T A < 1/2) from
      fun A ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, lt_trans (mem_filter.mp ha).2 (by norm_num [b, ν])⟩)
  have hd : 0 ≤ d := Int.natCast_nonneg _
  have he0 : 0 ≤ e := Int.natCast_nonneg _
  have hb : B = 1 - count 1 (1/2) + count 2 (1/2) - d - count 3 (1/2) := rfl
  have h1 : 2 ≤ k → k = 3 → 2 ≤ count 1 (1/2) := by
    intro _ h3
    obtain ⟨a, ha, hm⟩ := U.exists_max_image t (card_pos.mp (by omega))
    have H : (U.erase a).powersetCard 1 ⊆ (U.powersetCard 1).filter (fun A => T A < 1/2) := by
      intro A hA
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hA
      have haA : a ∉ A := fun h' => (mem_erase.mp (hsub h')).1 rfl
      have h2 : (insert a A).card = 2 := by rw [card_insert_of_notMem haA, hc]
      have H := lt (insert a A) (by omega)
      rw [h2, show k - 2 = 1 by omega] at H
      have hu := sum_le_card_nsmul A t (t a) (fun i hi => hm i (mem_univ i))
      rw [hc, one_smul] at hu
      refine mem_filter.mpr ⟨powersetCard_mono (erase_subset a U) hA, ?_⟩
      unfold T at *
      rw [sum_insert haA] at H
      norm_num [ν] at H
      linarith
    have HH := card_le_card H
    rw [card_powersetCard, card_erase_of_mem ha, cu, show k-1 = 2 by omega, show Nat.choose 2 1 = 2 by decide] at HH
    exact Int.ofNat_le.mpr HH
  have ee (h5 : k = 5) : count 2 (1/2) + e = 10 := by
    have H := card_filter_add_card_filter_not (s := U.powersetCard 2) (fun A => T A < 1/2)
    have H' : (U.powersetCard 2).filter (fun A => ¬ T A < 1/2) =
        (U.powersetCard 2).filter (fun A => 1/2 < T A) := by
      apply filter_congr
      intro A hA
      have ha := (mem_powersetCard.mp hA).2
      have hne : A ≠ U := by intro h; rw [h, cu] at ha; omega
      have hn := (hav A (card_pos.mp (by omega)) hne).1
      exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) hn.symm, fun h => not_lt.mpr h.le⟩
    rw [H', card_powersetCard, cu, show k.choose 2 = 10 by rw [h5]; decide] at H
    unfold e count
    rw [← Nat.cast_add, H]; rfl
  have many (h5 : k = 5) : 6 ≤ d := by
    apply Int.ofNat_le.mpr
    apply RoughSign.many h5 t
    intro A hA
    have H := lt A (by omega)
    rw [show k - A.card = 1 by omega, Nat.cast_one, one_mul] at H
    exact H
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with h | h | h | h | h
  · have ha := comp 1 1 (by decide) (by decide) (by omega)
    have h2 := zero 2 _ (by omega) (show (1:ℝ)/2 ≤ 1 by norm_num)
    have h3 := zero 3 _ (by omega) (show (1:ℝ)/2 ≤ 1 by norm_num)
    simp only [h, Nat.choose] at ha
    omega
  · have ha := comp 1 2 (by decide) (by decide) (by omega)
    have h3 := zero 3 _ (by omega) (show (1:ℝ)/2 ≤ 1 by norm_num)
    have h2 := h1 hk h
    simp only [h, Nat.choose] at ha
    split_ifs <;> omega
  · have ha := comp 1 3 (by decide) (by decide) (by omega)
    have hc := comp 2 2 (by decide) (by decide) (by omega)
    simp only [h, Nat.choose] at ha hc
    omega
  · have ha := comp 2 3 (by decide) (by decide) (by omega)
    have hc := full 1 (1/2) (by omega) (by norm_num [h, ν])
    have hm := many h
    have he := ee h
    simp only [h, Nat.choose] at ha hc
    omega
  · have ha := comp 3 3 (by decide) (by decide) (by omega)
    have hc := full 1 (1/2) (by omega) (by norm_num [h, ν])
    have hf := full 2 (1/2) (by omega) (by norm_num [h, ν])
    have hg : d = k.choose 2 := full 2 b (by omega) (by norm_num [h, ν,b])
    simp only [h, Nat.choose] at ha hc hf hg
    omega
