import Mathlib
open Finset
namespace BandFreezing

theorem increasing {u : ℕ → ℝ} {h : ℕ} (hu : ∀ j < h, u j < u (j+1))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ h) : u i ≤ u j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (hu j (by omega)).le

theorem locate (u : ℕ → ℝ) (x : ℝ) (h : ℕ) (hx : u 0 ≤ x) (hh : x < u h) :
    ∃ j < h, u j ≤ x ∧ x < u (j+1) := by
  induction h with
  | zero => linarith
  | succ h ih =>
    rcases le_or_gt (u h) x with he|he
    · exact ⟨h,by omega,he,hh⟩
    obtain ⟨j,hj,hx⟩ := ih he
    exact ⟨j,by omega,hx⟩

theorem charge {n h : ℕ} (A : Finset (Finset (Fin n))) (I : ℕ → Finset (Fin n))
    (a : Fin n → ℝ) (w : Finset (Fin n) → ℝ) (M : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hM : 0 ≤ M)
    (hp : ∀ j < h, ∀ i ∈ I j, ∀ l ∈ I j, i ≠ l →
      (∑ S ∈ A.filter (fun S => i ∈ S ∧ l ∈ S), |w S|) ≤ M * a i * a l) :
    (∑ S ∈ A, ∑ j ∈ range h, ∑ i ∈ I j, ∑ l ∈ I j,
      if i ≠ l ∧ i ∈ S ∧ l ∈ S then |w S| else 0) ≤
    M * (∑ j ∈ range h, (∑ i ∈ I j, a i)^2) := by
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [sum_comm,sq,sum_mul,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [sum_comm,← mul_assoc,mul_sum]
  apply sum_le_sum
  intro l hl
  by_cases he : i = l
  · simp only [he,ne_eq,not_true_eq_false,false_and,ite_false,sum_const_zero]
    exact mul_nonneg (mul_nonneg hM (ha _)) (ha _)
  simpa only [ne_eq,he,not_false_eq_true,true_and,sum_filter] using hp j (mem_range.mp hj) i hi l hl he

theorem sum_bound {n : ℕ} {B k : ℝ} {s : Finset (Fin n)}
    (hB : (s.powerset.card : ℝ) ≤ B) (hk : 0 ≤ k)
    (f : Finset (Fin n) → ℝ) (h : ∀ d ∈ s.powerset, |f d| ≤ k) :
    |∑ d ∈ s.powerset, f d| ≤ B*k := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hB hk

end BandFreezing

open BandFreezing in
theorem Conjectures.Goldbach.FixedEvenLeastPrimeBandFreezing : (by
  classical
  exact ∀ (n h : ℕ) (A : Finset (Finset (Fin n))) (t a : Fin n → ℝ)
    (w coeff : Finset (Fin n) → ℝ) (u : ℕ → ℝ) (Φ : ℝ → ℝ) (η Δ C M c : ℝ),
    0 < h → 0 < η → 0 < Δ → 0 ≤ C → 0 ≤ M → u 0 = η →
    (∀ j < h, u j < u (j+1) ∧ u (j+1) - u j ≤ Δ) →
    (∀ i, η ≤ t i ∧ 0 ≤ a i) →
    (∀ x : ℝ, 0 ≤ x → 0 ≤ Φ x ∧ Φ x ≤ 1) →
    (∀ x : ℝ, c ≤ x → Φ x = 0) →
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |Φ x - Φ y| ≤ C * |x-y|) →
    (∀ D, |coeff D| ≤ 1) →
    (∀ i, t i < u h → ∀ D : Finset (Fin n), i ∉ D → coeff (insert i D) = -coeff D) →
    let T := fun S : Finset (Fin n) => ∑ i ∈ S, t i
    (∀ S ∈ A, T S ≤ 1 ∧ ∃ i ∈ S, t i < u h) →
    let I := fun j : ℕ => Finset.univ.filter (fun i => u j ≤ t i ∧ t i < u (j+1))
    (∀ j < h, ∀ i ∈ I j, ∀ l ∈ I j, i ≠ l →
      (∑ S ∈ A.filter (fun S => i ∈ S ∧ l ∈ S), |w S|) ≤ M * a i * a l) →
    let H := fun S : Finset (Fin n) => ∑ D ∈ S.powerset, coeff D * Φ (T D)
    let K := fun (j : ℕ) (R : Finset (Fin n)) => ∑ D ∈ R.powerset,
      coeff D * (Φ (T D) - Φ (T D + u j))
    let J := fun S : Finset (Fin n) => ∑ j ∈ Finset.range h, ∑ i ∈ S ∩ I j,
      if ∀ l ∈ S.erase i, u (j+1) ≤ t l then K j (S.erase i) else 0
    let B := (2 : ℝ)^(Nat.floor (1/η))
    (∀ j < h, ∀ R : Finset (Fin n), T R ≤ 1 → |K j R| ≤ B) ∧
    (∀ S : Finset (Fin n), H S =
      ∑ D ∈ S.powerset.filter (fun D => T D < c), coeff D * Φ (T D)) ∧
    |(∑ S ∈ A, w S * H S) - (∑ S ∈ A, w S * J S)| ≤
      B * (C * Δ * (∑ S ∈ A, |w S|) +
        M * (∑ j ∈ Finset.range h, (∑ i ∈ I j, a i)^2))) := by
  classical
  intro n h A t a w coeff u Φ η Δ C M c _h hη hΔ hC hM hu0 hu ht hΦ hc hLip hcoeff hflip
  intro T hA I hp H K J B
  have hB : 0 ≤ B := by unfold B; positivity
  have htn (i : Fin n) : 0 ≤ t i := hη.le.trans (ht i).1
  have hT (S : Finset (Fin n)) : 0 ≤ T S := sum_nonneg fun i _ => htn i
  have hu' {i j : ℕ} (hij : i ≤ j) (hj : j ≤ h) : u i ≤ u j :=
    increasing (fun k hk => (hu k hk).1) hij hj
  have hun (j : ℕ) (hj : j < h) : 0 ≤ u j :=
    (hη.le.trans_eq hu0.symm).trans (hu' (Nat.zero_le j) hj.le)
  have hcard (R : Finset (Fin n)) (hR : T R ≤ 1) : (R.powerset.card : ℝ) ≤ B := by
    have hr : (R.card : ℝ)*η ≤ 1 := by
      have he := (sum_le_sum (s := R) (fun i _ => (ht i).1)).trans hR
      simpa only [sum_const,nsmul_eq_mul] using he
    have he := Nat.le_floor ((le_div_iff₀ hη).mpr hr)
    rw [card_powerset]
    unfold B
    push_cast
    exact pow_le_pow_right₀ (by norm_num) he
  have hmul (d : Finset (Fin n)) (v : ℝ) : |coeff d*v| ≤ |v| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hcoeff d)
  refine ⟨?_,?_,?_⟩
  · intro j hj R hR
    rw [← mul_one B]
    refine sum_bound (hcard R hR) zero_le_one _ ?_
    intro d _
    refine (hmul d _).trans ?_
    obtain ⟨h1,h2⟩ := hΦ _ (hT d)
    obtain ⟨h3,h4⟩ := hΦ _ (add_nonneg (hT d) (hun j hj))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro S
    unfold H
    symm
    apply sum_subset (filter_subset _ _)
    intro d hd h
    have h' : c ≤ T d := le_of_not_gt fun e => h (mem_filter.mpr ⟨hd,e⟩)
    rw [hc _ h',mul_zero]
  let W := fun (S : Finset (Fin n)) (i l : Fin n) =>
    if i ≠ l ∧ i ∈ S ∧ l ∈ S then |w S| else (0:ℝ)
  let D := fun S => ∑ j ∈ range h, ∑ i ∈ I j, ∑ l ∈ I j, W S i l
  have hw (S i l) : 0 ≤ W S i l := by unfold W; split <;> positivity
  have hpoint (S : Finset (Fin n)) (hs : S ∈ A) :
      |w S * H S - w S * J S| ≤ B * (C * Δ * |w S| + D S) := by
    obtain ⟨hs1,k,hk,hku⟩ := hA S hs
    obtain ⟨i,hi,hmin⟩ := exists_min_image S t ⟨k,hk⟩
    have hiu := (hmin k hk).trans_lt hku
    obtain ⟨j,hj,hij,hij'⟩ := locate u (t i) h (hu0.trans_le (ht i).1) hiu
    have hiI : i ∈ I j := mem_filter.mpr ⟨mem_univ _,hij,hij'⟩
    have heq : J S = if ∀ l ∈ S.erase i, u (j+1) ≤ t l then K j (S.erase i) else 0 := by
      unfold J
      have huniq (m : ℕ) (l : Fin n) (hl : l ∈ S ∩ I m)
          (he : ∀ v ∈ S.erase l, u (m+1) ≤ t v) : l = i := by
        by_contra hne
        have hv := he i (mem_erase.mpr ⟨Ne.symm hne,hi⟩)
        have hl' := mem_inter.mp hl
        exact (not_lt.mpr ((hmin l hl'.1).trans' hv)) (mem_filter.mp hl'.2).2.2
      rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
      · apply sum_eq_single_of_mem i (mem_inter.mpr ⟨hi,hiI⟩)
        intro l hl hne
        exact ite_eq_right (fun he => hne (huniq j l hl he))
      · intro m hm hne
        apply sum_eq_zero
        intro l hl
        apply ite_eq_right
        intro he
        have hli := huniq m l hl he
        subst l
        obtain ⟨hm1,hm2⟩ := (mem_filter.mp (mem_inter.mp hl).2).2
        have hm' := mem_range.mp hm
        rcases lt_or_gt_of_ne hne with hlt|hlt
        · exact (not_lt.mpr ((hu' hlt hj.le).trans hij)) hm2
        · exact (not_lt.mpr ((hu' hlt hm'.le).trans hm1)) hij'
    rw [heq,← mul_sub,abs_mul]
    split
    · have hR : T (S.erase i) ≤ 1 :=
        (sum_le_sum_of_subset_of_nonneg (erase_subset i S) (fun l _ _ => htn l)).trans hs1
      have herr : |H S - K j (S.erase i)| ≤ B*(C*Δ) := by
        have hx := sum_powerset_insert (notMem_erase i S)
          (fun d => coeff d*Φ (T d))
        rw [insert_erase hi] at hx
        unfold H K
        rw [hx,← sum_add_distrib,← sum_sub_distrib]
        refine sum_bound (hcard _ hR) (by positivity) _ ?_
        intro d hd
        have hn : i ∉ d := notMem_mono (mem_powerset.mp hd) (notMem_erase i S)
        have htd : T (insert i d) = T d+t i := by unfold T; rw [sum_insert hn,add_comm]
        rw [hflip i hiu d hn,htd]
        have hv := hLip _ _ (add_nonneg (hT d) (hun j hj)) (add_nonneg (hT d) (htn i))
        have hh : |T d+u j-(T d+t i)| ≤ Δ := by
          rw [abs_of_nonpos (by linarith : T d+u j-(T d+t i) ≤ 0)]
          linarith [(hu j hj).2]
        refine le_trans (le_of_eq ?_) ((hmul d (Φ (T d+u j)-Φ (T d+t i))).trans
          (hv.trans (mul_le_mul_of_nonneg_left hh hC)))
        congr 1
        ring
      have hD : 0 ≤ D S := sum_nonneg fun j _ => sum_nonneg fun i _ => sum_nonneg fun l _ => hw S i l
      exact (mul_le_mul_of_nonneg_left herr (abs_nonneg _)).trans (by
        linarith [mul_nonneg hB hD])
    · rename_i he
      push Not at he
      obtain ⟨l,hl,hlt⟩ := he
      obtain ⟨hli,hls⟩ := mem_erase.mp hl
      have hlI : l ∈ I j := mem_filter.mpr ⟨mem_univ _,hij.trans (hmin l hls),hlt⟩
      have hD : |w S| ≤ D S := by
        have ha : W S i l = |w S| := ite_eq_left ⟨Ne.symm hli,hi,hls⟩
        rw [← ha]
        refine (single_le_sum (fun m _ => hw S i m) hlI).trans ?_
        refine (single_le_sum (f := fun i => ∑ l ∈ I j, W S i l)
          (fun i _ => sum_nonneg (fun l _ => hw S i l)) hiI).trans ?_
        exact single_le_sum (f := fun j => ∑ i ∈ I j, ∑ l ∈ I j, W S i l)
          (fun j _ => sum_nonneg fun i _ => sum_nonneg fun l _ => hw S i l) (mem_range.mpr hj)
      have hh : |H S| ≤ B*1 := by
        refine sum_bound (hcard _ hs1) zero_le_one _ ?_
        intro d _
        exact (hmul d _).trans (by rw [abs_of_nonneg (hΦ _ (hT d)).1]; exact (hΦ _ (hT d)).2)
      rw [sub_zero]
      rw [mul_one] at hh
      exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hD.trans (le_add_of_nonneg_left (by positivity))) hB)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpoint).trans ?_)
  rw [← mul_sum,sum_add_distrib,← mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (charge A I a w M (fun i => (ht i).2) hM hp) _) hB
