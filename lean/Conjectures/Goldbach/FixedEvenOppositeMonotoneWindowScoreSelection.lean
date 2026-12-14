import Mathlib
open Finset

theorem Conjectures.Goldbach.FixedEvenOppositeMonotoneWindowScoreSelection : (by
  classical
  exact ∀ (m n : ℕ) (w z e : Fin m → ℝ) (h U Z : ℝ)
    (l r : Fin n → Fin m) (A B R : Fin n → ℝ)
    (a b f : Fin n → Fin m → ℝ),
    h < U → 0 < Z →
    (∀ i, 0 ≤ w i ∧ z i ≤ U ∧ 0 ≤ e i) →
    (∀ j, 0 ≤ A j ∧ 0 ≤ B j ∧ 0 ≤ R j ∧
      Monotone (a j) ∧ Antitone (b j)) →
    (∀ j i, 0 ≤ a j i ∧ a j i ≤ A j ∧ 0 ≤ b j i ∧ b j i ≤ B j) →
    (∀ j p q, |∑ i ∈ Finset.Icc p q, f j i| ≤ R j) →
    let g := fun i => w i * (z i - h) -
      (∑ j, if l j ≤ i ∧ i ≤ r j then a j i * b j i * f j i else 0)
    let H := ∑ i, (w i)^2
    let T := Finset.univ.filter (fun i => h < z i ∧ w i ≤ Z ∧ e i < 1)
    (∑ i, g i) - (∑ j, A j * B j * R j) ≤
      (U - h) * (H / Z + Real.sqrt (H * (∑ i, e i)) +
        Real.sqrt (H * (T.card : ℝ)))) := by
  classical
  intro m n w z e h U Z l r A B R a b f hU hZ hw hj hab hf g H T
  have step (d : Fin m → Fin m → Prop) (u F : Fin m → ℝ) (C D : ℝ)
      (hc : 0 ≤ C) (hd : 0 ≤ D) (hu : ∀ i j, d i j → u i ≤ u j)
      (hs : Finset (Fin m)) (hb : ∀ i ∈ hs, u i ≤ C)
      (hh : ∀ t ⊆ hs, (∀ i ∈ t, ∀ j ∈ hs, d i j → j ∈ t) → -D ≤ ∑ i ∈ t, F i)
      (low : ∀ i ∈ hs, 0 ≤ u i) :
      -(C*D) ≤ ∑ i ∈ hs, u i * F i := by
    have aux (s : Finset (Fin m)) (hsub : s ⊆ hs)
        (hup : ∀ i ∈ s, ∀ j ∈ hs, d i j → j ∈ s) (x : ℝ) (hx : x ≤ C)
        (hl : ∀ i ∈ s, x ≤ u i) :
        -((C-x)*D) ≤ ∑ i ∈ s, (u i-x) * F i := by
      induction s using Finset.strongInductionOn generalizing x with
      | _ s ih =>
        by_cases hp : s.Nonempty
        · obtain ⟨i,hi,hmin⟩ := exists_min_image s u hp
          let t := s.filter (fun j => u i < u j)
          have hts : t ⊂ s := ⟨filter_subset _ _,fun he => lt_irrefl _ (mem_filter.mp (he hi)).2⟩
          have htu : ∀ k ∈ t, ∀ j ∈ hs, d k j → j ∈ t := by
            intro k hk j hj' he
            obtain ⟨hk1,hk2⟩ := mem_filter.mp hk
            exact mem_filter.mpr ⟨hup k hk1 j hj' he,hk2.trans_le (hu k j he)⟩
          have h₁ := ih t hts (hts.1.trans hsub) htu (u i) (hb i (hsub hi))
            (fun k hk => (mem_filter.mp hk).2.le)
          have h₂ := mul_le_mul_of_nonneg_left (hh s hsub hup) (sub_nonneg.mpr (hl i hi))
          have he : (∑ j ∈ s, (u j-x)*F j) = (∑ j ∈ t, (u j-u i)*F j) +
              (u i-x)*∑ j ∈ s, F j := by
            unfold t
            rw [sum_filter,mul_sum,← sum_add_distrib]
            apply sum_congr rfl
            intro j hj'
            split
            · ring
            next hn =>
              rw [le_antisymm (le_of_not_gt hn) (hmin j hj')]
              ring
          rw [he]
          linarith only [h₁,h₂]
        · rw [not_nonempty_iff_eq_empty.mp hp,sum_empty]
          exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hx) hd)
    simpa only [sub_zero] using aux hs (Subset.refl _) (fun _ _ _ hj' _ => hj') 0 hc low
  have bounds (j : Fin n) (p q : Fin m) :
      -(B j * R j) ≤ ∑ i ∈ Icc p q, b j i * f j i := by
    obtain ⟨_,hb,hr,_,hm⟩ := hj j
    apply step (fun i k => k ≤ i) (b j) (f j) _ _ hb hr (fun _ _ he => hm he)
      _ (fun i _ => (hab j i).2.2.2) _ (fun i _ => (hab j i).2.2.1)
    intro t ht ht'
    by_cases he : t.Nonempty
    · have hi := t.max'_mem he
      have hh : t = Icc p (t.max' he) := by
        ext i
        constructor
        · intro hmem
          exact mem_Icc.mpr ⟨(mem_Icc.mp (ht hmem)).1,le_max' _ _ hmem⟩
        intro hmem
        obtain ⟨h1,h2⟩ := mem_Icc.mp hmem
        exact ht' _ hi _ (mem_Icc.mpr ⟨h1,h2.trans (mem_Icc.mp (ht hi)).2⟩) h2
      rw [hh]
      exact (abs_le.mp (hf j p _)).1
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
    exact neg_nonpos.mpr hr
  have outer (j : Fin n) : -(A j * B j * R j) ≤
      ∑ i ∈ Icc (l j) (r j), a j i * b j i * f j i := by
    obtain ⟨ha,hb,hr,hm,_⟩ := hj j
    simp only [mul_assoc]
    apply step (· ≤ ·) (a j) (fun i => b j i * f j i) _ _ ha (mul_nonneg hb hr)
      (fun _ _ he => hm he) _ (fun i _ => (hab j i).2.1) _ (fun i _ => (hab j i).1)
    intro t ht ht'
    by_cases he : t.Nonempty
    · have hi := t.min'_mem he
      have hh : t = Icc (t.min' he) (r j) := by
        ext i
        constructor
        · intro hmem
          exact mem_Icc.mpr ⟨min'_le _ _ hmem,(mem_Icc.mp (ht hmem)).2⟩
        intro hmem
        obtain ⟨h1,h2⟩ := mem_Icc.mp hmem
        exact ht' _ hi _ (mem_Icc.mpr ⟨(mem_Icc.mp (ht hi)).1.trans h1,h2⟩) h1
      rw [hh]
      exact bounds _ _ _
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
    exact neg_nonpos.mpr (mul_nonneg hb hr)
  have hpen : -(∑ j, A j * B j * R j) ≤
      ∑ i, ∑ j, if l j ≤ i ∧ i ≤ r j then a j i * b j i * f j i else 0 := by
    rw [sum_comm,← sum_neg_distrib]
    apply sum_le_sum
    intro j _
    rw [← sum_filter,show (univ.filter (fun i => l j ≤ i ∧ i ≤ r j)) = Icc (l j) (r j) by
      ext; simp]
    exact outer j
  let c := fun i => if i ∈ T then (1:ℝ) else 0
  have hs : (∑ i, w i * c i) ≤ Real.sqrt (H * T.card) := by
    have he : ∑ i, c i ^ 2 = (T.card : ℝ) := by
      simp [c,ite_pow]
    rw [← he]
    exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq univ w c)
  have he : (∑ i, w i * Real.sqrt (e i)) ≤ Real.sqrt (H * ∑ i, e i) := by
    apply Real.le_sqrt_of_sq_le
    have ht := sum_mul_sq_le_sq_mul_sq univ w (fun i => Real.sqrt (e i))
    simpa only [Real.sq_sqrt (hw _).2.2] using ht
  have hpoint (i : Fin m) : w i * (z i - h) ≤ (U-h) *
      (w i ^ 2 / Z + w i * Real.sqrt (e i) + w i * c i) := by
    obtain ⟨hw0,hz,he0⟩ := hw i
    have hc : 0 ≤ c i := by unfold c;split <;> norm_num
    have h1 : 0 ≤ w i ^ 2 / Z := by positivity
    have h2 : 0 ≤ w i * Real.sqrt (e i) := by positivity
    have h3 : 0 ≤ w i * c i := by positivity
    by_cases ht : h < z i
    · apply (mul_le_mul_of_nonneg_left (sub_le_sub_right hz h) hw0).trans
      rw [mul_comm (w i) (U-h)]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hU.le)
      by_cases hwZ : w i ≤ Z
      · by_cases he1 : e i < 1
        · have hc1 : c i = 1 := ite_eq_left (mem_filter.mpr ⟨mem_univ _,ht,hwZ,he1⟩)
          rw [hc1]
          linarith
        have he2 : 1 ≤ Real.sqrt (e i) := Real.one_le_sqrt.mpr (le_of_not_gt he1)
        linarith [mul_le_mul_of_nonneg_left he2 hw0]
      have h4 : w i ≤ w i ^ 2 / Z := (le_div_iff₀ hZ).mpr (by
        rw [sq];exact mul_le_mul_of_nonneg_left (le_of_not_ge hwZ) hw0)
      linarith
    apply (mul_nonpos_of_nonneg_of_nonpos hw0 (sub_nonpos.mpr (le_of_not_gt ht))).trans
    exact mul_nonneg (sub_nonneg.mpr hU.le) (add_nonneg (add_nonneg h1 h2) h3)
  have hp := sum_le_sum (s:=univ) (fun i _ => hpoint i)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← sum_div] at hp
  unfold g
  rw [sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl he) hs)
    (sub_nonneg.mpr hU.le) : (U-h)*(H/Z+(∑ i, w i * Real.sqrt (e i)) + ∑ i, w i * c i) ≤ _)
  exact le_trans (by linarith only [hpen]) hp
