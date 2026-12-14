import Mathlib
open Finset

private theorem prod_slack (s : Finset (Fin 5)) (t u : Fin 5 → ℝ) (b : ℝ)
    (hb : 0 < b) (h : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ b ∧ u i ≤ t i) :
    (∏ i ∈ s, u i) * (b + ∑ i ∈ s, (t i - u i)) ≤ b * ∏ i ∈ s, t i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hh := h i (mem_insert_self ..)
    have hs := fun j hj => h j (mem_insert_of_mem hj)
    specialize ih hs
    have hp := prod_nonneg (s := s) (f := u) (fun j hj => (hs j hj).1)
    have he := sum_nonneg (s := s) (f := fun j => t j - u j)
      (fun j hj => sub_nonneg.mpr (hs j hj).2.2)
    have hm := mul_le_mul_of_nonneg_right ih (hh.1.trans hh.2.2)
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    linarith only [hm,mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hh.2.2))
      (add_nonneg (sub_nonneg.mpr hh.2.1) he)]

private theorem leaves (ν : ℝ) (t : Fin 5 → ℝ) (hv : 1/8 < ν) (ht : ∀ i, ν ≤ t i)
    (hs : (∑ i,t i) = 1) (i : Fin 5) (j : ℕ) (hj : 2 ≤ j) (hu : j ≤ 4)
    (hn : j ≤ (((univ : Finset (Fin 5)).erase i).filter (fun l => 1/2 < t i + t l)).card) :
    let c := t i
    let b := max ν (1/2-c)
    let d := 1-c-(j : ℝ)*b-(4-(j : ℝ))*ν
    let z := ∏ l ∈ univ.erase i, t l
    0 ≤ d ∧ b^(j-1) * ν^(4-j) * (b+d) ≤ z ∧ z ≤ ((1-c)/4)^4 := by
  intro c b d z
  have hv' : 0 < ν := by linarith
  have hb := hv'.trans_le (show ν ≤ b from le_max_left ..)
  let s := (univ : Finset (Fin 5)).erase i
  have hc : s.card = 4 := by simp [s]
  have hh : ∑ k ∈ s,t k = 1-c := by
    have h := sum_erase_add univ t (mem_univ i)
    rw [hs] at h
    exact eq_sub_of_add_eq h
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq hn
  have hsub : A ⊆ s := fun k hk => (mem_filter.mp (hA hk)).1
  let u := fun k => if k ∈ A then b else ν
  have h (k) (_ : k ∈ s) : 0 ≤ u k ∧ u k ≤ b ∧ u k ≤ t k := by
    unfold u
    split
    · rename_i hk
      have hx := (mem_filter.mp (hA hk)).2
      exact ⟨hb.le, le_rfl, max_le (ht k) (by unfold c; linarith)⟩
    exact ⟨hv'.le,le_max_left ..,ht k⟩
  have hsf : s.filter (fun k => k ∈ A) = A := by ext k; simp; exact fun a => hsub a
  have hnf : s.filter (fun k => k ∉ A) = s \ A := by ext; simp
  have he : ∑ k ∈ s,(t k-u k) = d := by
    rw [sum_sub_distrib,hh]
    unfold u
    rw [sum_ite,hsf,hnf,sum_const,sum_const,card_sdiff_of_subset hsub,ha,hc,nsmul_eq_mul,
      nsmul_eq_mul,Nat.cast_sub hu]
    unfold d
    push_cast
    ring
  refine ⟨he ▸ (sum_nonneg (s:=s) (f:=fun k => t k-u k) (fun k hk => sub_nonneg.mpr (h k hk).2.2)),?_,?_⟩
  · have hp := prod_slack s t u b hb h
    rw [he] at hp
    unfold u at hp
    rw [prod_ite,hsf,hnf,prod_const,prod_const,card_sdiff_of_subset hsub,ha,hc] at hp
    apply le_of_mul_le_mul_left _ hb
    rw [← mul_assoc,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact hp
  · have ht' (k : Fin 5) (_ : k ∈ s) := (hv'.trans_le (ht k)).le
    have hgm := Real.geom_mean_le_arith_mean s (fun _ => 1) t (by intros;norm_num)
      (by simp [hc]) ht'
    simp only [Real.rpow_one,sum_const,nsmul_eq_mul,mul_one,hc,one_mul,hh] at hgm
    have hz : 0 ≤ z := prod_nonneg ht'
    exact (Real.rpow_inv_natCast_pow hz (by decide : (4:ℕ)≠0)).symm.le.trans
      (pow_le_pow_left₀ (Real.rpow_nonneg hz _) hgm 4)
theorem Conjectures.Goldbach.FixedEvenFiveFactorStarMomentsAndLeaves : (by
  classical
  exact ∀ (ν : ℝ) (t : Fin 5 → ℝ), 1/8 < ν → (∀ i, ν ≤ t i) → (∑ i, t i) = 1 →
    let U : Finset (Fin 5) := Finset.univ
    let T := fun A : Finset (Fin 5) => ∑ i ∈ A, t i
    (∀ A ∈ U.powersetCard 2, T A ≠ 1/2) →
    let P := (U.powersetCard 2).filter (fun A => 1/2 < T A)
    let R := P.card
    let N := fun i : Fin 5 => (U.erase i).filter (fun l => 1/2 < t i + t l)
    let S := fun j : ℕ => ∑ i : Fin 5, Nat.choose (N i).card j
    R ≤ 4 ∧
    (2 ≤ R → ∃! i : Fin 5, ∀ A ∈ P, i ∈ A) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ 4 → S j = Nat.choose R j) ∧
    (if R = 0 then 1 else 0) + R + S 3 = 1 + S 2 + S 4 ∧
    (∀ i : Fin 5, ∀ j : ℕ, 2 ≤ j → j ≤ 4 → j ≤ (N i).card →
      let c := t i
      let b := max ν (1/2-c)
      let d := 1-c-(j : ℝ)*b-(4-(j : ℝ))*ν
      let z := ∏ l ∈ U.erase i, t l
      2*ν < c ∧ 0 ≤ d ∧
        b^(j-1) * ν^(4-j) * (b+d) ≤ z ∧ z ≤ ((1-c)/4)^4)) := by
  classical
  intro ν t hv ht h U T _hn P R N S
  obtain ⟨a,ha,hm⟩ := U.exists_max_image t (by simp [U])
  have common (A) (hA : A ∈ P) : a ∈ A := by
    by_contra han
    obtain ⟨hA,hp⟩ := mem_filter.mp hA
    have h2 := (mem_powersetCard.mp hA).2
    have h3 : (insert a A)ᶜ.card = 2 := by
      rw [card_compl,Fintype.card_fin,card_insert_of_notMem han,h2]
    have hsum := (sum_add_sum_compl (insert a A) t).trans h
    rw [sum_insert han] at hsum
    have hlo := sum_le_sum (s:=(insert a A)ᶜ) (f:=fun _ => ν) (g:=t) (fun i _ => ht i)
    have hhi := sum_le_card_nsmul A t (t a) (fun i _ => hm i (mem_univ _))
    rw [sum_const,h3,nsmul_eq_mul] at hlo
    rw [h2,nsmul_eq_mul] at hhi
    norm_num only [Nat.cast_ofNat] at hlo hhi
    unfold T at hp
    linarith
  have eq : N a = (U.erase a).filter (fun i => 1/2 < t a+t i) := rfl
  have pair (i l) (hl : l ∈ N i) : ({i,l}:Finset (Fin 5)) ∈ P := by
    obtain ⟨hm,hg⟩ := mem_filter.mp hl
    have hne := (mem_erase.mp hm).1.symm
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_eq_two.mpr ⟨i,l,hne,rfl⟩⟩,
      by unfold T; rwa [sum_pair hne]⟩
  have deg : (N a).card = R := by
    apply card_bij (fun i _ => ({a,i}:Finset (Fin 5)))
    · exact pair a
    · intro i hi j hj he
      have hn := (mem_erase.mp (mem_filter.mp hi).1).1
      have ht : i ∈ ({a,j}:Finset (Fin 5)) := by rw [← he];simp
      simpa [hn] using ht
    intro A hA
    obtain ⟨i,j,hij,he⟩ := card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp hA).1).2
    have hv := common A hA
    have hgt := (mem_filter.mp hA).2
    subst A
    unfold T at hgt
    rw [sum_pair hij] at hgt
    rcases mem_insert.mp hv with e|e
    · subst i
      exact ⟨j,mem_filter.mpr ⟨mem_erase.mpr ⟨hij.symm,mem_univ _⟩,hgt⟩,rfl⟩
    rw [mem_singleton] at e
    subst j
    exact ⟨i,mem_filter.mpr ⟨mem_erase.mpr ⟨hij,mem_univ _⟩,by rwa [add_comm]⟩,pair_comm ..⟩
  have maxr : R ≤ 4 := by
    rw [← deg,eq]
    exact (card_filter_le _ _).trans (by simp [U])
  have other (i) (hi : i ≠ a) : (N i).card ≤ 1 := by
    have hs : N i ⊆ {a} := by
      intro l hl
      have hh := common _ (pair _ _ hl)
      simp [hi.symm] at hh
      exact mem_singleton.mpr hh.symm
    simpa using card_le_card hs
  have sj (j : ℕ) (hj : 2 ≤ j) : S j = Nat.choose R j := by
    unfold S
    rw [sum_eq_single_of_mem a (mem_univ _),deg]
    intro i _ hi
    exact Nat.choose_eq_zero_of_lt ((other i hi).trans_lt hj)
  refine ⟨maxr,?_,fun j h _ => sj j h,?_,?_⟩
  · intro hR
    refine ⟨a,common,?_⟩
    intro i hi
    by_contra hne
    have hs : N a ⊆ {i} := by
      intro l hl
      have hh := hi _ (pair a _ hl)
      simp [hne] at hh
      exact mem_singleton.mpr hh.symm
    have hcard := card_le_card hs
    rw [card_singleton,deg] at hcard
    omega
  · rw [sj 3 (by decide),sj 2 (by decide),sj 4 (by decide)]
    have aux (r : ℕ) (hh : r ≤ 4) : (if r = 0 then 1 else 0)+r+r.choose 3 =
        1+r.choose 2+r.choose 4 := by interval_cases r <;> decide
    exact aux R maxr
  intro i j hj hu hn
  refine ⟨?_,leaves ν t hv ht h i j hj hu hn⟩
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (hj.trans hn)
  have hn' : i ∉ A := fun hh => (mem_erase.mp (mem_filter.mp (hA hh)).1).1 rfl
  have h2 : (insert i A)ᶜ.card = 2 := by
    rw [card_compl,Fintype.card_fin,card_insert_of_notMem hn',ha]
  have hs := (sum_add_sum_compl (insert i A) t).trans h
  rw [sum_insert hn'] at hs
  have hlo := sum_le_sum (s:=(insert i A)ᶜ) (f:=fun _ => ν) (g:=t) (fun i _ => ht i)
  have hh := sum_lt_sum_of_nonempty (s:=A) (f:=fun _ => 1/2 - t i) (g:=t)
    (card_pos.mp (by omega)) (fun l hl => by linarith only [(mem_filter.mp (hA hl)).2])
  rw [sum_const,h2,nsmul_eq_mul] at hlo
  rw [sum_const,ha,nsmul_eq_mul] at hh
  norm_num only [Nat.cast_ofNat] at hh hlo
  linarith only [hs,hlo,hh]
