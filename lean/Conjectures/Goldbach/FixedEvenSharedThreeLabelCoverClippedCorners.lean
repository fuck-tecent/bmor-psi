import Mathlib
open Finset

theorem Conjectures.Goldbach.FixedEvenSharedThreeLabelCoverClippedCorners : (by
  classical
  exact ∀ (S M : Finset ℕ) (t : ℕ → ℝ) (η : ℝ), 0 ≤ η → Disjoint S M →
    ((S.card,M.card) = (3,2) ∨ (S.card,M.card) = (5,1) ∨ (S.card,M.card) = (7,0)) →
    let small := fun a : ℝ => 9000 ≤ a ∧ a ≤ 14903
    let mid := fun a : ℝ => 27400 ≤ a ∧ a ≤ 30100
    (∀ i ∈ S, small (t i)) → (∀ i ∈ M, mid (t i)) →
    let I := S ∪ M
    let T := fun A : Finset ℕ => ∑ i ∈ A, t i
    T I ≤ 100000 + η →
    (∀ A ∈ I.powerset, A.Nonempty → A ≠ I →
      small (T A) ∨ mid (T A) ∨ 42490 ≤ T A) →
    let u := fun i : ℕ => 14903 - t i
    let w := fun A : Finset ℕ => ∑ i ∈ A, u i
    let ok := fun A : Finset ℕ => 0 ≤ w A ∧ w A ≤ 2219 ∧
      (∀ i ∈ A, 0 ≤ u i ∧ 2*u i - w A ≤ 117+η)
    let marks := (S.powersetCard 3).filter ok
    let coeff : ℝ := if S.card = 3 then 6 else if S.card = 5 then 30 else 90
    (∀ A ∈ S.powersetCard 3, ok A ∧
      (∀ i ∈ A, 12684 ≤ t i ∧ 27470-η ≤ 2*t i)) ∧
    marks.card = (if S.card = 3 then 1 else if S.card = 5 then 10 else 35) ∧
    (∀ (a : ℝ) (f : Finset ℕ → ℝ), 0 ≤ a → (∀ A ∈ marks, a ≤ f A) →
      coeff*a ≤ 6*(∑ A ∈ marks, f A))) := by
  classical
  intro S M t η hη hd hc small mid hs hm I T ht h u w ok marks coeff
  simp only [Prod.mk.injEq] at hc
  have hi : I.card = S.card + M.card := card_union_of_disjoint hd
  have h0 (A : Finset ℕ) (ha : A ⊆ I) (hn : A.Nonempty) (hb : A.card ≤ 3)
      (he : 14903 < T A) : 27400 ≤ T A ∧ (30100 < T A → 42490 ≤ T A) := by
    have hx : A ≠ I := by intro hx;rw [hx] at hb;omega
    rcases h A (mem_powerset.mpr ha) hn hx with hh|hh|hh
    · exact (he.not_ge hh.2).elim
    · exact ⟨hh.1,fun hv => (hv.not_ge hh.2).elim⟩
    exact ⟨by linarith,fun _ => hh⟩
  have h3 (A : Finset ℕ) (ha : A ⊆ S) (hb : A.card = 3) : 42490 ≤ T A := by
    have hn : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨i,hii⟩ := hn
    have hx : (A.erase i).card = 2 := by rw [card_erase_of_mem hii,hb]
    have hy : A.erase i ⊆ S := Subset.trans (erase_subset _ _) ha
    have he : 14903 < T (A.erase i) := by
      have hh := sum_le_sum (s:=A.erase i) (fun j hj => (hs j (hy hj)).1)
      rw [sum_const,nsmul_eq_mul,hx] at hh
      unfold T
      norm_num at hh
      linarith
    have hl := (h0 _ (Subset.trans hy subset_union_left) (card_pos.mp (by omega)) (by omega) he).1
    have ht' : T (A.erase i) + t i = T A := sum_erase_add _ _ hii
    have hsi := (hs i (ha hii)).1
    exact (h0 _ (Subset.trans ha subset_union_left) ⟨i,hii⟩ hb.le (by linarith)).2 (by linarith)
  have upper (A : Finset ℕ) (ha : A ⊆ S) (hcA : A.card = 3) (i : ℕ) (hia : i ∈ A) :
      T A - 2*t i ≤ 15020 + η := by
    have hii := ha hia
    let B := S \ A
    have hn : B.card = S.card - 3 := by rw [← hcA];exact card_sdiff_of_subset ha
    have hl : B.card = 0 ∨ 2 ≤ B.card := by omega
    have hm' : (M.card:ℝ)*(42490-t i) ≤ T M := by
      rw [← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro j hj
      have hij := disjoint_left.mp hd hii
      have hne : i ≠ j := by rintro rfl;exact hij hj
      have hh : ({i,j} : Finset ℕ) ⊆ I := by
        intro z hz; simp only [mem_insert,mem_singleton] at hz;rcases hz with rfl|rfl
        · exact mem_union_left _ hii
        · exact mem_union_right _ hj
      have he : T {i,j} = t i + t j := by simp [T,hne]
      have ht1 := (hs i hii).1
      have ht2 := (hm j hj).1
      have hv := (h0 {i,j} hh (by simp) (by simp [hne]) (by linarith)).2 (by linarith)
      linarith
    have hB : (B.card:ℝ)*(42490-t i) ≤ 2*T B := by
      rcases hl with hl|hl
      · rw [card_eq_zero.mp hl];simp [T]
      let z := ((B.card-1:ℕ):ℝ)
      have hz : 0 < z := Nat.cast_pos.mpr (by omega)
      have he (j : ℕ) (hj : j ∈ B) : z*(42490-t i) ≤ T B + (z-1)*t j := by
        have hsum : ((B.erase j).card:ℝ)*(42490-t i-t j) ≤ T (B.erase j) := by
          rw [← nsmul_eq_mul,← sum_const]
          apply sum_le_sum
          intro k hk
          obtain ⟨hkj,hkb⟩ := mem_erase.mp hk
          obtain ⟨hjs,hja⟩ := mem_sdiff.mp hj
          have hji : j ≠ i := by rintro rfl;contradiction
          obtain ⟨hks,hka⟩ := mem_sdiff.mp hkb
          have hki : k ≠ i := by rintro rfl;contradiction
          have hv := h3 {k,j,i} (by intro z hz;simp only [mem_insert,mem_singleton] at hz;rcases hz with rfl|rfl|rfl <;> assumption) (by simp [hkj,hji,hki])
          simp [T,hkj,hji,hki] at hv
          linarith
        rw [card_erase_of_mem hj] at hsum
        have hu : T (B.erase j)+t j = T B := sum_erase_add _ _ hj
        unfold z
        linarith
      have hu := sum_le_sum he
      rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hu
      change (B.card:ℝ)*(z*(42490-t i)) ≤ B.card*T B+(z-1)*T B at hu
      have hz' : (B.card:ℝ) = z+1 := by unfold z;rw [Nat.cast_sub (by omega),Nat.cast_one];ring
      rw [hz'] at hu
      apply le_of_mul_le_mul_left _ hz
      rw [hz']
      linarith only [hu]
    have hu : T B + T A + T M = T I := by
      unfold T I B
      rw [sum_sdiff ha,sum_union hd]
    rcases hc with hc|hc|hc <;> rw [hn,hc.1] at hB <;> rw [hc.2] at hm' <;>
      norm_num at hB hm' <;> linarith
  have hall : ∀ A ∈ S.powersetCard 3, ok A ∧
      (∀ i ∈ A, 12684 ≤ t i ∧ 27470-η ≤ 2*t i) := by
    intro A ha
    obtain ⟨hb,he⟩ := mem_powersetCard.mp ha
    have h₁ : w A ≤ 2219 := by
      have hh := h3 A hb he
      unfold T at hh
      unfold w u
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,he]
      norm_num
      linarith
    have h₂ (i) (hi : i ∈ A) : 0 ≤ u i := sub_nonneg.mpr (hs i (hb hi)).2
    have h₃ (i) (hi : i ∈ A) : u i ≤ w A := single_le_sum h₂ hi
    have floor (i : ℕ) (hii : i ∈ A) : 27470-η ≤ 2*t i := by
      linarith only [upper A hb he i hii,h3 A hb he]
    refine ⟨⟨sum_nonneg h₂,h₁,fun i hmem => ⟨h₂ i hmem,?_⟩⟩,fun i hmem => ⟨?_,floor i hmem⟩⟩
    · have hu := upper A hb he i hmem
      unfold T at hu
      unfold w u
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,he]
      norm_num
      linarith only [hu]
    have hu := h₃ i hmem
    unfold u at hu
    linarith only [hu,h₁]
  have hh : marks = S.powersetCard 3 := filter_true_of_mem fun A hA => (hall A hA).1
  have hcard : marks.card = (if S.card = 3 then 1 else if S.card = 5 then 10 else 35) := by
    rw [hh,card_powersetCard]
    rcases hc with hc|hc|hc <;> rw [hc.1] <;> decide
  refine ⟨hall,hcard,?_⟩
  intro a f ha hf
  have hx := sum_le_sum hf
  rw [sum_const,nsmul_eq_mul,hcard] at hx
  unfold coeff
  rcases hc with hc|hc|hc <;> rw [hc.1] at hx ⊢ <;> norm_num at hx ⊢ <;> linarith
