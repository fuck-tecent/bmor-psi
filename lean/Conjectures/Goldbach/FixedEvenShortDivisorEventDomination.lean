import Mathlib

open Finset

private lemma quarter {h : ℕ} (t : Fin h → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 0.01)
    (s : Finset (Fin h)) :
    ∃ D ⊆ s, s.card ≤ 4*D.card ∧ 4*(∑ i ∈ D, t i) ≤ (∑ i ∈ s, t i) + 0.12 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : 4 ≤ s.card
    · obtain ⟨K,hK,hc⟩ := exists_subset_card_eq hs
      obtain ⟨i,hi,hm⟩ := exists_min_image K t (card_pos.mp (by omega))
      have hlt : s \ K ⊂ s := ⟨sdiff_subset,fun hf =>
        (mem_sdiff.mp (hf (hK hi))).2 hi⟩
      obtain ⟨D,hD,hcard,hsum⟩ := ih _ hlt
      have hn : i ∉ D := fun h => (mem_sdiff.mp (hD h)).2 hi
      refine ⟨insert i D, insert_subset (hK hi) (hD.trans sdiff_subset), ?_, ?_⟩
      · rw [card_insert_of_notMem hn]
        rw [card_sdiff_of_subset hK] at hcard
        omega
      · have hlow := sum_le_sum hm
        rw [sum_const,hc,nsmul_eq_mul] at hlow
        rw [sum_insert hn, ← sum_sdiff hK]
        norm_num at hlow
        linarith
    · refine ⟨s, Subset.rfl, by omega, ?_⟩
      have hlow := sum_le_sum (s := s) (fun i _ => (ht i).2)
      rw [sum_const,nsmul_eq_mul] at hlow
      have hc : (s.card : ℝ) ≤ 3 := by exact_mod_cast (show s.card ≤ 3 by omega)
      linarith

private lemma shortBound {h : ℕ} (t : Fin h → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 0.01)
    (s : Finset (Fin h)) (hs : ∑ i ∈ s, t i ≤ 1) :
    (2:ℝ)^s.card ≤ ∑ D ∈ s.powerset.filter (fun D => (∑ i ∈ D, t i) ≤ 0.30), (15:ℝ)^D.card := by
  obtain ⟨D,hD,hc,hv⟩ := quarter t ht s
  calc
    _ ≤ (2:ℝ)^(4*D.card) := pow_le_pow_right₀ (by norm_num) hc
    _ = ∑ U ∈ D.powerset, (15:ℝ)^U.card := by
      rw [pow_mul]
      rw [show (2:ℝ)^4=1+15 by norm_num]
      simpa only [prod_const] using prod_one_add (f := fun _ => (15:ℝ)) D
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (fun U hu => ?_) (fun _ _ _ => by positivity)
      have hU := mem_powerset.mp hu
      exact mem_filter.mpr ⟨mem_powerset.mpr (hU.trans hD),
        (sum_le_sum_of_subset_of_nonneg hU (fun i _ _ => (ht i).1)).trans (by linarith)⟩

private lemma transfer {h n : ℕ} (E : Fin n → Finset (Fin h)) (cost : Finset (Fin h) → ℝ)
    (a : Fin h → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ x, (2:ℝ)^(E x).card ≤
      ∑ D ∈ (E x).powerset.filter (fun D => cost D ≤ 0.30), (15:ℝ)^D.card)
    (v : Fin n → ℝ) (hv : ∀ x, 0 ≤ v x) (L : ℝ) (hl : 0 ≤ L)
    (hb : ∀ D, cost D ≤ 0.30 →
      (∑ x ∈ univ.filter (fun x => D ⊆ E x), v x) ≤ L * ∏ i ∈ D, a i) :
    ∑ x, (2:ℝ)^(E x).card * v x ≤ L * ∏ i, (1+15*a i) := by
  let A := (univ : Finset (Fin h)).powerset.filter (fun D => cost D ≤ 0.30)
  have he (x : Fin n) : (E x).powerset.filter (fun D => cost D ≤ 0.30) =
      A.filter (fun D => D ⊆ E x) := by
    ext D
    simp [A, and_comm]
  calc
    _ ≤ ∑ x, ∑ D ∈ A, if D ⊆ E x then (15:ℝ)^D.card * v x else 0 := by
      refine sum_le_sum fun x _ => ?_
      have hx := mul_le_mul_of_nonneg_right (hs x) (hv x)
      rw [he,sum_mul,sum_filter] at hx
      exact hx
    _ = ∑ D ∈ A, (15:ℝ)^D.card * ∑ x ∈ univ.filter (fun x => D ⊆ E x), v x := by
      rw [sum_comm]
      simp only [mul_sum,sum_filter,mul_ite,mul_zero]
    _ ≤ ∑ D ∈ A, L * ∏ i ∈ D, (15*a i) := by
      refine sum_le_sum fun D hD => ?_
      rw [prod_mul_distrib,prod_const]
      exact (mul_le_mul_of_nonneg_left (hb D (mem_filter.mp hD).2) (by positivity : 0 ≤ (15:ℝ)^D.card)).trans
        (by apply le_of_eq; ring)
    _ ≤ _ := by
      rw [prod_one_add, mul_sum]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun D _ _ =>
        mul_nonneg hl (prod_nonneg fun i _ => mul_nonneg (by norm_num) (ha i))

theorem Conjectures.Goldbach.FixedEvenShortDivisorEventDomination : (by
  classical
  exact ∀ (n h k : ℕ) (E : Fin n → Finset (Fin h)) (V : Fin n → Finset (Fin k))
    (w : Fin n → ℝ) (t a : Fin h → ℝ) (r b : Fin k → ℝ) (M : ℝ),
    0 ≤ M → (∀ x, 0 ≤ w x) → (∀ i, 0 ≤ t i ∧ t i ≤ 0.01 ∧ 0 ≤ a i) →
    (∀ j, 0 ≤ r j ∧ 0 ≤ b j) →
    let cost := fun D : Finset (Fin h) => ∑ i ∈ D, t i
    let R := fun T : Finset (Fin k) => ∏ j ∈ T, r j
    let J := fun D : Finset (Fin h) => Finset.univ.filter (fun x => D ⊆ E x)
    (∀ x, cost (E x) ≤ 1) →
    (∀ D : Finset (Fin h), cost D ≤ 0.30 →
      (∑ x ∈ J D, w x * R (V x)) ≤ M * (∏ i ∈ D, a i) ∧
      (∀ j : Fin k,
        (∑ x ∈ (J D).filter (fun x => j ∈ V x), w x * R ((V x).erase j)) ≤
          M * b j * (∏ i ∈ D, a i))) →
    let W := fun x => (2 : ℝ)^(E x).card * w x * R (V x)
    let B := M * ∏ i, (1+15*a i)
    (∀ x, (2 : ℝ)^(E x).card ≤
      ∑ D ∈ (E x).powerset.filter (fun D => cost D ≤ 0.30), (15 : ℝ)^D.card) ∧
    (∑ x, W x) ≤ B ∧
    (∀ S : Finset (Fin k),
      (∑ x ∈ Finset.univ.filter (fun x => (V x ∩ S).Nonempty), W x) ≤
        B * (∑ j ∈ S, r j * b j))) := by
  intro n h k E V w t a r b M hM hw ht hr cost R J he hj W B
  have hs := fun x => shortBound t (fun i => ⟨(ht i).1,(ht i).2.1⟩) (E x) (he x)
  have htfr := transfer E cost a (fun i => (ht i).2.2) hs
  have hv (x) : 0 ≤ w x * R (V x) := mul_nonneg (hw x) (prod_nonneg fun j _ => (hr j).1)
  have hw' (x) : 0 ≤ W x := by
    unfold W
    rw [mul_assoc]
    exact mul_nonneg (by positivity) (hv x)
  refine ⟨hs, ?_, ?_⟩
  · simpa only [W,mul_assoc] using htfr (fun x => w x * R (V x)) hv M hM (fun D hD => (hj D hD).1)
  intro S
  have hsingle (j : Fin k) :
      (∑ x, if j ∈ V x then W x else 0) ≤ B * (r j * b j) := by
    have hp := (hr j).1
    have hq := (hr j).2
    let v := fun x => if j ∈ V x then w x * R (V x) else 0
    have hn (x) : 0 ≤ v x := by unfold v; split; exact hv x; exact le_rfl
    have h := htfr v hn (r j * (M * b j)) (by positivity) (by
      intro D hD
      change (∑ x ∈ J D, v x) ≤ _
      unfold v
      rw [← sum_filter, mul_assoc (r j)]
      apply le_trans _ (mul_le_mul_of_nonneg_left ((hj D hD).2 j) hp)
      rw [mul_sum]
      refine sum_le_sum fun x hx => le_of_eq ?_
      unfold R
      rw [← mul_prod_erase (V x) r (mem_filter.mp hx).2]
      ring)
    calc
      _ = ∑ x, (2:ℝ)^(E x).card * v x := by
        simp only [v, W, mul_ite,mul_zero,mul_assoc]
      _ ≤ _ := h.trans (by unfold B; apply le_of_eq; ring)
  calc
    _ ≤ ∑ x, ∑ j ∈ S, if j ∈ V x then W x else 0 := by
      rw [sum_filter]
      refine sum_le_sum fun x _ => ?_
      have hnn : ∀ j ∈ S, 0 ≤ if j ∈ V x then W x else 0 := by
        intro j _
        split <;> simp [hw']
      split
      · next he =>
        obtain ⟨j,hj⟩ := he
        obtain ⟨hvj,hsj⟩ := mem_inter.mp hj
        simpa [hvj] using single_le_sum hnn hsj
      · exact sum_nonneg hnn
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      exact sum_le_sum fun j _ => hsingle j
