import Mathlib

theorem Conjectures.Goldbach.RoughAtomsPrimePriceCertificate : (by
  classical
  exact
    ∀ m n : ℕ, ∀ A : Fin m → Fin n → ℚ, ∀ b : Fin m → ℚ, ∀ P : Finset (Fin n),
      let ok := fun x : Fin n → ℚ => (∀ j, 0 ≤ x j) ∧ (∑ j, x j) = 1 ∧
        ∀ i, (∑ j, A i j * x j) ≤ b i
      (∃ x, ok x) →
      ((∀ x, ok x → 0 < ∑ j ∈ P, x j) ↔
        ∃ y : Fin m → ℚ, (∀ i, 0 ≤ y i) ∧
          (Finset.univ.filter fun i => 0 < y i).card ≤ n+1 ∧
          ∀ j, j ∉ P → 0 < ∑ i, y i * (A i j-b i))) := by
  classical
  intro m n A b P ok hex
  have L : ∀ k : ℕ, ∀ (I : Type) [Fintype I] (R : I → Fin k → ℚ),
      (∀ x : Fin k → ℚ, (∀ j, 0 ≤ x j) → (∀ i, ∑ j, R i j * x j ≤ 0) → ∀ j, x j = 0) →
      ∃ y : I → ℚ, (∀ i, 0 ≤ y i) ∧ ∀ j, 0 < ∑ i, y i * R i j := by
    intro k
    induction k with
    | zero =>
      intro I _ R _
      exact ⟨fun _ => 0, fun _ => le_refl _, fun j => j.elim0⟩
    | succ k ih =>
      intro I _ R hR
      have swap : ∀ (U : I → ℚ) (V : I → Fin k → ℚ) (x : Fin k → ℚ),
          ∑ j, (∑ i, U i * V i j) * x j = ∑ i, U i * ∑ j, V i j * x j := by
        intro U V x
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      let c : I → ℚ := fun i => R i (Fin.last k)
      obtain ⟨i0, hi0⟩ : ∃ i0, 0 < c i0 := by
        by_contra hne
        push_neg at hne
        have h := hR (fun j => if j = Fin.last k then 1 else 0)
          (fun j => by split_ifs <;> norm_num)
          (fun i => by simpa [c] using hne i)
        simpa using h (Fin.last k)
      let W : I ⊕ (I × I) → I → ℚ := Sum.elim
        (fun i i' => if 0 ≤ c i then (if i' = i then 1 else 0) else 0)
        (fun pq i' => if 0 < c pq.1 ∧ c pq.2 < 0 then
          ((if i' = pq.2 then c pq.1 else 0) + (if i' = pq.1 then -c pq.2 else 0)) else 0)
      have W0 : ∀ t i, 0 ≤ W t i := by
        intro t i
        rcases t with i1 | ⟨p, q⟩
        · simp only [W, Sum.elim_inl]
          split_ifs <;> norm_num
        · simp only [W, Sum.elim_inr]
          by_cases h : 0 < c p ∧ c q < 0
          · rw [if_pos h]
            have h1 := h.1
            have h2 := h.2
            apply add_nonneg
            · split_ifs <;> linarith
            · split_ifs <;> linarith
          · rw [if_neg h]
      have EW1 : ∀ i (v : I → ℚ), ∑ i', W (Sum.inl i) i' * v i' = if 0 ≤ c i then v i else 0 := by
        intro i v
        by_cases h : 0 ≤ c i
        · simp only [W, Sum.elim_inl, if_pos h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, if_true]
        · simp only [W, Sum.elim_inl, if_neg h, zero_mul, Finset.sum_const_zero]
      have EW2 : ∀ p q (v : I → ℚ), ∑ i', W (Sum.inr (p, q)) i' * v i' =
          if 0 < c p ∧ c q < 0 then c p * v q + (-c q) * v p else 0 := by
        intro p q v
        by_cases h : 0 < c p ∧ c q < 0
        · simp only [W, Sum.elim_inr, if_pos h, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
            Finset.sum_ite_eq', Finset.mem_univ, if_true]
        · simp only [W, Sum.elim_inr, if_neg h, zero_mul, Finset.sum_const_zero]
      have W2 : ∀ t, 0 ≤ ∑ i, W t i * c i := by
        intro t
        rcases t with i1 | ⟨p, q⟩
        · rw [EW1]
          split_ifs with h
          · exact h
          · exact le_refl _
        · rw [EW2]
          split_ifs
          · exact le_of_eq (by ring)
          · exact le_refl _
      let R' : I ⊕ (I × I) → Fin k → ℚ := fun t j => ∑ i, W t i * R i (Fin.castSucc j)
      have hR' : ∀ x : Fin k → ℚ, (∀ j, 0 ≤ x j) → (∀ t, ∑ j, R' t j * x j ≤ 0) → ∀ j, x j = 0 := by
        intro x hx0 hxR
        let a : I → ℚ := fun i => ∑ j, R i (Fin.castSucc j) * x j
        have hxR' : ∀ t, ∑ i, W t i * a i ≤ 0 := fun t => by
          have := hxR t
          simp only [R'] at this
          rwa [swap] at this
        have ha1 : ∀ i, 0 ≤ c i → a i ≤ 0 := by
          intro i hi
          have := hxR' (Sum.inl i)
          rwa [EW1, if_pos hi] at this
        have ha2 : ∀ p q, 0 < c p → c q < 0 → c p * a q + (-c q) * a p ≤ 0 := by
          intro p q hp hq
          have := hxR' (Sum.inr (p, q))
          rwa [EW2, if_pos ⟨hp, hq⟩] at this
        let S : Finset ℚ := insert 0 ((Finset.univ.filter (fun i => c i < 0)).image (fun i => a i / (-c i)))
        have hSne : S.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
        let xs := S.max' hSne
        have hxs0 : 0 ≤ xs := S.le_max' 0 (Finset.mem_insert_self _ _)
        have hxsge : ∀ i, c i < 0 → a i / (-c i) ≤ xs := fun i hi =>
          S.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp [hi])))
        have hxsmem : xs = 0 ∨ ∃ q, c q < 0 ∧ xs = a q / (-c q) := by
          have := S.max'_mem hSne
          rcases Finset.mem_insert.mp this with h | h
          · exact Or.inl h
          · obtain ⟨q, hq, hq'⟩ := Finset.mem_image.mp h
            exact Or.inr ⟨q, (Finset.mem_filter.mp hq).2, hq'.symm⟩
        let xx : Fin (k+1) → ℚ := fun j => Fin.lastCases (motive := fun _ => ℚ) xs x j
        have hxx0 : ∀ j, 0 ≤ xx j := by
          intro j
          induction j using Fin.lastCases with
          | last => simp [xx, hxs0]
          | cast j => simp [xx, hx0 j]
        have hxxR : ∀ i, ∑ j, R i j * xx j ≤ 0 := by
          intro i
          rw [Fin.sum_univ_castSucc]
          simp only [xx, Fin.lastCases_castSucc, Fin.lastCases_last]
          change a i + c i * xs ≤ 0
          rcases lt_trichotomy (c i) 0 with h | h | h
          · have := hxsge i h
            rw [div_le_iff₀ (neg_pos.mpr h)] at this
            nlinarith
          · rw [h]
            simpa using ha1 i h.ge
          · rcases hxsmem with h0 | ⟨q, hq, hqx⟩
            · rw [h0]
              simpa using ha1 i h.le
            · have hd : 0 < -c q := neg_pos.mpr hq
              have hmul : xs * (-c q) = a q := by rw [hqx]; exact div_mul_cancel₀ _ hd.ne'
              have hmul2 : c i * (xs * (-c q)) = c i * a q := by rw [hmul]
              have := ha2 i q h hq
              by_contra hcon
              push_neg at hcon
              nlinarith [mul_pos hcon hd]
        have := hR xx hxx0 hxxR
        intro j
        have h := this (Fin.castSucc j)
        simpa [xx] using h
      obtain ⟨y', hy'0, hy'⟩ := ih (I ⊕ (I × I)) R' hR'
      let y0 : I → ℚ := fun i => ∑ t, y' t * W t i
      have hy00 : ∀ i, 0 ≤ y0 i := fun i => Finset.sum_nonneg (fun t _ => mul_nonneg (hy'0 t) (W0 t i))
      have swap2 : ∀ v : I → ℚ, ∑ i, y0 i * v i = ∑ t, y' t * ∑ i, W t i * v i := by
        intro v
        simp only [y0, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      have hs : ∀ j : Fin k, 0 < ∑ i, y0 i * R i (Fin.castSucc j) := by
        intro j
        rw [swap2]
        exact hy' j
      have hlast : 0 ≤ ∑ i, y0 i * c i := by
        rw [swap2]
        exact Finset.sum_nonneg (fun t _ => mul_nonneg (hy'0 t) (W2 t))
      let T : ℚ := 1 + ∑ j : Fin k, |R i0 (Fin.castSucc j)| / ∑ i, y0 i * R i (Fin.castSucc j)
      have hT1 : 1 ≤ T := by
        have : 0 ≤ ∑ j : Fin k, |R i0 (Fin.castSucc j)| / ∑ i, y0 i * R i (Fin.castSucc j) :=
          Finset.sum_nonneg (fun j _ => div_nonneg (abs_nonneg _) (hs j).le)
        simp only [T]
        linarith
      have hTj : ∀ j : Fin k, |R i0 (Fin.castSucc j)| / ∑ i, y0 i * R i (Fin.castSucc j) ≤ T - 1 := by
        intro j
        have := Finset.single_le_sum (f := fun j : Fin k => |R i0 (Fin.castSucc j)| / ∑ i, y0 i * R i (Fin.castSucc j))
          (fun j _ => div_nonneg (abs_nonneg _) (hs j).le) (Finset.mem_univ j)
        simp only [T]
        linarith
      refine ⟨fun i => T * y0 i + (if i = i0 then 1 else 0), fun i => ?_, fun j => ?_⟩
      · have := mul_nonneg (by linarith : (0:ℚ) ≤ T) (hy00 i)
        show 0 ≤ T * y0 i + (if i = i0 then 1 else 0)
        split_ifs <;> linarith
      · have key : ∀ j', ∑ i, (T * y0 i + (if i = i0 then 1 else 0)) * R i j' =
            T * ∑ i, y0 i * R i j' + R i0 j' := by
          intro j'
          simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, ite_mul]
        rw [key]
        induction j using Fin.lastCases with
        | last =>
          have h1 : 0 ≤ T * ∑ i, y0 i * R i (Fin.last k) := mul_nonneg (by linarith) hlast
          have h2 : 0 < R i0 (Fin.last k) := hi0
          linarith
        | cast j =>
          have h1 := hTj j
          have h2 := hs j
          rw [div_le_iff₀ h2] at h1
          have h3 := neg_abs_le (R i0 (Fin.castSucc j))
          nlinarith
  constructor
  · intro H
    let R : Fin m ⊕ Fin n → Fin n → ℚ :=
      Sum.elim (fun i j => A i j - b i) (fun j' j => if j' ∈ P ∧ j = j' then 1 else 0)
    obtain ⟨y, hy0, hy⟩ := L n (Fin m ⊕ Fin n) R (by
      intro x hx0 hxR
      by_contra hne
      push_neg at hne
      obtain ⟨j0, hj0⟩ := hne
      have hs : 0 < ∑ j, x j := lt_of_lt_of_le (lt_of_le_of_ne (hx0 j0) (Ne.symm hj0))
        (Finset.single_le_sum (fun j _ => hx0 j) (Finset.mem_univ j0))
      have hP : ∀ j ∈ P, x j = 0 := by
        intro j hj
        have h := hxR (Sum.inr j)
        simp [R, hj] at h
        linarith [hx0 j]
      have hok : ok (fun j => x j / ∑ j, x j) := by
        refine ⟨fun j => div_nonneg (hx0 j) hs.le, ?_, fun i => ?_⟩
        · rw [← Finset.sum_div, div_self hs.ne']
        · have h := hxR (Sum.inl i)
          simp only [R, Sum.elim_inl, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
          have e : ∑ j, A i j * (x j / ∑ j, x j) = (∑ j, A i j * x j) / ∑ j, x j := by
            rw [Finset.sum_div]
            congr 1
            ext j
            ring
          rw [e, div_le_iff₀ hs]
          linarith
      have h := H _ hok
      rw [Finset.sum_eq_zero (fun j hj => by simp [hP j hj])] at h
      exact lt_irrefl _ h)
    let y1 : Fin m → ℚ := fun i => y (Sum.inl i)
    have hy1 : ∀ j, j ∉ P → 0 < ∑ i, y1 i * (A i j - b i) := by
      intro j hj
      have h := hy j
      rw [Fintype.sum_sum_type] at h
      have h2 : ∑ j', y (Sum.inr j') * R (Sum.inr j') j = 0 := by
        refine Finset.sum_eq_zero (fun j' _ => ?_)
        by_cases h1 : j' ∈ P
        · have : j ≠ j' := fun e => hj (e ▸ h1)
          simp [R, this]
        · simp [R, h1]
      rw [h2, add_zero] at h
      simpa [R, y1] using h
    let M : Fin m → Fin n → ℚ := fun i j => A i j - b i
    by_cases hS : ∑ i, y1 i = 0
    · refine ⟨y1, fun i => hy0 _, ?_, hy1⟩
      have : ∀ i, y1 i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hy0 (Sum.inl i))).mp hS i (Finset.mem_univ i)
      simp [this]
    · have hSpos : 0 < ∑ i, y1 i :=
        lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => hy0 (Sum.inl i))) (Ne.symm hS)
      have hmem : (∑ i, (y1 i / ∑ i, y1 i) • M i) ∈ convexHull ℚ (Set.range M) :=
        (convex_convexHull ℚ _).sum_mem (fun i _ => div_nonneg (hy0 _) hSpos.le)
          (by rw [← Finset.sum_div, div_self hS])
          (fun i _ => subset_convexHull ℚ _ (Set.mem_range_self i))
      obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hwz⟩ := eq_pos_convex_span_of_mem_convexHull hmem
      have hσ : ∀ t, ∃ i, M i = z t := fun t => hz (Set.mem_range_self t)
      choose σ hσ using hσ
      refine ⟨fun i => ∑ t, if σ t = i then w t else 0, fun i => Finset.sum_nonneg (fun t _ => ?_), ?_, ?_⟩
      · split_ifs
        · exact (hw t).le
        · exact le_refl _
      · calc (Finset.univ.filter fun i => 0 < ∑ t, if σ t = i then w t else 0).card
            ≤ (Finset.univ.image σ).card := by
              apply Finset.card_le_card
              intro i hi
              simp only [Finset.mem_filter] at hi
              by_contra hni
              simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hni
              have : (∑ t, if σ t = i then w t else 0) = 0 :=
                Finset.sum_eq_zero (fun t _ => if_neg (hni t))
              linarith [hi.2]
          _ ≤ Fintype.card ι := Finset.card_image_le.trans (le_of_eq Finset.card_univ)
          _ ≤ Module.finrank ℚ (vectorSpan ℚ (Set.range z)) + 1 := hai.card_le_finrank_succ
          _ ≤ n + 1 := by
              have := Submodule.finrank_le (vectorSpan ℚ (Set.range z))
              rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
              omega
      · intro j hj
        have e1 : ∑ i, (∑ t, if σ t = i then w t else 0) * (A i j - b i) = ∑ t, w t * z t j := by
          simp only [Finset.sum_mul, ite_mul, zero_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          simp [Finset.sum_ite_eq, ← hσ t, M]
        have e2 : ∑ t, w t * z t j = (∑ i, y1 i * (A i j - b i)) / ∑ i, y1 i := by
          have := congrFun hwz j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
          rw [this, Finset.sum_div]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [M]
          ring
        rw [e1, e2]
        exact div_pos (hy1 j hj) hSpos
  · rintro ⟨y, hy0, -, hy⟩ x hx
    obtain ⟨hx0, hx1, hxA⟩ := hx
    by_contra hle
    push_neg at hle
    have hP : ∀ j ∈ P, x j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hx0 j)).mp
        (le_antisymm hle (Finset.sum_nonneg (fun j _ => hx0 j)))
    have h1 : ∑ i, y i * (∑ j, A i j * x j - b i) ≤ 0 :=
      Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hy0 i) (by linarith [hxA i]))
    have h2 : ∑ i, y i * (∑ j, A i j * x j - b i) = ∑ j, x j * ∑ i, y i * (A i j - b i) := by
      have e : ∀ i, ∑ j, A i j * x j - b i = ∑ j, x j * (A i j - b i) := by
        intro i
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx1, one_mul]
        congr 1
        exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      simp only [e, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
    have h3 : 0 < ∑ j, x j * ∑ i, y i * (A i j - b i) := by
      have hex2 : ∃ j, j ∉ P ∧ 0 < x j := by
        by_contra hc
        push_neg at hc
        have hz : ∀ j, x j = 0 := fun j =>
          if hj : j ∈ P then hP j hj else le_antisymm (hc j hj) (hx0 j)
        simp [hz] at hx1
      obtain ⟨j0, hj0P, hj0⟩ := hex2
      apply lt_of_lt_of_le (mul_pos hj0 (hy j0 hj0P))
      apply Finset.single_le_sum (f := fun j => x j * ∑ i, y i * (A i j - b i)) (fun j _ => ?_)
        (Finset.mem_univ j0)
      by_cases hj : j ∈ P
      · simp [hP j hj]
      · exact mul_nonneg (hx0 j) (hy j hj).le
    linarith
