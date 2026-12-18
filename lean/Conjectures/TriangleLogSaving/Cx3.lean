import Mathlib

namespace Cx3Proof

noncomputable section

private def hStep (j : ℕ) : ℝ := Real.log (1 + 1 / (j : ℝ))

private def flipList (L : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  L.map (fun p => (p.1, -p.2))

private def block : ℕ → ℕ → List (ℕ × ℤ)
  | 0, a => [(a, 1)]
  | k + 1, a => block k a ++ (flipList (block k (a + 1))).reverse

private def listVal (L : List (ℕ × ℤ)) : ℝ :=
  (L.map (fun p => (p.2 : ℝ) * hStep p.1)).sum

private def prefixVal (L : List (ℕ × ℤ)) (r : ℕ) : ℝ :=
  listVal (L.take r)

private def repeatBlock : ℕ → List (ℕ × ℤ) → List (ℕ × ℤ)
  | 0, _ => []
  | q + 1, B => repeatBlock q B ++ B

private lemma hStep_pos {a : ℕ} (ha : 1 ≤ a) : 0 < hStep a := by
  unfold hStep
  apply Real.log_pos
  have ha' : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  linarith [div_pos one_pos ha']

private lemma listVal_nil : listVal [] = 0 := by simp [listVal]

private lemma listVal_append (L₁ L₂ : List (ℕ × ℤ)) :
    listVal (L₁ ++ L₂) = listVal L₁ + listVal L₂ := by
  simp [listVal, List.map_append, List.sum_append]

private lemma listVal_reverse (L : List (ℕ × ℤ)) :
    listVal L.reverse = listVal L := by
  simp [listVal, List.map_reverse, List.sum_reverse]

private lemma listVal_flipList (L : List (ℕ × ℤ)) :
    listVal (flipList L) = -listVal L := by
  induction L with
  | nil => simp [flipList, listVal]
  | cons p tl ih =>
    simp only [flipList, listVal, List.map_cons, List.sum_cons, Int.cast_neg, neg_mul] at ih ⊢
    linarith

private lemma prefixVal_append_le (L₁ L₂ : List (ℕ × ℤ)) {r : ℕ} (hr : r ≤ L₁.length) :
    prefixVal (L₁ ++ L₂) r = prefixVal L₁ r := by
  unfold prefixVal
  rw [List.take_append_of_le_length hr]

private lemma prefixVal_append_ge (L₁ L₂ : List (ℕ × ℤ)) {r : ℕ} (hr : L₁.length ≤ r) :
    prefixVal (L₁ ++ L₂) r = listVal L₁ + prefixVal L₂ (r - L₁.length) := by
  unfold prefixVal
  rw [List.take_append, List.take_of_length_le hr, listVal_append]

private lemma flipList_length (L : List (ℕ × ℤ)) : (flipList L).length = L.length := by
  simp [flipList]

private lemma prefixVal_reverse_flip (L : List (ℕ × ℤ)) {s : ℕ} (_hs : s ≤ L.length) :
    prefixVal (flipList L).reverse s = prefixVal L (L.length - s) - listVal L := by
  unfold prefixVal
  have h1 : (flipList L).reverse.take s = (flipList (L.drop (L.length - s))).reverse := by
    rw [List.take_reverse]
    simp only [flipList, List.length_map, List.map_drop]
  rw [h1, listVal_reverse, listVal_flipList]
  have hsplit : L.take (L.length - s) ++ L.drop (L.length - s) = L := List.take_append_drop _ _
  have hval := congrArg listVal hsplit
  rw [listVal_append] at hval
  linarith

private lemma block_length (k a : ℕ) : (block k a).length = 2 ^ k := by
  induction k generalizing a with
  | zero => simp [block]
  | succ k ih =>
    simp [block, flipList_length, ih, pow_succ, mul_two]

private lemma block_mem (k a : ℕ) :
    ∀ p ∈ block k a, a ≤ p.1 ∧ p.1 ≤ a + k ∧ |p.2| = 1 := by
  induction k generalizing a with
  | zero =>
    intro p hp
    simp only [block, List.mem_singleton] at hp
    subst hp
    norm_num
  | succ k ih =>
    intro p hp
    simp only [block, List.mem_append, List.mem_reverse, flipList, List.mem_map] at hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := ih a p hp
      exact ⟨h1, by omega, h3⟩
    · obtain ⟨h1, h2, h3⟩ := ih (a + 1) q hq
      exact ⟨by omega, by omega, by simpa using h3⟩

private lemma block_val_zero (a : ℕ) : listVal (block 0 a) = hStep a := by
  simp [block, listVal]

private lemma block_val_succ (k a : ℕ) :
    listVal (block (k + 1) a) = listVal (block k a) - listVal (block k (a + 1)) := by
  simp only [block, listVal_append, listVal_reverse, listVal_flipList]
  ring

private lemma block_val_eq_integral (k a : ℕ) (ha : 1 ≤ a) :
    listVal (block k a) =
      ∫ x in (0 : ℝ)..1,
        (k.factorial : ℝ) / ∏ i ∈ Finset.range (k + 1), ((a : ℝ) + (i : ℝ) + x) := by
  induction k generalizing a with
  | zero =>
    rw [block_val_zero]
    have hrange : ∀ x : ℝ,
        ((0 : ℕ).factorial : ℝ) / ∏ i ∈ Finset.range (0 + 1), ((a : ℝ) + (i : ℝ) + x) =
          1 / ((a : ℝ) + x) := by
      intro x; simp
    simp_rw [hrange]
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Real.log ((a : ℝ) + t)) (1 / ((a : ℝ) + x)) x := by
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hpos : (0 : ℝ) < (a : ℝ) + x := by linarith [hx.1]
      have h1 : HasDerivAt (fun t : ℝ => (a : ℝ) + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add (a : ℝ)
      simpa [one_div] using h1.log hpos.ne'
    have hcont : ContinuousOn (fun x : ℝ => (1 : ℝ) / ((a : ℝ) + x)) (Set.uIcc 0 1) := by
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hpos : (0 : ℝ) < (a : ℝ) + x := by linarith [hx.1]
      exact (continuousAt_const.div (continuousAt_const.add continuousAt_id) hpos.ne').continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    unfold hStep
    rw [add_zero, ← Real.log_div (by linarith) ha_pos.ne']
    congr 1
    field_simp [ha_pos.ne']
  | succ k ih =>
    rw [block_val_succ, ih a ha, ih (a + 1) (by omega)]
    have hcont : ∀ b : ℕ, 1 ≤ b →
        ContinuousOn (fun x : ℝ =>
          (k.factorial : ℝ) / ∏ i ∈ Finset.range (k + 1), ((b : ℝ) + (i : ℝ) + x))
          (Set.uIcc 0 1) := by
      intro b hb x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hprod_pos : 0 < ∏ i ∈ Finset.range (k + 1), ((b : ℝ) + (i : ℝ) + x) := by
        apply Finset.prod_pos
        intro i _
        have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
        have hi' : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        linarith [hx.1]
      have hprod_cont : ContinuousAt
          (fun t : ℝ => ∏ i ∈ Finset.range (k + 1), ((b : ℝ) + (i : ℝ) + t)) x := by
        fun_prop
      exact (continuousAt_const.div hprod_cont hprod_pos.ne').continuousWithinAt
    rw [← intervalIntegral.integral_sub (hcont a ha).intervalIntegrable (hcont (a + 1) (by omega)).intervalIntegrable]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hha : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
    have hprod_pos : ∀ b : ℕ, 1 ≤ b →
        ∏ i ∈ Finset.range (k + 1), ((b : ℝ) + (i : ℝ) + x) ≠ 0 := by
      intro b hb
      apply ne_of_gt
      apply Finset.prod_pos
      intro i _
      have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      have hi' : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith [hx.1]
    have hP1 : ∏ i ∈ Finset.range (k + 1 + 1), ((a : ℝ) + (i : ℝ) + x) =
        (∏ i ∈ Finset.range (k + 1), ((a : ℝ) + (i : ℝ) + x)) *
          ((a : ℝ) + ((k + 1 : ℕ) : ℝ) + x) := Finset.prod_range_succ _ _
    have hP2 : ∏ i ∈ Finset.range (k + 1 + 1), ((a : ℝ) + (i : ℝ) + x) =
        ((a : ℝ) + x) * ∏ i ∈ Finset.range (k + 1), (((a + 1 : ℕ) : ℝ) + (i : ℝ) + x) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero, mul_comm ((a : ℝ) + x)]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      push_cast
      ring
    have hne_big : ∏ i ∈ Finset.range (k + 1 + 1), ((a : ℝ) + (i : ℝ) + x) ≠ 0 := by
      rw [hP1]
      refine mul_ne_zero (hprod_pos a ha) ?_
      have hk' : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith [hx.1]
    have hne1 := hprod_pos a ha
    have hne2 := hprod_pos (a + 1) (by omega)
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    rw [hfac]
    have hsub : (k.factorial : ℝ) / ∏ i ∈ Finset.range (k + 1), ((a : ℝ) + (i : ℝ) + x) -
        (k.factorial : ℝ) / ∏ i ∈ Finset.range (k + 1), (((a + 1 : ℕ) : ℝ) + (i : ℝ) + x) =
        ((k.factorial : ℝ) * ((a : ℝ) + ((k + 1 : ℕ) : ℝ) + x) -
         (k.factorial : ℝ) * ((a : ℝ) + x)) /
          ∏ i ∈ Finset.range (k + 1 + 1), ((a : ℝ) + (i : ℝ) + x) := by
      rw [sub_div]
      congr 1
      · rw [hP1, mul_div_mul_right _ _ (by linarith [hx.1, (Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))])]
      · rw [hP2, mul_comm ((a : ℝ) + x), mul_div_mul_right _ _ (by linarith [hx.1])]
    dsimp only
    rw [hsub]
    congr 1
    ring

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hfs (hfa.trans hga)

private lemma block_val_bounds (k a : ℕ) (ha : 1 ≤ a) :
    (k.factorial : ℝ) / ((a + k + 1 : ℝ) ^ (k + 1)) ≤ listVal (block k a) ∧
    listVal (block k a) ≤ (k.factorial : ℝ) / ((a : ℝ) ^ (k + 1)) := by
  rw [block_val_eq_integral k a ha]
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcont : ContinuousOn (fun x : ℝ =>
      (k.factorial : ℝ) / ∏ i ∈ Finset.range (k + 1), ((a : ℝ) + (i : ℝ) + x))
      (Set.uIcc 0 1) := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hprod_pos : 0 < ∏ i ∈ Finset.range (k + 1), ((a : ℝ) + (i : ℝ) + x) := by
      apply Finset.prod_pos; intro i _
      linarith [hx.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℝ))]
    have hprod_cont : ContinuousAt
        (fun t : ℝ => ∏ i ∈ Finset.range (k + 1), ((a : ℝ) + (i : ℝ) + t)) x := by
      fun_prop
    exact (continuousAt_const.div hprod_cont hprod_pos.ne').continuousWithinAt
  have hfac_nonneg : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
  constructor
  · have h1 : (k.factorial : ℝ) / ((a + k + 1 : ℝ) ^ (k + 1)) =
        ∫ _x in (0 : ℝ)..1, (k.factorial : ℝ) / ((a + k + 1 : ℝ) ^ (k + 1)) := by
      simp
    rw [h1]
    apply intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hcont.intervalIntegrable
    intro x hx
    apply div_le_div_of_nonneg_left hfac_nonneg
    · apply Finset.prod_pos; intro i _
      linarith [hx.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℝ))]
    · calc ∏ i ∈ Finset.range (k + 1), ((a : ℝ) + (i : ℝ) + x)
          ≤ ∏ _i ∈ Finset.range (k + 1), ((a : ℝ) + (k : ℝ) + 1) := by
            apply prod_le_prod_nonneg
            · intro i _; linarith [hx.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℝ))]
            · intro i hi
              have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have hik' : (i : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hik
              linarith [hx.2]
        _ = ((a : ℝ) + (k : ℝ) + 1) ^ (k + 1) := by
            rw [Finset.prod_const, Finset.card_range]
  · have h1 : (k.factorial : ℝ) / ((a : ℝ) ^ (k + 1)) =
        ∫ _x in (0 : ℝ)..1, (k.factorial : ℝ) / ((a : ℝ) ^ (k + 1)) := by
      simp
    rw [h1]
    apply intervalIntegral.integral_mono_on zero_le_one hcont.intervalIntegrable intervalIntegrable_const
    intro x hx
    apply div_le_div_of_nonneg_left hfac_nonneg (pow_pos ha_pos _)
    calc ((a : ℝ) ^ (k + 1))
        = ∏ _i ∈ Finset.range (k + 1), (a : ℝ) := by
            rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range (k + 1), ((a : ℝ) + (i : ℝ) + x) := by
            apply prod_le_prod_nonneg
            · intro i _; linarith
            · intro i _; linarith [hx.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ (i : ℝ))]

private lemma block_val_pos (k a : ℕ) (ha : 1 ≤ a) : 0 < listVal (block k a) := by
  have h := (block_val_bounds k a ha).1
  have hpos : (0 : ℝ) < (k.factorial : ℝ) / ((a + k + 1 : ℝ) ^ (k + 1)) := by
    apply div_pos
    · exact Nat.cast_pos.mpr (Nat.factorial_pos k)
    · apply pow_pos
      have : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
  linarith

private lemma block_val_antitone (k a : ℕ) (ha : 1 ≤ a) :
    listVal (block (k + 1) a) ≤ listVal (block k a) := by
  rw [block_val_succ]
  linarith [block_val_pos k (a + 1) (by omega)]

private lemma block_val_le_one (k a : ℕ) (ha : 1 ≤ a) :
    listVal (block (k + 1) a) ≤ hStep a - hStep (a + 1) := by
  induction k with
  | zero =>
    rw [block_val_succ, block_val_zero, block_val_zero]
  | succ k ih =>
    exact (block_val_antitone (k + 1) a ha).trans ih

private lemma block_prefixVal_bounds (k a : ℕ) (ha : 1 ≤ a) :
    ∀ r ≤ (block k a).length, 0 ≤ prefixVal (block k a) r ∧ prefixVal (block k a) r ≤ hStep a := by
  induction k generalizing a with
  | zero =>
    intro r hr
    rw [block_length] at hr
    have hr' : r = 0 ∨ r = 1 := by omega
    rcases hr' with rfl | rfl
    · simp [prefixVal, listVal_nil, (hStep_pos ha).le]
    · simp [prefixVal, block, listVal, (hStep_pos ha).le]
  | succ k ih =>
    intro r hr
    by_cases hle : r ≤ (block k a).length
    · rw [block, prefixVal_append_le _ _ hle]
      exact ih a ha r hle
    · have hge : (block k a).length ≤ r := le_of_not_ge hle
      rw [block, prefixVal_append_ge _ _ hge]
      have hs : r - (block k a).length ≤ (block k (a + 1)).length := by
        rw [block_length] at hr hge ⊢
        rw [block_length]
        rw [pow_succ, mul_two] at hr
        omega
      rw [prefixVal_reverse_flip (block k (a + 1)) hs]
      have hih := ih (a + 1) (by omega) ((block k (a + 1)).length - (r - (block k a).length)) (Nat.sub_le _ _)
      have hdiff : listVal (block k a) - listVal (block k (a + 1)) = listVal (block (k + 1) a) :=
        (block_val_succ k a).symm
      have hpos := block_val_pos (k + 1) a ha
      have hle1 := block_val_le_one k a ha
      constructor <;> linarith [hih.1, hih.2]

private lemma repeatBlock_length (q : ℕ) (B : List (ℕ × ℤ)) :
    (repeatBlock q B).length = q * B.length := by
  induction q with
  | zero => simp [repeatBlock]
  | succ q ih =>
    simp [repeatBlock, ih, Nat.succ_mul]

private lemma repeatBlock_val (q : ℕ) (B : List (ℕ × ℤ)) :
    listVal (repeatBlock q B) = (q : ℝ) * listVal B := by
  induction q with
  | zero => simp [repeatBlock, listVal_nil]
  | succ q ih =>
    rw [repeatBlock, listVal_append, ih]
    push_cast; ring

private lemma repeatBlock_mem (q : ℕ) (B : List (ℕ × ℤ)) :
    ∀ p ∈ repeatBlock q B, p ∈ B := by
  induction q with
  | zero => simp [repeatBlock]
  | succ q ih =>
    intro p hp
    simp only [repeatBlock, List.mem_append] at hp
    rcases hp with hp | hp
    · exact ih p hp
    · exact hp

private lemma repeatBlock_prefixVal_bounds (q : ℕ) (B : List (ℕ × ℤ)) (M : ℝ)
    (hB_pos : 0 ≤ listVal B)
    (hB_pref : ∀ r ≤ B.length, 0 ≤ prefixVal B r ∧ prefixVal B r ≤ M) :
    ∀ r ≤ (repeatBlock q B).length,
      0 ≤ prefixVal (repeatBlock q B) r ∧
      prefixVal (repeatBlock q B) r ≤ (q : ℝ) * listVal B + M := by
  induction q with
  | zero =>
    intro r hr
    simp only [repeatBlock, List.length_nil, Nat.le_zero] at hr
    subst hr
    have hM : 0 ≤ M := by
      have := hB_pref 0 (Nat.zero_le _)
      simp [prefixVal, listVal_nil] at this
      exact this
    simp [prefixVal, listVal_nil, hM]
  | succ q ih =>
    intro r hr
    by_cases hle : r ≤ (repeatBlock q B).length
    · rw [repeatBlock, prefixVal_append_le _ _ hle]
      have h := ih r hle
      push_cast
      constructor <;> linarith [h.1, h.2]
    · have hge : (repeatBlock q B).length ≤ r := le_of_not_ge hle
      rw [repeatBlock, prefixVal_append_ge _ _ hge, repeatBlock_val]
      have hs : r - (repeatBlock q B).length ≤ B.length := by
        rw [repeatBlock_length, Nat.succ_mul] at hr
        rw [repeatBlock_length] at hge ⊢
        omega
      have hp := hB_pref (r - (repeatBlock q B).length) hs
      have hq0 : (0 : ℝ) ≤ (q : ℝ) * listVal B := mul_nonneg (Nat.cast_nonneg q) hB_pos
      push_cast
      constructor <;> linarith [hp.1, hp.2]

private lemma listVal_take_eq_sum (L : List (ℕ × ℤ)) (d : ℕ × ℤ) (r : ℕ) (hr : r ≤ L.length) :
    ∑ i ∈ Finset.range r, ((L.getD i d).2 : ℝ) * hStep (L.getD i d).1 = prefixVal L r := by
  induction r with
  | zero => simp [prefixVal, listVal_nil]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hr)]
    unfold prefixVal
    have htake : L.take (r + 1) = L.take r ++ [L[r]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
    rw [htake, listVal_append]
    simp only [listVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [List.getD_eq_getElem _ _ (by omega)]

private lemma nat_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, mul_two]
    omega

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma exp_ratio_step {n J k : ℕ} (hn : 10 ≤ n) (hJ_ge : Real.exp (4 * (n : ℝ)) ≤ (J : ℝ))
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    listVal (block (k - 1) J) / listVal (block k J) ≤ 6 * (J : ℝ) := by
  have hJ1 : 1 ≤ J := by
    have h1 : (1 : ℝ) ≤ Real.exp (4 * (n : ℝ)) := Real.one_le_exp (by positivity)
    exact_mod_cast h1.trans hJ_ge
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hupper := (block_val_bounds (k - 1) J hJ1).2
  have hlower := (block_val_bounds k J hJ1).1
  have hk_sub : k - 1 + 1 = k := by omega
  rw [hk_sub] at hupper
  have hden_pos : (0 : ℝ) < (k.factorial : ℝ) / ((J + k + 1 : ℝ) ^ (k + 1)) := by
    apply div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
    apply pow_pos; positivity
  have hfac_rel : ((k - 1).factorial : ℝ) * (k : ℝ) = (k.factorial : ℝ) := by
    cases k with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast; ring
  have hstep1 : listVal (block (k - 1) J) / listVal (block k J) ≤
      ((k - 1).factorial : ℝ) / ((J : ℝ) ^ k) /
        ((k.factorial : ℝ) / ((J + k + 1 : ℝ) ^ (k + 1))) :=
    div_le_div₀ (by positivity) hupper hden_pos hlower
  have hne_fac : ((k - 1).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  have hne_k : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hstep2 : ((k - 1).factorial : ℝ) / ((J : ℝ) ^ k) /
      ((k.factorial : ℝ) / ((J + k + 1 : ℝ) ^ (k + 1))) =
      (((J : ℝ) + (k : ℝ) + 1) / (k : ℝ)) * (1 + ((k : ℝ) + 1) / (J : ℝ)) ^ k := by
    rw [← hfac_rel]
    have hpow : (((J : ℝ) + (k : ℝ) + 1) / (J : ℝ)) ^ k = (1 + ((k : ℝ) + 1) / (J : ℝ)) ^ k := by
      congr 1; field_simp [hJ_pos.ne']; ring
    rw [← hpow, div_pow, pow_succ]
    field_simp [hne_fac, hne_k, hJ_pos.ne']
  -- Bound (n + 1)^2 ≤ J
  have hn1_sq_le_J : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (J : ℝ) := by
    have h2n : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast nat_le_two_pow n
    have h4n : (4 : ℝ) ^ n ≤ Real.exp (4 * (n : ℝ)) := by
      have h4e : (4 : ℝ) ≤ Real.exp 4 := by
        have h2e := two_le_exp_one
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := by gcongr
          _ ≤ (Real.exp 1) ^ 4 := by
              have : (1 : ℝ) ≤ Real.exp 1 := by linarith
              exact pow_le_pow_right₀ this (by norm_num)
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      calc (4 : ℝ) ^ n ≤ (Real.exp 4) ^ n := pow_le_pow_left₀ (by norm_num) h4e n
        _ = Real.exp (4 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    calc ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by gcongr
      _ = (4 : ℝ) ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
      _ ≤ Real.exp (4 * (n : ℝ)) := h4n
      _ ≤ (J : ℝ) := hJ_ge
  have hk1_le_n1 : (k : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by
    push_cast; exact_mod_cast Nat.add_le_add_right hkn 1
  have hk1_le_J : (k : ℝ) + 1 ≤ (J : ℝ) := by
    have hn1_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith [hn1_sq_le_J, hk1_le_n1]
  have hpow_le_3 : (1 + ((k : ℝ) + 1) / (J : ℝ)) ^ k ≤ 3 := by
    have hbase : 1 + ((k : ℝ) + 1) / (J : ℝ) ≤ Real.exp (((k : ℝ) + 1) / (J : ℝ)) := by
      linarith [Real.add_one_le_exp (((k : ℝ) + 1) / (J : ℝ))]
    have hexp_le1 : (k : ℝ) * (((k : ℝ) + 1) / (J : ℝ)) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hJ_pos]
      have hk_le : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by linarith
      nlinarith [hn1_sq_le_J, hk1_le_n1, hk_le]
    calc (1 + ((k : ℝ) + 1) / (J : ℝ)) ^ k
        ≤ (Real.exp (((k : ℝ) + 1) / (J : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) hbase k
      _ = Real.exp ((k : ℝ) * (((k : ℝ) + 1) / (J : ℝ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hexp_le1
      _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hfrac_le : ((J : ℝ) + (k : ℝ) + 1) / (k : ℝ) ≤ 2 * (J : ℝ) := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    calc ((J : ℝ) + (k : ℝ) + 1) / (k : ℝ)
        ≤ ((J : ℝ) + (k : ℝ) + 1) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hk_ge1
      _ = (J : ℝ) + ((k : ℝ) + 1) := by ring
      _ ≤ 2 * (J : ℝ) := by linarith
  calc listVal (block (k - 1) J) / listVal (block k J)
      ≤ (((J : ℝ) + (k : ℝ) + 1) / (k : ℝ)) * (1 + ((k : ℝ) + 1) / (J : ℝ)) ^ k := by
        rw [← hstep2]; exact hstep1
    _ ≤ (2 * (J : ℝ)) * 3 := mul_le_mul hfrac_le hpow_le_3 (by positivity) (by positivity)
    _ = 6 * (J : ℝ) := by ring

private lemma build_multiscale {n J : ℕ} (hn : 10 ≤ n)
    (hJ_ge : Real.exp (4 * (n : ℝ)) ≤ (J : ℝ))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 100) :
    ∀ k ≤ n, ∃ L : List (ℕ × ℤ),
      L.length ≤ 6 * J * (2 ^ (k + 1) - 1) ∧
      (∀ p ∈ L, J ≤ p.1 ∧ p.1 ≤ J + k ∧ |p.2| = 1) ∧
      0 ≤ t - listVal L ∧ t - listVal L < listVal (block k J) ∧
      ∀ r ≤ L.length, 0 ≤ prefixVal L r ∧ prefixVal L r ≤ t + hStep J := by
  have hJ1 : 1 ≤ J := by
    have h1 : (1 : ℝ) ≤ Real.exp (4 * (n : ℝ)) := Real.one_le_exp (by positivity)
    exact_mod_cast h1.trans hJ_ge
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  intro k
  induction k with
  | zero =>
    intro _
    let d0 := listVal (block 0 J)
    have hd0_pos : 0 < d0 := block_val_pos 0 J hJ1
    let q : ℕ := ⌊t / d0⌋₊
    refine ⟨repeatBlock q (block 0 J), ?_, ?_, ?_, ?_, ?_⟩
    · rw [repeatBlock_length, block_length]
      have hq_le : (q : ℝ) ≤ t / d0 := Nat.floor_le (div_nonneg ht0 hd0_pos.le)
      have hd0_lb : 1 / ((J : ℝ) + 1) ≤ d0 := by
        have h := (block_val_bounds 0 J hJ1).1
        simpa [d0] using h
      have hq_le_J : (q : ℝ) ≤ (J : ℝ) := by
        calc (q : ℝ) ≤ t / d0 := hq_le
          _ ≤ (1 / 100) / (1 / ((J : ℝ) + 1)) :=
              div_le_div₀ (by norm_num) ht1 (by positivity) hd0_lb
          _ = ((J : ℝ) + 1) / 100 := by field_simp
          _ ≤ (J : ℝ) := by linarith [(Nat.one_le_cast.mpr hJ1 : (1 : ℝ) ≤ (J : ℝ))]
      have hq_nat : q ≤ J := by exact_mod_cast hq_le_J
      omega
    · intro p hp
      exact block_mem 0 J p (repeatBlock_mem q _ p hp)
    · rw [repeatBlock_val]
      have hq_le : (q : ℝ) ≤ t / d0 := Nat.floor_le (div_nonneg ht0 hd0_pos.le)
      have := (le_div_iff₀ hd0_pos).mp hq_le
      linarith
    · rw [repeatBlock_val]
      have hq_gt : t / d0 < (q : ℝ) + 1 := Nat.lt_floor_add_one (t / d0)
      have := (div_lt_iff₀ hd0_pos).mp hq_gt
      linarith
    · intro r hr
      have hpref := repeatBlock_prefixVal_bounds q (block 0 J) (hStep J) hd0_pos.le
        (block_prefixVal_bounds 0 J hJ1) r hr
      have hq_le : (q : ℝ) * d0 ≤ t := (le_div_iff₀ hd0_pos).mp (Nat.floor_le (div_nonneg ht0 hd0_pos.le))
      exact ⟨hpref.1, by linarith [hpref.2]⟩
  | succ k ih =>
    intro hkn
    obtain ⟨L, hLlen, hLmem, hrem0, hrem_lt, hLpref⟩ := ih (Nat.le_of_succ_le hkn)
    let rem := t - listVal L
    let dk := listVal (block (k + 1) J)
    have hdk_pos : 0 < dk := block_val_pos (k + 1) J hJ1
    let q : ℕ := ⌊rem / dk⌋₊
    let B := block (k + 1) J
    let R := repeatBlock q B
    refine ⟨L ++ R, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, repeatBlock_length, block_length]
      have hq_real : (q : ℝ) ≤ 6 * (J : ℝ) := by
        calc (q : ℝ) ≤ rem / dk := Nat.floor_le (div_nonneg hrem0 hdk_pos.le)
          _ ≤ listVal (block k J) / dk := div_le_div_of_nonneg_right hrem_lt.le hdk_pos.le
          _ ≤ 6 * (J : ℝ) := exp_ratio_step hn hJ_ge (Nat.succ_pos k) hkn
      have hq_nat : q ≤ 6 * J := by exact_mod_cast hq_real
      have hpow_ge : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hstep : 6 * J * (2 ^ (k + 1) - 1) + 6 * J * 2 ^ (k + 1) =
          6 * J * (2 ^ (k + 2) - 1) := by
        have h1 : (2 : ℤ) ^ (k + 2) = (2 : ℤ) ^ (k + 1) + (2 : ℤ) ^ (k + 1) := by
          rw [pow_succ, mul_two]
        zify [hpow_ge, (Nat.one_le_pow (k + 2) 2 (by norm_num))]
        rw [h1]; ring
      calc L.length + q * 2 ^ (k + 1)
          ≤ 6 * J * (2 ^ (k + 1) - 1) + 6 * J * 2 ^ (k + 1) :=
            Nat.add_le_add hLlen (Nat.mul_le_mul_right _ hq_nat)
        _ = 6 * J * (2 ^ (k + 2) - 1) := hstep
    · intro p hp
      simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hLmem p hp
        exact ⟨h1, by omega, h3⟩
      · exact block_mem (k + 1) J p (repeatBlock_mem q B p hp)
    · rw [listVal_append, repeatBlock_val]
      have hq_le : (q : ℝ) * dk ≤ rem := (le_div_iff₀ hdk_pos).mp (Nat.floor_le (div_nonneg hrem0 hdk_pos.le))
      dsimp only [rem, dk, B] at hq_le ⊢
      linarith
    · rw [listVal_append, repeatBlock_val]
      have hq_gt : rem < ((q : ℝ) + 1) * dk := (div_lt_iff₀ hdk_pos).mp (Nat.lt_floor_add_one _)
      dsimp only [rem, dk, B] at hq_gt ⊢
      linarith
    · intro r hr
      by_cases hle : r ≤ L.length
      · rw [prefixVal_append_le _ _ hle]
        exact hLpref r hle
      · have hge : L.length ≤ r := le_of_not_ge hle
        rw [prefixVal_append_ge _ _ hge]
        have hs : r - L.length ≤ R.length := by rw [List.length_append] at hr; omega
        have hRpref := repeatBlock_prefixVal_bounds q B (hStep J) hdk_pos.le
          (block_prefixVal_bounds (k + 1) J hJ1) (r - L.length) hs
        have hLval_nonneg : 0 ≤ listVal L := by
          have := hLpref L.length le_rfl
          simpa [prefixVal, List.take_length] using this.1
        have hq_le : (q : ℝ) * dk ≤ t - listVal L :=
          (le_div_iff₀ hdk_pos).mp (Nat.floor_le (div_nonneg hrem0 hdk_pos.le))
        constructor <;> linarith [hRpref.1, hRpref.2]

end

end Cx3Proof

theorem Conjectures.TriangleLogSaving.Cx3 : (∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
let J := ⌈Real.exp (4*(n:ℝ))⌉₊
let h := fun j : ℕ => Real.log (1+1/(j:ℝ))
∀ t ∈ Set.Icc (0:ℝ) (1/100),
 ∃ (m : ℕ) (j : ℕ → ℕ) (s : ℕ → ℤ),
 (m:ℝ) ≤ Real.exp (6*(n:ℝ)) ∧
 (∀ i < m, J ≤ j i ∧ j i ≤ J+n ∧ |s i| = 1) ∧
 let P := fun r : ℕ => ∑ i ∈ Finset.range r, (s i:ℝ)*h (j i)
 |P m-t| ≤ Real.exp (-2*(n:ℝ)^2) ∧
 ∀ r ≤ m, -h J ≤ P r ∧ P r ≤ t + h J) := by
  refine ⟨10, by norm_num, ?_⟩
  intro n hn J h t ht
  have hJ_ge : Real.exp (4 * (n : ℝ)) ≤ (J : ℝ) := Nat.le_ceil _
  have hJ1 : 1 ≤ J := by
    have h1 : (1 : ℝ) ≤ Real.exp (4 * (n : ℝ)) := Real.one_le_exp (by positivity)
    exact_mod_cast h1.trans hJ_ge
  obtain ⟨L, hLlen, hLmem, hrem0, hrem_lt, hLpref⟩ :=
    Cx3Proof.build_multiscale hn hJ_ge ht.1 ht.2 n le_rfl
  refine ⟨L.length, fun i => (L.getD i (J, 1)).1, fun i => (L.getD i (J, 1)).2, ?_, ?_, ?_, ?_⟩
  · -- m ≤ exp(6n)
    have hJ_le : (J : ℝ) ≤ 2 * Real.exp (4 * (n : ℝ)) := by
      have hceil : (J : ℝ) < Real.exp (4 * (n : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : (1 : ℝ) ≤ Real.exp (4 * (n : ℝ)) := Real.one_le_exp (by positivity)
      linarith
    have h2n_le : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
      calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) Cx3Proof.two_le_exp_one n
        _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have h24_le : (24 : ℝ) ≤ Real.exp (n : ℝ) := by
      have h2_10 : (24 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
      have hpow : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      linarith [h2_10, hpow, h2n_le]
    have hlen_real : (L.length : ℝ) ≤ 6 * (J : ℝ) * (2 : ℝ) ^ (n + 1) := by
      have h1 : L.length ≤ 6 * J * 2 ^ (n + 1) :=
        hLlen.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      exact_mod_cast h1
    calc (L.length : ℝ) ≤ 6 * (J : ℝ) * (2 : ℝ) ^ (n + 1) := hlen_real
      _ = 12 * (J : ℝ) * (2 : ℝ) ^ n := by rw [pow_succ]; ring
      _ ≤ 12 * (2 * Real.exp (4 * (n : ℝ))) * Real.exp (n : ℝ) := by
          gcongr
      _ = 24 * Real.exp (n : ℝ) * Real.exp (4 * (n : ℝ)) := by ring
      _ ≤ Real.exp (n : ℝ) * Real.exp (n : ℝ) * Real.exp (4 * (n : ℝ)) := by gcongr
      _ = Real.exp (6 * (n : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  · intro i hi
    have hmem : L.getD i (J, 1) ∈ L := by
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    exact hLmem _ hmem
  · -- |P m - t| ≤ exp(-2 n^2)
    have hPm : (∑ i ∈ Finset.range L.length, ((L.getD i (J, 1)).2 : ℝ) * h (L.getD i (J, 1)).1) =
        Cx3Proof.listVal L := by
      have := Cx3Proof.listVal_take_eq_sum L (J, 1) L.length le_rfl
      simpa [Cx3Proof.prefixVal, Cx3Proof.hStep, h] using this
    dsimp only
    rw [hPm]
    rw [abs_le]
    have herr : Cx3Proof.listVal (Cx3Proof.block n J) ≤ Real.exp (-2 * (n : ℝ) ^ 2) := by
      have hub := (Cx3Proof.block_val_bounds n J hJ1).2
      have hfac_le : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
        exact_mod_cast Nat.factorial_le_pow n
      have hn_le_exp : (n : ℝ) ^ n ≤ Real.exp ((n : ℝ) ^ 2) := by
        have h1 : (n : ℝ) ≤ Real.exp (n : ℝ) := by linarith [Real.add_one_le_exp (n : ℝ)]
        calc (n : ℝ) ^ n ≤ (Real.exp (n : ℝ)) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg n) h1 n
          _ = Real.exp ((n : ℝ) ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hJpow : Real.exp (4 * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤ (J : ℝ) ^ (n + 1) := by
        calc Real.exp (4 * (n : ℝ) * ((n + 1 : ℕ) : ℝ))
            = (Real.exp (4 * (n : ℝ))) ^ (n + 1) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (J : ℝ) ^ (n + 1) := pow_le_pow_left₀ (by positivity) hJ_ge (n + 1)
      calc Cx3Proof.listVal (Cx3Proof.block n J)
          ≤ (n.factorial : ℝ) / (J : ℝ) ^ (n + 1) := hub
        _ ≤ Real.exp ((n : ℝ) ^ 2) / Real.exp (4 * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
            div_le_div₀ (by positivity) (hfac_le.trans hn_le_exp) (by positivity) hJpow
        _ = Real.exp ((n : ℝ) ^ 2 - 4 * (n : ℝ) * ((n + 1 : ℕ) : ℝ)) := (Real.exp_sub _ _).symm
        _ ≤ Real.exp (-2 * (n : ℝ) ^ 2) := by
            apply Real.exp_le_exp.mpr
            push_cast
            nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
    constructor <;> linarith
  · intro r hr
    have hPr : (∑ i ∈ Finset.range r, ((L.getD i (J, 1)).2 : ℝ) * h (L.getD i (J, 1)).1) =
        Cx3Proof.prefixVal L r := by
      simpa [Cx3Proof.hStep, h] using Cx3Proof.listVal_take_eq_sum L (J, 1) r hr
    dsimp only
    rw [hPr]
    have hp := hLpref r hr
    have hh_pos : 0 < h J := Cx3Proof.hStep_pos hJ1
    exact ⟨by linarith [hp.1], by simpa [Cx3Proof.hStep, h] using hp.2⟩
