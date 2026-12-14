import Mathlib

private theorem apb_scale (x : ℝ) (j : ℕ) :
    4 * (x / 4^(j+1)) = x / 4^j := by
  rw [pow_succ, div_mul_eq_div_div, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]

private theorem apb_join (k N : ℕ) (hk : 3 ≤ k) (A B : Finset ℕ)
    (ha : A ⊆ Finset.Icc 1 N) (hb : B ⊆ Finset.Icc 1 N)
    (fa : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A)
    (fb : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ B) :
    ∃ U : Finset ℕ, U ⊆ Finset.Icc 1 (N * 4) ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ U) ∧
      (∑ n ∈ A, (n : ℝ)⁻¹) + (B.card : ℝ) / ↑(N * 4) ≤
        ∑ n ∈ U, (n : ℝ)⁻¹ := by
  let f : ℕ → ℕ := fun b => 3 * N + b
  let C := B.image f
  have left : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N :=
    fun _ hx => Finset.mem_Icc.mp (ha hx)
  have right : ∀ x ∈ C, 3 * N < x ∧ x ≤ N * 4 := by
    intro x hx
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hx
    have h := Finset.mem_Icc.mp (hb hb')
    dsimp [f]
    omega
  have bounds : A ∪ C ⊆ Finset.Icc 1 (N * 4) := by
    intro x hx
    apply Finset.mem_Icc.mpr
    rcases Finset.mem_union.mp hx with h | h
    · have := left x h
      omega
    · have := right x h
      omega
  have low : ∀ x ∈ A ∪ C, x ≤ 3 * N → x ∈ A := by
    intro x hx he
    exact (Finset.mem_union.mp hx).resolve_right (fun h => (right x h).1.not_ge he)
  refine ⟨A ∪ C, bounds, ?_, ?_⟩
  · rintro ⟨a, d, hd, hp⟩
    have h0 : a ∈ A ∪ C := by simpa using hp 0 (by omega)
    rcases Finset.mem_union.mp h0 with ha0 | hc0
    · have aN := (left a ha0).2
      have h2 := (Finset.mem_Icc.mp (bounds (hp 2 (by omega)))).2
      have h1 : a + d ∈ A ∪ C := by simpa using hp 1 (by omega)
      have dN := (left _ (low _ h1 (by omega))).2
      apply fa
      refine ⟨a, d, hd, ?_⟩
      intro i hi
      induction i with
      | zero =>
        rw [zero_mul, add_zero]
        exact ha0
      | succ i ih =>
        have hprev := (left _ (ih (by omega))).2
        apply low _ (hp _ hi)
        rw [Nat.succ_mul]
        omega
    · have aN := (right a hc0).1
      apply fb
      refine ⟨a - 3 * N, d, hd, ?_⟩
      intro i hi
      have hc : a + i * d ∈ C := by
        apply (Finset.mem_union.mp (hp i hi)).resolve_left
        intro h
        have := (left _ h).2
        omega
      obtain ⟨b, hb', he⟩ := Finset.mem_image.mp hc
      dsimp [f] at he
      have eq : a - 3 * N + i * d = b := by omega
      exact eq.symm ▸ hb'
  · have dis : Disjoint A C := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have hx' := (left x hx).2
      have hy' := (right x hy).1
      omega
    rw [Finset.sum_union dis]
    refine add_le_add le_rfl ?_
    have inj : Set.InjOn f (B : Set ℕ) := by
      intro x _ y _ h
      exact Nat.add_left_cancel h
    change (B.card : ℝ) / ↑(N * 4) ≤ ∑ n ∈ B.image f, (n : ℝ)⁻¹
    rw [Finset.sum_image inj]
    calc
      _ = ∑ _b ∈ B, (↑(N * 4) : ℝ)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro b h
        have h' := right (f b) (Finset.mem_image.mpr ⟨b, h, rfl⟩)
        have pos : 0 < f b := by omega
        exact inv_anti₀ (by exact_mod_cast pos) (by exact_mod_cast h'.2)

theorem Conjectures.Erdos.ApFreeReciprocalBlocks : ((
letI := Classical.propDecidable;
let APFree (B : Finset ℕ) (k : ℕ) : Prop :=
  ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ B;
let r (k N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ B : Finset ℕ, (∀ b ∈ B, 1 ≤ b ∧ b ≤ N) ∧ APFree B k ∧ B.card = m};
∀ k J : ℕ, 3 ≤ k →
  (∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (4^(J+1)) ∧ APFree A k ∧
    (∑ j ∈ Finset.range (J+1), (r k (4^j) : ℝ) / 4^j) ≤
      4 * ∑ n ∈ A, (n : ℝ)⁻¹) ∧
  (∀ B : Finset ℕ, B ⊆ Finset.Icc 1 (4^(J+1)) → APFree B k →
    (∑ n ∈ B, (n : ℝ)⁻¹) ≤
      4 * ∑ j ∈ Finset.range (J+1), (r k (4^(j+1)) : ℝ) / 4^(j+1))
)) := by
  intro APFree r k J hk
  have bounded (N : ℕ) : BddAbove {m : ℕ | ∃ B : Finset ℕ,
      (∀ b ∈ B, 1 ≤ b ∧ b ≤ N) ∧ APFree B k ∧ B.card = m} := by
    refine ⟨(Finset.Icc 1 N).card, ?_⟩
    rintro m ⟨B, hb, _, rfl⟩
    exact Finset.card_le_card (fun b h => Finset.mem_Icc.mpr (hb b h))
  have empty : APFree ∅ k := by
    rintro ⟨a, d, _, hp⟩
    exact Finset.notMem_empty _ (hp 0 (by omega))
  have attain (N : ℕ) : ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 N ∧
      APFree B k ∧ B.card = r k N := by
    have hne : {m : ℕ | ∃ B : Finset ℕ,
        (∀ b ∈ B, 1 ≤ b ∧ b ≤ N) ∧ APFree B k ∧ B.card = m}.Nonempty :=
      ⟨0, ∅, by simp, empty, rfl⟩
    obtain ⟨B, hb, hf, he⟩ := Nat.sSup_mem hne (bounded N)
    exact ⟨B, fun b h => Finset.mem_Icc.mpr (hb b h), hf, he⟩
  constructor
  · have lower (t : ℕ) : ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (4^t) ∧ APFree A k ∧
        (∑ j ∈ Finset.range t, (r k (4^j) : ℝ) / 4^j) ≤
          4 * ∑ n ∈ A, (n : ℝ)⁻¹ := by
      induction t with
      | zero => exact ⟨∅, Finset.empty_subset _, empty, by simp⟩
      | succ t ih =>
        obtain ⟨A, ha, fa, hw⟩ := ih
        obtain ⟨B, hb, fb, he⟩ := attain (4^t)
        obtain ⟨U, hu, fu, hs⟩ := apb_join k (4^t) hk A B ha hb fa fb
        refine ⟨U, by rw [pow_succ]; exact hu, fu, ?_⟩
        rw [Finset.sum_range_succ]
        have hcast : (↑((4 : ℕ)^t * 4) : ℝ) = 4^(t+1) := by
          rw [pow_succ]
          norm_cast
        rw [he, hcast] at hs
        have hm := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4)
        rw [mul_add, apb_scale] at hm
        exact (add_le_add hw le_rfl).trans hm
    exact lower (J+1)
  · have slice (j : ℕ) (B : Finset ℕ) (hb : B ⊆ Finset.Icc 1 (4^(j+1)))
        (hf : APFree B k) (hl : ∀ n ∈ B, 4^j ≤ n) :
        (∑ n ∈ B, (n : ℝ)⁻¹) ≤ 4 * ((r k (4^(j+1)) : ℝ) / 4^(j+1)) := by
      have hc : B.card ≤ r k (4^(j+1)) :=
        le_csSup (bounded (4^(j+1))) ⟨B, fun _ h => Finset.mem_Icc.mp (hb h), hf, rfl⟩
      rw [apb_scale]
      calc
        _ ≤ ∑ _n ∈ B, ((4 : ℝ)^j)⁻¹ := by
          apply Finset.sum_le_sum
          intro n hn
          exact inv_anti₀ (by positivity) (by exact_mod_cast hl n hn)
        _ = (B.card : ℝ) / 4^j := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    have sub (B D : Finset ℕ) (hf : APFree B k) (hs : D ⊆ B) : APFree D k := by
      rintro ⟨a, d, hd, hp⟩
      exact hf ⟨a, d, hd, fun i hi => hs (hp i hi)⟩
    induction J with
    | zero =>
      intro B hb hf
      rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      apply slice 0 B hb hf
      intro n hn
      rw [pow_zero]
      exact (Finset.mem_Icc.mp (hb hn)).1
    | succ J ih =>
      intro B hb hf
      rw [Finset.sum_range_succ, mul_add,
        ← Finset.sum_filter_add_sum_filter_not B (fun n => n ≤ 4^(J+1))]
      apply add_le_add
      · apply ih
        · intro n hn
          obtain ⟨hn', hle⟩ := Finset.mem_filter.mp hn
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hb hn')).1, hle⟩
        · exact sub B _ hf (Finset.filter_subset _ _)
      · apply slice (J+1)
        · exact fun _ hn => hb (Finset.mem_filter.mp hn).1
        · exact sub B _ hf (Finset.filter_subset _ _)
        · intro n hn
          exact le_of_not_ge (Finset.mem_filter.mp hn).2
