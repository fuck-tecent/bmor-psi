import Mathlib

namespace RadoSingleEquation

lemma line_sum {k : ℕ} {ι : Type} [Fintype ι] (l : Combinatorics.Line (Fin (k+1)) ι)
    (x : Fin (k+1)) :
    ∑ i, ((l x i : Fin (k+1)) : ℕ) = ∑ i, ((l 0 i : Fin (k+1)) : ℕ) +
      (x : ℕ) * (Finset.univ.filter (fun i => l.idxFun i = none)).card := by
  classical
  rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Combinatorics.Line.coe_apply]
  cases h : l.idxFun i <;> simp

lemma vdw (r k : ℕ) : ∃ W, ∀ χ : ℕ → ℕ, (∀ j, 1 ≤ j → j ≤ W → χ j < r) →
    ∃ a d, 1 ≤ a ∧ 1 ≤ d ∧ a + k * d ≤ W ∧ ∀ j, j ≤ k → χ (a + j * d) = χ a := by
  classical
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin (k+1)) (Fin (r+1))
  refine ⟨1 + Fintype.card ι * k, fun χ hχ => ?_⟩
  obtain ⟨l, col, hl⟩ := hι (fun w => ⟨χ (1 + ∑ i, (w i : ℕ)) % (r+1), Nat.mod_lt _ (Nat.succ_pos r)⟩)
  have hd1 : 1 ≤ (Finset.univ.filter (fun i => l.idxFun i = none)).card :=
    Finset.card_pos.mpr ⟨l.proper.choose, by simp [l.proper.choose_spec]⟩
  have hsum := line_sum l
  generalize (Finset.univ.filter (fun i => l.idxFun i = none)).card = d at hd1 hsum
  have hbound : ∀ x : Fin (k+1), 1 + ∑ i, ((l x i : Fin (k+1)) : ℕ) ≤ 1 + Fintype.card ι * k := by
    intro x
    have : ∑ i, ((l x i : Fin (k+1)) : ℕ) ≤ ∑ _i : ι, k :=
      Finset.sum_le_sum (fun i _ => Fin.is_le _)
    simpa using this
  have hval : ∀ x : Fin (k+1), χ (1 + ∑ i, ((l x i : Fin (k+1)) : ℕ)) =
      χ (1 + ∑ i, ((l 0 i : Fin (k+1)) : ℕ)) := by
    intro x
    have h1 := congrArg Fin.val (hl x)
    have h0 := congrArg Fin.val (hl 0)
    simp only at h1 h0
    have b1 := hχ _ (by omega) (hbound x)
    have b0 := hχ _ (by omega) (hbound 0)
    rw [Nat.mod_eq_of_lt (by omega)] at h1 h0
    omega
  refine ⟨1 + ∑ i, ((l 0 i : Fin (k+1)) : ℕ), d, by omega, hd1, ?_, ?_⟩
  · have := hbound (Fin.last k)
    rw [hsum (Fin.last k)] at this
    simp only [Fin.val_last] at this
    omega
  · intro j hj
    have := hval ⟨j, by omega⟩
    rw [hsum ⟨j, by omega⟩] at this
    simpa [add_assoc] using this

lemma brauer (lam mu : ℕ) (hmu : 1 ≤ mu) (r : ℕ) :
    ∃ L, ∀ χ : ℕ → ℕ, (∀ j, 1 ≤ j → j ≤ L → χ j < r) →
    ∃ a d, 1 ≤ a ∧ 1 ≤ d ∧ a + lam * d ≤ L ∧ mu * d ≤ L ∧
      χ (a + lam * d) = χ a ∧ χ (mu * d) = χ a := by
  induction r with
  | zero => exact ⟨1, fun χ h => absurd (h 1 le_rfl le_rfl) (Nat.not_lt_zero _)⟩
  | succ r ih =>
    obtain ⟨L', hL'⟩ := ih
    obtain ⟨W, hW⟩ := vdw (r+1) (lam * L' + 1)
    refine ⟨mu * W * (L' + 1), fun χ hχ => ?_⟩
    have hWL : W ≤ mu * W * (L'+1) := by
      simpa using Nat.mul_le_mul (Nat.mul_le_mul_right W hmu) (Nat.succ_le_succ (Nat.zero_le L'))
    obtain ⟨a, D, ha, hD, hab, hmono⟩ := hW χ (fun j h1 h2 => hχ j h1 (h2.trans hWL))
    have hexp : (lam * L' + 1) * D = lam * L' * D + D := by ring
    rw [hexp] at hab
    have hDW : D ≤ W := by omega
    have hkey : ∀ n, n ≤ L' → mu * (n * D) ≤ mu * W * (L'+1) := by
      intro n hn
      calc mu * (n * D) ≤ mu * (L' * W) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hDW)
        _ = mu * W * L' := by ring
        _ ≤ mu * W * (L'+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
    by_cases h : ∃ j, 1 ≤ j ∧ j ≤ L' ∧ χ (mu * (j * D)) = χ a
    · obtain ⟨j, hj1, hj2, hj⟩ := h
      have hjl : lam * (j * D) ≤ lam * L' * D := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hj2)
      refine ⟨a, j * D, ha, Nat.mul_pos hj1 hD, by omega, hkey j hj2, ?_, hj⟩
      have := hmono (lam * j) (Nat.le_succ_of_le (Nat.mul_le_mul_left _ hj2))
      rwa [mul_assoc] at this
    · push Not at h
      have hc' : χ a < r + 1 := hχ a ha (by omega)
      obtain ⟨a', d', ha', hd', hab', hmd', h1, h2⟩ := hL'
        (fun j => if χ (mu * (j * D)) < χ a then χ (mu * (j * D)) else χ (mu * (j * D)) - 1) (by
          intro j hj1 hj2
          have t1 := h j hj1 hj2
          have t2 := hχ (mu * (j * D)) (Nat.mul_pos hmu (Nat.mul_pos hj1 hD)) (hkey j hj2)
          by_cases t3 : χ (mu * (j * D)) < χ a
          · simp only [t3, ite_true]; omega
          · simp only [t3, ite_false]; omega)
      have n1 := h (a' + lam * d') (by omega) hab'
      have n2 := h a' ha' (by omega)
      have n3 := h (mu * d') (Nat.mul_pos hmu hd') hmd'
      have e1 : mu * (a' * D) + lam * (mu * (d' * D)) = mu * ((a' + lam * d') * D) := by ring
      have e2 : mu * (mu * (d' * D)) = mu * (mu * d' * D) := by ring
      refine ⟨mu * (a' * D), mu * (d' * D), Nat.mul_pos hmu (Nat.mul_pos ha' hD),
        Nat.mul_pos hmu (Nat.mul_pos hd' hD), ?_, ?_, ?_, ?_⟩
      · rw [e1]; exact hkey _ hab'
      · rw [e2]; exact hkey _ hmd'
      · rw [e1]; split_ifs at h1 <;> omega
      · rw [e2]; split_ifs at h2 <;> omega

lemma config (r lam mu : ℕ) (hmu : 1 ≤ mu) (χ : ℕ → Fin r) :
    ∃ a d, 1 ≤ a ∧ 1 ≤ d ∧ χ (a + lam * d) = χ a ∧ χ (mu * d) = χ a := by
  obtain ⟨L, hL⟩ := brauer lam mu hmu r
  obtain ⟨a, d, ha, hd, -, -, h1, h2⟩ := hL (fun n => (χ n : ℕ)) (fun j _ _ => (χ j).isLt)
  exact ⟨a, d, ha, hd, Fin.ext h1, Fin.ext h2⟩

lemma core (m r : ℕ) (c : Fin m → ℤ) (I J : Finset (Fin m)) (hJ : J ⊆ I)
    (hI : ∑ i ∈ I, c i = 0) (lam mu : ℕ) (hmu : 1 ≤ mu)
    (h : (lam : ℤ) * ∑ i ∈ J, c i + (mu : ℤ) * ∑ i ∈ Iᶜ, c i = 0) (χ : ℕ → Fin r) :
    ∃ (col : Fin r) (x : Fin m → ℕ), (∀ i : Fin m, 1 ≤ x i ∧ χ (x i) = col) ∧
      Finset.sum Finset.univ (fun i : Fin m => c i * (x i : ℤ)) = 0 := by
  classical
  obtain ⟨a, d, ha, hd, h1, h2⟩ := config r lam mu hmu χ
  refine ⟨χ a, fun i => if i ∈ I then (if i ∈ J then a + lam * d else a) else mu * d, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs
    · exact ⟨by omega, h1⟩
    · exact ⟨ha, rfl⟩
    · exact ⟨Nat.mul_pos hmu hd, h2⟩
  · have e : ∀ i, c i * (((if i ∈ I then (if i ∈ J then a + lam * d else a) else mu * d : ℕ)) : ℤ)
        = (if i ∈ I then c i else 0) * a + (if i ∈ J then c i else 0) * (lam * d)
          + (if i ∈ Iᶜ then c i else 0) * (mu * d) := by
      intro i
      by_cases hi : i ∈ I
      · by_cases hj : i ∈ J
        · simp only [hi, hj, ite_true, Finset.mem_compl, not_true_eq_false, ite_false]
          push_cast; ring
        · simp only [hi, hj, ite_true, Finset.mem_compl, not_true_eq_false, ite_false]
          ring
      · have hj : i ∉ J := fun hj => hi (hJ hj)
        simp only [hi, hj, ite_true, Finset.mem_compl, not_false_eq_true, ite_false]
        push_cast; ring
    rw [Finset.sum_congr rfl (fun i _ => e i)]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hI]; linear_combination (d:ℤ) * h

end RadoSingleEquation
theorem Conjectures.Goldbach.Rado1933PartitionRegularityHomogeneousEquation : (letI := Classical.propDecidable;
∀ (m r : ℕ) (c : Fin m → ℤ),
  1 ≤ m → 1 ≤ r →
  (∀ i : Fin m, c i ≠ 0) →
  (∃ I : Finset (Fin m), I.Nonempty ∧ Finset.sum I c = 0) →
  ∀ (χ : ℕ → Fin r),
    ∃ (col : Fin r) (x : Fin m → ℕ),
      (∀ i : Fin m, 1 ≤ x i ∧ χ (x i) = col) ∧
      Finset.sum Finset.univ (fun i : Fin m => c i * (x i : ℤ)) = 0) := by
  intro m r c hm hr hc ⟨I, ⟨i0, hi0⟩, hI⟩ χ
  by_cases hs : (∑ i ∈ Iᶜ, c i) * c i0 ≤ 0
  · refine RadoSingleEquation.core m r c I {i0} (by simpa using hi0) hI
      (∑ i ∈ Iᶜ, c i).natAbs (c i0).natAbs (Int.natAbs_pos.mpr (hc i0)) ?_ χ
    rw [Finset.sum_singleton, Int.natCast_natAbs, Int.natCast_natAbs]
    generalize (∑ i ∈ Iᶜ, c i) = s at *
    rcases abs_cases s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases abs_cases (c i0) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h3] <;> nlinarith
  · have e : ∑ i ∈ I.erase i0, c i = - c i0 := by
      have := Finset.add_sum_erase I c hi0; linarith
    refine RadoSingleEquation.core m r c I (I.erase i0) (Finset.erase_subset _ _) hI
      (∑ i ∈ Iᶜ, c i).natAbs (c i0).natAbs (Int.natAbs_pos.mpr (hc i0)) ?_ χ
    rw [e, Int.natCast_natAbs, Int.natCast_natAbs]
    generalize (∑ i ∈ Iᶜ, c i) = s at *
    rcases abs_cases s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases abs_cases (c i0) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h3] <;> nlinarith
