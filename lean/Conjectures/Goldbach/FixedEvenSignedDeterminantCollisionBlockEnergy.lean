import Mathlib
open Finset

theorem Conjectures.Goldbach.FixedEvenSignedDeterminantCollisionBlockEnergy : (by
  classical
  exact ∀ (H b b' D : ℕ) (F V : Finset ℤ) (a : ℤ × ℤ × ℤ → ℂ),
    2*H < b → 2*H < b' → (b = b' ∨ Nat.Coprime b b') →
    0 ∉ F → 0 ∉ V →
    (∀ n ∈ V, n.natAbs.divisors.card ≤ D) →
    let J := (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0
    let Δ := fun h h' : ℤ => if b = b' then h-h' else h*b'-h'*b
    let X := F ×ˢ (J ×ˢ J)
    let R := fun n : ℤ => X.filter (fun x => x.1 * Δ x.2.1 x.2.2 = n)
    let W := if b = b' then J.card else 1
    let B := 2*D*W
    (∀ x ∈ X, ‖a x‖ ≤ 1) →
    (∀ h ∈ J, ∀ h' ∈ J, Δ h h' = 0 ↔ b = b' ∧ h = h') ∧
    (∀ n ∈ V, (R n).card ≤ 2*n.natAbs.divisors.card*W) ∧
    (∑ n ∈ V, ‖∑ x ∈ R n, a x‖^2) ≤
      (B : ℝ) * (↑(min (B*V.card) (F.card*J.card^2)) : ℝ)) := by
  classical
  intro H b b' D F V a hb hb' hc hf hv hd J Δ X R W B ha
  have rng (h : ℤ) (hh : h ∈ J) : -(H:ℤ) ≤ h ∧ h ≤ H :=
    mem_Icc.mp (mem_erase.mp hh).2
  have unique (hne : b ≠ b') (x y u v : ℤ)
      (hx : -(H:ℤ) ≤ x ∧ x ≤ H) (hu : -(H:ℤ) ≤ u ∧ u ≤ H)
      (he : Δ x y = Δ u v) : x = u ∧ y = v := by
    simp only [Δ,ite_eq_right hne] at he
    have hz : (x-u)*b' = (y-v)*b := by linarith only [he]
    have ht := congrArg Int.natAbs hz
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at ht
    have hm : b ∣ (x-u).natAbs :=
      (hc.resolve_left hne).dvd_of_dvd_mul_right (by rw [ht];exact dvd_mul_left _ _)
    have hxu : x = u := by
      by_contra h
      have := Nat.le_of_dvd (show 0 < (x-u).natAbs by omega) hm
      omega
    subst u
    have hh : (y-v)*(b:ℤ) = 0 := by simpa using hz.symm
    exact ⟨rfl,sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (by omega))⟩
  have cap (n : ℤ) (hn : n ∈ V) : (R n).card ≤ 2*n.natAbs.divisors.card*W := by
    have hn0 : n ≠ 0 := by rintro rfl;exact hv hn
    let T : Finset ℤ := if b = b' then J else {0}
    let f := fun x : ℤ × ℤ × ℤ => ((decide (x.1 < 0),x.1.natAbs),
      if b = b' then x.2.1 else (0:ℤ))
    have hT : T.card = W := by unfold T W;split <;> simp
    rw [← hT,show 2 = (univ : Finset Bool).card by decide,← card_product,← card_product]
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨hu,he⟩ := mem_filter.mp hx
      have hx' := (mem_product.mp (mem_product.mp hu).2).1
      refine mem_product.mpr ⟨mem_product.mpr ⟨mem_univ _,Nat.mem_divisors.mpr ⟨?_,by omega⟩⟩,?_⟩
      · rw [← he,Int.natAbs_mul]
        exact dvd_mul_right _ _
      · dsimp [f,T]
        split <;> simp [hx']
    intro x hx z hz h
    obtain ⟨hu,he⟩ := mem_filter.mp hx
    obtain ⟨hu',he'⟩ := mem_filter.mp hz
    have hx' := (mem_product.mp (mem_product.mp hu).2).1
    have hz' := (mem_product.mp (mem_product.mp hu').2).1
    simp only [f,Prod.mk.injEq,decide_eq_decide] at h
    have hf' : x.1 = z.1 := by omega
    have hnz : z.1 ≠ 0 := fun e => hf (e ▸ (mem_product.mp hu').1)
    rw [hf'] at he
    have hh := mul_left_cancel₀ hnz (he.trans he'.symm)
    refine Prod.ext hf' (Prod.ext ?_ ?_)
    · by_cases hne : b = b'
      · simpa only [ite_eq_left hne] using h.2
      exact (unique hne _ _ _ _ (rng _ hx') (rng _ hz') hh).1
    · by_cases hne : b = b'
      · have ha' := h.2
        simp only [Δ,ite_eq_left hne] at hh ha'
        omega
      exact (unique hne _ _ _ _ (rng _ hx') (rng _ hz') hh).2
  refine ⟨?_,cap,?_⟩
  · intro x hx y hy
    by_cases hne : b = b'
    · simp [Δ,hne,sub_eq_zero]
    have h0 : Δ (0:ℤ) 0 = 0 := by simp [Δ]
    refine iff_of_false (fun he => ?_) (fun h => hne h.1)
    exact (mem_erase.mp hx).1 (unique hne x y 0 0 (rng _ hx) (by simp) (he.trans h0.symm)).1
  have leB (n : ℤ) (hn : n ∈ V) : (R n).card ≤ B :=
    (cap n hn).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hd n hn)))
  have total : ∑ n ∈ V, (R n).card ≤ min (B*V.card) (F.card*J.card^2) := by
    apply le_min
    · apply (sum_le_sum leB).trans
      simp [mul_comm]
    have dis : (V : Set ℤ).PairwiseDisjoint R := by
      intro n _ m _ hn
      exact disjoint_left.mpr fun x hx hx' =>
        hn ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hx').2)
    rw [← card_biUnion dis]
    apply (card_le_card (show V.biUnion R ⊆ X by
      intro x hx
      obtain ⟨n,_,h⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp h).1)).trans
    simp [X,sq]
  calc
    _ ≤ ∑ n ∈ V, (B:ℝ) * (R n).card := by
      apply sum_le_sum
      intro n hn
      have h : ‖∑ x ∈ R n, a x‖ ≤ ((R n).card:ℝ) := by
        apply (norm_sum_le _ _).trans
        simpa using sum_le_sum (s := R n) (fun x hx => ha x (mem_filter.mp hx).1)
      rw [sq]
      exact mul_le_mul (h.trans (Nat.cast_le.mpr (leB n hn))) h (norm_nonneg _) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum,← Nat.cast_sum]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr total) (by positivity)
