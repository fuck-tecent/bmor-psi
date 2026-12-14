import Mathlib

open Polynomial UniqueFactorizationMonoid

namespace Conjectures.Goldbach.TgfqtDrop_aux

theorem single_bound {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p]
    (x : ℝ) (hx : 0 ≤ x) (hu : ∀ a b, p a → p b → a = b) :
    (∑ a ∈ s, if p a then x else 0) ≤ x := by
  by_cases h : ∃ a ∈ s, p a
  · obtain ⟨a, ha, hpa⟩ := h
    rw [Finset.sum_eq_single_of_mem a ha, ite_eq_left hpa]
    exact fun b _ hne => ite_eq_right (fun hb => hne (hu b a hb hpa))
  · push Not at h
    rw [Finset.sum_eq_zero (fun a ha => ite_eq_right (h a ha))]
    exact hx

end Conjectures.Goldbach.TgfqtDrop_aux

theorem Conjectures.Goldbach.TgfqtDrop : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    let L := fun (f : Polynomial K) => ∑ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a then (P.natDegree : ℝ) else 0
    ∀ (n : ℕ) (h : Polynomial K), h ≠ 0 → h.natDegree < n →
    ∀ (j : ℕ) (C : Polynomial K), j ≤ n → M j C → IsCoprime C h → (∑ᶠ b : Polynomial K, if M (n-j) b ∧ ¬ IsCoprime b h then L (h+C*b) else 0) < (n : ℝ)) := by
  classical
  intro K _ _ q M L n h hh hn j C hj hC _
  let S := (normalizedFactors h).toFinset
  have mem (P : Polynomial K) : P ∈ S ↔ Irreducible P ∧ P.Monic ∧ P ∣ h :=
    Multiset.mem_toFinset.trans (Polynomial.mem_normalizedFactors_iff hh)
  have bound : (∑ P ∈ S, (P.natDegree : ℝ)) < n := by
    have hd : (∏ P ∈ S, P) ∣ h := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
      exact (Multiset.prod_dvd_prod_of_le (Multiset.dedup_le _)).trans
        (prod_normalizedFactors hh).dvd
    have ht := (natDegree_le_of_dvd hd hh).trans_lt hn
    rw [natDegree_prod_of_monic _ _ (fun P hP => ((mem P).mp hP).2.1)] at ht
    exact_mod_cast ht
  let A := fun b : Polynomial K => M (n-j) b ∧ ¬ IsCoprime b h
  let B := fun (b P : Polynomial K) =>
    P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ h + C*b = P^a
  have deg (b) (hb : A b) : (h + C*b).natDegree = n := by
    have he : (C*b).natDegree = n := by
      rw [natDegree_mul hC.1.ne_zero hb.1.1.ne_zero, hC.2, hb.1.2, Nat.add_sub_of_le hj]
    exact (natDegree_add_eq_right_of_natDegree_lt (hn.trans_eq he.symm)).trans he
  have row (b : Polynomial K) :
      (if A b then L (h+C*b) else 0) =
      ∑ P ∈ S, if A b ∧ B b P then (P.natDegree : ℝ) else 0 := by
    by_cases hb : A b
    · simp only [hb, ite_true, true_and]
      change (∑ᶠ P, if B b P then (P.natDegree : ℝ) else 0) = _
      apply finsum_eq_sum_of_support_subset
      intro P hP
      have ht : B b P := by
        by_contra ht
        exact hP (ite_eq_right ht)
      obtain ⟨hm, hi, a, _, he⟩ := ht
      refine (mem P).mpr ⟨hi, hm, hi.dvd_iff_not_isCoprime.mpr ?_⟩
      intro hc
      have hc' : IsCoprime (h+C*b) h := he.symm ▸ hc.pow_left
      have hc'' : IsCoprime (h*1+C*b) h := by simpa using hc'
      exact hb.2 hc''.of_mul_add_left_left.of_mul_left_right
    · simp [hb]
  change (∑ᶠ b, if A b then L (h+C*b) else 0) < (n : ℝ)
  rw [finsum_def]
  split
  · rw [Finset.sum_congr rfl (fun b _ => row b)]
    rw [Finset.sum_comm]
    refine lt_of_le_of_lt (Finset.sum_le_sum ?_) bound
    intro P hP
    apply Conjectures.Goldbach.TgfqtDrop_aux.single_bound _ _ _ (by positivity)
    rintro b c ⟨hb, _, hi, a, _, e⟩ ⟨hc, _, _, d, _, f⟩
    have he := deg b hb
    have hf := deg c hc
    rw [e, natDegree_pow] at he
    rw [f, natDegree_pow] at hf
    have had := Nat.eq_of_mul_eq_mul_right hi.natDegree_pos (he.trans hf.symm)
    subst d
    exact mul_left_cancel₀ hC.1.ne_zero (add_left_cancel (e.trans f.symm))
  · exact_mod_cast (Nat.zero_le h.natDegree).trans_lt hn
