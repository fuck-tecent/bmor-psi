import Mathlib

namespace GranvillePrimeColumnRegroupingProof

lemma prod_tuple_injective {J : ℕ} {P : Fin J → Finset ℕ}
    (hprime : ∀ i, ∀ p ∈ P i, p.Prime)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (S : Finset (Fin J)) :
    Function.Injective (fun t : (∀ i : S, ↥(P i.val)) => ∏ i : S, (t i : ℕ)) := by
  classical
  intro t₁ t₂ heq
  funext i
  apply Subtype.ext
  have hp1 : (t₁ i : ℕ).Prime := hprime i.val (t₁ i).1 (t₁ i).2
  have hdvd : (t₁ i : ℕ) ∣ ∏ j : S, (t₂ j : ℕ) := by
    dsimp only at heq
    rw [← heq]
    exact Finset.dvd_prod_of_mem (fun j : S => (t₁ j : ℕ)) (Finset.mem_univ i)
  have hex : ∃ j : S, (t₁ i : ℕ) ∣ (t₂ j : ℕ) := by
    have hprime_dvd : ∀ (s : Finset S), (t₁ i : ℕ) ∣ ∏ j ∈ s, (t₂ j : ℕ) →
        ∃ j ∈ s, (t₁ i : ℕ) ∣ (t₂ j : ℕ) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro h1
        exact absurd (Nat.dvd_one.mp h1) hp1.ne_one
      | insert a s ha ih =>
        intro h
        rw [Finset.prod_insert ha] at h
        rcases hp1.dvd_mul.mp h with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · rcases ih h2 with ⟨j, hj, hjd⟩
          exact ⟨j, Finset.mem_insert_of_mem hj, hjd⟩
    rcases hprime_dvd Finset.univ hdvd with ⟨j, _, hjd⟩
    exact ⟨j, hjd⟩
  rcases hex with ⟨j, hjd⟩
  have hp2 : (t₂ j : ℕ).Prime := hprime j.val (t₂ j).1 (t₂ j).2
  have hpeq : (t₁ i : ℕ) = (t₂ j : ℕ) := (hp2.eq_one_or_self_of_dvd _ hjd).resolve_left hp1.ne_one
  have hij : i = j := by
    by_contra hne
    have hne_val : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    have hmem2 : (t₁ i : ℕ) ∈ P j.val := hpeq ▸ (t₂ j).2
    exact Finset.disjoint_left.mp (hdisj i.val j.val hne_val) (t₁ i).2 hmem2
  subst hij
  exact hpeq

lemma sum_inv_prod_eq_prod_sum {J : ℕ} (P : Fin J → Finset ℕ) (S : Finset (Fin J)) :
    (∑ t : (∀ i : S, ↥(P i.val)), 1 / ((∏ i : S, (t i : ℕ) : ℕ) : ℝ)) =
      ∏ i ∈ S, ∑ p ∈ P i, 1 / (p : ℝ) := by
  classical
  have hterm : ∀ t : (∀ i : S, ↥(P i.val)),
      1 / ((∏ i : S, (t i : ℕ) : ℕ) : ℝ) = ∏ i : S, (1 / ((t i : ℕ) : ℝ)) := by
    intro t
    rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : S) (p : ↥(P i.val)) => 1 / ((p : ℕ) : ℝ))]
  rw [← Finset.prod_coe_sort S (fun i => ∑ p ∈ P i, 1 / (p : ℝ))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact Finset.sum_coe_sort (P i.val) (fun p => 1 / (p : ℝ))

end GranvillePrimeColumnRegroupingProof

theorem Conjectures.Goldbach.GranvillePrimeColumnRegrouping : (by
  classical
  exact ∀ (J : ℕ) (P : Fin J → Finset ℕ) (A : ℝ)
    (F : Finset (Fin J) → ℕ → ℕ → ℂ),
    0 ≤ A → (∀ i, ∀ p ∈ P i, p.Prime) →
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
    let V := fun i => ∑ p ∈ P i, 1 / (p : ℝ)
    (∀ i, 1 ≤ V i) →
    let I := (Finset.univ : Finset (Fin J))
    let Z := fun S : Finset (Fin J) =>
      (Finset.univ : Finset (∀ i : S, ↥(P i.val))).image
        (fun t => ∏ i : S, (t i : ℕ))
    let d := fun (t : ∀ i, ↥(P i)) (S : Finset (Fin J)) => ∏ i ∈ S, (t i : ℕ)
    (∀ S ∈ I.powerset.erase ∅, ∀ b ∈ Z (I \ S), ‖∑ z ∈ Z S, F S b z‖ ≤ A) →
    ‖∑ t : (∀ i, ↥(P i)), ∑ S ∈ I.powerset.erase ∅,
      F S (d t (I \ S)) (d t S) / (d t (I \ S) : ℂ)‖ ≤
      ((2 : ℝ) ^ J - 1) * A * ∏ i, V i) := by
  classical
  intro J P A F hA hprime hdisj V hV I Z d hF
  rw [Finset.sum_comm]
  have htri : ‖∑ S ∈ I.powerset.erase ∅, ∑ t : (∀ i, ↥(P i)),
        F S (d t (I \ S)) (d t S) / (d t (I \ S) : ℂ)‖ ≤
      ∑ S ∈ I.powerset.erase ∅, ‖∑ t : (∀ i, ↥(P i)),
        F S (d t (I \ S)) (d t S) / (d t (I \ S) : ℂ)‖ := norm_sum_le _ _
  have hsingle : ∀ S ∈ I.powerset.erase ∅,
      ‖∑ t : (∀ i, ↥(P i)), F S (d t (I \ S)) (d t S) / (d t (I \ S) : ℂ)‖ ≤ A * ∏ i, V i := by
    intro S hS
    -- Split t : ∀ i, P i into (u : ∀ i : S, P i) and (v : ∀ i : I \ S, P i)
    let e : (∀ i : Fin J, ↥(P i)) ≃ (∀ i : S, ↥(P i.val)) × (∀ i : (I \ S : Finset (Fin J)), ↥(P i.val)) :=
      { toFun := fun t => (fun i => t i.val, fun i => t i.val),
        invFun := fun uv i =>
          if hi : i ∈ S then uv.1 ⟨i, hi⟩
          else uv.2 ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩,
        left_inv := fun t => by
          funext i
          by_cases hi : i ∈ S <;> simp [hi],
        right_inv := fun uv => by
          ext i
          · simp [i.2]
          · have hnot : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
            simp [hnot] }
    have hsum_eq : ∑ t : (∀ i, ↥(P i)), F S (d t (I \ S)) (d t S) / (d t (I \ S) : ℂ) =
        ∑ v : (∀ i : (I \ S : Finset (Fin J)), ↥(P i.val)),
          (∑ u : (∀ i : S, ↥(P i.val)),
            F S (∏ i : (I \ S : Finset (Fin J)), (v i : ℕ)) (∏ i : S, (u i : ℕ))) /
            ((∏ i : (I \ S : Finset (Fin J)), (v i : ℕ) : ℕ) : ℂ) := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hdS : d (e.symm (u, v)) S = ∏ i : S, (u i : ℕ) := by
        dsimp only [d, e]
        rw [← Finset.prod_coe_sort S]
        refine Finset.prod_congr rfl fun i _ => by simp [i.2]
      have hdC : d (e.symm (u, v)) (I \ S) = ∏ i : (I \ S : Finset (Fin J)), (v i : ℕ) := by
        dsimp only [d, e]
        rw [← Finset.prod_coe_sort (I \ S)]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hnot : i.val ∉ S := (Finset.mem_sdiff.mp i.2).2
        simp [hnot]
      rw [hdS, hdC]
    rw [hsum_eq]
    have hV_prod : ∏ i ∈ I \ S, V i ≤ ∏ i : Fin J, V i := by
      have hsub : I \ S ⊆ I := Finset.sdiff_subset
      have h1 : ∀ i ∈ I, 1 ≤ V i := fun i _ => hV i
      have hpos : ∀ i ∈ I \ S, 0 ≤ V i := fun i _ => le_trans zero_le_one (hV i)
      have hcompl : 1 ≤ ∏ i ∈ I \ (I \ S), V i := by
        have hgen : ∀ (T : Finset (Fin J)), 1 ≤ ∏ i ∈ T, V i := by
          intro T
          induction T using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
              _ ≤ V a * ∏ i ∈ s, V i := mul_le_mul (hV a) ih zero_le_one (le_trans zero_le_one (hV a))
        exact hgen (I \ (I \ S))
      calc ∏ i ∈ I \ S, V i = (∏ i ∈ I \ S, V i) * 1 := (mul_one _).symm
        _ ≤ (∏ i ∈ I \ S, V i) * (∏ i ∈ I \ (I \ S), V i) :=
            mul_le_mul_of_nonneg_left hcompl (Finset.prod_nonneg hpos)
        _ = ∏ i ∈ I, V i := by rw [mul_comm, Finset.prod_sdiff hsub]
    calc ‖∑ v : (∀ i : (I \ S : Finset (Fin J)), ↥(P i.val)),
            (∑ u : (∀ i : S, ↥(P i.val)),
              F S (∏ i : (I \ S : Finset (Fin J)), (v i : ℕ)) (∏ i : S, (u i : ℕ))) /
              ((∏ i : (I \ S : Finset (Fin J)), (v i : ℕ) : ℕ) : ℂ)‖
        ≤ ∑ v : (∀ i : (I \ S : Finset (Fin J)), ↥(P i.val)),
            ‖(∑ u : (∀ i : S, ↥(P i.val)),
              F S (∏ i : (I \ S : Finset (Fin J)), (v i : ℕ)) (∏ i : S, (u i : ℕ))) /
              ((∏ i : (I \ S : Finset (Fin J)), (v i : ℕ) : ℕ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ v : (∀ i : (I \ S : Finset (Fin J)), ↥(P i.val)),
            A * (1 / ((∏ i : (I \ S : Finset (Fin J)), (v i : ℕ) : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [norm_div, Complex.norm_natCast]
          have hb_mem : (∏ i : (I \ S : Finset (Fin J)), (v i : ℕ)) ∈ Z (I \ S) :=
            Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
          have hZ_sum : ∑ u : (∀ i : S, ↥(P i.val)),
                F S (∏ i : (I \ S : Finset (Fin J)), (v i : ℕ)) (∏ i : S, (u i : ℕ)) =
              ∑ z ∈ Z S, F S (∏ i : (I \ S : Finset (Fin J)), (v i : ℕ)) z := by
            dsimp only [Z]
            symm
            exact Finset.sum_image (fun u₁ _ u₂ _ h =>
              GranvillePrimeColumnRegroupingProof.prod_tuple_injective hprime hdisj S h)
          rw [hZ_sum, mul_one_div]
          exact div_le_div_of_nonneg_right (hF S hS _ hb_mem) (Nat.cast_nonneg _)
      _ = A * ∑ v : (∀ i : (I \ S : Finset (Fin J)), ↥(P i.val)),
            1 / ((∏ i : (I \ S : Finset (Fin J)), (v i : ℕ) : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = A * ∏ i ∈ I \ S, V i := by
          rw [GranvillePrimeColumnRegroupingProof.sum_inv_prod_eq_prod_sum P (I \ S)]
      _ ≤ A * ∏ i, V i := mul_le_mul_of_nonneg_left hV_prod hA
  calc ‖∑ S ∈ I.powerset.erase ∅, ∑ t : (∀ i, ↥(P i)),
          F S (d t (I \ S)) (d t S) / (d t (I \ S) : ℂ)‖
      ≤ ∑ S ∈ I.powerset.erase ∅, ‖∑ t : (∀ i, ↥(P i)),
          F S (d t (I \ S)) (d t S) / (d t (I \ S) : ℂ)‖ := htri
    _ ≤ ∑ _S ∈ I.powerset.erase ∅, A * ∏ i, V i := Finset.sum_le_sum hsingle
    _ = ((I.powerset.erase ∅).card : ℝ) * (A * ∏ i, V i) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((2 : ℝ) ^ J - 1) * A * ∏ i, V i := by
        have hcard : (I.powerset.erase ∅).card = 2 ^ J - 1 := by
          rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset I), Finset.card_powerset,
            Finset.card_univ, Fintype.card_fin]
        rw [hcard, Nat.cast_sub (Nat.one_le_two_pow)]
        push_cast; ring
