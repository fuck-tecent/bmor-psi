import Mathlib

theorem Conjectures.TwinPrimes.Gap184OptimalLongEdgePenalty : (by
  classical
  exact
    ∀ H T : Finset ℕ, ∀ w : ℕ → ℚ, (∀ t ∈ T, 0 ≤ w t) →
    let E := (H ×ˢ H).filter fun e => e.1+184 < e.2
    let inside := fun (S : Finset ℕ) (e : ℕ × ℕ) => e.1 ∈ S ∧ e.2 ∈ S
    let C := H.powerset.filter fun S => S.Nonempty ∧
      ∀ x ∈ S, ∀ y ∈ S, x < y → x+184 < y
    let R := fun t : ℕ => H.filter fun x => Nat.Prime (t+x)
    let M := fun e : ℕ × ℕ => ∑ t ∈ T.filter (fun t => inside (R t) e), w t
    ∃ a : ℕ × ℕ → ℚ, ∃ z : Finset ℕ → ℚ,
      (∀ e ∈ E, 0 ≤ a e) ∧ (∀ S ∈ C, 0 ≤ z S) ∧
      (∀ S ∈ C, (S.card:ℚ)-1 ≤ ∑ e ∈ E.filter (inside S), a e) ∧
      (∀ e ∈ E, (∑ S ∈ C.filter (fun S => inside S e), z S) ≤ M e) ∧
      (∑ e ∈ E, M e * a e) = (∑ S ∈ C, ((S.card:ℚ)-1)*z S) ∧
      ((∑ e ∈ E, M e*a e) < (∑ t ∈ T, w t * (((R t).card:ℚ)-1)) →
        ∃ t ∈ T, 0 < w t ∧ ∃ x ∈ R t, ∃ y ∈ R t, x < y ∧ y ≤ x+184)) := by
  classical
  intro H T w hw E inside C R M
  let P (e : ℕ × ℕ) : Finset ℕ := {e.1,e.2}
  have em (e) (h : e ∈ E) : e.1 ∈ H ∧ e.2 ∈ H ∧ e.1+184 < e.2 := by
    simpa [E,and_assoc] using h
  have pc (e) (h : e ∈ E) : P e ∈ C := by
    obtain ⟨ha,hb,hlt⟩ := em e h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (by simp [P,Finset.insert_subset_iff,ha,hb]),by simp [P],?_⟩
    intro x hx y hy hxy
    simp [P] at hx hy
    omega
  have pe (e) (h : e ∈ E) (f) (h' : f ∈ E) : inside (P f) e ↔ f = e := by
    obtain ⟨_,_,he⟩ := em e h
    obtain ⟨_,_,hf⟩ := em f h'
    constructor
    · intro hi
      simp [inside,P] at hi
      exact Prod.ext (by omega) (by omega)
    · intro hi; subst f; simp [inside,P]
  have pm (e) (h : e ∈ E) : (P e).card = 2 := by
    obtain ⟨_,_,he⟩ := em e h
    exact Finset.card_pair (by omega)
  let z (S : Finset ℕ) := ∑ e ∈ E, if P e = S then M e else 0
  have mc (e) : 0 ≤ M e := Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.mp hi).1
  have cover (S) (h : S ∈ C) : (S.card : ℚ)-1 ≤ ∑ _e ∈ E.filter (inside S), (1 : ℚ) := by
    obtain ⟨hS,hn,hs⟩ := Finset.mem_filter.mp h
    have hh := Finset.mem_powerset.mp hS
    let a := S.min' hn
    have ha : a ∈ S := S.min'_mem hn
    have hle : (S.erase a).card ≤ (E.filter (inside S)).card := by
      apply Finset.card_le_card_of_injOn (fun b => (a,b))
      · intro b hb
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hb
        have hab : a < b := lt_of_le_of_ne (S.min'_le _ hm) hne.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hh ha,hh hm⟩,hs a ha b hm hab⟩,ha,hm⟩
      · exact fun _ _ _ _ h => congrArg Prod.snd h
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    apply sub_le_iff_le_add.mpr
    have he := Finset.card_erase_add_one ha
    exact_mod_cast (show S.card ≤ (E.filter (inside S)).card + 1 by omega)
  refine ⟨fun _ => 1,z,fun _ _ => by norm_num,?_,cover,?_,?_,?_⟩
  · intro S _
    apply Finset.sum_nonneg
    intro e _
    split <;> simp [mc]
  · intro e he
    unfold z
    rw [Finset.sum_comm]
    refine le_of_eq ?_
    rw [Finset.sum_eq_single_of_mem e he]
    · have hp : P e ∈ C.filter (fun S => inside S e) :=
        Finset.mem_filter.mpr ⟨pc e he,(pe e he e he).mpr rfl⟩
      rw [Finset.sum_eq_single_of_mem (P e) hp]
      · simp
      · intro S _ h; simp [Ne.symm h]
    · intro f hf h
      apply Finset.sum_eq_zero
      intro S hS
      apply ite_eq_right
      intro hx
      apply h
      exact (pe e he f hf).mp (hx.symm ▸ (Finset.mem_filter.mp hS).2)
  · unfold z
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := C)]
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.sum_eq_single_of_mem (P e) (pc e he)]
    · norm_num [pm e he]
    · intro S _ h; simp [Ne.symm h]
  · intro h
    by_contra! hnone
    apply h.not_ge
    simp only [mul_one]
    unfold M
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum ?_
    intro t ht
    by_cases hp : 0 < w t
    · have he : w t * (∑ _e ∈ E.filter (inside (R t)), (1:ℚ)) =
          ∑ e ∈ E, if inside (R t) e then w t else 0 := by
        rw [← Finset.sum_filter,Finset.mul_sum]
        simp
      rw [← he]
      apply mul_le_mul_of_nonneg_left _ hp.le
      rcases (R t).eq_empty_or_nonempty with hr|hr
      · simp [hr]; exact le_trans (by norm_num : (-1:ℚ) ≤ 0) (by positivity)
      · exact cover _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
          hr,hnone t ht hp⟩)
    · have hz := le_antisymm (not_lt.mp hp) (hw _ ht)
      simp [hz]
