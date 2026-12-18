import Mathlib
import Conjectures.TwinPrimes.F31p1BagshawReciprocalEnergyAndType1Optimality.DivisorAndDuality

namespace Conjectures.TwinPrimes.F31p1BagshawAux

open scoped BigOperators Classical
open Polynomial Finset

noncomputable section

/-! ### Section 4: Counting `smallMod X' Δ` via forward/reverse singleton ordering -/

def solOn {k : ℕ} (Δ : ℕ) (S : Finset (Fin k)) (D : Fin k → Fin k → P3)
    (A : Finset (Fin k)) : Finset (Fin k → P3) :=
  (Fintype.piFinset (fun i : Fin k => if i ∈ A then polyLt Δ else ({0} : Finset P3))).filter
    (fun v => ∀ a ∈ S ∩ A, ∀ b ∈ A.erase a, D a b ∣ (v a - v b))

lemma card_solOn_step {k : ℕ} (Δ : ℕ) (S : Finset (Fin k)) (D : Fin k → Fin k → P3)
    (U : Finset (Fin k)) (a : Fin k) (haS : a ∈ S) (haU : a ∉ U)
    (hD_mon : ∀ b ∈ U, (D a b).Monic)
    (hD_cop : ∀ b₁ ∈ U, ∀ b₂ ∈ U, b₁ ≠ b₂ → IsCoprime (D a b₁) (D a b₂)) :
    (solOn Δ S D (insert a U)).card ≤
      (solOn Δ S D U).card * 3 ^ (Δ - (∏ b ∈ U, D a b).natDegree) := by
  let proj : (Fin k → P3) → (Fin k → P3) := fun v => Function.update v a 0
  have hproj_mem : ∀ v ∈ solOn Δ S D (insert a U), proj v ∈ solOn Δ S D U := by
    intro v hv
    simp only [solOn, Finset.mem_filter, Fintype.mem_piFinset] at hv ⊢
    refine ⟨?_, ?_⟩
    · intro i
      by_cases hia : i = a
      · subst hia
        simp [proj, haU]
      · have hi_mem : i ∈ insert a U ↔ i ∈ U := by simp [hia]
        have := hv.1 i
        simpa [proj, Function.update_of_ne hia, hi_mem] using this
    · intro x hx b hb
      rw [Finset.mem_inter] at hx
      have hxa : x ≠ a := fun h => haU (h ▸ hx.2)
      have hba : b ≠ a := fun h => haU (h ▸ Finset.mem_of_mem_erase hb)
      have hx' : x ∈ S ∩ insert a U := Finset.mem_inter.mpr ⟨hx.1, Finset.mem_insert_of_mem hx.2⟩
      have hb' : b ∈ (insert a U).erase x :=
        Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hb, Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hb)⟩
      simpa [proj, Function.update_of_ne hxa, Function.update_of_ne hba] using hv.2 x hx' b hb'
  rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := solOn Δ S D U) hproj_mem]
  calc
    ∑ w ∈ solOn Δ S D U, ((solOn Δ S D (insert a U)).filter (fun v => proj v = w)).card
      ≤ ∑ _w ∈ solOn Δ S D U, 3 ^ (Δ - (∏ b ∈ U, D a b).natDegree) := by
        apply Finset.sum_le_sum
        intro w _
        set F := (solOn Δ S D (insert a U)).filter (fun v => proj v = w)
        by_cases hF : F.Nonempty
        · rcases hF with ⟨v₀, hv₀⟩
          set E := ∏ b ∈ U, D a b
          have hE_mon : E.Monic := Polynomial.monic_prod_of_monic U _ hD_mon
          let shift : (Fin k → P3) → P3 := fun v => v a - v₀ a
          have hshift_inj : Set.InjOn shift (F : Set (Fin k → P3)) := by
            intro v₁ hv₁ v₂ hv₂ heq
            have hv₁' : v₁ ∈ F := hv₁
            have hv₂' : v₂ ∈ F := hv₂
            have hp₁ : proj v₁ = w := (Finset.mem_filter.mp hv₁').2
            have hp₂ : proj v₂ = w := (Finset.mem_filter.mp hv₂').2
            funext i
            by_cases hia : i = a
            · subst hia
              exact sub_left_inj.mp heq
            · have h1 : v₁ i = w i := by
                have := congrFun hp₁ i
                simpa [proj, Function.update_of_ne hia] using this
              have h2 : v₂ i = w i := by
                have := congrFun hp₂ i
                simpa [proj, Function.update_of_ne hia] using this
              rw [h1, h2]
          have hshift_maps : ∀ v ∈ F, shift v ∈ (polyLt Δ).filter (fun p => E ∣ p) := by
            intro v hv
            have hv_sol : v ∈ solOn Δ S D (insert a U) := (Finset.mem_filter.mp hv).1
            have hv_proj : proj v = w := (Finset.mem_filter.mp hv).2
            have hv₀_sol : v₀ ∈ solOn Δ S D (insert a U) := (Finset.mem_filter.mp hv₀).1
            have hv₀_proj : proj v₀ = w := (Finset.mem_filter.mp hv₀).2
            rw [Finset.mem_filter, mem_polyLt]
            refine ⟨?_, ?_⟩
            · have hva : v a ∈ polyLt Δ := by
                have := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv_sol).1) a
                simpa using this
              have hv₀a : v₀ a ∈ polyLt Δ := by
                have := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv₀_sol).1) a
                simpa using this
              exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
                (max_lt (mem_polyLt.mp hva) (mem_polyLt.mp hv₀a))
            · apply Finset.prod_dvd_of_coprime
              · intro b₁ hb₁ b₂ hb₂ hne
                exact hD_cop b₁ hb₁ b₂ hb₂ hne
              · intro b hb
                have hba : b ≠ a := fun h => haU (h ▸ hb)
                have ha_in : a ∈ S ∩ insert a U :=
                  Finset.mem_inter.mpr ⟨haS, Finset.mem_insert_self a U⟩
                have hb_in : b ∈ (insert a U).erase a :=
                  Finset.mem_erase.mpr ⟨hba, Finset.mem_insert_of_mem hb⟩
                have hd1 : D a b ∣ (v a - v b) := (Finset.mem_filter.mp hv_sol).2 a ha_in b hb_in
                have hd2 : D a b ∣ (v₀ a - v₀ b) := (Finset.mem_filter.mp hv₀_sol).2 a ha_in b hb_in
                have hvb : v b = v₀ b := by
                  have h1 := congrFun hv_proj b
                  have h2 := congrFun hv₀_proj b
                  simp only [proj, Function.update_of_ne hba] at h1 h2
                  rw [h1, h2]
                have hdiff : v a - v₀ a = (v a - v b) - (v₀ a - v₀ b) := by rw [hvb]; ring
                rw [show shift v = v a - v₀ a from rfl, hdiff]
                exact dvd_sub hd1 hd2
          calc
            F.card = (F.image shift).card := (Finset.card_image_of_injOn hshift_inj).symm
            _ ≤ ((polyLt Δ).filter (fun p => E ∣ p)).card :=
              Finset.card_le_card (Finset.image_subset_iff.mpr hshift_maps)
            _ = 3 ^ (Δ - E.natDegree) := card_polyLt_filter_dvd Δ hE_mon.ne_zero
        · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty]
          exact Nat.zero_le _
    _ = (solOn Δ S D U).card * 3 ^ (Δ - (∏ b ∈ U, D a b).natDegree) := by
        rw [Finset.sum_const, smul_eq_mul]

lemma card_solOn_le_fwd {k : ℕ} (Δ : ℕ) (S T : Finset (Fin k)) (D : Fin k → Fin k → P3)
    (hdisj : Disjoint S T)
    (hD_mon : ∀ a ∈ S, ∀ b ∈ (S ∪ T).erase a, (D a b).Monic)
    (hD_cop : ∀ a ∈ S, ∀ b₁ ∈ (S ∪ T).erase a, ∀ b₂ ∈ (S ∪ T).erase a, b₁ ≠ b₂ →
      IsCoprime (D a b₁) (D a b₂)) :
    ∀ S' : Finset (Fin k), S' ⊆ S →
      (solOn Δ S D (T ∪ S')).card ≤
        3 ^ (T.card * Δ + ∑ a ∈ S', (Δ - (∏ b ∈ T ∪ S'.filter (fun x => x < a), D a b).natDegree)) := by
  intro S'
  induction hcard : S'.card generalizing S' with
  | zero =>
    intro _
    have hS' : S' = ∅ := Finset.card_eq_zero.mp hcard
    subst hS'
    simp only [Finset.union_empty, Finset.sum_empty, add_zero]
    calc
      (solOn Δ S D T).card ≤
          (Fintype.piFinset (fun i : Fin k => if i ∈ T then polyLt Δ else ({0} : Finset P3))).card :=
        Finset.card_filter_le _ _
      _ = ∏ i : Fin k, (if i ∈ T then (polyLt Δ).card else 1) := by
        rw [Fintype.card_piFinset]
        apply Finset.prod_congr rfl
        intro i _
        split_ifs <;> simp
      _ = 3 ^ (T.card * Δ) := by
        simp only [card_polyLt, Finset.prod_ite, Finset.prod_const_one,
          Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter, ← pow_mul]
        rw [mul_one, mul_comm]
  | succ m ih =>
    intro hS'S
    have hne : S'.Nonempty := Finset.card_pos.mp (by omega)
    set a := S'.max' hne
    have haS' : a ∈ S' := Finset.max'_mem S' hne
    have haS : a ∈ S := hS'S haS'
    set S'' := S'.erase a
    have hS''_sub : S'' ⊆ S := (Finset.erase_subset a S').trans hS'S
    have hS''_card : S''.card = m := by
      have h1 : S''.card = S'.card - 1 := Finset.card_erase_of_mem haS'
      omega
    have haT : a ∉ T := Finset.disjoint_left.mp hdisj haS
    have haU : a ∉ T ∪ S'' := by
      simp [haT, S'']
    have hunion : T ∪ S' = insert a (T ∪ S'') := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, S'', Finset.mem_erase]
      by_cases hxa : x = a
      · subst hxa; simp [haS']
      · simp [hxa]
    have hU_sub : T ∪ S'' ⊆ (S ∪ T).erase a := by
      intro b hb
      rw [Finset.mem_erase, Finset.mem_union]
      refine ⟨fun hba => haU (hba ▸ hb), ?_⟩
      rcases Finset.mem_union.mp hb with hbT | hbS''
      · exact Or.inr hbT
      · exact Or.inl (hS''_sub hbS'')
    have hstep := card_solOn_step Δ S D (T ∪ S'') a haS haU
      (fun b hb => hD_mon a haS b (hU_sub hb))
      (fun b₁ hb₁ b₂ hb₂ hne' => hD_cop a haS b₁ (hU_sub hb₁) b₂ (hU_sub hb₂) hne')
    have hih := ih S'' hS''_card hS''_sub
    have hfilt_a : S'.filter (fun x => x < a) = S'' := by
      ext x
      simp only [Finset.mem_filter, S'', Finset.mem_erase]
      constructor
      · rintro ⟨hx, hlt⟩
        exact ⟨ne_of_lt hlt, hx⟩
      · rintro ⟨hne', hx⟩
        exact ⟨hx, lt_of_le_of_ne (Finset.le_max' S' x hx) hne'⟩
    have hfilt_other : ∀ x ∈ S'', S''.filter (fun y => y < x) = S'.filter (fun y => y < x) := by
      intro x hx
      have hxa : x < a := lt_of_le_of_ne (Finset.le_max' S' x (Finset.mem_of_mem_erase hx))
        (Finset.ne_of_mem_erase hx)
      ext y
      simp only [Finset.mem_filter, S'', Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hy⟩, hlt⟩; exact ⟨hy, hlt⟩
      · rintro ⟨hy, hlt⟩; exact ⟨⟨ne_of_lt (lt_trans hlt hxa), hy⟩, hlt⟩
    rw [hunion]
    calc
      (solOn Δ S D (insert a (T ∪ S''))).card
        ≤ (solOn Δ S D (T ∪ S'')).card * 3 ^ (Δ - (∏ b ∈ T ∪ S'', D a b).natDegree) := hstep
      _ ≤ 3 ^ (T.card * Δ + ∑ x ∈ S'', (Δ - (∏ b ∈ T ∪ S''.filter (fun y => y < x), D x b).natDegree)) *
            3 ^ (Δ - (∏ b ∈ T ∪ S'', D a b).natDegree) := Nat.mul_le_mul_right _ hih
      _ = 3 ^ (T.card * Δ + ∑ x ∈ S', (Δ - (∏ b ∈ T ∪ S'.filter (fun y => y < x), D x b).natDegree)) := by
        rw [← pow_add]
        congr 1
        have hsum_eq :
            ∑ x ∈ S', (Δ - (∏ b ∈ T ∪ S'.filter (fun y => y < x), D x b).natDegree) =
              (Δ - (∏ b ∈ T ∪ S'', D a b).natDegree) +
                ∑ x ∈ S'', (Δ - (∏ b ∈ T ∪ S''.filter (fun y => y < x), D x b).natDegree) := by
          rw [← Finset.add_sum_erase S' _ haS', hfilt_a]
          congr 1
          apply Finset.sum_congr rfl
          intro x hx
          rw [hfilt_other x hx]
        omega

lemma card_solOn_le_rev {k : ℕ} (Δ : ℕ) (S T : Finset (Fin k)) (D : Fin k → Fin k → P3)
    (hdisj : Disjoint S T)
    (hD_mon : ∀ a ∈ S, ∀ b ∈ (S ∪ T).erase a, (D a b).Monic)
    (hD_cop : ∀ a ∈ S, ∀ b₁ ∈ (S ∪ T).erase a, ∀ b₂ ∈ (S ∪ T).erase a, b₁ ≠ b₂ →
      IsCoprime (D a b₁) (D a b₂)) :
    ∀ S' : Finset (Fin k), S' ⊆ S →
      (solOn Δ S D (T ∪ S')).card ≤
        3 ^ (T.card * Δ + ∑ a ∈ S', (Δ - (∏ b ∈ T ∪ S'.filter (fun x => a < x), D a b).natDegree)) := by
  intro S'
  induction hcard : S'.card generalizing S' with
  | zero =>
    intro _
    have hS' : S' = ∅ := Finset.card_eq_zero.mp hcard
    subst hS'
    simp only [Finset.union_empty, Finset.sum_empty, add_zero]
    calc
      (solOn Δ S D T).card ≤
          (Fintype.piFinset (fun i : Fin k => if i ∈ T then polyLt Δ else ({0} : Finset P3))).card :=
        Finset.card_filter_le _ _
      _ = ∏ i : Fin k, (if i ∈ T then (polyLt Δ).card else 1) := by
        rw [Fintype.card_piFinset]
        apply Finset.prod_congr rfl
        intro i _
        split_ifs <;> simp
      _ = 3 ^ (T.card * Δ) := by
        simp only [card_polyLt, Finset.prod_ite, Finset.prod_const_one,
          Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter, ← pow_mul]
        rw [mul_one, mul_comm]
  | succ m ih =>
    intro hS'S
    have hne : S'.Nonempty := Finset.card_pos.mp (by omega)
    set a := S'.min' hne
    have haS' : a ∈ S' := Finset.min'_mem S' hne
    have haS : a ∈ S := hS'S haS'
    set S'' := S'.erase a
    have hS''_sub : S'' ⊆ S := (Finset.erase_subset a S').trans hS'S
    have hS''_card : S''.card = m := by
      have h1 : S''.card = S'.card - 1 := Finset.card_erase_of_mem haS'
      omega
    have haT : a ∉ T := Finset.disjoint_left.mp hdisj haS
    have haU : a ∉ T ∪ S'' := by
      simp [haT, S'']
    have hunion : T ∪ S' = insert a (T ∪ S'') := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, S'', Finset.mem_erase]
      by_cases hxa : x = a
      · subst hxa; simp [haS']
      · simp [hxa]
    have hU_sub : T ∪ S'' ⊆ (S ∪ T).erase a := by
      intro b hb
      rw [Finset.mem_erase, Finset.mem_union]
      refine ⟨fun hba => haU (hba ▸ hb), ?_⟩
      rcases Finset.mem_union.mp hb with hbT | hbS''
      · exact Or.inr hbT
      · exact Or.inl (hS''_sub hbS'')
    have hstep := card_solOn_step Δ S D (T ∪ S'') a haS haU
      (fun b hb => hD_mon a haS b (hU_sub hb))
      (fun b₁ hb₁ b₂ hb₂ hne' => hD_cop a haS b₁ (hU_sub hb₁) b₂ (hU_sub hb₂) hne')
    have hih := ih S'' hS''_card hS''_sub
    have hfilt_a : S'.filter (fun x => a < x) = S'' := by
      ext x
      simp only [Finset.mem_filter, S'', Finset.mem_erase]
      constructor
      · rintro ⟨hx, hlt⟩
        exact ⟨ne_of_gt hlt, hx⟩
      · rintro ⟨hne', hx⟩
        exact ⟨hx, lt_of_le_of_ne (Finset.min'_le S' x hx) (Ne.symm hne')⟩
    have hfilt_other : ∀ x ∈ S'', S''.filter (fun y => x < y) = S'.filter (fun y => x < y) := by
      intro x hx
      have hax : a < x := lt_of_le_of_ne (Finset.min'_le S' x (Finset.mem_of_mem_erase hx))
        (Ne.symm (Finset.ne_of_mem_erase hx))
      ext y
      simp only [Finset.mem_filter, S'', Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hy⟩, hlt⟩; exact ⟨hy, hlt⟩
      · rintro ⟨hy, hlt⟩; exact ⟨⟨ne_of_gt (lt_trans hax hlt), hy⟩, hlt⟩
    rw [hunion]
    calc
      (solOn Δ S D (insert a (T ∪ S''))).card
        ≤ (solOn Δ S D (T ∪ S'')).card * 3 ^ (Δ - (∏ b ∈ T ∪ S'', D a b).natDegree) := hstep
      _ ≤ 3 ^ (T.card * Δ + ∑ x ∈ S'', (Δ - (∏ b ∈ T ∪ S''.filter (fun y => x < y), D x b).natDegree)) *
            3 ^ (Δ - (∏ b ∈ T ∪ S'', D a b).natDegree) := Nat.mul_le_mul_right _ hih
      _ = 3 ^ (T.card * Δ + ∑ x ∈ S', (Δ - (∏ b ∈ T ∪ S'.filter (fun y => x < y), D x b).natDegree)) := by
        rw [← pow_add]
        congr 1
        have hsum_eq :
            ∑ x ∈ S', (Δ - (∏ b ∈ T ∪ S'.filter (fun y => x < y), D x b).natDegree) =
              (Δ - (∏ b ∈ T ∪ S'', D a b).natDegree) +
                ∑ x ∈ S'', (Δ - (∏ b ∈ T ∪ S''.filter (fun y => x < y), D x b).natDegree) := by
          rw [← Finset.add_sum_erase S' _ haS', hfilt_a]
          congr 1
          apply Finset.sum_congr rfl
          intro x hx
          rw [hfilt_other x hx]
        omega

lemma card_solOn_bound {k₀ : ℕ} (Δ : ℕ) (S T : Finset (Fin (2 * k₀)))
    (D : Fin (2 * k₀) → Fin (2 * k₀) → P3)
    (hdisj : Disjoint S T)
    (hST_card : 2 * T.card + S.card ≤ 2 * k₀)
    (hD_mon : ∀ a ∈ S, ∀ b ∈ (S ∪ T).erase a, (D a b).Monic)
    (hD_cop : ∀ a ∈ S, ∀ b₁ ∈ (S ∪ T).erase a, ∀ b₂ ∈ (S ∪ T).erase a, b₁ ≠ b₂ →
      IsCoprime (D a b₁) (D a b₂))
    (hD_deg : ∀ a ∈ S, Δ ≤ (∏ b ∈ (S ∪ T).erase a, D a b).natDegree) :
    (solOn Δ S D (T ∪ S)).card ≤ 3 ^ (k₀ * Δ) := by
  have hfwd := card_solOn_le_fwd Δ S T D hdisj hD_mon hD_cop S (Finset.Subset.refl S)
  have hrev := card_solOn_le_rev Δ S T D hdisj hD_mon hD_cop S (Finset.Subset.refl S)
  have hsq : (solOn Δ S D (T ∪ S)).card * (solOn Δ S D (T ∪ S)).card ≤
      3 ^ (k₀ * Δ) * 3 ^ (k₀ * Δ) := by
    calc
      (solOn Δ S D (T ∪ S)).card * (solOn Δ S D (T ∪ S)).card
        ≤ 3 ^ (T.card * Δ + ∑ a ∈ S, (Δ - (∏ b ∈ T ∪ S.filter (fun x => x < a), D a b).natDegree)) *
          3 ^ (T.card * Δ + ∑ a ∈ S, (Δ - (∏ b ∈ T ∪ S.filter (fun x => a < x), D a b).natDegree)) :=
            Nat.mul_le_mul hfwd hrev
      _ = 3 ^ (2 * T.card * Δ + ∑ a ∈ S,
            ((Δ - (∏ b ∈ T ∪ S.filter (fun x => x < a), D a b).natDegree) +
             (Δ - (∏ b ∈ T ∪ S.filter (fun x => a < x), D a b).natDegree))) := by
            rw [← pow_add]
            congr 1
            rw [Finset.sum_add_distrib]
            ring
      _ ≤ 3 ^ (2 * T.card * Δ + S.card * Δ) := by
            apply Nat.pow_le_pow_right (by omega)
            apply Nat.add_le_add_left
            calc
              ∑ a ∈ S, ((Δ - (∏ b ∈ T ∪ S.filter (fun x => x < a), D a b).natDegree) +
                        (Δ - (∏ b ∈ T ∪ S.filter (fun x => a < x), D a b).natDegree))
                ≤ ∑ _a ∈ S, Δ := by
                  apply Finset.sum_le_sum
                  intro a ha
                  set U₁ := T ∪ S.filter (fun x => x < a)
                  set U₂ := T ∪ S.filter (fun x => a < x)
                  have hU₁_sub : U₁ ⊆ (S ∪ T).erase a := by
                    intro b hb
                    rw [Finset.mem_erase, Finset.mem_union]
                    rcases Finset.mem_union.mp hb with hbT | hbS
                    · exact ⟨fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hbT), Or.inr hbT⟩
                    · rw [Finset.mem_filter] at hbS
                      exact ⟨ne_of_lt hbS.2, Or.inl hbS.1⟩
                  have hU₂_sub : U₂ ⊆ (S ∪ T).erase a := by
                    intro b hb
                    rw [Finset.mem_erase, Finset.mem_union]
                    rcases Finset.mem_union.mp hb with hbT | hbS
                    · exact ⟨fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hbT), Or.inr hbT⟩
                    · rw [Finset.mem_filter] at hbS
                      exact ⟨ne_of_gt hbS.2, Or.inl hbS.1⟩
                  have hU_union : U₁ ∪ U₂ = (S ∪ T).erase a := by
                    ext b
                    simp only [U₁, U₂, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
                    constructor
                    · rintro ((hbT | ⟨hbS, hlt⟩) | (hbT | ⟨hbS, hgt⟩))
                      · exact ⟨fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hbT), Or.inr hbT⟩
                      · exact ⟨ne_of_lt hlt, Or.inl hbS⟩
                      · exact ⟨fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hbT), Or.inr hbT⟩
                      · exact ⟨ne_of_gt hgt, Or.inl hbS⟩
                    · rintro ⟨hne, hbS | hbT⟩
                      · rcases lt_or_gt_of_ne hne with hlt | hgt
                        · exact Or.inl (Or.inr ⟨hbS, hlt⟩)
                        · exact Or.inr (Or.inr ⟨hbS, hgt⟩)
                      · exact Or.inl (Or.inl hbT)
                  have hdeg_add :
                      (∏ b ∈ (S ∪ T).erase a, D a b).natDegree ≤
                        (∏ b ∈ U₁, D a b).natDegree + (∏ b ∈ U₂, D a b).natDegree := by
                    rw [Polynomial.natDegree_prod _ _ (fun b hb => (hD_mon a ha b hb).ne_zero),
                        Polynomial.natDegree_prod _ _ (fun b hb => (hD_mon a ha b (hU₁_sub hb)).ne_zero),
                        Polynomial.natDegree_prod _ _ (fun b hb => (hD_mon a ha b (hU₂_sub hb)).ne_zero),
                        ← hU_union]
                    have hiu := Finset.sum_union_inter (s₁ := U₁) (s₂ := U₂) (f := fun b => (D a b).natDegree)
                    omega
                  have hΔle : Δ ≤ (∏ b ∈ U₁, D a b).natDegree + (∏ b ∈ U₂, D a b).natDegree :=
                    (hD_deg a ha).trans hdeg_add
                  omega
              _ = S.card * Δ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 3 ^ (k₀ * Δ + k₀ * Δ) := by
            apply Nat.pow_le_pow_right (by omega)
            have : 2 * T.card * Δ + S.card * Δ = (2 * T.card + S.card) * Δ := by ring
            rw [this]
            have hmul := Nat.mul_le_mul_right Δ hST_card
            linarith
      _ = 3 ^ (k₀ * Δ) * 3 ^ (k₀ * Δ) := pow_add 3 (k₀ * Δ) (k₀ * Δ)
  by_contra hlt
  push Not at hlt
  have hlt2 := Nat.mul_lt_mul'' hlt hlt
  omega

lemma card_smallMod_le {k₀ : ℕ} (X' : Fin (2 * k₀) → P3) (Δ : ℕ)
    (hX'_mon : ∀ s, (X' s).Monic)
    (hX'_deg : ∀ s, Δ < (X' s).natDegree)
    (hshared : ∀ (s : Fin (2 * k₀)) (p : P3), Irreducible p → p.Monic →
      p ∈ UniqueFactorizationMonoid.normalizedFactors (X' s) →
      ∃ t : Fin (2 * k₀), t ≠ s ∧
        p ^ (UniqueFactorizationMonoid.normalizedFactors (X' s)).count p ∣ X' t) :
    (smallMod X' Δ).card ≤
      (2 * k₀) ^ (2 * k₀) * (∏ s : Fin (2 * k₀), (monicDivs (X' s)).card ^ (2 * k₀)) *
        3 ^ (k₀ * Δ) := by
  set L := lcmTuple X'
  have hX'_ne : ∀ s, X' s ≠ 0 := fun s => (hX'_mon s).ne_zero
  let colorOf : P3 → (Fin (2 * k₀) → Fin (2 * k₀)) := fun Q s =>
    (Finset.univ.filter (fun t : Fin (2 * k₀) => Q %ₘ X' t = Q %ₘ X' s)).min' ⟨s, by simp⟩
  have hcolor_mod : ∀ Q s, Q %ₘ X' (colorOf Q s) = Q %ₘ X' s := by
    intro Q s
    have hmem := Finset.min'_mem (Finset.univ.filter (fun t : Fin (2 * k₀) => Q %ₘ X' t = Q %ₘ X' s))
      ⟨s, by simp⟩
    exact (Finset.mem_filter.mp hmem).2
  have hcolor_idem : ∀ Q s, colorOf Q (colorOf Q s) = colorOf Q s := by
    intro Q s
    change (Finset.univ.filter (fun t : Fin (2 * k₀) => Q %ₘ X' t = Q %ₘ X' (colorOf Q s))).min' _ =
      (Finset.univ.filter (fun t : Fin (2 * k₀) => Q %ₘ X' t = Q %ₘ X' s)).min' _
    congr 1
    ext t
    simp [hcolor_mod Q s]
  rw [Finset.card_eq_sum_card_fiberwise (f := colorOf)
        (t := (Finset.univ : Finset (Fin (2 * k₀) → Fin (2 * k₀)))) (fun _ _ => Finset.mem_univ _)]
  calc
    ∑ c : Fin (2 * k₀) → Fin (2 * k₀), ((smallMod X' Δ).filter (fun Q => colorOf Q = c)).card
      ≤ ∑ _c : Fin (2 * k₀) → Fin (2 * k₀),
          (∏ s : Fin (2 * k₀), (monicDivs (X' s)).card ^ (2 * k₀)) * 3 ^ (k₀ * Δ) := by
        apply Finset.sum_le_sum
        intro c _
        set Fc := (smallMod X' Δ).filter (fun Q => colorOf Q = c)
        set Im := Finset.univ.image c
        set S := Im.filter (fun a => (Finset.univ.filter (fun s => c s = a)).card = 1)
        set T := Im.filter (fun a => 2 ≤ (Finset.univ.filter (fun s => c s = a)).card)
        have hdisjST : Disjoint S T := by
          rw [Finset.disjoint_left]
          intro a haS haT
          have h1 := (Finset.mem_filter.mp haS).2
          have h2 := (Finset.mem_filter.mp haT).2
          omega
        have hST_eq : S ∪ T = Im := by
          ext a
          simp only [S, T, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro ha
            rcases Finset.mem_image.mp ha with ⟨s, _, rfl⟩
            have hpos : 1 ≤ (Finset.univ.filter (fun t => c t = c s)).card :=
              Finset.card_pos.mpr ⟨s, by simp⟩
            by_cases h1 : (Finset.univ.filter (fun t => c t = c s)).card = 1
            · exact Or.inl ⟨ha, h1⟩
            · exact Or.inr ⟨ha, by omega⟩
        have hST_card : 2 * T.card + S.card ≤ 2 * k₀ := by
          have hk_eq : 2 * k₀ = ∑ a ∈ Im, (Finset.univ.filter (fun s : Fin (2 * k₀) => c s = a)).card := by
            have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (2 * k₀))))
              (f := c) (t := Im) (fun s _ => Finset.mem_image_of_mem c (Finset.mem_univ s))
            simpa [Fintype.card_fin] using this
          have hsum_split :
              ∑ a ∈ Im, (Finset.univ.filter (fun s : Fin (2 * k₀) => c s = a)).card =
                ∑ a ∈ S, (Finset.univ.filter (fun s : Fin (2 * k₀) => c s = a)).card +
                  ∑ a ∈ T, (Finset.univ.filter (fun s : Fin (2 * k₀) => c s = a)).card := by
            rw [← hST_eq, Finset.sum_union hdisjST]
          have hS_sum : ∑ a ∈ S, (Finset.univ.filter (fun s : Fin (2 * k₀) => c s = a)).card = S.card := by
            calc
              _ = ∑ _a ∈ S, 1 := Finset.sum_congr rfl (fun a ha => (Finset.mem_filter.mp ha).2)
              _ = S.card := by simp
          have hT_sum : 2 * T.card ≤ ∑ a ∈ T, (Finset.univ.filter (fun s : Fin (2 * k₀) => c s = a)).card := by
            calc
              2 * T.card = ∑ _a ∈ T, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ _ := Finset.sum_le_sum (fun a ha => (Finset.mem_filter.mp ha).2)
          omega
        let allMat : Finset (Fin (2 * k₀) → Fin (2 * k₀) → P3) :=
          Fintype.piFinset (fun a : Fin (2 * k₀) => Fintype.piFinset (fun b : Fin (2 * k₀) =>
            if a ∈ S ∧ b ∈ Im.erase a then monicDivs (X' a) else ({1} : Finset P3)))
        let validMat : Finset (Fin (2 * k₀) → Fin (2 * k₀) → P3) :=
          allMat.filter (fun D =>
            (∀ a ∈ S, ∀ b ∈ Im.erase a, (D a b).Monic) ∧
            (∀ a ∈ S, ∀ b₁ ∈ Im.erase a, ∀ b₂ ∈ Im.erase a, b₁ ≠ b₂ →
              IsCoprime (D a b₁) (D a b₂)) ∧
            (∀ a ∈ S, ∏ b ∈ Im.erase a, D a b = X' a))
        have hvalidMat_card : validMat.card ≤ ∏ s : Fin (2 * k₀), (monicDivs (X' s)).card ^ (2 * k₀) := by
          calc
            validMat.card ≤ allMat.card := Finset.card_filter_le _ _
            _ = ∏ a : Fin (2 * k₀), ∏ b : Fin (2 * k₀),
                  (if a ∈ S ∧ b ∈ Im.erase a then (monicDivs (X' a)).card else 1) := by
                simp only [allMat, Fintype.card_piFinset]
                apply Finset.prod_congr rfl
                intro a _
                apply Finset.prod_congr rfl
                intro b _
                split_ifs <;> simp
            _ ≤ ∏ a : Fin (2 * k₀), ∏ _b : Fin (2 * k₀), (monicDivs (X' a)).card := by
                apply Finset.prod_le_prod
                intro a _
                apply Finset.prod_le_prod
                intro b _
                split_ifs
                · exact le_rfl
                · exact Finset.card_pos.mpr ⟨1, one_mem_monicDivs (hX'_ne a)⟩
            _ = ∏ a : Fin (2 * k₀), (monicDivs (X' a)).card ^ (2 * k₀) := by
                apply Finset.prod_congr rfl
                intro a _
                simp [Finset.prod_const, Fintype.card_fin]
        by_cases hFc_empty : Fc = ∅
        · rw [hFc_empty, Finset.card_empty]
          exact Nat.zero_le _
        have hFc_ne : Fc.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFc_empty
        rcases hFc_ne with ⟨Q₀, hQ₀⟩
        have hc_eq₀ : colorOf Q₀ = c := (Finset.mem_filter.mp hQ₀).2
        have hc_idem : ∀ a ∈ Im, c a = a := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨s, _, rfl⟩
          rw [← hc_eq₀]
          exact hcolor_idem Q₀ s
        have hS_singleton : ∀ a ∈ S, ∀ t : Fin (2 * k₀), c t = a → t = a := by
          intro a haS t hct
          have haIm : a ∈ Im := (Finset.mem_filter.mp haS).1
          have hca : c a = a := hc_idem a haIm
          have hcard1 : (Finset.univ.filter (fun s => c s = a)).card = 1 := (Finset.mem_filter.mp haS).2
          have ht_mem : t ∈ Finset.univ.filter (fun s => c s = a) := by simp [hct]
          have ha_mem : a ∈ Finset.univ.filter (fun s => c s = a) := by simp [hca]
          exact Finset.card_le_one.mp hcard1.le t ht_mem a ha_mem
        have hexists_mat : ∀ Q ∈ Fc, ∃ D ∈ validMat,
            (fun i => if i ∈ Im then Q %ₘ X' i else 0) ∈ solOn Δ S D (T ∪ S) := by
          intro Q hQ
          have hQ_sm : Q ∈ smallMod X' Δ := (Finset.mem_filter.mp hQ).1
          have hQ_c : colorOf Q = c := (Finset.mem_filter.mp hQ).2
          let tChoice : Fin (2 * k₀) → P3 → Fin (2 * k₀) := fun a p =>
            if h : p ∈ UniqueFactorizationMonoid.normalizedFactors (X' a) then
              (hshared a p (irreducible_of_mem_normalizedFactors h)
                (monic_of_mem_normalizedFactors h) h).choose
            else a
          have htChoice_spec : ∀ a p (h : p ∈ UniqueFactorizationMonoid.normalizedFactors (X' a)),
              tChoice a p ≠ a ∧
                p ^ (UniqueFactorizationMonoid.normalizedFactors (X' a)).count p ∣ X' (tChoice a p) := by
            intro a p h
            have hspec := (hshared a p (irreducible_of_mem_normalizedFactors h)
              (monic_of_mem_normalizedFactors h) h).choose_spec
            simpa [tChoice, h] using hspec
          let D : Fin (2 * k₀) → Fin (2 * k₀) → P3 := fun a b =>
            if a ∈ S ∧ b ∈ Im.erase a then
              ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors (X' a)).toFinset.filter
                (fun p => c (tChoice a p) = b),
                p ^ (UniqueFactorizationMonoid.normalizedFactors (X' a)).count p
            else 1
          have hD_mon : ∀ a ∈ S, ∀ b ∈ Im.erase a, (D a b).Monic := by
            intro a ha b hb
            simp only [D, ha, hb, and_self, ↓reduceIte]
            exact Polynomial.monic_prod_of_monic _ _ (fun p hp =>
              (monic_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1)).pow _)
          have hD_prod : ∀ a ∈ S, ∏ b ∈ Im.erase a, D a b = X' a := by
            intro a ha
            have hmaps : ∀ p ∈ (UniqueFactorizationMonoid.normalizedFactors (X' a)).toFinset,
                c (tChoice a p) ∈ Im.erase a := by
              intro p hp
              have hpm := Multiset.mem_toFinset.mp hp
              have hne : tChoice a p ≠ a := (htChoice_spec a p hpm).1
              rw [Finset.mem_erase]
              refine ⟨fun heq => hne (hS_singleton a ha _ heq),
                Finset.mem_image_of_mem c (Finset.mem_univ _)⟩
            calc
              ∏ b ∈ Im.erase a, D a b
                = ∏ b ∈ Im.erase a,
                    ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors (X' a)).toFinset.filter
                      (fun p => c (tChoice a p) = b),
                      p ^ (UniqueFactorizationMonoid.normalizedFactors (X' a)).count p := by
                    apply Finset.prod_congr rfl
                    intro b hb
                    simp only [D, ha, hb, and_self, ↓reduceIte]
              _ = ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors (X' a)).toFinset,
                    p ^ (UniqueFactorizationMonoid.normalizedFactors (X' a)).count p :=
                    Finset.prod_fiberwise_of_maps_to hmaps _
              _ = (UniqueFactorizationMonoid.normalizedFactors (X' a)).prod :=
                    (Finset.prod_multiset_count _).symm
              _ = X' a := prod_normalizedFactors_eq_of_monic (hX'_mon a)
          have hD_dvd_X : ∀ a ∈ S, ∀ b ∈ Im.erase a, D a b ∣ X' a := by
            intro a ha b hb
            rw [← hD_prod a ha]
            exact Finset.dvd_prod_of_mem _ hb
          have hD_cop : ∀ a ∈ S, ∀ b₁ ∈ Im.erase a, ∀ b₂ ∈ Im.erase a, b₁ ≠ b₂ →
              IsCoprime (D a b₁) (D a b₂) := by
            intro a ha b₁ hb₁ b₂ hb₂ hne
            apply isCoprime_of_disjoint_normalizedFactors
              (hD_mon a ha b₁ hb₁).ne_zero (hD_mon a ha b₂ hb₂).ne_zero
            intro p hp₁ hp₂
            have hnf : ∀ b ∈ Im.erase a,
                UniqueFactorizationMonoid.normalizedFactors (D a b) =
                  ∑ q ∈ (UniqueFactorizationMonoid.normalizedFactors (X' a)).toFinset.filter
                    (fun q => c (tChoice a q) = b),
                    Multiset.replicate ((UniqueFactorizationMonoid.normalizedFactors (X' a)).count q) q := by
              intro b hb
              simp only [D, ha, hb, and_self, ↓reduceIte]
              apply normalizedFactors_prod_prime_pow
              intro q hq
              have hqm := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hq).1
              exact ⟨irreducible_of_mem_normalizedFactors hqm, monic_of_mem_normalizedFactors hqm⟩
            have hc1 : 1 ≤ (UniqueFactorizationMonoid.normalizedFactors (D a b₁)).count p :=
              Multiset.one_le_count_iff_mem.mpr hp₁
            have hc2 : 1 ≤ (UniqueFactorizationMonoid.normalizedFactors (D a b₂)).count p :=
              Multiset.one_le_count_iff_mem.mpr hp₂
            rw [hnf b₁ hb₁, count_sum_replicate] at hc1
            rw [hnf b₂ hb₂, count_sum_replicate] at hc2
            split_ifs at hc1 with h1
            · split_ifs at hc2 with h2
              · have e1 := (Finset.mem_filter.mp h1).2
                have e2 := (Finset.mem_filter.mp h2).2
                exact hne (e1.symm.trans e2)
              · omega
            · omega
          have hD_valid : D ∈ validMat := by
            rw [Finset.mem_filter]
            refine ⟨?_, hD_mon, hD_cop, hD_prod⟩
            rw [Fintype.mem_piFinset]
            intro a
            rw [Fintype.mem_piFinset]
            intro b
            by_cases hab : a ∈ S ∧ b ∈ Im.erase a
            · simp only [hab]
              exact (mem_monicDivs (hX'_ne a)).mpr ⟨hD_mon a hab.1 b hab.2, hD_dvd_X a hab.1 b hab.2⟩
            · simp only [D, hab, ↓reduceIte, Finset.mem_singleton]
          refine ⟨D, hD_valid, ?_⟩
          rw [solOn, Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rw [Fintype.mem_piFinset]
            intro i
            have hi_iff : i ∈ T ∪ S ↔ i ∈ Im := by rw [Finset.union_comm, hST_eq]
            by_cases hi : i ∈ Im
            · simp only [hi_iff.mpr hi, hi, ↓reduceIte]
              exact mem_polyLt.mpr ((Finset.mem_filter.mp hQ_sm).2 i)
            · have hi' : i ∉ T ∪ S := fun h => hi (hi_iff.mp h)
              simp [hi, hi']
          · intro a ha b hb
            have haS : a ∈ S := (Finset.mem_inter.mp ha).1
            have haIm : a ∈ Im := (Finset.mem_filter.mp haS).1
            have hb_er : b ∈ Im.erase a := by
              rwa [Finset.union_comm, hST_eq] at hb
            have hbIm : b ∈ Im := Finset.mem_of_mem_erase hb_er
            simp only [haIm, hbIm, ↓reduceIte, D, haS, hb_er, and_self]
            apply Finset.prod_dvd_of_coprime
            · intro p₁ hp₁ p₂ hp₂ hne
              have hp₁m := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp₁).1
              have hp₂m := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp₂).1
              apply isCoprime_of_disjoint_normalizedFactors
                (pow_ne_zero _ (monic_of_mem_normalizedFactors hp₁m).ne_zero)
                (pow_ne_zero _ (monic_of_mem_normalizedFactors hp₂m).ne_zero)
              intro q hq₁ hq₂
              rw [UniqueFactorizationMonoid.normalizedFactors_pow,
                  UniqueFactorizationMonoid.normalizedFactors_irreducible (irreducible_of_mem_normalizedFactors hp₁m),
                  normalize_eq_self_of_monic (monic_of_mem_normalizedFactors hp₁m)] at hq₁
              rw [UniqueFactorizationMonoid.normalizedFactors_pow,
                  UniqueFactorizationMonoid.normalizedFactors_irreducible (irreducible_of_mem_normalizedFactors hp₂m),
                  normalize_eq_self_of_monic (monic_of_mem_normalizedFactors hp₂m)] at hq₂
              simp only [Multiset.nsmul_singleton, Multiset.mem_replicate] at hq₁ hq₂
              exact hne (hq₁.2.symm.trans hq₂.2)
            · intro p hp
              have hpm := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1
              have hcb : c (tChoice a p) = b := (Finset.mem_filter.mp hp).2
              set t := tChoice a p
              have hpe_a : p ^ (UniqueFactorizationMonoid.normalizedFactors (X' a)).count p ∣ X' a :=
                (pow_dvd_iff_le_count (irreducible_of_mem_normalizedFactors hpm)
                  (monic_of_mem_normalizedFactors hpm) (hX'_ne a) _).mpr le_rfl
              have hpe_t : p ^ (UniqueFactorizationMonoid.normalizedFactors (X' a)).count p ∣ X' t :=
                (htChoice_spec a p hpm).2
              have hmod_bt : Q %ₘ X' b = Q %ₘ X' t := by
                have h1 := hcolor_mod Q t
                rw [hQ_c, hcb] at h1
                exact h1
              rw [hmod_bt]
              have hda : X' a ∣ (Q - Q %ₘ X' a) := by
                refine ⟨Q /ₘ X' a, ?_⟩
                have hdm := Polynomial.modByMonic_add_div Q (X' a)
                linear_combination -hdm
              have hdt : X' t ∣ (Q - Q %ₘ X' t) := by
                refine ⟨Q /ₘ X' t, ?_⟩
                have hdm := Polynomial.modByMonic_add_div Q (X' t)
                linear_combination -hdm
              have hsub_eq : Q %ₘ X' a - Q %ₘ X' t = (Q - Q %ₘ X' t) - (Q - Q %ₘ X' a) := by ring
              rw [hsub_eq]
              exact dvd_sub (hpe_t.trans hdt) (hpe_a.trans hda)
        let assignD : P3 → (Fin (2 * k₀) → Fin (2 * k₀) → P3) := fun Q =>
          if h : Q ∈ Fc then (hexists_mat Q h).choose else (fun _ _ => 1)
        have hassignD_mem : ∀ Q ∈ Fc, assignD Q ∈ validMat := fun Q hQ => by
          simpa [assignD, hQ] using (hexists_mat Q hQ).choose_spec.1
        rw [Finset.card_eq_sum_card_fiberwise (f := assignD) (t := validMat) hassignD_mem]
        calc
          ∑ D ∈ validMat, (Fc.filter (fun Q => assignD Q = D)).card
            ≤ ∑ _D ∈ validMat, 3 ^ (k₀ * Δ) := by
              apply Finset.sum_le_sum
              intro D hD
              set FD := Fc.filter (fun Q => assignD Q = D)
              let toV : P3 → (Fin (2 * k₀) → P3) := fun Q i => if i ∈ Im then Q %ₘ X' i else 0
              have htoV_maps : ∀ Q ∈ FD, toV Q ∈ solOn Δ S D (T ∪ S) := by
                intro Q hQ
                have hQ_Fc : Q ∈ Fc := (Finset.mem_filter.mp hQ).1
                have hQD : assignD Q = D := (Finset.mem_filter.mp hQ).2
                have hspec := (hexists_mat Q hQ_Fc).choose_spec.2
                have hch : (hexists_mat Q hQ_Fc).choose = D := by simpa [assignD, hQ_Fc] using hQD
                rwa [hch] at hspec
              have htoV_inj : Set.InjOn toV (FD : Set P3) := by
                intro Q₁ hQ₁ Q₂ hQ₂ heq
                have hQ₁' : Q₁ ∈ Fc := (Finset.mem_filter.mp hQ₁).1
                have hQ₂' : Q₂ ∈ Fc := (Finset.mem_filter.mp hQ₂).1
                have hQ₁_sm : Q₁ ∈ smallMod X' Δ := (Finset.mem_filter.mp hQ₁').1
                have hQ₂_sm : Q₂ ∈ smallMod X' Δ := (Finset.mem_filter.mp hQ₂').1
                have hQ₁_c : colorOf Q₁ = c := (Finset.mem_filter.mp hQ₁').2
                have hQ₂_c : colorOf Q₂ = c := (Finset.mem_filter.mp hQ₂').2
                have hdvd_all : ∀ s : Fin (2 * k₀), X' s ∣ (Q₁ - Q₂) := by
                  intro s
                  have hcs_Im : c s ∈ Im := Finset.mem_image_of_mem c (Finset.mem_univ s)
                  have hv_eq : Q₁ %ₘ X' (c s) = Q₂ %ₘ X' (c s) := by
                    have := congrFun heq (c s)
                    simpa [toV, hcs_Im] using this
                  have hmod1 : Q₁ %ₘ X' s = Q₁ %ₘ X' (c s) := by
                    rw [← hQ₁_c]; exact (hcolor_mod Q₁ s).symm
                  have hmod2 : Q₂ %ₘ X' s = Q₂ %ₘ X' (c s) := by
                    rw [← hQ₂_c]; exact (hcolor_mod Q₂ s).symm
                  rw [← Polynomial.modByMonic_eq_zero_iff_dvd (hX'_mon s),
                      Polynomial.sub_modByMonic, hmod1, hmod2, hv_eq, sub_self]
                by_contra hne
                have hsub_ne : Q₁ - Q₂ ≠ 0 := sub_ne_zero.mpr hne
                have hL_dvd : L ∣ (Q₁ - Q₂) := lcmTuple_dvd hsub_ne hdvd_all
                have hdeg_le : L.natDegree ≤ (Q₁ - Q₂).natDegree :=
                  Polynomial.natDegree_le_of_dvd hL_dvd hsub_ne
                have hQ₁_lt := mem_polyLt.mp (Finset.mem_filter.mp hQ₁_sm).1
                have hQ₂_lt := mem_polyLt.mp (Finset.mem_filter.mp hQ₂_sm).1
                have hsub_lt : (Q₁ - Q₂).degree < (L.natDegree : WithBot ℕ) :=
                  lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hQ₁_lt hQ₂_lt)
                rw [Polynomial.degree_eq_natDegree hsub_ne] at hsub_lt
                have := Nat.cast_lt.mp hsub_lt
                omega
              have hD_spec := (Finset.mem_filter.mp hD).2
              have hD_mon' : ∀ a ∈ S, ∀ b ∈ (S ∪ T).erase a, (D a b).Monic := by
                rw [hST_eq]; exact hD_spec.1
              have hD_cop' : ∀ a ∈ S, ∀ b₁ ∈ (S ∪ T).erase a, ∀ b₂ ∈ (S ∪ T).erase a, b₁ ≠ b₂ →
                  IsCoprime (D a b₁) (D a b₂) := by
                rw [hST_eq]; exact hD_spec.2.1
              have hD_deg' : ∀ a ∈ S, Δ ≤ (∏ b ∈ (S ∪ T).erase a, D a b).natDegree := by
                intro a ha
                rw [hST_eq, hD_spec.2.2 a ha]
                exact (hX'_deg a).le
              calc
                FD.card = (FD.image toV).card := (Finset.card_image_of_injOn htoV_inj).symm
                _ ≤ (solOn Δ S D (T ∪ S)).card :=
                  Finset.card_le_card (Finset.image_subset_iff.mpr htoV_maps)
                _ ≤ 3 ^ (k₀ * Δ) :=
                  card_solOn_bound Δ S T D hdisjST hST_card hD_mon' hD_cop' hD_deg'
          _ = validMat.card * 3 ^ (k₀ * Δ) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (∏ s : Fin (2 * k₀), (monicDivs (X' s)).card ^ (2 * k₀)) * 3 ^ (k₀ * Δ) :=
            Nat.mul_le_mul_right _ hvalidMat_card
    _ = (2 * k₀) ^ (2 * k₀) * (∏ s : Fin (2 * k₀), (monicDivs (X' s)).card ^ (2 * k₀)) *
          3 ^ (k₀ * Δ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            smul_eq_mul, mul_assoc]

/-! ### Section 5: Diagonal rational-sum count -/

def numPoly {k : ℕ} (a X : Fin k → P3) : P3 :=
  ∑ s : Fin k, a s * ∏ t ∈ Finset.univ.erase s, X t

def allTuples (k₀ h d : ℕ) : Finset (Fin (2 * k₀) → P3 × P3) :=
  Fintype.piFinset (fun _ : Fin (2 * k₀) => ((polyLt h).erase 0) ×ˢ (monicDeg d))

def diagTuples (k₀ h d : ℕ) : Finset (Fin (2 * k₀) → P3 × P3) :=
  (allTuples k₀ h d).filter (fun g => numPoly (fun s => (g s).1) (fun s => (g s).2) = 0)

lemma divByMonic_mul_cancel {A M : P3} (hM : M.Monic) (hdvd : M ∣ A) :
    M * (A /ₘ M) = A := by
  have hrem : A %ₘ M = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hM).mpr hdvd
  have hdm := Polynomial.modByMonic_add_div A M
  rw [hrem, zero_add] at hdm
  exact hdm

lemma monic_divByMonic_of_dvd {A M : P3} (hA : A.Monic) (hM : M.Monic) (hdvd : M ∣ A) :
    (A /ₘ M).Monic := by
  have hmul := divByMonic_mul_cancel hM hdvd
  rw [Polynomial.Monic]
  have hlc := congrArg Polynomial.leadingCoeff hmul
  rw [Polynomial.leadingCoeff_mul, hM.leadingCoeff, one_mul, hA.leadingCoeff] at hlc
  exact hlc

lemma isCoprime_div_gcd {A B : P3} (hA : A ≠ 0) :
    let m := normalize (EuclideanDomain.gcd A B)
    IsCoprime (A /ₘ m) (B /ₘ m) := by
  intro m
  set g := EuclideanDomain.gcd A B
  have hgA : g ∣ A := EuclideanDomain.gcd_dvd_left A B
  have hgB : g ∣ B := EuclideanDomain.gcd_dvd_right A B
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hgA
    exact hA hgA
  have hm_mon : m.Monic := Polynomial.monic_normalize hg_ne
  have hmA : m ∣ A := (normalize_associated g).dvd.trans hgA
  have hmB : m ∣ B := (normalize_associated g).dvd.trans hgB
  rcases (normalize_associated g).symm with ⟨u, hu⟩
  have hmulA : m * (A /ₘ m) = A := divByMonic_mul_cancel hm_mon hmA
  have hmulB : m * (B /ₘ m) = B := divByMonic_mul_cancel hm_mon hmB
  have hbez := EuclideanDomain.gcd_eq_gcd_ab A B
  refine ⟨(u : P3) * EuclideanDomain.gcdA A B, (u : P3) * EuclideanDomain.gcdB A B, ?_⟩
  have hmul_eq : m * ((u : P3) * EuclideanDomain.gcdA A B * (A /ₘ m) +
      (u : P3) * EuclideanDomain.gcdB A B * (B /ₘ m)) = m * 1 := by
    calc
      m * ((u : P3) * EuclideanDomain.gcdA A B * (A /ₘ m) +
          (u : P3) * EuclideanDomain.gcdB A B * (B /ₘ m))
        = (u : P3) * ((m * (A /ₘ m)) * EuclideanDomain.gcdA A B +
            (m * (B /ₘ m)) * EuclideanDomain.gcdB A B) := by ring
      _ = (u : P3) * (A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B) := by
            rw [hmulA, hmulB]
      _ = (u : P3) * g := by rw [← hbez]
      _ = g * (u : P3) := mul_comm _ _
      _ = m * 1 := by rw [hu, mul_one]
  exact mul_left_cancel₀ hm_mon.ne_zero hmul_eq

lemma diagTuples_card_bound (k₀ : ℕ) (C₁ ε : ℝ) (hk₀ : 1 ≤ k₀) (hC₁ : 1 ≤ C₁) (hε : 0 < ε) :
    ∃ C_diag : ℝ, 0 < C_diag ∧
      ∀ (N h d : ℕ), 1 ≤ N → 1 ≤ h → h ≤ d → (d : ℝ) ≤ C₁ * (N : ℝ) →
        ((diagTuples k₀ h d).card : ℝ) ≤
          C_diag * (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + ε * (N : ℝ)) := by
  set E_exp : ℕ := 4 * k₀ ^ 2 + 2 * k₀
  have hE_pos : 0 < (E_exp : ℝ) := by
    have : 1 ≤ E_exp := by dsimp [E_exp]; nlinarith
    exact_mod_cast this
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₀
  set ε₁ : ℝ := ε / (2 * (E_exp : ℝ) * (k₀ : ℝ) * C₁)
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨C_τ, hC_τ1, hdiv⟩ := divisor_bound ε₁ hε₁
  set M_lin : ℝ := 1 + 1 / ((ε / 2) * Real.log 3)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hM_lin_pos : 0 < M_lin := by positivity
  set C_diag : ℝ :=
    ((2 * k₀ : ℝ) ^ (2 * k₀)) * (C_τ ^ E_exp) * ((k₀ : ℝ) * C₁ + 1) * M_lin
  have hC_diag_pos : 0 < C_diag := by positivity
  refine ⟨C_diag, hC_diag_pos, ?_⟩
  intro N h d hN hh hhd hd_le
  set Δ : ℕ := d - h
  -- For any g ∈ diagTuples k₀ h d, define reduced m, a', X', L
  let mOf : (Fin (2 * k₀) → P3 × P3) → (Fin (2 * k₀) → P3) :=
    fun g s => normalize (EuclideanDomain.gcd (g s).1 (g s).2)
  let a'Of : (Fin (2 * k₀) → P3 × P3) → (Fin (2 * k₀) → P3) :=
    fun g s => (g s).1 /ₘ mOf g s
  let X'Of : (Fin (2 * k₀) → P3 × P3) → (Fin (2 * k₀) → P3) :=
    fun g s => (g s).2 /ₘ mOf g s
  let LOf : (Fin (2 * k₀) → P3 × P3) → P3 := fun g => lcmTuple (X'Of g)
  -- Basic properties of g ∈ diagTuples k₀ h d
  have hg_props : ∀ g ∈ diagTuples k₀ h d,
      (∀ s, (mOf g s).Monic ∧ (mOf g s).natDegree < h ∧
            mOf g s * a'Of g s = (g s).1 ∧ mOf g s * X'Of g s = (g s).2 ∧
            (X'Of g s).Monic ∧ Δ < (X'Of g s).natDegree ∧ (X'Of g s).natDegree ≤ d ∧
            (mOf g s).natDegree = d - (X'Of g s).natDegree ∧
            (a'Of g s).degree < (((X'Of g s).natDegree - Δ : ℕ) : WithBot ℕ) ∧
            IsCoprime (a'Of g s) (X'Of g s)) ∧
      (∑ s : Fin (2 * k₀), a'Of g s * (LOf g /ₘ X'Of g s) = 0) ∧
      (LOf g).natDegree ≤ k₀ * d ∧
      (∀ (s : Fin (2 * k₀)) (p : P3), Irreducible p → p.Monic →
        p ∈ UniqueFactorizationMonoid.normalizedFactors (X'Of g s) →
        ∃ t : Fin (2 * k₀), t ≠ s ∧
          p ^ (UniqueFactorizationMonoid.normalizedFactors (X'Of g s)).count p ∣ X'Of g t) := by
    intro g hg
    have hg_all : g ∈ allTuples k₀ h d := (Finset.mem_filter.mp hg).1
    have hg_num : numPoly (fun s => (g s).1) (fun s => (g s).2) = 0 := (Finset.mem_filter.mp hg).2
    have hcoord : ∀ s, (g s).1 ≠ 0 ∧ (g s).1.natDegree < h ∧ (g s).2.Monic ∧ (g s).2.natDegree = d := by
      intro s
      have hs := (Fintype.mem_piFinset.mp hg_all) s
      rw [Finset.mem_product, Finset.mem_erase, mem_polyLt, mem_monicDeg] at hs
      have h1 : (g s).1 ≠ 0 := hs.1.1
      have h2 : (g s).1.natDegree < h := by
        rcases degree_lt_iff_zero_or_natDegree_lt.mp hs.1.2 with h0 | hlt
        · exact absurd h0 h1
        · exact hlt
      exact ⟨h1, h2, hs.2.1, hs.2.2⟩
    have hpt : ∀ s, (mOf g s).Monic ∧ (mOf g s).natDegree < h ∧
        mOf g s * a'Of g s = (g s).1 ∧ mOf g s * X'Of g s = (g s).2 ∧
        (X'Of g s).Monic ∧ Δ < (X'Of g s).natDegree ∧ (X'Of g s).natDegree ≤ d ∧
        (mOf g s).natDegree = d - (X'Of g s).natDegree ∧
        (a'Of g s).degree < (((X'Of g s).natDegree - Δ : ℕ) : WithBot ℕ) ∧
        IsCoprime (a'Of g s) (X'Of g s) := by
      intro s
      obtain ⟨ha0, hadeg, hXmon, hXdeg⟩ := hcoord s
      have hgcd_ne : EuclideanDomain.gcd (g s).1 (g s).2 ≠ 0 := by
        intro h0
        have := EuclideanDomain.gcd_dvd_left (g s).1 (g s).2
        rw [h0, zero_dvd_iff] at this
        exact ha0 this
      have hm_mon : (mOf g s).Monic := Polynomial.monic_normalize hgcd_ne
      have hm_dvd_a : mOf g s ∣ (g s).1 :=
        (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
      have hm_dvd_X : mOf g s ∣ (g s).2 :=
        (normalize_associated _).dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
      have hm_deg_le : (mOf g s).natDegree ≤ (g s).1.natDegree :=
        Polynomial.natDegree_le_of_dvd hm_dvd_a ha0
      have hm_lt : (mOf g s).natDegree < h := lt_of_le_of_lt hm_deg_le hadeg
      have hmul_a : mOf g s * a'Of g s = (g s).1 := divByMonic_mul_cancel hm_mon hm_dvd_a
      have hmul_X : mOf g s * X'Of g s = (g s).2 := divByMonic_mul_cancel hm_mon hm_dvd_X
      have hX'_mon : (X'Of g s).Monic := monic_divByMonic_of_dvd hXmon hm_mon hm_dvd_X
      have hdeg_sum_X : (mOf g s).natDegree + (X'Of g s).natDegree = d := by
        rw [← Polynomial.natDegree_mul hm_mon.ne_zero hX'_mon.ne_zero, hmul_X, hXdeg]
      have ha'_ne : a'Of g s ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hmul_a
        exact ha0 hmul_a.symm
      have hdeg_sum_a : (mOf g s).natDegree + (a'Of g s).natDegree = (g s).1.natDegree := by
        rw [← Polynomial.natDegree_mul hm_mon.ne_zero ha'_ne, hmul_a]
      have ha'_deg : (a'Of g s).degree < (((X'Of g s).natDegree - Δ : ℕ) : WithBot ℕ) := by
        rw [degree_lt_iff_zero_or_natDegree_lt]
        right
        omega
      refine ⟨hm_mon, hm_lt, hmul_a, hmul_X, hX'_mon, by omega, by omega, by omega, ha'_deg,
        isCoprime_div_gcd ha0⟩
    -- Prove ∑ s, a'Of g s * (LOf g /ₘ X'Of g s) = 0
    have hsum0 : ∑ s : Fin (2 * k₀), a'Of g s * (LOf g /ₘ X'Of g s) = 0 := by
      have hX'_mon : ∀ s, (X'Of g s).Monic := fun s => (hpt s).2.2.2.2.1
      have hprodX'_mon : (∏ t : Fin (2 * k₀), X'Of g t).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun t _ => hX'_mon t)
      have hL_dvd : LOf g ∣ ∏ t : Fin (2 * k₀), X'Of g t :=
        lcmTuple_dvd hprodX'_mon.ne_zero (fun s => Finset.dvd_prod_of_mem _ (Finset.mem_univ s))
      rcases hL_dvd with ⟨Q₀, hQ₀⟩
      have hQ₀_ne : Q₀ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hQ₀
        exact hprodX'_mon.ne_zero hQ₀
      have herase_eq : ∀ s : Fin (2 * k₀),
          ∏ t ∈ Finset.univ.erase s, X'Of g t = Q₀ * (LOf g /ₘ X'Of g s) := by
        intro s
        apply mul_right_cancel₀ (hX'_mon s).ne_zero
        calc
          (∏ t ∈ Finset.univ.erase s, X'Of g t) * X'Of g s
              = ∏ t : Fin (2 * k₀), X'Of g t := by
                  rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
          _ = LOf g * Q₀ := hQ₀
          _ = Q₀ * ((LOf g /ₘ X'Of g s) * X'Of g s) := by
                  rw [mul_divByMonic_lcmTuple hX'_mon s, mul_comm]
          _ = Q₀ * (LOf g /ₘ X'Of g s) * X'Of g s := by ring
      have hprodM_mon : (∏ t : Fin (2 * k₀), mOf g t).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun t _ => (hpt t).1)
      have hnum_eq : numPoly (fun s => (g s).1) (fun s => (g s).2) =
          (∏ t : Fin (2 * k₀), mOf g t) * Q₀ *
            ∑ s : Fin (2 * k₀), a'Of g s * (LOf g /ₘ X'Of g s) := by
        rw [Finset.mul_sum]
        unfold numPoly
        apply Finset.sum_congr rfl
        intro s _
        have h1 : (g s).1 = mOf g s * a'Of g s := (hpt s).2.2.1.symm
        have h2 : ∏ t ∈ Finset.univ.erase s, (g t).2 =
            (∏ t ∈ Finset.univ.erase s, mOf g t) * (∏ t ∈ Finset.univ.erase s, X'Of g t) := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro t _
          exact (hpt t).2.2.2.1.symm
        have h3 : mOf g s * ∏ t ∈ Finset.univ.erase s, mOf g t = ∏ t : Fin (2 * k₀), mOf g t :=
          Finset.mul_prod_erase _ _ (Finset.mem_univ s)
        dsimp only
        rw [h1, h2, herase_eq s]
        calc
          mOf g s * a'Of g s * ((∏ t ∈ Finset.univ.erase s, mOf g t) * (Q₀ * (LOf g /ₘ X'Of g s)))
              = (mOf g s * ∏ t ∈ Finset.univ.erase s, mOf g t) * Q₀ *
                  (a'Of g s * (LOf g /ₘ X'Of g s)) := by ring
          _ = (∏ t : Fin (2 * k₀), mOf g t) * Q₀ * (a'Of g s * (LOf g /ₘ X'Of g s)) := by rw [h3]
      rw [hnum_eq] at hg_num
      have hfac_ne : (∏ t : Fin (2 * k₀), mOf g t) * Q₀ ≠ 0 :=
        mul_ne_zero hprodM_mon.ne_zero hQ₀_ne
      exact (mul_eq_zero.mp hg_num).resolve_left hfac_ne
    have hX'_mon : ∀ s, (X'Of g s).Monic := fun s => (hpt s).2.2.2.2.1
    have hcop : ∀ s, IsCoprime (a'Of g s) (X'Of g s) := fun s => (hpt s).2.2.2.2.2.2.2.2.2
    have hcov := square_covering_of_sum_zero hX'_mon hcop hsum0
    have hdegL : (LOf g).natDegree ≤ k₀ * d := by
      have h2 := deg_lcmTuple_le_half_sum hX'_mon hcov
      have hsum_le : ∑ s : Fin (2 * k₀), (X'Of g s).natDegree ≤ 2 * k₀ * d := by
        calc
          ∑ s : Fin (2 * k₀), (X'Of g s).natDegree ≤ ∑ _s : Fin (2 * k₀), d :=
            Finset.sum_le_sum (fun s _ => (hpt s).2.2.2.2.2.2.1)
          _ = 2 * k₀ * d := by simp [Finset.sum_const, Fintype.card_fin]
      have hLdef : LOf g = lcmTuple (X'Of g) := rfl
      have hmul2 : 2 * k₀ * d = 2 * (k₀ * d) := by ring
      rw [hLdef]
      omega
    have hsh := prime_power_shared_of_cov hX'_mon hcov
    exact ⟨hpt, hsum0, hdegL, hsh⟩
  -- Fiberwise bound over ℓ = (LOf g).natDegree ∈ range (k₀ * d + 1), then L ∈ monicDeg ℓ
  have hmaps_deg : ∀ g ∈ diagTuples k₀ h d, (LOf g).natDegree ∈ Finset.range (k₀ * d + 1) := by
    intro g hg
    rw [Finset.mem_range]
    have := (hg_props g hg).2.2.1
    omega
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g => (LOf g).natDegree)
        (t := Finset.range (k₀ * d + 1)) hmaps_deg]
  push_cast
  have hper_deg : ∀ ℓ ∈ Finset.range (k₀ * d + 1),
      (((diagTuples k₀ h d).filter (fun g => (LOf g).natDegree = ℓ)).card : ℝ) ≤
        ((2 * k₀ : ℝ) ^ (2 * k₀)) * (C_τ ^ E_exp) *
          (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + (ε / 2) * (N : ℝ)) := by
    intro ℓ hℓ
    have hℓ_le : ℓ ≤ k₀ * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    set Dℓ := (diagTuples k₀ h d).filter (fun g => (LOf g).natDegree = ℓ)
    have hmaps_L : ∀ g ∈ Dℓ, LOf g ∈ monicDeg ℓ := by
      intro g hg
      rw [mem_monicDeg]
      exact ⟨lcmTuple_monic (X'Of g), (Finset.mem_filter.mp hg).2⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := LOf) (t := monicDeg ℓ) hmaps_L]
    push_cast
    -- Bound each fiber over L ∈ monicDeg ℓ
    have hper_L : ∀ L ∈ monicDeg ℓ,
        ((Dℓ.filter (fun g => LOf g = L)).card : ℝ) ≤
          ((2 * k₀ : ℝ) ^ (2 * k₀)) * (C_τ ^ E_exp) *
            (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + (ε / 2) * (N : ℝ)) / ((3 : ℝ) ^ ℓ) := by
      intro L hL
      have hL_mon : L.Monic := (mem_monicDeg.mp hL).1
      have hL_deg : L.natDegree = ℓ := (mem_monicDeg.mp hL).2
      set DL := Dℓ.filter (fun g => LOf g = L)
      let validX : Finset (Fin (2 * k₀) → P3) :=
        (Fintype.piFinset (fun _ : Fin (2 * k₀) => monicDivs L)).filter (fun X' =>
          lcmTuple X' = L ∧
          (∀ s, Δ < (X' s).natDegree ∧ (X' s).natDegree ≤ d) ∧
          (∀ (s : Fin (2 * k₀)) (p : P3), Irreducible p → p.Monic →
            p ∈ UniqueFactorizationMonoid.normalizedFactors (X' s) →
            ∃ t : Fin (2 * k₀), t ≠ s ∧
              p ^ (UniqueFactorizationMonoid.normalizedFactors (X' s)).count p ∣ X' t))
      have hmaps_X : ∀ g ∈ DL, X'Of g ∈ validX := by
        intro g hg
        have hg_Dℓ : g ∈ Dℓ := (Finset.mem_filter.mp hg).1
        have hg_L : LOf g = L := (Finset.mem_filter.mp hg).2
        have hg_diag : g ∈ diagTuples k₀ h d := (Finset.mem_filter.mp hg_Dℓ).1
        have hpr := hg_props g hg_diag
        rw [Finset.mem_filter]
        refine ⟨?_, hg_L, fun s => ⟨(hpr.1 s).2.2.2.2.2.1, (hpr.1 s).2.2.2.2.2.2.1⟩, hpr.2.2.2⟩
        rw [Fintype.mem_piFinset]
        intro s
        rw [mem_monicDivs hL_mon.ne_zero]
        refine ⟨(hpr.1 s).2.2.2.2.1, ?_⟩
        rw [← hg_L]
        exact dvd_lcmTuple (fun t => (hpr.1 t).2.2.2.2.1.ne_zero) s
      -- Bound DL.card * 3 ^ ℓ in ℕ first!
      have hDL_nat : DL.card * 3 ^ ℓ ≤
          (2 * k₀) ^ (2 * k₀) * (monicDivs L).card ^ E_exp * 3 ^ (k₀ * (h + d)) := by
        rw [Finset.card_eq_sum_card_fiberwise (f := X'Of) (t := validX) hmaps_X, Finset.sum_mul]
        calc
          ∑ X' ∈ validX, (DL.filter (fun g => X'Of g = X')).card * 3 ^ ℓ
            ≤ ∑ _X' ∈ validX,
                (2 * k₀) ^ (2 * k₀) * (monicDivs L).card ^ (4 * k₀ ^ 2) * 3 ^ (k₀ * (h + d)) := by
              apply Finset.sum_le_sum
              intro X' hX'
              have hX'_pi := (Finset.mem_filter.mp hX').1
              have hX'_spec := (Finset.mem_filter.mp hX').2
              have hX'_mon : ∀ s, (X' s).Monic := fun s =>
                ((mem_monicDivs hL_mon.ne_zero).mp ((Fintype.mem_piFinset.mp hX'_pi) s)).1
              have hX'_dvd : ∀ s, X' s ∣ L := fun s =>
                ((mem_monicDivs hL_mon.ne_zero).mp ((Fintype.mem_piFinset.mp hX'_pi) s)).2
              have hX'_lcm : lcmTuple X' = L := hX'_spec.1
              have hX'_deg_gt : ∀ s, Δ < (X' s).natDegree := fun s => (hX'_spec.2.1 s).1
              have hX'_deg_le : ∀ s, (X' s).natDegree ≤ d := fun s => (hX'_spec.2.1 s).2
              have hX'_sh := hX'_spec.2.2
              set FX := DL.filter (fun g => X'Of g = X')
              -- Inject FX into (Π s, monicDeg (d - (X' s).natDegree)) × LinearMap.ker (phiMap X' Δ hX'_mon)
              let mDom := Fintype.piFinset (fun s : Fin (2 * k₀) => monicDeg (d - (X' s).natDegree))
              let toPair : FX → mDom × LinearMap.ker (phiMap X' Δ hX'_mon) := fun g =>
                have hg_DL : g.1 ∈ DL := (Finset.mem_filter.mp g.2).1
                have hg_X' : X'Of g.1 = X' := (Finset.mem_filter.mp g.2).2
                have hg_diag : g.1 ∈ diagTuples k₀ h d := (Finset.mem_filter.mp (Finset.mem_filter.mp hg_DL).1).1
                have hpr := hg_props g.1 hg_diag
                have hm_mem : mOf g.1 ∈ mDom := by
                  rw [Fintype.mem_piFinset]
                  intro s
                  rw [mem_monicDeg, ← hg_X']
                  exact ⟨(hpr.1 s).1, (hpr.1 s).2.2.2.2.2.2.2.1⟩
                let aVec : ∀ s : Fin (2 * k₀), polySubmodule ((X' s).natDegree - Δ) := fun s =>
                  ⟨a'Of g.1 s, by
                    change (a'Of g.1 s).degree < (((X' s).natDegree - Δ : ℕ) : WithBot ℕ)
                    rw [← hg_X']
                    exact (hpr.1 s).2.2.2.2.2.2.2.2.1⟩
                have ha_ker : aVec ∈ LinearMap.ker (phiMap X' Δ hX'_mon) := by
                  rw [LinearMap.mem_ker]
                  apply Subtype.ext
                  change ∑ s : Fin (2 * k₀), a'Of g.1 s * (lcmTuple X' /ₘ X' s) = 0
                  rw [← hg_X']
                  exact hpr.2.1
                (⟨mOf g.1, hm_mem⟩, ⟨aVec, ha_ker⟩)
              have htoPair_inj : Function.Injective toPair := by
                intro g₁ g₂ heq
                have hm_eq : mOf g₁.1 = mOf g₂.1 := congrArg (fun x => x.1.1) heq
                have ha_eq : ∀ s, a'Of g₁.1 s = a'Of g₂.1 s := fun s => by
                  have hvec := congrArg (fun x => ((x.2.1 s) : P3)) heq
                  exact hvec
                have hX1 : X'Of g₁.1 = X' := (Finset.mem_filter.mp g₁.2).2
                have hX2 : X'Of g₂.1 = X' := (Finset.mem_filter.mp g₂.2).2
                have hg1_diag : g₁.1 ∈ diagTuples k₀ h d :=
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp g₁.2).1).1).1
                have hg2_diag : g₂.1 ∈ diagTuples k₀ h d :=
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp g₂.2).1).1).1
                apply Subtype.ext
                funext s
                apply Prod.ext
                · rw [← (hg_props g₁.1 hg1_diag).1 s |>.2.2.1,
                      ← (hg_props g₂.1 hg2_diag).1 s |>.2.2.1, hm_eq, ha_eq s]
                · rw [← (hg_props g₁.1 hg1_diag).1 s |>.2.2.2.1,
                      ← (hg_props g₂.1 hg2_diag).1 s |>.2.2.2.1, hm_eq, hX1, hX2]
              have hFX_le : FX.card ≤ mDom.card * Fintype.card (LinearMap.ker (phiMap X' Δ hX'_mon)) := by
                calc
                  FX.card = Fintype.card FX := (Fintype.card_coe _).symm
                  _ ≤ Fintype.card (mDom × LinearMap.ker (phiMap X' Δ hX'_mon)) :=
                      Fintype.card_le_of_injective toPair htoPair_inj
                  _ = Fintype.card mDom * Fintype.card (LinearMap.ker (phiMap X' Δ hX'_mon)) :=
                      Fintype.card_prod _ _
                  _ = mDom.card * Fintype.card (LinearMap.ker (phiMap X' Δ hX'_mon)) := by
                      rw [Fintype.card_coe]
              have hmDom_card : mDom.card = 3 ^ (∑ s : Fin (2 * k₀), (d - (X' s).natDegree)) := by
                simp only [mDom, Fintype.card_piFinset, card_monicDeg, Finset.prod_pow_eq_pow_sum]
              have hker_bound := card_ker_phiMap_mul_pow_le (by omega : 1 ≤ 2 * k₀) X' Δ hX'_mon hX'_deg_gt
              have hdeg_lcm_eq : (lcmTuple X').natDegree = ℓ := by rw [hX'_lcm, hL_deg]
              have hsm_bound := card_smallMod_le X' Δ hX'_mon hX'_deg_gt hX'_sh
              have hprod_divs :
                  ∏ s : Fin (2 * k₀), (monicDivs (X' s)).card ^ (2 * k₀) ≤
                    (monicDivs L).card ^ (4 * k₀ ^ 2) := by
                calc
                  ∏ s : Fin (2 * k₀), (monicDivs (X' s)).card ^ (2 * k₀)
                    ≤ ∏ _s : Fin (2 * k₀), (monicDivs L).card ^ (2 * k₀) := by
                      apply Finset.prod_le_prod
                      intro s _
                      exact Nat.pow_le_pow_left
                        (Finset.card_le_card (monicDivs_subset_of_dvd (hX'_mon s).ne_zero hL_mon.ne_zero (hX'_dvd s))) _
                  _ = ((monicDivs L).card ^ (2 * k₀)) ^ (2 * k₀) := by
                      simp [Finset.prod_const, Fintype.card_fin]
                  _ = (monicDivs L).card ^ (4 * k₀ ^ 2) := by
                      rw [← pow_mul]
                      congr 1
                      ring
              have hexp_h :
                  (∑ s : Fin (2 * k₀), (d - (X' s).natDegree)) +
                    (∑ s : Fin (2 * k₀), ((X' s).natDegree - Δ)) = 2 * k₀ * h := by
                rw [← Finset.sum_add_distrib]
                calc
                  ∑ s : Fin (2 * k₀), ((d - (X' s).natDegree) + ((X' s).natDegree - Δ))
                    = ∑ _s : Fin (2 * k₀), h := by
                      apply Finset.sum_congr rfl
                      intro s _
                      have h1 := hX'_deg_gt s
                      have h2 := hX'_deg_le s
                      omega
                  _ = 2 * k₀ * h := by simp [Finset.sum_const, Fintype.card_fin]
              have hexp_hd : 2 * k₀ * h + k₀ * Δ = k₀ * (h + d) := by
                have h1 : k₀ * Δ = k₀ * d - k₀ * h := Nat.mul_sub_left_distrib k₀ d h
                have h2 : k₀ * h ≤ k₀ * d := Nat.mul_le_mul_left k₀ hhd
                have h3 : 2 * k₀ * h = k₀ * h + k₀ * h := by ring
                have h4 : k₀ * (h + d) = k₀ * h + k₀ * d := by ring
                omega
              calc
                FX.card * 3 ^ ℓ
                  ≤ (mDom.card * Fintype.card (LinearMap.ker (phiMap X' Δ hX'_mon))) * 3 ^ ℓ :=
                      Nat.mul_le_mul_right _ hFX_le
                _ = mDom.card * (Fintype.card (LinearMap.ker (phiMap X' Δ hX'_mon)) * 3 ^ (lcmTuple X').natDegree) := by
                      rw [mul_assoc]
                      congr 2
                      rw [hdeg_lcm_eq]
                _ ≤ mDom.card * (3 ^ (∑ s : Fin (2 * k₀), ((X' s).natDegree - Δ)) * (smallMod X' Δ).card) :=
                      Nat.mul_le_mul_left _ hker_bound
                _ = 3 ^ (2 * k₀ * h) * (smallMod X' Δ).card := by
                      rw [hmDom_card, ← mul_assoc, ← pow_add, hexp_h]
                _ ≤ 3 ^ (2 * k₀ * h) *
                      ((2 * k₀) ^ (2 * k₀) * (∏ s : Fin (2 * k₀), (monicDivs (X' s)).card ^ (2 * k₀)) *
                        3 ^ (k₀ * Δ)) :=
                      Nat.mul_le_mul_left _ hsm_bound
                _ ≤ 3 ^ (2 * k₀ * h) *
                      ((2 * k₀) ^ (2 * k₀) * (monicDivs L).card ^ (4 * k₀ ^ 2) * 3 ^ (k₀ * Δ)) := by
                      apply Nat.mul_le_mul_left
                      apply Nat.mul_le_mul_right
                      exact Nat.mul_le_mul_left _ hprod_divs
                _ = (2 * k₀) ^ (2 * k₀) * (monicDivs L).card ^ (4 * k₀ ^ 2) *
                      (3 ^ (2 * k₀ * h) * 3 ^ (k₀ * Δ)) := by ring
                _ = (2 * k₀) ^ (2 * k₀) * (monicDivs L).card ^ (4 * k₀ ^ 2) * 3 ^ (k₀ * (h + d)) := by
                      rw [← pow_add, hexp_hd]
          _ = validX.card * ((2 * k₀) ^ (2 * k₀) * (monicDivs L).card ^ (4 * k₀ ^ 2) * 3 ^ (k₀ * (h + d))) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (monicDivs L).card ^ (2 * k₀) *
                ((2 * k₀) ^ (2 * k₀) * (monicDivs L).card ^ (4 * k₀ ^ 2) * 3 ^ (k₀ * (h + d))) := by
              apply Nat.mul_le_mul_right
              calc
                validX.card ≤ (Fintype.piFinset (fun _ : Fin (2 * k₀) => monicDivs L)).card :=
                  Finset.card_filter_le _ _
                _ = (monicDivs L).card ^ (2 * k₀) := by
                  simp [Fintype.card_piFinset, Finset.prod_const, Fintype.card_fin]
          _ = (2 * k₀) ^ (2 * k₀) * (monicDivs L).card ^ E_exp * 3 ^ (k₀ * (h + d)) := by
              have hpow : (monicDivs L).card ^ (2 * k₀) * (monicDivs L).card ^ (4 * k₀ ^ 2) =
                  (monicDivs L).card ^ E_exp := by
                rw [← pow_add]
                congr 1
                dsimp [E_exp]
                ring
              calc
                (monicDivs L).card ^ (2 * k₀) *
                    ((2 * k₀) ^ (2 * k₀) * (monicDivs L).card ^ (4 * k₀ ^ 2) * 3 ^ (k₀ * (h + d)))
                  = (2 * k₀) ^ (2 * k₀) *
                      ((monicDivs L).card ^ (2 * k₀) * (monicDivs L).card ^ (4 * k₀ ^ 2)) *
                      3 ^ (k₀ * (h + d)) := by ring
                _ = (2 * k₀) ^ (2 * k₀) * (monicDivs L).card ^ E_exp * 3 ^ (k₀ * (h + d)) := by
                      rw [hpow]
      have hDL_real : (DL.card : ℝ) * (3 : ℝ) ^ ℓ ≤
          ((2 * k₀ : ℝ) ^ (2 * k₀)) * ((monicDivs L).card : ℝ) ^ E_exp *
            (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ))) := by
        have hcast : ((DL.card * 3 ^ ℓ : ℕ) : ℝ) ≤
            (((2 * k₀) ^ (2 * k₀) * (monicDivs L).card ^ E_exp * 3 ^ (k₀ * (h + d)) : ℕ) : ℝ) := by
          exact_mod_cast hDL_nat
        have hrpow : ((3 ^ (k₀ * (h + d)) : ℕ) : ℝ) = (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ))) := by
          push_cast
          rw [← Real.rpow_natCast]
          push_cast
          rfl
        simpa [hrpow] using hcast
      have hdivL : ((monicDivs L).card : ℝ) ^ E_exp ≤
          (C_τ ^ E_exp) * (3 : ℝ) ^ ((ε / 2) * (N : ℝ)) := by
        have h1 := hdiv L hL_mon.ne_zero
        calc
          ((monicDivs L).card : ℝ) ^ E_exp
            ≤ (C_τ * (3 : ℝ) ^ (ε₁ * (L.natDegree : ℝ))) ^ E_exp :=
              pow_le_pow_left₀ (by positivity) h1 E_exp
          _ = C_τ ^ E_exp * ((3 : ℝ) ^ (ε₁ * (L.natDegree : ℝ))) ^ E_exp := mul_pow _ _ _
          _ = C_τ ^ E_exp * (3 : ℝ) ^ (ε₁ * (L.natDegree : ℝ) * (E_exp : ℝ)) := by
              rw [← Real.rpow_natCast ((3 : ℝ) ^ (ε₁ * (L.natDegree : ℝ))),
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
          _ ≤ C_τ ^ E_exp * (3 : ℝ) ^ ((ε / 2) * (N : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              have hL_le_real : (L.natDegree : ℝ) ≤ (k₀ : ℝ) * C₁ * (N : ℝ) := by
                have h1' : (L.natDegree : ℝ) ≤ (k₀ : ℝ) * (d : ℝ) := by
                  rw [hL_deg]
                  exact_mod_cast hℓ_le
                nlinarith
              have hε₁_eq : ε₁ * ((k₀ : ℝ) * C₁ * (N : ℝ)) * (E_exp : ℝ) = (ε / 2) * (N : ℝ) := by
                dsimp [ε₁]
                field_simp [hE_pos.ne', hk₀_pos.ne', (by linarith : C₁ ≠ 0)]
              calc
                ε₁ * (L.natDegree : ℝ) * (E_exp : ℝ)
                  ≤ ε₁ * ((k₀ : ℝ) * C₁ * (N : ℝ)) * (E_exp : ℝ) := by
                    apply mul_le_mul_of_nonneg_right _ hE_pos.le
                    exact mul_le_mul_of_nonneg_left hL_le_real hε₁.le
                _ = (ε / 2) * (N : ℝ) := hε₁_eq
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ ℓ)]
      calc
        (DL.card : ℝ) * (3 : ℝ) ^ ℓ
          ≤ ((2 * k₀ : ℝ) ^ (2 * k₀)) * ((monicDivs L).card : ℝ) ^ E_exp *
              (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ))) := hDL_real
        _ ≤ ((2 * k₀ : ℝ) ^ (2 * k₀)) * ((C_τ ^ E_exp) * (3 : ℝ) ^ ((ε / 2) * (N : ℝ))) *
              (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ))) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_left hdivL (by positivity)
        _ = ((2 * k₀ : ℝ) ^ (2 * k₀)) * (C_τ ^ E_exp) *
              (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + (ε / 2) * (N : ℝ)) := by
              rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
              ring
    calc
      ∑ L ∈ monicDeg ℓ, ((Dℓ.filter (fun g => LOf g = L)).card : ℝ)
        ≤ ∑ _L ∈ monicDeg ℓ,
            ((2 * k₀ : ℝ) ^ (2 * k₀)) * (C_τ ^ E_exp) *
              (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + (ε / 2) * (N : ℝ)) / ((3 : ℝ) ^ ℓ) :=
          Finset.sum_le_sum hper_L
      _ = ((monicDeg ℓ).card : ℝ) *
            (((2 * k₀ : ℝ) ^ (2 * k₀)) * (C_τ ^ E_exp) *
              (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + (ε / 2) * (N : ℝ)) / ((3 : ℝ) ^ ℓ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((2 * k₀ : ℝ) ^ (2 * k₀)) * (C_τ ^ E_exp) *
            (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + (ε / 2) * (N : ℝ)) := by
          rw [card_monicDeg]
          push_cast
          have h3ne : (3 : ℝ) ^ ℓ ≠ 0 := by positivity
          field_simp [h3ne]
  calc
    ∑ ℓ ∈ Finset.range (k₀ * d + 1),
        (((diagTuples k₀ h d).filter (fun g => (LOf g).natDegree = ℓ)).card : ℝ)
      ≤ ∑ _ℓ ∈ Finset.range (k₀ * d + 1),
          ((2 * k₀ : ℝ) ^ (2 * k₀)) * (C_τ ^ E_exp) *
            (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + (ε / 2) * (N : ℝ)) :=
        Finset.sum_le_sum hper_deg
    _ = ((k₀ * d + 1 : ℕ) : ℝ) *
          (((2 * k₀ : ℝ) ^ (2 * k₀)) * (C_τ ^ E_exp) *
            (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + (ε / 2) * (N : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (((k₀ : ℝ) * C₁ + 1) * (M_lin * (3 : ℝ) ^ ((ε / 2) * (N : ℝ)))) *
          (((2 * k₀ : ℝ) ^ (2 * k₀)) * (C_τ ^ E_exp) *
            (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + (ε / 2) * (N : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hN_le : (N : ℝ) ≤ M_lin * (3 : ℝ) ^ ((ε / 2) * (N : ℝ)) := by
          have h1 := nat_add_one_le_const_mul_three_rpow (ε / 2) (by positivity) N
          linarith
        have hkd_le : ((k₀ * d + 1 : ℕ) : ℝ) ≤ ((k₀ : ℝ) * C₁ + 1) * (N : ℝ) := by
          push_cast
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          nlinarith
        exact hkd_le.trans (mul_le_mul_of_nonneg_left hN_le (by positivity))
    _ = C_diag * (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + ε * (N : ℝ)) := by
        dsimp [C_diag]
        have hadd : (3 : ℝ) ^ ((ε / 2) * (N : ℝ)) *
            (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + (ε / 2) * (N : ℝ)) =
            (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + ε * (N : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
          congr 1
          ring
        calc
          ((k₀ : ℝ) * C₁ + 1) * (M_lin * (3 : ℝ) ^ ((ε / 2) * (N : ℝ))) *
              ((2 * k₀ : ℝ) ^ (2 * k₀) * C_τ ^ E_exp *
                (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + (ε / 2) * (N : ℝ)))
            = ((2 * k₀ : ℝ) ^ (2 * k₀) * C_τ ^ E_exp * ((k₀ : ℝ) * C₁ + 1) * M_lin) *
                ((3 : ℝ) ^ ((ε / 2) * (N : ℝ)) *
                  (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + (ε / 2) * (N : ℝ))) := by ring
          _ = ((2 * k₀ : ℝ) ^ (2 * k₀) * C_τ ^ E_exp * ((k₀ : ℝ) * C₁ + 1) * M_lin) *
                (3 : ℝ) ^ ((k₀ : ℝ) * ((h : ℝ) + (d : ℝ)) + ε * (N : ℝ)) := by rw [hadd]


end

end Conjectures.TwinPrimes.F31p1BagshawAux
