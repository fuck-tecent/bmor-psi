import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem Conjectures.Goldbach.FixedEvenSubhalfPairsAndQuarterCoordinateCost : (by
  classical
  exact ∀ (n : ℕ) (v : Fin n → ℝ) (b y : ℝ),
    0 < b → b ≤ y → y ≤ 1/2 →
    (∀ i, b ≤ v i ∧ v i ≤ y) → (∑ i, v i) ≤ 1 →
    let U : Finset (Fin n) := Finset.univ
    let T := fun A : Finset (Fin n) => ∑ i ∈ A, v i
    let E := ((U.powersetCard 2).filter (fun A => (1-b)/2 < T A ∧ T A ≤ y)).card
    let H := (U.filter (fun i => v i ≤ 1/4)).card
    3 * E ≤ 3 * n + 2 * H ∧
    (5 ≤ n → E ≤ n - 1) ∧
    (3 * E = 3 * n + 2 * H ↔ n = 0 ∨ (n = 4 ∧ H = 3 ∧ E = 6))) := by
  classical
  intro n v b y hb hby hy hv hsum U T E H
  set Eset : Finset (Finset (Fin n)) :=
    (U.powersetCard 2).filter (fun A => (1 - b) / 2 < T A ∧ T A ≤ y)
  set Hset : Finset (Fin n) := U.filter (fun i => v i ≤ 1 / 4)
  set Lset : Finset (Fin n) := U.filter (fun i => ¬ v i ≤ 1 / 4)
  have hE_eq : E = Eset.card := rfl
  have hUcard : U.card = n := Finset.card_fin n
  have hLH_disj : Disjoint Lset Hset := by
    rw [Finset.disjoint_left]
    intro i hiL hiH
    exact (Finset.mem_filter.mp hiL).2 (Finset.mem_filter.mp hiH).2
  have hLH_union : Lset ∪ Hset = U := by
    ext i
    simp only [Lset, Hset, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi
      by_cases hle : v i ≤ 1 / 4
      · exact Or.inr ⟨hi, hle⟩
      · exact Or.inl ⟨hi, hle⟩
  have hLH_card : Lset.card + H = n := by
    have h1 : (Lset ∪ Hset).card = Lset.card + Hset.card :=
      Finset.card_union_of_disjoint hLH_disj
    rw [hLH_union, hUcard] at h1
    exact h1.symm
  have hLcard : Lset.card = n - H := by omega
  have hEL_disj : Disjoint Eset (Lset.powersetCard 2) := by
    rw [Finset.disjoint_left]
    intro A hAE hAL
    rcases Finset.mem_powersetCard.mp hAL with ⟨hALsub, hAc⟩
    have hTle : T A ≤ y := (Finset.mem_filter.mp hAE).2.2
    rcases Finset.card_eq_two.mp hAc with ⟨i, j, hij, rfl⟩
    have hiL : ¬ v i ≤ 1 / 4 := (Finset.mem_filter.mp (hALsub (by simp))).2
    have hjL : ¬ v j ≤ 1 / 4 := (Finset.mem_filter.mp (hALsub (by simp))).2
    have hTij : T {i, j} = v i + v j := Finset.sum_pair hij
    linarith
  have hEL_sub : Eset ∪ Lset.powersetCard 2 ⊆ U.powersetCard 2 := by
    intro A hA
    rcases Finset.mem_union.mp hA with hAE | hAL
    · exact (Finset.mem_filter.mp hAE).1
    · rcases Finset.mem_powersetCard.mp hAL with ⟨hsub, hc⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hc⟩
  have hE_choose : E + Nat.choose (n - H) 2 ≤ Nat.choose n 2 := by
    have h1 : (Eset ∪ Lset.powersetCard 2).card ≤ (U.powersetCard 2).card :=
      Finset.card_le_card hEL_sub
    rw [Finset.card_union_of_disjoint hEL_disj, Finset.card_powersetCard,
      Finset.card_powersetCard, hUcard, hLcard] at h1
    exact h1
  have hE_ge5 : 5 ≤ n → E ≤ n - 1 := by
    intro hn5
    have h_inter : ∀ A ∈ Eset, ∀ B ∈ Eset, ¬ Disjoint A B := by
      intro A hA B hB hdisj
      have hAc : A.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
      have hBc : B.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
      have hTA : (1 - b) / 2 < T A := (Finset.mem_filter.mp hA).2.1
      have hTB : (1 - b) / 2 < T B := (Finset.mem_filter.mp hB).2.1
      have hABc : (A ∪ B).card = 4 := by rw [Finset.card_union_of_disjoint hdisj, hAc, hBc]
      have hcomp_c : (U \ (A ∪ B)).card + (A ∪ B).card = U.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B))
      have hcomp_ne : (U \ (A ∪ B)).Nonempty := Finset.card_pos.mp (by omega)
      rcases hcomp_ne with ⟨k, hk⟩
      have hk_not : k ∉ A ∪ B := (Finset.mem_sdiff.mp hk).2
      have hT_ins : T (insert k (A ∪ B)) = v k + (T A + T B) := by
        dsimp [T]
        rw [Finset.sum_insert hk_not, Finset.sum_union hdisj]
      have hT_le_sum : T (insert k (A ∪ B)) ≤ ∑ i, v i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => by linarith [(hv i).1])
      linarith [(hv k).1]
    by_cases hEne : Eset.Nonempty
    · rcases hEne with ⟨A0, hA0⟩
      have hA0c : A0.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA0).1).2
      rcases Finset.card_eq_two.mp hA0c with ⟨x, y, hxy, hA0eq⟩
      by_cases hallx : ∀ A ∈ Eset, x ∈ A
      · have hsub_star : Eset ⊆ (U.erase x).image (fun z => ({x, z} : Finset (Fin n))) := by
          intro A hA
          have hAc : A.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
          have hxA : x ∈ A := hallx A hA
          have her_c : (A.erase x).card = 1 := by
            rw [Finset.card_erase_of_mem hxA, hAc]
          rcases Finset.card_eq_one.mp her_c with ⟨z, hz⟩
          have hz_mem : z ∈ A.erase x := by rw [hz]; simp
          have hzx : z ≠ x := (Finset.mem_erase.mp hz_mem).1
          have hzA : z ∈ A := (Finset.mem_erase.mp hz_mem).2
          have hAeq : ({x, z} : Finset (Fin n)) = A := by
            ext w
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl) <;> assumption
            · intro hw
              by_cases hwx : w = x
              · exact Or.inl hwx
              · have : w ∈ A.erase x := Finset.mem_erase.mpr ⟨hwx, hw⟩
                rw [hz, Finset.mem_singleton] at this
                exact Or.inr this
          exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩, hAeq⟩
        have hle1 : Eset.card ≤ ((U.erase x).image (fun z => ({x, z} : Finset (Fin n)))).card :=
          Finset.card_le_card hsub_star
        have hle2 := Finset.card_image_le (s := U.erase x) (f := fun z => ({x, z} : Finset (Fin n)))
        have hle3 : (U.erase x).card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ x), hUcard]
        omega
      · by_cases hally : ∀ A ∈ Eset, y ∈ A
        · have hsub_star : Eset ⊆ (U.erase y).image (fun z => ({y, z} : Finset (Fin n))) := by
            intro A hA
            have hAc : A.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
            have hyA : y ∈ A := hally A hA
            have her_c : (A.erase y).card = 1 := by
              rw [Finset.card_erase_of_mem hyA, hAc]
            rcases Finset.card_eq_one.mp her_c with ⟨z, hz⟩
            have hz_mem : z ∈ A.erase y := by rw [hz]; simp
            have hzy : z ≠ y := (Finset.mem_erase.mp hz_mem).1
            have hzA : z ∈ A := (Finset.mem_erase.mp hz_mem).2
            have hAeq : ({y, z} : Finset (Fin n)) = A := by
              ext w
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl) <;> assumption
              · intro hw
                by_cases hwy : w = y
                · exact Or.inl hwy
                · have : w ∈ A.erase y := Finset.mem_erase.mpr ⟨hwy, hw⟩
                  rw [hz, Finset.mem_singleton] at this
                  exact Or.inr this
            exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzy, Finset.mem_univ z⟩, hAeq⟩
          have hle1 : Eset.card ≤ ((U.erase y).image (fun z => ({y, z} : Finset (Fin n)))).card :=
            Finset.card_le_card hsub_star
          have hle2 := Finset.card_image_le (s := U.erase y) (f := fun z => ({y, z} : Finset (Fin n)))
          have hle3 : (U.erase y).card = n - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ y), hUcard]
          omega
        · have hex1 : ∃ A1 ∈ Eset, x ∉ A1 := by
            by_contra hno
            apply hallx
            intro A hA
            by_contra hxnot
            exact hno ⟨A, hA, hxnot⟩
          have hex2 : ∃ A2 ∈ Eset, y ∉ A2 := by
            by_contra hno
            apply hally
            intro A hA
            by_contra hynot
            exact hno ⟨A, hA, hynot⟩
          rcases hex1 with ⟨A1, hA1, hxA1⟩
          rcases hex2 with ⟨A2, hA2, hyA2⟩
          have hyA1 : y ∈ A1 := by
            by_contra hy_not
            apply h_inter A1 hA1 A0 hA0
            rw [hA0eq, Finset.disjoint_right]
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          have hxA2 : x ∈ A2 := by
            by_contra hx_not
            apply h_inter A2 hA2 A0 hA0
            rw [hA0eq, Finset.disjoint_right]
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          have hA1c : A1.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA1).1).2
          have hA2c : A2.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA2).1).2
          rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hyA1, hA1c] : (A1.erase y).card = 1) with ⟨z, hz1⟩
          rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hxA2, hA2c] : (A2.erase x).card = 1) with ⟨w, hw2⟩
          have hz_in_A1 : z ∈ A1 := (Finset.mem_erase.mp (by rw [hz1]; simp)).2
          have hzy : z ≠ y := (Finset.mem_erase.mp (by rw [hz1]; simp)).1
          have hw_in_A2 : w ∈ A2 := (Finset.mem_erase.mp (by rw [hw2]; simp)).2
          have hwx : w ≠ x := (Finset.mem_erase.mp (by rw [hw2]; simp)).1
          have hA1_eq : A1 = {y, z} := by
            ext u
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hu
              by_cases huy : u = y
              · exact Or.inl huy
              · have : u ∈ A1.erase y := Finset.mem_erase.mpr ⟨huy, hu⟩
                rw [hz1, Finset.mem_singleton] at this
                exact Or.inr this
            · rintro (rfl | rfl) <;> assumption
          have hA2_eq : A2 = {x, w} := by
            ext u
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hu
              by_cases hux : u = x
              · exact Or.inl hux
              · have : u ∈ A2.erase x := Finset.mem_erase.mpr ⟨hux, hu⟩
                rw [hw2, Finset.mem_singleton] at this
                exact Or.inr this
            · rintro (rfl | rfl) <;> assumption
          have hzw : z = w := by
            by_contra hne
            apply h_inter A1 hA1 A2 hA2
            rw [hA1_eq, hA2_eq, Finset.disjoint_left]
            intro u hu1 hu2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
            rcases hu1 with rfl | rfl
            · rcases hu2 with h | h
              · exact hxy h.symm
              · rw [← h] at hw_in_A2; exact hyA2 hw_in_A2
            · rcases hu2 with h | h
              · rw [h] at hz_in_A1; exact hxA1 hz_in_A1
              · exact hne h
          rw [← hzw] at hA2_eq
          have hsub_tri : Eset ⊆ ({x, y, z} : Finset (Fin n)).powersetCard 2 := by
            intro A hA
            have hAc : A.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
            rw [Finset.mem_powersetCard]
            refine ⟨?_, hAc⟩
            intro u huA
            by_contra hu_not
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
            rcases hu_not with ⟨hux, huy, huz⟩
            rcases Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem huA, hAc] : (A.erase u).card = 1) with ⟨v0, hv0⟩
            have hv0_mem : v0 ∈ A := (Finset.mem_erase.mp (by rw [hv0]; simp)).2
            have hA_eq : A = {u, v0} := by
              ext t
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro ht
                by_cases htu : t = u
                · exact Or.inl htu
                · have : t ∈ A.erase u := Finset.mem_erase.mpr ⟨htu, ht⟩
                  rw [hv0, Finset.mem_singleton] at this
                  exact Or.inr this
              · rintro (rfl | rfl) <;> assumption
            by_cases hvx : v0 = x
            · apply h_inter A hA A1 hA1
              rw [hA_eq, hA1_eq, hvx, Finset.disjoint_left]
              intro t ht1 ht2
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
              rcases ht1 with rfl | rfl
              · rcases ht2 with h | h
                · exact huy h
                · exact huz h
              · rcases ht2 with h | h
                · exact hxy h
                · rw [← h] at hz_in_A1; exact hxA1 hz_in_A1
            · by_cases hvy : v0 = y
              · apply h_inter A hA A2 hA2
                rw [hA_eq, hA2_eq, hvy, Finset.disjoint_left]
                intro t ht1 ht2
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
                rcases ht1 with rfl | rfl
                · rcases ht2 with h | h
                  · exact hux h
                  · exact huz h
                · rcases ht2 with h | h
                  · exact hxy h.symm
                  · exact hzy h.symm
              · apply h_inter A hA A0 hA0
                rw [hA_eq, hA0eq, Finset.disjoint_left]
                intro t ht1 ht2
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
                rcases ht1 with rfl | rfl
                · rcases ht2 with h | h
                  · exact hux h
                  · exact huy h
                · rcases ht2 with h | h
                  · exact hvx h
                  · exact hvy h
          have htri_c : ({x, y, z} : Finset (Fin n)).card ≤ 3 := by
            calc
              ({x, y, z} : Finset (Fin n)).card ≤ ({y, z} : Finset (Fin n)).card + 1 :=
                Finset.card_insert_le x {y, z}
              _ ≤ ({z} : Finset (Fin n)).card + 1 + 1 :=
                Nat.add_le_add_right (Finset.card_insert_le y {z}) 1
              _ = 3 := by simp
          have hle1 : Eset.card ≤ (({x, y, z} : Finset (Fin n)).powersetCard 2).card :=
            Finset.card_le_card hsub_tri
          rw [Finset.card_powersetCard] at hle1
          have hle2 : Nat.choose ({x, y, z} : Finset (Fin n)).card 2 ≤ Nat.choose 3 2 :=
            Nat.choose_le_choose 2 htri_c
          have hc32 : Nat.choose 3 2 = 3 := by decide
          omega
    · have hE0 : E = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hEne)
      omega
  by_cases hn5 : 5 ≤ n
  · have hE_le := hE_ge5 hn5
    refine ⟨by omega, hE_ge5, ?_⟩
    constructor <;> intro h <;> omega
  · have hn_le4 : n ≤ 4 := by omega
    have hH_le_n : H ≤ n := by omega
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · have hE0 : E = 0 := by simp [Nat.choose] at hE_choose; omega
      have hH0 : H = 0 := by omega
      exact ⟨by omega, hE_ge5, ⟨fun _ => Or.inl rfl, fun _ => by omega⟩⟩
    · have hE0 : E = 0 := by
        have hc : Nat.choose 1 2 = 0 := by decide
        rw [hc] at hE_choose; omega
      exact ⟨by omega, hE_ge5, ⟨fun h => by omega, fun h => by omega⟩⟩
    · have hE1 : E ≤ 1 := by
        have hc : Nat.choose 2 2 = 1 := by decide
        rw [hc] at hE_choose; omega
      exact ⟨by omega, hE_ge5, ⟨fun h => by omega, fun h => by omega⟩⟩
    · have hc32 : Nat.choose 3 2 = 3 := by decide
      rw [hc32] at hE_choose
      have h3cases : H = 0 ∨ H = 1 ∨ H = 2 ∨ H = 3 := by omega
      rcases h3cases with hH | hH | hH | hH
      · rw [hH] at hE_choose
        have hc : Nat.choose (3 - 0) 2 = 3 := by decide
        rw [hc] at hE_choose
        exact ⟨by omega, hE_ge5, ⟨fun h => by omega, fun h => by omega⟩⟩
      · exact ⟨by omega, hE_ge5, ⟨fun h => by omega, fun h => by omega⟩⟩
      · exact ⟨by omega, hE_ge5, ⟨fun h => by omega, fun h => by omega⟩⟩
      · exact ⟨by omega, hE_ge5, ⟨fun h => by omega, fun h => by omega⟩⟩
    · have hc42 : Nat.choose 4 2 = 6 := by decide
      rw [hc42] at hE_choose
      have h4cases : H = 0 ∨ H = 1 ∨ H = 2 ∨ H = 3 ∨ H = 4 := by omega
      rcases h4cases with hH | hH | hH | hH | hH
      · rw [hH] at hE_choose
        have hc : Nat.choose (4 - 0) 2 = 6 := by decide
        rw [hc] at hE_choose
        exact ⟨by omega, hE_ge5, ⟨fun h => by omega, fun h => by omega⟩⟩
      · rw [hH] at hE_choose
        have hc : Nat.choose (4 - 1) 2 = 3 := by decide
        rw [hc] at hE_choose
        exact ⟨by omega, hE_ge5, ⟨fun h => by omega, fun h => by omega⟩⟩
      · rw [hH] at hE_choose
        have hc : Nat.choose (4 - 2) 2 = 1 := by decide
        rw [hc] at hE_choose
        exact ⟨by omega, hE_ge5, ⟨fun h => by omega, fun h => by omega⟩⟩
      · exact ⟨by omega, hE_ge5,
          ⟨fun h => Or.inr ⟨rfl, hH, by omega⟩, fun h => by rcases h with h | ⟨_, _, hE6⟩ <;> omega⟩⟩
      · exact ⟨by omega, hE_ge5, ⟨fun h => by omega, fun h => by omega⟩⟩
