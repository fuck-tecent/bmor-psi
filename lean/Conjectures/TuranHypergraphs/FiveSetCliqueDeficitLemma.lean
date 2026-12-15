import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

private lemma card_insert_inter_eq {N : ℕ} (e : Finset (Fin N)) (he : e.card = 3) :
    (((Finset.univ : Finset (Fin N)).powersetCard 4).filter (fun S => e ⊆ S)).card = N - 3 := by
  classical
  have hbij : ((Finset.univ : Finset (Fin N)).powersetCard 4).filter (fun S => e ⊆ S) =
      (Finset.univ \ e).image (fun k => insert k e) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ]
    constructor
    · rintro ⟨hS4, heS⟩
      have hsd : (S \ e).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr heS, hS4, he]
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hsd
      have hkm : k ∈ S \ e := by rw [hk]; exact Finset.mem_singleton_self k
      rw [Finset.mem_sdiff] at hkm
      refine ⟨k, hkm.2, ?_⟩
      have hu : (S \ e) ∪ e = S := Finset.sdiff_union_of_subset heS
      rw [hk, Finset.singleton_union] at hu
      exact hu
    · rintro ⟨k, hke, rfl⟩
      refine ⟨?_, Finset.subset_insert k e⟩
      rw [Finset.card_insert_of_notMem hke, he]
  rw [hbij, Finset.card_image_of_injOn]
  · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ e),
      Finset.card_univ, Fintype.card_fin, he]
  · intro k1 hk1 k2 hk2 heq
    dsimp only at heq
    have hk1' : k1 ∉ e := (Finset.mem_sdiff.mp hk1).2
    have hmem : k1 ∈ insert k2 e := by rw [← heq]; exact Finset.mem_insert_self k1 e
    rcases Finset.mem_insert.mp hmem with rfl | h
    · rfl
    · exact absurd h hk1'

private lemma edge_quad_incidence {N : ℕ} (F : Finset (Finset (Fin N)))
    (hF : ∀ e ∈ F, e.card = 3) :
    ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard 4, (S.powersetCard 3 ∩ F).card =
      (N - 3) * F.card := by
  classical
  let Quads : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard 4
  have h1 : ∀ S ∈ Quads,
      (S.powersetCard 3 ∩ F).card = ∑ e ∈ F, if e ⊆ S then 1 else 0 := by
    intro S _
    have heq : S.powersetCard 3 ∩ F = F.filter (fun e => e ⊆ S) := by
      ext e
      simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.mem_filter]
      constructor
      · rintro ⟨⟨heS, _⟩, heF⟩
        exact ⟨heF, heS⟩
      · rintro ⟨heF, heS⟩
        exact ⟨⟨heS, hF e heF⟩, heF⟩
    rw [heq, Finset.card_eq_sum_ones, Finset.sum_filter]
  calc
    ∑ S ∈ Quads, (S.powersetCard 3 ∩ F).card
      = ∑ S ∈ Quads, ∑ e ∈ F, if e ⊆ S then 1 else 0 := Finset.sum_congr rfl h1
    _ = ∑ e ∈ F, ∑ S ∈ Quads, if e ⊆ S then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ F, (Quads.filter (fun S => e ⊆ S)).card := by
        refine Finset.sum_congr rfl ?_
        intro e _
        rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
    _ = ∑ _e ∈ F, (N - 3) := by
        refine Finset.sum_congr rfl ?_
        intro e he
        exact card_insert_inter_eq e (hF e he)
    _ = (N - 3) * F.card := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]

private lemma quad_weight_split {N : ℕ} (F : Finset (Finset (Fin N))) (w : ℕ → ℕ) :
    let Quads := (Finset.univ : Finset (Fin N)).powersetCard 4
    let cnt := fun k : ℕ => (Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = k)).card
    ∑ S ∈ Quads, w (S.powersetCard 3 ∩ F).card =
      w 0 * cnt 0 + w 1 * cnt 1 + w 2 * cnt 2 + w 3 * cnt 3 + w 4 * cnt 4 := by
  classical
  intro Quads cnt
  have hle : ∀ S ∈ Quads, (S.powersetCard 3 ∩ F).card ≤ 4 := by
    intro S hS
    have hS4 : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
    calc (S.powersetCard 3 ∩ F).card
        ≤ (S.powersetCard 3).card := Finset.card_le_card Finset.inter_subset_left
      _ = 4 := by rw [Finset.card_powersetCard, hS4]; rfl
  have hfiber : ∑ S ∈ Quads, w (S.powersetCard 3 ∩ F).card =
      ∑ k ∈ Finset.range 5, ∑ S ∈ Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = k),
        w (S.powersetCard 3 ∩ F).card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S => (S.powersetCard 3 ∩ F).card) (t := Finset.range 5)]
    intro S hS
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle S hS))
  rw [hfiber]
  have hterm : ∀ k ∈ Finset.range 5,
      ∑ S ∈ Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = k),
        w (S.powersetCard 3 ∩ F).card = w k * cnt k := by
    intro k _
    have hcongr : ∑ S ∈ Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = k),
        w (S.powersetCard 3 ∩ F).card =
      ∑ _S ∈ Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = k), w k := by
      refine Finset.sum_congr rfl ?_
      intro S hS
      rw [(Finset.mem_filter.mp hS).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

private lemma pair_codegree_double_count {N : ℕ} (F : Finset (Finset (Fin N)))
    (hF : ∀ e ∈ F, e.card = 3) :
    let Pairs : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard 2
    let Quads : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard 4
    let d : Finset (Fin N) → ℕ := fun p =>
      ((Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∈ F)).card
    ∑ p ∈ Pairs, (d p).choose 2 =
      ∑ S ∈ Quads, ((S.powersetCard 3 ∩ F).card).choose 2 := by
  classical
  intro Pairs Quads d
  let E2 : Finset (Finset (Finset (Fin N))) :=
    (F.powersetCard 2).filter (fun P => (P.biUnion id).card = 4)
  have hmem_pair : ∀ P ∈ F.powersetCard 2,
      ∃ e1 e2, e1 ≠ e2 ∧ e1 ∈ F ∧ e2 ∈ F ∧ P = {e1, e2} := by
    intro P hP
    rw [Finset.mem_powersetCard] at hP
    obtain ⟨e1, e2, hne, rfl⟩ := Finset.card_eq_two.mp hP.2
    exact ⟨e1, e2, hne, hP.1 (by simp), hP.1 (by simp), rfl⟩
  have hleft : E2.card = ∑ p ∈ Pairs, (d p).choose 2 := by
    have hmap : ∀ P ∈ E2,
        ∃ p ∈ Pairs, ∃ e1 e2, P = {e1, e2} ∧ e1 ∩ e2 = p := by
      intro P hP
      rw [Finset.mem_filter] at hP
      obtain ⟨e1, e2, hne, he1, he2, rfl⟩ := hmem_pair P hP.1
      have hu : ({e1, e2} : Finset (Finset (Fin N))).biUnion id = e1 ∪ e2 := by
        ext x; simp
      have hcard4 : (e1 ∪ e2).card = 4 := by rw [← hu]; exact hP.2
      have hinter : (e1 ∩ e2).card = 2 := by
        have := Finset.card_union_add_card_inter e1 e2
        rw [hF e1 he1, hF e2 he2, hcard4] at this
        omega
      refine ⟨e1 ∩ e2, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hinter⟩, e1, e2, rfl, rfl⟩
    let interOf : Finset (Finset (Fin N)) → Finset (Fin N) := fun P =>
      (Finset.univ : Finset (Fin N)).filter (fun x => ∀ e ∈ P, x ∈ e)
    have hinterOf_pair : ∀ e1 e2 : Finset (Fin N), interOf {e1, e2} = e1 ∩ e2 := by
      intro e1 e2
      ext x
      simp [interOf]
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := interOf) (t := Pairs)]
    · refine Finset.sum_congr rfl ?_
      intro p hp
      have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
      let Kp : Finset (Fin N) := (Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∈ F)
      have hbij : E2.filter (fun P => interOf P = p) =
          (Kp.powersetCard 2).image (fun T => T.image (fun k => insert k p)) := by
        ext P
        simp only [E2, Finset.mem_filter, Finset.mem_image, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨⟨hPF_sub, hP2⟩, _⟩, hI⟩
          obtain ⟨e1, e2, hne, he1, he2, rfl⟩ := hmem_pair P (Finset.mem_powersetCard.mpr ⟨hPF_sub, hP2⟩)
          rw [hinterOf_pair] at hI
          have hpe1 : p ⊆ e1 := hI ▸ Finset.inter_subset_left
          have hpe2 : p ⊆ e2 := hI ▸ Finset.inter_subset_right
          have hs1 : (e1 \ p).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpe1, hF e1 he1, hp2]
          have hs2 : (e2 \ p).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpe2, hF e2 he2, hp2]
          obtain ⟨k1, hk1⟩ := Finset.card_eq_one.mp hs1
          obtain ⟨k2, hk2⟩ := Finset.card_eq_one.mp hs2
          have hk1m : k1 ∈ e1 \ p := by rw [hk1]; exact Finset.mem_singleton_self k1
          have hk2m : k2 ∈ e2 \ p := by rw [hk2]; exact Finset.mem_singleton_self k2
          have he1_eq : insert k1 p = e1 := by
            have := Finset.sdiff_union_of_subset hpe1
            rw [hk1, Finset.singleton_union] at this
            exact this
          have he2_eq : insert k2 p = e2 := by
            have := Finset.sdiff_union_of_subset hpe2
            rw [hk2, Finset.singleton_union] at this
            exact this
          have hk12 : k1 ≠ k2 := fun h => hne (by rw [← he1_eq, ← he2_eq, h])
          refine ⟨{k1, k2}, ⟨?_, Finset.card_pair hk12⟩, ?_⟩
          · intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hk1m).2, he1_eq ▸ he1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hk2m).2, he2_eq ▸ he2⟩
          · ext e
            simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨k, rfl | rfl, rfl⟩
              · exact Or.inl he1_eq
              · exact Or.inr he2_eq
            · rintro (rfl | rfl)
              · exact ⟨k1, Or.inl rfl, he1_eq⟩
              · exact ⟨k2, Or.inr rfl, he2_eq⟩
        · rintro ⟨T, ⟨hTK, hT2⟩, rfl⟩
          obtain ⟨k1, k2, hk12, rfl⟩ := Finset.card_eq_two.mp hT2
          have hk1 := Finset.mem_filter.mp (hTK (Finset.mem_insert_self k1 {k2}))
          have hk2 := Finset.mem_filter.mp (hTK (Finset.mem_insert_of_mem (Finset.mem_singleton_self k2)))
          have himg : ({k1, k2} : Finset (Fin N)).image (fun k => insert k p) = {insert k1 p, insert k2 p} := by
            ext e; simp
          rw [himg]
          have hne_e : insert k1 p ≠ insert k2 p := by
            intro heq
            have hmem : k1 ∈ insert k2 p := by rw [← heq]; exact Finset.mem_insert_self k1 p
            rcases Finset.mem_insert.mp hmem with rfl | h
            · exact hk12 rfl
            · exact hk1.2.1 h
          have hinter_eq : insert k1 p ∩ insert k2 p = p := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | h1, h2 | h2⟩
              · exact absurd h2 hk12
              · exact h2
              · exact h1
              · exact h1
            · intro hx; exact ⟨Or.inr hx, Or.inr hx⟩
          have hunion_eq : ({insert k1 p, insert k2 p} : Finset (Finset (Fin N))).biUnion id =
              insert k1 (insert k2 p) := by
            ext x; simp [or_left_comm]
          refine ⟨⟨⟨?_, Finset.card_pair hne_e⟩, ?_⟩, ?_⟩
          · intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact hk1.2.2
            · exact hk2.2.2
          · rw [hunion_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hk2.2.1, hp2]
            simp [hk12, hk1.2.1]
          · rw [hinterOf_pair, hinter_eq]
      rw [← Finset.card_eq_sum_ones, hbij, Finset.card_image_of_injOn]
      · rw [Finset.card_powersetCard]
      · intro T1 hT1 T2 hT2 heq
        dsimp only at heq
        have hT1s : T1 ⊆ Kp := (Finset.mem_powersetCard.mp hT1).1
        have hT2s : T2 ⊆ Kp := (Finset.mem_powersetCard.mp hT2).1
        ext k
        constructor
        · intro hk
          have hmem : insert k p ∈ T2.image (fun j => insert j p) := by
            rw [← heq]; exact Finset.mem_image_of_mem (fun j => insert j p) hk
          obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem
          have hkp : k ∉ p := (Finset.mem_filter.mp (hT1s hk)).2.1
          have hkmem : k ∈ insert j p := by rw [hjeq]; exact Finset.mem_insert_self k p
          rcases Finset.mem_insert.mp hkmem with rfl | h
          · exact hj
          · exact absurd h hkp
        · intro hk
          have hmem : insert k p ∈ T1.image (fun j => insert j p) := by
            rw [heq]; exact Finset.mem_image_of_mem (fun j => insert j p) hk
          obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmem
          have hkp : k ∉ p := (Finset.mem_filter.mp (hT2s hk)).2.1
          have hkmem : k ∈ insert j p := by rw [hjeq]; exact Finset.mem_insert_self k p
          rcases Finset.mem_insert.mp hkmem with rfl | h
          · exact hj
          · exact absurd h hkp
    · intro P hP
      obtain ⟨p, hp, e1, e2, rfl, hI⟩ := hmap P hP
      rwa [hinterOf_pair, hI]
  have hright : E2.card = ∑ S ∈ Quads, ((S.powersetCard 3 ∩ F).card).choose 2 := by
    let unionOf : Finset (Finset (Fin N)) → Finset (Fin N) := fun P => P.biUnion id
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := unionOf) (t := Quads)]
    · refine Finset.sum_congr rfl ?_
      intro S hS
      have hS4 : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
      have hfib : E2.filter (fun P => unionOf P = S) = (S.powersetCard 3 ∩ F).powersetCard 2 := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_powersetCard, E2, unionOf]
        constructor
        · rintro ⟨⟨⟨hPF, hP2⟩, _⟩, hUS⟩
          refine ⟨?_, hP2⟩
          intro e heP
          rw [Finset.mem_inter, Finset.mem_powersetCard]
          refine ⟨⟨?_, hF e (hPF heP)⟩, hPF heP⟩
          rw [← hUS]
          intro x hx
          exact Finset.mem_biUnion.mpr ⟨e, heP, hx⟩
        · rintro ⟨hPS, hP2⟩
          obtain ⟨e1, e2, hne, rfl⟩ := Finset.card_eq_two.mp hP2
          have he1m := Finset.mem_inter.mp (hPS (Finset.mem_insert_self e1 {e2}))
          have he2m := Finset.mem_inter.mp (hPS (Finset.mem_insert_of_mem (Finset.mem_singleton_self e2)))
          have he1S : e1 ⊆ S := (Finset.mem_powersetCard.mp he1m.1).1
          have he2S : e2 ⊆ S := (Finset.mem_powersetCard.mp he2m.1).1
          have he13 : e1.card = 3 := (Finset.mem_powersetCard.mp he1m.1).2
          have he23 : e2.card = 3 := (Finset.mem_powersetCard.mp he2m.1).2
          have hunion_sub : e1 ∪ e2 ⊆ S := Finset.union_subset he1S he2S
          have hlt : e1.card < (e1 ∪ e2).card := by
            have hne_sub : ¬ e2 ⊆ e1 := fun h => hne (Finset.eq_of_subset_of_card_le h (by omega)).symm
            obtain ⟨x, hx2, hx1⟩ := Finset.not_subset.mp hne_sub
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.subset_union_left, fun h => hx1 (h ▸ Finset.mem_union_right e1 hx2)⟩)
          have hu_card : (e1 ∪ e2).card = 4 := by
            have hle := Finset.card_le_card hunion_sub
            omega
          have hu_eq : e1 ∪ e2 = S := Finset.eq_of_subset_of_card_le hunion_sub (by omega)
          have hbi : ({e1, e2} : Finset (Finset (Fin N))).biUnion id = S := by
            rw [← hu_eq]; ext x; simp
          refine ⟨⟨⟨?_, Finset.card_pair hne⟩, by rw [hbi, hS4]⟩, hbi⟩
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact he1m.2
          · exact he2m.2
      rw [← Finset.card_eq_sum_ones, hfib, Finset.card_powersetCard]
    · intro P hP
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hP).2⟩
  exact hleft.symm.trans hright

theorem Conjectures.TuranHypergraphs.FiveSetCliqueDeficitLemma : (by
  classical
  exact
    (∀ H : Finset (Finset (Fin 5)),
      (∀ e ∈ H, e.card = 3) →
      (¬ (Finset.univ : Finset (Fin 5)).powersetCard 3 ⊆ H) →
      let Quads : Finset (Finset (Fin 5)) := (Finset.univ : Finset (Fin 5)).powersetCard 4
      let t1 : ℕ := (Quads.filter (fun S => (S.powersetCard 3 ∩ H).card = 1)).card
      let t2 : ℕ := (Quads.filter (fun S => (S.powersetCard 3 ∩ H).card = 2)).card
      let t4 : ℕ := (Quads.filter (fun S => (S.powersetCard 3 ∩ H).card = 4)).card
      t4 ≤ 3 ∧ H.card + t4.choose 2 ≤ 6 + 2 * t4 + t1 + t2) ∧
    (∀ (N : ℕ) (F : Finset (Finset (Fin N))),
      (∀ e ∈ F, e.card = 3) →
      let Pairs : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard 2
      let Quads : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard 4
      let d : Finset (Fin N) → ℕ := fun p =>
        ((Finset.univ : Finset (Fin N)).filter (fun k => k ∉ p ∧ insert k p ∈ F)).card
      let t1 : ℕ := (Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = 1)).card
      let t2 : ℕ := (Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = 2)).card
      let k4 : ℕ := (Quads.filter (fun S => S.powersetCard 3 ⊆ F)).card
      t1 + t2 + (∑ p ∈ Pairs, (d p).choose 2) = (N - 3) * F.card + 2 * k4)) := by
  classical
  refine ⟨?_, ?_⟩
  · intro H hH hnotFull Quads t1 t2 t4
    have hH_sub : H ⊆ (Finset.univ : Finset (Fin 5)).powersetCard 3 := by
      intro e he
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hH e he⟩
    obtain ⟨e0, he0_pc, he0_notH⟩ := Finset.not_subset.mp hnotFull
    have he0_3 : e0.card = 3 := (Finset.mem_powersetCard.mp he0_pc).2
    have hH_le9 : H.card ≤ 9 := by
      have hlt : H.card < ((Finset.univ : Finset (Fin 5)).powersetCard 3).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hH_sub, fun heq => he0_notH (heq ▸ he0_pc)⟩)
      have h10 : ((Finset.univ : Finset (Fin 5)).powersetCard 3).card = 10 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rfl
      omega
    have hQ5 : Quads.card = 5 := by
      dsimp only [Quads]
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rfl
    have ht4_le3 : t4 ≤ 3 := by
      let Miss : Finset (Finset (Fin 5)) := Quads.filter (fun S => e0 ⊆ S)
      have hMiss_card : Miss.card = 2 := card_insert_inter_eq e0 he0_3
      have hdisj : Disjoint (Quads.filter (fun S => (S.powersetCard 3 ∩ H).card = 4)) Miss := by
        rw [Finset.disjoint_left]
        intro S hS4 hSM
        have hS_card : S.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS4).1).2
        have hS_pc4 : (S.powersetCard 3).card = 4 := by
          rw [Finset.card_powersetCard, hS_card]; rfl
        have hfull : S.powersetCard 3 ∩ H = S.powersetCard 3 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left
            (by rw [hS_pc4, (Finset.mem_filter.mp hS4).2])
        have he0_in : e0 ∈ S.powersetCard 3 :=
          Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hSM).2, he0_3⟩
        rw [← hfull] at he0_in
        exact he0_notH (Finset.mem_inter.mp he0_in).2
      have hsub_u : (Quads.filter (fun S => (S.powersetCard 3 ∩ H).card = 4)) ∪ Miss ⊆ Quads :=
        Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hle := Finset.card_le_card hsub_u
      rw [Finset.card_union_of_disjoint hdisj, hMiss_card, hQ5] at hle
      dsimp only [t4]
      omega
    have hsum1 := quad_weight_split H (fun _ => 1)
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, one_mul] at hsum1
    have hsum_id := quad_weight_split H id
    have hinc := edge_quad_incidence H hH
    dsimp only [id] at hsum_id
    simp only [zero_mul, one_mul, zero_add] at hsum_id
    have hcnt : ∀ (c0 c3 : ℕ),
        c0 + t1 + t2 + c3 + t4 = 5 →
        t1 + 2 * t2 + 3 * c3 + 4 * t4 = 2 * H.card →
        H.card + t4.choose 2 ≤ 6 + 2 * t4 + t1 + t2 := by
      intro c0 c3 h1 h2
      rcases (show t4 = 0 ∨ t4 = 1 ∨ t4 = 2 ∨ t4 = 3 by omega) with ht | ht | ht | ht
      · rw [ht] at h1 h2 ⊢; change H.card + 0 ≤ 6 + 2 * 0 + t1 + t2; omega
      · rw [ht] at h1 h2 ⊢; change H.card + 0 ≤ 6 + 2 * 1 + t1 + t2; omega
      · rw [ht] at h1 h2 ⊢; change H.card + 1 ≤ 6 + 2 * 2 + t1 + t2; omega
      · rw [ht] at h1 h2 ⊢; change H.card + 3 ≤ 6 + 2 * 3 + t1 + t2; omega
    refine ⟨ht4_le3, ?_⟩
    apply hcnt
      ((Quads.filter (fun S => (S.powersetCard 3 ∩ H).card = 0)).card)
      ((Quads.filter (fun S => (S.powersetCard 3 ∩ H).card = 3)).card)
    · dsimp only [Quads, t1, t2, t4] at hsum1 hQ5 ⊢
      exact hsum1.symm.trans hQ5
    · dsimp only [Quads, t1, t2, t4] at hsum_id hinc ⊢
      rw [← hsum_id, hinc]
  · intro N F hF Pairs Quads d t1 t2 k4
    have hk4_eq : k4 = (Quads.filter (fun S => (S.powersetCard 3 ∩ F).card = 4)).card := by
      dsimp only [k4]
      congr 1
      ext S
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hSQ, hsub⟩
        have hS4 : S.card = 4 := (Finset.mem_powersetCard.mp hSQ).2
        refine ⟨hSQ, ?_⟩
        rw [Finset.inter_eq_left.mpr hsub, Finset.card_powersetCard, hS4]
        rfl
      · rintro ⟨hSQ, hc4⟩
        have hS4 : S.card = 4 := (Finset.mem_powersetCard.mp hSQ).2
        have hpc4 : (S.powersetCard 3).card = 4 := by
          rw [Finset.card_powersetCard, hS4]; rfl
        have heq : S.powersetCard 3 ∩ F = S.powersetCard 3 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        exact ⟨hSQ, Finset.inter_eq_left.mp heq⟩
    have hinc := edge_quad_incidence F hF
    have hsum_id := quad_weight_split F id
    dsimp only [id] at hsum_id
    simp only [zero_mul, one_mul, zero_add] at hsum_id
    have hpair := pair_codegree_double_count F hF
    have hsum_c2 := quad_weight_split F (fun k => k.choose 2)
    have hch : (0 : ℕ).choose 2 = 0 ∧ (1 : ℕ).choose 2 = 0 ∧ (2 : ℕ).choose 2 = 1 ∧
        (3 : ℕ).choose 2 = 3 ∧ (4 : ℕ).choose 2 = 6 := by decide
    rw [hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2] at hsum_c2
    simp only [zero_mul, one_mul, zero_add] at hsum_c2
    dsimp only [Pairs, Quads, d, t1, t2] at hpair hinc hsum_id hsum_c2 hk4_eq ⊢
    omega
