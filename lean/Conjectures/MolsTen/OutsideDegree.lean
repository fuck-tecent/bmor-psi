import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk

theorem Conjectures.MolsTen.OutsideDegree : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  let Neighbour : Base → Grid → Grid → Prop := fun F x y => x ≠ y ∧ ∃ i, F i x = F i y
  exact (∀ F E, Four F → Packing F E → ∀ x ∈ Rest E, ((Rest E).filter (fun y => Neighbour F x y)).card + 4*E.card = 36)) := by
  classical
  dsimp only
  intro F E hFour hPack x hxRest
  rcases hPack with ⟨hPair, hTrans⟩
  have fib_card : ∀ k : Fin 4, ∀ a : Fin 10, (Finset.univ.filter (fun y : Fin 10 × Fin 10 => F k y = a)).card = 10 := by
    intro k a
    let l : Fin 4 := if k = 0 then 1 else 0
    have hlk : k ≠ l := by fin_cases k <;> decide
    let e := Equiv.ofBijective (fun y : Fin 10 × Fin 10 => (F k y, F l y)) (hFour k l hlk)
    have hcard : (Finset.univ.filter (fun y : Fin 10 × Fin 10 => F k y = a)).card = (Finset.univ : Finset (Fin 10)).card := by
      refine Finset.card_bij (fun y _ => F l y) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro y1 hy1 y2 hy2 hfl
        have hy1k : F k y1 = a := (Finset.mem_filter.mp hy1).2
        have hy2k : F k y2 = a := (Finset.mem_filter.mp hy2).2
        exact (hFour k l hlk).injective (Prod.ext (hy1k.trans hy2k.symm) hfl)
      · intro b _
        refine ⟨e.symm (a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst (e.apply_symm_apply (a, b))⟩, congrArg Prod.snd (e.apply_symm_apply (a, b))⟩
    simpa [Fintype.card_fin] using hcard
  let B : Fin 4 → Finset (Fin 10 × Fin 10) := fun k => Finset.univ.filter (fun y => x ≠ y ∧ F k x = F k y)
  have hB_card : ∀ k : Fin 4, (B k).card = 9 := by
    intro k
    have hins : insert x (B k) = Finset.univ.filter (fun y : Fin 10 × Fin 10 => F k y = F k x) := by
      ext y
      simp only [B, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨_, h⟩)
        · rfl
        · exact h.symm
      · intro h
        by_cases hxy : x = y
        · exact Or.inl hxy.symm
        · exact Or.inr ⟨hxy, h.symm⟩
    have hxB : x ∉ B k := by simp [B]
    have h10 := fib_card k (F k x)
    rw [← hins] at h10
    have hc : (insert x (B k)).card = (B k).card + 1 := by simp [hxB]
    omega
  have hB_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro y hyi hyj
    have hyi2 := (Finset.mem_filter.mp hyi).2
    have hyj2 := (Finset.mem_filter.mp hyj).2
    have heq : y = x := (hFour i j hij).injective (Prod.ext hyi2.2.symm hyj2.2.symm)
    exact hyi2.1 heq.symm
  have hall_eq : Finset.univ.filter (fun y => x ≠ y ∧ ∃ k : Fin 4, F k x = F k y) = Finset.univ.biUnion B := by
    ext y
    simp only [B, Finset.mem_filter, Finset.mem_univ, Finset.mem_biUnion, true_and]
    exact ⟨fun ⟨hne, k, hk⟩ => ⟨k, hne, hk⟩, fun ⟨k, hne, hk⟩ => ⟨hne, k, hk⟩⟩
  have hall_card : (Finset.univ.filter (fun y => x ≠ y ∧ ∃ k : Fin 4, F k x = F k y)).card = 36 := by
    rw [hall_eq, Finset.card_biUnion (fun i _ j _ hij => hB_disj i j hij)]
    calc ∑ k : Fin 4, (B k).card = ∑ _ : Fin 4, 9 := Finset.sum_congr rfl (fun k _ => hB_card k)
      _ = 36 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
  have hx_not_mem : ∀ T ∈ E, x ∉ T := by
    intro T hTE hxT
    exact (Finset.mem_sdiff.mp hxRest).2 (Finset.mem_biUnion.mpr ⟨T, hTE, hxT⟩)
  have hT_card : ∀ T ∈ E, (T.filter (fun y => x ≠ y ∧ ∃ k : Fin 4, F k x = F k y)).card = 4 := by
    intro T hTE
    have hT_eq : T.filter (fun y => x ≠ y ∧ ∃ k : Fin 4, F k x = F k y) = Finset.univ.biUnion (fun k => T ∩ B k) := by
      ext y
      simp only [B, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
      exact ⟨fun ⟨hyT, hne, k, hk⟩ => ⟨k, hyT, hne, hk⟩, fun ⟨k, hyT, hne, hk⟩ => ⟨hyT, hne, k, hk⟩⟩
    have hTB_card : ∀ k : Fin 4, (T ∩ B k).card = 1 := by
      intro k
      obtain ⟨hT10, hTk10⟩ := hTrans T hTE k
      have hInj : Set.InjOn (F k) T := Finset.card_image_iff.mp (hTk10.trans hT10.symm)
      have himg_univ : T.image (F k) = Finset.univ := Finset.eq_univ_of_card _ (by rw [hTk10, Fintype.card_fin])
      obtain ⟨y0, hy0T, hy0k⟩ := Finset.mem_image.mp (himg_univ ▸ Finset.mem_univ (F k x))
      have hsub : T ∩ B k = {y0} := by
        ext y
        simp only [B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
        constructor
        · rintro ⟨hyT, _, hyk⟩
          exact hInj hyT hy0T (hyk.symm.trans hy0k.symm)
        · rintro rfl
          exact ⟨hy0T, fun h => hx_not_mem T hTE (h ▸ hy0T), hy0k.symm⟩
      rw [hsub, Finset.card_singleton]
    rw [hT_eq, Finset.card_biUnion (fun i _ j _ hij => (hB_disj i j hij).mono Finset.inter_subset_right Finset.inter_subset_right)]
    calc ∑ k : Fin 4, (T ∩ B k).card = ∑ _ : Fin 4, 1 := Finset.sum_congr rfl (fun k _ => hTB_card k)
      _ = 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
  let P : Fin 10 × Fin 10 → Prop := fun y => x ≠ y ∧ ∃ k : Fin 4, F k x = F k y
  have hpart : Finset.univ.filter P = ((Finset.univ \ E.biUnion id).filter P) ∪ E.biUnion (fun T => T.filter P) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion, id_eq, true_and]
    by_cases h : ∃ T ∈ E, y ∈ T
    · rcases h with ⟨T, hTE, hyT⟩
      exact ⟨fun hP => Or.inr ⟨T, hTE, hyT, hP⟩, fun hr => hr.elim (fun ⟨hn, _⟩ => absurd ⟨T, hTE, hyT⟩ hn) (fun ⟨_, _, _, hP⟩ => hP)⟩
    · exact ⟨fun hP => Or.inl ⟨h, hP⟩, fun hr => hr.elim (fun ⟨_, hP⟩ => hP) (fun ⟨T, hTE, hyT, _⟩ => absurd ⟨T, hTE, hyT⟩ h)⟩
  have hdisj_top : Disjoint ((Finset.univ \ E.biUnion id).filter P) (E.biUnion (fun T => T.filter P)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hn := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy1).1).2
    obtain ⟨T, hTE, hyT⟩ := Finset.mem_biUnion.mp hy2
    exact hn (Finset.mem_biUnion.mpr ⟨T, hTE, (Finset.mem_filter.mp hyT).1⟩)
  have hdisj_E : ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint (T.filter P) (U.filter P) := fun T hT U hU hne =>
    (hPair T hT U hU hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum := hall_card.symm
  rw [hpart, Finset.card_union_of_disjoint hdisj_top, Finset.card_biUnion hdisj_E] at hsum
  have hE_eq : ∑ T ∈ E, (T.filter P).card = 4 * E.card := by
    calc ∑ T ∈ E, (T.filter P).card = ∑ _ ∈ E, 4 := Finset.sum_congr rfl (fun T hT => hT_card T hT)
      _ = 4 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hE_eq] at hsum
  exact hsum.symm
