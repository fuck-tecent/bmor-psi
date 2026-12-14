import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk

theorem Conjectures.MolsTen.ResidualMatchings : (by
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
  exact (∀ F E, Four F → Packing F E → E.card = 8 → ∀ i, ∃ p : Equiv.Perm ↥(Rest E), (∀ x, p x ≠ x ∧ p (p x) = x) ∧ ∀ x y : ↥(Rest E), (F i x = F i y ↔ x = y ∨ p x = y))) := by
  classical
  dsimp only
  intro F E hFour ⟨hPair, hTrans⟩ hE8 i
  have fib_card : ∀ a : Fin 10, (Finset.univ.filter (fun z : Fin 10 × Fin 10 => F i z = a)).card = 10 := by
    intro a
    let l : Fin 4 := if i = 0 then 1 else 0
    have hil : i ≠ l := by fin_cases i <;> decide
    let e := Equiv.ofBijective (fun z : Fin 10 × Fin 10 => (F i z, F l z)) (hFour i l hil)
    have hcard : (Finset.univ.filter (fun z : Fin 10 × Fin 10 => F i z = a)).card = (Finset.univ : Finset (Fin 10)).card := by
      refine Finset.card_bij (fun z _ => F l z) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro z1 hz1 z2 hz2 hfl
        exact (hFour i l hil).injective (Prod.ext ((Finset.mem_filter.mp hz1).2.trans (Finset.mem_filter.mp hz2).2.symm) hfl)
      · intro b _
        exact ⟨e.symm (a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst (e.apply_symm_apply (a, b))⟩, congrArg Prod.snd (e.apply_symm_apply (a, b))⟩
    simpa [Fintype.card_fin] using hcard
  have res_mult : ∀ a : Fin 10, ((Finset.univ \ E.biUnion id).filter (fun z => F i z = a)).card = 2 := by
    intro a
    have hT1 : ∀ T ∈ E, (T.filter (fun z => F i z = a)).card = 1 := by
      intro T hTE
      obtain ⟨hT10, hTi10⟩ := hTrans T hTE i
      have hInj : Set.InjOn (F i) T := Finset.card_image_iff.mp (hTi10.trans hT10.symm)
      have himg : T.image (F i) = Finset.univ := Finset.eq_univ_of_card _ (by rw [hTi10, Fintype.card_fin])
      obtain ⟨z0, hz0T, hz0k⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ a)
      have hsub : T.filter (fun z => F i z = a) = {z0} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hzT, hza⟩ => hInj hzT hz0T (hza.trans hz0k.symm), fun h => h ▸ ⟨hz0T, hz0k⟩⟩
      rw [hsub, Finset.card_singleton]
    let P : Fin 10 × Fin 10 → Prop := fun z => F i z = a
    have hpart : Finset.univ.filter P = ((Finset.univ \ E.biUnion id).filter P) ∪ E.biUnion (fun T => T.filter P) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion, id_eq, true_and]
      by_cases h : ∃ T ∈ E, z ∈ T
      · rcases h with ⟨T, hTE, hzT⟩
        exact ⟨fun hP => Or.inr ⟨T, hTE, hzT, hP⟩, fun hr => hr.elim (fun ⟨hn, _⟩ => absurd ⟨T, hTE, hzT⟩ hn) (fun ⟨_, _, _, hP⟩ => hP)⟩
      · exact ⟨fun hP => Or.inl ⟨h, hP⟩, fun hr => hr.elim (fun ⟨_, hP⟩ => hP) (fun ⟨T, hTE, hzT, _⟩ => absurd ⟨T, hTE, hzT⟩ h)⟩
    have hdisj_top : Disjoint ((Finset.univ \ E.biUnion id).filter P) (E.biUnion (fun T => T.filter P)) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      obtain ⟨T, hTE, hzT⟩ := Finset.mem_biUnion.mp h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_biUnion.mpr ⟨T, hTE, (Finset.mem_filter.mp hzT).1⟩)
    have hdisj_E : ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint (T.filter P) (U.filter P) := fun T hT U hU hne =>
      (hPair T hT U hU hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum := (fib_card a).symm
    rw [hpart, Finset.card_union_of_disjoint hdisj_top, Finset.card_biUnion hdisj_E] at hsum
    have hEsum : ∑ T ∈ E, (T.filter P).card = 8 := by
      calc ∑ T ∈ E, (T.filter P).card = ∑ _ ∈ E, 1 := Finset.sum_congr rfl (fun T hT => hT1 T hT)
        _ = E.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ = 8 := hE8
    rw [hEsum] at hsum
    change ((Finset.univ \ E.biUnion id).filter P).card = 2
    omega
  have partner_spec : ∀ x : ↥(Finset.univ \ E.biUnion id), ∃ y : ↥(Finset.univ \ E.biUnion id),
      y ≠ x ∧ F i y.1 = F i x.1 ∧ ∀ z : ↥(Finset.univ \ E.biUnion id), F i z.1 = F i x.1 → z = x ∨ z = y := by
    intro x
    let S := (Finset.univ \ E.biUnion id).filter (fun z => F i z = F i x.1)
    have hS2 : S.card = 2 := res_mult (F i x.1)
    have hxS : x.1 ∈ S := Finset.mem_filter.mpr ⟨x.2, rfl⟩
    have her1 : (S.erase x.1).card = 1 := by rw [Finset.card_erase_of_mem hxS, hS2]
    obtain ⟨y0, hy0eq⟩ := Finset.card_eq_one.mp her1
    have hy0mem : y0 ∈ S.erase x.1 := hy0eq ▸ Finset.mem_singleton_self y0
    obtain ⟨hy0ne, hy0S⟩ := Finset.mem_erase.mp hy0mem
    obtain ⟨hy0R, hy0val⟩ := Finset.mem_filter.mp hy0S
    refine ⟨⟨y0, hy0R⟩, fun h => hy0ne (congrArg Subtype.val h), hy0val, ?_⟩
    intro z hzval
    by_cases hzx : z = x
    · exact Or.inl hzx
    · right; apply Subtype.ext
      have hz_er : z.1 ∈ S.erase x.1 := Finset.mem_erase.mpr ⟨fun h => hzx (Subtype.ext h), Finset.mem_filter.mpr ⟨z.2, hzval⟩⟩
      rw [hy0eq, Finset.mem_singleton] at hz_er
      exact hz_er
  let fn : ↥(Finset.univ \ E.biUnion id) → ↥(Finset.univ \ E.biUnion id) := fun x => Classical.choose (partner_spec x)
  have hfn_ne : ∀ x, fn x ≠ x := fun x => (Classical.choose_spec (partner_spec x)).1
  have hfn_val : ∀ x, F i (fn x).1 = F i x.1 := fun x => (Classical.choose_spec (partner_spec x)).2.1
  have hfn_all : ∀ x z, F i z.1 = F i x.1 → z = x ∨ z = fn x := fun x => (Classical.choose_spec (partner_spec x)).2.2
  have hfn_inv : Function.Involutive fn := by
    intro x
    rcases hfn_all (fn x) x (hfn_val x).symm with h | h
    · exact absurd h.symm (hfn_ne x)
    · exact h.symm
  let p : Equiv.Perm ↥(Finset.univ \ E.biUnion id) := ⟨fn, fn, hfn_inv, hfn_inv⟩
  refine ⟨p, fun x => ⟨hfn_ne x, hfn_inv x⟩, fun x y => ?_⟩
  constructor
  · intro h
    rcases hfn_all x y h.symm with h1 | h2
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm
  · rintro (rfl | rfl)
    · rfl
    · exact (hfn_val x).symm
