import Mathlib

noncomputable section
namespace T329
open Finset
-- The coordinate recovery is from my GridNetEquivalence proof, Sputnikl957.
-- The index split follows BoundReassembly, littlett0704, with a new block labelling.
abbrev Letter := Fin 10
abbrev Grid := Letter × Letter
abbrev Square := Letter → Letter → Letter
def joint (f g : Grid → Letter) : Prop := Function.Bijective (fun x => (f x, g x))
lemma symm {f g : Grid → Letter} (h : joint f g) : joint g f :=
  (Equiv.prodComm Letter Letter).bijective.comp h

lemma recover (P : Fin 5 → Grid → Letter) (h : ∀ i j, i ≠ j → joint (P i) (P j)) :
    ∃ L : Fin 3 → Square, (∀ i, (∀ r, Function.Bijective (L i r)) ∧
      (∀ c, Function.Bijective (fun r => L i r c))) ∧
      ∀ i j, i ≠ j → joint (fun x => L i x.1 x.2) (fun x => L j x.1 x.2) := by
  let E : Grid ≃ Grid := Equiv.ofBijective (fun x => (P 0 x, P 1 x)) (h 0 1 (by decide))
  let F := fun i : Fin 5 => P i ∘ E.symm
  have hF (i j : Fin 5) (hij : i ≠ j) : joint (F i) (F j) :=
    Function.Bijective.comp (h i j hij) E.symm.bijective
  have a (z : Grid) : F 0 z = z.1 := congrArg Prod.fst (E.apply_symm_apply z)
  have b (z : Grid) : F 1 z = z.2 := congrArg Prod.snd (E.apply_symm_apply z)
  refine ⟨fun i r c => F i.succ.succ (r,c), ?_, ?_⟩
  · intro i
    constructor
    · intro r
      apply Finite.injective_iff_bijective.mp
      intro c d hc
      have he := (hF 0 i.succ.succ (by fin_cases i <;> decide)).1
      exact congrArg Prod.snd (@he (r,c) (r,d)
        (Prod.ext ((a (r,c)).trans (a (r,d)).symm) hc))
    · intro c
      apply Finite.injective_iff_bijective.mp
      intro r s hr
      have he := (hF 1 i.succ.succ (by fin_cases i <;> decide)).1
      exact congrArg Prod.fst (@he (r,c) (s,c)
        (Prod.ext ((b (r,c)).trans (b (s,c)).symm) hr))
  · intro i j hij
    exact hF _ _ (by simpa using hij : i.succ.succ ≠ j.succ.succ)

lemma label {X : Type} [DecidableEq X] (C : Finset (Finset X))
    (hb : C.card ≤ 10) (hc : ∀ x, ∃ T ∈ C, x ∈ T)
    (hd : ∀ T ∈ C, ∀ S ∈ C, ∀ x ∈ T, x ∈ S → T = S) :
    ∃ g : X → Letter, (∀ x y, g x = g y → ∃ T ∈ C, x ∈ T ∧ y ∈ T) ∧
      ∀ U, (C.filter (fun T => ¬ Disjoint T U)).card = (U.image g).card := by
  classical
  obtain ⟨e⟩ : Nonempty (↥C ↪ Fin 10) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_coe,Fintype.card_fin]; exact hb)
  have h (x : X) : ∃ T : ↥C, x ∈ T.val := by
    obtain ⟨T,ht,hx⟩ := hc x
    exact ⟨⟨T,ht⟩,hx⟩
  choose B hB using h
  refine ⟨e ∘ B,?_,?_⟩
  · intro x y he
    refine ⟨(B x).val,(B x).property,hB x,?_⟩
    rw [show B x = B y from e.injective he]
    exact hB y
  · intro U
    have eq : C.filter (fun T => ¬ Disjoint T U) = (U.image B).image Subtype.val := by
      ext T
      constructor
      · intro ht
        obtain ⟨ht,hv⟩ := mem_filter.mp ht
        obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hv
        exact mem_image.mpr ⟨B x,mem_image_of_mem B hy,hd _ (B x).property T ht x (hB x) hx⟩
      · intro ht
        obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
        exact mem_filter.mpr ⟨(B x).property,not_disjoint_iff.mpr ⟨x,hB x,hx⟩⟩
    rw [eq,card_image_of_injective _ Subtype.val_injective,← image_image,
      card_image_of_injective _ e.injective]

lemma fill {X : Type} [Fintype X] [DecidableEq X] (E : Finset (Finset X))
    (he : E.card = 8) (hp : ∀ S ∈ E, ∀ T ∈ E, S ≠ T → Disjoint S T)
    (R W : Finset X) (hr : ∀ x, x ∈ R ↔ ¬ ∃ T ∈ E, x ∈ T) (hw : W ⊆ R) :
    let C := insert W (insert (R \ W) E)
    C.card ≤ 10 ∧ (∀ x, ∃ T ∈ C, x ∈ T) ∧
      ∀ T ∈ C, ∀ S ∈ C, ∀ x ∈ T, x ∈ S → T = S := by
  intro C
  refine ⟨?_,?_,?_⟩
  · have h := card_insert_le (R \ W) E
    exact (card_insert_le W _).trans (by omega)
  · intro x
    by_cases h : x ∈ R
    · by_cases w : x ∈ W
      · exact ⟨W,mem_insert_self _ _,w⟩
      exact ⟨R \ W,mem_insert_of_mem (mem_insert_self _ _),mem_sdiff.mpr ⟨h,w⟩⟩
    · have ht := not_not.mp (mt (hr x).mpr h)
      obtain ⟨T,ht,hx⟩ := ht
      exact ⟨T,mem_insert_of_mem (mem_insert_of_mem ht),hx⟩
  · intro T ht S hs x hx hy
    have out (h : x ∈ R) (A : Finset X) (ha : A ∈ C) (hx : x ∈ A) :
        A = if x ∈ W then W else R \ W := by
      rcases mem_insert.mp ha with rfl | ha
      · exact (ite_eq_left hx).symm
      rcases mem_insert.mp ha with rfl | ha
      · exact (ite_eq_right (mem_sdiff.mp hx).2).symm
      exact ((hr x).mp h ⟨A,ha,hx⟩).elim
    by_cases h : x ∈ R
    · exact (out h T ht hx).trans (out h S hs hy).symm
    have inside (A : Finset X) (ha : A ∈ C) (hz : x ∈ A) : A ∈ E := by
      rcases mem_insert.mp ha with rfl | ha
      · exact (h (hw hz)).elim
      rcases mem_insert.mp ha with rfl | ha
      · exact (h (mem_sdiff.mp hz).1).elim
      exact ha
    exact Classical.byContradiction fun ne => disjoint_left.mp (hp T (inside T ht hx) S (inside S hs hy) ne) hx hy

lemma bound : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Base : Type := Fin 4 → Grid → Letter
  let Square : Type := Letter → Letter → Letter
  let Latin : Square → Prop := fun A => (∀ r, Function.Bijective (A r)) ∧ (∀ c, Function.Bijective (fun r => A r c))
  let Ortho : Square → Square → Prop := fun A B => Function.Bijective (fun x : Grid => (A x.1 x.2, B x.1 x.2))
  let Triple : Prop := ∃ L : Fin 3 → Square, (∀ i, Latin (L i)) ∧ ∀ i j, i ≠ j → Ortho (L i) (L j)
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  let Cols : Base → Line → Line → Prop := fun F R W => W ⊆ R ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∃ i, F i x = F i y) → ((x ∈ W) ↔ (y ∉ W))
  let Filled : Pool → Line → Pool := fun E W => insert W (insert (Rest E \ W) E)
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Box : ℕ → Line := fun s => Finset.univ.filter (fun x : Grid => x.1.val < s ∧ x.2.val < s)
  let Mark : Net → (Fin 3 ↪ Fin 5) → Line → ℕ → Prop := fun P e U s => U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  let Maximal : Net → ℕ → Prop := fun P s => 1 ≤ s ∧ s < 10 ∧ (∃ e U, Mark P e U s) ∧ ∀ e U t, 1 ≤ t → t < 10 → Mark P e U t → t ≤ s
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  let Pass : Base → Pool → Line → ℕ → Prop := fun F E W s => Four F ∧ Normal F s ∧ Clean F s ∧ Packing F E ∧ E.card = 8 ∧ Cols F (Rest E) W ∧ Tight F (Filled E W) s
  exact (∀ F E W s, 1 ≤ s → s < 10 → Pass F E W s → Triple ∧ ∃ P, Five P ∧ Maximal P s)
) := by
  classical
  intro Grid Line Pool Letter Net Base Square Latin Ortho Triple Joint Five Four Hit Trans Pair
    Packing Rest Cols Filled Points Box Mark Maximal Clean Tight Normal Pass F E W s hs ht pass
  obtain ⟨hf,hn,clean,pack,he,cols,tight⟩ := pass
  have hr (x : Grid) : x ∈ Rest E ↔ ¬ ∃ T ∈ E, x ∈ T := by
    constructor
    · rintro hx ⟨T,hT,h⟩
      exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨T,hT,h⟩)
    · intro h
      exact mem_sdiff.mpr ⟨mem_univ _,fun hx => h (mem_biUnion.mp hx)⟩
  obtain ⟨hc,hh,hd⟩ := fill E he pack.1 (Rest E) W hr cols.1
  obtain ⟨g,hg,ha⟩ := label (Filled E W) hc hh hd
  have last (i : Fin 4) : joint (F i) g := by
    apply Finite.injective_iff_bijective.mp
    intro x y eq
    obtain ⟨hi,hxy⟩ := Prod.mk.inj eq
    obtain ⟨T,hT,hx,hy⟩ := hg x y hxy
    by_contra ne
    rcases mem_insert.mp hT with rfl | hT
    · exact ((cols.2 x (cols.1 hx) y (cols.1 hy) ne ⟨i,hi⟩).mp hx) hy
    rcases mem_insert.mp hT with rfl | hT
    · obtain ⟨a,b⟩ := mem_sdiff.mp hx
      obtain ⟨c,d⟩ := mem_sdiff.mp hy
      exact b ((cols.2 x a y c ne ⟨i,hi⟩).mpr d)
    have hin : Set.InjOn (F i) T := card_image_iff.mp
      ((pack.2 T hT i).2.trans (pack.2 T hT i).1.symm)
    exact ne (hin hx hy hi)
  let P : Net := Fin.lastCases g F
  have old (i : Fin 4) : P i.castSucc = F i := Fin.lastCases_castSucc i
  have new : P (Fin.last 4) = g := Fin.lastCases_last
  have hp : Five P := by
    intro i j ne
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · exact (ne rfl).elim
    · rename_i j
      rw [new,old]
      exact symm (last j)
    · rename_i i
      rw [old,new]
      exact last i
    · rename_i i j
      rw [old,old]
      exact hf i j (fun e => ne (congrArg Fin.castSucc e))
  let c : Fin 3 ↪ Fin 5 := ⟨fun i => i.castSucc.castSucc,
    (Fin.castSucc_injective 4).comp (Fin.castSucc_injective 3)⟩
  refine ⟨recover P hp,P,hp,hs,ht,⟨c,Box s,hn.2.2.1,?_⟩,?_⟩
  · intro i
    change ((Box s).image (P i.castSucc.castSucc)).card = s
    rw [old]
    exact hn.2.2.2 i
  intro e U t _ ht' mark
  obtain ⟨size,images⟩ := mark
  by_contra! gt
  by_cases hit : ∃ i, e i = Fin.last 4
  · obtain ⟨i,hi⟩ := hit
    have av : ∀ a : Fin 3, ∃ j k : Fin 3, j ≠ a ∧ k ≠ a ∧ j ≠ k := by decide
    obtain ⟨j,k,hj,hk,ne⟩ := av i
    let a := (e j).castPred (by rw [← hi]; exact e.injective.ne hj)
    let b := (e k).castPred (by rw [← hi]; exact e.injective.ne hk)
    have aj : a.castSucc = e j := Fin.castSucc_castPred _ _
    have bk : b.castSucc = e k := Fin.castSucc_castPred _ _
    have ab : a ≠ b := fun h => ne (e.injective (aj.symm.trans ((congrArg Fin.castSucc h).trans bk)))
    apply tight a b ab U t gt ht' size
      (by rw [← old,aj,images]) (by rw [← old,bk,images])
    have hi' := images i
    rw [hi,new] at hi'
    exact (ha U).trans hi'
  · let w := fun i => (e i).castPred (fun h => hit ⟨i,h⟩)
    have hw (i) : (w i).castSucc = e i := Fin.castSucc_castPred _ _
    have wi : Function.Injective w := by
      intro i j hij
      exact e.injective ((hw i).symm.trans ((congrArg Fin.castSucc hij).trans (hw j)))
    apply clean ⟨w,wi⟩ U t gt ht' size
    intro i
    change (U.image (F (w i))).card = t
    rw [← old,hw,images]

end T329
end

theorem Conjectures.MolsTen.TwoColourWitness : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Base : Type := Fin 4 → Grid → Letter
  let Square : Type := Letter → Letter → Letter
  let Latin : Square → Prop := fun A => (∀ r, Function.Bijective (A r)) ∧ (∀ c, Function.Bijective (fun r => A r c))
  let Ortho : Square → Square → Prop := fun A B => Function.Bijective (fun x : Grid => (A x.1 x.2, B x.1 x.2))
  let Triple : Prop := ∃ L : Fin 3 → Square, (∀ i, Latin (L i)) ∧ ∀ i j, i ≠ j → Ortho (L i) (L j)
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  let Cols : Base → Line → Line → Prop := fun F R W => W ⊆ R ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∃ i, F i x = F i y) → ((x ∈ W) ↔ (y ∉ W))
  let Filled : Pool → Line → Pool := fun E W => insert W (insert (Rest E \ W) E)
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Box : ℕ → Line := fun s => Finset.univ.filter (fun x : Grid => x.1.val < s ∧ x.2.val < s)
  let Mark : Net → (Fin 3 ↪ Fin 5) → Line → ℕ → Prop := fun P e U s => U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  let Maximal : Net → ℕ → Prop := fun P s => 1 ≤ s ∧ s < 10 ∧ (∃ e U, Mark P e U s) ∧ ∀ e U t, 1 ≤ t → t < 10 → Mark P e U t → t ≤ s
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  let Pass : Base → Pool → Line → ℕ → Prop := fun F E W s => Four F ∧ Normal F s ∧ Clean F s ∧ Packing F E ∧ E.card = 8 ∧ Cols F (Rest E) W ∧ Tight F (Filled E W) s
  exact (∀ F E W s, 1 ≤ s → s < 10 → Pass F E W s → Triple ∧ ∃ P, Five P ∧ Maximal P s)
) := by
  classical
  exact T329.bound
