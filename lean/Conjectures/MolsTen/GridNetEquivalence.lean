import Mathlib

noncomputable section
namespace T315
open Finset
abbrev Letter := Fin 10
abbrev Grid := Letter × Letter
abbrev Square := Letter → Letter → Letter
def joint (f g : Grid → Letter) : Prop := Function.Bijective (fun x => (f x, g x))
def draw (L : Fin 3 → Square) : Fin 5 → Grid → Letter :=
  Fin.cases Prod.fst (Fin.cases Prod.snd (fun i x => L i x.1 x.2))

lemma symm {f g : Grid → Letter} (h : joint f g) : joint g f :=
  (Equiv.prodComm Letter Letter).bijective.comp h

lemma row (A : Square) (h : ∀ r, Function.Bijective (A r)) :
    joint Prod.fst (fun x => A x.1 x.2) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨r,c⟩ ⟨s,d⟩ he
  obtain ⟨rfl,hc⟩ := Prod.mk.inj he
  exact Prod.ext rfl ((h r).1 hc)

lemma col (A : Square) (h : ∀ c, Function.Bijective (fun r => A r c)) :
    joint Prod.snd (fun x => A x.1 x.2) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨r,c⟩ ⟨s,d⟩ he
  obtain ⟨rfl,hr⟩ := Prod.mk.inj he
  exact Prod.ext ((h c).1 hr) rfl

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

lemma bound : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Square : Type := Letter → Letter → Letter
  let Latin : Square → Prop := fun A => (∀ r, Function.Bijective (A r)) ∧ (∀ c, Function.Bijective (fun r => A r c))
  let Ortho : Square → Square → Prop := fun A B => Function.Bijective (fun x : Grid => (A x.1 x.2, B x.1 x.2))
  let Triple : Prop := ∃ L : Fin 3 → Square, (∀ i, Latin (L i)) ∧ ∀ i j, i ≠ j → Ortho (L i) (L j)
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  exact (Triple ↔ ∃ P, Five P)
) := by
  classical
  constructor
  · rintro ⟨L,hl,ho⟩
    refine ⟨draw L, ?_⟩
    intro i j
    change i ≠ j → joint (draw L i) (draw L j)
    have ab : joint Prod.fst Prod.snd := Function.bijective_id
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun hn => (hn rfl).elim
    · rename_i j
      cases j using Fin.cases
      · exact fun _ => ab
      · exact fun _ => row _ (hl _).1
    · rename_i i
      cases i using Fin.cases
      · exact fun _ => symm ab
      · exact fun _ => symm (row _ (hl _).1)
    · rename_i i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun hn => (hn rfl).elim
      · exact fun _ => col _ (hl _).2
      · exact fun _ => symm (col _ (hl _).2)
      · rename_i i j
        exact fun hn => ho i j (fun he => hn (by rw [he]))
  · rintro ⟨P,h⟩
    exact recover P h

end T315
end

theorem Conjectures.MolsTen.GridNetEquivalence : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Square : Type := Letter → Letter → Letter
  let Latin : Square → Prop := fun A => (∀ r, Function.Bijective (A r)) ∧ (∀ c, Function.Bijective (fun r => A r c))
  let Ortho : Square → Square → Prop := fun A B => Function.Bijective (fun x : Grid => (A x.1 x.2, B x.1 x.2))
  let Triple : Prop := ∃ L : Fin 3 → Square, (∀ i, Latin (L i)) ∧ ∀ i j, i ≠ j → Ortho (L i) (L j)
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  exact (Triple ↔ ∃ P, Five P)
) := by
  classical
  exact T315.bound
