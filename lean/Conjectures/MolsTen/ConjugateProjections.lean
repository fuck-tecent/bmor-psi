import Mathlib

noncomputable section
namespace T317
open Finset


lemma bound : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let Mark : Net → (Fin 3 ↪ Fin 5) → Line → ℕ → Prop := fun P e U s => U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  let Maximal : Net → ℕ → Prop := fun P s => 1 ≤ s ∧ s < 10 ∧ (∃ e U, Mark P e U s) ∧ ∀ e U t, 1 ≤ t → t < 10 → Mark P e U t → t ≤ s
  exact (∀ (P : Net) (p : Equiv.Perm (Fin 5)) (r : Equiv.Perm Grid) (f : Fin 5 → Equiv.Perm Letter) (s : ℕ), Five P → Maximal P s → let Q : Net := fun i x => f i (P (p i) (r x))
        Five Q ∧ Maximal Q s)
) := by
  classical
  intro Grid Line Letter Net Joint Five Mark Maximal P p r f s hp hm Q
  have card (U : Finset (Fin 10 × Fin 10)) (j : Fin 5) :
      (U.image (Q j)).card = ((U.image r).image (P (p j))).card := by
    refine Eq.trans ?_ (card_image_of_injective ((U.image r).image (P (p j))) (f j).injective)
    simp only [image_image, Function.comp_def, Q]
  obtain ⟨hs,hs',⟨e,U,hU,hc⟩,hmax⟩ := hm
  refine ⟨?_, hs, hs', ?_, ?_⟩
  · intro i j hij
    have h := hp (p i) (p j) (p.injective.ne hij)
    exact (Equiv.prodCongr (f i) (f j)).bijective.comp (Function.Bijective.comp h r.bijective)
  · refine ⟨e.trans p.symm.toEmbedding, U.image r.symm, ?_, ?_⟩
    · rw [card_image_of_injective _ r.symm.injective, hU]
    · intro i
      rw [card]
      change (((U.image r.symm).image r).image (P (p (p.symm (e i))))).card = s
      have hu : (U.image r.symm).image r = U := by
        rw [image_image]
        simp [Function.comp_def]
      rw [hu, p.apply_symm_apply]
      exact hc i
  · intro d W t ha hb hw
    apply hmax (d.trans p.toEmbedding) (W.image r) t ha hb
    refine ⟨?_, fun i => ?_⟩
    · rw [card_image_of_injective _ r.injective, hw.1]
    · exact (card W (d i)).symm.trans (hw.2 i)

end T317
end

theorem Conjectures.MolsTen.ConjugateProjections : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let Mark : Net → (Fin 3 ↪ Fin 5) → Line → ℕ → Prop := fun P e U s => U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  let Maximal : Net → ℕ → Prop := fun P s => 1 ≤ s ∧ s < 10 ∧ (∃ e U, Mark P e U s) ∧ ∀ e U t, 1 ≤ t → t < 10 → Mark P e U t → t ≤ s
  exact (∀ (P : Net) (p : Equiv.Perm (Fin 5)) (r : Equiv.Perm Grid) (f : Fin 5 → Equiv.Perm Letter) (s : ℕ), Five P → Maximal P s → let Q : Net := fun i x => f i (P (p i) (r x))
        Five Q ∧ Maximal Q s)
) := by
  classical
  exact T317.bound
