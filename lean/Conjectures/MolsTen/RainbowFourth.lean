import Mathlib

noncomputable section
namespace T321
open Finset
lemma two {A : Type} [DecidableEq A] (s : Finset A) (h : s.card = 2)
    {a b z : A} (ha : a ∈ s) (hb : b ∈ s) (hz : z ∈ s) (hne : a ≠ b) :
    z = a ∨ z = b := by
  have sub : ({a,b} : Finset A) ⊆ s := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ha
    · rw [mem_singleton.mp hi]; exact hb
  have e := eq_of_subset_of_card_le sub (by simp [h, hne])
  rw [← e] at hz
  simpa only [mem_insert, mem_singleton] using hz

lemma bound : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  exact (∀ F U, Four F → Points F U 2 → (U.image (F 3)).card = 4)
) := by
  classical
  intro Grid Line Letter Base Joint Four Points F U h hu
  have cardU : U.card = 4 := hu.1
  refine (card_image_iff.mpr ?_).trans cardU
  intro x hx y hy h3
  by_contra hn
  have small : ({x,y} : Finset Grid).card < U.card := by
    rw [cardU]
    exact lt_of_le_of_lt card_le_two (by decide)
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card small
  have nx : z ≠ x := fun he => hz' (mem_insert.mpr (.inl he))
  have ny : z ≠ y := fun he => hz' (mem_insert.mpr (.inr (mem_singleton.mpr he)))
  have only (i : Fin 3) :
      F i.castSucc z = F i.castSucc x ∨ F i.castSucc z = F i.castSucc y := by
    have ne : F i.castSucc x ≠ F i.castSucc y :=
      fun he => hn ((h i.castSucc 3 (by fin_cases i <;> decide)).1 (Prod.ext he h3))
    exact two _ (hu.2 i) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      (mem_image_of_mem _ hz) ne
  have clash (v : Grid) (hv : z ≠ v) (i j : Fin 4) (hij : i ≠ j)
      (hi : F i z = F i v) (hj : F j z = F j v) : False :=
    hv ((h i j hij).1 (Prod.ext hi hj))
  rcases only 0 with h0 | h0 <;> rcases only 1 with h1 | h1
  · exact clash x nx 0 1 (by decide) h0 h1
  · rcases only 2 with h2 | h2
    · exact clash x nx 0 2 (by decide) h0 h2
    · exact clash y ny 1 2 (by decide) h1 h2
  · rcases only 2 with h2 | h2
    · exact clash x nx 1 2 (by decide) h1 h2
    · exact clash y ny 0 2 (by decide) h0 h2
  · exact clash y ny 0 1 (by decide) h0 h1

end T321
end

theorem Conjectures.MolsTen.RainbowFourth : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  exact (∀ F U, Four F → Points F U 2 → (U.image (F 3)).card = 4)
) := by
  classical
  exact T321.bound
