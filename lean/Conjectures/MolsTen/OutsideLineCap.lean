import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

namespace Conjectures.MolsTen.OutsideLineCap_aux

abbrev Grid : Type := Fin 10 × Fin 10
abbrev Line : Type := Finset Grid
abbrev Letter : Type := Fin 10
abbrev Base : Type := Fin 4 → Grid → Letter

def Joint (f g : Grid → Letter) : Prop :=
  Function.Bijective (fun x => (f x, g x))

def Four (F : Base) : Prop :=
  ∀ i j, i ≠ j → Joint (F i) (F j)

def Points (F : Base) (U : Line) (s : ℕ) : Prop :=
  U.card = s * s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s

private lemma card_filter_pair {f g : Grid → Letter} (hfg : Joint f g)
    (A B : Finset Letter) :
    (Finset.univ.filter (fun x : Grid => f x ∈ A ∧ g x ∈ B)).card = A.card * B.card := by
  classical
  let e : Grid ≃ Letter × Letter := Equiv.ofBijective (fun x => (f x, g x)) hfg
  have h1 : (Finset.univ.filter (fun x : Grid => f x ∈ A ∧ g x ∈ B)).card =
      ((Finset.univ.filter (fun x : Grid => f x ∈ A ∧ g x ∈ B)).image e).card :=
    (Finset.card_image_of_injective _ e.injective).symm
  rw [h1]
  have h2 : (Finset.univ.filter (fun x : Grid => f x ∈ A ∧ g x ∈ B)).image e = A ×ˢ B := by
    ext ⟨a, b⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨x, ⟨hxa, hxb⟩, hxe⟩
      have hx : (f x, g x) = (a, b) := hxe
      cases hx
      exact ⟨hxa, hxb⟩
    · rintro ⟨ha, hb⟩
      refine ⟨e.symm (a, b), ?_, e.apply_symm_apply (a, b)⟩
      have hx : (f (e.symm (a, b)), g (e.symm (a, b))) = (a, b) := e.apply_symm_apply (a, b)
      have h1' : f (e.symm (a, b)) = a := congrArg Prod.fst hx
      have h2' : g (e.symm (a, b)) = b := congrArg Prod.snd hx
      rw [h1', h2']
      exact ⟨ha, hb⟩
  rw [h2, Finset.card_product]

theorem main_proof : ∀ F U s, Four F → Points F U s → s < 10 → 2 * s ≤ 10 := by
  classical
  intro F U s hF hP hs
  have h01 : Joint (F 0) (F 1) := hF 0 1 (by decide)
  have h02 : Joint (F 0) (F 2) := hF 0 2 (by decide)
  have h12 : Joint (F 1) (F 2) := hF 1 2 (by decide)
  have hc0 : (U.image (F 0)).card = s := hP.2 0
  have hc1 : (U.image (F 1)).card = s := hP.2 1
  have hc2 : (U.image (F 2)).card = s := hP.2 2
  have hex : ∃ a : Letter, a ∉ U.image (F 0) := by
    by_contra hall
    push_neg at hall
    have hsub : (Finset.univ : Finset Letter) ⊆ U.image (F 0) := fun a _ => hall a
    have hle := Finset.card_le_card hsub
    simp [hc0] at hle
    omega
  rcases hex with ⟨a, ha⟩
  let L : Line := Finset.univ.filter (fun x : Grid => F 0 x = a)
  let A : Line := Finset.univ.filter (fun x : Grid => F 0 x ∈ ({a} : Finset Letter) ∧ F 1 x ∈ U.image (F 1))
  let B : Line := Finset.univ.filter (fun x : Grid => F 0 x ∈ ({a} : Finset Letter) ∧ F 2 x ∈ U.image (F 2))
  have hLcard : L.card = 10 := by
    have h := card_filter_pair h01 {a} Finset.univ
    have heq : Finset.univ.filter (fun x : Grid => F 0 x ∈ ({a} : Finset Letter) ∧ F 1 x ∈ (Finset.univ : Finset Letter)) = L := by
      ext x
      simp [L]
    rw [heq] at h
    simpa using h
  have hAcard : A.card = s := by
    have h := card_filter_pair h01 {a} (U.image (F 1))
    simpa [A, hc1] using h
  have hBcard : B.card = s := by
    have h := card_filter_pair h02 {a} (U.image (F 2))
    simpa [B, hc2] using h
  have hUeq : U = Finset.univ.filter (fun x : Grid => F 1 x ∈ U.image (F 1) ∧ F 2 x ∈ U.image (F 2)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
    · rw [card_filter_pair h12, hc1, hc2, hP.1]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and] at hxA hxB
    have hxU : x ∈ U := by
      rw [hUeq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hxA.2, hxB.2⟩
    exact ha (hxA.1 ▸ Finset.mem_image_of_mem (F 0) hxU)
  have hsub : A ∪ B ⊆ L := by
    intro x hx
    simp only [A, B, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      Finset.mem_singleton, true_and] at hx ⊢
    rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard, hLcard] at hle
  omega

end Conjectures.MolsTen.OutsideLineCap_aux

theorem Conjectures.MolsTen.OutsideLineCap : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  exact (∀ F U s, Four F → Points F U s → s < 10 → 2*s ≤ 10)) :=
  Conjectures.MolsTen.OutsideLineCap_aux.main_proof
