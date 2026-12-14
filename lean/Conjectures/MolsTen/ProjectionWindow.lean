import Mathlib

noncomputable section
namespace T333
open Finset
-- Generalized from my HalfOrderObstruction fibre count, Sputnikl957.
lemma full {X Y : Type} [DecidableEq X] [DecidableEq Y] (U : Finset X)
    (f g : X → Y) (hj : Function.Injective (fun x => (f x,g x)))
    (h : U.card = (U.image f).card * (U.image g).card)
    (x : X) (hf : f x ∈ U.image f) (hg : g x ∈ U.image g) : x ∈ U := by
  have eh : U.image (fun x => (f x,g x)) = U.image f ×ˢ U.image g := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_image_of_mem _ hy,mem_image_of_mem _ hy⟩
    · rw [card_product,card_image_of_injective _ hj,h]
  have hy : (f x,g x) ∈ U.image (fun x => (f x,g x)) := by
    rw [eh]
    exact mem_product.mpr ⟨hf,hg⟩
  obtain ⟨y,hy,e⟩ := mem_image.mp hy
  exact hj e ▸ hy

lemma hit {X Y : Type} [DecidableEq X] [DecidableEq Y] (f g : X → Y)
    (a : Y) (h : Function.Bijective (fun x => (f x,g x))) (S : Finset Y)
    (B : Finset X) (hb : ∀ x, x ∈ B ↔ g x = a ∧ f x ∈ S) :
    B.card = S.card := by
  have hi : Set.InjOn f B := by
    intro x hx y hy he
    exact h.1 (Prod.ext he (((hb x).mp hx).1.trans ((hb y).mp hy).1.symm))
  have hI : B.image f = S := by
    ext b
    constructor
    · intro hq
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
      exact ((hb x).mp hx).2
    · intro hq
      obtain ⟨x,hx⟩ := h.2 (b,a)
      have he : f x = b := congrArg Prod.fst hx
      exact mem_image.mpr ⟨x,(hb _).mpr ⟨congrArg Prod.snd hx,he.symm ▸ hq⟩,he⟩
  exact (card_image_iff.mpr hi).symm.trans (congrArg card hI)

lemma count {X : Type} [DecidableEq X] (A : Fin 3 → Finset X) (S T : Finset X)
    (s : ℕ) (hs : ∀ i, (A i).card = s) (ht : T.card = 10) (sub : ∀ i, A i ⊆ T)
    (meet : ∀ i j, i ≠ j → A i ∩ A j ⊆ S) : (3*s - 9) / 2 ≤ S.card := by
  have hu := card_union_add_card_inter (A 0) (A 1)
  have hv := card_union_add_card_inter (A 0 ∪ A 1) (A 2)
  have hu' := card_le_card (meet 0 1 (by decide))
  have hv' : ((A 0 ∪ A 1) ∩ A 2).card ≤ S.card := by
    apply card_le_card
    intro x hx
    obtain ⟨h,h2⟩ := mem_inter.mp hx
    rcases mem_union.mp h with h|h
    · exact meet 0 2 (by decide) (mem_inter.mpr ⟨h,h2⟩)
    · exact meet 1 2 (by decide) (mem_inter.mpr ⟨h,h2⟩)
  have hb := card_le_card (union_subset (union_subset (sub 0) (sub 1)) (sub 2))
  rw [hs,hs] at hu
  rw [hs] at hv
  omega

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
  exact (∀ P s, Five P → Maximal P s → 1 ≤ s ∧ s ≤ 4)
) := by
  classical
  intro Grid Line Letter Net Joint Five Mark Maximal P s hp hm
  obtain ⟨hs,lt,⟨e,U,sz,im⟩,_⟩ := hm
  refine ⟨hs,?_⟩
  have out : ∃ j, ∀ i, e i ≠ j := by
    by_contra! h
    have hle := Fintype.card_le_of_surjective e (show Function.Surjective e from h)
    simp only [Fintype.card_fin] at hle
    omega
  obtain ⟨j,hj⟩ := out
  let f := fun i : Fin 3 => P (e i)
  let g := P j
  have joint (i : Fin 3) : Function.Bijective (fun x => (f i x,g x)) :=
    hp (e i) j (hj i)
  have h (a : Fin 10) : (3*s - 9) / 2 ≤ (U.filter (fun x => g x = a)).card := by
    let T : Finset Grid := univ.filter (fun x => g x = a)
    let A := fun i : Fin 3 => T.filter fun x => f i x ∈ U.image (f i)
    have mem (x : Grid) : x ∈ T ↔ g x = a :=
      ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
    apply count A _ T s
    · intro i
      refine (hit (f i) g a (joint i) (U.image (f i)) (A i) ?_).trans (im i)
      intro x
      exact mem_filter.trans (and_congr (mem x) Iff.rfl)
    · refine (hit (f 0) g a (joint 0) univ T ?_).trans (card_univ.trans (Fintype.card_fin 10))
      intro x
      rw [mem, and_iff_left (mem_univ _)]
    · intro i
      exact filter_subset _ _
    · intro i j ne x hx
      obtain ⟨hi,hj⟩ := mem_inter.mp hx
      have eq : U.card = (U.image (f i)).card * (U.image (f j)).card :=
        sz.trans (congrArg₂ Nat.mul (im i).symm (im j).symm)
      exact mem_filter.mpr ⟨full U (f i) (f j)
        (hp _ _ (e.injective.ne ne)).1 eq x (mem_filter.mp hi).2 (mem_filter.mp hj).2,
        (mem x).mp (mem_filter.mp hi).1⟩
  have low : (∑ _a : Fin 10, ((3*s - 9) / 2 : ℕ)) ≤ ∑ a : Fin 10, (U.filter (fun x => g x = a)).card :=
    sum_le_sum (fun a _ => h a)
  rw [sum_card_fiberwise_eq_card_filter] at low
  have up := low.trans ((card_le_card (filter_subset _ U)).trans sz.le)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at up
  by_contra! gt
  interval_cases s <;> norm_num at up

end T333
end

theorem Conjectures.MolsTen.ProjectionWindow : (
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
  exact (∀ P s, Five P → Maximal P s → 1 ≤ s ∧ s ≤ 4)
) := by
  classical
  exact T333.bound
