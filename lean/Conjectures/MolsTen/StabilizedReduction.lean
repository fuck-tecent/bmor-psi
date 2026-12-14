import Mathlib

noncomputable section
namespace T328
open Finset
abbrev L := Fin 10
abbrev X := L × L
lemma preserve (U : Finset X) (p : X → L) (r c : Equiv.Perm L)
    (hr : ∀ a, r a = p (0,a)) (hc : ∀ a, c a = p (a,0))
    (hU : ∀ x ∈ U, (x.1,0) ∈ U ∧ (0,x.1) ∈ U)
    (hS : ∀ x ∈ U, ∀ a ∈ U.image Prod.fst, (a,x.2) ∈ U)
    (hcU : (U.image Prod.fst).card = (U.image p).card) :
    U.image (Equiv.prodCongr (r.trans c.symm) (Equiv.refl L)) = U := by
  have him : (U.image Prod.fst).image c = U.image p := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨(x.1,0),(hU x hx).1,(hc x.1).symm⟩
    · rw [card_image_of_injective _ c.injective,hcU]
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have hm : r x.1 ∈ (U.image Prod.fst).image c := by
      rw [him,hr]
      exact mem_image_of_mem p (hU x hx).2
    obtain ⟨a,ha,he⟩ := mem_image.mp hm
    change (c.symm (r x.1),x.2) ∈ U
    rw [← he,c.symm_apply_apply]
    exact hS x hx a ha
  · rw [card_image_of_injective _ (Equiv.prodCongr _ _).injective]

lemma bound : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let First : Net → Base := fun P i => P i.castSucc
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Box : ℕ → Line := fun s => Finset.univ.filter (fun x : Grid => x.1.val < s ∧ x.2.val < s)
  let Mark : Net → (Fin 3 ↪ Fin 5) → Line → ℕ → Prop := fun P e U s => U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  let Maximal : Net → ℕ → Prop := fun P s => 1 ≤ s ∧ s < 10 ∧ (∃ e U, Mark P e U s) ∧ ∀ e U t, 1 ≤ t → t < 10 → Mark P e U t → t ≤ s
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  exact (∀ P s, Five P → Maximal P s → (∀ x, P 0 x = x.1 ∧ P 1 x = x.2) → Points (First P) (Box s) s → ∃ Q, Five Q ∧ Maximal Q s ∧ Normal (First Q) s)
) := by
  classical
  intro Grid Line Letter Net Base Joint Five First Points Box Mark Maximal Normal P s hp hm hxy hu
  have hr (i : Fin 5) (hi : i ≠ 0) : Function.Bijective (fun a : L => P i (0,a)) := by
    apply Finite.injective_iff_bijective.mp
    intro a b he
    have h0 : P 0 (0,a) = P 0 (0,b) := (hxy (0,a)).1.trans (hxy (0,b)).1.symm
    exact congrArg Prod.snd ((hp i 0 hi).1 (show (P i (0,a), P 0 (0,a)) = (P i (0,b), P 0 (0,b)) from Prod.ext he h0))
  have hc : Function.Bijective (fun a : L => P 2 (a,0)) := by
    apply Finite.injective_iff_bijective.mp
    intro a b he
    have h1 : P 1 (a,0) = P 1 (b,0) := (hxy (a,0)).2.trans (hxy (b,0)).2.symm
    exact congrArg Prod.fst ((hp 2 1 (by decide)).1 (show (P 2 (a,0), P 1 (a,0)) = (P 2 (b,0), P 1 (b,0)) from Prod.ext he h1))
  let r := Equiv.ofBijective _ (hr 2 (by decide))
  let u := Equiv.ofBijective _ (hr 3 (by decide))
  let c := Equiv.ofBijective _ hc
  let v := r.trans c.symm
  have vz : v 0 = 0 := c.symm_apply_apply 0
  let d := Equiv.prodCongr v (Equiv.refl L)
  let f : Fin 5 → Equiv.Perm L := ![v.symm,Equiv.refl L,r.symm,u.symm,Equiv.refl L]
  let Q : Net := fun j x => f j (P j (d x))
  obtain ⟨hs,hs',⟨e,U,hU,hcU⟩,hmax⟩ := hm
  have fixed : (Box s).image d = Box s := by
    apply preserve (Box s) (P 2) r c (fun _ => rfl) (fun _ => rfl)
    · intro x hx
      obtain ⟨a,b⟩ := (mem_filter.mp hx).2
      exact ⟨mem_filter.mpr ⟨mem_univ _,a,hs⟩,mem_filter.mpr ⟨mem_univ _,hs,a⟩⟩
    · intro x hx a ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hy).2).1,((mem_filter.mp hx).2).2⟩
    · have h0 : P 0 = Prod.fst := funext (fun x => (hxy x).1)
      rw [← h0]
      exact (hu.2 0).trans (hu.2 2).symm
  have card (W : Finset X) (j : Fin 5) :
      (W.image (Q j)).card = ((W.image d).image (P j)).card := by
    refine Eq.trans ?_ (card_image_of_injective ((W.image d).image (P j)) (f j).injective)
    simp only [image_image, Function.comp_def, Q]
    rfl
  refine ⟨Q, ?_, ⟨hs,hs',?_,?_⟩, ?_, ?_, hu.1, ?_⟩
  · intro i j hij
    exact (Equiv.prodCongr (f i) (f j)).bijective.comp (Function.Bijective.comp (hp i j hij) d.bijective)
  · refine ⟨e,U.image d.symm,?_,?_⟩
    · rw [card_image_of_injective _ d.symm.injective,hU]
    · intro i
      have he : (U.image d.symm).image d = U := by
        rw [image_image]
        simp [Function.comp_def]
      rw [card, he]
      exact hcU i
  · intro g W t ha hb hw
    apply hmax g (W.image d) t ha hb
    refine ⟨?_, fun i => (card W (g i)).symm.trans (hw.2 i)⟩
    rw [card_image_of_injective _ d.injective, hw.1]
  · intro x
    change v.symm (P 0 (d x)) = x.1 ∧ P 1 (d x) = x.2
    rw [(hxy (d x)).1,(hxy (d x)).2]
    exact ⟨v.symm_apply_apply _,rfl⟩
  · intro a
    change r.symm (P 2 (v 0,a)) = a ∧ r.symm (c (v a)) = a ∧ u.symm (P 3 (v 0,a)) = a
    rw [vz]
    refine ⟨r.symm_apply_apply a,?_,u.symm_apply_apply a⟩
    change r.symm (c (c.symm (r a))) = a
    rw [c.apply_symm_apply,r.symm_apply_apply]
  · intro i
    change ((Box s).image (Q i.castSucc.castSucc)).card = s
    rw [card,fixed]
    exact hu.2 i

end T328
end

theorem Conjectures.MolsTen.StabilizedReduction : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let First : Net → Base := fun P i => P i.castSucc
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Box : ℕ → Line := fun s => Finset.univ.filter (fun x : Grid => x.1.val < s ∧ x.2.val < s)
  let Mark : Net → (Fin 3 ↪ Fin 5) → Line → ℕ → Prop := fun P e U s => U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  let Maximal : Net → ℕ → Prop := fun P s => 1 ≤ s ∧ s < 10 ∧ (∃ e U, Mark P e U s) ∧ ∀ e U t, 1 ≤ t → t < 10 → Mark P e U t → t ≤ s
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  exact (∀ P s, Five P → Maximal P s → (∀ x, P 0 x = x.1 ∧ P 1 x = x.2) → Points (First P) (Box s) s → ∃ Q, Five Q ∧ Maximal Q s ∧ Normal (First Q) s)
) := by
  classical
  exact T328.bound
