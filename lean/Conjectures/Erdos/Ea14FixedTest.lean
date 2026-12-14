import Mathlib

theorem Conjectures.Erdos.Ea14FixedTest : (by
  classical
  exact
    ∀ (A : Type) [AddCommGroup A] [Finite A],
    ∀ (V : Type) [AddCommGroup V] [Finite V] (r : ℕ) (g : V ≃+ V) (v : Fin r → V),
    let D := AddSubgroup.closure (Set.range (fun x : V => g x - x) ∪ Set.range v)
    let C := V ⧸ D
    Nat.card {z : (V →+ A) × (Fin r → A) // Function.Surjective z.1 ∧
      (∀ x, z.1 (g.symm x) = z.1 x) ∧
      (∀ i, z.2 i + z.1 (g.symm (v i)) = z.2 i)} =
      Nat.card A ^ r * Nat.card {f : C →+ A // Function.Surjective f}) := by
  classical
  intro A _ _ V _ _ r g v D C
  let q := QuotientAddGroup.mk' D
  have hg (x : V) : q (g.symm x) = q x := by
    apply Eq.symm
    rw [← sub_eq_zero, ← map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact AddSubgroup.subset_closure (Or.inl ⟨g.symm x, by simp⟩)
  have hv (i) : q (v i) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Or.inr ⟨i,rfl⟩))
  rw [show Nat.card A ^ r = Nat.card (Fin r → A) by rw [Nat.card_fun,Nat.card_fin], ← Nat.card_prod]
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (fun z => ⟨(z.2.val.comp q,z.1),?_,?_,?_⟩) ⟨?_,?_⟩
  · exact z.2.property.comp (QuotientAddGroup.mk'_surjective D)
  · intro x
    exact congrArg z.2.val (hg x)
  · intro i
    simp only [AddMonoidHom.comp_apply, hg, hv, map_zero, add_zero]
  · rintro ⟨b,f⟩ ⟨c,h⟩ he
    have e := congrArg Subtype.val he
    apply Prod.ext
    · exact congrArg Prod.snd e
    · apply Subtype.ext
      apply AddMonoidHom.ext
      intro y
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective D y
      exact congrArg (fun a : (V →+ A) × (Fin r → A) => a.1 x) e
  · rintro ⟨⟨f,b⟩,hf,hg',hv'⟩
    change Function.Surjective f at hf
    have hd : D ≤ f.ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro x (⟨y,rfl⟩ | ⟨i,rfl⟩)
      · change f (g y - y) = 0
        rw [map_sub, sub_eq_zero]
        simpa using (hg' (g y)).symm
      · change f (v i) = 0
        have he : b i + f (g.symm (v i)) = b i := hv' i
        rw [show f (g.symm (v i)) = f (v i) from hg' _, add_eq_left] at he
        exact he
    refine ⟨(b,⟨QuotientAddGroup.lift D f hd,?_⟩),?_⟩
    · intro a
      obtain ⟨x,rfl⟩ := hf a
      exact ⟨q x,rfl⟩
    · exact Subtype.ext (Prod.ext (AddMonoidHom.ext (fun _ => rfl)) rfl)
