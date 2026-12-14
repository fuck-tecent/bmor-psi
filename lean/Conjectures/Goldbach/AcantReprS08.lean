import Mathlib

theorem Conjectures.Goldbach.AcantReprS08 : (by
  classical
  exact ∀ (A : Finset ℤ) (n : ℤ), (((A) ×ˢ (A)).filter (fun x : ℤ × ℤ => x.1+x.2=n)).card % 2 = (A.filter (fun a => 2*a=n)).card % 2) := by
  classical
  intro A n
  let P := A ×ˢ A
  let Q : ℤ × ℤ → Prop := fun x => x.1+x.2=n
  let V := P.filter Q
  let L := P.filter (fun x => x.1 ≤ x.2 ∧ Q x)
  let U := P.filter (fun x => x.2 ≤ x.1 ∧ Q x)
  let T := V.filter (fun x => x.1=x.2)
  let B := A.filter (fun a => 2*a=n)
  change V.card % 2 = B.card % 2
  have hu : L ∪ U = V := by
    ext x
    simp only [L,U,V,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨h,_,hQ⟩|⟨h,_,hQ⟩) <;> exact ⟨h,hQ⟩
    · rintro ⟨h,hQ⟩
      rcases le_total x.1 x.2 with hl|hr
      · exact Or.inl ⟨h,hl,hQ⟩
      · exact Or.inr ⟨h,hr,hQ⟩
  have hi : L ∩ U = T := by
    ext x
    simp only [L,U,T,V,Finset.mem_inter,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx,hl,hQ⟩,_,hr,_⟩
      exact ⟨⟨hx,hQ⟩,le_antisymm hl hr⟩
    · rintro ⟨⟨hx,hQ⟩,he⟩
      exact ⟨⟨hx,he.le,hQ⟩,⟨hx,he.ge,hQ⟩⟩
  have hs : L.card = U.card := by
    refine Finset.card_bij' (fun x _ => x.swap) (fun x _ => x.swap) ?_ ?_ ?_ ?_
    · rintro ⟨a,b⟩ hx
      simp only [L,U,P,Q,Finset.mem_filter,Finset.mem_product,Prod.swap] at hx ⊢
      rcases hx with ⟨⟨ha,hb⟩,hle,he⟩
      exact ⟨⟨hb,ha⟩,hle,by omega⟩
    · rintro ⟨a,b⟩ hx
      simp only [L,U,P,Q,Finset.mem_filter,Finset.mem_product,Prod.swap] at hx ⊢
      rcases hx with ⟨⟨ha,hb⟩,hle,he⟩
      exact ⟨⟨hb,ha⟩,hle,by omega⟩
    · intro x _
      exact Prod.swap_swap x
    · intro x _
      exact Prod.swap_swap x
  have ht : T.card = B.card := by
    refine Finset.card_bij' (fun x _ => x.1) (fun a _ => (a,a)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [T,V,P,Q,B,Finset.mem_filter,Finset.mem_product] at hx ⊢
      exact ⟨hx.1.1.1,by omega⟩
    · intro a ha
      simp only [T,V,P,Q,B,Finset.mem_filter,Finset.mem_product] at ha ⊢
      exact ⟨⟨⟨ha.1,ha.1⟩,by omega⟩,by trivial⟩
    · intro x hx
      exact Prod.ext rfl (Finset.mem_filter.mp hx).2
    · intro a _
      rfl
  have h := Finset.card_union_add_card_inter L U
  rw [hu,hi,← hs,ht] at h
  omega
