import Mathlib

open Finset

theorem Conjectures.Goldbach.AcantEnergyS05 : (by
  classical
  exact ∀ A : Finset ℤ, ((Fintype.piFinset (fun _ : Fin 4 => (A))).filter (fun f : Fin 4 → ℤ => f 0+f 1=f 2+f 3)).card = ∑ n ∈ (((A) ×ˢ (A)).image (fun x : ℤ × ℤ => x.1-x.2)), (((A ×ˢ A).filter (fun x : ℤ × ℤ => x.1-x.2=n)).card)^2) := by
  classical
  intro A
  let P := A ×ˢ A
  let diff (x : ℤ × ℤ) := x.1 - x.2
  let S := (Fintype.piFinset (fun _ : Fin 4 => A)).filter (fun f => f 0+f 1=f 2+f 3)
  let key (f : Fin 4 → ℤ) := f 0-f 2
  have memkey : ∀ f ∈ S, key f ∈ P.image diff := by
    intro f hf
    have ha := Fintype.mem_piFinset.mp (mem_filter.mp hf).1
    exact mem_image.mpr ⟨(f 0,f 2),mem_product.mpr ⟨ha 0,ha 2⟩,rfl⟩
  change S.card = ∑ n ∈ P.image diff, ((P.filter (fun x => diff x=n)).card)^2
  rw [Finset.card_eq_sum_card_fiberwise memkey]
  apply sum_congr rfl
  intro n hn
  let F := P.filter (fun x => diff x = n)
  change (S.filter (fun f => key f = n)).card = F.card^2
  rw [pow_two,←card_product]
  apply card_bij (fun (f : Fin 4 → ℤ) _ => ((f 0,f 2),(f 3,f 1)))
  · intro f hf
    obtain ⟨hs,hk⟩ := mem_filter.mp hf
    obtain ⟨ha,he⟩ := mem_filter.mp hs
    have h := Fintype.mem_piFinset.mp ha
    change f 0-f 2=n at hk
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h 0,h 2⟩,hk⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨h 3,h 1⟩,?_⟩⟩
    change f 3 - f 1 = n
    omega
  · intro f hf g hg he
    have h₀ := congrArg (fun x : (ℤ×ℤ)×(ℤ×ℤ) => x.1.1) he
    have h₁ := congrArg (fun x : (ℤ×ℤ)×(ℤ×ℤ) => x.2.2) he
    have h₂ := congrArg (fun x : (ℤ×ℤ)×(ℤ×ℤ) => x.1.2) he
    have h₃ := congrArg (fun x : (ℤ×ℤ)×(ℤ×ℤ) => x.2.1) he
    funext i
    fin_cases i <;> assumption
  · rintro ⟨⟨u,v⟩,w,t⟩ hx
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    obtain ⟨huv,hn₁⟩ := mem_filter.mp h₁
    obtain ⟨hwt,hn₂⟩ := mem_filter.mp h₂
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨hw,ht⟩ := mem_product.mp hwt
    change u-v=n at hn₁
    change w-t=n at hn₂
    refine ⟨![u,t,v,w], mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,hn₁⟩,rfl⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      fin_cases i <;> assumption
    · change u+t=v+w
      omega
