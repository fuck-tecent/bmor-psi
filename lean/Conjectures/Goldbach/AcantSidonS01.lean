import Mathlib.Data.Finset.Sym
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Nat.Choose.Basic

theorem Conjectures.Goldbach.AcantSidonS01 : (by
  classical
  exact ∀ A : Finset ℤ, (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a+b=c+d → Multiset.ofList [a,b]=Multiset.ofList [c,d]) → (((A ×ˢ A).image (fun x : ℤ × ℤ => x.1+x.2))).card = A.card*(A.card+1)/2) := by
  intro A h
  classical
  set f : Sym2 ℤ → ℤ := Sym2.lift ⟨fun a b => a + b, fun a b => add_comm a b⟩ with hfdef
  have hf : ∀ a b : ℤ, f s(a, b) = a + b := by
    intro a b
    rw [hfdef]
    exact Sym2.lift_mk _ a b
  have hkey : (A ×ˢ A).image (fun x : ℤ × ℤ => x.1 + x.2) = A.sym2.image f := by
    rw [Finset.sym2_eq_image, Finset.image_image]
    congr 1
  have hinj : Set.InjOn f (A.sym2 : Set (Sym2 ℤ)) := by
    intro x hx y hy hxy
    revert hx hy hxy
    refine Sym2.inductionOn₂ x y ?_
    intro a b c d hx hy hxy
    simp only [Finset.mem_coe, Finset.mk_mem_sym2_iff] at hx hy
    have hab : a + b = c + d := by simpa only [hf] using hxy
    have hms := h a hx.1 b hx.2 c hy.1 d hy.2 hab
    rw [Sym2.eq, Sym2.rel_iff]
    have ha : a = c ∨ a = d := by
      have hmem : a ∈ Multiset.ofList [c, d] := hms ▸ (by simp)
      simpa using hmem
    have hb : b = c ∨ b = d := by
      have hmem : b ∈ Multiset.ofList [c, d] := hms ▸ (by simp)
      simpa using hmem
    rcases ha with hac | had <;> rcases hb with hbc | hbd <;> omega
  rw [hkey, Finset.card_image_of_injOn hinj, Finset.card_sym2, Nat.choose_two_right, Nat.add_sub_cancel]
  rw [Nat.mul_comm (A.card + 1) A.card]