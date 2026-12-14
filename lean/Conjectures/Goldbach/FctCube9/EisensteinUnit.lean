import Conjectures.Goldbach.FctCube9.EisensteinParity
namespace FctCube9
theorem normalize_eisenstein_unit {R : Type*} [CommRing R] (w : R)
    (hw : w^2 + w + 1 = 0)
    (hinj : Function.Injective (fun a : ℤ × ℤ => (a.1 : R) + (a.2 : R)*w))
    (a b A B : ℤ) (hn : A % 2 ≠ 0 ∨ B % 2 ≠ 0)
    (u : R) (hu : u = 1 ∨ u = -1 ∨ u = w ∨ u = -w ∨ u = w^2 ∨ u = -w^2)
    (he : (a : R)+(b : R)*(1+2*w) = u*((A : R)+(B : R)*w)^3) :
    ∃ r s : ℤ, (a : R)+(b : R)*(1+2*w) = ((r : R)+(s : R)*(1+2*w))^3 := by
  let C : ℤ := A^3 - 3*A*B^2 + B^3
  let D : ℤ := 3*A*B*(A-B)
  have hc : C % 2 = 1 := (eisenstein_cube_mod_two A B hn).1
  have hd : D % 2 = 0 := (eisenstein_cube_mod_two A B hn).2
  have h3 : w^3 = 1 := by linear_combination (w-1)*hw
  have expand : ((A : R)+(B : R)*w)^3 = (C : R)+(D : R)*w := by
    dsimp [C,D]; push_cast
    linear_combination (3*(A : R)*(B : R)^2)*hw + (B : R)^3*h3
  have aux {X Y : ℤ} (ex : (a : R)+(b : R)*(1+2*w) = (X : R)+(Y : R)*w) : Y % 2 = 0 := by
    have e : ((a+b,2*b) : ℤ × ℤ) = (X,Y) := by
      apply hinj
      change ((a+b : ℤ) : R) + ((2*b : ℤ) : R)*w = (X : R)+(Y : R)*w
      push_cast
      linear_combination ex
    have h := congrArg Prod.snd e
    change 2*b = Y at h
    omega
  have rot1 : w*((C : R)+(D : R)*w) = ((-D : ℤ) : R)+((C-D : ℤ) : R)*w := by
    push_cast; linear_combination (D : R)*hw
  have rot2 : w^2*((C : R)+(D : R)*w) = ((D-C : ℤ) : R)+((-C : ℤ) : R)*w := by
    push_cast; linear_combination (C : R)*hw + (D : R)*h3
  have hs : u = 1 ∨ u = -1 := by
    rcases hu with q|q|q|q|q|q
    · exact Or.inl q
    · exact Or.inr q
    · rw [q,expand,rot1] at he
      have H := aux he
      omega
    · rw [q,expand,neg_mul,rot1] at he
      have H : (-(C-D)) % 2 = 0 := aux (X := D) (by push_cast at he ⊢; linear_combination he)
      omega
    · rw [q,expand,rot2] at he
      have H := aux he
      omega
    · rw [q,expand,neg_mul,rot2] at he
      have H : (-(-C)) % 2 = 0 := aux (X := -(D-C)) (by push_cast at he ⊢; linear_combination he)
      omega
  obtain ⟨r,s,e⟩ := rotate_cube_to_integral_sqrt w hw A B
  rw [e] at he
  rcases hs with h|h
  · exact ⟨r,s,by simpa [h] using he⟩
  · refine ⟨-r,-s,?_⟩
    rw [h] at he
    push_cast
    rw [he]
    ring

end FctCube9

