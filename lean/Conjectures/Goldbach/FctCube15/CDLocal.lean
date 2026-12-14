import Conjectures.Goldbach.FctCube15.CDBounds

namespace FctCube15.CD

def EvenRat (x : ℚ) : Prop :=
  ∃ a b : ℤ, b % 2 = 1 ∧ x = 2*a/b

def LocalBound : Prop :=
  ∀ X V : ℚ, EvenRat X → EvenRat V →
    V^2+(125+50*X+10*X^2)*V=X^5 → X=0

private theorem local_model {x y : ℚ} (he : 5*y^2 = 4*x^5+1) :
    let X := 5*x-5
    let V := (125*y-(125+50*X+10*X^2))/2
    V^2+(125+50*X+10*X^2)*V=X^5 := by
  dsimp only
  linear_combination 3125/4 * he

theorem reduce_local (hl : LocalBound) : TraceBound := by
  intro r n b hr hb he
  have hr' : (r:ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  obtain ⟨m,hm⟩ : ∃ m : ℤ, (r^2+4*m)^2 = (r^2-2*n)^2 := by
    have hr2 : r^2 % 2 = 1 := by rw [sq,Int.mul_emod,hr]; decide
    by_cases H : 2 ∣ n
    · obtain ⟨k,hk⟩ := H
      exact ⟨-k,by rw [hk]; ring⟩
    · obtain ⟨k,hk⟩ : 2 ∣ n-r^2 := by omega
      refine ⟨k,?_⟩
      rw [show r^2+4*k = -(r^2-2*n) by omega, neg_sq]
  rw [← hm] at he
  have e : 5*(r:ℚ)*(r^2+4*(m:ℚ))^2=4*(b:ℚ)^5+(r:ℚ)^5 := by exact_mod_cast he
  let x := (b:ℚ)/r
  let y := ((r:ℚ)^2+4*m)/r^2
  let X := 5*x-5
  let V := (125*y-(125+50*X+10*X^2))/2
  have hxy : 5*y^2 = 4*x^5+1 := by
    unfold x y
    field_simp
    linear_combination e
  obtain ⟨d,hd⟩ : (2:ℤ) ∣ 5*b-5*r := by omega
  have hd' : 5*(b:ℚ)-5*r=2*d := by exact_mod_cast hd
  have hX : X = 2*d/r := by
    unfold X x
    field_simp
    linear_combination hd'
  have hV : EvenRat V := by
    refine ⟨125*m-25*d*r-10*d^2,r^2,?_,?_⟩
    · rw [sq,Int.mul_emod,hr]; decide
    · unfold V y
      rw [hX]
      push_cast
      field_simp
      ring
  have h0 := hl X V ⟨d,r,hr,hX⟩ hV (local_model hxy)
  have e' : x = 1 := by unfold X at h0; linarith
  exact_mod_cast (div_eq_one_iff_eq hr').mp e'

end FctCube15.CD

namespace FctCube15

theorem excludeCDLocal (h : CD.LocalBound)
    {s t z : ℤ} (hcand : CDCandidate s t z) : False :=
  excludeCDTrace (CD.reduce_local h) hcand

end FctCube15
