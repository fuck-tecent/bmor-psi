import Mathlib
import Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture.TrHits

/-
Use the quadratic prime-pair estimate from our local trace-zero matrix work.
The W-tricked restriction argument in TrRuRestrict adapts the community
Shao proof PrimeRestriction, blob 51673e1a93d7441d39c42b2dd9ce98adffcc14b6.
The prime weight lower bound in TrRuLower adapts its MainAssembly argument
using the Mathlib prime number theorem in arithmetic progressions.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/2736147910efe9353c2f34b3b09746003b4b3462/lean/Conjectures/Goldbach/Shao2014Density5over8VinogradovAndSharpness

Make the first diagonal entry negative and the last coordinate even.
Choose the first summand with upper diagonal 1 and determinant k.
The determinant of the second summand is a quadratic shift of k.
The shear ensures the local condition even when the target is singular.
-/

namespace Tr

theorem primeParabola (hh : QuadraticHits) (u : ℕ) (hu : 0 < u) (a c : ℤ)
    (he : Odd u ∨ Even (a+c)) : ∃ r k : ℤ, 0 < k ∧ k.natAbs.Prime ∧
      0 < ((u:ℤ)+1)*k+u*r^2+2*a*r+((u:ℤ)+1)*c-a^2 ∧
      (((u:ℤ)+1)*k+u*r^2+2*a*r+((u:ℤ)+1)*c-a^2).natAbs.Prime := by
  let D := 2*u*(u+1)
  obtain ⟨w,hw,hw'⟩ := hitSigned hh (u+1) (u*D) (by omega) (by dsimp [D]; positivity)
  obtain ⟨V,hv,hv',x,hx,_,p,hp,hp',hpW,hqW⟩ := choose_mod u hu a c he w hw
  obtain ⟨d,hd⟩ := hx
  let W := D*V^2
  let q := ((u:ℤ)+1)*p+u*x^2+2*a*x+((u:ℤ)+1)*c-a^2
  obtain ⟨n,t,hn,ht,hpt⟩ := hw' W (by dsimp [W,D]; exact Nat.succ_le_of_lt (by positivity))
      hv' p hp hp' hpW (2*d) q hqW
  let r := x+D*(V:ℤ)*t
  let k : ℤ := ((W*n+p:ℕ):ℤ)
  refine ⟨r,k,?_⟩
  have h2 : ((u:ℤ)+1)*k+u*r^2+2*a*r+((u:ℤ)+1)*c-a^2 =
      (W:ℤ)*((↑(u+1:ℕ):ℤ)*(n:ℤ)+(↑(u*D:ℕ):ℤ)*t^2+2*d*t)+q := by
    dsimp [r,k,q,W]
    push_cast
    linear_combination 2*(D:ℤ)*V*t*hd
  rw [h2]
  have hk : 0 < k := by dsimp only [k]; exact_mod_cast hn.pos
  exact ⟨hk,by simpa only [k,Int.natAbs_natCast] using hn,ht,hpt⟩

end Tr


namespace Hermitian
def det (a d x y : ℤ) := a*d - (x^2+x*y+y^2)
def P (a d x y : ℤ) := 0 < det a d x y ∧ (det a d x y).natAbs.Prime
def G (a d x y : ℤ) :=
  ∃ i j r s I J R S : ℤ, P i j r s ∧ P I J R S ∧
    i+I=a ∧ j+J=d ∧ r+R=x ∧ s+S=y

-- An integral shear and the symmetries of the Eisenstein norm.
theorem fromShear (a d x y : ℤ) (g : G (a+d+2*x+y) d (x+d) y) : G a d x y := by
  obtain ⟨i,j,r,s,I,J,R,S,h,k,e,f,b,c⟩ := g
  have inv (u v z w : ℤ) (p : P u v z w) : P (u+v-2*z-w) v (z-v) w := by
    unfold P
    rw [show det (u+v-2*z-w) v (z-v) w = det u v z w by unfold det; ring]
    exact p
  exact ⟨_,_,_,_,_,_,_,_,inv _ _ _ _ h, inv _ _ _ _ k, by omega, f, by omega, c⟩

theorem fromNeg (a d x y : ℤ) (g : G (-a) (-d) (-x) (-y)) : G a d x y := by
  obtain ⟨i,j,r,s,I,J,R,S,h,k,e,f,b,c⟩ := g
  have inv (u v z w : ℤ) (p : P u v z w) : P (-u) (-v) (-z) (-w) := by
    unfold P
    rw [show det (-u) (-v) (-z) (-w) = det u v z w by unfold det; ring]
    exact p
  exact ⟨_,_,_,_,_,_,_,_,inv _ _ _ _ h, inv _ _ _ _ k, by omega, by omega, by omega, by omega⟩

theorem fromSwap (a d x y : ℤ) (g : G d a x y) : G a d x y := by
  obtain ⟨i,j,r,s,I,J,R,S,h,k,e,f,b,c⟩ := g
  have inv (u v z w : ℤ) (p : P u v z w) : P v u z w := by
    unfold P
    rw [show det v u z w = det u v z w by unfold det; ring]
    exact p
  exact ⟨_,_,_,_,_,_,_,_,inv _ _ _ _ h, inv _ _ _ _ k, f,e,b,c⟩

theorem fromFlip (a d x y : ℤ) (g : G a d y x) : G a d x y := by
  obtain ⟨i,j,r,s,I,J,R,S,h,k,e,f,b,c⟩ := g
  have inv (u v z w : ℤ) (p : P u v z w) : P u v w z := by
    unfold P
    rw [show det u v w z = det u v z w by unfold det; ring]
    exact p
  exact ⟨_,_,_,_,_,_,_,_,inv _ _ _ _ h, inv _ _ _ _ k, e,f,c,b⟩

theorem fromReflect (a d x y : ℤ) (g : G a d (-x) (x+y)) : G a d x y := by
  obtain ⟨i,j,r,s,I,J,R,S,h,k,e,f,b,c⟩ := g
  have inv (u v z w : ℤ) (p : P u v z w) : P u v (-z) (z+w) := by
    unfold P
    rw [show det u v (-z) (z+w) = det u v z w by unfold det; ring]
    exact p
  exact ⟨_,_,_,_,_,_,_,_,inv _ _ _ _ h, inv _ _ _ _ k, e,f,by omega,by omega⟩

theorem onLine (hits : Tr.QuadraticHits) (u : ℕ) (hu : 0 < u) (d x v : ℤ)
    (hp : Odd u ∨ (Even x ∧ Even d)) : G (-(u:ℤ)) d x (2*v) := by
  let A := x + ((u:ℤ)+1)*v
  let C := 4*v^2 - d + 2*x*v + ((u:ℤ)+1)*v^2
  have par : Odd u ∨ Even (A+C) := by
    rcases hp with h|⟨⟨i,hi⟩,⟨j,hj⟩⟩
    · exact Or.inl h
    obtain ⟨t,ht⟩ := Int.even_mul_succ_self v
    right
    refine ⟨i-j+2*v^2+x*v+((u:ℤ)+1)*t,?_⟩
    unfold A C
    linear_combination hi - hj + ((u:ℤ)+1)*ht
  obtain ⟨r,k,hk,pk,hl,pl⟩ := Tr.primeParabola hits u hu A C par
  let z := k + (r^2 + r*(2*v) + (2*v)^2)
  refine ⟨1,z,r,2*v,-(u:ℤ)-1,d-z,x-r,0,?_,?_,by ring,by ring,by ring,by ring⟩
  · unfold P
    rw [show det 1 z r (2*v) = k by unfold det z; ring]
    exact ⟨hk,pk⟩
  · unfold P
    rw [show det (-(u:ℤ)-1) (d-z) (x-r) 0 =
        ((u:ℤ)+1)*k+u*r^2+2*A*r+((u:ℤ)+1)*C-A^2 by unfold det z A C; ring]
    exact ⟨hl,pl⟩
end Hermitian

namespace Hermitian

theorem negative (hits : Tr.QuadraticHits) (a d x y : ℤ) (ha : a < 0) (hy : Even y)
    (hp : Odd a ∨ (Even x ∧ Even d)) : G a d x y := by
  obtain ⟨v,hv⟩ := hy
  have H := onLine hits (-a).toNat (by omega) d x v (by
    simp only [Int.odd_iff,Nat.odd_iff,Int.even_iff] at hp ⊢
    omega)
  rwa [show (-(↑(-a).toNat) : ℤ) = a by omega, show 2*v = y by omega] at H

theorem line (hits : Tr.QuadraticHits) (a d x y : ℤ) (ha : a ≠ 0) (hy : Even y)
    (hp : Odd a ∨ (Even x ∧ Even d)) : G a d x y := by
  by_cases h : a < 0
  · exact negative hits a d x y h hy hp
  apply fromNeg
  apply negative hits _ _ _ _ (by omega) hy.neg
  simp only [Int.odd_iff,Int.even_iff] at hp ⊢
  omega

theorem oddPivot (hits : Tr.QuadraticHits) (a d x y : ℤ) (ha : Odd a) : G a d x y := by
  have ne : a ≠ 0 := by rw [Int.odd_iff] at ha; omega
  by_cases hy : Even y
  · exact line hits a d x y ne hy (Or.inl ha)
  by_cases hx : Even x
  · exact fromFlip a d x y (line hits a d y x ne hx (Or.inl ha))
  apply fromReflect
  exact line hits _ _ _ _ ne (by rw [Int.even_iff] at hx hy ⊢; omega) (Or.inl ha)

theorem all (hits : Tr.QuadraticHits) (a d x y : ℤ) : G a d x y := by
  obtain ha|ha := Int.even_or_odd a
  case inr => exact oddPivot hits _ _ _ _ ha
  obtain hd|hd := Int.even_or_odd d
  case inr => exact fromSwap a d x y (oddPivot hits _ _ _ _ hd)
  by_cases hy : Even y
  · by_cases hx : Even x
    · by_cases an : a ≠ 0
      · exact line hits _ _ _ _ an hy (Or.inr ⟨hx,hd⟩)
      by_cases dn : d ≠ 0
      · exact fromSwap a d x y (line hits _ _ _ _ dn hy (Or.inr ⟨hx,ha⟩))
      by_cases hn : a+d+2*x+y ≠ 0
      · exact fromShear a d x y (line hits _ _ _ _ hn hy (Or.inr ⟨hx.add hd,hd⟩))
      by_cases hw : a+d+2*y+x ≠ 0
      · exact fromFlip a d x y
          (fromShear a d y x (line hits _ _ _ _ hw hx (Or.inr ⟨hy.add hd,hd⟩)))
      refine ⟨1,2,0,0,-1,-2,0,0,by unfold P det; decide, by unfold P det; decide, ?_, ?_, ?_, ?_⟩ <;> omega
    · apply fromFlip
      apply fromShear
      apply oddPivot hits
      rw [Int.odd_iff]
      rw [Int.even_iff] at ha hd hx
      omega
  · apply fromShear
    apply oddPivot hits
    rw [Int.odd_iff]
    rw [Int.even_iff] at ha hd hy
    omega
end Hermitian


theorem Conjectures.Goldbach.AntoMatEisensteinHermitianAllspaceConjecture : (by
  classical
  exact
    let nmE : ℤ → ℤ → ℤ := fun x y => x ^ 2 + x * y + y ^ 2
    ∀ a d x y : ℤ,
      ∃ a₁ d₁ x₁ y₁ a₂ d₂ x₂ y₂ : ℤ,
        0 < a₁ * d₁ - nmE x₁ y₁ ∧ (a₁ * d₁ - nmE x₁ y₁).natAbs.Prime ∧
        0 < a₂ * d₂ - nmE x₂ y₂ ∧ (a₂ * d₂ - nmE x₂ y₂).natAbs.Prime ∧
        a₁ + a₂ = a ∧ d₁ + d₂ = d ∧ x₁ + x₂ = x ∧ y₁ + y₂ = y) := by
  dsimp only
  intro a d x y
  obtain ⟨i,j,r,s,I,J,R,S,⟨hp,hp'⟩,⟨hq,hq'⟩,e,f,b,c⟩ :=
    Hermitian.all Tr.primeHits a d x y
  exact ⟨i,j,r,s,I,J,R,S,hp,hp',hq,hq',e,f,b,c⟩
