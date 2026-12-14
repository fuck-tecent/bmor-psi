import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith


namespace TwoDet

variable {F : Type} [EuclideanDomain F] (R : F → F → Prop)

def good (a b c d : F) := ∃ x y z w : F,
  R (x*w-y*z) ((a-x)*(d-w)-(b-y)*(c-z))

theorem turn {a b c d : F} (q : F)
    (h : good R (b-a*q) (-a) (d-c*q) (-c)) : good R a b c d := by
  obtain ⟨x,y,z,w,h⟩ := h
  refine ⟨-y,x-y*q,-w,z-w*q,?_⟩
  convert h using 1 <;> ring

theorem swap {a b c d : F} (h : good R a c b d) : good R a b c d := by
  obtain ⟨x,y,z,w,h⟩ := h
  refine ⟨x,z,y,w,?_⟩
  convert h using 1 <;> ring

theorem shear {a d : F} (p q : F)
    (h : good R a 0 0 (d-(a*p)*q)) : good R a (a*q) (a*p) d := by
  obtain ⟨x,y,z,w,h⟩ := h
  refine ⟨x,y+x*q,z+x*p,w+y*p+(z+x*p)*q,?_⟩
  convert h using 1 <;> ring

theorem pivot (hr : ∀ a : F, a ≠ 0 → ∃ p t : F, R (a*t+p) p)
    (a b c d : F) (ha : a ≠ 0) : good R a b c d := by
  induction a using (EuclideanDomain.r_wellFounded (R:=F)).induction generalizing b c d with
  | h a ih =>
    by_cases hb : b % a = 0
    · by_cases hc : c % a = 0
      · obtain ⟨q,rfl⟩ := EuclideanDomain.mod_eq_zero.mp hb
        obtain ⟨p,rfl⟩ := EuclideanDomain.mod_eq_zero.mp hc
        obtain ⟨u,v,h⟩ := hr a ha
        apply shear R p q
        refine ⟨a,1,-u,v,?_⟩
        convert h using 1 <;> ring
      · apply swap R
        apply turn R (c/a)
        rw [show c-a*(c/a)=c % a from sub_eq_of_eq_add (EuclideanDomain.mod_add_div c a).symm]
        exact ih _ (EuclideanDomain.remainder_lt c ha) _ _ _ hc
    · apply turn R (b/a)
      rw [show b-a*(b/a)=b % a from sub_eq_of_eq_add (EuclideanDomain.mod_add_div b a).symm]
      exact ih _ (EuclideanDomain.remainder_lt b ha) _ _ _ hb

theorem reduce (hr : ∀ a : F, a ≠ 0 → ∃ p t : F, R (a*t+p) p)
    (a b c d : F) (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) : good R a b c d := by
  rcases hn with h|h|h|h
  · exact pivot R hr _ _ _ _ h
  · apply turn R 0
    exact pivot R hr _ _ _ _ (by simpa using h)
  · apply swap R
    apply turn R 0
    exact pivot R hr _ _ _ _ (by simpa using h)
  · apply turn R 0
    apply swap R
    apply turn R 0
    exact pivot R hr _ _ _ _ (by simpa using h)

theorem build (A : Matrix (Fin 2) (Fin 2) F)
    (h : good R (A 0 0) (A 0 1) (A 1 0) (A 1 1)) :
    ∃ X Y : Matrix (Fin 2) (Fin 2) F, R X.det Y.det ∧ X + Y = A := by
  obtain ⟨x,y,z,w,he⟩ := h
  refine ⟨!![x,y;z,w],A-!![x,y;z,w],?_,add_sub_cancel _ _⟩
  rw [Matrix.det_fin_two_of,Matrix.det_fin_two]
  simp only [Matrix.sub_apply]
  exact he

end TwoDet

theorem Conjectures.Goldbach.AgfMatGaussianDimTwoPrimeDetTheorem : (by
  classical
  exact ∀ A : Matrix (Fin 2) (Fin 2) GaussianInt,
    ∃ X Y : Matrix (Fin 2) (Fin 2) GaussianInt,
      Prime X.det ∧ Prime Y.det ∧ X + Y = A) := by
  intro A
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : Prime (3:GaussianInt) := by
    simpa using GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)
  let R := fun p q : GaussianInt => Prime p ∧ Prime q
  have h : TwoDet.good R (A 0 0) (A 0 1) (A 1 0) (A 1 1) := by
    by_cases hn : A 0 0 ≠ 0 ∨ A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 1 1 ≠ 0
    · apply TwoDet.reduce R _ _ _ _ _ hn
      intro a _
      exact ⟨3,0,by simpa [R] using hp⟩
    push Not at hn
    obtain ⟨h1,h2,h3,h4⟩ := hn
    exact ⟨0,1,-3,0,by simp [R,h1,h2,h3,h4,hp]⟩
  obtain ⟨X,Y,⟨h1,h2⟩,h3⟩ := TwoDet.build R A h
  exact ⟨X,Y,h1,h2,h3⟩
