import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases


namespace TwoDistinct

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

end TwoDistinct

namespace DistinctPrimes

theorem factor (n : ℕ) (hn : n % 4 = 3) : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hp : n.Prime
    · exact ⟨n,hp,hn,dvd_refl _⟩
    obtain ⟨a,b,ha,hb,h⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hp
    rw [← h,Nat.mul_mod] at hn
    have hab : a % 4 = 3 ∨ b % 4 = 3 := by
      by_contra! he
      have hx : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 := by omega
      rcases hx with e|e|e <;> rw [e] at hn <;> omega
    rcases hab with hx|hx
    · obtain ⟨p,hp,hm,hd⟩ := ih a ha hx
      exact ⟨p,hp,hm,dvd_trans hd ⟨b,h.symm⟩⟩
    obtain ⟨p,hp,hm,hd⟩ := ih b hb hx
    exact ⟨p,hp,hm,dvd_trans hd ⟨a,by rw [mul_comm,h]⟩⟩

theorem many : Set.Infinite {p : ℕ | p.Prime ∧ p % 4 = 3} := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  have hf := Nat.factorial_pos n
  obtain ⟨p,hp,hm,hd⟩ := factor (4*n.factorial-1) (by omega)
  refine ⟨p,⟨hp,hm⟩,?_⟩
  by_contra! h
  have h1 := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h) 4) hd
  rw [show 4*n.factorial-(4*n.factorial-1)=1 by omega] at h1
  exact hp.ne_one (Nat.eq_one_of_dvd_one h1)

theorem choice (a : GaussianInt) (ha : a ≠ 0) :
    ∃ p t : GaussianInt, Prime (a*t+p) ∧ Prime p ∧ ¬Associated (a*t+p) p := by
  have hn : a.norm ≠ 0 := mt (Zsqrtd.norm_eq_zero_iff (by decide) a).mp ha
  let N := a.norm.natAbs
  haveI : NeZero N := ⟨Int.natAbs_ne_zero.mpr hn⟩
  obtain ⟨p,⟨hp,hp3⟩,q,⟨hq,hq3⟩,hne,h⟩ :=
    many.exists_ne_map_eq_of_mapsTo
      (f:=fun p : ℕ => (p:ZMod N)) (fun _ _ => Set.mem_univ _) Set.finite_univ
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have he : a.norm ∣ (q:ℤ)-p := Int.natAbs_dvd.mp
    ((ZMod.intCast_eq_intCast_iff (p:ℤ) (q:ℤ) N).mp (by push_cast;exact h)).dvd
  obtain ⟨t,ht⟩ := he
  have e : a*(star a * (t:GaussianInt)) + p = q := by
    have hs := congrArg (fun v : ℤ => (v:GaussianInt)) ht
    push_cast at hs
    rw [Zsqrtd.norm_eq_mul_conj] at hs
    rw [← mul_assoc,← hs,sub_add_cancel]
  refine ⟨p,star a * (t:GaussianInt),?_⟩
  rw [e]
  refine ⟨GaussianInt.prime_of_nat_prime_of_mod_four_eq_three q hq3,
    GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3,?_⟩
  intro hA
  obtain ⟨u,hu⟩ := hA.dvd
  have hd : q ∣ p := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨u.re,?_⟩
    simpa [Zsqrtd.re_mul] using congrArg Zsqrtd.re hu
  exact hne (hp.eq_one_or_self_of_dvd _ hd |>.resolve_left hq.ne_one).symm

end DistinctPrimes

theorem Conjectures.Goldbach.AgfMatGaussianNonassociatePrimeDetIffNonzero : (by
  classical
  exact ∀ A : Matrix (Fin 2) (Fin 2) GaussianInt,
    (A ≠ 0 ↔
      ∃ X Y : Matrix (Fin 2) (Fin 2) GaussianInt,
        Prime X.det ∧ Prime Y.det ∧ ¬ Associated X.det Y.det ∧ X + Y = A)) := by
  intro A
  constructor
  · intro h
    let R := fun p q : GaussianInt => Prime p ∧ Prime q ∧ ¬Associated p q
    have hn : A 0 0 ≠ 0 ∨ A 0 1 ≠ 0 ∨ A 1 0 ≠ 0 ∨ A 1 1 ≠ 0 := by
      by_contra! he
      apply h
      apply Matrix.ext;intro i j
      fin_cases i <;> fin_cases j <;> simp [he.1,he.2.1,he.2.2.1,he.2.2.2]
    obtain ⟨X,Y,⟨hx,hy,hd⟩,he⟩ := TwoDistinct.build R A
      (TwoDistinct.reduce R DistinctPrimes.choice _ _ _ _ hn)
    exact ⟨X,Y,hx,hy,hd,he⟩
  · rintro ⟨X,Y,_,_,hn,rfl⟩ h
    have he : X = -Y := eq_neg_of_add_eq_zero_left h
    apply hn
    rw [he,Matrix.det_neg]
    simp
