import Mathlib

namespace Conjectures.Goldbach.AgfMatSltwoPlusPrimeDetIffNonzero_aux

def Good (a b c d : ℤ) : Prop :=
  ∃ x y z t : ℤ, ∃ p : ℕ, p.Prime ∧ x*t-y*z = 1 ∧
    (a-x)*(d-t)-(b-y)*(c-z) = (p : ℤ)

theorem flipGood {a b c d : ℤ} (h : Good a c b d) : Good a b c d := by
  obtain ⟨x,y,z,t,p,hp,hu,hx⟩ := h
  exact ⟨x,z,y,t,p,hp,by rwa [mul_comm z y],by rwa [mul_comm (b-z) (c-y)]⟩

theorem liftGood {a b c d : ℤ} (k : ℤ)
    (h : Good (b-a*k) (-a) (d-c*k) (-c)) : Good a b c d := by
  obtain ⟨x,y,z,t,p,hp,hu,hx⟩ := h
  refine ⟨-y,x-k*y,-t,z-k*t,p,hp,?_,?_⟩
  · rw [← hu]
    ring
  · rw [← hx]
    ring

theorem pivot (a b c d : ℤ) (ha : a ≠ 0) : Good a b c d := by
  induction hn : a.natAbs using Nat.strong_induction_on generalizing a b c d with
  | ind n ih =>
    have step (u v : ℤ) (hu : ¬ a ∣ u) : Good a u v d := by
      apply liftGood (u / a)
      rw [← Int.emod_def]
      have hne : u % a ≠ 0 := fun e => hu (Int.dvd_of_emod_eq_zero e)
      have hlt : (u % a).natAbs < n := by
        have h1 := Int.emod_lt u ha
        have h2 := Int.emod_nonneg u ha
        omega
      exact ih _ hlt _ _ _ _ hne rfl
    by_cases hb : a ∣ b
    · by_cases hc : a ∣ c
      · obtain ⟨m,rfl⟩ := hb
        obtain ⟨s,rfl⟩ := hc
        obtain ⟨p,hp,_,he⟩ := Nat.exists_prime_gt_modEq_one 0 (Int.natAbs_ne_zero.mpr ha)
        have hd : a ∣ (p : ℤ) - 1 := Int.natAbs_dvd.mp (by simpa using he.symm.dvd)
        obtain ⟨k,hk⟩ := hd
        refine ⟨0,1,-1,d-a*m*s-m+s-k,p,hp,by norm_num,?_⟩
        linear_combination -hk
      · exact flipGood (step c b hc)
    · exact step b c hb

theorem allGood (a b c d : ℤ) (hne : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) :
    Good a b c d := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · apply flipGood
      apply liftGood 0
      by_cases hc : c = 0
      · apply flipGood
        apply liftGood 0
        apply pivot
        simpa [ha,hb,hc] using hne
      · apply pivot
        simpa using hc
    · apply liftGood 0
      apply pivot
      simpa using hb
  · exact pivot a b c d ha

end Conjectures.Goldbach.AgfMatSltwoPlusPrimeDetIffNonzero_aux

open Conjectures.Goldbach.AgfMatSltwoPlusPrimeDetIffNonzero_aux

theorem Conjectures.Goldbach.AgfMatSltwoPlusPrimeDetIffNonzero : (by
  classical
  exact ∀ A : Matrix (Fin 2) (Fin 2) ℤ,
    (A ≠ 0 ↔
      ∃ U X : Matrix (Fin 2) (Fin 2) ℤ,
        U.det = 1 ∧ 0 < X.det ∧ X.det.natAbs.Prime ∧ U + X = A)) := by
  intro A
  constructor
  · intro hA
    have hn : ¬ (A 0 0 = 0 ∧ A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 1 1 = 0) := by
      rintro ⟨h₁,h₂,h₃,h₄⟩
      apply hA
      ext i j
      fin_cases i <;> fin_cases j <;> assumption
    obtain ⟨x,y,z,t,p,hp,hu,hx⟩ := allGood _ _ _ _ hn
    let U : Matrix (Fin 2) (Fin 2) ℤ := !![x,y;z,t]
    have hdet : (A-U).det = (p : ℤ) := by
      rw [Matrix.det_fin_two]
      exact hx
    refine ⟨U,A-U,?_,?_,?_,add_sub_cancel _ _⟩
    · rw [Matrix.det_fin_two]
      exact hu
    · rw [hdet]
      exact_mod_cast hp.pos
    · simpa only [hdet,Int.natAbs_natCast] using hp
  · rintro ⟨U,X,hu,_,hp,he⟩ hA
    rw [hA] at he
    have hx : X = -U := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
    rw [hx,Matrix.det_neg,hu] at hp
    norm_num at hp
