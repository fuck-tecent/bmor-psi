import Conjectures.Goldbach.FctCube15.CDFifth
import Conjectures.Goldbach.FctCube15.CDLocal

namespace FctCube15.CD

open Polynomial

def Div2 (n : ℕ) (x : ℚ) : Prop := x = 0 ∨ (n:ℤ) ≤ padicValRat 2 x

def PD (n : ℕ) (p : ℚ[X]) : Prop := ∀ k, Div2 n (p.coeff k)

def Good (U V : ℚ[X]) : Prop :=
  U.Monic ∧ U.natDegree = 2 ∧ PD 1 (U-X^2) ∧ PD 1 V

def Step (U L G H D : ℚ[X]) : Prop :=
  H.Monic ∧ H.natDegree=2 ∧ PD 1 (H-X^2) ∧ L.natDegree ≤ 3 ∧ PD 1 L ∧
  G.natDegree ≤ 1 ∧ PD 1 (G-X) ∧ G.coeff 1=1 ∧ L.coeff 0=125*G.coeff 0 ∧
  D.natDegree ≤ 2 ∧ PD 1 (D-1) ∧ X*D=A*G-L ∧ U*H^2=X^4*G^2+L*D

namespace Div2

variable {x y : ℚ} {m n : ℕ}

theorem zero (n : ℕ) : Div2 n 0 := .inl rfl

theorem one : Div2 0 1 := .inr (by simp)

theorem int (a : ℤ) : Div2 0 a := .inr (by simp)

theorem nat (a : ℕ) : Div2 0 a := .inr (by simp)

theorem two : Div2 1 2 := by
  right
  simpa using (padicValRat.self (by decide : 1 < 2)).ge

theorem weaken (hx : Div2 n x) (h : m ≤ n) : Div2 m x :=
  hx.imp_right (fun hh => le_trans (Int.ofNat_le.mpr h) hh)

theorem integral (hx : Div2 n x) : Div2 0 x := hx.weaken (Nat.zero_le _)

theorem neg (hx : Div2 n x) : Div2 n (-x) := by simpa [Div2] using hx

theorem add (hx : Div2 n x) (hy : Div2 n y) : Div2 n (x+y) := by
  rcases hx with hx|hx
  · simpa [hx] using hy
  rcases hy with hy|hy
  · simpa [hy] using (show Div2 n x from .inr hx)
  by_cases he : x+y=0
  · exact .inl he
  exact .inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add he))

theorem sub (hx : Div2 n x) (hy : Div2 n y) : Div2 n (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hx : Div2 m x) (hy : Div2 n y) : Div2 (m+n) (x*y) := by
  by_cases hx' : x = 0
  · exact .inl (by rw [hx',zero_mul])
  by_cases hy' : y = 0
  · exact .inl (by rw [hy',mul_zero])
  right
  rw [padicValRat.mul hx' hy', Nat.cast_add]
  exact add_le_add (Or.resolve_left hx hx') (Or.resolve_left hy hy')

theorem left (hx : Div2 n x) (hy : Div2 0 y) : Div2 n (x*y) :=
  hx.mul hy

theorem right (hx : Div2 0 x) (hy : Div2 n y) : Div2 n (x*y) := by
  rw [mul_comm]
  exact hy.left hx

theorem odd (h : Div2 1 (x-1)) : x ≠ 0 ∧ Div2 0 x⁻¹ := by
  have hi : Div2 0 x := by simpa using h.integral.add one
  have hx : ¬ Div2 1 x := by
    intro hh
    have hx' : Div2 1 1 := by simpa using hh.sub h
    simp [Div2] at hx'
  have h0 : x ≠ 0 := fun e => hx (.inl e)
  have ht : padicValRat 2 x < 1 := by
    by_contra! hf
    exact hx (.inr (by simpa using hf))
  exact ⟨h0,.inr (by rw [padicValRat.inv]; omega)⟩

theorem even {x : ℚ} (h : EvenRat x) : Div2 1 x := by
  obtain ⟨a,b,hb,rfl⟩ := h
  rw [div_eq_mul_inv]
  have he : padicValInt 2 b = 0 := padicValInt.eq_zero_of_not_dvd (by omega)
  exact (two.left (int a)).left (.inr (by rw [padicValRat.inv,padicValRat.of_int,he]; norm_num))

theorem all_eq_zero (h : ∀ n : ℕ, Div2 (n+1) x) : x=0 := by
  by_contra hx
  have H := Or.resolve_left (h (padicValRat 2 x).toNat) hx
  omega

end Div2

namespace PD

variable {p q : ℚ[X]} {x : ℚ} {m n : ℕ}

theorem zero (n : ℕ) : PD n 0 := by intro k; rw [coeff_zero]; exact Div2.zero _

theorem const (hx : Div2 n x) : PD n (C x) := by
  intro k
  rw [coeff_C]
  split
  · exact hx
  · exact Div2.zero _

theorem one : PD 0 1 := by simpa using const Div2.one

theorem xp (d : ℕ) : PD 0 (X^d) := by
  intro k
  rw [coeff_X_pow]
  split
  · exact Div2.one
  · exact Div2.zero _

theorem var : PD 0 X := by simpa using xp 1

theorem weaken (hp : PD n p) (h : m ≤ n) : PD m p := fun i => (hp i).weaken h

theorem integral (hp : PD n p) : PD 0 p := hp.weaken (Nat.zero_le _)

theorem neg (hp : PD n p) : PD n (-p) := by intro i; rw [coeff_neg]; exact (hp i).neg

theorem add (hp : PD n p) (hq : PD n q) : PD n (p+q) := by
  intro i
  rw [coeff_add]
  exact (hp i).add (hq i)

theorem sub (hp : PD n p) (hq : PD n q) : PD n (p-q) := by
  intro i
  rw [coeff_sub]
  exact (hp i).sub (hq i)

theorem mul (hp : PD m p) (hq : PD n q) : PD (m+n) (p*q) := by
  intro i
  rw [coeff_mul]
  suffices ∀ s : Finset (ℕ × ℕ), Div2 (m+n) (∑ a ∈ s, p.coeff a.1 * q.coeff a.2) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Div2.zero _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hp _).mul (hq _)).add ih

theorem left (hp : PD n p) (hq : PD 0 q) : PD n (p*q) :=
  hp.mul hq

theorem right (hp : PD 0 p) (hq : PD n q) : PD n (p*q) := by
  rw [mul_comm]
  exact hq.left hp

end PD

end FctCube15.CD
