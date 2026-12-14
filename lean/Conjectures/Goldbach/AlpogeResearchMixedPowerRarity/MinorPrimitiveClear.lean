import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions.RowFields

/- MixDefs -/
section

noncomputable section
namespace MixPow

abbrev Slot := Fin 3
abbrev Col := Fin 3 ⊕ Fin 3
abbrev Index := Option Col

structure Rep (n : ℕ) (a b : Slot → ℕ) : Prop where
  ha : ∀ i, 0 < a i
  hb : ∀ i, 0 < b i
  cop : ∀ i, (a i).Coprime (b i)
  eqn : ∀ i, a i ^ 2 + b i ^ 3 = n
  inj : Function.Injective a

abbrev mordell {K : Type*} [Field K] (n : K) : WeierstrassCurve.Affine K :=
  ⟨0, 0, 0, 0, n⟩

abbrev EP {K : Type*} [Field K] (n : K) := (mordell n).Point

namespace Ell

def f0 {R : Type*} [CommRing R] (A B C D : R) : R := (A*D-B*C)^2

def f1 {R : Type*} [CommRing R] (n A B C D : R) : R :=
  2*(A*C*(A*D+B*C)+2*n*B^2*D^2)

def f2 {R : Type*} [CommRing R] (n A B C D : R) : R :=
  (A*C)^2-4*n*B*D*(A*D+B*C)

end Ell
end MixPow

end

end

/- ChartDefs -/
section

noncomputable section
namespace MixPow

open MvPolynomial

def coords {R : Type} [CommRing R] (n : R) (a b : Slot → R) : Index → R :=
  fun j => j.elim n (Sum.elim a b)

def pack (n : ℕ) (a b : Slot → ℕ) : Index → ℚ :=
  coords (n : ℚ) (fun i => a i) (fun i => b i)

def Valid (X : ℕ) (x : Index → ℚ) : Prop :=
  ∃ (n : ℕ) (a b : Slot → ℕ), 1 ≤ n ∧ n ≤ X ∧ Rep n a b ∧ x = pack n a b

variable {ι : Type} {R : Type} [CommRing R]

abbrev Eqns (ι R : Type) [CommRing R] := Col → MvPolynomial (Option ι) R

def ins (z : R) (t : ι → R) : Option ι → R := fun j => j.elim z t

structure Regular (f : Eqns ι R) (t : ι → R) (z : Col → R) : Prop where
  zero : ∀ j, eval (ins (z j) t) (f j) = 0
  nz : ∀ j, eval (ins (z j) t) (pderiv none (f j)) ≠ 0

variable {K : Type} [Field K]

def tangent (f : Eqns ι K) (t : ι → K) (z : Col → K) : Matrix ι Col K :=
  Matrix.of fun k j => -eval (ins (z j) t) (pderiv (some k) (f j)) /
    eval (ins (z j) t) (pderiv none (f j))

def Normal (a b u : Slot → R) (Z : Matrix ι Col R) : Prop :=
  ∀ k, (∑ i, u i * (2 * b i * Z k (.inl i) - 3 * a i * Z k (.inr i))) = 0

abbrev cols {R : Type} (x : Index → R) : Col → R := fun j => x (some j)

abbrev proj {R : Type} (s : Finset Index) (x : Index → R) : ↥s → R := fun j => x j.val

def chart (s : Finset Index) (f : Eqns ↥s K) (x : Index → K) :=
  tangent f (proj s x) (cols x)

def rad (X : ℕ) : ℕ := ⌈3*(X:ℝ)^(1/6:ℝ)⌉₊

def Bad (X : ℕ) (s : Finset Index) (f : Eqns ↥s ℚ) (x : Index → ℚ) : Prop :=
  ∃ u : Slot → ℤ, u ≠ 0 ∧ (∀ i, |u i| ≤ (rad X : ℤ)) ∧
    Normal (fun i => x (some (.inl i))) (fun i => x (some (.inr i))) (fun i => (u i : ℚ))
      (chart s f x)

end MixPow

end

end

/- MinorDefs -/
section

noncomputable section
namespace MixPow

variable {K : Type} [Field K]

structure Adapted (s : Finset Index) (k₀ : ↥s) (x : Index → K) (Z : Matrix ↥s Col K) : Prop where
  slot : ∀ (k j : ↥s) (c : Col), j.val = some c → Z k c = if k = j then 1 else 0
  chain : ∀ (k : ↥s) (i : Slot),
    2 * x (some (.inl i)) * Z k (.inl i) + 3 * x (some (.inr i)) ^ 2 * Z k (.inr i) =
      if k = k₀ then 1 else 0

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Primitive (Z : Matrix ι Col ℚ) (D : ℤ) (Δ : (ι → Col) → ℤ) : Prop where
  nonzero : D ≠ 0
  ratio : ∀ J, (Z.submatrix id J).det = (Δ J : ℚ) / D
  cop : ∀ p : ℕ, p.Prime → ∃ J, ¬(p:ℤ) ∣ Δ J

def High (X : ℕ) (x : Index → ℚ) (Δ : (ι → Col) → ℤ) : Prop :=
  ∃ J, (1/(6:ℝ)^13)*(X:ℝ)^(-(1/2:ℝ)) * (∏ i,(x (some (J i)) : ℝ)) ≤ |(Δ J:ℝ)|

end MixPow

end

end

/- MinorPrimitiveFrame -/
section

/-! The column for the parameter differential is an integral combination
of two original columns at every valid point. -/

namespace MixPow.Adapted

variable {K : Type} [Field K] {s : Finset Index} {k₀ : ↥s} {x : Index → K}
    {Z : Matrix ↥s Col K}

theorem unit_minors (h : Adapted s k₀ x Z) (hk : k₀.val = none) :
    ∃ J J' : ↥s → Col,
      2 * x (some (.inl 0)) * (Z.submatrix id J).det +
      3 * x (some (.inr 0)) ^ 2 * (Z.submatrix id J').det = 1 := by
  let I : Matrix ↥s ↥s K := 1
  let pick (c : Col) (j : ↥s) := j.val.getD c
  let v (c : Col) (i : ↥s) := Z i c
  have he (c : Col) : I.updateCol k₀ (v c) = Z.submatrix id (pick c) := by
    ext i j
    by_cases hj : j = k₀
    · subst j
      simp [v,pick,hk]
    · rw [Matrix.updateCol_ne hj]
      have hx : j.val = some (pick c j) := by
        cases hh : j.val with
        | none => exact (hj (Subtype.ext (hh.trans hk.symm))).elim
        | some t => simp [pick,hh]
      rw [Matrix.submatrix_apply, id_eq, h.slot i j _ hx]
      exact Matrix.one_apply
  have hcol : I.updateCol k₀
      ((2 * x (some (.inl 0))) • v (.inl 0) +
        (3 * x (some (.inr 0)) ^ 2) • v (.inr 0)) = I := by
    ext i j
    by_cases hj : j = k₀
    · subst j
      simpa [v,I,Matrix.one_apply] using h.chain i 0
    · rw [Matrix.updateCol_ne hj]
  refine ⟨pick (.inl 0),pick (.inr 0),?_⟩
  have hdet := congrArg Matrix.det hcol
  rw [Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
    Matrix.det_updateCol_smul, he, he] at hdet
  exact hdet.trans Matrix.det_one

theorem nonzero_minor (h : Adapted s k₀ x Z) (hk : k₀.val = none) :
    ∃ J : ↥s → Col, (Z.submatrix id J).det ≠ 0 := by
  obtain ⟨J,J',he⟩ := h.unit_minors hk
  by_contra! hz
  simp [hz J,hz J'] at he

theorem card_le (h : Adapted s k₀ x Z) (hk : k₀.val = none) : s.card ≤ 6 := by
  obtain ⟨J,hJ⟩ := h.nonzero_minor hk
  have hji : Function.Injective J := by
    intro i j he
    by_contra hne
    exact hJ (Matrix.det_zero_of_column_eq hne fun k => by simp [he])
  simpa [Col] using Fintype.card_le_of_injective J hji

end MixPow.Adapted

end

/- MinorPrimitiveClear -/
section

/-! Clearing a finite family of denominators by the least common multiple.
A two-term integral combination equal to one rules out any common prime. -/

namespace MixPow
open Finset BLHeight

private theorem den_cancel {p d : ℕ} (hp : 0 < p) (hd : 0 < d) (q : ℚ) (u : ℤ)
    (h : ((p*d:ℕ):ℚ) * q = u) (hu : (p:ℤ) ∣ u) :
    q.den ∣ d := by
  obtain ⟨z,rfl⟩ := hu
  push_cast at h
  rw [mul_assoc] at h
  have he : q = Rat.divInt z (d:ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast]
    apply (eq_div_iff (Nat.cast_ne_zero.mpr hd.ne')).mpr
    rw [mul_comm]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne') h
  rw [he]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

theorem clear_primitive {ι : Type} [Fintype ι] (f : ι → ℚ) {M : ℕ}
    (h : ∀ i, Within M (f i))
    (hunit : ∃ A B : ℤ, ∃ i j, (A:ℚ) * f i + (B:ℚ) * f j = 1) :
    ∃ D : ℤ, ∃ Δ : ι → ℤ, D ≠ 0 ∧ (∀ i, f i = (Δ i : ℚ) / D) ∧
      (∀ p : ℕ, p.Prime → ∃ i, ¬ (p:ℤ) ∣ Δ i) ∧
      D.natAbs ≤ M ^ Fintype.card ι ∧ ∀ i, (Δ i).natAbs ≤ M ^ Fintype.card ι * M := by
  classical
  let D := univ.lcm (fun i => (f i).den)
  have hD : D ≠ 0 := lcm_ne_zero_iff.mpr fun i _ => (f i).den_nz
  have hdiv (i : ι) : (f i).den ∣ D := dvd_lcm (f:=fun i => (f i).den) (mem_univ i)
  choose u hu using hdiv
  let Δ (i : ι) : ℤ := (u i:ℤ)*(f i).num
  have he (i : ι) : (D:ℚ) * f i = Δ i := by
    rw [hu i]
    simp only [Δ,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
    rw [mul_comm _ (u i:ℚ), mul_assoc,Rat.den_mul_eq_num]
  have hb : D ≤ M ^ Fintype.card ι := by
    refine (Nat.le_of_dvd (show 0 < ∏ i, (f i).den from
      prod_pos fun i _ => (f i).den_pos) (lcm_dvd_prod _ _)).trans ?_
    simpa only [card_univ] using prod_le_pow_card univ (fun i => (f i).den) M
      (fun i _ => (h i).2)
  refine ⟨D,Δ,Nat.cast_ne_zero.mpr hD,?_,?_,by simpa using hb,?_⟩
  · intro i
    rw [Int.cast_natCast,eq_div_iff (Nat.cast_ne_zero.mpr hD),mul_comm,he]
  · intro p hp
    by_contra! hbad
    obtain ⟨A,B,i,j,hij⟩ := hunit
    have hsum : A * Δ i + B * Δ j = (D:ℤ) := by
      apply Int.cast_injective (α:=ℚ)
      push_cast
      rw [← he i,← he j]
      linear_combination (D:ℚ) * hij
    have hpd : p ∣ D := by
      apply Int.natCast_dvd_natCast.mp
      rw [← hsum]
      exact dvd_add (dvd_mul_of_dvd_right (hbad i) _) (dvd_mul_of_dvd_right (hbad j) _)
    obtain ⟨d,hd⟩ := hpd
    have hd' : 0 < d := Nat.pos_of_ne_zero (by intro hd0; simp [hd0] at hd; exact hD hd)
    have hDd : D ∣ d := by
      apply Finset.lcm_dvd
      intro t _
      exact den_cancel hp.pos hd' (f t) (Δ t) (by rw [← hd,he]) (hbad t)
    have hlt : d < D := by
      rw [hd]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hd'
    exact hlt.not_ge (Nat.le_of_dvd hd' hDd)
  · intro i
    have hui : u i ≤ D := by
      rw [hu i]
      exact Nat.le_mul_of_pos_left _ (f i).den_pos
    unfold Δ
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (hui.trans hb) (h i).1

end MixPow

end
