import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.WrapCore
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.MomentSignedDefs

/-! Restrict the short average to each choice of integer representatives. -/

noncomputable section
namespace ShortAP.Wrap
open Finset Directional Lift
open scoped BigOperators Classical

variable {q d a b : ℕ}

abbrev Shape (q d a b : ℕ) := (Fin d → ZMod q) → Fin (a+b+1) → ZMod q

structure Layout (z : ZMod q) (A : Vec d → Vec a) (B : Vec d → Vec b)
    (g : Shape q d a b) where
  smallA : Small q A
  smallB : Small q B
  key : (Unit ⊕ Fin a ⊕ Fin b) ≃ Fin (a+b+1)
  zero : key (.inl ()) = 0
  center : ∀ l, g (residues q l) 0 = z
  sideA : ∀ l i, g (residues q l) (key (.inr (.inl i))) = z + (A l i : ZMod q)
  sideB : ∀ l i, g (residues q l) (key (.inr (.inr i))) = z + (B l i : ZMod q)

variable {z : ZMod q} {A : Vec d → Vec a} {B : Vec d → Vec b} {g : Shape q d a b}

theorem prod_erase (e : Layout z A B g) (l : Vec d) (v : ZMod q → ℝ) :
    (∏ j ∈ univ.erase 0, v (g (residues q l) j)) =
      (∏ i, v (z + (A l i : ZMod q))) * (∏ i, v (z + (B l i : ZMod q))) := by
  let h (j : Fin (a+b+1)) := if j = 0 then 1 else v (g (residues q l) j)
  have hA (i) : h (e.key (.inr (.inl i))) = v (z + (A l i : ZMod q)) := by
    have hne : e.key (.inr (.inl i)) ≠ 0 := by
      rw [← e.zero]
      exact e.key.injective.ne (by simp)
    simp only [h, ite_eq_right hne, e.sideA]
  have hB (i) : h (e.key (.inr (.inr i))) = v (z + (B l i : ZMod q)) := by
    have hne : e.key (.inr (.inr i)) ≠ 0 := by
      rw [← e.zero]
      exact e.key.injective.ne (by simp)
    simp only [h, ite_eq_right hne, e.sideB]
  calc
    _ = ∏ j ∈ univ.erase 0, h j := by
      exact prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm
    _ = ∏ j, h j := by
      rw [← prod_erase_mul univ h (mem_univ 0), show h 0 = 1 by simp [h], mul_one]
    _ = ∏ t, h (e.key t) := (e.key.prod_comp h).symm
    _ = _ := by
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
      simp only [Fintype.prod_unique, e.zero,
        show h 0 = 1 by simp [h], one_mul, hA, hB]

def mask (z : ZMod q) (A : Vec d → Vec a) (B : Vec d → Vec b)
    (g : Shape q d a b) (t : Tags a b) (l : Vec d) : Prop :=
  (tag z A l, tag z B l) = t ∧ loss g (residues q l) = 0 ∧ Active z A l ∧ Active z B l

theorem mask_nice (e : Layout z A B g) (t : Tags a b) (l : Vec d) (h : mask z A B g t l) :
    nice (shift q A t.1) (shift q B t.2) l := by
  let c : Unit ⊕ Fin a ⊕ Fin b → ℤ :=
    Sum.elim (fun _ => 0) (Sum.elim (shift q A t.1 l) (shift q B t.2 l))
  have he (i) : g (residues q l) (e.key i) = z + (c i : ZMod q) := by
    rcases i with ⟨⟩ | (i | i)
    · simp [e.zero, e.center, c]
    · simp [c, e.sideA, cast_shift]
    · simp [c, e.sideB, cast_shift]
  have hi := (loss_eq_zero_iff_injective g (residues q l)).mp h.2.1
  change Function.Injective c
  intro i j hij
  exact e.key.injective (hi (by rw [he, he, hij]))

variable [NeZero q]

def piece (X : ℕ) (ν : ℤ → ℝ) (z : ZMod q) (A : Vec d → Vec a)
    (B : Vec d → Vec b) (m : Vec d → Prop) [DecidablePred m]
    (l : Vec d) (ω : ℕ × ℕ) : ℝ :=
  if m l then (wt X ν ω z - 1) * (∏ i, winFactor X ω z (A l i)) *
    (∏ i, winFactor X ω z (B l i)) else 0


theorem pointwise (e : Layout z A B g) (X : ℕ) (ν : ℤ → ℝ)
    (ω : ℕ × ℕ) {l : Vec d} (hl : l ∈ box d q) :
    (if loss g (residues q l) = 0 then Δ (wt X ν ω) (g (residues q l) 0) *
      (∏ j ∈ univ.erase 0, F X ω (g (residues q l) j)) else 0) =
    ∑ t : Tags a b, piece X ν z (shift q A t.1) (shift q B t.2) (mask z A B g t) l ω := by
  rw [sum_eq_single (tag z A l, tag z B l)]
  · rw [prod_erase e, e.center, Δ]
    by_cases h : loss g (residues q l) = 0
    · by_cases hA : Active z A l
      · by_cases hB : Active z B l
        · rw [ite_eq_left h, prod_winFactor X ω z e.smallA hl hA,
            prod_winFactor X ω z e.smallB hl hB]
          simp [piece, mask, h, hA, hB, mul_assoc]
        · simp [piece, mask, hB, prod_zero X ω z hB]
      · simp [piece, mask, hA, prod_zero X ω z hA]
    · simp [piece, mask, h]
  · intro t _ ht
    rw [piece, ite_eq_right (fun he => ht he.1.symm)]
  · exact fun hn => (hn (mem_univ _)).elim

def Bound (X : ℕ) (ν : ℤ → ℝ) (Ω : Finset (ℕ × ℕ)) (z : ZMod q)
    (A : Vec d → Vec a) (B : Vec d → Vec b) (δ : ℝ) : Prop :=
  ∀ (m : Vec d → Prop) [DecidablePred m], (∀ l ∈ box d q, m l → nice A B l) →
    |(𝔼 l ∈ box d q, 𝔼 ω ∈ Ω, piece X ν z A B m l ω)| ≤ δ

theorem separated_le (e : Layout z A B g) {X : ℕ} {ν : ℤ → ℝ} {Ω : Finset (ℕ × ℕ)}
    {δ : ℝ} (h : ∀ t : Tags a b, Bound X ν Ω z (shift q A t.1) (shift q B t.2) δ) :
    |separated Ω (wt X ν) (F X) g| ≤ 4^(a+b) * δ := by
  let R (t : Tags a b) (l : Vec d) (ω : ℕ × ℕ) :=
    piece X ν z (shift q A t.1) (shift q B t.2) (mask z A B g t) l ω
  have he : separated Ω (wt X ν) (F X) g =
      ∑ t : Tags a b, 𝔼 l ∈ box d q, 𝔼 ω ∈ Ω, R t l ω := by
    rw [separated, expect_comm]
    rw [← uniform_box]
    simp only [← expect_sum_comm]
    exact expect_congr rfl fun l hl => expect_congr rfl fun ω _ => pointwise e X ν ω hl
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t : Tags a b, δ := by
      exact sum_le_sum fun t _ => h t (mask z A B g t) (fun l _ => mask_nice e t l)
    _ = _ := by
      simp [Tags, pow_add]

end ShortAP.Wrap
